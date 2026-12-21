-- ABOUTME: Implements Fiscal Code Arts. 362, 363, 364, 365, 366, and 368 (Titlul VIII Section 9: tax warehouse general rules, retail exceptions, application modes, authorization conditions, issuance/amendments/renewals, refusals, and non-transferability).
-- ABOUTME: Pins all 33 active statutory leaves against RoFiscal.Generated.CF.T09.tree with CPF Art. 75 holiday-adjusted deadlines, pending-vs-inapplicable outcomes, and universal kernel-checked Lean proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art362_368

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (cpcFreeDaysDeadlineVerdict)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 33 active leaves of Fiscal Code Arts. 362 (9), 363 (5), 364 (4), 365 (9), 366 (4), and 368 (2)
from the 10 Dec 2026 snapshot pinned and kernel-verified against `RoFiscal.Generated.CF.T09.tree`.
-/

private def art362_368Cites : List Cite := [
  -- Art. 362 (9 active leaves)
  { art := 36200, para := 100, textSha := 0x40efb5b0ed8b5ad022b55346c84e44d29e56b530b4da2131664f2346ee16b200 }, -- Art. 362(1)
  { art := 36200, para := 200, textSha := 0xd607e6e5e041cc643bbfc71c031972bd98e5a8d3d10717545eaafa4e156b1bff }, -- Art. 362(2)
  { art := 36200, para := 300, textSha := 0x507539fdbc5ea2f7b2884d9885c465d916c726ffef76e7566976ea29f58e4283 }, -- Art. 362(3)
  { art := 36200, para := 400, textSha := 0x19c53d5c8ed86f07e65332673437d7e3496e740c0d174d10270de723b84761ea }, -- Art. 362(4)
  { art := 36200, para := 500, textSha := 0xec0ac25616410f1a62d80603740cc4d4841669126c392c8a59445be7070d5eb5 }, -- Art. 362(5)
  { art := 36200, para := 600, textSha := 0x6373203e2c4c941abdf8024d72462c4b1a447c880d8511868c30c19d03b04dda }, -- Art. 362(6)
  { art := 36200, para := 700, textSha := 0xe0a5ed74dfd58bdf8063fb6f59fd1b6e8b5508caff3dd67901c54fb11e51c0f5 }, -- Art. 362(7)
  { art := 36200, para := 800, textSha := 0x7f365ca617c60776a9348d6a54c1214cee01e7ee19ae9d6089565e1159fdd3b7 }, -- Art. 362(8)
  { art := 36200, para := 900, textSha := 0x8520726fc2cb132bc2c557371134c9ea46f1de7d901be3755edbe79d802e8287 }, -- Art. 362(9)
  -- Art. 363 (5 active leaves; para 400 repealed)
  { art := 36300, para := 100, textSha := 0xa2f047211414ff6d170885894525711ff9c7d41c32307581d755e0d49b368f70 }, -- Art. 363(1)
  { art := 36300, para := 200, textSha := 0x31671262c9eec2396d0419d74e56f5ff3ce82f2de0e46b059de5a19955cd48fe }, -- Art. 363(2)
  { art := 36300, para := 300, textSha := 0x2fd42492939f6d83e6847d326e158db50bb82f0e49fd374b6e7ffb452c331d9e }, -- Art. 363(3)
  { art := 36300, para := 301, textSha := 0x24411a6f7fc2f7c297b075abe2fb195dced52ec5948c8bcd865f15648699899b }, -- Art. 363(3^1)
  { art := 36300, para := 302, textSha := 0xf85f044e05a60cc6f3da4050e16e218b789b40752e3b1950637ab1720e23d4ec }, -- Art. 363(3^2)
  -- Art. 364 (4 active leaves)
  { art := 36400, para := 100, textSha := 0x60ae9d5feef0c1befa9e978d1ebcf640a3c99c5f311fb23bc400af24f170b47c }, -- Art. 364(1)
  { art := 36400, para := 200, textSha := 0x47d00cd2ae4350de0109a2cbe2b937c99dee17674b5e4d5fd4121441292b4e3a }, -- Art. 364(2)
  { art := 36400, para := 300, textSha := 0xe7d53044de966f6c1b9feba1b786c5103e9f9119870a9257b5d1de993b0ecc3b }, -- Art. 364(3)
  { art := 36400, para := 400, textSha := 0xf842036a654a1a4c03c723d4e37bf15376d8ef7b1ec323012383b71015c834f9 }, -- Art. 364(4)
  -- Art. 365 (9 active leaves)
  { art := 36500, para := 100, textSha := 0x555f9ab008fe2fceb5d07b34b99f4d08ba6125ea9bad83077e74a358a41f1dbc }, -- Art. 365(1)
  { art := 36500, para := 200, textSha := 0xc8344fec09cbd0910dee8d16746ba83820a774932ad899abca275dd7869e40f8 }, -- Art. 365(2)
  { art := 36500, para := 300, textSha := 0xe362942a4927aaa6e23e3fb8ce62cc1d9ceeee6ae2a6f82dc35b8bb93bd97972 }, -- Art. 365(3)
  { art := 36500, para := 400, textSha := 0xd2b6f12abae3afbddd679adba3a8e9884107557cfd6eb11ad488e1f8947907e5 }, -- Art. 365(4)
  { art := 36500, para := 500, textSha := 0x8622705a57fe4cc533f90113337e229ece61b7da661b5d962a1b8f9f8e975b05 }, -- Art. 365(5)
  { art := 36500, para := 600, textSha := 0x12a7a2be3c93cbe9712f32481417b8a98bc5f93fff2f8b9cb89fdabaf2c48eb3 }, -- Art. 365(6)
  { art := 36500, para := 700, textSha := 0x5cd96f38ece424889e7055f9650a2a23c22fd4e96dcda948f6774e3e44dabf01 }, -- Art. 365(7)
  { art := 36500, para := 800, textSha := 0x89a84abfcf5fee2933e413efaa4d1d459b83cfa0b5d27710490d81628a67e0de }, -- Art. 365(8)
  { art := 36500, para := 900, textSha := 0x2ac76ecd2b10ed6339287d92261dbafbeb9e818b77d78912f646de25ac80e96f }, -- Art. 365(9)
  -- Art. 366 (4 active leaves)
  { art := 36600, para := 100, textSha := 0x3301f7a477e4e99ad16ed8693536d7ccc96c863d99ba82e3a76e8a86661a5143 }, -- Art. 366(1)
  { art := 36600, para := 200, textSha := 0x8a34dc91df5455d42aa32f9c75c31749895863518c6cd05f5bfe4433c16a0999 }, -- Art. 366(2)
  { art := 36600, para := 300, textSha := 0x297f5a3d96aa9c249d286d431d10490f22ada63ad5c061e23933675d75965b5d }, -- Art. 366(3)
  { art := 36600, para := 400, textSha := 0x26779a66d5eca2f09f5c5b515e291d9d81da9d3e6088cb14753f519652dd2eb8 }, -- Art. 366(4)
  -- Art. 368 (2 active leaves)
  { art := 36800, para := 100, textSha := 0xccbe2c8622ef8cbb92a98e7c2fcd995b60ae080d18283aa4310402901ea8db4b }, -- Art. 368(1)
  { art := 36800, para := 200, textSha := 0xae6023723e6577251de233c8e90448d4f3304a8ea19d564752052565cc64b63a }  -- Art. 368(2)
]

theorem art362_368_cites_count : art362_368Cites.length = 33 := by
  decide +kernel

theorem art362_368_cites_fresh :
    art362_368Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art362_368_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 36800, para := 100, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Shared Outcomes (Separating Pending Evidence from Inapplicable) & Calendar Helpers
-/

/-- Four-state boolean outcome separating unresolved missing facts (`pendingEvidence`) from
    genuinely inapplicable conditions (`notApplicable`). -/
inductive Art362BoolStatus where
  | yes
  | no
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact calendar date outcome separating determined dates from pending evidence and inapplicable rows. -/
inductive Art362DateStatus where
  | determined (day : Day)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

private def toBoolOut : Option Bool → Art362BoolStatus
  | some true => .yes
  | some false => .no
  | none => .pendingEvidence

private def optAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private def firstOfNextMonth (d : Day) : Day :=
  let (y, m, _) := Core.dayToYmd d
  if m == 12 then ymd (y + 1) 1 1
  else ymd y (m + 1) 1

/-- Last valid day of a 5-year validity period whose first valid day is `start`. The start day counts, so the
    period ends on the eve of the fifth anniversary (`2026-07-01` runs through `2031-06-30`). A 29 February
    start ends on 28 February, because `ymd` places the missing anniversary on 1 March. -/
private def fiveYearLastDay (start : Day) : Day :=
  let (y, m, dom) := Core.dayToYmd start
  ymd (y + 5) m dom - 1

/-- Latest day that leaves `n` full days before `target`. Neither the filing day nor the target day counts
    (`CPF Art. 75`, `CPC Art. 181(1) pct. 2`). -/
private def latestDayBefore (target : Day) (n : Nat) : Day :=
  target - (n : Int) - 1

private def unwrapVerdictDay : Verdict Day → Option Day
  | .value d => some d
  | _ => none

/-!
## 3. Tax Warehouse Mandate, Statutory Exclusions, Retail Exceptions & Small Still-Wine Rules (`Art. 362(1)-(9)` + `HG pct. 21`)
-/

inductive Art362ProductCategory where
  | standardHarmonizedAlcoholTobaccoOrEnergy
  | privateHomeAlcoholOrArt342_1_6aFruit
  | smallIndependentStillWine
  | electricityGasCoalLigniteCoke
deriving DecidableEq, Repr

inductive Art362OperationKind where
  | productionOrProcessingOutsideWarehouse
  | holdingOrStorageOutsideWarehouse
  | productionOrStorageInsideWarehouse
  | mixingDutyPaidProductsOutsideWarehouseHg21_4
  | retailSaleInsideWarehouse
  | smallWineIntraEuSupplyFromRomaniaArt362_4
  | receiptInRomaniaFromExemptEuSmallWineProducerArt362_5
deriving DecidableEq, Repr

inductive Art362RetailExceptionKind where
  | none
  | energySupplyToAircraftOrShipsArt362_6_a
  | integralVehicleTankOrCisternDeliveryArt362_6_b
  | energyForArt394_1_2PurposesArt362_6_c
  | bottledWineFromExclusiveWineProductionWarehouseArt362_6_d
  | beerFromExclusiveBeerProductionWarehouseArt362_6_e
deriving DecidableEq, Repr

inductive Art362RegimeStatus where
  | excludedCustomsSuspensionArt362_9
  | permittedCompliant
  | exemptFromWarehouseMandateArt362_2
  | prohibitedOutsideWarehouseArt362_7_8
  | prohibitedRetailInWarehouseArt362_6
  | nonCompliantSmallWineNoticeOrRegistration
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art362WarehouseRegimeFacts where
  underCustomsSuspensionProcedure : Option Bool
  productCategory : Art362ProductCategory
  operationKind : Art362OperationKind
  exciseCollectedAndProved : Option Bool
  -- HG pct. 21(4) duty-paid mixing outside the warehouse
  excisePaidCoversMixtureExciseHg21_4 : Option Bool
  -- Art. 362(2)(a) private production without sale
  consumedOnlyBySelfFamilyOrGuestsNoSale : Option Bool
  -- Art. 362(3)-(5) small still-wine registration & EU Reg 2018/273 notifications
  smallWineProducerRegisteredArt362_3 : Option Bool
  eu2018_273NoticeAndDocumentCompliantArt362_4_5 : Option Bool
  -- Art. 362(6) retail exceptions inside tax warehouse
  retailException : Art362RetailExceptionKind
  warehouseExclusiveForWineOrBeerProduction : Option Bool
deriving DecidableEq, Repr

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

structure Art362WarehouseRegimeResult where
  status : Art362RegimeStatus
  section9Applies : Art362BoolStatus
  taxWarehouseRequiredArt362_1_8 : Art362BoolStatus
  excisePaymentTriggeredArt362_7 : Art362BoolStatus
  retailSalePermittedArt362_6 : Art362BoolStatus
  smallWineRegistrationRequiredArt362_3 : Art362BoolStatus
  eu2018_273NotificationRequiredArt362_4_5 : Art362BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Builds an `Art. 362` result for goods inside Section 9. Omitted rows default to the values for an
    operation that is neither a retail sale nor a small-wine movement. -/
private def art362Result (status : Art362RegimeStatus) (warehouse excise : Art362BoolStatus)
    (retail : Art362BoolStatus := .notApplicable) (registration : Art362BoolStatus := .no)
    (euNotice : Art362BoolStatus := .no) (missing : List FactKey := []) : Art362WarehouseRegimeResult :=
  { status := status
    section9Applies := .yes
    taxWarehouseRequiredArt362_1_8 := warehouse
    excisePaymentTriggeredArt362_7 := excise
    retailSalePermittedArt362_6 := retail
    smallWineRegistrationRequiredArt362_3 := registration
    eu2018_273NotificationRequiredArt362_4_5 := euNotice
    missingFacts := missing }

/-- Whether the claimed `Art. 362(6)` exception can cover the product. Letters `(a)` and `(c)` cover energy
    products only, `(d)` bottled wine and `(e)` beer. Letter `(b)` covers any product. -/
private def retailExceptionCoversProduct : Art362RetailExceptionKind → Art362ProductCategory → Bool
  | .none, _ => false
  | .integralVehicleTankOrCisternDeliveryArt362_6_b, _ => true
  | .energySupplyToAircraftOrShipsArt362_6_a, cat
  | .energyForArt394_1_2PurposesArt362_6_c, cat =>
      cat == .standardHarmonizedAlcoholTobaccoOrEnergy || cat == .electricityGasCoalLigniteCoke
  | .bottledWineFromExclusiveWineProductionWarehouseArt362_6_d, cat =>
      cat != .electricityGasCoalLigniteCoke
  | .beerFromExclusiveBeerProductionWarehouseArt362_6_e, cat =>
      cat == .standardHarmonizedAlcoholTobaccoOrEnergy || cat == .privateHomeAlcoholOrArt342_1_6aFruit

/-- Evaluates `Art. 362(1)-(9)` and `HG pct. 21(4)`:
    - `(9)`: excisable goods under a customs suspension procedure or arrangement are outside Section 9.
      An unknown customs status leaves every row pending.
    - `(1), (2), (7), (8)`: production, processing, holding and storage of untaxed excisable goods take place in
      a tax warehouse. The `(2)` exceptions hold wherever the goods are: `(a)` private alcohol without sale,
      `(b)` small independent still-wine producers, `(c)` electricity, natural gas, coal, lignite and coke.
      Production outside a warehouse is prohibited even when excise was collected. The `(7)` payment duty
      depends on whether collection can be proved.
    - `HG pct. 21(4)`: duty-paid products may be mixed outside a warehouse when the excise already paid is at
      least the excise applicable to the mixture.
    - `(3), (4), (5)`: small still-wine producers register with the authority, notify it of intra-EU supplies and
      follow Delegated Regulation (EU) 2018/273. Romanian recipients from exempt EU small wine producers notify
      through the same document. Any other product contradicts these two movements (`invalidInput`).
    - `(6)`: retail sale inside a tax warehouse is prohibited unless the claimed exception covers the product.
      Letters `(d)` and `(e)` also require a warehouse authorized exclusively for that wine or beer. -/
def evalArt362WarehouseRegimeAndRetail (f : Art362WarehouseRegimeFacts) : Art362WarehouseRegimeResult :=
  match f.underCustomsSuspensionProcedure with
  | some true =>
      { art362Result .excludedCustomsSuspensionArt362_9 .no .no with section9Applies := .no }
  | none =>
      { art362Result .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
          .pendingEvidence [.inputFact "f_under_customs_suspension_procedure" []] with section9Applies := .pendingEvidence }
  | some false =>
  match f.operationKind with
  | .smallWineIntraEuSupplyFromRomaniaArt362_4 =>
      if f.productCategory != .smallIndependentStillWine then
        art362Result .invalidInput .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable
      else
        let st : Art362RegimeStatus :=
          match optAnd f.smallWineProducerRegisteredArt362_3 f.eu2018_273NoticeAndDocumentCompliantArt362_4_5 with
          | some true => .permittedCompliant
          | some false => .nonCompliantSmallWineNoticeOrRegistration
          | none => .needsEvidence
        let mf :=
          if st == .needsEvidence then
            missingIfNone (.inputFact "f_small_wine_producer_registered_art362_3" []) f.smallWineProducerRegisteredArt362_3 ++
            missingIfNone (.inputFact "f_eu2018_273_notice_and_document_compliant_art362_4_5" [])
              f.eu2018_273NoticeAndDocumentCompliantArt362_4_5
          else []
        art362Result st .no .no (registration := .yes) (euNotice := .yes) (missing := mf)
  | .receiptInRomaniaFromExemptEuSmallWineProducerArt362_5 =>
      if f.productCategory != .smallIndependentStillWine then
        art362Result .invalidInput .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable
      else
        let st : Art362RegimeStatus :=
          match f.eu2018_273NoticeAndDocumentCompliantArt362_4_5 with
          | some true => .permittedCompliant
          | some false => .nonCompliantSmallWineNoticeOrRegistration
          | none => .needsEvidence
        let mf :=
          if st == .needsEvidence then
            missingIfNone (.inputFact "f_eu2018_273_notice_and_document_compliant_art362_4_5" [])
              f.eu2018_273NoticeAndDocumentCompliantArt362_4_5
          else []
        art362Result st .notApplicable .notApplicable (registration := .notApplicable) (euNotice := .yes) (missing := mf)
  | .retailSaleInsideWarehouse =>
      let permitted : Option Bool :=
        if !retailExceptionCoversProduct f.retailException f.productCategory then some false
        else match f.retailException with
        | .bottledWineFromExclusiveWineProductionWarehouseArt362_6_d
        | .beerFromExclusiveBeerProductionWarehouseArt362_6_e => f.warehouseExclusiveForWineOrBeerProduction
        | _ => some true
      let st : Art362RegimeStatus :=
        match permitted with
        | some true => .permittedCompliant
        | some false => .prohibitedRetailInWarehouseArt362_6
        | none => .needsEvidence
      let mf :=
        if st == .needsEvidence then
          missingIfNone (.inputFact "f_warehouse_exclusive_for_wine_or_beer_production" [])
            f.warehouseExclusiveForWineOrBeerProduction
        else []
      art362Result st .notApplicable .notApplicable (toBoolOut permitted) .notApplicable .notApplicable mf
  | .mixingDutyPaidProductsOutsideWarehouseHg21_4 =>
      if f.productCategory == .electricityGasCoalLigniteCoke then
        art362Result .exemptFromWarehouseMandateArt362_2 .no .no
      else
        match optAnd f.exciseCollectedAndProved f.excisePaidCoversMixtureExciseHg21_4 with
        | some true => art362Result .permittedCompliant .no .no
        | some false => art362Result .prohibitedOutsideWarehouseArt362_7_8 .yes .yes
        | none =>
            art362Result .needsEvidence .pendingEvidence .pendingEvidence
              (missing :=
                missingIfNone (.inputFact "f_excise_collected_and_proved" []) f.exciseCollectedAndProved ++
                missingIfNone (.inputFact "f_excise_paid_covers_mixture_excise_hg21_4" [])
                  f.excisePaidCoversMixtureExciseHg21_4)
  | .productionOrStorageInsideWarehouse
  | .productionOrProcessingOutsideWarehouse
  | .holdingOrStorageOutsideWarehouse =>
      let exempt : Option Bool :=
        match f.productCategory with
        | .electricityGasCoalLigniteCoke | .smallIndependentStillWine => some true
        | .privateHomeAlcoholOrArt342_1_6aFruit => f.consumedOnlyBySelfFamilyOrGuestsNoSale
        | .standardHarmonizedAlcoholTobaccoOrEnergy => some false
      let inside := f.operationKind == .productionOrStorageInsideWarehouse
      match exempt with
      | some true =>
          if f.productCategory == .smallIndependentStillWine then
            let st : Art362RegimeStatus :=
              match f.smallWineProducerRegisteredArt362_3 with
              | some true => .exemptFromWarehouseMandateArt362_2
              | some false => .nonCompliantSmallWineNoticeOrRegistration
              | none => .needsEvidence
            let mf :=
              if st == .needsEvidence then
                missingIfNone (.inputFact "f_small_wine_producer_registered_art362_3" [])
                  f.smallWineProducerRegisteredArt362_3
              else []
            art362Result st .no .no (registration := .yes) (missing := mf)
          else art362Result .exemptFromWarehouseMandateArt362_2 .no .no
      | none =>
          art362Result .needsEvidence .pendingEvidence (if inside then .no else .pendingEvidence)
            (missing :=
              missingIfNone (.inputFact "f_consumed_only_by_self_family_or_guests_no_sale" [])
                f.consumedOnlyBySelfFamilyOrGuestsNoSale)
      | some false =>
          if inside then art362Result .permittedCompliant .yes .no
          else if f.operationKind == .productionOrProcessingOutsideWarehouse then
            art362Result .prohibitedOutsideWarehouseArt362_7_8 .yes
              (toBoolOut (f.exciseCollectedAndProved.map (fun b => !b)))
          else match f.exciseCollectedAndProved with
          | some true => art362Result .permittedCompliant .no .no
          | some false => art362Result .prohibitedOutsideWarehouseArt362_7_8 .yes .yes
          | none =>
              art362Result .needsEvidence .pendingEvidence .pendingEvidence
                (missing := [.inputFact "f_excise_collected_and_proved" []])

/-!
## 4. Tax Warehouse Application Modes & Cooperating Small Producers (`Art. 363(1)-(3^2)` + `HG pct. 22`)
-/

inductive Art363ApplicantStructure where
  | singleWarehouseApplicantArt363_1_2
  | singleApplicantMultipleWarehousesArt363_3
  | cooperatingSmallProducersWithAssociationArt363_3_1
  | cooperatingSmallProducersWithoutAssociationArt363_3_2
deriving DecidableEq, Repr

inductive Art363FilingMode where
  | singleApplicationPerLocation
  | singleCombinedApplicationPermitted
  | singleApplicationByDesignatedRepresentative
  | separateApplicationByEachCooperatingProducer
deriving DecidableEq, Repr

inductive Art363ApplicationStatus where
  | applicationStructureCompliant
  | applicationStructureNonCompliant
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art363ApplicationFacts where
  applicantStructure : Art363ApplicantStructure
  numberOfLocations : Nat
  isProductionActivity : Option Bool
  hgRequiredInfoAndDocsAttached : Option Bool
  procedureManualAttachedIfProduction : Option Bool
  -- Art. 363(3) multi-warehouse option
  expressMultiWarehouseIntentDeclared : Option Bool
  documentsAttachedForEachLocation : Option Bool
  -- Art. 363(3^1)-(3^2) cooperating small independent producers
  designatedRepresentativeFilesSingleApp : Option Bool
  cooperationDisclosedWithPartnerIds : Option Bool
  associationConstitutiveDocsAttached : Option Bool
  eachCooperatingProducerFilesSeparately : Option Bool
deriving DecidableEq, Repr

structure Art363ApplicationResult where
  status : Art363ApplicationStatus
  requiredFilingMode : Art363FilingMode
  singleApplicationPermitted : Art362BoolStatus
  warehouseRulesExtendToAllAssociationMembersAndSites : Art362BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 363(1), (2), (3), (3^1), (3^2)` and `HG pct. 22(1)`:
    - `(1)-(2)`: one application for one location, with activity-specific documents and, for production, the
      procedure manual. Several locations need the `(3)` structure.
    - `(3)`: one applicant intending multiple tax warehouses may file one combined application if express
      intention is declared and location documents are attached for every site.
    - `(3^1)`: legally associated cooperating small producers file ONE application via the designated
      representative, disclosing cooperation and attaching association documents with partners' names,
      registered offices and CUIs; all Title VIII warehouse rules extend to all members and locations.
      The single application is permitted only when those three requirements hold.
    - `(3^2)`: cooperating small producers WITHOUT an association must file SEPARATE applications, each
      disclosing cooperation and partners' full identification; warehouse rules apply individually.
    - `(3^1)` and `(3^2)` concern cooperation in production, so the procedure manual is always required and
      a non-production activity contradicts the structure. -/
def evalArt363WarehouseApplicationMode (f : Art363ApplicationFacts) : Art363ApplicationResult :=
  let cooperating :=
    f.applicantStructure == .cooperatingSmallProducersWithAssociationArt363_3_1 ||
    f.applicantStructure == .cooperatingSmallProducersWithoutAssociationArt363_3_2
  let mode : Art363FilingMode :=
    match f.applicantStructure with
    | .singleWarehouseApplicantArt363_1_2 => .singleApplicationPerLocation
    | .singleApplicantMultipleWarehousesArt363_3 => .singleCombinedApplicationPermitted
    | .cooperatingSmallProducersWithAssociationArt363_3_1 => .singleApplicationByDesignatedRepresentative
    | .cooperatingSmallProducersWithoutAssociationArt363_3_2 => .separateApplicationByEachCooperatingProducer
  let badInput : Bool :=
    f.numberOfLocations == 0 ||
    (f.applicantStructure == .singleWarehouseApplicantArt363_1_2 && f.numberOfLocations != 1) ||
    (f.applicantStructure == .singleApplicantMultipleWarehousesArt363_3 && f.numberOfLocations == 1) ||
    (cooperating && f.isProductionActivity == some false)
  if badInput then
    { status := .invalidInput
      requiredFilingMode := mode
      singleApplicationPermitted := .notApplicable
      warehouseRulesExtendToAllAssociationMembersAndSites := .notApplicable
      missingFacts := [] }
  else
    let manualOk : Option Bool :=
      if cooperating then f.procedureManualAttachedIfProduction
      else match f.isProductionActivity with
      | some true => f.procedureManualAttachedIfProduction
      | some false => some true
      | none => none
    let baseDocsOk := optAnd f.hgRequiredInfoAndDocsAttached manualOk
    let combinedOk := optAnd f.expressMultiWarehouseIntentDeclared f.documentsAttachedForEachLocation
    let representedOk :=
      optAnd f.designatedRepresentativeFilesSingleApp
        (optAnd f.cooperationDisclosedWithPartnerIds f.associationConstitutiveDocsAttached)
    let separateOk := optAnd f.eachCooperatingProducerFilesSeparately f.cooperationDisclosedWithPartnerIds
    let (structureOk, single, extends_) : Option Bool × Art362BoolStatus × Art362BoolStatus :=
      match f.applicantStructure with
      | .singleWarehouseApplicantArt363_1_2 => (some true, .yes, .notApplicable)
      | .singleApplicantMultipleWarehousesArt363_3 => (combinedOk, toBoolOut combinedOk, .notApplicable)
      | .cooperatingSmallProducersWithAssociationArt363_3_1 => (representedOk, toBoolOut representedOk, .yes)
      | .cooperatingSmallProducersWithoutAssociationArt363_3_2 => (separateOk, .no, .no)
    let st : Art363ApplicationStatus :=
      match optAnd baseDocsOk structureOk with
      | some true => .applicationStructureCompliant
      | some false => .applicationStructureNonCompliant
      | none => .needsEvidence
    let mf : List FactKey :=
      if st != .needsEvidence then []
      else
        (if !cooperating then missingIfNone (.inputFact "f_is_production_activity" []) f.isProductionActivity else []) ++
        missingIfNone (.inputFact "f_hg_required_info_and_docs_attached" []) f.hgRequiredInfoAndDocsAttached ++
        (if cooperating || f.isProductionActivity == some true then
          missingIfNone (.inputFact "f_procedure_manual_attached_if_production" [])
            f.procedureManualAttachedIfProduction
        else []) ++
        (match f.applicantStructure with
         | .singleApplicantMultipleWarehousesArt363_3 =>
             missingIfNone (.inputFact "f_express_multi_warehouse_intent_declared" [])
               f.expressMultiWarehouseIntentDeclared ++
             missingIfNone (.inputFact "f_documents_attached_for_each_location" [])
               f.documentsAttachedForEachLocation
         | .cooperatingSmallProducersWithAssociationArt363_3_1 =>
             missingIfNone (.inputFact "f_designated_representative_files_single_app" [])
               f.designatedRepresentativeFilesSingleApp ++
             missingIfNone (.inputFact "f_cooperation_disclosed_with_partner_ids" [])
               f.cooperationDisclosedWithPartnerIds ++
             missingIfNone (.inputFact "f_association_constitutive_docs_attached" [])
               f.associationConstitutiveDocsAttached
         | .cooperatingSmallProducersWithoutAssociationArt363_3_2 =>
             missingIfNone (.inputFact "f_each_cooperating_producer_files_separately" [])
               f.eachCooperatingProducerFilesSeparately ++
             missingIfNone (.inputFact "f_cooperation_disclosed_with_partner_ids" [])
               f.cooperationDisclosedWithPartnerIds
         | .singleWarehouseApplicantArt363_1_2 => [])
    { status := st
      requiredFilingMode := mode
      singleApplicationPermitted := single
      warehouseRulesExtendToAllAssociationMembersAndSites := extends_
      missingFacts := mf }

/-!
## 5. Substantive Authorization Conditions, Secondary Production & Reserve Assimilation (`Art. 364(1), (2), (4)` + `HG pct. 30, 31`)
-/

inductive Art364WarehouseKind where
  | productionTaxWarehouse
  | storageOnlyTaxWarehouse
  | stateOrMobilizationOrEmergencyReserveArt364_4
deriving DecidableEq, Repr

inductive Art364ApplicantLegalForm where
  | naturalPersonArt364_1_d
  | legalPersonArt364_1_e
deriving DecidableEq, Repr

inductive Art364SecondaryActivityKind where
  | none
  | relatedByproductOrPackagingOrZeroAlcoholHg30_3
  | nonHarmonizedTobaccoArt439_2_cInTobaccoWarehouseHg30_3_1
  | unrelatedOtherActivity
deriving DecidableEq, Repr

inductive Art364ConditionsStatus where
  | eligibleForAuthorization
  | assimilatedStorageWarehouseArt364_4
  | disqualifiedByArt364_1Condition
  | secondaryProductionNotPermitted
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art364ConditionsFacts where
  warehouseKind : Art364WarehouseKind
  applicantLegalForm : Art364ApplicantLegalForm
  -- Art. 364(1)(a)-(f) substantive gates
  intendedSuspendedExciseUseArt364_1_a : Option Bool
  storageQuarterlyOutflowAboveHgLimitArt364_1_a : Option Bool
  premisesPreventUntaxedRemovalArt364_1_b : Option Bool
  noProhibitedRetailUseArt364_1_c : Option Bool
  applicantIncapacitatedArt364_1_d_e : Option Bool
  applicantConvictedOrSentenceDeferredArt364_1_d_e : Option Bool
  anyAdministratorIncapacitatedArt364_1_e : Option Bool
  anyAdministratorConvictedOrSentenceDeferredArt364_1_e : Option Bool
  anafTaxArrearsLeiArt364_1_f : Option Rat
  -- Art. 364(2) + HG pct. 30(3), (3^1) secondary production activities
  secondaryActivity : Art364SecondaryActivityKind
  isManufacturedTobaccoProductionWarehouse : Option Bool
deriving DecidableEq, Repr

structure Art364ConditionsResult where
  status : Art364ConditionsStatus
  authorizationEligibleArt364_1 : Art362BoolStatus
  assimilatedToStorageWarehouseArt364_4 : Art362BoolStatus
  secondaryProductionPermittedArt364_2 : Art362BoolStatus
  criminalOrCapacityGatePassedArt364_1_de : Art362BoolStatus
  zeroAnafArrearsGatePassedArt364_1_f : Art362BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 364(1), (2), (4)` and `HG pct. 30–31`:
    - `(4)`: state reserve, mobilization reserve, Law 85/2018 emergency/specific stocks, and central storage
      entity capacities are assimilated to storage tax warehouses. The `(1)` conditions are not assessed here,
      so eligibility is not reported; the managing body still applies under `HG pct. 31`.
    - `(1)(a)-(f)`: ALL gates are cumulative — qualifying suspended-excise use (plus storage quarterly outflow
      strictly exceeding HG threshold for storage-only warehouses), physical anti-removal security, compliance
      with `Art. 362(6)` retail restrictions, legal capacity + clean criminal/deferred-sentence record across
      the 12 `Art. 364(1)(d)` offence groups (for natural person or legal person AND all administrators), and
      zero ANAF-administered consolidated state budget arrears (`anafTaxArrearsLeiArt364_1_f == 0`).
      Letter `(d)` checks the natural person alone. Letter `(e)` also checks every administrator.
    - `(2)` + `HG pct. 30(3),(3^1)`: secondary production permitted only in a production tax warehouse for
      related/byproduct/packaging/zero-alcohol activities or Art. 439(2)(c) products in tobacco warehouses. -/
def evalArt364AuthorizationConditions (f : Art364ConditionsFacts) : Art364ConditionsResult :=
  let badArrears : Bool :=
    match f.anafTaxArrearsLeiArt364_1_f with | some a => decide (a < 0) | none => false
  if badArrears then
    { status := .invalidInput
      authorizationEligibleArt364_1 := .notApplicable
      assimilatedToStorageWarehouseArt364_4 := .notApplicable
      secondaryProductionPermittedArt364_2 := .notApplicable
      criminalOrCapacityGatePassedArt364_1_de := .notApplicable
      zeroAnafArrearsGatePassedArt364_1_f := .notApplicable
      missingFacts := [] }
  else if f.warehouseKind == .stateOrMobilizationOrEmergencyReserveArt364_4 then
    { status := .assimilatedStorageWarehouseArt364_4
      authorizationEligibleArt364_1 := .notApplicable
      assimilatedToStorageWarehouseArt364_4 := .yes
      secondaryProductionPermittedArt364_2 := if f.secondaryActivity == .none then .notApplicable else .no
      criminalOrCapacityGatePassedArt364_1_de := .notApplicable
      zeroAnafArrearsGatePassedArt364_1_f := .notApplicable
      missingFacts := [] }
  else
    let storageOutflowOk : Option Bool :=
      if f.warehouseKind == .storageOnlyTaxWarehouse then f.storageQuarterlyOutflowAboveHgLimitArt364_1_a
      else some true
    let cleared (incapacitated convicted : Option Bool) : Option Bool :=
      optAnd (incapacitated.map (fun b => !b)) (convicted.map (fun b => !b))
    let applicantOk :=
      cleared f.applicantIncapacitatedArt364_1_d_e f.applicantConvictedOrSentenceDeferredArt364_1_d_e
    let crimCapOk : Option Bool :=
      match f.applicantLegalForm with
      | .naturalPersonArt364_1_d => applicantOk
      | .legalPersonArt364_1_e =>
          optAnd applicantOk
            (cleared f.anyAdministratorIncapacitatedArt364_1_e
              f.anyAdministratorConvictedOrSentenceDeferredArt364_1_e)
    let arrearsOk : Option Bool := f.anafTaxArrearsLeiArt364_1_f.map (fun a => decide (a == 0))
    let art364_1Ok :=
      optAnd f.intendedSuspendedExciseUseArt364_1_a
        (optAnd storageOutflowOk
          (optAnd f.premisesPreventUntaxedRemovalArt364_1_b
            (optAnd f.noProhibitedRetailUseArt364_1_c
              (optAnd crimCapOk arrearsOk))))
    let secPermOpt : Option Bool :=
      match f.secondaryActivity with
      | .none => some true
      | .unrelatedOtherActivity => some false
      | .relatedByproductOrPackagingOrZeroAlcoholHg30_3 =>
          some (f.warehouseKind == .productionTaxWarehouse)
      | .nonHarmonizedTobaccoArt439_2_cInTobaccoWarehouseHg30_3_1 =>
          if f.warehouseKind != .productionTaxWarehouse then some false
          else f.isManufacturedTobaccoProductionWarehouse
    let secOut : Art362BoolStatus :=
      if f.secondaryActivity == .none then .notApplicable
      else toBoolOut secPermOpt
    let art364Missing : List FactKey :=
      missingIfNone (.inputFact "f_intended_suspended_excise_use_art364_1_a" []) f.intendedSuspendedExciseUseArt364_1_a ++
      (if f.warehouseKind == .storageOnlyTaxWarehouse then
        missingIfNone (.inputFact "f_storage_quarterly_outflow_above_hg_limit_art364_1_a" [])
          f.storageQuarterlyOutflowAboveHgLimitArt364_1_a
      else []) ++
      missingIfNone (.inputFact "f_premises_prevent_untaxed_removal_art364_1_b" []) f.premisesPreventUntaxedRemovalArt364_1_b ++
      missingIfNone (.inputFact "f_no_prohibited_retail_use_art364_1_c" []) f.noProhibitedRetailUseArt364_1_c ++
      missingIfNone (.inputFact "f_applicant_incapacitated_art364_1_d_e" []) f.applicantIncapacitatedArt364_1_d_e ++
      missingIfNone (.inputFact "f_applicant_convicted_or_sentence_deferred_art364_1_d_e" [])
        f.applicantConvictedOrSentenceDeferredArt364_1_d_e ++
      (if f.applicantLegalForm == .legalPersonArt364_1_e then
        missingIfNone (.inputFact "f_any_administrator_incapacitated_art364_1_e" [])
          f.anyAdministratorIncapacitatedArt364_1_e ++
        missingIfNone (.inputFact "f_any_administrator_convicted_or_sentence_deferred_art364_1_e" [])
          f.anyAdministratorConvictedOrSentenceDeferredArt364_1_e
      else []) ++
      missingIfNone (.inputFact "f_anaf_tax_arrears_lei_art364_1_f_lei" []) f.anafTaxArrearsLeiArt364_1_f ++
      (if f.warehouseKind == .productionTaxWarehouse &&
          f.secondaryActivity == .nonHarmonizedTobaccoArt439_2_cInTobaccoWarehouseHg30_3_1 then
        missingIfNone (.inputFact "f_is_manufactured_tobacco_production_warehouse" [])
          f.isManufacturedTobaccoProductionWarehouse
      else [])
    match art364_1Ok with
    | some false =>
        { status := .disqualifiedByArt364_1Condition
          authorizationEligibleArt364_1 := .no
          assimilatedToStorageWarehouseArt364_4 := .no
          secondaryProductionPermittedArt364_2 := secOut
          criminalOrCapacityGatePassedArt364_1_de := toBoolOut crimCapOk
          zeroAnafArrearsGatePassedArt364_1_f := toBoolOut arrearsOk
          missingFacts := [] }
    | some true =>
        match secPermOpt with
        | some true =>
            { status := .eligibleForAuthorization
              authorizationEligibleArt364_1 := .yes
              assimilatedToStorageWarehouseArt364_4 := .no
              secondaryProductionPermittedArt364_2 := secOut
              criminalOrCapacityGatePassedArt364_1_de := toBoolOut crimCapOk
              zeroAnafArrearsGatePassedArt364_1_f := toBoolOut arrearsOk
              missingFacts := [] }
        | some false =>
            { status := .secondaryProductionNotPermitted
              authorizationEligibleArt364_1 := .yes
              assimilatedToStorageWarehouseArt364_4 := .no
              secondaryProductionPermittedArt364_2 := .no
              criminalOrCapacityGatePassedArt364_1_de := toBoolOut crimCapOk
              zeroAnafArrearsGatePassedArt364_1_f := toBoolOut arrearsOk
              missingFacts := [] }
        | none =>
            { status := .needsEvidence
              authorizationEligibleArt364_1 := .yes
              assimilatedToStorageWarehouseArt364_4 := .no
              secondaryProductionPermittedArt364_2 := .pendingEvidence
              criminalOrCapacityGatePassedArt364_1_de := toBoolOut crimCapOk
              zeroAnafArrearsGatePassedArt364_1_f := toBoolOut arrearsOk
              missingFacts := art364Missing }
    | none =>
        { status := .needsEvidence
          authorizationEligibleArt364_1 := .pendingEvidence
          assimilatedToStorageWarehouseArt364_4 := .no
          secondaryProductionPermittedArt364_2 := secOut
          criminalOrCapacityGatePassedArt364_1_de := toBoolOut crimCapOk
          zeroAnafArrearsGatePassedArt364_1_f := toBoolOut arrearsOk
          missingFacts := art364Missing }

/-!
## 6. Authorization Issuance, 5-Year Validity, Amendments, Renewals, Pre-2016 Extension & Refusal (`Art. 365(1)-(9), 366(1)-(3)`)
-/

inductive Art365_366OperationKind where
  | initialIssuanceArt365_1_2_6
  | exOfficioAmendmentArt365_3_4
  | amendmentOnRequestArt365_3_5
  | renewalReauthorizationArt365_7_8
  | pre2016TransitionalExtensionArt365_9
  | authorizationRefusalAndAppealArt366_1_3
deriving DecidableEq, Repr

inductive Art366AppealForum where
  | mfCentralAppealsStructureArt366_3
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

inductive Art365_366Status where
  | compliantOrValid
  | proceduralOrDeadlineBreach
  | extendedByLawTo5YearsArt365_9
  | notCoveredByArt365_9
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art365_366LifecycleFacts where
  operationKind : Art365_366OperationKind
  -- Art. 365(1)-(2) + HG pct. 32(2),(2^1)
  completeDossierSubmittedDay : Option Day
  authorizationApprovalDay : Option Day
  allMandatoryArt365_2ElementsIncluded : Option Bool
  -- Art. 365(4)-(5) amendments
  priorNoticeAndReasonsGivenBeforeExOfficioAmendment : Option Bool
  writtenAmendmentRequestCompliantWithHg33 : Option Bool
  -- Art. 365(7)-(8) renewal
  currentAuthorizationExpiryDay : Option Day
  renewalRequestSubmittedDay : Option Day
  renewalSubmittedInWriting : Option Bool
  -- Art. 365(9) pre-2016 extension
  pre2016IssueDay : Option Day
  pre2016ValidityStartDay : Option Day
  validOn2016Jan1 : Option Bool
  -- Art. 366(1)-(3) refusal
  refusalCommunicatedInWritingWithReasons : Option Bool
deriving DecidableEq, Repr

structure Art365_366LifecycleResult where
  status : Art365_366Status
  issuanceDeadline60DaysArt365_1 : Art362DateStatus
  validityStartDayHg32_2 : Art362DateStatus
  fiveYearExpiryDayArt365_2_9 : Art362DateStatus
  latestRenewalFilingDayArt365_7 : Art362DateStatus
  tacitApprovalAppliesArt365_6 : Art362BoolStatus
  validityExtendedPendingRenewalArt365_8 : Art362BoolStatus
  refusalAppealForumArt366_3 : Art366AppealForum
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Result rows that apply to every stage. Tacit approval is excluded throughout (`Art. 365(6)`) and each stage
    replaces only the rows it decides. -/
private def art365_366Result (status : Art365_366Status) (missing : List FactKey := []) : Art365_366LifecycleResult :=
  { status := status
    issuanceDeadline60DaysArt365_1 := .notApplicable
    validityStartDayHg32_2 := .notApplicable
    fiveYearExpiryDayArt365_2_9 := .notApplicable
    latestRenewalFilingDayArt365_7 := .notApplicable
    tacitApprovalAppliesArt365_6 := .no
    validityExtendedPendingRenewalArt365_8 := .notApplicable
    refusalAppealForumArt366_3 := .notApplicable
    missingFacts := missing }

private def art365_366MissingFacts (f : Art365_366LifecycleFacts) : List FactKey :=
  match f.operationKind with
  | .initialIssuanceArt365_1_2_6 =>
      missingIfNone (.inputFact "f_complete_dossier_submitted_date" []) f.completeDossierSubmittedDay ++
      missingIfNone (.inputFact "f_authorization_approval_date" []) f.authorizationApprovalDay ++
      missingIfNone (.inputFact "f_all_mandatory_art365_2_elements_included" [])
        f.allMandatoryArt365_2ElementsIncluded
  | .exOfficioAmendmentArt365_3_4 =>
      missingIfNone (.inputFact "f_prior_notice_and_reasons_given_before_ex_officio_amendment" [])
        f.priorNoticeAndReasonsGivenBeforeExOfficioAmendment
  | .amendmentOnRequestArt365_3_5 =>
      missingIfNone (.inputFact "f_written_amendment_request_compliant_with_hg33" [])
        f.writtenAmendmentRequestCompliantWithHg33
  | .renewalReauthorizationArt365_7_8 =>
      missingIfNone (.inputFact "f_current_authorization_expiry_date" []) f.currentAuthorizationExpiryDay ++
      missingIfNone (.inputFact "f_renewal_request_submitted_date" []) f.renewalRequestSubmittedDay ++
      missingIfNone (.inputFact "f_renewal_submitted_in_writing" []) f.renewalSubmittedInWriting
  | .pre2016TransitionalExtensionArt365_9 =>
      missingIfNone (.inputFact "f_pre2016_issue_date" []) f.pre2016IssueDay ++
      missingIfNone (.inputFact "f_pre2016_validity_start_date" []) f.pre2016ValidityStartDay ++
      missingIfNone (.inputFact "f_valid_on2016_jan1" []) f.validOn2016Jan1
  | .authorizationRefusalAndAppealArt366_1_3 =>
      missingIfNone (.inputFact "f_refusal_communicated_in_writing_with_reasons" [])
        f.refusalCommunicatedInWritingWithReasons

private def complianceStatus : Option Bool → Art365_366Status
  | some true => .compliantOrValid
  | some false => .proceduralOrDeadlineBreach
  | none => .needsEvidence

/-- Evaluates `Art. 365(1)-(9)` and `Art. 366(1)-(3)` (with `HG pct. 32, 33, 35`):
    - `(1), (6)`: 60 free days from the complete dossier, so the last day is `submission + 61`, moved to the next
      working day (`CPF Art. 75`, `CPC Art. 181`, 2025-2032 holiday calendar). Tacit approval never applies.
    - `(2)` + `HG pct. 32(2),(2^1)`: validity starts on the 1st of the month after approval and runs 5 years,
      through the eve of the fifth anniversary. The dates are reported only for an authorization carrying the
      mandatory `(2)(a)-(f)` elements. A late approval breaches `(1)` but does not change them.
    - `(3), (4), (5)`: ex officio amendment requires prior notice and reasons; a requested amendment follows
      `HG pct. 33`.
    - `(7), (8)`: a written renewal filed with at least 60 full days left before expiry (`expiry - 61` at the
      latest) extends validity until the request is resolved.
    - `(9)`: an authorization issued before `2016-01-01` and valid on that day extends by law to 5 years from its
      validity start. A 5-year period that does not contain `2016-01-01` contradicts that validity.
    - `Art. 366(1)-(3)`: the refusal is written and reasoned, and is challenged before the MF central structure. -/
def evalArt365And366IssuanceAmendmentRenewalAndRefusal (f : Art365_366LifecycleFacts) : Art365_366LifecycleResult :=
  let res : Art365_366LifecycleResult :=
    match f.operationKind with
  | .initialIssuanceArt365_1_2_6 =>
      match f.completeDossierSubmittedDay with
      | none =>
          { art365_366Result .needsEvidence with
            issuanceDeadline60DaysArt365_1 := .pendingEvidence
            validityStartDayHg32_2 := .pendingEvidence
            fiveYearExpiryDayArt365_2_9 := .pendingEvidence }
      | some subDay =>
          match unwrapVerdictDay (cpcFreeDaysDeadlineVerdict subDay 60) with
          | none => art365_366Result .outsideHolidayCalendar2025_2032
          | some due60 =>
              match f.authorizationApprovalDay with
              | none =>
                  { art365_366Result .needsEvidence with
                    issuanceDeadline60DaysArt365_1 := .determined due60
                    validityStartDayHg32_2 := .pendingEvidence
                    fiveYearExpiryDayArt365_2_9 := .pendingEvidence }
              | some appDay =>
                  if appDay < subDay then
                    { art365_366Result .invalidInput with
                      issuanceDeadline60DaysArt365_1 := .determined due60 }
                  else
                    let startDay := firstOfNextMonth appDay
                    let whenComplete (day : Day) : Art362DateStatus :=
                      match f.allMandatoryArt365_2ElementsIncluded with
                      | some true => .determined day
                      | some false => .notApplicable
                      | none => .pendingEvidence
                    { art365_366Result (complianceStatus
                        (optAnd (some (decide (appDay ≤ due60))) f.allMandatoryArt365_2ElementsIncluded)) with
                      issuanceDeadline60DaysArt365_1 := .determined due60
                      validityStartDayHg32_2 := whenComplete startDay
                      fiveYearExpiryDayArt365_2_9 := whenComplete (fiveYearLastDay startDay) }
  | .exOfficioAmendmentArt365_3_4 =>
      art365_366Result (complianceStatus f.priorNoticeAndReasonsGivenBeforeExOfficioAmendment)
  | .amendmentOnRequestArt365_3_5 =>
      art365_366Result (complianceStatus f.writtenAmendmentRequestCompliantWithHg33)
  | .renewalReauthorizationArt365_7_8 =>
      match f.currentAuthorizationExpiryDay with
      | none =>
          { art365_366Result .needsEvidence with
            latestRenewalFilingDayArt365_7 := .pendingEvidence
            validityExtendedPendingRenewalArt365_8 := .pendingEvidence }
      | some expDay =>
          let latest := latestDayBefore expDay 60
          let ok := optAnd (f.renewalRequestSubmittedDay.map (fun day => decide (day ≤ latest)))
            f.renewalSubmittedInWriting
          { art365_366Result (complianceStatus ok) with
            latestRenewalFilingDayArt365_7 := .determined latest
            validityExtendedPendingRenewalArt365_8 := toBoolOut ok }
  | .pre2016TransitionalExtensionArt365_9 =>
      let cutoff := ymd 2016 1 1
      let issuedBefore : Option Bool := f.pre2016IssueDay.map (fun day => decide (day < cutoff))
      let pending : Art365_366LifecycleResult :=
        { art365_366Result .needsEvidence with
          validityStartDayHg32_2 := .pendingEvidence
          fiveYearExpiryDayArt365_2_9 := .pendingEvidence }
      match optAnd issuedBefore f.validOn2016Jan1 with
      | some false => art365_366Result .notCoveredByArt365_9
      | none => pending
      | some true =>
          match f.pre2016IssueDay, f.pre2016ValidityStartDay with
          | some issDay, some startDay =>
              let lastDay := fiveYearLastDay startDay
              if startDay < issDay || cutoff < startDay || lastDay < cutoff then
                art365_366Result .invalidInput
              else
                { art365_366Result .extendedByLawTo5YearsArt365_9 with
                  validityStartDayHg32_2 := .determined startDay
                  fiveYearExpiryDayArt365_2_9 := .determined lastDay }
          | _, _ => pending
  | .authorizationRefusalAndAppealArt366_1_3 =>
      { art365_366Result (complianceStatus f.refusalCommunicatedInWritingWithReasons) with
        refusalAppealForumArt366_3 :=
          if f.refusalCommunicatedInWritingWithReasons.isNone then .pendingEvidence
          else .mfCentralAppealsStructureArt366_3 }
  { res with missingFacts := if res.status == .needsEvidence then art365_366MissingFacts f else [] }

/-!
## 7. Non-Transferability of Tax Warehouse Authorization (`Art. 368(1), (2)`)
-/

inductive Art368TransferScenario where
  | attemptedTransferToAnotherPersonArt368_1
  | saleOfWarehousePremisesToNewOwnerArt368_2
  | unchangedNamedWarehousekeeperOperating
deriving DecidableEq, Repr

inductive Art368TransferStatus where
  | authorizationRemainsWithNamedHolder
  | transferProhibitedNewApplicationRequired
  | transferProhibitedNoWarehouseOperationIntended
  | needsEvidence
deriving DecidableEq, Repr

structure Art368TransferFacts where
  scenario : Art368TransferScenario
  newOwnerIntendsToOperateWarehouse : Option Bool
deriving DecidableEq, Repr

structure Art368TransferResult where
  status : Art368TransferStatus
  issuedExclusivelyToNamedWarehousekeeperArt368_1 : Art362BoolStatus
  authorizationTransferableArt368_1 : Art362BoolStatus
  transfersToNewOwnerOnPremisesSaleArt368_2 : Art362BoolStatus
  newOwnerMustFileAuthorizationApplicationArt368_2 : Art362BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 368(1)` and `Art. 368(2)`:
    - `(1)`: authorizations are issued exclusively to the named authorized warehousekeeper and are strictly
      non-transferable.
    - `(2)`: upon sale of the warehouse premises, the authorization never transfers to the new owner; the
      prospective new warehousekeeper must submit a new authorization application. A new owner or transferee who
      will not operate the warehouse has nothing to apply for. Non-transferability holds in every case. -/
def evalArt368AuthorizationNonTransferability (f : Art368TransferFacts) : Art368TransferResult :=
  match f.scenario with
  | .unchangedNamedWarehousekeeperOperating =>
      { status := .authorizationRemainsWithNamedHolder
        issuedExclusivelyToNamedWarehousekeeperArt368_1 := .yes
        authorizationTransferableArt368_1 := .no
        transfersToNewOwnerOnPremisesSaleArt368_2 := .no
        newOwnerMustFileAuthorizationApplicationArt368_2 := .no
        missingFacts := [] }
  | .attemptedTransferToAnotherPersonArt368_1
  | .saleOfWarehousePremisesToNewOwnerArt368_2 =>
      { status :=
          match f.newOwnerIntendsToOperateWarehouse with
          | some true => .transferProhibitedNewApplicationRequired
          | some false => .transferProhibitedNoWarehouseOperationIntended
          | none => .needsEvidence
        issuedExclusivelyToNamedWarehousekeeperArt368_1 := .yes
        authorizationTransferableArt368_1 := .no
        transfersToNewOwnerOnPremisesSaleArt368_2 := .no
        newOwnerMustFileAuthorizationApplicationArt368_2 := toBoolOut f.newOwnerIntendsToOperateWarehouse
        missingFacts :=
          if f.newOwnerIntendsToOperateWarehouse.isNone then
            [.inputFact "f_new_owner_intends_to_operate_warehouse" []]
          else [] }

/-!
## 8. Universal Kernel-Checked Statutory Invariants & Boundary Proofs
-/

/-- **Universal Theorem (`Art. 362(9)`)**: Any excisable goods under a customs suspension procedure or
    arrangement are excluded from Titlul VIII Section 9. -/
theorem art362_9_customs_suspension_excludes_section9 (f : Art362WarehouseRegimeFacts)
    (hSusp : f.underCustomsSuspensionProcedure = some true) :
    (evalArt362WarehouseRegimeAndRetail f).section9Applies = .no ∧
    (evalArt362WarehouseRegimeAndRetail f).status = .excludedCustomsSuspensionArt362_9 := by
  simp [evalArt362WarehouseRegimeAndRetail, art362Result, hSusp]

/-- **Universal Theorem (`Art. 362(2)(c)`)**: no operation makes a tax warehouse mandatory for electricity,
    natural gas, coal, lignite or coke, or leaves the question open once customs suspension is excluded. -/
theorem art362_2_c_network_energy_never_needs_warehouse (f : Art362WarehouseRegimeFacts)
    (hSusp : f.underCustomsSuspensionProcedure = some false)
    (hCat : f.productCategory = .electricityGasCoalLigniteCoke) :
    (evalArt362WarehouseRegimeAndRetail f).taxWarehouseRequiredArt362_1_8 ≠ .yes ∧
    (evalArt362WarehouseRegimeAndRetail f).taxWarehouseRequiredArt362_1_8 ≠ .pendingEvidence := by
  cases hOp : f.operationKind <;>
    simp [evalArt362WarehouseRegimeAndRetail, art362Result, hSusp, hCat, hOp]

/-- **Universal Theorem (`Art. 362(4)-(5)`)**: the two small-wine movements are never certified for another
    product. -/
theorem art362_4_5_small_wine_movements_need_small_producer_wine (f : Art362WarehouseRegimeFacts)
    (hSusp : f.underCustomsSuspensionProcedure = some false)
    (hOp : f.operationKind = .smallWineIntraEuSupplyFromRomaniaArt362_4 ∨
      f.operationKind = .receiptInRomaniaFromExemptEuSmallWineProducerArt362_5)
    (hCat : f.productCategory ≠ .smallIndependentStillWine) :
    (evalArt362WarehouseRegimeAndRetail f).status = .invalidInput := by
  rcases hOp with hOp | hOp <;>
    simp [evalArt362WarehouseRegimeAndRetail, art362Result, hSusp, hOp, hCat]

/-- **Universal Theorem (`Art. 364(1)(f)`)**: For any non-reserve warehouse applicant with positive ANAF
    tax arrears (`¬ (a < 0) ∧ a ≠ 0`), authorization under `Art. 364(1)` is ALWAYS disqualified. -/
theorem art364_1_positive_anaf_arrears_disqualifies (f : Art364ConditionsFacts) (a : Rat)
    (hNonRes : f.warehouseKind ≠ .stateOrMobilizationOrEmergencyReserveArt364_4)
    (hArr : f.anafTaxArrearsLeiArt364_1_f = some a)
    (hNotNeg : ¬ (a < 0)) (hNeZero : a ≠ 0) :
    (evalArt364AuthorizationConditions f).status = .disqualifiedByArt364_1Condition ∧
    (evalArt364AuthorizationConditions f).authorizationEligibleArt364_1 = .no := by
  have hKindBeq : (f.warehouseKind == .stateOrMobilizationOrEmergencyReserveArt364_4) = false :=
    beq_false_of_ne hNonRes
  have hOptAndFalse : ∀ x : Option Bool, optAnd x (some false) = some false := by
    intro x
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  unfold evalArt364AuthorizationConditions
  simp [hArr, hNotNeg, hNeZero, hKindBeq, hOptAndFalse]

/-- **Universal Theorem (`Art. 364(1)(e)`)**: an administrator's conviction or deferred sentence disqualifies a
    legal person outside the reserve regime, whatever the other facts are. -/
theorem art364_1_e_administrator_conviction_disqualifies (f : Art364ConditionsFacts)
    (hNonRes : f.warehouseKind ≠ .stateOrMobilizationOrEmergencyReserveArt364_4)
    (hForm : f.applicantLegalForm = .legalPersonArt364_1_e)
    (hConv : f.anyAdministratorConvictedOrSentenceDeferredArt364_1_e = some true)
    (hArrears : ∀ a, f.anafTaxArrearsLeiArt364_1_f = some a → ¬ (a < 0)) :
    (evalArt364AuthorizationConditions f).authorizationEligibleArt364_1 = .no := by
  have hKindBeq : (f.warehouseKind == .stateOrMobilizationOrEmergencyReserveArt364_4) = false :=
    beq_false_of_ne hNonRes
  have hRight : ∀ x : Option Bool, optAnd x (some false) = some false := by
    intro x
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  have hLeft : ∀ x : Option Bool, optAnd (some false) x = some false := by
    intro x
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  unfold evalArt364AuthorizationConditions
  cases hA : f.anafTaxArrearsLeiArt364_1_f with
  | none => simp [hKindBeq, hForm, hConv, hRight, hLeft]
  | some a => simp [hArrears a hA, hKindBeq, hForm, hConv, hRight, hLeft]

/-- **Universal Theorem (`Art. 365(6)`)**: For ALL tax warehouse authorization procedures, tacit approval
    NEVER applies. -/
theorem art365_6_tacit_approval_never_applies (f : Art365_366LifecycleFacts) :
    (evalArt365And366IssuanceAmendmentRenewalAndRefusal f).tacitApprovalAppliesArt365_6 = .no := by
  unfold evalArt365And366IssuanceAmendmentRenewalAndRefusal
  repeat' (first | rfl | split | dsimp only)

/-- **Universal Theorem (`Art. 365(7)-(8)`)**: for ANY expiry and filing dates, a written renewal is compliant
    and extends validity exactly when 60 full days separate the two dates. -/
theorem art365_7_8_renewal_needs_sixty_full_days (f : Art365_366LifecycleFacts) (expDay reqDay : Day)
    (hOp : f.operationKind = .renewalReauthorizationArt365_7_8)
    (hExp : f.currentAuthorizationExpiryDay = some expDay)
    (hReq : f.renewalRequestSubmittedDay = some reqDay)
    (hWritten : f.renewalSubmittedInWriting = some true) :
    (evalArt365And366IssuanceAmendmentRenewalAndRefusal f).validityExtendedPendingRenewalArt365_8 =
      (if reqDay + 61 ≤ expDay then .yes else .no) := by
  have hIff : (reqDay ≤ latestDayBefore expDay 60) ↔ (reqDay + 61 ≤ expDay) := by
    show reqDay ≤ expDay - ((60 : Nat) : Int) - 1 ↔ _
    unfold Day at *
    omega
  by_cases h : reqDay + 61 ≤ expDay <;>
    simp [evalArt365And366IssuanceAmendmentRenewalAndRefusal, hOp, hExp, hReq, hWritten, hIff, h, optAnd, toBoolOut]

/-- **Universal Theorem (`Art. 368(1)-(2)`)**: Tax warehouse authorizations are NEVER transferable in any
    scenario, and never transfer to a new owner upon sale of premises. -/
theorem art368_authorization_never_transferable (f : Art368TransferFacts) :
    (evalArt368AuthorizationNonTransferability f).authorizationTransferableArt368_1 = .no ∧
    (evalArt368AuthorizationNonTransferability f).transfersToNewOwnerOnPremisesSaleArt368_2 = .no := by
  cases f with
  | mk scen intend => cases scen <;> simp [evalArt368AuthorizationNonTransferability]

/-- **Universal Theorem (`Art. 368(2)`)**: the outcome announces a new application exactly when the filing row
    requires one. -/
theorem art368_2_outcome_agrees_with_filing_duty (f : Art368TransferFacts) :
    (evalArt368AuthorizationNonTransferability f).status = .transferProhibitedNewApplicationRequired ↔
    (evalArt368AuthorizationNonTransferability f).newOwnerMustFileAuthorizationApplicationArt368_2 = .yes := by
  rcases f with ⟨scen, _ | _ | _⟩ <;> cases scen <;>
    simp [evalArt368AuthorizationNonTransferability, toBoolOut]

private def retailFacts (product : Art362ProductCategory) (claimed : Art362RetailExceptionKind)
    (exclusive : Option Bool) : Art362WarehouseRegimeFacts :=
  { underCustomsSuspensionProcedure := some false
    productCategory := product
    operationKind := .retailSaleInsideWarehouse
    exciseCollectedAndProved := none
    excisePaidCoversMixtureExciseHg21_4 := none
    consumedOnlyBySelfFamilyOrGuestsNoSale := none
    smallWineProducerRegisteredArt362_3 := none
    eu2018_273NoticeAndDocumentCompliantArt362_4_5 := none
    retailException := claimed
    warehouseExclusiveForWineOrBeerProduction := exclusive }

/-- **Boundary Proofs (`Art. 362`)**: letter `(d)` covers bottled wine in an exclusive wine warehouse; letter
    `(a)` cannot cover wine; untaxed holding outside a warehouse triggers excise; production outside a warehouse
    stays prohibited after collection, without a second payment duty; `HG pct. 21(4)` permits duty-paid mixing. -/
theorem art362_statutory_boundaries :
    let wineCellar := evalArt362WarehouseRegimeAndRetail (retailFacts .standardHarmonizedAlcoholTobaccoOrEnergy
      .bottledWineFromExclusiveWineProductionWarehouseArt362_6_d (some true))
    let wineAsFuel := evalArt362WarehouseRegimeAndRetail (retailFacts .smallIndependentStillWine
      .energySupplyToAircraftOrShipsArt362_6_a (some true))
    let goods := retailFacts .standardHarmonizedAlcoholTobaccoOrEnergy .none none
    let untaxedHolding := evalArt362WarehouseRegimeAndRetail
      { goods with operationKind := .holdingOrStorageOutsideWarehouse, exciseCollectedAndProved := some false }
    let taxedProduction := evalArt362WarehouseRegimeAndRetail
      { goods with operationKind := .productionOrProcessingOutsideWarehouse, exciseCollectedAndProved := some true }
    let dutyPaidMix := evalArt362WarehouseRegimeAndRetail
      { goods with
        operationKind := .mixingDutyPaidProductsOutsideWarehouseHg21_4
        exciseCollectedAndProved := some true
        excisePaidCoversMixtureExciseHg21_4 := some true }
    wineCellar.status = .permittedCompliant ∧
    wineCellar.retailSalePermittedArt362_6 = .yes ∧
    wineAsFuel.status = .prohibitedRetailInWarehouseArt362_6 ∧
    untaxedHolding.status = .prohibitedOutsideWarehouseArt362_7_8 ∧
    untaxedHolding.excisePaymentTriggeredArt362_7 = .yes ∧
    taxedProduction.status = .prohibitedOutsideWarehouseArt362_7_8 ∧
    taxedProduction.excisePaymentTriggeredArt362_7 = .no ∧
    dutyPaidMix.status = .permittedCompliant := by
  decide +kernel

private def associationFacts (representative : Option Bool) : Art363ApplicationFacts :=
  { applicantStructure := .cooperatingSmallProducersWithAssociationArt363_3_1
    numberOfLocations := 2
    isProductionActivity := none
    hgRequiredInfoAndDocsAttached := some true
    procedureManualAttachedIfProduction := some true
    expressMultiWarehouseIntentDeclared := none
    documentsAttachedForEachLocation := none
    designatedRepresentativeFilesSingleApp := representative
    cooperationDisclosedWithPartnerIds := some true
    associationConstitutiveDocsAttached := some true
    eachCooperatingProducerFilesSeparately := none }

/-- **Boundary Proofs (`Art. 363`)**: the `(3^1)` single application depends on the designated representative, and
    a single-warehouse applicant has exactly one location. -/
theorem art363_statutory_boundaries :
    let filed := evalArt363WarehouseApplicationMode (associationFacts (some true))
    let notFiled := evalArt363WarehouseApplicationMode (associationFacts (some false))
    let fiveSites := evalArt363WarehouseApplicationMode
      { associationFacts none with
        applicantStructure := .singleWarehouseApplicantArt363_1_2
        numberOfLocations := 5 }
    filed.status = .applicationStructureCompliant ∧
    filed.singleApplicationPermitted = .yes ∧
    filed.warehouseRulesExtendToAllAssociationMembersAndSites = .yes ∧
    notFiled.status = .applicationStructureNonCompliant ∧
    notFiled.singleApplicationPermitted = .no ∧
    fiveSites.status = .invalidInput := by
  decide +kernel

private def lifecycleFacts (stage : Art365_366OperationKind) : Art365_366LifecycleFacts :=
  { operationKind := stage
    completeDossierSubmittedDay := none
    authorizationApprovalDay := none
    allMandatoryArt365_2ElementsIncluded := none
    priorNoticeAndReasonsGivenBeforeExOfficioAmendment := none
    writtenAmendmentRequestCompliantWithHg33 := none
    currentAuthorizationExpiryDay := none
    renewalRequestSubmittedDay := none
    renewalSubmittedInWriting := none
    pre2016IssueDay := none
    pre2016ValidityStartDay := none
    validOn2016Jan1 := none
    refusalCommunicatedInWritingWithReasons := none }

private def issuanceFacts (approval : Day) (complete : Bool) : Art365_366LifecycleFacts :=
  { lifecycleFacts .initialIssuanceArt365_1_2_6 with
    completeDossierSubmittedDay := some (ymd 2026 5 1)
    authorizationApprovalDay := some approval
    allMandatoryArt365_2ElementsIncluded := some complete }

/-- **Boundary Proofs (`Art. 365(1)-(2)`)**: a dossier complete on 2026-05-01 allows approval through 2026-07-01
    and not on 2026-07-02; validity from 2026-07-01 ends on 2031-06-30; missing elements yield no dates. -/
theorem art365_1_2_issuance_boundaries :
    let early := evalArt365And366IssuanceAmendmentRenewalAndRefusal (issuanceFacts (ymd 2026 6 18) true)
    let lastDay := evalArt365And366IssuanceAmendmentRenewalAndRefusal (issuanceFacts (ymd 2026 7 1) true)
    let late := evalArt365And366IssuanceAmendmentRenewalAndRefusal (issuanceFacts (ymd 2026 7 2) true)
    let incomplete := evalArt365And366IssuanceAmendmentRenewalAndRefusal (issuanceFacts (ymd 2026 6 18) false)
    early.issuanceDeadline60DaysArt365_1 = .determined (ymd 2026 7 1) ∧
    early.validityStartDayHg32_2 = .determined (ymd 2026 7 1) ∧
    early.fiveYearExpiryDayArt365_2_9 = .determined (ymd 2031 6 30) ∧
    lastDay.status = .compliantOrValid ∧
    late.status = .proceduralOrDeadlineBreach ∧
    late.validityStartDayHg32_2 = .determined (ymd 2026 8 1) ∧
    incomplete.status = .proceduralOrDeadlineBreach ∧
    incomplete.fiveYearExpiryDayArt365_2_9 = .notApplicable := by
  decide +kernel

private def pre2016Facts (issue start : Day) : Art365_366LifecycleFacts :=
  { lifecycleFacts .pre2016TransitionalExtensionArt365_9 with
    pre2016IssueDay := some issue
    pre2016ValidityStartDay := some start
    validOn2016Jan1 := some true }

/-- **Boundary Proofs (`Art. 365(9)`)**: the extension runs from the validity start, not the issue date. A
    5-year period ending before 2016-01-01 is contradictory, and an authorization issued in 2016 is not covered
    even when its validity on that day is unknown. -/
theorem art365_9_pre2016_boundaries :
    let covered := evalArt365And366IssuanceAmendmentRenewalAndRefusal (pre2016Facts (ymd 2014 5 20) (ymd 2014 6 1))
    let endsOnCutoff := evalArt365And366IssuanceAmendmentRenewalAndRefusal
      (pre2016Facts (ymd 2011 1 2) (ymd 2011 1 2))
    let endsOnEve := evalArt365And366IssuanceAmendmentRenewalAndRefusal (pre2016Facts (ymd 2011 1 1) (ymd 2011 1 1))
    let leapStart := evalArt365And366IssuanceAmendmentRenewalAndRefusal
      (pre2016Facts (ymd 2012 2 29) (ymd 2012 2 29))
    let issuedIn2016 := evalArt365And366IssuanceAmendmentRenewalAndRefusal
      { lifecycleFacts .pre2016TransitionalExtensionArt365_9 with pre2016IssueDay := some (ymd 2016 6 1) }
    covered.status = .extendedByLawTo5YearsArt365_9 ∧
    covered.fiveYearExpiryDayArt365_2_9 = .determined (ymd 2019 5 31) ∧
    endsOnCutoff.fiveYearExpiryDayArt365_2_9 = .determined (ymd 2016 1 1) ∧
    endsOnEve.status = .invalidInput ∧
    leapStart.fiveYearExpiryDayArt365_2_9 = .determined (ymd 2017 2 28) ∧
    issuedIn2016.status = .notCoveredByArt365_9 := by
  decide +kernel

theorem art362_368_missing_facts_branches :
    (evalArt368AuthorizationNonTransferability {
      scenario := .saleOfWarehousePremisesToNewOwnerArt368_2
      newOwnerIntendsToOperateWarehouse := none
    }).missingFacts = [.inputFact "f_new_owner_intends_to_operate_warehouse" []] := by
  decide +kernel

end RoFiscal.Articles.Art362_368
