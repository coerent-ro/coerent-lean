-- ABOUTME: Specifies Romanian Title IX relief by statutory letter, fiscal period, property portion and council decision.
-- ABOUTME: Checks the December 2026 Fiscal Code corpus and four official amendment and court documents in the Lean kernel.
import RoFiscal.Core.Time
import RoFiscal.Generated.CF.T10
import RoFiscal.BatchC.Provenance

namespace RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra
open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.BatchC.Provenance

/-- The first 51 entries are the entire active Lane I manifest. Additional pins support
    age, vehicle rates, surcharges, special taxes, indexation and the land declaration ruling. -/
def citations : List Cite := [
  ⟨45600, 100, 0x2b5201a3ae53bec00feda680293540e226a27a6036ba11f2bd30a0b8be861a45⟩,
  ⟨45600, 200, 0x712478191f7a0c4286afe23c1ac965b461814f731874853e278bdafd88bec4a3⟩,
  ⟨45600, 204, 0x0f4074e2f32c2a886ef66d0bfde53220ba6daa52ea550972592d2d61e7521a96⟩,
  ⟨45600, 205, 0x50dafbfd04601823c68798bd5be225fef4994dcf93f902259d8d7d250a0a09e0⟩,
  ⟨45600, 206, 0x2872669d8b09a096a4edf165e833250ec3872daf418369606c4acfe18d651d49⟩,
  ⟨45600, 207, 0x78b906da1865acf577810f3e7f147ac096a14b1ba787c64ae1e03213e861233b⟩,
  ⟨45600, 208, 0xe232915b3b3a7bc202397388d1ad4ca6e5ec6a0502511f27f4eb640c7ad99b22⟩,
  ⟨45600, 300, 0x6b1aa61a5a31f07cb3c557e407a868c453df0b1ac323373446b65617e2a6c79e⟩,
  ⟨45600, 400, 0x8de3955db1babbc842e0e8180f7ff9791f27ac976a99d45870db88b048a9ffc8⟩,
  ⟨45600, 500, 0x0deb3bb259644267eb19e56b1d58a1c0704472ded48bb433a77f73e4bb91b758⟩,
  ⟨46400, 100, 0xeefbcade40567f2cbf38c1eacef8fabb9a0747cdbcf51f20aa2a4f77e52cb8a8⟩,
  ⟨46400, 200, 0xb07440b179d25113be380baf98bacb9e37f2953719bbf5a77d127c35e2f10591⟩,
  ⟨46400, 204, 0xac9335d2594ffe597284ad18a7abb2faa395be9a860e94aca3a4e78a2013e9b5⟩,
  ⟨46400, 205, 0x2e2231c8841bd977de4aaee963169fed97e546de7b0fd384f7e3872770124c18⟩,
  ⟨46400, 206, 0x8a9ece87f15e616b4b992e2f86490e525335081d2dd2659a357cb807c0d57659⟩,
  ⟨46400, 207, 0x8268bbfb104a646f516af60974a05ff03484a8c6bdc458116bf1c2c139902e28⟩,
  ⟨46400, 208, 0x1307893b640971b680d5eac64568a04d5547783b04c16284096da1a304b97946⟩,
  ⟨46400, 300, 0xcc888fc49a336e83053b1bb14f64f8ba254539dfb137be988155933ea56a84f9⟩,
  ⟨46400, 500, 0xc4eab1c433e679634048f5151ecb1aef1b85db431625c5e9d18531fd51f8c96c⟩,
  ⟨46900, 100, 0x014ea364b5eb37780e49bcae2a26a5415989b4ad8c0d31af4f386349a31cfb0f⟩,
  ⟨46900, 200, 0x9811ac964d01eb605b5e7e66e893b60253011d87f258a2beeea908bace8b284c⟩,
  ⟨46900, 201, 0x13f93b5956c0fa1c933de9db1fd5316b1ee4ae38850c98077042e333392a315a⟩,
  ⟨46900, 202, 0x0d91420579763c0e681e8503f3c128ddef6c65d50f1ad27484fe98d9b5adccd6⟩,
  ⟨46900, 203, 0x2c1758cc940a0e83482d10ad4a93082858e66940025da511fde05c30343c1dc8⟩,
  ⟨46900, 300, 0x087d6a0b468e2ec8db62a01fd143978a4f144eab2746b29f3ff268381667f965⟩,
  ⟨46900, 800, 0xc6e5814007f50d933e43dfb696a265a5b5218cc66c774baf28375e83cabbbaa9⟩,
  ⟨47600, 100, 0x9198ab2254d5e929ecd53a30928588fe587af4269ca7e97f5fac498e40801460⟩,
  ⟨47600, 200, 0x0d0767e3f2b9e99f3d11b0a1ef7586dd75b77b485d6d942c9ca993670f52ebc6⟩,
  ⟨48500, 100, 0x9576191c3144153b682427388d07592b3aff643b8ddba1a67eac9a33153e8387⟩,
  ⟨48500, 200, 0xc383f610880a42f682415b37d40831112bbaa80388459b3bce3e00ed103e39db⟩,
  ⟨49300, 100, 0x8cb9583af0b0acce13b236fcd9918c201c1cb07343a642f357c17c250edef5ed⟩,
  ⟨49300, 200, 0xe0d30bb9d88e85bbda60ed74088a67bcde5f0e1375ef6a717a1556c41e61e5f1⟩,
  ⟨49300, 300, 0xcfdfa78ebed6d15fdd54758408a3b96e75757e65ab543e9f40a160968f96faa0⟩,
  ⟨49300, 400, 0xd6d95b7f41f03db104f34c942f4294010ccf7829c55505650a319973bf2e891a⟩,
  ⟨49300, 401, 0xe94ed550d3fb6c874cd6edd8196ab6a74c7d9da6cab01b5676230790a98995a1⟩,
  ⟨49300, 500, 0x44d830edecdb71a28b67cb319a7dcb12f075093ec64afac4d6a5b1eb7877960e⟩,
  ⟨49300, 600, 0xbee43782639e22110cae969ef6b0c6f56a6c9b0b797e811342c2439bc3f44378⟩,
  ⟨49300, 700, 0xb3c4a8d2edf1f32ab943d13ba336b65e41a9b7435fd22a46a0ed5760d5bd661c⟩,
  ⟨49300, 800, 0x2d6a9ef5203a134da4c713428cf54b9cb0290fe3524d835247236054ceb65b3d⟩,
  ⟨49400, 100, 0x90d995eee60bbdc139043a6f2deaa72493a7613b073a4d796e4b67124e45220e⟩,
  ⟨49400, 200, 0x926e1eb9c70f2dea5917f77c5b618ce6266b77eef886de756b4ca41e1cde330e⟩,
  ⟨49400, 300, 0x750b44ef3ed36b88ef9781227cbab1487b5af7712d3cccd2543eace7fb20706b⟩,
  ⟨49400, 400, 0xb6d946e1732db4f3f1ec5f224277562aea3cf4c02ef3e0f6132e0b75105d4cf8⟩,
  ⟨49400, 500, 0xc05ea01ad7dc9491ca6a7cdcae3735455734d66b8739a553a4ab8d47a0363a6f⟩,
  ⟨49400, 600, 0x6e2afd9f552f3d989725d8d01ee352e1efc4b263384fadd56afd2cbf47fc4df6⟩,
  ⟨49400, 700, 0xc5b6e34a9122bee0e8d1205937f5153f4bfacee21af8e69de2d22e33bfdecda7⟩,
  ⟨49400, 800, 0x7a264ddc4c673dcc4c06d36754bf7effab6dad1756269e2abff211c3621d6cbf⟩,
  ⟨49400, 900, 0x31db9d0df60db51c1f72d23ad20ffb03afa96486b90b1ee5fa71c6a99e93c5f7⟩,
  ⟨49400, 1000, 0x8eccec13a0581e487150e3cff5a9c9aed885933684d9e7990ea23ff1606a34ca⟩,
  ⟨49400, 1200, 0x2949c2bab37c291750a65884be306d162cbc27178703005e9b7ee11b180814a7⟩,
  ⟨49500, 0, 0x749b9f86efd30139b801008c23b32b9cbb863508a73dcb48371e01d5e207218c⟩,
  ⟨48900, 100, 0xc98f787b6e2fd5acf26b96a27af5a96539a07288c5b82ce4d232f8ee40ed8ed9⟩,
  ⟨48900, 200, 0xe0b5277cf343c796d52669d7b264b364042b7116569ed52b12512f3cddd9b96e⟩,
  ⟨48900, 300, 0x3987120feaac9aae715eed6cec827f98a82189400ef374be6c21ab196374f4d1⟩,
  ⟨48900, 400, 0x1ad98d25a4a77d180425a492dba8b8df23f752972c378e927f673a69ac2361a5⟩,
  ⟨48900, 500, 0x481467406ab724f433de38f159813cff82a7574c617af2e6c85baefc251ada80⟩,
  ⟨48900, 600, 0x779e2ac0dba2796064c8dd05a960becb8b43c344714a3f80d3575ca8c23a8342⟩,
  ⟨48900, 700, 0x20e94685dc214c228b7fb5cee7ee4a0f72245abeeb4a361506739f3d26f5038a⟩,
  ⟨48900, 800, 0xaaeb1c2eda9188cdc60a5d7b4a55b0825bbb1a9f5b65904d64d4e6b02a52be23⟩,
  ⟨48901, 100, 0xfda7253d3b43f511c6d0621b29c838e9d324d91b702e4129716384e435e15eca⟩,
  ⟨48901, 200, 0x8abc93ba4a6b9285d51940541f7fe714ced3edb58e71696c15c59230f7113bee⟩,
  ⟨48901, 300, 0x10f5e5db281a264e1f0a32dde08fea844324336e02572875a7daabddf9b663f0⟩,
  ⟨48901, 400, 0x8c42bf488af87a0654fe23dccd29b25a381ee64fd4b341af89e9f6a34abef527⟩,
  ⟨45700, 601, 0x78cd2e450a4ec535099851312f8d2a4b4d14a3d8966cabebec65c5458b64c607⟩,
  ⟨45700, 602, 0xa7993e7ee8c1d6235a5e0fa469f93d4ce10dc34d107bc11c37798dd9dca06f62⟩,
  ⟨47000, 300, 0x5ba773ad6a34500b1c18632d73a69c518422c563ba892f4b56907a5f8de2e1e3⟩,
  ⟨47000, 301, 0x26acd88aa2bf64a7d24c8cb69ba2f2f43874a4edf92899949bed51fa171d6f67⟩,
  ⟨46300, 100, 0xfca12b3a48585683688c7d80cd803fa29b7dd1d7cd310bbe0fca37e8cf3bd9d0⟩,
  ⟨46300, 300, 0xc3b4bfa147892dcd263ba0a3ae0e62a3ada26622ee540c4ddcd6344c0bbe3862⟩,
  ⟨46600, 100, 0xd00e990cb3f964700214c0bee1c88c17ef3bb82d0c8fd6fb72db1487ce69426a⟩,
  ⟨46600, 200, 0x765702c357258ac6aefc838b109ef2c6dd2b0fc75f6c9e101c1f5e4158703142⟩,
  ⟨46600, 300, 0x6f69f3d67705b9dcaf0dc85d818d38e2478669191e989a5c594550720a915bc5⟩,
  ⟨46600, 600, 0x0ed8dff39a4582185511b3aa7a79655275bfcbb066903d122f100eb3e597a140⟩,
  ⟨46600, 700, 0x8c2e9dfd728ae36c4c3b007205c8a0a4a844fc46c229010adc06965a88d11988⟩,
  ⟨46600, 800, 0x51494736b7dfe44e0451009df8ade92b731543c99e920f6cdf2759969e29033b⟩,
  ⟨46600, 900, 0x2b8d874c1d600226cf35d73f7a8321880b14f1b27ca53f96f88c9bb7aea8a6f4⟩,
  ⟨46600, 1100, 0x5d7ec3adbbc8826fd4457dfc87c12281bb2ab4554488271c81cb8060de0b5076⟩,
  ⟨46600, 1200, 0x594dfc62ead20234a3b689a40a4d4d12116e5d9d3e1bbea2cc3fc527c45a0803⟩,
  ⟨49100, 100, 0x1d3a142ef557524509ee5e8e9903dc7337f7e3ee2272503fd0d039972f761aaa⟩,
  ⟨48400, 100, 0x4f17349cf79004104f5a44669394b91f96b8123e95dbce5d7b93db9281b9d637⟩]

def fresh (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T10.tree.find c.art with
  | none => false
  | some a => !a.repealed && (if c.para == 0 then a.textSha == c.textSha else
      match a.paras.find c.para with
      | none => false
      | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha)

theorem all_pins_fresh : citations.length = 80 ∧ citations.all fresh = true ∧
    citations.all (fun c => !fresh {c with textSha := c.textSha ^^^ 1}) = true := by decide +kernel

/-- Raw-file fingerprints, as distinct from the normalized paragraph digests above. -/
def pinnedDocument (act doc : String) (digest : Nat) : Bool :=
  match findBatchCSuppActPin act with
  | some p => p.docId == doc && p.rawSha256 == digest
  | none => false

theorem official_documents :
    pinnedDocument "oug_9_2026" "307948" 0x2c7bb638a138061f9f47433d67012d79321fa8655b5dbee2c86177cfb96c0f96 = true ∧
    pinnedDocument "oug_26_2026" "309612" 0xe7f030b0c2c253dff432c8f44740914c2cc9f870938efffa7a30d876c04f4739 = true ∧
    pinnedDocument "iccj_hp_67_2026" "312274" 0x9e536b5e666ab9a5232a3f132868a68d711121cd0c26315dbaf209544c2ef981 = true ∧
    pinnedDocument "iccj_hp_94_2026" "316446" 0x46dd7c600f9f1413681bc7ec56e9e9c0c6518e2835cb0c308d2e73b47c649a59 = true := by decide +kernel

inductive Assessment (α : Type) where
  | value (result : α)
  | missingEvidence
  | unresolvedReference
  | inconsistent
  | outsidePeriod
deriving Repr, DecidableEq

structure CivilDate where
  year : Nat
  month : Nat
  day : Nat
  valid : validDate year month day = true
deriving Repr

def CivilDate.serial (d : CivilDate) : Day := ymd d.year d.month d.day

/-- One claim concerns one room, area, ownership portion, vehicle or document.
    Predicates describe evidenced circumstances on that portion, including the statutory
    definitions in the quoted letter. Unknown evidence is distinct from a negative fact. -/
inductive Fact where
  | academyOrItsSoleFounderFoundation
  | acceptedEnergyAuditMeasures
  | accreditedOrProvisionallyAuthorisedSchool
  | actualAgriculturalUse
  | agriculturalVehicle
  | appurtenantToBeneficiaryDomicile
  | appurtenantToNonprofitBuilding
  | appurtenantToRestitutedBuilding
  | appurtenantToSocialServiceBuilding
  | beneficiaryOrSpousePortion
  | builtUpFootprintOfListedMonument
  | businessIncubatorUse
  | cadastralUseApproval
  | cemeteryOrCrematoriumLand
  | certifiedOwnWastewaterSystem
  | classifiedMuseumOrMemorialHouse
  | concessionMotorwayOrRailway
  | conformsToUrbanPlan
  | continuingPublicPurpose
  | councilClassification
  | counterpartyPublicLaw
  | dealerOrLessor
  | defenceProductionCapacity
  | domicileOfBeneficiary
  | economic
  | educationOrYouthMinistryCoordinated
  | exclusivelyFreeSpecialisedSocialCareBeneficiary
  | exclusivelyFreeSpecialisedSocialCareOrganisationVehicle
  | exclusivelyNonprofit
  | facadeRestorationProject
  | familyMedicineUse
  | finalReceptionReport
  | floodWaterHydrometeorologicalResourceOrProtectionLand
  | funeraryBuildingInCemeteryOrCrematorium
  | grantedByPublicBody
  | grantedToStateFundedPublicInstitution
  | healthSectorIncome
  | hydrotechnicalNavigationPortOrImprovementLand
  | improvementOfStatePublicTransportInfrastructure
  | individualDomiciledHG323
  | individualDomiciledHG395
  | individualOwner
  | industrialOrScienceTechnologyPark
  | integralToBridgeViaductAqueductDikeDamOrTunnel
  | intermunicipalDevelopmentAssociationHolds
  | landAppurtenantToNewInvestmentBuilding
  | law168Art2cFOrJ
  | law168Art2cThroughFOrJ
  | law350RegenerationZone
  | law422MonumentConservationWorks
  | lawfulFamilyMedicineOffice
  | legalPersonOwns
  | taxpayerLegalPerson
  | legalRepresentativeOfSuchMinor
  | leisure
  | listedMonument
  | manufacturingStorageOrLogistics
  | merchandiseInventory
  | nationalCountyOrLocalPublicInterestWorks
  | naturalDisaster
  | naturalDisasterDamage
  | newInvestmentBuilding
  | nonprofitOrganisation
  | nonprofitOwnsBuilding
  | nonprofitUsesBuildingFree
  | notarialApostilleArchiveOrNationalRegistry
  | nursery
  | ongoingLocallyCoordinatedRegeneration
  | operatesThatStructure
  | operatorOwns
  | otherEconomic
  | outsideLocality
  | ownInstitutionActivity
  | ownUse
  | owned
  | ownedOrCoowned
  | ownerFunded
  | ownerFundedLandBookRegistration
  | ownerFundsAtLeastPart
  | ownerFundsProtectionZoneWorks
  | ownerUsesForSport
  | parishHouseOfRecognisedBody
  | passengerRiverVesselBoatOrSkiff
  | persecutionArt1
  | preservesMonumentIntegrityOrSetting
  | privateHealthUnit
  | protectedNonMonumentInProtectedZone
  | publicHealthUnit
  | publicInstitutionBeneficiary
  | publicInstitutionVehicle
  | publicPassengerService
  | publicRailOrMetroInfrastructure
  | publicTransportFare
  | publicUtilityMinorityOrganisation
  | qualifyingStateAidOrDeMinimisScheme
  | qualifyingTestamentaryFoundationBeneficiary
  | qualifyingTestamentaryFoundationOwns
  | receivedForFreeUse
  | recognisedReligiousBodyOwns
  | recognisedReligiousPlace
  | residential
  | restitutionLaw10Art16
  | restitutionOug83Art1_5
  | restitutionOug94Art1_10
  | restoredFacadeUnderLaw422
  | runwayOrRunwaySafetyZone
  | secondHand
  | seismicWorksUnderOg20
  | selectedSingleVehicle
  | severeOrPronouncedOrInvalidityI
  | socialServicesByNgoOrSocialEnterpriseProvider
  | solarElectricityInstallation
  | stateAidCompliant
  | stateOrMunicipalDomain
  | statePrivateDomain
  | statutoryHistoricalVehicle
  | statutoryRoadOrRoadSafetyZone
  | subsoilExploitation
  | surfaceUseUnaffected
  | transportsResidentsOfDeltaBrailaOrBaltaIalomitei
  | tuitionMealsOrStudentHousing
  | urbanOrSuburban
  | warVeteranOrQualifyingWidow
  | waterWorksPortsCanalsOrFloodDefenceBuilding
  | worshipOrAnnex
deriving Repr, DecidableEq

inductive Ground where
  | building1a
  | building1b
  | building1c
  | building1d
  | building1e
  | building1f
  | building1g
  | building1h
  | building1i
  | building1j
  | building1k
  | building1l
  | building1m
  | building1n
  | building1o
  | building1p
  | building1q
  | building1r
  | building2a
  | building2c
  | building2d
  | building2e
  | building2f
  | building2g
  | building2h
  | building2j
  | building2k
  | building2l
  | building2m
  | building2n
  | building2o
  | building2r
  | building2s
  | building2Scomma
  | land1a
  | land1b
  | land1c
  | land1d
  | land1e
  | land1f
  | land1g
  | land1h
  | land1i
  | land1j
  | land1k
  | land1l
  | land1m
  | land1n
  | land1o
  | land1p
  | land1q
  | land1r
  | land1s
  | land2a
  | land2b
  | land2c
  | land2e
  | land2f
  | land2g
  | land2i
  | land2j
  | land2k
  | land2m
  | vehicle1a
  | vehicle1b
  | vehicle1c
  | vehicle1d
  | vehicle1e
  | vehicle1f
  | vehicle2a
  | vehicle2b
  | vehicle2c
  | vehicle2d
  | permit1a
  | permit1b
  | permit1c
  | permit1d
  | permit1e
  | permit1f
  | permit1g
  | permit1h
  | permit1i
  | permit1j
  | permit1k
  | permit2a
  | permit2b
  | permit2c
  | permit2d
  | special1a
  | special1b
  | special1c
  | special1d
  | special1e
  | special1f
  | special2a
  | special2b
deriving Repr, DecidableEq

structure CitationLetter where
  article : Nat
  paragraph : Nat
  letter : String
deriving Repr, DecidableEq

def Ground.reference : Ground → CitationLetter
  | .building1a => ⟨456, 1, "a"⟩
  | .building1b => ⟨456, 1, "b"⟩
  | .building1c => ⟨456, 1, "c"⟩
  | .building1d => ⟨456, 1, "d"⟩
  | .building1e => ⟨456, 1, "e"⟩
  | .building1f => ⟨456, 1, "f"⟩
  | .building1g => ⟨456, 1, "g"⟩
  | .building1h => ⟨456, 1, "h"⟩
  | .building1i => ⟨456, 1, "i"⟩
  | .building1j => ⟨456, 1, "j"⟩
  | .building1k => ⟨456, 1, "k"⟩
  | .building1l => ⟨456, 1, "l"⟩
  | .building1m => ⟨456, 1, "m"⟩
  | .building1n => ⟨456, 1, "n"⟩
  | .building1o => ⟨456, 1, "o"⟩
  | .building1p => ⟨456, 1, "p"⟩
  | .building1q => ⟨456, 1, "q"⟩
  | .building1r => ⟨456, 1, "r"⟩
  | .building2a => ⟨456, 2, "a"⟩
  | .building2c => ⟨456, 2, "c"⟩
  | .building2d => ⟨456, 2, "d"⟩
  | .building2e => ⟨456, 2, "e"⟩
  | .building2f => ⟨456, 2, "f"⟩
  | .building2g => ⟨456, 2, "g"⟩
  | .building2h => ⟨456, 2, "h"⟩
  | .building2j => ⟨456, 2, "j"⟩
  | .building2k => ⟨456, 2, "k"⟩
  | .building2l => ⟨456, 2, "l"⟩
  | .building2m => ⟨456, 2, "m"⟩
  | .building2n => ⟨456, 2, "n"⟩
  | .building2o => ⟨456, 2, "o"⟩
  | .building2r => ⟨456, 2, "r"⟩
  | .building2s => ⟨456, 2, "s"⟩
  | .building2Scomma => ⟨456, 2, "ș"⟩
  | .land1a => ⟨464, 1, "a"⟩
  | .land1b => ⟨464, 1, "b"⟩
  | .land1c => ⟨464, 1, "c"⟩
  | .land1d => ⟨464, 1, "d"⟩
  | .land1e => ⟨464, 1, "e"⟩
  | .land1f => ⟨464, 1, "f"⟩
  | .land1g => ⟨464, 1, "g"⟩
  | .land1h => ⟨464, 1, "h"⟩
  | .land1i => ⟨464, 1, "i"⟩
  | .land1j => ⟨464, 1, "j"⟩
  | .land1k => ⟨464, 1, "k"⟩
  | .land1l => ⟨464, 1, "l"⟩
  | .land1m => ⟨464, 1, "m"⟩
  | .land1n => ⟨464, 1, "n"⟩
  | .land1o => ⟨464, 1, "o"⟩
  | .land1p => ⟨464, 1, "p"⟩
  | .land1q => ⟨464, 1, "q"⟩
  | .land1r => ⟨464, 1, "r"⟩
  | .land1s => ⟨464, 1, "s"⟩
  | .land2a => ⟨464, 2, "a"⟩
  | .land2b => ⟨464, 2, "b"⟩
  | .land2c => ⟨464, 2, "c"⟩
  | .land2e => ⟨464, 2, "e"⟩
  | .land2f => ⟨464, 2, "f"⟩
  | .land2g => ⟨464, 2, "g"⟩
  | .land2i => ⟨464, 2, "i"⟩
  | .land2j => ⟨464, 2, "j"⟩
  | .land2k => ⟨464, 2, "k"⟩
  | .land2m => ⟨464, 2, "m"⟩
  | .vehicle1a => ⟨469, 1, "a"⟩
  | .vehicle1b => ⟨469, 1, "b"⟩
  | .vehicle1c => ⟨469, 1, "c"⟩
  | .vehicle1d => ⟨469, 1, "d"⟩
  | .vehicle1e => ⟨469, 1, "e"⟩
  | .vehicle1f => ⟨469, 1, "f"⟩
  | .vehicle2a => ⟨469, 2, "a"⟩
  | .vehicle2b => ⟨469, 2, "b"⟩
  | .vehicle2c => ⟨469, 2, "c"⟩
  | .vehicle2d => ⟨469, 2, "d"⟩
  | .permit1a => ⟨476, 1, "a"⟩
  | .permit1b => ⟨476, 1, "b"⟩
  | .permit1c => ⟨476, 1, "c"⟩
  | .permit1d => ⟨476, 1, "d"⟩
  | .permit1e => ⟨476, 1, "e"⟩
  | .permit1f => ⟨476, 1, "f"⟩
  | .permit1g => ⟨476, 1, "g"⟩
  | .permit1h => ⟨476, 1, "h"⟩
  | .permit1i => ⟨476, 1, "i"⟩
  | .permit1j => ⟨476, 1, "j"⟩
  | .permit1k => ⟨476, 1, "k"⟩
  | .permit2a => ⟨476, 2, "a"⟩
  | .permit2b => ⟨476, 2, "b"⟩
  | .permit2c => ⟨476, 2, "c"⟩
  | .permit2d => ⟨476, 2, "d"⟩
  | .special1a => ⟨485, 1, "a"⟩
  | .special1b => ⟨485, 1, "b"⟩
  | .special1c => ⟨485, 1, "c"⟩
  | .special1d => ⟨485, 1, "d"⟩
  | .special1e => ⟨485, 1, "e"⟩
  | .special1f => ⟨485, 1, "f"⟩
  | .special2a => ⟨485, 2, "a"⟩
  | .special2b => ⟨485, 2, "b"⟩

def grounds : List Ground := [.building1a, .building1b, .building1c, .building1d, .building1e, .building1f, .building1g, .building1h, .building1i, .building1j, .building1k, .building1l, .building1m, .building1n, .building1o, .building1p, .building1q, .building1r, .building2a, .building2c, .building2d, .building2e, .building2f, .building2g, .building2h, .building2j, .building2k, .building2l, .building2m, .building2n, .building2o, .building2r, .building2s, .building2Scomma, .land1a, .land1b, .land1c, .land1d, .land1e, .land1f, .land1g, .land1h, .land1i, .land1j, .land1k, .land1l, .land1m, .land1n, .land1o, .land1p, .land1q, .land1r, .land1s, .land2a, .land2b, .land2c, .land2e, .land2f, .land2g, .land2i, .land2j, .land2k, .land2m, .vehicle1a, .vehicle1b, .vehicle1c, .vehicle1d, .vehicle1e, .vehicle1f, .vehicle2a, .vehicle2b, .vehicle2c, .vehicle2d, .permit1a, .permit1b, .permit1c, .permit1d, .permit1e, .permit1f, .permit1g, .permit1h, .permit1i, .permit1j, .permit1k, .permit2a, .permit2b, .permit2c, .permit2d, .special1a, .special1b, .special1c, .special1d, .special1e, .special1f, .special2a, .special2b]

def activeLetters (article paragraph : Nat) : List String :=
  (grounds.map Ground.reference).filterMap fun k =>
    if k.article == article && k.paragraph == paragraph then some k.letter else none

theorem complete_letter_register :
    activeLetters 456 1 = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r"] ∧
    activeLetters 456 2 = ["a", "c", "d", "e", "f", "g", "h", "j", "k", "l", "m", "n", "o", "r", "s", "ș"] ∧
    activeLetters 464 1 = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r", "s"] ∧
    activeLetters 464 2 = ["a", "b", "c", "e", "f", "g", "i", "j", "k", "m"] ∧
    activeLetters 469 1 = ["a", "b", "c", "d", "e", "f"] ∧
    activeLetters 469 2 = ["a", "b", "c", "d"] ∧
    activeLetters 476 1 = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k"] ∧
    activeLetters 476 2 = ["a", "b", "c", "d"] ∧
    activeLetters 485 1 = ["a", "b", "c", "d", "e", "f"] ∧
    activeLetters 485 2 = ["a", "b"] := by decide +kernel

inductive Event where
  | investmentReception | disaster | registration | renovationCompletion | restorationPermit
deriving DecidableEq, Repr

inductive EventEvidence where
  | unknown | didNotOccur | occurred (day : CivilDate)

inductive DocumentKind where
  | urbanismCertificate | buildingAuthorisation | otherCertificateEndorsementOrAuthorisation
deriving DecidableEq, Repr

structure Circumstances where
  assessmentDate : CivilDate
  fact : Fact → Option Bool
  event : Event → EventEvidence
  document : Option DocumentKind

inductive Evidence where
  | yes | no | unknown | unresolved
deriving DecidableEq, Repr

def Evidence.ofBool (b : Bool) : Evidence := if b then .yes else .no
def Evidence.fromOption : Option Bool → Evidence
  | none => .unknown
  | some b => .ofBool b

def Evidence.both : Evidence → Evidence → Evidence
  | .no, _ | _, .no => .no
  | .yes, r | r, .yes => r
  | .unresolved, _ | _, .unresolved => .unresolved
  | .unknown, .unknown => .unknown

def Evidence.either : Evidence → Evidence → Evidence
  | .yes, _ | _, .yes => .yes
  | .no, r | r, .no => r
  | .unresolved, _ | _, .unresolved => .unresolved
  | .unknown, .unknown => .unknown

def Evidence.negate : Evidence → Evidence
  | .yes => .no | .no => .yes | o => o

def afterEvent (ctx : Circumstances) (e : Event) : Evidence :=
  match ctx.event e with
  | .unknown => .unknown
  | .didNotOccur => .no
  | .occurred d => .ofBool (d.year < ctx.assessmentDate.year && ctx.assessmentDate.year ≤ d.year + 2)

def restorationWindow (ctx : Circumstances) : Evidence :=
  let work : Evidence := match ctx.event .restorationPermit with
    | .unknown => .unknown
    | .didNotOccur => .no
    | .occurred p => .ofBool (p.serial ≤ ctx.assessmentDate.serial)
  let duringWorks : Evidence := match ctx.event .renovationCompletion with
    | .unknown => .unknown
    | .didNotOccur => .yes
    | .occurred d => .ofBool (ctx.assessmentDate.serial ≤ d.serial)
  work.both (duringWorks.either (afterEvent ctx .renovationCompletion))

def documentQualifies (ctx : Circumstances) (constructionOnly : Bool) : Evidence :=
  match ctx.document with
  | none => .unknown
  | some .buildingAuthorisation => .yes
  | some .urbanismCertificate => .ofBool (!constructionOnly)
  | some .otherCertificateEndorsementOrAuthorisation => .no

/-- Eligibility by active statutory letter. Mixed premises are evaluated portion by portion.
    Historical Art. 464(2)(m) pointed to missing Art. 456(2)(t). From 11 December
    2026 OUG 52/2026 Art. I pt. 9 refers to Art. 456(2)(s). -/
def letterEligibility (g : Ground) (ctx : Circumstances) : Evidence :=
  let f := fun k => Evidence.fromOption (ctx.fact k)
  match g with
  -- Art. 456(1)(a). clădirile aflate în domeniul public sau privat al statului ori al unităților administrativ-teritoriale, cu excepția încăperilor folosite pentru activități economice sau agrement, altele decât cele desfășurate în relație cu persoane juridice de drept public;
  | .building1a => ((f .stateOrMunicipalDomain).both ((((f .economic).either (f .leisure))).negate.either (f .counterpartyPublicLaw)))
  -- Art. 456(1)(b). clădirile aflate în domeniul privat al statului concesionate, închiriate, date în administrare ori în folosință, după caz, instituțiilor publice cu finanțare de la bugetul de stat, utilizate pentru activitatea proprie a acestora;
  | .building1b => (((f .statePrivateDomain).both (f .grantedToStateFundedPublicInstitution)).both (f .ownInstitutionActivity))
  -- Art. 456(1)(c). clădirile care, prin destinație, constituie lăcașuri de cult, aparținând cultelor religioase recunoscute oficial, asociațiilor religioase și componentelor locale ale acestora, precum și casele parohiale, cu excepția încăperilor folosite pentru activități economice;
  | .building1c => (((f .recognisedReligiousPlace).either (f .parishHouseOfRecognisedBody)).both ((f .economic)).negate)
  -- Art. 456(1)(d). clădirile funerare din cimitire și crematorii;
  | .building1d => (f .funeraryBuildingInCemeteryOrCrematorium)
  -- Art. 456(1)(e). clădirile utilizate de unitățile și instituțiile de învățământ de stat, confesional sau particular, autorizate să funcționeze provizoriu ori acreditate, cu excepția încăperilor care sunt folosite pentru activități economice care generează alte venituri decât cele din taxele de școlarizare, servirea meselor pentru preșcolari, elevi sau studenți și cazarea acestora, precum și clădirile utilizate de către creșe;
  | .building1e => (((f .accreditedOrProvisionallyAuthorisedSchool).both (((f .economic)).negate.either (f .tuitionMealsOrStudentHousing))).either (f .nursery))
  -- Art. 456(1)(f). clădirile utilizate de unitățile sanitare publice, cu excepția încăperilor folosite pentru activități economice, precum și pentru clădirile în care funcționează cabinete de medicină de familie, potrivit legii, cu excepția încăperilor folosite pentru altă activitate decât cea de medicină de familie;
  | .building1f => (((f .publicHealthUnit).both ((f .economic)).negate).either ((f .lawfulFamilyMedicineOffice).both (f .familyMedicineUse)))
  -- Art. 456(1)(g). clădirile din parcurile industriale, parcurile științifice și tehnologice, precum și cele utilizate de incubatoarele de afaceri, cu respectarea legislației în materia ajutorului de stat;
  | .building1g => (((f .industrialOrScienceTechnologyPark).either (f .businessIncubatorUse)).both (f .stateAidCompliant))
  -- Art. 456(1)(h). clădirile noi realizate ca parte a unor proiecte investiționale din domeniul industriei prelucrătoare, depozitării și logisticii, pe baza procesului-verbal de recepție finală întocmit la terminarea lucrărilor, în condițiile legii, pentru o perioadă de 2 ani de la recepția acestora, începând cu data de 1 ianuarie a anului următor celui în care a avut loc recepția și cu respectarea legislației în materia ajutorului de stat; activitățile ce intră sub incidența prevederii se stabilesc prin normele metodologice date în aplicarea prezentului cod;
  | .building1h => (((((f .newInvestmentBuilding).both (f .manufacturingStorageOrLogistics)).both (f .finalReceptionReport)).both (f .stateAidCompliant)).both (afterEvent ctx .investmentReception))
  -- Art. 456(1)(i). clădirile care sunt afectate activităților hidrotehnice, hidrometrice, hidrometeorologice, oceanografice, de îmbunătățiri funciare și de intervenții la apărarea împotriva inundațiilor, precum și clădirile din porturi și cele afectate canalelor navigabile și stațiilor de pompare aferente canalelor, cu excepția încăperilor care sunt folosite pentru activități economice;
  | .building1i => ((f .waterWorksPortsCanalsOrFloodDefenceBuilding).both ((f .economic)).negate)
  -- Art. 456(1)(j). clădirile care, prin natura lor, fac corp comun cu poduri, viaducte, apeducte, diguri, baraje și tuneluri și care sunt utilizate pentru exploatarea acestor construcții, cu excepția încăperilor care sunt folosite pentru alte activități economice;
  | .building1j => (((f .integralToBridgeViaductAqueductDikeDamOrTunnel).both (f .operatesThatStructure)).both ((f .otherEconomic)).negate)
  -- Art. 456(1)(k). clădirile aferente infrastructurii feroviare publice sau infrastructurii metroului, cu excepția încăperilor folosite pentru activități economice;
  | .building1k => ((f .publicRailOrMetroInfrastructure).both ((f .economic)).negate)
  -- Art. 456(1)(l). clădirile Academiei Române și ale fundațiilor proprii înființate de Academia Română, în calitate de fondator unic, cu excepția încăperilor care sunt folosite pentru activități economice;
  | .building1l => ((f .academyOrItsSoleFounderFoundation).both ((f .economic)).negate)
  -- Art. 456(1)(m). clădirile aferente capacităților de producție care sunt în sectorul pentru apărare, cu respectarea legislației în materia ajutorului de stat;
  | .building1m => ((f .defenceProductionCapacity).both (f .stateAidCompliant))
  -- Art. 456(1)(n). clădirile destinate serviciului de apostilă și supralegalizare, cele destinate depozitării și administrării arhivei, precum și clădirile afectate funcționării Centrului Național de Administrare a Registrelor Naționale Notariale;
  | .building1n => (f .notarialApostilleArchiveOrNationalRegistry)
  -- Art. 456(1)(o). clădirea folosită ca domiciliu aflată în proprietatea sau coproprietatea persoanelor prevăzute la art. 1 din Decretul-lege nr. 118/1990 privind acordarea unor drepturi persoanelor persecutate din motive politice de dictatura instaurată cu începere de la 6 martie 1945, precum și celor deportate în străinătate ori constituite în prizonieri, republicat, cu modificările și completările ulterioare, și a persoanelor fizice prevăzute la art. 1 din Ordonanța Guvernului nr. 105/1999, republicată, cu modificările și completările ulterioare;
  | .building1o => ((((f .domicileOfBeneficiary).both (f .ownedOrCoowned)).both (f .persecutionArt1)).both (f .beneficiaryOrSpousePortion))
  -- Art. 456(1)(p). clădirea folosită ca domiciliu aflată în proprietatea sau coproprietatea veteranilor de război, a văduvelor de război și a văduvelor nerecăsătorite ale veteranilor de război.
  | .building1p => ((((f .domicileOfBeneficiary).both (f .ownedOrCoowned)).both (f .warVeteranOrQualifyingWidow)).both (f .beneficiaryOrSpousePortion))
  -- Art. 456(1)(q). clădirile utilizate pentru furnizarea de servicii sociale de către organizații neguvernamentale și întreprinderi sociale ca furnizori de servicii sociale, primite în folosință gratuită;
  | .building1q => ((f .socialServicesByNgoOrSocialEnterpriseProvider).both (f .receivedForFreeUse))
  -- Art. 456(1)(r). clădirile aflate în proprietatea organizațiilor cetățenilor aparținând minorităților naționale din România, cu statut de utilitate publică, precum și cele închiriate, concesionate sau primite în folosință de acestea de la o instituție sau o autoritate publică, cu excepția încăperilor care sunt folosite pentru activități economice.
  | .building1r => (((f .publicUtilityMinorityOrganisation).both ((f .owned).either (f .grantedByPublicBody))).both ((f .economic)).negate)
  -- Art. 456(2)(a). clădirile care, potrivit legii, sunt clasate ca muzee ori case memoriale;
  | .building2a => (f .classifiedMuseumOrMemorialHouse)
  -- Art. 456(2)(c). clădirile aflate în proprietatea organizațiilor nonprofit și clădirile utilizate de organizațiile nonprofit, primite în folosință gratuită, folosite exclusiv pentru activitățile fără scop lucrativ;
  | .building2c => (((f .nonprofitOrganisation).both ((f .owned).either (f .receivedForFreeUse))).both (f .exclusivelyNonprofit))
  -- Art. 456(2)(d). clădirile restituite potrivit art. 16 din Legea nr. 10/2001 privind regimul juridic al unor imobile preluate în mod abuziv în perioada 6 martie 1945-22 decembrie 1989, republicată, cu modificările și completările ulterioare, pentru perioada pentru care proprietarul menține afectațiunea de interes public;
  | .building2d => ((f .restitutionLaw10Art16).both (f .continuingPublicPurpose))
  -- Art. 456(2)(e). clădirile retrocedate potrivit art. 1 alin. (10) din Ordonanța de urgență a Guvernului nr. 94/2000 privind retrocedarea unor bunuri imobile care au aparținut cultelor religioase din România, republicată, cu modificările și completările ulterioare, pentru perioada pentru care proprietarul menține afectațiunea de interes public;
  | .building2e => ((f .restitutionOug94Art1_10).both (f .continuingPublicPurpose))
  -- Art. 456(2)(f). clădirile restituite potrivit art. 1 alin. (5) din Ordonanța de urgență a Guvernului nr. 83/1999 privind restituirea unor bunuri imobile care au aparținut comunităților cetățenilor aparținând minorităților naționale din România, republicată, cu modificările ulterioare, pentru perioada pentru care proprietarul menține afectațiunea de interes public;
  | .building2f => ((f .restitutionOug83Art1_5).both (f .continuingPublicPurpose))
  -- Art. 456(2)(g). clădirile rezidențiale afectate de calamități naturale, pentru o perioadă de până la 2 ani, începând cu data de 1 ianuarie a anului următor celui în care s-a produs evenimentul;
  | .building2g => (((f .residential).both (f .naturalDisasterDamage)).both (afterEvent ctx .disaster))
  -- Art. 456(2)(h). clădirile rezidențiale la care proprietarii au executat pe cheltuială proprie lucrări de intervenție pentru creșterea performanței energetice, pe baza procesului-verbal de recepție la terminarea lucrărilor, întocmit în condițiile legii, prin care se constată realizarea măsurilor de intervenție recomandate de către auditorul energetic în certificatul de performanță energetică sau, după caz, în raportul de audit energetic, astfel cum este prevăzut în Ordonanța de urgență a Guvernului nr. 18/2009 privind creșterea performanței energetice a blocurilor de locuințe, aprobată cu modificări și completări prin Legea nr. 158/2011, cu modificările și completările ulterioare, precum și cele pentru care proprietarii execută pe cheltuiala proprie lucrări pentru instalarea de sisteme de producere a energiei electrice din surse fotovoltaice sau pentru sisteme ecologice certificate de colectare și tratare a apelor uzate rezultate din consumul propriu;
  | .building2h => (((f .residential).both (f .ownerFunded)).both (((f .acceptedEnergyAuditMeasures).either (f .solarElectricityInstallation)).either (f .certifiedOwnWastewaterSystem)))
  -- Art. 456(2)(j). clădirile deținute de asociațiile de dezvoltare intercomunitară;
  | .building2j => (f .intermunicipalDevelopmentAssociationHolds)
  -- Art. 456(2)(k). clădirile folosite de proprietar pentru desfășurarea de activități sportive, cu respectarea legislației în materia ajutorului de stat;
  | .building2k => ((f .ownerUsesForSport).both (f .stateAidCompliant))
  -- Art. 456(2)(l). clădirile pentru care proprietarul efectuează pe cheltuială proprie intabularea în cartea funciară, pe o perioadă de 2 ani, începând cu data de 1 ianuarie a anului următor celui în care a avut loc intabularea;
  | .building2l => ((f .ownerFundedLandBookRegistration).both (afterEvent ctx .registration))
  -- Art. 456(2)(m). clădirile aflate în proprietatea fundațiilor înființate prin testament, constituite, conform legii, cu scopul de a întreține, dezvolta și ajuta instituții de cultură națională, precum și de a susține acțiuni cu caracter umanitar, social și cultural;
  | .building2m => (f .qualifyingTestamentaryFoundationOwns)
  -- Art. 456(2)(n). clădirile unităților sanitare private, cu excepția încăperilor care sunt folosite pentru activități economice care generează alte venituri decât cele din domeniul sănătății, cu respectarea legislației în materia ajutorului de stat;
  | .building2n => (((f .privateHealthUnit).both (((f .economic)).negate.either (f .healthSectorIncome))).both (f .stateAidCompliant))
  -- Art. 456(2)(o). clădirea folosită ca domiciliu aflată în proprietatea sau coproprietatea persoanelor prevăzute la art. 2 lit. c) - f) și j) din Legea nr. 168/2020 pentru recunoașterea meritelor personalului participant la acțiuni militare, misiuni și operații pe teritoriul sau în afara teritoriului statului român și acordarea unor drepturi acestuia, familiei acestuia și urmașilor celui decedat, cu modificările și completările ulterioare;
  | .building2o => (((f .domicileOfBeneficiary).both (f .ownedOrCoowned)).both (f .law168Art2cThroughFOrJ))
  -- Art. 456(2)(r). clădirile clasate ca monumente istorice, de arhitectură sau arheologice, indiferent de titularul dreptului de proprietate sau de administrare, care nu au fațada stradală și/sau principală renovată sau reabilitată conform prevederilor Legii nr. 422/2001 privind protejarea monumentelor istorice, republicată, cu modificările și completările ulterioare, pentru perioada realizării lucrărilor de renovare sau reabilitare, începând cu data autorizației de construcție și până la data procesului-verbal de recepție finală privind lucrările efectuate, precum și pe o perioadă de 2 ani, începând cu data de 1 ianuarie a anului următor celui în care au fost finalizate lucrările de renovare sau reabilitare, cu respectarea legislației în materia ajutorului de stat;
  | .building2r => ((((f .listedMonument).both (f .facadeRestorationProject)).both (f .stateAidCompliant)).both (restorationWindow ctx))
  -- Art. 456(2)(s). clădirile clasate ca monumente istorice, de arhitectură sau arheologice, indiferent de titularul dreptului de proprietate sau de administrare, care au fațada stradală și/sau principală renovată sau reabilitată conform prevederilor Legii nr. 422/2001, republicată, cu modificările și completările ulterioare, cu excepția încăperilor care sunt folosite pentru activități economice, pe o perioadă de 2 ani, începând cu data de 1 ianuarie a anului următor celui în care au fost finalizate lucrările.
  | .building2s => ((((f .listedMonument).both (f .restoredFacadeUnderLaw422)).both ((f .economic)).negate).both (afterEvent ctx .renovationCompletion))
  -- Art. 456(2)(ș). clădirile pentru care s-a instituit un regim de protecție, altele decât monumentele istorice, amplasate în zone de protecție ale monumentelor istorice și în zonele construite protejate, pentru o perioadă de 2 ani, începând cu data de 1 ianuarie a anului următor celui în care au fost finalizate lucrările de renovare, cu excepția încăperilor care sunt folosite pentru alte activități economice.
  | .building2Scomma => (((f .protectedNonMonumentInProtectedZone).both ((f .otherEconomic)).negate).both (afterEvent ctx .renovationCompletion))
  -- Art. 464(1)(a). terenurile aflate în domeniul public sau privat al statului ori al unităților administrativ-teritoriale, cu excepția suprafețelor folosite pentru activități economice sau agrement;
  | .land1a => ((f .stateOrMunicipalDomain).both (((f .economic).either (f .leisure))).negate)
  -- Art. 464(1)(b). terenurile aflate în domeniul privat al statului concesionate, închiriate, date în administrare ori în folosință, după caz, instituțiilor publice cu finanțare de la bugetul de stat, utilizate pentru activitatea proprie a acestora;
  | .land1b => (((f .statePrivateDomain).both (f .grantedToStateFundedPublicInstitution)).both (f .ownInstitutionActivity))
  -- Art. 464(1)(c). terenurile aparținând cultelor religioase recunoscute oficial și asociațiilor religioase, precum și componentelor locale ale acestora, cu excepția suprafețelor care sunt folosite pentru activități economice;
  | .land1c => ((f .recognisedReligiousBodyOwns).both ((f .economic)).negate)
  -- Art. 464(1)(d). terenurile aparținând cimitirelor și crematoriilor;
  | .land1d => (f .cemeteryOrCrematoriumLand)
  -- Art. 464(1)(e). terenurile utilizate de unitățile și instituțiile de învățământ de stat, confesional sau particular, autorizate să funcționeze provizoriu ori acreditate, cu excepția suprafețelor care sunt folosite pentru activități economice care generează alte venituri decât cele din taxele de școlarizare, servirea meselor pentru preșcolari, elevi sau studenți și cazarea acestora, precum și terenurile utilizate de către creșe;
  | .land1e => (((f .accreditedOrProvisionallyAuthorisedSchool).both (((f .economic)).negate.either (f .tuitionMealsOrStudentHousing))).either (f .nursery))
  -- Art. 464(1)(f). terenurile utilizate de unitățile sanitare publice, cu excepția suprafețelor folosite pentru activități economice;
  | .land1f => ((f .publicHealthUnit).both ((f .economic)).negate)
  -- Art. 464(1)(g). terenurile legate de sistemele hidrotehnice, terenurile de navigație, terenurile aferente infrastructurii portuare, canalelor navigabile, inclusiv ecluzele și stațiile de pompare aferente acestora, precum și terenurile aferente lucrărilor de îmbunătățiri funciare, pe baza avizului privind categoria de folosință a terenului, emis de oficiile de cadastru și publicitate imobiliară;
  | .land1g => ((f .hydrotechnicalNavigationPortOrImprovementLand).both (f .cadastralUseApproval))
  -- Art. 464(1)(h). terenurile folosite pentru activitățile de apărare împotriva inundațiilor, gospodărirea apelor, hidrometeorologie, cele care contribuie la exploatarea resurselor de apă, cele folosite ca zone de protecție definite în lege, precum și terenurile utilizate pentru exploatările din subsol, încadrate astfel printr-o hotărâre a consiliului local, în măsura în care nu afectează folosirea suprafeței solului;
  | .land1h => ((f .floodWaterHydrometeorologicalResourceOrProtectionLand).either (((f .subsoilExploitation).both (f .councilClassification)).both (f .surfaceUseUnaffected)))
  -- Art. 464(1)(i). terenurile ocupate de autostrăzi, drumuri europene, drumuri naționale, drumuri principale administrate de Compania Națională de Administrare a Infrastructurii Rutiere - S.A. și Compania Națională de Investiții Rutiere - S.A., zonele de siguranță a acestora, precum și terenurile ocupate de piste și terenurile din jurul pistelor reprezentând zone de siguranță;
  | .land1i => ((f .statutoryRoadOrRoadSafetyZone).either (f .runwayOrRunwaySafetyZone))
  -- Art. 464(1)(j). terenurile pe care sunt amplasate elementele infrastructurii feroviare publice, precum și cele ale metroului;
  | .land1j => (f .publicRailOrMetroInfrastructure)
  -- Art. 464(1)(k). terenurile din parcurile industriale, parcurile științifice și tehnologice, precum și cele utilizate de incubatoarele de afaceri, cu respectarea legislației în materia ajutorului de stat;
  | .land1k => (((f .industrialOrScienceTechnologyPark).either (f .businessIncubatorUse)).both (f .stateAidCompliant))
  -- Art. 464(1)(l). terenurile aferente capacităților de producție care sunt în sectorul pentru apărare cu respectarea legislației în materia ajutorului de stat;
  | .land1l => ((f .defenceProductionCapacity).both (f .stateAidCompliant))
  -- Art. 464(1)(m). terenurile Academiei Române și ale fundațiilor proprii înființate de Academia Română, în calitate de fondator unic, cu excepția terenurilor care sunt folosite pentru activități economice;
  | .land1m => ((f .academyOrItsSoleFounderFoundation).both ((f .economic)).negate)
  -- Art. 464(1)(n). terenurile destinate serviciului de apostilă și supralegalizare, cele destinate depozitării și administrării arhivei, precum și terenurile afectate funcționării Centrului Național de Administrare a Registrelor Naționale Notariale;
  | .land1n => (f .notarialApostilleArchiveOrNationalRegistry)
  -- Art. 464(1)(o). terenurile aferente clădirilor noi realizate ca parte a unor proiecte investiționale din domeniul industriei prelucrătoare, depozitării și logisticii, pentru o perioadă de 2 ani de la recepția finală a clădirii potrivit procesului-verbal de recepție întocmit la terminarea lucrărilor, în condițiile legii, începând cu data de 1 ianuarie a anului următor celui în care a avut loc recepția și cu respectarea legislației în materia ajutorului de stat; activitățile ce intră sub incidența prevederii se stabilesc prin normele metodologice date în aplicarea prezentului cod;
  | .land1o => (((((f .landAppurtenantToNewInvestmentBuilding).both (f .manufacturingStorageOrLogistics)).both (f .finalReceptionReport)).both (f .stateAidCompliant)).both (afterEvent ctx .investmentReception))
  -- Art. 464(1)(p). terenul aferent clădirii de domiciliu aflate în proprietatea sau coproprietatea persoanelor prevăzute la art. 1 din Decretul-lege nr. 118/1990, republicat, cu modificările și completările ulterioare, și a persoanelor fizice prevăzute la art. 1 din Ordonanța Guvernului nr. 105/1999, republicată, cu modificările și completările ulterioare;
  | .land1p => ((((f .appurtenantToBeneficiaryDomicile).both (f .ownedOrCoowned)).both (f .persecutionArt1)).both (f .beneficiaryOrSpousePortion))
  -- Art. 464(1)(q). terenul aferent clădirii folosite ca domiciliu aflate în proprietatea sau coproprietatea veteranilor de război, a văduvelor de război și a văduvelor nerecăsătorite ale veteranilor de război.
  | .land1q => ((((f .appurtenantToBeneficiaryDomicile).both (f .ownedOrCoowned)).both (f .warVeteranOrQualifyingWidow)).both (f .beneficiaryOrSpousePortion))
  -- Art. 464(1)(r). terenul aferent clădirii utilizate pentru furnizarea de servicii sociale de către organizații neguvernamentale și întreprinderi sociale ca furnizori de servicii sociale, primite în folosință gratuită;
  | .land1r => (((f .appurtenantToSocialServiceBuilding).both (f .socialServicesByNgoOrSocialEnterpriseProvider)).both (f .receivedForFreeUse))
  -- Art. 464(1)(s). terenurile aflate în proprietatea organizațiilor cetățenilor aparținând minorităților naționale din România, cu statut de utilitate publică, precum și cele închiriate, concesionate sau primite în folosință de acestea de la o instituție sau o autoritate publică, cu excepția terenurilor care sunt folosite pentru activități economice.
  | .land1s => (((f .publicUtilityMinorityOrganisation).both ((f .owned).either (f .grantedByPublicBody))).both ((f .economic)).negate)
  -- Art. 464(2)(a). terenul aferent clădirilor restituite potrivit art. 16 din Legea nr. 10/2001, republicată, cu modificările și completările ulterioare, pe durata pentru care proprietarul menține afectațiunea de interes public;
  | .land2a => (((f .appurtenantToRestitutedBuilding).both (f .restitutionLaw10Art16)).both (f .continuingPublicPurpose))
  -- Art. 464(2)(b). terenul aferent clădirilor retrocedate potrivit art. 1 alin. (10) din Ordonanța de urgență a Guvernului nr. 94/2000, republicată, cu modificările și completările ulterioare, pe durata pentru care proprietarul menține afectațiunea de interes public;
  | .land2b => (((f .appurtenantToRestitutedBuilding).both (f .restitutionOug94Art1_10)).both (f .continuingPublicPurpose))
  -- Art. 464(2)(c). terenul aferent clădirilor restituite potrivit art. 1 alin. (5) din Ordonanța de urgență a Guvernului nr. 83/1999, republicată, cu modificările ulterioare, pe durata pentru care proprietarul menține afectațiunea de interes public;
  | .land2c => (((f .appurtenantToRestitutedBuilding).both (f .restitutionOug83Art1_5)).both (f .continuingPublicPurpose))
  -- Art. 464(2)(e). terenul aferent clădirii aflate în proprietatea organizațiilor nonprofit, precum și terenul aferent clădirii utilizate de organizațiile nonprofit primite în folosință gratuită, folosite exclusiv pentru activitățile fără scop lucrativ;
  | .land2e => (((f .appurtenantToNonprofitBuilding).both ((f .nonprofitOwnsBuilding).either (f .nonprofitUsesBuildingFree))).both (f .exclusivelyNonprofit))
  -- Art. 464(2)(f). terenurile afectate de calamități naturale, pentru o perioadă de până la 2 ani, începând cu data de 1 ianuarie a anului următor celui în care s-a produs evenimentul;
  | .land2f => ((f .naturalDisasterDamage).both (afterEvent ctx .disaster))
  -- Art. 464(2)(g). terenurile aflate în proprietatea operatorilor economici, în condițiile elaborării unor scheme de ajutor de stat/de minimis având un obiectiv prevăzut de legislația în domeniul ajutorului de stat;
  | .land2g => ((f .operatorOwns).both (f .qualifyingStateAidOrDeMinimisScheme))
  -- Art. 464(2)(i). terenurile pentru care proprietarul efectuează pe cheltuială proprie intabularea în cartea funciară, pe o perioadă de 2 ani începând cu data de 1 ianuarie a anului următor celui în care a avut loc intabularea;
  | .land2i => ((f .ownerFundedLandBookRegistration).both (afterEvent ctx .registration))
  -- Art. 464(2)(j). terenurile fundațiilor înființate prin testament, constituite conform legii, cu scopul de a întreține, dezvolta și ajuta instituții de cultură națională, precum și de a susține acțiuni cu caracter umanitar, social și cultural;
  | .land2j => (f .qualifyingTestamentaryFoundationOwns)
  -- Art. 464(2)(k). terenul aferent clădirii folosite ca domiciliu aflate în proprietatea sau coproprietatea persoanelor prevăzute la art. 2 lit. c), f) și j) din Legea nr. 168/2020, cu modificările și completările ulterioare;
  | .land2k => (((f .appurtenantToBeneficiaryDomicile).both (f .ownedOrCoowned)).both (f .law168Art2cFOrJ))
  -- Art. 464(2)(m) keeps its own exclusion for economic land use.
  | .land2m =>
      let ref := if ctx.assessmentDate.serial < ymd 2026 12 11 then Evidence.unresolved
        else ((f .listedMonument).both (f .restoredFacadeUnderLaw422)).both (afterEvent ctx .renovationCompletion)
      ((f .builtUpFootprintOfListedMonument).both (f .economic).negate).both ref
  -- Art. 469(1)(a). mijloacele de transport ale instituțiilor publice;
  | .vehicle1a => (f .publicInstitutionVehicle)
  -- Art. 469(1)(b). mijloacele de transport ale persoanelor juridice, care sunt utilizate pentru servicii de transport public de pasageri în regim urban sau suburban, inclusiv transportul de pasageri în afara unei localități, dacă tariful de transport este stabilit în condiții de transport public;
  | .vehicle1b => ((((f .legalPersonOwns).both (f .publicPassengerService)).both ((f .urbanOrSuburban).either (f .outsideLocality))).both (f .publicTransportFare))
  -- Art. 469(1)(c). vehiculele istorice definite conform prevederilor legale în vigoare;
  | .vehicle1c => (f .statutoryHistoricalVehicle)
  -- Art. 469(1)(d). autovehiculele secondhand înregistrate ca stoc de marfă și care nu sunt utilizate în folosul propriu al operatorului economic, comerciant auto sau societate de leasing;
  | .vehicle1d => ((((f .secondHand).both (f .dealerOrLessor)).both (f .merchandiseInventory)).both ((f .ownUse)).negate)
  -- Art. 469(1)(e). un mijloc de transport aflat în proprietatea persoanelor prevăzute la art. 1 din Decretul-lege nr. 118/1990, republicat, cu modificările și completările ulterioare, și a persoanelor fizice prevăzute la art. 1 din Ordonanța Guvernului nr. 105/1999, republicată, cu modificările și completările ulterioare, la alegerea contribuabilului;
  | .vehicle1e => (((f .owned).both (f .persecutionArt1)).both (f .selectedSingleVehicle))
  -- Art. 469(1)(f). mijloacele de transport aflate în proprietatea veteranilor de război, văduvelor de război sau văduvelor nerecăsătorite ale veteranilor de război, pentru un singur mijloc de transport.
  | .vehicle1f => (((f .owned).both (f .warVeteranOrQualifyingWidow)).both (f .selectedSingleVehicle))
  -- Art. 469(2)(a). mijloacele de transport agricole utilizate efectiv în domeniul agricol. În cazul scutirii sau reducerii impozitului pe mijloacele de transport acordate persoanelor juridice se vor avea în vedere prevederile legale în vigoare privind acordarea ajutorului de stat;
  | .vehicle2a => (((f .agriculturalVehicle).both (f .actualAgriculturalUse)).both (((f .taxpayerLegalPerson)).negate.either (f .stateAidCompliant)))
  -- Art. 469(2)(b). navele fluviale de pasageri, bărcile și luntrele folosite pentru transportul persoanelor fizice cu domiciliul în Delta Dunării, Insula Mare a Brăilei și Insula Balta Ialomiței, în cazul cărora impozitul se poate reduce cu până la 50%;
  | .vehicle2b => ((f .passengerRiverVesselBoatOrSkiff).both (f .transportsResidentsOfDeltaBrailaOrBaltaIalomitei))
  -- Art. 469(2)(c). mijloacele de transport ale fundațiilor înființate prin testament constituite conform legii, cu scopul de a întreține, dezvolta și ajuta instituții de cultură națională, precum și de a susține acțiuni cu caracter umanitar, social și cultural;
  | .vehicle2c => (f .qualifyingTestamentaryFoundationOwns)
  -- Art. 469(2)(d). mijloacele de transport ale organizațiilor care au ca unică activitate acordarea gratuită de servicii sociale în unități specializate care asigură găzduire, îngrijire socială și medicală, asistență, ocrotire, activități de recuperare, reabilitare și reinserție socială pentru copil, familie, persoane cu handicap, persoane vârstnice, precum și pentru alte persoane aflate în dificultate, în condițiile legii;
  | .vehicle2d => (f .exclusivelyFreeSpecialisedSocialCareOrganisationVehicle)
  -- Art. 476(1)(a). certificatele, avizele și autorizațiile ai căror beneficiari sunt veterani de război, văduve de război sau văduve nerecăsătorite ale veteranilor de război;
  | .permit1a => (f .warVeteranOrQualifyingWidow)
  -- Art. 476(1)(b). certificatele, avizele și autorizațiile ai căror beneficiari sunt persoanele prevăzute la art. 1 al Decretului-lege nr. 118/1990, republicat, cu modificările și completările ulterioare, și a persoanelor fizice prevăzute la art. 1 din Ordonanța Guvernului nr. 105/1999, aprobată cu modificări și completări prin Legea nr. 189/2000, cu modificările și completările ulterioare;
  | .permit1b => (f .persecutionArt1)
  -- Art. 476(1)(c). certificatele de urbanism și autorizațiile de construire pentru lăcașuri de cult sau construcții-anexă;
  | .permit1c => ((documentQualifies ctx false).both (f .worshipOrAnnex))
  -- Art. 476(1)(d). certificatele de urbanism și autorizațiile de construire pentru dezvoltarea, modernizarea sau reabilitarea infrastructurilor din transporturi care aparțin domeniului public al statului;
  | .permit1d => ((documentQualifies ctx false).both (f .improvementOfStatePublicTransportInfrastructure))
  -- Art. 476(1)(e). certificatele de urbanism și autorizațiile de construire pentru lucrările de interes public național, județean sau local;
  | .permit1e => ((documentQualifies ctx false).both (f .nationalCountyOrLocalPublicInterestWorks))
  -- Art. 476(1)(f). certificatele de urbanism și autorizațiile de construire, dacă beneficiarul construcției este o instituție publică;
  | .permit1f => ((documentQualifies ctx false).both (f .publicInstitutionBeneficiary))
  -- Art. 476(1)(g). autorizațiile de construire pentru autostrăzile și căile ferate atribuite prin concesionare, conform legii;
  | .permit1g => ((documentQualifies ctx true).both (f .concessionMotorwayOrRailway))
  -- Art. 476(1)(h). certificatele de urbanism și autorizațiile de construire, dacă beneficiarul construcției este o instituție sau o unitate care funcționează sub coordonarea Ministerului Educației și Cercetării Științifice sau a Ministerului Tineretului și Sportului;
  | .permit1h => ((documentQualifies ctx false).both (f .educationOrYouthMinistryCoordinated))
  -- Art. 476(1)(i). certificat de urbanism sau autorizație de construire, dacă beneficiarul construcției este o fundație înființată prin testament, constituită conform legii, cu scopul de a întreține, dezvolta și ajuta instituții de cultură națională, precum și de a susține acțiuni cu caracter umanitar, social și cultural;
  | .permit1i => ((documentQualifies ctx false).both (f .qualifyingTestamentaryFoundationBeneficiary))
  -- Art. 476(1)(j). certificat de urbanism sau autorizație de construire, dacă beneficiarul construcției este o organizație care are ca unică activitate acordarea gratuită de servicii sociale în unități specializate care asigură găzduire, îngrijire socială și medicală, asistență, ocrotire, activități de recuperare, reabilitare și reinserție socială pentru copil, familie, persoane cu handicap, persoane vârstnice, precum și pentru alte persoane aflate în dificultate, în condițiile legii;
  | .permit1j => ((documentQualifies ctx false).both (f .exclusivelyFreeSpecialisedSocialCareBeneficiary))
  -- Art. 476(1)(k). certificat de urbanism sau autorizație de construire, în cazul unei calamități naturale.
  | .permit1k => ((documentQualifies ctx false).both (f .naturalDisaster))
  -- Art. 476(2)(a). lucrări de întreținere, reparare, conservare, consolidare, restaurare, punere în valoare a monumentelor istorice astfel cum sunt definite în Legea nr. 422/2001 privind protejarea monumentelor istorice, republicată, cu modificările ulterioare, datorate de proprietarii persoane fizice care realizează, integral sau parțial, aceste lucrări pe cheltuială proprie;
  | .permit2a => (((f .individualOwner).both (f .ownerFundsAtLeastPart)).both (f .law422MonumentConservationWorks))
  -- Art. 476(2)(b). lucrări destinate păstrării integrității fizice și a cadrului construit sau natural al monumentelor istorice definite în Legea nr. 422/2001, republicată, cu modificările ulterioare, finanțate de proprietarii imobilelor din zona de protecție a monumentelor istorice, în concordanță cu reglementările cuprinse în documentațiile de urbanism întocmite potrivit legii;
  | .permit2b => (((f .ownerFundsProtectionZoneWorks).both (f .preservesMonumentIntegrityOrSetting)).both (f .conformsToUrbanPlan))
  -- Art. 476(2)(c). lucrări executate în condițiile Ordonanței Guvernului nr. 20/1994 privind măsuri pentru reducerea riscului seismic al construcțiilor existente, republicată, cu modificările și completările ulterioare;
  | .permit2c => (f .seismicWorksUnderOg20)
  -- Art. 476(2)(d). lucrări executate în zone de regenerare urbană, delimitate în condițiile Legii nr. 350/2001 privind amenajarea teritoriului și urbanismul, cu modificările și completările ulterioare, lucrări în care se desfășoară operațiuni de regenerare urbană coordonate de administrația locală, în perioada derulării operațiunilor respective.
  | .permit2d => ((f .law350RegenerationZone).both (f .ongoingLocallyCoordinatedRegeneration))
  -- Art. 485(1)(a). veteranii de război, văduvele de război și văduvele nerecăsătorite ale veteranilor de război;
  | .special1a => (f .warVeteranOrQualifyingWidow)
  -- Art. 485(1)(b). persoanele prevăzute la art. 1 al Decretului-lege nr. 118/1990, republicat, cu modificările și completările ulterioare, și persoanele fizice prevăzute la art. 1 din Ordonanța Guvernului nr. 105/1999, aprobată cu modificări și completări prin Legea nr. 189/2000, cu modificările și completările ulterioare;
  | .special1b => (f .persecutionArt1)
  -- Art. 485(1)(c). instituțiile sau unitățile care funcționează sub coordonarea Ministerului Educației și Cercetării Științifice sau a Ministerului Tineretului și Sportului, cu excepția incintelor folosite pentru activități economice;
  | .special1c => ((f .educationOrYouthMinistryCoordinated).both ((f .economic)).negate)
  -- Art. 485(1)(d). fundațiile înființate prin testament, constituite conform legii, cu scopul de a întreține, dezvolta și ajuta instituții de cultură națională, precum și de a susține acțiuni cu caracter umanitar, social și cultural;
  | .special1d => (f .qualifyingTestamentaryFoundationBeneficiary)
  -- Art. 485(1)(e). organizațiile care au ca unică activitate acordarea gratuită de servicii sociale în unități specializate care asigură găzduire, îngrijire socială și medicală, asistență, ocrotire, activități de recuperare, reabilitare și reinserție socială pentru copil, familie, persoane cu handicap, persoane vârstnice, precum și pentru alte persoane aflate în dificultate, în condițiile legii;
  | .special1e => (f .exclusivelyFreeSpecialisedSocialCareBeneficiary)
  -- Art. 485(1)(f). persoanele cu handicap grav sau accentuat, persoanele încadrate în gradul I de invaliditate și reprezentanții legali ai minorilor cu handicap grav sau accentuat și ai minorilor încadrați în gradul I de invaliditate.
  | .special1f => ((f .severeOrPronouncedOrInvalidityI).either (f .legalRepresentativeOfSuchMinor))
  -- Art. 485(2)(a). Hotărârea Guvernului nr. 323/1996, cu modificările ulterioare;
  | .special2a => (f .individualDomiciledHG323)
  -- Art. 485(2)(b). Hotărârea Guvernului nr. 395/1996, cu modificările ulterioare.
  | .special2b => (f .individualDomiciledHG395)

/-- A council vote applies to the specific ground and fiscal year. Rates are fractions of one.
    Annual program spend includes this award and is measured against collections through the
    day preceding adoption, as required by Art. 489^1(3). -/
structure CouncilAward where
  ground : Ground
  decisionDay : CivilDate
  firstYear : Nat
  years : Nat
  reduction : Rat
  costBenefitAnalysis : Bool
  predefinedCriteriaSatisfied : Bool
  programmeSpend : Rat
  priorCollections : Rat
  intermediateReviewContinues2027 : Option Bool
  documentsFiledOnCouncilDeadline : Option Bool
  previousTaxPaidOnTime : Option Bool

inductive CouncilEvidence where
  | unknown | noAward | grant (award : CouncilAward)

def Ground.discretionary (g : Ground) : Bool :=
  if g.reference.article == 485 then g.reference.paragraph == 1
  else g.reference.paragraph == 2

def councilRate (g : Ground) (year : Nat) (decision : CouncilEvidence) : Assessment Rat :=
  match decision with
  | .unknown => .missingEvidence
  | .noAward => .value 0
  | .grant a =>
    let ceiling : Rat := if g == .vehicle2b then 1/2 else 1
    if a.ground != g || a.years == 0 || a.years > 2 || a.reduction < 0 ||
        a.reduction > ceiling || a.programmeSpend < 0 || a.priorCollections < 0 then .inconsistent
    else if !a.costBenefitAnalysis || !a.predefinedCriteriaSatisfied ||
        20 * a.programmeSpend > a.priorCollections then .value 0
    else if year < a.firstYear || year ≥ a.firstYear + a.years ||
        (year == 2026 && a.decisionDay.serial > ymd 2025 12 31) then .value 0
    else
      let propertyOrVehicle := [456,464,469].contains g.reference.article
      let docs := if propertyOrVehicle then
        (Evidence.fromOption a.documentsFiledOnCouncilDeadline).both
          ((Evidence.fromOption a.previousTaxPaidOnTime).both
            (.ofBool (a.firstYear == a.decisionDay.year + 1)))
        else Evidence.yes
      let review := if year == 2027 && a.firstYear == 2026 then
          Evidence.fromOption a.intermediateReviewContinues2027 else .yes
      match docs.both review with
      | .no => .value 0 | .yes => .value a.reduction | _ => .missingEvidence

/-- 2026 consolidated provisions by tax year, including the full-year effect of OUG 26 Art. IV.
    The input for Art. 485 is a special charge instituted under Art. 484. -/
def assessLetter (g : Ground) (ctx : Circumstances) (decision : CouncilEvidence) : Assessment Rat :=
  if ctx.assessmentDate.year < 2026 then .outsidePeriod
  else
    let amount := if g.discretionary then councilRate g ctx.assessmentDate.year decision
      else if g.reference.article == 485 then .value (1/2) else .value 1
    match letterEligibility g ctx, amount with
    | .no, _ | _, .value 0 => .value 0
    | .yes, r => r
    | .unresolved, _ => .unresolvedReference
    | .unknown, _ => .missingEvidence

/-- Monetary result for one eligible ownership or use portion. Fractions permit thirds and
    other non-decimal ownership shares without rounding. The caller supplies the tax on this
    portion before relief. A council grant cannot create a liability below zero. -/
def payableAfter (taxBefore discount : Rat) : Assessment Rat :=
  if taxBefore < 0 || discount < 0 || discount > 1 then .inconsistent
  else .value (taxBefore * (1 - discount))

/-- The selected vehicle is an identifier for the taxpayer, shared across every assessment
    in the fiscal period. The outside option models an unevidenced choice, the inside option
    a confirmed choice of no vehicle. -/
def chosenVehicle (choice : Option (Option Nat)) (vehicleId : Nat) : Option Bool :=
  choice.map fun id => id == some vehicleId

theorem singleVehicleChoice (choice : Option (Option Nat)) (a b : Nat)
    (ha : chosenVehicle choice a = some true) (hb : chosenVehicle choice b = some true) :
    a = b := by
  cases choice with
  | none => simp [chosenVehicle] at ha
  | some id =>
    have h₁ : id = some a := by simpa [chosenVehicle] using ha
    have h₂ : id = some b := by simpa [chosenVehicle] using hb
    exact Option.some.inj (h₁.symm.trans h₂)

theorem deniedCouncil (g : Ground) (y : Nat) :
    councilRate g y .noAward = .value 0 := rfl

theorem fullRelief (tax : Rat) (h : 0 ≤ tax) :
    payableAfter tax 1 = .value 0 := by
  have pos : ¬ (1 : Rat) < 0 := by decide
  simp [payableAfter, Rat.not_lt.mpr h, pos, Rat.sub_self, Rat.mul_zero]

inductive Grade where | severe | pronounced | other
deriving DecidableEq, Repr

def disabilityRate : Grade → Rat
  | .severe => 1/2 | .pronounced => 1/4 | .other => 0

inductive Beneficiary where
  | person (grade : Grade)
  | representative (grade : Grade) (caresSupervisesAndMaintains : Option Bool)

def beneficiaryRate : Beneficiary → Assessment Rat
  | .person g => .value (disabilityRate g)
  | .representative .other _ => .value 0
  | .representative _ (some false) => .value 0
  | .representative g (some true) => .value (disabilityRate g)
  | .representative _ none => .missingEvidence

/-- OUG 9 Art. XIII as consolidated on 13 March. For a first claimant, the date of filing and
    the continuing validity of the proof control the relief. For a previous recipient the
    underlying documents must have been valid on 31 December of the preceding year. -/
inductive DisabilityProof where
  | unknown
  | previouslyExempt (validPreviousDec31 : Option Bool)
  | firstClaim (filed : CivilDate) (documentsValidForAssessment : Option Bool)
  | unfiled

def proofApplies (date : CivilDate) : DisabilityProof → Evidence
  | .unknown => .unknown
  | .unfiled => .no
  | .previouslyExempt valid => .fromOption valid
  | .firstClaim filed valid =>
    (.ofBool (filed.year * 12 + filed.month < date.year * 12 + date.month) : Evidence).both
      (.fromOption valid)

inductive ReliefAsset where
  | domicileBuilding (isDomicile : Option Bool) (beneficiaryShare spouseShare : Rat)
  | domicileLand (appurtenant : Option Bool) (beneficiaryShare spouseShare : Rat)
  | vehicle (owned chosen : Option Bool) (capacity : Option Nat)
deriving Repr

/-- The beneficiary must own a positive share. Only the beneficiary and spouse portions
    are relieved. A spouse-only title does not establish co-ownership by the beneficiary. -/
def domesticShare (domicile : Option Bool) (person spouse : Rat) : Assessment Rat :=
  if person < 0 || spouse < 0 || person + spouse > 1 then .inconsistent
  else if person == 0 || domicile == some false then .value 0
  else if domicile == some true then .value (person + spouse) else .missingEvidence

def assetShare : ReliefAsset → Assessment Rat
  | .domicileBuilding d p s | .domicileLand d p s => domesticShare d p s
  | .vehicle owned chosen capacity =>
    match (Evidence.fromOption owned).both ((Evidence.fromOption chosen).both
      (.fromOption (capacity.map fun cc => decide (cc < 2000)))) with
    | .no => .value 0
    | .yes => if capacity == some 0 then .inconsistent else .value 1
    | _ => .missingEvidence

def selectedDisabilityVehicle (owned : Option Bool) (vehicleId : Nat)
    (choice : Option (Option Nat)) (capacity : Option Nat) : ReliefAsset :=
  .vehicle owned (chosenVehicle choice vehicleId) capacity

/-- Art. 456(5) and 464(5). General amount for the four mandatory personal grounds
    on a whole property, including the spouse share and excluding every third-party share.
    The grade-based provisions use the same share arithmetic with their own percentages. -/
def personalPropertyExemptShare (g : Ground) (ctx : Circumstances) (person spouse : Rat) :
    Assessment Rat :=
  if ![Ground.building1o,.building1p,.land1p,.land1q].contains g then .inconsistent
  else
    let personalContext := {ctx with fact := fun f =>
      if f == .beneficiaryOrSpousePortion then some true else ctx.fact f}
    match domesticShare (some true) person spouse, assessLetter g personalContext .unknown with
    | .inconsistent, _ => .inconsistent
    | _, .outsidePeriod => .outsidePeriod
    | .value 0, _ | _, .value 0 => .value 0
    | .value share, .value rate => .value (share * rate)
    | _, _ => .missingEvidence

def disabilityDiscount (date : CivilDate) (who : Beneficiary) (asset : ReliefAsset)
    (documents : DisabilityProof) : Assessment Rat :=
  if date.year < 2026 then .outsidePeriod
  else match assetShare asset, beneficiaryRate who, proofApplies date documents with
    | .inconsistent, _, _ => .inconsistent
    | .value 0, _, _ | _, .value 0, _ | _, _, .no => .value 0
    | .value s, .value r, .yes => .value (s*r)
    | _, _, _ => .missingEvidence

/-- Historical comparison for pre-2026 fiscal years under this Code. Eligibility is a verified entitlement under the
    then-effective provision, including claimant, evidence and asset selection. The new
    cylinder cutoff and reduced percentages must not be applied to that entitlement. -/
def disabilityBefore2026 (year : Nat) (certifiedEligible : Option Bool)
    (coveredOwnershipFraction : Rat) : Assessment Rat :=
  if year < 2016 || 2026 ≤ year then .outsidePeriod
  else if coveredOwnershipFraction < 0 || 1 < coveredOwnershipFraction then .inconsistent
  else match certifiedEligible with
    | some true => .value coveredOwnershipFraction
    | some false => .value 0
    | none => .missingEvidence

inductive ListedLocality where | hg323 | hg395 | outside
deriving DecidableEq, Repr
inductive LocalityAsset where
  | domicileBuilding (owned domicile economicRoom : Bool)
  | domicileLand (appurtenantToDomicile : Bool)
  | vehicle (owned chosen : Bool)
  | art484SpecialTax (naturalPerson : Bool)

def listedLocalityDiscount (location : ListedLocality) (domiciled actuallyLives : Bool)
    (asset : LocalityAsset) : Rat :=
  let qualifies := match asset with
    | .domicileBuilding owned home economic => owned && home && actuallyLives && !economic
    | .domicileLand land => land && domiciled && actuallyLives
    | .vehicle owned chosen => owned && chosen && domiciled && actuallyLives
    | .art484SpecialTax individual => individual && domiciled
  if location != .outside && qualifies then 1/2 else 0

inductive FarmBuilding where
  | greenhouse | solarTunnel | seedbed | mushroomHouse | fodderSilo | grainSiloOrCrib | other
deriving DecidableEq, Repr

/-- Art. 456(3) concerns the qualifying building/room, not the underlying agricultural parcel. -/
def agriculturalBuildingRate (year : Nat) (building : FarmBuilding) (otherEconomicUse : Bool) :
    Assessment Rat :=
  if year < 2026 then .outsidePeriod
  else if otherEconomicUse || building == .other then .value 0
  else .value (if year ≤ 2027 then 1 else 1/2)

structure Renovation where
  acceptance : CivilDate
  structuralInterventionForResistanceAndStability : Bool
  meetsStatutoryWorksDefinition : Bool
  valueAtStart : Rat
  valueAtCompletion : Rat
deriving Repr

/-- Art. 457(6^1) and (6^2). Age changes the Art. 457 taxable value before the tax is calculated. -/
def agedTaxableValue (fiscalYear originalYear : Nat) (value : Rat)
    (renovations : List Renovation) : Assessment Rat := Id.run do
  if fiscalYear < 2026 then return .outsidePeriod
  if originalYear > fiscalYear || value < 0 then return .inconsistent
  let mut effectiveYear := originalYear
  for r in renovations do
    if r.valueAtStart ≤ 0 || r.valueAtCompletion < 0 || r.acceptance.year < originalYear then
      return .inconsistent
    if r.acceptance.serial ≤ ymd fiscalYear 1 1 && r.structuralInterventionForResistanceAndStability &&
        r.meetsStatutoryWorksDefinition && 2 * r.valueAtCompletion ≥ 3 * r.valueAtStart then
      effectiveYear := max effectiveYear r.acceptance.year
  let age := fiscalYear - effectiveYear
  return .value (value * (if age > 100 then 3/4 else if age ≥ 50 then 85/100 else 1))

/-- HP 67 only interprets the OUG 168/2022 version of former Art. 456(1)(h).
    In the consolidated text public units/family practices are at (1)(f), private units at
    (2)(n) under council and state-aid conditions. Current (1)(h) is the investment rule. -/
inductive HealthLawVersion where | oug168BeforeLaw239 | law239
deriving DecidableEq, Repr

def hp67PrivateHealth (version : HealthLawVersion) (usedByPrivateHealthUnit
    economic publicMedicalServices : Bool) : Assessment Rat :=
  match version with
  | .law239 => .outsidePeriod
  | .oug168BeforeLaw239 =>
    .value (if usedByPrivateHealthUnit && (!economic || publicMedicalServices) then 1 else 0)

/-- HP 94, cadastral law version applicable on 11 November 2022. The result is a duty to
    consider a land declaration; it does not adjudicate title. Prior declarations count
    only for the same parcel, by the enumerated titleholders, with the claim collected. -/
inductive PriorDeclarant where
  | owner | financialLessee | financialLessor | tenant | administrator | user | concessionaire | other
deriving DecidableEq, Repr
structure EarlierLandDeclaration where
  declarant : PriorDeclarant
  anotherPerson : Bool
  sameParcel : Bool
  landTaxOrChargeCollectedOnDeclaration : Bool

def hp94MustConsider (inOwnName possessionProved alreadyInLandBook : Bool)
    (earlier : List EarlierLandDeclaration) : Bool :=
  inOwnName && possessionProved && !alreadyInLandBook &&
    !(earlier.any fun d => d.anotherPerson && d.sameParcel && d.declarant != .other &&
      d.landTaxOrChargeCollectedOnDeclaration)

inductive Propulsion where
  | electric | hybrid (gramsCO2PerKm : Rat) | other
deriving Repr

/-- Art. 470(3) and (3^1). For a low-emission hybrid the input is specifically column 7;
    for other taxed vehicles it is the applicable ordinary table amount. Art. 469 remains
    independently available for a qualifying vehicle, e.g. a historical electric vehicle. -/
def vehicleTaxBeforeRelief (power : Propulsion) (tableTax : Rat)
    (establishedCouncilDiscount : Option Rat) : Assessment Rat :=
  match power with
  | .electric => .value 40
  | .other => if tableTax < 0 then .inconsistent else .value tableTax
  | .hybrid grams =>
    if grams < 0 || tableTax < 0 then .inconsistent
    else if grams > 50 then .value tableTax
    else match establishedCouncilDiscount with
      | none => .missingEvidence
      | some r => if r < 0 || r > 3/10 then .inconsistent else .value (tableTax * (1-r))

/-- OUG 9 Art. IX; OUG 26 Art. III. Overpayments are available for outstanding or
    subsequent liabilities or repayment under the ordinary settlement rules. -/
def regularisableOverpayment2026 (year : Nat) (coveredByAmendment : Bool)
    (paid recomputed : Rat) : Assessment Rat :=
  if paid < 0 || recomputed < 0 then .inconsistent
  else if year != 2026 then .outsidePeriod
  else .value (if coveredByAmendment then max 0 (paid - recomputed) else 0)


/-- Art. 489 sets a general additional rate against the statutory maximum. Neglect has
    independent, property-specific conditions and uses the ordinary tax on that asset. -/
inductive Increase where
  | general (executiveProposal councilAdoptedCriteria stampDuty494_10b : Bool)
  | untilledAgriculturalLand (precedingConsecutiveUnworkedYears : Nat) (councilConditionsMet : Bool)
  | neglectedIntravilan (urbanBoundary neglected councilCriteria individualCouncilOrder
      propertyIdentifiedByStreetNomenclature : Bool)
deriving DecidableEq, Repr

def increaseCeiling (year : Nat) (kind : Increase) : Assessment Rat :=
  if year < 2016 then .outsidePeriod else .value <| match kind with
  | .general proposed criteria stamp =>
    if proposed && criteria && !stamp then (if year < 2026 then 1/2 else 1) else 0
  | .untilledAgriculturalLand preceding hcl => if preceding ≥ 2 && hcl then 5 else 0
  | .neglectedIntravilan urban neglect criteria order identified =>
    if urban && neglect && criteria && order && identified then 5 else 0

def surchargeAmount (year : Nat) (kind : Increase) (referenceAmount : Rat)
    (adoptedRate : Option Rat) : Assessment Rat :=
  match increaseCeiling year kind with
  | .outsidePeriod => .outsidePeriod
  | .value cap =>
    if referenceAmount < 0 then .inconsistent
    else match adoptedRate with
      | none => if cap == 0 then .value 0 else .missingEvidence
      | some rate => if rate < 0 || rate > cap then .inconsistent else .value (referenceAmount * rate)
  | _ => .inconsistent

/-- OUG 9 Art. VIII authorises a downward revision only, within the statutory 15-day
    period following publication. The period status comes from the governing deadline rule. -/
def oug9MayReviseAdditionalRate (fiscalYear : Nat) (within15DayPeriod : Bool)
    (original proposed : Rat) : Bool :=
  fiscalYear == 2026 && within15DayPeriod && 0 ≤ proposed && proposed < original

structure FilingReference where
  article : Nat
  paragraph : Nat
  letter : Option Char
deriving Repr, DecidableEq

def filingObligations493 : List FilingReference := [
  ⟨461,2,none⟩, ⟨461,6,none⟩, ⟨461,7,none⟩, ⟨461,10,some 'c'⟩, ⟨461,12,none⟩, ⟨461,13,none⟩,
  ⟨466,2,none⟩, ⟨466,5,none⟩, ⟨466,7,some 'c'⟩, ⟨466,9,none⟩, ⟨466,10,none⟩,
  ⟨471,2,none⟩, ⟨471,4,none⟩, ⟨471,5,none⟩, ⟨471,6,some 'b'⟩, ⟨471,6,some 'c'⟩,
  ⟨474,7,some 'c'⟩, ⟨474,11,none⟩, ⟨478,5,none⟩, ⟨483,2,none⟩]

inductive Offence where | lateFiling | nonFiling | showTicketRules | information494
deriving DecidableEq, Repr
inductive LegalPersonality where | individual | legalEntity
deriving DecidableEq, Repr
structure FineBand where
  lowLei : Nat
  highLei : Nat
deriving DecidableEq, Repr

def statutoryBand : Offence → FineBand
  | .lateFiling => ⟨70,279⟩
  | .nonFiling => ⟨279,696⟩
  | .showTicketRules => ⟨325,1578⟩
  | .information494 => ⟨500,2500⟩

def personalityBand (o : Offence) (p : LegalPersonality) (base : FineBand) : FineBand :=
  if p == .legalEntity && o != .information494 then ⟨4*base.lowLei,4*base.highLei⟩ else base

/-- Nominal bands in the Code. For the actual payable band use the HCL-updated limits
    under Art. 493(7) for (3) and (4); (4^1) is outside both (5) and (7). -/
def nominalFine (o : Offence) (p : LegalPersonality) : FineBand :=
  personalityBand o p (statutoryBand o)

def currentFine (o : Offence) (p : LegalPersonality) (applicablePFband : Option FineBand) :
    Assessment FineBand :=
  if o == .information494 then .value (statutoryBand o)
  else match applicablePFband with
    | none => .missingEvidence
    | some b => if b.lowLei > b.highLei then .inconsistent else .value (personalityBand o p b)

inductive FilingFinding where
  | noContravention | outsideListedObligations | referCriminal | fine (o : Offence)
deriving DecidableEq, Repr

def classifyFiling (ref : FilingReference) (due asOf : Day) (submitted : Option Day)
    (criminalCircumstances : Bool) : FilingFinding :=
  if !filingObligations493.contains ref then .outsideListedObligations
  else if asOf ≤ due then .noContravention
  else match submitted with
    | some d => if d ≤ due then .noContravention
      else if criminalCircumstances then .referCriminal
      else .fine (if d ≤ asOf then .lateFiling else .nonFiling)
    | none => if criminalCircumstances then .referCriminal else .fine .nonFiling

/-- Art. 494(12): the relevant information is supplied free by the holder, including
    notaries, lawyers, enforcement officers, police, customs, registry and population services.
    The requester is the specialist local authority department establishing the tax facts. -/
structure InformationRequest where
  competentLocalTaxDepartment : Bool
  fiscallyRelevantOrForIdentifyingTaxpayerOrProperty : Bool
  recipientHoldsInformation : Bool
  receiptDay : Day

def mustSupplyFree (r : InformationRequest) : Bool :=
  r.competentLocalTaxDepartment && r.fiscallyRelevantOrForIdentifyingTaxpayerOrProperty &&
    r.recipientHoldsInformation

def workdaysBefore (received tested : Day) (workingDay : Day → Bool) : Nat :=
  ((List.range (tested - received - 1).toNat).filter fun (n : Nat) =>
    workingDay (received + 1 + (n : Int))).length

def informationOffence (r : InformationRequest) (asOf : Day) (delivered : Option Day)
    (workingDay : Day → Bool) : Bool :=
  let checkDay := match delivered with | some d => min d asOf | none => asOf
  mustSupplyFree r && workdaysBefore r.receiptDay checkDay workingDay ≥ 15

inductive EnforcementOfficer where | mayor | empoweredLocalOfficer | other
deriving DecidableEq, Repr

/-- Art. 493(1),(6),(8). Other disciplinary/criminal liability is governed by its own law.
    OG 2/2001 governs the contraventions recorded and sanctioned by these officers. -/
def mayRecordAndSanction (officer : EnforcementOfficer) : Bool := officer != .other

inductive Receipt where
  | building | land | vehicle | heavyRoadVehicle (bucharest : Bool)
  | chapterV | countyPresidentUrbanismOrBuildingPermitWithCommuneMayorOpinion
  | advertisingDisplay | show | publicEquipmentOrSpace | slowVehicle | latePayment | stampDuty
  | otherLocal
deriving Repr, DecidableEq

inductive Budget where
  | localUat | buildingLocation | landLocation | registrationUat | county | sector
  | bucharestCity | commune | displayLocation | performanceLocation | equipmentOrPublicPlace
deriving Repr, DecidableEq

structure BudgetAllocation where
  shares : List (Budget × Rat)
  restrictedToLocalAndCountyRoads : Bool
deriving Repr, DecidableEq

/-- Art. 494(1)-(10): the associated fines and late charges follow the origin where specified. -/
def allocate494 : Receipt → BudgetAllocation
  | .building => ⟨[(.buildingLocation,1)],false⟩
  | .land => ⟨[(.landLocation,1)],false⟩
  | .vehicle | .slowVehicle => ⟨[(.registrationUat,1)],false⟩
  | .heavyRoadVehicle false => ⟨[(.registrationUat,3/5),(.county,2/5)],true⟩
  | .heavyRoadVehicle true => ⟨[(.sector,3/5),(.bucharestCity,2/5)],true⟩
  | .countyPresidentUrbanismOrBuildingPermitWithCommuneMayorOpinion => ⟨[(.commune,1/2),(.county,1/2)],false⟩
  | .advertisingDisplay => ⟨[(.displayLocation,1)],false⟩
  | .show => ⟨[(.performanceLocation,1)],false⟩
  | .publicEquipmentOrSpace => ⟨[(.equipmentOrPublicPlace,1)],false⟩
  | .chapterV | .latePayment | .stampDuty | .otherLocal => ⟨[(.localUat,1)],false⟩

/-- Art. 495 is a 2016 transition. Each deadline is expressed in the civil time scale;
    the 60-day periods run from publication of the Code, not from 1 January 2016. -/
inductive Declaration495 where
  | individualBuilding (ownedDec31_2015 nonResidentialOrMixed : Bool)
  | corporateBuilding (ownedDec31_2015 : Bool)
  | deregisteredVehicle (heldDec31_2015 lawfullyDeregistered : Bool)
deriving Repr, DecidableEq

def transitionFilingDue (fiscalYear : Nat) (kind : Declaration495) : Option Day :=
  let applies := match kind with
    | .individualBuilding owned useType => owned && useType
    | .corporateBuilding owned | .deregisteredVehicle owned true => owned
    | .deregisteredVehicle _ false => false
  if fiscalYear == 2016 && applies then some (ymd 2016 5 31) else none

def transitionReliefStart (fiscalYear : Nat) (issued filed : Day) : Option Day :=
  if fiscalYear == 2016 && issued ≤ filed && issued ≤ ymd 2015 12 31 && filed ≤ ymd 2016 3 31
    then some (ymd 2016 1 1) else none

inductive Authority495 where | localCouncil | bucharestGeneralCouncil | mayor | secretaryOrDesignee
deriving Repr, DecidableEq
def transitionAuthority (bucharest dissolved mayorLegallyUnavailable countyFinanceOpinion : Bool) :
    Option Authority495 :=
  if !dissolved then some (if bucharest then .bucharestGeneralCouncil else .localCouncil)
  else if !mayorLegallyUnavailable then some .mayor
  else if countyFinanceOpinion then some .secretaryOrDesignee else none

/-- (a) joint ministerial declaration model and (f)-(g) 2016 local rates have a 60-day
    publication-relative period. Substitute decisions under (g) must be made public. -/
def transitionPeriodDays : Nat := 60
def transitionMustPublish (a : Authority495) : Bool := a == .mayor || a == .secretaryOrDesignee

def firstIndexation495 (effectiveYear assessmentYear inflationYear : Nat) (inflation : Rat) : Bool :=
  effectiveYear == 2017 && assessmentYear == 2018 && inflationYear == 2016 && inflation > 0


inductive Charge where
  | building | land | vehicle | chapterVDocument | special484 | otherLocal
deriving Repr, DecidableEq

def Ground.charge (g : Ground) : Charge :=
  match g.reference.article with
  | 456 => .building | 464 => .land | 469 => .vehicle
  | 476 => .chapterVDocument | 485 => .special484 | _ => .otherLocal

/-- Assess a particular legal basis against its tax. Hotel/campsite operation alone
    supplies no personal status in Art. 485 and cannot turn a Chapter V fee into an Art. 484 tax. -/
def taxAfterLetter (charge : Charge) (g : Ground) (before : Rat) (ctx : Circumstances)
    (decision : CouncilEvidence) : Assessment Rat :=
  if before < 0 then .inconsistent
  else if g.charge != charge then .value before
  else match assessLetter g ctx decision with
    | .value r => payableAfter before r
    | .missingEvidence => .missingEvidence
    | .unresolvedReference => .unresolvedReference
    | .inconsistent => .inconsistent
    | .outsidePeriod => .outsidePeriod

/-- Entries in force as published, distinct from the period to which the enacted changes
    apply. OUG 9 Art. XIII (as amended on 13 March) and OUG 26 Art. IV reach the whole of
    fiscal 2026, subject to the first-claim filing rule in OUG 9. -/
inductive Instrument where | oug9 | oug26 | hp67 | hp94
deriving Repr, DecidableEq
def publicationDay : Instrument → Day
  | .oug9 => ymd 2026 2 27
  | .oug26 => ymd 2026 4 16
  | .hp67 => ymd 2026 7 15
  | .hp94 => ymd 2026 11 20

def amendmentCovers2026 (law : Instrument) (knowledgeDay : Day) (incomeYear : Nat) : Bool :=
  (law == .oug9 || law == .oug26) && incomeYear == 2026 && publicationDay law ≤ knowledgeDay

inductive FilingPayload495 where
  | individualBuildingOnJointMinisterialForm
  | corporateBuildingUseAndTaxableValue
  | transportWithDeregistrationEvidence

def required2016Declaration (year : Nat) (kind : Declaration495) : Option (FilingPayload495 × Day) :=
  (transitionFilingDue year kind).map fun deadline => (match kind with
    | .individualBuilding .. => .individualBuildingOnJointMinisterialForm
    | .corporateBuilding .. => .corporateBuildingUseAndTaxableValue
    | .deregisteredVehicle .. => .transportWithDeregistrationEvidence, deadline)

/-- Laws of the calculations independently of the concrete examples. -/
theorem noDiscountOnThirdPartyPortion (q : Rat) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    domesticShare (some true) 0 q = .value 0 := by
  simp [domesticShare, Rat.zero_add, Rat.not_lt.mpr hq, Rat.not_lt.mpr h1]

theorem pjFineFourfold (o : Offence) (h : o ≠ .information494) :
    nominalFine o .legalEntity =
      ⟨4*(statutoryBand o).lowLei,4*(statutoryBand o).highLei⟩ := by
  cases o <;> simp_all [nominalFine, personalityBand]

theorem informationFineIndependent (person : LegalPersonality) (band : Option FineBand) :
    currentFine .information494 person band = .value ⟨500,2500⟩ := by rfl

theorem protectedCadastre (own proven : Bool) (prior : List EarlierLandDeclaration) :
    hp94MustConsider own proven true prior = false := by simp [hp94MustConsider]

theorem noHistoricInterpretationOnCurrentLetter (p e m : Bool) :
    hp67PrivateHealth .law239 p e m = .outsidePeriod := rfl

theorem afterTwoUnworkedYears (year n : Nat) (hy : 2016 ≤ year) (hn : 2 ≤ n) :
    increaseCeiling year (.untilledAgriculturalLand n true) = .value 5 := by
  simp [increaseCeiling, Nat.not_lt.mpr hy, hn]

theorem allocationConserves (origin : Receipt) :
    (((allocate494 origin).shares.map Prod.snd).sum : Rat) = 1 := by
  cases origin <;> first | decide +kernel | rename_i b; cases b <;> decide +kernel

theorem familyAndThirdParty (date : CivilDate) (h : 2026 ≤ date.year) :
    disabilityDiscount date (.person .severe) (.domicileLand (some true) (1/3) (1/3))
      (.previouslyExempt (some true)) = .value (1/3) := by
  simp only [disabilityDiscount, Nat.not_lt.mpr h, ↓reduceIte, proofApplies]
  decide +kernel

private def jan26 : CivilDate := ⟨2026,1,1,by decide⟩
private def mar26 : CivilDate := ⟨2026,3,31,by decide⟩
private def apr26 : CivilDate := ⟨2026,4,1,by decide⟩
private def dec25 : CivilDate := ⟨2025,12,31,by decide⟩

private def documented (positive : List Fact) (date : CivilDate) : Circumstances :=
  ⟨date, fun k => some (positive.contains k), fun _ => .didNotOccur, some .buildingAuthorisation⟩

private def award (g : Ground) (rate : Rat) : CouncilEvidence :=
  .grant ⟨g,dec25,2026,2,rate,true,true,50,1000,some true,some true,some true⟩

theorem publicAndEconomicRooms :
    assessLetter .building1a (documented [.stateOrMunicipalDomain,.economic] jan26) .unknown = .value 0 ∧
    assessLetter .building1a (documented [.stateOrMunicipalDomain,.economic,.counterpartyPublicLaw] jan26)
      .unknown = .value 1 ∧
    assessLetter .land1a (documented [.stateOrMunicipalDomain,.economic,.counterpartyPublicLaw] jan26)
      .unknown = .value 0 ∧
    assessLetter .building1e (documented [.accreditedOrProvisionallyAuthorisedSchool,.economic,
      .tuitionMealsOrStudentHousing] jan26) .unknown = .value 1 ∧
    assessLetter .building1f (documented [.lawfulFamilyMedicineOffice,.economic] jan26) .unknown = .value 0
    := by decide +kernel

theorem personalGroundsAndChoice :
    personalPropertyExemptShare .building1p
        (documented [.domicileOfBeneficiary,.ownedOrCoowned,.warVeteranOrQualifyingWidow] jan26)
        (1/3) (1/2) = .value (5/6) ∧
    chosenVehicle (some (some 17)) 17 = some true ∧
    chosenVehicle (some (some 17)) 18 = some false ∧ chosenVehicle none 17 = none := by decide +kernel

theorem healthAndInvestmentVintages :
    hp67PrivateHealth .oug168BeforeLaw239 true true true = .value 1 ∧
    hp67PrivateHealth .oug168BeforeLaw239 true true false = .value 0 ∧
    assessLetter .building1h (documented [.privateHealthUnit] jan26) .unknown = .value 0 ∧
    assessLetter .building2n (documented [.privateHealthUnit,.economic,.healthSectorIncome,.stateAidCompliant] jan26)
      (.noAward) = .value 0 ∧
    assessLetter .building2n (documented [.privateHealthUnit,.economic,.healthSectorIncome,.stateAidCompliant] jan26)
      (award .building2n (3/5)) = .value (3/5) := by decide +kernel

theorem exactInvestmentWindow :
    let ctx := documented [.newInvestmentBuilding,.manufacturingStorageOrLogistics,.finalReceptionReport,
      .stateAidCompliant] jan26
    let received := fun (_ : Event) => EventEvidence.occurred dec25
    assessLetter .building1h {ctx with event := received} .unknown = .value 1 ∧
    assessLetter .building1h {ctx with event := received, assessmentDate := ⟨2027,12,31,by decide⟩}
      .unknown = .value 1 ∧
    assessLetter .building1h {ctx with event := received, assessmentDate := ⟨2028,1,1,by decide⟩}
      .unknown = .value 0 := by decide +kernel

theorem socialMinorityAndAgriculture :
    assessLetter .building1q (documented [.socialServicesByNgoOrSocialEnterpriseProvider,.receivedForFreeUse] jan26)
      .noAward = .value 1 ∧
    assessLetter .land1s (documented [.publicUtilityMinorityOrganisation,.grantedByPublicBody,.economic] jan26)
      .unknown = .value 0 ∧
    agriculturalBuildingRate 2026 .grainSiloOrCrib false = .value 1 ∧
    agriculturalBuildingRate 2027 .grainSiloOrCrib false = .value 1 ∧
    agriculturalBuildingRate 2028 .grainSiloOrCrib false = .value (1/2) ∧
    agriculturalBuildingRate 2026 .grainSiloOrCrib true = .value 0 ∧
    assessLetter .land2m (documented [.builtUpFootprintOfListedMonument] jan26)
      (award .land2m 1) = .unresolvedReference := by decide +kernel

theorem disabilityBoundaries :
    let previous := DisabilityProof.previouslyExempt (some true)
    let filed := DisabilityProof.firstClaim mar26 (some true)
    let car := fun cc => ReliefAsset.vehicle (some true) (some true) (some cc)
    disabilityBefore2026 2025 (some true) 1 = .value 1 ∧
    disabilityDiscount jan26 (.person .severe) (car 1999) previous = .value (1/2) ∧
    disabilityDiscount jan26 (.person .pronounced) (car 1999) previous = .value (1/4) ∧
    disabilityDiscount jan26 (.person .severe) (car 2000) previous = .value 0 ∧
    disabilityDiscount jan26 (.person .severe) (.vehicle (some true) (some false) (some 1200)) previous = .value 0 ∧
    disabilityDiscount mar26 (.representative .severe (some true)) (car 1800) filed = .value 0 ∧
    disabilityDiscount apr26 (.representative .severe (some true)) (car 1800) filed = .value (1/2) ∧
    disabilityDiscount apr26 (.representative .severe none) (car 1800) filed = .missingEvidence ∧
    disabilityDiscount apr26 (.person .pronounced) (.domicileBuilding (some true) (1/4) (1/2))
      previous = .value (3/16) := by decide +kernel

theorem ageThresholdsAndRenovations :
    let work := fun (endValue : Rat) => Renovation.mk dec25 true true 100 endValue
    agedTaxableValue 2026 1977 100 [] = .value 100 ∧
    agedTaxableValue 2026 1976 100 [] = .value 85 ∧
    agedTaxableValue 2026 1926 100 [] = .value 85 ∧
    agedTaxableValue 2026 1925 100 [] = .value 75 ∧
    agedTaxableValue 2026 1925 100 [work 149] = .value 75 ∧
    agedTaxableValue 2026 1925 100 [work 150] = .value 100 := by decide +kernel

theorem transportAndPermits :
    vehicleTaxBeforeRelief .electric 0 none = .value 40 ∧
    vehicleTaxBeforeRelief (.hybrid 50) 100 (some (3/10)) = .value 70 ∧
    vehicleTaxBeforeRelief (.hybrid 51) 100 (some (3/10)) = .value 100 ∧
    taxAfterLetter .vehicle .vehicle1c 40 (documented [.statutoryHistoricalVehicle] jan26) .noAward = .value 0 ∧
    assessLetter .vehicle2b (documented [.passengerRiverVesselBoatOrSkiff,
      .transportsResidentsOfDeltaBrailaOrBaltaIalomitei] jan26) (award .vehicle2b (51/100)) = .inconsistent ∧
    assessLetter .permit1g {(documented [.concessionMotorwayOrRailway] jan26) with
      document := some .urbanismCertificate} .noAward = .value 0 ∧
    assessLetter .special2a (documented [.individualDomiciledHG323] jan26) .noAward = .value (1/2) ∧
    taxAfterLetter .chapterVDocument .special2a 100 (documented [.individualDomiciledHG323] jan26)
      .unknown = .value 100 := by decide +kernel

theorem possessorEvidence :
    hp94MustConsider true true false [] = true ∧
    hp94MustConsider true false false [] = false ∧
    hp94MustConsider true true false [⟨.financialLessor,true,true,true⟩] = false ∧
    hp94MustConsider true true false [⟨.owner,true,true,false⟩] = true ∧
    hp94MustConsider true true false [⟨.owner,true,false,true⟩] = true := by decide +kernel

theorem sanctionsAndTime :
    nominalFine .lateFiling .individual = ⟨70,279⟩ ∧ nominalFine .lateFiling .legalEntity = ⟨280,1116⟩ ∧
    nominalFine .nonFiling .legalEntity = ⟨1116,2784⟩ ∧ nominalFine .showTicketRules .legalEntity = ⟨1300,6312⟩ ∧
    nominalFine .information494 .legalEntity = ⟨500,2500⟩ ∧
    classifyFiling ⟨478,5,none⟩ 10 12 (some 11) false = .fine .lateFiling ∧
    classifyFiling ⟨478,5,none⟩ 10 12 none false = .fine .nonFiling ∧
    classifyFiling ⟨478,5,none⟩ 10 12 none true = .referCriminal ∧
    informationOffence ⟨true,true,true,0⟩ 15 none (fun _ => true) = false ∧
    informationOffence ⟨true,true,true,0⟩ 16 none (fun _ => true) = true ∧
    increaseCeiling 2025 (.general true true false) = .value (1/2) ∧
    increaseCeiling 2026 (.general true true false) = .value 1 ∧
    increaseCeiling 2026 (.general true true true) = .value 0 ∧
    surchargeAmount 2026 (.untilledAgriculturalLand 1 true) 100 (some 5) = .inconsistent ∧
    surchargeAmount 2026 (.neglectedIntravilan true true true true true) 100 (some 5) = .value 500 ∧
    transitionReliefStart 2016 (ymd 2015 12 31) (ymd 2016 3 31) = some (ymd 2016 1 1) ∧
    transitionFilingDue 2026 (.corporateBuilding true) = none := by decide +kernel

end RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra

