-- ABOUTME: Implements Fiscal Code Title IX Arts. 477, 479, 480-483, 484-487, and 488 (Advertising, Shows, Special & Other Local Taxes, Fiduciary Contracts).
-- ABOUTME: Provides verified calculators with 2025-2032 CPF Art. 75 rollovers, indexed local-fee limits, council rates with Art. 489 additional rates, HG 1/2016 rounding, and universal theorems.

import RoFiscal.Resolve.Resolve
import RoFiscal.Parameters.LocalTaxes
import RoFiscal.Articles.Art489_495s2
import RoFiscal.Articles.Art467
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art477_488

open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.Articles.Art467 (LandTerritory LandBudgetDestination)
open RoFiscal.Articles.Art478 (BucharestSector)
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict)

/-!
## 1. Corpus Source Pins (10 Dec 2026 Official Snapshot — All 36 Leaves of Arts. 477 & 479–488)
-/

private def art477_488SourcePins : List Cite := [
  { art := 47700, para := 100, textSha := 0x75452896b8be54ada2169cf4cb9cc8a25a8087ddcc03130bc831f4705e9bc65d }, -- 477(1)
  { art := 47700, para := 200, textSha := 0xd5e12c51a4d0c4f6eac4e8f94652d8338415fb195d8e1418a880f772224b0f26 }, -- 477(2)
  { art := 47700, para := 300, textSha := 0x42425f884b4a7562a15ce99284cdd722559458247ba859cbd2efcb192d987d05 }, -- 477(3)
  { art := 47700, para := 400, textSha := 0x17382c3372421a370fd5ee663003b6a0f6f9cf3759878810452b608a4dbee06e }, -- 477(4)
  { art := 47700, para := 500, textSha := 0x9c288b53dfaa7d57d156b8c61b469e24c1b8bac5eb0b3e423691950cb441dfcb }, -- 477(5)
  { art := 47700, para := 600, textSha := 0x9123bbe59d3c0f8804eabfe3e85ee96b1fd829518309275f1c84e6cbb742599b }, -- 477(6)
  { art := 47700, para := 700, textSha := 0x7356e7642385f487f3477fc8a638f32126eaf53f0b1ee08f16e1cba0d319e514 }, -- 477(7)
  { art := 47900, para := 100, textSha := 0x6d2553f687b64012ae9a1be21d423d9a85902d08494d6a282328921df0ad449e }, -- 479(1)
  { art := 47900, para := 200, textSha := 0x627b5cdd16d3b74dcc6d6f547a0e92b1e20510fb39e9b38e690fd638a7e6f469 }, -- 479(2)
  { art := 47900, para := 300, textSha := 0xf31a0fe52a23f6bf2bff75e0633dc4af72c8aa6110d411b09d62238bec4a222e }, -- 479(3)
  { art := 47900, para := 400, textSha := 0x1914d3dea80204399023bb1b452b97d2d54e4369254cbdc4cb4a4537e4ba1e9f }, -- 479(4)
  { art := 47900, para := 500, textSha := 0x07d11e7ba7c9ec5e6921b15a4bf97df86f305956eca69fd5c956333fc27f4321 }, -- 479(5)
  { art := 48000, para := 100, textSha := 0xf4ab631ab3556a3ef1188090b6dc497cc0a157158fa4dc3708bfda7e27bd2577 }, -- 480(1)
  { art := 48000, para := 200, textSha := 0x3b012fec647755f2dcf4ece10c739ea9dd119c3e0091a5beb1ad1439562bd086 }, -- 480(2)
  { art := 48100, para := 100, textSha := 0x73b807cf41ad4678126f2df7109ccd24f328ae914bbcf7fe02088933722f11e1 }, -- 481(1)
  { art := 48100, para := 200, textSha := 0x562682bd5a85a16c9e59b1e58bdbd482e7ac4bfffca0a23dca6c4a3648596457 }, -- 481(2)
  { art := 48100, para := 300, textSha := 0xac64f937438b69cf0b9d7d08aad0353b9c74514187dff1e84a4f65d4d312a392 }, -- 481(3)
  { art := 48100, para := 400, textSha := 0x456c4fa240dabd815d74b74a61903a0ce432e7aebd4bc6cd6f0b37aa0a0a5eeb }, -- 481(4)
  { art := 48200, para := 0,   textSha := 0x3dd14c548946c1776dd80c5e57f3ce85257fe2e10bf9ff13e73ad2d66decb394 }, -- 482
  { art := 48300, para := 100, textSha := 0x7fa339a701f73c75e2a8052e5674609004e8301eb412c22b14ad69ead4cb641c }, -- 483(1)
  { art := 48300, para := 200, textSha := 0x29ba11faccef3cfbe5b7acd447a737371048017feda4f9f34abec7c5f433b335 }, -- 483(2)
  { art := 48300, para := 300, textSha := 0xe77fd50cea0d6ffceb3b572dc02da6bc0b80025f0b9cf7d678e07257dac9f297 }, -- 483(3)
  { art := 48400, para := 100, textSha := 0x4f17349cf79004104f5a44669394b91f96b8123e95dbce5d7b93db9281b9d637 }, -- 484(1)
  { art := 48400, para := 200, textSha := 0x83c01459409d084ce4c6b3d58e0291f65ebfed875fe2d4ec8dabd2fd871a144c }, -- 484(2)
  { art := 48400, para := 300, textSha := 0xde67360bc2fe9b55cc5752424988f981d035528c11542152a9263e3fdb9f9cdc }, -- 484(3)
  { art := 48400, para := 400, textSha := 0xeeeb4aaf7499c051769011e563762c123de0d776aeef7274583bd6e65520fa52 }, -- 484(4)
  { art := 48500, para := 100, textSha := 0x9576191c3144153b682427388d07592b3aff643b8ddba1a67eac9a33153e8387 }, -- 485(1)
  { art := 48500, para := 200, textSha := 0xc383f610880a42f682415b37d40831112bbaa80388459b3bce3e00ed103e39db }, -- 485(2)
  { art := 48600, para := 100, textSha := 0x483eaf5884a9f8f5e222ae52badea455e15b70979d15e29224749e3d2b7d49ae }, -- 486(1)
  { art := 48600, para := 200, textSha := 0xc41ead40354449683bb7d85269bd1b40b768afd660fd2447818f73978c80bdb2 }, -- 486(2)
  { art := 48600, para := 300, textSha := 0x0e66a9239a6e65d2595f0ee8f2fa6c5c3a90b6603897e9bc838aa6bdd0adbe63 }, -- 486(3)
  { art := 48600, para := 400, textSha := 0xbccb88ede96b8172999a27a4993bd1eb7d02bb87d842029de031759cc7c63174 }, -- 486(4)
  { art := 48600, para := 500, textSha := 0x00f9c9326aae0827a767ab7768206567df18462ce6408df703ca1c0a322ca90b }, -- 486(5)
  { art := 48600, para := 600, textSha := 0x81041c81a47bbe24254ba980d0b6aa2959a80ae08f889b0cfa39974decd8d72c }, -- 486(6)
  { art := 48700, para := 0,   textSha := 0x568cd341d8f2535d1114d4f0e7e9cd8212d2fcdf69322aa044373ca80d5252a2 }, -- 487
  { art := 48800, para := 0,   textSha := 0xe76e04e128bceb9c6e6309367b38eb63b4abbd99b9eff4b9aff6800b5473ea35 }  -- 488
]

private def pinMatchesTree (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T10.tree.find c.art with
  | none => false
  | some a =>
      if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
      | none => false
      | some p => p.textSha == c.textSha

theorem art477_488_source_pins_verified :
    art477_488SourcePins.all pinMatchesTree = true := by
  decide +kernel

/-!
## 2. Shared Helpers (Territory Routing, Following-Month 10th Deadline, VAT, Art. 489 Additional Rate, Ceiling)
-/

private def routeBudget : LandTerritory → LandBudgetDestination
  | .commune u => .communeLocalBudget u
  | .town u => .townLocalBudget u
  | .municipality u => .municipalityLocalBudget u
  | .bucharestSector s => .bucharestSectorLocalBudget s

private def tenthOfFollowingMonth (y : Nat) (m : Nat) : Day :=
  if m < 12 then ymd (y : Int) (m + 1) 10
  else ymd ((y + 1 : Nat) : Int) 1 10

private def addMonthsYM (y m offset : Nat) : Nat × Nat :=
  let total := (m - 1) + offset
  (y + total / 12, (total % 12) + 1)

/-- Amount without VAT. `missingKey` is the missing input fact raised when the VAT rate is unknown. -/
private def withoutVat (conflictId : Nat) (missingKey : FactKey) (amount : Rat) (includesVat : Bool) (vatRate : Option Rat) : Verdict Rat :=
  if !includesVat then .value amount
  else match vatRate with
    | none => .blocked (.missing [missingKey])
    | some v => if v < 0 || 1 < v then .blocked (.conflict conflictId conflictId) else .value (amount / (1 + v))

private abbrev firstCoveredTaxYear : Nat := 2025

/-- `Art. 489(2)` additional rate: read from `Parameters.LocalTaxes.localAdditionalQuotaCap` (`50%` before 2026,
    `100%` from 2026 under `Legea nr. 239/2025 Art. XII pct. 48`). An unknown rate raises `missingKey`. -/
private def art489AdditionalRate (conflictArt year : Nat) (missingKey : FactKey) (rate : Option Rat) : Verdict Rat :=
  let cap : Rat := (RoFiscal.Parameters.LocalTaxes.localAdditionalQuotaCap.stepOn (ymd (year : Int) 1 1)).value.toRat
  match rate with
  | none => .blocked (.missing [missingKey])
  | some s =>
      if s < 0 || cap < s then .blocked (.conflict conflictArt 48902)
      else .value s

private def ceilPosRat (q : Rat) : Nat :=
  ((q.num + (q.den : Int) - 1) / (q.den : Int)).toNat

/-!
## 3. Article 477 — Advertising Services Tax (`Art. 477(1)-(7)`, `Art. 479(1)`, `HG IX pct. 149 & 169`)
-/

inductive Art477AdvertisingChannel where
  | writtenPrintPress
  | radioBroadcast
  | televisionBroadcast
  | internetMassMedia
  | displayOnMeansOfTransport
  | otherNonMassMediaAdvertising
deriving DecidableEq, Repr

inductive Art477ExemptionOrScopeStatus where
  | taxableAdvertisingService
  | outsideRomaniaArt477_1
  | noContractOrAgreementArt477_1
  | exemptMassMediaCaenArt477_1_2
  | exemptPublicInstitutionNonEconomicArt479_1
  | exemptDisplayOnOrdinaryVehicleArt479_5
deriving DecidableEq, Repr

inductive Art477ObligorRole where
  | noneNotTaxable
  | serviceBeneficiaryArt477_1
  | advertisingProviderDeclaresAndPaysArt477_7
deriving DecidableEq, Repr

structure Art477MonthlyDue where
  validityYear : Nat
  validityMonth : Nat
  statutoryDueDay : Day
  effectiveDueDay : Day
  taxRoundedLei : Int
deriving DecidableEq, Repr

structure Art477AdvertisingResult where
  taxable : Bool
  status : Art477ExemptionOrScopeStatus
  statutorilyLiablePartyArt477_1 : Art477ObligorRole
  declaringAndPayingPartyArt477_7 : Art477ObligorRole
  recipientLocalBudgetArt477_3 : Option LandBudgetDestination
  monthlyTaxableBaseExclVatLei : Rat
  effectiveRateApplied : Rat
  monthlyTaxExactLei : Rat
  monthlyTaxRoundedLei : Int
  monthlyDeadlines : List Art477MonthlyDue
deriving DecidableEq, Repr

private def buildArt477DeadlinesAux
    (startY startM : Nat) (monthlyRoundedLei : Int) (offset remaining : Nat) :
    Verdict (List Art477MonthlyDue) :=
  match remaining with
  | 0 => .value []
  | r + 1 =>
      let (yy, mm) := addMonthsYM startY startM offset
      let statDay := tenthOfFollowingMonth yy mm
      Core.Verdict.bind (evalNextWorkingDayVerdict statDay) fun effDay =>
        let row : Art477MonthlyDue := ⟨yy, mm, statDay, effDay, monthlyRoundedLei⟩
        Core.Verdict.bind (buildArt477DeadlinesAux startY startM monthlyRoundedLei (offset + 1) r) fun tail =>
          .value (row :: tail)

private def isMassMediaChannel : Art477AdvertisingChannel → Bool
  | .writtenPrintPress | .radioBroadcast | .televisionBroadcast | .internetMassMedia => true
  | .displayOnMeansOfTransport | .otherNonMassMediaAdvertising => false

private def art477NotDue (status : Art477ExemptionOrScopeStatus) : Verdict Art477AdvertisingResult :=
  .value ⟨false, status, .noneNotTaxable, .noneNotTaxable, none, 0, 0, 0, 0, []⟩

/-- Evaluate Fiscal Code `Art. 477(1)-(7)` advertising services tax. Any fact that settles the scope or an
    exemption is applied before an unknown fact is asked, and scope is settled before amounts and months are
    checked. The payment is the one for a single billing month; the same payment, council rate and additional
    rate apply to every scheduled month. The base excludes VAT and includes decoration and maintenance
    (`HG IX pct. 149`). The whole-leu tax follows `HG IX pct. 11 lit. n)`. Each month is declared and paid by
    the provider by the 10th of the following month (`Art. 477(7)` + `CPF Art. 75`). -/
def evalArt477AdvertisingServicesTaxAndSchedule
    (beneficiaryReceivesServicesInRomania : Option Bool)
    (basedOnContractOrAgreementWithAnotherPerson : Option Bool)
    (beneficiaryIsPublicInstitution : Bool)
    (publicInstitutionAdvertisesEconomicActivity : Option Bool)
    (channel : Art477AdvertisingChannel)
    (massMediaMatchesCaenAdvertisingAgency : Option Bool)
    (vehicleConstructedForAdvertising : Option Bool)
    (serviceLocation : LandTerritory)
    (monthlyServicePaymentLei : Rat)
    (monthlyDecorationAndMaintenanceLei : Rat)
    (amountsIncludeVat : Bool)
    (vatRateIfVatIncluded : Option Rat)
    (councilRateOpt : Option Rat)
    (art489AdditionalRateOpt : Option Rat)
    (contractEffectiveYear : Nat)
    (contractEffectiveMonth : Nat)
    (billingMonthsCount : Nat) : Verdict Art477AdvertisingResult :=
  let massMedia := isMassMediaChannel channel
  let onVehicle := channel == .displayOnMeansOfTransport
  if beneficiaryReceivesServicesInRomania == some false then art477NotDue .outsideRomaniaArt477_1
  else if basedOnContractOrAgreementWithAnotherPerson == some false then art477NotDue .noContractOrAgreementArt477_1
  else if beneficiaryReceivesServicesInRomania == none || basedOnContractOrAgreementWithAnotherPerson == none then
    let missing : List FactKey :=
      (if beneficiaryReceivesServicesInRomania.isNone then [FactKey.inputFact "beneficiary_receives_services_in_romania" []] else []) ++
      (if basedOnContractOrAgreementWithAnotherPerson.isNone then [FactKey.inputFact "based_on_contract_or_agreement_with_another_person" []] else [])
    .blocked (.missing missing)
  else if massMedia && massMediaMatchesCaenAdvertisingAgency == some true then
    art477NotDue .exemptMassMediaCaenArt477_1_2
  else if beneficiaryIsPublicInstitution && publicInstitutionAdvertisesEconomicActivity == some false then
    art477NotDue .exemptPublicInstitutionNonEconomicArt479_1
  else if onVehicle && vehicleConstructedForAdvertising == some false then
    art477NotDue .exemptDisplayOnOrdinaryVehicleArt479_5
  else if massMedia && massMediaMatchesCaenAdvertisingAgency == none then
    .blocked (.missing [FactKey.inputFact "mass_media_matches_caen_advertising_agency" []])
  else if beneficiaryIsPublicInstitution && publicInstitutionAdvertisesEconomicActivity == none then
    .blocked (.missing [FactKey.inputFact "public_institution_advertises_economic_activity" []])
  else if onVehicle && vehicleConstructedForAdvertising == none then
    .blocked (.missing [FactKey.inputFact "vehicle_constructed_for_advertising" []])
  else if monthlyServicePaymentLei < 0 || monthlyDecorationAndMaintenanceLei < 0 then
    .blocked (.conflict 47706 47706)
  else if contractEffectiveMonth < 1 || 12 < contractEffectiveMonth || billingMonthsCount == 0 then
    .blocked (.conflict 47707 47707)
  else
    Core.Verdict.bind (withoutVat 47706 (FactKey.inputFact "vat_rate_if_vat_included_pct" []) (monthlyServicePaymentLei + monthlyDecorationAndMaintenanceLei)
        amountsIncludeVat vatRateIfVatIncluded) fun base =>
      match councilRateOpt with
      | none => .blocked (.missing [FactKey.inputFact "council_rate_opt_pct" []])
      | some baseRate =>
          if baseRate < 1 / 100 || 3 / 100 < baseRate then .blocked (.conflict 47705 47705)
          else
            Core.Verdict.bind (art489AdditionalRate 47705 contractEffectiveYear (FactKey.inputFact "art489_additional_rate_opt_pct" []) art489AdditionalRateOpt) fun additional =>
              let rate : Rat := baseRate * (1 + additional)
              let due := RoFiscal.Articles.TitleIX_Rem.roundPercentTaxWithArt489 base rate (some additional)
              Core.Verdict.bind (buildArt477DeadlinesAux contractEffectiveYear contractEffectiveMonth due 0 billingMonthsCount)
                fun dues =>
                .value ⟨true, .taxableAdvertisingService, .serviceBeneficiaryArt477_1,
                  .advertisingProviderDeclaresAndPaysArt477_7, some (routeBudget serviceLocation),
                  base, rate, base * rate, due, dues⟩

/-!
## 4. Article 479 — Advertising & Display Exemptions (`Art. 479(1)-(5)`)
-/

inductive Art479TaxKind where
  | advertisingServicesArt477
  | displayFeeArt478
deriving DecidableEq, Repr

inductive Art479PublicUtilityOrMarkingKind where
  | noneCommercialAdvertising
  | energyInstallationIdentification
  | warningMarking
  | trafficMarking
  | publicUtilityInformation
  | educationalInformation
deriving DecidableEq, Repr

inductive Art479ExemptionGround where
  | notExempt
  | publicInstitutionNonEconomicArt479_1
  | panelRentedOutArt479_2TenantOwesArt477
  | placedInsideBuildingArt479_3
  | energyWarningTrafficPublicOrEducationalArt479_4
  | nonAdvertisingTransportVehicleArt479_5
deriving DecidableEq, Repr

structure Art479ExemptionResult where
  exemptFromQueriedTax : Bool
  exemptionGround : Art479ExemptionGround
  art477TaxShiftedToTenantUnderArt479_2 : Bool
deriving DecidableEq, Repr

/-- Evaluate the exemptions of Fiscal Code `Art. 479(1)-(5)` for one advertising tax. `Art. 479(1)` names both
    taxes. `Art. 479(2)` moves the liability to the tenant of the panel, who owes the `Art. 477` tax, so the
    lessor owes neither tax. `Art. 479(3)-(4)` name only the display fee. `Art. 479(5)` covers the use of
    advertising means on vehicles without naming one of the two taxes, so it applies to both. A fact that
    establishes an exemption is applied first; "not exempt" needs every applicable exemption to be excluded. -/
def evalArt479AdvertisingExemptions
    (taxKind : Art479TaxKind)
    (isPublicInstitution : Bool)
    (advertisesEconomicActivity : Option Bool)
    (rentsPanelToAnotherPerson : Option Bool)
    (placedInsideBuilding : Option Bool)
    (publicUtilityOrMarkingKind : Art479PublicUtilityOrMarkingKind)
    (placedOnMeansOfTransport : Bool)
    (vehicleConstructedForAdvertising : Option Bool) : Verdict Art479ExemptionResult :=
  let displayFee := taxKind == .displayFeeArt478
  if rentsPanelToAnotherPerson == some true then
    .value ⟨true, .panelRentedOutArt479_2TenantOwesArt477, true⟩
  else if displayFee && placedInsideBuilding == some true then
    .value ⟨true, .placedInsideBuildingArt479_3, false⟩
  else if displayFee && publicUtilityOrMarkingKind != .noneCommercialAdvertising then
    .value ⟨true, .energyWarningTrafficPublicOrEducationalArt479_4, false⟩
  else if placedOnMeansOfTransport && vehicleConstructedForAdvertising == some false then
    .value ⟨true, .nonAdvertisingTransportVehicleArt479_5, false⟩
  else if isPublicInstitution && advertisesEconomicActivity == some false then
    .value ⟨true, .publicInstitutionNonEconomicArt479_1, false⟩
  else if isPublicInstitution && advertisesEconomicActivity == none then
    .blocked (.missing [FactKey.inputFact "advertises_economic_activity" []])
  else if placedOnMeansOfTransport && vehicleConstructedForAdvertising == none then
    .blocked (.missing [FactKey.inputFact "vehicle_constructed_for_advertising" []])
  else if displayFee && (rentsPanelToAnotherPerson == none || placedInsideBuilding == none) then
    let missing : List FactKey :=
      (if rentsPanelToAnotherPerson.isNone then [FactKey.inputFact "rents_panel_to_another_person" []] else []) ++
      (if placedInsideBuilding.isNone then [FactKey.inputFact "placed_inside_building" []] else [])
    .blocked (.missing missing)
  else if rentsPanelToAnotherPerson == none then
    .blocked (.missing [FactKey.inputFact "rents_panel_to_another_person" []])
  else .value ⟨false, .notExempt, false⟩

/-!
## 5. Articles 480–483 — Show / Entertainment Tax (`Arts. 480-483`, `HG IX pct. 154-156, 159-160, 169`)
-/

inductive Art481EventKind where
  | theatreBalletOperaConcertCinemaCircusSportArt481_2_a
  | otherArtisticEventArt481_2_b
  | nonArtisticEntertainmentActivityArt480
deriving DecidableEq, Repr

inductive Art482Hg159RegistrationStatus where
  | notApplicableNonHumanitarian
  | preregisteredUnderLaw32_1994
deriving DecidableEq, Repr

structure Art480_483ShowTaxResult where
  organizerOwesShowTaxArt480_1 : Bool
  exemptHumanitarianArt482 : Bool
  hg159SponsorshipRegistrationStatus : Art482Hg159RegistrationStatus
  recipientLocalBudgetArt480_2 : Option LandBudgetDestination
  statutoryMaxRateArt481_2 : Rat
  effectiveRateApplied : Rat
  netTicketReceiptsBaseLei : Rat
  showTaxExactLei : Rat
  showTaxRoundedLei : Int
  paymentAndDeclarationStatutoryDueDay : Option Day
  paymentAndDeclarationEffectiveDueDay : Option Day
  declarationRequiredToLocalSpecialtyCompartmentArt483_2 : Bool
  organizerResponsibleForCalculationFilingPaymentArt483_3 : Bool
  ticketRegistrationAndTariffDutiesApplyArt481_4 : Bool
deriving DecidableEq, Repr

/-- Evaluate Fiscal Code `Arts. 480-483` show tax. Territorial scope is settled before the month and the amounts
    are checked. `Art. 482` exempts humanitarian shows; `HG IX pct. 159-160` requires the contract with the
    beneficiary to be registered before the show, so an exemption without that registration is disputed and is
    not certified. The base is the receipts without VAT, less charitable payments under a written contract in
    force before ticket sales (`Art. 481(1),(3)`). The organizer owes the tax, the declaration and the
    `Art. 481(4)` ticket duties only when the tax is above zero. -/
def evalArt480To483ShowTaxAndCompliance
    (eventTakesPlaceInRomania : Option Bool)
    (eventLocation : LandTerritory)
    (eventKind : Art481EventKind)
    (councilConfirmed5PctForNonArtisticEntertainment : Option Bool)
    (isHumanitarianEventArt482 : Option Bool)
    (hg159SponsorshipContractPreregistered : Option Bool)
    (ticketAndSubscriptionReceiptsLei : Rat)
    (ticketReceiptsIncludeVat : Bool)
    (vatRateIfVatIncluded : Option Rat)
    (charitablePaidAmountLei : Rat)
    (priorWrittenCharitableContractArt481_3 : Option Bool)
    (councilRateOpt : Option Rat)
    (art489AdditionalRateOpt : Option Rat)
    (eventYear : Nat)
    (eventMonth : Nat) : Verdict Art480_483ShowTaxResult :=
  match eventTakesPlaceInRomania with
  | some false =>
      .value ⟨false, false, .notApplicableNonHumanitarian, none, 0, 0, 0, 0, 0, none, none, false, false, false⟩
  | none => .blocked (.missing [FactKey.inputFact "event_takes_place_in_romania" []])
  | some true =>
    match isHumanitarianEventArt482, hg159SponsorshipContractPreregistered with
    | none, _ => .blocked (.missing [FactKey.inputFact "is_humanitarian_event_art482" []])
    | some true, none => .blocked (.missing [FactKey.inputFact "hg159_sponsorship_contract_preregistered" []])
    | some true, some false => .blocked (.disputed 48259)
    | some true, some true =>
        .value ⟨false, true, .preregisteredUnderLaw32_1994, none, 0, 0, 0, 0, 0, none, none, false, false, false⟩
    | some false, _ =>
      if ticketAndSubscriptionReceiptsLei < 0 || charitablePaidAmountLei < 0 then
        .blocked (.conflict 48101 48103)
      else if eventMonth < 1 || 12 < eventMonth then .blocked (.conflict 48301 48301)
      else
        let maxRateV : Verdict Rat :=
          match eventKind with
          | .theatreBalletOperaConcertCinemaCircusSportArt481_2_a => .value (2 / 100)
          | .otherArtisticEventArt481_2_b => .value (5 / 100)
          | .nonArtisticEntertainmentActivityArt480 =>
              match councilConfirmed5PctForNonArtisticEntertainment with
              | none => .blocked (.missing [FactKey.inputFact "council_confirmed5_pct_for_non_artistic_entertainment" []])
              | some false => .blocked (.conflict 48001 48102)
              | some true => .value (5 / 100)
        Core.Verdict.bind maxRateV fun maxRate =>
        Core.Verdict.bind (withoutVat 48106 (FactKey.inputFact "vat_rate_if_vat_included_pct" []) ticketAndSubscriptionReceiptsLei ticketReceiptsIncludeVat vatRateIfVatIncluded)
          fun receipts =>
          let deductionV : Verdict Rat :=
            if charitablePaidAmountLei == 0 then .value 0
            else match priorWrittenCharitableContractArt481_3 with
              | none => .blocked (.missing [FactKey.inputFact "prior_written_charitable_contract_art481_3" []])
              | some false => .value 0
              | some true =>
                  if receipts < charitablePaidAmountLei then .blocked (.conflict 48101 48103)
                  else .value charitablePaidAmountLei
          Core.Verdict.bind deductionV fun deduction =>
            let base : Rat := receipts - deduction
            match councilRateOpt with
            | none => .blocked (.missing [FactKey.inputFact "council_rate_opt_pct" []])
            | some baseRate =>
                if baseRate < 0 || maxRate < baseRate then .blocked (.conflict 48102 48102)
                else
                  Core.Verdict.bind (art489AdditionalRate 48102 eventYear (FactKey.inputFact "art489_additional_rate_opt_pct" []) art489AdditionalRateOpt) fun additional =>
                    let rate : Rat := baseRate * (1 + additional)
                    let exactTax : Rat := base * rate
                    if exactTax == 0 then
                      .value ⟨false, false, .notApplicableNonHumanitarian, none, maxRate, rate, base, 0, 0,
                        none, none, false, false, false⟩
                    else
                      let statDue := tenthOfFollowingMonth eventYear eventMonth
                      Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
                        .value ⟨true, false, .notApplicableNonHumanitarian, some (routeBudget eventLocation),
                          maxRate, rate, base, exactTax, RoFiscal.Articles.TitleIX_Rem.roundPercentTaxWithArt489 base rate (some additional),
                          some statDue, some effDue, true, true, true⟩

/-!
## 6. Articles 484–487 — Special Local Taxes, Other Local Taxes & Exemptions
-/

inductive Art484DeliberativeAuthority where
  | localCouncil
  | countyCouncil
  | bucharestGeneralCouncil
  | bucharestSectorCouncil
deriving DecidableEq, Repr

inductive Art484SpecialTaxPurpose where
  | localPublicService
  | localTourismPromotion
deriving DecidableEq, Repr

inductive Art484_487BudgetDestination where
  | communeLocalBudget (uatId : Nat)
  | townLocalBudget (uatId : Nat)
  | municipalityLocalBudget (uatId : Nat)
  | bucharestSectorLocalBudget (sector : BucharestSector)
  | bucharestMunicipalityBudgetArt484_4
  | countyBudget
deriving DecidableEq, Repr

inductive Art485_487ReliefCategory where
  | noneNoReliefCategory
  | warVeteranOrWidow_a
  | dl118Persecuted_b
  | og105PersecutedArt485Only_b
  | educationOrSportUnit_c
  | testamentaryCulturalOrHumanitarianFoundation_d
  | freeSocialServiceOrganization_e
  | severeDisabilityOrGrade1Art485Only_f
deriving DecidableEq, Repr

inductive Art486_1_2SubjectKind where
  | temporaryUseOfPublicPlacesArt486_1
  | museumMonumentOrMemorialVisitArt486_1
  | revenueGeneratingEquipmentUsingLocalInfraArt486_2
  | environmentalImpactActivityArt486_2
deriving DecidableEq, Repr

inductive Art484_487Scenario where
  | specialTaxArt484_485
      (enactingAuthority : Art484DeliberativeAuthority)
      (purpose : Art484SpecialTaxPurpose)
      (territory : LandTerritory)
      (law273_2006ProcedureAdopted : Option Bool)
      (isServiceBeneficiaryOrLegallyObligatedArt484_3 : Option Bool)
      (grossSpecialTaxLei : Rat)
      (reliefCategory : Art485_487ReliefCategory)
      (councilGrantedReliefPctOpt : Option Rat)
      (economicUseSharePctForUnitC : Option Rat)
      (taxpayerIsNaturalPerson : Bool)
      (domiciledInApuseniOrDanubeDeltaArt485_2 : Option Bool)
  | otherLocalTaxArt486_1_2_3
      (enactingAuthority : Art484DeliberativeAuthority)
      (subjectKind : Art486_1_2SubjectKind)
      (territory : LandTerritory)
      (procedureApprovedArt486_3 : Option Bool)
      (usedInLocalityForEquipmentArt486_2 : Option Bool)
      (grossFeeLei : Rat)
      (reliefCategory : Art485_487ReliefCategory)
      (councilGrantedReliefPctOpt : Option Rat)
      (economicUseSharePctForUnitC : Option Rat)
  | adminDivorceFeeArt486_4
      (territory : LandTerritory)
      (councilIncreasePctOpt : Option Rat)
      (currentIndexedBaseLei : Option Rat)
      (reliefCategory : Art485_487ReliefCategory)
      (councilGrantedReliefPctOpt : Option Rat)
  | heliographicPlanCopyFeeArt486_5
      (planHoldingAuthority : Art484DeliberativeAuthority)
      (territory : LandTerritory)
      (councilRatePerSqmLei : Rat)
      (currentIndexedCeilingLei : Option Rat)
      (planAreaSqm : Rat)
      (reliefCategory : Art485_487ReliefCategory)
      (councilGrantedReliefPctOpt : Option Rat)
      (economicUseSharePctForUnitC : Option Rat)
  | thermalRehabilitationFeeArt486_6
      (enactingAuthority : Art484DeliberativeAuthority)
      (territory : LandTerritory)
      (ownerContributionAllocatedUnderOug18_2009 : Option Bool)
      (grossFeeLei : Rat)
      (reliefCategory : Art485_487ReliefCategory)
      (councilGrantedReliefPctOpt : Option Rat)
      (economicUseSharePctForUnitC : Option Rat)
deriving DecidableEq, Repr

structure Art484_487Result where
  collectable : Bool
  enactingAuthorityCompetent : Bool
  recipientBudget : Option Art484_487BudgetDestination
  grossTaxOrFeeLei : Rat
  discretionaryReliefAmountLei : Rat
  mandatoryApuseniDelta50PctAmountLei : Rat
  netPayableExactLei : Rat
  netPayableRoundedLei : Int
deriving DecidableEq, Repr

private def toBudgetDest (t : LandTerritory) : Art484_487BudgetDestination :=
  match t with
  | .commune u => .communeLocalBudget u
  | .town u => .townLocalBudget u
  | .municipality u => .municipalityLocalBudget u
  | .bucharestSector s => .bucharestSectorLocalBudget s

private def isInBucharest : LandTerritory → Bool
  | .bucharestSector _ => true
  | _ => false

/-- `Art. 484(1)` and `Art. 486(1)` list local councils, county councils and the General Council of Bucharest.
    Only `Art. 486(6)` adds the sector councils, as an exception. -/
private def isArt484_1Or486_1Authority (auth : Art484DeliberativeAuthority) (terr : LandTerritory) : Bool :=
  match auth with
  | .localCouncil | .countyCouncil => !isInBucharest terr
  | .bucharestGeneralCouncil => isInBucharest terr
  | .bucharestSectorCouncil => false

private def isInstitutionalCategory : Art485_487ReliefCategory → Bool
  | .educationOrSportUnit_c | .testamentaryCulturalOrHumanitarianFoundation_d
  | .freeSocialServiceOrganization_e => true
  | _ => false

/-- A relief category fits the taxpayer when institutions claim (c)-(e) and natural persons claim (a), (b), (f). -/
private def categoryFitsTaxpayer (naturalPerson : Bool) (cat : Art485_487ReliefCategory) : Bool :=
  cat == .noneNoReliefCategory || isInstitutionalCategory cat != naturalPerson

/-- Share of the tax removed by the council decision under `Art. 485(1)` or `Art. 487`, from 0 to 1. -/
private def discretionaryReliefShare
    (isArt485 : Bool) (cat : Art485_487ReliefCategory)
    (grantPctOpt : Option Rat) (econSharePctOpt : Option Rat)
    (grantKey : FactKey) (econKeyOpt : Option FactKey) : Verdict Rat :=
  let listed : Bool :=
    match cat with
    | .noneNoReliefCategory => false
    | .og105PersecutedArt485Only_b | .severeDisabilityOrGrade1Art485Only_f => isArt485
    | _ => true
  if !listed then .value 0
  else match grantPctOpt with
    | none => .blocked (.missing [grantKey])
    | some pct =>
        if pct < 0 || 100 < pct then .blocked (.conflict 48501 48701)
        else if cat != .educationOrSportUnit_c || pct == 0 then .value (pct / 100)
        else match econSharePctOpt with
          | none =>
              match econKeyOpt with
              | some k => .blocked (.missing [k])
              | none => .blocked (.disputed 48501)
          | some ep =>
              if ep < 0 || 100 < ep then .blocked (.conflict 48501 48701)
              else .value ((100 - ep) / 100 * (pct / 100))

private def notCollectable (authorityCompetent : Bool) : Verdict Art484_487Result :=
  .value ⟨false, authorityCompetent, none, 0, 0, 0, 0, 0⟩

/-- Collectable tax after the council relief share and, when `halved`, the `Art. 485(2)` reduction of 50%. -/
private def collectableTax (budget : Art484_487BudgetDestination) (gross reliefShare : Rat) (halved : Bool) :
    Verdict Art484_487Result :=
  let relief := gross * reliefShare
  let half : Rat := if halved then (gross - relief) / 2 else 0
  .value ⟨true, true, some budget, gross, relief, half, gross - relief - half,
    RoFiscal.Articles.TitleIX_Rem.roundClaimWithRelief gross ((1 - reliefShare) * (if halved then 1 / 2 else 1))⟩

/-- Evaluate Fiscal Code `Arts. 484-487` special and other local taxes. The result names a recipient budget only
    when the tax is collectable. The divorce fee and the plan-copy ceiling are fixed sums indexed each year
    (`Art. 491(1)`), so their current indexed values are asked for. The `Art. 485(2)` reduction depends on the
    domicile of a natural person, whatever locality charges the tax. -/
def evalArt484To487SpecialAndOtherLocalTaxes (scenario : Art484_487Scenario) : Verdict Art484_487Result :=
  match scenario with
  | .specialTaxArt484_485 auth purpose terr procOpt benefOpt gross cat grantOpt econOpt natural domicileOpt =>
      if !isArt484_1Or486_1Authority auth terr then notCollectable false
      else if procOpt == some false || benefOpt == some false then notCollectable true
      else if procOpt == none then .blocked (.missing [FactKey.inputFact "scenario_special_tax_art484_485_law273_2006_procedure_adopted" []])
      else if benefOpt == none then .blocked (.missing [FactKey.inputFact "scenario_special_tax_art484_485_is_service_beneficiary_or_legally_obligated_art484_3" []])
      else if gross < 0 then .blocked (.conflict 48401 48401)
      else if !categoryFitsTaxpayer natural cat then .blocked (.conflict 48501 48502)
      else if natural && domicileOpt == none then .blocked (.missing [FactKey.inputFact "scenario_special_tax_art484_485_domiciled_in_apuseni_or_danube_delta_art485_2" []])
      else
        let budget : Art484_487BudgetDestination :=
          if isInBucharest terr && purpose == .localTourismPromotion then .bucharestMunicipalityBudgetArt484_4
          else if auth == .countyCouncil then .countyBudget
          else toBudgetDest terr
        Core.Verdict.bind (discretionaryReliefShare true cat grantOpt econOpt
            (FactKey.inputFact "scenario_special_tax_art484_485_council_granted_relief_pct_opt_pct" [])
            (some (FactKey.inputFact "scenario_special_tax_art484_485_economic_use_share_pct_for_unit_c_pct" []))) fun share =>
          collectableTax budget gross share (natural && domicileOpt == some true)

  | .otherLocalTaxArt486_1_2_3 auth subj terr procOpt usedLocOpt gross cat grantOpt econOpt =>
      let competent : Bool :=
        match subj with
        | .temporaryUseOfPublicPlacesArt486_1 | .museumMonumentOrMemorialVisitArt486_1 =>
            isArt484_1Or486_1Authority auth terr
        | .revenueGeneratingEquipmentUsingLocalInfraArt486_2 | .environmentalImpactActivityArt486_2 =>
            isArt484_1Or486_1Authority auth terr && auth != .countyCouncil
      let isEquipment := subj == .revenueGeneratingEquipmentUsingLocalInfraArt486_2
      if !competent then notCollectable false
      else if procOpt == some false || (isEquipment && usedLocOpt == some false) then notCollectable true
      else if procOpt == none then .blocked (.missing [FactKey.inputFact "scenario_other_local_tax_art486_1_2_3_procedure_approved_art486_3" []])
      else if isEquipment && usedLocOpt == none then .blocked (.missing [FactKey.inputFact "scenario_other_local_tax_art486_1_2_3_used_in_locality_for_equipment_art486_2" []])
      else if gross < 0 then .blocked (.conflict 48601 48601)
      else
        Core.Verdict.bind (discretionaryReliefShare false cat grantOpt econOpt
            (FactKey.inputFact "scenario_other_local_tax_art486_1_2_3_council_granted_relief_pct_opt_pct" [])
            (some (FactKey.inputFact "scenario_other_local_tax_art486_1_2_3_economic_use_share_pct_for_unit_c_pct" []))) fun share =>
          collectableTax (if auth == .countyCouncil then .countyBudget else toBudgetDest terr) gross share false

  | .adminDivorceFeeArt486_4 terr incOpt baseOpt cat grantOpt =>
      match baseOpt, incOpt with
      | none, none =>
          .blocked (.missing [
            FactKey.inputFact "scenario_admin_divorce_fee_art486_4_current_indexed_base_lei" [],
            FactKey.inputFact "scenario_admin_divorce_fee_art486_4_council_increase_pct_opt_pct" []])
      | none, some _ =>
          .blocked (.missing [FactKey.inputFact "scenario_admin_divorce_fee_art486_4_current_indexed_base_lei" []])
      | some _, none =>
          .blocked (.missing [FactKey.inputFact "scenario_admin_divorce_fee_art486_4_council_increase_pct_opt_pct" []])
      | some baseLei, some incPct =>
          if baseLei < 500 || incPct < 0 || 50 < incPct then .blocked (.conflict 48604 48604)
          else if !categoryFitsTaxpayer true cat then .blocked (.conflict 48501 48502)
          else
            Core.Verdict.bind (discretionaryReliefShare false cat grantOpt none
                (FactKey.inputFact "scenario_admin_divorce_fee_art486_4_council_granted_relief_pct_opt_pct" [])
                none) fun share =>
              collectableTax (toBudgetDest terr) (baseLei * (1 + incPct / 100)) share false

  | .heliographicPlanCopyFeeArt486_5 auth terr ratePerSqm ceilingOpt areaSqm cat grantOpt econOpt =>
      if !isArt484_1Or486_1Authority auth terr then notCollectable false
      else match ceilingOpt with
        | none => .blocked (.missing [FactKey.inputFact "scenario_heliographic_plan_copy_fee_art486_5_current_indexed_ceiling_lei" []])
        | some ceilingLei =>
            if ceilingLei < 32 || ratePerSqm < 0 || ceilingLei < ratePerSqm || areaSqm ≤ 0 then
              .blocked (.conflict 48605 48605)
            else
              Core.Verdict.bind (discretionaryReliefShare false cat grantOpt econOpt
                  (FactKey.inputFact "scenario_heliographic_plan_copy_fee_art486_5_council_granted_relief_pct_opt_pct" [])
                  (some (FactKey.inputFact "scenario_heliographic_plan_copy_fee_art486_5_economic_use_share_pct_for_unit_c_pct" []))) fun share =>
                collectableTax (if auth == .countyCouncil then .countyBudget else toBudgetDest terr)
                  (ratePerSqm * (ceilPosRat areaSqm : Rat)) share false

  | .thermalRehabilitationFeeArt486_6 auth terr allocOpt gross cat grantOpt econOpt =>
      let competent : Bool :=
        match auth with
        | .localCouncil => !isInBucharest terr
        | .bucharestGeneralCouncil | .bucharestSectorCouncil => isInBucharest terr
        | .countyCouncil => false
      if !competent then notCollectable false
      else match allocOpt with
        | none => .blocked (.missing [FactKey.inputFact "scenario_thermal_rehabilitation_fee_art486_6_owner_contribution_allocated_under_oug18_2009" []])
        | some false => notCollectable true
        | some true =>
            if gross < 0 then .blocked (.conflict 48606 48606)
            else
              Core.Verdict.bind (discretionaryReliefShare false cat grantOpt econOpt
                  (FactKey.inputFact "scenario_thermal_rehabilitation_fee_art486_6_council_granted_relief_pct_opt_pct" [])
                  (some (FactKey.inputFact "scenario_thermal_rehabilitation_fee_art486_6_economic_use_share_pct_for_unit_c_pct" []))) fun share =>
                collectableTax (toBudgetDest terr) gross share false

/-!
## 7. Article 488 — Fiduciary Contracts Local Tax Allocation (`Art. 488`, `HG IX pct. 14(1)(c), 65(1)(c), 94(d)`)
-/

inductive Art488LiableTaxpayer where
  | trusteeFiduciarArt488
  | settlorConclusionYear
  | ordinaryNonFiduciaryRules
deriving DecidableEq, Repr

structure Art488FiduciaryResult where
  trusteeOwesInQueryYear : Bool
  liableTaxpayer : Art488LiableTaxpayer
  trusteeLiabilityCommencementDay : Option Day
  recipientLocalBudget : LandBudgetDestination
deriving DecidableEq, Repr

/-- Evaluate Fiscal Code `Art. 488`: who owes the annual taxes on a building, land or vehicle held under a Civil
    Code fiduciary contract. The trustee owes them from 1 January of the year after the contract, for each year in
    which the asset was in the fiduciary estate on 31 December of the preceding year (`HG IX pct. 14(1)(c)`,
    `65(1)(c)`, `94(d)`). Before the contract, and once the asset has left the estate, the ordinary rules apply.
    A tax year before 2025 is before coverage. The Civil Code fiduciary contract exists from 2011, and a contract
    lasts at most 33 years (Civil Code `Art. 779(b)`). -/
def evalArt488FiduciaryLocalTaxAllocation
    (validCivilCodeFiduciaryContract : Option Bool)
    (contractConclusionYear : Nat)
    (queryTaxYear : Nat)
    (inFiduciaryEstateOn31DecemberPrecedingYear : Option Bool)
    (assetRegisteredTerritory : LandTerritory) : Verdict Art488FiduciaryResult :=
  let budget := routeBudget assetRegisteredTerritory
  let startDay : Day := ymd ((contractConclusionYear + 1 : Nat) : Int) 1 1
  if queryTaxYear < firstCoveredTaxYear then .blocked (.beforeCoverage (ymd firstCoveredTaxYear 1 1))
  else if contractConclusionYear < 2011 then .blocked (.outOfScope 488)
  else match validCivilCodeFiduciaryContract with
    | none => .blocked (.missing [FactKey.inputFact "valid_civil_code_fiduciary_contract" []])
    | some false => .value ⟨false, .ordinaryNonFiduciaryRules, none, budget⟩
    | some true =>
        if queryTaxYear < contractConclusionYear then
          .value ⟨false, .ordinaryNonFiduciaryRules, some startDay, budget⟩
        else if queryTaxYear == contractConclusionYear then
          .value ⟨false, .settlorConclusionYear, some startDay, budget⟩
        else match inFiduciaryEstateOn31DecemberPrecedingYear with
          | none => .blocked (.missing [FactKey.inputFact "in_fiduciary_estate_on31_december_preceding_year" []])
          | some false => .value ⟨false, .ordinaryNonFiduciaryRules, some startDay, budget⟩
          | some true =>
              if contractConclusionYear + 33 < queryTaxYear - 1 then .blocked (.conflict 48802 48802)
              else .value ⟨true, .trusteeFiduciarArt488, some startDay, budget⟩

/-!
## 8. Universal Lean Proofs & Kernel Regression Suites
-/

/-- U1: Under `Art. 484(4)`, the tourism-promotion special tax of Bucharest goes to the Bucharest Municipality
    budget for every sector and every non-negative amount. -/
theorem art484_4_bucharest_tourism_routes_to_municipality_budget (s : BucharestSector) (g : Rat) (hg : ¬ g < 0) :
    (match evalArt484To487SpecialAndOtherLocalTaxes
        (.specialTaxArt484_485 .bucharestGeneralCouncil .localTourismPromotion (.bucharestSector s)
          (some true) (some true) g .noneNoReliefCategory none none false none) with
     | .value r => r.recipientBudget == some .bucharestMunicipalityBudgetArt484_4
     | _ => false) = true := by
  simp [evalArt484To487SpecialAndOtherLocalTaxes, isArt484_1Or486_1Authority, isInBucharest, categoryFitsTaxpayer,
    hg, discretionaryReliefShare, collectableTax, Core.Verdict.bind]

/-- U2: Under `Art. 488`, with a valid contract of `cYear` and the asset in the estate on 31 December of the
    preceding year, the trustee owes in `qYear` exactly when `qYear` is after `cYear`. -/
theorem art488_trustee_owes_after_contract_year
    (cYear qYear : Nat) (hc : ¬ cYear < 2011) (hq : ¬ qYear < 2025) (h33 : ¬ cYear + 33 < qYear - 1)
    (t : LandTerritory) :
    (match evalArt488FiduciaryLocalTaxAllocation (some true) cYear qYear (some true) t with
     | .value r => r.trusteeOwesInQueryYear
     | _ => false) = decide (cYear < qYear) := by
  unfold evalArt488FiduciaryLocalTaxAllocation
  by_cases h1 : qYear < cYear
  · simp [hc, hq, h1, Nat.not_lt.mpr (Nat.le_of_lt h1)]
  · by_cases h2 : qYear = cYear
    · subst h2; simp [hc, hq]
    · have h3 : cYear < qYear := by omega
      simp [hc, hq, h1, h2, h33, h3]

/-- U3: The trustee never owes for a year whose preceding 31 December found the asset outside the estate. -/
theorem art488_asset_outside_estate_never_trustee (cYear qYear : Nat) (v : Option Bool) (t : LandTerritory) :
    (match evalArt488FiduciaryLocalTaxAllocation v cYear qYear (some false) t with
     | .value r => r.trusteeOwesInQueryYear
     | _ => false) = false := by
  unfold evalArt488FiduciaryLocalTaxAllocation
  by_cases hq : qYear < 2025
  · simp [hq]
  · by_cases hc : cYear < 2011
    · simp [hq, hc]
    · rcases v with _ | _ | _ <;> simp [hq, hc]
      by_cases h1 : qYear < cYear <;> by_cases h2 : qYear = cYear <;> simp [h1, h2]

/-- U4: Under `Art. 486(4)`, an indexed base `b` of at least 500 lei and an increase `inc` of 0% to 50% give a
    gross fee of `b * (1 + inc / 100)`. -/
theorem art486_4_divorce_fee_formula (t : LandTerritory) (b inc : Rat)
    (hb : ¬ b < 500) (h0 : ¬ inc < 0) (h50 : ¬ 50 < inc) :
    (match evalArt484To487SpecialAndOtherLocalTaxes
        (.adminDivorceFeeArt486_4 t (some inc) (some b) .noneNoReliefCategory none) with
     | .value r => some (r.collectable, r.grossTaxOrFeeLei)
     | _ => none) = some (true, b * (1 + inc / 100)) := by
  simp [evalArt484To487SpecialAndOtherLocalTaxes, hb, h0, h50, categoryFitsTaxpayer, discretionaryReliefShare,
    collectableTax, Core.Verdict.bind]

/-- U5: The `Art. 485(2)` reduction never applies to a taxpayer that is not a natural person. -/
theorem art485_2_never_for_legal_persons (a : Art484DeliberativeAuthority) (p : Art484SpecialTaxPurpose)
    (t : LandTerritory) (g : Rat) (c : Art485_487ReliefCategory) (gr ec : Option Rat) (d : Option Bool) :
    (match evalArt484To487SpecialAndOtherLocalTaxes
        (.specialTaxArt484_485 a p t (some true) (some true) g c gr ec false d) with
     | .value r => r.mandatoryApuseniDelta50PctAmountLei == 0
     | _ => true) = true := by
  simp only [evalArt484To487SpecialAndOtherLocalTaxes]
  cases isArt484_1Or486_1Authority a t <;> simp [notCollectable]
  by_cases hg : g < 0 <;> simp [hg]
  cases categoryFitsTaxpayer false c <;> simp
  cases discretionaryReliefShare true c gr ec
    (FactKey.inputFact "scenario_special_tax_art484_485_council_granted_relief_pct_opt_pct" [])
    (some (FactKey.inputFact "scenario_special_tax_art484_485_economic_use_share_pct_for_unit_c_pct" [])) <;>
    simp [Core.Verdict.bind, collectableTax]

/-- The fact of an `Art. 477` outcome used by the regression suite. -/
private def ad (inRomania contract econ caen vehicle : Option Bool) (pub : Bool) (ch : Art477AdvertisingChannel)
    (pay : Rat) (rate extra : Option Rat) (y m n : Nat) :
    Option (Art477ExemptionOrScopeStatus × Bool × Int × List Int) ⊕ Blocker :=
  match evalArt477AdvertisingServicesTaxAndSchedule inRomania contract pub econ ch caen vehicle
      (.bucharestSector .sector1) pay 0 false none rate extra y m n with
  | .value r => .inl (some (r.status, r.recipientLocalBudgetArt477_3.isSome, r.monthlyTaxRoundedLei,
      r.monthlyDeadlines.map (·.effectiveDueDay)))
  | .blocked b => .inr b
  | _ => .inl none

private def adIn (ch : Art477AdvertisingChannel) (caen vehicle : Option Bool) :=
  ad (some true) (some true) none caen vehicle false ch 10000 (some (3 / 100)) (some 0) 2026 3 2

private def adTax (pay : Rat) (rate extra : Option Rat) (y n : Nat) :
    Option Int ⊕ Blocker :=
  match ad (some true) (some true) none none none false .otherNonMassMediaAdvertising pay rate extra y 1 n with
  | .inl (some r) => .inl (some r.2.2.1)
  | .inl none => .inl none
  | .inr b => .inr b

set_option synthInstance.maxSize 1024 in
/-- K1: `Art. 477` outcomes. -/
theorem art477_kernel_verified :
    [adIn .otherNonMassMediaAdvertising none none,
     adIn .internetMassMedia (some true) none,
     adIn .internetMassMedia none none,
     adIn .displayOnMeansOfTransport none (some false),
     adIn .displayOnMeansOfTransport none none,
     adIn .displayOnMeansOfTransport none (some true),
     ad (some false) none none none none true .internetMassMedia (-1) none none 1900 13 0,
     ad (some true) (some true) (some false) none none true .internetMassMedia 100 none none 2026 1 1] =
    [.inl (some (.taxableAdvertisingService, true, 300, [ymd 2026 4 14, ymd 2026 5 11])),
     .inl (some (.exemptMassMediaCaenArt477_1_2, false, 0, [])),
     .inr (.missing [FactKey.inputFact "mass_media_matches_caen_advertising_agency" []]),
     .inl (some (.exemptDisplayOnOrdinaryVehicleArt479_5, false, 0, [])),
     .inr (.missing [FactKey.inputFact "vehicle_constructed_for_advertising" []]),
     .inl (some (.taxableAdvertisingService, true, 300, [ymd 2026 4 14, ymd 2026 5 11])),
     .inl (some (.outsideRomaniaArt477_1, false, 0, [])),
     .inl (some (.exemptPublicInstitutionNonEconomicArt479_1, false, 0, []))] := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- K2: `Art. 477(5)` rate band, `Art. 489` additional rate by year, contracts longer than 12 months, and the
    two-decimal step of `HG IX pct. 11 lit. n)`: `33.35 x 1% = 0.3335`, kept as `0.33`, plus 50% gives `0.495`. -/
theorem art477_rates_and_rounding_kernel_verified :
    [adTax 10000 (some (3 / 100)) none 2026 1, adTax 10000 (some (3 / 100)) (some 1) 2026 1,
     adTax 10000 (some (3 / 100)) (some 1) 2025 1, adTax 10000 (some (3 / 100)) (some (1 / 2)) 2025 1,
     adTax (3335 / 100) (some (1 / 100)) (some (1 / 2)) 2026 1, adTax 50 (some (1 / 100)) (some 0) 2026 1,
     adTax 10000 (some (4 / 100)) (some 0) 2026 1, adTax 10000 none (some 0) 2026 1,
     adTax 10000 (some (3 / 100)) (some 0) 2026 14, adTax 10000 (some (3 / 100)) (some 0) 2026 0] =
    [.inr (.missing [FactKey.inputFact "art489_additional_rate_opt_pct" []]), .inl (some 600), .inr (.conflict 47705 48902), .inl (some 450),
     .inl (some 0), .inl (some 1), .inr (.conflict 47705 47705), .inr (.missing [FactKey.inputFact "council_rate_opt_pct" []]),
     .inl (some 300), .inr (.conflict 47707 47707)] := by
  decide +kernel

/-- K2b: VAT is removed only when the amount includes it, and an unknown rate is asked for. -/
theorem vat_removal_kernel_verified :
    [withoutVat 47706 (FactKey.inputFact "vat_rate_if_vat_included_pct" []) 11900 true (some (19 / 100)),
     withoutVat 47706 (FactKey.inputFact "vat_rate_if_vat_included_pct" []) 11900 false none,
     withoutVat 47706 (FactKey.inputFact "vat_rate_if_vat_included_pct" []) 11900 true none] =
    [.value 10000, .value 11900, .blocked (.missing [FactKey.inputFact "vat_rate_if_vat_included_pct" []])] := by
  decide +kernel

private def ex (k : Art479TaxKind) (pub : Bool) (econ rents inside : Option Bool)
    (sign : Art479PublicUtilityOrMarkingKind) (onVehicle : Bool) (built : Option Bool) :
    Option (Art479ExemptionGround × Bool) ⊕ Blocker :=
  match evalArt479AdvertisingExemptions k pub econ rents inside sign onVehicle built with
  | .value r => .inl (some (r.exemptionGround, r.art477TaxShiftedToTenantUnderArt479_2))
  | .blocked b => .inr b
  | _ => .inl none

set_option synthInstance.maxSize 1024 in
/-- K3: `Art. 479(1)-(5)` for both taxes. -/
theorem art479_kernel_verified :
    [ex .displayFeeArt478 false none none none .noneCommercialAdvertising true (some true),
     ex .displayFeeArt478 false none (some true) none .noneCommercialAdvertising true (some true),
     ex .displayFeeArt478 false none (some false) (some true) .noneCommercialAdvertising true none,
     ex .displayFeeArt478 false none (some false) (some false) .noneCommercialAdvertising true (some true),
     ex .displayFeeArt478 false none none none .trafficMarking false none,
     ex .displayFeeArt478 true (some false) none none .noneCommercialAdvertising false none,
     ex .advertisingServicesArt477 false none none none .trafficMarking true (some false),
     ex .advertisingServicesArt477 false none (some true) none .noneCommercialAdvertising false none,
     ex .advertisingServicesArt477 false none none none .trafficMarking false none,
     ex .advertisingServicesArt477 false none (some false) (some true) .trafficMarking false none,
     ex .advertisingServicesArt477 true none (some false) none .noneCommercialAdvertising false none] =
    [.inr (.missing [FactKey.inputFact "rents_panel_to_another_person" [], FactKey.inputFact "placed_inside_building" []]),
     .inl (some (.panelRentedOutArt479_2TenantOwesArt477, true)),
     .inl (some (.placedInsideBuildingArt479_3, false)), .inl (some (.notExempt, false)),
     .inl (some (.energyWarningTrafficPublicOrEducationalArt479_4, false)),
     .inl (some (.publicInstitutionNonEconomicArt479_1, false)),
     .inl (some (.nonAdvertisingTransportVehicleArt479_5, false)),
     .inl (some (.panelRentedOutArt479_2TenantOwesArt477, true)),
     .inr (.missing [FactKey.inputFact "rents_panel_to_another_person" []]),
     .inl (some (.notExempt, false)),
     .inr (.missing [FactKey.inputFact "advertises_economic_activity" []])] := by
  decide +kernel

private def showOutcome (inRomania humanitarian registered : Option Bool) (receipts : Rat) (vat : Option Rat)
    (charity : Rat) (contract : Option Bool) (rate extra : Option Rat) (y m : Nat) :
    Option (Bool × Bool × Int × Option Int × Bool) ⊕ Blocker :=
  match evalArt480To483ShowTaxAndCompliance inRomania (.bucharestSector .sector2)
      .theatreBalletOperaConcertCinemaCircusSportArt481_2_a none humanitarian registered receipts vat.isSome vat
      charity contract rate extra y m with
  | .value r => .inl (some (r.organizerOwesShowTaxArt480_1, r.recipientLocalBudgetArt480_2.isSome,
      r.showTaxRoundedLei, r.paymentAndDeclarationEffectiveDueDay, r.ticketRegistrationAndTariffDutiesApplyArt481_4))
  | .blocked b => .inr b
  | _ => .inl none

private def play (receipts : Rat) (vat : Option Rat) (charity : Rat) (contract : Option Bool) (rate extra : Option Rat) :=
  showOutcome (some true) (some false) none receipts vat charity contract rate extra 2026 4

set_option synthInstance.maxSize 1024 in
/-- K4: `Arts. 480-483` outcomes. 10 May 2026 is a Sunday, so the deadline moves to 11 May. -/
theorem art480_483_kernel_verified :
    [play 10000 none 2000 (some true) (some (2 / 100)) (some 0),
     play 12100 (some (21 / 100)) 0 none (some (2 / 100)) (some 0),
     play 12100 (some (21 / 100)) 10001 (some true) (some (2 / 100)) (some 0),
     play 12100 (some 2) 0 none (some (2 / 100)) (some 0),
     play 10000 none 2000 (some false) (some (2 / 100)) (some 0),
     play 10000 none 0 none (some 0) (some 0),
     play 10000 none 0 none (some (2 / 100)) none,
     play 10000 none 0 none (some (3 / 100)) (some 0),
     showOutcome (some false) none none (-5) none 0 none none none 1900 13,
     showOutcome (some true) (some true) (some true) 5000 none 0 none none none 2026 4,
     showOutcome (some true) (some true) none 5000 none 0 none none none 2026 4,
     showOutcome (some true) (some true) (some false) 5000 none 0 none none none 2026 4] =
    [.inl (some (true, true, 160, some (ymd 2026 5 11), true)),
     .inl (some (true, true, 200, some (ymd 2026 5 11), true)),
     .inr (.conflict 48101 48103), .inr (.conflict 48106 48106),
     .inl (some (true, true, 200, some (ymd 2026 5 11), true)),
     .inl (some (false, false, 0, none, false)),
     .inr (.missing [FactKey.inputFact "art489_additional_rate_opt_pct" []]), .inr (.conflict 48102 48102),
     .inl (some (false, false, 0, none, false)), .inl (some (false, false, 0, none, false)),
     .inr (.missing [FactKey.inputFact "hg159_sponsorship_contract_preregistered" []]), .inr (.disputed 48259)] := by
  decide +kernel

private def lt (s : Art484_487Scenario) :
    Option (Bool × Option Art484_487BudgetDestination × Rat × Rat × Int) ⊕ Blocker :=
  match evalArt484To487SpecialAndOtherLocalTaxes s with
  | .value r => .inl (some (r.enactingAuthorityCompetent, r.recipientBudget, r.discretionaryReliefAmountLei,
      r.mandatoryApuseniDelta50PctAmountLei, r.netPayableRoundedLei))
  | .blocked b => .inr b
  | _ => .inl none

private def special (a : Art484DeliberativeAuthority) (t : LandTerritory) (c : Art485_487ReliefCategory)
    (grant econ : Option Rat) (natural : Bool) (domicile : Option Bool) :=
  lt (.specialTaxArt484_485 a .localPublicService t (some true) (some true) 200 c grant econ natural domicile)

set_option synthInstance.maxSize 1024 in
/-- K5: `Arts. 484-485` competence, reliefs and budgets. -/
theorem art484_485_kernel_verified :
    [special .localCouncil (.commune 3) .noneNoReliefCategory none none true (some true),
     special .localCouncil (.commune 3) .noneNoReliefCategory none none true none,
     special .localCouncil (.commune 3) .educationOrSportUnit_c (some 50) (some 20) false (some true),
     special .localCouncil (.commune 3) .educationOrSportUnit_c (some 50) none false none,
     special .localCouncil (.commune 3) .educationOrSportUnit_c (some 50) (some 0) true (some true),
     special .localCouncil (.commune 3) .warVeteranOrWidow_a none none true (some false),
     special .localCouncil (.commune 3) .warVeteranOrWidow_a (some 50) none true (some true),
     special .bucharestSectorCouncil (.bucharestSector .sector1) .noneNoReliefCategory none none false none,
     special .bucharestGeneralCouncil (.bucharestSector .sector1) .noneNoReliefCategory none none false none,
     special .countyCouncil (.town 4) .noneNoReliefCategory none none false none] =
    [.inl (some (true, some (.communeLocalBudget 3), 0, 100, 100)),
     .inr (.missing [FactKey.inputFact "scenario_special_tax_art484_485_domiciled_in_apuseni_or_danube_delta_art485_2" []]),
     .inl (some (true, some (.communeLocalBudget 3), 80, 0, 120)),
     .inr (.missing [FactKey.inputFact "scenario_special_tax_art484_485_economic_use_share_pct_for_unit_c_pct" []]),
     .inr (.conflict 48501 48502),
     .inr (.missing [FactKey.inputFact "scenario_special_tax_art484_485_council_granted_relief_pct_opt_pct" []]),
     .inl (some (true, some (.communeLocalBudget 3), 100, 50, 50)),
     .inl (some (false, none, 0, 0, 0)),
     .inl (some (true, some (.bucharestSectorLocalBudget .sector1), 0, 0, 200)),
     .inl (some (true, some .countyBudget, 0, 0, 200))] := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- K6: `Arts. 486-487` fees. A fee of 10.556 lei with 10% relief is kept as `10.55` before the relief
    (`HG IX pct. 11 lit. n)`), so 9 lei are due. -/
theorem art486_487_kernel_verified :
    [lt (.adminDivorceFeeArt486_4 (.municipality 1) (some 50) (some 700) .noneNoReliefCategory none),
     lt (.adminDivorceFeeArt486_4 (.municipality 1) (some 51) (some 700) .noneNoReliefCategory none),
     lt (.adminDivorceFeeArt486_4 (.municipality 1) (some 0) none .noneNoReliefCategory none),
     lt (.adminDivorceFeeArt486_4 (.municipality 1) none (some 700) .noneNoReliefCategory none),
     lt (.adminDivorceFeeArt486_4 (.municipality 1) (some 0) (some 499) .noneNoReliefCategory none),
     lt (.adminDivorceFeeArt486_4 (.municipality 1) (some 0) (some 700) .educationOrSportUnit_c (some 100)),
     lt (.heliographicPlanCopyFeeArt486_5 .localCouncil (.town 2) 40 (some 45) (3 / 2) .noneNoReliefCategory none none),
     lt (.heliographicPlanCopyFeeArt486_5 .countyCouncil (.town 2) 40 (some 45) 2 .noneNoReliefCategory none none),
     lt (.heliographicPlanCopyFeeArt486_5 .localCouncil (.town 2) 46 (some 45) 2 .noneNoReliefCategory none none),
     lt (.heliographicPlanCopyFeeArt486_5 .localCouncil (.town 2) 32 none 2 .noneNoReliefCategory none none),
     lt (.heliographicPlanCopyFeeArt486_5 .localCouncil (.town 2) 32 (some 45) 2 .educationOrSportUnit_c (some 100) none),
     lt (.heliographicPlanCopyFeeArt486_5 .localCouncil (.town 2) 32 (some 45) 2 .educationOrSportUnit_c (some 100) (some 25)),
     lt (.thermalRehabilitationFeeArt486_6 .bucharestSectorCouncil (.bucharestSector .sector4) (some true) 400
       .severeDisabilityOrGrade1Art485Only_f none none),
     lt (.otherLocalTaxArt486_1_2_3 .countyCouncil .environmentalImpactActivityArt486_2 (.town 2) (some true) none 90
       .noneNoReliefCategory none none),
     lt (.otherLocalTaxArt486_1_2_3 .localCouncil .environmentalImpactActivityArt486_2 (.town 2) (some true) none
       (10556 / 1000) .dl118Persecuted_b (some 10) none)] =
    [.inl (some (true, some (.municipalityLocalBudget 1), 0, 0, 1050)), .inr (.conflict 48604 48604),
     .inr (.missing [FactKey.inputFact "scenario_admin_divorce_fee_art486_4_current_indexed_base_lei" []]),
     .inr (.missing [FactKey.inputFact "scenario_admin_divorce_fee_art486_4_council_increase_pct_opt_pct" []]),
     .inr (.conflict 48604 48604), .inr (.conflict 48501 48502),
     .inl (some (true, some (.townLocalBudget 2), 0, 0, 80)), .inl (some (true, some .countyBudget, 0, 0, 80)),
     .inr (.conflict 48605 48605),
     .inr (.missing [FactKey.inputFact "scenario_heliographic_plan_copy_fee_art486_5_current_indexed_ceiling_lei" []]),
     .inr (.missing [FactKey.inputFact "scenario_heliographic_plan_copy_fee_art486_5_economic_use_share_pct_for_unit_c_pct" []]),
     .inl (some (true, some (.townLocalBudget 2), 48, 0, 16)),
     .inl (some (true, some (.bucharestSectorLocalBudget .sector4), 0, 0, 400)),
     .inl (some (false, none, 0, 0, 0)),
     .inl (some (true, some (.townLocalBudget 2), 10556 / 10000, 0, 9))] := by
  decide +kernel

private def fid (valid : Option Bool) (c q : Nat) (inEstate : Option Bool) : Option (Bool × Art488LiableTaxpayer) ⊕ Blocker :=
  match evalArt488FiduciaryLocalTaxAllocation valid c q inEstate (.municipality 5) with
  | .value r => .inl (some (r.trusteeOwesInQueryYear, r.liableTaxpayer))
  | .blocked b => .inr b
  | _ => .inl none

set_option synthInstance.maxSize 1024 in
/-- K7: `Art. 488` years before, during and after the fiduciary contract. -/
theorem art488_kernel_verified :
    [fid (some true) 2027 2026 none, fid (some true) 2025 2025 none, fid (some true) 2025 2026 none,
     fid (some true) 2025 2026 (some true), fid (some true) 2025 2026 (some false),
     fid (some true) 2012 2024 (some true), fid (some true) 2010 2026 (some true), fid (some true) 2012 2025 (some true),
     fid (some true) 2020 2054 (some true), fid (some true) 2020 2055 (some true), fid none 2025 2026 (some true)] =
    [.inl (some (false, .ordinaryNonFiduciaryRules)), .inl (some (false, .settlorConclusionYear)),
     .inr (.missing [FactKey.inputFact "in_fiduciary_estate_on31_december_preceding_year" []]),
     .inl (some (true, .trusteeFiduciarArt488)),
     .inl (some (false, .ordinaryNonFiduciaryRules)), .inr (.beforeCoverage (ymd 2025 1 1)), .inr (.outOfScope 488),
     .inl (some (true, .trusteeFiduciarArt488)), .inl (some (true, .trusteeFiduciarArt488)),
     .inr (.conflict 48802 48802),
     .inr (.missing [FactKey.inputFact "valid_civil_code_fiduciary_contract" []])] := by
  decide +kernel

end RoFiscal.Articles.Art477_488
