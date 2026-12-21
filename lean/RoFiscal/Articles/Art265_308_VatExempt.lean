-- ABOUTME: Verified Fiscal Code Title VII VAT definitions, territoriality, barter/import/ICS chargeability, Chapter IX exemptions, and Art. 308(2) fiscal representation (Arts. 266-308).
-- ABOUTME: Preserves protected 308(1), unimplemented delegations 293(2)/294(3)/295(2), and legacy paths; enforces exact Rat thresholds, Isle of Man conflict, Art. 292(1)(l)-(m), Art. 294^1 exact 2-year dates, Art. 295(1)(e), and Art. 308(2) mutual-exclusion checks.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.CF.T08

namespace RoFiscal.Articles.Art265_308_VatExempt

open RoFiscal.Core

/-- Corpus leaf pins for Title VII VAT Arts. 265, 266, 267, 272, 274, 283, 292, 292^1, 293, 294, 294^1, 295, and 308. -/
def art265_308CorpusPins : List RoFiscal.Corpus.ArtRec :=
  [ RoFiscal.Generated.CF.T08.a_26500
  , RoFiscal.Generated.CF.T08.a_26600
  , RoFiscal.Generated.CF.T08.a_26700
  , RoFiscal.Generated.CF.T08.a_27200
  , RoFiscal.Generated.CF.T08.a_27400
  , RoFiscal.Generated.CF.T08.a_28300
  , RoFiscal.Generated.CF.T08.a_29200
  , RoFiscal.Generated.CF.T08.a_29201
  , RoFiscal.Generated.CF.T08.a_29300
  , RoFiscal.Generated.CF.T08.a_29400
  , RoFiscal.Generated.CF.T08.a_29401
  , RoFiscal.Generated.CF.T08.a_29500
  , RoFiscal.Generated.CF.T08.a_30800 ]

private def twoYearAnniversaryDay (acqDay : Day) : Day :=
  let (y, m, d) := Core.dayToYmd acqDay
  if m == 2 && d == 29 then ymd (y + 2) 2 28
  else ymd (y + 2) m d

/-!
## 1. Articles 266(1) pct. 16^1, 266(2)-(3) & 267(1)-(4) — Habitable Dwelling (a)-(g), RO Establishment, New Means of Transport & Territoriality
Note: `Art. 265` remains honestly unimplemented; `Art. 266(2)` remains `interpretation` in `semantic_coverage.json`.
-/

inductive Art266MeansKind where
  | landMotorVehicle
  | vessel
  | aircraft
  | unknown
  deriving Repr, DecidableEq

inductive Art267Territory where
  | romaniaStateFrontierOug105_2001Art267_1_1
  | standardEuMemberStateArt267_1_b
  | monacoAssimilatedFranceArt267_4_a
  | isleOfManAssimilatedUkArt267_4_b
  | akrotiriDhekeliaAssimilatedCyprusArt267_4_c
  | heligolandBusingenCeutaMelillaLivignoArt267_2
  | canaryFrenchOverseasAthosAlandChannelCampioneLuganoArt267_3
  | thirdCountryOutsideTfeuArt267_1_d
  | unknown
  deriving Repr, DecidableEq

inductive Art265To267Track where
  | habitableDwellingConditionsArt266_1_16_1
      (freeIndividualAccessArt266_1_16_1_a : Option Bool)
      (utilitiesAndWasteArt266_1_16_1_b : Option Bool)
      (restCookingAndBathroomSpacesArt266_1_16_1_c : Option Bool)
      (exteriorFinishesArt266_1_16_1_d : Option Bool)
      (interiorFinishesArt266_1_16_1_e : Option Bool)
      (sanitaryInstallationsArt266_1_16_1_f : Option Bool)
      (electricalInstallationsArt266_1_16_1_g : Option Bool)
  | roEstablishmentAndFixedEstParticipationArt266_2
      (hasEconomicSeatInRomania : Option Bool)
      (hasRoFixedEstSufficientTechHumanResources : Option Bool)
      (roFixedEstParticipatesInSupply : Option Bool)
  | newMeansOfTransportArt266_3
      (kind : Art266MeansKind)
      (intendedForPassengerOrGoodsTransport : Option Bool)
      (excludedHighSeasVesselOrIntlAirline : Option Bool)
      (displacementCcOrLengthMetersOrTakeoffKg : Option Rat)
      (powerKwIfLandVehicle : Option Rat)
      (monthsSinceFirstEntryIntoService : Option Rat)
      (mileageKmOrOperatingOrFlightHours : Option Rat)
  | territorialStatusArt267
      (territory : Art267Territory)
  | unknown
  deriving Repr, DecidableEq

structure Art265To267Facts where
  track : Art265To267Track
  deriving Repr, DecidableEq

inductive Art265To267OutcomeStatus where
  | dwellingHabitableAsSuchAtDeliveryArt266_1_16_1
  | dwellingNotHabitableAsSuchMissingStatutoryConditionArt266_1_16_1
  | establishedInRomaniaViaMainSeatArt266_2_a
  | establishedInRomaniaViaParticipatingFixedEstArt266_2_b
  | notEstablishedInRomaniaForSupplyArt266_2_c
  | qualifiesAsNewMeansOfTransportArt266_3
  | notNewMeansOfTransportArt266_3
  | euMemberStateVatTerritoryArt267_1_1_1_4
  | ukIsleOfManPreBrexitTextVsPostBrexitThirdCountryConflictArt267_4_b
  | thirdTerritoryOutsideEuCustomsAndVatArt267_2
  | thirdTerritoryInsideEuCustomsOutsideVatArt267_3
  | thirdCountryOutsideEuArt267_1_d
  | needsEvidence
  deriving Repr, DecidableEq

structure Art265To267Result where
  outcomeStatus : Art265To267OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art265To267MissingFacts (track : Art265To267Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .habitableDwellingConditionsArt266_1_16_1 aOpt bOpt cOpt dOpt eOpt fOpt gOpt =>
      (if aOpt.isNone then [.inputFact "f_track_habitable_dwelling_conditions_art266_1_16_1_free_individual_access_art266_1_16_1_a" []] else []) ++
      (if bOpt.isNone then [.inputFact "f_track_habitable_dwelling_conditions_art266_1_16_1_utilities_and_waste_art266_1_16_1_b" []] else []) ++
      (if cOpt.isNone then [.inputFact "f_track_habitable_dwelling_conditions_art266_1_16_1_rest_cooking_and_bathroom_spaces_art266_1_16_1_c" []] else []) ++
      (if dOpt.isNone then [.inputFact "f_track_habitable_dwelling_conditions_art266_1_16_1_exterior_finishes_art266_1_16_1_d" []] else []) ++
      (if eOpt.isNone then [.inputFact "f_track_habitable_dwelling_conditions_art266_1_16_1_interior_finishes_art266_1_16_1_e" []] else []) ++
      (if fOpt.isNone then [.inputFact "f_track_habitable_dwelling_conditions_art266_1_16_1_sanitary_installations_art266_1_16_1_f" []] else []) ++
      (if gOpt.isNone then [.inputFact "f_track_habitable_dwelling_conditions_art266_1_16_1_electrical_installations_art266_1_16_1_g" []] else [])
  | .roEstablishmentAndFixedEstParticipationArt266_2 seatOpt feOpt partOpt =>
      if seatOpt.isNone then [.inputFact "f_track_ro_establishment_and_fixed_est_participation_art266_2_has_economic_seat_in_romania" []]
      else if feOpt.isNone then [.inputFact "f_track_ro_establishment_and_fixed_est_participation_art266_2_has_ro_fixed_est_sufficient_tech_human_resources" []]
      else if partOpt.isNone then [.inputFact "f_track_ro_establishment_and_fixed_est_participation_art266_2_ro_fixed_est_participates_in_supply" []]
      else []
  | .newMeansOfTransportArt266_3 kind destOpt exclOpt dimOpt kwOpt monthsOpt usageOpt =>
      if kind == .unknown then [.inputFact "f_track_new_means_of_transport_art266_3_kind" []]
      else if destOpt.isNone then [.inputFact "f_track_new_means_of_transport_art266_3_intended_for_passenger_or_goods_transport" []]
      else if kind != .landMotorVehicle && exclOpt.isNone then
        [.inputFact "f_track_new_means_of_transport_art266_3_excluded_high_seas_vessel_or_intl_airline" []]
      else
        let land := kind == .landMotorVehicle
        let capOk := if land then
            dimOpt.any (fun d => decide (d > 48)) || kwOpt.any (fun k => decide (k > 36 / 5))
          else dimOpt.any (fun d => decide (d > if kind == .vessel then 15 / 2 else 1550))
        let recOk :=
          monthsOpt.any (fun m => decide (m ≤ if land then 6 else 3)) ||
          usageOpt.any (fun u => decide (u ≤ if land then 6000 else if kind == .vessel then 100 else 40))
        (if !capOk then
           (if dimOpt.isNone then [.inputFact "f_track_new_means_of_transport_art266_3_displacement_cc_or_length_meters_or_takeoff_kg" []] else []) ++
           (if land && kwOpt.isNone then [.inputFact "f_track_new_means_of_transport_art266_3_power_kw_if_land_vehicle" []] else [])
         else []) ++
        (if !recOk then
           (if monthsOpt.isNone then [.inputFact "f_track_new_means_of_transport_art266_3_months_since_first_entry_into_service" []] else []) ++
           (if usageOpt.isNone then [.inputFact "f_track_new_means_of_transport_art266_3_mileage_km_or_operating_or_flight_hours" []] else [])
         else [])
  | .territorialStatusArt267 terr =>
      if terr == .unknown then [.inputFact "f_track_territorial_status_art267_territory" []] else []

private def either266 (a b : Option Bool) : Option Bool :=
  match a, b with
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Evaluates Arts. 266(1) pct. 16^1 (all 7 cumulative habitable-dwelling conditions (a)-(g)),
    266(2) (establishment boolean routing), 266(3) (exact `Rat` new means of transport thresholds
    with passenger/goods destination gate and maritime/aviation exclusion restricted strictly to
    vessels and aircraft), and 267(1)-(4) (explicitly surfacing the Art. 267(4)(b) pre-Brexit UK /
    Isle of Man statutory-text conflict). -/
def evalArt265To267VatDefinitionsNewMeansAndTerritory (f : Art265To267Facts) :
    Verdict Art265To267Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, art265To267MissingFacts f.track⟩
  | .habitableDwellingConditionsArt266_1_16_1 aOpt bOpt cOpt dOpt eOpt fOpt gOpt =>
      match aOpt, bOpt, cOpt, dOpt, eOpt, fOpt, gOpt with
      | some true, some true, some true, some true, some true, some true, some true =>
          .value ⟨.dwellingHabitableAsSuchAtDeliveryArt266_1_16_1, []⟩
      | some false, _, _, _, _, _, _ | _, some false, _, _, _, _, _ | _, _, some false, _, _, _, _
      | _, _, _, some false, _, _, _ | _, _, _, _, some false, _, _ | _, _, _, _, _, some false, _
      | _, _, _, _, _, _, some false =>
          .value ⟨.dwellingNotHabitableAsSuchMissingStatutoryConditionArt266_1_16_1, []⟩
      | _, _, _, _, _, _, _ => .value ⟨.needsEvidence, art265To267MissingFacts f.track⟩
  | .roEstablishmentAndFixedEstParticipationArt266_2 seatOpt feOpt partOpt =>
      if feOpt == some false && partOpt == some true then
        .blocked (.conflict 266201 266201)
      else match seatOpt with
      | some true => .value ⟨.establishedInRomaniaViaMainSeatArt266_2_a, []⟩
      | some false =>
          match feOpt with
          | some false => .value ⟨.notEstablishedInRomaniaForSupplyArt266_2_c, []⟩
          | some true =>
              match partOpt with
              | some true => .value ⟨.establishedInRomaniaViaParticipatingFixedEstArt266_2_b, []⟩
              | some false => .value ⟨.notEstablishedInRomaniaForSupplyArt266_2_c, []⟩
              | none => .value ⟨.needsEvidence, art265To267MissingFacts f.track⟩
          | none => .value ⟨.needsEvidence, art265To267MissingFacts f.track⟩
      | none => .value ⟨.needsEvidence, art265To267MissingFacts f.track⟩
  | .newMeansOfTransportArt266_3 kind destOpt exclOpt dimOpt kwOpt monthsOpt usageOpt =>
      let land := kind == .landMotorVehicle
      if land && exclOpt == some true then
        .blocked (.conflict 266301 266301)
      else if kind == .unknown then .value ⟨.needsEvidence, art265To267MissingFacts f.track⟩
      else if destOpt == some false || exclOpt == some true then
        .value ⟨.notNewMeansOfTransportArt266_3, []⟩
      else if [dimOpt, monthsOpt, usageOpt, if land then kwOpt else none].any
          (fun v => v.any (fun n => decide (n < 0))) then
        .blocked (.conflict 266302 266302)
      else
        let capacity := if land then
            either266 (dimOpt.map (fun d => decide (d > 48))) (kwOpt.map (fun k => decide (k > 36 / 5)))
          else dimOpt.map (fun d => decide (d > if kind == .vessel then 15 / 2 else 1550))
        let recent := either266
          (monthsOpt.map (fun m => decide (m ≤ if land then 6 else 3)))
          (usageOpt.map (fun u => decide (u ≤ if land then 6000 else if kind == .vessel then 100 else 40)))
        if capacity == some false || recent == some false then
          .value ⟨.notNewMeansOfTransportArt266_3, []⟩
        else if capacity == some true && recent == some true && destOpt == some true &&
            (land || exclOpt == some false) then
          .value ⟨.qualifiesAsNewMeansOfTransportArt266_3, []⟩
        else .value ⟨.needsEvidence, art265To267MissingFacts f.track⟩
  | .territorialStatusArt267 terr =>
      match terr with
      | .unknown => .value ⟨.needsEvidence, art265To267MissingFacts f.track⟩
      | .romaniaStateFrontierOug105_2001Art267_1_1
      | .standardEuMemberStateArt267_1_b
      | .monacoAssimilatedFranceArt267_4_a
      | .akrotiriDhekeliaAssimilatedCyprusArt267_4_c =>
          .value ⟨.euMemberStateVatTerritoryArt267_1_1_1_4, []⟩
      | .isleOfManAssimilatedUkArt267_4_b =>
          .value ⟨.ukIsleOfManPreBrexitTextVsPostBrexitThirdCountryConflictArt267_4_b, []⟩
      | .heligolandBusingenCeutaMelillaLivignoArt267_2 =>
          .value ⟨.thirdTerritoryOutsideEuCustomsAndVatArt267_2, []⟩
      | .canaryFrenchOverseasAthosAlandChannelCampioneLuganoArt267_3 =>
          .value ⟨.thirdTerritoryInsideEuCustomsOutsideVatArt267_3, []⟩
      | .thirdCountryOutsideTfeuArt267_1_d =>
          .value ⟨.thirdCountryOutsideEuArt267_1_d, []⟩

/-!
## 2. Articles 272, 274 & 283(1)-(2) — Barter Exchange, VAT Import Classification & Exempt ICS Chargeability
-/

inductive Art272_274_283Track where
  | barterExchangeArt272
      (involvesReciprocalSupplyOfGoodsOrServices : Option Bool)
      (participantIsTaxablePerson : Option Bool)
  | vatImportDefinitionArt274
      (enteredEuOutsideFreeCirculationTfeu29Art274_a : Option Bool)
      (enteredEuFreeCirculationFromArt267_3ThirdTerritoryArt274_b : Option Bool)
  | exemptIcsChargeabilityArt283_1_2
      (isExemptIcsUnderArt294_2 : Option Bool)
      (chargeableEventYear : Nat)
      (chargeableEventMonth : Nat)
      (invoiceOrSelfInvoiceIssueDate : Option Day)
      (advancePaymentReceivedWithoutInvoice : Option Bool)
      (invoiceOrSelfInvoiceIssuedBy15th : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art272_274_283Facts where
  track : Art272_274_283Track
  deriving Repr, DecidableEq

inductive Art272_274_283OutcomeStatus where
  | eachTaxablePartyMakesSeparateSupplyForConsiderationArt272
  | outsideArt272BarterScope
  | qualifiesAsVatImportUnderArt274_a
  | qualifiesAsVatImportUnderArt274_b
  | notAVatImportArt274
  | outsideArt283StandardArt282ChargeabilityApplies
  | icsChargeableOnInvoiceOrAdvanceInvoiceDateArt283_1
  | icsChargeableOn15thOfFollowingMonthUninvoicedAdvanceIgnoredArt283_1_2
  | needsEvidence
  deriving Repr, DecidableEq

structure Art272_274_283Result where
  outcomeStatus : Art272_274_283OutcomeStatus
  icsChargeabilityDate : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art272_274_283MissingFacts (track : Art272_274_283Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .barterExchangeArt272 recipOpt taxOpt =>
      (if recipOpt.isNone then [.inputFact "f_track_barter_exchange_art272_involves_reciprocal_supply_of_goods_or_services" []] else []) ++
      (if taxOpt.isNone then [.inputFact "f_track_barter_exchange_art272_participant_is_taxable_person" []] else [])
  | .vatImportDefinitionArt274 aOpt bOpt =>
      (if aOpt.isNone then [.inputFact "f_track_vat_import_definition_art274_entered_eu_outside_free_circulation_tfeu29_art274_a" []] else []) ++
      (if bOpt.isNone then [.inputFact "f_track_vat_import_definition_art274_entered_eu_free_circulation_from_art267_3_third_territory_art274_b" []] else [])
  | .exemptIcsChargeabilityArt283_1_2 exemptIcsOpt _ _ invOpt _ issuedOpt =>
      if exemptIcsOpt.isNone then [.inputFact "f_track_exempt_ics_chargeability_art283_1_2_is_exempt_ics_under_art294_2" []]
      else if issuedOpt.isNone then [.inputFact "f_track_exempt_ics_chargeability_art283_1_2_invoice_or_self_invoice_issued_by15th" []]
      else if invOpt.isNone then [.inputFact "f_track_exempt_ics_chargeability_art283_1_2_invoice_or_self_invoice_issue_date" []]
      else []

/-- Evaluates Art. 272 (barter), Art. 274 (VAT import), and Art. 283(1)-(2) + HG Titlul VII pct. 27(1):
    - Gates Art. 283 strictly on `isExemptIcsUnderArt294_2 = true` (routing non-exempt supplies to
      standard Art. 282 chargeability where advance payments apply);
    - Validates `1 ≤ chargeableEventMonth ≤ 12`; an event year or an invoice before 1 January 2025 is before
      the first day the corpus holds law text for;
    - Uses `Option Day` (returning `none` on barter/import tracks so no bogus "Undetermined" date appears);
    - Distinguishes an issued invoice/advance invoice (`Art. 283(1)` / `HG pct. 27(1)`) from an
      uninvoiced advance payment (`Art. 283(2)` excludes `Art. 282(2)(b)`). -/
def evalArt272To274And283BarterImportAndIcsChargeability (f : Art272_274_283Facts) :
    Verdict Art272_274_283Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, art272_274_283MissingFacts f.track⟩
  | .barterExchangeArt272 recipOpt taxOpt =>
      match recipOpt, taxOpt with
      | some true, some true =>
          .value ⟨.eachTaxablePartyMakesSeparateSupplyForConsiderationArt272, none, []⟩
      | some false, _ | _, some false =>
          .value ⟨.outsideArt272BarterScope, none, []⟩
      | _, _ => .value ⟨.needsEvidence, none, art272_274_283MissingFacts f.track⟩
  | .vatImportDefinitionArt274 aOpt bOpt =>
      if aOpt == some true && bOpt == some true then
        .blocked (.conflict 27401 27401)
      else if aOpt == some true then
        .value ⟨.qualifiesAsVatImportUnderArt274_a, none, []⟩
      else if bOpt == some true then
        .value ⟨.qualifiesAsVatImportUnderArt274_b, none, []⟩
      else if aOpt == some false && bOpt == some false then
        .value ⟨.notAVatImportArt274, none, []⟩
      else
        .value ⟨.needsEvidence, none, art272_274_283MissingFacts f.track⟩
  | .exemptIcsChargeabilityArt283_1_2 exemptIcsOpt evYr evMo invOpt _advNoInvOpt issuedOpt =>
      if evMo < 1 || evMo > 12 then
        .blocked (.conflict 28301 28301)
      else if evYr < 2025 then -- statutory-date: Codul fiscal Art. 283(1)-(2) (Legea nr. 227/2015)
        .blocked (.beforeCoverage (ymd 2025 1 1))
      else
        match exemptIcsOpt with
        | none => .value ⟨.needsEvidence, none, art272_274_283MissingFacts f.track⟩
        | some false => .value ⟨.outsideArt283StandardArt282ChargeabilityApplies, none, []⟩
        | some true =>
            let nextYr : Int := if evMo == 12 then (evYr + 1 : Nat) else evYr
            let nextMo : Nat := if evMo == 12 then 1 else evMo + 1
            let day15 := ymd nextYr nextMo 15
            match invOpt with
            | some invDay =>
                if invDay < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
                else if issuedOpt.any (fun issued => issued != decide (invDay ≤ day15)) then
                  .blocked (.conflict 28303 28303)
                else if invDay ≤ day15 then
                  .value ⟨.icsChargeableOnInvoiceOrAdvanceInvoiceDateArt283_1, some invDay, []⟩
                else
                  .value ⟨.icsChargeableOn15thOfFollowingMonthUninvoicedAdvanceIgnoredArt283_1_2, some day15, []⟩
            | none =>
                match issuedOpt with
                | none | some true => .value ⟨.needsEvidence, none, art272_274_283MissingFacts f.track⟩
                | some false =>
                    .value ⟨.icsChargeableOn15thOfFollowingMonthUninvoicedAdvanceIgnoredArt283_1_2, some day15, []⟩

/-!
## 3. Articles 292(1)-(3) & 292^1 — Public-Interest Exemptions, Immovable/Financial Exemptions, Taxation Option & E-Commerce B2B Exemption
-/

inductive Art292PublicInterestKind where
  | medicalDentalHumanBloodOrAmbulanceArt292_1_a_e
  | educationCanteenOrPrivateTutoringArt292_1_f_h
  | socialOrYouthProtectionArt292_1_i_j
  | nonprofitMemberDuesOrFundraisingArt292_1_k_n
  | nonprofitSportOrRecognizedCultureArt292_1_l_m
  | publicBroadcastingOrPostalArt292_1_o_p
  | independentCostSharingGroupExactReimbursementArt292_1_q
  | religiousOrPhilosophicalStaffSupplyArt292_1_r
  | otherNonExemptActivity
  | unknown
  deriving Repr, DecidableEq

inductive Art292Track where
  | publicInterestExemptionArt292_1
      (kind : Art292PublicInterestKind)
      (providerAuthorizedOrRecognized : Option Bool)
      (causesCompetitionDistortion : Option Bool)
      (isGroupAdministrationCostHg51_6 : Option Bool)
  | otherDomesticAndOptionArt292_2_3
      (isExemptFinancialInsuranceGamblingStampsOrResaleArt292_2_a_d_g : Option Bool)
      (isExemptImmovableLeaseOrOldBuildingNonBuildableLandArt292_2_e_f : Option Bool)
      (validTaxationOptionExercisedArt292_3 : Option Bool)
  | ecommerceSupplyToDeemedPlatformArt292_1
      (suppliedToPlatformDeemedReceiverUnderArt270_16 : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art292Facts where
  track : Art292Track
  deriving Repr, DecidableEq

inductive Art292OutcomeStatus where
  | exemptPublicInterestActivityArt292_1
  | noPublicInterestExemptionArt292_1
  | exemptDomesticOperationArt292_2
  | taxableByValidOptionUnderArt292_3
  | notCoveredByArt292_2Exemption
  | exemptEcommerceB2bSupplyToPlatformArt292_1
  | notCoveredByArt292_1PlatformExemption
  | needsEvidence
  deriving Repr, DecidableEq

structure Art292Result where
  outcomeStatus : Art292OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art292MissingFacts (track : Art292Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .publicInterestExemptionArt292_1 kind authOpt distOpt adminOpt =>
      if kind == .unknown then [.inputFact "f_track_public_interest_exemption_art292_1_kind" []]
      else
        (if authOpt.isNone then [.inputFact "f_track_public_interest_exemption_art292_1_provider_authorized_or_recognized" []] else []) ++
        (if (kind == .nonprofitMemberDuesOrFundraisingArt292_1_k_n ||
             kind == .independentCostSharingGroupExactReimbursementArt292_1_q) && distOpt.isNone then
           [.inputFact "f_track_public_interest_exemption_art292_1_causes_competition_distortion" []]
         else []) ++
        (if kind == .independentCostSharingGroupExactReimbursementArt292_1_q && adminOpt.isNone then
           [.inputFact "f_track_public_interest_exemption_art292_1_is_group_administration_cost_hg51_6" []]
         else [])
  | .otherDomesticAndOptionArt292_2_3 finOpt immOpt optOpt =>
      if finOpt.isNone then [.inputFact "f_track_other_domestic_and_option_art292_2_3_is_exempt_financial_insurance_gambling_stamps_or_resale_art292_2_a_d_g" []]
      else if immOpt.isNone then [.inputFact "f_track_other_domestic_and_option_art292_2_3_is_exempt_immovable_lease_or_old_building_non_buildable_land_art292_2_e_f" []]
      else if finOpt == some false && immOpt == some true && optOpt.isNone then
        [.inputFact "f_track_other_domestic_and_option_art292_2_3_valid_taxation_option_exercised_art292_3" []]
      else []
  | .ecommerceSupplyToDeemedPlatformArt292_1 platOpt =>
      if platOpt.isNone then [.inputFact "f_track_ecommerce_supply_to_deemed_platform_art292_1_supplied_to_platform_deemed_receiver_under_art270_16" []] else []

/-- Evaluates Art. 292(1)-(3) and Art. 292^1:
    - Applies the statutory competition-distortion test ONLY to `lit. k)`, `lit. n)`, and `lit. q)`
      (NEVER denying nonprofit sport `lit. l)` or Ministry-recognized culture `lit. m)` on distortion!);
    - Rejects contradictory `Art. 292(2)/(3)` combinations (financial + immovable, or Art. 292(3)
      taxation option exercised on a non-immovable operation). -/
def evalArt292And292_1DomesticAndPlatformVatExemptions (f : Art292Facts) :
    Verdict Art292Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, art292MissingFacts f.track⟩
  | .publicInterestExemptionArt292_1 kind authOpt distOpt adminOpt =>
      match kind with
      | .unknown => .value ⟨.needsEvidence, art292MissingFacts f.track⟩
      | .otherNonExemptActivity =>
          .value ⟨.noPublicInterestExemptionArt292_1, []⟩
      | .nonprofitMemberDuesOrFundraisingArt292_1_k_n
      | .independentCostSharingGroupExactReimbursementArt292_1_q =>
          let group := kind == .independentCostSharingGroupExactReimbursementArt292_1_q
          if group && adminOpt == some true then
            .value ⟨.noPublicInterestExemptionArt292_1, []⟩
          else if group && adminOpt.isNone && authOpt != some false && distOpt != some true then
            .value ⟨.needsEvidence, art292MissingFacts f.track⟩
          else match authOpt, distOpt with
          | some true, some false => .value ⟨.exemptPublicInterestActivityArt292_1, []⟩
          | some false, _ | _, some true =>
              .value ⟨.noPublicInterestExemptionArt292_1, []⟩
          | _, _ => .value ⟨.needsEvidence, art292MissingFacts f.track⟩
      | .medicalDentalHumanBloodOrAmbulanceArt292_1_a_e
      | .educationCanteenOrPrivateTutoringArt292_1_f_h
      | .socialOrYouthProtectionArt292_1_i_j
      | .nonprofitSportOrRecognizedCultureArt292_1_l_m
      | .publicBroadcastingOrPostalArt292_1_o_p
      | .religiousOrPhilosophicalStaffSupplyArt292_1_r =>
          match authOpt with
          | some true => .value ⟨.exemptPublicInterestActivityArt292_1, []⟩
          | some false => .value ⟨.noPublicInterestExemptionArt292_1, []⟩
          | none => .value ⟨.needsEvidence, art292MissingFacts f.track⟩
  | .otherDomesticAndOptionArt292_2_3 finOpt immOpt optOpt =>
      if finOpt == some true && (immOpt == some true || optOpt == some true) then
        .blocked (.conflict 29201 29201)
      else if immOpt == some false && optOpt == some true then
        .blocked (.conflict 29202 29202)
      else if finOpt == some true then
        .value ⟨.exemptDomesticOperationArt292_2, []⟩
      else
        match finOpt, immOpt with
        | some false, some false => .value ⟨.notCoveredByArt292_2Exemption, []⟩
        | some false, some true =>
            match optOpt with
            | some true => .value ⟨.taxableByValidOptionUnderArt292_3, []⟩
            | some false => .value ⟨.exemptDomesticOperationArt292_2, []⟩
            | none => .value ⟨.needsEvidence, art292MissingFacts f.track⟩
        | _, _ => .value ⟨.needsEvidence, art292MissingFacts f.track⟩
  | .ecommerceSupplyToDeemedPlatformArt292_1 platOpt =>
      match platOpt with
      | some true => .value ⟨.exemptEcommerceB2bSupplyToPlatformArt292_1, []⟩
      | some false => .value ⟨.notCoveredByArt292_1PlatformExemption, []⟩
      | none => .value ⟨.needsEvidence, art292MissingFacts f.track⟩

/-!
## 4. Article 293(1) & (3) — Import and ICA VAT Exemptions + COVID-19 Import Exemption Cessation
Note: `Art. 293(2)` (implementing norms delegation) stays honestly unimplemented.
-/

inductive Art293ExemptionGround where
  | domesticMirrorOrFullArt302RefundArt293_1_a_b_c
  | euDirectivesSmallParcelTravellerFinalImportArt293_1_d
  | iossVatIdProvidedAtCustomsArt293_1_d_1
  | diplomaticEuProtocolOrIntlOrgArt293_1_e_f_g
  | euCommissionCovidImportNotForOnwardSaleArt293_1_f_1
  | euCsdpOrNatoArmedForcesArt293_1_g_1_h
  | reimportSameStateOrOutwardProcessingCappedArt293_1_i_j
  | maritimeFishingNetworkEnergyRegime42OrBnrGoldArt293_1_k_l_m_n
  | noneQualifying
  | unknown
  deriving Repr, DecidableEq

inductive Art293ReimportTreatment where
  | unchangedCustomsExemptSameExporterArt293_1_i
  | workUntaxedIfPerformedInRomaniaHg63_5
  | outwardProcessingServiceTaxedSeparatelyHg63_3
  | outwardProcessingServiceInReimportBaseHg63_4
  | outwardProcessingServiceRequiresAssessment
  | unknown
  deriving Repr, DecidableEq

inductive Art293Track where
  | importOrIcaExemptionArt293_1
      (ground : Art293ExemptionGround)
      (statutoryConditionsMet : Option Bool)
      (reimportTreatment : Option Art293ReimportTreatment)
  | covidImportExemptionCessationArt293_3
      (conditionsUnderArt293_1_f_1Ceased : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art293Facts where
  track : Art293Track
  deriving Repr, DecidableEq

inductive Art293OutcomeStatus where
  | exemptImportOrIcaUnderArt293_1
  | partialReimportExportValueOnlySeparateServiceHg63_3
  | partialReimportExportValueOnlyServiceInBaseHg63_4
  | partialReimportExportValueOnlyReviewServiceHg63
  | noReliefOnSelectedGroundArt293_1
  | mustNotifyCustomsAndPayVatUnderCurrentConditionsArt293_3
  | covidImportExemptionContinuesArt293_3
  | needsEvidence
  deriving Repr, DecidableEq

structure Art293Result where
  outcomeStatus : Art293OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art293MissingFacts (track : Art293Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .importOrIcaExemptionArt293_1 ground condOpt treatmentOpt =>
      if ground == .unknown then [.inputFact "f_track_import_or_ica_exemption_art293_1_ground" []]
      else if condOpt.isNone then [.inputFact "f_track_import_or_ica_exemption_art293_1_statutory_conditions_met" []]
      else if treatmentOpt.isNone || treatmentOpt == some .unknown then
        [.inputFact "f_track_import_or_ica_exemption_art293_1_reimport_treatment" []]
      else []
  | .covidImportExemptionCessationArt293_3 ceasedOpt =>
      if ceasedOpt.isNone then [.inputFact "f_track_covid_import_exemption_cessation_art293_3_conditions_under_art293_1_f_1_ceased" []] else []

/-- Evaluates Art. 293(1) import and ICA VAT exemptions across grounds (a)-(n) and Art. 293(3)
    customs notification and subsequent VAT taxation when COVID-19 import exemption conditions cease. -/
def evalArt293ImportAndIcaExemptionsAndCovidClawback (f : Art293Facts) :
    Verdict Art293Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, art293MissingFacts f.track⟩
  | .importOrIcaExemptionArt293_1 ground condOpt treatmentOpt =>
      match ground, condOpt with
      | .unknown, _ => .value ⟨.needsEvidence, art293MissingFacts f.track⟩
      | .noneQualifying, _ => .value ⟨.noReliefOnSelectedGroundArt293_1, []⟩
      | .reimportSameStateOrOutwardProcessingCappedArt293_1_i_j, some true =>
          match treatmentOpt with
          | some .unchangedCustomsExemptSameExporterArt293_1_i
          | some .workUntaxedIfPerformedInRomaniaHg63_5 =>
              .value ⟨.exemptImportOrIcaUnderArt293_1, []⟩
          | some .outwardProcessingServiceTaxedSeparatelyHg63_3 =>
              .value ⟨.partialReimportExportValueOnlySeparateServiceHg63_3, []⟩
          | some .outwardProcessingServiceInReimportBaseHg63_4 =>
              .value ⟨.partialReimportExportValueOnlyServiceInBaseHg63_4, []⟩
          | some .outwardProcessingServiceRequiresAssessment =>
              .value ⟨.partialReimportExportValueOnlyReviewServiceHg63, []⟩
          | none | some .unknown => .value ⟨.needsEvidence, art293MissingFacts f.track⟩
      | _, some true => .value ⟨.exemptImportOrIcaUnderArt293_1, []⟩
      | _, some false => .value ⟨.noReliefOnSelectedGroundArt293_1, []⟩
      | _, none => .value ⟨.needsEvidence, art293MissingFacts f.track⟩
  | .covidImportExemptionCessationArt293_3 ceasedOpt =>
      match ceasedOpt with
      | some true => .value ⟨.mustNotifyCustomsAndPayVatUnderCurrentConditionsArt293_3, []⟩
      | some false => .value ⟨.covidImportExemptionContinuesArt293_3, []⟩
      | none => .value ⟨.needsEvidence, art293MissingFacts f.track⟩

/-!
## 5. Article 294(1^1), (2), (2^1), (4) & (5)(c)-(d) — Direct Certificates, Exempt ICS/D390 (incl. Art. 294(2)(d)), COVID Cessation & Prostheses/Orthopedics
Note: `Art. 294(3)` (MF order delegation) stays honestly unimplemented; `Art. 294(1)` export/traveller/diplomatic rules remain in `TitleVII` / `VatResidual`.
-/

inductive Art294CertificateTiming where
  | heldAuthenticatedAtDelivery
  | obtainedOrAuthenticatedPostDeliveryWithinPrescriptionArt294_1_1_a_d
  | missingAtFiscalInspectionArt294_1_1_b
  | obtainedPostInspectionWithinPrescriptionArt294_1_1_c
  | outsidePrescriptionTerm
  | unknown
  deriving Repr, DecidableEq

inductive Art294ProsthesisKind where
  | nonDentalProsthesisOrAccessoryArt294_5_c
  | orthopedicProductArt294_5_d
  | dentalProsthesisRoutedToArt292_1_b
  | otherMedicalGoods
  | unknown
  deriving Repr, DecidableEq

inductive Art294Track where
  | directCertificateForPrivilegedRoBeneficiaryArt294_1_1
      (beneficiaryEstablishedInRoUnderArt294_1_j_l_l1_m : Option Bool)
      (certificateTiming : Art294CertificateTiming)
  | exemptIcsAndD390GateArt294_2_2_1
      (isQualifyingArt294_2_a_b_c_dIcsOrTransfer : Option Bool)
      (isArt294_2_aOrDTransferSubjectToD390Art294_2_1 : Option Bool)
      (d390FiledCorrectlyOrSatisfactorilyJustifiedArt294_2_1 : Option Bool)
  | covidSupplyExemptionCessationArt294_4
      (conditionsUnderArt294_1_k_1Ceased : Option Bool)
  | prosthesesAccessoriesAndOrthopedicsArt294_5
      (kind : Art294ProsthesisKind)
      (suppliedByDentistOrDentalTechnicianArt292_1_b : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art294Facts where
  track : Art294Track
  deriving Repr, DecidableEq

inductive Art294OutcomeStatus where
  | directExemptionAppliesFromChargeableEventArt294_1_1
  | taxInspectorsMandateVatCollectionFromChargeableEventArt294_1_1_b
  | regularizeExemptionSubjectToLaw207ReverificationArt294_1_1_c
  | directCertificateExemptionInapplicableArt294_1_1
  | exemptIntraCommunitySupplyArt294_2
  | icsExemptionDeniedMissingOrInvalidD390Art294_2_1
  | notQualifyingExemptIcsArt294_2
  | mustNotifyFiscalAuthorityAndApplyCurrentVatArt294_4
  | covidSupplyExemptionContinuesArt294_4
  | exemptWithDeductionRightProsthesisAccessoryOrOrthopedicArt294_5
  | dentalProsthesisExemptWithoutDeductionUnderArt292_1_b
  | noDentalReliefArt292_1_bOr294_5_c
  | notCoveredByArt294_5
  | needsEvidence
  deriving Repr, DecidableEq

structure Art294Result where
  outcomeStatus : Art294OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art294MissingFacts (track : Art294Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .directCertificateForPrivilegedRoBeneficiaryArt294_1_1 benOpt timing =>
      if benOpt.isNone then [.inputFact "f_track_direct_certificate_for_privileged_ro_beneficiary_art294_1_1_beneficiary_established_in_ro_under_art294_1_j_l_l1_m" []]
      else if timing == .unknown then [.inputFact "f_track_direct_certificate_for_privileged_ro_beneficiary_art294_1_1_certificate_timing" []]
      else []
  | .exemptIcsAndD390GateArt294_2_2_1 qualOpt branchADOpt d390Opt =>
      if qualOpt.isNone then [.inputFact "f_track_exempt_ics_and_d390_gate_art294_2_2_1_is_qualifying_art294_2_a_b_c_d_ics_or_transfer" []]
      else if branchADOpt.isNone then [.inputFact "f_track_exempt_ics_and_d390_gate_art294_2_2_1_is_art294_2_a_or_d_transfer_subject_to_d390_art294_2_1" []]
      else if d390Opt.isNone then [.inputFact "f_track_exempt_ics_and_d390_gate_art294_2_2_1_d390_filed_correctly_or_satisfactorily_justified_art294_2_1" []]
      else []
  | .covidSupplyExemptionCessationArt294_4 ceasedOpt =>
      if ceasedOpt.isNone then [.inputFact "f_track_covid_supply_exemption_cessation_art294_4_conditions_under_art294_1_k_1_ceased" []] else []
  | .prosthesesAccessoriesAndOrthopedicsArt294_5 kind dentistOpt =>
      if kind == .dentalProsthesisRoutedToArt292_1_b then
        if dentistOpt.isNone then [.inputFact "f_track_prostheses_accessories_and_orthopedics_art294_5_supplied_by_dentist_or_dental_technician_art292_1_b" []] else []
      else if kind == .unknown then [.inputFact "f_track_prostheses_accessories_and_orthopedics_art294_5_kind" []]
      else []

/-- Evaluates Art. 294(1^1) (direct exemption certificate timing including post-delivery authentication
    and post-inspection CPF Art. 128 reverification), Art. 294(2) & (2^1) (ICS + D390 gate covering
    both Art. 294(2)(a) and Art. 294(2)(d) own-goods transfers inheriting lit. a)), Art. 294(4)
    (COVID-19 exemption cessation), and Art. 294(5)(c)-(d) (prostheses, accessories, and orthopedics). -/
def evalArt294ExportIcsCertificateCovidAndProstheses (f : Art294Facts) :
    Verdict Art294Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, art294MissingFacts f.track⟩
  | .directCertificateForPrivilegedRoBeneficiaryArt294_1_1 benOpt timing =>
      if benOpt == some false then
        .value ⟨.directCertificateExemptionInapplicableArt294_1_1, []⟩
      else
        match benOpt, timing with
        | some true, .heldAuthenticatedAtDelivery
        | some true, .obtainedOrAuthenticatedPostDeliveryWithinPrescriptionArt294_1_1_a_d =>
            .value ⟨.directExemptionAppliesFromChargeableEventArt294_1_1, []⟩
        | some true, .missingAtFiscalInspectionArt294_1_1_b =>
            .value ⟨.taxInspectorsMandateVatCollectionFromChargeableEventArt294_1_1_b, []⟩
        | some true, .obtainedPostInspectionWithinPrescriptionArt294_1_1_c =>
            .value ⟨.regularizeExemptionSubjectToLaw207ReverificationArt294_1_1_c, []⟩
        | some true, .outsidePrescriptionTerm =>
            .value ⟨.directCertificateExemptionInapplicableArt294_1_1, []⟩
        | _, _ => .value ⟨.needsEvidence, art294MissingFacts f.track⟩
  | .exemptIcsAndD390GateArt294_2_2_1 qualOpt branchADOpt d390Opt =>
      if qualOpt == some false then
        .value ⟨.notQualifyingExemptIcsArt294_2, []⟩
      else
        match qualOpt, branchADOpt with
        | some true, some false => .value ⟨.exemptIntraCommunitySupplyArt294_2, []⟩
        | some true, some true =>
            match d390Opt with
            | some true => .value ⟨.exemptIntraCommunitySupplyArt294_2, []⟩
            | some false => .value ⟨.icsExemptionDeniedMissingOrInvalidD390Art294_2_1, []⟩
            | none => .value ⟨.needsEvidence, art294MissingFacts f.track⟩
        | _, _ => .value ⟨.needsEvidence, art294MissingFacts f.track⟩
  | .covidSupplyExemptionCessationArt294_4 ceasedOpt =>
      match ceasedOpt with
      | some true => .value ⟨.mustNotifyFiscalAuthorityAndApplyCurrentVatArt294_4, []⟩
      | some false => .value ⟨.covidSupplyExemptionContinuesArt294_4, []⟩
      | none => .value ⟨.needsEvidence, art294MissingFacts f.track⟩
  | .prosthesesAccessoriesAndOrthopedicsArt294_5 kind dentistOpt =>
      match kind with
      | .unknown => .value ⟨.needsEvidence, art294MissingFacts f.track⟩
      | .nonDentalProsthesisOrAccessoryArt294_5_c | .orthopedicProductArt294_5_d =>
          .value ⟨.exemptWithDeductionRightProsthesisAccessoryOrOrthopedicArt294_5, []⟩
      | .dentalProsthesisRoutedToArt292_1_b =>
          match dentistOpt with
          | some true => .value ⟨.dentalProsthesisExemptWithoutDeductionUnderArt292_1_b, []⟩
          | some false => .value ⟨.noDentalReliefArt292_1_bOr294_5_c, []⟩
          | none => .value ⟨.needsEvidence, art294MissingFacts f.track⟩
      | .otherMedicalGoods => .value ⟨.notCoveredByArt294_5, []⟩

/-!
## 6. Articles 294^1(1)-(2), 295(1)(a)-(e) & 308(2) — Diplomatic Vehicle Clawback, Customs/Offshore/RO VAT Warehouse & ICA Fiscal Representation
Preserves protected supported `308(1)` untouched; keeps `295(2)` honestly unimplemented.
-/

inductive Art294_1DisposalKind where
  | ordinarySaleOrTransfer
  | exportedByExemptAcquirerArt294_1_2_a
  | transferredToQualifyingArt294_1_j_to_lExemptEntityArt294_1_2_b
  | destroyedOrStolenWithOfficialJudicialProofArt294_1_2_c
  | unknown
  deriving Repr, DecidableEq

inductive Art295Operation where
  | futurePlacementSupplyArt295_1_a
  | serviceForFuturePlacementSupplyArt295_1_c
  | currentRegimeSupplyArt295_1_b
  | currentRegimeServiceArt295_1_c
  | unknown
  deriving Repr, DecidableEq

inductive Art294_1_295_308Track where
  | diplomaticVehicleDisposalArt294_1_1_2
      (acquiredExemptUnderArt293_1_eOr294_1_j : Option Bool)
      (originalAcquisitionDate : Option Day)
      (disposalDate : Option Day)
      (disposalKind : Option Art294_1DisposalKind)
      (relievedVatAmountBani : Option Nat)
  | customsOffshoreOrRoVatWarehouseArt295_1
      (isCustomsRegimeOrOffshorePlatformQualifyingUseArt295_1_a_1_7 : Option Bool)
      (isVatWarehouseLocatedInRomaniaArt295_1_a_8 : Option Bool)
      (isImportPlacedInRoVatWarehouseArt295_1_e : Option Bool)
      (isInternalTransitExcludingArt296IntermediariesArt295_1_d : Option Bool)
      (goodsRemainInQualifyingRegimeArt295_1_b_c : Option Bool)
      (supplyOrServiceOperation : Option Art295Operation)
  | icaFiscalRepresentativeArt308_2
      (isTaxableIcaUnderArt308_1 : Option Bool)
      (acquirerEstablishedInEuOutsideRomania : Option Bool)
      (acquirerEstablishedOutsideEu : Option Bool)
      (fiscalRepresentativeAppointedPerNorms : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art294_1_295_308Facts where
  track : Art294_1_295_308Track
  deriving Repr, DecidableEq

inductive Art294_1_295_308OutcomeStatus where
  | mustRepayRelievedVatEarlyDisposalArt294_1_1
  | noRepaymentNotExemptAcquisitionArt294_1_1
  | noRepaymentHeldAtLeastTwoYearsArt294_1_1
  | noRepaymentExportOrProvedDestructionTheftArt294_1_2_a_c
  | noRepaymentNewOwnerAssumesRemainingTwoYearLockInArt294_1_2_b
  | exemptInternationalTrafficOrRoVatWarehouseArt295_1
  | noReliefForStatedOperationArt295_1
  | optionalEuFiscalRepAppointedAndLiableArt308_2_a
  | optionalEuFiscalRepNotAppointedAcquirerRemainsLiableArt308_2_a
  | mandatoryNonEuFiscalRepAppointedAndLiableArt308_2_b
  | mandatoryNonEuFiscalRepMissingBreachArt308_2_b
  | taxableIcaAcquirerLiableWithoutArt308_2Representation
  | nonTaxableIcaOutsideArt308_2
  | needsEvidence
  deriving Repr, DecidableEq

structure Art294_1_295_308Result where
  outcomeStatus : Art294_1_295_308OutcomeStatus
  repayableRelievedVatBani : Option Nat
  lockInExpiryDate : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art294s1_295_308MissingFacts (track : Art294_1_295_308Track) : List FactKey :=
  match track with
  | .unknown => [.inputFact "f_track" []]
  | .diplomaticVehicleDisposalArt294_1_1_2 exOpt acqOpt dispOpt dispKind vatOpt =>
      if exOpt.isNone then [.inputFact "f_track_diplomatic_vehicle_disposal_art294_1_1_2_acquired_exempt_under_art293_1_e_or294_1_j" []]
      else if acqOpt.isNone || dispOpt.isNone then
        (if acqOpt.isNone then [.inputFact "f_track_diplomatic_vehicle_disposal_art294_1_1_2_original_acquisition_date" []] else []) ++
        (if dispOpt.isNone then [.inputFact "f_track_diplomatic_vehicle_disposal_art294_1_1_2_disposal_date" []] else [])
      else if dispKind.isNone || dispKind == some .unknown then
        [.inputFact "f_track_diplomatic_vehicle_disposal_art294_1_1_2_disposal_kind" []]
      else if dispKind == some .ordinarySaleOrTransfer && vatOpt.isNone then
        [.inputFact "f_track_diplomatic_vehicle_disposal_art294_1_1_2_relieved_vat_amount_lei" []]
      else []
  | .customsOffshoreOrRoVatWarehouseArt295_1 custOpt whRoOpt impWhOpt transOpt stayOpt opOpt =>
      if custOpt == some true || whRoOpt == some true || impWhOpt == some true || transOpt == some true then
        if opOpt.isNone || opOpt == some .unknown then
          [.inputFact "f_track_customs_offshore_or_ro_vat_warehouse_art295_1_supply_or_service_operation" []]
        else if stayOpt.isNone then
          [.inputFact "f_track_customs_offshore_or_ro_vat_warehouse_art295_1_goods_remain_in_qualifying_regime_art295_1_b_c" []]
        else []
      else
        (if custOpt.isNone then [.inputFact "f_track_customs_offshore_or_ro_vat_warehouse_art295_1_is_customs_regime_or_offshore_platform_qualifying_use_art295_1_a_1_7" []] else []) ++
        (if whRoOpt.isNone then [.inputFact "f_track_customs_offshore_or_ro_vat_warehouse_art295_1_is_vat_warehouse_located_in_romania_art295_1_a_8" []] else []) ++
        (if impWhOpt.isNone then [.inputFact "f_track_customs_offshore_or_ro_vat_warehouse_art295_1_is_import_placed_in_ro_vat_warehouse_art295_1_e" []] else []) ++
        (if transOpt.isNone then [.inputFact "f_track_customs_offshore_or_ro_vat_warehouse_art295_1_is_internal_transit_excluding_art296_intermediaries_art295_1_d" []] else [])
  | .icaFiscalRepresentativeArt308_2 icaOpt euOutRoOpt nonEuOpt repOpt =>
      if icaOpt.isNone then [.inputFact "f_track_ica_fiscal_representative_art308_2_is_taxable_ica_under_art308_1" []]
      else if euOutRoOpt.isNone || nonEuOpt.isNone then
        (if euOutRoOpt.isNone then [.inputFact "f_track_ica_fiscal_representative_art308_2_acquirer_established_in_eu_outside_romania" []] else []) ++
        (if nonEuOpt.isNone then [.inputFact "f_track_ica_fiscal_representative_art308_2_acquirer_established_outside_eu" []] else [])
      else if repOpt.isNone then
        [.inputFact "f_track_ica_fiscal_representative_art308_2_fiscal_representative_appointed_per_norms" []]
      else []

/-- Evaluates Art. 294^1(1)-(2) (exact 2-year calendar period from original acquisition/import date,
    no false `0` on non-exempt acquisitions, non-zero relieved VAT check on early ordinary sales,
    exact carryover lock-in expiry date), Art. 295(1)(a)-(e) (including `(e)` imports into RO VAT
    warehouses and `(b)-(c)` ongoing-regime condition), and Art. 308(2) (blocking mutually exclusive
    EU + non-EU establishment flags). -/
def evalArt294s1DiplomaticVehicleArt295CustomsAndArt308FiscalRep (f : Art294_1_295_308Facts) :
    Verdict Art294_1_295_308Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, art294s1_295_308MissingFacts f.track⟩
  | .diplomaticVehicleDisposalArt294_1_1_2 exOpt acqOpt dispOpt dispKind vatOpt =>
      match exOpt with
      | none => .value ⟨.needsEvidence, none, none, art294s1_295_308MissingFacts f.track⟩
      | some false =>
          .value ⟨.noRepaymentNotExemptAcquisitionArt294_1_1, none, none, []⟩
      | some true =>
          match acqOpt, dispOpt with
          | some acqDay, some dispDay =>
              if dispDay < acqDay then
                .blocked (.conflict 294101 294101)
              else if dispDay < ymd 2025 1 1 then
                .blocked (.beforeCoverage (ymd 2025 1 1))
              else
                let twoYrEnd := twoYearAnniversaryDay acqDay
                if dispDay ≥ twoYrEnd then
                  .value ⟨.noRepaymentHeldAtLeastTwoYearsArt294_1_1, some 0, some twoYrEnd, []⟩
                else
                  match dispKind with
                  | none | some .unknown => .value ⟨.needsEvidence, none, some twoYrEnd, art294s1_295_308MissingFacts f.track⟩
                  | some .exportedByExemptAcquirerArt294_1_2_a
                  | some .destroyedOrStolenWithOfficialJudicialProofArt294_1_2_c =>
                      .value ⟨.noRepaymentExportOrProvedDestructionTheftArt294_1_2_a_c, some 0, some twoYrEnd, []⟩
                  | some .transferredToQualifyingArt294_1_j_to_lExemptEntityArt294_1_2_b =>
                      .value ⟨.noRepaymentNewOwnerAssumesRemainingTwoYearLockInArt294_1_2_b,
                              some 0, some twoYrEnd, []⟩
                  | some .ordinarySaleOrTransfer =>
                      match vatOpt with
                      | none => .value ⟨.needsEvidence, none, some twoYrEnd, art294s1_295_308MissingFacts f.track⟩
                      | some 0 => .blocked (.conflict 294102 294102)
                      | some v => .value ⟨.mustRepayRelievedVatEarlyDisposalArt294_1_1, some v, some twoYrEnd, []⟩
          | _, _ => .value ⟨.needsEvidence, none, none, art294s1_295_308MissingFacts f.track⟩
  | .customsOffshoreOrRoVatWarehouseArt295_1 custOpt whRoOpt impWhOpt transOpt stayOpt opOpt =>
      -- (d) and (e) are independent grounds. Only an in-regime supply or service needs retention.
      if impWhOpt == some true || transOpt == some true then
        .value ⟨.exemptInternationalTrafficOrRoVatWarehouseArt295_1, none, none, []⟩
      else if custOpt == some true || whRoOpt == some true then
        match opOpt with
        | some .futurePlacementSupplyArt295_1_a | some .serviceForFuturePlacementSupplyArt295_1_c =>
            .value ⟨.exemptInternationalTrafficOrRoVatWarehouseArt295_1, none, none, []⟩
        | some .currentRegimeSupplyArt295_1_b | some .currentRegimeServiceArt295_1_c =>
            match stayOpt with
            | some true => .value ⟨.exemptInternationalTrafficOrRoVatWarehouseArt295_1, none, none, []⟩
            | some false => .value ⟨.noReliefForStatedOperationArt295_1, none, none, []⟩
            | none => .value ⟨.needsEvidence, none, none, art294s1_295_308MissingFacts f.track⟩
        | none | some .unknown => .value ⟨.needsEvidence, none, none, art294s1_295_308MissingFacts f.track⟩
      else if custOpt == some false && whRoOpt == some false && impWhOpt == some false && transOpt == some false then
        .value ⟨.noReliefForStatedOperationArt295_1, none, none, []⟩
      else
        .value ⟨.needsEvidence, none, none, art294s1_295_308MissingFacts f.track⟩
  | .icaFiscalRepresentativeArt308_2 icaOpt euOutRoOpt nonEuOpt repOpt =>
      if euOutRoOpt == some true && nonEuOpt == some true then
        .blocked (.conflict 30801 30801)
      else if icaOpt == some false then
        .value ⟨.nonTaxableIcaOutsideArt308_2, none, none, []⟩
      else
        match icaOpt, euOutRoOpt, nonEuOpt with
        | some true, some false, some false =>
            .value ⟨.taxableIcaAcquirerLiableWithoutArt308_2Representation, none, none, []⟩
        | some true, some true, some false =>
            match repOpt with
            | some true => .value ⟨.optionalEuFiscalRepAppointedAndLiableArt308_2_a, none, none, []⟩
            | some false => .value ⟨.optionalEuFiscalRepNotAppointedAcquirerRemainsLiableArt308_2_a, none, none, []⟩
            | none => .value ⟨.needsEvidence, none, none, art294s1_295_308MissingFacts f.track⟩
        | some true, some false, some true =>
            match repOpt with
            | some true => .value ⟨.mandatoryNonEuFiscalRepAppointedAndLiableArt308_2_b, none, none, []⟩
            | some false => .value ⟨.mandatoryNonEuFiscalRepMissingBreachArt308_2_b, none, none, []⟩
            | none => .value ⟨.needsEvidence, none, none, art294s1_295_308MissingFacts f.track⟩
        | _, _, _ => .value ⟨.needsEvidence, none, none, art294s1_295_308MissingFacts f.track⟩

/-!
## Universal Kernel-Verified Invariants (statutory properties and boundary regressions)
-/

/-- **U1 (`Art. 266(3)(a)` pct. 1–2)**: High-seas vessels and international-airline aircraft are
    universally excluded from new means of transport (while land motor vehicles NEVER accept this exclusion). -/
theorem art266_3_excluded_vessel_or_aircraft_never_new
    (dim kw m u : Option Rat) :
    evalArt265To267VatDefinitionsNewMeansAndTerritory
      ⟨.newMeansOfTransportArt266_3 .vessel (some true) (some true) dim kw m u⟩ =
      .value ⟨.notNewMeansOfTransportArt266_3, []⟩ ∧
    evalArt265To267VatDefinitionsNewMeansAndTerritory
      ⟨.newMeansOfTransportArt266_3 .aircraft (some true) (some true) dim kw m u⟩ =
      .value ⟨.notNewMeansOfTransportArt266_3, []⟩ := by
  constructor <;> rfl

/-- **U2 (`Art. 283(2)`)**: For an exempt intra-Community supply (`2025 ≤ yr`) with no invoice issued
    before the 15th of the following month, an uninvoiced advance payment (`adv : Bool`) never
    accelerates chargeability ahead of the 15th of the following month. -/
theorem art283_2_advance_payment_never_triggers_ics_chargeability (yr : Nat) (hyr : yr ≥ 2025) (adv : Bool) :
    evalArt272To274And283BarterImportAndIcsChargeability
      ⟨.exemptIcsChargeabilityArt283_1_2 (some true) yr 5 none (some adv) (some false)⟩ =
      .value ⟨.icsChargeableOn15thOfFollowingMonthUninvoicedAdvanceIgnoredArt283_1_2,
              some (ymd (yr : Int) 6 15), []⟩ := by
  have hge : ¬ yr < 2025 := by omega
  simp [evalArt272To274And283BarterImportAndIcsChargeability, hge]

/-- **U3 (`Art. 292^1`)**: Any supply of goods to a deemed-supplier electronic interface under
    Art. 270(16) is universally VAT exempt under Art. 292^1. -/
theorem art292_1_supply_to_deemed_platform_exempt :
    evalArt292And292_1DomesticAndPlatformVatExemptions
      ⟨.ecommerceSupplyToDeemedPlatformArt292_1 (some true)⟩ =
      .value ⟨.exemptEcommerceB2bSupplyToPlatformArt292_1, []⟩ := by
  rfl

/-- **U4 (`Art. 292(1)(l)-(m)`)**: Authorized nonprofit sport and Ministry-recognized cultural
    services are universally exempt under Art. 292(1)(l)-(m) regardless of `causesCompetitionDistortion`. -/
theorem art292_1_l_m_sport_culture_not_denied_by_distortion (dist : Option Bool) :
    evalArt292And292_1DomesticAndPlatformVatExemptions
      ⟨.publicInterestExemptionArt292_1 .nonprofitSportOrRecognizedCultureArt292_1_l_m (some true) dist none⟩ =
      .value ⟨.exemptPublicInterestActivityArt292_1, []⟩ := by
  rfl

/-- **U5 (`Art. 294(5)(c)`)**: Dental prostheses supplied by dentists or dental technicians receive the Art. 292(1)(b)
    exemption without deduction right rather than the Art. 294(5)(c) zero-rate exemption. -/
theorem art294_5_c_dental_prostheses_routed_to_art292_1_b :
    evalArt294ExportIcsCertificateCovidAndProstheses
      ⟨.prosthesesAccessoriesAndOrthopedicsArt294_5 .dentalProsthesisRoutedToArt292_1_b (some true)⟩ =
      .value ⟨.dentalProsthesisExemptWithoutDeductionUnderArt292_1_b, []⟩ := by
  rfl

/-- **U6 (`Art. 294^1(1)`)**: A diplomatic vehicle disposed of on or after its exact 2-year calendar
    anniversary universally incurs zero VAT repayment. -/
theorem art294_1_held_at_least_two_years_no_repayment
    (acqDay dispDay : Day) (hge : dispDay ≥ twoYearAnniversaryDay acqDay)
    (hcov : ¬ dispDay < ymd 2025 1 1)
    (hord : ¬ dispDay < acqDay) (dk : Option Art294_1DisposalKind) (vat : Option Nat) :
    evalArt294s1DiplomaticVehicleArt295CustomsAndArt308FiscalRep
      ⟨.diplomaticVehicleDisposalArt294_1_1_2 (some true) (some acqDay) (some dispDay) dk vat⟩ =
      .value ⟨.noRepaymentHeldAtLeastTwoYearsArt294_1_1, some 0, some (twoYearAnniversaryDay acqDay), []⟩ := by
  simp [evalArt294s1DiplomaticVehicleArt295CustomsAndArt308FiscalRep, hord, hge, hcov]

/-- **U7 (`Art. 308(2)`)**: Contradictory EU-outside-Romania and non-EU establishment flags are
    universally rejected with a conflict regardless of `repOpt`. -/
theorem art308_2_mutually_exclusive_eu_non_eu_conflict (rep : Option Bool) :
    evalArt294s1DiplomaticVehicleArt295CustomsAndArt308FiscalRep
      ⟨.icaFiscalRepresentativeArt308_2 (some true) (some true) (some true) rep⟩ =
      .blocked (.conflict 30801 30801) := by
  rfl

-- 8 Kernel Regressions (`decide +kernel`)

theorem art266_3_land_vehicle_ignores_missing_maritime_flag_and_blocks_true :
    (evalArt265To267VatDefinitionsNewMeansAndTerritory
      ⟨.newMeansOfTransportArt266_3 .landMotorVehicle (some true) none
        (some (1500 : Rat)) (some (85 : Rat)) (some (10 : Rat)) (some (4500 : Rat))⟩ =
      .value ⟨.qualifiesAsNewMeansOfTransportArt266_3, []⟩) ∧
    (evalArt265To267VatDefinitionsNewMeansAndTerritory
      ⟨.newMeansOfTransportArt266_3 .landMotorVehicle (some true) (some true)
        (some (2000 : Rat)) (some (150 : Rat)) (some (1 : Rat)) (some (100 : Rat))⟩ =
      .blocked (.conflict 266301 266301)) := by
  decide +kernel

theorem art266_3_fractional_rat_boundaries :
    -- 7.55m vessel > 7.5m, 7.25 kW car > 7.2 kW, 6.03 months > 6 months with 7000 km -> not new!
    (evalArt265To267VatDefinitionsNewMeansAndTerritory
      ⟨.newMeansOfTransportArt266_3 .vessel (some true) (some false)
        (some ((755 : Rat) / 100)) none (some (2 : Rat)) (some (200 : Rat))⟩ =
      .value ⟨.qualifiesAsNewMeansOfTransportArt266_3, []⟩) ∧
    (evalArt265To267VatDefinitionsNewMeansAndTerritory
      ⟨.newMeansOfTransportArt266_3 .landMotorVehicle (some true) none
        (some (40 : Rat)) (some ((725 : Rat) / 100)) (some ((603 : Rat) / 100)) (some (7000 : Rat))⟩ =
      .value ⟨.notNewMeansOfTransportArt266_3, []⟩) := by
  decide +kernel

theorem art267_4_b_isle_of_man_conflict :
    evalArt265To267VatDefinitionsNewMeansAndTerritory
      ⟨.territorialStatusArt267 .isleOfManAssimilatedUkArt267_4_b⟩ =
      .value ⟨.ukIsleOfManPreBrexitTextVsPostBrexitThirdCountryConflictArt267_4_b, []⟩ := by
  decide +kernel

theorem art283_1_december_rollover_and_invalid_month_conflict :
    (evalArt272To274And283BarterImportAndIcsChargeability
      ⟨.exemptIcsChargeabilityArt283_1_2 (some true) 2026 12 none (some true) (some false)⟩ =
      .value ⟨.icsChargeableOn15thOfFollowingMonthUninvoicedAdvanceIgnoredArt283_1_2,
              some (ymd 2027 1 15), []⟩) ∧
    (evalArt272To274And283BarterImportAndIcsChargeability
      ⟨.exemptIcsChargeabilityArt283_1_2 (some true) 2026 13 none (some true) none⟩ =
      .blocked (.conflict 28301 28301)) := by
  decide +kernel

theorem art292_2_3_contradiction_blocked :
    evalArt292And292_1DomesticAndPlatformVatExemptions
      ⟨.otherDomesticAndOptionArt292_2_3 (some true) (some true) (some true)⟩ =
      .blocked (.conflict 29201 29201) := by
  decide +kernel

theorem art294_1_1_post_inspection_reverification :
    evalArt294ExportIcsCertificateCovidAndProstheses
      ⟨.directCertificateForPrivilegedRoBeneficiaryArt294_1_1
        (some true) .obtainedPostInspectionWithinPrescriptionArt294_1_1_c⟩ =
      .value ⟨.regularizeExemptionSubjectToLaw207ReverificationArt294_1_1_c, []⟩ := by
  decide +kernel

theorem art294_1_exact_two_year_boundary :
    -- 2024-06-15 -> 2026-06-14 is early (<2y); 2026-06-15 is >=2y (no repayment)
    (evalArt294s1DiplomaticVehicleArt295CustomsAndArt308FiscalRep
      ⟨.diplomaticVehicleDisposalArt294_1_1_2 (some true) (some (ymd 2024 6 15))
        (some (ymd 2026 6 14)) (some .ordinarySaleOrTransfer) (some 1900000)⟩ =
      .value ⟨.mustRepayRelievedVatEarlyDisposalArt294_1_1, some 1900000, some (ymd 2026 6 15), []⟩) ∧
    (evalArt294s1DiplomaticVehicleArt295CustomsAndArt308FiscalRep
      ⟨.diplomaticVehicleDisposalArt294_1_1_2 (some true) (some (ymd 2024 6 15))
        (some (ymd 2026 6 15)) (some .ordinarySaleOrTransfer) (some 1900000)⟩ =
      .value ⟨.noRepaymentHeldAtLeastTwoYearsArt294_1_1, some 0, some (ymd 2026 6 15), []⟩) := by
  decide +kernel

theorem art295_1_e_import_into_ro_vat_warehouse :
    evalArt294s1DiplomaticVehicleArt295CustomsAndArt308FiscalRep
      ⟨.customsOffshoreOrRoVatWarehouseArt295_1 (some false) (some false) (some true) (some false) none none⟩ =
      .value ⟨.exemptInternationalTrafficOrRoVatWarehouseArt295_1, none, none, []⟩ := by
  decide +kernel

theorem art266_independent_thresholds :
    evalArt265To267VatDefinitionsNewMeansAndTerritory
      ⟨.newMeansOfTransportArt266_3 .landMotorVehicle (some true) none (some 2000) none (some 1) none⟩ =
      .value ⟨.qualifiesAsNewMeansOfTransportArt266_3, []⟩ ∧
    evalArt265To267VatDefinitionsNewMeansAndTerritory
      ⟨.newMeansOfTransportArt266_3 .landMotorVehicle (some true) none (some 48) (some (36 / 5)) none none⟩ =
      .value ⟨.notNewMeansOfTransportArt266_3, []⟩ := by
  decide +kernel

theorem art283_unknown_invoice_independent_of_advances (advance : Option Bool) :
    evalArt272To274And283BarterImportAndIcsChargeability
      ⟨.exemptIcsChargeabilityArt283_1_2 (some true) 2026 1 none advance none⟩ =
      .value ⟨.needsEvidence, none, [.inputFact "f_track_exempt_ics_chargeability_art283_1_2_invoice_or_self_invoice_issued_by15th" []]⟩ := by
  rfl

theorem vat_relief_requires_specific_evidence :
    evalArt292And292_1DomesticAndPlatformVatExemptions
      ⟨.publicInterestExemptionArt292_1 .independentCostSharingGroupExactReimbursementArt292_1_q
        (some true) (some false) (some true)⟩ = .value ⟨.noPublicInterestExemptionArt292_1, []⟩ ∧
    evalArt293ImportAndIcaExemptionsAndCovidClawback
      ⟨.importOrIcaExemptionArt293_1 .reimportSameStateOrOutwardProcessingCappedArt293_1_i_j
        (some true) (some .outwardProcessingServiceInReimportBaseHg63_4)⟩ =
      .value ⟨.partialReimportExportValueOnlyServiceInBaseHg63_4, []⟩ ∧
    evalArt294ExportIcsCertificateCovidAndProstheses
      ⟨.prosthesesAccessoriesAndOrthopedicsArt294_5 .dentalProsthesisRoutedToArt292_1_b none⟩ =
      .value ⟨.needsEvidence, [.inputFact "f_track_prostheses_accessories_and_orthopedics_art294_5_supplied_by_dentist_or_dental_technician_art292_1_b" []]⟩ := by
  decide +kernel

theorem art295_import_placement_independent_of_retention (stay : Option Bool) :
    evalArt294s1DiplomaticVehicleArt295CustomsAndArt308FiscalRep
      ⟨.customsOffshoreOrRoVatWarehouseArt295_1 none none (some true) none stay none⟩ =
      .value ⟨.exemptInternationalTrafficOrRoVatWarehouseArt295_1, none, none, []⟩ := by
  rfl

example :
    (match evalArt265To267VatDefinitionsNewMeansAndTerritory ⟨.territorialStatusArt267 .unknown⟩ with
     | .value r => r.missingFacts == [.inputFact "f_track_territorial_status_art267_territory" []]
     | _ => false) = true ∧
    (match evalArt293ImportAndIcaExemptionsAndCovidClawback ⟨.importOrIcaExemptionArt293_1 .unknown none none⟩ with
     | .value r => r.missingFacts == [.inputFact "f_track_import_or_ica_exemption_art293_1_ground" []]
     | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art265_308_VatExempt
