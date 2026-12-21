-- ABOUTME: Formalization of Romanian Fiscal Code Arts. 269, 270 and 270^1 (Title VII VAT taxable persons, fiscal group, supply of goods, TOGC, free-goods ceilings, intra-EU transfers and call-off stock).
-- ABOUTME: Implements HG 1/2016 Title VII points 4-7 and full multi-event Art. 270^1(1)-(10) call-off stock evaluation while preserving all protected Art. 270(15)-(16) and legacy paths.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Parameters.Vat

namespace RoFiscal.Articles.VatSpecial

open RoFiscal.Core

/-- Calendar quarter (`1..4`) of a valid `Core.Date` (`month ∈ 1..12`). -/
def dateQuarter (c : Core.Date) : Nat :=
  (c.month - 1) / 3 + 1

/-- Advance a `Core.Date` by `n` calendar years; returns `none` if that calendar day does not exist (29 Feb -> non-leap year). -/
def datePlusYears (c : Core.Date) (n : Nat) : Option Core.Date :=
  if !c.isValid then none
  else
    let ny := c.year + (n : Int)
    if c.day ≤ daysInMonth ny c.month then some { year := ny, month := c.month, day := c.day }
    else none

/-- First day the standard VAT rate schedule holds a value for. -/
def vatRateMinValidDay : Day := RoFiscal.Parameters.Vat.standardVatRate.earliest.first

/-- The calendar year of `vatRateMinValidDay`, the first covered day. An operation year before it is before coverage. -/
def firstCoveredYear : Nat := 2025

theorem firstCoveredYear_starts_coverage : ymd firstCoveredYear 1 1 = vatRateMinValidDay := by decide +kernel

/-- Standard VAT rate in percent on a day (`Art. 291(1)`), read from its dated schedule. A day
    before the first day the corpus holds law text for is blocked as before coverage. -/
def evalStandardVatRatePct (d : Day) : Verdict Nat :=
  (RoFiscal.Parameters.Vat.standardVatRate.eval d).map (fun rate => rate.num * 100 / rate.den)

/-- The schedule gives `19%` from `2025-01-01` and `21%` from `2025-08-01` (`Legea nr. 141/2025`),
    and nothing before 2025. -/
theorem evalStandardVatRatePct_eq (d : Day) :
    evalStandardVatRatePct d =
      if d < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
      else if d < ymd 2025 8 1 then .value 19
      else .value 21 := by
  unfold evalStandardVatRatePct Schedule.eval Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Vat.standardVatRate, List.foldl, vatRateMinValidDay,
    Option.any_none, Bool.false_eq_true, ite_false]
  by_cases h1 : d < ymd 2025 1 1
  · simp [h1, Verdict.map]
  · by_cases h2 : d < ymd 2025 8 1
    · have h3 : ¬ ymd 2025 8 1 ≤ d := Int.not_le.mpr h2
      simp [h1, h2, h3, Verdict.map]
    · have h3 : ymd 2025 8 1 ≤ d := Int.not_lt.mp h2
      simp [h1, h2, h3, Verdict.map]

namespace BlockId
def invalidDate  : Nat := 1
def invalidMonth : Nat := 31528 -- Arts. 315^2(18), 315^3(6): month outside 1..12
end BlockId

end RoFiscal.Articles.VatSpecial

namespace RoFiscal.Articles.Art269_270s1

open RoFiscal.Core

private def optDateValid269 : Option Core.Date → Bool
  | none => true
  | some d => d.isValid

/-- Advance a `CivilDate` by `months` calendar months, clamping day to `daysInMonth` (matches `VatResidual.Date.shift`). -/
private def shiftCivilDateMonths (c : Core.Date) (months : Nat) : Core.Date :=
  let m0 : Nat := if 1 ≤ c.month then c.month - 1 else 0
  let total : Nat := m0 + months
  let ny : Int := c.year + (total / 12 : Nat)
  let nm : Nat := total % 12 + 1
  { year := ny, month := nm, day := min c.day (daysInMonth ny nm) }

/-- First day of the next calendar month following `c` (`HG pct. 5(8)(a)`). -/
private def firstDayNextMonth (c : Core.Date) : Core.Date :=
  let nxt := shiftCivilDateMonths { year := c.year, month := c.month, day := 1 } 1
  { year := nxt.year, month := nxt.month, day := 1 }

/-- First day of the next calendar quarter following `c` (`HG pct. 5(8)(b)` for quarterly VAT periods). -/
private def firstDayNextQuarter (c : Core.Date) : Core.Date :=
  let q := RoFiscal.Articles.VatSpecial.dateQuarter c
  if q == 4 then { year := c.year + 1, month := 1, day := 1 }
  else { year := c.year, month := q * 3 + 1, day := 1 }

/-- Add `n` calendar days to a `Core.Date` using `Core.Date.ofDay`. -/
private def addDaysCivil (c : Core.Date) (n : Nat) : Core.Date :=
  Core.Date.ofDay (c.serial + (n : Int))

/-!
## 1. Taxable Person Status, Real-Estate Individuals, Public Bodies & Unincorporated Associations
(`Art. 269(1)-(8),(10)-(11)` & `HG 1/2016 Titlul VII pct. 4, pct. 6`)
-/

inductive EconomicActivityKind269_2 where
  | noneOrNonEconomic
  | producerTraderOrServiceProvider
  | extractiveOrAgricultural
  | liberalOrAssimilatedProfession
  | continuousExploitationOfProperty
deriving DecidableEq, Repr

inductive PublicBodyListedActivity269_7 where
  | none
  | telecommunications269_7a
  | waterGasElectricityHeatCooling269_7b
  | transportOfGoodsOrPassengers269_7c
  | portOrAirportServices269_7d
  | supplyOfNewGoodsProducedForSale269_7e
  | tradeFairsAndExhibitions269_7f
  | warehousing269_7g
  | commercialAdvertisingBodies269_7h
  | travelAgencies269_7i
  | staffShopsCanteensRestaurants269_7j
  | publicRadioAndTelevision269_7k
  | agriculturalInterventionAgencies269_7l
deriving DecidableEq, Repr

inductive ActorProfile269 where
  /-- General person evaluated under `Art. 269(1)-(2),(4)`. -/
  | generalPerson
  /-- Natural person selling immovable property (`Art. 269(3)` & `HG pct. 4(2)-(5)`). -/
  | individualRealEstateSellerHg4
  /-- Public institution or intergovernmental international public law body (`Art. 269(5)-(7)`). -/
  | publicInstitutionOrIntlPublicBody
  /-- Occasional intra-EU supplier of a new means of transport (`Art. 269(8)`). -/
  | occasionalNewVehicleIntraEuSupplier
  /-- Unincorporated commercial association itself (association in participation, joint venture, consortium: `Art. 269(11)`). -/
  | unincorporatedAssociationItself269_11
  /-- Partner/associate of an unincorporated association for activities outside the association's name (`Art. 269(10)`). -/
  | partnerOutsideUnincorporatedAssociation269_10
deriving DecidableEq, Repr

inductive IndividualRealEstatePatternHg4 where
  /-- `HG pct. 4(2)`: personal residence, vacation home, personal-use asset, inherited or restitution property. -/
  | personalUseInheritedOrRestitutionHg4_2
  /-- `HG pct. 4(4)`: constructing immovable property for sale (continuous from preparation/intent, even 1 unit). -/
  | constructingForSaleHg4_4
  /-- `HG pct. 4(5)`: reselling purchased land/buildings (`1` sale in calendar year = occasional; `≥ 2` = continuous). -/
  | purchasedForResaleHg4_5
deriving DecidableEq, Repr

structure TaxablePerson269Facts where
  operationDate : Core.Date
  actorProfile : ActorProfile269
  /-- `Art. 269(4)`: bound to an employer by an employment contract or equivalent employer-employee relationship. -/
  boundByEmploymentRelationshipArt269_4 : Option Bool := none
  /-- `Art. 269(1)`: acts independently (outside employment subordination). -/
  actsIndependently : Option Bool := none
  /-- `Art. 269(2)`: nature of economic activity. -/
  activityKind : Option EconomicActivityKind269_2 := none
  -- Individual immovable property sales (Art. 269(3), HG pct. 4(2)-(5)):
  individualRealEstatePattern : Option IndividualRealEstatePatternHg4 := none
  /-- Number of resale transactions of purchased land/buildings in the calendar year (`HG pct. 4(5)`). -/
  resaleTransactionsInCalendarYear : Option Nat := none
  /-- `HG pct. 4(3), (5) ex. 3, (6)`: whether the individual is already a VAT taxable person (from prior real estate sales or other economic activities). -/
  alreadyTaxablePerson : Option Bool := none
  /-- `HG pct. 4(5)`: whether the individual is already constructing immovable property for sale (`HG pct. 4(4)`). -/
  alreadyConstructingImmovableForSale : Option Bool := none
  -- Public institutions & international public bodies (Art. 269(5)-(7)):
  /-- `Art. 269(5)`: activity carried out in the capacity of a public authority. -/
  actingAsPublicAuthorityArt269_5 : Option Bool := none
  /-- `Art. 269(6)`: public-authority activity is exempt from VAT under `Art. 292`. -/
  publicAuthorityActivityExemptArt292 : Option Bool := none
  /-- `Art. 269(7)(a)-(l)`: activity is one of the 12 mandatory taxable-person activities. -/
  publicBodyListedActivity : Option PublicBodyListedActivity269_7 := none
  /-- `Art. 269(5)`: non-taxable treatment would cause significant competition distortions (requires factual appraisal). -/
  wouldCauseCompetitionDistortionArt269_5 : Option Bool := none
  -- Unincorporated association partner (Art. 269(10)):
  /-- `Art. 269(10)`: economic activity is NOT conducted in the name of the unincorporated association. -/
  activityConductedOutsideAssociationName : Option Bool := none
deriving DecidableEq, Repr

inductive TaxablePerson269Status where
  | taxablePersonGeneralArt269_1_2
  | taxablePersonIndividualRealEstateContinuousHg4
  | taxablePersonPublicBodyArt292ExemptArt269_6
  | taxablePersonPublicBodyListedActivityArt269_7
  | taxablePersonPublicBodyCompetitionDistortionArt269_5
  | taxablePersonOccasionalNewVehicleIcsArt269_8
  | taxablePersonPartnerSeparateActivityArt269_10
  | nonTaxableEmployeeNotIndependentArt269_4
  | nonTaxableNoIndependentEconomicActivityArt269_1_2
  | nonTaxableIndividualPersonalOrSingleOccasionalSaleHg4
  | nonTaxablePublicAuthorityNoDistortionArt269_5
  | nonTaxableUnincorporatedAssociationNotSeparateArt269_11
  | needsCompetitionDistortionAppraisalArt269_5
  | conflictingTaxablePersonFacts
  | missingTaxablePersonEvidence
deriving DecidableEq, Repr

structure TaxablePerson269Result where
  status : TaxablePerson269Status
  isTaxablePerson : Option Bool
  /-- `HG pct. 4(5)`: first resale of two in a calendar year is untaxed itself but counts toward the `Art. 310` ceiling. -/
  firstResaleUntaxedCountsTowardArt310 : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art269TaxablePersonMissingFacts (f : TaxablePerson269Facts)
    (st : TaxablePerson269Status) : List FactKey :=
  match st with
  | .needsCompetitionDistortionAppraisalArt269_5 =>
      if f.wouldCauseCompetitionDistortionArt269_5.isNone then
        [.inputFact "f_would_cause_competition_distortion_art269_5" []]
      else []
  | .missingTaxablePersonEvidence =>
      match f.actorProfile with
      | .partnerOutsideUnincorporatedAssociation269_10 =>
          if f.activityConductedOutsideAssociationName.isNone then
            [.inputFact "f_activity_conducted_outside_association_name" []]
          else
            (if f.actsIndependently.isNone then [.inputFact "f_acts_independently" []] else []) ++
            (if f.activityKind.isNone then [.inputFact "f_activity_kind" []] else [])
      | .publicInstitutionOrIntlPublicBody =>
          if f.actingAsPublicAuthorityArt269_5.isNone then
            [.inputFact "f_acting_as_public_authority_art269_5" []]
          else if f.actingAsPublicAuthorityArt269_5 == some false then
            if f.activityKind.isNone then [.inputFact "f_activity_kind" []]
            else if f.publicBodyListedActivity.isNone then [.inputFact "f_public_body_listed_activity" []]
            else []
          else
            if f.publicAuthorityActivityExemptArt292.isNone then
              [.inputFact "f_public_authority_activity_exempt_art292" []]
            else if f.publicBodyListedActivity.isNone then
              [.inputFact "f_public_body_listed_activity" []]
            else []
      | .individualRealEstateSellerHg4 =>
          match f.individualRealEstatePattern with
          | none => [.inputFact "f_individual_real_estate_pattern" []]
          | some .purchasedForResaleHg4_5 =>
              (if f.resaleTransactionsInCalendarYear.isNone then [.inputFact "f_resale_transactions_in_calendar_year" []] else []) ++
              (if f.alreadyTaxablePerson.isNone then [.inputFact "f_already_taxable_person" []] else []) ++
              (if f.alreadyConstructingImmovableForSale.isNone then [.inputFact "f_already_constructing_immovable_for_sale" []] else [])
          | some _ => []
      | _ =>
          (if f.boundByEmploymentRelationshipArt269_4.isNone then [.inputFact "f_bound_by_employment_relationship_art269_4" []] else []) ++
          (if f.actsIndependently.isNone then [.inputFact "f_acts_independently" []] else []) ++
          (if f.activityKind.isNone then [.inputFact "f_activity_kind" []] else [])
  | .taxablePersonIndividualRealEstateContinuousHg4 =>
      if f.actorProfile == .individualRealEstateSellerHg4 &&
         f.individualRealEstatePattern == some .purchasedForResaleHg4_5 &&
         (f.resaleTransactionsInCalendarYear.getD 0 ≥ 2) &&
         f.alreadyTaxablePerson != some true &&
         f.alreadyConstructingImmovableForSale != some true then
        (if f.alreadyTaxablePerson.isNone then [.inputFact "f_already_taxable_person" []] else []) ++
        (if f.alreadyConstructingImmovableForSale.isNone then [.inputFact "f_already_constructing_immovable_for_sale" []] else [])
      else []
  | _ => []

def evalArt269TaxablePersonStatus (f : TaxablePerson269Facts) : Verdict TaxablePerson269Result :=
  if !f.operationDate.isValid then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if f.operationDate.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else
    match f.actorProfile with
    | .occasionalNewVehicleIntraEuSupplier =>
        -- Art. 269(8): exception to (1) — ANY person (even an employee) making an occasional ICS of a new means of transport is a taxable person for that supply.
        .value ⟨.taxablePersonOccasionalNewVehicleIcsArt269_8, some true, none, []⟩
    | .unincorporatedAssociationItself269_11 =>
        -- Art. 269(11): associations in participation, joint ventures, consortia, and unincorporated commercial associations do NOT form a separate taxable person.
        .value ⟨.nonTaxableUnincorporatedAssociationNotSeparateArt269_11, some false, none, []⟩
    | .partnerOutsideUnincorporatedAssociation269_10 =>
        if f.boundByEmploymentRelationshipArt269_4 == some true && f.actsIndependently == some true then
          .value ⟨.conflictingTaxablePersonFacts, none, none, []⟩
        else match f.activityConductedOutsideAssociationName with
        | none => .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩
        | some false => .value ⟨.nonTaxableUnincorporatedAssociationNotSeparateArt269_11, some false, none, []⟩
        | some true =>
            if f.boundByEmploymentRelationshipArt269_4 == some true then
              .value ⟨.nonTaxableEmployeeNotIndependentArt269_4, some false, none, []⟩
            else match f.actsIndependently, f.activityKind with
              | some false, _ | _, some .noneOrNonEconomic =>
                  .value ⟨.nonTaxableNoIndependentEconomicActivityArt269_1_2, some false, none, []⟩
              | some true, some _ =>
                  .value ⟨.taxablePersonPartnerSeparateActivityArt269_10, some true, none, []⟩
              | _, _ =>
                  .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩
    | .publicInstitutionOrIntlPublicBody =>
        if f.publicBodyListedActivity.isSome && f.publicBodyListedActivity != some .none then
          -- Art. 269(7)(a)-(l): always taxable person for the 12 listed activities.
          .value ⟨.taxablePersonPublicBodyListedActivityArt269_7, some true, none, []⟩
        else if f.actingAsPublicAuthorityArt269_5 == some true &&
                f.publicAuthorityActivityExemptArt292 == some true then
          -- Art. 269(6): taxable person for public-authority activities exempt under Art. 292.
          .value ⟨.taxablePersonPublicBodyArt292ExemptArt269_6, some true, none, []⟩
        else match f.actingAsPublicAuthorityArt269_5 with
          | none => .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩
          | some false =>
              -- Not acting as public authority: apply general Art. 269(1)-(2) economic activity test,
              -- requiring explicit confirmation of no Art. 269(7) listed activity before certifying non-taxable!
              match f.activityKind with
              | none => .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩
              | some .noneOrNonEconomic =>
                  if f.publicBodyListedActivity == some .none then
                    .value ⟨.nonTaxableNoIndependentEconomicActivityArt269_1_2, some false, none, []⟩
                  else
                    .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩
              | some _ =>
                  .value ⟨.taxablePersonGeneralArt269_1_2, some true, none, []⟩
          | some true =>
              if f.publicAuthorityActivityExemptArt292.isNone then
                .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩
              else if f.wouldCauseCompetitionDistortionArt269_5 == some true then
                .value ⟨.taxablePersonPublicBodyCompetitionDistortionArt269_5, some true, none, []⟩
              else if f.publicBodyListedActivity != some .none then
                -- Art. 269(5) excludes (7): never certify non-taxable or request distortion appraisal while (7) is omitted!
                .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩
              else match f.wouldCauseCompetitionDistortionArt269_5 with
                | some true =>
                    .value ⟨.taxablePersonPublicBodyCompetitionDistortionArt269_5, some true, none, []⟩
                | some false =>
                    .value ⟨.nonTaxablePublicAuthorityNoDistortionArt269_5, some false, none, []⟩
                | none =>
                    -- Art. 269(5) interpretation boundary: competition distortion requires factual/economic appraisal.
                    .value ⟨.needsCompetitionDistortionAppraisalArt269_5, none, none,
                      art269TaxablePersonMissingFacts f .needsCompetitionDistortionAppraisalArt269_5⟩
    | .individualRealEstateSellerHg4 =>
        match f.individualRealEstatePattern with
        | none => .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩
        | some .personalUseInheritedOrRestitutionHg4_2 =>
            .value ⟨.nonTaxableIndividualPersonalOrSingleOccasionalSaleHg4, some false, some false, []⟩
        | some .constructingForSaleHg4_4 =>
            .value ⟨.taxablePersonIndividualRealEstateContinuousHg4, some true, some false, []⟩
        | some .purchasedForResaleHg4_5 =>
            if f.resaleTransactionsInCalendarYear == some 0 then
              -- Zero resales cannot be classified under purchased-for-resale single occasional sale!
              .value ⟨.conflictingTaxablePersonFacts, none, none, []⟩
            else if f.alreadyConstructingImmovableForSale == some true || f.alreadyTaxablePerson == some true then
              -- HG pct. 4(3), (5) Example 3, (6): an individual already taxable (or constructing for sale) is taxable even on the 1st sale of the year!
              .value ⟨.taxablePersonIndividualRealEstateContinuousHg4, some true, some false, []⟩
            else match f.resaleTransactionsInCalendarYear with
              | none => .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩
              | some n =>
                  if n == 1 then
                    match f.alreadyConstructingImmovableForSale, f.alreadyTaxablePerson with
                    | some false, some false =>
                        .value ⟨.nonTaxableIndividualPersonalOrSingleOccasionalSaleHg4, some false, some false, []⟩
                    | _, _ =>
                        .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩
                  else
                    -- ≥ 2 resale transactions in the same calendar year: continuous activity;
                    -- 1st sale is untaxed (counting toward Art. 310) when not already taxable / constructing!
                    let firstUntaxed : Option Bool :=
                      if f.alreadyConstructingImmovableForSale == some false && f.alreadyTaxablePerson == some false then
                        some true
                      else none
                    .value ⟨.taxablePersonIndividualRealEstateContinuousHg4, some true, firstUntaxed,
                      art269TaxablePersonMissingFacts f .taxablePersonIndividualRealEstateContinuousHg4⟩
    | .generalPerson =>
        if f.boundByEmploymentRelationshipArt269_4 == some true && f.actsIndependently == some true then
          .value ⟨.conflictingTaxablePersonFacts, none, none, []⟩
        else if f.boundByEmploymentRelationshipArt269_4 == some true then
          .value ⟨.nonTaxableEmployeeNotIndependentArt269_4, some false, none, []⟩
        else if f.actsIndependently == some false || f.activityKind == some .noneOrNonEconomic then
          .value ⟨.nonTaxableNoIndependentEconomicActivityArt269_1_2, some false, none, []⟩
        else match f.boundByEmploymentRelationshipArt269_4, f.actsIndependently, f.activityKind with
          | some false, some true, some _ =>
              .value ⟨.taxablePersonGeneralArt269_1_2, some true, none, []⟩
          | _, _, _ =>
              .value ⟨.missingTaxablePersonEvidence, none, none, art269TaxablePersonMissingFacts f .missingTaxablePersonEvidence⟩

/-!
## 2. Single VAT Fiscal Group Eligibility, Effective Start & ANAF Notices (`Art. 269(9)` & `HG pct. 5(1)-(9)`)
-/

inductive VatGroupTaxPeriod269 where
  | monthly
  | quarterly
deriving DecidableEq, Repr

inductive VatGroupNoticeEvent269 where
  | noneFormationOnly
  | cessationOfOptionOrRepChangeOrMemberExitHg5_9acd
  | newMemberEntryHg5_9e
  | lossOfGroupConditionsHg5_9b
deriving DecidableEq, Repr

inductive VatGroupNoticeTiming269 where
  | atLeast30DaysBeforeEventHg5_9acde
  | within15DaysAfterEventHg5_9b
deriving DecidableEq, Repr

structure VatFiscalGroup269Facts where
  formationDate : Core.Date
  memberCount : Nat
  allEstablishedInRomania : Option Bool := none
  allTaxablePersons : Option Bool := none
  allLegallyIndependent : Option Bool := none
  /-- `HG pct. 5(5)`: common capital > 50% (and ≤ 100%) held directly or indirectly by the same associates/shareholders. -/
  commonCapitalOver50Pct : Option Bool := none
  /-- `Art. 269(9)` explicit close organizational, financial & economic links confirmation (never bypassed!). -/
  closeOrgFinEconLinksConfirmed : Option Bool := none
  /-- `HG pct. 5(1)(a)`: each member belongs to at most one VAT fiscal group. -/
  exclusiveSingleGroupMembership : Option Bool := none
  /-- `HG pct. 5(1)(c)`: all members apply the same VAT fiscal period. -/
  sameFiscalPeriodForAllMembers : Option Bool := none
  /-- `HG pct. 5(1)(b)`: option commitment period in years (must be ≥ 2). -/
  commitmentYears : Option Nat := none
  groupTaxPeriod : Option VatGroupTaxPeriod269 := none
  /-- `HG pct. 5(7)-(8)`: date complete application received by ANAF (60-day decision deadline). -/
  completeApplicationReceivedOn : Option Core.Date := none
  /-- `HG pct. 5(8)`: date ANAF approval decision was communicated to the group representative. -/
  anafApprovalCommunicatedOn : Option Core.Date := none
  /-- `HG pct. 5(9)`: optional post-formation notification event. -/
  noticeEvent : Option VatGroupNoticeEvent269 := none
deriving DecidableEq, Repr

inductive VatFiscalGroup269Status where
  | eligibleVatFiscalGroupArt269_9
  | ineligibleFewerThanTwoMembers
  | ineligibleConditionsNotMetArt269_9OrHg5
  | missingVatGroupEvidence
  | conflictingVatGroupFacts
deriving DecidableEq, Repr

structure VatFiscalGroup269Result where
  status : VatFiscalGroup269Status
  eligible : Option Bool
  /-- `HG pct. 5(7)`: 60-day ANAF decision communication deadline from complete application receipt. -/
  anafDecisionDeadline60Days : Option Core.Date
  /-- `HG pct. 5(8)`: effective start date (1st of next month for monthly period, 1st of next quarter for quarterly). -/
  effectiveGroupStartDate : Option Core.Date
  /-- `HG pct. 5(9)`: required notification period in days (`30` for a/c/d/e; `15` for b). -/
  noticeDeadlineDays : Option Nat
  /-- `HG pct. 5(9)`: direction and timing of the notice (`at least 30 days before` vs `within 15 days after`). -/
  noticeDeadlineTiming : Option VatGroupNoticeTiming269
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art269VatGroupMissingFacts (f : VatFiscalGroup269Facts) : List FactKey :=
  let base : List FactKey :=
    (if f.allEstablishedInRomania.isNone then [.inputFact "f_all_established_in_romania" []] else []) ++
    (if f.allTaxablePersons.isNone then [.inputFact "f_all_taxable_persons" []] else []) ++
    (if f.allLegallyIndependent.isNone then [.inputFact "f_all_legally_independent" []] else []) ++
    (if f.commonCapitalOver50Pct.isNone then [.inputFact "f_common_capital_over50_pct" []] else []) ++
    (if f.closeOrgFinEconLinksConfirmed.isNone then [.inputFact "f_close_org_fin_econ_links_confirmed" []] else []) ++
    (if f.exclusiveSingleGroupMembership.isNone then [.inputFact "f_exclusive_single_group_membership" []] else []) ++
    (if f.sameFiscalPeriodForAllMembers.isNone then [.inputFact "f_same_fiscal_period_for_all_members" []] else []) ++
    (if f.commitmentYears.isNone then [.inputFact "f_commitment_years" []] else [])
  if !base.isEmpty then base
  else if f.anafApprovalCommunicatedOn.isSome && f.groupTaxPeriod.isNone then
    [.inputFact "f_group_tax_period" []]
  else []

def evalArt269VatFiscalGroup (f : VatFiscalGroup269Facts) : Verdict VatFiscalGroup269Result :=
  if !f.formationDate.isValid then .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if f.formationDate.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else if !optDateValid269 f.completeApplicationReceivedOn || !optDateValid269 f.anafApprovalCommunicatedOn then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else
    let dateConflict : Bool :=
      match f.completeApplicationReceivedOn, f.anafApprovalCommunicatedOn with
      | some appD, some commD => decide (commD.serial < appD.serial)
      | _, _ => false
    if dateConflict then
      .value ⟨.conflictingVatGroupFacts, none, none, none, none, none, []⟩
    else if f.memberCount < 2 then
      let noticeDays : Option Nat :=
        match f.noticeEvent with
        | some .lossOfGroupConditionsHg5_9b => some 15
        | some .cessationOfOptionOrRepChangeOrMemberExitHg5_9acd
        | some .newMemberEntryHg5_9e => some 30
        | _ => none
      let noticeTiming : Option VatGroupNoticeTiming269 :=
        match f.noticeEvent with
        | some .lossOfGroupConditionsHg5_9b => some .within15DaysAfterEventHg5_9b
        | some .cessationOfOptionOrRepChangeOrMemberExitHg5_9acd
        | some .newMemberEntryHg5_9e => some .atLeast30DaysBeforeEventHg5_9acde
        | _ => none
      .value ⟨.ineligibleFewerThanTwoMembers, some false, none, none, noticeDays, noticeTiming, []⟩
    else
      let decDl := f.completeApplicationReceivedOn.map (fun d => addDaysCivil d 60)
      let effStart :=
        match f.anafApprovalCommunicatedOn, f.groupTaxPeriod with
        | some d, some .monthly => some (firstDayNextMonth d)
        | some d, some .quarterly => some (firstDayNextQuarter d)
        | _, _ => none
      let noticeDays : Option Nat :=
        match f.noticeEvent with
        | none | some .noneFormationOnly => none
        | some .cessationOfOptionOrRepChangeOrMemberExitHg5_9acd
        | some .newMemberEntryHg5_9e => some 30
        | some .lossOfGroupConditionsHg5_9b => some 15
      let noticeTiming : Option VatGroupNoticeTiming269 :=
        match f.noticeEvent with
        | none | some .noneFormationOnly => none
        | some .cessationOfOptionOrRepChangeOrMemberExitHg5_9acd
        | some .newMemberEntryHg5_9e => some .atLeast30DaysBeforeEventHg5_9acde
        | some .lossOfGroupConditionsHg5_9b => some .within15DaysAfterEventHg5_9b
      let commitFail : Bool :=
        match f.commitmentYears with
        | some yrs => decide (yrs < 2)
        | none => false
      let anyFalse : Bool :=
        f.allEstablishedInRomania == some false ||
        f.allTaxablePersons == some false ||
        f.allLegallyIndependent == some false ||
        f.commonCapitalOver50Pct == some false ||
        f.closeOrgFinEconLinksConfirmed == some false ||
        f.exclusiveSingleGroupMembership == some false ||
        f.sameFiscalPeriodForAllMembers == some false ||
        commitFail
      if anyFalse then
        .value ⟨.ineligibleConditionsNotMetArt269_9OrHg5, some false, decDl, none, noticeDays, noticeTiming, []⟩
      else if f.allEstablishedInRomania.isNone || f.allTaxablePersons.isNone ||
              f.allLegallyIndependent.isNone || f.commonCapitalOver50Pct.isNone ||
              f.closeOrgFinEconLinksConfirmed.isNone || f.exclusiveSingleGroupMembership.isNone ||
              f.sameFiscalPeriodForAllMembers.isNone || f.commitmentYears.isNone then
        .value ⟨.missingVatGroupEvidence, none, decDl, effStart, noticeDays, noticeTiming, art269VatGroupMissingFacts f⟩
      else if f.noticeEvent == some .lossOfGroupConditionsHg5_9b then
        -- Contradiction: cannot report loss of mandatory group conditions while every eligibility condition holds!
        .value ⟨.conflictingVatGroupFacts, none, decDl, none, none, none, []⟩
      else if f.anafApprovalCommunicatedOn.isSome && f.groupTaxPeriod.isNone then
        -- ANAF approval date supplied without groupTaxPeriod: ask for tax period to compute effective start date!
        .value ⟨.missingVatGroupEvidence, some true, decDl, none, noticeDays, noticeTiming, art269VatGroupMissingFacts f⟩
      else
        .value ⟨.eligibleVatFiscalGroupArt269_9, some true, decDl, effStart, noticeDays, noticeTiming, []⟩

/-!
## 3. Supply of Goods, Deemed Supplies, Commissionaire, Forced Execution & Transfer of Assets (TOGC)
(`Art. 270(1),(1^1),(2),(3)-(7)` & `HG 1/2016 Titlul VII pct. 7(1)-(9)`)
-/

inductive GoodsOperationKind270 where
  /-- `Art. 270(1)`: transfer of right to dispose of goods as owner (incl. `HG pct. 7(1)` own business use & `(5)` missing inventory checks). -/
  | transferOfDisposalRightArt270_1
  /-- `Art. 270(1^1)`: transfer of immovable property by a taxable person to a public institution to extinguish tax arrears. -/
  | immovableTransferToPublicBodyForTaxArrearsArt270_1_1
  /-- `Art. 270(2)` & `HG pct. 7(3)`: intermediary/commissionaire acting in own name for another person (invoices in own name). -/
  | commissionaireOwnNameIntermediaryArt270_2
  /-- `Art. 270(3)(a)`: instalment/retention-of-title delivery (excluding leasing contracts). -/
  | instalmentOrRetentionOfTitleArt270_3a
  /-- `Art. 270(3)(b)` & `HG pct. 7(6)`: forced execution transfer (subject to `(1^1)` exclusion and debtor taxable status). -/
  | forcedExecutionTransferArt270_3b
  /-- `Art. 270(3)(c)`: transfer into public ownership in exchange for compensation. -/
  | transferIntoPublicOwnershipArt270_3c
  /-- `Art. 270(4)(a)`: appropriation of movable goods for non-business purposes. -/
  | nonBusinessAppropriationMovableArt270_4a
  /-- `Art. 270(4)(b)`: appropriation of movable goods for free disposal (outside `(8)` exclusions). -/
  | freeDisposalMovableArt270_4b
  /-- `Art. 270(5)` & `HG pct. 7(7)`: distribution of assets to associates/shareholders (incl. liquidation/dissolution, except `(7)` TOGC). -/
  | distributionToAssociatesArt270_5
  /-- `Art. 270(6)`: successive transfers of ownership of the same good. -/
  | successiveTransfersOfSameGoodArt270_6
  /-- `Art. 270(7)` & `HG pct. 7(8)-(9)`: transfer of assets / going concern (merger, demerger, sale or contribution in kind). -/
  | transferOfAssetsGoingConcernArt270_7
deriving DecidableEq, Repr

structure GoodsSupply270Facts where
  operationDate : Core.Date
  operationKind : GoodsOperationKind270
  /-- For `(1)`: transfers right to dispose as owner; `false` covers `HG pct. 7(1)` internal business production use / `(5)` missing inventory. -/
  transfersDisposalRightAsOwner : Option Bool := none
  /-- For `(1)` / `HG pct. 7(5)`: goods missing from inventory (not a supply -> `Arts. 304-306` deduction adjustment). -/
  isMissingInventoryHg7_5 : Option Bool := none
  /-- For `(1^1)` / `(3)(b)`: immovable property transferred to a public institution to extinguish outstanding tax obligations. -/
  isImmovableToPublicBodyExtinguishingTaxDebt : Option Bool := none
  /-- For `(2)` / `HG pct. 7(3)`: intermediary acts in own name / receives or issues invoices in own name. -/
  actsOrInvoicesInOwnNameArt270_2 : Option Bool := none
  /-- For `(3)(a)`: contract is a leasing contract (excluded from `(3)(a)`, treated as service under `Art. 271`). -/
  isLeasingContract : Option Bool := none
  /-- For `(3)(b)` / `HG pct. 7(6)`: enforced debtor is a taxable person. -/
  enforcedDebtorIsTaxablePerson : Option Bool := none
  /-- For `(3)(c)`: transfer into public ownership is made in exchange for compensation. -/
  publicOwnershipTransferCompensated : Option Bool := none
  /-- For `(4)(a)-(b)` & `(5)`: input VAT on the goods or their component parts was deducted wholly or partially. -/
  inputVatDeductedWhollyOrPartially : Option Bool := none
  /-- For `(4)(a)-(b)`: goods are movable goods (`Art. 270(4)` applies to `bunuri mobile`). -/
  isMovableGood : Option Bool := none
  /-- For `(4)(b)`: free disposal falls under an `Art. 270(8)(a)-(d)` exclusion (e.g. humanitarian aid, samples/promotion, protocol gift `≤ 100 lei`, sponsorship `≤ 3‰`, near-expiry food waste). -/
  excludedUnderArt270_8 : Option Bool := none
  /-- For `(5)`: distribution qualifies as an `Art. 270(7)` transfer of assets (carved out by `(5)`). -/
  qualifiesAsArt270_7AssetTransfer : Option Bool := none
  /-- For `(6)`: number of successive ownership transfers of the same good. -/
  successiveTransferCount : Option Nat := none
  -- For (7) Transfer of assets / going concern (TOGC):
  /-- `Art. 270(7)`: transfer occurs via merger (`fuziune`) or demerger (`divizare`). -/
  isMergerOrDemerger : Option Bool := none
  /-- `Art. 270(7)`: recipient is a taxable person established in Romania under `Art. 266(2)`. -/
  recipientTaxableEstablishedInRoArt266_2 : Option Bool := none
  /-- `HG pct. 7(8)` (non-merger/demerger): transferred assets form a technically independent economic structure. -/
  formsIndependentEconomicUnitHg7_8 : Option Bool := none
  /-- `HG pct. 7(8)` (non-merger/demerger): recipient intends to continue the economic activity (not immediate liquidation) and gives self-declaration. -/
  recipientContinuationIntentAndDeclarationHg7_8 : Option Bool := none
  /-- `HG pct. 7(9)`: whether the recipient is currently registered under `Art. 316`. -/
  recipientRegisteredArt316 : Option Bool := none
  /-- `HG pct. 7(9)`: whether an unregistered recipient will register under `Art. 316` as a result of the transfer (`Art. 324(8)` applies only when both this and `recipientRegisteredArt316` are `false`). -/
  recipientWillRegisterArt316FromTransfer : Option Bool := none
deriving DecidableEq, Repr

inductive GoodsSupply270Status where
  | supplyOfGoodsArt270_1
  | supplyOfGoodsInstalmentArt270_3a
  | supplyOfGoodsForcedExecutionArt270_3b
  | supplyOfGoodsPublicOwnershipCompensatedArt270_3c
  | deemedAcquiredAndSuppliedCommissionaireArt270_2
  | deemedSupplyForConsiderationArt270_4
  | deemedSupplyDistributionArt270_5
  | separateSuppliesPerTransferArt270_6
  | nonSupplyImmovableTaxExtinguishmentArt270_1_1
  | nonSupplyTransferOfAssetsGoingConcernArt270_7
  | nonSupplyMissingInventoryAdjustArt304To306Hg7_5
  | nonSupplyLeasingGovernedByArt271Services
  | nonSupplyNoInputVatDeductedOrExcluded
  | taxableSupplyFailedTogcConditions
  | missingSupplyClassificationEvidence
  | conflictingSupplyFacts
deriving DecidableEq, Repr

structure GoodsSupply270Result where
  status : GoodsSupply270Status
  constitutesSupplyOfGoods : Option Bool
  /-- `Art. 270(2)`: commissionaire deemed to have both acquired and supplied the goods itself. -/
  deemedBuyerAndResellerArt270_2 : Option Bool
  /-- `Art. 270(6)`: number of separate supplies created by successive ownership transfers. -/
  separateSuppliesCountArt270_6 : Option Nat
  /-- `Art. 270(7)` & `HG pct. 7(9)`: recipient succeeds to transferor's deduction adjustment rights/obligations (`Arts. 304-305`). -/
  recipientSucceedsToAdjustmentsArt270_7 : Option Bool
  /-- `HG pct. 7(9)`: unregistered recipient must pay/declare adjustments via `Art. 324(8)` return. -/
  recipientRequiresArt324_8AdjustmentReturn : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def togcArt324_8Required (reg316 willReg316 : Option Bool) : Option Bool :=
  if reg316 == some true || willReg316 == some true then some false
  else if reg316 == some false && willReg316 == some false then some true
  else none

private def art270TogcRegMissingFacts (f : GoodsSupply270Facts) : List FactKey :=
  if f.recipientRegisteredArt316 == some true || f.recipientWillRegisterArt316FromTransfer == some true then []
  else
    (if f.recipientRegisteredArt316.isNone then [.inputFact "f_recipient_registered_art316" []] else []) ++
    (if f.recipientWillRegisterArt316FromTransfer.isNone then [.inputFact "f_recipient_will_register_art316_from_transfer" []] else [])

private def art270SupplyMissingFacts (f : GoodsSupply270Facts) : List FactKey :=
  match f.operationKind with
  | .transferOfDisposalRightArt270_1 =>
      if f.transfersDisposalRightAsOwner.isNone then [.inputFact "f_transfers_disposal_right_as_owner" []] else []
  | .immovableTransferToPublicBodyForTaxArrearsArt270_1_1 =>
      if f.isImmovableToPublicBodyExtinguishingTaxDebt.isNone then
        [.inputFact "f_is_immovable_to_public_body_extinguishing_tax_debt" []]
      else if f.transfersDisposalRightAsOwner.isNone then
        [.inputFact "f_transfers_disposal_right_as_owner" []]
      else []
  | .commissionaireOwnNameIntermediaryArt270_2 =>
      if f.actsOrInvoicesInOwnNameArt270_2.isNone then [.inputFact "f_acts_or_invoices_in_own_name_art270_2" []] else []
  | .instalmentOrRetentionOfTitleArt270_3a =>
      if f.isLeasingContract.isNone then [.inputFact "f_is_leasing_contract" []] else []
  | .forcedExecutionTransferArt270_3b =>
      (if f.enforcedDebtorIsTaxablePerson.isNone then [.inputFact "f_enforced_debtor_is_taxable_person" []] else []) ++
      (if f.isImmovableToPublicBodyExtinguishingTaxDebt.isNone then [.inputFact "f_is_immovable_to_public_body_extinguishing_tax_debt" []] else [])
  | .transferIntoPublicOwnershipArt270_3c =>
      if f.publicOwnershipTransferCompensated.isNone then [.inputFact "f_public_ownership_transfer_compensated" []] else []
  | .nonBusinessAppropriationMovableArt270_4a =>
      (if f.isMovableGood.isNone then [.inputFact "f_is_movable_good" []] else []) ++
      (if f.inputVatDeductedWhollyOrPartially.isNone then [.inputFact "f_input_vat_deducted_wholly_or_partially" []] else [])
  | .freeDisposalMovableArt270_4b =>
      (if f.isMovableGood.isNone then [.inputFact "f_is_movable_good" []] else []) ++
      (if f.inputVatDeductedWhollyOrPartially.isNone then [.inputFact "f_input_vat_deducted_wholly_or_partially" []] else []) ++
      (if f.excludedUnderArt270_8.isNone then [.inputFact "f_excluded_under_art270_8" []] else [])
  | .distributionToAssociatesArt270_5 =>
      (if f.qualifiesAsArt270_7AssetTransfer.isNone then [.inputFact "f_qualifies_as_art270_7_asset_transfer" []] else []) ++
      (if f.inputVatDeductedWhollyOrPartially.isNone then [.inputFact "f_input_vat_deducted_wholly_or_partially" []] else [])
  | .successiveTransfersOfSameGoodArt270_6 =>
      if f.successiveTransferCount.isNone then [.inputFact "f_successive_transfer_count" []] else []
  | .transferOfAssetsGoingConcernArt270_7 =>
      if f.recipientTaxableEstablishedInRoArt266_2.isNone || f.isMergerOrDemerger.isNone then
        (if f.recipientTaxableEstablishedInRoArt266_2.isNone then [.inputFact "f_recipient_taxable_established_in_ro_art266_2" []] else []) ++
        (if f.isMergerOrDemerger.isNone then [.inputFact "f_is_merger_or_demerger" []] else [])
      else
        (if f.formsIndependentEconomicUnitHg7_8.isNone then [.inputFact "f_forms_independent_economic_unit_hg7_8" []] else []) ++
        (if f.recipientContinuationIntentAndDeclarationHg7_8.isNone then [.inputFact "f_recipient_continuation_intent_and_declaration_hg7_8" []] else [])

private def emptySupply270 (st : GoodsSupply270Status) (missing : List FactKey := []) : GoodsSupply270Result :=
  ⟨st, none, none, none, none, none, missing⟩

def evalArt270SupplyAndDeemedOperations (f : GoodsSupply270Facts) : Verdict GoodsSupply270Result :=
  if !f.operationDate.isValid then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if f.operationDate.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else
    match f.operationKind with
    | .transferOfDisposalRightArt270_1 =>
        if f.isMissingInventoryHg7_5 == some true && f.transfersDisposalRightAsOwner == some true then
          .value (emptySupply270 .conflictingSupplyFacts)
        else if f.isMissingInventoryHg7_5 == some true then
          .value ⟨.nonSupplyMissingInventoryAdjustArt304To306Hg7_5, some false, none, none, none, none, []⟩
        else if f.isImmovableToPublicBodyExtinguishingTaxDebt == some true then
          .value ⟨.nonSupplyImmovableTaxExtinguishmentArt270_1_1, some false, none, none, none, none, []⟩
        else match f.transfersDisposalRightAsOwner with
          | some true => .value ⟨.supplyOfGoodsArt270_1, some true, none, none, none, none, []⟩
          | some false => .value ⟨.nonSupplyNoInputVatDeductedOrExcluded, some false, none, none, none, none, []⟩
          | none => .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
    | .immovableTransferToPublicBodyForTaxArrearsArt270_1_1 =>
        match f.isImmovableToPublicBodyExtinguishingTaxDebt with
        | some true => .value ⟨.nonSupplyImmovableTaxExtinguishmentArt270_1_1, some false, none, none, none, none, []⟩
        | some false =>
            match f.transfersDisposalRightAsOwner with
            | some true => .value ⟨.supplyOfGoodsArt270_1, some true, none, none, none, none, []⟩
            | some false => .value ⟨.nonSupplyNoInputVatDeductedOrExcluded, some false, none, none, none, none, []⟩
            | none => .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
        | none => .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
    | .commissionaireOwnNameIntermediaryArt270_2 =>
        match f.actsOrInvoicesInOwnNameArt270_2 with
        | some true =>
            .value ⟨.deemedAcquiredAndSuppliedCommissionaireArt270_2, some true, some true, none, none, none, []⟩
        | some false =>
            .value ⟨.nonSupplyNoInputVatDeductedOrExcluded, some false, some false, none, none, none, []⟩
        | none => .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
    | .instalmentOrRetentionOfTitleArt270_3a =>
        match f.isLeasingContract with
        | some true => .value ⟨.nonSupplyLeasingGovernedByArt271Services, some false, none, none, none, none, []⟩
        | some false => .value ⟨.supplyOfGoodsInstalmentArt270_3a, some true, none, none, none, none, []⟩
        | none => .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
    | .forcedExecutionTransferArt270_3b =>
        match f.enforcedDebtorIsTaxablePerson, f.isImmovableToPublicBodyExtinguishingTaxDebt with
        | some false, _ =>
            .value ⟨.nonSupplyNoInputVatDeductedOrExcluded, some false, none, none, none, none, []⟩
        | some true, some true =>
            .value ⟨.nonSupplyImmovableTaxExtinguishmentArt270_1_1, some false, none, none, none, none, []⟩
        | some true, some false =>
            .value ⟨.supplyOfGoodsForcedExecutionArt270_3b, some true, none, none, none, none, []⟩
        | _, _ =>
            .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
    | .transferIntoPublicOwnershipArt270_3c =>
        match f.publicOwnershipTransferCompensated with
        | some true => .value ⟨.supplyOfGoodsPublicOwnershipCompensatedArt270_3c, some true, none, none, none, none, []⟩
        | some false => .value ⟨.nonSupplyNoInputVatDeductedOrExcluded, some false, none, none, none, none, []⟩
        | none => .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
    | .nonBusinessAppropriationMovableArt270_4a =>
        if f.isMovableGood == some false || f.inputVatDeductedWhollyOrPartially == some false then
          .value ⟨.nonSupplyNoInputVatDeductedOrExcluded, some false, none, none, none, none, []⟩
        else match f.isMovableGood, f.inputVatDeductedWhollyOrPartially with
          | some true, some true =>
              .value ⟨.deemedSupplyForConsiderationArt270_4, some true, none, none, none, none, []⟩
          | _, _ =>
              .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
    | .freeDisposalMovableArt270_4b =>
        if f.isMovableGood == some false || f.inputVatDeductedWhollyOrPartially == some false ||
           f.excludedUnderArt270_8 == some true then
          .value ⟨.nonSupplyNoInputVatDeductedOrExcluded, some false, none, none, none, none, []⟩
        else match f.isMovableGood, f.inputVatDeductedWhollyOrPartially, f.excludedUnderArt270_8 with
          | some true, some true, some false =>
              .value ⟨.deemedSupplyForConsiderationArt270_4, some true, none, none, none, none, []⟩
          | _, _, _ =>
              .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
    | .distributionToAssociatesArt270_5 =>
        if f.qualifiesAsArt270_7AssetTransfer == some true then
          .value ⟨.nonSupplyTransferOfAssetsGoingConcernArt270_7, some false, none, none, some true,
                  togcArt324_8Required f.recipientRegisteredArt316 f.recipientWillRegisterArt316FromTransfer,
                  art270TogcRegMissingFacts f⟩
        else if f.inputVatDeductedWhollyOrPartially == some false then
          .value ⟨.nonSupplyNoInputVatDeductedOrExcluded, some false, none, none, some false, some false, []⟩
        else match f.qualifiesAsArt270_7AssetTransfer, f.inputVatDeductedWhollyOrPartially with
          | some false, some true =>
              .value ⟨.deemedSupplyDistributionArt270_5, some true, none, none, some false, some false, []⟩
          | _, _ =>
              .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
    | .successiveTransfersOfSameGoodArt270_6 =>
        match f.successiveTransferCount with
        | none => .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
        | some n =>
            if n < 2 then
              .value (emptySupply270 .conflictingSupplyFacts)
            else
              .value ⟨.separateSuppliesPerTransferArt270_6, some true, none, some n, none, none, []⟩
    | .transferOfAssetsGoingConcernArt270_7 =>
        if f.recipientTaxableEstablishedInRoArt266_2 == some false then
          .value ⟨.taxableSupplyFailedTogcConditions, some true, none, none, some false, some false, []⟩
        else match f.recipientTaxableEstablishedInRoArt266_2, f.isMergerOrDemerger with
          | some true, some true =>
              -- Merger/demerger to a RO-established taxable person: always TOGC non-supply (HG pct. 7(8) declaration not required).
              .value ⟨.nonSupplyTransferOfAssetsGoingConcernArt270_7, some false, none, none, some true,
                      togcArt324_8Required f.recipientRegisteredArt316 f.recipientWillRegisterArt316FromTransfer,
                      art270TogcRegMissingFacts f⟩
          | some true, some false =>
              if f.formsIndependentEconomicUnitHg7_8 == some false ||
                 f.recipientContinuationIntentAndDeclarationHg7_8 == some false then
                .value ⟨.taxableSupplyFailedTogcConditions, some true, none, none, some false, some false, []⟩
              else match f.formsIndependentEconomicUnitHg7_8, f.recipientContinuationIntentAndDeclarationHg7_8 with
                | some true, some true =>
                    .value ⟨.nonSupplyTransferOfAssetsGoingConcernArt270_7, some false, none, none, some true,
                            togcArt324_8Required f.recipientRegisteredArt316 f.recipientWillRegisterArt316FromTransfer,
                            art270TogcRegMissingFacts f⟩
                | _, _ =>
                    .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))
          | _, _ =>
              .value (emptySupply270 .missingSupplyClassificationEvidence (art270SupplyMissingFacts f))

/-!
## 4. Free Goods Exclusions, Protocol `100 lei` Cap, Sponsorship `3‰` Cap & Food-Waste Transfer
(`Art. 270(8)(a)-(d)` & `HG 1/2016 Titlul VII pct. 7(10)-(12^1)`)
-/

inductive FreeGoodsCategory270_8 where
  | stateReserveHumanitarianAid270_8a
  | advertisingSamplesOrSalesPromotion270_8b
  | protocolGifts270_8c
  | sponsorshipOrPatronage270_8c
  | foodWasteNearExpiry270_8d
deriving DecidableEq, Repr

structure ProtocolGiftLine270 where
  netValueExclVatBani : Nat
  inputVatDeductedWhollyOrPartially : Bool
deriving DecidableEq, Repr

structure SponsorshipLine270 where
  netValueExclVatBani : Nat
  isCashSponsorship : Bool := false
  inputVatDeductedWhollyOrPartially : Bool
deriving DecidableEq, Repr

structure FreeGoods270_8Facts where
  category : FreeGoodsCategory270_8
  -- For (8)(b) & HG pct. 7(10)-(11):
  /-- `HG pct. 7(10)`: goods are samples/advertising, same kind as supplied goods, objectively linked, or lower value to final consumer. -/
  meetsHg7_10To11PromotionOrBusinessRule : Option Bool := none
  -- For (8)(c) protocol gifts (HG pct. 7(12)(a)):
  protocolGifts : Option (List ProtocolGiftLine270) := none
  -- For (8)(c) sponsorship/patronage (HG pct. 7(12)(b)):
  annualTurnoverBani : Option Nat := none
  sponsorshipLines : Option (List SponsorshipLine270) := none
  -- For (8)(d) food waste (Law 217/2016 & HG 51/2019, HG pct. 7(12^1)):
  foodIntendedForHumanConsumption : Option Bool := none
  transferredPerLaw217_2016 : Option Bool := none
  /-- Days remaining until minimum durability date (must be `≤ 10` and not expired). -/
  daysRemainingToMinDurabilityDate : Option Nat := none
  alreadyPastMinDurabilityDate : Option Bool := none
deriving DecidableEq, Repr

inductive FreeGoods270_8Status where
  | excludedNonSupplyArt270_8
  | taxableExcessOverProtocolOrSponsorshipCap
  | notExcludedCheckArt270_4bDeemedSupply
  | missingFreeGoodsEvidence
  | conflictingFreeGoodsFacts
deriving DecidableEq, Repr

structure FreeGoods270_8Result where
  status : FreeGoods270_8Status
  fullyExcludedFromSupply : Option Bool
  /-- `HG pct. 7(12)(a)`: summed excess above `100 lei` (`10,000 bani`) per deducted protocol gift (`Art. 319(8)` self-invoice). -/
  protocolExcessTaxableBaseBani : Option Nat
  /-- `HG pct. 7(12)(b)`: annual non-cash deducted sponsorship excess above `3‰` of annual turnover. -/
  sponsorshipExcessTaxableBaseBani : Option Rat
  /-- `HG pct. 7(12)(a)`: `Art. 319(8)` self-invoice required for protocol excess in the same fiscal period. -/
  requiresArt319_8SelfInvoice : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art270FreeGoodsMissingFacts (f : FreeGoods270_8Facts) : List FactKey :=
  match f.category with
  | .stateReserveHumanitarianAid270_8a => []
  | .advertisingSamplesOrSalesPromotion270_8b =>
      if f.meetsHg7_10To11PromotionOrBusinessRule.isNone then
        [.inputFact "f_meets_hg7_10_to11_promotion_or_business_rule" []]
      else []
  | .protocolGifts270_8c =>
      if (f.protocolGifts.getD []).isEmpty then [.inputFact "f_protocol_gifts" []] else []
  | .sponsorshipOrPatronage270_8c =>
      (if f.annualTurnoverBani.isNone then [.inputFact "f_annual_turnover_lei" []] else []) ++
      (if (f.sponsorshipLines.getD []).isEmpty then [.inputFact "f_sponsorship_lines" []] else [])
  | .foodWasteNearExpiry270_8d =>
      (if f.foodIntendedForHumanConsumption.isNone then [.inputFact "f_food_intended_for_human_consumption" []] else []) ++
      (if f.transferredPerLaw217_2016.isNone then [.inputFact "f_transferred_per_law217_2016" []] else []) ++
      (if f.alreadyPastMinDurabilityDate.isNone then [.inputFact "f_already_past_min_durability_date" []] else []) ++
      (if f.daysRemainingToMinDurabilityDate.isNone then [.inputFact "f_days_remaining_to_min_durability_date" []] else [])

/-- Protocol gift non-supply cap per gift (`Art. 270(8)(c)` + `HG 1/2016 pct. 7(12)(a)`): `100 lei = 10,000 bani` excl. VAT. -/
def protocolGiftCapBani : Nat := 10000

/-- Excess taxable base for protocol gifts above `capBani` (`Art. 270(8)(c)` + `HG 1/2016 pct. 7(12)(a)`):
    each entry is `(giftNetBani, inputVatDeducted)`. Only gifts with deductible input VAT
    trigger a deemed supply on the excess above the cap. -/
def protocolExcessBase270WithCap (capBani : Nat) (gifts : List (Nat × Bool)) : Nat :=
  gifts.foldl (fun base (net, deducted) => if deducted then base + (net - capBani) else base) 0

/-- `Art. 270(8)(c)` + `HG 1/2016 pct. 7(12)(a)` protocol gift excess base above `100 lei` (`10,000 bani`). -/
def protocolExcessBase270 (gifts : List (Nat × Bool)) : Nat :=
  protocolExcessBase270WithCap protocolGiftCapBani gifts

/-- `HG 1/2016 pct. 7(12)(b)`: annual sponsorship/patronage goods base exceeding `3‰`
    of annual turnover (cash sponsorships and non-deducted goods are excluded). -/
def sponsorshipExcessBase270 (turnoverBani : Nat) (gifts : List (Nat × Bool × Bool)) : Rat :=
  let goods := gifts.foldl (fun sum (net, isCash, deducted) =>
    if !isCash && deducted then sum + net else sum) 0
  RatUtil.clampNonneg ((goods : Rat) - (turnoverBani : Rat) * 3 / 1000)

def evalArt270FreeGoodsProtocolAndSponsorship (f : FreeGoods270_8Facts) : FreeGoods270_8Result :=
  match f.category with
  | .stateReserveHumanitarianAid270_8a =>
      ⟨.excludedNonSupplyArt270_8, some true, none, none, some false, []⟩
  | .advertisingSamplesOrSalesPromotion270_8b =>
      match f.meetsHg7_10To11PromotionOrBusinessRule with
      | some true => ⟨.excludedNonSupplyArt270_8, some true, none, none, some false, []⟩
      | some false => ⟨.notExcludedCheckArt270_4bDeemedSupply, some false, none, none, none, []⟩
      | none => ⟨.missingFreeGoodsEvidence, none, none, none, none, art270FreeGoodsMissingFacts f⟩
  | .protocolGifts270_8c =>
      let gifts := f.protocolGifts.getD []
      if gifts.isEmpty then
        ⟨.missingFreeGoodsEvidence, none, none, none, none, art270FreeGoodsMissingFacts f⟩
      else
        let pairs : List (Nat × Bool) :=
          gifts.map (fun g => (g.netValueExclVatBani, g.inputVatDeductedWhollyOrPartially))
        let excess := protocolExcessBase270 pairs
        if excess == 0 then
          ⟨.excludedNonSupplyArt270_8, some true, some 0, none, some false, []⟩
        else
          ⟨.taxableExcessOverProtocolOrSponsorshipCap, some false, some excess, none, some true, []⟩
  | .sponsorshipOrPatronage270_8c =>
      match f.annualTurnoverBani with
      | none => ⟨.missingFreeGoodsEvidence, none, none, none, none, art270FreeGoodsMissingFacts f⟩
      | some turnBani =>
          let lines := f.sponsorshipLines.getD []
          if lines.isEmpty then
            ⟨.missingFreeGoodsEvidence, none, none, none, none, art270FreeGoodsMissingFacts f⟩
          else
            let triples : List (Nat × Bool × Bool) :=
              lines.map (fun s =>
                (s.netValueExclVatBani, s.isCashSponsorship, s.inputVatDeductedWhollyOrPartially))
            let excess := sponsorshipExcessBase270 turnBani triples
            if excess == 0 then
              ⟨.excludedNonSupplyArt270_8, some true, none, some 0, some false, []⟩
            else
              ⟨.taxableExcessOverProtocolOrSponsorshipCap, some false, none, some excess, some true, []⟩
  | .foodWasteNearExpiry270_8d =>
      if f.alreadyPastMinDurabilityDate == some true &&
         (match f.daysRemainingToMinDurabilityDate with | some d => decide (0 < d) | none => false) then
        ⟨.conflictingFreeGoodsFacts, none, none, none, none, []⟩
      else if f.foodIntendedForHumanConsumption == some false ||
              f.transferredPerLaw217_2016 == some false ||
              f.alreadyPastMinDurabilityDate == some true ||
              (match f.daysRemainingToMinDurabilityDate with | some d => decide (10 < d) | none => false) then
        ⟨.notExcludedCheckArt270_4bDeemedSupply, some false, none, none, none, []⟩
      else match f.foodIntendedForHumanConsumption, f.transferredPerLaw217_2016,
                 f.alreadyPastMinDurabilityDate, f.daysRemainingToMinDurabilityDate with
        | some true, some true, some false, some _ =>
            ⟨.excludedNonSupplyArt270_8, some true, none, none, some false, []⟩
        | _, _, _, _ =>
            ⟨.missingFreeGoodsEvidence, none, none, none, none, art270FreeGoodsMissingFacts f⟩

/-!
## 5. General Intra-EU Supply, Own-Goods Transfer & Non-Transfers (`Art. 270(9)-(13)` & `HG pct. 7(13)-(14)`)
-/

inductive CrossBorderMovementMode270 where
  /-- `Art. 270(9)`: actual intra-Community supply of goods (`Art. 270(1)` supply + cross-border EU transport). -/
  | actualIntraEuSupplyArt270_9
  /-- `Art. 270(10)-(11)`: movement of own business tangible movable goods from Romania to another EU MS. -/
  | ownBusinessGoodsMovementArt270_10To13
deriving DecidableEq, Repr

inductive NonTransferGround270_12 where
  | noneOwnStockOrIncorporation
  | intraEuDistanceSaleArt275_2_270_12a
  | installedOrAssembledArt275_1b_270_12b
  | onboardShipAircraftTrainArt275_1d_270_12c
  | exemptSupplyExportOrDiplomaticArt294_270_12d
  | networkGasElectricityHeatCoolingArt275_1ef_270_12e
  | valuationOrWorkReturnedToRoSender270_12f
  | temporaryUseForServicesByRoTaxablePerson270_12g
  | temporaryUseMax24MonthsFullCustomsRelief270_12h
deriving DecidableEq, Repr

structure IntraEuMovement270Facts where
  departureDate : Core.Date
  mode : CrossBorderMovementMode270
  /-- Origin and destination are two DIFFERENT EU Member States (for `(10)-(13)`, origin is Romania). -/
  originAndDestinationDifferentEuMs : Option Bool := none
  /-- Transport/dispatch arranged by supplier, buyer, or third party on their behalf. -/
  transportedByQualifyingParty : Option Bool := none
  -- For (9):
  constitutesArt270_1Supply : Option Bool := none
  -- For (10)-(13):
  isTangibleMovableBusinessAssetFromRo : Option Bool := none
  nonTransferGround : Option NonTransferGround270_12 := none
  /-- For `(12)(f)`: goods are re-dispatched back to the Romanian sender after valuation/work. -/
  returnedToRoSenderAfterProcessing270_12f : Option Bool := none
  /-- For `(12)(g)`: sender is a taxable person established in Romania using goods temporarily for destination services. -/
  senderEstablishedInRoForTempServices270_12g : Option Bool := none
  /-- For `(12)(h)`: initially planned duration of temporary use in months (`> 24` from the start means ordinary transfer at departure). -/
  plannedTemporaryUseMonths270_12h : Option Nat := none
  /-- For `(12)(h)`: actual duration of temporary use in months (must be `≤ 24` to remain a non-transfer). -/
  temporaryUseMonths270_12h : Option Nat := none
  /-- For `(12)(h)`: same import from a third country would qualify for full customs relief temporary admission. -/
  qualifiesForFullCustomsReliefTempAdmission270_12h : Option Bool := none
  /-- `Art. 270(13)`: if a `(12)` non-transfer condition later ceased to be met, the exact cessation date. -/
  nonTransferConditionCeasedOn : Option Core.Date := none
deriving DecidableEq, Repr

inductive IntraEuMovement270Status where
  | intraCommunitySupplyArt270_9
  | notIntraCommunitySupply
  | deemedIntraEuTransferAtDepartureArt270_10_11
  | nonTransferArt270_12
  | deemedTransferOnConditionCessationArt270_13
  | missingMovementEvidence
  | conflictingMovementFacts
deriving DecidableEq, Repr

structure IntraEuMovement270Result where
  status : IntraEuMovement270Status
  treatedAsIntraEuSupplyOrTransfer : Option Bool
  effectiveTransferDate : Option Core.Date
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art270MovementMissingFacts (f : IntraEuMovement270Facts) : List FactKey :=
  match f.mode with
  | .actualIntraEuSupplyArt270_9 =>
      (if f.originAndDestinationDifferentEuMs.isNone then [.inputFact "f_origin_and_destination_different_eu_ms" []] else []) ++
      (if f.transportedByQualifyingParty.isNone then [.inputFact "f_transported_by_qualifying_party" []] else []) ++
      (if f.constitutesArt270_1Supply.isNone then [.inputFact "f_constitutes_art270_1_supply" []] else [])
  | .ownBusinessGoodsMovementArt270_10To13 =>
      let base : List FactKey :=
        (if f.originAndDestinationDifferentEuMs.isNone then [.inputFact "f_origin_and_destination_different_eu_ms" []] else []) ++
        (if f.transportedByQualifyingParty.isNone then [.inputFact "f_transported_by_qualifying_party" []] else []) ++
        (if f.isTangibleMovableBusinessAssetFromRo.isNone then [.inputFact "f_is_tangible_movable_business_asset_from_ro" []] else [])
      if !base.isEmpty then base
      else match f.nonTransferGround with
        | none => [.inputFact "f_non_transfer_ground" []]
        | some .valuationOrWorkReturnedToRoSender270_12f =>
            if f.returnedToRoSenderAfterProcessing270_12f.isNone then
              [.inputFact "f_returned_to_ro_sender_after_processing270_12f" []]
            else if f.nonTransferConditionCeasedOn.isNone then
              [.inputFact "f_non_transfer_condition_ceased_on_date" []]
            else []
        | some .temporaryUseForServicesByRoTaxablePerson270_12g =>
            if f.senderEstablishedInRoForTempServices270_12g.isNone then
              [.inputFact "f_sender_established_in_ro_for_temp_services270_12g" []]
            else []
        | some .temporaryUseMax24MonthsFullCustomsRelief270_12h =>
            if f.qualifiesForFullCustomsReliefTempAdmission270_12h.isNone then
              [.inputFact "f_qualifies_for_full_customs_relief_temp_admission270_12h" []]
            else if f.temporaryUseMonths270_12h.isNone then
              [.inputFact "f_temporary_use_months270_12h" []]
            else if f.plannedTemporaryUseMonths270_12h.isNone then
              [.inputFact "f_planned_temporary_use_months270_12h" []]
            else if f.nonTransferConditionCeasedOn.isNone then
              [.inputFact "f_non_transfer_condition_ceased_on_date" []]
            else []
        | some _ => []

def evalArt270IntraEuSupplyTransferAndNonTransfer (f : IntraEuMovement270Facts) :
    Verdict IntraEuMovement270Result :=
  if !f.departureDate.isValid then .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if f.departureDate.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else if !optDateValid269 f.nonTransferConditionCeasedOn then .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else
    let ceaseBeforeDepart : Bool :=
      match f.nonTransferConditionCeasedOn with
      | some cd => decide (cd.serial < f.departureDate.serial)
      | none => false
    if ceaseBeforeDepart then
      .value ⟨.conflictingMovementFacts, none, none, []⟩
    else match f.mode with
      | .actualIntraEuSupplyArt270_9 =>
          if f.nonTransferConditionCeasedOn.isSome then
            -- Art. 270(13) non-transfer cessation date does not apply to an actual Art. 270(9) supply.
            .value ⟨.conflictingMovementFacts, none, none, []⟩
          else if f.originAndDestinationDifferentEuMs == some false ||
                  f.transportedByQualifyingParty == some false ||
                  f.constitutesArt270_1Supply == some false then
            .value ⟨.notIntraCommunitySupply, some false, none, []⟩
          else match f.originAndDestinationDifferentEuMs, f.transportedByQualifyingParty, f.constitutesArt270_1Supply with
            | some true, some true, some true =>
                .value ⟨.intraCommunitySupplyArt270_9, some true, some f.departureDate, []⟩
            | _, _, _ =>
                .value ⟨.missingMovementEvidence, none, none, art270MovementMissingFacts f⟩
      | .ownBusinessGoodsMovementArt270_10To13 =>
          if f.originAndDestinationDifferentEuMs == some false ||
             f.transportedByQualifyingParty == some false ||
             f.isTangibleMovableBusinessAssetFromRo == some false then
            .value ⟨.notIntraCommunitySupply, some false, none, []⟩
          else if f.originAndDestinationDifferentEuMs.isNone ||
                  f.transportedByQualifyingParty.isNone ||
                  f.isTangibleMovableBusinessAssetFromRo.isNone then
            .value ⟨.missingMovementEvidence, none, none, art270MovementMissingFacts f⟩
          else match f.nonTransferGround with
            | none =>
                -- Do NOT treat omitted nonTransferGround as noneOwnStockOrIncorporation!
                .value ⟨.missingMovementEvidence, none, none, art270MovementMissingFacts f⟩
            | some .noneOwnStockOrIncorporation =>
                if f.nonTransferConditionCeasedOn.isSome then
                  .value ⟨.conflictingMovementFacts, none, none, []⟩
                else
                  .value ⟨.deemedIntraEuTransferAtDepartureArt270_10_11, some true, some f.departureDate, []⟩
            | some .intraEuDistanceSaleArt275_2_270_12a
            | some .installedOrAssembledArt275_1b_270_12b
            | some .onboardShipAircraftTrainArt275_1d_270_12c
            | some .exemptSupplyExportOrDiplomaticArt294_270_12d
            | some .networkGasElectricityHeatCoolingArt275_1ef_270_12e =>
                match f.nonTransferConditionCeasedOn with
                | none => .value ⟨.nonTransferArt270_12, some false, none, []⟩
                | some cd => .value ⟨.deemedTransferOnConditionCessationArt270_13, some true, some cd, []⟩
            | some .valuationOrWorkReturnedToRoSender270_12f =>
                match f.returnedToRoSenderAfterProcessing270_12f, f.nonTransferConditionCeasedOn with
                | none, _ => .value ⟨.missingMovementEvidence, none, none, art270MovementMissingFacts f⟩
                | some true, none => .value ⟨.nonTransferArt270_12, some false, none, []⟩
                | some true, some cd => .value ⟨.deemedTransferOnConditionCessationArt270_13, some true, some cd, []⟩
                | some false, some cd =>
                    -- HG pct. 7(13) & Art. 270(13): goods sent for processing that do not return become a transfer when condition ceases!
                    .value ⟨.deemedTransferOnConditionCessationArt270_13, some true, some cd, []⟩
                | some false, none =>
                    -- Never backdate a lapsed (12)(f) non-transfer to departure without the cessation date!
                    .value ⟨.missingMovementEvidence, none, none, art270MovementMissingFacts f⟩
            | some .temporaryUseForServicesByRoTaxablePerson270_12g =>
                match f.senderEstablishedInRoForTempServices270_12g, f.nonTransferConditionCeasedOn with
                | none, _ => .value ⟨.missingMovementEvidence, none, none, art270MovementMissingFacts f⟩
                | some false, some _ => .value ⟨.conflictingMovementFacts, none, none, []⟩
                | some false, none =>
                    .value ⟨.deemedIntraEuTransferAtDepartureArt270_10_11, some true, some f.departureDate, []⟩
                | some true, none => .value ⟨.nonTransferArt270_12, some false, none, []⟩
                | some true, some cd => .value ⟨.deemedTransferOnConditionCessationArt270_13, some true, some cd, []⟩
            | some .temporaryUseMax24MonthsFullCustomsRelief270_12h =>
                match f.qualifiesForFullCustomsReliefTempAdmission270_12h with
                | none => .value ⟨.missingMovementEvidence, none, none, art270MovementMissingFacts f⟩
                | some false =>
                    if f.nonTransferConditionCeasedOn.isSome then
                      .value ⟨.conflictingMovementFacts, none, none, []⟩
                    else
                      .value ⟨.deemedIntraEuTransferAtDepartureArt270_10_11, some true, some f.departureDate, []⟩
                | some true =>
                    let max24Cutoff := shiftCivilDateMonths f.departureDate 24
                    let plannedOver24 : Bool :=
                      match f.plannedTemporaryUseMonths270_12h with
                      | some pm => decide (24 < pm)
                      | none => false
                    if plannedOver24 then
                      -- Over 24 months planned from the start: never qualified as a (12)(h) non-transfer at departure!
                      if f.nonTransferConditionCeasedOn.isSome then
                        .value ⟨.conflictingMovementFacts, none, none, []⟩
                      else
                        .value ⟨.deemedIntraEuTransferAtDepartureArt270_10_11, some true, some f.departureDate, []⟩
                    else match f.temporaryUseMonths270_12h with
                      | none => .value ⟨.missingMovementEvidence, none, none, art270MovementMissingFacts f⟩
                      | some m =>
                          if m ≤ 24 then
                            match f.nonTransferConditionCeasedOn with
                            | none => .value ⟨.nonTransferArt270_12, some false, none, []⟩
                            | some cd =>
                                -- Contradiction: claimed ≤24 months temporary use, yet cessation date is strictly beyond 24 months after departure!
                                if max24Cutoff.serial < cd.serial then
                                  .value ⟨.conflictingMovementFacts, none, none, []⟩
                                else
                                  .value ⟨.deemedTransferOnConditionCessationArt270_13, some true, some cd, []⟩
                          else
                            -- Actual use > 24 months: distinguish planned > 24m (transfer at departure) from planned ≤ 24m (Art. 270(13) transfer at cessation)!
                            match f.plannedTemporaryUseMonths270_12h, f.nonTransferConditionCeasedOn with
                            | none, _ => .value ⟨.missingMovementEvidence, none, none, art270MovementMissingFacts f⟩
                            | some _, some cd =>
                                -- Under Art. 270(13), the 24-month condition ceases no later than cutoff + 1; later dates conflict!
                                if max24Cutoff.serial + 1 < cd.serial then
                                  .value ⟨.conflictingMovementFacts, none, none, []⟩
                                else
                                  .value ⟨.deemedTransferOnConditionCessationArt270_13, some true, some cd, []⟩
                            | some _, none =>
                                .value ⟨.missingMovementEvidence, none, none, art270MovementMissingFacts f⟩

/-!
## 6. Call-Off Stock Arrangements — Full Multi-Event Evaluator (`Art. 270^1(1)-(10)`)
-/

inductive CallOffDirection270_1 where
  /-- Dispatched from Romania to another EU Member State (`(3)(a)` / `(4)(a)`). -/
  | outboundFromRoToOtherEuMs
  /-- Dispatched from another EU Member State to Romania (`(3)(b)` / `(4)(b)`). -/
  | inboundFromOtherEuMsToRo
deriving DecidableEq, Repr

inductive CallOffEventKind270_1 where
  /-- `Art. 270^1(3)` / `(8)`: transfer of right to dispose of goods to buyer `targetBuyerId`. -/
  | supplyToBuyer
  /-- `Art. 270^1(5)`: return of unsold goods (checks `returnedToOriginMs` and `recordedInRegisterArt321_6`). -/
  | returnOfGoods
  /-- `Art. 270^1(6)`: replacement of intended buyer with `targetBuyerId` (checks `replacementQualifiesArt270_1_2` and `recordedInRegisterArt321_6`). -/
  | buyerReplacement
  /-- `Art. 270^1(7)`: any condition of `(2)` or `(6)` ceased to be met. -/
  | conditionsLostArt270_1_7
  /-- `Art. 270^1(9)`: goods dispatched/transported to a country OTHER than the original Member State. -/
  | reroutedToOtherCountryArt270_1_9
  /-- `Art. 270^1(10)`: destruction of goods. -/
  | destructionArt270_1_10
  /-- `Art. 270^1(10)`: loss of goods. -/
  | lossArt270_1_10
  /-- `Art. 270^1(10)`: theft of goods. -/
  | theftArt270_1_10
deriving DecidableEq, Repr

structure CallOffStockEvent270_1 where
  eventDate : Core.Date
  kind : CallOffEventKind270_1
  /-- For `supplyToBuyer` and `buyerReplacement`: buyer identifier compared against active intended buyer. -/
  targetBuyerId : Option Nat := none
  /-- For `returnOfGoods`: returned to the original Member State of dispatch (`false` -> `(9)` rerouting!). -/
  returnedToOriginMs : Option Bool := none
  /-- For `returnOfGoods` and `buyerReplacement`: recorded in the `Art. 321(6)` register (or origin-MS equivalent). -/
  recordedInRegisterArt321_6 : Option Bool := none
  /-- For `buyerReplacement`: replacement buyer satisfies all applicable `Art. 270^1(2)` conditions. -/
  replacementQualifiesArt270_1_2 : Option Bool := none
  /-- For `destruction`/`loss`/`theft`: actual date of occurrence if determinable (`none` -> fallback to `eventDate` discovery date). -/
  actualOccurrenceDate : Option Core.Date := none
deriving DecidableEq, Repr

structure CallOffStock270_1Facts where
  /-- Optional dispatch/departure date from origin MS (used when initial `Art. 270^1(2)` conditions fail so the ordinary transfer is dated at departure, not arrival). -/
  dispatchDate : Option Core.Date := none
  arrivalDate : Core.Date
  asOfDate : Core.Date
  direction : CallOffDirection270_1
  /-- `Art. 270^1(1)`: goods belong to the supplier's business assets moved between two different EU Member States. -/
  isBusinessAssetMovedBetweenDifferentEuMs : Option Bool := none
  /-- `Art. 270^1(2)(a)`: existing call-off agreement entitling intended buyer to take ownership later. -/
  existingCallOffAgreement : Option Bool := none
  /-- `Art. 270^1(2)(b)`: supplier has NO economic seat and NO fixed establishment in destination MS. -/
  supplierHasNoSeatOrFeInDestMs : Option Bool := none
  /-- `Art. 270^1(2)(c)`: intended buyer is VAT-registered in destination MS (for inbound to RO: `Art. 316` or `317`) and identity + VAT ID known at dispatch start. -/
  intendedBuyerDestVatRegisteredAndKnownAtDispatch : Option Bool := none
  /-- Initial intended buyer ID (`Art. 270^1(2)(c)`). -/
  initialIntendedBuyerId : Option Nat := none
  /-- `Art. 270^1(2)(d)`: transfer recorded in `Art. 321(6)` register (or origin-MS equivalent) AND reported in `Art. 325` D390 recapitulative statement. -/
  recordedInRegisterAndD390Art321_6_325 : Option Bool := none
  /-- Chronological list of call-off stock events (`Art. 270^1(3)-(10)`). -/
  events : Option (List CallOffStockEvent270_1) := none
deriving DecidableEq, Repr

inductive CallOffStock270_1Status where
  | pendingCallOffStockNoTransferArt270_1_1
  | supplyAndIcaToIntendedBuyerArt270_1_3
  | returnedToOriginNoTransferArt270_1_5
  | deemedTransferTwelveMonthExpiryArt270_1_4
  | deemedTransferConditionsLostArt270_1_7
  | deemedTransferBeforeSupplyToOtherBuyerArt270_1_8
  | deemedTransferBeforeReroutingArt270_1_9
  | deemedTransferDestructionLossOrTheftArt270_1_10
  | notIntraEuMovementNoTransferArt270_1_2
  | ordinaryTransferInitialConditionsNotMet
  | missingCallOffEvidence
  | conflictingCallOffFacts
deriving DecidableEq, Repr

structure CallOffStock270_1Result where
  status : CallOffStock270_1Status
  twelveMonthCutoffDate : Option Core.Date
  operativeEventDate : Option Core.Date
  /-- `Art. 270^1(8)-(9)`: deemed transfer occurs immediately BEFORE the delivery to another buyer or rerouting dispatch. -/
  deemedTransferImmediatelyBeforeEvent : Option Bool
  /-- Whether an exempt RO ICS (`Art. 294(2)(a)`) or deemed RO transfer (`Art. 270(10)-(11)`) arises in Romania. -/
  romanianOutboundSupplyOrTransfer : Option Bool
  /-- Whether a Romanian ICA (`Art. 273(1)` or deemed `Art. 273(2)(a)`) arises in Romania. -/
  romanianInboundIca : Option Bool
  activeIntendedBuyerIdAtOutcome : Option Nat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def effectiveEventDay270_1 (e : CallOffStockEvent270_1) : Core.Date :=
  match e.kind, e.actualOccurrenceDate with
  | .destructionArt270_1_10, some act
  | .lossArt270_1_10, some act
  | .theftArt270_1_10, some act => act
  | _, _ => e.eventDate

private def processCallOffEvents (dir : CallOffDirection270_1) (cutoff : Core.Date) (asOf : Core.Date)
    (activeBuyer : Option Nat) (idx : Nat) : List CallOffStockEvent270_1 → CallOffStock270_1Result
  | [] =>
      if cutoff.serial < asOf.serial then
        let expiryDay := addDaysCivil cutoff 1
        ⟨.deemedTransferTwelveMonthExpiryArt270_1_4, some cutoff, some expiryDay, some false,
         some (dir == .outboundFromRoToOtherEuMs), some (dir == .inboundFromOtherEuMsToRo), activeBuyer, []⟩
      else
        ⟨.pendingCallOffStockNoTransferArt270_1_1, some cutoff, none, some false,
         some false, some false, activeBuyer, []⟩
  | e :: rest =>
      let effDate := effectiveEventDay270_1 e
      if asOf.serial < effDate.serial || cutoff.serial < effDate.serial then
        -- Event occurred after asOf or after the 12-month cutoff -> skip to later/expiry evaluation.
        processCallOffEvents dir cutoff asOf activeBuyer (idx + 1) rest
      else match e.kind with
        | .buyerReplacement =>
            match e.targetBuyerId, e.recordedInRegisterArt321_6, e.replacementQualifiesArt270_1_2 with
            | some newBuyer, some true, some true =>
                -- Valid Art. 270^1(6) replacement: updates active intended buyer WITHOUT restarting the 12-month cutoff!
                processCallOffEvents dir cutoff asOf (some newBuyer) (idx + 1) rest
            | _, some false, _ | _, _, some false =>
                ⟨.deemedTransferConditionsLostArt270_1_7, some cutoff, some effDate, some false,
                 some (dir == .outboundFromRoToOtherEuMs), some (dir == .inboundFromOtherEuMsToRo), activeBuyer, []⟩
            | _, _, _ =>
                let mf :=
                  (if e.targetBuyerId.isNone then [.inputFact "f_events_target_buyer_id" [idx]] else []) ++
                  (if e.recordedInRegisterArt321_6.isNone then [.inputFact "f_events_recorded_in_register_art321_6" [idx]] else []) ++
                  (if e.replacementQualifiesArt270_1_2.isNone then [.inputFact "f_events_replacement_qualifies_art270_1_2" [idx]] else [])
                ⟨.missingCallOffEvidence, some cutoff, none, none, none, none, activeBuyer, mf⟩
        | .supplyToBuyer =>
            match e.targetBuyerId, activeBuyer with
            | some buyerId, some ab =>
                if buyerId == ab then
                  ⟨.supplyAndIcaToIntendedBuyerArt270_1_3, some cutoff, some effDate, some false,
                   some (dir == .outboundFromRoToOtherEuMs), some (dir == .inboundFromOtherEuMsToRo), some ab, []⟩
                else
                  ⟨.deemedTransferBeforeSupplyToOtherBuyerArt270_1_8, some cutoff, some effDate, some true,
                   some (dir == .outboundFromRoToOtherEuMs), some (dir == .inboundFromOtherEuMsToRo), some ab, []⟩
            | _, _ =>
                let mf :=
                  (if e.targetBuyerId.isNone then [.inputFact "f_events_target_buyer_id" [idx]] else []) ++
                  (if activeBuyer.isNone then [.inputFact "f_initial_intended_buyer_id" []] else [])
                ⟨.missingCallOffEvidence, some cutoff, none, none, none, none, activeBuyer, mf⟩
        | .returnOfGoods =>
            match e.returnedToOriginMs with
            | some false =>
                ⟨.deemedTransferBeforeReroutingArt270_1_9, some cutoff, some effDate, some true,
                 some (dir == .outboundFromRoToOtherEuMs), some (dir == .inboundFromOtherEuMsToRo), activeBuyer, []⟩
            | none =>
                ⟨.missingCallOffEvidence, some cutoff, none, none, none, none, activeBuyer,
                 [.inputFact "f_events_returned_to_origin_ms" [idx]]⟩
            | some true =>
                match e.recordedInRegisterArt321_6 with
                | some true =>
                    ⟨.returnedToOriginNoTransferArt270_1_5, some cutoff, some effDate, some false,
                     some false, some false, activeBuyer, []⟩
                | some false =>
                    ⟨.deemedTransferConditionsLostArt270_1_7, some cutoff, some effDate, some false,
                     some (dir == .outboundFromRoToOtherEuMs), some (dir == .inboundFromOtherEuMsToRo), activeBuyer, []⟩
                | none =>
                    ⟨.missingCallOffEvidence, some cutoff, none, none, none, none, activeBuyer,
                     [.inputFact "f_events_recorded_in_register_art321_6" [idx]]⟩
        | .conditionsLostArt270_1_7 =>
            ⟨.deemedTransferConditionsLostArt270_1_7, some cutoff, some effDate, some false,
             some (dir == .outboundFromRoToOtherEuMs), some (dir == .inboundFromOtherEuMsToRo), activeBuyer, []⟩
        | .reroutedToOtherCountryArt270_1_9 =>
            ⟨.deemedTransferBeforeReroutingArt270_1_9, some cutoff, some effDate, some true,
             some (dir == .outboundFromRoToOtherEuMs), some (dir == .inboundFromOtherEuMsToRo), activeBuyer, []⟩
        | .destructionArt270_1_10 | .lossArt270_1_10 | .theftArt270_1_10 =>
            ⟨.deemedTransferDestructionLossOrTheftArt270_1_10, some cutoff, some effDate, some false,
             some (dir == .outboundFromRoToOtherEuMs), some (dir == .inboundFromOtherEuMsToRo), activeBuyer, []⟩

private def isArt270_1_10LossKind : CallOffEventKind270_1 → Bool
  | .destructionArt270_1_10 | .lossArt270_1_10 | .theftArt270_1_10 => true
  | _ => false

private def callOffEventsValid (arrival : Core.Date) : List CallOffStockEvent270_1 → Bool
  | [] => true
  | e :: rest =>
      let actValid := optDateValid269 e.actualOccurrenceDate
      let actKindValid := !e.actualOccurrenceDate.isSome || isArt270_1_10LossKind e.kind
      let eff := effectiveEventDay270_1 e
      -- Only `buyerReplacement` may be followed by subsequent events for the same lot; terminal events cannot be followed by further events!
      let noEventAfterTerminal := e.kind == .buyerReplacement || rest.isEmpty
      e.eventDate.isValid && actValid && actKindValid && noEventAfterTerminal &&
      decide (arrival.serial ≤ eff.serial) && decide (eff.serial ≤ e.eventDate.serial) &&
      callOffEventsValid arrival rest

private def callOffEventsChronological : List CallOffStockEvent270_1 → Bool
  | [] => true
  | [_] => true
  | e1 :: e2 :: rest =>
      decide ((effectiveEventDay270_1 e1).serial ≤ (effectiveEventDay270_1 e2).serial) &&
      callOffEventsChronological (e2 :: rest)

def evalArt270s1CallOffStock (f : CallOffStock270_1Facts) : Verdict CallOffStock270_1Result :=
  let evs := f.events.getD []
  if !f.arrivalDate.isValid then .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if f.arrivalDate.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else if !optDateValid269 f.dispatchDate || !f.asOfDate.isValid then .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else
    let dispatchAfterArrival : Bool :=
      match f.dispatchDate with
      | some dd => decide (f.arrivalDate.serial < dd.serial)
      | none => false
    if dispatchAfterArrival ||
       f.asOfDate.serial < f.arrivalDate.serial ||
       !callOffEventsValid f.arrivalDate evs ||
       !callOffEventsChronological evs then
      .value ⟨.conflictingCallOffFacts, none, none, none, none, none, none, []⟩
    else
      -- Arts. 270(10)-(11) and 273(2)(a) require cross-border movement even when the simplification fails.
      match f.isBusinessAssetMovedBetweenDifferentEuMs with
      | none =>
          .value ⟨.missingCallOffEvidence, none, none, none, none, none, none,
            [.inputFact "f_is_business_asset_moved_between_different_eu_ms" []]⟩
      | some false =>
        .value ⟨.notIntraEuMovementNoTransferArt270_1_2, none, none, some false, some false, some false, none, []⟩
      | some true =>
        let conditions := [f.existingCallOffAgreement, f.supplierHasNoSeatOrFeInDestMs,
                           f.intendedBuyerDestVatRegisteredAndKnownAtDispatch, f.recordedInRegisterAndD390Art321_6_325]
        let cutoff := shiftCivilDateMonths f.arrivalDate 12
        if conditions.contains (some false) then
          -- Failed initial Art. 270^1(2) conditions date the ordinary transfer at dispatch, never arrival.
          let mf := if f.dispatchDate.isNone then [.inputFact "f_dispatch_date" []] else []
          .value ⟨.ordinaryTransferInitialConditionsNotMet, none, f.dispatchDate, some false,
                  some (f.direction == .outboundFromRoToOtherEuMs), some (f.direction == .inboundFromOtherEuMsToRo),
                  none, mf⟩
        else if conditions.contains none then
          let mf :=
            (if f.existingCallOffAgreement.isNone then [.inputFact "f_existing_call_off_agreement" []] else []) ++
            (if f.supplierHasNoSeatOrFeInDestMs.isNone then [.inputFact "f_supplier_has_no_seat_or_fe_in_dest_ms" []] else []) ++
            (if f.intendedBuyerDestVatRegisteredAndKnownAtDispatch.isNone then [.inputFact "f_intended_buyer_dest_vat_registered_and_known_at_dispatch" []] else []) ++
            (if f.recordedInRegisterAndD390Art321_6_325.isNone then [.inputFact "f_recorded_in_register_and_d390_art321_6_325" []] else [])
          .value ⟨.missingCallOffEvidence, some cutoff, none, none, none, none, f.initialIntendedBuyerId, mf⟩
        else match f.events with
          | none =>
              -- Do NOT treat omitted events as an empty list (pass `[]` explicitly when no events occurred)!
              .value ⟨.missingCallOffEvidence, some cutoff, none, none, none, none, f.initialIntendedBuyerId,
                [.inputFact "f_events" []]⟩
          | some evList =>
              .value (processCallOffEvents f.direction cutoff f.asOfDate f.initialIntendedBuyerId 0 evList)

/-!
## 7. Universal Kernel-Verified Invariants & Statutory Boundary Proofs (`Arts. 269, 270, 270^1`)
-/

/-- **`Art. 269(4)` Employee Exclusion Theorem (Fixed Date `2026-06-15`, Any Activity Kind)**:
    An employee bound by an employment contract (with `actsIndependently = some false`) is NEVER a
    taxable person for that employment activity on `2026-06-15`, for any economic activity classification. -/
theorem art269_4_employees_never_taxable (kind : Option EconomicActivityKind269_2) :
    evalArt269TaxablePersonStatus
      { operationDate := { year := 2026, month := 6, day := 15 },
        actorProfile := .generalPerson,
        boundByEmploymentRelationshipArt269_4 := some true,
        actsIndependently := some false,
        activityKind := kind } =
      .value ⟨.nonTaxableEmployeeNotIndependentArt269_4, some false, none, []⟩ := by
  have hV : validDate 2026 6 15 = true := by decide
  have hD : ¬ ymd 2026 6 15 < RoFiscal.Articles.VatSpecial.vatRateMinValidDay := by decide
  unfold evalArt269TaxablePersonStatus
  simp [hV, hD]

/-- **Universal `Art. 269(8)` New Means of Transport Exception Theorem (Fixed Date `2026-06-15`, Any Employment / Independence Flags)**:
    Any person making an occasional intra-EU supply of a new means of transport is ALWAYS a taxable person
    for that supply, regardless of employment status, independence flag, or economic activity kind. -/
theorem art269_8_occasional_new_vehicle_always_taxable
    (emp indep : Option Bool) (kind : Option EconomicActivityKind269_2) :
    evalArt269TaxablePersonStatus
      { operationDate := { year := 2026, month := 6, day := 15 },
        actorProfile := .occasionalNewVehicleIntraEuSupplier,
        boundByEmploymentRelationshipArt269_4 := emp,
        actsIndependently := indep,
        activityKind := kind } =
      .value ⟨.taxablePersonOccasionalNewVehicleIcsArt269_8, some true, none, []⟩ := by
  have hV : validDate 2026 6 15 = true := by decide
  have hD : ¬ ymd 2026 6 15 < RoFiscal.Articles.VatSpecial.vatRateMinValidDay := by decide
  unfold evalArt269TaxablePersonStatus
  simp [hV, hD]

/-- **Universal `HG pct. 7(12)(a)` Protocol Gift `100 lei` Ceiling Theorem**:
    For ANY protocol gift with net value `≤ 100 lei` (`≤ 10,000 bani`), regardless of whether input VAT was
    deducted, `evalArt270FreeGoodsProtocolAndSponsorship` excludes the gift with `0` excess taxable base and
    no `Art. 319(8)` self-invoice requirement. -/
theorem art270_8c_protocol_gift_within_100_lei_excluded
    (netBani : Nat) (hCap : netBani ≤ protocolGiftCapBani) (deducted : Bool) :
    evalArt270FreeGoodsProtocolAndSponsorship
      { category := .protocolGifts270_8c,
        protocolGifts := some [{ netValueExclVatBani := netBani, inputVatDeductedWhollyOrPartially := deducted }] } =
      ⟨.excludedNonSupplyArt270_8, some true, some 0, none, some false, []⟩ := by
  have hSub : netBani - protocolGiftCapBani = 0 := Nat.sub_eq_zero_of_le hCap
  unfold evalArt270FreeGoodsProtocolAndSponsorship protocolExcessBase270 protocolExcessBase270WithCap
  cases deducted <;> simp [hSub]

/-- **Universal `HG pct. 7(12)(b)` Sponsorship `3‰` Consistency Theorem**:
    For any annual turnover and any single non-cash deducted sponsorship line, the excess taxable base computed
    by `evalArt270FreeGoodsProtocolAndSponsorship` equals `evalArt270SponsorshipExcessBase`. -/
theorem art270_8c_sponsorship_matches_vatresidual (turnBani netBani : Nat) :
    (evalArt270FreeGoodsProtocolAndSponsorship
      { category := .sponsorshipOrPatronage270_8c,
        annualTurnoverBani := some turnBani,
        sponsorshipLines := some [{ netValueExclVatBani := netBani, isCashSponsorship := false,
                                    inputVatDeductedWhollyOrPartially := true }] }).sponsorshipExcessTaxableBaseBani =
      some (sponsorshipExcessBase270 turnBani [(netBani, false, true)]) := by
  unfold evalArt270FreeGoodsProtocolAndSponsorship
  simp only [Option.getD_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
  split <;> simp_all

/-- Missing movement evidence leaves both directions and the operative date unresolved for every
    combination of Art. 270^1(2) conditions and dispatch evidence. Chronology conflicts take priority. -/
theorem art270s1_missing_movement_withholds_transfer
    (f : CallOffStock270_1Facts) (r : CallOffStock270_1Result)
    (hm : f.isBusinessAssetMovedBetweenDifferentEuMs = none)
    (hr : evalArt270s1CallOffStock f = .value r) :
    r = ⟨.conflictingCallOffFacts, none, none, none, none, none, none, []⟩ ∨
    r = ⟨.missingCallOffEvidence, none, none, none, none, none, none,
      [.inputFact "f_is_business_asset_moved_between_different_eu_ms" []]⟩ := by
  simp only [evalArt270s1CallOffStock, hm] at hr
  repeat' split at hr
  all_goals cases hr <;> simp

/-- **Kernel-Verified Boundary Suite (`Arts. 269, 270, 270^1`)**:
    Verifies the concrete boundary cases proved below:
    1. `Art. 269(3)` / `HG pct. 4(5)` individual resale: 1 sale (not already taxable) = non-taxable, 1 sale when already taxable = taxable, 2 sales = continuous taxable with 1st sale counting toward `Art. 310`, 0 resales = conflict;
    2. `Art. 269(5)-(7)` & `(10)-(11)`: listed telecom `(7)(a)`, `Art. 292` exempt `(6)`, omitted `(7)` returns missing evidence, consortium `(11)` non-taxable, partner separate activity `(10)` taxable;
    3. `Art. 269(9)` & `HG pct. 5(7)-(9)`: 60-day decision deadline, effective start, 30-day-before notice (incl. `(9)(e)` new member entry), 15-day-after notice on lost condition, conflict on `lossOfGroupConditionsHg5_9b` with all conditions met;
    4. `Art. 270(1^1),(2),(3)(a)-(b),(4)(b),(7)`: tax extinguishment overrides forced execution, commissionaire `(2)`, leasing excluded from `(3)(a)`, `(4)(b)` respects `Art. 270(8)` exclusion, merger TOGC `Art. 324(8)` checks both current and resulting `Art. 316` registration;
    5. `Art. 270(8)(c)-(d)`: protocol `150 lei` gift -> `50 lei` excess, sponsorship `5,000 lei` on `1,000,000 lei` -> `2,000 lei` excess, food waste 10 days excluded vs 11 days not excluded;
    6. `Art. 270(12)-(13)`: `(12)(f)` unreturned without cessation date asks, `(12)(h)` planned >24m (departure) vs planned ≤24m with actual >24m (cessation at cutoff+1 valid; cessation strictly after cutoff+1 conflicts);
    7. `Art. 270^1(1)-(10)`: `2020-02-03` start date blocks `2020-01-10`, non-cross-border goods (`isBusinessAssetMovedBetweenDifferentEuMs = false`) yield `notIntraEuMovementNoTransferArt270_1_2`, failed other initial conditions date at `dispatchDate`, omitted `events` returns missing, replacement `(6)` + sale `(3)`, expiry `(4)`, return `(5)`, wrong-buyer sale `(8)`, rerouting `(9)`, and loss/theft `(10)` discovery fallback. -/
theorem art269_270s1_statutory_boundaries_verified :
    let d := { year := 2026, month := 6, day := 15 : Core.Date }
    -- 1. Art. 269(3) / HG pct. 4(5): 1 resale (not already taxable) vs already taxable (Ex. 3) vs 2 resales vs 0 conflict
    (evalArt269TaxablePersonStatus {
        operationDate := d, actorProfile := .individualRealEstateSellerHg4,
        individualRealEstatePattern := some .purchasedForResaleHg4_5,
        resaleTransactionsInCalendarYear := some 1, alreadyTaxablePerson := some false,
        alreadyConstructingImmovableForSale := some false
      } = .value ⟨.nonTaxableIndividualPersonalOrSingleOccasionalSaleHg4, some false, some false, []⟩) ∧
    (evalArt269TaxablePersonStatus {
        operationDate := { year := 2026, month := 2, day := 15 }, actorProfile := .individualRealEstateSellerHg4,
        individualRealEstatePattern := some .purchasedForResaleHg4_5,
        resaleTransactionsInCalendarYear := some 1, alreadyTaxablePerson := some true,
        alreadyConstructingImmovableForSale := some false
      } = .value ⟨.taxablePersonIndividualRealEstateContinuousHg4, some true, some false, []⟩) ∧
    (evalArt269TaxablePersonStatus {
        operationDate := d, actorProfile := .individualRealEstateSellerHg4,
        individualRealEstatePattern := some .purchasedForResaleHg4_5,
        resaleTransactionsInCalendarYear := some 2, alreadyTaxablePerson := some false,
        alreadyConstructingImmovableForSale := some false
      } = .value ⟨.taxablePersonIndividualRealEstateContinuousHg4, some true, some true, []⟩) ∧
    (evalArt269TaxablePersonStatus {
        operationDate := d, actorProfile := .individualRealEstateSellerHg4,
        individualRealEstatePattern := some .purchasedForResaleHg4_5,
        resaleTransactionsInCalendarYear := some 0
      } = .value ⟨.conflictingTaxablePersonFacts, none, none, []⟩) ∧
    -- 2. Art. 269(5)-(7), (10)-(11)
    (evalArt269TaxablePersonStatus {
        operationDate := d, actorProfile := .publicInstitutionOrIntlPublicBody,
        publicBodyListedActivity := some .telecommunications269_7a
      } = .value ⟨.taxablePersonPublicBodyListedActivityArt269_7, some true, none, []⟩) ∧
    (evalArt269TaxablePersonStatus {
        operationDate := d, actorProfile := .publicInstitutionOrIntlPublicBody,
        actingAsPublicAuthorityArt269_5 := some true, publicAuthorityActivityExemptArt292 := some true
      } = .value ⟨.taxablePersonPublicBodyArt292ExemptArt269_6, some true, none, []⟩) ∧
    (evalArt269TaxablePersonStatus {
        operationDate := d, actorProfile := .publicInstitutionOrIntlPublicBody,
        actingAsPublicAuthorityArt269_5 := some true, publicAuthorityActivityExemptArt292 := some false,
        wouldCauseCompetitionDistortionArt269_5 := some false
      } = .value ⟨.missingTaxablePersonEvidence, none, none, [.inputFact "f_public_body_listed_activity" []]⟩) ∧
    (evalArt269TaxablePersonStatus {
        operationDate := d, actorProfile := .unincorporatedAssociationItself269_11
      } = .value ⟨.nonTaxableUnincorporatedAssociationNotSeparateArt269_11, some false, none, []⟩) ∧
    (evalArt269TaxablePersonStatus {
        operationDate := d, actorProfile := .partnerOutsideUnincorporatedAssociation269_10,
        activityConductedOutsideAssociationName := some true, actsIndependently := some true,
        activityKind := some .liberalOrAssimilatedProfession
      } = .value ⟨.taxablePersonPartnerSeparateActivityArt269_10, some true, none, []⟩) ∧
    -- 3. Art. 269(9) & HG pct. 5: 30-day-before notice (incl. 5(9)(e)), 15-day-after on lost condition, conflict on loss+all-true
    (evalArt269VatFiscalGroup {
        formationDate := { year := 2026, month := 3, day := 1 }, memberCount := 2,
        allEstablishedInRomania := some true, allTaxablePersons := some true,
        allLegallyIndependent := some true, commonCapitalOver50Pct := some true,
        closeOrgFinEconLinksConfirmed := some true, exclusiveSingleGroupMembership := some true,
        sameFiscalPeriodForAllMembers := some true, commitmentYears := some 2,
        groupTaxPeriod := some .monthly,
        completeApplicationReceivedOn := some { year := 2026, month := 3, day := 1 },
        anafApprovalCommunicatedOn := some { year := 2026, month := 4, day := 15 },
        noticeEvent := some .newMemberEntryHg5_9e
      } = .value ⟨.eligibleVatFiscalGroupArt269_9, some true,
                  some { year := 2026, month := 4, day := 30 }, some { year := 2026, month := 5, day := 1 },
                  some 30, some .atLeast30DaysBeforeEventHg5_9acde, []⟩) ∧
    (evalArt269VatFiscalGroup {
        formationDate := { year := 2026, month := 3, day := 1 }, memberCount := 2,
        allEstablishedInRomania := some true, allTaxablePersons := some true,
        allLegallyIndependent := some true, commonCapitalOver50Pct := some false,
        closeOrgFinEconLinksConfirmed := some true, exclusiveSingleGroupMembership := some true,
        sameFiscalPeriodForAllMembers := some true, commitmentYears := some 2,
        noticeEvent := some .lossOfGroupConditionsHg5_9b
      } = .value ⟨.ineligibleConditionsNotMetArt269_9OrHg5, some false, none, none,
                  some 15, some .within15DaysAfterEventHg5_9b, []⟩) ∧
    (evalArt269VatFiscalGroup {
        formationDate := { year := 2026, month := 3, day := 1 }, memberCount := 2,
        allEstablishedInRomania := some true, allTaxablePersons := some true,
        allLegallyIndependent := some true, commonCapitalOver50Pct := some true,
        closeOrgFinEconLinksConfirmed := some true, exclusiveSingleGroupMembership := some true,
        sameFiscalPeriodForAllMembers := some true, commitmentYears := some 2,
        noticeEvent := some .lossOfGroupConditionsHg5_9b
      } = .value ⟨.conflictingVatGroupFacts, none, none, none, none, none, []⟩) ∧
    -- 4. Art. 270(1^1),(2),(3)(a)-(b),(4)(b),(7): commissionaire, leasing, (4)(b) Art. 270(8) exclusion, TOGC willRegisterArt316
    (evalArt270SupplyAndDeemedOperations {
        operationDate := d, operationKind := .forcedExecutionTransferArt270_3b,
        enforcedDebtorIsTaxablePerson := some true, isImmovableToPublicBodyExtinguishingTaxDebt := some true
      } = .value ⟨.nonSupplyImmovableTaxExtinguishmentArt270_1_1, some false, none, none, none, none, []⟩) ∧
    (evalArt270SupplyAndDeemedOperations {
        operationDate := d, operationKind := .commissionaireOwnNameIntermediaryArt270_2,
        actsOrInvoicesInOwnNameArt270_2 := some true
      } = .value ⟨.deemedAcquiredAndSuppliedCommissionaireArt270_2, some true, some true, none, none, none, []⟩) ∧
    (evalArt270SupplyAndDeemedOperations {
        operationDate := d, operationKind := .instalmentOrRetentionOfTitleArt270_3a,
        isLeasingContract := some true
      } = .value ⟨.nonSupplyLeasingGovernedByArt271Services, some false, none, none, none, none, []⟩) ∧
    (evalArt270SupplyAndDeemedOperations {
        operationDate := d, operationKind := .freeDisposalMovableArt270_4b,
        isMovableGood := some true, inputVatDeductedWhollyOrPartially := some true,
        excludedUnderArt270_8 := some true
      } = .value ⟨.nonSupplyNoInputVatDeductedOrExcluded, some false, none, none, none, none, []⟩) ∧
    (evalArt270SupplyAndDeemedOperations {
        operationDate := d, operationKind := .transferOfAssetsGoingConcernArt270_7,
        isMergerOrDemerger := some true, recipientTaxableEstablishedInRoArt266_2 := some true,
        recipientRegisteredArt316 := some false, recipientWillRegisterArt316FromTransfer := some false
      } = .value ⟨.nonSupplyTransferOfAssetsGoingConcernArt270_7, some false, none, none, some true, some true, []⟩) ∧
    (evalArt270SupplyAndDeemedOperations {
        operationDate := d, operationKind := .transferOfAssetsGoingConcernArt270_7,
        isMergerOrDemerger := some true, recipientTaxableEstablishedInRoArt266_2 := some true,
        recipientRegisteredArt316 := some false, recipientWillRegisterArt316FromTransfer := some true
      } = .value ⟨.nonSupplyTransferOfAssetsGoingConcernArt270_7, some false, none, none, some true, some false, []⟩) ∧
    -- 5. Art. 270(8)(c)-(d): protocol, sponsorship, food waste 10 days vs 11 days
    (evalArt270FreeGoodsProtocolAndSponsorship {
        category := .protocolGifts270_8c,
        protocolGifts := some [{ netValueExclVatBani := 15000, inputVatDeductedWhollyOrPartially := true }]
      } = ⟨.taxableExcessOverProtocolOrSponsorshipCap, some false, some 5000, none, some true, []⟩) ∧
    (evalArt270FreeGoodsProtocolAndSponsorship {
        category := .sponsorshipOrPatronage270_8c,
        annualTurnoverBani := some 100000000,
        sponsorshipLines := some [{ netValueExclVatBani := 500000, isCashSponsorship := false,
                                    inputVatDeductedWhollyOrPartially := true }]
      } = ⟨.taxableExcessOverProtocolOrSponsorshipCap, some false, none, some (200000 : Rat), some true, []⟩) ∧
    (evalArt270FreeGoodsProtocolAndSponsorship {
        category := .foodWasteNearExpiry270_8d,
        foodIntendedForHumanConsumption := some true, transferredPerLaw217_2016 := some true,
        alreadyPastMinDurabilityDate := some false, daysRemainingToMinDurabilityDate := some 10
      } = ⟨.excludedNonSupplyArt270_8, some true, none, none, some false, []⟩) ∧
    (evalArt270FreeGoodsProtocolAndSponsorship {
        category := .foodWasteNearExpiry270_8d,
        foodIntendedForHumanConsumption := some true, transferredPerLaw217_2016 := some true,
        alreadyPastMinDurabilityDate := some false, daysRemainingToMinDurabilityDate := some 11
      } = ⟨.notExcludedCheckArt270_4bDeemedSupply, some false, none, none, none, []⟩) ∧
    -- 6. Art. 270(12)-(13): (12)(f) missing cessation date asks, (12)(h) 24m+late cessation conflicts, valid cessation date preserved
    (evalArt270IntraEuSupplyTransferAndNonTransfer {
        departureDate := { year := 2026, month := 1, day := 10 }, mode := .ownBusinessGoodsMovementArt270_10To13,
        originAndDestinationDifferentEuMs := some true, transportedByQualifyingParty := some true,
        isTangibleMovableBusinessAssetFromRo := some true,
        nonTransferGround := some .valuationOrWorkReturnedToRoSender270_12f,
        returnedToRoSenderAfterProcessing270_12f := some false
      } = .value ⟨.missingMovementEvidence, none, none, [.inputFact "f_non_transfer_condition_ceased_on_date" []]⟩) ∧
    (evalArt270IntraEuSupplyTransferAndNonTransfer {
        departureDate := { year := 2026, month := 1, day := 10 }, mode := .ownBusinessGoodsMovementArt270_10To13,
        originAndDestinationDifferentEuMs := some true, transportedByQualifyingParty := some true,
        isTangibleMovableBusinessAssetFromRo := some true,
        nonTransferGround := some .temporaryUseMax24MonthsFullCustomsRelief270_12h,
        temporaryUseMonths270_12h := some 24, qualifiesForFullCustomsReliefTempAdmission270_12h := some true,
        nonTransferConditionCeasedOn := some { year := 2029, month := 6, day := 1 }
      } = .value ⟨.conflictingMovementFacts, none, none, []⟩) ∧
    (evalArt270IntraEuSupplyTransferAndNonTransfer {
        departureDate := { year := 2026, month := 1, day := 10 }, mode := .ownBusinessGoodsMovementArt270_10To13,
        originAndDestinationDifferentEuMs := some true, transportedByQualifyingParty := some true,
        isTangibleMovableBusinessAssetFromRo := some true,
        nonTransferGround := some .temporaryUseMax24MonthsFullCustomsRelief270_12h,
        temporaryUseMonths270_12h := some 12, qualifiesForFullCustomsReliefTempAdmission270_12h := some true,
        nonTransferConditionCeasedOn := some { year := 2026, month := 5, day := 20 }
      } = .value ⟨.deemedTransferOnConditionCessationArt270_13, some true, some { year := 2026, month := 5, day := 20 }, []⟩) ∧
    -- 7. Art. 270^1(1)-(10): an arrival before coverage is blocked; failed init uses dispatchDate; (3),(4),(5),(6),(8),(9),(10)
    (evalArt270s1CallOffStock {
        arrivalDate := { year := 2020, month := 1, day := 10 }, asOfDate := { year := 2020, month := 2, day := 10 },
        direction := .outboundFromRoToOtherEuMs, events := some []
      } = .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)) ∧
    (evalArt270s1CallOffStock {
        dispatchDate := some { year := 2026, month := 1, day := 29 },
        arrivalDate := { year := 2026, month := 2, day := 2 }, asOfDate := { year := 2026, month := 3, day := 1 },
        direction := .outboundFromRoToOtherEuMs,
        isBusinessAssetMovedBetweenDifferentEuMs := some true, existingCallOffAgreement := some false,
        events := some []
      } = .value ⟨.ordinaryTransferInitialConditionsNotMet, none, some { year := 2026, month := 1, day := 29 },
                  some false, some true, some false, none, []⟩) ∧
    (evalArt270s1CallOffStock {
        arrivalDate := { year := 2026, month := 1, day := 15 }, asOfDate := { year := 2026, month := 10, day := 1 },
        direction := .outboundFromRoToOtherEuMs,
        isBusinessAssetMovedBetweenDifferentEuMs := some true, existingCallOffAgreement := some true,
        supplierHasNoSeatOrFeInDestMs := some true, intendedBuyerDestVatRegisteredAndKnownAtDispatch := some true,
        initialIntendedBuyerId := some 1, recordedInRegisterAndD390Art321_6_325 := some true,
        events := some [
          { eventDate := { year := 2026, month := 4, day := 1 }, kind := .buyerReplacement,
            targetBuyerId := some 2, recordedInRegisterArt321_6 := some true,
            replacementQualifiesArt270_1_2 := some true },
          { eventDate := { year := 2026, month := 9, day := 10 }, kind := .supplyToBuyer, targetBuyerId := some 2 }
        ]
      } = .value ⟨.supplyAndIcaToIntendedBuyerArt270_1_3, some { year := 2027, month := 1, day := 15 },
                  some { year := 2026, month := 9, day := 10 }, some false, some true, some false, some 2, []⟩) ∧
    (evalArt270s1CallOffStock {
        arrivalDate := { year := 2026, month := 1, day := 15 }, asOfDate := { year := 2027, month := 2, day := 1 },
        direction := .inboundFromOtherEuMsToRo,
        isBusinessAssetMovedBetweenDifferentEuMs := some true, existingCallOffAgreement := some true,
        supplierHasNoSeatOrFeInDestMs := some true, intendedBuyerDestVatRegisteredAndKnownAtDispatch := some true,
        initialIntendedBuyerId := some 1, recordedInRegisterAndD390Art321_6_325 := some true,
        events := some []
      } = .value ⟨.deemedTransferTwelveMonthExpiryArt270_1_4, some { year := 2027, month := 1, day := 15 },
                  some { year := 2027, month := 1, day := 16 }, some false, some false, some true, some 1, []⟩) ∧
    (evalArt270s1CallOffStock {
        arrivalDate := { year := 2026, month := 1, day := 15 }, asOfDate := { year := 2026, month := 10, day := 1 },
        direction := .outboundFromRoToOtherEuMs,
        isBusinessAssetMovedBetweenDifferentEuMs := some true, existingCallOffAgreement := some true,
        supplierHasNoSeatOrFeInDestMs := some true, intendedBuyerDestVatRegisteredAndKnownAtDispatch := some true,
        initialIntendedBuyerId := some 1, recordedInRegisterAndD390Art321_6_325 := some true,
        events := some [{ eventDate := { year := 2026, month := 5, day := 1 }, kind := .returnOfGoods,
                          returnedToOriginMs := some true, recordedInRegisterArt321_6 := some true }]
      } = .value ⟨.returnedToOriginNoTransferArt270_1_5, some { year := 2027, month := 1, day := 15 },
                  some { year := 2026, month := 5, day := 1 }, some false, some false, some false, some 1, []⟩) ∧
    (evalArt270s1CallOffStock {
        arrivalDate := { year := 2026, month := 1, day := 15 }, asOfDate := { year := 2026, month := 10, day := 1 },
        direction := .outboundFromRoToOtherEuMs,
        isBusinessAssetMovedBetweenDifferentEuMs := some true, existingCallOffAgreement := some true,
        supplierHasNoSeatOrFeInDestMs := some true, intendedBuyerDestVatRegisteredAndKnownAtDispatch := some true,
        initialIntendedBuyerId := some 1, recordedInRegisterAndD390Art321_6_325 := some true,
        events := some [{ eventDate := { year := 2026, month := 6, day := 10 }, kind := .supplyToBuyer, targetBuyerId := some 99 }]
      } = .value ⟨.deemedTransferBeforeSupplyToOtherBuyerArt270_1_8, some { year := 2027, month := 1, day := 15 },
                  some { year := 2026, month := 6, day := 10 }, some true, some true, some false, some 1, []⟩) ∧
    (evalArt270s1CallOffStock {
        arrivalDate := { year := 2026, month := 1, day := 15 }, asOfDate := { year := 2026, month := 10, day := 1 },
        direction := .outboundFromRoToOtherEuMs,
        isBusinessAssetMovedBetweenDifferentEuMs := some true, existingCallOffAgreement := some true,
        supplierHasNoSeatOrFeInDestMs := some true, intendedBuyerDestVatRegisteredAndKnownAtDispatch := some true,
        initialIntendedBuyerId := some 1, recordedInRegisterAndD390Art321_6_325 := some true,
        events := some [{ eventDate := { year := 2026, month := 6, day := 10 }, kind := .reroutedToOtherCountryArt270_1_9 }]
      } = .value ⟨.deemedTransferBeforeReroutingArt270_1_9, some { year := 2027, month := 1, day := 15 },
                  some { year := 2026, month := 6, day := 10 }, some true, some true, some false, some 1, []⟩) ∧
    (evalArt270s1CallOffStock {
        arrivalDate := { year := 2026, month := 1, day := 15 }, asOfDate := { year := 2026, month := 10, day := 1 },
        direction := .outboundFromRoToOtherEuMs,
        isBusinessAssetMovedBetweenDifferentEuMs := some true, existingCallOffAgreement := some true,
        supplierHasNoSeatOrFeInDestMs := some true, intendedBuyerDestVatRegisteredAndKnownAtDispatch := some true,
        initialIntendedBuyerId := some 1, recordedInRegisterAndD390Art321_6_325 := some true,
        events := some [{ eventDate := { year := 2026, month := 8, day := 20 }, kind := .theftArt270_1_10 }]
      } = .value ⟨.deemedTransferDestructionLossOrTheftArt270_1_10, some { year := 2027, month := 1, day := 15 },
                  some { year := 2026, month := 8, day := 20 }, some false, some true, some false, some 1, []⟩) ∧
    -- 8. Art. 270(12)(h) planned >24m (departure) vs planned ≤24m & actual 41m: cessation after cutoff+1 conflicts, cutoff+1 passes!
    (evalArt270IntraEuSupplyTransferAndNonTransfer {
        departureDate := { year := 2026, month := 1, day := 10 },
        mode := .ownBusinessGoodsMovementArt270_10To13,
        originAndDestinationDifferentEuMs := some true,
        transportedByQualifyingParty := some true,
        isTangibleMovableBusinessAssetFromRo := some true,
        nonTransferGround := some .temporaryUseMax24MonthsFullCustomsRelief270_12h,
        qualifiesForFullCustomsReliefTempAdmission270_12h := some true,
        plannedTemporaryUseMonths270_12h := some 25,
        temporaryUseMonths270_12h := some 25
      } = .value ⟨.deemedIntraEuTransferAtDepartureArt270_10_11, some true, some { year := 2026, month := 1, day := 10 }, []⟩) ∧
    (evalArt270IntraEuSupplyTransferAndNonTransfer {
        departureDate := { year := 2026, month := 1, day := 10 },
        mode := .ownBusinessGoodsMovementArt270_10To13,
        originAndDestinationDifferentEuMs := some true,
        transportedByQualifyingParty := some true,
        isTangibleMovableBusinessAssetFromRo := some true,
        nonTransferGround := some .temporaryUseMax24MonthsFullCustomsRelief270_12h,
        qualifiesForFullCustomsReliefTempAdmission270_12h := some true,
        plannedTemporaryUseMonths270_12h := some 12,
        temporaryUseMonths270_12h := some 41,
        nonTransferConditionCeasedOn := some { year := 2029, month := 6, day := 1 }
      } = .value ⟨.conflictingMovementFacts, none, none, []⟩) ∧
    (evalArt270IntraEuSupplyTransferAndNonTransfer {
        departureDate := { year := 2026, month := 1, day := 10 },
        mode := .ownBusinessGoodsMovementArt270_10To13,
        originAndDestinationDifferentEuMs := some true,
        transportedByQualifyingParty := some true,
        isTangibleMovableBusinessAssetFromRo := some true,
        nonTransferGround := some .temporaryUseMax24MonthsFullCustomsRelief270_12h,
        qualifiesForFullCustomsReliefTempAdmission270_12h := some true,
        plannedTemporaryUseMonths270_12h := some 12,
        temporaryUseMonths270_12h := some 41,
        nonTransferConditionCeasedOn := some { year := 2028, month := 1, day := 11 }
      } = .value ⟨.deemedTransferOnConditionCessationArt270_13, some true, some { year := 2028, month := 1, day := 11 }, []⟩) ∧
    -- 9. Art. 270^1 omitted events returns missingCallOffEvidence; non-cross-border movement returns notIntraEuMovementNoTransferArt270_1_2!
    (evalArt270s1CallOffStock {
        arrivalDate := { year := 2026, month := 1, day := 15 }, asOfDate := { year := 2026, month := 10, day := 1 },
        direction := .outboundFromRoToOtherEuMs,
        isBusinessAssetMovedBetweenDifferentEuMs := some true, existingCallOffAgreement := some true,
        supplierHasNoSeatOrFeInDestMs := some true, intendedBuyerDestVatRegisteredAndKnownAtDispatch := some true,
        initialIntendedBuyerId := some 1, recordedInRegisterAndD390Art321_6_325 := some true,
        events := none
      } = .value ⟨.missingCallOffEvidence, some { year := 2027, month := 1, day := 15 }, none, none, none, none, some 1,
                  [.inputFact "f_events" []]⟩) ∧
    (evalArt270s1CallOffStock {
        dispatchDate := some { year := 2026, month := 1, day := 29 },
        arrivalDate := { year := 2026, month := 2, day := 2 }, asOfDate := { year := 2026, month := 10, day := 1 },
        direction := .outboundFromRoToOtherEuMs,
        isBusinessAssetMovedBetweenDifferentEuMs := some false, existingCallOffAgreement := some true,
        supplierHasNoSeatOrFeInDestMs := some true, intendedBuyerDestVatRegisteredAndKnownAtDispatch := some true,
        initialIntendedBuyerId := some 1, recordedInRegisterAndD390Art321_6_325 := some true,
        events := some []
      } = .value ⟨.notIntraEuMovementNoTransferArt270_1_2, none, none, some false, some false, some false, none, []⟩) := by
  decide +kernel

example :
    (match evalArt270s1CallOffStock {
        arrivalDate := { year := 2026, month := 1, day := 15 }, asOfDate := { year := 2026, month := 10, day := 1 },
        direction := .outboundFromRoToOtherEuMs,
        isBusinessAssetMovedBetweenDifferentEuMs := some true, existingCallOffAgreement := some true,
        supplierHasNoSeatOrFeInDestMs := some true, intendedBuyerDestVatRegisteredAndKnownAtDispatch := some true,
        initialIntendedBuyerId := some 1, recordedInRegisterAndD390Art321_6_325 := some true,
        events := some [{ eventDate := { year := 2026, month := 5, day := 1 }, kind := .returnOfGoods,
                          returnedToOriginMs := some true, recordedInRegisterArt321_6 := none }]
      } with
     | .value r => r.missingFacts == [.inputFact "f_events_recorded_in_register_art321_6" [0]]
     | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art269_270s1
