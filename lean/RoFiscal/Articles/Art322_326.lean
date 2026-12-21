-- ABOUTME: Verified formalization of Fiscal Code Articles 322, 324 and 326 (Title VII VAT fiscal period, special return D301, cash-accounting notifications/register and VAT payment).
-- ABOUTME: Covers Art. 322(2)-(8) turnover/ICA switch/reversion and HG pct. 103, Art. 324(1)-(2),(4)-(16) filings/cash-accounting register and HG pct. 104, Art. 326(1)-(3),(5)-(6) payments and HG pct. 91/106 with CPF Arts. 75 & 155(2) deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Vat
import RoFiscal.Parameters.ExchangeRates

namespace RoFiscal.Articles.Art322_326

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge
  (isNonWorkingDay evalNextWorkingDayVerdict evalPrevWorkingDayVerdict roHolidaysFullSpan
   holidayTableMinDay holidayTableMaxDay)

/-! ## 1. Provenance & Statutory Constants (Pinned 10 Dec 2026 Snapshot) -/

/-- EUR 100,000 VAT quarterly fiscal period ceiling (`Art. 322(2)`, converted at 31 Dec prior year BNR rate per `HG pct. 103(2)`). -/
private def ceilingEurArt322 : Rat := 100000

/-- 300,000 lei statutory ceiling for annual Art. 324(4)-(5) notifications (strict `< 300,000 lei`, pinned 10 Dec 2026 text). -/
private def ceilingLeiArt324Annual : Rat := 300000

/-- Cash-accounting ceiling of `Art. 282(3)` in lei on a day, read from its dated schedule:
    `4,500,000 lei` before 1 March 2026, `5,000,000 lei` until 31 December 2026 (`Art. 282(3)(a)`),
    `5,500,000 lei` from 1 January 2027 (`Art. 282(3)(b)`). The callers block a day before coverage. -/
private def cashAccountingCeilingForDay (d : Day) : Rat :=
  ((RoFiscal.Parameters.Vat.cashAccountingVatCeiling.stepOn d).value : Rat) / 100

/-- Prior calendar year's cash-accounting ceiling (`Art. 282(3)` / `Art. 324(12)`):
    the scheduled ceiling on the last day of that year. -/
private def cashAccountingCeilingForYear (year : Nat) : Rat :=
  cashAccountingCeilingForDay (ymd (year : Int) 12 31)

/-- Why a year outside the stored years has no answer: before coverage before the first stored day, and
    the blocker of the working-day calendar after its last year. `none` for a covered year. -/
private def yearOutsideCoverage (year : Nat) : Option Blocker :=
  if ymd (year : Int) 12 31 < holidayTableMinDay then some (.beforeCoverage holidayTableMinDay)
  else if holidayTableMaxDay < ymd (year : Int) 1 1 then some (.missing [.historicalText 139 1])
  else none

/-! ## 2. Calendar & CPF Arts. 75 / 155(2) Deadline Helpers -/

/-- Year and month obtained by advancing `(year, month)` by `offset` months (`1 ≤ month ≤ 12`). -/
private def addMonthsYM (year month offset : Nat) : Nat × Nat :=
  let total := (month - 1) + offset
  (year + total / 12, total % 12 + 1)

/-- Previous calendar month of `(year, month)` (`1 ≤ month ≤ 12`, `year ≥ 1`). -/
private def prevMonthYM (year month : Nat) : Nat × Nat :=
  if month == 1 then (year - 1, 12) else (year, month - 1)

/-- Maps a 25 December statutory date within 2025-2032 to 21 December for `CPF Art. 155(2)` backward rollover. -/
private def dec25PullbackTarget? (d : Day) : Option Day :=
  if d == ymd 2025 12 25 then some (ymd 2025 12 21)
  else if d == ymd 2026 12 25 then some (ymd 2026 12 21)
  else if d == ymd 2027 12 25 then some (ymd 2027 12 21)
  else if d == ymd 2028 12 25 then some (ymd 2028 12 21)
  else if d == ymd 2029 12 25 then some (ymd 2029 12 21)
  else if d == ymd 2030 12 25 then some (ymd 2030 12 21)
  else if d == ymd 2031 12 25 then some (ymd 2031 12 21)
  else if d == ymd 2032 12 25 then some (ymd 2032 12 21)
  else none

/-- Mandatory central ANAF tax filing/payment deadline (`CPF Art. 75` + `CPF Art. 155(2)`):
    a 25 December statutory deadline moves BACKWARD to 21 December (or last preceding working day);
    all other dates roll forward via `evalNextWorkingDayVerdict` within `[2025-01-01, 2032-12-31]`. -/
private def centralMandatoryDueDay (d : Day) : Verdict Day :=
  match dec25PullbackTarget? d with
  | some dec21 => evalPrevWorkingDayVerdict dec21
  | none => evalNextWorkingDayVerdict d

/-- Statutory 25th of the month following `(year, month)` and its CPF Art. 75 / Art. 155(2) effective working day. -/
private def nextMonth25thDeadlines (year month : Nat) : Verdict (Day × Day) :=
  if month < 1 || 12 < month then
    .blocked (.conflict 32201 32201)
  else
    let (ny, nm) := addMonthsYM year month 1
    let stat := ymd (ny : Int) nm 25
    Core.Verdict.bind (centralMandatoryDueDay stat) fun eff => .value (stat, eff)

/-- Structurally terminating working-day stepper counting `n` working days strictly after `d`. -/
private def addWorkingDaysAux : Nat → Nat → Day → List Day → Day
  | 0, _, d, _ => d
  | _, 0, d, _ => d
  | fuel + 1, rem, d, holidays =>
      let nextD := d + 1
      if isNonWorkingDay nextD holidays then
        addWorkingDaysAux fuel rem nextD holidays
      else
        addWorkingDaysAux fuel (rem - 1) nextD holidays

/-- Computes the `n`-th Romanian working day strictly after `d`, guarded by `[2025-01-01, 2032-12-31]`. -/
private def addWorkingDaysVerdict (d : Day) (n : Nat) (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  if d < holidayTableMinDay || holidayTableMaxDay < d then
    .blocked (.missing [.historicalText 139 1])
  else
    let res := addWorkingDaysAux (2 * holidays.length + 7 * n + 14) n d holidays
    if holidayTableMaxDay < res then
      .blocked (.missing [.historicalText 139 1])
    else
      .value res

/-! ## 3. Rule 1 — VAT Fiscal Period & Art. 322(6) Jan 25 Declaration (`Art. 322(2)-(6)`, `HG pct. 103(1)-(3)`) -/

/-- Breakdown of operations for `Art. 322(2)` statutory turnover (`HG pct. 103(2)-(3)`):
    - Included: `taxableSuppliesLei`, `exemptWithDeductionSuppliesLei`, `foreignPlaceArt275_278WithDeductionLei`,
      `regularizationsNetLei` (may be positive or negative, provided included total ≥ 0).
    - Excluded (kept visible for audit, never added to the ceiling base):
      `exemptWithoutDeductionLei`, `informativeFieldsExcludedHg103_2Lei`, `nonRegisteredPeriodSuppliesExcludedHg103_3Lei`. -/
structure Art322TurnoverBreakdown where
  taxableSuppliesLei : Rat
  exemptWithDeductionSuppliesLei : Rat := 0
  foreignPlaceArt275_278WithDeductionLei : Rat := 0
  regularizationsNetLei : Rat := 0
  exemptWithoutDeductionLei : Rat := 0
  informativeFieldsExcludedHg103_2Lei : Rat := 0
  nonRegisteredPeriodSuppliesExcludedHg103_3Lei : Rat := 0
deriving DecidableEq, Repr

/-- Scenario selector for `Art. 322(2)-(6)` & `HG pct. 103(1)`. -/
inductive Art322PeriodScenario where
  | existingRegisteredAnnualArt322_2
      (priorYearTurnover : Art322TurnoverBreakdown)
      (hadPriorYearRomanianTaxableIca : Option Bool)
      (requestingArt316DeregistrationForArt310 : Option Bool)
  | midYearNewRegistrantArt322_3
      (registrationMonth : Nat)
      (estimatedRemainingTurnoverLei : Rat)
      (registeredExOfficioArt316_10 : Bool)
  | midYearSmallEnterpriseRegistrationArt322_4
      (activeCalendarMonthsBeforeReg : Nat)
      (actualTurnoverBeforeRegLei : Rat)
      (hadPreRegistrationIcaInRegYear : Option Bool)
  | yearAfterMidYearRegistrationArt322_5
      (activeMonthsInRegYear : Nat)
      (actualRegYearTurnover : Art322TurnoverBreakdown)
      (hadRegYearRomanianTaxableIca : Option Bool)
      (requestingArt316DeregistrationForArt310 : Option Bool)
deriving DecidableEq, Repr

/-- Resulting VAT fiscal period frequency (`Art. 322(1)-(5)`). -/
inductive Art322VatFrequency where
  | monthly
  | quarterly
deriving DecidableEq, Repr

/-- Result of `evalArt322VatFiscalPeriodAndDeclarations`. -/
structure Art322PeriodResult where
  assessedYear : Nat
  frequency : Art322VatFrequency
  relevantTurnoverLei : Rat
  applicableCeilingLei : Option Rat
  turnoverWithinCeiling : Option Bool
  declarationAtRegistrationRequired : Bool
  jan25DeclarationRequired : Bool
  jan25StatutoryDeadlineDay : Option Day
  jan25EffectiveDeadlineDay : Option Day
  priorYearTurnoverToDeclareLei : Option Rat
  mustStatePriorYearTurnover : Bool
  mustStateNoPriorYearIca : Bool
  deregistrationExceptionArt322_6Applied : Bool
deriving DecidableEq, Repr

private def validateAndSumTurnover322 (b : Art322TurnoverBreakdown) : Verdict Rat :=
  if b.taxableSuppliesLei < 0 || b.exemptWithDeductionSuppliesLei < 0 ||
     b.foreignPlaceArt275_278WithDeductionLei < 0 || b.exemptWithoutDeductionLei < 0 ||
     b.informativeFieldsExcludedHg103_2Lei < 0 || b.nonRegisteredPeriodSuppliesExcludedHg103_3Lei < 0 then
    .blocked (.conflict 32202 32202)
  else
    let tot := b.taxableSuppliesLei + b.exemptWithDeductionSuppliesLei +
               b.foreignPlaceArt275_278WithDeductionLei + b.regularizationsNetLei
    if tot < 0 then .blocked (.conflict 32202 32202) else .value tot

/-- Evaluates VAT fiscal period eligibility and declaration duties under `Art. 322(2)-(6)` & `HG pct. 103(1)-(3)`:
    - Computes the EUR 100,000 ceiling at the 31 Dec prior-year BNR exchange rate (`HG pct. 103(2)`).
    - Filters statutory turnover components (`HG pct. 103(2)-(3)`), prorates ceilings for mid-year new registrants (`322(3)`),
      annualizes actual turnover for mid-year SMEs (`322(4)`) and post-registration years (`322(5)`), and enforces
      monthly reporting on ex officio `Art. 316(10)` registration (`HG pct. 103(1)`).
    - Determines the `Art. 322(6)` 25 January declaration of mentions (statutory & CPF Art. 75 effective date,
      required prior-turnover & no-ICA statements, and the `Art. 316 -> Art. 310` deregistration exception). -/
def evalArt322VatFiscalPeriodAndDeclarations
    (assessedYear : Nat)
    (bnrRateDec31PriorYear : Option Rat)
    (scenario : Art322PeriodScenario) :
    Verdict Art322PeriodResult :=
  if let some blocker := yearOutsideCoverage assessedYear then
    .blocked blocker
  else
    -- `HG pct. 103(2)`: the published rate of 31 December of the previous year decides. The rate the user
    -- gives stands in only where the bank has not published one; without either, the schedule's blocker.
    let published := RoFiscal.Parameters.ExchangeRates.bnrYearEndEurRate
    let yearEnd : Day := ymd ((assessedYear : Int) - 1) 12 31
    let rateOpt : Option Rat :=
      match published.on yearEnd with
      | .inForce ron4 _ => some ((ron4 : Rat) / 10000)
      | _ => bnrRateDec31PriorYear
    -- An ICA under (2), (4) or (5) need not be taxable in Romania. Only (7) adds that test.
    let period (turnover : Rat) (months : Nat) (monthlyOverride : Option Bool) (icaFactOpt : Option FactKey)
        (atRegistration annualDeclaration : Bool) (dereg : Option Bool) (deregFactOpt : Option FactKey)
        (priorActual : Option Rat) : Verdict Art322PeriodResult :=
      let ceiling := rateOpt.map fun rate => ceilingEurArt322 * rate * months / 12
      let within := ceiling.map fun limit => decide (turnover ≤ limit)
      if rateOpt.any (· ≤ 0) then .blocked (.conflict 32202 32202)
      else if monthlyOverride != some true && within.isNone then
        Core.Verdict.bind (published.eval yearEnd) fun _ => .blocked (.missing [.bnrFixingCloseFiscalYear])
      else if within == some true && monthlyOverride.isNone then
        .blocked (.missing (icaFactOpt.toList))
      else
        let quarterly := within == some true && monthlyOverride == some false
        let jan := quarterly && annualDeclaration
        if jan && dereg.isNone then
          .blocked (.missing (deregFactOpt.toList))
        else
          let waived := jan && dereg == some true
          let required := jan && !waived
          let stat := ymd (assessedYear : Int) 1 25
          let due := if required then Core.Verdict.bind (centralMandatoryDueDay stat) fun day => .value (some day)
                     else .value none
          Core.Verdict.bind due fun effective =>
            .value {
              assessedYear, relevantTurnoverLei := turnover
              applicableCeilingLei := ceiling, turnoverWithinCeiling := within
              frequency := if quarterly then .quarterly else .monthly
              declarationAtRegistrationRequired := atRegistration
              jan25DeclarationRequired := required
              jan25StatutoryDeadlineDay := if required then some stat else none
              jan25EffectiveDeadlineDay := effective
              priorYearTurnoverToDeclareLei := if required then priorActual else none
              mustStatePriorYearTurnover := required, mustStateNoPriorYearIca := required
              deregistrationExceptionArt322_6Applied := waived
            }
    match scenario with
    | .existingRegisteredAnnualArt322_2 breakdown ica dereg =>
        Core.Verdict.bind (validateAndSumTurnover322 breakdown) fun turnover =>
          period turnover 12 ica
            (some (.inputFact "scenario_existing_registered_annual_art322_2_had_prior_year_romanian_taxable_ica" []))
            false true dereg
            (some (.inputFact "scenario_existing_registered_annual_art322_2_requesting_art316_deregistration_for_art310" []))
            (some turnover)
    | .midYearNewRegistrantArt322_3 regMonth estTurnover exOfficio =>
        if regMonth < 1 || 12 < regMonth || estTurnover < 0 then .blocked (.conflict 32203 32203)
        else
          -- HG 103(1) overrides the ceiling comparison for the year of ex officio registration.
          period estTurnover (13 - regMonth) (some exOfficio) none (!exOfficio) false none none none
    | .midYearSmallEnterpriseRegistrationArt322_4 activeMonths actualTurnover ica =>
        if activeMonths < 1 || 12 < activeMonths || actualTurnover < 0 then .blocked (.conflict 32204 32204)
        else period (actualTurnover * 12 / activeMonths) 12 ica
          (some (.inputFact "scenario_mid_year_small_enterprise_registration_art322_4_had_pre_registration_ica_in_reg_year" []))
          true false none none none
    | .yearAfterMidYearRegistrationArt322_5 activeMonths breakdown ica dereg =>
        if activeMonths < 1 || 12 < activeMonths then .blocked (.conflict 32205 32205)
        else
          Core.Verdict.bind (validateAndSumTurnover322 breakdown) fun actual =>
            period (actual * 12 / activeMonths) 12 ica
              (some (.inputFact "scenario_year_after_mid_year_registration_art322_5_had_reg_year_romanian_taxable_ica" []))
              false true dereg
              (some (.inputFact "scenario_year_after_mid_year_registration_art322_5_requesting_art316_deregistration_for_art310" []))
              (some actual)

/-! ## 4. Rule 2 — ICA Monthly Switch & Subsequent Reversion (`Art. 322(7)-(8)`) -/

/-- Optional evidence for evaluating `Art. 322(8)` reversion to quarterly reporting in `chargeYear + 2`. -/
structure Art322ReversionEvidence where
  hadIcaInFollowingYear : Option Bool
  followingYearTurnoverWithin100kEur : Option Bool
  requestingArt316DeregistrationForArt310 : Option Bool
deriving DecidableEq, Repr

/-- Status of the `Art. 322(8)` reversion to quarterly reporting in `chargeYear + 2`. -/
inductive Art322ReversionStatus where
  | notEvaluatedNotSupplied
  | notApplicableNoSwitch
  | revertsToQuarterlyWithJan25Filing
      (reversionYear : Nat)
      (jan25StatutoryDay : Day)
      (jan25EffectiveDay : Day)
  | revertsToQuarterlyExemptDeregisteringArt310
      (reversionYear : Nat)
  | remainsMonthlyDueToFollowingYearIcaOrTurnover
      (reversionYear : Nat)
deriving DecidableEq, Repr

/-- Result of `evalArt322IcaMonthlySwitchAndReversion`. -/
structure Art322IcaSwitchResult where
  switchTriggered : Bool
  effectiveMonthlyStartYear : Option Nat
  effectiveMonthlyStartMonth : Option Nat
  distinctTwoMonthPeriodRequired : Bool
  distinctTwoMonthReturnStatutoryDueDay : Option Day
  distinctTwoMonthReturnEffectiveDueDay : Option Day
  fiveWorkingDayNoticeDeadline : Option Day
  mandatoryMonthlyThroughEndOfYear : Option Nat
  reversionStatus : Art322ReversionStatus
deriving DecidableEq, Repr

/-- Evaluates `Art. 322(7)-(8)`:
    - Verifies quarterly VAT period status and Romanian ICA taxability before triggering a switch.
    - Handles all three quarter positions (month 1, month 2 with distinct 2-month D300 period and CPF Art. 75/155(2) due date, month 3 -> next quarter).
    - Computes the exact 5-working-day notification deadline from month-end using `roHolidaysFullSpan`.
    - Certifies the mandatory monthly lock through `chargeYear + 1` and evaluates quarterly reversion in `chargeYear + 2`
      with the `Art. 322(6)` 25 January filing (and Art. 310 deregistration exception). -/
def evalArt322IcaMonthlySwitchAndReversion
    (currentPeriod : Art322VatFrequency)
    (chargeYear chargeMonth : Nat)
    (icaTaxableInRomania : Option Bool)
    (reversionEvidence : Option Art322ReversionEvidence) :
    Verdict Art322IcaSwitchResult :=
  if let some blocker := yearOutsideCoverage chargeYear then
    .blocked blocker
  else if chargeMonth < 1 || 12 < chargeMonth then
    .blocked (.conflict 32207 32207)
  else
    match currentPeriod with
    | .monthly =>
        .value {
          switchTriggered := false
          effectiveMonthlyStartYear := none
          effectiveMonthlyStartMonth := none
          distinctTwoMonthPeriodRequired := false
          distinctTwoMonthReturnStatutoryDueDay := none
          distinctTwoMonthReturnEffectiveDueDay := none
          fiveWorkingDayNoticeDeadline := none
          mandatoryMonthlyThroughEndOfYear := none
          reversionStatus := .notApplicableNoSwitch
        }
    | .quarterly =>
        match icaTaxableInRomania with
        | none => .blocked (.missing [.inputFact "ica_taxable_in_romania" []])
        | some false =>
            .value {
              switchTriggered := false
              effectiveMonthlyStartYear := none
              effectiveMonthlyStartMonth := none
              distinctTwoMonthPeriodRequired := false
              distinctTwoMonthReturnStatutoryDueDay := none
              distinctTwoMonthReturnEffectiveDueDay := none
              fiveWorkingDayNoticeDeadline := none
              mandatoryMonthlyThroughEndOfYear := none
              reversionStatus := .notApplicableNoSwitch
            }
        | some true =>
            let posInQuarter : Nat := (chargeMonth - 1) % 3 + 1
            let monthEnd : Day := ymd (chargeYear : Int) chargeMonth (daysInMonth (chargeYear : Int) chargeMonth)
            Core.Verdict.bind (addWorkingDaysVerdict monthEnd 5) fun notice5WD =>
              let (effY, effM, isTwoMonth) : Nat × Nat × Bool :=
                if posInQuarter == 1 then (chargeYear, chargeMonth, false)
                else if posInQuarter == 2 then
                  let (ny, nm) := addMonthsYM chargeYear chargeMonth 1
                  (ny, nm, true)
                else
                  let (ny, nm) := addMonthsYM chargeYear chargeMonth 1
                  (ny, nm, false)
              let twoMonthDueV : Verdict (Option (Day × Day)) :=
                if isTwoMonth then
                  Core.Verdict.bind (nextMonth25thDeadlines chargeYear chargeMonth) fun pair => .value (some pair)
                else
                  .value none
              Core.Verdict.bind twoMonthDueV fun twoMonthDueOpt =>
                let revYear := chargeYear + 2
                let revStatusV : Verdict Art322ReversionStatus :=
                  match reversionEvidence with
                  | none => .value .notEvaluatedNotSupplied
                  | some rev =>
                      match rev.hadIcaInFollowingYear, rev.followingYearTurnoverWithin100kEur with
                      | some true, _ | _, some false =>
                          .value (.remainsMonthlyDueToFollowingYearIcaOrTurnover revYear)
                      | none, _ | _, none =>
                          let miss : List FactKey :=
                            (if rev.hadIcaInFollowingYear.isNone then [.inputFact "reversion_evidence_had_ica_in_following_year" []] else []) ++
                            (if rev.followingYearTurnoverWithin100kEur.isNone then [.inputFact "reversion_evidence_following_year_turnover_within100k_eur" []] else [])
                          .blocked (.missing miss)
                      | some false, some true =>
                          match rev.requestingArt316DeregistrationForArt310 with
                          | none => .blocked (.missing [.inputFact "reversion_evidence_requesting_art316_deregistration_for_art310" []])
                          | some true => .value (.revertsToQuarterlyExemptDeregisteringArt310 revYear)
                          | some false =>
                              let statJan25 := ymd (revYear : Int) 1 25
                              Core.Verdict.bind (centralMandatoryDueDay statJan25) fun effJan25 =>
                                .value (.revertsToQuarterlyWithJan25Filing revYear statJan25 effJan25)
                Core.Verdict.bind revStatusV fun revStatus =>
                  .value {
                    switchTriggered := true
                    effectiveMonthlyStartYear := some effY
                    effectiveMonthlyStartMonth := some effM
                    distinctTwoMonthPeriodRequired := isTwoMonth
                    distinctTwoMonthReturnStatutoryDueDay := twoMonthDueOpt.map (·.1)
                    distinctTwoMonthReturnEffectiveDueDay := twoMonthDueOpt.map (·.2)
                    fiveWorkingDayNoticeDeadline := some notice5WD
                    mandatoryMonthlyThroughEndOfYear := some (chargeYear + 1)
                    reversionStatus := revStatus
                  }

/-! ## 5. Rule 3 — Special VAT Return D301 & Other Art. 324 Declarations (`Art. 324(1)-(2), (4)-(11)`, `HG pct. 104`) -/

/-- Category of operation for the `Art. 324(1)-(2)` special VAT return (D301). -/
inductive Art324SpecialReturnCategory where
  | art324_1_a_icaOtherByArt317 (isRegisteredArt317 : Option Bool) (isNonNewVehicleSubjectToRoVat : Bool)
      (isTaxablePerson : Option Bool)
  | art324_1_b_newMeansOfTransportIca
  | art324_1_c_exciseProductsIca (isTaxableOrNonTaxableLegalPerson : Option Bool)
  | art324_1_d_art307_2_to_4_or_6
  | art324_1_e_art307_5 (isImportOrIca : Option Bool)
deriving DecidableEq, Repr

/-- Scenario selector covering `Art. 324(1)-(2)` and `Art. 324(4)-(11)`. -/
inductive Art324FilingScenario where
  | specialReturnD301Art324_1_2
      (registeredOrRequiredArt316 : Option Bool)
      (chargeableOperationInPeriod : Bool)
      (chargeYear chargeMonth : Nat)
      (category : Art324SpecialReturnCategory)
      (registeredArt316ForVehicle : Option Bool)
  | annualBelow300kNotificationArt324_4_5
      (referenceYear : Nat)
      (registeredArt316OnDec31RefYear : Option Bool)
      (turnoverArt310_2Lei : Rat)
      (intlRoadPassengerTicketRevenueLei : Rat := 0)
      (hadReportableDomesticOperationsHg104_3 : Option Bool)
  | internationalRoadTransportArt324_6
      (referenceYear : Nat)
      (registeredArt316 : Option Bool)
      (hadDeparturesFromRomania : Option Bool)
  | specialImportDeclarationArt324_7
      (holdsOtherMsSingleAuthForSimplifiedCustoms : Bool)
      (vatImportWithoutCustomsDeclarationObligation : Bool)
      (art285ChargeabilityDay : Day)
  | nonRegisteringAssetTransferArt324_8
      (registeredArt316 : Option Bool)
      (willRegisterArt316FromTransfer : Option Bool)
      (transferYear transferMonth : Nat)
      (hasSupplyOrAdjustmentVat : Bool)
  | postCancellationAdjustmentArt324_9
      (cancelledUnderArt316_11_g : Option Bool)
      (eventYear eventMonth : Nat)
      (hasOmittedAdjustmentOrRegularization : Bool)
  | cancelledCodeCollectedVatArt324_10
      (cancelledUnderArt316_11_a_to_e_or_h : Option Bool)
      (chargeYear chargeMonth : Nat)
      (hasCurrentPeriodArt11_6_8SuppliesOrAcq : Bool)
      (hasPriorCashAccountingChargeableSupplies : Bool)
      (viaForcedExecutionHg104_2 : Bool := false)
  | post316_11_gCashAccountingCollectedVatArt324_11
      (cancelledUnderArt316_11_g : Option Bool)
      (appliedCashAccountingBeforeCancel : Option Bool)
      (chargeYear chargeMonth : Nat)
      (hasPriorCashAccountingChargeableSupplies : Bool)
deriving DecidableEq, Repr

/-- Filing form / authority category under `Art. 324`. -/
inductive Art324DeclarationKind where
  | noneNotRequired
  | suspendedAnnualNotificationOug115ArtLXII
  | specialVatReturnD301Anaf
  | writtenNotificationArt324_4RegisteredBelow300k
  | writtenNotificationArt324_5UnregisteredBelow300k
  | writtenNotificationArt324_6IntlRoadTransport
  | customsImportVatAndExciseDeclarationArt324_7
  | assetTransferRecipientDeclarationArt324_8
  | postCancellationAdjustmentDeclarationArt324_9
  | cancelledCodeCollectedVatDeclarationArt324_10
  | postCancellationCashAccountingDeclarationArt324_11
deriving DecidableEq, Repr

/-- Competent filing authority for an `Art. 324` declaration. -/
inductive Art324FilingAuthority where
  | anafCompetentTaxAuthority
  | customsAuthority
  | notApplicable
deriving DecidableEq, Repr

/-- Result of `evalArt324SpecialReturnAndEventFilings`. -/
structure Art324FilingResult where
  filingRequired : Bool
  declarationKind : Art324DeclarationKind
  filingAuthority : Art324FilingAuthority
  statutoryDeadlineDay : Option Day
  effectiveDeadlineDay : Option Day
  mustFileBeforeVehicleRegistration : Bool
  paymentShiftedToEnforcementOfficerOrBuyerHg104_2 : Bool
deriving DecidableEq, Repr

/-- OUG 115/2023 Art. LXII suspends (4)-(6) for filings due from 1 Jan 2024 through 31 Dec 2026.
    https://static.anaf.ro/static/10/Brasov/Brasov/oug_115_tva.pdf (p. 3). -/
private def annualFilingSuspended (refYear : Nat) : Bool :=
  2024 ≤ refYear + 1 && refYear + 1 ≤ 2026 -- statutory-date: OUG nr. 115/2023 Art. LXII (Art. 324(4)-(6))

private def noFiling : Verdict Art324FilingResult :=
  .value ⟨false, .noneNotRequired, .notApplicable, none, none, false, false⟩

private def suspendedFiling : Verdict Art324FilingResult :=
  .value ⟨false, .suspendedAnnualNotificationOug115ArtLXII, .notApplicable, none, none, false, false⟩

/-- The year whose law governs a filing: the year of the operation, of the event or of the chargeability,
    and for the annual notifications the year they are filed, the one after the reference year. -/
private def art324FilingYear : Art324FilingScenario → Nat
  | .specialReturnD301Art324_1_2 _ _ y _ _ _ | .nonRegisteringAssetTransferArt324_8 _ _ y _ _
  | .postCancellationAdjustmentArt324_9 _ y _ _ | .cancelledCodeCollectedVatArt324_10 _ y _ _ _ _
  | .post316_11_gCashAccountingCollectedVatArt324_11 _ _ y _ _ => y
  | .annualBelow300kNotificationArt324_4_5 refYear _ _ _ _ | .internationalRoadTransportArt324_6 refYear _ _ =>
      refYear + 1
  | .specialImportDeclarationArt324_7 _ _ chargeDay => (RoFiscal.Core.dayToYmd chargeDay).1.toNat

/-- Evaluates `Art. 324(1)-(2)` and `Art. 324(4)-(11)` + `HG pct. 104(2)-(5)` filing triggers and deadlines
    with `CPF Art. 75` and `CPF Art. 155(2)` (25 December -> 21 December / preceding working day). -/
def evalArt324SpecialReturnAndEventFilings (scenario : Art324FilingScenario) :
    Verdict Art324FilingResult :=
  if ymd (art324FilingYear scenario : Int) 12 31 < holidayTableMinDay then
    .blocked (.beforeCoverage holidayTableMinDay) else
  match scenario with
  | .specialReturnD301Art324_1_2 reg316Opt chargeable y m cat vehicleReg =>
      -- Art. 324(2) distinguishes actual registration from a duty to register.
      let vehicle := match cat with
        | .art324_1_b_newMeansOfTransportIca | .art324_1_a_icaOtherByArt317 _ true _ => true
        | _ => false
      let excluded := if vehicle && reg316Opt != some false then vehicleReg else reg316Opt
      if m < 1 || 12 < m then .blocked (.conflict 32402 32402)
      else if vehicle && vehicleReg == some true && reg316Opt == some false then
        .blocked (.conflict 32422 32422)
      else if !chargeable || excluded == some true then noFiling
      else
        let eligible : Verdict Bool :=
          match cat with
          | .art324_1_a_icaOtherByArt317 reg317 true _ =>
              -- The last sentence of (2) also covers non-taxable Art. 317 registrants owing VAT.
              match reg317 with
              | some b => .value b
              | none => .blocked (.missing [.inputFact "scenario_special_return_d301_art324_1_2_category_art324_1_a_ica_other_by_art317_is_registered_art317" []])
          | .art324_1_a_icaOtherByArt317 reg317 false taxable =>
              match reg317, taxable with
              | some false, _ | _, some false => .value false
              | some true, some true => .value true
              | _, _ =>
                  let miss : List FactKey :=
                    (if reg317.isNone then [.inputFact "scenario_special_return_d301_art324_1_2_category_art324_1_a_ica_other_by_art317_is_registered_art317" []] else []) ++
                    (if taxable.isNone then [.inputFact "scenario_special_return_d301_art324_1_2_category_art324_1_a_ica_other_by_art317_is_taxable_person" []] else [])
                  .blocked (.missing miss)
          | .art324_1_b_newMeansOfTransportIca | .art324_1_d_art307_2_to_4_or_6 => .value true
          | .art324_1_c_exciseProductsIca person =>
              match person with
              | none => .blocked (.missing [.inputFact "scenario_special_return_d301_art324_1_2_category_art324_1_c_excise_products_ica_is_taxable_or_non_taxable_legal_person" []])
              | some b => .value b
          | .art324_1_e_art307_5 impOrIca =>
              match impOrIca with
              | none => .blocked (.missing [.inputFact "scenario_special_return_d301_art324_1_2_category_art324_1_e_art307_5_is_import_or_ica" []])
              | some b => .value (!b)
        Core.Verdict.bind eligible fun req =>
          if !req then noFiling
          else if excluded.isNone then
            .blocked (.missing [if vehicle then .inputFact "scenario_special_return_d301_art324_1_2_registered_art316_for_vehicle" []
                                else .inputFact "scenario_special_return_d301_art324_1_2_registered_or_required_art316" []])
          else
            Core.Verdict.bind (nextMonth25thDeadlines y m) fun (stat, eff) =>
              .value ⟨true, .specialVatReturnD301Anaf, .anafCompetentTaxAuthority,
                some stat, some eff, vehicle, false⟩
  | .annualBelow300kNotificationArt324_4_5 refYear reg316Dec31Opt turnover ticketRev hadDomOpsOpt =>
      if turnover < 0 || ticketRev < 0 || ticketRev > turnover then .blocked (.conflict 32404 32404)
      else if annualFilingSuspended refYear then suspendedFiling
      else if hadDomOpsOpt == some false || turnover - ticketRev ≥ ceilingLeiArt324Annual then noFiling
      else
        match reg316Dec31Opt with
        | none => .blocked (.missing [.inputFact "scenario_annual_below300k_notification_art324_4_5_registered_art316_on_dec31_ref_year" []])
        | some registered =>
            if registered && turnover ≥ ceilingLeiArt324Annual then noFiling
            else if hadDomOpsOpt.isNone then
              .blocked (.missing [.inputFact "scenario_annual_below300k_notification_art324_4_5_had_reportable_domestic_operations_hg104_3" []])
            else
              let stat := ymd ((refYear + 1 : Nat) : Int) 2 25
              Core.Verdict.bind (centralMandatoryDueDay stat) fun eff =>
                let kind := if registered then Art324DeclarationKind.writtenNotificationArt324_4RegisteredBelow300k
                            else .writtenNotificationArt324_5UnregisteredBelow300k
                .value ⟨true, kind, .anafCompetentTaxAuthority, some stat, some eff, false, false⟩
  | .internationalRoadTransportArt324_6 refYear reg316Opt hadDepOpt =>
      if annualFilingSuspended refYear then suspendedFiling
      else
        match reg316Opt, hadDepOpt with
        | some false, _ | _, some false => noFiling
        | none, _ | _, none =>
            let miss : List FactKey :=
              (if reg316Opt.isNone then [.inputFact "scenario_international_road_transport_art324_6_registered_art316" []] else []) ++
              (if hadDepOpt.isNone then [.inputFact "scenario_international_road_transport_art324_6_had_departures_from_romania" []] else [])
            .blocked (.missing miss)
        | some true, some true =>
            let stat := ymd ((refYear + 1 : Nat) : Int) 2 25
            Core.Verdict.bind (centralMandatoryDueDay stat) fun eff =>
              .value ⟨true, .writtenNotificationArt324_6IntlRoadTransport, .anafCompetentTaxAuthority,
                some stat, some eff, false, false⟩
  | .specialImportDeclarationArt324_7 singleAuth noCustomsDecl chargeDay =>
      if !singleAuth && !noCustomsDecl then
        noFiling
      else
        -- This is a customs event on the Art. 285 tax point, not a periodic ANAF deadline.
        .value ⟨true, .customsImportVatAndExciseDeclarationArt324_7, .customsAuthority,
          some chargeDay, some chargeDay, false, false⟩
  | .nonRegisteringAssetTransferArt324_8 reg316Opt willRegOpt y m hasAdj =>
      if m < 1 || 12 < m then .blocked (.conflict 32402 32402)
      else if !hasAdj then noFiling
      else
        match reg316Opt, willRegOpt with
        | some true, _ | _, some true => noFiling
        | none, _ | _, none =>
            let miss : List FactKey :=
              (if reg316Opt.isNone then [.inputFact "scenario_non_registering_asset_transfer_art324_8_registered_art316" []] else []) ++
              (if willRegOpt.isNone then [.inputFact "scenario_non_registering_asset_transfer_art324_8_will_register_art316_from_transfer" []] else [])
            .blocked (.missing miss)
        | some false, some false =>
            Core.Verdict.bind (nextMonth25thDeadlines y m) fun (stat, eff) =>
              .value ⟨true, .assetTransferRecipientDeclarationArt324_8, .anafCompetentTaxAuthority,
                some stat, some eff, false, false⟩
  | .postCancellationAdjustmentArt324_9 cancGOpt y m hasAdj =>
      if m < 1 || 12 < m then .blocked (.conflict 32402 32402)
      else if !hasAdj then noFiling
      else
        match cancGOpt with
        | none => .blocked (.missing [.inputFact "scenario_post_cancellation_adjustment_art324_9_cancelled_under_art316_11_g" []])
        | some false => noFiling
        | some true =>
            Core.Verdict.bind (nextMonth25thDeadlines y m) fun (stat, eff) =>
              .value ⟨true, .postCancellationAdjustmentDeclarationArt324_9, .anafCompetentTaxAuthority,
                some stat, some eff, false, false⟩
  | .cancelledCodeCollectedVatArt324_10 cancAEHOpt y m hasCur hasCash forcedExec =>
      if m < 1 || 12 < m then .blocked (.conflict 32402 32402)
      else if !hasCur && !hasCash then noFiling
      else
        match cancAEHOpt with
        | none => .blocked (.missing [.inputFact "scenario_cancelled_code_collected_vat_art324_10_cancelled_under_art316_11_a_to_e_or_h" []])
        | some false => noFiling
        | some true =>
            Core.Verdict.bind (nextMonth25thDeadlines y m) fun (stat, eff) =>
              .value ⟨true, .cancelledCodeCollectedVatDeclarationArt324_10, .anafCompetentTaxAuthority,
                some stat, some eff, false, hasCur && forcedExec⟩
  | .post316_11_gCashAccountingCollectedVatArt324_11 cancGOpt appliedCashOpt y m hasCash =>
      if m < 1 || 12 < m then .blocked (.conflict 32402 32402)
      else if !hasCash then noFiling
      else
        match cancGOpt, appliedCashOpt with
        | some false, _ | _, some false => noFiling
        | none, _ | _, none =>
            let miss : List FactKey :=
              (if cancGOpt.isNone then [.inputFact "scenario_post316_11_g_cash_accounting_collected_vat_art324_11_cancelled_under_art316_11_g" []] else []) ++
              (if appliedCashOpt.isNone then [.inputFact "scenario_post316_11_g_cash_accounting_collected_vat_art324_11_applied_cash_accounting_before_cancel" []] else [])
            .blocked (.missing miss)
        | some true, some true =>
            Core.Verdict.bind (nextMonth25thDeadlines y m) fun (stat, eff) =>
              .value ⟨true, .postCancellationCashAccountingDeclarationArt324_11, .anafCompetentTaxAuthority,
                some stat, some eff, false, false⟩

/-! ## 6. Rule 4 — Cash-Accounting Notifications, Register & Error Corrections (`Art. 324(12)-(16)`) -/

/-- Scenario selector covering `Art. 324(12)-(16)`. -/
inductive Art324CashAccountingScenario where
  | optInExistingTaxpayerArt324_12
      (targetPeriodStartYear targetPeriodStartMonth : Nat)
      (appliedCashAccountingPriorYear : Bool)
      (priorYearTurnoverLei : Rat)
      (currentYearTurnoverToFilingLei : Rat)
      (notificationFiledDay : Option Day)
      (registerPublicationDay : Option Day := none)
      (filingPeriodMonths : Option Nat := none)
  | optInNewRegistrantAtRegistrationArt324_12
      (registrationDay : Day)
      (notificationFiledAtRegistration : Bool)
      (registerPublicationDay : Option Day := none)
      (priorYearTurnoverLei : Option Rat := none)
  | optInNewRegistrantLaterInRegYearArt324_12
      (targetPeriodStartYear targetPeriodStartMonth : Nat)
      (currentYearTurnoverToFilingLei : Rat)
      (notificationFiledDay : Option Day)
      (registerPublicationDay : Option Day := none)
      (filingPeriodMonths : Option Nat := none)
      (priorYearTurnoverLei : Option Rat := none)
  | ceilingBreachExitArt324_14
      (breachPeriodEndYear breachPeriodEndMonth : Nat)
      (currentYearTurnoverLei : Rat)
      (notificationFiledDay : Option Day)
      (exOfficioRemovalDecisionDay : Option Day := none)
      (followingPeriodMonths : Option Nat := none)
      (notificationNotFiled : Option Bool := none)
      (lateFilingPeriodEndDay : Option Day := none)
  | erroneousRegistrationCorrectionArt324_13
      (erroneousRegistrationDay : Day)
      (errorCorrectionRemovalDay : Day)
  | erroneousDeregistrationReinstatementArt324_15
      (erroneousRemovalDay : Day)
      (reinstatementDecisionDay : Day)
deriving DecidableEq, Repr

/-- Supplier interim / effective VAT regime under `Art. 324(12)-(16)`. -/
inductive Art324SupplierRegime where
  | cashAccountingArt282_3_8
  | generalRuleArt282_1_2
  | generalRuleWithCashAccountingPenaltyShieldArt324_13
  | cashAccountingWithGeneralRulePenaltyShieldArt324_15
  | excludedFromRegisterLateOrIneligibleArt324_16
deriving DecidableEq, Repr

/-- Non-cash-accounting customer's deduction rule under `Art. 324(13)-(16)`. -/
inductive Art324CustomerDeductionRule where
  | generalRuleArt297_1NoPaymentDeferral
  | paymentDeferralArt297_2FromEffectiveDay
  | paymentDeferralFromLaterOfEntryAndPublication
  | paymentDeferralArt297_2DelayedUntilPublicationDay (publicationDay : Day)
  | paymentDeferralArt297_2UntilExOfficioRemovalThenGeneralArt297_1
deriving DecidableEq, Repr

/-- Result of `evalArt324CashAccountingNotificationsAndRegister`. -/
structure Art324CashAccountingResult where
  notificationRequired : Bool := false
  tacitContinuationApplies : Bool := false
  applicableCeilingLei : Option Rat := none
  notificationStatutoryDeadlineDay : Option Day := none
  notificationEffectiveDeadlineDay : Option Day := none
  notificationTimely : Option Bool := none
  registerEffectiveOrCorrectionDay : Option Day := none
  supplierGeneralRuleFromDay : Option Day := none
  exOfficioRemovalTriggered : Bool := false
  supplierRegime : Art324SupplierRegime
  customerDeductionRule : Art324CustomerDeductionRule
deriving DecidableEq, Repr

private def entryDeduction (start : Day) (publication : Option Day) : Art324CustomerDeductionRule :=
  match publication with
  | none => .paymentDeferralFromLaterOfEntryAndPublication
  | some day =>
      if start < day then .paymentDeferralArt297_2DelayedUntilPublicationDay day
      else .paymentDeferralArt297_2FromEffectiveDay

private def excludedEntry (cap : Rat) : Art324CashAccountingResult :=
  { applicableCeilingLei := some cap
    supplierRegime := .excludedFromRegisterLateOrIneligibleArt324_16
    customerDeductionRule := .generalRuleArt297_1NoPaymentDeferral }

/-- A timely election takes effect in the immediately following fiscal period.
    An early filing needs evidence of the longer period containing it. -/
private def optInAfterRegistration (y m : Nat) (prior : Option Rat) (current : Rat)
    (filed publication : Option Day) (periodMonths : Option Nat) (newRegistrant : Bool) :
    Verdict Art324CashAccountingResult :=
  if let some blocker := yearOutsideCoverage y then .blocked blocker
  else if m < 1 || 12 < m || current < 0 || prior.any (· < 0) || (newRegistrant && m == 1) then
    .blocked (.conflict 32412 32412)
  else
    let start := ymd (y : Int) m 1
    let (py, pm) := prevMonthYM y m
    let stat := ymd (py : Int) pm 20
    let priorCap := cashAccountingCeilingForYear (py - 1)
    -- Art. 282(3^1)(a) requires an existing first-time entrant to be below the prior
    -- ceiling. For new registrations Art. 282(4)(d) excludes only an excess.
    if prior.any (fun amount => amount > priorCap || (!newRegistrant && amount == priorCap)) then
      .value (excludedEntry priorCap)
    else if current > cashAccountingCeilingForDay stat then
      .value (excludedEntry (cashAccountingCeilingForDay stat))
    else
      Core.Verdict.bind (evalNextWorkingDayVerdict stat) fun eff =>
        match filed with
        | none =>
            .blocked (.missing [if newRegistrant then .inputFact "scenario_opt_in_new_registrant_later_in_reg_year_art324_12_notification_filed_date" []
                                else .inputFact "scenario_opt_in_existing_taxpayer_art324_12_notification_filed_date" []])
        | some day =>
            let cap := cashAccountingCeilingForDay day
            let excluded := excludedEntry cap
            if day > eff then
              .value { excluded with
                notificationRequired := true, notificationStatutoryDeadlineDay := some stat
                notificationEffectiveDeadlineDay := some eff, notificationTimely := some false }
            else if day < ymd (py : Int) 1 1 || publication.any (· < day) then
              .blocked (.conflict 32417 32417)
            else if current > cap then .value excluded
            else if prior.isNone then
              .blocked (.missing [.inputFact "scenario_opt_in_new_registrant_later_in_reg_year_art324_12_prior_year_turnover_lei" []])
            else if day < ymd (py : Int) pm 1 && periodMonths.isNone then
              .blocked (.missing [if newRegistrant then .inputFact "scenario_opt_in_new_registrant_later_in_reg_year_art324_12_filing_period_months" []
                                  else .inputFact "scenario_opt_in_existing_taxpayer_art324_12_filing_period_months" []])
            else
              let months := periodMonths.getD 1
              if ![1, 2, 3, 6, 12].contains months || pm < months ||
                  (months != 2 && pm % months != 0) || (months == 2 && pm % 3 != 2) ||
                  day < ymd (py : Int) (pm + 1 - months) 1 then
                .blocked (.conflict 32417 32417)
              else
                .value {
                  notificationRequired := true, applicableCeilingLei := some cap
                  notificationStatutoryDeadlineDay := some stat, notificationEffectiveDeadlineDay := some eff
                  notificationTimely := some true, registerEffectiveOrCorrectionDay := some start
                  supplierRegime := .cashAccountingArt282_3_8
                  customerDeductionRule := entryDeduction start publication
                }

/-- Art. 282(5) keeps the supplier on cash accounting through the following fiscal period.
    Art. 324(14) and (16) distinguish a late filing from a failure to notify. -/
private def breachExit (y m : Nat) (turnover : Rat) (filed removal : Option Day)
    (followingMonths : Option Nat) (notFiled : Option Bool) (latePeriodEnd : Option Day) :
    Verdict Art324CashAccountingResult :=
  if let some blocker := yearOutsideCoverage y then .blocked blocker
  else if m < 1 || 12 < m || turnover < 0 then .blocked (.conflict 32414 32414)
  else
    let periodEnd := ymd (y : Int) m (daysInMonth y m)
    let cap := cashAccountingCeilingForDay periodEnd
    let continuing : Art324CashAccountingResult := {
      applicableCeilingLei := some cap
      supplierRegime := .cashAccountingArt282_3_8
      customerDeductionRule := .paymentDeferralArt297_2FromEffectiveDay }
    -- OUG 8/2026 Art. 9 protects both months from removal. Only February waives notice.
    let protectedBand := y == 2026 && m ≤ 2 && turnover ≤ cashAccountingCeilingForDay (ymd 2026 3 1) -- statutory-date: OUG nr. 8/2026 Art. 9(1)-(2)
    if turnover ≤ cap || (protectedBand && m == 2) then .value continuing
    else
      let (ny, nm) := addMonthsYM y m 1
      let stat := ymd (ny : Int) nm 20
      Core.Verdict.bind (evalNextWorkingDayVerdict stat) fun eff =>
        let notice := { continuing with
          notificationRequired := true, notificationStatutoryDeadlineDay := some stat
          notificationEffectiveDeadlineDay := some eff, notificationTimely := filed.map (· ≤ eff) }
        if filed.any (· ≤ periodEnd) || (filed.isSome && notFiled == some true) then
          .blocked (.conflict 32419 32419)
        else if protectedBand then .value notice
        else if filed.isNone && removal.isNone && notFiled.isNone then
          .blocked (.missing [.inputFact "scenario_ceiling_breach_exit_art324_14_notification_not_filed" []])
        else if filed.isNone && notFiled == some false then
          .blocked (.missing [.inputFact "scenario_ceiling_breach_exit_art324_14_notification_filed_date" []])
        else
          match followingMonths with
          | none => .blocked (.missing [.inputFact "scenario_ceiling_breach_exit_art324_14_following_period_months" []])
          | some months =>
              if ![1, 2, 3, 6, 12].contains months ||
                  (months == 2 && m % 3 != 0) || (months != 2 && m % months != 0) then
                .blocked (.conflict 32419 32419)
              else
                let (exitYear, exitMonth) := addMonthsYM ny nm months
                let exitDay := ymd (exitYear : Int) exitMonth 1
                let exiting := { notice with
                  supplierRegime := .generalRuleArt282_1_2, supplierGeneralRuleFromDay := some exitDay }
                if removal.any (· < exitDay) || (removal.isSome && filed.any (· ≤ eff)) then
                  .blocked (.conflict 32419 32419)
                else if filed.isNone || removal.isSome then
                  .value { exiting with
                    notificationTimely := some false, registerEffectiveOrCorrectionDay := removal
                    exOfficioRemovalTriggered := true
                    customerDeductionRule := .paymentDeferralArt297_2UntilExOfficioRemovalThenGeneralArt297_1 }
                else
                  let registerDay := if filed.any (· < exitDay) then some exitDay
                                     else latePeriodEnd.map (· + 1)
                  match registerDay with
                  | none => .blocked (.missing [.inputFact "scenario_ceiling_breach_exit_art324_14_late_filing_period_end_date" []])
                  | some day =>
                      if filed.any (· ≥ day) then .blocked (.conflict 32419 32419)
                      else .value { exiting with
                        registerEffectiveOrCorrectionDay := some day
                        customerDeductionRule := .generalRuleArt297_1NoPaymentDeferral }

/-- Art. 324(12)-(16) notifications and interim rules for otherwise eligible Art. 282 taxpayers. -/
def evalArt324CashAccountingNotificationsAndRegister (scenario : Art324CashAccountingScenario) :
    Verdict Art324CashAccountingResult :=
  match scenario with
  | .optInExistingTaxpayerArt324_12 y m appliedPrior priorTurn curTurn filed pub months =>
      if let some blocker := yearOutsideCoverage y then .blocked blocker
      else if m < 1 || 12 < m || priorTurn < 0 || curTurn < 0 then .blocked (.conflict 32412 32412)
      else if appliedPrior then
        let priorCap := cashAccountingCeilingForYear (y - 1)
        if priorTurn > priorCap then .value (excludedEntry priorCap)
        else if curTurn > cashAccountingCeilingForYear y then .blocked (.outOfScope 32414)
        else .value {
          tacitContinuationApplies := true, applicableCeilingLei := some priorCap
          supplierRegime := .cashAccountingArt282_3_8
          customerDeductionRule := .paymentDeferralArt297_2FromEffectiveDay }
      else optInAfterRegistration y m (some priorTurn) curTurn filed pub months false
  | .optInNewRegistrantAtRegistrationArt324_12 regDay filed pub prior =>
      let cap := cashAccountingCeilingForDay regDay
      if regDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
      else if holidayTableMaxDay < regDay then .blocked (.missing [.historicalText 139 1])
      else if prior.any (· < 0) || pub.any (· < regDay) then .blocked (.conflict 32417 32417)
      else if !filed then
        .value { (excludedEntry cap) with
          notificationRequired := true, notificationStatutoryDeadlineDay := some regDay
          notificationEffectiveDeadlineDay := some regDay, notificationTimely := some false }
      else if prior.isNone then
        .blocked (.missing [.inputFact "scenario_opt_in_new_registrant_at_registration_art324_12_prior_year_turnover_lei" []])
      else
        let priorCap := if regDay < ymd 2027 1 1 then 4500000
                        else if regDay < ymd 2028 1 1 then 5000000 else 5500000
        if prior.any (· > priorCap) then .value (excludedEntry priorCap)
        else .value {
          notificationRequired := true, applicableCeilingLei := some cap
          notificationStatutoryDeadlineDay := some regDay, notificationEffectiveDeadlineDay := some regDay
          notificationTimely := some true, registerEffectiveOrCorrectionDay := some regDay
          supplierRegime := .cashAccountingArt282_3_8
          customerDeductionRule := entryDeduction regDay pub }
  | .optInNewRegistrantLaterInRegYearArt324_12 y m curTurn filed pub months prior =>
      optInAfterRegistration y m prior curTurn filed pub months true
  | .ceilingBreachExitArt324_14 y m curTurn filed removal months notFiled lateEnd =>
      breachExit y m curTurn filed removal months notFiled lateEnd
  | .erroneousRegistrationCorrectionArt324_13 errRegDay remDay =>
      -- `Art. 324(13)`: the effects start on the day written in the correction decision.
      if remDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
      else if remDay < errRegDay then
        .blocked (.conflict 32413 32413)
      else
        .value {
          registerEffectiveOrCorrectionDay := some remDay
          supplierRegime := .generalRuleWithCashAccountingPenaltyShieldArt324_13
          customerDeductionRule := .generalRuleArt297_1NoPaymentDeferral
        }
  | .erroneousDeregistrationReinstatementArt324_15 errRemDay reinDay =>
      -- `Art. 324(15)`: the effects start on the day written in the correction decision.
      if reinDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
      else if reinDay < errRemDay then
        .blocked (.conflict 32415 32415)
      else
        .value {
          registerEffectiveOrCorrectionDay := some reinDay
          supplierRegime := .cashAccountingWithGeneralRulePenaltyShieldArt324_15
          customerDeductionRule := .generalRuleArt297_1NoPaymentDeferral
        }

/-! ## 7. Rule 5 — VAT Payment to State Budget, Reverse Charge & Import Settlement (`Art. 326(1)-(3),(5)-(6)`, `HG pct. 91 & 106`) -/

/-- Payment scenario selector for `Art. 326(1)-(3), (5)-(6)`. -/
inductive Art326PaymentScenario where
  | returnPaymentArt326_1
      (periodOrEventYear periodOrEventMonth : Nat)
      (vatPayableLei : Rat)
      (isVehicleSpecialReturnBeforeRegistration : Bool := false)
  | reverseChargeOrIcaArt326_2
      (registeredArt316 : Option Bool)
      (periodEndYear periodEndMonth : Nat)
      (vatAmountLei : Rat)
      (permittedDeductibleArt297_301Lei : Rat)
  | importSettlementArt326_3_and_5
      (isExemptImport : Bool)
      (qualifiesForArt326_4Deferral : Option Bool)
      (isSpecialArt324_7Importer : Bool)
      (art285ChargeabilityDay : Option Day)
      (d300PeriodEndYear d300PeriodEndMonth : Option Nat)
      (importVatLei : Rat)
      (permittedDeductibleArt297_301Lei : Option Rat)
  | occasionalNonEstablishedArt326_6
      (establishedInRomania : Option Bool)
      (liableUnderArt307_1 : Option Bool)
      (operationsCountInCalendarYear : Nat)
      (precededByRomanianIca : Option Bool)
      (isDistanceSale : Option Bool)
      (vatAmountLei : Rat)
      (exemptFromRegistrationArt318_3 : Option Bool := none)
deriving DecidableEq, Repr

/-- Settling mechanism certified under `Art. 326`. -/
inductive Art326SettlementMode where
  | payStateBudgetByReturnDeadlineArt326_1
  | payStateBudgetBeforeVehicleRegAndByD301DeadlineArt326_1
  | d300ReverseChargeBookEntryArt326_2
  | payCustomsUnderImportDutyRulesArt326_3
  | payCustomsByArt324_7ImportDeclarationDateArt326_3
  | deferredImportD300BookEntryArt326_5
  | exemptImportNoVatDue
  | anafOccasionalPaymentDecisionArt326_6
  | outsideArt326_6Decision
deriving DecidableEq, Repr

/-- Result of `evalArt326VatPaymentAndImportSettlement`. -/
structure Art326PaymentResult where
  settlementMode : Art326SettlementMode
  collectedVatInD300Lei : Rat := 0
  deductibleVatInD300Lei : Rat := 0
  netD300ImpactLei : Option Rat := none
  d300StatutoryDeadlineDay : Option Day := none
  d300EffectiveDeadlineDay : Option Day := none
  netCashVatDueLei : Option Rat := none
  statutoryPaymentDeadlineDay : Option Day := none
  effectivePaymentDeadlineDay : Option Day := none
  mustSendDecisionCopyWithInvoiceHg91_4 : Bool := false
deriving DecidableEq, Repr

/-- Art. 303 settles the whole return. A single entry only establishes its contribution. -/
private def bookEntry (mode : Art326SettlementMode) (year month : Nat) (vat permitted : Rat) :
    Verdict Art326PaymentResult :=
  if month < 1 || 12 < month then .blocked (.conflict 32602 32602)
  else
    Core.Verdict.bind (nextMonth25thDeadlines year month) fun (stat, eff) =>
      let ded := min permitted vat
      .value {
        settlementMode := mode, collectedVatInD300Lei := vat, deductibleVatInD300Lei := ded
        netD300ImpactLei := some (vat - ded)
        d300StatutoryDeadlineDay := some stat, d300EffectiveDeadlineDay := some eff }

/-- The years whose law governs a payment: the period or event, the import's chargeability, and for a
    deferred import the D300 period that records it (`Art. 326(5)`). An occasional operation of a
    non-established person carries no day. -/
private def art326PaymentYears : Art326PaymentScenario → List Nat
  | .returnPaymentArt326_1 y _ _ _ | .reverseChargeOrIcaArt326_2 _ y _ _ _ => [y]
  | .importSettlementArt326_3_and_5 _ deferOpt _ chargeDay d300Y _ _ _ =>
      chargeDay.toList.map (fun d => (RoFiscal.Core.dayToYmd d).1.toNat) ++
        (if deferOpt == some true then d300Y.toList else [])
  | .occasionalNonEstablishedArt326_6 _ _ _ _ _ _ _ => []

/-- Art. 326(1)-(3), (5)-(6) with HG points 91 and 106. The ordinary payment scenario
    assumes a confirmed Art. 323/324 return with a next-month 25th deadline. -/
def evalArt326VatPaymentAndImportSettlement (scenario : Art326PaymentScenario) :
    Verdict Art326PaymentResult :=
  if (art326PaymentYears scenario).any (fun y => ymd (y : Int) 12 31 < holidayTableMinDay) then
    .blocked (.beforeCoverage holidayTableMinDay) else
  match scenario with
  | .returnPaymentArt326_1 y m vatLei beforeVehReg =>
      if vatLei < 0 || m < 1 || 12 < m then .blocked (.conflict 32601 32601)
      else
        Core.Verdict.bind (nextMonth25thDeadlines y m) fun (stat, eff) =>
          let mode := if beforeVehReg then Art326SettlementMode.payStateBudgetBeforeVehicleRegAndByD301DeadlineArt326_1
                      else .payStateBudgetByReturnDeadlineArt326_1
          .value { settlementMode := mode, netCashVatDueLei := some vatLei
                   statutoryPaymentDeadlineDay := some stat, effectivePaymentDeadlineDay := some eff }
  | .reverseChargeOrIcaArt326_2 reg316Opt y m vatLei permDed =>
      if vatLei < 0 || permDed < 0 || m < 1 || 12 < m then .blocked (.conflict 32602 32602)
      else
        match reg316Opt with
        | none => .blocked (.missing [.inputFact "scenario_reverse_charge_or_ica_art326_2_registered_art316" []])
        | some false => .blocked (.outOfScope 32602)
        | some true => bookEntry .d300ReverseChargeBookEntryArt326_2 y m vatLei permDed
  | .importSettlementArt326_3_and_5 isExempt deferOpt isSpec chargeDay d300Y d300M vatLei permDed =>
      if vatLei < 0 || permDed.any (· < 0) then .blocked (.conflict 32603 32603)
      else if isExempt then
        .value { settlementMode := .exemptImportNoVatDue, netCashVatDueLei := some 0 }
      else
        match deferOpt with
        | none => .blocked (.missing [.inputFact "scenario_import_settlement_art326_3_and_5_qualifies_for_art326_4_deferral" []])
        | some true =>
            match d300Y, d300M, permDed with
            | some dy, some dm, some permitted => bookEntry .deferredImportD300BookEntryArt326_5 dy dm vatLei permitted
            | _, _, _ =>
                let miss : List FactKey :=
                  (if d300Y.isNone then [.inputFact "scenario_import_settlement_art326_3_and_5_d300_period_end_year" []] else []) ++
                  (if d300M.isNone then [.inputFact "scenario_import_settlement_art326_3_and_5_d300_period_end_month" []] else []) ++
                  (if permDed.isNone then [.inputFact "scenario_import_settlement_art326_3_and_5_permitted_deductible_art297_301_lei" []] else [])
                .blocked (.missing miss)
        | some false =>
            if isSpec then
              match chargeDay with
              | none => .blocked (.missing [.inputFact "scenario_import_settlement_art326_3_and_5_art285_chargeability_date" []])
              | some cd =>
                  .value { settlementMode := .payCustomsByArt324_7ImportDeclarationDateArt326_3
                           netCashVatDueLei := some vatLei
                           statutoryPaymentDeadlineDay := some cd, effectivePaymentDeadlineDay := some cd }
            else .value { settlementMode := .payCustomsUnderImportDutyRulesArt326_3, netCashVatDueLei := some vatLei }
  | .occasionalNonEstablishedArt326_6 estRo liable count priorIca distanceSale vatLei exempt =>
      if vatLei < 0 then .blocked (.conflict 32606 32606)
      else if count != 1 || estRo == some true || liable == some false || priorIca == some true ||
              distanceSale == some true || exempt == some false then
        -- Failing HG 91 does not establish a separate Art. 316 duty or any amount payable.
        .value { settlementMode := .outsideArt326_6Decision }
      else if estRo.isNone || liable.isNone then
        let miss : List FactKey :=
          (if estRo.isNone then [.inputFact "scenario_occasional_non_established_art326_6_established_in_romania" []] else []) ++
          (if liable.isNone then [.inputFact "scenario_occasional_non_established_art326_6_liable_under_art307_1" []] else [])
        .blocked (.missing miss)
      else if priorIca.isNone || distanceSale.isNone then
        let miss : List FactKey :=
          (if priorIca.isNone then [.inputFact "scenario_occasional_non_established_art326_6_preceded_by_romanian_ica" []] else []) ++
          (if distanceSale.isNone then [.inputFact "scenario_occasional_non_established_art326_6_is_distance_sale" []] else [])
        .blocked (.missing miss)
      else if exempt.isNone then
        .blocked (.missing [.inputFact "scenario_occasional_non_established_art326_6_exempt_from_registration_art318_3" []])
      else .value { settlementMode := .anafOccasionalPaymentDecisionArt326_6
                    netCashVatDueLei := some vatLei, mustSendDecisionCopyWithInvoiceHg91_4 := true }

/-! ## 8. Universal Proofs & Kernel Regression Suite -/

/-- **U1 (`Art. 326(2)` & `(5)`)**: Reverse-charge and deferred-import book-entry conservation —
    deductible VAT plus net D300 impact always equals total collected VAT. -/
theorem art326_book_entry_conservation (vat perm : Rat) :
    let ded := if perm ≤ vat then perm else vat
    ded + (vat - ded) = vat := by
  dsimp only
  rw [Rat.add_comm, Rat.sub_add_cancel]

/-- **U2 (`Art. 322(3)`)**: A full 12-month registration in January (`regMonth = 1`, `remMonths = 12`)
    yields the exact unprorated `Art. 322(2)` ceiling (`100,000 EUR * rate`). -/
theorem art322_january_registration_full_ceiling (rate : Rat) :
    ((100000 : Rat) * rate) * (12 : Rat) / 12 = (100000 : Rat) * rate := by
  rw [Rat.div_def, Rat.mul_assoc]
  have h : (12 : Rat) * (12 : Rat)⁻¹ = 1 := by decide +kernel
  rw [h, Rat.mul_one]

/-- **U3 (`Art. 322(4)` & `(5)`)**: Annualizing a full 12-month turnover (`activeMonths = 12`) is the identity. -/
theorem art322_full_year_annualization_identity (t : Rat) :
    t * 12 / 12 = t := by
  rw [Rat.div_def, Rat.mul_assoc]
  have h : (12 : Rat) * (12 : Rat)⁻¹ = 1 := by decide +kernel
  rw [h, Rat.mul_one]

/-- A year before the first stored day is before coverage, a year after the working-day calendar keeps
    that calendar's blocker, and the ceilings of `Art. 282(3)` change on 1 March 2026 and 1 January 2027. -/
theorem coverage_and_cash_ceiling_boundaries :
    yearOutsideCoverage 2024 = some (.beforeCoverage (ymd 2025 1 1)) ∧
    yearOutsideCoverage 2025 = none ∧
    yearOutsideCoverage 2032 = none ∧
    yearOutsideCoverage 2033 = some (.missing [.historicalText 139 1]) ∧
    cashAccountingCeilingForDay (ymd 2026 2 28) = 4500000 ∧
    cashAccountingCeilingForDay (ymd 2026 3 1) = 5000000 ∧
    cashAccountingCeilingForDay (ymd 2026 12 31) = 5000000 ∧
    cashAccountingCeilingForDay (ymd 2027 1 1) = 5500000 ∧
    cashAccountingCeilingForYear 2025 = 4500000 ∧
    cashAccountingCeilingForYear 2026 = 5000000 ∧
    cashAccountingCeilingForYear 2027 = 5500000 := by
  decide +kernel

/-- **R1 (`Art. 322(2)-(8)` & `CPF Art. 155(2)`)**:
    - `322(2)` + `322(6)`: 400,000 lei turnover (< 100k EUR at the stored 5.0985 rate of 31 December 2025 = 509,850; the given 5 is not used), no ICA, not deregistering -> quarterly, Jan 25 2026 Sun -> Jan 26 Mon!
    - `322(6)` deregistration exception: requesting Art. 310 exemption waives Jan 25 filing!
    - `322(7)` + `(8)` Nov 2025 ICA (month 2 of Q4): distinct Oct-Nov 2-month period D300 due `2025-12-19` (`CPF 155(2)`!),
      monthly from Dec 2025 through end of 2026, 5-working-day notice due `2025-12-08` (Dec 1 National Day holiday!),
      and reversion to quarterly in 2027 with Jan 25 2027 filing when no 2026 ICA! -/
theorem art322_period_ica_switch_and_reversion_verified :
    (match evalArt322VatFiscalPeriodAndDeclarations 2026 (some 5)
        (.existingRegisteredAnnualArt322_2 ⟨400000, 0, 0, 0, 500000, 100000, 200000⟩ (some false) (some false)) with
     | .value r =>
         r.frequency == .quarterly && r.relevantTurnoverLei == 400000 && r.applicableCeilingLei == some 509850 &&
         r.jan25DeclarationRequired == true && r.jan25EffectiveDeadlineDay == some (ymd 2026 1 26)
     | _ => false) = true ∧
    (match evalArt322VatFiscalPeriodAndDeclarations 2026 (some 5)
        (.existingRegisteredAnnualArt322_2 ⟨400000, 0, 0, 0, 0, 0, 0⟩ (some false) (some true)) with
     | .value r =>
         r.frequency == .quarterly && r.jan25DeclarationRequired == false && r.deregistrationExceptionArt322_6Applied == true
     | _ => false) = true ∧
    (match evalArt322IcaMonthlySwitchAndReversion .quarterly 2025 11 (some true)
        (some ⟨some false, some true, some false⟩) with
     | .value r =>
         r.switchTriggered == true &&
         r.effectiveMonthlyStartYear == some 2025 && r.effectiveMonthlyStartMonth == some 12 &&
         r.distinctTwoMonthPeriodRequired == true &&
         r.distinctTwoMonthReturnStatutoryDueDay == some (ymd 2025 12 25) &&
         r.distinctTwoMonthReturnEffectiveDueDay == some (ymd 2025 12 19) &&
         r.fiveWorkingDayNoticeDeadline == some (ymd 2025 12 8) &&
         r.mandatoryMonthlyThroughEndOfYear == some 2026 &&
         r.reversionStatus == .revertsToQuarterlyWithJan25Filing 2027 (ymd 2027 1 25) (ymd 2027 1 25)
     | _ => false) = true := by
  decide +kernel

/-- **R2 (`Art. 324` D301, `< 300k` annual, cash-accounting 5M/5.5M ceilings, late exclusion & interim regimes)**:
    - `324(1)(b)+(2)` new vehicle ICA in Nov 2026 -> D301 before vehicle registration & by `2026-12-21` (`CPF 155(2)`!).
    - `324(5)` unregistered with 320,000 total incl. 50,000 intl road passenger tickets -> net 270,000 < 300,000 -> Feb 25 2027 notification!
    - `324(12)+(16)` 2026 cash-accounting opt-in for Apr 2026 (ceiling 5,000,000 lei, deadline Mar 20 2026): timely filing with delayed publication shifts customer Art. 297(2) to publication day; late filing excluded!
    - `324(14)` breach > 5,000,000 lei without notification -> ex officio removal + asymmetric customer deferral!
    - `324(13)` & `(15)` error corrections protect supplier and exempt customers from Art. 297(2) deferral! -/
theorem art324_filings_and_cash_accounting_verified :
    (match evalArt324SpecialReturnAndEventFilings
        (.specialReturnD301Art324_1_2 (some false) true 2026 11 .art324_1_b_newMeansOfTransportIca none) with
     | .value r =>
         r.filingRequired == true && r.declarationKind == .specialVatReturnD301Anaf &&
         r.mustFileBeforeVehicleRegistration == true && r.effectiveDeadlineDay == some (ymd 2026 12 21)
     | _ => false) = true ∧
    (match evalArt324SpecialReturnAndEventFilings
        (.annualBelow300kNotificationArt324_4_5 2026 (some false) 320000 50000 (some true)) with
     | .value r =>
         r.filingRequired == true && r.declarationKind == .writtenNotificationArt324_5UnregisteredBelow300k &&
         r.effectiveDeadlineDay == some (ymd 2027 2 25)
     | _ => false) = true ∧
    (match evalArt324CashAccountingNotificationsAndRegister
        (.optInExistingTaxpayerArt324_12 2026 4 false 4000000 4900000 (some (ymd 2026 3 20)) (some (ymd 2026 4 5))) with
     | .value r =>
         r.applicableCeilingLei == some 5000000 && r.notificationTimely == some true &&
         r.supplierRegime == .cashAccountingArt282_3_8 &&
         r.customerDeductionRule == .paymentDeferralArt297_2DelayedUntilPublicationDay (ymd 2026 4 5)
     | _ => false) = true ∧
    (match evalArt324CashAccountingNotificationsAndRegister
        (.ceilingBreachExitArt324_14 2026 5 5100000 none (some (ymd 2026 8 1)) (some 1)) with
     | .value r =>
         r.supplierGeneralRuleFromDay == some (ymd 2026 7 1) &&
         r.exOfficioRemovalTriggered == true &&
         r.notificationEffectiveDeadlineDay == some (ymd 2026 6 22) &&
         r.supplierRegime == .generalRuleArt282_1_2 &&
         r.customerDeductionRule == .paymentDeferralArt297_2UntilExOfficioRemovalThenGeneralArt297_1
     | _ => false) = true ∧
    (match evalArt324CashAccountingNotificationsAndRegister
        (.erroneousRegistrationCorrectionArt324_13 (ymd 2026 2 1) (ymd 2026 5 1)),
      evalArt324CashAccountingNotificationsAndRegister
        (.erroneousDeregistrationReinstatementArt324_15 (ymd 2026 2 1) (ymd 2026 5 1)) with
     | .value r13, .value r15 =>
         r13.supplierRegime == .generalRuleWithCashAccountingPenaltyShieldArt324_13 &&
         r13.customerDeductionRule == .generalRuleArt297_1NoPaymentDeferral &&
         r15.supplierRegime == .cashAccountingWithGeneralRulePenaltyShieldArt324_15 &&
         r15.customerDeductionRule == .generalRuleArt297_1NoPaymentDeferral
     | _, _ => false) = true := by
  decide +kernel

/-- **R3 (`Art. 326(1)-(3),(5)-(6)` & `HG pct. 91`)**:
    - `326(2)` Art. 316 reverse charge: collected = 1,900, deductible = 1,900, net D300 impact = 0.
    - `326(3)` special Art. 324(7) importer on 2026-12-25 -> customs payment due at chargeability.
    - `326(5)` deferred import with partial deduction (1,000 of 1,900) -> net D300 impact 900.
    - `326(6)` occasional non-established (1 op/year, no ICA, no distance sale) -> ANAF payment decision + invoice copy; 2 ops/year -> outside Art. 326(6). -/
theorem art326_payment_and_occasional_verified :
    (match evalArt326VatPaymentAndImportSettlement (.reverseChargeOrIcaArt326_2 (some true) 2026 3 1900 1900) with
     | .value r =>
         r.settlementMode == .d300ReverseChargeBookEntryArt326_2 &&
         r.collectedVatInD300Lei == 1900 && r.deductibleVatInD300Lei == 1900 && r.netD300ImpactLei == some 0 && r.netCashVatDueLei.isNone
     | _ => false) = true ∧
    (match evalArt326VatPaymentAndImportSettlement
        (.importSettlementArt326_3_and_5 false (some false) true (some (ymd 2026 12 25)) none none 5000 none) with
     | .value r =>
         r.settlementMode == .payCustomsByArt324_7ImportDeclarationDateArt326_3 &&
         r.effectivePaymentDeadlineDay == some (ymd 2026 12 25) && r.netCashVatDueLei == some 5000
     | _ => false) = true ∧
    (match evalArt326VatPaymentAndImportSettlement
        (.importSettlementArt326_3_and_5 false (some true) false none (some 2026) (some 6) 1900 (some 1000)) with
     | .value r =>
         r.settlementMode == .deferredImportD300BookEntryArt326_5 &&
         r.collectedVatInD300Lei == 1900 && r.deductibleVatInD300Lei == 1000 && r.netD300ImpactLei == some 900 && r.netCashVatDueLei.isNone
     | _ => false) = true ∧
    (match evalArt326VatPaymentAndImportSettlement
        (.occasionalNonEstablishedArt326_6 (some false) (some true) 1 (some false) (some false) 3800 (some true)),
      evalArt326VatPaymentAndImportSettlement
        (.occasionalNonEstablishedArt326_6 (some false) (some true) 2 (some false) (some false) 3800) with
     | .value r1, .value r2 =>
         r1.settlementMode == .anafOccasionalPaymentDecisionArt326_6 && r1.mustSendDecisionCopyWithInvoiceHg91_4 == true &&
         r2.settlementMode == .outsideArt326_6Decision
     | _, _ => false) = true := by
  decide +kernel

/-- A correction decision of 2024 under `Art. 324(13)` or `(15)` and a deferred import recorded in the D300 of
    December 2024 are before coverage. A correction decision of 2025 for a registration of 2024 answers. -/
example :
    (match evalArt324CashAccountingNotificationsAndRegister
        (.erroneousRegistrationCorrectionArt324_13 (ymd 2024 2 1) (ymd 2024 5 1)),
      evalArt324CashAccountingNotificationsAndRegister
        (.erroneousDeregistrationReinstatementArt324_15 (ymd 2024 2 1) (ymd 2024 5 1)),
      evalArt326VatPaymentAndImportSettlement
        (.importSettlementArt326_3_and_5 false (some true) false none (some 2024) (some 12) 1900 (some 1000)),
      evalArt324CashAccountingNotificationsAndRegister
        (.erroneousRegistrationCorrectionArt324_13 (ymd 2024 11 1) (ymd 2025 2 1)) with
     | .blocked (.beforeCoverage d1), .blocked (.beforeCoverage d2), .blocked (.beforeCoverage d3), .value r =>
         d1 == ymd 2025 1 1 && d2 == ymd 2025 1 1 && d3 == ymd 2025 1 1 &&
         r.registerEffectiveOrCorrectionDay == some (ymd 2025 2 1)
     | _, _, _, _ => false) = true := by
  decide +kernel

example :
    (evalArt322IcaMonthlySwitchAndReversion .quarterly 2026 3 none none =
      .blocked (.missing [.inputFact "ica_taxable_in_romania" []])) ∧
    (evalArt326VatPaymentAndImportSettlement
        (.occasionalNonEstablishedArt326_6 none (some true) 1 none none 3800 none) =
      .blocked (.missing [.inputFact "scenario_occasional_non_established_art326_6_established_in_romania" []])) := by
  decide +kernel

end RoFiscal.Articles.Art322_326
