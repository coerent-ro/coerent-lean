-- ABOUTME: Implements Fiscal Code Title II^1 (Art. 46^1(2)-(3),(4^2)) and Title III micro-enterprise tax provisions (Arts. 47, 49, 50, 51, 52, 53, 54, 54^1, 55(1), 56, 57).
-- ABOUTME: Enforces exact Rat arithmetic, period-accurate 2024-2026+ rules (OUG 115/2023, OUG 8/2026, Law 141/2025), CPF Arts. 75/88/155(2) and CPC Art. 181 clocks, separate account 709, and verified Lean invariants.

import RoFiscal.Core.Dated
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Companies
import RoFiscal.Parameters.ExchangeRates

namespace RoFiscal.Articles.Art46s1_57_Micro

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge

/-- The first fiscal year whose text of these articles is stored. An earlier fiscal year is blocked with
    `beforeCoverage`. -/
def firstCoveredFiscalYear : Nat := 2025

/-- The first day of `firstCoveredFiscalYear`. -/
def firstCoveredDay : Day := ymd firstCoveredFiscalYear 1 1

/-- The first covered day is the day the first stored microenterprise revenue ceiling starts. -/
theorem firstCoveredDay_is_first_ceiling_day :
    firstCoveredDay = RoFiscal.Parameters.Companies.microEnterpriseRevenueCeiling.earliest.first := by
  decide +kernel

/-!
## 0. Private Date & CPF Art. 75 / Art. 155(2) / CPC Art. 181 Helpers
-/

private def monthToQuarter46 (m : Nat) : Nat :=
  if m ≤ 3 then 1 else if m ≤ 6 then 2 else if m ≤ 9 then 3 else 4

private def dec25ToDec21_46? (d : Day) : Option Day :=
  if d == ymd 2025 12 25 then some (ymd 2025 12 21)
  else if d == ymd 2026 12 25 then some (ymd 2026 12 21)
  else if d == ymd 2027 12 25 then some (ymd 2027 12 21)
  else if d == ymd 2028 12 25 then some (ymd 2028 12 21)
  else if d == ymd 2029 12 25 then some (ymd 2029 12 21)
  else if d == ymd 2030 12 25 then some (ymd 2030 12 21)
  else if d == ymd 2031 12 25 then some (ymd 2031 12 21)
  else if d == ymd 2032 12 25 then some (ymd 2032 12 21)
  else none

private def centralDueDay46 (stat : Day) : Verdict Day :=
  match dec25ToDec21_46? stat with
  | some dec21 => evalPrevWorkingDayVerdict dec21
  | none => evalNextWorkingDayVerdict stat

/-!
## 1. Article 46^1(1)-(3), (4^2) — Credit Institution Signed Turnover, Quarterly Filing & H1 2025 Rectification
Complements `TitleIIs1_Xs1` (preserves all 5 protected `supported` provisions of Art. 46^1).
-/

inductive Art46_1Track where
  | quarterlyTurnoverAndFilingArt46_1_2_3
      (fiscalYear : Nat)
      (quarter : Nat)
      (modifiedFiscalYearQuarterEndDate : Option Day)
      (signedElevenComponentNetTurnoverBani : Option Int)
  | h2_2025AdjustmentAffectingH1_2025Art46_1_4_2
      (applies4PctRateInH2_2025 : Option Bool)
      (operationDate : Option Day)
      (h1_2025OriginalTurnoverBani : Option Int)
      (h1_2025TurnoverSignedDeltaBani : Option Int)
  | unknown
  deriving Repr, DecidableEq

structure Art46_1Facts where
  track : Art46_1Track
  deriving Repr, DecidableEq

inductive Art46_1OutcomeStatus where
  | quarterlyDeclarationAndPaymentRequiredArt46_1_3
  | negativeNetTurnoverNeedsStatutoryVerificationArt46_1_2
  | mustRecalculateH1_2025At2PctAndFileAmendedReturnArt46_1_4_2
  | h1_2025NegativeBaseZeroCrossingNeedsStatutoryVerificationArt46_1_4_2
  | noH1_2025RectificationRequiredNot4PctRateArt46_1_4_2
  | noH1_2025RectificationRequiredZeroDeltaArt46_1_4_2
  | outsideH2_2025WindowArt46_1_4_2NotApplicable
  | needsEvidence
  deriving Repr, DecidableEq

structure Art46_1Result where
  outcomeStatus : Art46_1OutcomeStatus
  signedTurnoverOrDeltaBani : Option Int
  h1_2025TaxDeltaAt2PctBani : Option Rat
  quarterlyDeclarationAndPaymentDeadline : Option Day
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- `Art. 46^1(1)-(3), (4^2)`, `Law 82/1991 Art. 27(3)-(4)`, `CPF Arts. 75 & 155(2)`:
    - Blocks a fiscal year before the stored text with `beforeCoverage`, then enforces `quarter ∈ {1..4}`;
    - Reads the rate of `Art. 46^1(1)` from its schedule on the first day of the quarter. The paragraph sets
      rates "pentru perioada" up to "31 decembrie 2028 inclusiv" (OUG 54/2026 art. 10 alin. (1) pct. 1) and none
      after, and names no act that sets a later one. So a quarter from 1 January 2029 answers the pending act of the rate and nothing else: the
      stored text does not let a rate the user types create a return;
    - Blocks an `Art. 46^1(4^2)` operation dated before the stored text with `beforeCoverage`;
    - Rejects modified fiscal year schedules (`outOfScope 46102`) because Law 82/1991 Art. 27(3)-(4)
      excludes credit institutions from the ordinary Art. 16(5) modified-year option;
    - Preserves signed 11-component net turnover without zero flooring (`Art. 46^1(2)`);
    - Guards `Art. 46^1(4^2)` on `applies4PctRateInH2_2025 = true` and `operationDate ∈ [2025-07-01, 2025-12-31]`,
      collecting BOTH original H1 2025 turnover and the signed delta so non-negative bases yield exact `2%`
      recomputation while negative/zero-crossing bases defer honestly for statutory verification (reconciling
      with `TitleIIs1_Xs1.bankTurnoverTax` non-negative floor). -/
def evalArt46s1BankTurnoverDeclarationAndH1Rectification (f : Art46_1Facts) :
    Verdict Art46_1Result :=
  match f.track with
  | .unknown =>
      .value ⟨.needsEvidence, none, none, none, [.inputFact "f_track" []]⟩
  | .quarterlyTurnoverAndFilingArt46_1_2_3 yr q modEndOpt netOpt =>
      let quarterStart : Day := ymd (yr : Int) (3 * (q - 1) + 1) 1
      if yr < firstCoveredFiscalYear then
        .blocked (.beforeCoverage firstCoveredDay)
      else if q < 1 || q > 4 then
        .blocked (.conflict 46101 46101)
      else if modEndOpt.isSome then
        .blocked (.outOfScope 46102)
      else
        Core.Verdict.bind (RoFiscal.Parameters.Companies.creditInstitutionTurnoverTaxRate.eval quarterStart) fun _ =>
        let dueVerdict : Verdict Day :=
          if q == 1 then centralDueDay46 (ymd (yr : Int) 4 25)
          else if q == 2 then centralDueDay46 (ymd (yr : Int) 7 25)
          else if q == 3 then centralDueDay46 (ymd (yr : Int) 10 25)
          else centralDueDay46 (ymd ((yr + 1 : Nat) : Int) 3 25)
        Core.Verdict.bind dueVerdict fun due =>
          match netOpt with
          | none =>
              .value ⟨.needsEvidence, none, none, some due,
                [.inputFact "f_track_quarterly_turnover_and_filing_art46_1_2_3_signed_eleven_component_net_turnover_lei" []]⟩
          | some net =>
              if net < 0 then
                .value ⟨.negativeNetTurnoverNeedsStatutoryVerificationArt46_1_2, some net, none, some due, []⟩
              else
                .value ⟨.quarterlyDeclarationAndPaymentRequiredArt46_1_3, some net, none, some due, []⟩
  | .h2_2025AdjustmentAffectingH1_2025Art46_1_4_2 rate4Opt opDateOpt origOpt deltaOpt =>
      if opDateOpt.any (· < firstCoveredDay) then
        .blocked (.beforeCoverage firstCoveredDay)
      else
      match rate4Opt with
      | none =>
          .value ⟨.needsEvidence, none, none, none,
            [.inputFact "f_track_h2_2025_adjustment_affecting_h1_2025_art46_1_4_2_applies4_pct_rate_in_h2_2025" []]⟩
      | some false =>
          .value ⟨.noH1_2025RectificationRequiredNot4PctRateArt46_1_4_2, deltaOpt, none, none, []⟩
      | some true =>
          match opDateOpt with
          | none =>
              .value ⟨.needsEvidence, deltaOpt, none, none,
                [.inputFact "f_track_h2_2025_adjustment_affecting_h1_2025_art46_1_4_2_operation_date" []]⟩
          | some opDay =>
              if !(decide (ymd 2025 7 1 ≤ opDay ∧ opDay ≤ ymd 2025 12 31)) then
                .value ⟨.outsideH2_2025WindowArt46_1_4_2NotApplicable, deltaOpt, none, none, []⟩
              else
                match origOpt, deltaOpt with
                | some orig, some d =>
                    if d == 0 then
                      .value ⟨.noH1_2025RectificationRequiredZeroDeltaArt46_1_4_2, some 0, some 0, none, []⟩
                    else
                      let adjusted : Int := orig + d
                      if orig < 0 || adjusted < 0 then
                        .value ⟨.h1_2025NegativeBaseZeroCrossingNeedsStatutoryVerificationArt46_1_4_2,
                                some d, none, none, []⟩
                      else
                        let taxDelta : Rat := ((d : Rat) * 2) / 100
                        .value ⟨.mustRecalculateH1_2025At2PctAndFileAmendedReturnArt46_1_4_2,
                                some d, some taxDelta, none, []⟩
                | _, _ =>
                    let m : List FactKey :=
                      (if origOpt.isNone then
                        [.inputFact "f_track_h2_2025_adjustment_affecting_h1_2025_art46_1_4_2_h1_2025_original_turnover_lei" []] else []) ++
                      (if deltaOpt.isNone then
                        [.inputFact "f_track_h2_2025_adjustment_affecting_h1_2025_art46_1_4_2_h1_2025_turnover_signed_delta_lei" []] else [])
                    .value ⟨.needsEvidence, deltaOpt, none, none, m⟩

/-!
## 2. Articles 47(1),(1^1),(4), 50(1)-(2), 54(3)-(4) & 54^1 — Micro Fiscal Year, Designation, 2024/2025/2026 Rules & CAEN 5611/5612/5622
Preserves protected `Art. 47(3)`.
-/

inductive Art47And50Track where
  | fiscalYearDeterminationArt50
      (calendarYear : Nat)
      (incorporatedDuringYearDate : Option Day)
      (ceasedExistenceDuringYearDate : Option Day)
  | shareholderSingleMicroDesignationArt47_1_h_4
      (shareholderHoldsOver25PctInMultipleEligibleMicros : Option Bool)
      (designatedAsSingleMicroByMarch31 : Option Bool)
  | transitional2024FinancialStatementsArt54_1
      (hasLegalFinancialStatementsFilingObligation : Option Bool)
      (annualFinancialStatementsFilingDate : Option Day)
  | transitional2025Vs2026CeilingAndConsultancyArt54_3
      (assessedFiscalYear : Nat)
      (ownPriorYearEndTurnoverEur : Option Rat)
      (linkedEntitiesPriorYearTurnoverEur : Option Rat)
  | caenFoodServiceExtensionArt54_4
      (fiscalYear : Nat)
      (caenCode : Nat)
  | unknown
  deriving Repr, DecidableEq

structure Art47And50Facts where
  track : Art47And50Track
  deriving Repr, DecidableEq

inductive Art47And50Status where
  | fullCalendarFiscalYearArt50_1
  | shortenedExistenceFiscalYearArt50_2
  | noMultipleMicroConflictSingleMicroCheckPassedArt47_1_h
  | designatedSingleMicroSatisfiesArt47_4SubjectToArt47_1
  | unselectedEntersTitleIICitArt47_4
  | within2025Ceiling250kEurConsultancyConditionWaivedArt54_3
  | exceeds2025Ceiling250kEurArt54_3
  | within2026Ceiling100kEurArt54_3
  | exceeds2026Ceiling100kEurArt54_3
  | qualifiesForArt48_2_2ViaCaen5611_5612_5622From2025Art54_4
  | outsideArt54_4CaenOrPre2025
  | needsEvidence
  deriving Repr, DecidableEq

structure Art47And50Result where
  status : Art47And50Status
  fiscalYearStart : Option Day
  fiscalYearEnd : Option Day
  statutoryFilingDeadline : Option Day
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- `Art. 47(1),(1^1),(4), 50(1)-(2), 54(3)-(4), 54^1`, `HG Titlul III pct. 1, 3`, `CPF Art. 75`, `CPC Art. 181(2)`:
    - Blocks an `Art. 50` calendar year and an `Art. 54(4)` fiscal year before the stored text with `beforeCoverage`;
    - Validates `Art. 50(2)` HG III pct. 3 registration/cessation dates strictly within `calendarYear` and `inc ≤ ces`;
    - Blocks the `Art. 54^1` track with `beforeCoverage`: that article decides the classification "în anul fiscal
      2024" only, a year before the stored text;
    - Aggregates own + linked prior-year EUR turnover (`Art. 47(1^1)`, `Art. 54(3)`) for 2025 (`250k EUR`) vs 2026+ (`100k EUR`);
    - Applies CAEN `5611`, `5612`, `5622` to `Art. 48(2^2)` (`Art. 54(4)`, "Începând cu 1 ianuarie 2025", the
      first covered day). -/
def evalArt47And50MicroFiscalYearAndEligibilityRules (f : Art47And50Facts) :
    Verdict Art47And50Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, none, [.inputFact "f_track" []]⟩
  | .fiscalYearDeterminationArt50 yr incOpt cesOpt =>
      if yr < firstCoveredFiscalYear then
        .blocked (.beforeCoverage firstCoveredDay)
      else
        let jan1 := ymd (yr : Int) 1 1
        let dec31 := ymd (yr : Int) 12 31
        match incOpt, cesOpt with
        | none, none =>
            .value ⟨.fullCalendarFiscalYearArt50_1, some jan1, some dec31, none, []⟩
        | some inc, none =>
            if inc < jan1 || inc > dec31 then .blocked (.conflict 50001 50001)
            else .value ⟨.shortenedExistenceFiscalYearArt50_2, some inc, some dec31, none, []⟩
        | none, some ces =>
            if ces < jan1 || ces > dec31 then .blocked (.conflict 50001 50001)
            else .value ⟨.shortenedExistenceFiscalYearArt50_2, some jan1, some ces, none, []⟩
        | some inc, some ces =>
            if inc < jan1 || inc > dec31 || ces < jan1 || ces > dec31 || inc > ces then
              .blocked (.conflict 50001 50001)
            else
              .value ⟨.shortenedExistenceFiscalYearArt50_2, some inc, some ces, none, []⟩
  | .shareholderSingleMicroDesignationArt47_1_h_4 multiOpt desigOpt =>
      match multiOpt with
      | none =>
          .value ⟨.needsEvidence, none, none, none,
            [.inputFact "f_track_shareholder_single_micro_designation_art47_1_h_4_shareholder_holds_over25_pct_in_multiple_eligible_micros" []]⟩
      | some false =>
          if desigOpt == some false then .blocked (.conflict 47401 47401)
          else .value ⟨.noMultipleMicroConflictSingleMicroCheckPassedArt47_1_h, none, none, none, []⟩
      | some true =>
          match desigOpt with
          | some true => .value ⟨.designatedSingleMicroSatisfiesArt47_4SubjectToArt47_1, none, none, none, []⟩
          | some false => .value ⟨.unselectedEntersTitleIICitArt47_4, none, none, none, []⟩
          | none =>
              .value ⟨.needsEvidence, none, none, none,
                [.inputFact "f_track_shareholder_single_micro_designation_art47_1_h_4_designated_as_single_micro_by_march31" []]⟩
  | .transitional2024FinancialStatementsArt54_1 _ _ =>
      .blocked (.beforeCoverage firstCoveredDay)
  | .transitional2025Vs2026CeilingAndConsultancyArt54_3 yr ownOpt lnkOpt =>
      Core.Verdict.bind
          (RoFiscal.Parameters.Companies.microEnterpriseRevenueCeiling.eval (ymd yr 1 1)) fun ceilingEur =>
        match ownOpt, lnkOpt with
        | some own, some lnk =>
            if decide (own < (0 : Rat) ∨ lnk < (0 : Rat)) then
              .blocked (.conflict 54301 54301)
            else
              let within : Bool := decide (own + lnk ≤ ((ceilingEur : Nat) : Rat))
              if yr == firstCoveredFiscalYear then
                if within then
                  .value ⟨.within2025Ceiling250kEurConsultancyConditionWaivedArt54_3, none, none, none, []⟩
                else
                  .value ⟨.exceeds2025Ceiling250kEurArt54_3, none, none, none, []⟩
              else
                if within then
                  .value ⟨.within2026Ceiling100kEurArt54_3, none, none, none, []⟩
                else
                  .value ⟨.exceeds2026Ceiling100kEurArt54_3, none, none, none, []⟩
        | _, _ =>
            let m : List FactKey :=
              (if ownOpt.isNone then
                [.inputFact "f_track_transitional2025_vs2026_ceiling_and_consultancy_art54_3_own_prior_year_end_turnover_eur" []] else []) ++
              (if lnkOpt.isNone then
                [.inputFact "f_track_transitional2025_vs2026_ceiling_and_consultancy_art54_3_linked_entities_prior_year_turnover_eur" []] else [])
            .value ⟨.needsEvidence, none, none, none, m⟩
  | .caenFoodServiceExtensionArt54_4 yr caen =>
      if yr < firstCoveredFiscalYear then
        .blocked (.beforeCoverage firstCoveredDay)
      else if caen == 5611 || caen == 5612 || caen == 5622 then
        .value ⟨.qualifiesForArt48_2_2ViaCaen5611_5612_5622From2025Art54_4, none, none, none, []⟩
      else
        .value ⟨.outsideArt54_4CaenOrPre2025, none, none, none, []⟩

/-!
## 3. Articles 52(1)-(7), 54(1) & 55(1) — Mid-Year Exit Triggers, Period-Accurate 2025 vs 2026+ Rules, Post-Exit CIT & CPF Art. 88 / CPC Art. 181 Notice
Preserves all 4 protected `supported` rows in Art. 55(2)-(5).
-/

inductive Art52ExcludedActivityArt47_3 where
  | noneExcluded
  | bankingArt47_3_f
  | insuranceOrCapitalMarketsExceeding15PctArt47_3_g
  | secondaryInsuranceIntermediaryAtMost15PctAllowed
  | gamblingArt47_3_h
  | oilAndGasExplorationOrExploitationArt47_3_i
  | unknown
  deriving Repr, DecidableEq

inductive Art55_1EventKind where
  | newIncorporationMicroEntry
  | midYearArt52ExitToCit
  | unknown
  deriving Repr, DecidableEq

inductive Art52ExitTrack where
  | turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1
      (fiscalYear : Nat)
      (quarter : Nat)
      (ownCumulativeTurnoverBani : Option Nat)
      (linkedEntitiesTurnoverBani : Option Nat)
      (linkedPfaAnnualIncomeNormBani : Option Nat)
      (sameSubgroupFixedAssetsTransferredCount : Option Nat)
      (sameSubgroupFixedAssetsTransferRevenueBani : Option Nat)
      (landPlotsTransferredCount : Option Nat)
      (landPlotsTransferRevenueBani : Option Nat)
      (priorYearEndEurBnrRate : Option Rat)
  | lateAnnualFinancialStatementsArt52_2
      (hasLegalFilingObligation : Option Bool)
      (filedByLegalDeadline : Option Bool)
      (quarterOfNonCompliance : Nat)
  | singleEmployeeCessationArt52_3
      (fiscalYear : Nat)
      (quarterOfCessation : Nat)
      (cessationDate : Option Day)
      (replacedWithin30DaysQualifyingContract : Option Bool)
  | excludedActivityCommencementArt52_4
      (quarterStarted : Nat)
      (activity : Art52ExcludedActivityArt47_3)
  | midYearMultipleMicroHoldingsArt52_7
      (shareholderHoldsOver25PctInMultipleMicros : Option Bool)
      (designatedToExitToCit : Option Bool)
      (quarterSituationArose : Nat)
  | postExitCitSettlementArt52_6
      (postExitRevenuesBani : Option Nat)
      (postExitDeductibleExpensesBani : Option Nat)
  | cpfArt88ChangeNotificationArt55_1
      (eventKind : Art55_1EventKind)
      (eventDate : Option Day)
  | unknown
  deriving Repr, DecidableEq

structure Art52ExitFacts where
  track : Art52ExitTrack
  deriving Repr, DecidableEq

inductive Art52ExitStatus where
  | remainsMicroNoExitTriggered
  | exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1
  | exitsToTitleIICitFollowingQuarterAndNotifyCpfArt55_1
  | exitsToTitleIICitNextFiscalYearQ4Cessation
  | disputedArt52_5_2LinkedPfaNormFractionBorderline
  | postExitCit16PctComputedArt52_6
  | postExitFiscalLossZeroCitArt52_6
  | cpfArt82_86InitialRegistrationRouteRequiredNewMicroArt55_1
  | cpfArt88NoticeRequiredMidYearExitArt55_1
  | needsEvidence
  deriving Repr, DecidableEq

structure Art52ExitResult where
  exitStatus : Art52ExitStatus
  effectiveCitStartYear : Option Nat
  effectiveCitStartQuarter : Option Nat
  aggregatedTurnoverForCapBani : Option Rat
  postExitCitDue16PctBani : Option Rat
  postExitFiscalLossBani : Option Nat
  cpfArt88NoticeDeadline : Option Day
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- `Art. 52(5)`: the BNR euro rate valid at the close of the financial year before `fiscalYear`, in lei for one
    euro. A published rate decides, and the rate the user gives is not looked at. Where the bank has not
    published it yet, the rate the user gives stands in: a rate of zero or less is the conflict `52102`, and
    without a rate the result is the `pendingAct` blocker. This is `Schedule.evalOr` for a rate given as a
    rational number. -/
def evalPreviousYearEndEurRate (fiscalYear : Nat) (givenRate : Option Rat) : Verdict Rat :=
  let published := RoFiscal.Parameters.ExchangeRates.bnrYearEndEurRate
  let yearEnd : Day := ymd ((fiscalYear : Int) - 1) 12 31
  match published.on yearEnd, givenRate with
  | .pendingAct _, some rate => if rate ≤ 0 then .blocked (.conflict 52102 52102) else .value rate
  | _, _ => Core.Verdict.bind (published.eval yearEnd) fun ron4 => .value ((ron4 : Rat) / 10000)

/-- Minimum count of fixed-asset or land transfers in a fiscal year that triggers adding transfer revenues
    to the Art. 52(1) exit turnover ceiling under `Art. 54(1)`: 1 in FY 2025 (`OUG nr. 115/2023 Art. LIII pct. 41`)
    and 2 (> 1) from FY 2026 (`OUG nr. 8/2026 Art. 6 pct. 24, Art. 10(3)`). -/
private def art54TransferInclusionMinCount : Schedule Nat :=
  { name := "art54TransferInclusionMinCount"
    earliest := { first := ymd 2025 1 1, value := 1, source := ⟨"OUG nr. 115/2023", "art. LIII pct. 41, art. 54 alin. (1)"⟩ }
    later := [{ first := ymd 2026 1 1, value := 2, source := ⟨"OUG nr. 8/2026", "art. 6 pct. 24, art. 10 alin. (3), art. 54 alin. (1)"⟩ }] }

/-- `Art. 52(1)-(7), 54(1), 54(3), 55(1)`, `OUG 115/2023 pct. 38, 41`, `OUG 8/2026 Art. 6 pct. 20, 21, 24 & Art. 10`,
    `HG Titlul III pct. 4^1`, `CPF Arts. 75, 82(6), 86, 88`, `CPC Art. 181(1) pt. 2 & (2)`:
    - FY `2025` Art. 54(1) cap basis uses Art. 53 taxable revenues (including even 1 taxable fixed-asset/land sale)
      against `250,000 EUR`; FY `2026+` (OUG 8/2026 Art. 10(5)) uses accounting turnover plus `> 1` same-subgroup
      fixed-asset or `> 1` land-plot transfer revenue against `100,000 EUR`; the ceiling in euro is read from its
      dated schedule, and a fiscal year before its first value is blocked with `beforeCoverage`; the ceiling is
      converted at `evalPreviousYearEndEurRate`, so a rate the user gives counts, and is checked, only where
      the bank has published none;
    - `Art. 52(3)` applies same-quarter CIT exit for FY `2025` (OUG 115/2023 pct. 38) and pre-`2026-01-26` Q1 2026,
      defers the `2026-01-26..2026-02-24` 30-day transitional straddle (`outOfScope 52302`), and applies following-quarter
      exit from `2026-02-25` onward (OUG 8/2026 Art. 6 pct. 21 & Art. 10(1)); a fiscal year before the stored
      text is blocked with `beforeCoverage`;
    - `Art. 55(1)` separates initial tax registration (`CPF Arts. 82(6), 86` — no blanket 15-day clock) from mid-year
      Art. 52 exits (`CPF Art. 88(1)` + `CPC Art. 181(1) pt. 2 & (2)` = **15 clear days = D+16**, CPF Art. 75 rolled). -/
def evalArt52MicroMidYearExitTriggersAndSettlement (f : Art52ExitFacts) :
    Verdict Art52ExitResult :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, none, none, none, none, [.inputFact "f_track" []]⟩
  | .turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 yr q ownOpt lnkOpt normOpt faCntOpt faRevOpt ldCntOpt ldRevOpt rateOpt =>
      Core.Verdict.bind
          (RoFiscal.Parameters.Companies.microEnterpriseExitRevenueCeiling.eval (ymd yr 1 1)) fun ceilingEur =>
      if q < 1 || q > 4 then
        .blocked (.conflict 52101 52101)
      else
        -- A rate given for a year the bank has not published is checked before any amount is asked.
        match evalPreviousYearEndEurRate yr rateOpt with
        | .blocked (.conflict a b) => .blocked (.conflict a b)
        | rateVerdict =>
          let minTransfers : Nat := (art54TransferInclusionMinCount.stepOn (ymd (yr : Int) 1 1)).value
          match ownOpt, lnkOpt, normOpt, faCntOpt, ldCntOpt with
          | some own, some lnk, some norm, some faCnt, some ldCnt =>
              if (faCnt == 0 && match faRevOpt with | some r => r > 0 | none => false) ||
                      (ldCnt == 0 && match ldRevOpt with | some r => r > 0 | none => false) then
                .blocked (.conflict 52103 52103)
              else
                let needFa : Bool := faCnt ≥ minTransfers
                let needLd : Bool := ldCnt ≥ minTransfers
                if (needFa && faRevOpt.isNone) || (needLd && ldRevOpt.isNone) then
                  let m : List FactKey :=
                    (if needFa && faRevOpt.isNone then
                      [.inputFact "f_track_turnover_and_linked_cap_art52_1_5_5_1_5_2_54_1_same_subgroup_fixed_assets_transfer_revenue_lei" []] else []) ++
                    (if needLd && ldRevOpt.isNone then
                      [.inputFact "f_track_turnover_and_linked_cap_art52_1_5_5_1_5_2_54_1_land_plots_transfer_revenue_lei" []] else [])
                  .value ⟨.needsEvidence, none, none, none, none, none, none, m⟩
                else
                  Core.Verdict.bind rateVerdict fun rate =>
                    let faAdd : Nat := if needFa then faRevOpt.getD 0 else 0
                    let ldAdd : Nat := if needLd then ldRevOpt.getD 0 else 0
                    let baseExclNormRat : Rat := ((own + lnk + faAdd + ldAdd : Nat) : Rat)
                    let flatNormRat : Rat := (norm : Rat) / 4
                    let cumNormRat : Rat := ((q : Rat) * (norm : Rat)) / 4
                    let totalFlatRat : Rat := baseExclNormRat + flatNormRat
                    let totalCumRat : Rat := baseExclNormRat + cumNormRat
                    let ceilingEurExactBani : Rat := ((ceilingEur * 100 : Nat) : Rat)
                    let ceilingBaniRat : Rat := ceilingEurExactBani * rate
                    let flatExceeds : Bool := decide (totalFlatRat > ceilingBaniRat)
                    let cumExceeds : Bool := decide (totalCumRat > ceilingBaniRat)
                    let exactTotalOpt : Option Rat :=
                      if q == 1 || norm == 0 then some totalFlatRat else none
                    if flatExceeds && cumExceeds then
                      .value ⟨.exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1, some yr, some q, exactTotalOpt, none, none, none, []⟩
                    else if !flatExceeds && !cumExceeds then
                      .value ⟨.remainsMicroNoExitTriggered, none, none, exactTotalOpt, none, none, none, []⟩
                    else
                      .value ⟨.disputedArt52_5_2LinkedPfaNormFractionBorderline, none, none, none, none, none, none, []⟩
          | _, _, _, _, _ =>
              let m : List FactKey :=
                (if ownOpt.isNone then
                  [.inputFact "f_track_turnover_and_linked_cap_art52_1_5_5_1_5_2_54_1_own_cumulative_turnover_lei" []] else []) ++
                (if lnkOpt.isNone then
                  [.inputFact "f_track_turnover_and_linked_cap_art52_1_5_5_1_5_2_54_1_linked_entities_turnover_lei" []] else []) ++
                (if normOpt.isNone then
                  [.inputFact "f_track_turnover_and_linked_cap_art52_1_5_5_1_5_2_54_1_linked_pfa_annual_income_norm_lei" []] else []) ++
                (if faCntOpt.isNone then
                  [.inputFact "f_track_turnover_and_linked_cap_art52_1_5_5_1_5_2_54_1_same_subgroup_fixed_assets_transferred_count" []] else []) ++
                (if ldCntOpt.isNone then
                  [.inputFact "f_track_turnover_and_linked_cap_art52_1_5_5_1_5_2_54_1_land_plots_transferred_count" []] else []) ++
                (if faCntOpt.any (fun c => c ≥ minTransfers) && faRevOpt.isNone then
                  [.inputFact "f_track_turnover_and_linked_cap_art52_1_5_5_1_5_2_54_1_same_subgroup_fixed_assets_transfer_revenue_lei" []] else []) ++
                (if ldCntOpt.any (fun c => c ≥ minTransfers) && ldRevOpt.isNone then
                  [.inputFact "f_track_turnover_and_linked_cap_art52_1_5_5_1_5_2_54_1_land_plots_transfer_revenue_lei" []] else [])
              .value ⟨.needsEvidence, none, none, none, none, none, none, m⟩
  | .lateAnnualFinancialStatementsArt52_2 oblOpt filedOpt q =>
      if q < 1 || q > 4 then
        .blocked (.conflict 52201 52201)
      else
        match oblOpt with
        | none =>
            .value ⟨.needsEvidence, none, none, none, none, none, none,
              [.inputFact "f_track_late_annual_financial_statements_art52_2_has_legal_filing_obligation" []]⟩
        | some false => .value ⟨.remainsMicroNoExitTriggered, none, none, none, none, none, none, []⟩
        | some true =>
            match filedOpt with
            | some true => .value ⟨.remainsMicroNoExitTriggered, none, none, none, none, none, none, []⟩
            | some false => .value ⟨.exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1, none, some q, none, none, none, none, []⟩
            | none =>
                .value ⟨.needsEvidence, none, none, none, none, none, none,
                  [.inputFact "f_track_late_annual_financial_statements_art52_2_filed_by_legal_deadline" []]⟩
  | .singleEmployeeCessationArt52_3 yr q cessDateOpt repOpt =>
      if yr < firstCoveredFiscalYear then
        .blocked (.beforeCoverage firstCoveredDay)
      else if q < 1 || q > 4 then
        .blocked (.conflict 52301 52301)
      else
        let dateMismatch : Bool :=
          match cessDateOpt with
          | none => false
          | some d =>
              let (dy, dm, _) := Core.dayToYmd d
              dy != (yr : Int) || monthToQuarter46 dm != q
        if dateMismatch then
          .blocked (.conflict 52302 52302)
        else
          match repOpt with
          | none =>
              .value ⟨.needsEvidence, none, none, none, none, none, none,
                [.inputFact "f_track_single_employee_cessation_art52_3_replaced_within30_days_qualifying_contract" []]⟩
          | some true => .value ⟨.remainsMicroNoExitTriggered, none, none, none, none, none, none, []⟩
          | some false =>
              if yr == 2025 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 21, Art. 10(1)
                -- Pre-OUG 8/2026 rule (OUG 115/2023 pct. 38): CIT applies starting in the SAME quarter.
                .value ⟨.exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1, some yr, some q, none, none, none, none, []⟩
              else if yr == 2026 && q == 1 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 21, Art. 10(1)
                -- OUG 8/2026 Art. 6 pct. 21 entered into force on 25 Feb 2026 (Art. 10(1)).
                match cessDateOpt with
                | none =>
                    .value ⟨.needsEvidence, none, none, none, none, none, none,
                      [.inputFact "f_track_single_employee_cessation_art52_3_cessation_date" []]⟩
                | some d =>
                    if d < ymd 2026 1 26 then
                      .value ⟨.exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1, some 2026, some 1, none, none, none, none, []⟩
                    else if d < ymd 2026 2 25 then
                      .blocked (.outOfScope 52302)
                    else
                      .value ⟨.exitsToTitleIICitFollowingQuarterAndNotifyCpfArt55_1, some 2026, some 2, none, none, none, none, []⟩
              else
                -- Post-OUG 8/2026 rule (from 2026 Q2 onward): CIT applies starting in the FOLLOWING quarter.
                if q < 4 then
                  .value ⟨.exitsToTitleIICitFollowingQuarterAndNotifyCpfArt55_1, some yr, some (q + 1), none, none, none, none, []⟩
                else
                  .value ⟨.exitsToTitleIICitNextFiscalYearQ4Cessation, some (yr + 1), some 1, none, none, none, none, []⟩
  | .excludedActivityCommencementArt52_4 q act =>
      if q < 1 || q > 4 then
        .blocked (.conflict 52401 52401)
      else
        match act with
        | .unknown =>
            .value ⟨.needsEvidence, none, none, none, none, none, none,
              [.inputFact "f_track_excluded_activity_commencement_art52_4_activity" []]⟩
        | .noneExcluded | .secondaryInsuranceIntermediaryAtMost15PctAllowed =>
            .value ⟨.remainsMicroNoExitTriggered, none, none, none, none, none, none, []⟩
        | .bankingArt47_3_f
        | .insuranceOrCapitalMarketsExceeding15PctArt47_3_g
        | .gamblingArt47_3_h
        | .oilAndGasExplorationOrExploitationArt47_3_i =>
            .value ⟨.exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1, none, some q, none, none, none, none, []⟩
  | .midYearMultipleMicroHoldingsArt52_7 multiOpt exitOpt q =>
      if q < 1 || q > 4 then
        .blocked (.conflict 52701 52701)
      else
        match multiOpt with
        | none =>
            .value ⟨.needsEvidence, none, none, none, none, none, none,
              [.inputFact "f_track_mid_year_multiple_micro_holdings_art52_7_shareholder_holds_over25_pct_in_multiple_micros" []]⟩
        | some false =>
            if exitOpt == some true then .blocked (.conflict 52702 52702)
            else .value ⟨.remainsMicroNoExitTriggered, none, none, none, none, none, none, []⟩
        | some true =>
            match exitOpt with
            | some true => .value ⟨.exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1, none, some q, none, none, none, none, []⟩
            | some false => .value ⟨.remainsMicroNoExitTriggered, none, none, none, none, none, none, []⟩
            | none =>
                .value ⟨.needsEvidence, none, none, none, none, none, none,
                  [.inputFact "f_track_mid_year_multiple_micro_holdings_art52_7_designated_to_exit_to_cit" []]⟩
  | .postExitCitSettlementArt52_6 revOpt expOpt =>
      match revOpt, expOpt with
      | some rev, some exp =>
          if rev ≥ exp then
            let profit : Nat := rev - exp
            let cit : Rat := ((profit : Rat) * 16) / 100
            .value ⟨.postExitCit16PctComputedArt52_6, none, none, none, some cit, some 0, none, []⟩
          else
            let loss : Nat := exp - rev
            .value ⟨.postExitFiscalLossZeroCitArt52_6, none, none, none, some 0, some loss, none, []⟩
      | _, _ =>
          let m : List FactKey :=
            (if revOpt.isNone then [.inputFact "f_track_post_exit_cit_settlement_art52_6_post_exit_revenues_lei" []] else []) ++
            (if expOpt.isNone then [.inputFact "f_track_post_exit_cit_settlement_art52_6_post_exit_deductible_expenses_lei" []] else [])
          .value ⟨.needsEvidence, none, none, none, none, none, none, m⟩
  | .cpfArt88ChangeNotificationArt55_1 evKind evDateOpt =>
      if evDateOpt.any (· < firstCoveredDay) then
        .blocked (.beforeCoverage firstCoveredDay)
      else
      match evKind with
      | .unknown =>
          .value ⟨.needsEvidence, none, none, none, none, none, none,
            [.inputFact "f_track_cpf_art88_change_notification_art55_1_event_kind" []]⟩
      | .newIncorporationMicroEntry =>
          -- Initial tax registration / tax-vector route is governed by CPF Arts. 82(6) & 86 / Trade Register (no blanket 15-day clock).
          .value ⟨.cpfArt82_86InitialRegistrationRouteRequiredNewMicroArt55_1, none, none, none, none, none, none, []⟩
      | .midYearArt52ExitToCit =>
          match evDateOpt with
          | none =>
              .value ⟨.needsEvidence, none, none, none, none, none, none,
                [.inputFact "f_track_cpf_art88_change_notification_art55_1_event_date" []]⟩
          | some evDay =>
              -- CPF Art. 75/88 + CPC Art. 181(1) pt. 2 & (2): 15 clear days = D + 16, rolled forward to working day.
              Core.Verdict.bind (evalNextWorkingDayVerdict (evDay + 16)) fun due =>
                .value ⟨.cpfArt88NoticeRequiredMidYearExitArt55_1, none, none, none, none, none, some due, []⟩

/-!
## 4. Articles 49, 51(1) & 53(1)-(2) — Micro Taxable Base (Separate Account 709) & Art. 53(2)(b) Profit-Tax Transition FX Treatment
Closes the transition-FX gap noted in `fiscal_code:49` and `fiscal_code:53(2)`.
-/

inductive Art53_2_bFxContext where
  | standardQuarterQ1ToQ3StayingMicro
  | q4OrFinalQuarterStayingMicro
  | exitingToTitleIICitInQ2ToQ4Art52
  | exitingToTitleIICitInQ1Art52
  | unknown
  deriving Repr, DecidableEq

structure Art49And53Facts where
  fiscalYear : Nat
  fxContext : Art53_2_bFxContext
  totalRevenuesBani : Option Nat
  art53_1DeductionsExcl709AndOverlapBani : Option Nat
  account709DiscountsGrantedBani : Option Nat
  account609DiscountsReceivedBani : Option Nat
  art53_2_c_dRecapturedReservesBani : Option Nat
  cumulativeFxIncomeBani : Option Nat
  cumulativeFxExpenseBani : Option Nat
  microTaxRatePct : Option Nat
  deriving Repr, DecidableEq

inductive Art53FxTreatmentStatus where
  | deferredNotIncludedInQ1ToQ3MicroBase
  | addedToQ4OrFinalQuarterMicroBaseArt53_2_b
  | revenueLikeItemInFirstCitQuarterQ2ToQ4Art53_2_b
  | excludedFromQ1CitRevenueLikeItemsArt53_2_b
  | needsEvidence
  deriving Repr, DecidableEq

structure Art49And53Result where
  fxTreatmentStatus : Art53FxTreatmentStatus
  favorableNetFxBani : Option Nat
  microTaxableBaseBani : Option Nat
  microTaxDueBani : Option Rat
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

private def isValidArt51RateForYear (yr rate : Nat) : Bool :=
  match RoFiscal.Parameters.Companies.microEnterpriseHigherTaxRate.on (ymd (yr : Int) 1 1) with
  | .inForce (some higher) _ => rate == 1 || rate == higher.num * 100 / higher.den
  | .inForce none _ => rate == 1
  | .beforeCoverage _ | .pendingAct _ => false

/-- `Art. 49, 51(1), 53(1)-(2)` & `HG Titlul III pct. 5`:
    - Enforces `Art. 51(1)` statutory rates: flat **1%** from FY `2026` onward, `1%` or `3%` for FY `2025`
      (the 2025 60,000 EUR / CAEN activity rate selection is an explicit external precondition); a fiscal year
      before the stored text is blocked with `beforeCoverage`;
    - Separates `Art. 53(1)(j)` post-invoice discounts granted (`account 709`, which may relate to prior-period
      sales and exceed current-quarter Class 7 credits) from ordinary current-revenue exclusions (`otherExcl ≤ rev`),
      evaluating the signed intermediate base before additions (`account 609`, recaptured reserves, Q4 FX) and
      clamping only the final base at zero, matching `TitleII_III.evalMicroTaxDue`;
    - Computes exact `Rat` microenterprise tax due without integer truncation. -/
def evalArt49And53MicroTaxBaseAndTransitionFx (f : Art49And53Facts) :
    Verdict Art49And53Result :=
  if f.fiscalYear < firstCoveredFiscalYear then
    .blocked (.beforeCoverage firstCoveredDay)
  else
    let favFxOpt : Option Nat :=
      match f.cumulativeFxIncomeBani, f.cumulativeFxExpenseBani with
      | some inc, some exp => some (if inc ≥ exp then inc - exp else 0)
      | _, _ => none
    let fxMissing : List FactKey :=
      (if f.cumulativeFxIncomeBani.isNone then [.inputFact "f_cumulative_fx_income_lei" []] else []) ++
      (if f.cumulativeFxExpenseBani.isNone then [.inputFact "f_cumulative_fx_expense_lei" []] else [])
    let baseMissing : List FactKey :=
      (if f.totalRevenuesBani.isNone then [.inputFact "f_total_revenues_lei" []] else []) ++
      (if f.art53_1DeductionsExcl709AndOverlapBani.isNone then
        [.inputFact "f_art53_1_deductions_excl709_and_overlap_lei" []] else []) ++
      (if f.account709DiscountsGrantedBani.isNone then [.inputFact "f_account709_discounts_granted_lei" []] else []) ++
      (if f.account609DiscountsReceivedBani.isNone then [.inputFact "f_account609_discounts_received_lei" []] else []) ++
      (if f.art53_2_c_dRecapturedReservesBani.isNone then
        [.inputFact "f_art53_2_c_d_recaptured_reserves_lei" []] else []) ++
      (if f.microTaxRatePct.isNone then [.inputFact "f_micro_tax_rate_pct" []] else [])
    match f.fxContext with
    | .unknown => .value ⟨.needsEvidence, favFxOpt, none, none, [.inputFact "f_fx_context" []]⟩
    | .exitingToTitleIICitInQ2ToQ4Art52 =>
        match favFxOpt with
        | some fav => .value ⟨.revenueLikeItemInFirstCitQuarterQ2ToQ4Art53_2_b, some fav, none, none, []⟩
        | none => .value ⟨.needsEvidence, none, none, none, fxMissing⟩
    | .exitingToTitleIICitInQ1Art52 =>
        match favFxOpt with
        | some fav => .value ⟨.excludedFromQ1CitRevenueLikeItemsArt53_2_b, some fav, none, none, []⟩
        | none => .value ⟨.needsEvidence, none, none, none, fxMissing⟩
    | .standardQuarterQ1ToQ3StayingMicro =>
        match f.totalRevenuesBani, f.art53_1DeductionsExcl709AndOverlapBani,
              f.account709DiscountsGrantedBani, f.account609DiscountsReceivedBani,
              f.art53_2_c_dRecapturedReservesBani, f.microTaxRatePct with
        | some rev, some otherExcl, some d709, some add609, some addRes, some rate =>
            if !isValidArt51RateForYear f.fiscalYear rate then
              .blocked (.conflict 51001 51001)
            else if otherExcl > rev then
              .blocked (.conflict 53101 53101)
            else
              let rawBase : Int := (rev : Int) - (otherExcl : Int) - (d709 : Int) + (add609 : Int) + (addRes : Int)
              let base : Nat := if rawBase ≤ 0 then 0 else rawBase.toNat
              let tax : Rat := ((base : Rat) * (rate : Rat)) / 100
              .value ⟨.deferredNotIncludedInQ1ToQ3MicroBase, favFxOpt, some base, some tax, []⟩
        | _, _, _, _, _, _ => .value ⟨.needsEvidence, favFxOpt, none, none, baseMissing⟩
    | .q4OrFinalQuarterStayingMicro =>
        match f.totalRevenuesBani, f.art53_1DeductionsExcl709AndOverlapBani,
              f.account709DiscountsGrantedBani, f.account609DiscountsReceivedBani,
              f.art53_2_c_dRecapturedReservesBani, favFxOpt, f.microTaxRatePct with
        | some rev, some otherExcl, some d709, some add609, some addRes, some fav, some rate =>
            if !isValidArt51RateForYear f.fiscalYear rate then
              .blocked (.conflict 51001 51001)
            else if otherExcl > rev then
              .blocked (.conflict 53101 53101)
            else
              let rawBase : Int := (rev : Int) - (otherExcl : Int) - (d709 : Int) + (add609 : Int) + (addRes : Int) + (fav : Int)
              let base : Nat := if rawBase ≤ 0 then 0 else rawBase.toNat
              let tax : Rat := ((base : Rat) * (rate : Rat)) / 100
              .value ⟨.addedToQ4OrFinalQuarterMicroBaseArt53_2_b, some fav, some base, some tax, []⟩
        | _, _, _, _, _, _, _ => .value ⟨.needsEvidence, favFxOpt, none, none, baseMissing ++ fxMissing⟩

/-!
## 5. Article 56(1), (1^3), (2), (2^3), (2^4), (2^5), (3), (4), (5) — Micro Filing/Payment, OUG 153 Q4, CPF Art. 155(2), D107, Redirection Excess, 2023 Cutoffs & State Budget
-/

inductive Art56Track where
  | standardQuarterlyFilingAndPaymentArt56_1_2_5
      (fiscalYear : Nat)
      (quarter : Nat)
      (appliesOug153Q4Extension : Option Bool)
  | sameYearLiquidationFilingAndPaymentArt56_3
      (liquidationStartDate : Option Day)
      (liquidationCloseDate : Option Day)
      (financialStatementsFilingDate : Option Day)
  | dissolutionWithoutLiquidationArt56_4
      (taxablePeriodEndDate : Option Day)
  | beneficiaryInfoReturnD107Art56_1_3
      (fiscalYear : Nat)
      (hasSponsorshipsOrCarriedForwardAmounts : Option Bool)
      (hasDualVocationalEducationScholarshipsLaw1_2011 : Option Bool)
      (hasUnicefOrIntlOrgGoodsFundsServicesArt56_2_2 : Option Bool)
      (switchedToProfitTaxInQ1 : Option Bool)
  | downwardRectificationRedirectionExcessArt56_2_3
      (originalTaxRectifiedDownward : Option Bool)
      (amountRedirectedBani : Option Nat)
      (revisedMaxAllowableRedirectionBani : Option Nat)
  | transitional2023RedirectionAndCarryforwardCutoffArt56_2_4_2_5
      (assessedFiscalYear : Nat)
      (is2023Redirection : Option Bool)
      (claimsCarryforwardSponsorshipOrCashRegister : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art56Facts where
  track : Art56Track
  deriving Repr, DecidableEq

inductive Art56OutcomeStatus where
  | quarterlyDeclarationPaymentToStateBudgetArt56_1_2_5
  | quarterlyQ4DeclarationPaymentOug153June25Art56_1
  | liquidationDeclarationAndPaymentByStatementsDateArt56_3
  | multiYearLiquidationOutsideArt56_3UseStandardQuarterly
  | dissolutionDeclarationAndPaymentByPeriodEndArt56_4
  | d107NotApplicableRepealedAfter2023Art56_1_3
  | excessRedirectionDueToStateBudgetArt56_2_3
  | noExcessRedirectionDueArt56_2_3
  | disallowedCarryforwardCutoffEndedAfter2023Art56_2_5
  | notApplicableNeither2023RedirectionNorCarryforwardArt56_2_4_2_5
  | needsEvidence
  deriving Repr, DecidableEq

structure Art56Result where
  outcomeStatus : Art56OutcomeStatus
  declarationAndPaymentDeadline : Option Day
  excessRedirectionDueBani : Option Nat
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- `Art. 56(1),(1^3),(2),(2^3)-(2^5),(3)-(5)`, `OUG 153/2020 Art. I(13), VI`, `HG Titlul III pct. 3`, `CPF Arts. 75 & 155(2)`:
    - Blocks a fiscal year before the stored text with `beforeCoverage` on every track that names a year;
    - Reconciles Q4 up to `2025` with `OUG 153/2020 Art. I(13)`, which its `Art. VI` applies "pentru perioada
      2021-2025" (`25 June` of year+1 when applicable), and `25 January` from `2026`;
    - Applies `CPF Art. 155(2)` Dec 21/19 pullback before ordinary forward rollover on central-authority deadlines
      (`Art. 56(3)` and `Art. 56(4)`), deferring (`outOfScope 56302`) if the pulled-back Dec 21/19 date precedes
      liquidation closure so advance performance is impossible;
    - Answers the `Art. 56(1^3)` D107 track for a covered year with "not applicable": the predicate paragraphs
      `(1^1)`, `(1^4)`, `(2^2)` were repealed from 1 January 2024 by `OUG 115/2023 Art. LIII pct. 43`;
    - Applies the `Art. 56(2^5)` cutoff to a covered year: a carryforward claimed after 2023 is disallowed, and a
      2023 redirection assessed in a later year is the conflict `56242`. -/
def evalArt56MicroFilingPaymentRedirectionAndTransitional (f : Art56Facts) :
    Verdict Art56Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, [.inputFact "f_track" []]⟩
  | .standardQuarterlyFilingAndPaymentArt56_1_2_5 yr q oug153Opt =>
      if yr < firstCoveredFiscalYear then
        .blocked (.beforeCoverage firstCoveredDay)
      else if q < 1 || q > 4 then
        .blocked (.conflict 56101 56101)
      else if q == 1 then
        Core.Verdict.bind (centralDueDay46 (ymd (yr : Int) 4 25)) fun d =>
          .value ⟨.quarterlyDeclarationPaymentToStateBudgetArt56_1_2_5, some d, none, []⟩
      else if q == 2 then
        Core.Verdict.bind (centralDueDay46 (ymd (yr : Int) 7 25)) fun d =>
          .value ⟨.quarterlyDeclarationPaymentToStateBudgetArt56_1_2_5, some d, none, []⟩
      else if q == 3 then
        Core.Verdict.bind (centralDueDay46 (ymd (yr : Int) 10 25)) fun d =>
          .value ⟨.quarterlyDeclarationPaymentToStateBudgetArt56_1_2_5, some d, none, []⟩
      else if yr ≤ 2025 then -- statutory-date: OUG nr. 153/2020 Art. I(13), Art. VI
        match oug153Opt with
        | none =>
            .value ⟨.needsEvidence, none, none,
              [.inputFact "f_track_standard_quarterly_filing_and_payment_art56_1_2_5_applies_oug153_q4_extension" []]⟩
        | some true =>
            Core.Verdict.bind (centralDueDay46 (ymd ((yr + 1 : Nat) : Int) 6 25)) fun d =>
              .value ⟨.quarterlyQ4DeclarationPaymentOug153June25Art56_1, some d, none, []⟩
        | some false =>
            Core.Verdict.bind (centralDueDay46 (ymd ((yr + 1 : Nat) : Int) 1 25)) fun d =>
              .value ⟨.quarterlyDeclarationPaymentToStateBudgetArt56_1_2_5, some d, none, []⟩
      else
        Core.Verdict.bind (centralDueDay46 (ymd ((yr + 1 : Nat) : Int) 1 25)) fun d =>
          .value ⟨.quarterlyDeclarationPaymentToStateBudgetArt56_1_2_5, some d, none, []⟩
  | .sameYearLiquidationFilingAndPaymentArt56_3 startOpt closeOpt fsOpt =>
      if startOpt.any (· < firstCoveredDay) then
        .blocked (.beforeCoverage firstCoveredDay)
      else
      match startOpt, closeOpt, fsOpt with
      | some st, some cl, some fs =>
          if cl < st || fs < cl then
            .blocked (.conflict 56301 56301)
          else
            let (stY, _, _) := Core.dayToYmd st
            let (clY, _, _) := Core.dayToYmd cl
            if stY == clY then
              Core.Verdict.bind (centralDueDay46 fs) fun d =>
                if d < cl then
                  .blocked (.outOfScope 56302)
                else
                  .value ⟨.liquidationDeclarationAndPaymentByStatementsDateArt56_3, some d, none, []⟩
            else
              .value ⟨.multiYearLiquidationOutsideArt56_3UseStandardQuarterly, none, none, []⟩
      | _, _, _ =>
          let m : List FactKey :=
            (if startOpt.isNone then
              [.inputFact "f_track_same_year_liquidation_filing_and_payment_art56_3_liquidation_start_date" []] else []) ++
            (if closeOpt.isNone then
              [.inputFact "f_track_same_year_liquidation_filing_and_payment_art56_3_liquidation_close_date" []] else []) ++
            (if fsOpt.isNone then
              [.inputFact "f_track_same_year_liquidation_filing_and_payment_art56_3_financial_statements_filing_date" []] else [])
          .value ⟨.needsEvidence, none, none, m⟩
  | .dissolutionWithoutLiquidationArt56_4 endOpt =>
      match endOpt with
      | some d =>
          if d < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay) else
          Core.Verdict.bind (centralDueDay46 d) fun eff =>
            .value ⟨.dissolutionDeclarationAndPaymentByPeriodEndArt56_4, some eff, none, []⟩
      | none =>
          .value ⟨.needsEvidence, none, none,
            [.inputFact "f_track_dissolution_without_liquidation_art56_4_taxable_period_end_date" []]⟩
  | .beneficiaryInfoReturnD107Art56_1_3 yr _ _ _ _ =>
      if yr < firstCoveredFiscalYear then
        .blocked (.beforeCoverage firstCoveredDay)
      else
        .value ⟨.d107NotApplicableRepealedAfter2023Art56_1_3, none, none, []⟩
  | .downwardRectificationRedirectionExcessArt56_2_3 rectOpt redOpt maxOpt =>
      match rectOpt with
      | some false => .value ⟨.noExcessRedirectionDueArt56_2_3, none, some 0, []⟩
      | none =>
          .value ⟨.needsEvidence, none, none,
            [.inputFact "f_track_downward_rectification_redirection_excess_art56_2_3_original_tax_rectified_downward" []]⟩
      | some true =>
          match redOpt, maxOpt with
          | some red, some mx =>
              if red > mx then
                .value ⟨.excessRedirectionDueToStateBudgetArt56_2_3, none, some (red - mx), []⟩
              else
                .value ⟨.noExcessRedirectionDueArt56_2_3, none, some 0, []⟩
          | _, _ =>
              let m : List FactKey :=
                (if redOpt.isNone then
                  [.inputFact "f_track_downward_rectification_redirection_excess_art56_2_3_amount_redirected_lei" []] else []) ++
                (if maxOpt.isNone then
                  [.inputFact "f_track_downward_rectification_redirection_excess_art56_2_3_revised_max_allowable_redirection_lei" []] else [])
              .value ⟨.needsEvidence, none, none, m⟩
  | .transitional2023RedirectionAndCarryforwardCutoffArt56_2_4_2_5 yr red2023Opt cfOpt =>
      if yr < firstCoveredFiscalYear then
        .blocked (.beforeCoverage firstCoveredDay)
      else if cfOpt == some true then
        .value ⟨.disallowedCarryforwardCutoffEndedAfter2023Art56_2_5, none, none, []⟩
      else if red2023Opt == some true then
        .blocked (.conflict 56242 56242)
      else
        match red2023Opt, cfOpt with
        | some false, some false =>
            .value ⟨.notApplicableNeither2023RedirectionNorCarryforwardArt56_2_4_2_5, none, none, []⟩
        | _, _ =>
            let m : List FactKey :=
              (if red2023Opt.isNone then
                [.inputFact "f_track_transitional2023_redirection_and_carryforward_cutoff_art56_2_4_2_5_is2023_redirection" []] else []) ++
              (if cfOpt.isNone then
                [.inputFact "f_track_transitional2023_redirection_and_carryforward_cutoff_art56_2_4_2_5_claims_carryforward_sponsorship_or_cash_register" []] else [])
            .value ⟨.needsEvidence, none, none, m⟩

/-!
## 6. Article 57(1)-(2) — Fiscal Depreciation Register (Art. 28 incl. Intangibles) & Dividend Tax Duties (Art. 43(2),(4),(5))
-/

inductive Art57Track where
  | fiscalDepreciationRecordsArt57_1
      (holdsDepreciableTangibleOrIntangibleAssetsArt28 : Option Bool)
      (maintainsArt28FiscalDepreciationRegister : Option Bool)
  | dividendPaidToRomanianLegalPersonArt57_2
      (distributionYear : Nat)
      (paidDividendsToRoLegalPerson : Option Bool)
      (payeeIsPrivateOrVoluntaryPensionFundArt43_5 : Option Bool)
      (meetsAllArt43_4CumulativeConditions : Option Bool)
      (grossDividendBani : Option Nat)
  | unknown
  deriving Repr, DecidableEq

structure Art57Facts where
  track : Art57Track
  deriving Repr, DecidableEq

inductive Art57OutcomeStatus where
  | compliantArt28FiscalDepreciationRegisterKeptArt57_1
  | breachMustMaintainArt28FiscalDepreciationRegisterArt57_1
  | notApplicableNoDepreciableAssetsOrNoRoCorporateDividends
  | mustDeclareWithholdAndPayDividendTaxPerArt43Art57_2
  | mustDeclareWithholdAndPayPensionFundDividendTaxArt43_5Art57_2
  | exemptDividendUnderArt43_4StillSubjectToArt43RulesArt57_2
  | needsEvidence
  deriving Repr, DecidableEq

structure Art57Result where
  outcomeStatus : Art57OutcomeStatus
  applicableDividendWithholdingRatePct : Option Nat
  dividendWithholdingDueBani : Option Rat
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- `Art. 57(1)-(2)`, `Art. 28` (incl. `Art. 28(9)` depreciable intangibles), `Art. 43(1)-(5)`, `Law 141/2025 Art. VII`:
    - Enforces Art. 28 fiscal depreciation register duties for both tangible fixed assets and depreciable intangibles;
    - Uses the rate in force on 1 January of the **distribution year**, read from its dated schedule as a whole
      percent (`OUG 156/2024 Art. LXIV pct. 1`, `Law 141/2025 Art. II pct. 1` and `Art. VII(1)(a),(2)`: 2025 interim
      distributions paid in 2026 keep 10%); a distribution year before the first stored rate is blocked with
      `beforeCoverage`;
    - Explicitly separates `Art. 43(5)` private/voluntary pension fund payees (always taxed under Art. 43(2)-(3),
      blocking contradictory Art. 43(4) holding claims) from `Art. 43(4)` corporate payees meeting ALL cumulative
      holding, legal-form, and corporate/substitute-tax conditions for both recipient and payer. -/
def evalArt57MicroDepreciationAndDividendWithholdingApplicability (f : Art57Facts) :
    Verdict Art57Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, [.inputFact "f_track" []]⟩
  | .fiscalDepreciationRecordsArt57_1 assetsOpt regOpt =>
      match assetsOpt with
      | some false => .value ⟨.notApplicableNoDepreciableAssetsOrNoRoCorporateDividends, none, none, []⟩
      | none =>
          .value ⟨.needsEvidence, none, none,
            [.inputFact "f_track_fiscal_depreciation_records_art57_1_holds_depreciable_tangible_or_intangible_assets_art28" []]⟩
      | some true =>
          match regOpt with
          | some true => .value ⟨.compliantArt28FiscalDepreciationRegisterKeptArt57_1, none, none, []⟩
          | some false => .value ⟨.breachMustMaintainArt28FiscalDepreciationRegisterArt57_1, none, none, []⟩
          | none =>
              .value ⟨.needsEvidence, none, none,
                [.inputFact "f_track_fiscal_depreciation_records_art57_1_maintains_art28_fiscal_depreciation_register" []]⟩
  | .dividendPaidToRomanianLegalPersonArt57_2 yr paidOpt pensionOpt exOpt grossOpt =>
      Core.Verdict.bind
          (RoFiscal.Parameters.Companies.companyDividendTaxRate.eval (ymd yr 1 1)) fun whtRate =>
          match paidOpt with
          | some false => .value ⟨.notApplicableNoDepreciableAssetsOrNoRoCorporateDividends, none, none, []⟩
          | none =>
              .value ⟨.needsEvidence, none, none,
                [.inputFact "f_track_dividend_paid_to_romanian_legal_person_art57_2_paid_dividends_to_ro_legal_person" []]⟩
          | some true =>
              if pensionOpt == some true && exOpt == some true then
                .blocked (.conflict 57201 57201)
              else
                let rate : Nat := whtRate.num * 100 / whtRate.den
                match pensionOpt with
                | none =>
                    .value ⟨.needsEvidence, none, none,
                      [.inputFact "f_track_dividend_paid_to_romanian_legal_person_art57_2_payee_is_private_or_voluntary_pension_fund_art43_5" []]⟩
                | some true =>
                    match grossOpt with
                    | none =>
                        .value ⟨.needsEvidence, some rate, none,
                          [.inputFact "f_track_dividend_paid_to_romanian_legal_person_art57_2_gross_dividend_lei" []]⟩
                    | some gross =>
                        let wht : Rat := (gross : Rat) * whtRate.toRat
                        .value ⟨.mustDeclareWithholdAndPayPensionFundDividendTaxArt43_5Art57_2, some rate, some wht, []⟩
                | some false =>
                    match exOpt with
                    | some true =>
                        .value ⟨.exemptDividendUnderArt43_4StillSubjectToArt43RulesArt57_2, some 0, some 0, []⟩
                    | some false =>
                        match grossOpt with
                        | none =>
                            .value ⟨.needsEvidence, some rate, none,
                              [.inputFact "f_track_dividend_paid_to_romanian_legal_person_art57_2_gross_dividend_lei" []]⟩
                        | some gross =>
                            let wht : Rat := (gross : Rat) * whtRate.toRat
                            .value ⟨.mustDeclareWithholdAndPayDividendTaxPerArt43Art57_2, some rate, some wht, []⟩
                    | none =>
                        .value ⟨.needsEvidence, none, none,
                          [.inputFact "f_track_dividend_paid_to_romanian_legal_person_art57_2_meets_all_art43_4_cumulative_conditions" []]⟩

/-!
## 7. Lean Kernel Invariants (`∀`) & Concrete Regressions
-/

/-- **U1 (`Art. 50(1)`)**: For any calendar year from `firstCoveredFiscalYear`, a microenterprise existing
    throughout the calendar year has fiscal year `1 January yr` through `31 December yr`. -/
theorem art50_1_full_calendar_year (yr : Nat) (hlo : firstCoveredFiscalYear ≤ yr) :
    evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.fiscalYearDeterminationArt50 yr none none⟩ =
      .value ⟨.fullCalendarFiscalYearArt50_1,
              some (ymd (yr : Int) 1 1),
              some (ymd (yr : Int) 12 31),
              none, []⟩ := by
  have h1 : ¬ yr < 2025 := by unfold firstCoveredFiscalYear at hlo; omega
  simp [evalArt47And50MicroFiscalYearAndEligibilityRules, firstCoveredFiscalYear, h1]

/-- **U2 (`Art. 52(4)`)**: Commencing gambling activities under Art. 47(3)(h) in quarter `q ∈ [1, 4]`
    triggers Title II CIT from quarter `q`. -/
theorem art52_4_gambling_exits_same_quarter (q : Nat) (h1 : 1 ≤ q) (h4 : q ≤ 4) :
    evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.excludedActivityCommencementArt52_4 q .gamblingArt47_3_h⟩ =
      .value ⟨.exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1, none, some q, none, none, none, none, []⟩ := by
  simp [evalArt52MicroMidYearExitTriggersAndSettlement]
  omega

/-- **U3 (`Art. 53(2)(b)`)**: For any covered fiscal year `yr ≥ 2025`, on a Q1 Art. 52 exit to
    Title II CIT, cumulative favorable FX differences are excluded from Q1 CIT revenue-like items. -/
theorem art53_2_b_q1_exit_excludes_fx
    (yr : Nat) (hlo : 2025 ≤ yr)
    (rev ded d709 d609 res rate : Option Nat) (fxInc fxExp : Nat) :
    evalArt49And53MicroTaxBaseAndTransitionFx
      ⟨yr, .exitingToTitleIICitInQ1Art52, rev, ded, d709, d609, res, some fxInc, some fxExp, rate⟩ =
      .value ⟨.excludedFromQ1CitRevenueLikeItemsArt53_2_b,
              some (if fxInc ≥ fxExp then fxInc - fxExp else 0), none, none, []⟩ := by
  have h1 : ¬ yr < 2025 := by omega
  simp [evalArt49And53MicroTaxBaseAndTransitionFx, firstCoveredFiscalYear, h1]

/-- **U4 (`Art. 56(2^5)`)**: Claiming carried-forward sponsorship/scholarship or electronic cash-register
    deductions in any fiscal year from `firstCoveredFiscalYear` is disallowed. -/
theorem art56_2_5_carryforward_disallowed_after_2023
    (yr : Nat) (hlo : firstCoveredFiscalYear ≤ yr) (rOpt : Option Bool) :
    evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.transitional2023RedirectionAndCarryforwardCutoffArt56_2_4_2_5 yr rOpt (some true)⟩ =
      .value ⟨.disallowedCarryforwardCutoffEndedAfter2023Art56_2_5, none, none, []⟩ := by
  have h1 : ¬ yr < 2025 := by unfold firstCoveredFiscalYear at hlo; omega
  simp [evalArt56MicroFilingPaymentRedirectionAndTransitional, firstCoveredFiscalYear, h1]

/-- **U5 (`Art. 57(1)`)**: A microenterprise holding depreciable Art. 28 assets (tangible or
    intangible) that fails to maintain an Art. 28 register is in breach of Art. 57(1). -/
theorem art57_1_missing_depreciation_register_breach :
    evalArt57MicroDepreciationAndDividendWithholdingApplicability
      ⟨.fiscalDepreciationRecordsArt57_1 (some true) (some false)⟩ =
      .value ⟨.breachMustMaintainArt28FiscalDepreciationRegisterArt57_1, none, none, []⟩ := by
  rfl

/-- **U6 (`Art. 54(4)`)**: For `yr ≥ 2025`, CAEN codes 5611, 5612, and 5622 qualify for
    Art. 48(2^2) consideration under Art. 54(4). -/
theorem art54_4_caen_food_service_from_2025
    (yr : Nat) (hlo : 2025 ≤ yr) (caen : Nat)
    (hcaen : caen = 5611 ∨ caen = 5612 ∨ caen = 5622) :
    evalArt47And50MicroFiscalYearAndEligibilityRules ⟨.caenFoodServiceExtensionArt54_4 yr caen⟩ =
      .value ⟨.qualifiesForArt48_2_2ViaCaen5611_5612_5622From2025Art54_4, none, none, none, []⟩ := by
  have h1 : ¬ yr < 2025 := by omega
  rcases hcaen with rfl | rfl | rfl <;>
    simp [evalArt47And50MicroFiscalYearAndEligibilityRules, firstCoveredFiscalYear, h1]

/-- **U7 (`Art. 51(1)`)**: For `yr ≥ 2026`, the repealed 3% rate is rejected on staying-micro
    Q1–Q3 tax calculations. -/
theorem art51_1_rejects_repealed_3pct_from_2026
    (yr rev ded d709 d609 res : Nat) (hlo : 2026 ≤ yr) :
    evalArt49And53MicroTaxBaseAndTransitionFx
      ⟨yr, .standardQuarterQ1ToQ3StayingMicro, some rev, some ded, some d709, some d609, some res, none, none, some 3⟩ =
      .blocked (.conflict 51001 51001) := by
  have h1 : ¬ yr < 2025 := by omega
  have hday26 : ymd 2026 1 1 ≤ ymd (yr : Int) 1 1 := ymd_jan1_le (by omega)
  have hday25 : ymd 2025 1 1 ≤ ymd (yr : Int) 1 1 := ymd_jan1_le (by omega)
  have hnot25 : ¬ ymd (yr : Int) 1 1 < ymd 2025 1 1 := Int.not_lt.mpr hday25
  have hrate : isValidArt51RateForYear yr 3 = false := by
    unfold isValidArt51RateForYear Schedule.on Schedule.stepOn
    simp [RoFiscal.Parameters.Companies.microEnterpriseHigherTaxRate, hnot25, hday26]
  simp [evalArt49And53MicroTaxBaseAndTransitionFx, firstCoveredFiscalYear, h1, hrate]

/-- **U8 (`Art. 46^1(4^2)`)**: For any H2 2025 booking date `opDay ∈ [2025-07-01, 2025-12-31]` and
    any non-zero delta `d` where both original (`orig ≥ 0`) and adjusted (`orig + d ≥ 0`) H1 2025 bases
    stay non-negative, the rectified tax delta is exact `((d : Rat) * 2) / 100`. -/
theorem art46_1_4_2_exact_rat_delta_nonneg_bases
    (opDay : Day) (hlo : ymd 2025 7 1 ≤ opDay) (hhi : opDay ≤ ymd 2025 12 31)
    (orig d : Int) (hd : d ≠ 0) (horig : 0 ≤ orig) (hadj : 0 ≤ orig + d) :
    evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.h2_2025AdjustmentAffectingH1_2025Art46_1_4_2 (some true) (some opDay) (some orig) (some d)⟩ =
      .value ⟨.mustRecalculateH1_2025At2PctAndFileAmendedReturnArt46_1_4_2,
              some d, some (((d : Rat) * 2) / 100), none, []⟩ := by
  have hnot1 : ¬ orig < 0 := by omega
  have hnot2 : ¬ orig + d < 0 := by omega
  have hcov : ¬ opDay < firstCoveredDay :=
    Int.not_lt.mpr (Int.le_trans (by decide : firstCoveredDay ≤ ymd 2025 7 1) hlo)
  simp [evalArt46s1BankTurnoverDeclarationAndH1Rectification, hlo, hhi, hd, hnot1, hnot2, hcov]

/-- Kernel-checked concrete regressions covering core rules and every astra-1 review counterexample. -/
theorem art46s1_57_checks :
    -- 1. Art. 46^1(3): Q4 2025 due 2026-03-25; modified FY rejected per Law 82/1991 Art. 27(3)-(4) (ModBefore/ModFar)
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.quarterlyTurnoverAndFilingArt46_1_2_3 2025 4 none (some 10000000)⟩ =
      .value ⟨.quarterlyDeclarationAndPaymentRequiredArt46_1_3, some 10000000, none, some (ymd 2026 3 25), []⟩) ∧
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.quarterlyTurnoverAndFilingArt46_1_2_3 2026 1 (some (ymd 2025 1 17)) (some 10000000)⟩ =
      .blocked (.outOfScope 46102)) ∧
    -- 2. Art. 46^1(4^2): OldH1Cross (orig 11,000, delta -30,000 -> -19,000) defers honestly; non-negative base computes exact Rat
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.h2_2025AdjustmentAffectingH1_2025Art46_1_4_2 (some true) (some (ymd 2025 10 25)) (some 1100000) (some (-3000000))⟩ =
      .value ⟨.h1_2025NegativeBaseZeroCrossingNeedsStatutoryVerificationArt46_1_4_2, some (-3000000), none, none, []⟩) ∧
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.h2_2025AdjustmentAffectingH1_2025Art46_1_4_2 (some true) (some (ymd 2025 10 1)) (some 1000000) (some (-1))⟩ =
      .value ⟨.mustRecalculateH1_2025At2PctAndFileAmendedReturnArt46_1_4_2, some (-1), some ((-1 : Rat) / 50), none, []⟩) ∧
    -- 3. Art. 50 ZeroYear and the Art. 54^1 track (fiscal year 2024) are before coverage
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.fiscalYearDeterminationArt50 0 none none⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.transitional2024FinancialStatementsArt54_1 (some true) (some (ymd 2024 4 1))⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    -- 4. Art. 52(3): Job2025Q3 starts CIT in Q3 2025 (OUG 115/2023); Job2000Q1 before coverage; 2026 Q2 starts Q3 (OUG 8/2026)
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.singleEmployeeCessationArt52_3 2025 3 none (some false)⟩ =
      .value ⟨.exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1, some 2025, some 3, none, none, none, none, []⟩) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.singleEmployeeCessationArt52_3 2000 1 none (some false)⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.singleEmployeeCessationArt52_3 2026 2 none (some false)⟩ =
      .value ⟨.exitsToTitleIICitFollowingQuarterAndNotifyCpfArt55_1, some 2026, some 3, none, none, none, none, []⟩) ∧
    -- Exact limits: 100,000 and 250,000 EUR stay within the ceiling; 26 January and 25 February 2026 split the Art. 52(3) regimes
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.transitional2025Vs2026CeilingAndConsultancyArt54_3 2026 (some 100000) (some 0)⟩ =
      .value ⟨.within2026Ceiling100kEurArt54_3, none, none, none, []⟩) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.transitional2025Vs2026CeilingAndConsultancyArt54_3 2025 (some 250000) (some 0)⟩ =
      .value ⟨.within2025Ceiling250kEurConsultancyConditionWaivedArt54_3, none, none, none, []⟩) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2026 3 (some 50000000) (some 0) (some 0)
         (some 0) none (some 0) none (some (5 : Rat))⟩ =
      .value ⟨.remainsMicroNoExitTriggered, none, none, some (50000000 : Rat), none, none, none, []⟩) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.singleEmployeeCessationArt52_3 2026 1 (some (ymd 2026 1 26)) (some false)⟩ =
      .blocked (.outOfScope 52302)) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.singleEmployeeCessationArt52_3 2026 1 (some (ymd 2026 2 25)) (some false)⟩ =
      .value ⟨.exitsToTitleIICitFollowingQuarterAndNotifyCpfArt55_1, some 2026, some 2, none, none, none, none, []⟩) ∧
    -- 5. Art. 54(1): OneAsset2025 (1,250,000 + 1 equipment sale 7,500 @ 5) -> 1,257,500 exceeds 250k EUR cap!
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2025 3 (some 125000000) (some 0) (some 0)
         (some 1) (some 750000) (some 0) none (some (5 : Rat))⟩ =
      .value ⟨.exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1, some 2025, some 3, some (125750000 : Rat), none, none, none, []⟩) ∧
    -- 6. Art. 55(1): ExitJan (2026-01-05 -> 2026-01-21) & ExitFri (2026-07-02 -> 2026-07-20) via 15 clear days (D+16)
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.cpfArt88ChangeNotificationArt55_1 .midYearArt52ExitToCit (some (ymd 2026 1 5))⟩ =
      .value ⟨.cpfArt88NoticeRequiredMidYearExitArt55_1, none, none, none, none, none, some (ymd 2026 1 21), []⟩) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.cpfArt88ChangeNotificationArt55_1 .midYearArt52ExitToCit (some (ymd 2026 7 2))⟩ =
      .value ⟨.cpfArt88NoticeRequiredMidYearExitArt55_1, none, none, none, none, none, some (ymd 2026 7 20), []⟩) ∧
    -- 7. Art. 53: Acct709 (rev 100, d709 120, add609 50 @ 1%) -> base 30, tax 0.30; FX exits before coverage (Exit12015/Exit22019) blocked
    (evalArt49And53MicroTaxBaseAndTransitionFx
      ⟨2026, .standardQuarterQ1ToQ3StayingMicro, some 10000, some 0, some 12000, some 5000, some 0, none, none, some 1⟩ =
      .value ⟨.deferredNotIncludedInQ1ToQ3MicroBase, none, some 3000, some (30 : Rat), []⟩) ∧
    (evalArt49And53MicroTaxBaseAndTransitionFx
      ⟨2015, .exitingToTitleIICitInQ1Art52, none, none, none, none, none, some 100000, some 20000, none⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt49And53MicroTaxBaseAndTransitionFx
      ⟨2019, .exitingToTitleIICitInQ2ToQ4Art52, none, none, none, none, none, some 100000, some 20000, none⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    -- 8. Art. 56: EndYear (2025-12-25 -> 2025-12-19) & LiqDec (2026-12-25 -> 2026-12-21)
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.dissolutionWithoutLiquidationArt56_4 (some (ymd 2025 12 25))⟩ =
      .value ⟨.dissolutionDeclarationAndPaymentByPeriodEndArt56_4, some (ymd 2025 12 19), none, []⟩) ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.sameYearLiquidationFilingAndPaymentArt56_3 (some (ymd 2026 10 1)) (some (ymd 2026 12 15)) (some (ymd 2026 12 25))⟩ =
      .value ⟨.liquidationDeclarationAndPaymentByStatementsDateArt56_3, some (ymd 2026 12 21), none, []⟩) ∧
    -- 9. Art. 57(2): 2025 distribution = 10% (1,000 on 10,000); Art. 43(5) pension fund taxed even without Art. 43(4)
    (evalArt57MicroDepreciationAndDividendWithholdingApplicability
      ⟨.dividendPaidToRomanianLegalPersonArt57_2 2025 (some true) (some false) (some false) (some 1000000)⟩ =
      .value ⟨.mustDeclareWithholdAndPayDividendTaxPerArt43Art57_2, some 10, some (100000 : Rat), []⟩) ∧
    (evalArt57MicroDepreciationAndDividendWithholdingApplicability
      ⟨.dividendPaidToRomanianLegalPersonArt57_2 2026 (some true) (some true) none (some 1000000)⟩ =
      .value ⟨.mustDeclareWithholdAndPayPensionFundDividendTaxArt43_5Art57_2, some 16, some (160000 : Rat), []⟩) := by
  decide +kernel

/-- `Art. 52(5)`: a published rate decides, and a rate the user gives stands in only where the bank has
    published none. The exit test of 2027 without a rate is a pending act. A given rate of zero is not looked
    at for 2025 and 2026, whose rates are published, and is a conflict for 2027. -/
theorem previous_year_end_rate_follows_the_bank :
    evalPreviousYearEndEurRate 2025 none = .value (49741 / 10000) ∧
    evalPreviousYearEndEurRate 2026 (some 5) = .value (50985 / 10000) ∧
    evalPreviousYearEndEurRate 2027 (some (51 / 10)) = .value (51 / 10) ∧
    evalPreviousYearEndEurRate 2027 none = .blocked (.pendingAct "bnrYearEndEurRate" (ymd 2026 12 31)) ∧
    evalPreviousYearEndEurRate 2025 (some 0) = .value (49741 / 10000) ∧
    evalPreviousYearEndEurRate 2026 (some 0) = .value (50985 / 10000) ∧
    evalPreviousYearEndEurRate 2027 (some 0) = .blocked (.conflict 52102 52102) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2026 1 (some 50500000) (some 0) (some 0) (some 0) none (some 0) none
        (some 0)⟩ =
      .value ⟨.remainsMicroNoExitTriggered, none, none, some 50500000, none, none, none, []⟩) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2027 1 (some 51000000) (some 0) (some 0) (some 0) none (some 0) none
        (some 0)⟩ =
      .blocked (.conflict 52102 52102)) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2026 1 (some 50500000) (some 0) (some 0) (some 0) none (some 0) none
        (some 5)⟩ =
      .value ⟨.remainsMicroNoExitTriggered, none, none, some 50500000, none, none, none, []⟩) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2027 1 (some 51000000) (some 0) (some 0) (some 0) none (some 0) none
        none⟩ =
      .blocked (.pendingAct "bnrYearEndEurRate" (ymd 2026 12 31))) := by
  decide +kernel

/-- The stored law dates decide the year tests:
    - the ceilings of `Art. 54(3)` and `Art. 52(1)` come from their schedules: 250,000 EUR for 2025, 100,000 EUR
      for 2026 and, with no end date, for 2027;
    - the `Art. 57(2)` dividend rate comes from its schedule: 10% for 2025, 16% for 2026 and 2027;
    - a fiscal year before the stored text is blocked with `beforeCoverage` on every track that names a year: the
      `Art. 50` year, the `Art. 54(4)` CAEN extension, the `Art. 56` quarterly return, the D107 return and the
      `Art. 56(2^5)` cutoff answer for 2025 and are blocked for 2024, 2023 and 2016;
    - Q4 of 2025 with the `OUG 153/2020` option is due on 25 June 2026, and Q4 of 2026 on 25 January 2027;
    - the `Art. 46^1` rate is published up to 31 December 2028: the quarters of 2027 and 2028 have their return and
      deadline, and a quarter of 2029 is a pending act of the rate. -/
theorem year_tests_follow_the_stored_law :
    firstCoveredDay = ymd 2025 1 1 ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules ⟨.fiscalYearDeterminationArt50 2024 none none⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules ⟨.fiscalYearDeterminationArt50 2025 none none⟩ =
      .value ⟨.fullCalendarFiscalYearArt50_1, some (ymd 2025 1 1), some (ymd 2025 12 31), none, []⟩) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules ⟨.caenFoodServiceExtensionArt54_4 2024 5611⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules ⟨.caenFoodServiceExtensionArt54_4 2025 5611⟩ =
      .value ⟨.qualifiesForArt48_2_2ViaCaen5611_5612_5622From2025Art54_4, none, none, none, []⟩) ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.standardQuarterlyFilingAndPaymentArt56_1_2_5 2024 4 (some true)⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.standardQuarterlyFilingAndPaymentArt56_1_2_5 2025 4 (some true)⟩ =
      .value ⟨.quarterlyQ4DeclarationPaymentOug153June25Art56_1, some (ymd 2026 6 25), none, []⟩) ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.standardQuarterlyFilingAndPaymentArt56_1_2_5 2026 4 (some true)⟩ =
      .value ⟨.quarterlyDeclarationPaymentToStateBudgetArt56_1_2_5, some (ymd 2027 1 25), none, []⟩) ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.beneficiaryInfoReturnD107Art56_1_3 2023 (some true) (some false) (some false) (some false)⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.beneficiaryInfoReturnD107Art56_1_3 2025 (some true) (some false) (some false) (some false)⟩ =
      .value ⟨.d107NotApplicableRepealedAfter2023Art56_1_3, none, none, []⟩) ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.transitional2023RedirectionAndCarryforwardCutoffArt56_2_4_2_5 2016 (some false) (some true)⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.transitional2023RedirectionAndCarryforwardCutoffArt56_2_4_2_5 2023 (some true) (some false)⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.transitional2023RedirectionAndCarryforwardCutoffArt56_2_4_2_5 2025 (some false) (some true)⟩ =
      .value ⟨.disallowedCarryforwardCutoffEndedAfter2023Art56_2_5, none, none, []⟩) ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.transitional2023RedirectionAndCarryforwardCutoffArt56_2_4_2_5 2025 (some true) (some false)⟩ =
      .blocked (.conflict 56242 56242)) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.transitional2025Vs2026CeilingAndConsultancyArt54_3 2025 (some 250000) (some 0)⟩ =
      .value ⟨.within2025Ceiling250kEurConsultancyConditionWaivedArt54_3, none, none, none, []⟩) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.transitional2025Vs2026CeilingAndConsultancyArt54_3 2025 (some 250000) (some 1)⟩ =
      .value ⟨.exceeds2025Ceiling250kEurArt54_3, none, none, none, []⟩) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.transitional2025Vs2026CeilingAndConsultancyArt54_3 2026 (some 100000) (some 0)⟩ =
      .value ⟨.within2026Ceiling100kEurArt54_3, none, none, none, []⟩) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.transitional2025Vs2026CeilingAndConsultancyArt54_3 2027 (some 100000) (some 0)⟩ =
      .value ⟨.within2026Ceiling100kEurArt54_3, none, none, none, []⟩) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.transitional2025Vs2026CeilingAndConsultancyArt54_3 2027 (some 100000) (some 1)⟩ =
      .value ⟨.exceeds2026Ceiling100kEurArt54_3, none, none, none, []⟩) ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.transitional2025Vs2026CeilingAndConsultancyArt54_3 2024 (some 100000) (some 0)⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2027 1 (some 51000000) (some 0) (some 0) (some 0) none (some 0) none
        (some (51 / 10))⟩ =
      .value ⟨.remainsMicroNoExitTriggered, none, none, some 51000000, none, none, none, []⟩) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2027 1 (some 51000001) (some 0) (some 0) (some 0) none (some 0) none
        (some (51 / 10))⟩ =
      .value ⟨.exitsToTitleIICitSameQuarterAndNotifyCpfArt55_1, some 2027, some 1, some 51000001, none, none, none, []⟩) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2024 1 (some 51000000) (some 0) (some 0) (some 0) none (some 0) none
        (some (51 / 10))⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.singleEmployeeCessationArt52_3 2024 1 none (some false)⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt57MicroDepreciationAndDividendWithholdingApplicability
      ⟨.dividendPaidToRomanianLegalPersonArt57_2 2025 (some true) (some false) (some false) (some 1000000)⟩ =
      .value ⟨.mustDeclareWithholdAndPayDividendTaxPerArt43Art57_2, some 10, some 100000, []⟩) ∧
    (evalArt57MicroDepreciationAndDividendWithholdingApplicability
      ⟨.dividendPaidToRomanianLegalPersonArt57_2 2026 (some true) (some false) (some false) (some 1000000)⟩ =
      .value ⟨.mustDeclareWithholdAndPayDividendTaxPerArt43Art57_2, some 16, some 160000, []⟩) ∧
    (evalArt57MicroDepreciationAndDividendWithholdingApplicability
      ⟨.dividendPaidToRomanianLegalPersonArt57_2 2027 (some true) (some false) (some false) (some 1000000)⟩ =
      .value ⟨.mustDeclareWithholdAndPayDividendTaxPerArt43Art57_2, some 16, some 160000, []⟩) ∧
    (evalArt57MicroDepreciationAndDividendWithholdingApplicability
      ⟨.dividendPaidToRomanianLegalPersonArt57_2 2024 (some true) (some false) (some false) (some 1000000)⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt49And53MicroTaxBaseAndTransitionFx
      ⟨2024, .exitingToTitleIICitInQ1Art52, none, none, none, none, none, some 100000, some 20000, none⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.quarterlyTurnoverAndFilingArt46_1_2_3 2024 1 none none⟩ =
      .blocked (.beforeCoverage firstCoveredDay)) ∧
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.quarterlyTurnoverAndFilingArt46_1_2_3 2027 1 none (some 10000000)⟩ =
      .value ⟨.quarterlyDeclarationAndPaymentRequiredArt46_1_3, some 10000000, none, some (ymd 2027 4 26), []⟩) ∧
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.quarterlyTurnoverAndFilingArt46_1_2_3 2028 4 none (some 10000000)⟩ =
      .value ⟨.quarterlyDeclarationAndPaymentRequiredArt46_1_3, some 10000000, none, some (ymd 2029 3 26), []⟩) ∧
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.quarterlyTurnoverAndFilingArt46_1_2_3 2029 1 none none⟩ =
      .blocked (.pendingAct "creditInstitutionTurnoverTaxRate" (ymd 2029 1 1))) ∧
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.quarterlyTurnoverAndFilingArt46_1_2_3 2029 1 none (some 10000000)⟩ =
      .blocked (.pendingAct "creditInstitutionTurnoverTaxRate" (ymd 2029 1 1))) ∧
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.quarterlyTurnoverAndFilingArt46_1_2_3 2026 4 none (some 10000000)⟩ =
      .value ⟨.quarterlyDeclarationAndPaymentRequiredArt46_1_3, some 10000000, none, some (ymd 2027 3 25), []⟩) := by
  decide +kernel

/-- Every rule of the module tests the date its provision names against coverage before it validates, asks
    or computes: the fiscal year of a quarter, the day of an operation, the day of an exit, the first day of a
    liquidation and the end of a dissolution period. A 2024 date answers `beforeCoverage` where it used to
    answer a conflict, an evidence question or a deadline. For a year whose BNR rate is not published, a given
    rate of zero is refused before any amount is asked. -/
theorem coverage_comes_before_every_answer :
    evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.quarterlyTurnoverAndFilingArt46_1_2_3 2024 0 none none⟩ = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.h2_2025AdjustmentAffectingH1_2025Art46_1_4_2 (some true) (some (ymd 2024 12 31)) none none⟩ =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2024 0 none none none none none none none none⟩ =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.singleEmployeeCessationArt52_3 2024 0 none none⟩ = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.cpfArt88ChangeNotificationArt55_1 .midYearArt52ExitToCit (some (ymd 2024 12 31))⟩ =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2027 1 (some 51000000) (some 0) (some 0) (some 2) none (some 0) none
        (some 0)⟩ =
      .blocked (.conflict 52102 52102) ∧
    evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.turnoverAndLinkedCapArt52_1_5_5_1_5_2_54_1 2027 1 (some 51000000) (some 0) (some 0) (some 2) none (some 0) none
        (some (-1))⟩ =
      .blocked (.conflict 52102 52102) ∧
    evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.standardQuarterlyFilingAndPaymentArt56_1_2_5 2024 0 none⟩ = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.sameYearLiquidationFilingAndPaymentArt56_3 (some (ymd 2024 3 1)) (some (ymd 2024 11 1)) (some (ymd 2025 1 16))⟩ =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.dissolutionWithoutLiquidationArt56_4 (some (ymd 2024 12 31))⟩ = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.h2_2025AdjustmentAffectingH1_2025Art46_1_4_2 none (some (ymd 2024 12 31)) none none⟩ =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.h2_2025AdjustmentAffectingH1_2025Art46_1_4_2 (some false) (some (ymd 2024 12 31)) none none⟩ =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.cpfArt88ChangeNotificationArt55_1 .unknown (some (ymd 2024 12 31))⟩ =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.cpfArt88ChangeNotificationArt55_1 .newIncorporationMicroEntry (some (ymd 2024 12 31))⟩ =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.sameYearLiquidationFilingAndPaymentArt56_3 (some (ymd 2024 3 1)) none none⟩ =
      .blocked (.beforeCoverage firstCoveredDay) := by
  decide +kernel

/-!
## 8. Art. 47(1)(c) / Art. 52(1) 100,000 EUR Boundary Helpers and Linked Cumulation
-/

/-- Art. 47 alin. (1) lit. c) [2026]: "a realizat venituri care nu au depășit echivalentul în lei a 100.000 euro."
    Exact integer cross-multiplication: `revBani ≤ ron4 * 1000` (zero threshold rounding). -/
def eligible47c (revBani : Nat) (ron4 : Nat) : Bool :=
  decide (revBani ≤ ron4 * 1000)

/-- Art. 52 alin. (1) [2026]: "dacă în cursul unui an fiscal o microîntreprindere realizează venituri
    mai mari de 100.000 euro..." (exit condition, formalized independently). -/
def exits52 (revBani : Nat) (ron4 : Nat) : Bool :=
  decide (ron4 * 1000 < revBani)

/-- Universal boundary consistency theorem: for any eligible aggregate revenue and any 4-decimal BNR quote,
    Art. 52(1) exit is the exact Boolean complement of Art. 47(1)(c) eligibility (no gap or overlap at equality). -/
theorem boundary_consistent (revBani ron4 : Nat) :
    exits52 revBani ron4 = !eligible47c revBani ron4 := by
  unfold exits52 eligible47c
  by_cases h : revBani ≤ ron4 * 1000
  · have h1 : ¬(ron4 * 1000 < revBani) := by omega
    simp [h, h1]
  · have h1 : ron4 * 1000 < revBani := by omega
    simp [h, h1]

/-- Exact equality and +1 ban witnesses at illustrative BNR rate 5.0000 RON/EUR (`ron4 = 50000` -> cap = 500,000.00 RON). -/
theorem micro_boundary_witnesses :
    eligible47c 50000000 50000 = true ∧
    exits52 50000000 50000 = false ∧
    eligible47c 50000001 50000 = false ∧
    exits52 50000001 50000 = true := by
  decide +kernel

/-- Arithmetic cumulation helper (takes already-linked enterprise revenues per Art. 47(1^1) as inputs). -/
def cumulatedRevenueBani (srlRevBani : Nat) (linkedRevsBani : List Nat) : Nat :=
  srlRevBani + linkedRevsBani.foldl (· + ·) 0

/-- Arithmetic witness showing a standalone-eligible SRL (80k EUR) pushed above 100k EUR by a linked 30k EUR revenue. -/
theorem linked_pfa_arithmetic_witness :
    let ron4 := 50000
    let srlRev := 40000000   -- 400,000 lei (80,000 EUR <= 100,000 EUR alone)
    let pfaRev := 15000000   -- 150,000 lei (30,000 EUR linked revenue)
    eligible47c srlRev ron4 = true ∧
    eligible47c (cumulatedRevenueBani srlRev [pfaRev]) ron4 = false := by
  decide +kernel

/-- Kernel-checked missing-fact reporting across all 6 Arts. 46^1–57 rules. -/
theorem art46s1_57_missing_facts_examples :
    (evalArt46s1BankTurnoverDeclarationAndH1Rectification
      ⟨.quarterlyTurnoverAndFilingArt46_1_2_3 2026 1 none none⟩).map (·.missingFacts) =
      .value [.inputFact "f_track_quarterly_turnover_and_filing_art46_1_2_3_signed_eleven_component_net_turnover_lei" []] ∧
    (evalArt47And50MicroFiscalYearAndEligibilityRules
      ⟨.shareholderSingleMicroDesignationArt47_1_h_4 (some true) none⟩).map (·.missingFacts) =
      .value [.inputFact "f_track_shareholder_single_micro_designation_art47_1_h_4_designated_as_single_micro_by_march31" []] ∧
    (evalArt52MicroMidYearExitTriggersAndSettlement
      ⟨.excludedActivityCommencementArt52_4 2 .unknown⟩).map (·.missingFacts) =
      .value [.inputFact "f_track_excluded_activity_commencement_art52_4_activity" []] ∧
    (evalArt49And53MicroTaxBaseAndTransitionFx
      ⟨2026, .unknown, none, none, none, none, none, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_fx_context" []] ∧
    (evalArt56MicroFilingPaymentRedirectionAndTransitional
      ⟨.standardQuarterlyFilingAndPaymentArt56_1_2_5 2025 4 none⟩).map (·.missingFacts) =
      .value [.inputFact "f_track_standard_quarterly_filing_and_payment_art56_1_2_5_applies_oug153_q4_extension" []] ∧
    (evalArt57MicroDepreciationAndDividendWithholdingApplicability
      ⟨.dividendPaidToRomanianLegalPersonArt57_2 2026 (some true) (some true) none none⟩).map (·.missingFacts) =
      .value [.inputFact "f_track_dividend_paid_to_romanian_legal_person_art57_2_gross_dividend_lei" []] := by
  decide +kernel

end RoFiscal.Articles.Art46s1_57_Micro
