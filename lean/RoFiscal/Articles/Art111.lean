-- ABOUTME: Formalizes Romanian Fiscal Code Art. 111(2^1)-(8) deterministic rules for personal real-estate transfers.
-- ABOUTME: Covers dare in plata, Art. 111(3) succession with Art. 60/Legea 170/rollover, market floors, CPF Art. 155(2) deadlines and OUG 138/2024 transition.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Articles.Art94_97
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Investment

namespace RoFiscal.Articles.CapitalGains

open RoFiscal.Core

def fkNotaryMarketGrid : FactKey := .historicalText 111 401

/-- True iff `d` is a valid civil Gregorian calendar date (`year ≥ 1`, `month ∈ 1..12`, `1 ≤ day ≤ daysInMonth`). -/
def validCalDate (d : Core.Date) : Bool :=
  decide (1 ≤ d.year) && d.isValid

/-- Exact lexicographic civil-calendar comparison `a ≤ b`. -/
def calDateLe (a b : Core.Date) : Bool :=
  if a.year < b.year then true
  else if b.year < a.year then false
  else if a.month < b.month then true
  else if b.month < a.month then false
  else decide (a.day ≤ b.day)

/-- Exact civil-calendar anniversary date (`startDate + years`), clamping leap day `Feb 29` to `Feb 28`
    in non-leap years per Romanian Civil Code `Art. 2.552(2)`. -/
def addYearsCivil (d : Core.Date) (years : Nat) : Core.Date :=
  let y : Int := d.year + (years : Int)
  let maxD := daysInMonth y d.month
  { year := y, month := d.month, day := min d.day maxD }

/-- Standalone derogation from `Art. 111(3)` under `Legea nr. 170/2026 Art. III`:
    no inheritance tax is due for successions finalized on or before `2026-09-30` inclusive whose
    two-year statutory deadline from `deathDate` falls in `2026-07-14 .. 2026-09-30` inclusive. -/
def isLaw170_2026ArtIIIExempt (deathDate finalizationDate : Core.Date) : Bool :=
  let deadline := addYearsCivil deathDate 2
  let winStart : Core.Date := { year := 2026, month := 7, day := 14 }
  let winEnd   : Core.Date := { year := 2026, month := 9, day := 30 }
  calDateLe winStart deadline && calDateLe deadline winEnd && calDateLe finalizationDate winEnd

/-- Exact civil-calendar anniversary predicate (`endDate ≤ startDate + years` inclusive),
    respecting Romanian Civil Code `Art. 2.552(2)` (e.g. `2024-02-29 + 3y` expires on `2027-02-28`,
    so `2027-03-01` is strictly `> 3` years). -/
def withinYearsInclusive (startDate endDate : Core.Date) (years : Nat) : Bool :=
  let annivY : Int := startDate.year + (years : Int)
  if endDate.year < annivY then true
  else if annivY < endDate.year then false
  else if endDate.month < startDate.month then true
  else if startDate.month < endDate.month then false
  else decide (endDate.day ≤ startDate.day)

/-- Convert a `Core.Date` to civil `Day` count since `1970-01-01`. -/
def calDateToDay (d : Core.Date) : Day :=
  d.serial

/-- Exact inverse of `ymd` mapping a civil `Day` to `Core.Date`. -/
def dayToCalDate (z : Day) : Core.Date :=
  Core.Date.ofDay z

/-- Shared `Art. 111(3)` + `CPF Art. 75` / `CPC Art. 181(1)(3), (2)` / `Codul civil Arts. 2552-2554`
    rolled two-year succession closing deadline (returns `some rolledDate` inside `2025-2032`,
    `none` when safely outside without boundary ambiguity). -/
def successionRolledDeadlineVerdict (death : Core.Date) : Verdict (Option Core.Date) :=
  let nom := addYearsCivil death 2
  let nomDay := calDateToDay nom
  if ymd 2025 1 1 ≤ nomDay && nomDay ≤ ymd 2032 12 31 then
    match RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict nomDay with
    | .value rolledDay => .value (some (dayToCalDate rolledDay))
    | .blocked b => .blocked b
    | .ask _ _ _ => .blocked (.missing [.historicalText 139 1])
  else
    .value none

/-- Shared `Art. 111(3)` + `CPF Art. 75` / `CPC Art. 181(1)(3), (2)` succession-completion timeliness check:
    distinguishes the 2-year closing deadline (which rolls forward from Saturday, Sunday or a Romanian
    public holiday to the next working day) from elapsed inter-vivos holding. Blocks when a closing falls
    within 14 days after a nominal expiry outside the `2025-2032` holiday calendar. -/
def successionWithinTwoYearsVerdict (death fin : Core.Date) : Verdict Bool :=
  if withinYearsInclusive death fin 2 then
    .value true
  else
    let nom := addYearsCivil death 2
    let nomDay := calDateToDay nom
    let finDay := calDateToDay fin
    if ymd 2025 1 1 ≤ nomDay && nomDay ≤ ymd 2032 12 31 then
      match RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict nomDay with
      | .value rolledDay => .value (decide (finDay ≤ rolledDay))
      | .blocked b => .blocked b
      | .ask _ _ _ => .blocked (.missing [.historicalText 139 1])
    else if finDay > nomDay + 14 then
      .value false
    else
      .blocked (.missing [.historicalText 139 1])

/-- The first day with stored text of `Art. 111`: the first step of its rate schedules. -/
def art111CoveredFrom : Day :=
  RoFiscal.Parameters.Investment.propertyTransferLongHoldingTaxRate.earliest.first

end RoFiscal.Articles.CapitalGains

namespace RoFiscal.Articles.Art111

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge

/-!
## Typed blocker & missing-fact identifiers
-/

private def scopeIdArt111PrematureJudicialDate : Nat := 11102801
private def scopeIdArt111AppBeforeCnarnn : Nat := 11102802
private def scopeIdArt111_3DisabilityMidSuccession : Nat := 11103060
private def scopeIdArt111IncompatibleSuspensiveOp : Nat := 11106101
private def scopeIdArt111InvalidShare : Nat := 11104101
private def scopeIdArt111InvalidTaxRate : Nat := 11101001
private def scopeIdArt111InvalidMarketStudy : Nat := 11105001
private def scopeIdArt111AssessmentBeforeTransfer : Nat := 11106001
private def scopeIdArt111InvalidWithholdingDate : Nat := 11106601
private def scopeIdArt111LateWithholdingAfterPayment : Nat := 11106602
private def scopeIdArt111InvalidSupplementDebt : Nat := 11103002

private def factKeyArt111SupplementDebtAllocation : FactKey :=
  .inputFact "f_kind_supplementary_after_timely_initial_liabilities_already_absorbed_in_initial_lei" []


/-!
## Internal calendar & rational helpers
-/

/-- Monthly central-budget remittance deadline (`Art. 111(6)` & `(6^6)` + `CPF Art. 155(2)`):
    - Month 11 (November): advanced to **December 21** or the **preceding working day** (`CPF Art. 155(2)`).
    - Month 12 (December): January 25 next year, rolled to next working day.
    - Months 1–10: 25th of the following month, rolled to next working day. -/
private def monthly25DueDateVerdict (eventDay : Day) : Verdict Day :=
  let (y, m, _) := Core.dayToYmd eventDay
  if m == 11 then
    evalPrevWorkingDayVerdict (ymd y 12 21)
  else if m == 12 then
    evalNextWorkingDayVerdict (ymd (y + 1) 1 25)
  else
    evalNextWorkingDayVerdict (ymd y (m + 1) 25)

/-- Nominal 25th of the month following the calendar quarter containing `eventDay` (`Art. 111(6^1)-(6^3)`):
    Q1 (Jan-Mar) -> Apr 25; Q2 (Apr-Jun) -> Jul 25; Q3 (Jul-Sep) -> Oct 25; Q4 (Oct-Dec) -> Jan 25 next year. -/
private def nominal25NextQuarter (eventDay : Day) : Day :=
  let (y, m, _) := Core.dayToYmd eventDay
  if m ≤ 3 then ymd y 4 25
  else if m ≤ 6 then ymd y 7 25
  else if m ≤ 9 then ymd y 10 25
  else ymd (y + 1) 1 25

/-!
## 1. `Art. 111(2)(e)` & `Art. 111(2^1)–(2^2), (2^4)–(2^9)` — Law 77/2016 *dare in plata*
-/

/-- Statutory capacity of the individual transferring personal real estate under `Art. 111(2^1)`. -/
inductive Art111DationInPaymentRole where
  | debtor
  | coDebtor
  | coPayer
  | personalGuarantor
  | mortgageGuarantor
  | otherNonQualifyingParty
deriving DecidableEq, Repr

/-- Channel through which the Law 77/2016 *dare in plata* transfer takes place (`Art. 111(2^4)-(2^9)`). -/
inductive Art111DationInPaymentChannel where
  | notarial
      (authenticationDay : Day)
      (certificateCoveredThroughDay : Option Day)
      (certConfirmsNoPriorActs : Option Bool)
      (notaryTransmittedSameDay : Option Bool)
      (separatePartiesIdentified : Option Bool)
  | judicial
      (judgmentCommunicationDay : Day)
      (transmittedToCnarnnDay : Option Day)
      (applicationFiledDay : Option Day)
      (certAttachedAtFiling : Option Bool)
      (hasCnarnnCertJudgmentRegistered : Option Bool)
      (hasCnarnnCertNoPriorActs : Option Bool)
      (appHasTaxpayerId : Option Bool)
      (appHasPartyCapacity : Option Bool)
      (appHasJudgmentNumberAndDate : Option Bool)
      (appHasPropertyAddress : Option Bool)
deriving DecidableEq, Repr

/-- Decision outcome for the Law 77/2016 *dare in plata* tax exemption under `Art. 111(2)(e), (2^1)-(2^9)`. -/
inductive Art111DationInPaymentStatus where
  | exemptFirstDationInPayment
  | ineligibleRoleOrNotPersonalPatrimony
  | notExemptPriorOperationUsed
  | notExemptMissingNotarialCertificate
  | forfeitedLate90DayApplication
  | notExemptMissingJudicialCertificate
  | incompleteJudicialApplicationArt111_2s9
  | needsEvidence
deriving DecidableEq, Repr

/-- Procedural compliance status for notary same-day (`2^6`) or judicial 30-day (`2^7`) RNNEADP transmission. -/
inductive Art111RnneadpTransmissionStatus where
  | compliant
  | nonCompliantLateOrIncomplete
  | needsEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Input facts for `evalArt111DationInPayment`. -/
structure Art111DationInPaymentFacts where
  role : Art111DationInPaymentRole
  fromPersonalPatrimony : Option Bool
  priorRnneadpOperationsCount : Option Nat
  channel : Art111DationInPaymentChannel
deriving DecidableEq, Repr

/-- Result of `evalArt111DationInPayment` (`taxExempt = none` when `exemptionStatus = needsEvidence`). -/
structure Art111DationInPaymentResult where
  exemptionStatus : Art111DationInPaymentStatus
  taxExempt : Option Bool
  rnneadpTransmissionDeadlineDay : Option Day
  rnneadpTransmissionStatus : Art111RnneadpTransmissionStatus
  judicial90DayForfeitureDeadlineDay : Option Day
  judicialApplicationCompleteArt111_2s9 : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def isQualifyingRole : Art111DationInPaymentRole → Bool
  | .otherNonQualifyingParty => false
  | _ => true

private def evalAppChecklist (a b c d : Option Bool) : Option Bool :=
  match a, b, c, d with
  | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some false => some false
  | some true, some true, some true, some true => some true
  | _, _, _, _ => none

/-- `Art. 111(2)(e)` & `Art. 111(2^1)-(2^2), (2^4)-(2^9)`:
    Evaluates beneficiary eligibility (debtor, co-debtor, co-payer, personal or mortgage guarantor transferring
    own personal-patrimony property), single-use across all capacities (`priorRnneadpOperationsCount == 0`),
    notarial CNARNN certificate coverage date & no-prior-acts evidence (`(2^4)-(2^5)`) and same-day RNNEADP
    transmission (`(2^6)`), judicial 30-day CNARNN transmission deadline (`(2^7)`), judicial 90-day forfeiture
    deadline with filing-time certificate attachment and chronological consistency (`(2^8)`), and the
    4-element mandatory application checklist (`(2^9)`). An authentication or communication day before
    `art111CoveredFrom` blocks with `.beforeCoverage` before any other fact. -/
def evalArt111DationInPayment (f : Art111DationInPaymentFacts) : Verdict Art111DationInPaymentResult :=
  let eventDay := match f.channel with
    | .notarial authDay _ _ _ _ => authDay
    | .judicial commDay _ _ _ _ _ _ _ _ _ => commDay
  if eventDay < RoFiscal.Articles.CapitalGains.art111CoveredFrom then .blocked (.beforeCoverage RoFiscal.Articles.CapitalGains.art111CoveredFrom) else
  let checkChronologyAndDeadlines : Verdict (Option Day × Option Day) :=
    match f.channel with
    | .notarial authDay _ _ _ _ =>
        .value (some authDay, none)
    | .judicial commDay sentOpt filedOpt _ _ _ _ _ _ _ =>
        match sentOpt with
        | some sentDay =>
            if sentDay < commDay then
              .blocked (.conflict scopeIdArt111PrematureJudicialDate 111027)
            else
              match filedOpt with
              | some filedDay =>
                  if filedDay < commDay then
                    .blocked (.conflict scopeIdArt111PrematureJudicialDate 111028)
                  else if filedDay < sentDay then
                    .blocked (.conflict scopeIdArt111AppBeforeCnarnn 111028)
                  else
                    Core.Verdict.bind (evalNextWorkingDayVerdict (commDay + 31)) fun d30 =>
                      Core.Verdict.bind (evalNextWorkingDayVerdict (commDay + 91)) fun d90 =>
                        .value (some d30, some d90)
              | none =>
                  Core.Verdict.bind (evalNextWorkingDayVerdict (commDay + 31)) fun d30 =>
                    Core.Verdict.bind (evalNextWorkingDayVerdict (commDay + 91)) fun d90 =>
                      .value (some d30, some d90)
        | none =>
            match filedOpt with
            | some filedDay =>
                if filedDay < commDay then
                  .blocked (.conflict scopeIdArt111PrematureJudicialDate 111028)
                else
                  Core.Verdict.bind (evalNextWorkingDayVerdict (commDay + 31)) fun d30 =>
                    Core.Verdict.bind (evalNextWorkingDayVerdict (commDay + 91)) fun d90 =>
                      .value (some d30, some d90)
            | none =>
                Core.Verdict.bind (evalNextWorkingDayVerdict (commDay + 31)) fun d30 =>
                  Core.Verdict.bind (evalNextWorkingDayVerdict (commDay + 91)) fun d90 =>
                    .value (some d30, some d90)
  Core.Verdict.bind checkChronologyAndDeadlines fun (transDue, appDue) =>
    let transStatus : Art111RnneadpTransmissionStatus :=
      match f.channel, transDue with
      | .notarial _ _ _ sameDayOpt sepOpt, _ =>
          match sameDayOpt, sepOpt with
          | some false, _ | _, some false => .nonCompliantLateOrIncomplete
          | some true, some true => .compliant
          | _, _ => .needsEvidence
      | .judicial commDay sentOpt _ _ _ _ _ _ _ _, some d30 =>
          match sentOpt with
          | none => .needsEvidence
          | some sentDay =>
              if commDay ≤ sentDay && sentDay ≤ d30 then .compliant
              else .nonCompliantLateOrIncomplete
      | _, _ => .notApplicable
    let appComplete : Option Bool :=
      match f.channel with
      | .notarial _ _ _ _ _ => none
      | .judicial _ _ _ _ _ _ idOpt capOpt judOpt addrOpt =>
          evalAppChecklist idOpt capOpt judOpt addrOpt
    let mkRes (st : Art111DationInPaymentStatus) : Verdict Art111DationInPaymentResult :=
      let exemptOpt : Option Bool :=
        match st with
        | .exemptFirstDationInPayment => some true
        | .needsEvidence => none
        | _ => some false
      let missing : List FactKey :=
        if st != .needsEvidence then []
        else
          (if f.fromPersonalPatrimony.isNone then [.inputFact "f_from_personal_patrimony" []] else []) ++
          (if f.priorRnneadpOperationsCount.isNone then [.inputFact "f_prior_rnneadp_operations_count" []] else []) ++
          match f.channel with
          | .notarial _ covDayOpt noPriorOpt _ _ =>
              (if covDayOpt.isNone then [.inputFact "f_channel_notarial_certificate_covered_through_date" []] else []) ++
              (if noPriorOpt.isNone then [.inputFact "f_channel_notarial_cert_confirms_no_prior_acts" []] else [])
          | .judicial _ _ filedOpt attachedOpt certRegOpt certNoPriorOpt idOpt capOpt judOpt addrOpt =>
              (if filedOpt.isNone then [.inputFact "f_channel_judicial_application_filed_date" []] else []) ++
              (if attachedOpt.isNone then [.inputFact "f_channel_judicial_cert_attached_at_filing" []] else []) ++
              (if certRegOpt.isNone then [.inputFact "f_channel_judicial_has_cnarnn_cert_judgment_registered" []] else []) ++
              (if certNoPriorOpt.isNone then [.inputFact "f_channel_judicial_has_cnarnn_cert_no_prior_acts" []] else []) ++
              (if idOpt.isNone then [.inputFact "f_channel_judicial_app_has_taxpayer_id" []] else []) ++
              (if capOpt.isNone then [.inputFact "f_channel_judicial_app_has_party_capacity" []] else []) ++
              (if judOpt.isNone then [.inputFact "f_channel_judicial_app_has_judgment_number_and_date" []] else []) ++
              (if addrOpt.isNone then [.inputFact "f_channel_judicial_app_has_property_address" []] else [])
      .value {
        exemptionStatus := st
        taxExempt := exemptOpt
        rnneadpTransmissionDeadlineDay := transDue
        rnneadpTransmissionStatus := transStatus
        judicial90DayForfeitureDeadlineDay := appDue
        judicialApplicationCompleteArt111_2s9 := appComplete
        missingFacts := missing
      }
    -- Step 1: Explicit role / non-personal-patrimony disqualifications (Art. 111(2^1))
    if !isQualifyingRole f.role || f.fromPersonalPatrimony == some false then
      mkRes .ineligibleRoleOrNotPersonalPatrimony
    else
      -- Step 1b: Independent judicial 90-day forfeiture check (Art. 111(2^8)) — never mask late filing behind missing history/patrimony!
      let isLateJudicial90 : Bool :=
        match f.channel, appDue with
        | .judicial _ _ (some filedDay) _ _ _ _ _ _ _, some d90 => decide (d90 < filedDay)
        | _, _ => false
      if isLateJudicial90 then
        mkRes .forfeitedLate90DayApplication
      else
        match f.fromPersonalPatrimony with
        | none => mkRes .needsEvidence
        | some false => mkRes .ineligibleRoleOrNotPersonalPatrimony
        | some true =>
            -- Step 2: Single-use across ALL capacities (Art. 111(2^2))
            match f.priorRnneadpOperationsCount with
            | none => mkRes .needsEvidence
            | some n =>
                if 0 < n then
                  mkRes .notExemptPriorOperationUsed
                else
                  -- Step 3: Channel-specific procedural & certificate gates
                  match f.channel with
                  | .notarial authDay covDayOpt noPriorOpt _ _ =>
                      let covStatus : Option Bool :=
                        match covDayOpt with
                        | none => none
                        | some covDay => some (decide (authDay ≤ covDay))
                      match covStatus, noPriorOpt with
                      | some false, _ | _, some false => mkRes .notExemptMissingNotarialCertificate
                      | some true, some true => mkRes .exemptFirstDationInPayment
                      | _, _ => mkRes .needsEvidence
                  | .judicial _ _ filedOpt attachedOpt certRegOpt certNoPriorOpt _ _ _ _ =>
                      let certOk : Option Bool :=
                        match attachedOpt, certRegOpt, certNoPriorOpt with
                        | some false, _, _ | _, some false, _ | _, _, some false => some false
                        | some true, some true, some true => some true
                        | _, _, _ => none
                      match appDue, filedOpt with
                      | some d90, some filedDay =>
                          if d90 < filedDay then
                            mkRes .forfeitedLate90DayApplication
                          else
                            match certOk with
                            | some false => mkRes .notExemptMissingJudicialCertificate
                            | some true =>
                                match appComplete with
                                | some true => mkRes .exemptFirstDationInPayment
                                | some false => mkRes .incompleteJudicialApplicationArt111_2s9
                                | none => mkRes .needsEvidence
                            | none => mkRes .needsEvidence
                      | _, none =>
                          if certOk == some false then
                            mkRes .notExemptMissingJudicialCertificate
                          else
                            mkRes .needsEvidence
                      | none, _ => mkRes .needsEvidence

/-!
## 2. `Art. 111(3)`, `Art. 60 pct. 1(e)`, `Legea 170/2026 Art. III` & `HG 1/2016 pct. 1, pct. 33(3)` — Succession tax
-/

/-- Type of succession procedure under `Art. 111(3)` and `HG 1/2016 Titlul IV | pct. 33(3)(c)-(f)`. -/
inductive Art111SuccessionKind where
  | ordinarySuccession
  | supplementaryAfterTimelyInitial (liabilitiesAlreadyAbsorbedInInitialBani : Option Nat)
  | vacantOrInheritancePartition
deriving DecidableEq, Repr

/-- Exact statutory ground explaining why the succession is exempt or taxed at 1%. -/
inductive Art111SuccessionStatus where
  | exemptWithinTwoYearsArt111_3
  | exemptTransitionalLaw170_2026ArtIII
  | exemptDisabilityArt60_1e
  | exemptVacantOrPartitionPct33_3f
  | taxable1PctAfterTwoYears
  | needsDisabilityEvidence
  | invalidDatesOrShare
deriving DecidableEq, Repr

/-- Input facts for `evalArt111SuccessionTax` (integrating weekend/leap-day rollover, market-study floor,
    supplement debt allocation, `Legea 170/2026 Art. III`, and `Art. 60 pct. 1(e)`). -/
structure Art111SuccessionFacts where
  deathDate : Core.Date
  finalizationDate : Core.Date
  kind : Art111SuccessionKind
  heirHasSevereOrPronouncedDisability : Bool
  disabilityClassificationDate : Option Core.Date
  hasDisabilityProofDocuments : Option Bool
  realEstateGrossBani : Nat
  realEstateMarketStudyFloorBani : Option Nat
  otherEstateAssetsGrossBani : Nat
  estateLiabilitiesBani : Nat
  heirShare : Rate
deriving DecidableEq

/-- Result of `evalArt111SuccessionTax`. -/
structure Art111SuccessionResult where
  status : Art111SuccessionStatus
  twoYearDeadlineDate : Option Core.Date
  effectiveRealEstateGrossBani : Option Nat
  netRealEstateEstateBani : Option Rat
  heirTaxableBaseBani : Option Rat
  rateRat : Option Rat
  taxExactBani : Option Rat
  taxArt66RoundedBani : Option Bani
  stateBudgetShareExactBani : Option Rat
  uatBudgetShareExactBani : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def openSuccessionResult (st : Art111SuccessionStatus) (dl : Option Core.Date)
    (missing : List FactKey := []) :
    Art111SuccessionResult :=
  { status := st
    twoYearDeadlineDate := dl
    effectiveRealEstateGrossBani := none
    netRealEstateEstateBani := none
    heirTaxableBaseBani := none
    rateRat := none
    taxExactBani := none
    taxArt66RoundedBani := none
    stateBudgetShareExactBani := none
    uatBudgetShareExactBani := none
    missingFacts := missing }

/-- Computes `activul net imobiliar` per `HG 1/2016 Titlul IV | pct. 33(3)(g)`:
    deducts estate liabilities proportionally to the real-estate share of total gross estate. -/
private def netRealEstateEstateRat (reGross otherGross liab : Nat) : Rat :=
  let totalGross := reGross + otherGross
  if totalGross == 0 then 0
  else
    let propLiab : Rat := (liab : Rat) * ((reGross : Rat) / (totalGross : Rat))
    RatUtil.clampNonneg ((reGross : Rat) - propLiab)

/-- `Art. 111(3)`, `Art. 60 pct. 1(e)`, `Legea nr. 170/2026 Art. III`, `CPF Art. 75`, `HG 1/2016 pct. 1 & pct. 33(3)`:
    - Blocks a closing before `art111CoveredFrom` with `.beforeCoverage`.
    - Uses shared `CapitalGains.successionWithinTwoYearsVerdict` for 2-year deadline rollover from weekends/holidays.
    - Applies `Legea 170/2026 Art. III` independently (`deathDate + 2y ∈ [2026-07-14, 2026-09-30]`, `finalization ≤ 2026-09-30`).
    - For `Art. 60 pct. 1(e)` disability after 2 years: exempts when `dClass ≤ deathDate` (covering both death and closing),
      taxes when `dClass > finalizationDate`, and explicitly blocks `.disputed scopeIdArt111_3DisabilityMidSuccession`
      when `deathDate < dClass ≤ finalizationDate` (focused open question on `fiscal_code:111(3)`!).
    - Integrates the `Art. 111(4)-(4^1)` market-study floor before proportional liability allocation and prevents
      re-deducting already-absorbed initial-succession liabilities on late supplements. -/
def evalArt111SuccessionTax (f : Art111SuccessionFacts) : Verdict Art111SuccessionResult :=
  if RoFiscal.Articles.CapitalGains.validCalDate f.finalizationDate && RoFiscal.Articles.CapitalGains.calDateToDay f.finalizationDate < RoFiscal.Articles.CapitalGains.art111CoveredFrom then
    .blocked (.beforeCoverage RoFiscal.Articles.CapitalGains.art111CoveredFrom)
  else if !RoFiscal.Articles.CapitalGains.validCalDate f.deathDate || !RoFiscal.Articles.CapitalGains.validCalDate f.finalizationDate ||
     !RoFiscal.Articles.CapitalGains.calDateLe f.deathDate f.finalizationDate ||
     f.heirShare.num == 0 || f.heirShare.den < f.heirShare.num then
    .value (openSuccessionResult .invalidDatesOrShare none)
  else
    let overAbsorbedSupplement : Bool :=
      match f.kind with
      | .supplementaryAfterTimelyInitial (some absorbed) => absorbed > f.estateLiabilitiesBani
      | _ => false
    if overAbsorbedSupplement then
      .blocked (.conflict scopeIdArt111InvalidSupplementDebt 11103)
    else
      Core.Verdict.bind (RoFiscal.Articles.CapitalGains.successionRolledDeadlineVerdict f.deathDate) fun dlOpt =>
        let mkExempt (st : Art111SuccessionStatus) : Verdict Art111SuccessionResult :=
          let effGross : Nat :=
            match f.realEstateMarketStudyFloorBani with
            | some fl => max f.realEstateGrossBani fl
            | none => f.realEstateGrossBani
          let liabOpt : Option Nat :=
            match f.kind with
            | .supplementaryAfterTimelyInitial none =>
                if f.estateLiabilitiesBani == 0 then some 0 else none
            | .supplementaryAfterTimelyInitial (some absorbed) =>
                some (f.estateLiabilitiesBani - absorbed)
            | _ => some f.estateLiabilitiesBani
          let netEstateOpt : Option Rat :=
            liabOpt.map (fun liab => netRealEstateEstateRat effGross f.otherEstateAssetsGrossBani liab)
          let heirBaseOpt : Option Rat :=
            netEstateOpt.map (fun netEstate => netEstate * f.heirShare.toRat)
          .value {
            status := st
            twoYearDeadlineDate := dlOpt
            effectiveRealEstateGrossBani := some effGross
            netRealEstateEstateBani := netEstateOpt
            heirTaxableBaseBani := heirBaseOpt
            rateRat := some 0
            taxExactBani := some 0
            taxArt66RoundedBani := some 0
            stateBudgetShareExactBani := some 0
            uatBudgetShareExactBani := some 0
          }
        let mkTaxable : Verdict Art111SuccessionResult :=
          match f.realEstateMarketStudyFloorBani with
          | none => .blocked (.missing [.inputFact "f_real_estate_market_study_floor_lei" []])
          | some fl =>
              let resolveLiab : Verdict Nat :=
                match f.kind with
                | .ordinarySuccession | .vacantOrInheritancePartition => .value f.estateLiabilitiesBani
                | .supplementaryAfterTimelyInitial (some absorbed) =>
                    .value (f.estateLiabilitiesBani - absorbed)
                | .supplementaryAfterTimelyInitial none =>
                    if f.estateLiabilitiesBani == 0 then .value 0
                    else .blocked (.missing [factKeyArt111SupplementDebtAllocation])
              Core.Verdict.bind resolveLiab fun effLiab =>
                let effGross := max f.realEstateGrossBani fl
                let netEstate := netRealEstateEstateRat effGross f.otherEstateAssetsGrossBani effLiab
                let heirBase := netEstate * f.heirShare.toRat
                let tax := heirBase * RoFiscal.Articles.CapitalGains.rate1Pct.toRat
                .value {
                  status := .taxable1PctAfterTwoYears
                  twoYearDeadlineDate := dlOpt
                  effectiveRealEstateGrossBani := some effGross
                  netRealEstateEstateBani := some netEstate
                  heirTaxableBaseBani := some heirBase
                  rateRat := some RoFiscal.Articles.CapitalGains.rate1Pct.toRat
                  taxExactBani := some tax
                  taxArt66RoundedBani := some (roundArt66HalfDownRat tax)
                  stateBudgetShareExactBani := some (tax / 2)
                  uatBudgetShareExactBani := some (tax / 2)
                }
        match f.kind with
        | .vacantOrInheritancePartition =>
            mkExempt .exemptVacantOrPartitionPct33_3f
        | .ordinarySuccession | .supplementaryAfterTimelyInitial _ =>
            Core.Verdict.bind (RoFiscal.Articles.CapitalGains.successionWithinTwoYearsVerdict f.deathDate f.finalizationDate) fun isTimely =>
              if isTimely then
                mkExempt .exemptWithinTwoYearsArt111_3
              else if RoFiscal.Articles.CapitalGains.isLaw170_2026ArtIIIExempt f.deathDate f.finalizationDate then
                mkExempt .exemptTransitionalLaw170_2026ArtIII
              else if f.heirHasSevereOrPronouncedDisability then
                if f.hasDisabilityProofDocuments == some false then
                  mkTaxable
                else
                  match f.disabilityClassificationDate, f.hasDisabilityProofDocuments with
                  | none, _ | _, none =>
                      let disMissing : List FactKey :=
                        (if f.disabilityClassificationDate.isNone then [.inputFact "f_disability_classification_date" []] else []) ++
                        (if f.hasDisabilityProofDocuments.isNone then [.inputFact "f_has_disability_proof_documents" []] else [])
                      .value (openSuccessionResult .needsDisabilityEvidence dlOpt disMissing)
                  | some dClass, some true =>
                      if !RoFiscal.Articles.CapitalGains.validCalDate dClass then
                        .value (openSuccessionResult .invalidDatesOrShare dlOpt)
                      else if RoFiscal.Articles.CapitalGains.calDateLe dClass f.deathDate then
                        mkExempt .exemptDisabilityArt60_1e
                      else if RoFiscal.Articles.CapitalGains.calDateLe dClass f.finalizationDate then
                        -- Focused open question on fiscal_code:111(3): primary law does not explicitly settle
                        -- whether classification strictly between death and closing triggers Art. 60 pct. 1(e).
                        .blocked (.disputed scopeIdArt111_3DisabilityMidSuccession)
                      else
                        mkTaxable
                  | _, some false => mkTaxable
              else
                mkTaxable

/-!
## 3. `Art. 111(4^1)`, `Art. 111(5)` & `Art. 111(7)/(7^1)` — Market-study floors, study compliance & UAT budget split
-/

/-- Exact real-estate legal operation under `Art. 111(4^1)(a)-(c)`. -/
inductive Art111PropertyOperation where
  | fullOwnershipTransfer                    -- Art. 111(4^1)(a): 100%
  | dismembermentConstitutionOrTransfer      -- Art. 111(4^1)(b) s. 1: 20%
  | dismembermentConventionalExtinguishment  -- Art. 111(4^1)(b) s. 2: 20%
  | dismembermentHolderConsentExtinguishment -- Art. 111(4^1)(b) s. 2: 20%
  | bareOwnershipTransfer                    -- Art. 111(4^1)(c): 80%
deriving DecidableEq, Repr

/-- Compliance status of the chamber of public notaries market study under `Art. 111(5)`. -/
inductive Art111MarketStudyCompliance where
  | compliantArt111_5
  | nonCompliantArt111_5
  | needsEvidence
  | notApplicableSuspensive
deriving DecidableEq, Repr

/-- Local budget beneficiary destination under `Art. 111(7)(b)` vs `Art. 111(7^1)`. -/
inductive Art111BudgetDestination where
  | split50State50PropertyLocationUatArt111_7
  | full100StateBudgetSuspensiveArt111_7s1
deriving DecidableEq, Repr

/-- Input facts for `evalArt111MarketFloorAndBudget`. -/
structure Art111MarketFloorBudgetFacts where
  operation : Art111PropertyOperation
  declaredValueBani : Nat
  marketStudyMinBani : Nat
  coOwnerShare : Rate
  applicableTaxRate : Rate
  isSuspensiveArt111_6s1To6s5 : Bool
  propertyLocationUatId : Option Nat
  studyUpdatedAnnually : Option Bool
  studyByAuthorizedValuers : Option Bool
  studyHasPriorYearMinValues : Option Bool
  studyCommunicatedToAnafDgrfp : Option Bool
deriving DecidableEq

/-- Result of `evalArt111MarketFloorAndBudget`. -/
structure Art111MarketFloorBudgetResult where
  floorRateRat : Rat
  marketFloorForShareExactBani : Rat
  taxableBaseExactBani : Rat
  usedMarketStudyFloor : Bool
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  budgetDestination : Art111BudgetDestination
  propertyLocationUatId : Option Nat
  stateBudgetShareExactBani : Rat
  propertyLocationUatBudgetShareExactBani : Rat
  stateShareOfPayableTaxExactBani : Rat
  uatShareOfPayableTaxExactBani : Rat
  marketStudyCompliance : Art111MarketStudyCompliance
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def operationFloorRate : Art111PropertyOperation → Rate
  | .fullOwnershipTransfer => { num := 100, den := 100, den_pos := by decide }
  | .dismembermentConstitutionOrTransfer => RoFiscal.Articles.CapitalGains.rate20Pct
  | .dismembermentConventionalExtinguishment => RoFiscal.Articles.CapitalGains.rate20Pct
  | .dismembermentHolderConsentExtinguishment => RoFiscal.Articles.CapitalGains.rate20Pct
  | .bareOwnershipTransfer => RoFiscal.Articles.CapitalGains.rate80Pct

private def evalStudyCompliance (u v p c : Option Bool) : Art111MarketStudyCompliance :=
  match u, v, p, c with
  | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some false =>
      .nonCompliantArt111_5
  | some true, some true, some true, some true => .compliantArt111_5
  | _, _, _, _ => .needsEvidence

private def isPermissibleArt111Rate (isSusp : Bool) (r : Rate) : Bool :=
  let q := r.toRat
  if isSusp then
    q == RoFiscal.Articles.CapitalGains.rate1Pct.toRat || q == RoFiscal.Articles.CapitalGains.rate3Pct.toRat
  else
    q == RoFiscal.Articles.CapitalGains.rate0Pct.toRat || q == RoFiscal.Articles.CapitalGains.rate1Pct.toRat || q == RoFiscal.Articles.CapitalGains.rate3Pct.toRat

/-- `Art. 111(4^1)`, `Art. 111(5)` & `Art. 111(7)/(7^1)`:
    Validates co-owner share (`0 < share ≤ 100%`), statutory Art. 111 tax rates (`0%/1%/3%`, or `1%/3%` for suspensive),
    compatibility of suspensive transfers with dismemberments only, and rejects unauthorized/non-compliant `Art. 111(5)`
    market studies on ordinary transfers. Computes both exact `50%/50%` tax shares and exact `50%/50%` allocations of
    the `Art. 66` whole-leu payable tax, retaining the property-location UAT identifier. -/
def evalArt111MarketFloorAndBudget (f : Art111MarketFloorBudgetFacts) : Verdict Art111MarketFloorBudgetResult :=
  if f.isSuspensiveArt111_6s1To6s5 && f.operation != .dismembermentConstitutionOrTransfer then
    .blocked (.conflict scopeIdArt111IncompatibleSuspensiveOp 111061)
  else if f.coOwnerShare.num == 0 || f.coOwnerShare.den < f.coOwnerShare.num then
    .blocked (.conflict scopeIdArt111InvalidShare 111041)
  else if !isPermissibleArt111Rate f.isSuspensiveArt111_6s1To6s5 f.applicableTaxRate then
    .blocked (.outOfScope scopeIdArt111InvalidTaxRate)
  else
    let studyComp : Art111MarketStudyCompliance :=
      if f.isSuspensiveArt111_6s1To6s5 then .notApplicableSuspensive
      else evalStudyCompliance f.studyUpdatedAnnually f.studyByAuthorizedValuers
        f.studyHasPriorYearMinValues f.studyCommunicatedToAnafDgrfp
    if !f.isSuspensiveArt111_6s1To6s5 && studyComp == .nonCompliantArt111_5 then
      .blocked (.conflict scopeIdArt111InvalidMarketStudy 11105)
    else
      let floorRate := operationFloorRate f.operation
      let shareFactor := f.coOwnerShare.toRat
      let declaredShare : Rat := (f.declaredValueBani : Rat) * shareFactor
      let floorShare : Rat := (f.marketStudyMinBani : Rat) * floorRate.toRat * shareFactor
      let (base, usedFloor) : Rat × Bool :=
        if f.isSuspensiveArt111_6s1To6s5 then
          (declaredShare, false)
        else if declaredShare < floorShare then
          (floorShare, true)
        else
          (declaredShare, false)
      let tax := base * f.applicableTaxRate.toRat
      let payable := roundArt66HalfDownRat tax
      let payableRat : Rat := (payable : Rat)
      let (dest, stateExact, uatExact, statePay, uatPay) :
          Art111BudgetDestination × Rat × Rat × Rat × Rat :=
        if f.isSuspensiveArt111_6s1To6s5 then
          (.full100StateBudgetSuspensiveArt111_7s1, tax, 0, payableRat, 0)
        else
          (.split50State50PropertyLocationUatArt111_7, tax / 2, tax / 2, payableRat / 2, payableRat / 2)
      let studyMissing : List FactKey :=
        if studyComp != .needsEvidence then []
        else
          (if f.studyUpdatedAnnually.isNone then [.inputFact "f_study_updated_annually" []] else []) ++
          (if f.studyByAuthorizedValuers.isNone then [.inputFact "f_study_by_authorized_valuers" []] else []) ++
          (if f.studyHasPriorYearMinValues.isNone then [.inputFact "f_study_has_prior_year_min_values" []] else []) ++
          (if f.studyCommunicatedToAnafDgrfp.isNone then [.inputFact "f_study_communicated_to_anaf_dgrfp" []] else [])
      .value {
        floorRateRat := floorRate.toRat
        marketFloorForShareExactBani := floorShare
        taxableBaseExactBani := base
        usedMarketStudyFloor := usedFloor
        taxExactBani := tax
        taxArt66RoundedBani := payable
        budgetDestination := dest
        propertyLocationUatId := if f.isSuspensiveArt111_6s1To6s5 then none else f.propertyLocationUatId
        stateBudgetShareExactBani := stateExact
        propertyLocationUatBudgetShareExactBani := uatExact
        stateShareOfPayableTaxExactBani := statePay
        uatShareOfPayableTaxExactBani := uatPay
        marketStudyCompliance := studyComp
        missingFacts := studyMissing
      }

/-!
## 4. `Art. 111(6)` & `CPF Art. 155(2)` — Collection, advance payment, foreclosure 10-day clock & statutory deadlines
-/

/-- Procedure channel for an ordinary real-estate transfer under `Art. 111(6)` and `HG IV.33(5)`. -/
inductive Art111OrdinaryProcedure where
  | notarial (collectionDay : Day) (collectedBeforeActOrSuccessionClose : Option Bool)
  | judicial (finalJudgmentDay : Day) (assessmentCommDay : Option Day)
  | foreclosure (transferDay : Day) (assessmentCommDay : Option Day)
  | otherProcedure (transferDay : Day) (assessmentCommDay : Option Day)
deriving DecidableEq, Repr

/-- Entity responsible for calculating and collecting tax under `Art. 111(6)`. -/
inductive Art111Collector where
  | publicNotary
  | competentTaxAuthorityAnaf
deriving DecidableEq, Repr

/-- Advance collection compliance status for notarial transfers under `Art. 111(6)` sentence 1. -/
inductive Art111AdvanceCollectionStatus where
  | compliantCollectedBeforeAct
  | nonCompliantNotCollectedBeforeAct
  | needsEvidence
  | notApplicableNonNotarial
deriving DecidableEq, Repr

/-- Result of `evalArt111OrdinaryDeadlines`. -/
structure Art111OrdinaryDeadlinesResult where
  collector : Art111Collector
  advanceCollectionStatus : Art111AdvanceCollectionStatus
  notaryRemittanceDeadlineDay : Option Day
  courtNotice30DayDeadlineDay : Option Day
  taxpayerDeclaration10DayDeadlineDay : Option Day
  enforcementBodyMustRequestAfter10Days : Bool
  taxpayerPayment60DayDeadlineDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 111(6)`, `HG 1/2016 Titlul IV pct. 33(5)`, `CPF Art. 75`, `CPF Art. 155(2)` & `CPC Art. 181`:
    - Notarial: advance collection + remittance by 25th next month (or Dec 21 / preceding working day for November).
    - Judicial: 30 clear days for court notice + 60 clear days from assessment communication (`commDay ≥ finalJudgmentDay`).
    - Foreclosure: 10 clear days from transfer for taxpayer declaration (`HG IV.33(5)`), followed by enforcement-body
      request to ANAF, plus separate 60 clear days from assessment communication (`commDay ≥ transferDay`).
    - Other procedure: 10 clear days from transfer + 60 clear days from assessment communication (`commDay ≥ transferDay`).
    - A collection, judgment or transfer day before `art111CoveredFrom` blocks with `.beforeCoverage`. -/
def evalArt111OrdinaryDeadlines (proc : Art111OrdinaryProcedure) : Verdict Art111OrdinaryDeadlinesResult :=
  let eventDay := match proc with
    | .notarial d _ | .judicial d _ | .foreclosure d _ | .otherProcedure d _ => d
  if eventDay < RoFiscal.Articles.CapitalGains.art111CoveredFrom then .blocked (.beforeCoverage RoFiscal.Articles.CapitalGains.art111CoveredFrom) else
  let compute60Day (eventDay : Day) (commOpt : Option Day) : Verdict (Option Day) :=
    match commOpt with
    | none => .value none
    | some cDay =>
        if cDay < eventDay then
          .blocked (.conflict scopeIdArt111AssessmentBeforeTransfer 11106)
        else
          Core.Verdict.bind (evalNextWorkingDayVerdict (cDay + 61)) fun d => .value (some d)
  match proc with
  | .notarial collDay advOpt =>
      Core.Verdict.bind (monthly25DueDateVerdict collDay) fun remDay =>
        let advStatus : Art111AdvanceCollectionStatus :=
          match advOpt with
          | some true => .compliantCollectedBeforeAct
          | some false => .nonCompliantNotCollectedBeforeAct
          | none => .needsEvidence
        .value {
          collector := .publicNotary
          advanceCollectionStatus := advStatus
          notaryRemittanceDeadlineDay := some remDay
          courtNotice30DayDeadlineDay := none
          taxpayerDeclaration10DayDeadlineDay := none
          enforcementBodyMustRequestAfter10Days := false
          taxpayerPayment60DayDeadlineDay := none
          missingFacts :=
            if advOpt.isNone then [.inputFact "proc_notarial_collected_before_act_or_succession_close" []]
            else []
        }
  | .judicial judDay commOpt =>
      Core.Verdict.bind (compute60Day judDay commOpt) fun payDay =>
        Core.Verdict.bind (evalNextWorkingDayVerdict (judDay + 31)) fun courtDay =>
          .value {
            collector := .competentTaxAuthorityAnaf
            advanceCollectionStatus := .notApplicableNonNotarial
            notaryRemittanceDeadlineDay := none
            courtNotice30DayDeadlineDay := some courtDay
            taxpayerDeclaration10DayDeadlineDay := none
            enforcementBodyMustRequestAfter10Days := false
            taxpayerPayment60DayDeadlineDay := payDay
          }
  | .foreclosure trDay commOpt =>
      Core.Verdict.bind (compute60Day trDay commOpt) fun payDay =>
        Core.Verdict.bind (evalNextWorkingDayVerdict (trDay + 11)) fun declDay =>
          .value {
            collector := .competentTaxAuthorityAnaf
            advanceCollectionStatus := .notApplicableNonNotarial
            notaryRemittanceDeadlineDay := none
            courtNotice30DayDeadlineDay := none
            taxpayerDeclaration10DayDeadlineDay := some declDay
            enforcementBodyMustRequestAfter10Days := true
            taxpayerPayment60DayDeadlineDay := payDay
          }
  | .otherProcedure trDay commOpt =>
      Core.Verdict.bind (compute60Day trDay commOpt) fun payDay =>
        Core.Verdict.bind (evalNextWorkingDayVerdict (trDay + 11)) fun declDay =>
          .value {
            collector := .competentTaxAuthorityAnaf
            advanceCollectionStatus := .notApplicableNonNotarial
            notaryRemittanceDeadlineDay := none
            courtNotice30DayDeadlineDay := none
            taxpayerDeclaration10DayDeadlineDay := some declDay
            enforcementBodyMustRequestAfter10Days := false
            taxpayerPayment60DayDeadlineDay := payDay
          }

/-!
## 5. `Art. 111(6^1)–(6^7)`, `Art. 133(31)–(33)`, `OUG 138/2024 Art. VII` & `CPF Art. 155(2)` — Suspensive receipts
-/

/-- Legal pathway for a suspensive-condition dismemberment receipt (`Art. 111(6^1)-(6^3)`). -/
inductive Art111SuspensivePathway where
  | originalTransferorNotarial (acquisitionDay : Day) (authenticationDay : Day)
  | originalTransferorJudicialOrOther (transferActDay : Day) (isFinalJudgmentOrValidAct : Option Bool)
  | heirOrSuccessorArt111_6s3 (transferActDay : Day)
deriving DecidableEq, Repr

/-- Collection mode under `Art. 111(6^1)-(6^7)`. -/
inductive Art111SuspensiveStatus where
  | payerWithholdingFinalTaxArt111_6s4To6s7
  | payerWithholdingRequiredNotWithheld
  | payerWithholdingRequiredNeedsEvidence
  | taxpayerQuarterlySelfAssessmentArt111_6s1To6s3
  | notSubsequentReceiptOutsideArt111_6s1
  | judgmentNotFinalOrInvalidDates
  | needsEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt111SuspensiveTransfer`. -/
structure Art111SuspensiveFacts where
  pathway : Art111SuspensivePathway
  receiptOrPaymentDay : Day
  incomeDeterminedAfterAct : Option Bool
  sameDayReceiptAfterAct : Option Bool
  amountReceivedBani : Nat
  payerObligatedToKeepAccounts : Option Bool
  taxActuallyWithheldAtPayment : Option Bool
  actualWithholdingDay : Option Day
deriving DecidableEq, Repr

/-- Result of `evalArt111SuspensiveTransfer` (distinguishing withholding duty from actual withholding fact/date). -/
structure Art111SuspensiveResult where
  status : Art111SuspensiveStatus
  rateRat : Option Rat
  taxExactBani : Option Rat
  taxArt66RoundedBani : Option Bani
  isFinalTax : Option Bool
  payerWithholdingRequired : Option Bool
  withholdingPerformedAtPayment : Option Bool
  beneficiaryMustFileSpecialDeclaration : Option Bool
  filingAndPaymentDeadlineDay : Option Day
  stateBudgetShareExactBani : Option Rat
  uatBudgetShareExactBani : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def openSuspensiveResult (st : Art111SuspensiveStatus)
    (missing : List FactKey := []) : Art111SuspensiveResult :=
  { status := st
    rateRat := none
    taxExactBani := none
    taxArt66RoundedBani := none
    isFinalTax := none
    payerWithholdingRequired := none
    withholdingPerformedAtPayment := none
    beneficiaryMustFileSpecialDeclaration := none
    filingAndPaymentDeadlineDay := none
    stateBudgetShareExactBani := none
    uatBudgetShareExactBani := none
    missingFacts := missing }

private def suspensiveNeedsEvidenceFacts (f : Art111SuspensiveFacts) : List FactKey :=
  let (isOrig, actDay) : Bool × Day :=
    match f.pathway with
    | .originalTransferorNotarial _ authDay => (true, authDay)
    | .originalTransferorJudicialOrOther trDay _ => (true, trDay)
    | .heirOrSuccessorArt111_6s3 trDay => (false, trDay)
  let judMissing : List FactKey :=
    match f.pathway with
    | .originalTransferorJudicialOrOther _ none =>
        [.inputFact "f_pathway_original_transferor_judicial_or_other_is_final_judgment_or_valid_act" []]
    | _ => []
  let sameDayMissing : List FactKey :=
    if f.receiptOrPaymentDay == actDay && f.sameDayReceiptAfterAct.isNone then
      [.inputFact "f_same_day_receipt_after_act" []]
    else []
  let detMissing : List FactKey :=
    if isOrig && f.incomeDeterminedAfterAct.isNone then
      [.inputFact "f_income_determined_after_act" []]
    else []
  let payerMissing : List FactKey :=
    if f.payerObligatedToKeepAccounts.isNone then
      [.inputFact "f_payer_obligated_to_keep_accounts" []]
    else []
  judMissing ++ detMissing ++ sameDayMissing ++ payerMissing

/-- The rate of a suspensive receipt, read from the dated schedules of `Art. 111(1)`.
    - `Art. 111(6^1)`, notarial act: the rate of `alin. (1)` "utilizată la data autentificării actului
      notarial", by the holding period on the authentication day. An authentication day before the
      schedules start blocks with `.beforeCoverage`.
    - `Art. 111(6^2)-(6^3)`, court decision, other procedure or successor: the rate of `alin. (1) lit. a)`
      on the day of the receipt. A receipt before the schedule starts blocks with `.beforeCoverage`. -/
private def suspensiveReceiptRate (pathway : Art111SuspensivePathway) (receiptDay : Day) : Verdict Rate :=
  match pathway with
  | .originalTransferorNotarial acqDay authDay =>
      if RoFiscal.Articles.CapitalGains.withinYearsInclusive (RoFiscal.Articles.CapitalGains.dayToCalDate acqDay) (RoFiscal.Articles.CapitalGains.dayToCalDate authDay) 3 then
        RoFiscal.Parameters.Investment.propertyTransferShortHoldingTaxRate.eval authDay
      else
        RoFiscal.Parameters.Investment.propertyTransferLongHoldingTaxRate.eval authDay
  | .originalTransferorJudicialOrOther _ _ | .heirOrSuccessorArt111_6s3 _ =>
      RoFiscal.Parameters.Investment.propertyTransferShortHoldingTaxRate.eval receiptDay

/-- The duties of a suspensive receipt on or after `2024-12-05`, at the rate `suspensiveReceiptRate` gives. -/
private def suspensiveTransferAtRate (f : Art111SuspensiveFacts) (pathwayRate : Rate) :
    Verdict Art111SuspensiveResult :=
    let checkSubsequent (actDay : Day) (requireDet : Bool) : Except Art111SuspensiveStatus Unit :=
      if f.receiptOrPaymentDay < actDay then
        .error .notSubsequentReceiptOutsideArt111_6s1
      else
        let recOk : Except Art111SuspensiveStatus Unit :=
          if f.receiptOrPaymentDay == actDay then
            match f.sameDayReceiptAfterAct with
            | some true => .ok ()
            | some false => .error .notSubsequentReceiptOutsideArt111_6s1
            | none => .error .needsEvidence
          else
            .ok ()
        match recOk with
        | .error e => .error e
        | .ok () =>
            if !requireDet then .ok ()
            else match f.incomeDeterminedAfterAct with
              | some true => .ok ()
              | some false => .error .notSubsequentReceiptOutsideArt111_6s1
              | none => .error .needsEvidence
    let resolveRate : Except Art111SuspensiveStatus Rate :=
      match f.pathway with
      | .originalTransferorNotarial acqDay authDay =>
          if authDay < acqDay then .error .judgmentNotFinalOrInvalidDates
          else match checkSubsequent authDay true with
            | .error e => .error e
            | .ok () =>
                .ok pathwayRate
      | .originalTransferorJudicialOrOther actDay finalOpt =>
          match finalOpt with
          | some false => .error .judgmentNotFinalOrInvalidDates
          | none => .error .needsEvidence
          | some true =>
              match checkSubsequent actDay true with
              | .error e => .error e
              | .ok () => .ok pathwayRate
      | .heirOrSuccessorArt111_6s3 actDay =>
          match checkSubsequent actDay false with
          | .error e => .error e
          | .ok () => .ok pathwayRate
    match resolveRate with
    | .error st =>
        .value (openSuspensiveResult st
          (if st == .needsEvidence then suspensiveNeedsEvidenceFacts f else []))
    | .ok r =>
        let tax : Rat := (f.amountReceivedBani : Rat) * r.toRat
        let rounded := roundArt66HalfDownRat tax
          match f.payerObligatedToKeepAccounts with
          | none =>
              .value {
                status := .needsEvidence
                rateRat := some r.toRat
                taxExactBani := some tax
                taxArt66RoundedBani := some rounded
                isFinalTax := none
                payerWithholdingRequired := none
                withholdingPerformedAtPayment := none
                beneficiaryMustFileSpecialDeclaration := none
                filingAndPaymentDeadlineDay := none
                stateBudgetShareExactBani := some tax
                uatBudgetShareExactBani := some 0
                missingFacts := [.inputFact "f_payer_obligated_to_keep_accounts" []]
              }
          | some false =>
              Core.Verdict.bind (evalNextWorkingDayVerdict (nominal25NextQuarter f.receiptOrPaymentDay)) fun due =>
                .value {
                  status := .taxpayerQuarterlySelfAssessmentArt111_6s1To6s3
                  rateRat := some r.toRat
                  taxExactBani := some tax
                  taxArt66RoundedBani := some rounded
                  isFinalTax := some false
                  payerWithholdingRequired := some false
                  withholdingPerformedAtPayment := none
                  beneficiaryMustFileSpecialDeclaration := some true
                  filingAndPaymentDeadlineDay := some due
                  stateBudgetShareExactBani := some tax
                  uatBudgetShareExactBani := some 0
                }
          | some true =>
              -- Payer withholding duty under Art. 111(6^4) is established -> beneficiary exempt from Form 217 under Art. 111(6^7).
              match f.taxActuallyWithheldAtPayment with
              | some true =>
                  let wDay := f.actualWithholdingDay.getD f.receiptOrPaymentDay
                  if wDay != f.receiptOrPaymentDay then
                    .blocked (.conflict scopeIdArt111InvalidWithholdingDate 111066)
                  else
                    Core.Verdict.bind (monthly25DueDateVerdict wDay) fun due =>
                      .value {
                        status := .payerWithholdingFinalTaxArt111_6s4To6s7
                        rateRat := some r.toRat
                        taxExactBani := some tax
                        taxArt66RoundedBani := some rounded
                        isFinalTax := some true
                        payerWithholdingRequired := some true
                        withholdingPerformedAtPayment := some true
                        beneficiaryMustFileSpecialDeclaration := some false
                        filingAndPaymentDeadlineDay := some due
                        stateBudgetShareExactBani := some tax
                        uatBudgetShareExactBani := some 0
                      }
              | some false =>
                  match f.actualWithholdingDay with
                  | none =>
                      .value {
                        status := .payerWithholdingRequiredNotWithheld
                        rateRat := some r.toRat
                        taxExactBani := some tax
                        taxArt66RoundedBani := some rounded
                        isFinalTax := some false
                        payerWithholdingRequired := some true
                        withholdingPerformedAtPayment := some false
                        beneficiaryMustFileSpecialDeclaration := some false
                        filingAndPaymentDeadlineDay := none
                        stateBudgetShareExactBani := some tax
                        uatBudgetShareExactBani := some 0
                      }
                  | some wDay =>
                      if wDay ≤ f.receiptOrPaymentDay then
                        .blocked (.conflict scopeIdArt111InvalidWithholdingDate 111066)
                      else
                        -- Late retention after payment moment is outside the standard at-payment (6^5)-(6^6) rule.
                        .blocked (.outOfScope scopeIdArt111LateWithholdingAfterPayment)
              | none =>
                  let invalidPrePay : Bool :=
                    match f.actualWithholdingDay with
                    | some wDay => decide (wDay < f.receiptOrPaymentDay)
                    | none => false
                  if invalidPrePay then
                    .blocked (.conflict scopeIdArt111InvalidWithholdingDate 111066)
                  else
                    .value {
                      status := .payerWithholdingRequiredNeedsEvidence
                      rateRat := some r.toRat
                      taxExactBani := some tax
                      taxArt66RoundedBani := some rounded
                      isFinalTax := none
                      payerWithholdingRequired := some true
                      withholdingPerformedAtPayment := none
                      beneficiaryMustFileSpecialDeclaration := some false
                      filingAndPaymentDeadlineDay := none
                      stateBudgetShareExactBani := some tax
                      uatBudgetShareExactBani := some 0
                      missingFacts := [.inputFact "f_tax_actually_withheld_at_payment" []]
                    }

/-- `Art. 111(6^1)-(6^7)`, `Art. 111(7^1)` & `CPF Art. 155(2)`:
    - Blocks a receipt before the rate schedules of `Art. 111(1)` start with `.beforeCoverage`, before any
      other fact: `Art. 111(6^1)` calculates the tax "la momentul încasării venitului", and the stored text
      starts on `2025-01-01`. That also leaves out the `Art. 133(33)` declaration of receipts of
      `2024-12-05` to `2024-12-31`, whose rate is not stored.
    - Reads the rate before any other fact (`suspensiveReceiptRate`): a notarial act authenticated before
      the rate schedules start blocks with `.beforeCoverage`.
    - Checks BOTH subsequent determination (`incomeDeterminedAfterAct`) and subsequent receipt (supporting
      confirmed same-day later-in-the-day receipts via `sameDayReceiptAfterAct`) for `(6^1)-(6^2)`.
    - From `2025-01-01`: distinguishes statutory withholding duty from actual withholding compliance and date,
      and applies `CPF Art. 155(2)` December 21 / preceding working day for November withholdings. -/
def evalArt111SuspensiveTransfer (f : Art111SuspensiveFacts) : Verdict Art111SuspensiveResult :=
  let coveredFrom := RoFiscal.Parameters.Investment.propertyTransferShortHoldingTaxRate.earliest.first
  if f.receiptOrPaymentDay < coveredFrom then
    .blocked (.beforeCoverage coveredFrom)
  else
    Core.Verdict.bind (suspensiveReceiptRate f.pathway f.receiptOrPaymentDay) (suspensiveTransferAtRate f)

/-!
## 6. Kernel-verified theorems & adversarial counterexample regressions
-/

/-- Regression suite for `astra-1` review items (0)-(6):
    - Weekend/leap-day rollover on 2-year succession closing (`2024-02-07` -> `2026-02-09`; `2024-02-29` -> `2026-03-02`).
    - Focused `Art. 111(3)` mid-succession disability open question blocks, before-coverage blocks, floor & supplement debt.
    - `CPF Art. 155(2)` November remittance -> `2026-12-21` and `2025-12-19` on BOTH notarial and suspensive withholding.
    - A receipt of `2024-12-20` blocks before coverage, as does one before `2024-12-05`.
    - Foreclosure 10-day declaration (`2026-02-02` -> `2026-02-13`) and impossible assessment chronology blocked.
    - Judicial *dare in plata* early filing / `TimeTravel` blocked, `taxExempt = none` on `needsEvidence`.
    - Market floor rejects `BadSusp`, `BadShare`, `BadRate`, and unauthorized study. -/
theorem art111_review_checks :
    let fullShare : Rate := { num := 100, den := 100, den_pos := by decide }
    -- 1. Weekend rollover: death 2024-02-07 (Sat 2026-02-07 -> Mon 2026-02-09) -> timely 0%
    (match evalArt111SuccessionTax {
      deathDate := ⟨2024, 2, 7⟩, finalizationDate := ⟨2026, 2, 9⟩
      kind := .ordinarySuccession
      heirHasSevereOrPronouncedDisability := false, disabilityClassificationDate := none
      hasDisabilityProofDocuments := none
      realEstateGrossBani := 20000000, realEstateMarketStudyFloorBani := some 20000000
      otherEstateAssetsGrossBani := 0, estateLiabilitiesBani := 0, heirShare := fullShare
    } with
    | .value r => r.status == .exemptWithinTwoYearsArt111_3 && r.twoYearDeadlineDate == some ⟨2026, 2, 9⟩
    | _ => false) = true ∧
    -- 2. Leap-day rollover: death 2024-02-29 (Sat 2026-02-28 -> Mon 2026-03-02) -> timely 0%
    (match evalArt111SuccessionTax {
      deathDate := ⟨2024, 2, 29⟩, finalizationDate := ⟨2026, 3, 2⟩
      kind := .ordinarySuccession
      heirHasSevereOrPronouncedDisability := false, disabilityClassificationDate := none
      hasDisabilityProofDocuments := none
      realEstateGrossBani := 20000000, realEstateMarketStudyFloorBani := some 20000000
      otherEstateAssetsGrossBani := 0, estateLiabilitiesBani := 0, heirShare := fullShare
    } with
    | .value r => r.status == .exemptWithinTwoYearsArt111_3 && r.twoYearDeadlineDate == some ⟨2026, 3, 2⟩
    | _ => false) = true ∧
    -- 3. Mid-succession disability open question (classified after death, on/before closing) -> blocked disputed!
    evalArt111SuccessionTax {
      deathDate := ⟨2023, 2, 2⟩, finalizationDate := ⟨2026, 9, 30⟩
      kind := .ordinarySuccession
      heirHasSevereOrPronouncedDisability := true, disabilityClassificationDate := some ⟨2026, 9, 30⟩
      hasDisabilityProofDocuments := some true
      realEstateGrossBani := 20000000, realEstateMarketStudyFloorBani := some 20000000
      otherEstateAssetsGrossBani := 0, estateLiabilitiesBani := 0, heirShare := fullShare
    } = .blocked (.disputed scopeIdArt111_3DisabilityMidSuccession) ∧
    -- 4. A closing of 2019 is before coverage.
    evalArt111SuccessionTax {
      deathDate := ⟨2016, 1, 10⟩, finalizationDate := ⟨2019, 5, 15⟩
      kind := .ordinarySuccession
      heirHasSevereOrPronouncedDisability := true, disabilityClassificationDate := some ⟨2015, 1, 1⟩
      hasDisabilityProofDocuments := some true
      realEstateGrossBani := 20000000, realEstateMarketStudyFloorBani := some 20000000
      otherEstateAssetsGrossBani := 0, estateLiabilitiesBani := 0, heirShare := fullShare
    } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 5. CPF Art. 155(2): Nov 5, 2026 notary -> Dec 21, 2026; Nov 5, 2025 notary -> Dec 19, 2025!
    (match evalArt111OrdinaryDeadlines (.notarial (ymd 2026 11 5) (some true)) with
    | .value r => r.notaryRemittanceDeadlineDay == some (ymd 2026 12 21)
    | _ => false) = true ∧
    (match evalArt111OrdinaryDeadlines (.notarial (ymd 2025 11 5) (some true)) with
    | .value r => r.notaryRemittanceDeadlineDay == some (ymd 2025 12 19)
    | _ => false) = true ∧
    -- 6. A receipt of December 2024 after a court decision reads the rate schedule, which starts on
    -- 1 January 2025, so it blocks before any other fact. XLater conflict, XFalseLater outOfScope and
    -- NoPayer optional fields follow.
    evalArt111SuspensiveTransfer {
      pathway := .originalTransferorJudicialOrOther (ymd 2024 11 1) (some true)
      receiptOrPaymentDay := ymd 2024 12 20
      incomeDeterminedAfterAct := some true
      sameDayReceiptAfterAct := none
      amountReceivedBani := 1000000
      payerObligatedToKeepAccounts := some true
      taxActuallyWithheldAtPayment := some false
      actualWithholdingDay := none
    } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 6'. A receipt of 20 December 2024 for a notarial act of 2 January 2025 blocks before coverage, before
    -- the test that the receipt follows the act.
    evalArt111SuspensiveTransfer {
      pathway := .originalTransferorNotarial (ymd 2023 1 1) (ymd 2025 1 2)
      receiptOrPaymentDay := ymd 2024 12 20
      incomeDeterminedAfterAct := some true
      sameDayReceiptAfterAct := none
      amountReceivedBani := 1000000
      payerObligatedToKeepAccounts := some true
      taxActuallyWithheldAtPayment := none
      actualWithholdingDay := none
    } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 6a. Art. 111(6^1): the rate is the one used on the authentication day. A notarial act of 2024 has
    -- no stored rate, also when the money arrives in a covered year and before any other fact is asked.
    evalArt111SuspensiveTransfer {
      pathway := .originalTransferorNotarial (ymd 2023 1 1) (ymd 2024 11 1)
      receiptOrPaymentDay := ymd 2026 3 20
      incomeDeterminedAfterAct := none
      sameDayReceiptAfterAct := none
      amountReceivedBani := 1000000
      payerObligatedToKeepAccounts := none
      taxActuallyWithheldAtPayment := none
      actualWithholdingDay := none
    } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 6a'. Held more than 3 years on the authentication day: 1%, whatever the day of the receipt.
    (match evalArt111SuspensiveTransfer {
      pathway := .originalTransferorNotarial (ymd 2021 5 1) (ymd 2025 6 2)
      receiptOrPaymentDay := ymd 2026 3 20
      incomeDeterminedAfterAct := some true
      sameDayReceiptAfterAct := none
      amountReceivedBani := 1000000
      payerObligatedToKeepAccounts := some false
      taxActuallyWithheldAtPayment := none
      actualWithholdingDay := none
    } with
    | .value r => r.rateRat == some RoFiscal.Articles.CapitalGains.rate1Pct.toRat && r.taxArt66RoundedBani == some 10000
    | _ => false) = true ∧
    -- 6b. XLater: withheldAtPayment=true with Dec 1 != Nov 20 blocks conflict; XFalseLater blocks outOfScope!
    evalArt111SuspensiveTransfer {
      pathway := .originalTransferorNotarial (ymd 2025 1 1) (ymd 2026 2 2)
      receiptOrPaymentDay := ymd 2026 11 20
      incomeDeterminedAfterAct := some true, sameDayReceiptAfterAct := none
      amountReceivedBani := 1000000, payerObligatedToKeepAccounts := some true
      taxActuallyWithheldAtPayment := some true, actualWithholdingDay := some (ymd 2026 12 1)
    } = .blocked (.conflict scopeIdArt111InvalidWithholdingDate 111066) ∧
    evalArt111SuspensiveTransfer {
      pathway := .originalTransferorNotarial (ymd 2025 1 1) (ymd 2026 2 2)
      receiptOrPaymentDay := ymd 2026 11 20
      incomeDeterminedAfterAct := some true, sameDayReceiptAfterAct := none
      amountReceivedBani := 1000000, payerObligatedToKeepAccounts := some true
      taxActuallyWithheldAtPayment := some false, actualWithholdingDay := some (ymd 2026 12 1)
    } = .blocked (.outOfScope scopeIdArt111LateWithholdingAfterPayment) ∧
    -- 6c. Partial supplement debt absorption: 70,000 absorbed of 80,000 total -> 10,000 residual on 50,000 -> 400 tax!
    (match evalArt111SuccessionTax {
      deathDate := ⟨2023, 2, 2⟩, finalizationDate := ⟨2026, 2, 2⟩
      kind := .supplementaryAfterTimelyInitial (some 7000000)
      heirHasSevereOrPronouncedDisability := false, disabilityClassificationDate := none
      hasDisabilityProofDocuments := none
      realEstateGrossBani := 5000000, realEstateMarketStudyFloorBani := some 5000000
      otherEstateAssetsGrossBani := 0, estateLiabilitiesBani := 8000000, heirShare := fullShare
    } with
    | .value r => r.netRealEstateEstateBani == some 4000000 && r.taxExactBani == some 40000
    | _ => false) = true ∧
    -- 7. Foreclosure Feb 2, 2026 -> 10-day declaration Feb 13, 2026!
    (match evalArt111OrdinaryDeadlines (.foreclosure (ymd 2026 2 2) none) with
    | .value r => r.taxpayerDeclaration10DayDeadlineDay == some (ymd 2026 2 13) && r.enforcementBodyMustRequestAfter10Days
    | _ => false) = true ∧
    -- 7b. Judicial dare in plata: FiledEarly & TimeTravel block; ZLateMissingHistory forfeits independently!
    evalArt111DationInPayment {
      role := .debtor, fromPersonalPatrimony := some true, priorRnneadpOperationsCount := some 0
      channel := .judicial (ymd 2026 2 2) (some (ymd 2026 2 3)) (some (ymd 2026 2 1))
        (some true) (some true) (some true) (some true) (some true) (some true) (some true)
    } = .blocked (.conflict scopeIdArt111PrematureJudicialDate 111028) ∧
    evalArt111DationInPayment {
      role := .debtor, fromPersonalPatrimony := some true, priorRnneadpOperationsCount := some 0
      channel := .judicial (ymd 2026 2 2) (some (ymd 2026 3 5)) (some (ymd 2026 2 4))
        (some true) (some true) (some true) (some true) (some true) (some true) (some true)
    } = .blocked (.conflict scopeIdArt111AppBeforeCnarnn 111028) ∧
    (match evalArt111DationInPayment {
      role := .debtor, fromPersonalPatrimony := none, priorRnneadpOperationsCount := none
      channel := .judicial (ymd 2026 2 2) (some (ymd 2026 2 10)) (some (ymd 2026 5 5))
        (some true) (some true) (some true) (some true) (some true) (some true) (some true)
    } with
    | .value r => r.exemptionStatus == .forfeitedLate90DayApplication && r.taxExempt == some false
    | _ => false) = true ∧
    -- 8. BadSusp (fullOwnership + suspensive=true) -> blocked conflict!
    evalArt111MarketFloorAndBudget {
      operation := .fullOwnershipTransfer
      declaredValueBani := 7500000, marketStudyMinBani := 50000000
      coOwnerShare := fullShare, applicableTaxRate := RoFiscal.Articles.CapitalGains.rate3Pct
      isSuspensiveArt111_6s1To6s5 := true, propertyLocationUatId := none
      studyUpdatedAnnually := some true, studyByAuthorizedValuers := some true
      studyHasPriorYearMinValues := some true, studyCommunicatedToAnafDgrfp := some true
    } = .blocked (.conflict scopeIdArt111IncompatibleSuspensiveOp 111061) ∧
    -- 9. Supplement debt consistency (ZeroExcess, PriorExcessExempt, UnknownExempt, UnknownTimely, OverTimely, PartialTimely, NovNone19)
    evalArt111SuccessionTax {
      deathDate := ⟨2023, 2, 2⟩, finalizationDate := ⟨2026, 9, 30⟩
      kind := .supplementaryAfterTimelyInitial (some 7000000)
      heirHasSevereOrPronouncedDisability := false, disabilityClassificationDate := none
      hasDisabilityProofDocuments := none
      realEstateGrossBani := 5000000, realEstateMarketStudyFloorBani := some 5000000
      otherEstateAssetsGrossBani := 0, estateLiabilitiesBani := 0, heirShare := fullShare
    } = .blocked (.conflict scopeIdArt111InvalidSupplementDebt 11103) ∧
    evalArt111SuccessionTax {
      deathDate := ⟨2023, 2, 2⟩, finalizationDate := ⟨2026, 9, 30⟩
      kind := .supplementaryAfterTimelyInitial (some 9000000)
      heirHasSevereOrPronouncedDisability := true, disabilityClassificationDate := some ⟨2021, 6, 11⟩
      hasDisabilityProofDocuments := some true
      realEstateGrossBani := 5000000, realEstateMarketStudyFloorBani := some 5000000
      otherEstateAssetsGrossBani := 0, estateLiabilitiesBani := 8000000, heirShare := fullShare
    } = .blocked (.conflict scopeIdArt111InvalidSupplementDebt 11103) ∧
    (match evalArt111SuccessionTax {
      deathDate := ⟨2023, 2, 2⟩, finalizationDate := ⟨2026, 9, 30⟩
      kind := .supplementaryAfterTimelyInitial none
      heirHasSevereOrPronouncedDisability := true, disabilityClassificationDate := some ⟨2021, 6, 11⟩
      hasDisabilityProofDocuments := some true
      realEstateGrossBani := 5000000, realEstateMarketStudyFloorBani := some 5000000
      otherEstateAssetsGrossBani := 0, estateLiabilitiesBani := 8000000, heirShare := fullShare
    } with
    | .value r =>
        r.status == .exemptDisabilityArt60_1e && r.taxArt66RoundedBani == some 0 &&
        r.netRealEstateEstateBani == none && r.heirTaxableBaseBani == none
    | _ => false) = true ∧
    evalArt111SuspensiveTransfer {
      pathway := .originalTransferorNotarial (ymd 2024 1 10) (ymd 2025 1 10)
      receiptOrPaymentDay := ymd 2026 11 20, sameDayReceiptAfterAct := none
      incomeDeterminedAfterAct := some true, amountReceivedBani := 1000000
      payerObligatedToKeepAccounts := some true, taxActuallyWithheldAtPayment := none
      actualWithholdingDay := some (ymd 2026 11 19)
    } = .blocked (.conflict scopeIdArt111InvalidWithholdingDate 111066) := by
  decide +kernel

private theorem rat_half_add_half (t : Rat) : t / 2 + t / 2 = t := by
  have hhalf : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by decide +kernel
  calc t / 2 + t / 2
      = t * ((1 : Rat) / 2) + t * ((1 : Rat) / 2) := by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul]
    _ = t * ((1 : Rat) / 2 + (1 : Rat) / 2) := by rw [← Rat.mul_add]
    _ = t * 1 := by rw [hhalf]
    _ = t := Rat.mul_one t

/-- Universal budget-split conservation for `evalArt111MarketFloorAndBudget`:
    both exact shares AND payable-tax shares always conserve their respective totals. -/
theorem art111_budget_split_universal_conservation (f : Art111MarketFloorBudgetFacts)
    (r : Art111MarketFloorBudgetResult) (h : evalArt111MarketFloorAndBudget f = .value r) :
    r.stateBudgetShareExactBani + r.propertyLocationUatBudgetShareExactBani = r.taxExactBani ∧
    r.stateShareOfPayableTaxExactBani + r.uatShareOfPayableTaxExactBani = (r.taxArt66RoundedBani : Rat) := by
  unfold evalArt111MarketFloorAndBudget at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · rename_i hs
          simp only [hs, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Verdict.value.injEq] at h
          rw [← h]
          exact ⟨Rat.add_zero _, Rat.add_zero _⟩
        · dsimp only at h
          split at h
          · contradiction
          · simp only [Verdict.value.injEq] at h
            rw [← h]
            exact ⟨rat_half_add_half _, rat_half_add_half _⟩

theorem art111_missing_facts_checks :
    (match evalArt111OrdinaryDeadlines (.notarial (ymd 2026 6 10) none) with
      | .value r =>
          r.advanceCollectionStatus == .needsEvidence &&
          r.notaryRemittanceDeadlineDay == some (ymd 2026 7 27) &&
          r.missingFacts == [.inputFact "proc_notarial_collected_before_act_or_succession_close" []]
      | _ => false) = true ∧
    (match evalArt111SuspensiveTransfer {
        pathway := .originalTransferorNotarial (ymd 2024 1 10) (ymd 2025 1 10)
        receiptOrPaymentDay := ymd 2026 11 20, sameDayReceiptAfterAct := none
        incomeDeterminedAfterAct := some true, amountReceivedBani := 1000000
        payerObligatedToKeepAccounts := some true, taxActuallyWithheldAtPayment := none
        actualWithholdingDay := none } with
      | .value r =>
          r.status == .payerWithholdingRequiredNeedsEvidence &&
          r.taxArt66RoundedBani == some 30000 &&
          r.missingFacts == [.inputFact "f_tax_actually_withheld_at_payment" []]
      | _ => false) = true ∧
    (match evalArt111SuspensiveTransfer {
        pathway := .originalTransferorNotarial (ymd 2024 1 10) (ymd 2025 1 10)
        receiptOrPaymentDay := ymd 2025 1 10, sameDayReceiptAfterAct := none
        incomeDeterminedAfterAct := none, amountReceivedBani := 1000000
        payerObligatedToKeepAccounts := none, taxActuallyWithheldAtPayment := none
        actualWithholdingDay := none } with
      | .value r =>
          r.status == .needsEvidence &&
          r.missingFacts == [
            .inputFact "f_income_determined_after_act" [],
            .inputFact "f_same_day_receipt_after_act" [],
            .inputFact "f_payer_obligated_to_keep_accounts" []
          ]
      | _ => false) = true ∧
    (match evalArt111SuspensiveTransfer {
        pathway := .originalTransferorNotarial (ymd 2024 1 10) (ymd 2025 1 10)
        receiptOrPaymentDay := ymd 2026 11 20, sameDayReceiptAfterAct := none
        incomeDeterminedAfterAct := some true, amountReceivedBani := 1000000
        payerObligatedToKeepAccounts := none, taxActuallyWithheldAtPayment := none
        actualWithholdingDay := none } with
      | .value r =>
          r.status == .needsEvidence &&
          r.rateRat == some RoFiscal.Articles.CapitalGains.rate3Pct.toRat &&
          r.taxExactBani == some 30000 &&
          r.taxArt66RoundedBani == some 30000 &&
          r.stateBudgetShareExactBani == some 30000 &&
          r.uatBudgetShareExactBani == some 0 &&
          r.missingFacts == [.inputFact "f_payer_obligated_to_keep_accounts" []]
      | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art111
