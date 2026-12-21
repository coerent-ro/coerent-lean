-- ABOUTME: Kernel-verified Gold evaluators for Legea 227/2015 Article 48 (Titlul III - Reguli de aplicare a impozitului micro).
-- ABOUTME: Covers annual entry (2), voluntary opt-out bar (2^1), HoReCa CAENs (2^2)&54(4), inactivity/resumption (2^3)/(3^2), startup window & 30-vs-90-day dispute (3), and absence/exit rules (3^1)/(3^3).

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T04
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art48

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-! ## 1. Provenance Pinning for All 9 Active Paragraphs of Article 48 + Supporting Article 54(4) -/

private def art48_cites : List Cite := [
  { art := 4800, para := 100, textSha := 0x07a5e6db6275560354ebc16de48f87f540e529e333eede30f3bace8ee8159593 }, -- Art. 48(1)
  { art := 4800, para := 200, textSha := 0xb830ce861da29bb1925d3542cd39e53614d96beb4b65d63117be18f3979f3c5a }, -- Art. 48(2)
  { art := 4800, para := 201, textSha := 0x33627e15790f9a78c313f50df30541303acd1a1668ef1f16c3f559c51d081985 }, -- Art. 48(2^1)
  { art := 4800, para := 202, textSha := 0x2bccb0552f603e4699cff19cbe781ee250c31f70891ce94b9b408f26b7a64670 }, -- Art. 48(2^2)
  { art := 4800, para := 203, textSha := 0x32740256de299d97e6191387167d48ebbccef3176c5c68df72dd2cdc7399880a }, -- Art. 48(2^3)
  { art := 4800, para := 300, textSha := 0x181a69269ec194f650d17b6b6e4004c6faa2572ad15473801f3623d9558d8f23 }, -- Art. 48(3)
  { art := 4800, para := 301, textSha := 0x14fc7608129eebfe53fdf9146af8a39a5947381857b621aea9ddc4217b9b1258 }, -- Art. 48(3^1)
  { art := 4800, para := 302, textSha := 0xf19f7e6c0148aa4f6e49bf12cd11e05c626a8bbc60775af0d4d64dba4523b458 }, -- Art. 48(3^2)
  { art := 4800, para := 303, textSha := 0x019100ed13753e271a4448e697add48638d253a4cc104a0599c0ec10dbae64e1 }, -- Art. 48(3^3)
  { art := 5400, para := 400, textSha := 0xcc5ce795007a49c022301a8343d3a8b60d64ab8399dc0e81b11670340403b906 }  -- Art. 54(4) CAEN 5611/5612/5622
]

private def citeMatchesT04 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T04.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
           | none => false
           | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem art48_cites_fresh :
    art48_cites.all citeMatchesT04 = true := by
  decide +kernel

/-! ## Shared Calendar Quarter & Working-Day Helpers -/

/-- The first day of the stored wording of `Art. 48`: the consolidation of the Fiscal Code of 1 January 2025
    (`fiscal_code_dated_articles.json`, art. 48). The opt-out, HoReCa and startup rules answer from it. -/
def firstCoveredDay : Day := ymd 2025 1 1

private def credibleYear48 (y : Nat) : Bool :=
  decide (2000 ≤ y ∧ y ≤ 2100)

private def credibleDay48 (d : Day) : Bool :=
  decide (ymd 2000 1 1 ≤ d ∧ d ≤ ymd 2100 12 31)

private def daysInFiscalYear48 (y : Nat) : Nat :=
  if isLeapYear (y : Int) then 366 else 365

/-- Calendar quarter `(year, quarter 1..4)` containing `d`, and the immediately following quarter
    `(nextYear, nextQuarter)` (rolling Q4 cleanly into Q1 of `year + 1`). -/
private def dayQuarter (d : Day) : Nat × Nat :=
  let (y, m, _) := Core.dayToYmd d
  let q := (m - 1) / 3 + 1
  (y.toNat, q)

private def nextQuarterOf (year quarter : Nat) : Nat × Nat :=
  if quarter < 4 then (year, quarter + 1) else (year + 1, 1)

private def nextQuarterAfterDay (d : Day) : Nat × Nat :=
  let (y, q) := dayQuarter d
  nextQuarterOf y q

private def rollWorkingDayOpt (raw : Day) : Option Day :=
  match evalNextWorkingDayVerdict raw roHolidaysFullSpan with
  | .value d => some d
  | _ => none

/-! ## 2. Next-Year Annual Entry Option & 2026 Financial-Statement Cure (`Art. 48(2)` & `Art. 55(2)`) -/

inductive Art48AnnualEntryStatus where
  | eligibleNextFiscalYear
  | ineligibleNotRomanianLegalPerson
  | ineligibleNoAffirmativeElection
  | ineligibleExcludedSectorArt47s3
  | ineligibleSameYearEntryForbidden
  | ineligibleArt47ConditionsNotMet
  | ineligibleLateAnnualFinancialStatements
  | ineligiblePaidMicroTaxSinceOg16_2022
  | invalidApplicationYearOrDate
  | holidayTableOutOfRange
  | needsEvidence
deriving DecidableEq, Repr

/-- `paidMicroTaxSinceOg16_2022` is asked only for an application year before `oug8EntryWordingFirstYear`: whether
    the company has paid the microenterprise tax after 1 January 2023, the day `OG 16/2022` took effect. When it has,
    `hasArt48s2s2HorecaActivity` asks whether it carried out, through 31 December 2023, an activity of a CAEN code
    that `Art. 48(2^2)` lists; such a company "aplică condiția de a nu mai fi fost plătitoare de impozit pe veniturile
    microîntreprinderilor ... începând cu anul fiscal 2024", and `paidMicroTaxSinceArt48s2s2Year` asks whether it
    has paid the microenterprise tax from that fiscal year. -/
structure Art48AnnualEntryFacts where
  isRomanianLegalPerson : Option Bool
  optedInForMicro : Option Bool
  excludedSectorArt47s3 : Option Bool
  conditionsMetYear : Nat
  requestedApplicationYear : Nat
  meetsOtherArt47s1ConditionsAtPrevDec31 : Option Bool
  hasAnnualFsFilingObligation : Option Bool
  annualFsFiledOnTimeByDec31 : Option Bool
  annualFsFiledDay : Option Day
  paidMicroTaxSinceOg16_2022 : Option Bool
  hasArt48s2s2HorecaActivity : Option Bool := none
  paidMicroTaxSinceArt48s2s2Year : Option Bool := none
deriving DecidableEq, Repr

structure Art48AnnualEntryResult where
  status : Art48AnnualEntryStatus
  applicationFiscalYear : Option Nat
  regimeStartDay : Option Day
  statutoryNoticeDeadlineDay : Option Day
  effectiveNoticeDeadlineDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- The first fiscal year the stored `Art. 48(2)` governs. The consolidations of the Fiscal Code of 1 January 2025
    and of 31 December 2025 (`fiscal_code_dated_articles.json`, art. 48 alin. (2)) hold the wording in force
    through 2025: "Persoanele juridice române pot opta să aplice impozitul reglementat de prezentul titlu începând
    cu anul fiscal următor celui în care îndeplinesc condițiile de microîntreprindere prevăzute la art. 47 alin.
    (1) și dacă nu au mai fost plătitoare de impozit pe veniturile microîntreprinderilor ulterior datei de 1
    ianuarie 2023". No earlier text is stored. -/
def annualEntryFirstCoveredYear : Nat := 2025

/-- The first fiscal year of the `Art. 48(2)` wording of `OUG 8/2026 Art. 6 pct. 17`, which drops the condition of
    no microenterprise tax after 1 January 2023. Its `Art. 10 alin. (3)` applies the rewrite "inclusiv pentru
    încadrarea ca microîntreprindere în anul fiscal 2026". -/
def oug8EntryWordingFirstYear : Nat := 2026

/-- Whether the earlier wording of `Art. 48(2)` bars the entry: `some true` when the company has paid the
    microenterprise tax after 1 January 2023, or, under `Art. 48(2^2)`, from fiscal year 2024. From
    `oug8EntryWordingFirstYear` the condition is gone. Tax paid from fiscal year 2024 is also tax paid after
    1 January 2023, so it bars the entry before the other two facts are known. `none` while a fact it needs is
    unknown. -/
private def priorMicroTaxBarsEntry (f : Art48AnnualEntryFacts) : Option Bool :=
  if oug8EntryWordingFirstYear ≤ f.requestedApplicationYear then some false
  else
    match f.paidMicroTaxSinceOg16_2022, f.hasArt48s2s2HorecaActivity with
    | some false, _ => some false
    | some true, some false => some true
    | some true, some true => f.paidMicroTaxSinceArt48s2s2Year
    | _, _ => if f.paidMicroTaxSinceArt48s2s2Year == some true then some true else none

/-- `Art. 48(1)-(2)`, `Art. 47(3)`, `Art. 55(2)`, `OUG 8/2026 Art. 6 pct. 17`, `CPF Art. 75`, and `CPC Art. 181(2)`:
    - An application year before `annualEntryFirstCoveredYear` is before coverage. This is tested first.
    - Screens `Art. 47(3)` excluded sectors (banking, insurance, capital markets, gambling, upstream oil & gas).
    - Enforces entry ONLY starting with `conditionsMetYear + 1` (same-year entry rejected).
    - Before `oug8EntryWordingFirstYear`, refuses a company that has paid the microenterprise tax after
      1 January 2023 (the earlier wording of `Art. 48(2)`), or from fiscal year 2024 for a company of
      `Art. 48(2^2)`, and asks when that is not known. A known bar answers before any question is asked.
    - Validates consistency between `annualFsFiledOnTimeByDec31` and `annualFsFiledDay` BEFORE shortcuts
      (rejecting contradictory `filedOnTimeByDec31 = true` with `filedDay > Dec 31` of `conditionsMetYear`).
    - Applies the `Art. 48(2)` sentence 2 FY 2026 financial-statement cure (`annualFsFiledDay ≤ 2026-03-31`
      inclusive) while computing the ordinary `Art. 55(2)` `31 March` notice date (separate from the
      transitional `OUG 8/2026 Art. 10(4)` re-declaration window) rolled via `CPF Art. 75` / `CPC Art. 181(2)`. -/
def evalArt48AnnualEntryOption (f : Art48AnnualEntryFacts) : Verdict Art48AnnualEntryResult :=
  let conflictingFsDate : Bool :=
    match f.annualFsFiledDay with
    | none => false
    | some d =>
        !credibleDay48 d ||
        (f.annualFsFiledOnTimeByDec31 == some true &&
         decide (ymd (f.conditionsMetYear : Int) 12 31 < d))
  if f.requestedApplicationYear < annualEntryFirstCoveredYear then
    .blocked (.beforeCoverage (ymd (annualEntryFirstCoveredYear : Int) 1 1))
  else if !credibleYear48 f.conditionsMetYear || !credibleYear48 f.requestedApplicationYear ||
     conflictingFsDate then
    .value ⟨.invalidApplicationYearOrDate, none, none, none, none, []⟩
  else if f.isRomanianLegalPerson == some false then
    .value ⟨.ineligibleNotRomanianLegalPerson, none, none, none, none, []⟩
  else if f.optedInForMicro == some false then
    .value ⟨.ineligibleNoAffirmativeElection, none, none, none, none, []⟩
  else if f.excludedSectorArt47s3 == some true then
    .value ⟨.ineligibleExcludedSectorArt47s3, none, none, none, none, []⟩
  else if priorMicroTaxBarsEntry f == some true then
    .value ⟨.ineligiblePaidMicroTaxSinceOg16_2022, none, none, none, none, []⟩
  else if f.isRomanianLegalPerson == none || f.optedInForMicro == none ||
          f.excludedSectorArt47s3 == none then
    let missingGate : List FactKey :=
      (if f.isRomanianLegalPerson.isNone then [.inputFact "f_is_romanian_legal_person" []] else []) ++
      (if f.optedInForMicro.isNone then [.inputFact "f_opted_in_for_micro" []] else []) ++
      (if f.excludedSectorArt47s3.isNone then [.inputFact "f_excluded_sector_art47s3" []] else [])
    .value ⟨.needsEvidence, none, none, none, none, missingGate⟩
  else if f.requestedApplicationYear == f.conditionsMetYear then
    .value ⟨.ineligibleSameYearEntryForbidden, none, none, none, none, []⟩
  else if f.requestedApplicationYear != f.conditionsMetYear + 1 then
    .value ⟨.invalidApplicationYearOrDate, none, none, none, none, []⟩
  else if f.meetsOtherArt47s1ConditionsAtPrevDec31 == some false then
    .value ⟨.ineligibleArt47ConditionsNotMet, none, none, none, none, []⟩
  else if f.meetsOtherArt47s1ConditionsAtPrevDec31 == none then
    .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_meets_other_art47s1_conditions_at_prev_dec31" []]⟩
  else if priorMicroTaxBarsEntry f == none then
    let missingPrior : List FactKey :=
      if f.paidMicroTaxSinceOg16_2022.isNone then
        [.inputFact "f_paid_micro_tax_since_og16_2022" []]
      else if f.hasArt48s2s2HorecaActivity.isNone then
        [.inputFact "f_has_art48s2s2_horeca_activity" []]
      else
        [.inputFact "f_paid_micro_tax_since_art48s2s2_year" []]
    .value ⟨.needsEvidence, none, none, none, none, missingPrior⟩
  else
    let filingStatus : Option Bool :=
      match f.hasAnnualFsFilingObligation with
      | none => none
      | some false => some true
      | some true =>
          match f.annualFsFiledOnTimeByDec31 with
          | some true => some true
          | none =>
              if f.requestedApplicationYear == 2026 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17 (Art. 48(2))
                match f.annualFsFiledDay with
                | some d => some (decide (d ≤ ymd 2026 3 31))
                | none => none
              else none
          | some false =>
              if f.requestedApplicationYear == 2026 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17 (Art. 48(2))
                match f.annualFsFiledDay with
                | some d => some (decide (d ≤ ymd 2026 3 31))
                | none => none
              else some false
    match filingStatus with
    | none =>
        let missingFs : List FactKey :=
          if f.hasAnnualFsFilingObligation.isNone then
            [.inputFact "f_has_annual_fs_filing_obligation" []]
          else if f.annualFsFiledOnTimeByDec31.isNone then
            if f.requestedApplicationYear == 2026 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17 (Art. 48(2))
              [.inputFact "f_annual_fs_filed_on_time_by_dec31" [], .inputFact "f_annual_fs_filed_date" []]
            else
              [.inputFact "f_annual_fs_filed_on_time_by_dec31" []]
          else
            [.inputFact "f_annual_fs_filed_date" []]
        .value ⟨.needsEvidence, none, none, none, none, missingFs⟩
    | some false => .value ⟨.ineligibleLateAnnualFinancialStatements, none, none, none, none, []⟩
    | some true =>
        let appY := f.requestedApplicationYear
        let startD := ymd (appY : Int) 1 1
        let rawNotice := ymd (appY : Int) 3 31
        match rollWorkingDayOpt rawNotice with
        | some effNotice =>
            .value ⟨.eligibleNextFiscalYear, some appY, some startD, some rawNotice, some effNotice, []⟩
        | none =>
            .value ⟨.holidayTableOutOfRange, some appY, some startD, some rawNotice, none, []⟩

/-- A same-year entry is refused in every covered year, 2025 included (`annualEntryFirstCoveredYear`), for a
    company that has paid no microenterprise tax since 1 January 2023. -/
theorem art48_2_same_year_entry_always_rejected (f : Art48AnnualEntryFacts)
    (hCov : annualEntryFirstCoveredYear ≤ f.requestedApplicationYear)
    (hCred : credibleYear48 f.conditionsMetYear = true)
    (hNoFs : f.annualFsFiledDay = none)
    (hRo : f.isRomanianLegalPerson = some true)
    (hOpt : f.optedInForMicro = some true)
    (hSec : f.excludedSectorArt47s3 = some false)
    (hNoMicro : f.paidMicroTaxSinceOg16_2022 = some false)
    (hSame : f.requestedApplicationYear = f.conditionsMetYear) :
    evalArt48AnnualEntryOption f = .value ⟨.ineligibleSameYearEntryForbidden, none, none, none, none, []⟩ := by
  unfold evalArt48AnnualEntryOption
  rw [hSame] at hCov
  have hNotBefore : ¬ f.conditionsMetYear < annualEntryFirstCoveredYear := Nat.not_lt.mpr hCov
  simp [hSame, hNotBefore, hCred, hNoFs, hRo, hOpt, hSec, priorMicroTaxBarsEntry, hNoMicro]

/-- `Art. 48(2)` by application year, for a company that meets every condition and has no statements to file.
    A request for 2024, also a same-year one or one without evidence, is before coverage and is not decided.
    2025 is decided by the wording of the 2025 consolidations: a company that has paid the microenterprise tax
    after 1 January 2023 cannot enter, and the fact is asked. A company that has paid it and is not one of the
    hospitality companies of `Art. 48(2^2)` is refused before the other conditions are asked. A hospitality company
    that paid it only before fiscal year 2024 can enter. 2026 and 2027 are decided by the `OUG 8/2026` wording,
    which does not ask it. -/
theorem annual_entry_follows_the_stored_paragraph :
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2024, 2024, some true, some false, none, none, some false, none, none⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt48AnnualEntryOption ⟨none, none, none, 2023, 2024, none, none, none, none, none, none, none⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2024, 2025, some true, some false, none, none, some false, none, none⟩ =
      .value ⟨.eligibleNextFiscalYear, some 2025, some (ymd 2025 1 1), some (ymd 2025 3 31), some (ymd 2025 3 31), []⟩ ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2024, 2025, some true, some false, none, none, some true, none, none⟩ =
      .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_has_art48s2s2_horeca_activity" []]⟩ ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2024, 2025, some true, some false, none, none, none, none, none⟩ =
      .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_paid_micro_tax_since_og16_2022" []]⟩ ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2025, 2026, some true, some false, none, none, some true, none, none⟩ =
      .value ⟨.eligibleNextFiscalYear, some 2026, some (ymd 2026 1 1), some (ymd 2026 3 31), some (ymd 2026 3 31), []⟩ ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2026, 2027, some true, some false, none, none, none, none, none⟩ =
      .value ⟨.eligibleNextFiscalYear, some 2027, some (ymd 2027 1 1), some (ymd 2027 3 31), some (ymd 2027 3 31), []⟩ ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2024, 2025, none, some false, none, none, some true, some false, none⟩ =
      .value ⟨.ineligiblePaidMicroTaxSinceOg16_2022, none, none, none, none, []⟩ ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2024, 2025, some true, some false, none, none, some true, some true, some false⟩ =
      .value ⟨.eligibleNextFiscalYear, some 2025, some (ymd 2025 1 1), some (ymd 2025 3 31), some (ymd 2025 3 31), []⟩ ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2024, 2025, some true, some false, none, none, some true, some true, some true⟩ =
      .value ⟨.ineligiblePaidMicroTaxSinceOg16_2022, none, none, none, none, []⟩ ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2024, 2025, some true, some false, none, none, some true, some true, none⟩ =
      .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_paid_micro_tax_since_art48s2s2_year" []]⟩ ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2024, 2025, some true, some false, none, none, none, some true, some true⟩ =
      .value ⟨.ineligiblePaidMicroTaxSinceOg16_2022, none, none, none, none, []⟩ ∧
    evalArt48AnnualEntryOption ⟨some true, some true, some false, 2024, 2025, none, some false, none, none, none, none, some true⟩ =
      .value ⟨.ineligiblePaidMicroTaxSinceOg16_2022, none, none, none, none, []⟩ := by
  decide +kernel

/-! ## 3. Voluntary Opt-Out Prohibition Mid-Year & Next-Year CIT Switch (`Art. 48(2^1)` & `Art. 55(5)`) -/

inductive Art48VoluntaryOptOutStatus where
  | permittedNextYearOptOut
  | prohibitedMidYearVoluntarySwitch
  | governedByMandatoryArt52Exit
  | outsideArt48Para2s1NotMicro
  | invalidTaxYears
  | holidayTableOutOfRange
  | needsEvidence
deriving DecidableEq, Repr

structure Art48VoluntaryOptOutFacts where
  isCurrentMicroEnterprise : Option Bool
  hasMandatoryArt52MidYearExitTrigger : Option Bool
  currentMicroTaxYear : Nat
  requestedCitStartYear : Nat
  wantsMidYearVoluntarySwitch : Bool
deriving DecidableEq, Repr

structure Art48VoluntaryOptOutResult where
  status : Art48VoluntaryOptOutStatus
  voluntaryMidYearSwitchAllowed : Option Bool
  earliestAllowedCitStartDay : Option Day
  statutoryNoticeDeadlineDay : Option Day
  effectiveNoticeDeadlineDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 48(2^1)`, `Art. 55(5)`, `OG 16/2022` / `Legea 370/2022` (effective `2023`), `CPF Art. 75`, and `CPC Art. 181(2)`:
    - A current micro tax year before the year of `firstCoveredDay` is before coverage. This is tested first.
    - Prohibits voluntary mid-year opt-out to corporate profit tax (except mandatory `Art. 52` exits).
    - Permits voluntary opt-out strictly starting with `currentMicroTaxYear + 1` (or later), computing
      the `31 March` notice date rolled over weekends and Romanian public holidays (`2025–2032`). -/
private abbrev firstCoveredYear48 : Nat := 2025

def evalArt48VoluntaryOptOut (f : Art48VoluntaryOptOutFacts) : Verdict Art48VoluntaryOptOutResult :=
  if f.currentMicroTaxYear < firstCoveredYear48 then
    .blocked (.beforeCoverage firstCoveredDay)
  else if !credibleYear48 f.currentMicroTaxYear || !credibleYear48 f.requestedCitStartYear then
    .value ⟨.invalidTaxYears, none, none, none, none, []⟩
  else if f.isCurrentMicroEnterprise == some false then
    .value ⟨.outsideArt48Para2s1NotMicro, none, none, none, none, []⟩
  else if f.isCurrentMicroEnterprise == none then
    .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_is_current_micro_enterprise" []]⟩
  else if f.hasMandatoryArt52MidYearExitTrigger == some true then
    .value ⟨.governedByMandatoryArt52Exit, none, none, none, none, []⟩
  else if f.hasMandatoryArt52MidYearExitTrigger == none then
    .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_has_mandatory_art52_mid_year_exit_trigger" []]⟩
  else if f.requestedCitStartYear < f.currentMicroTaxYear then
    .value ⟨.invalidTaxYears, none, none, none, none, []⟩
  else
    let nextY := f.currentMicroTaxYear + 1
    let earliestCit := ymd (nextY : Int) 1 1
    if f.wantsMidYearVoluntarySwitch || f.requestedCitStartYear == f.currentMicroTaxYear then
      let rawNotice := ymd (nextY : Int) 3 31
      .value ⟨.prohibitedMidYearVoluntarySwitch, some false, some earliestCit,
        some rawNotice, rollWorkingDayOpt rawNotice, []⟩
    else
      let targetCitStart := ymd (f.requestedCitStartYear : Int) 1 1
      let rawNotice := ymd (f.requestedCitStartYear : Int) 3 31
      match rollWorkingDayOpt rawNotice with
      | some effNotice =>
          .value ⟨.permittedNextYearOptOut, some false, some targetCitStart,
            some rawNotice, some effNotice, []⟩
      | none =>
          .value ⟨.holidayTableOutOfRange, some false, some targetCitStart, some rawNotice, none, []⟩

theorem art48_2s1_mid_year_voluntary_switch_always_prohibited (f : Art48VoluntaryOptOutFacts)
    (hCred1 : credibleYear48 f.currentMicroTaxYear = true)
    (hCred2 : credibleYear48 f.requestedCitStartYear = true)
    (h2025 : 2025 ≤ f.currentMicroTaxYear)
    (hMicro : f.isCurrentMicroEnterprise = some true)
    (hNo52 : f.hasMandatoryArt52MidYearExitTrigger = some false)
    (hGe : f.currentMicroTaxYear ≤ f.requestedCitStartYear)
    (hMid : f.wantsMidYearVoluntarySwitch = true) :
    ∃ r, evalArt48VoluntaryOptOut f = .value r ∧
      r.status = .prohibitedMidYearVoluntarySwitch ∧ r.voluntaryMidYearSwitchAllowed = some false := by
  unfold evalArt48VoluntaryOptOut
  have hNotLt25 : ¬ f.currentMicroTaxYear < 2025 := Nat.not_lt.mpr h2025
  have hNotLt : ¬ f.requestedCitStartYear < f.currentMicroTaxYear := Nat.not_lt.mpr hGe
  simp [hCred1, hCred2, hNotLt25, hMicro, hNo52, hNotLt, hMid]

/-! ## 4. Historical Hospitality CAEN Prior-Micro Rule (`Art. 48(2^2)` & `Art. 54(4)` CAEN Rev. 3) -/

inductive HorecaCaen48s2s2 where
  | caen5510_hotels
  | caen5520_shortStay
  | caen5530_camping
  | caen5590_otherAccommodation
  | caen5610_restaurants
  | caen5611_restaurantsRev3            -- Art. 54(4) OUG 156/2024 pct. 6 (from 2025-01-01)
  | caen5612_mobileFoodServicesRev3     -- Art. 54(4) OUG 156/2024 pct. 6 (from 2025-01-01)
  | caen5621_eventCatering
  | caen5622_otherFoodServiceRev3       -- Art. 54(4) OUG 156/2024 pct. 6 (from 2025-01-01)
  | caen5629_otherFoodService
  | caen5630_barsBeverages
  | otherNonHorecaCaen
  | unknown
deriving DecidableEq, Repr

inductive Art48HorecaStatus where
  | eligibleFor2025NotMicroSince2024
  | eligibleFor2025ContinuingMicroFrom2024
  | barredFor2025ReentryAlreadyMicroFrom2024
  | priorMicroRestrictionRepealedFrom2026ByOug8
  | outsideArt48Para2s2NotHorecaCaen
  | outsideArt48Para2s2NoPre2024HorecaActivity
  | invalidTaxYear
  | needsEvidence
deriving DecidableEq, Repr

structure Art48HorecaPriorMicroFacts where
  caenCode : HorecaCaen48s2s2
  conductedHorecaActivityThrough2023Dec31 : Option Bool
  targetApplicationYear : Nat
  wasMicroIn2024OrLaterBeforeTarget : Option Bool
  isReenteringIn2025AfterPriorExit : Option Bool
deriving DecidableEq, Repr

structure Art48HorecaPriorMicroResult where
  status : Art48HorecaStatus
  priorMicroConditionSatisfied : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 48(2^2)`, `Art. 54(4)` (`OUG 156/2024 pct. 6`), and `OUG 8/2026 Art. 6 pct. 17`:
    - Covers all 8 original `Art. 48(2^2)` CAEN Rev. 2 codes (`5510, 5520, 5530, 5590, 5610, 5621, 5629, 5630`)
      PLUS the 3 `Art. 54(4)` CAEN Rev. 3 successor codes (`5611, 5612, 5622`) applicable from `2025-01-01`!
    - Preserves the `2023-12-31` historical HoReCa activity cutoff (`conductedHorecaActivityThrough2023Dec31`).
    - Distinguishes FY 2025 **re-entry** after having been micro in 2024 (barred!) from FY 2025
      **continuous** micro status from 2024 (not barred by the once-only re-entry test!).
    - Keeps `OUG 8/2026 Art. 6 pct. 17` repeal of the prior-micro bar from FY `2026+`.
    - A target year before the year of `firstCoveredDay` is before coverage. This is tested first. -/
def evalArt48HorecaPriorMicroRule (f : Art48HorecaPriorMicroFacts) : Verdict Art48HorecaPriorMicroResult :=
  if f.targetApplicationYear < firstCoveredYear48 then
    .blocked (.beforeCoverage firstCoveredDay)
  else if !credibleYear48 f.targetApplicationYear then
    .value ⟨.invalidTaxYear, none, []⟩
  else
    match f.caenCode with
    | .unknown => .value ⟨.needsEvidence, none, [.inputFact "f_caen_code" []]⟩
    | .otherNonHorecaCaen => .value ⟨.outsideArt48Para2s2NotHorecaCaen, none, []⟩
    | _ =>
        match f.conductedHorecaActivityThrough2023Dec31 with
        | none => .value ⟨.needsEvidence, none, [.inputFact "f_conducted_horeca_activity_through2023_dec31" []]⟩
        | some false => .value ⟨.outsideArt48Para2s2NoPre2024HorecaActivity, none, []⟩
        | some true =>
            if 2026 ≤ f.targetApplicationYear then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17, Art. 10(3) (Art. 48(2^2))
              .value ⟨.priorMicroRestrictionRepealedFrom2026ByOug8, some true, []⟩
            else
              -- targetApplicationYear == 2025
              match f.wasMicroIn2024OrLaterBeforeTarget with
              | none => .value ⟨.needsEvidence, none, [.inputFact "f_was_micro_in2024_or_later_before_target" []]⟩
              | some false => .value ⟨.eligibleFor2025NotMicroSince2024, some true, []⟩
              | some true =>
                  match f.isReenteringIn2025AfterPriorExit with
                  | none => .value ⟨.needsEvidence, none, [.inputFact "f_is_reentering_in2025_after_prior_exit" []]⟩
                  | some true => .value ⟨.barredFor2025ReentryAlreadyMicroFrom2024, some false, []⟩
                  | some false => .value ⟨.eligibleFor2025ContinuingMicroFrom2024, some true, []⟩

/-! ## 5. Temporary Inactivity & Resumption 30-Day Window (`Art. 48(2^3)` & `Art. 48(3^2)`) -/

inductive InactivityPhase where
  | inTemporaryInactivityArt48s2s3
  | resumingActivityArt48s3s2
deriving DecidableEq, Repr

inductive Art48InactivityStatus where
  | preservedMicroDuringInactivity
  | contradictoryActiveExcludedBusinessDuringInactivity
  | continuesMicroOnResumption
  | continuesMicroWithin30DayWindow
  | exitsToCitExcludedActivityArt52s4
  | losesMicroMissed30DayResumptionWindow
  | subsequentLossRequiresArt52s3Evaluation
  | ineligibleNotExistingMicro
  | ineligibleInactivityNotRegisteredInOnrc
  | ineligibleNotRomanianLegalPerson
  | ineligibleStateOrUatCapital
  | ineligibleMultiMicroNotDesignatedAtResumption
  | ineligibleLateAnnualFinancialStatements
  | invalidDates
  | needsEvidence
deriving DecidableEq, Repr

structure Art48InactivityAndResumptionFacts where
  phase : InactivityPhase
  wasExistingMicroBeforeInactivity : Option Bool
  inactivityRegisteredInTradeRegister : Option Bool
  isRomanianLegalPerson : Option Bool
  heldByStateOrUat : Option Bool
  startedExcludedActivityArt47s3FI : Option Bool
  -- Art. 48(3^2) resumption fields (ignored during pure inactivity phase):
  resumptionMentionDay : Option Day
  assessmentDay : Option Day
  soleMicroDesignatedAtResumption : Option Bool
  hasAnnualFsFilingObligation : Option Bool
  annualFsFiledOnTime : Option Bool
  annualFsFiledDay : Option Day
  hadExistingQualifyingEmployeeAtResumption : Option Bool
  firstQualifyingHireDay : Option Day
  confirmedNoQualifyingHireByAssessment : Option Bool
  hasQualifyingEmployeeAtAssessment : Option Bool
deriving DecidableEq, Repr

structure Art48InactivityAndResumptionResult where
  status : Art48InactivityStatus
  resumption30DayDeadlineDay : Option Day
  switchesToCit : Option Bool
  citStartYear : Option Nat
  citStartQuarter : Option Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- The first year of a resumption mention this module answers for. `Art. 48(2^3)` and `(3^2)` were added with
    effect from 1 January 2024 (`OUG 115/2023 Art. LIII pct. 36-37`) and stand unchanged since. The model holds
    no law text for a date before 1 January 2025, so a resumption of 2024 is before coverage too. -/
def resumptionFirstCoveredYear : Nat := 2025

/-- `Art. 48(2^3)`, `Art. 48(3^2)`, `Art. 48(2)` (2026 filing cure), and `Art. 52(4)`:
    - A resumption mentioned before `resumptionFirstCoveredYear` is before coverage. This is tested first.
    - During ONRC-registered temporary inactivity (`Art. 48(2^3)`), derogates from **all** of
      `Art. 47(1)` (including lit. `d)` state/UAT capital!), `Art. 47(4)`, and `Art. 52` for an
      existing Romanian legal-person microenterprise; reports contradictory active excluded business
      separately from the suspended `Art. 52(4)` exit rule.
    - Upon ONRC resumption mention (`Art. 48(3^2)`), re-tests `Art. 47(1)(d)`,
      `(h)` AT RESUMPTION, `(i)` (rejecting future `annualFsFiledDay > assessDay` or conflicting
      `annualFsFiledOnTime`), and the nominal 30-calendar-day staffing window (`resDay + 30`,
      without `CPC Art. 181` procedural rollover).
    - Allows an already qualifying worker at resumption (`hadExistingQualifyingEmployeeAtResumption`),
      requires explicit `confirmedNoQualifyingHireByAssessment = some true` before finding a missed
      window, defers subsequent employee loss inside/outside the window to `Art. 52(3)`, and does
      NOT fabricate a `citStartQuarter` on a missed 30-day resumption window (since neither
      `Art. 48(3^2)` nor `Art. 52(3)` fixes an expiry-quarter anchor). -/
def evalArt48TemporaryInactivityAndResumption (f : Art48InactivityAndResumptionFacts) :
    Verdict Art48InactivityAndResumptionResult :=
  let resumptionYear : Option Int :=
    match f.phase, f.resumptionMentionDay with
    | .resumingActivityArt48s3s2, some resDay => some (Core.dayToYmd resDay).1
    | _, _ => none
  if resumptionYear.any (· < (resumptionFirstCoveredYear : Int)) then
    .blocked (.beforeCoverage (ymd (resumptionFirstCoveredYear : Int) 1 1))
  else if f.wasExistingMicroBeforeInactivity == some false then
    .value ⟨.ineligibleNotExistingMicro, none, none, none, none, []⟩
  else if f.inactivityRegisteredInTradeRegister == some false then
    .value ⟨.ineligibleInactivityNotRegisteredInOnrc, none, none, none, none, []⟩
  else if f.isRomanianLegalPerson == some false then
    .value ⟨.ineligibleNotRomanianLegalPerson, none, none, none, none, []⟩
  else if f.wasExistingMicroBeforeInactivity == none ||
          f.inactivityRegisteredInTradeRegister == none ||
          f.isRomanianLegalPerson == none then
    let missingGate : List FactKey :=
      (if f.wasExistingMicroBeforeInactivity.isNone then [.inputFact "f_was_existing_micro_before_inactivity" []] else []) ++
      (if f.inactivityRegisteredInTradeRegister.isNone then [.inputFact "f_inactivity_registered_in_trade_register" []] else []) ++
      (if f.isRomanianLegalPerson.isNone then [.inputFact "f_is_romanian_legal_person" []] else [])
    .value ⟨.needsEvidence, none, none, none, none, missingGate⟩
  else
    match f.phase with
    | .inTemporaryInactivityArt48s2s3 =>
        -- Art. 48(2^3) derogates from ALL of Art. 47(1) (including lit. d) state/UAT capital),
        -- Art. 47(4), and Art. 52 for the entire temporary inactivity period!
        match f.startedExcludedActivityArt47s3FI with
        | none => .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_started_excluded_activity_art47s3_fi" []]⟩
        | some true => .value ⟨.contradictoryActiveExcludedBusinessDuringInactivity, none, none, none, none, []⟩
        | some false => .value ⟨.preservedMicroDuringInactivity, none, some false, none, none, []⟩
    | .resumingActivityArt48s3s2 =>
        -- Gate chronology BEFORE evaluating capital, excluded-activity, or sole-micro designation consequences!
        let badSuppliedDay : Bool :=
          (match f.resumptionMentionDay with | some d => !credibleDay48 d | none => false) ||
          (match f.assessmentDay with | some d => !credibleDay48 d | none => false) ||
          (match f.annualFsFiledDay with | some d => !credibleDay48 d | none => false) ||
          (match f.firstQualifyingHireDay with | some d => !credibleDay48 d | none => false)
        let badChronology : Bool :=
          match f.resumptionMentionDay, f.assessmentDay with
          | some resDay, some assessDay =>
              let (resY, _, _) := Core.dayToYmd resDay
              let badFiledDay := match f.annualFsFiledDay with
                | some d =>
                    assessDay < d ||
                    (f.annualFsFiledOnTime == some true && resY == 2026 && decide (ymd 2025 12 31 < d)) -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17 (Art. 48(2))
                | none => false
              let badHireDay := match f.firstQualifyingHireDay with
                | some h => h < resDay || assessDay < h
                | none => false
              assessDay < resDay || badFiledDay || badHireDay
          | some resDay, none =>
              match f.firstQualifyingHireDay with
              | some h => h < resDay
              | none => false
          | none, some assessDay =>
              (match f.annualFsFiledDay with | some d => assessDay < d | none => false) ||
              (match f.firstQualifyingHireDay with | some h => assessDay < h | none => false)
          | none, none => false
        let contradictoryNoHire : Bool :=
          f.confirmedNoQualifyingHireByAssessment == some true &&
          (f.firstQualifyingHireDay.isSome ||
           f.hadExistingQualifyingEmployeeAtResumption == some true ||
           f.hasQualifyingEmployeeAtAssessment == some true)
        if badSuppliedDay || badChronology || contradictoryNoHire then
          .value ⟨.invalidDates, none, none, none, none, []⟩
        else
          match f.resumptionMentionDay with
          | none => .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_resumption_mention_date" []]⟩
          | some resDay =>
              let (resY, _, _) := Core.dayToYmd resDay
              if f.heldByStateOrUat == some true then
                .value ⟨.ineligibleStateOrUatCapital, none, some true, none, none, []⟩
              else if f.startedExcludedActivityArt47s3FI == some true then
                .value ⟨.exitsToCitExcludedActivityArt52s4, none, some true, none, none, []⟩
              else if f.soleMicroDesignatedAtResumption == some false then
                .value ⟨.ineligibleMultiMicroNotDesignatedAtResumption, none, some true, none, none, []⟩
              else if f.heldByStateOrUat == none ||
                      f.startedExcludedActivityArt47s3FI == none ||
                      f.soleMicroDesignatedAtResumption == none then
                let missingResGate : List FactKey :=
                  (if f.heldByStateOrUat.isNone then [.inputFact "f_held_by_state_or_uat" []] else []) ++
                  (if f.startedExcludedActivityArt47s3FI.isNone then [.inputFact "f_started_excluded_activity_art47s3_fi" []] else []) ++
                  (if f.soleMicroDesignatedAtResumption.isNone then [.inputFact "f_sole_micro_designated_at_resumption" []] else [])
                .value ⟨.needsEvidence, none, none, none, none, missingResGate⟩
              else match f.assessmentDay with
              | none => .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_assessment_date" []]⟩
              | some assessDay =>
                  let filingOpt : Option Bool :=
                    match f.hasAnnualFsFilingObligation with
                    | none => none
                    | some false => some true
                    | some true =>
                        match f.annualFsFiledOnTime with
                        | some true => some true
                        | some false =>
                            if resY == 2026 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17 (Art. 48(2))
                              match f.annualFsFiledDay with
                              | some d => some (decide (d ≤ ymd 2026 3 31))
                              | none => none
                            else some false
                        | none =>
                            if resY == 2026 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17 (Art. 48(2))
                              match f.annualFsFiledDay with
                              | some d => some (decide (d ≤ ymd 2026 3 31))
                              | none => none
                            else none
                  match filingOpt with
                  | none =>
                      let missingFs : List FactKey :=
                        if f.hasAnnualFsFilingObligation.isNone then
                          [.inputFact "f_has_annual_fs_filing_obligation" []]
                        else if f.annualFsFiledOnTime.isNone then
                          if resY == 2026 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17 (Art. 48(2))
                            [.inputFact "f_annual_fs_filed_on_time" [], .inputFact "f_annual_fs_filed_date" []]
                          else
                            [.inputFact "f_annual_fs_filed_on_time" []]
                        else
                          [.inputFact "f_annual_fs_filed_date" []]
                      .value ⟨.needsEvidence, none, none, none, none, missingFs⟩
                  | some false =>
                      .value ⟨.ineligibleLateAnnualFinancialStatements, some (resDay + 30), some true, none, none, []⟩
                  | some true =>
                      let dl := resDay + 30
                      if f.hadExistingQualifyingEmployeeAtResumption == some true then
                        if f.hasQualifyingEmployeeAtAssessment == some false then
                          .value ⟨.subsequentLossRequiresArt52s3Evaluation, some dl, none, none, none, []⟩
                        else if assessDay == resDay || f.hasQualifyingEmployeeAtAssessment == some true then
                          .value ⟨.continuesMicroOnResumption, some dl, some false, none, none, []⟩
                        else
                          .value ⟨.needsEvidence, some dl, none, none, none, [.inputFact "f_has_qualifying_employee_at_assessment" []]⟩
                      else match f.firstQualifyingHireDay with
                      | some h =>
                          if dl < h then
                            -- Subsequent hire missed day 30; only declare failure once absence of an
                            -- existing worker at resumption is explicitly confirmed!
                            if f.hadExistingQualifyingEmployeeAtResumption == some false then
                              .value ⟨.losesMicroMissed30DayResumptionWindow, some dl, some true, none, none, []⟩
                            else
                              .value ⟨.needsEvidence, some dl, none, none, none, [.inputFact "f_had_existing_qualifying_employee_at_resumption" []]⟩
                          else if f.hasQualifyingEmployeeAtAssessment == some false then
                            .value ⟨.subsequentLossRequiresArt52s3Evaluation, some dl, none, none, none, []⟩
                          else if assessDay == h || f.hasQualifyingEmployeeAtAssessment == some true then
                            .value ⟨.continuesMicroOnResumption, some dl, some false, none, none, []⟩
                          else
                            .value ⟨.needsEvidence, some dl, none, none, none, [.inputFact "f_has_qualifying_employee_at_assessment" []]⟩
                      | none =>
                          if f.hasQualifyingEmployeeAtAssessment == some true then
                            -- Employee is present at assessment, but timing (at resumption vs hire date) is unknown!
                            let missingTiming : List FactKey :=
                              (if f.hadExistingQualifyingEmployeeAtResumption.isNone then
                                [.inputFact "f_had_existing_qualifying_employee_at_resumption" []] else []) ++
                              [.inputFact "f_first_qualifying_hire_date" []]
                            .value ⟨.needsEvidence, some dl, none, none, none, missingTiming⟩
                          else if f.confirmedNoQualifyingHireByAssessment == some true then
                            -- Require explicit absence of an existing worker at resumption before concluding
                            -- either no-loss continuation or missed-window exit!
                            if f.hadExistingQualifyingEmployeeAtResumption != some false then
                              .value ⟨.needsEvidence, some dl, none, none, none, [.inputFact "f_had_existing_qualifying_employee_at_resumption" []]⟩
                            else if assessDay ≤ dl then
                              .value ⟨.continuesMicroWithin30DayWindow, some dl, some false, none, none, []⟩
                            else
                              .value ⟨.losesMicroMissed30DayResumptionWindow, some dl, some true, none, none, []⟩
                          else
                            let missingStaff : List FactKey :=
                              (if f.hadExistingQualifyingEmployeeAtResumption.isNone then
                                [.inputFact "f_had_existing_qualifying_employee_at_resumption" []] else []) ++
                              [.inputFact "f_first_qualifying_hire_date" []] ++
                              (if f.confirmedNoQualifyingHireByAssessment.isNone then
                                [.inputFact "f_confirmed_no_qualifying_hire_by_assessment" []] else [])
                            .value ⟨.needsEvidence, some dl, none, none, none, missingStaff⟩

/-- Universal invariant (`Art. 48(2^3)`): ONRC-registered temporary inactivity preserves an
    existing Romanian microenterprise regardless of `Art. 47(1)(d)` state/UAT capital. -/
theorem art48_2s3_inactivity_derogates_from_state_capital
    (f : Art48InactivityAndResumptionFacts)
    (hPhase : f.phase = .inTemporaryInactivityArt48s2s3)
    (hRo : f.isRomanianLegalPerson = some true)
    (hEx : f.wasExistingMicroBeforeInactivity = some true)
    (hOnrc : f.inactivityRegisteredInTradeRegister = some true)
    (hNoExcl : f.startedExcludedActivityArt47s3FI = some false) :
    evalArt48TemporaryInactivityAndResumption f =
      .value ⟨.preservedMicroDuringInactivity, none, some false, none, none, []⟩ := by
  simp [evalArt48TemporaryInactivityAndResumption, hPhase, hRo, hEx, hOnrc, hNoExcl]

/-! ## 6. Newly Incorporated Startup Window & Explicit 30-vs-90-Day Transitional Dispute (`Art. 48(3)`) -/

inductive Art48StartupWindowStatus where
  | eligibleMicroWithinWindow
  | eligibleMicroTimelyHire
  | exitsToCitNextQuarterAfterWindow
  | historicalPreOug8WindowExitRequiresHistoricalLaw
  | exitsToCitSameQuarterArt52s2
  | subsequentLossRequiresArt52s3Evaluation
  | transitionalDispute30vs90DaysOug8
  | ineligibleAtRegistration
  | invalidDates
  | needsEvidence
deriving DecidableEq, Repr

inductive Art48WindowBranchStatus where
  | eligibleWithinWindow
  | eligibleTimelyHire
  | exitsToCitNextQuarter
  | exitsUnder30DayWindowQuarterUnsettled
  | exitsToCitSameQuarterArt52s2
  | subsequentLossRequiresArt52s3
deriving DecidableEq, Repr

structure Art48NewEntityStartupFacts where
  isRomanianLegalPerson : Option Bool
  optedInAtRegistration : Option Bool
  excludedSectorArt47s3 : Option Bool
  heldByStateOrUatAtRegistration : Option Bool
  soleMicroDesignatedAtRegistration : Option Bool
  registrationDay : Day
  assessmentDay : Day
  firstQualifyingHireDay : Option Day
  confirmedNoQualifyingHireByAssessment : Option Bool
  hasQualifyingEmployeeAtAssessment : Option Bool
deriving DecidableEq, Repr

structure Art48NewEntityStartupResult where
  status : Art48StartupWindowStatus
  applicableWindowDays : Option Nat
  staffingDeadlineDay : Option Day
  switchesToCit : Option Bool
  citStartYear : Option Nat
  citStartQuarter : Option Nat
  -- Dual readings populated ONLY when `2026-01-26 ≤ registrationDay ≤ 2026-02-24`!
  alt30DayOutcome : Option Art48WindowBranchStatus
  alt30DayDeadlineDay : Option Day
  alt30DayCitStartYear : Option Nat
  alt30DayCitStartQuarter : Option Nat
  alt90DayOutcome : Option Art48WindowBranchStatus
  alt90DayDeadlineDay : Option Day
  alt90DayCitStartYear : Option Nat
  alt90DayCitStartQuarter : Option Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- The last day of the stored wording of `Art. 52(2)` before `OUG 8/2026`: the consolidation of 31 December 2025
    (`fiscal_code_dated_articles.json`, `valid_until_exclusive` "2026-01-01"), where a microenterprise that no longer
    meets `Art. 47(1)(g)` "datorează impozit pe profit începând cu trimestrul în care nu mai este îndeplinită oricare
    dintre aceste condiții". -/
def art52s2StoredWordingLastDay : Day := ymd 2025 12 31

/-- A missed 30-day window of `Art. 48(3)` in its wording before `OUG 8/2026`: the condition fails on the day after the
    deadline, and up to `art52s2StoredWordingLastDay` the stored `Art. 52(2)` charges profit tax from the quarter of
    that day. A later failure has no stored wording, so its quarter stays unsettled. -/
private def missed30DayWindow (dl : Day) :
    Option (Art48WindowBranchStatus × Day × Option Bool × Option Nat × Option Nat) :=
  if dl + 1 ≤ art52s2StoredWordingLastDay then
    let (y, q) := dayQuarter (dl + 1)
    some (.exitsToCitSameQuarterArt52s2, dl, some true, some y, some q)
  else
    some (.exitsUnder30DayWindowQuarterUnsettled, dl, some true, none, none)

/-- Evaluates a single nominal elapsed-calendar-day window (`regDay + w`, without `CPC Art. 181`
    procedural rollover):
    - Only `is90DayOug8Rule = true` attaches `OUG 8/2026 Art. 6 pct. 22`'s following-quarter
      (`Art. 52(3)`) exit anchor; the 30-day rule preserves loss of micro without inventing an exit quarter.
    - Requires explicit `confirmedNoHireOpt = some true` before concluding a missed window;
      never treats missing `firstQualifyingHireDay` as known absence!
    - Checks `empNowOpt` even when `assessDay ≤ dl` so subsequent employee loss inside the initial
      window defers to `Art. 52(3)` instead of falsely certifying no switch! -/
private def evalStartupForWindow (w : Nat) (is90DayOug8Rule : Bool) (regDay assessDay : Day)
    (hireOpt : Option Day) (confirmedNoHireOpt empNowOpt : Option Bool) :
    Option (Art48WindowBranchStatus × Day × Option Bool × Option Nat × Option Nat) :=
  let dl := regDay + (w : Int)
  let (nextY, nextQ) := nextQuarterAfterDay dl
  match hireOpt with
  | some h =>
      if dl < h then
        if is90DayOug8Rule then
          some (.exitsToCitNextQuarter, dl, some true, some nextY, some nextQ)
        else
          missed30DayWindow dl
      else if empNowOpt == some false then
        some (.subsequentLossRequiresArt52s3, dl, none, none, none)
      else if assessDay == h || empNowOpt == some true then
        some (.eligibleTimelyHire, dl, some false, none, none)
      else
        none
  | none =>
      if empNowOpt == some true then
        -- Qualifying employee exists at assessment, but first hire date is missing!
        none
      else if confirmedNoHireOpt == some true then
        if assessDay ≤ dl then
          some (.eligibleWithinWindow, dl, some false, none, none)
        else if is90DayOug8Rule then
          some (.exitsToCitNextQuarter, dl, some true, some nextY, some nextQ)
        else
          missed30DayWindow dl
      else
        none

private def statusOfBranch : Art48WindowBranchStatus → Art48StartupWindowStatus
  | .eligibleWithinWindow => .eligibleMicroWithinWindow
  | .eligibleTimelyHire => .eligibleMicroTimelyHire
  | .exitsToCitNextQuarter => .exitsToCitNextQuarterAfterWindow
  | .exitsUnder30DayWindowQuarterUnsettled => .historicalPreOug8WindowExitRequiresHistoricalLaw
  | .exitsToCitSameQuarterArt52s2 => .exitsToCitSameQuarterArt52s2
  | .subsequentLossRequiresArt52s3 => .subsequentLossRequiresArt52s3Evaluation

/-- `Art. 48(3)`, `OG 16/2022`, and `OUG 8/2026 Art. 6 pct. 18 & 22, Art. 10(1),(3)`:
    - Computes nominal elapsed calendar-day deadlines (`registrationDay + 30` / `+ 90`, documented
      without `CPC Art. 181` free-day or `CPF Art. 75` weekend/holiday rollover).
    - Ties the following-quarter `Art. 52(3)` exit quarter strictly to the post-`2026-02-25` 90-day
      window. A 30-day window missed up to `art52s2StoredWordingLastDay` exits in the quarter the stored
      `Art. 52(2)` names; a later miss and the 30-day transitional alternative never invent an exit quarter.
    - Distinguishes unknown staffing (`.needsEvidence`), confirmed no hire (`confirmedNoQualifyingHireByAssessment`),
      timely hire, and subsequent employee loss even inside the initial window (`.subsequentLossRequiresArt52s3Evaluation`).
    - A registration before `firstCoveredDay` is before coverage. This is tested first. -/
def evalArt48NewEntityStartupWindow (f : Art48NewEntityStartupFacts) : Verdict Art48NewEntityStartupResult :=
  let badHire := match f.firstQualifyingHireDay with
    | some h => !credibleDay48 h || h < f.registrationDay || f.assessmentDay < h
    | none => false
  let contradictoryNoHire : Bool :=
    f.confirmedNoQualifyingHireByAssessment == some true &&
    (f.firstQualifyingHireDay.isSome || f.hasQualifyingEmployeeAtAssessment == some true)
  let startupWindowMissing : List FactKey :=
    if f.firstQualifyingHireDay.isSome then
      [.inputFact "f_has_qualifying_employee_at_assessment" []]
    else if f.hasQualifyingEmployeeAtAssessment == some true then
      [.inputFact "f_first_qualifying_hire_date" []]
    else
      [.inputFact "f_first_qualifying_hire_date" []] ++
      (if f.confirmedNoQualifyingHireByAssessment.isNone then
        [.inputFact "f_confirmed_no_qualifying_hire_by_assessment" []] else [])
  if f.registrationDay < firstCoveredDay then
    .blocked (.beforeCoverage firstCoveredDay)
  else if !credibleDay48 f.registrationDay || !credibleDay48 f.assessmentDay ||
     f.assessmentDay < f.registrationDay || badHire || contradictoryNoHire then
    .value ⟨.invalidDates, none, none, none, none, none, none, none, none, none, none, none, none, none, []⟩
  else if f.isRomanianLegalPerson == some false ||
          f.optedInAtRegistration == some false ||
          f.excludedSectorArt47s3 == some true ||
          f.heldByStateOrUatAtRegistration == some true ||
          f.soleMicroDesignatedAtRegistration == some false then
    .value ⟨.ineligibleAtRegistration, none, none, some true, none, none, none, none, none, none, none, none, none, none, []⟩
  else if f.isRomanianLegalPerson == none ||
          f.optedInAtRegistration == none ||
          f.excludedSectorArt47s3 == none ||
          f.heldByStateOrUatAtRegistration == none ||
          f.soleMicroDesignatedAtRegistration == none then
    let missingGate : List FactKey :=
      (if f.isRomanianLegalPerson.isNone then [.inputFact "f_is_romanian_legal_person" []] else []) ++
      (if f.optedInAtRegistration.isNone then [.inputFact "f_opted_in_at_registration" []] else []) ++
      (if f.excludedSectorArt47s3.isNone then [.inputFact "f_excluded_sector_art47s3" []] else []) ++
      (if f.heldByStateOrUatAtRegistration.isNone then [.inputFact "f_held_by_state_or_uat_at_registration" []] else []) ++
      (if f.soleMicroDesignatedAtRegistration.isNone then [.inputFact "f_sole_micro_designated_at_registration" []] else [])
    .value ⟨.needsEvidence, none, none, none, none, none, none, none, none, none, none, none, none, none, missingGate⟩
  else if ymd 2026 2 25 ≤ f.registrationDay then
    match evalStartupForWindow 90 true f.registrationDay f.assessmentDay
      f.firstQualifyingHireDay f.confirmedNoQualifyingHireByAssessment f.hasQualifyingEmployeeAtAssessment with
    | none =>
        .value ⟨.needsEvidence, some 90, some (f.registrationDay + 90), none, none, none,
          none, none, none, none, none, none, none, none, startupWindowMissing⟩
    | some (out, dl, sw, cy, cq) =>
        .value ⟨statusOfBranch out, some 90, some dl, sw, cy, cq,
          none, none, none, none, none, none, none, none, []⟩
  else if f.registrationDay < ymd 2026 1 26 then
    match evalStartupForWindow 30 false f.registrationDay f.assessmentDay
      f.firstQualifyingHireDay f.confirmedNoQualifyingHireByAssessment f.hasQualifyingEmployeeAtAssessment with
    | none =>
        .value ⟨.needsEvidence, some 30, some (f.registrationDay + 30), none, none, none,
          none, none, none, none, none, none, none, none, startupWindowMissing⟩
    | some (out, dl, sw, cy, cq) =>
        .value ⟨statusOfBranch out, some 30, some dl, sw, cy, cq,
          none, none, none, none, none, none, none, none, []⟩
  else
    -- Pending 30-day window still running on 2026-02-25 (`2026-01-26 .. 2026-02-24`): evaluate BOTH readings!
    let r30 := evalStartupForWindow 30 false f.registrationDay f.assessmentDay
      f.firstQualifyingHireDay f.confirmedNoQualifyingHireByAssessment f.hasQualifyingEmployeeAtAssessment
    let r90 := evalStartupForWindow 90 true f.registrationDay f.assessmentDay
      f.firstQualifyingHireDay f.confirmedNoQualifyingHireByAssessment f.hasQualifyingEmployeeAtAssessment
    match r30, r90 with
    | some (o30, dl30, sw30, y30, q30), some (o90, dl90, sw90, y90, q90) =>
        if o30 == o90 && sw30 == sw90 && y30 == y90 && q30 == q90 then
          -- Both readings agree on eligibility and exit timing (e.g. hired within 30 days or assessed <= day 30)!
          .value ⟨statusOfBranch o30, none, none, sw30, y30, q30,
            some o30, some dl30, y30, q30, some o90, some dl90, y90, q90, []⟩
        else
          .value ⟨.transitionalDispute30vs90DaysOug8, none, none, none, none, none,
            some o30, some dl30, y30, q30, some o90, some dl90, y90, q90, []⟩
    | _, _ =>
        .value ⟨.needsEvidence, none, none, none, none, none,
          none, some (f.registrationDay + 30), none, none,
          none, some (f.registrationDay + 90), none, none, startupWindowMissing⟩

theorem art48_3_post_oug8_always_90_days (f : Art48NewEntityStartupFacts)
    (hReg : credibleDay48 f.registrationDay = true)
    (hAss : credibleDay48 f.assessmentDay = true)
    (hOrder : f.registrationDay ≤ f.assessmentDay)
    (hHire : f.firstQualifyingHireDay = none)
    (hNoHire : f.confirmedNoQualifyingHireByAssessment = some true)
    (hEmp : f.hasQualifyingEmployeeAtAssessment = some false)
    (hRo : f.isRomanianLegalPerson = some true)
    (hOpt : f.optedInAtRegistration = some true)
    (hSec : f.excludedSectorArt47s3 = some false)
    (hCap : f.heldByStateOrUatAtRegistration = some false)
    (hDes : f.soleMicroDesignatedAtRegistration = some true)
    (hOug8 : ymd 2026 2 25 ≤ f.registrationDay) :
    ∃ r, evalArt48NewEntityStartupWindow f = .value r ∧
      r.applicableWindowDays = some 90 ∧ r.staffingDeadlineDay = some (f.registrationDay + 90) := by
  unfold evalArt48NewEntityStartupWindow
  have hNotLt : ¬ f.assessmentDay < f.registrationDay := Int.not_lt.mpr hOrder
  have hCovered : ¬ f.registrationDay < firstCoveredDay :=
    Int.not_lt.mpr (Int.le_trans (by decide : firstCoveredDay ≤ ymd 2026 2 25) hOug8)
  by_cases hIn : f.assessmentDay ≤ f.registrationDay + 90 <;>
    simp [hReg, hAss, hNotLt, hCovered, hHire, hNoHire, hEmp, hRo, hOpt, hSec, hCap, hDes, hOug8,
      evalStartupForWindow, hIn]

/-! ## 7. Employment Suspension (<30d First) & Cumulative Medical Leave (≤30d) with `Art. 52(3)` Exit (`Art. 48(3^1)` & `Art. 48(3^3)`) -/

inductive Art48AbsenceKind where
  | ordinarySuspensionArt48s3s1
  | temporaryIncapacityMedicalLeaveArt48s3s3
deriving DecidableEq, Repr

inductive Art48AbsenceExitStatus where
  | conditionMetOtherActiveEmployee
  | conditionMetByArt48Exception
  | curedByArt52s3ReplacementWithin30Days
  | exitsToCitNextQuarterArt52s3
  | exitsToCitSameQuarterArt52s2
  | ineligibleUnderlyingContractNotQualifying
  | invalidDurationQuarterOrYear
  | needsEvidence
deriving DecidableEq, Repr

/-- `absenceStartDay` is the first day of the absence. It selects the wording of `Art. 48(3^1)` and `(3^3)`,
    and its calendar year is the fiscal year (`Art. 50(1)`). -/
structure Art48AbsenceAndExitFacts where
  absenceStartDay : Day
  hasOtherActiveQualifyingEmployee : Option Bool
  underlyingContractQualifiesArt51s4 : Option Bool
  absenceKind : Art48AbsenceKind
  absenceDurationDays : Nat
  isFirstSuspensionInFiscalYear : Option Bool
  hiredQualifyingReplacementWithin30Days : Option Bool
  triggerEventYear : Option Nat
  triggerEventQuarter : Option Nat
deriving DecidableEq, Repr

structure Art48AbsenceAndExitResult where
  status : Art48AbsenceExitStatus
  exceptionSatisfied : Option Bool
  switchesToCit : Option Bool
  citStartYear : Option Nat
  citStartQuarter : Option Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- The first day the stored `Art. 48(3^1)` covers: the consolidation of the Fiscal Code of 1 January 2025
    (`fiscal_code_dated_articles.json`, art. 48 alin. (3^1)). No earlier text is stored. -/
def absenceFirstCoveredDay : Day := ymd 2025 1 1

/-- The day `OUG 8/2026 Art. 6 pct. 18-19` take effect: "la data publicării", 25 February 2026 (`Art. 10
    alin. (1)`). `Art. 10 alin. (3)` brings forward to the whole of fiscal year 2026 only pct. 15 to 17 and 24.
    Before this day the wording of the 2025 consolidations decides (`fiscal_code_dated_articles.json`, art. 48
    alin. (3^1)): the suspension test alone, "mai mică de 30 de zile și situația este înregistrată pentru prima
    dată în anul fiscal respectiv", and on failure "dispozițiile art. 52 alin. (2)", which charges profit tax
    "începând cu trimestrul în care nu mai este îndeplinită oricare dintre aceste condiții" (art. 52 alin. (2)
    of the same consolidations). The medical-leave exception of `(3^3)` does not exist yet, and a medical leave
    is a suspension like any other: the contract "se suspendă de drept" during "concediu pentru incapacitate
    temporară de muncă" (`Codul muncii Art. 50 lit. b)`). -/
def oug8AbsenceWordingFirstDay : Day := ymd 2026 2 25

/-- `Art. 48(3^1)`, `Art. 48(3^3)` (`OUG 8/2026`), and `Art. 52(2)` or `(3)`:
    - An absence that starts before `absenceFirstCoveredDay` is before coverage. This is tested first.
    - Validates the start day and `1 ≤ absenceDurationDays ≤` the days of its fiscal year.
    - An absence that starts before `oug8AbsenceWordingFirstDay` follows the earlier wording: every absence is a
      suspension, and a failed test exits in the quarter of the trigger event (`Art. 52(2)`).
    - When `hasOtherActiveQualifyingEmployee = some true`, returns `.conditionMetOtherActiveEmployee` with
      `exceptionSatisfied = none` (staffing met independently; does NOT falsely affirm the suspension exception!).
    - When `underlyingContractQualifiesArt51s4 = some false`, defers exit (`switchesToCit = none`) because no
      loss of a prior qualifying contract is established.
    - From `oug8AbsenceWordingFirstDay`, treats `hiredQualifyingReplacementWithin30Days` as a supplied confirmation
      of timely `Art. 52(3)` replacement (indefinite or ≥12-month CIM for a sole-employee loss). -/
def evalArt48EmploymentSuspensionAndMedicalLeave (f : Art48AbsenceAndExitFacts) :
    Verdict Art48AbsenceAndExitResult :=
  let fiscalYear : Nat := (Core.dayToYmd f.absenceStartDay).1.toNat
  let earlierWording : Bool := decide (f.absenceStartDay < oug8AbsenceWordingFirstDay)
  let validTrigger (y q : Nat) : Bool := credibleYear48 y && y == fiscalYear && 1 ≤ q && q ≤ 4
  if f.absenceStartDay < absenceFirstCoveredDay then
    .blocked (.beforeCoverage absenceFirstCoveredDay)
  else if !credibleDay48 f.absenceStartDay || f.absenceDurationDays == 0 ||
     daysInFiscalYear48 fiscalYear < f.absenceDurationDays then
    .value ⟨.invalidDurationQuarterOrYear, none, none, none, none, []⟩
  else match f.hasOtherActiveQualifyingEmployee with
  | some true =>
      -- Staffing independently satisfied by another active employee; exception itself is not affirmed!
      .value ⟨.conditionMetOtherActiveEmployee, none, some false, none, none, []⟩
  | none =>
      .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_has_other_active_qualifying_employee" []]⟩
  | some false =>
      match f.underlyingContractQualifiesArt51s4 with
      | none => .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_underlying_contract_qualifies_art51s4" []]⟩
      | some false =>
          -- Non-qualifying underlying contract cannot invoke (3^1)/(3^3), but does not alone establish a CIT switch!
          .value ⟨.ineligibleUnderlyingContractNotQualifying, some false, none, none, none, []⟩
      | some true =>
          let suspensionTest : Option Bool :=
            if 30 ≤ f.absenceDurationDays then some false else f.isFirstSuspensionInFiscalYear
          let excOpt : Option Bool :=
            match earlierWording, f.absenceKind with
            | true, _ | false, .ordinarySuspensionArt48s3s1 => suspensionTest
            | false, .temporaryIncapacityMedicalLeaveArt48s3s3 => some (decide (f.absenceDurationDays ≤ 30))
          match excOpt with
          | none => .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_is_first_suspension_in_fiscal_year" []]⟩
          | some true =>
              .value ⟨.conditionMetByArt48Exception, some true, some false, none, none, []⟩
          | some false =>
              let missingTrigger : List FactKey :=
                (if f.triggerEventYear.isNone then [.inputFact "f_trigger_event_year" []] else []) ++
                (if f.triggerEventQuarter.isNone then [.inputFact "f_trigger_event_quarter" []] else [])
              if earlierWording then
                match f.triggerEventYear, f.triggerEventQuarter with
                | some y, some q =>
                    if validTrigger y q then
                      .value ⟨.exitsToCitSameQuarterArt52s2, some false, some true, some y, some q, []⟩
                    else
                      .value ⟨.invalidDurationQuarterOrYear, some false, none, none, none, []⟩
                | _, _ =>
                    .value ⟨.needsEvidence, some false, none, none, none, missingTrigger⟩
              else
                match f.hiredQualifyingReplacementWithin30Days with
                | none => .value ⟨.needsEvidence, some false, none, none, none, [.inputFact "f_hired_qualifying_replacement_within30_days" []]⟩
                | some true =>
                    .value ⟨.curedByArt52s3ReplacementWithin30Days, some false, some false, none, none, []⟩
                | some false =>
                    match f.triggerEventYear, f.triggerEventQuarter with
                    | some y, some q =>
                        if !validTrigger y q then
                          .value ⟨.invalidDurationQuarterOrYear, some false, none, none, none, []⟩
                        else
                          let (ny, nq) := nextQuarterOf y q
                          .value ⟨.exitsToCitNextQuarterArt52s3, some false, some true, some ny, some nq, []⟩
                    | _, _ =>
                        .value ⟨.needsEvidence, some false, none, none, none, missingTrigger⟩

theorem art48_3s1_day30_suspension_fails_while_art48_3s3_day30_medical_passes :
    (evalArt48EmploymentSuspensionAndMedicalLeave {
      absenceStartDay := ymd 2026 10 5
      hasOtherActiveQualifyingEmployee := some false
      underlyingContractQualifiesArt51s4 := some true
      absenceKind := .ordinarySuspensionArt48s3s1
      absenceDurationDays := 30
      isFirstSuspensionInFiscalYear := some true
      hiredQualifyingReplacementWithin30Days := some false
      triggerEventYear := some 2026
      triggerEventQuarter := some 4
    }) = .value ⟨.exitsToCitNextQuarterArt52s3, some false, some true, some 2027, some 1, []⟩ ∧
    (evalArt48EmploymentSuspensionAndMedicalLeave {
      absenceStartDay := ymd 2026 10 5
      hasOtherActiveQualifyingEmployee := some false
      underlyingContractQualifiesArt51s4 := some true
      absenceKind := .temporaryIncapacityMedicalLeaveArt48s3s3
      absenceDurationDays := 30
      isFirstSuspensionInFiscalYear := none
      hiredQualifyingReplacementWithin30Days := none
      triggerEventYear := none
      triggerEventQuarter := none
    }) = .value ⟨.conditionMetByArt48Exception, some true, some false, none, none, []⟩ := by
  decide +kernel

/-- A resumption and an absence of 2024 are before coverage, whatever else the facts say. From 2025 both are
    decided: a first 10-day suspension in 2025 keeps the condition, and a failed one in 2025 leaves the regime in
    the quarter of the event (`Art. 52(2)` in the wording of the 2025 consolidations). -/
theorem resumption_and_absence_follow_the_stored_paragraphs :
    let resumption (day : Day) : Art48InactivityAndResumptionFacts :=
      { phase := .resumingActivityArt48s3s2, wasExistingMicroBeforeInactivity := some true
        inactivityRegisteredInTradeRegister := some true, isRomanianLegalPerson := some true
        heldByStateOrUat := some true, startedExcludedActivityArt47s3FI := some false
        resumptionMentionDay := some day, assessmentDay := none, soleMicroDesignatedAtResumption := none
        hasAnnualFsFilingObligation := none, annualFsFiledOnTime := none, annualFsFiledDay := none
        hadExistingQualifyingEmployeeAtResumption := none, firstQualifyingHireDay := none
        confirmedNoQualifyingHireByAssessment := none, hasQualifyingEmployeeAtAssessment := none }
    evalArt48TemporaryInactivityAndResumption (resumption (ymd 2024 12 31)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt48TemporaryInactivityAndResumption { resumption (ymd 2023 6 1) with wasExistingMicroBeforeInactivity := none } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt48TemporaryInactivityAndResumption (resumption (ymd 2025 1 1)) =
      .value ⟨.ineligibleStateOrUatCapital, none, some true, none, none, []⟩ ∧
    evalArt48EmploymentSuspensionAndMedicalLeave
      ⟨ymd 2024 12 31, some false, some true, .ordinarySuspensionArt48s3s1, 10, some true, none, none, none⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt48EmploymentSuspensionAndMedicalLeave
      ⟨ymd 2025 3 3, some false, some true, .ordinarySuspensionArt48s3s1, 10, some true, none, none, none⟩ =
      .value ⟨.conditionMetByArt48Exception, some true, some false, none, none, []⟩ ∧
    evalArt48EmploymentSuspensionAndMedicalLeave
      ⟨ymd 2025 3 3, some true, none, .ordinarySuspensionArt48s3s1, 45, none, none, none, none⟩ =
      .value ⟨.conditionMetOtherActiveEmployee, none, some false, none, none, []⟩ ∧
    evalArt48EmploymentSuspensionAndMedicalLeave
      ⟨ymd 2025 3 3, some false, some true, .ordinarySuspensionArt48s3s1, 10, some false, some true, some 2025, some 1⟩ =
      .value ⟨.exitsToCitSameQuarterArt52s2, some false, some true, some 2025, some 1, []⟩ ∧
    evalArt48EmploymentSuspensionAndMedicalLeave
      ⟨ymd 2026 3 2, some false, some true, .ordinarySuspensionArt48s3s1, 10, some true, none, none, none⟩ =
      .value ⟨.conditionMetByArt48Exception, some true, some false, none, none, []⟩ := by
  decide +kernel

/-- The medical-leave exception of `Art. 48(3^3)` starts on 25 February 2026 (`OUG 8/2026 Art. 10 alin. (1)`),
    not with fiscal year 2026. A 30-day medical leave of the only employee that starts on 15 January 2026 is a
    suspension of 30 days under the earlier `(3^1)`, so the company leaves the regime in that quarter. The same
    leave starting on 25 February 2026 keeps the condition. A 10-day leave that is the first suspension of the
    year keeps it under either wording, and the earlier wording asks whether it is the first. -/
theorem medical_leave_exception_starts_on_the_day_of_oug8 :
    evalArt48EmploymentSuspensionAndMedicalLeave
      ⟨ymd 2026 1 15, some false, some true, .temporaryIncapacityMedicalLeaveArt48s3s3, 30, some true, none, some 2026, some 1⟩ =
      .value ⟨.exitsToCitSameQuarterArt52s2, some false, some true, some 2026, some 1, []⟩ ∧
    evalArt48EmploymentSuspensionAndMedicalLeave
      ⟨ymd 2026 2 24, some false, some true, .temporaryIncapacityMedicalLeaveArt48s3s3, 10, none, none, none, none⟩ =
      .value ⟨.needsEvidence, none, none, none, none, [.inputFact "f_is_first_suspension_in_fiscal_year" []]⟩ ∧
    evalArt48EmploymentSuspensionAndMedicalLeave
      ⟨ymd 2026 2 24, some false, some true, .temporaryIncapacityMedicalLeaveArt48s3s3, 10, some true, none, none, none⟩ =
      .value ⟨.conditionMetByArt48Exception, some true, some false, none, none, []⟩ ∧
    evalArt48EmploymentSuspensionAndMedicalLeave
      ⟨ymd 2026 2 25, some false, some true, .temporaryIncapacityMedicalLeaveArt48s3s3, 30, none, none, none, none⟩ =
      .value ⟨.conditionMetByArt48Exception, some true, some false, none, none, []⟩ := by
  decide +kernel

/-! ## 8. Kernel-Verified Boundary & Worked-Example Suite -/

theorem art48_worked_examples :
    -- Finding 6: ConfFS (onTimeByDec31=true + filed 2026-04-01) rejected; PBank rejected; valid 2026-03-31 cure passes!
    (evalArt48AnnualEntryOption {
      isRomanianLegalPerson := some true
      optedInForMicro := some true
      excludedSectorArt47s3 := some false
      conditionsMetYear := 2025
      requestedApplicationYear := 2026
      meetsOtherArt47s1ConditionsAtPrevDec31 := some true
      hasAnnualFsFilingObligation := some true
      annualFsFiledOnTimeByDec31 := some true
      annualFsFiledDay := some (ymd 2026 4 1)
      paidMicroTaxSinceOg16_2022 := none
    }) = .value ⟨.invalidApplicationYearOrDate, none, none, none, none, []⟩ ∧
    (evalArt48AnnualEntryOption {
      isRomanianLegalPerson := some true
      optedInForMicro := some true
      excludedSectorArt47s3 := some true
      conditionsMetYear := 2025
      requestedApplicationYear := 2026
      meetsOtherArt47s1ConditionsAtPrevDec31 := some true
      hasAnnualFsFilingObligation := some false
      annualFsFiledOnTimeByDec31 := none
      annualFsFiledDay := none
      paidMicroTaxSinceOg16_2022 := none
    }) = .value ⟨.ineligibleExcludedSectorArt47s3, none, none, none, none, []⟩ ∧
    (evalArt48AnnualEntryOption {
      isRomanianLegalPerson := some true
      optedInForMicro := some true
      excludedSectorArt47s3 := some false
      conditionsMetYear := 2025
      requestedApplicationYear := 2026
      meetsOtherArt47s1ConditionsAtPrevDec31 := some true
      hasAnnualFsFilingObligation := some true
      annualFsFiledOnTimeByDec31 := some false
      annualFsFiledDay := some (ymd 2026 3 31)
      paidMicroTaxSinceOg16_2022 := none
    }) = .value ⟨.eligibleNextFiscalYear, some 2026, some (ymd 2026 1 1), some (ymd 2026 3 31), some (ymd 2026 3 31), []⟩ ∧
    -- Finding 2: 2029-03-31 (Sat) rolls to 2029-04-02!
    (evalArt48VoluntaryOptOut ⟨some true, some false, 2028, 2029, false⟩) =
      .value ⟨.permittedNextYearOptOut, some false, some (ymd 2029 1 1), some (ymd 2029 3 31), some (ymd 2029 4 2), []⟩ ∧
    -- Finding 5: Art. 54(4) CAEN Rev. 3 (5611, 5612, 5622) accepted from 2025; 2025 continuation != re-entry!
    (evalArt48HorecaPriorMicroRule ⟨.caen5611_restaurantsRev3, some true, 2025, some true, some false⟩) =
      .value ⟨.eligibleFor2025ContinuingMicroFrom2024, some true, []⟩ ∧
    (evalArt48HorecaPriorMicroRule ⟨.caen5612_mobileFoodServicesRev3, some true, 2025, some true, some true⟩) =
      .value ⟨.barredFor2025ReentryAlreadyMicroFrom2024, some false, []⟩ ∧
    (evalArt48HorecaPriorMicroRule ⟨.caen5622_otherFoodServiceRev3, some true, 2026, some true, some true⟩) =
      .value ⟨.priorMicroRestrictionRepealedFrom2026ByOug8, some true, []⟩ ∧
    -- Finding 1: IdleCap (state/UAT capital acquired during ONRC inactivity) stays preserved under Art. 48(2^3)!
    (evalArt48TemporaryInactivityAndResumption {
      phase := .inTemporaryInactivityArt48s2s3
      wasExistingMicroBeforeInactivity := some true
      inactivityRegisteredInTradeRegister := some true
      isRomanianLegalPerson := some true
      heldByStateOrUat := some true
      startedExcludedActivityArt47s3FI := some false
      resumptionMentionDay := none
      assessmentDay := none
      soleMicroDesignatedAtResumption := none
      hasAnnualFsFilingObligation := none
      annualFsFiledOnTime := none
      annualFsFiledDay := none
      hadExistingQualifyingEmployeeAtResumption := none
      firstQualifyingHireDay := none
      confirmedNoQualifyingHireByAssessment := none
      hasQualifyingEmployeeAtAssessment := none
    }) = .value ⟨.preservedMicroDuringInactivity, none, some false, none, none, []⟩ ∧
    -- Finding 2 & 4: MissByEvidence loses micro without inventing Q3; ResumeStaff (hire missing) asks evidence!
    (evalArt48TemporaryInactivityAndResumption {
      phase := .resumingActivityArt48s3s2
      wasExistingMicroBeforeInactivity := some true
      inactivityRegisteredInTradeRegister := some true
      isRomanianLegalPerson := some true
      heldByStateOrUat := some false
      startedExcludedActivityArt47s3FI := some false
      resumptionMentionDay := some (ymd 2026 3 15)
      assessmentDay := some (ymd 2026 4 20)
      soleMicroDesignatedAtResumption := some true
      hasAnnualFsFilingObligation := some false
      annualFsFiledOnTime := none
      annualFsFiledDay := none
      hadExistingQualifyingEmployeeAtResumption := some false
      firstQualifyingHireDay := some (ymd 2026 4 20)
      confirmedNoQualifyingHireByAssessment := some false
      hasQualifyingEmployeeAtAssessment := some true
    }) = .value ⟨.losesMicroMissed30DayResumptionWindow, some (ymd 2026 4 14), some true, none, none, []⟩ ∧
    -- Finding 2, 3 & 4: OldJan does not invent Q2; Lost inside initial window defers to Art. 52(3); Employed asks hire date!
    (evalArt48NewEntityStartupWindow {
      isRomanianLegalPerson := some true
      optedInAtRegistration := some true
      excludedSectorArt47s3 := some false
      heldByStateOrUatAtRegistration := some false
      soleMicroDesignatedAtRegistration := some true
      registrationDay := ymd 2026 1 5
      assessmentDay := ymd 2026 2 19
      firstQualifyingHireDay := some (ymd 2026 2 17)
      confirmedNoQualifyingHireByAssessment := some false
      hasQualifyingEmployeeAtAssessment := some true
    }) = .value ⟨.historicalPreOug8WindowExitRequiresHistoricalLaw, some 30, some (ymd 2026 2 4), some true, none, none,
      none, none, none, none, none, none, none, none, []⟩ ∧
    (evalArt48NewEntityStartupWindow {
      isRomanianLegalPerson := some true
      optedInAtRegistration := some true
      excludedSectorArt47s3 := some false
      heldByStateOrUatAtRegistration := some false
      soleMicroDesignatedAtRegistration := some true
      registrationDay := ymd 2026 2 25
      assessmentDay := ymd 2026 5 1
      firstQualifyingHireDay := some (ymd 2026 2 26)
      confirmedNoQualifyingHireByAssessment := some false
      hasQualifyingEmployeeAtAssessment := some false
    }).map (·.status) = .value .subsequentLossRequiresArt52s3Evaluation ∧
    (evalArt48NewEntityStartupWindow {
      isRomanianLegalPerson := some true
      optedInAtRegistration := some true
      excludedSectorArt47s3 := some false
      heldByStateOrUatAtRegistration := some false
      soleMicroDesignatedAtRegistration := some true
      registrationDay := ymd 2026 2 25
      assessmentDay := ymd 2026 5 27
      firstQualifyingHireDay := none
      confirmedNoQualifyingHireByAssessment := none
      hasQualifyingEmployeeAtAssessment := some true
    }).map (·.status) = .value .needsEvidence ∧
    -- Finding 7: Other returns exceptionSatisfied=none; Zero/Med367 invalid; Unqualified defers switch!
    (evalArt48EmploymentSuspensionAndMedicalLeave ⟨ymd 2026 3 2, some true, some true, .ordinarySuspensionArt48s3s1, 45, some true, none, none, none⟩) =
      .value ⟨.conditionMetOtherActiveEmployee, none, some false, none, none, []⟩ ∧
    (evalArt48EmploymentSuspensionAndMedicalLeave ⟨ymd 2026 3 2, some false, some true, .ordinarySuspensionArt48s3s1, 0, some true, none, none, none⟩) =
      .value ⟨.invalidDurationQuarterOrYear, none, none, none, none, []⟩ ∧
    (evalArt48EmploymentSuspensionAndMedicalLeave ⟨ymd 2026 3 2, some false, some true, .temporaryIncapacityMedicalLeaveArt48s3s3, 367, none, none, none, none⟩) =
      .value ⟨.invalidDurationQuarterOrYear, none, none, none, none, []⟩ ∧
    (evalArt48EmploymentSuspensionAndMedicalLeave ⟨ymd 2026 3 2, some false, some false, .ordinarySuspensionArt48s3s1, 10, some true, none, none, none⟩) =
      .value ⟨.ineligibleUnderlyingContractNotQualifying, some false, none, none, none, []⟩ := by
  decide +kernel


/-- The opt-out, HoReCa and startup rules test their year or day against `firstCoveredDay` before any other
    test: a micro tax year of 2024, a HoReCa target year of 2024 for a Rev. 3 code and a registration on
    31 December 2024 with an assessment before it are before coverage, and 1 January 2025 is answered. -/
theorem opt_out_horeca_and_startup_test_coverage_first :
    evalArt48VoluntaryOptOut ⟨some true, some false, 2024, 2025, false⟩ = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt48VoluntaryOptOut ⟨none, none, 2019, 2019, true⟩ = .blocked (.beforeCoverage firstCoveredDay) ∧
    (evalArt48VoluntaryOptOut ⟨some true, some false, 2025, 2026, false⟩).map (·.status) =
      .value .permittedNextYearOptOut ∧
    evalArt48HorecaPriorMicroRule ⟨.caen5611_restaurantsRev3, some true, 2024, none, none⟩ =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt48HorecaPriorMicroRule ⟨.unknown, none, 2024, none, none⟩ = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt48HorecaPriorMicroRule ⟨.caen5510_hotels, some true, 2025, some false, none⟩ =
      .value ⟨.eligibleFor2025NotMicroSince2024, some true, []⟩ ∧
    evalArt48NewEntityStartupWindow {
      isRomanianLegalPerson := none, optedInAtRegistration := none, excludedSectorArt47s3 := none
      heldByStateOrUatAtRegistration := none, soleMicroDesignatedAtRegistration := none
      registrationDay := ymd 2024 12 31, assessmentDay := ymd 2024 12 1
      firstQualifyingHireDay := none, confirmedNoQualifyingHireByAssessment := none
      hasQualifyingEmployeeAtAssessment := none } = .blocked (.beforeCoverage firstCoveredDay) ∧
    (evalArt48NewEntityStartupWindow {
      isRomanianLegalPerson := none, optedInAtRegistration := none, excludedSectorArt47s3 := none
      heldByStateOrUatAtRegistration := none, soleMicroDesignatedAtRegistration := none
      registrationDay := ymd 2025 1 1, assessmentDay := ymd 2025 1 15
      firstQualifyingHireDay := none, confirmedNoQualifyingHireByAssessment := none
      hasQualifyingEmployeeAtAssessment := none }).map (·.status) = .value .needsEvidence := by
  decide +kernel

/-- `Art. 48(3)` and `Art. 52(2)` in the stored 2025 wording: a company registered on 5 January 2025 that confirms no
    hire within 30 days fails the employee condition on 5 February 2025 and owes profit tax from the first quarter of
    2025. Registered on 15 December 2025 its window ends on 14 January 2026, which no stored wording governs, so the
    quarter stays unsettled. -/
theorem missed_startup_window_of_2025_exits_in_the_same_quarter :
    (evalArt48NewEntityStartupWindow {
      isRomanianLegalPerson := some true, optedInAtRegistration := some true, excludedSectorArt47s3 := some false
      heldByStateOrUatAtRegistration := some false, soleMicroDesignatedAtRegistration := some true
      registrationDay := ymd 2025 1 5, assessmentDay := ymd 2025 2 10
      firstQualifyingHireDay := none, confirmedNoQualifyingHireByAssessment := some true
      hasQualifyingEmployeeAtAssessment := some false }) =
      .value ⟨.exitsToCitSameQuarterArt52s2, some 30, some (ymd 2025 2 4), some true, some 2025, some 1,
        none, none, none, none, none, none, none, none, []⟩ ∧
    (evalArt48NewEntityStartupWindow {
      isRomanianLegalPerson := some true, optedInAtRegistration := some true, excludedSectorArt47s3 := some false
      heldByStateOrUatAtRegistration := some false, soleMicroDesignatedAtRegistration := some true
      registrationDay := ymd 2025 12 15, assessmentDay := ymd 2026 1 20
      firstQualifyingHireDay := none, confirmedNoQualifyingHireByAssessment := some true
      hasQualifyingEmployeeAtAssessment := some false }).map (·.status) =
      .value .historicalPreOug8WindowExitRequiresHistoricalLaw := by
  decide +kernel

theorem art48_missing_facts_examples :
    (evalArt48VoluntaryOptOut ⟨none, none, 2026, 2027, false⟩).map (·.missingFacts) =
      .value [.inputFact "f_is_current_micro_enterprise" []] ∧
    (evalArt48HorecaPriorMicroRule ⟨.unknown, none, 2025, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_caen_code" []] ∧
    (evalArt48TemporaryInactivityAndResumption {
      phase := .resumingActivityArt48s3s2, wasExistingMicroBeforeInactivity := some true
      inactivityRegisteredInTradeRegister := some true, isRomanianLegalPerson := some true
      heldByStateOrUat := some false, startedExcludedActivityArt47s3FI := some false
      resumptionMentionDay := some (ymd 2026 3 15), assessmentDay := some (ymd 2026 4 20)
      soleMicroDesignatedAtResumption := some true, hasAnnualFsFilingObligation := some false
      annualFsFiledOnTime := none, annualFsFiledDay := none
      hadExistingQualifyingEmployeeAtResumption := none, firstQualifyingHireDay := none
      confirmedNoQualifyingHireByAssessment := some true, hasQualifyingEmployeeAtAssessment := none
    }).map (·.missingFacts) = .value [.inputFact "f_had_existing_qualifying_employee_at_resumption" []] ∧
    (evalArt48NewEntityStartupWindow {
      isRomanianLegalPerson := some true, optedInAtRegistration := some true, excludedSectorArt47s3 := some false
      heldByStateOrUatAtRegistration := some false, soleMicroDesignatedAtRegistration := some true
      registrationDay := ymd 2026 2 25, assessmentDay := ymd 2026 5 27
      firstQualifyingHireDay := none, confirmedNoQualifyingHireByAssessment := none
      hasQualifyingEmployeeAtAssessment := some true
    }).map (·.missingFacts) = .value [.inputFact "f_first_qualifying_hire_date" []] := by
  decide +kernel
end RoFiscal.Articles.Art48
