-- ABOUTME: Kernel-verified Gold evaluators for Legea 227/2015 Article 16 (Titlul II - Anul fiscal) covering paragraphs (1) through (6).
-- ABOUTME: Resolves the Art. 16(5) 15-day option counting question via CPF Art. 75, CPC Art. 181(1)(2) & (2), and Labor Code Art. 139(1).

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art16

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-! ## 1. Provenance Pinning for All 9 Active Paragraphs of Article 16 -/

private def art16_cites : List Cite := [
  { art := 1600, para := 100, textSha := 0xc935edb40d003e920a36eb45d5116ce5b698ad2347adb1624c528daec2157bed }, -- Art. 16(1)
  { art := 1600, para := 200, textSha := 0x3feb9b0db86b11fc8ebc5ff92c283e546c0f769ca0d7fb3797237282a530b241 }, -- Art. 16(2)
  { art := 1600, para := 300, textSha := 0x324cc2432de62add43d2fe1cfbbfe1051b332bbbef787d02e4f5c0f76ede6f91 }, -- Art. 16(3)
  { art := 1600, para := 400, textSha := 0x96af8a3d91e88677c6285430dbd6787fb97a46ac0aa7342eca5b9a82acf58e30 }, -- Art. 16(4)
  { art := 1600, para := 500, textSha := 0xde0a9b0f2677036cc4b20e7f5590dfd82a7afa90f468d63dca2566e120ddb6e2 }, -- Art. 16(5)
  { art := 1600, para := 501, textSha := 0x0951951374b90d4da1bdcc1e8ab7a4c2cddc06e0f7650aeb16e8433419df8885 }, -- Art. 16(5^1)
  { art := 1600, para := 502, textSha := 0x929908b3000005ea9792b3bf4699e89d683f2d6458f61b887f89104fa5a900ea }, -- Art. 16(5^2)
  { art := 1600, para := 600, textSha := 0x2e8f0caf3886f80fe0d122c339f94300c4eb5708e9f7c4e2f622353593a5e121 }, -- Art. 16(6)
  { art := 1600, para := 700, textSha := 0x2f1bf1999aa0ee38bccc351db198f718235f553a071e89a27ea716c4f6eb7600 }  -- Art. 16(7)
]

private def citeMatchesT02 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T02.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem art16_cites_fresh :
    art16_cites.all citeMatchesT02 = true := by
  decide +kernel

/-! ## 2. Calendar Fiscal Year & Partial-Year Existence (`Art. 16(1)` & `Art. 16(2)`) -/

inductive CalendarPeriodStatus where
  | fullCalendarYear
  | partialCalendarYear
  | invalidPeriodDates
deriving DecidableEq, Repr

structure CalendarPeriodFacts where
  calendarYear : Nat
  incorporationDay : Option Day
  cessationDay : Option Day
deriving DecidableEq, Repr

structure CalendarPeriodResult where
  status : CalendarPeriodStatus
  periodStartDay : Option Day
  periodEndDay : Option Day
  inclusiveDaysCount : Option Nat
deriving DecidableEq, Repr

/-- `Art. 16(1)` & `Art. 16(2)`: establishes the calendar year (`Jan 1`–`Dec 31`) as the default
    corporate fiscal year and determines the exact partial taxable period when a taxpayer is
    incorporated or ceases to exist during that calendar year. -/
def evalArt16CalendarAndPartialPeriod (f : CalendarPeriodFacts) : CalendarPeriodResult :=
  if f.calendarYear < 1900 then
    ⟨.invalidPeriodDates, none, none, none⟩
  else
    let jan1 : Day := ymd (f.calendarYear : Int) 1 1
    let dec31 : Day := ymd (f.calendarYear : Int) 12 31
    let startDay : Day :=
      match f.incorporationDay with
      | none => jan1
      | some d => if jan1 ≤ d then d else jan1
    let endDay : Day :=
      match f.cessationDay with
      | none => dec31
      | some d => if d ≤ dec31 then d else dec31
    let incOutOfRange := match f.incorporationDay with
      | some d => decide (dec31 < d)
      | none => false
    let cessOutOfRange := match f.cessationDay with
      | some d => decide (d < jan1)
      | none => false
    if incOutOfRange || cessOutOfRange || endDay < startDay then
      ⟨.invalidPeriodDates, none, none, none⟩
    else
      let days := (endDay - startDay + 1).toNat
      let st := if startDay == jan1 && endDay == dec31 then .fullCalendarYear else .partialCalendarYear
      ⟨st, some startDay, some endDay, some days⟩

theorem art16_1_default_calendar_year_2026 :
    evalArt16CalendarAndPartialPeriod ⟨2026, none, none⟩ =
      ⟨.fullCalendarYear, some (ymd 2026 1 1), some (ymd 2026 12 31), some 365⟩ := by
  decide +kernel

/-! ## 3. Commencement of Taxable Period (`Art. 16(3) lit. a)–d)`) -/

inductive PeriodStartCase where
  | litA_tradeRegisterObligation (tradeRegisterDay : Option Day)
  | litB_courtOrAuthorityRegisterObligation (authorityRegisterDay : Option Day)
  | litC_permanentEstablishment
      (requiredInTradeRegister : Option Bool)
      (activityStartDayInRomania : Option Day)
      (tradeRegisterDay : Option Day)
  | litD_foreignEntityPoemInRomania (centralTaxAuthorityRegDay : Option Day)
deriving DecidableEq, Repr

inductive PeriodStartStatus where
  | determined
  | needsEvidence
deriving DecidableEq, Repr

structure PeriodStartResult where
  decision : PeriodStartStatus
  taxablePeriodStartDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 16(3) lit. a)–d)`: selects the exact start date of the taxable period from Trade Register
    registration (`lit. a)`), court/authority register registration (`lit. b)`), permanent
    establishment activity start in Romania or Trade Register registration if legally required
    (`lit. c)`), or central tax authority registration for foreign POEM entities (`lit. d)`). -/
def evalArt16PeriodStart (c : PeriodStartCase) : PeriodStartResult :=
  match c with
  | .litA_tradeRegisterObligation dayOpt =>
      match dayOpt with
      | none => ⟨.needsEvidence, none, [.inputFact "c_lit_a_trade_register_obligation_trade_register_date" []]⟩
      | some d => ⟨.determined, some d, []⟩
  | .litB_courtOrAuthorityRegisterObligation dayOpt =>
      match dayOpt with
      | none => ⟨.needsEvidence, none, [.inputFact "c_lit_b_court_or_authority_register_obligation_authority_register_date" []]⟩
      | some d => ⟨.determined, some d, []⟩
  | .litD_foreignEntityPoemInRomania dayOpt =>
      match dayOpt with
      | none => ⟨.needsEvidence, none, [.inputFact "c_lit_d_foreign_entity_poem_in_romania_central_tax_authority_reg_date" []]⟩
      | some d => ⟨.determined, some d, []⟩
  | .litC_permanentEstablishment reqRegOpt actDayOpt trDayOpt =>
      match reqRegOpt with
      | none => ⟨.needsEvidence, none, [.inputFact "c_lit_c_permanent_establishment_required_in_trade_register" []]⟩
      | some true =>
          match trDayOpt with
          | none => ⟨.needsEvidence, none, [.inputFact "c_lit_c_permanent_establishment_trade_register_date" []]⟩
          | some d => ⟨.determined, some d, []⟩
      | some false =>
          match actDayOpt with
          | none => ⟨.needsEvidence, none, [.inputFact "c_lit_c_permanent_establishment_activity_start_day_in_romania_date" []]⟩
          | some d => ⟨.determined, some d, []⟩

/-! ## 4. End of Taxable Period on Cessation (`Art. 16(4) lit. a) pct. 1–3, b), c)`) -/

private def latestDayOpt : List Day → Option Day
  | [] => none
  | [d] => some d
  | d :: rest =>
      match latestDayOpt rest with
      | none => some d
      | some m => some (if m ≤ d then d else m)

inductive PeriodEndCase where
  | litA1_mergerOrDivisionNewEntities
      (dissolvesWithoutLiquidation : Option Bool)
      (newEntityRegistrationDays : List Day)
  | litA2_mergerOrDivisionResolutionOrAgreedDate
      (dissolvesWithoutLiquidation : Option Bool)
      (lastGeneralMeetingResolutionRegDay : Option Day)
      (partyAgreedEffectiveDay : Option Day)
      (lastClosedFsDay : Option Day)
      (acquirerNextFsCloseDay : Option Day)
  | litA3_mergerFormingEuropeanEntity (euEntityIncorporationDay : Option Day)
  | litB_dissolutionWithLiquidation
      (liquidationCloseDay : Option Day)
      (financialStatementsFilingDay : Option Day)
  | litC_permanentEstablishmentCessation (taxDeregistrationDay : Option Day)
deriving DecidableEq, Repr

inductive PeriodEndStatus where
  | determined
  | outsideArt16Para4SurvivingEntity
  | invalidMergerEffectiveDateOutsideLaw31Bounds
  | needsEvidence
deriving DecidableEq, Repr

structure PeriodEndResult where
  decision : PeriodEndStatus
  taxablePeriodEndDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- `Art. 16(4) lit. a) pct. 1–3, b), c)` and `Law 31/1990 Art. 249(b)`:
    - Requires confirmation of terminating dissolution without liquidation for `lit. a) pct. 1–2`
      (distinguishing a surviving transferor in a partial division).
    - Enforces `Law 31/1990 Art. 249(b)` inclusive statutory bounds on any party-agreed effective date:
      no earlier than `lastClosedFsDay` (transferor's last closed financial statements date) and no
      later than `acquirerNextFsCloseDay` (acquirer's current financial year closing date).
    - For `lit. b)`, selects the earlier of the end of liquidation operations and financial
      statements filing with the competent authority. -/
def evalArt16PeriodEnd (c : PeriodEndCase) : PeriodEndResult :=
  match c with
  | .litA1_mergerOrDivisionNewEntities dissOpt days =>
      match dissOpt with
      | some false => ⟨.outsideArt16Para4SurvivingEntity, none, []⟩
      | none =>
          ⟨.needsEvidence, none,
            [.inputFact "c_lit_a1_merger_or_division_new_entities_dissolves_without_liquidation" []]⟩
      | some true =>
          match latestDayOpt days with
          | none =>
              ⟨.needsEvidence, none,
                [.inputFact "c_lit_a1_merger_or_division_new_entities_new_entity_registration_days_date" []]⟩
          | some d => ⟨.determined, some d, []⟩
  | .litA2_mergerOrDivisionResolutionOrAgreedDate dissOpt resDayOpt agreedDayOpt lastFsOpt acqCloseOpt =>
      match dissOpt with
      | some false => ⟨.outsideArt16Para4SurvivingEntity, none, []⟩
      | none =>
          ⟨.needsEvidence, none,
            [.inputFact "c_lit_a2_merger_or_division_resolution_or_agreed_date_dissolves_without_liquidation" []]⟩
      | some true =>
          match agreedDayOpt, resDayOpt with
          | some agreed, _ =>
              match lastFsOpt, acqCloseOpt with
              | some lastFs, some acqClose =>
                  if agreed < lastFs || acqClose < agreed then
                    ⟨.invalidMergerEffectiveDateOutsideLaw31Bounds, none, []⟩
                  else
                    ⟨.determined, some agreed, []⟩
              | _, _ =>
                  let missing : List FactKey :=
                    (if lastFsOpt.isNone then
                      [.inputFact "c_lit_a2_merger_or_division_resolution_or_agreed_date_last_closed_fs_date" []]
                    else []) ++
                    (if acqCloseOpt.isNone then
                      [.inputFact "c_lit_a2_merger_or_division_resolution_or_agreed_date_acquirer_next_fs_close_date" []]
                    else [])
                  ⟨.needsEvidence, none, missing⟩
          | none, some regDay => ⟨.determined, some regDay, []⟩
          | none, none =>
              ⟨.needsEvidence, none,
                [.inputFact "c_lit_a2_merger_or_division_resolution_or_agreed_date_last_general_meeting_resolution_reg_date" [],
                 .inputFact "c_lit_a2_merger_or_division_resolution_or_agreed_date_party_agreed_effective_date" []]⟩
  | .litA3_mergerFormingEuropeanEntity dayOpt =>
      match dayOpt with
      | none =>
          ⟨.needsEvidence, none,
            [.inputFact "c_lit_a3_merger_forming_european_entity_eu_entity_incorporation_date" []]⟩
      | some d => ⟨.determined, some d, []⟩
  | .litC_permanentEstablishmentCessation dayOpt =>
      match dayOpt with
      | none =>
          ⟨.needsEvidence, none,
            [.inputFact "c_lit_c_permanent_establishment_cessation_tax_deregistration_date" []]⟩
      | some d => ⟨.determined, some d, []⟩
  | .litB_dissolutionWithLiquidation closeOpt filingOpt =>
      match closeOpt, filingOpt with
      | some closed, some filed =>
          ⟨.determined, some (if closed ≤ filed then closed else filed), []⟩
      | _, _ =>
          let missing : List FactKey :=
            (if closeOpt.isNone then
              [.inputFact "c_lit_b_dissolution_with_liquidation_liquidation_close_date" []]
            else []) ++
            (if filingOpt.isNone then
              [.inputFact "c_lit_b_dissolution_with_liquidation_financial_statements_filing_date" []]
            else [])
          ⟨.needsEvidence, none, missing⟩

/-! ## 5. Modified Fiscal Year Option, First-Year Aggregation & 15-Clear-Day Notice (`Art. 16(5)`) -/

/-- Exact 12-calendar-month closing day for a nominal modified fiscal year starting on `startDay`
    under `Law 82/1991 Art. 27(3)` (e.g. `2026-07-01` -> `2027-06-30`, `2026-03-27` -> `2027-03-26`). -/
private def addMonthsYM (y : Int) (m k : Nat) : Int × Nat :=
  let total0 := (m - 1) + k
  (y + (total0 / 12 : Nat), (total0 % 12) + 1)

private def expected12MonthEndDay (startDay : Day) : Day :=
  let (sy, sm, sd) := Core.dayToYmd startDay
  let nextAnniv :=
    if sm == 2 && sd == 29 then ymd (sy + 1) 3 1 else ymd (sy + 1) sm sd
  nextAnniv - 1

inductive ModifiedFiscalYearOptionStatus where
  | eligibleOption
  | ineligibleNoAccountingOption
  | ineligibleExcludedEntityClassLaw82
  | invalidNotDifferentFromCalendarYear
  | invalidNot12MonthNominalCycle
  | invalidDates
  | holidayTableOutOfRange
  | needsEvidence
deriving DecidableEq, Repr

structure ModifiedFiscalYearOptionFacts where
  optedAccountingDifferentFiscalYear : Option Bool
  isExcludedFromModifiedFiscalYearUnderLaw82Art27 : Option Bool
  isNewlyRegisteredTaxpayer : Bool
  modifiedFiscalYearStartDay : Day
  modifiedFiscalYearEndDay : Day
  registrationDay : Option Day
deriving DecidableEq, Repr

structure ModifiedFiscalYearOptionResult where
  status : ModifiedFiscalYearOptionStatus
  firstModifiedFiscalYearStartDay : Option Day
  firstModifiedFiscalYearEndDay : Option Day
  aggregatedPrePeriodDays : Option Nat
  rawClear15DayExpiry : Option Day
  effectiveNoticeDeadlineDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 16(5)`, `Law 82/1991 Art. 27(2)–(5)`, `CPF Art. 75`, `CPC Art. 181(1) pct. 2 & (2)`,
    and `Codul muncii Art. 139(1)`:
    - Rejects entities excluded under `Law 82/1991 Art. 27(4)` (credit institutions, NBFIs, insurers, etc.).
    - Validates the 12-calendar-month nominal cycle (`expected12MonthEndDay`) and rejects Jan 1 starts.
    - Reconciles `registrationDay` with existence:
      * Existing taxpayers with a same-year `registrationDay` start at `max(1 Jan, registrationDay)`
        (rejecting a `registrationDay` after `modifiedFiscalYearStartDay`).
      * Newly registered taxpayers electing at incorporation require `modifiedFiscalYearStartDay ≤ registrationDay ≤ modifiedFiscalYearEndDay`.
    - Computes the 15-clear-day notice deadline (`anchorDay + 16`) rolled forward over weekends and
      Romanian public holidays (`roHolidaysFullSpan`). -/
def evalArt16ModifiedFiscalYearOption (f : ModifiedFiscalYearOptionFacts) : ModifiedFiscalYearOptionResult :=
  if f.isExcludedFromModifiedFiscalYearUnderLaw82Art27 == some true then
    ⟨.ineligibleExcludedEntityClassLaw82, none, none, none, none, none, []⟩
  else if f.optedAccountingDifferentFiscalYear == some false then
    ⟨.ineligibleNoAccountingOption, none, none, none, none, none, []⟩
  else if f.isExcludedFromModifiedFiscalYearUnderLaw82Art27 == none ||
          f.optedAccountingDifferentFiscalYear == none then
    let missing : List FactKey :=
      (if f.optedAccountingDifferentFiscalYear.isNone then
        [.inputFact "f_opted_accounting_different_fiscal_year" []] else []) ++
      (if f.isExcludedFromModifiedFiscalYearUnderLaw82Art27.isNone then
        [.inputFact "f_is_excluded_from_modified_fiscal_year_under_law82_art27" []] else []) ++
      (if f.isNewlyRegisteredTaxpayer && f.registrationDay.isNone then
        [.inputFact "f_registration_date" []] else [])
    ⟨.needsEvidence, none, none, none, none, none, missing⟩
  else
    let (sy, sm, sd) := Core.dayToYmd f.modifiedFiscalYearStartDay
    if sm == 1 && sd == 1 then
      ⟨.invalidNotDifferentFromCalendarYear, none, none, none, none, none, []⟩
    else if f.modifiedFiscalYearEndDay != expected12MonthEndDay f.modifiedFiscalYearStartDay then
      ⟨.invalidNot12MonthNominalCycle, none, none, none, none, none, []⟩
    else
      if f.isNewlyRegisteredTaxpayer then
        match f.registrationDay with
        | none => ⟨.needsEvidence, none, none, none, none, none, [.inputFact "f_registration_date" []]⟩
        | some regDay =>
            if regDay < f.modifiedFiscalYearStartDay || f.modifiedFiscalYearEndDay < regDay then
              ⟨.invalidDates, none, none, none, none, none, []⟩
            else
              let rawExpiry : Day := regDay + 16
              match evalNextWorkingDayVerdict rawExpiry roHolidaysFullSpan with
              | .value effectiveDue =>
                  ⟨.eligibleOption, some regDay, some f.modifiedFiscalYearEndDay,
                    some 0, some rawExpiry, some effectiveDue, []⟩
              | _ =>
                  ⟨.holidayTableOutOfRange, some regDay, some f.modifiedFiscalYearEndDay,
                    some 0, some rawExpiry, none, []⟩
      else
        let jan1 := ymd sy 1 1
        let startCheck : Option Day :=
          match f.registrationDay with
          | none => some jan1
          | some regDay =>
              if f.modifiedFiscalYearStartDay < regDay then none
              else some (if jan1 ≤ regDay then regDay else jan1)
        match startCheck with
        | none => ⟨.invalidDates, none, none, none, none, none, []⟩
        | some firstStart =>
            let preDays := (f.modifiedFiscalYearStartDay - firstStart).toNat
            let rawExpiry : Day := f.modifiedFiscalYearStartDay + 16
            match evalNextWorkingDayVerdict rawExpiry roHolidaysFullSpan with
            | .value effectiveDue =>
                ⟨.eligibleOption, some firstStart, some f.modifiedFiscalYearEndDay,
                  some preDays, some rawExpiry, some effectiveDue, []⟩
            | _ =>
                ⟨.holidayTableOutOfRange, some firstStart, some f.modifiedFiscalYearEndDay,
                  some preDays, some rawExpiry, none, []⟩

theorem art16_5_clear_15_days_rolls_over_orthodox_easter_2026 :
    -- Start 2026-03-27 + 16 clear days = 2026-04-12 (Orthodox Easter Sunday),
    -- 2026-04-13 is Easter Monday -> rolls forward to 2026-04-14 (Tuesday)!
    (evalArt16ModifiedFiscalYearOption {
      optedAccountingDifferentFiscalYear := some true
      isExcludedFromModifiedFiscalYearUnderLaw82Art27 := some false
      isNewlyRegisteredTaxpayer := false
      modifiedFiscalYearStartDay := ymd 2026 3 27
      modifiedFiscalYearEndDay := ymd 2027 3 26
      registrationDay := none
    }) = ⟨.eligibleOption, some (ymd 2026 1 1), some (ymd 2027 3 26),
      some 85, some (ymd 2026 4 12), some (ymd 2026 4 14), []⟩ := by
  decide +kernel

/-! ## 6. Changing a Modified Fiscal Year (`Art. 16(5^1) lit. a) & b)`) -/

inductive ModifiedFiscalYearChangeCase where
  | litA_revertToCalendarYear
      (optedAccountingChange : Option Bool)
      (law82Art27Para7GroundMet : Option Bool)
      (lastModifiedFiscalYearStartDay : Day)
      (wouldHaveClosedDay : Day)
      (actualPeriodStartDay : Option Day)
  | litB_changeToNewModifiedFiscalYear
      (optedAccountingChange : Option Bool)
      (law82Art27Para7GroundMet : Option Bool)
      (oldModifiedFiscalYearEndDay : Day)
      (newModifiedFiscalYearStartDay : Day)
      (newModifiedFiscalYearEndDay : Day)
deriving DecidableEq, Repr

inductive ModifiedFiscalYearChangeStatus where
  | calculatedRevertToCalendar
  | calculatedNewModifiedFiscalYear
  | ineligibleNoAccountingChange
  | invalidUseLitARevertToCalendar
  | invalidUnchangedModifiedFiscalYearCycle
  | invalidSkippedPriorCycle
  | invalidDates
  | holidayTableOutOfRange
  | needsEvidence
deriving DecidableEq, Repr

structure ModifiedFiscalYearChangeResult where
  status : ModifiedFiscalYearChangeStatus
  transitionalPeriodStartDay : Option Day
  transitionalPeriodEndDay : Option Day
  noticeDeadlineDay : Option Day
  annualCitReturnDeadlineDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 16(5^1) lit. a) & b)`, `Law 82/1991 Art. 27(7)`, `OMF 899/2025 Art. 3`, `CPF Art. 75`,
    and `CPC Art. 181(1) pct. 2 & (2)`:
    - Requires both accounting change election AND `Law 82/1991 Art. 27(7)` statutory ground.
    - `lit. a)`: validates the 12-month nominal cycle (`lastModifiedFyStartDay .. wouldHaveClosedDay`)
      independently of any extended or short actual taxable period start (`actualPeriodStartDay`, e.g.
      an `Art. 16(5)` extended first FY, newly registered short first FY, or changed-cycle extended FY),
      preserves the actual start through `31 Dec`, and preserves each calculable deadline separately
      across `2025–2032`.
    - `lit. b)`: rejects calendar-year target (`Jan 1` -> use `lit. a)`), non-12-month cycle,
      same recurring month/day cycle (`invalidUnchangedModifiedFiscalYearCycle`, even after skipping years!),
      and any skipped full prior cycle (`expected12MonthEndDay (oldEnd + 1) < newStart`). -/
def evalArt16ModifiedFiscalYearChange (c : ModifiedFiscalYearChangeCase) : ModifiedFiscalYearChangeResult :=
  match c with
  | .litA_revertToCalendarYear optOpt groundOpt lastStart wouldClose actualStartOpt =>
      if optOpt == some false || groundOpt == some false then
        ⟨.ineligibleNoAccountingChange, none, none, none, none, []⟩
      else if optOpt == none || groundOpt == none then
        let missing : List FactKey :=
          (if optOpt.isNone then
            [.inputFact "c_lit_a_revert_to_calendar_year_opted_accounting_change" []] else []) ++
          (if groundOpt.isNone then
            [.inputFact "c_lit_a_revert_to_calendar_year_law82_art27_para7_ground_met" []] else [])
        ⟨.needsEvidence, none, none, none, none, missing⟩
      else
        let (_, lsm, lsd) := Core.dayToYmd lastStart
        if (lsm == 1 && lsd == 1) || wouldClose != expected12MonthEndDay lastStart then
          ⟨.invalidDates, none, none, none, none, []⟩
        else
          let effStartOpt : Option Day :=
            match actualStartOpt with
            | none => some lastStart
            | some actStart =>
                -- Lawful actual start must be <= wouldClose and strictly < 12 months before nominal lastStart
                -- (covering short new-entity first FYs, Art. 16(5) Jan 1 extended first FYs, and Art. 16(5^1)(b) changed FYs).
                if actStart ≤ wouldClose && lastStart ≤ expected12MonthEndDay actStart then
                  some actStart
                else
                  none
          match effStartOpt with
          | none => ⟨.invalidDates, none, none, none, none, []⟩
          | some effStart =>
              let (cy, cm, _) := Core.dayToYmd wouldClose
              let dec31 := ymd cy 12 31
              let (ny, nm) := addMonthsYM cy cm 3
              let rawNotice := ymd ny nm 25
              let rawReturn := ymd (cy + 1) 3 25
              let noticeOpt : Option Day :=
                match evalNextWorkingDayVerdict rawNotice roHolidaysFullSpan with
                | .value d => some d
                | _ => none
              let returnOpt : Option Day :=
                match evalNextWorkingDayVerdict rawReturn roHolidaysFullSpan with
                | .value d => some d
                | _ => none
              match noticeOpt, returnOpt with
              | some noticeDue, some returnDue =>
                  ⟨.calculatedRevertToCalendar, some effStart, some dec31,
                    some noticeDue, some returnDue, []⟩
              | _, _ =>
                  -- Preserve whichever deadline IS within 2025-2032 (e.g. Sept 2032 notice when Mar 2033 is out of range)!
                  ⟨.holidayTableOutOfRange, some effStart, some dec31, noticeOpt, returnOpt, []⟩
  | .litB_changeToNewModifiedFiscalYear optOpt groundOpt oldEnd newStart newEnd =>
      if optOpt == some false || groundOpt == some false then
        ⟨.ineligibleNoAccountingChange, none, none, none, none, []⟩
      else if optOpt == none || groundOpt == none then
        let missing : List FactKey :=
          (if optOpt.isNone then
            [.inputFact "c_lit_b_change_to_new_modified_fiscal_year_opted_accounting_change" []] else []) ++
          (if groundOpt.isNone then
            [.inputFact "c_lit_b_change_to_new_modified_fiscal_year_law82_art27_para7_ground_met" []] else [])
        ⟨.needsEvidence, none, none, none, none, missing⟩
      else
        let oldNextStart := oldEnd + 1
        let (_, osm, osd) := Core.dayToYmd oldNextStart
        let (_, nsm, nsd) := Core.dayToYmd newStart
        if nsm == 1 && nsd == 1 then
          ⟨.invalidUseLitARevertToCalendar, none, none, none, none, []⟩
        else if (osm == 1 && osd == 1) || newStart ≤ oldEnd || newEnd != expected12MonthEndDay newStart then
          ⟨.invalidDates, none, none, none, none, []⟩
        else if osm == nsm && osd == nsd then
          ⟨.invalidUnchangedModifiedFiscalYearCycle, none, none, none, none, []⟩
        else if expected12MonthEndDay oldNextStart < newStart then
          ⟨.invalidSkippedPriorCycle, none, none, none, none, []⟩
        else
          let transStart := oldNextStart
          let rawNotice := newStart + 16
          match evalNextWorkingDayVerdict rawNotice roHolidaysFullSpan with
          | .value noticeDue =>
              ⟨.calculatedNewModifiedFiscalYear, some transStart, some newEnd, some noticeDue, none, []⟩
          | _ =>
              ⟨.holidayTableOutOfRange, some transStart, some newEnd, none, none, []⟩

/-! ## 7. Modified-FY Taxpayer Switching to Microenterprise Regime (`Art. 16(5^2)`) -/

inductive ModifiedToMicroStatus where
  | applicableShortenedPeriodAndMarch25Return
  | outsideArt16Para5s2
  | holidayTableOutOfRange
  | needsEvidence
deriving DecidableEq, Repr

structure ModifiedToMicroFacts where
  hasModifiedFiscalYear : Option Bool
  meetsArt47MicroConditions : Option Bool
  electedMicroRegimeUnderArt48 : Option Bool
  modifiedFiscalYearStartDay : Day
deriving DecidableEq, Repr

structure ModifiedToMicroResult where
  status : ModifiedToMicroStatus
  shortenedPeriodStartDay : Option Day
  shortenedPeriodEndDay : Option Day
  citReturnDeadlineDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 16(5^2)`, `Arts. 47–48`, `CPF Art. 75`, and `CPC Art. 181(2)`: distinguishes microenterprise
    qualification (`Art. 47`) from actual opt-in election (`Art. 48`); a qualifying company retaining
    CIT has no `Art. 16(5^2)` shortened transition period. Rejects Jan 1 calendar starts. -/
def evalArt16ModifiedFiscalYearToMicro (f : ModifiedToMicroFacts) : ModifiedToMicroResult :=
  let (y, m, d) := Core.dayToYmd f.modifiedFiscalYearStartDay
  if (m == 1 && d == 1) ||
     f.hasModifiedFiscalYear == some false ||
     f.meetsArt47MicroConditions == some false ||
     f.electedMicroRegimeUnderArt48 == some false then
    ⟨.outsideArt16Para5s2, none, none, none, []⟩
  else if f.hasModifiedFiscalYear == none ||
          f.meetsArt47MicroConditions == none ||
          f.electedMicroRegimeUnderArt48 == none then
    let missing : List FactKey :=
      (if f.hasModifiedFiscalYear.isNone then [.inputFact "f_has_modified_fiscal_year" []] else []) ++
      (if f.meetsArt47MicroConditions.isNone then [.inputFact "f_meets_art47_micro_conditions" []] else []) ++
      (if f.electedMicroRegimeUnderArt48.isNone then [.inputFact "f_elected_micro_regime_under_art48" []] else [])
    ⟨.needsEvidence, none, none, none, missing⟩
  else
    let dec31 := ymd y 12 31
    let rawDue := ymd (y + 1) 3 25
    match evalNextWorkingDayVerdict rawDue roHolidaysFullSpan with
    | .value dueDay =>
        ⟨.applicableShortenedPeriodAndMarch25Return, some f.modifiedFiscalYearStartDay,
          some dec31, some dueDay, []⟩
    | _ =>
        ⟨.holidayTableOutOfRange, some f.modifiedFiscalYearStartDay, some dec31, none, []⟩

/-! ## 8. Dissolution with Liquidation Single Collapsed Fiscal Year (`Art. 16(6)`) -/

inductive LiquidationSingleFiscalYearStatus where
  | singleCollapsedLiquidationFiscalYear
  | closedWithinOpeningFiscalYear
  | outsideArt16Para6NoLiquidation
  | invalidDates
  | needsEvidence
deriving DecidableEq, Repr

structure LiquidationSingleFiscalYearFacts where
  isDissolutionWithLiquidation : Option Bool
  openingFiscalYearEndDay : Day
  liquidationOpenedDay : Day
  liquidationClosedDay : Day
deriving DecidableEq, Repr

structure LiquidationSingleFiscalYearResult where
  status : LiquidationSingleFiscalYearStatus
  collapsedFiscalYearStartDay : Option Day
  collapsedFiscalYearEndDay : Option Day
  collapsedFiscalYearCount : Option Nat
  inclusiveDaysCount : Option Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 16(6)`: by exception from `Art. 16(1)` and `(5)`, for taxpayers dissolving with
    liquidation, the entire period from the first day of the fiscal year following the one in which
    liquidation was opened (`openingFiscalYearEndDay + 1`) through liquidation closure counts as ONE single
    fiscal year. -/
def evalArt16LiquidationSingleFiscalYear (f : LiquidationSingleFiscalYearFacts) : LiquidationSingleFiscalYearResult :=
  match f.isDissolutionWithLiquidation with
  | none => ⟨.needsEvidence, none, none, none, none, [.inputFact "f_is_dissolution_with_liquidation" []]⟩
  | some false => ⟨.outsideArt16Para6NoLiquidation, none, none, none, none, []⟩
  | some true =>
      if f.liquidationClosedDay < f.liquidationOpenedDay ||
         f.openingFiscalYearEndDay < f.liquidationOpenedDay then
        ⟨.invalidDates, none, none, none, none, []⟩
      else if f.liquidationClosedDay ≤ f.openingFiscalYearEndDay then
        ⟨.closedWithinOpeningFiscalYear, none, none, some 0, some 0, []⟩
      else
        let startDay := f.openingFiscalYearEndDay + 1
        let days := (f.liquidationClosedDay - startDay + 1).toNat
        ⟨.singleCollapsedLiquidationFiscalYear, some startDay, some f.liquidationClosedDay,
          some 1, some days, []⟩

/-! ## 9. Kernel-Verified Boundary & Worked-Example Theorems -/

theorem art16_worked_examples :
    -- Art. 16(2): partial calendar year incorporated 2026-06-01, active through year-end -> 214 days
    (evalArt16CalendarAndPartialPeriod ⟨2026, some (ymd 2026 6 1), none⟩) =
      ⟨.partialCalendarYear, some (ymd 2026 6 1), some (ymd 2026 12 31), some 214⟩ ∧
    -- Art. 16(3)(c): PE required in Trade Register uses Trade Register date, not activity start
    (evalArt16PeriodStart (.litC_permanentEstablishment (some true) (some (ymd 2026 2 1)) (some (ymd 2026 2 10)))) =
      ⟨.determined, some (ymd 2026 2 10), []⟩ ∧
    -- Art. 16(3)(c) missing-fact reporting: only asks registration requirement first, then the active branch date
    (evalArt16PeriodStart (.litC_permanentEstablishment none none none)).missingFacts =
      [.inputFact "c_lit_c_permanent_establishment_required_in_trade_register" []] ∧
    (evalArt16PeriodStart (.litC_permanentEstablishment (some true) none none)).missingFacts =
      [.inputFact "c_lit_c_permanent_establishment_trade_register_date" []] ∧
    (evalArt16PeriodStart (.litC_permanentEstablishment (some false) none none)).missingFacts =
      [.inputFact "c_lit_c_permanent_establishment_activity_start_day_in_romania_date" []] ∧
    -- Art. 16(4)(a)(1): division forming 2 new entities uses the LATEST registration date
    (evalArt16PeriodEnd (.litA1_mergerOrDivisionNewEntities (some true) [ymd 2026 5 10, ymd 2026 5 22])) =
      ⟨.determined, some (ymd 2026 5 22), []⟩ ∧
    -- Art. 16(4)(a)(2) Law 31/1990 Art. 249(b) inclusive bounds: 2025-12-31 & 2026-12-31 pass; 2025-12-30 rejected!
    (evalArt16PeriodEnd (.litA2_mergerOrDivisionResolutionOrAgreedDate (some true) (some (ymd 2026 6 19)) (some (ymd 2025 12 31)) (some (ymd 2025 12 31)) (some (ymd 2026 12 31)))) =
      ⟨.determined, some (ymd 2025 12 31), []⟩ ∧
    (evalArt16PeriodEnd (.litA2_mergerOrDivisionResolutionOrAgreedDate (some true) (some (ymd 2026 6 19)) (some (ymd 2025 12 30)) (some (ymd 2025 12 31)) (some (ymd 2026 12 31)))).decision =
      .invalidMergerEffectiveDateOutsideLaw31Bounds ∧
    -- Art. 16(4) missing-fact reporting: empty registration list, conditional Law 31 bounds, and liquidation dates
    (evalArt16PeriodEnd (.litA1_mergerOrDivisionNewEntities (some true) [])).missingFacts =
      [.inputFact "c_lit_a1_merger_or_division_new_entities_new_entity_registration_days_date" []] ∧
    (evalArt16PeriodEnd (.litA2_mergerOrDivisionResolutionOrAgreedDate (some true) none none none none)).missingFacts =
      [.inputFact "c_lit_a2_merger_or_division_resolution_or_agreed_date_last_general_meeting_resolution_reg_date" [],
       .inputFact "c_lit_a2_merger_or_division_resolution_or_agreed_date_party_agreed_effective_date" []] ∧
    (evalArt16PeriodEnd (.litA2_mergerOrDivisionResolutionOrAgreedDate (some true) none (some (ymd 2026 6 1)) none (some (ymd 2026 12 31)))).missingFacts =
      [.inputFact "c_lit_a2_merger_or_division_resolution_or_agreed_date_last_closed_fs_date" []] ∧
    (evalArt16PeriodEnd (.litB_dissolutionWithLiquidation (some (ymd 2026 9 10)) none)).missingFacts =
      [.inputFact "c_lit_b_dissolution_with_liquidation_financial_statements_filing_date" []] ∧
    -- Art. 16(5): 2026-07-01..2026-07-02 rejected as non-12-month cycle; March 2 reg gives 121 pre-days (not 181)!
    (evalArt16ModifiedFiscalYearOption ⟨some true, some false, false, ymd 2026 7 1, ymd 2026 7 2, none⟩).status =
      .invalidNot12MonthNominalCycle ∧
    (evalArt16ModifiedFiscalYearOption ⟨some true, some false, false, ymd 2026 7 1, ymd 2027 6 30, some (ymd 2026 3 2)⟩) =
      ⟨.eligibleOption, some (ymd 2026 3 2), some (ymd 2027 6 30), some 121, some (ymd 2026 7 17), some (ymd 2026 7 17), []⟩ ∧
    (evalArt16ModifiedFiscalYearOption ⟨none, some false, false, ymd 2026 7 1, ymd 2027 6 30, none⟩).missingFacts =
      [.inputFact "f_opted_accounting_different_fiscal_year" []] ∧
    (evalArt16ModifiedFiscalYearOption ⟨some true, some false, true, ymd 2026 7 1, ymd 2027 6 30, none⟩).missingFacts =
      [.inputFact "f_registration_date" []] ∧
    -- Art. 16(5^1)(a): XFirstRevert preserves actual Jan 1 2026 start through Dec 31 2027; XPartial preserves Mar 25 2026 start!
    (evalArt16ModifiedFiscalYearChange (.litA_revertToCalendarYear (some true) (some true) (ymd 2026 7 1) (ymd 2027 6 30) (some (ymd 2026 1 1)))) =
      ⟨.calculatedRevertToCalendar, some (ymd 2026 1 1), some (ymd 2027 12 31), some (ymd 2027 9 27), some (ymd 2028 3 27), []⟩ ∧
    (evalArt16ModifiedFiscalYearChange (.litA_revertToCalendarYear (some true) (some true) (ymd 2025 7 1) (ymd 2026 6 30) (some (ymd 2026 3 25)))) =
      ⟨.calculatedRevertToCalendar, some (ymd 2026 3 25), some (ymd 2026 12 31), some (ymd 2026 9 25), some (ymd 2027 3 25), []⟩ ∧
    (evalArt16ModifiedFiscalYearChange (.litA_revertToCalendarYear none (some true) (ymd 2026 7 1) (ymd 2027 6 30) none)).missingFacts =
      [.inputFact "c_lit_a_revert_to_calendar_year_opted_accounting_change" []] ∧
    -- Art. 16(5^1)(a): June 30, 2032 close preserves Sept 27, 2032 notice even when Mar 2033 return is out of range!
    (evalArt16ModifiedFiscalYearChange (.litA_revertToCalendarYear (some true) (some true) (ymd 2031 7 1) (ymd 2032 6 30) none)) =
      ⟨.holidayTableOutOfRange, some (ymd 2031 7 1), some (ymd 2032 12 31), some (ymd 2032 9 27), none, []⟩ ∧
    -- Art. 16(5^1)(b): XSkip (unchanged July-June skipped 1 year) and YAfterOneCycle (Oct start skipped 1 year) rejected!
    (evalArt16ModifiedFiscalYearChange (.litB_changeToNewModifiedFiscalYear (some true) (some true) (ymd 2026 6 30) (ymd 2027 7 1) (ymd 2028 6 30))).status =
      .invalidUnchangedModifiedFiscalYearCycle ∧
    (evalArt16ModifiedFiscalYearChange (.litB_changeToNewModifiedFiscalYear (some true) (some true) (ymd 2026 6 30) (ymd 2027 10 1) (ymd 2028 9 30))).status =
      .invalidSkippedPriorCycle ∧
    -- Art. 16(5^1)(b): calendar 2027-01-01..12-31 rejected (use lit. a)!) and immediate Oct change passes!
    (evalArt16ModifiedFiscalYearChange (.litB_changeToNewModifiedFiscalYear (some true) (some true) (ymd 2026 6 30) (ymd 2027 1 1) (ymd 2027 12 31))).status =
      .invalidUseLitARevertToCalendar ∧
    (evalArt16ModifiedFiscalYearChange (.litB_changeToNewModifiedFiscalYear (some true) (some true) (ymd 2026 6 30) (ymd 2026 10 1) (ymd 2027 9 30))) =
      ⟨.calculatedNewModifiedFiscalYear, some (ymd 2026 7 1), some (ymd 2027 9 30), some (ymd 2026 10 19), none, []⟩ ∧
    -- Art. 16(5^2): qualified company NOT electing micro stays outside Art. 16(5^2); electing micro switches!
    (evalArt16ModifiedFiscalYearToMicro ⟨some true, some true, some false, ymd 2026 7 1⟩).status =
      .outsideArt16Para5s2 ∧
    (evalArt16ModifiedFiscalYearToMicro ⟨some true, some true, some true, ymd 2026 4 1⟩) =
      ⟨.applicableShortenedPeriodAndMarch25Return, some (ymd 2026 4 1), some (ymd 2026 12 31), some (ymd 2027 3 25), []⟩ ∧
    (evalArt16ModifiedFiscalYearToMicro ⟨none, some true, none, ymd 2026 4 1⟩).missingFacts =
      [.inputFact "f_has_modified_fiscal_year" [], .inputFact "f_elected_micro_regime_under_art48" []] ∧
    -- Art. 16(6): liquidation opened 2026-05-01 (opening FY ends 2026-12-31), closed 2029-03-15 -> 1 single FY 2027-01-01..2029-03-15
    (evalArt16LiquidationSingleFiscalYear ⟨some true, ymd 2026 12 31, ymd 2026 5 1, ymd 2029 3 15⟩) =
      ⟨.singleCollapsedLiquidationFiscalYear, some (ymd 2027 1 1), some (ymd 2029 3 15), some 1, some 805, []⟩ ∧
    (evalArt16LiquidationSingleFiscalYear ⟨none, ymd 2026 12 31, ymd 2026 5 1, ymd 2029 3 15⟩).missingFacts =
      [.inputFact "f_is_dissolution_with_liquidation" []] := by
  decide +kernel

end RoFiscal.Articles.Art16
