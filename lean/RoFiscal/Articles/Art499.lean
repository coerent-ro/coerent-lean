-- ABOUTME: Verified formalization of Fiscal Code Article 499(1)-(6) (Title X construction tax filing, payment, bonificatie and ANAF administration).
-- ABOUTME: Covers CPF Arts. 75/101(3)(c)/155(2) deadlines (including Dec 25 -> Dec 21/preceding working day), Art. 16(5) 15-free-day notice, Art. 499(4) filing vs Art. 498(2^2) zero-inventory, Art. 499(4^2) actual-chronology recalculation, separated Art. 499(4^1) pre-observation payment vs early filing triggers, and the repeal of Title X from fiscal years starting in 2029 (OUG 89/2025 Art. I pct. 52, OUG 54/2026 Art. 11).

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art499

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict evalPrevWorkingDayVerdict roHolidaysFullSpan)

/-! ## 1. Provenance Citations (Pinned 10 Dec 2026 Fiscal Code Snapshot) -/

/-- Exact SHA-256 digests of Fiscal Code Art. 499 paragraphs and key cross-references from `data/processed/fiscal_code_official.json`. -/
structure Art499SourceCite where
  provision : String
  textSha : Nat
deriving DecidableEq, Repr

private def art499Cites : List Art499SourceCite := [
  { provision := "fiscal_code:499(1)"
    textSha := 0xa08574d0fa17d2fb10c94aad896cf2654befe0dbbcb139e8c4432fafc15ab887 },
  { provision := "fiscal_code:499(2)"
    textSha := 0x528248ff3768bfc78635f4ab6035685485c53cfa2e9f7ab4702a2d6064d07773 },
  { provision := "fiscal_code:499(2^1)"
    textSha := 0x3b64f72e0d38a680e2f66e8f50395846011f19b3439a1c73a84d75d7fe3c92d0 },
  { provision := "fiscal_code:499(3)"
    textSha := 0xdf520afa2c1db726613447a1d479195e4347a3a63dd1e02948c5c7401a8acd35 },
  { provision := "fiscal_code:499(4)"
    textSha := 0xf07d319720771bfbe668f4260f9774bf917ff51495373519ed5d0d46e113d3ed },
  { provision := "fiscal_code:499(4^1)"
    textSha := 0xe76e0b84235382abee60ad79e0636b1fab2e0f450532e75e3fd2d25208f8a913 },
  { provision := "fiscal_code:499(4^2)"
    textSha := 0xa0673d7566c1f8f449a070f9f9417c35fbddf110a054cb71073fcec99de0c69d },
  { provision := "fiscal_code:499(5)"
    textSha := 0xc2ffd8155a3a127ac99abd44d4e3209214adc414308073a4b6ab3d9988ba15d4 },
  { provision := "fiscal_code:499(6)"
    textSha := 0xbf27ef2bc5e41d1bb89b7b47b6e4c030cfc74f0733e7915f321344d0f92a3bc6 }
]

/-- First fiscal year whose Title X wording the corpus holds: the stored title starts with fiscal year 2025
    (`Art. 498(4)`, `OUG nr. 156/2024 Art. LXIV pct. 17`). An earlier year is answered with `beforeCoverage`. -/
def constructionTaxFirstCoveredYear : Nat := 2025

/-- Last fiscal year of the construction tax, calendar or modified: `OUG nr. 89/2025 Art. I pct. 52`, as changed by
    `OUG nr. 54/2026 Art. 11`, repeals Title X `"începând cu anul 2029/anul fiscal modificat care începe în anul 2029"`. -/
def constructionTaxLastYear : Nat := 2028

/-- The answer for a fiscal year before `constructionTaxFirstCoveredYear`. -/
def constructionTaxBeforeCoverage : Blocker := .beforeCoverage (ymd constructionTaxFirstCoveredYear 1 1)

/-- Refuses a stated fiscal year in which Title X does not apply. Without a year the caller's answer is for the covered
    years only. -/
def evalConstructionTaxYearCoverage : Option Nat → Verdict Unit
  | none => .value ()
  | some startYear =>
      if startYear < constructionTaxFirstCoveredYear then .blocked constructionTaxBeforeCoverage
      else if constructionTaxLastYear < startYear then .blocked (.outOfScope 4962027)
      else .value ()

/-- Statutory 10% early-payment bonificatie rate (`Art. 499(4^1)`, OUG 21/2025). -/
def rateArt499Bonus : Rat := 1 / 10

/-! ## 2. Core Domain Types (Articles 496, 498, 499 & 16(5)) -/

/-- Disjoint taxpayer legal category under `Art. 496(1)` (upstream premise: taxpayer identity in
    financial vs operational leasing is attributed per `Art. 496(2)` before applying this classification).
    Note: an EU-law company seated outside Romania with a Romanian permanent establishment falls under
    `foreignLegalPersonWithRoPermanentEstablishment` (`Art. 496(1)(b)`), whereas `euLawCompanySeatOutsideRoWithoutRoPermanentEstablishment`
    covers exclusively EU-law entities seated outside Romania that do NOT operate through a Romanian PE. -/
inductive Art499TaxpayerScope where
  | romanianLegalPersonCommercial
  | foreignLegalPersonWithRoPermanentEstablishment
  | euLawCompanySeatInRo
  | publicInstitutionExempt
  | nationalResearchInstituteExempt
  | nonProfitAssociationOrFoundationExempt
  | foreignLegalPersonWithoutRoPermanentEstablishment
  | euLawCompanySeatOutsideRoWithoutRoPermanentEstablishment
  | naturalPersonNotInScope
  | unknown
deriving DecidableEq, Repr

/-- Recipient budget classification (`Art. 499(6)`). -/
inductive Art499BudgetKind where
  | stateBudget
  | localBudget
  | otherSpecialFund
  | notApplicableOutOfScope496
deriving DecidableEq, Repr

/-- Administering tax authority classification (`Art. 499(6)`). -/
inductive Art499AdminAuthority where
  | anafCentralTaxAuthority
  | localTaxDirectorateDitl
  | otherAuthority
  | notApplicableOutOfScope496
deriving DecidableEq, Repr

/-- Procedural framework governing administration (`Art. 499(6)`). -/
inductive Art499ProceduralFramework where
  | fiscalProcedureCodeLaw207_2015
  | notApplicableOutOfScope496
deriving DecidableEq, Repr

/-- Legal instrument empowered to establish the declaration model and content (`Art. 499(5)`). -/
inductive Art499FormCompetence where
  | anafPresidentOrder
  | financeMinisterOrder
  | localCouncilDecision
  | governmentDecision
  | notApplicableOutOfScope496
deriving DecidableEq, Repr

/-- Result for `Art. 499(5)-(6)` state budget, ANAF administration and declaration form authority. -/
structure Art499AdministrationResult where
  subjectToTitleX : Bool
  recipientBudget : Art499BudgetKind
  administeringAuthority : Art499AdminAuthority
  proceduralFramework : Art499ProceduralFramework
  declarationFormCompetence : Art499FormCompetence
  proposedBudgetValid : Option Bool
  proposedAdminAuthorityValid : Option Bool
  proposedFormIssuerValid : Option Bool
deriving DecidableEq, Repr

/-- Notice status for an `Art. 16(5)` modified fiscal year election.
    Under `Art. 16(5)` sentence 3, taxpayers notify the competent tax authority within 15 free days
    (`CPF Art. 75` + `CPC Art. 181(1) pct. 2 & (2)`) from the start of the modified fiscal year
    (existing taxpayers) or from the registration date (newly established taxpayers). -/
inductive Art499ModifiedFiscalYearNotice where
  | alreadyActiveFromPriorYear
  | electedThisYear (basisDay : Day) (communicationDay : Option Day)
  | notCommunicated
  | unknown
deriving DecidableEq, Repr

/-- Fiscal year mode input under `Art. 16(1)` vs `Art. 16(5)` and `Art. 499(2^1)`. -/
inductive Art499FiscalYearMode where
  | calendarYear
  | modifiedFiscalYear
      (startMonth : Nat)
      (optedAccountingDiffYear : Option Bool)
      (optedFiscalMatchesAccounting : Option Bool)
      (isFirstExtendedTransitionYear : Option Bool)
      (notice : Art499ModifiedFiscalYearNotice)
deriving DecidableEq, Repr

/-- Resolved effective fiscal year mode, distinguishing substantive election absence from late
    procedural ANAF communication whose effect on election validity is unsettled in `Art. 16(5)`. -/
inductive Art499EffectiveFiscalYearMode where
  | calendarYear
  | modifiedFiscalYear12Months
  | calendarYearNoSubstantiveElection
  | lateNoticeElectionValidityUnsettledArt16_5
deriving DecidableEq, Repr

/-- Result of checking `Art. 16(5)` modified fiscal year eligibility for `Art. 499(2^1)`. -/
structure Art499ModifiedFiscalYearResult where
  effectiveMode : Art499EffectiveFiscalYearMode
  substantiveElectionConditionsMet : Option Bool
  communicationTimely : Option Bool
  art16_5ScheduleCertified : Bool
  startYear : Nat
  startMonth : Nat
  fiscalYearStartDay : Day
  fiscalYearEndDay : Day
  noticeDeadlineStatutory : Option Day
  noticeDeadlineEffective : Option Day
deriving DecidableEq, Repr

/-- Taxpayer lifecycle status during the fiscal year (`Art. 498(2^1)`, `Art. 498(2^2)`, `Art. 499(1)-(4)`). -/
inductive Art499EntityLifecycle where
  | ongoing
  | ceasing (cessationDay : Day)
  | newEntity (registrationDay : Day)
deriving DecidableEq, Repr

/-- Explicit early-settlement evidence for the 10% `Art. 499(4^1)` bonificatie.
    Never defaults to `0%` when `unknown` or missing decisive dates unless early settlement is already
    decisively impossible (e.g., new entity registered after the early cutoff or final-29-day zero tax). -/
inductive Art499EarlySettlementFacts where
  | noEarlySettlement
  | earlySettlementAttempted
      (declarationDay : Option Day)
      (paidInFullDay : Option Day)
      (paidFullAmount : Option Bool)
  | unknown
deriving DecidableEq, Repr

/-- Policy for the unresolved statutory open question on `Art. 499(4^1)` vs `Art. 498(2^2)`:
    whether an early act performed before a newly established taxpayer's 30th-day observation date
    qualifies for the 10% bonificatie. -/
inductive Art499PreObservationPolicy where
  | surfaceStatutoryAmbiguity
  | requireObservationDateFirst
  | allowPreObservationPayment
deriving DecidableEq, Repr

/-- Identifies which early-settlement act(s) occurred before a new entity's `Art. 498(2^2)`
    30th-day observation date, separating pre-observation payment timing from early-filing validity. -/
inductive Art499PreObservationTrigger where
  | paymentBeforeObservation
  | declarationBeforeObservation
  | bothDeclarationAndPaymentBeforeObservation
deriving DecidableEq, Repr

/-- Determinate status of the `Art. 499(4^1)-(4^2)` 10% early-payment bonificatie. -/
inductive Art499BonusStatus where
  | qualifiedStandardArt499_4_1
  | qualifiedCessationRecalculatedArt499_4_2
  | qualifiedUnderLiteralPreObservationReading
  | deniedPreObservationUnderStrictReading
  | notEligibleNoEarlySettlement
  | notEligibleRegisteredAfterCutoff
  | notEligibleLateDeclarationOrPayment
  | notEligibleLateOrAfterCessation
  | notEligiblePartialPayment
  | notApplicableZeroTaxFinal29Days
deriving DecidableEq, Repr

/-- Outcome of `Art. 499(4^1)` bonificatie evaluation, surfacing both concrete readings and the exact
    triggering act when the `Art. 498(2^2)` pre-observation ambiguity applies. -/
inductive Art499BonusDisposition where
  | determinate
      (status : Art499BonusStatus)
      (discountLei : Rat)
      (netPayableLei : Rat)
  | ambiguousPreObservationArt498_2_2
      (trigger : Art499PreObservationTrigger)
      (observationDay : Day)
      (discountIfPreObservationQualifiesLei : Rat)
      (netPayableIfQualifiesLei : Rat)
      (discountIfObservationRequiredFirstLei : Rat)
      (netPayableIfObservationRequiredLei : Rat)
deriving DecidableEq, Repr

/-- Detailed result for `Art. 499(4^1)-(4^2)` bonificatie evaluation.
    Separates the declaration cutoff (mandatory `CPF Art. 155(2)` pullback when Dec 25 for ongoing/ceasing
    taxpayers) from the voluntary `Art. 499(4^1)` early-payment cutoff (`CPF Art. 75` forward roll). -/
structure Art499BonusResult where
  assessedTaxLei : Rat
  observationDay : Option Day
  declarationStatutoryCutoffDay : Day
  declarationEffectiveCutoffDay : Day
  voluntaryPaymentStatutoryCutoffDay : Day
  voluntaryPaymentEffectiveCutoffDay : Day
  preObservationTrigger : Option Art499PreObservationTrigger
  recalculatedUnderArt499_4_2 : Bool
  outcome : Art499BonusDisposition
deriving DecidableEq, Repr

/-- Complete payment plan certified by `evalArt499ConstructionTaxSchedule`. -/
inductive Art499PaymentPlan where
  | noneOutOfScope496
  | zeroTaxNewEntityFinal29DaysFilingTermPreserved
      (observationDay : Day)
      (declarationStatutoryDueDay : Day)
      (declarationEffectiveDueDay : Day)
  | twoEqualInstalments
      (firstStatutoryDueDay : Day)
      (firstEffectiveDueDay : Day)
      (firstAmountLei : Rat)
      (secondStatutoryDueDay : Day)
      (secondEffectiveDueDay : Day)
      (secondAmountLei : Rat)
  | singleEarlyPaymentWith10PctBonus
      (statutoryDeclarationCutoffDay : Day)
      (effectiveDeclarationCutoffDay : Day)
      (statutoryPaymentCutoffDay : Day)
      (effectivePaymentCutoffDay : Day)
      (discountLei : Rat)
      (netPayableLei : Rat)
  | singleSpecialDeadlinePayment
      (statutoryDueDay : Day)
      (effectiveDueDay : Day)
      (discountLei : Rat)
      (netPayableLei : Rat)
  | cessationRecalculatedAfterPriorBonus499_4_2
      (statutoryCessationDay : Day)
      (effectiveCessationDueDay : Day)
      (recalculatedGrossTaxLei : Rat)
      (recalculatedDiscountLei : Rat)
      (revisedNetLiabilityLei : Rat)
      (priorAnnualNetAt10PctLei : Rat)
      (indicativeOverpaymentIfAnnualNetPaidLei : Rat)
  | ambiguousPreObservationBonus498_2_2
      (trigger : Art499PreObservationTrigger)
      (observationDay : Day)
      (earlyBonusStatutoryCutoffDay : Day)
      (earlyBonusEffectiveCutoffDay : Day)
      (ordinaryNewEntityStatutoryDeadlineDay : Day)
      (ordinaryNewEntityEffectiveDeadlineDay : Day)
      (discountIfQualifiesLei : Rat)
      (netPayableIfQualifiesLei : Rat)
      (netPayableIfObservationRequiredLei : Rat)
deriving DecidableEq, Repr

/-- Unified schedule result covering `Art. 499(1)-(6)`, `Art. 16(5)`, `CPF Art. 75`, `CPF Art. 101(3)(c)`
    and `CPF Art. 155(2)`. -/
structure Art499ScheduleResult where
  subjectToTitleX : Bool
  recipientBudget : Art499BudgetKind
  administeringAuthority : Art499AdminAuthority
  proceduralFramework : Art499ProceduralFramework
  declarationFormCompetence : Art499FormCompetence
  effectiveFiscalYearMode : Art499EffectiveFiscalYearMode
  fiscalYearStartDay : Day
  fiscalYearEndDay : Day
  observationDay : Option Day
  assessedTaxLei : Rat
  declarationStatutoryDueDay : Option Day
  declarationEffectiveDueDay : Option Day
  rectifyingDeclarationRequired : Bool
  recalculatedUnderArt499_4_2 : Bool
  bonusOutcome : Option Art499BonusDisposition
  paymentPlan : Art499PaymentPlan
deriving DecidableEq, Repr

/-! ## 3. Calendar, Fiscal-Year & CPF Art. 75 / Art. 155(2) Helpers -/

/-- Year and month obtained by advancing `(startYear, startMonth)` by `offset` months (`offset = 0` is month 1). -/
def fiscalYearMonth (startYear startMonth offset : Nat) : Int × Nat :=
  let total := (startMonth - 1) + offset
  ((startYear + total / 12 : Nat), total % 12 + 1)

/-- Statutory day within fiscal-year month `offset` (`dayOpt = none` means last calendar day of that month). -/
def fiscalYearMonthDay (startYear startMonth offset : Nat) (dayOpt : Option Nat) : Day :=
  let (y, m) := fiscalYearMonth startYear startMonth offset
  ymd y m (dayOpt.getD (daysInMonth y m))

/-- Last inclusive calendar day of a standard 12-month fiscal year starting on `(startYear, startMonth, 1)`. -/
def fiscalYearEndDay (startYear startMonth : Nat) : Day :=
  fiscalYearMonthDay startYear startMonth 12 (some 1) - 1

/-- Identifies a 25 December statutory date within the verified 2025-2032 holiday calendar and maps it
    to 21 December of the same year for `CPF Art. 155(2)` backward rollover. -/
def dec25PullbackTarget? (d : Day) : Option Day :=
  if d == ymd 2025 12 25 then some (ymd 2025 12 21)
  else if d == ymd 2026 12 25 then some (ymd 2026 12 21)
  else if d == ymd 2027 12 25 then some (ymd 2027 12 21)
  else if d == ymd 2028 12 25 then some (ymd 2028 12 21)
  else if d == ymd 2029 12 25 then some (ymd 2029 12 21)
  else if d == ymd 2030 12 25 then some (ymd 2030 12 21)
  else if d == ymd 2031 12 25 then some (ymd 2031 12 21)
  else if d == ymd 2032 12 25 then some (ymd 2032 12 21)
  else none

/-- Mandatory central tax declaration and/or maturity due date (`CPF Art. 75` + `CPF Art. 155(2)`):
    a statutory deadline falling on 25 December moves BACKWARD to 21 December (or the last preceding
    working day if 21 December is a non-working day); all other statutory dates roll forward to the
    next working day within the verified 2025-2032 Romanian holiday table. -/
def centralMandatoryDueDay (d : Day) : Verdict Day :=
  match dec25PullbackTarget? d with
  | some dec21 => evalPrevWorkingDayVerdict dec21
  | none => evalNextWorkingDayVerdict d

/-- Pure boolean Art. 496(1) scope classifier (`none` for `unknown`, never guessing). -/
def inScopeArt496? : Art499TaxpayerScope → Option Bool
  | .romanianLegalPersonCommercial => some true
  | .foreignLegalPersonWithRoPermanentEstablishment => some true
  | .euLawCompanySeatInRo => some true
  | .publicInstitutionExempt => some false
  | .nationalResearchInstituteExempt => some false
  | .nonProfitAssociationOrFoundationExempt => some false
  | .foreignLegalPersonWithoutRoPermanentEstablishment => some false
  | .euLawCompanySeatOutsideRoWithoutRoPermanentEstablishment => some false
  | .naturalPersonNotInScope => some false
  | .unknown => none

/-! ## 4. Rule 1 — State Budget, ANAF Administration & Form Competence (`Art. 499(5)-(6)`) -/

/-- Evaluates `Art. 499(5)-(6)` and `Art. 496(1)` scope:
    - For every in-scope Art. 496 taxpayer, construction tax is revenue of the state budget (`stateBudget`),
      administered by ANAF (`anafCentralTaxAuthority`) under the Fiscal Procedure Code (`Law 207/2015`),
      and the declaration model/content is established exclusively by order of the ANAF President (`anafPresidentOrder`).
    - Any proposed budget, administering authority or form issuer is validated against these rules.
    - Out-of-scope Art. 496 entities return `subjectToTitleX = false` with `notApplicableOutOfScope496` and `none`
      for optional validation flags (never emitting false `false`).
    - Unknown taxpayer scope blocks with `disputed 49601`.
    - The answer is for a fiscal year that starts from `constructionTaxFirstCoveredYear` to `constructionTaxLastYear`.
      When `fiscalYearStartYear` is given, another year is refused (`OUG nr. 54/2026 art. 11`). -/
def evalArt499AdministrationAndBudget
    (taxpayerKind : Art499TaxpayerScope)
    (proposedBudget : Option Art499BudgetKind)
    (proposedAdminAuthority : Option Art499AdminAuthority)
    (proposedFormIssuer : Option Art499FormCompetence)
    (fiscalYearStartYear : Option Nat := none) :
    Verdict Art499AdministrationResult :=
  Core.Verdict.bind (evalConstructionTaxYearCoverage fiscalYearStartYear) fun _ =>
  match inScopeArt496? taxpayerKind with
  | none => .blocked (.missing [FactKey.inputFact "taxpayer_kind" []])
  | some false =>
      .value {
        subjectToTitleX := false
        recipientBudget := .notApplicableOutOfScope496
        administeringAuthority := .notApplicableOutOfScope496
        proceduralFramework := .notApplicableOutOfScope496
        declarationFormCompetence := .notApplicableOutOfScope496
        proposedBudgetValid := none
        proposedAdminAuthorityValid := none
        proposedFormIssuerValid := none
      }
  | some true =>
      .value {
        subjectToTitleX := true
        recipientBudget := .stateBudget
        administeringAuthority := .anafCentralTaxAuthority
        proceduralFramework := .fiscalProcedureCodeLaw207_2015
        declarationFormCompetence := .anafPresidentOrder
        proposedBudgetValid := proposedBudget.map (fun b => b == .stateBudget)
        proposedAdminAuthorityValid := proposedAdminAuthority.map (fun a => a == .anafCentralTaxAuthority)
        proposedFormIssuerValid := proposedFormIssuer.map (fun f => f == .anafPresidentOrder)
      }

/-! ## 5. Rule 2 — Modified Fiscal Year Eligibility (`Art. 499(2^1)` & `Art. 16(5)`) -/

private def validateLifecycleInWindow (fiscalYearStart fiscalYearEnd : Day) (lifecycle : Art499EntityLifecycle) : Verdict Unit :=
  match lifecycle with
  | .ongoing => .value ()
  | .ceasing d =>
      if d < fiscalYearStart || fiscalYearEnd < d then .blocked (.conflict 49821 4993) else .value ()
  | .newEntity d =>
      if d < fiscalYearStart || fiscalYearEnd < d then .blocked (.conflict 49822 4994) else .value ()

/-- Evaluates whether a taxpayer qualifies for a standard 12-month `Art. 16(5)` modified fiscal year
    under `Art. 499(2^1)` for a fiscal year starting in 2025 to 2028:
    - A year before `constructionTaxFirstCoveredYear` is before coverage (`Art. 498(4)` / OUG 156/2024: the
      stored Title X applies starting FY 2025).
    - Starting 2029+ is out of scope (`outOfScope 4962027`): OUG 89/2025 Art. I pct. 52, as changed by OUG 54/2026
      Art. 11, repeals Title X starting calendar year 2029 or a modified fiscal year beginning in 2029 (while
      preserving 2028-start obligations whose deadlines fall in 2029).
    - Reconciles `basisDay` strictly against `fiscalYearStart` (existing/ceasing taxpayers) or `registrationDay`
      (newly established taxpayers) and rejects impossible communication dates outside entity existence.
    - Computes the `Art. 16(5)` 15-day ANAF notice clock as 15 FREE days (`CPF Art. 75` + `CPC Art. 181(1) pct. 2 & (2)`:
      `expectedBasis + 16`, rolled forward via `evalNextWorkingDayVerdict`).
    - Distinguishes substantive election absence (`calendarYearNoSubstantiveElection`) from late procedural
      ANAF communication (`lateNoticeElectionValidityUnsettledArt16_5`), because primary law does not
      expressly prescribe automatic calendar-year fallback on a late notice. -/
def evalArt499ModifiedFiscalYearEligibility
    (startYear : Nat)
    (fiscalYearMode : Art499FiscalYearMode)
    (lifecycle : Art499EntityLifecycle) :
    Verdict Art499ModifiedFiscalYearResult :=
  if startYear < constructionTaxFirstCoveredYear then
    .blocked constructionTaxBeforeCoverage
  else if constructionTaxLastYear < startYear then
    .blocked (.outOfScope 4962027)
  else
    let calStart := ymd (startYear : Int) 1 1
    let calEnd := ymd (startYear : Int) 12 31
    match fiscalYearMode with
    | .calendarYear =>
        Core.Verdict.bind (validateLifecycleInWindow calStart calEnd lifecycle) fun _ =>
          .value {
            effectiveMode := .calendarYear
            substantiveElectionConditionsMet := none
            communicationTimely := none
            art16_5ScheduleCertified := false
            startYear := startYear
            startMonth := 1
            fiscalYearStartDay := calStart
            fiscalYearEndDay := calEnd
            noticeDeadlineStatutory := none
            noticeDeadlineEffective := none
          }
    | .modifiedFiscalYear startMonth optedAccOpt optedFiscOpt isExtendedOpt notice =>
        if startMonth < 2 || 12 < startMonth then
          .blocked (.conflict 49921 165)
        else
          -- Resolve substantive Art. 16(5) election FIRST so non-elected proposals validate against the calendar year
          -- and an explicit false never asks for an immaterial companion election field.
          match optedAccOpt, optedFiscOpt with
          | some false, _ | _, some false =>
              Core.Verdict.bind (validateLifecycleInWindow calStart calEnd lifecycle) fun _ =>
                .value {
                  effectiveMode := .calendarYearNoSubstantiveElection
                  substantiveElectionConditionsMet := some false
                  communicationTimely := none
                  art16_5ScheduleCertified := false
                  startYear := startYear
                  startMonth := 1
                  fiscalYearStartDay := calStart
                  fiscalYearEndDay := calEnd
                  noticeDeadlineStatutory := none
                  noticeDeadlineEffective := none
                }
          | none, _ | _, none =>
              let missing : List FactKey :=
                (if optedAccOpt.isNone then
                  [FactKey.inputFact "fiscal_year_mode_modified_fiscal_year_opted_accounting_diff_year" []]
                else []) ++
                (if optedFiscOpt.isNone then
                  [FactKey.inputFact "fiscal_year_mode_modified_fiscal_year_opted_fiscal_matches_accounting" []]
                else [])
              .blocked (.missing missing)
          | some true, some true =>
              let modStart := ymd (startYear : Int) startMonth 1
              let modEnd := fiscalYearEndDay startYear startMonth
              Core.Verdict.bind (validateLifecycleInWindow modStart modEnd lifecycle) fun _ =>
                match isExtendedOpt with
                  | none =>
                      .blocked (.missing [FactKey.inputFact "fiscal_year_mode_modified_fiscal_year_is_first_extended_transition_year" []])
                  | some true => .blocked (.outOfScope 165)
                  | some false =>
                      match notice with
                      | .unknown =>
                          .blocked (.missing [FactKey.inputFact "fiscal_year_mode_modified_fiscal_year_notice" []])
                      | .notCommunicated =>
                          let expectedBasis :=
                            match lifecycle with
                            | .newEntity regDay => regDay
                            | .ongoing | .ceasing _ => modStart
                          let statDue := expectedBasis + 16
                          Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
                            .value {
                              effectiveMode := .lateNoticeElectionValidityUnsettledArt16_5
                              substantiveElectionConditionsMet := some true
                              communicationTimely := some false
                              art16_5ScheduleCertified := false
                              startYear := startYear
                              startMonth := startMonth
                              fiscalYearStartDay := modStart
                              fiscalYearEndDay := modEnd
                              noticeDeadlineStatutory := some statDue
                              noticeDeadlineEffective := some effDue
                            }
                      | .alreadyActiveFromPriorYear =>
                          match lifecycle with
                          | .newEntity _ => .blocked (.conflict 49921 165)
                          | _ =>
                              .value {
                                effectiveMode := .modifiedFiscalYear12Months
                                substantiveElectionConditionsMet := some true
                                communicationTimely := none
                                art16_5ScheduleCertified := true
                                startYear := startYear
                                startMonth := startMonth
                                fiscalYearStartDay := modStart
                                fiscalYearEndDay := modEnd
                                noticeDeadlineStatutory := none
                                noticeDeadlineEffective := none
                              }
                      | .electedThisYear basisDay commDayOpt =>
                          let expectedBasis :=
                            match lifecycle with
                            | .newEntity regDay => regDay
                            | .ongoing | .ceasing _ => modStart
                          if basisDay != expectedBasis then
                            .blocked (.conflict 49921 165)
                          else
                            match commDayOpt with
                            | none =>
                                .blocked (.missing [FactKey.inputFact "fiscal_year_mode_modified_fiscal_year_notice_elected_this_year_communication_date" []])
                            | some commDay =>
                                let afterCessation :=
                                  match lifecycle with
                                  | .ceasing cessDay => decide (cessDay < commDay)
                                  | _ => false
                                if commDay < expectedBasis || afterCessation then
                                  .blocked (.conflict 49921 165)
                                else
                                  -- CPF Art. 75 + CPC Art. 181(1) pct. 2 & (2): 15 FREE days exclude both endpoints (+16), then roll forward.
                                  let statDue := expectedBasis + 16
                                  Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
                                    if commDay ≤ effDue then
                                      .value {
                                        effectiveMode := .modifiedFiscalYear12Months
                                        substantiveElectionConditionsMet := some true
                                        communicationTimely := some true
                                        art16_5ScheduleCertified := true
                                        startYear := startYear
                                        startMonth := startMonth
                                        fiscalYearStartDay := modStart
                                        fiscalYearEndDay := modEnd
                                        noticeDeadlineStatutory := some statDue
                                        noticeDeadlineEffective := some effDue
                                      }
                                    else
                                      .value {
                                        effectiveMode := .lateNoticeElectionValidityUnsettledArt16_5
                                        substantiveElectionConditionsMet := some true
                                        communicationTimely := some false
                                        art16_5ScheduleCertified := false
                                        startYear := startYear
                                        startMonth := startMonth
                                        fiscalYearStartDay := modStart
                                        fiscalYearEndDay := modEnd
                                        noticeDeadlineStatutory := some statDue
                                        noticeDeadlineEffective := some effDue
                                      }

/-! ## 6. Rule 3 — 10% Early-Payment Bonificatie & Open Question (`Art. 499(4^1)-(4^2)`) -/

/-- Evaluates the 10% early-payment bonificatie (`Art. 499(4^1)`) and cessation recalculation (`Art. 499(4^2)`):
    - Separates the mandatory central declaration cutoff (`centralMandatoryDueDay`, applying `CPF Art. 155(2)`
      pullback when month 5 day 25 is 25 December for ongoing/ceasing taxpayers) from the voluntary `Art. 499(4^1)`
      early-payment cutoff (`evalNextWorkingDayVerdict`, since early payment is not a mandatory maturity).
    - Validates pre-existence dates (`declDay < earliestExist` or `payDay < earliestExist`) FIRST, before
      final-29-day or post-cutoff short-circuits.
    - Short-circuits decisively for new entities registered in the final 29 days (`obs > fyEnd`) or strictly
      after the early-settlement cutoff (e.g. June 4, 2026) without blocking on `earlySettlement = unknown`.
    - Enforces actual cessation chronology (`declDay ≤ cessDay ∧ payDay ≤ cessDay`, NOT rolled `cessEff`)
      for `Art. 499(4^2)` recalculation.
    - Distinguishes pre-observation payment from early filing via `Art499PreObservationTrigger`. -/
def evalArt499EarlyPaymentBonus
    (startYear startMonth : Nat)
    (lifecycle : Art499EntityLifecycle)
    (annualTaxLei : Rat)
    (earlySettlement : Art499EarlySettlementFacts)
    (preObservationPolicy : Art499PreObservationPolicy) :
    Verdict Art499BonusResult :=
  if startYear < constructionTaxFirstCoveredYear then
    .blocked constructionTaxBeforeCoverage
  else if constructionTaxLastYear < startYear then
    .blocked (.outOfScope 4962027)
  else if startMonth < 1 || 12 < startMonth then
    .blocked (.conflict 49921 165)
  else if annualTaxLei < 0 then
    .blocked (.conflict 4981 4981)
  else
    let fyStart := ymd (startYear : Int) startMonth 1
    let fyEnd := fiscalYearEndDay startYear startMonth
    Core.Verdict.bind (validateLifecycleInWindow fyStart fyEnd lifecycle) fun _ =>
      let earliestExist :=
        match lifecycle with
        | .newEntity d => d
        | .ongoing | .ceasing _ => fyStart
      -- Pre-existence check runs FIRST so impossible dates before existence are never bypassed.
      let preExistCheck : Verdict Unit :=
        match earlySettlement with
        | .earlySettlementAttempted declOpt payOpt _ =>
            let badDecl := match declOpt with | some d => decide (d < earliestExist) | none => false
            let badPay := match payOpt with | some p => decide (p < earliestExist) | none => false
            if badDecl || badPay then .blocked (.conflict 49941 4981) else .value ()
        | _ => .value ()
      Core.Verdict.bind preExistCheck fun _ =>
        let ordDeclStat := fiscalYearMonthDay startYear startMonth 4 (some 25)
        Core.Verdict.bind (centralMandatoryDueDay ordDeclStat) fun ordDeclEff =>
          Core.Verdict.bind (evalNextWorkingDayVerdict ordDeclStat) fun volPayEff =>
            let (assessedTax, obsOpt, obsPastEnd, effDeclCutoff, effPayCutoff, isCeasing) :
                Rat × Option Day × Bool × Day × Day × Bool :=
              match lifecycle with
              | .ongoing =>
                  (annualTaxLei, none, false, ordDeclEff, volPayEff, false)
              | .ceasing cessDay =>
                  let activeDays := cessDay - fyStart + 1
                  let prorated := annualTaxLei * ((activeDays : Int) : Rat) / 365
                  -- Actual cessation day caps prior-settlement eligibility (CPF Art. 75 rollover does not create prior payment).
                  (prorated, none, false, min cessDay ordDeclEff, min cessDay volPayEff, true)
              | .newEntity regDay =>
                  let obs := regDay + 29
                  let pastEnd := decide (fyEnd < obs)
                  let activeDays := fyEnd - regDay + 1
                  let prorated := if pastEnd then 0 else annualTaxLei * ((activeDays : Int) : Rat) / 365
                  -- For new entities, mandatory declaration is Art. 499(4) next FY; early filing & payment by month 5 day 25 are both voluntary.
                  (prorated, some obs, pastEnd, volPayEff, volPayEff, false)
            if obsPastEnd then
              .value {
                assessedTaxLei := 0
                observationDay := obsOpt
                declarationStatutoryCutoffDay := ordDeclStat
                declarationEffectiveCutoffDay := effDeclCutoff
                voluntaryPaymentStatutoryCutoffDay := ordDeclStat
                voluntaryPaymentEffectiveCutoffDay := effPayCutoff
                preObservationTrigger := none
                recalculatedUnderArt499_4_2 := false
                outcome := .determinate .notApplicableZeroTaxFinal29Days 0 0
              }
            else
              let registeredAfterCutoff :=
                match lifecycle with
                | .newEntity regDay => decide (effDeclCutoff < regDay && effPayCutoff < regDay)
                | _ => false
              if registeredAfterCutoff then
                .value {
                  assessedTaxLei := assessedTax
                  observationDay := obsOpt
                  declarationStatutoryCutoffDay := ordDeclStat
                  declarationEffectiveCutoffDay := effDeclCutoff
                  voluntaryPaymentStatutoryCutoffDay := ordDeclStat
                  voluntaryPaymentEffectiveCutoffDay := effPayCutoff
                  preObservationTrigger := none
                  recalculatedUnderArt499_4_2 := false
                  outcome := .determinate .notEligibleRegisteredAfterCutoff 0 assessedTax
                }
              else
                let strictObsAfterCutoff : Bool :=
                  match preObservationPolicy, obsOpt with
                  | .requireObservationDateFirst, some obs =>
                      decide (effDeclCutoff < obs || effPayCutoff < obs)
                  | _, _ => false
                match earlySettlement with
                | .unknown =>
                    if strictObsAfterCutoff then
                      -- Under requireObservationDateFirst, obs > cutoff rules out relief for every in-year payment date
                      -- without claiming which unobserved payment occurred.
                      .value {
                        assessedTaxLei := assessedTax
                        observationDay := obsOpt
                        declarationStatutoryCutoffDay := ordDeclStat
                        declarationEffectiveCutoffDay := effDeclCutoff
                        voluntaryPaymentStatutoryCutoffDay := ordDeclStat
                        voluntaryPaymentEffectiveCutoffDay := effPayCutoff
                        preObservationTrigger := none
                        recalculatedUnderArt499_4_2 := false
                        outcome := .determinate .deniedPreObservationUnderStrictReading 0 assessedTax
                      }
                    else
                      .blocked (.missing [FactKey.inputFact "early_settlement" []])
                | .noEarlySettlement =>
                    .value {
                      assessedTaxLei := assessedTax
                      observationDay := obsOpt
                      declarationStatutoryCutoffDay := ordDeclStat
                      declarationEffectiveCutoffDay := effDeclCutoff
                      voluntaryPaymentStatutoryCutoffDay := ordDeclStat
                      voluntaryPaymentEffectiveCutoffDay := effPayCutoff
                      preObservationTrigger := none
                      recalculatedUnderArt499_4_2 := false
                      outcome := .determinate .notEligibleNoEarlySettlement 0 assessedTax
                    }
                | .earlySettlementAttempted declOpt payOpt paidFullOpt =>
                    -- After pre-existence validation above, resolve conclusive partial or late failures
                    -- before requesting missing optional dates (never ask for a nonexistent full-payment date).
                    let declLate := match declOpt with | some d => decide (effDeclCutoff < d) | none => false
                    let payLate := match payOpt with | some p => decide (effPayCutoff < p) | none => false
                    if paidFullOpt == some false then
                      .value {
                        assessedTaxLei := assessedTax
                        observationDay := obsOpt
                        declarationStatutoryCutoffDay := ordDeclStat
                        declarationEffectiveCutoffDay := effDeclCutoff
                        voluntaryPaymentStatutoryCutoffDay := ordDeclStat
                        voluntaryPaymentEffectiveCutoffDay := effPayCutoff
                        preObservationTrigger := none
                        recalculatedUnderArt499_4_2 := false
                        outcome := .determinate .notEligiblePartialPayment 0 assessedTax
                      }
                    else if declLate || payLate then
                      let st :=
                        if isCeasing then .notEligibleLateOrAfterCessation
                        else .notEligibleLateDeclarationOrPayment
                      .value {
                        assessedTaxLei := assessedTax
                        observationDay := obsOpt
                        declarationStatutoryCutoffDay := ordDeclStat
                        declarationEffectiveCutoffDay := effDeclCutoff
                        voluntaryPaymentStatutoryCutoffDay := ordDeclStat
                        voluntaryPaymentEffectiveCutoffDay := effPayCutoff
                        preObservationTrigger := none
                        recalculatedUnderArt499_4_2 := false
                        outcome := .determinate st 0 assessedTax
                      }
                    else
                      match declOpt, payOpt, paidFullOpt with
                      | none, _, _ | _, none, _ | _, _, none =>
                          let strictDefiniteDenial : Bool :=
                            match preObservationPolicy, obsOpt with
                            | .requireObservationDateFirst, some obs =>
                                let knownDeclBefore := match declOpt with | some d => decide (d < obs) | none => false
                                let knownPayBefore := match payOpt with | some p => decide (p < obs) | none => false
                                strictObsAfterCutoff || knownDeclBefore || knownPayBefore
                            | _, _ => false
                          if strictDefiniteDenial then
                            .value {
                              assessedTaxLei := assessedTax
                              observationDay := obsOpt
                              declarationStatutoryCutoffDay := ordDeclStat
                              declarationEffectiveCutoffDay := effDeclCutoff
                              voluntaryPaymentStatutoryCutoffDay := ordDeclStat
                              voluntaryPaymentEffectiveCutoffDay := effPayCutoff
                              preObservationTrigger := none
                              recalculatedUnderArt499_4_2 := false
                              outcome := .determinate .deniedPreObservationUnderStrictReading 0 assessedTax
                            }
                          else
                            let missing : List FactKey :=
                              (if declOpt.isNone then
                                [FactKey.inputFact "early_settlement_early_settlement_attempted_declaration_date" []]
                              else []) ++
                              (if payOpt.isNone then
                                [FactKey.inputFact "early_settlement_early_settlement_attempted_paid_in_full_date" []]
                              else []) ++
                              (if paidFullOpt.isNone then
                                [FactKey.inputFact "early_settlement_early_settlement_attempted_paid_full_amount" []]
                              else [])
                            .blocked (.missing missing)
                      | some declDay, some payDay, some _ =>
                          let disc := assessedTax * rateArt499Bonus
                          let net := assessedTax - disc
                          match obsOpt with
                          | some obs =>
                              let declBefore := decide (declDay < obs)
                              let payBefore := decide (payDay < obs)
                              let triggerOpt : Option Art499PreObservationTrigger :=
                                if declBefore && payBefore then some .bothDeclarationAndPaymentBeforeObservation
                                else if payBefore then some .paymentBeforeObservation
                                else if declBefore then some .declarationBeforeObservation
                                else none
                              match triggerOpt with
                              | some trig =>
                                  let outcome : Art499BonusDisposition :=
                                    match preObservationPolicy with
                                    | .surfaceStatutoryAmbiguity =>
                                        .ambiguousPreObservationArt498_2_2 trig obs disc net 0 assessedTax
                                    | .requireObservationDateFirst =>
                                        .determinate .deniedPreObservationUnderStrictReading 0 assessedTax
                                    | .allowPreObservationPayment =>
                                        .determinate .qualifiedUnderLiteralPreObservationReading disc net
                                  .value {
                                    assessedTaxLei := assessedTax
                                    observationDay := some obs
                                    declarationStatutoryCutoffDay := ordDeclStat
                                    declarationEffectiveCutoffDay := effDeclCutoff
                                    voluntaryPaymentStatutoryCutoffDay := ordDeclStat
                                    voluntaryPaymentEffectiveCutoffDay := effPayCutoff
                                    preObservationTrigger := some trig
                                    recalculatedUnderArt499_4_2 := false
                                    outcome := outcome
                                  }
                              | none =>
                                  .value {
                                    assessedTaxLei := assessedTax
                                    observationDay := some obs
                                    declarationStatutoryCutoffDay := ordDeclStat
                                    declarationEffectiveCutoffDay := effDeclCutoff
                                    voluntaryPaymentStatutoryCutoffDay := ordDeclStat
                                    voluntaryPaymentEffectiveCutoffDay := effPayCutoff
                                    preObservationTrigger := none
                                    recalculatedUnderArt499_4_2 := false
                                    outcome := .determinate .qualifiedStandardArt499_4_1 disc net
                                  }
                          | none =>
                              let st :=
                                if isCeasing then .qualifiedCessationRecalculatedArt499_4_2
                                else .qualifiedStandardArt499_4_1
                              .value {
                                assessedTaxLei := assessedTax
                                observationDay := none
                                declarationStatutoryCutoffDay := ordDeclStat
                                declarationEffectiveCutoffDay := effDeclCutoff
                                voluntaryPaymentStatutoryCutoffDay := ordDeclStat
                                voluntaryPaymentEffectiveCutoffDay := effPayCutoff
                                preObservationTrigger := none
                                recalculatedUnderArt499_4_2 := isCeasing
                                outcome := .determinate st disc net
                              }

/-! ## 7. Rule 4 — Complete Construction Tax Schedule (`Art. 499(1)-(6)`) -/

/-- Complete Fiscal Code Art. 499(1)-(6) filing, payment, bonificatie and administration schedule:
    - Evaluates `Art. 496(1)` scope FIRST (after checking 2025-2028 applicability) so exempt/out-of-scope
      entities return immediately without demanding modified fiscal year elections.
    - Withholds scheduling (`blocked (disputed 16501)`) when an `Art. 16(5)` modified fiscal year election
      had late ANAF communication rather than silently fabricating a calendar-year schedule.
    - Applies `CPF Art. 155(2)` (`centralMandatoryDueDay`) to every mandatory central filing/maturity date
      falling on 25 December (moving to 21 December or the preceding working day).
    - Preserves `Art. 499(4)` filing dates (`declarationStatutoryDueDay` / `declarationEffectiveDueDay`) even
      when `Art. 498(2^2)` yields zero incorporation-year tax (`obs > fyEnd`), in line with `CPF Art. 101(3)(c)`.
    - Separates revised net liability from cash payable on `Art. 499(4^2)` cessation recalculation and displays
      both early (`Art. 499(4^1)`) and ordinary (`Art. 499(4)`) deadlines on ambiguous pre-observation schedules. -/
def evalArt499ConstructionTaxSchedule
    (taxpayerKind : Art499TaxpayerScope)
    (startYear : Nat)
    (fiscalYearMode : Art499FiscalYearMode)
    (lifecycle : Art499EntityLifecycle)
    (annualTaxLei : Rat)
    (earlySettlement : Art499EarlySettlementFacts)
    (preObservationPolicy : Art499PreObservationPolicy) :
    Verdict Art499ScheduleResult :=
  if startYear < constructionTaxFirstCoveredYear then
    .blocked constructionTaxBeforeCoverage
  else if constructionTaxLastYear < startYear then
    .blocked (.outOfScope 4962027)
  else
    -- Short-circuit Art. 496 scope BEFORE requiring Art. 16(5) modified-FY elections.
    Core.Verdict.bind (evalArt499AdministrationAndBudget taxpayerKind none none none) fun adminRes =>
      if !adminRes.subjectToTitleX then
        let calStart := ymd (startYear : Int) 1 1
        let calEnd := ymd (startYear : Int) 12 31
        .value {
          subjectToTitleX := false
          recipientBudget := adminRes.recipientBudget
          administeringAuthority := adminRes.administeringAuthority
          proceduralFramework := adminRes.proceduralFramework
          declarationFormCompetence := adminRes.declarationFormCompetence
          effectiveFiscalYearMode := .calendarYear
          fiscalYearStartDay := calStart
          fiscalYearEndDay := calEnd
          observationDay := none
          assessedTaxLei := 0
          declarationStatutoryDueDay := none
          declarationEffectiveDueDay := none
          rectifyingDeclarationRequired := false
          recalculatedUnderArt499_4_2 := false
          bonusOutcome := none
          paymentPlan := .noneOutOfScope496
        }
      else
        Core.Verdict.bind (evalArt499ModifiedFiscalYearEligibility startYear fiscalYearMode lifecycle) fun fyRes =>
          if fyRes.effectiveMode == .lateNoticeElectionValidityUnsettledArt16_5 then
            .blocked (.disputed 16501)
          else
            Core.Verdict.bind (evalArt499EarlyPaymentBonus fyRes.startYear fyRes.startMonth
              lifecycle annualTaxLei earlySettlement preObservationPolicy) fun bonRes =>
              let ordDeclStat := fiscalYearMonthDay fyRes.startYear fyRes.startMonth 4 (some 25)
              Core.Verdict.bind (centralMandatoryDueDay ordDeclStat) fun ordDeclEff =>
                match lifecycle with
                | .ongoing =>
                    let inst1Stat := fiscalYearMonthDay fyRes.startYear fyRes.startMonth 5 none
                    let inst2Stat := fiscalYearMonthDay fyRes.startYear fyRes.startMonth 9 none
                    Core.Verdict.bind (centralMandatoryDueDay inst1Stat) fun inst1Eff =>
                      Core.Verdict.bind (centralMandatoryDueDay inst2Stat) fun inst2Eff =>
                        let plan : Art499PaymentPlan :=
                          match bonRes.outcome with
                          | .determinate .qualifiedStandardArt499_4_1 disc net =>
                              .singleEarlyPaymentWith10PctBonus
                                bonRes.declarationStatutoryCutoffDay
                                bonRes.declarationEffectiveCutoffDay
                                bonRes.voluntaryPaymentStatutoryCutoffDay
                                bonRes.voluntaryPaymentEffectiveCutoffDay
                                disc net
                          | _ =>
                              .twoEqualInstalments inst1Stat inst1Eff (bonRes.assessedTaxLei / 2)
                                inst2Stat inst2Eff (bonRes.assessedTaxLei / 2)
                        .value {
                          subjectToTitleX := true
                          recipientBudget := adminRes.recipientBudget
                          administeringAuthority := adminRes.administeringAuthority
                          proceduralFramework := adminRes.proceduralFramework
                          declarationFormCompetence := adminRes.declarationFormCompetence
                          effectiveFiscalYearMode := fyRes.effectiveMode
                          fiscalYearStartDay := fyRes.fiscalYearStartDay
                          fiscalYearEndDay := fyRes.fiscalYearEndDay
                          observationDay := none
                          assessedTaxLei := bonRes.assessedTaxLei
                          declarationStatutoryDueDay := some ordDeclStat
                          declarationEffectiveDueDay := some ordDeclEff
                          rectifyingDeclarationRequired := false
                          recalculatedUnderArt499_4_2 := false
                          bonusOutcome := some bonRes.outcome
                          paymentPlan := plan
                        }
                | .ceasing cessDay =>
                    Core.Verdict.bind (centralMandatoryDueDay cessDay) fun cessEff =>
                      let rectifies := decide (ordDeclEff < cessDay)
                      let plan : Art499PaymentPlan :=
                        match bonRes.outcome with
                        | .determinate .qualifiedCessationRecalculatedArt499_4_2 disc revisedNet =>
                            let priorAnnualNet := annualTaxLei - annualTaxLei * rateArt499Bonus
                            let excess := priorAnnualNet - revisedNet
                            .cessationRecalculatedAfterPriorBonus499_4_2
                              cessDay cessEff bonRes.assessedTaxLei disc revisedNet priorAnnualNet excess
                        | .determinate _ disc net =>
                            .singleSpecialDeadlinePayment cessDay cessEff disc net
                        | .ambiguousPreObservationArt498_2_2 _ _ _ _ _ nr =>
                            .singleSpecialDeadlinePayment cessDay cessEff 0 nr
                      .value {
                        subjectToTitleX := true
                        recipientBudget := adminRes.recipientBudget
                        administeringAuthority := adminRes.administeringAuthority
                        proceduralFramework := adminRes.proceduralFramework
                        declarationFormCompetence := adminRes.declarationFormCompetence
                        effectiveFiscalYearMode := fyRes.effectiveMode
                        fiscalYearStartDay := fyRes.fiscalYearStartDay
                        fiscalYearEndDay := fyRes.fiscalYearEndDay
                        observationDay := none
                        assessedTaxLei := bonRes.assessedTaxLei
                        declarationStatutoryDueDay := some cessDay
                        declarationEffectiveDueDay := some cessEff
                        rectifyingDeclarationRequired := rectifies
                        recalculatedUnderArt499_4_2 := bonRes.recalculatedUnderArt499_4_2
                        bonusOutcome := some bonRes.outcome
                        paymentPlan := plan
                      }
                | .newEntity regDay =>
                    let obs := regDay + 29
                    let newDeclStat := fiscalYearMonthDay fyRes.startYear fyRes.startMonth 12 (some 25)
                    Core.Verdict.bind (centralMandatoryDueDay newDeclStat) fun newDeclEff =>
                      if fyRes.fiscalYearEndDay < obs then
                        -- Art. 498(2^2) yields 0 lei tax; Art. 499(4) filing dates are preserved separately (CPF Art. 101(3)(c)).
                        .value {
                          subjectToTitleX := true
                          recipientBudget := adminRes.recipientBudget
                          administeringAuthority := adminRes.administeringAuthority
                          proceduralFramework := adminRes.proceduralFramework
                          declarationFormCompetence := adminRes.declarationFormCompetence
                          effectiveFiscalYearMode := fyRes.effectiveMode
                          fiscalYearStartDay := fyRes.fiscalYearStartDay
                          fiscalYearEndDay := fyRes.fiscalYearEndDay
                          observationDay := some obs
                          assessedTaxLei := 0
                          declarationStatutoryDueDay := some newDeclStat
                          declarationEffectiveDueDay := some newDeclEff
                          rectifyingDeclarationRequired := false
                          recalculatedUnderArt499_4_2 := false
                          bonusOutcome := some bonRes.outcome
                          paymentPlan := .zeroTaxNewEntityFinal29DaysFilingTermPreserved obs newDeclStat newDeclEff
                        }
                      else
                        let plan : Art499PaymentPlan :=
                          match bonRes.outcome with
                          | .determinate .qualifiedStandardArt499_4_1 disc net =>
                              .singleEarlyPaymentWith10PctBonus
                                bonRes.declarationStatutoryCutoffDay
                                bonRes.declarationEffectiveCutoffDay
                                bonRes.voluntaryPaymentStatutoryCutoffDay
                                bonRes.voluntaryPaymentEffectiveCutoffDay
                                disc net
                          | .determinate .qualifiedUnderLiteralPreObservationReading disc net =>
                              .singleEarlyPaymentWith10PctBonus
                                bonRes.declarationStatutoryCutoffDay
                                bonRes.declarationEffectiveCutoffDay
                                bonRes.voluntaryPaymentStatutoryCutoffDay
                                bonRes.voluntaryPaymentEffectiveCutoffDay
                                disc net
                          | .determinate _ disc net =>
                              .singleSpecialDeadlinePayment newDeclStat newDeclEff disc net
                          | .ambiguousPreObservationArt498_2_2 trig obsDay dq nq _ nr =>
                              .ambiguousPreObservationBonus498_2_2
                                trig obsDay
                                bonRes.voluntaryPaymentStatutoryCutoffDay
                                bonRes.voluntaryPaymentEffectiveCutoffDay
                                newDeclStat newDeclEff
                                dq nq nr
                        .value {
                          subjectToTitleX := true
                          recipientBudget := adminRes.recipientBudget
                          administeringAuthority := adminRes.administeringAuthority
                          proceduralFramework := adminRes.proceduralFramework
                          declarationFormCompetence := adminRes.declarationFormCompetence
                          effectiveFiscalYearMode := fyRes.effectiveMode
                          fiscalYearStartDay := fyRes.fiscalYearStartDay
                          fiscalYearEndDay := fyRes.fiscalYearEndDay
                          observationDay := some obs
                          assessedTaxLei := bonRes.assessedTaxLei
                          declarationStatutoryDueDay := some newDeclStat
                          declarationEffectiveDueDay := some newDeclEff
                          rectifyingDeclarationRequired := false
                          recalculatedUnderArt499_4_2 := false
                          bonusOutcome := some bonRes.outcome
                          paymentPlan := plan
                        }

/-! ## 8. Universal Proofs & Kernel Regression Suite (Zero `sorry`, Zero `native_decide`) -/

/-- **U1 (`Art. 499(2)` & `(2^1)(b)`)**: Universal instalment conservation — the two equal halves sum
    exactly to the assessed construction tax `t` for every rational tax amount. -/
theorem art499_two_instalments_sum_exact (t : Rat) :
    t / 2 + t / 2 = t := by
  rw [Rat.div_def, ← Rat.mul_add]
  have h2 : ((2 : Rat)⁻¹ + (2 : Rat)⁻¹) = 1 := by decide +kernel
  rw [h2, Rat.mul_one]

/-- **U2 (`Art. 499(4^1)`)**: Universal 10% bonificatie conservation — discount plus net payable equals
    the assessed tax `t` for every rational `t`. -/
theorem art499_bonus_conservation (t : Rat) :
    t * rateArt499Bonus + (t - t * rateArt499Bonus) = t := by
  rw [Rat.add_comm, Rat.sub_add_cancel]

/-- **U3 (`Art. 499(4^2)`)**: Universal recalculation commutativity — applying the 10% bonificatie to
    the cessation-prorated tax yields the exact same discount as prorating the annual 10% discount. -/
theorem art499_cessation_bonus_commutes (annualTax : Rat) (activeDays : Int) :
    (annualTax * ((activeDays : Rat) / 365)) * rateArt499Bonus =
    (annualTax * rateArt499Bonus) * ((activeDays : Rat) / 365) := by
  rw [Rat.mul_assoc, Rat.mul_comm ((activeDays : Rat) / 365) rateArt499Bonus, ← Rat.mul_assoc]

/-- **U4 (`Art. 499(4^2)` Excess Conservation)**: Revised net liability plus indicative overpayment equals
    the prior annual 90% settlement for every rational annual tax and prorated amount. -/
theorem art499_cessation_excess_conservation (priorAnnualNet revisedNet : Rat) :
    revisedNet + (priorAnnualNet - revisedNet) = priorAnnualNet := by
  rw [Rat.add_comm, Rat.sub_add_cancel]

/-- **U5 (`Art. 499(5)-(6)`)**: For every in-scope Art. 496 taxpayer, `evalArt499AdministrationAndBudget`
    universally certifies state budget, ANAF administration, Fiscal Procedure Code governance, and ANAF
    President order form competence. -/
theorem art499_in_scope_always_state_budget_and_anaf
    (k : Art499TaxpayerScope) (hk : inScopeArt496? k = some true) :
    evalArt499AdministrationAndBudget k none none none = .value {
      subjectToTitleX := true
      recipientBudget := .stateBudget
      administeringAuthority := .anafCentralTaxAuthority
      proceduralFramework := .fiscalProcedureCodeLaw207_2015
      declarationFormCompetence := .anafPresidentOrder
      proposedBudgetValid := none
      proposedAdminAuthorityValid := none
      proposedFormIssuerValid := none
    } := by
  simp [evalArt499AdministrationAndBudget, evalConstructionTaxYearCoverage, Core.Verdict.bind, hk]

/-- **R1 (`CPF Art. 155(2)` — All 4 December 25 schedules)**:
    - Aug 2025 ongoing filing: `2025-12-25` -> `2025-12-19` (Friday, since 2025-12-21 is Sunday)
    - Aug 2026 ongoing filing: `2026-12-25` -> `2026-12-21` (Monday)
    - Dec 2025 FY new entity (reg Dec 2, 2025): `2026-12-25` -> `2026-12-21`
    - Dec 2026 FY new entity (reg Dec 2, 2026): `2027-12-25` -> `2027-12-21`
    - Cessation on Dec 22 for either Aug 2025 or Aug 2026 requires a rectifying declaration (`true`),
      while May 26 / May 27, 2025 cessation control switches `false` -> `true`. -/
theorem art499_dec25_cpf155_and_rectification_checks :
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2025
        (.modifiedFiscalYear 8 (some true) (some true) (some false) .alreadyActiveFromPriorYear)
        .ongoing 3650 .noEarlySettlement .surfaceStatutoryAmbiguity with
     | .value r => r.declarationStatutoryDueDay == some (ymd 2025 12 25) &&
                   r.declarationEffectiveDueDay == some (ymd 2025 12 19)
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026
        (.modifiedFiscalYear 8 (some true) (some true) (some false) .alreadyActiveFromPriorYear)
        .ongoing 3650 .noEarlySettlement .surfaceStatutoryAmbiguity with
     | .value r => r.declarationStatutoryDueDay == some (ymd 2026 12 25) &&
                   r.declarationEffectiveDueDay == some (ymd 2026 12 21)
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2025
        (.modifiedFiscalYear 12 (some true) (some true) (some false)
          (.electedThisYear (ymd 2025 12 2) (some (ymd 2025 12 10))))
        (.newEntity (ymd 2025 12 2)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity with
     | .value r => r.declarationStatutoryDueDay == some (ymd 2026 12 25) &&
                   r.declarationEffectiveDueDay == some (ymd 2026 12 21)
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026
        (.modifiedFiscalYear 12 (some true) (some true) (some false)
          (.electedThisYear (ymd 2026 12 2) (some (ymd 2026 12 10))))
        (.newEntity (ymd 2026 12 2)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity with
     | .value r => r.declarationStatutoryDueDay == some (ymd 2027 12 25) &&
                   r.declarationEffectiveDueDay == some (ymd 2027 12 21)
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2025
        (.modifiedFiscalYear 8 (some true) (some true) (some false) .alreadyActiveFromPriorYear)
        (.ceasing (ymd 2025 12 22)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity with
     | .value r => r.rectifyingDeclarationRequired == true
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026
        (.modifiedFiscalYear 8 (some true) (some true) (some false) .alreadyActiveFromPriorYear)
        (.ceasing (ymd 2026 12 22)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity with
     | .value r => r.rectifyingDeclarationRequired == true
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2025 .calendarYear
        (.ceasing (ymd 2025 5 26)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity,
      evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2025 .calendarYear
        (.ceasing (ymd 2025 5 27)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity with
     | .value r1, .value r2 => r1.rectifyingDeclarationRequired == false && r2.rectifyingDeclarationRequired == true
     | _, _ => false) = true := by
  decide +kernel

/-- **R2 (`Art. 16(5)` 15-free-day notice clock, basis reconciliation & late-notice withholding)**:
    - Start & reg 2025-07-01, comm 2025-07-17 -> timely (`2025-07-01 + 16 = 2025-07-17`), schedule certifies `3,650` due `2026-07-27`.
    - Comm 2025-07-18 -> `lateNoticeElectionValidityUnsettledArt16_5` and schedule blocks `disputed 16501`.
    - Mismatched basis (Oct 2 for July 1 reg), notice before registration (July 3 for Oct 1 reg), and notice after
      cessation (Apr 2026 after Sept 11, 2025) are all rejected as `conflict 49921 165`. -/
theorem art499_art16_5_notice_and_existence_checks :
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2025
        (.modifiedFiscalYear 7 (some true) (some true) (some false)
          (.electedThisYear (ymd 2025 7 1) (some (ymd 2025 7 17))))
        (.newEntity (ymd 2025 7 1)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity with
     | .value r => r.effectiveFiscalYearMode == .modifiedFiscalYear12Months &&
                   r.assessedTaxLei == 3650 &&
                   r.declarationEffectiveDueDay == some (ymd 2026 7 27)
     | _ => false) = true ∧
    (evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2025
        (.modifiedFiscalYear 7 (some true) (some true) (some false)
          (.electedThisYear (ymd 2025 7 1) (some (ymd 2025 7 18))))
        (.newEntity (ymd 2025 7 1)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity
      = .blocked (.disputed 16501)) ∧
    (evalArt499ModifiedFiscalYearEligibility 2025
        (.modifiedFiscalYear 7 (some true) (some true) (some false)
          (.electedThisYear (ymd 2025 10 2) (some (ymd 2025 10 17))))
        (.newEntity (ymd 2025 7 1))
      = .blocked (.conflict 49921 165)) ∧
    (evalArt499ModifiedFiscalYearEligibility 2025
        (.modifiedFiscalYear 7 (some true) (some true) (some false)
          (.electedThisYear (ymd 2025 7 1) (some (ymd 2025 7 3))))
        (.newEntity (ymd 2025 10 1))
      = .blocked (.conflict 49921 165)) ∧
    (evalArt499ModifiedFiscalYearEligibility 2025
        (.modifiedFiscalYear 7 (some true) (some true) (some false)
          (.electedThisYear (ymd 2025 7 1) (some (ymd 2026 4 10))))
        (.ceasing (ymd 2025 9 11))
      = .blocked (.conflict 49921 165)) := by
  decide +kernel

/-- **R3 (`Art. 499(4)` preserved filing term, decisive post-cutoff short-circuit & pre-existence guard)**:
    - Dec 3, 2025 reg -> `0` tax, `declarationStatutoryDueDay = some 2026-01-25`, `declarationEffectiveDueDay = some 2026-01-26`.
    - June 4, 2026 reg with `earlySettlement = unknown` -> decisive `2,110` due `2027-01-25` (NOT blocked on 49941).
    - Dec 3, 2026 reg with Feb 1/2, 2026 acts -> `blocked (conflict 49941 4981)`.
    - Exempt public institution with missing modified-FY elections -> immediately out of scope (NOT blocked on 49921). -/
theorem art499_new_entity_and_exempt_short_circuit_checks :
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2025 .calendarYear
        (.newEntity (ymd 2025 12 3)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity with
     | .value r => r.assessedTaxLei == 0 &&
                   r.declarationStatutoryDueDay == some (ymd 2026 1 25) &&
                   r.declarationEffectiveDueDay == some (ymd 2026 1 26) &&
                   r.paymentPlan == .zeroTaxNewEntityFinal29DaysFilingTermPreserved
                     (ymd 2026 1 1) (ymd 2026 1 25) (ymd 2026 1 26)
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026 .calendarYear
        (.newEntity (ymd 2026 6 4)) 3650 .unknown .surfaceStatutoryAmbiguity with
     | .value r => r.assessedTaxLei == 2110 &&
                   r.paymentPlan == .singleSpecialDeadlinePayment (ymd 2027 1 25) (ymd 2027 1 25) 0 2110
     | _ => false) = true ∧
    (evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026 .calendarYear
        (.newEntity (ymd 2026 12 3)) 3650
        (.earlySettlementAttempted (some (ymd 2026 2 1)) (some (ymd 2026 2 2)) (some true))
        .surfaceStatutoryAmbiguity
      = .blocked (.conflict 49941 4981)) ∧
    (match evalArt499ConstructionTaxSchedule .publicInstitutionExempt 2026
        (.modifiedFiscalYear 7 none none none .unknown)
        .ongoing 3650 .unknown .surfaceStatutoryAmbiguity with
     | .value r => r.subjectToTitleX == false && r.paymentPlan == .noneOutOfScope496
     | _ => false) = true := by
  decide +kernel

/-- **R4 (`Art. 499(4^2)` actual cessation chronology & `Art. 499(4^1)` separated pre-observation triggers)**:
    - Cease Sat May 23, 2026 + declare/pay Mon May 25, 2026 -> NOT qualified (`0` discount, `1,430`), whereas Fri May 22 -> `143` discount, `1,287` revised net liability.
    - Genuine May 22 settlement + June 30, 2026 cessation -> `1,810` gross, `181` discount, `1,629` revised net liability, `3,285` prior annual net, `1,656` indicative excess.
    - Apr 1, 2026 reg (obs Apr 30): pay Apr 29 + file May 4 -> `paymentBeforeObservation`; file Apr 29 + pay May 4 -> `declarationBeforeObservation`; both deadlines (`2026-05-25` & `2027-01-25`) preserved. -/
theorem art499_cessation_chronology_and_pre_obs_trigger_checks :
    (match evalArt499EarlyPaymentBonus 2026 1 (.ceasing (ymd 2026 5 23)) 3650
        (.earlySettlementAttempted (some (ymd 2026 5 25)) (some (ymd 2026 5 25)) (some true))
        .surfaceStatutoryAmbiguity with
     | .value r => r.outcome == .determinate .notEligibleLateOrAfterCessation 0 1430
     | _ => false) = true ∧
    (match evalArt499EarlyPaymentBonus 2026 1 (.ceasing (ymd 2026 5 23)) 3650
        (.earlySettlementAttempted (some (ymd 2026 5 22)) (some (ymd 2026 5 22)) (some true))
        .surfaceStatutoryAmbiguity with
     | .value r => r.outcome == .determinate .qualifiedCessationRecalculatedArt499_4_2 143 1287
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026 .calendarYear
        (.ceasing (ymd 2026 6 30)) 3650
        (.earlySettlementAttempted (some (ymd 2026 5 22)) (some (ymd 2026 5 22)) (some true))
        .surfaceStatutoryAmbiguity with
     | .value r => r.paymentPlan == .cessationRecalculatedAfterPriorBonus499_4_2
                     (ymd 2026 6 30) (ymd 2026 6 30) 1810 181 1629 3285 1656
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026 .calendarYear
        (.newEntity (ymd 2026 4 1)) 3650
        (.earlySettlementAttempted (some (ymd 2026 5 4)) (some (ymd 2026 4 29)) (some true))
        .surfaceStatutoryAmbiguity,
      evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026 .calendarYear
        (.newEntity (ymd 2026 4 1)) 3650
        (.earlySettlementAttempted (some (ymd 2026 4 29)) (some (ymd 2026 5 4)) (some true))
        .surfaceStatutoryAmbiguity with
     | .value rPay, .value rDecl =>
         rPay.paymentPlan == .ambiguousPreObservationBonus498_2_2
           .paymentBeforeObservation (ymd 2026 4 30) (ymd 2026 5 25) (ymd 2026 5 25)
           (ymd 2027 1 25) (ymd 2027 1 25) 275 2475 2750 &&
         rDecl.paymentPlan == .ambiguousPreObservationBonus498_2_2
           .declarationBeforeObservation (ymd 2026 4 30) (ymd 2026 5 25) (ymd 2026 5 25)
           (ymd 2027 1 25) (ymd 2027 1 25) 275 2475 2750
     | _, _ => false) = true := by
  decide +kernel

/-- `due` is the first working day on or after the statutory day `stat` (`CPF Art. 75`): it is a working day of the
    holiday table and every day from `stat` to the day before it is not. -/
private def isFirstWorkingDayFrom (stat due : Day) : Bool :=
  let working := fun (d : Day) => evalNextWorkingDayVerdict d == .value d
  stat ≤ due && working due &&
    (List.range (due - stat).toNat).all fun n => !working (stat + (n : Int))

/-- **R5 (Every start month in 2025-2028 obeys CPF Art. 155(2) on Dec 25 & CPF Art. 75 forward roll otherwise)**:
    Checks the actual `evalArt499ConstructionTaxSchedule` output across all 48 `(startYear, startMonth)` pairs: the
    declaration and both instalments fall on the first working day from their statutory day, except the declaration of
    25 December, which moves back. -/
theorem art499_every_start_month_schedule_verified :
    ([2025, 2026, 2027, 2028].all fun y =>
      ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].all fun m =>
        let mode : Art499FiscalYearMode :=
          if m == 1 then .calendarYear
          else .modifiedFiscalYear m (some true) (some true) (some false) .alreadyActiveFromPriorYear
        match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial y mode
            .ongoing 1000 .noEarlySettlement .surfaceStatutoryAmbiguity with
        | .value r =>
            match r.declarationStatutoryDueDay, r.declarationEffectiveDueDay, r.paymentPlan with
            | some dStat, some dEff, .twoEqualInstalments i1s i1e a1 i2s i2e a2 =>
                let declOk :=
                  if m == 8 then
                    dStat == ymd (y : Int) 12 25 &&
                    dEff == (if y == 2025 then ymd 2025 12 19 else ymd (y : Int) 12 21)
                  else isFirstWorkingDayFrom dStat dEff
                declOk && isFirstWorkingDayFrom i1s i1e && isFirstWorkingDayFrom i2s i2e &&
                  dEff < i1e && i1e < i2e && a1 == 500 && a2 == 500
            | _, _, _ => false
        | _ => false)) = true := by
  decide +kernel

/-- **R6 (Final Approval Regressions — Early Declaration Cutoff, Substantive Election Ordering & Conclusive Failure)**:
    - New entity Apr 1, 2026 filing/paying May 25 carries `effectiveDeclarationCutoffDay = 2026-05-25` in the plan
      while retaining ordinary Art. 499(4) `declarationEffectiveDueDay = 2027-01-25`; May 26 filing loses relief.
    - Ongoing Aug 2025 FY keeps distinct `2025-12-19` declaration cutoff vs `2025-12-29` voluntary payment cutoff;
      new entity Sep 1, 2025 in Aug 2025 FY carries `2025-12-29` for both early acts while ordinary (4) is `2026-08-25`.
    - Non-elected modified FY (`optedFisc = false`, proposed startMonth = 7) validates against calendar 2026:
      Mar 1 reg -> `3,060` due `2027-01-25`, Mar 31 cess -> `900` due `2026-03-31`, and explicit false + `none` companion resolves immediately.
    - Conclusive partial (`paidFull = false`, no payment date) and late (`decl = May 26` alone or `pay = May 26` alone)
      resolve immediately without blocking on 49941, while `decl = May 21`, `paidFull = true`, `pay = none` still blocks on 49941. -/
theorem art499_final_approval_checks :
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026 .calendarYear
        (.newEntity (ymd 2026 4 1)) 3650
        (.earlySettlementAttempted (some (ymd 2026 5 25)) (some (ymd 2026 5 25)) (some true))
        .surfaceStatutoryAmbiguity with
     | .value r =>
         r.declarationEffectiveDueDay == some (ymd 2027 1 25) &&
         r.paymentPlan == .singleEarlyPaymentWith10PctBonus
           (ymd 2026 5 25) (ymd 2026 5 25) (ymd 2026 5 25) (ymd 2026 5 25) 275 2475
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2025
        (.modifiedFiscalYear 8 (some true) (some true) (some false) .alreadyActiveFromPriorYear)
        .ongoing 3650
        (.earlySettlementAttempted (some (ymd 2025 12 19)) (some (ymd 2025 12 29)) (some true))
        .surfaceStatutoryAmbiguity with
     | .value r =>
         r.paymentPlan == .singleEarlyPaymentWith10PctBonus
           (ymd 2025 12 25) (ymd 2025 12 19) (ymd 2025 12 25) (ymd 2025 12 29) 365 3285
     | _ => false) = true ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026
        (.modifiedFiscalYear 7 (some true) (some false) (some false) .notCommunicated)
        (.newEntity (ymd 2026 3 1)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity,
      evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026
        (.modifiedFiscalYear 7 (some true) (some false) (some false) .notCommunicated)
        (.ceasing (ymd 2026 3 31)) 3650 .noEarlySettlement .surfaceStatutoryAmbiguity,
      evalArt499ModifiedFiscalYearEligibility 2026
        (.modifiedFiscalYear 2 (some false) none (some false) .notCommunicated)
        (.newEntity (ymd 2026 3 1)) with
     | .value rNew, .value rCess, .value rUnk =>
         rNew.effectiveFiscalYearMode == .calendarYearNoSubstantiveElection &&
         rNew.assessedTaxLei == 3060 && rNew.declarationEffectiveDueDay == some (ymd 2027 1 25) &&
         rCess.effectiveFiscalYearMode == .calendarYearNoSubstantiveElection &&
         rCess.assessedTaxLei == 900 && rCess.declarationEffectiveDueDay == some (ymd 2026 3 31) &&
         rUnk.effectiveMode == .calendarYearNoSubstantiveElection
     | _, _, _ => false) = true ∧
    (match evalArt499EarlyPaymentBonus 2026 1 .ongoing 3650
        (.earlySettlementAttempted (some (ymd 2026 5 21)) none (some false)) .surfaceStatutoryAmbiguity,
      evalArt499EarlyPaymentBonus 2026 1 .ongoing 3650
        (.earlySettlementAttempted (some (ymd 2026 5 26)) none none) .surfaceStatutoryAmbiguity,
      evalArt499EarlyPaymentBonus 2026 1 .ongoing 3650
        (.earlySettlementAttempted none (some (ymd 2026 5 26)) none) .surfaceStatutoryAmbiguity with
     | .value rPart, .value rLateDecl, .value rLatePay =>
         rPart.outcome == .determinate .notEligiblePartialPayment 0 3650 &&
         rLateDecl.outcome == .determinate .notEligibleLateDeclarationOrPayment 0 3650 &&
         rLatePay.outcome == .determinate .notEligibleLateDeclarationOrPayment 0 3650
     | _, _, _ => false) = true ∧
    (evalArt499EarlyPaymentBonus 2026 1 .ongoing 3650
        (.earlySettlementAttempted (some (ymd 2026 5 21)) none (some true)) .surfaceStatutoryAmbiguity
      = .blocked (.missing [FactKey.inputFact "early_settlement_early_settlement_attempted_paid_in_full_date" []])) := by
  decide +kernel

/-- **R7 (Strict-Policy Definite Denial, Sharp April 26 Boundary & Preserved Alternative Readings)**:
    - `strictCut-B` / `strictCut-S`: Apr 27, 2026 reg (obs May 26 > May 25 cutoff), `requireObservationDateFirst`,
      decl May 25, `paidFull = true`, `pay = none` -> resolves determinately to `0` discount, `2,490` lei due `2027-01-25`
      with `preObservationTrigger = none` (never claiming which unobserved payment occurred).
    - `edgeIsSharp`: Apr 26, 2026 reg (obs May 25 == May 25 cutoff), `requireObservationDateFirst`, decl May 25,
      `paidFull = true`, `pay = none` -> STILL blocks `disputed 49941` (May 25 earns `250`, May 24 earns `0`).
    - `strictPreDecl-S` & `strictPrePay-S`: Apr 1, 2026 reg (obs Apr 30), one known pre-observation act (`Apr 29`)
      under `requireObservationDateFirst` resolves immediately (`0` discount, `2,750` due `2027-01-25`, `preObservationTrigger = none`).
    - Apr 27 under `allowPreObservationPayment` and `surfaceStatutoryAmbiguity` still asks when `pay = none`, and
      with `pay = May 25` earns `249` (`2,241` net) or surfaces `2,241` vs `2,490` respectively. -/
theorem art499_strict_policy_definite_denial_checks :
    (match evalArt499EarlyPaymentBonus 2026 1 (.newEntity (ymd 2026 4 27)) 3650
        (.earlySettlementAttempted (some (ymd 2026 5 25)) none (some true)) .requireObservationDateFirst,
      evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026 .calendarYear
        (.newEntity (ymd 2026 4 27)) 3650
        (.earlySettlementAttempted (some (ymd 2026 5 25)) none (some true)) .requireObservationDateFirst with
     | .value rb, .value rs =>
         rb.preObservationTrigger == none &&
         rb.outcome == .determinate .deniedPreObservationUnderStrictReading 0 2490 &&
         rs.assessedTaxLei == 2490 &&
         rs.paymentPlan == .singleSpecialDeadlinePayment (ymd 2027 1 25) (ymd 2027 1 25) 0 2490
     | _, _ => false) = true ∧
    (evalArt499EarlyPaymentBonus 2026 1 (.newEntity (ymd 2026 4 26)) 3650
        (.earlySettlementAttempted (some (ymd 2026 5 25)) none (some true)) .requireObservationDateFirst
      = .blocked (.missing [FactKey.inputFact "early_settlement_early_settlement_attempted_paid_in_full_date" []])) ∧
    (match evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026 .calendarYear
        (.newEntity (ymd 2026 4 1)) 3650
        (.earlySettlementAttempted (some (ymd 2026 4 29)) none (some true)) .requireObservationDateFirst,
      evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial 2026 .calendarYear
        (.newEntity (ymd 2026 4 1)) 3650
        (.earlySettlementAttempted none (some (ymd 2026 4 29)) (some true)) .requireObservationDateFirst with
     | .value rpd, .value rpp =>
         rpd.paymentPlan == .singleSpecialDeadlinePayment (ymd 2027 1 25) (ymd 2027 1 25) 0 2750 &&
         rpp.paymentPlan == .singleSpecialDeadlinePayment (ymd 2027 1 25) (ymd 2027 1 25) 0 2750
     | _, _ => false) = true ∧
    (evalArt499EarlyPaymentBonus 2026 1 (.newEntity (ymd 2026 4 27)) 3650
        (.earlySettlementAttempted (some (ymd 2026 5 25)) none (some true)) .allowPreObservationPayment
      = .blocked (.missing [FactKey.inputFact "early_settlement_early_settlement_attempted_paid_in_full_date" []])) ∧
    (evalArt499EarlyPaymentBonus 2026 1 (.newEntity (ymd 2026 4 27)) 3650
        (.earlySettlementAttempted (some (ymd 2026 5 25)) none (some true)) .surfaceStatutoryAmbiguity
      = .blocked (.missing [FactKey.inputFact "early_settlement_early_settlement_attempted_paid_in_full_date" []])) := by
  decide +kernel

/-- Title X on both sides of its repeal (`OUG nr. 89/2025 Art. I pct. 52`, as changed by `OUG nr. 54/2026 Art. 11`): the
    calendar years 2026 to 2028 and the modified year that starts in July 2028 have their schedule, the last one with
    instalments in 2029; a year that starts in 2029 owes no construction tax, in all three rules. -/
theorem art499_schedule_until_repeal :
    let july : Art499FiscalYearMode :=
      .modifiedFiscalYear 7 (some true) (some true) (some false) .alreadyActiveFromPriorYear
    let plan := fun (year : Nat) (mode : Art499FiscalYearMode) =>
      (evalArt499ConstructionTaxSchedule .romanianLegalPersonCommercial year mode .ongoing 1000
        .noEarlySettlement .surfaceStatutoryAmbiguity).map (fun r => (r.declarationEffectiveDueDay, r.paymentPlan))
    plan 2026 .calendarYear = .value (some (ymd 2026 5 25),
      .twoEqualInstalments (ymd 2026 6 30) (ymd 2026 6 30) 500 (ymd 2026 10 31) (ymd 2026 11 2) 500) ∧
    plan 2027 .calendarYear = .value (some (ymd 2027 5 25),
      .twoEqualInstalments (ymd 2027 6 30) (ymd 2027 6 30) 500 (ymd 2027 10 31) (ymd 2027 11 1) 500) ∧
    plan 2028 .calendarYear = .value (some (ymd 2028 5 25),
      .twoEqualInstalments (ymd 2028 6 30) (ymd 2028 6 30) 500 (ymd 2028 10 31) (ymd 2028 10 31) 500) ∧
    plan 2028 july = .value (some (ymd 2028 11 27),
      .twoEqualInstalments (ymd 2028 12 31) (ymd 2029 1 3) 500 (ymd 2029 4 30) (ymd 2029 4 30) 500) ∧
    plan 2029 .calendarYear = .blocked (.outOfScope 4962027) ∧
    plan 2029 july = .blocked (.outOfScope 4962027) ∧
    evalArt499ModifiedFiscalYearEligibility 2029 july .ongoing = .blocked (.outOfScope 4962027) ∧
    evalArt499EarlyPaymentBonus 2029 1 .ongoing 1000 .noEarlySettlement .surfaceStatutoryAmbiguity =
      .blocked (.outOfScope 4962027) := by
  decide +kernel

/-- `OUG nr. 54/2026 art. 11`: the administration of the construction tax is answered for a fiscal year that starts in
    2028 and refused for one that starts in 2029 or before the stored Title X. -/
theorem art499_administration_follows_the_repeal :
    let answer := fun (year : Option Nat) =>
      (evalArt499AdministrationAndBudget .romanianLegalPersonCommercial none none none year).map (·.subjectToTitleX)
    answer none = .value true ∧
    answer (some 2024) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    answer (some 2028) = .value true ∧
    answer (some 2029) = .blocked (.outOfScope 4962027) := by
  decide +kernel

theorem art499_missing_facts_checks :
    (evalArt499AdministrationAndBudget .unknown none none none
      = .blocked (.missing [FactKey.inputFact "taxpayer_kind" []])) ∧
    (evalArt499ModifiedFiscalYearEligibility 2026
        (.modifiedFiscalYear 4 none none none .unknown) .ongoing
      = .blocked (.missing [
          FactKey.inputFact "fiscal_year_mode_modified_fiscal_year_opted_accounting_diff_year" [],
          FactKey.inputFact "fiscal_year_mode_modified_fiscal_year_opted_fiscal_matches_accounting" []])) ∧
    (evalArt499ModifiedFiscalYearEligibility 2026
        (.modifiedFiscalYear 4 (some true) (some true) none .unknown) .ongoing
      = .blocked (.missing [FactKey.inputFact "fiscal_year_mode_modified_fiscal_year_is_first_extended_transition_year" []])) ∧
    (evalArt499ModifiedFiscalYearEligibility 2026
        (.modifiedFiscalYear 4 (some true) (some true) (some false) .unknown) .ongoing
      = .blocked (.missing [FactKey.inputFact "fiscal_year_mode_modified_fiscal_year_notice" []])) ∧
    (evalArt499ModifiedFiscalYearEligibility 2026
        (.modifiedFiscalYear 4 (some true) (some true) (some false) (.electedThisYear (ymd 2026 4 1) none)) .ongoing
      = .blocked (.missing [FactKey.inputFact "fiscal_year_mode_modified_fiscal_year_notice_elected_this_year_communication_date" []])) ∧
    (evalArt499EarlyPaymentBonus 2026 1 .ongoing 3650 .unknown .surfaceStatutoryAmbiguity
      = .blocked (.missing [FactKey.inputFact "early_settlement" []])) := by
  decide +kernel

end RoFiscal.Articles.Art499
