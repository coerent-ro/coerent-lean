-- ABOUTME: Audited Gold formalization of Fiscal Code Article 76 (Titlul IV — Venituri din salarii si asimilate salariilor).
-- ABOUTME: Covers Art. 76(1)-(5) qualification/exemptions/imputation, (2)(k)-(n)&(4)(h)-(l)&(6)-(7) travel, (4^1)-(4^2) order, and (8)-(14) month attribution.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.List
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Parameters.Payroll
import RoFiscal.Articles.Art135_150_Cas
import RoFiscal.Articles.Art77
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Calculations.Payslip

open RoFiscal.Core

/-!
## Art. 76-Owned Fringe Types, Sub-Cap Evaluators, and Shared Payroll Primitives

Kept in `namespace RoFiscal.Calculations.Payslip` so public catalog signatures, wire type names, and
`terms.json` entries keep their stable qualified identifiers while `Art76` owns the rules.
-/

/-- Last calendar day of the civil month containing `d` (for `OUG 8/2026 Art. 10(11)` chronology checks). -/
def endOfCalendarMonth (d : Day) : Day :=
  let (y, m, _) := Core.dayToYmd d
  ymd y m (daysInMonth y m)

/-- Exact conversion of EUR (in euro-cents, `EUR * 100`) to RON bani at a 4-decimal BNR rate (`ron4`). -/
def eurCentsToRonBaniRat (eurCents bnrEurRon4 : Nat) : Rat :=
  ((eurCents * bnrEurRon4 : Nat) : Rat) / 10000

/-- Statutory date anchors owned by Art. 76 coverage and CEI-D start (`Legea 202/2026 Art. 18, 20`). -/
def dayCoverageStart : Day := ymd 2025 1 1
def dayCeiStart : Day := ymd 2027 1 1

/-- `OUG 8/2026 Art. 10(8),(10),(11)`: 1 March 2026 start date for occupational pension, PEPP, and Art. 96^1 deductions. -/
def dayOccupationalPensionStart : Day := ymd 2026 3 1

def benefits33CapRate : Rate := { num := 33, den := 100, den_pos := by omega }

def scopeIdDuplicateBenefitKind : Nat := 76040200
def scopeIdInvalidAnnualLedger : Nat := 78020001
def scopeIdInvalidExchangeRate : Nat := 78020002
def scopeIdInvalidMonth : Nat := 80010000
def scopeIdCeiBeforeStart : Nat := 2022026
def scopeIdCeiPaidInAnotherMonth : Nat := 76130100

def factKeyHousingConditions : FactKey := .transitionalAct 76040103
def factKeyEarlyEducationDeclaration : FactKey := .transitionalAct 76040109
def factKeyAnnualEurPriorLedger : FactKey := .transitionalAct 78020010
def factKeyAnnualEurDocumentation : FactKey := .transitionalAct 78020011
def factKeyPublicPerDiem : FactKey := .transitionalAct 76040101
def factKeyAnnualAvgGrossSalary : FactKey := .transitionalAct 76040104
def factKeyOug8PaymentDay : FactKey := .transitionalAct 820261010
def factKeyCeiEmployerTerms : FactKey := .transitionalAct 76040111
def factKeyCeiHolderMayContribute : FactKey := .transitionalAct 2020502
def factKeyCeiEmployerPaymentDay : FactKey := .transitionalAct 76130101

/-- Why a payroll month has no result when the wage tables hold no wage for it: the month is before the
    first day the stored minimum wage acts cover. It is the blocker `Schedule.eval` gives for the wage
    itself (`evalMinimumWage_general_eq_eval`). The sector wage tables start on the same day. -/
def beforeWageCoverage : Blocker :=
  RoFiscal.Articles.Art135_150_Cas.beforeWageCoverage

/-- The same for a day before the first stored meal voucher value. -/
def beforeMealVoucherCoverage : Blocker :=
  .beforeCoverage RoFiscal.Parameters.Payroll.mealVoucherMaximumValue.earliest.first

/-- A dated payroll amount in bani on a day, or `none` before its table starts. The last value of a
    table stays in force until a later act changes it. -/
def scheduledBani (schedule : Schedule Nat) (d : Day) : Option Nat :=
  match schedule.on d with
  | .inForce amount _ => some amount
  | _ => none

/-- General national gross minimum wage in bani on a day, read from its dated schedule. -/
def generalMinimumWageBani (d : Day) : Option Nat :=
  scheduledBani RoFiscal.Parameters.Payroll.minimumGrossWage d

/-- Lowest active national minimum wage in force during the month (`Art. 77(3)`, `Art. 76(4^1) lit. c)`, `Art. 135^1(2)`). -/
def lowestActiveMinimumWageBani (d : Day) : Option Nat :=
  generalMinimumWageBani d

/-- Statutory maximum nominal value of one meal voucher (in bani) on day `d`, read from its dated
    schedule. The `45 lei` of `Legea 165/2018 Art. 14` stays in force until an indexation order changes it. -/
def mealVoucherMaxNominalBani (d : Day) : Option Nat :=
  scheduledBani RoFiscal.Parameters.Payroll.mealVoucherMaximumValue d

/-- Evidence-backed annual EUR claim (`DIV-11`: zero silent `0` prior-YTD or `true` documentation defaults!). -/
structure AnnualEurClaim where
  paidBani : Nat
  /-- EUR already exempted/deducted in this calendar year (in euro-cents, `EUR * 100`), incl. prior employers. -/
  priorUsedEurCents : Option Nat
  /-- Supporting documents verified per statute (`pe baza documentelor justificative`). -/
  qualifyingDocumentation : Option Bool
deriving DecidableEq, Repr

/-- Catalog-key mapping for `evalFringeItemWith` so `fringe_item`, `art76_fringe_order_and_cap`, and
    `payslip` each emit their own exact public `snake_case` input keys and row indices. -/
structure FringeFactKeys where
  bnrKey : FactKey
  mobilityPerDiem : List Nat → FactKey
  lodgingConditions : List Nat → FactKey
  tourismAvgSalary : List Nat → FactKey
  voluntaryPensionDocs : List Nat → FactKey
  voluntaryPensionPrior : List Nat → FactKey
  occupationalPensionPayDay : List Nat → FactKey
  occupationalPensionDocs : List Nat → FactKey
  occupationalPensionPrior : List Nat → FactKey
  medicalDocs : List Nat → FactKey
  medicalPrior : List Nat → FactKey
  sportDocs : List Nat → FactKey
  sportPrior : List Nat → FactKey
  earlyEduDeclaration : List Nat → FactKey
  ceiPayDay : List Nat → FactKey
  ceiHolderMay : List Nat → FactKey
  ceiTerms : List Nat → FactKey

/-- Default key set for the standalone `fringe_item` calculation (`a_*`, `bnr_eur_ron4`). -/
def fringeKeysForSingleItem : FringeFactKeys := {
  bnrKey := .inputFact "bnr_eur_ron4" []
  mobilityPerDiem := .inputFact "a_mobility_public_per_diem_lei"
  lodgingConditions := .inputFact "a_lodging_conditions_met"
  tourismAvgSalary := .inputFact "a_tourism_annual_avg_gross_salary_lei"
  voluntaryPensionDocs := .inputFact "a_voluntary_pension_claim_qualifying_documentation"
  voluntaryPensionPrior := .inputFact "a_voluntary_pension_claim_prior_used_eur"
  occupationalPensionPayDay := .inputFact "a_occupational_pension_claim_payment_date"
  occupationalPensionDocs := .inputFact "a_occupational_pension_claim_qualifying_documentation"
  occupationalPensionPrior := .inputFact "a_occupational_pension_claim_prior_used_eur"
  medicalDocs := .inputFact "a_medical_claim_qualifying_documentation"
  medicalPrior := .inputFact "a_medical_claim_prior_used_eur"
  sportDocs := .inputFact "a_sport_claim_qualifying_documentation"
  sportPrior := .inputFact "a_sport_claim_prior_used_eur"
  earlyEduDeclaration := .inputFact "a_early_education_children_documented_single_parent_and_employer"
  ceiPayDay := .inputFact "a_cei_deductible_account_payment_date"
  ceiHolderMay := .inputFact "a_cei_deductible_account_holder_may_contribute"
  ceiTerms := .inputFact "a_cei_deductible_account_conditions_met"
}

/-- Key set for `art76_fringe_order_and_cap` (`ordered_items_*`, `bnr_eur_ron4`), with `[outerIdx]` and
    `[outerIdx, innerIdx]` for nested `early_education_children`. -/
def fringeKeysForOrderedItems : FringeFactKeys := {
  bnrKey := .inputFact "bnr_eur_ron4" []
  mobilityPerDiem := .inputFact "ordered_items_mobility_public_per_diem_lei"
  lodgingConditions := .inputFact "ordered_items_lodging_conditions_met"
  tourismAvgSalary := .inputFact "ordered_items_tourism_annual_avg_gross_salary_lei"
  voluntaryPensionDocs := .inputFact "ordered_items_voluntary_pension_claim_qualifying_documentation"
  voluntaryPensionPrior := .inputFact "ordered_items_voluntary_pension_claim_prior_used_eur"
  occupationalPensionPayDay := .inputFact "ordered_items_occupational_pension_claim_payment_date"
  occupationalPensionDocs := .inputFact "ordered_items_occupational_pension_claim_qualifying_documentation"
  occupationalPensionPrior := .inputFact "ordered_items_occupational_pension_claim_prior_used_eur"
  medicalDocs := .inputFact "ordered_items_medical_claim_qualifying_documentation"
  medicalPrior := .inputFact "ordered_items_medical_claim_prior_used_eur"
  sportDocs := .inputFact "ordered_items_sport_claim_qualifying_documentation"
  sportPrior := .inputFact "ordered_items_sport_claim_prior_used_eur"
  earlyEduDeclaration := .inputFact "ordered_items_early_education_children_documented_single_parent_and_employer"
  ceiPayDay := .inputFact "ordered_items_cei_deductible_account_payment_date"
  ceiHolderMay := .inputFact "ordered_items_cei_deductible_account_holder_may_contribute"
  ceiTerms := .inputFact "ordered_items_cei_deductible_account_conditions_met"
}

/-- Legacy key set preserving `factKey*` values for internal callers that remap or assert them. -/
def fringeKeysLegacy : FringeFactKeys := {
  bnrKey := .bnrFixingCloseFiscalYear
  mobilityPerDiem := fun _ => factKeyPublicPerDiem
  lodgingConditions := fun _ => factKeyHousingConditions
  tourismAvgSalary := fun _ => factKeyAnnualAvgGrossSalary
  voluntaryPensionDocs := fun _ => factKeyAnnualEurDocumentation
  voluntaryPensionPrior := fun _ => factKeyAnnualEurPriorLedger
  occupationalPensionPayDay := fun _ => factKeyOug8PaymentDay
  occupationalPensionDocs := fun _ => factKeyAnnualEurDocumentation
  occupationalPensionPrior := fun _ => factKeyAnnualEurPriorLedger
  medicalDocs := fun _ => factKeyAnnualEurDocumentation
  medicalPrior := fun _ => factKeyAnnualEurPriorLedger
  sportDocs := fun _ => factKeyAnnualEurDocumentation
  sportPrior := fun _ => factKeyAnnualEurPriorLedger
  earlyEduDeclaration := fun _ => factKeyEarlyEducationDeclaration
  ceiPayDay := fun _ => factKeyCeiEmployerPaymentDay
  ceiHolderMay := fun _ => factKeyCeiHolderMayContribute
  ceiTerms := fun _ => factKeyCeiEmployerTerms
}

/-- Evaluate exact admissible RON bani for an annual EUR sub-cap (`400 EUR` or `100 EUR`) using caller-provided keys. -/
def evalAnnualEurAllowanceWith
    (docKey priorKey bnrKey : FactKey)
    (limitEurWhole : Nat)
    (bnrEurRon4 : Option Nat)
    (claim : AnnualEurClaim) : Verdict Rat :=
  if claim.paidBani == 0 then .value 0
  else
    match claim.qualifyingDocumentation with
    | none => .blocked (.missing [docKey])
    | some false => .value 0
    | some true =>
        match claim.priorUsedEurCents with
        | none => .blocked (.missing [priorKey])
        | some priorCents =>
            let limitCents := limitEurWhole * 100
            if priorCents > limitCents then
              .blocked (.outOfScope scopeIdInvalidAnnualLedger)
            else
              match bnrEurRon4 with
              | none => .blocked (.missing [bnrKey])
              | some 0 => .blocked (.outOfScope scopeIdInvalidExchangeRate)
              | some ron4 =>
                  let remRonBani := eurCentsToRonBaniRat (limitCents - priorCents) ron4
                  .value (RatUtil.minRat (claim.paidBani : Rat) remRonBani)

/-- Evaluate exact admissible RON bani for an annual EUR sub-cap (`400 EUR` or `100 EUR`).
    Short-circuits to `0` when `paidBani = 0`; blocks on missing prior ledger, missing documentation, or missing/zero BNR FX! -/
def evalAnnualEurAllowance
    (limitEurWhole : Nat)
    (bnrEurRon4 : Option Nat)
    (claim : AnnualEurClaim) : Verdict Rat :=
  evalAnnualEurAllowanceWith factKeyAnnualEurDocumentation factKeyAnnualEurPriorLedger .bnrFixingCloseFiscalYear
    limitEurWhole bnrEurRon4 claim

/-- Evidence-backed annual EUR claim subject to `OUG 8/2026 Art. 10(8)` & `Art. 10(10)` payment-date gate
    (occupational pensions `Art. 76(4^1) lit. e^1)`, `Art. 78(2)(a)(iii^1)` & PEPP `Art. 78(2)(a)(iii^2)`):
    requires BOTH `incomeMonthDay ≥ 2026-03-01` AND `paymentDay ≥ 2026-03-01`; `paymentDay = none` blocks! -/
structure Oug8PensionClaim where
  paidBani : Nat
  priorUsedEurCents : Option Nat
  qualifyingDocumentation : Option Bool
  paymentDay : Option Day := none
deriving DecidableEq, Repr

/-- Evaluate exact admissible RON bani for an `OUG 8/2026` occupational pension or PEPP `400 EUR/yr` claim
    with caller-provided missing-evidence keys. -/
def evalOug8PensionAllowanceWith
    (payDayKey docKey priorKey bnrKey : FactKey)
    (incomeMonthDay : Day)
    (bnrEurRon4 : Option Nat)
    (c : Oug8PensionClaim) : Verdict Rat :=
  if c.paidBani == 0 then .value 0
  else if incomeMonthDay < dayOccupationalPensionStart then .value 0
  else
    match c.paymentDay with
    | none => .blocked (.missing [payDayKey])
    | some payDay =>
        if payDay > endOfCalendarMonth incomeMonthDay then .blocked (.conflict 7802 8010)
        else if payDay < dayOccupationalPensionStart then .value 0
        else
          evalAnnualEurAllowanceWith docKey priorKey bnrKey 400 bnrEurRon4
            { paidBani := c.paidBani
              priorUsedEurCents := c.priorUsedEurCents
              qualifyingDocumentation := c.qualifyingDocumentation }

/-- Evaluate exact admissible RON bani for an `OUG 8/2026` occupational pension or PEPP `400 EUR/yr` claim.
    Short-circuits to `0` when `paidBani = 0`, `incomeMonthDay < 2026-03-01`, or `paymentDay < 2026-03-01`;
    blocks on `factKeyOug8PaymentDay` when `paymentDay = none` on a positive March 2026+ claim! -/
def evalOug8PensionAllowance
    (incomeMonthDay : Day)
    (bnrEurRon4 : Option Nat)
    (c : Oug8PensionClaim) : Verdict Rat :=
  evalOug8PensionAllowanceWith factKeyOug8PaymentDay factKeyAnnualEurDocumentation factKeyAnnualEurPriorLedger
    .bnrFixingCloseFiscalYear incomeMonthDay bnrEurRon4 c

/-- Per-child early education claim (`Art. 76(4^1) lit. i)`, `DIV-13`). -/
structure EarlyEducationClaim where
  childId : Nat
  paidBani : Nat
  employerLimitBani : Nat
  documentedSingleParentAndEmployer : Option Bool
deriving DecidableEq, Repr

/-- The calendar year and month of a day. -/
private def yearMonthOf (d : Day) : Int × Nat :=
  ((Core.dayToYmd d).1, (Core.dayToYmd d).2.1)

/-- The month a CEI-D contribution counts in: the month it was paid. `Art. 76(13^1)` says so for the
    employer's contribution and `Art. 78(2) lit. a) pct. (vii)` for the employee's. CEI accounts start
    on `2027-01-01` (`Legea 202/2026 Art. 18, 20`), so an earlier payment has no such month. -/
def evalCeiContributionMonth (paymentDay : Day) : Verdict (Int × Nat) :=
  if paymentDay < dayCeiStart then .blocked (.outOfScope scopeIdCeiBeforeStart)
  else .value (yearMonthOf paymentDay)

/-- A CEI-D contribution stated on the payslip of an income month must have been paid in that month.
    A contribution paid in another month belongs on that month's payslip, and one with no payment day
    is not computed. `paymentDayKey` names the missing day of the employer's or the employee's contribution.
    Both callers refuse an income month before `2027-01-01` before they ask for the payment day. -/
def evalCeiPaidInIncomeMonth (incomeMonthDay : Day) (paymentDayKey : FactKey) (paymentDay : Option Day) :
    Verdict Unit :=
  match paymentDay with
  | none => .blocked (.missing [paymentDayKey])
  | some day =>
      Core.Verdict.bind (evalCeiContributionMonth day) fun paidIn =>
        if paidIn = yearMonthOf incomeMonthDay then .value ()
        else .blocked (.outOfScope scopeIdCeiPaidInAnotherMonth)

/-- Employer-ordered `Art. 76(4^1)` benefit categories (`DIV-12`, `DIV-13`, `DIV-14` + explicit repealed `teleworkIndemnity`). -/
inductive FringeBenefitKind where
  | mobility
  | meals
  | lodging
  | tourism
  | voluntaryPension
  | occupationalPension
  | medical
  | telework         -- lit. g) REPEALED (`abrogată`) in 2025-2026 -> 0 exempt!
  | sport
  | earlyEducation
  | preferentialInterest
  | ceiDeductibleAccount
deriving DecidableEq, Repr

inductive FringeBenefitItem where
  | mobility (paidBani : Nat) (mobilityDays : Nat) (publicPerDiemBani : Option Nat := none)
  | meals (eligibleDailyCostsBani : List Nat) (ineligibleDaysCostBani : Nat)
  | lodging (paidBani : Nat) (conditionsMet : Option Bool)
  | tourism (paidBani : Nat) (priorYtdBani : Nat) (annualAvgGrossSalaryBani : Option Nat := none)
  | voluntaryPension (claim : AnnualEurClaim)
  | occupationalPension (claim : Oug8PensionClaim)  -- active ONLY for income & payment >= 2026-03-01 (OUG 8/2026 Art. 10(8),(10))
  | medical (claim : AnnualEurClaim)
  | telework (paidBani : Nat)                       -- REPEALED -> 0 admissible
  | sport (claim : AnnualEurClaim)
  | earlyEducation (children : List EarlyEducationClaim)
  | preferentialInterest (differenceBani : Nat)
  /-- `Art. 76(4^1) lit. k)`: employer contributions to CEI-D accounts, paid at the base function under the
      employment contract or the internal regulation, while the employee may still contribute
      (`Legea 202/2026 Art. 5(2)`: no pension rights opened and under 65). Starts on `2027-01-01`.
      `Art. 76(13^1)`: the contribution is income of the month of `paymentDay`. -/
  | ceiDeductibleAccount (paidBani : Nat) (paymentDay : Option Day) (conditionsMet : Option Bool)
      (holderMayContribute : Option Bool)
deriving DecidableEq, Repr

def FringeBenefitItem.kind : FringeBenefitItem → FringeBenefitKind
  | .mobility .. => .mobility
  | .meals .. => .meals
  | .lodging .. => .lodging
  | .tourism .. => .tourism
  | .voluntaryPension .. => .voluntaryPension
  | .occupationalPension .. => .occupationalPension
  | .medical .. => .medical
  | .telework .. => .telework
  | .sport .. => .sport
  | .earlyEducation .. => .earlyEducation
  | .preferentialInterest .. => .preferentialInterest
  | .ceiDeductibleAccount .. => .ceiDeductibleAccount

/-- Evaluate `(grossPaidBani, subCapAdmissibleRat)` for one `Art. 76(4^1)` benefit item using caller-provided
    missing-evidence keys and outer row indices (`[]` for `fringe_item`, `[outerIdx]` for list callers). -/
def evalFringeItemWith
    (keys : FringeFactKeys)
    (outerIndices : List Nat)
    (d : Day)
    (lowestMinimumWage : Nat)
    (receivesMealVouchers receivesHolidayVouchers : Bool)
    (bnrEurRon4 : Option Nat) (a : FringeBenefitItem) : Verdict (Nat × Rat) :=
  if d < RoFiscal.Parameters.Payroll.minimumGrossWage.earliest.first then .blocked beforeWageCoverage else
  match a with
  | .mobility paid days perDiemOpt =>
      if paid == 0 || days == 0 then .value (paid, 0)
      else
        match perDiemOpt with
        | none => .blocked (.missing [keys.mobilityPerDiem outerIndices])
        | some perDiem =>
            let cap : Rat := ((5 * perDiem * days : Nat) : Rat) / 2
            .value (paid, RatUtil.minRat (paid : Rat) cap)
  | .meals daily ineligible =>
      let gross := daily.sum + ineligible
      if receivesMealVouchers || daily.isEmpty then .value (gross, 0)
      else
        match mealVoucherMaxNominalBani d with
        | none => .blocked beforeMealVoucherCoverage
        | some cap =>
            let admissibleNat := (daily.map (min cap)).sum
            .value (gross, (admissibleNat : Rat))
  | .lodging paid condOpt =>
      if paid == 0 then .value (0, 0)
      else
        match condOpt with
        | none => .blocked (.missing [keys.lodgingConditions outerIndices])
        | some false => .value (paid, 0)
        | some true =>
            let cap : Rat := ((lowestMinimumWage * 20 : Nat) : Rat) / 100
            .value (paid, RatUtil.minRat (paid : Rat) cap)
  | .tourism paid priorYtd avgGrossOpt =>
      if receivesHolidayVouchers || paid == 0 then .value (paid, 0)
      else
        match avgGrossOpt with
        | none => .blocked (.missing [keys.tourismAvgSalary outerIndices])
        | some avgGross =>
            let rem := avgGross - min priorYtd avgGross
            .value (paid, RatUtil.minRat (paid : Rat) (rem : Rat))
  | .voluntaryPension claim =>
      Core.Verdict.bind
        (evalAnnualEurAllowanceWith (keys.voluntaryPensionDocs outerIndices) (keys.voluntaryPensionPrior outerIndices)
          keys.bnrKey 400 bnrEurRon4 claim) fun adm =>
        .value (claim.paidBani, adm)
  | .occupationalPension claim =>
      Core.Verdict.bind
        (evalOug8PensionAllowanceWith (keys.occupationalPensionPayDay outerIndices)
          (keys.occupationalPensionDocs outerIndices) (keys.occupationalPensionPrior outerIndices)
          keys.bnrKey d bnrEurRon4 claim) fun adm =>
        .value (claim.paidBani, adm)
  | .medical claim =>
      Core.Verdict.bind
        (evalAnnualEurAllowanceWith (keys.medicalDocs outerIndices) (keys.medicalPrior outerIndices)
          keys.bnrKey 400 bnrEurRon4 claim) fun adm =>
        .value (claim.paidBani, adm)
  | .telework paid =>
      -- Art. 76(4^1) lit. g) REPEALED in 2025-2026 -> 0 exempt!
      .value (paid, 0)
  | .sport claim =>
      Core.Verdict.bind
        (evalAnnualEurAllowanceWith (keys.sportDocs outerIndices) (keys.sportPrior outerIndices)
          keys.bnrKey 100 bnrEurRon4 claim) fun adm =>
        .value (claim.paidBani, adm)
  | .earlyEducation children =>
      if !listUnique (children.map (·.childId)) then
        .blocked (.outOfScope RoFiscal.Articles.Art77.scopeIdDuplicateChildId)
      else
        let rec go (innerIdx : Nat) : List EarlyEducationClaim → Nat → Nat → Verdict (Nat × Rat)
          | [], accGross, accAdm => .value (accGross, (accAdm : Rat))
          | c :: cs, accGross, accAdm =>
              if c.paidBani == 0 then go (innerIdx + 1) cs accGross accAdm
              else
                match c.documentedSingleParentAndEmployer with
                | none => .blocked (.missing [keys.earlyEduDeclaration (outerIndices ++ [innerIdx])])
                | some false => go (innerIdx + 1) cs (accGross + c.paidBani) accAdm
                | some true =>
                    let cap := min 150000 c.employerLimitBani
                    go (innerIdx + 1) cs (accGross + c.paidBani) (accAdm + min c.paidBani cap)
        go 0 children 0 0
  | .preferentialInterest diff =>
      .value (diff, (diff : Rat))
  | .ceiDeductibleAccount paid payDayOpt condOpt mayOpt =>
      -- `Legea 202/2026 Art. 18, 20`: CEI accounts and lit. k) start on 2027-01-01. Lit. k) sets no limit
      -- of its own. `Art. 76(13^1)` makes a contribution "în condițiile alin. (4^1) lit. k)" income of the
      -- month of payment, so a contribution known to fail those conditions is taxed in full and its
      -- payment day is not asked.
      if paid == 0 then .value (0, 0)
      else if d < dayCeiStart then .blocked (.outOfScope scopeIdCeiBeforeStart)
      else if mayOpt == some false || condOpt == some false then .value (paid, 0)
      else
        Core.Verdict.bind (evalCeiPaidInIncomeMonth d (keys.ceiPayDay outerIndices) payDayOpt) fun _ =>
          match mayOpt, condOpt with
          | some false, _ | _, some false => .value (paid, 0)
          | none, _ => .blocked (.missing [keys.ceiHolderMay outerIndices])
          | some true, none => .blocked (.missing [keys.ceiTerms outerIndices])
          | some true, some true => .value (paid, (paid : Rat))

/-- Evaluate `(grossPaidBani, subCapAdmissibleRat)` for one `Art. 76(4^1)` benefit item. A day before the
    first stored minimum wage is answered with `beforeWageCoverage`, as the payslip that calls it does. -/
def evalFringeItem
    (d : Day)
    (lowestMinimumWage : Nat)
    (receivesMealVouchers receivesHolidayVouchers : Bool)
    (bnrEurRon4 : Option Nat) (a : FringeBenefitItem) : Verdict (Nat × Rat) :=
  evalFringeItemWith fringeKeysForSingleItem [] d lowestMinimumWage receivesMealVouchers receivesHolidayVouchers bnrEurRon4 a

/-- The benefit as the payslip of one place of work sees it. `Art. 76(4^1) lit. k)` and
    `Art. 142 lit. aa^1) pct. 11` exempt an employer CEI-D contribution only "la locul unde se află funcția
    de bază", so away from the base function its conditions are not met, whatever the item states. -/
def FringeBenefitItem.atPlaceOfWork (isBaseFunction : Bool) : FringeBenefitItem → FringeBenefitItem
  | .ceiDeductibleAccount paid payDay conditionsMet mayContribute =>
      .ceiDeductibleAccount paid payDay (if isBaseFunction then conditionsMet else some false) mayContribute
  | item => item

structure AllocatedFringeItem where
  kind : FringeBenefitKind
  grossPaidBani : Nat
  subCapAdmissibleExactBani : Rat
  exemptWithin33CapExactBani : Rat
  taxableExactBani : Rat
deriving DecidableEq, Repr

structure Fringe33Result where
  allocated : List AllocatedFringeItem
  globalCap33ExactBani : Rat
  totalPaidBani : Nat
  totalExemptExactBani : Rat
  totalTaxableExactBani : Rat
deriving DecidableEq, Repr

/-- Allocate employer-ordered `Art. 76(4^1)` benefits with caller-specified missing-evidence keys. -/
def evalFringeBenefits33CapWith
    (keys : FringeFactKeys)
    (d : Day)
    (contractBaseSalaryBani : Nat)
    (receivesMealVouchers receivesHolidayVouchers : Bool)
    (bnrEurRon4 : Option Nat)
    (ordered : List FringeBenefitItem) : Verdict Fringe33Result :=
  match lowestActiveMinimumWageBani d with
  | none => .blocked beforeWageCoverage
  | some lowestMW =>
      if !listUnique (ordered.map FringeBenefitItem.kind) then
        .blocked (.outOfScope scopeIdDuplicateBenefitKind)
      else
        let globalCap : Rat := benefits33CapRate.exactBani (contractBaseSalaryBani : Int)
        let rec go (outerIdx : Nat) : List FringeBenefitItem → Rat → List AllocatedFringeItem → Nat → Rat → Rat → Verdict Fringe33Result
          | [], _, accRev, totPaid, totEx, totTax =>
              .value {
                allocated := accRev.reverse
                globalCap33ExactBani := globalCap
                totalPaidBani := totPaid
                totalExemptExactBani := totEx
                totalTaxableExactBani := totTax
              }
          | item :: rest, remCap, accRev, totPaid, totEx, totTax =>
              Core.Verdict.bind
                (evalFringeItemWith keys [outerIdx] d lowestMW receivesMealVouchers receivesHolidayVouchers bnrEurRon4 item)
                fun (gross, adm) =>
                  let ex := RatUtil.minRat remCap adm
                  let tax := (gross : Rat) - ex
                  let entry : AllocatedFringeItem := {
                    kind := item.kind
                    grossPaidBani := gross
                    subCapAdmissibleExactBani := adm
                    exemptWithin33CapExactBani := ex
                    taxableExactBani := tax
                  }
                  go (outerIdx + 1) rest (remCap - ex) (entry :: accRev) (totPaid + gross) (totEx + ex) (totTax + tax)
        go 0 ordered globalCap [] 0 0 0

/-- Public `Ask RoFiscal` entrypoint: allocate employer-ordered `Art. 76(4^1)` benefits within individual
    sub-caps AND the global `33% * contractBaseSalaryBani` monthly ceiling (`Art. 76(4^2)`). -/
def evalFringeBenefits33Cap
    (d : Day)
    (contractBaseSalaryBani : Nat)
    (receivesMealVouchers receivesHolidayVouchers : Bool)
    (bnrEurRon4 : Option Nat)
    (ordered : List FringeBenefitItem) : Verdict Fringe33Result :=
  evalFringeBenefits33CapWith fringeKeysLegacy d contractBaseSalaryBani receivesMealVouchers receivesHolidayVouchers
    bnrEurRon4 ordered

inductive PayrollFilingCadence where
  | monthly
  | quarterly
deriving DecidableEq, Repr

inductive SalaryFiler where
  | payer
  | individual
deriving DecidableEq, Repr

inductive SalaryFilingFacts where
  | domestic (cadence : PayrollFilingCadence)
  | quarterlyInsuranceEvent
  | foreignSalaryForWorkInRomania
  | foreignThirdPartyBenefit (residentEmployerElects : Bool)
  | missionOrRepresentation (withholdingElectionCommunicated : Bool)
  | treatyStayExtended (thresholdYear thresholdMonth : Nat)
deriving DecidableEq, Repr

structure SalaryFilingResult where
  liable : SalaryFiler
  nominalDueYear : Nat
  nominalDueMonth : Nat
  nominalDueDay : Nat
  coversWholeActivityPeriod : Bool
deriving DecidableEq, Repr

def nominalPitDueDate (year month : Nat) (quarterly : Bool) : Verdict (Nat × Nat × Nat) :=
  if month < 1 || month > 12 then .blocked (.outOfScope scopeIdInvalidMonth)
  else
    let last := if quarterly then ((month - 1) / 3 + 1) * 3 else month
    if last == 12 then .value (year + 1, 1, 25)
    else .value (year, last + 1, 25)

/-- Public `Ask RoFiscal` entrypoint: salary PIT filing liability & nominal due date (`Arts. 80-82`). -/
def evalSalaryFiling (incomeYear incomeMonth : Nat) (f : SalaryFilingFacts) : Verdict SalaryFilingResult :=
  match f with
  | .domestic cadence =>
      Core.Verdict.bind (nominalPitDueDate incomeYear incomeMonth (cadence == .quarterly)) fun (y, m, d) =>
        .value ⟨.payer, y, m, d, false⟩
  | .quarterlyInsuranceEvent =>
      -- Art. 147(11) concerns the return for the month of medical leave or loss of insured status.
      -- In the last month of a quarter the ordinary and event filing deadlines coincide.
      Core.Verdict.bind (nominalPitDueDate incomeYear incomeMonth false) fun (y, m, d) =>
        .value ⟨.payer, y, m, d, false⟩
  | .foreignSalaryForWorkInRomania =>
      Core.Verdict.bind (nominalPitDueDate incomeYear incomeMonth false) fun (y, m, d) =>
        .value ⟨.individual, y, m, d, false⟩
  | .foreignThirdPartyBenefit elects | .missionOrRepresentation elects =>
      Core.Verdict.bind (nominalPitDueDate incomeYear incomeMonth false) fun (y, m, d) =>
        .value ⟨if elects then .payer else .individual, y, m, d, false⟩
  | .treatyStayExtended ty tm =>
      Core.Verdict.bind (nominalPitDueDate ty tm false) fun (y, m, d) =>
        .value ⟨.individual, y, m, d, true⟩

/-- CPF Arts. 75 and 155(2). A 25 December deadline moves back to 21 December, or the
    preceding working day. Other deadlines move forward to the next working day. -/
def salaryFilingWithDeadline (filing : Verdict SalaryFilingResult) : Verdict (SalaryFilingResult × Day) :=
  Core.Verdict.bind filing fun r =>
    let due := if r.nominalDueMonth == 12 && r.nominalDueDay == 25 then
                 RoFiscal.Procedure.CpfBridge.evalPrevWorkingDayVerdict (ymd r.nominalDueYear 12 21)
               else RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd r.nominalDueYear r.nominalDueMonth r.nominalDueDay)
    Core.Verdict.map (fun day => (r, day)) due

end RoFiscal.Calculations.Payslip

namespace RoFiscal.Articles.Art76

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Calculations.Payslip
open RoFiscal.Procedure.CpfBridge

/-!
## 1. Provenance Citations (16 Active Title IV `T05` Statutory Nodes for `Art. 76(1)-(14)`)
-/

private def art76_t05_cites : List Cite := [
  { art := 7600, para :=  100, textSha := 0x51800aa689d501e50bb60b4c3934ee45e3bc6b330c0b6768e5ba67f6aa93bb4c }, -- Art. 76(1)
  { art := 7600, para :=  200, textSha := 0xbc38880234d42250a58e7c5d6fed1fa2f829ae03c729394560c5eafabb32e60b }, -- Art. 76(2)
  { art := 7600, para :=  300, textSha := 0x57f22b123fc1fde955893a11b7c7ff6ac35e0525ee00d463624b6bf1fe0da3e6 }, -- Art. 76(3)
  { art := 7600, para :=  400, textSha := 0x7210811efbc8ba1280d7392ace99971dcf2dade1f2fda25e2a02f1afe59c3ff0 }, -- Art. 76(4)
  { art := 7600, para :=  401, textSha := 0x6e54ac1fdffd284d4bb123e232bfea6477639f9df39f9a179cf70a2cdc3b65fa }, -- Art. 76(4^1)
  { art := 7600, para :=  402, textSha := 0x7837b2502c285ebff6b37169b3e7d131c6547d065398fb314d883872eb31ec7d }, -- Art. 76(4^2)
  { art := 7600, para :=  500, textSha := 0x7fad6570e1c0172f6f56036b3fd644a76dfea213fcc69cb1227fca3d34d63b21 }, -- Art. 76(5)
  { art := 7600, para :=  600, textSha := 0x78da306a9760dd2bdb9865aa558056782b41a96759bfb7ebdc19ac0d7fdaf37b }, -- Art. 76(6)
  { art := 7600, para :=  700, textSha := 0x78ea42705b20d97795bb70832db9a81c13273353496d81e8f0d1fb91ff1560fd }, -- Art. 76(7)
  { art := 7600, para :=  800, textSha := 0xdd217909f7b05a528baca5486e30242749d2caa465017685d610afe28dda97a1 }, -- Art. 76(8)
  { art := 7600, para :=  900, textSha := 0xeabdb751b7bbf2163e89689dd4a0d88da66d1a72c98265317098c21d0f7aedeb }, -- Art. 76(9)
  { art := 7600, para := 1000, textSha := 0x986de11001bba496addcf7429e3ee737302d273b24778b88e2d18b37d1e6ed7f }, -- Art. 76(10)
  { art := 7600, para := 1100, textSha := 0x9274e81f658cf4ccbfb5c62dc53fe1f5c2277cdf643e904dd6ece59279a8a2b1 }, -- Art. 76(11)
  { art := 7600, para := 1200, textSha := 0x91fc134dad08864ba90818194e288926ccb7893a86fbe0447481f9eb0dbb9aff }, -- Art. 76(12)
  { art := 7600, para := 1300, textSha := 0xe2f641522ffe5354bf259742b53e6ecdc9745e0ae675b75896b9b281ca454e2e }, -- Art. 76(13)
  { art := 7600, para := 1400, textSha := 0x11a80d3f5d2f10c41594dee7e83634069945170b2caab1443838efe216933fe5 }  -- Art. 76(14)
]

theorem art76_cites_count :
    art76_t05_cites.length = 16 := by
  decide +kernel

theorem art76_cites_fresh :
    art76_t05_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-!
## 2. Typed Blocker & FactKey Identifiers
-/

private def scopeIdArt76VehicleCostConflict : Nat := 76030001
private def scopeIdArt76VehicleKmInvalid : Nat := 76030002
private def scopeIdArt76TravelInvalidCalendar : Nat := 76020001
private def scopeIdArt76DelegationPreTravelApproval : Nat := 76060001
private def scopeIdArt76DirectorDaysConflict : Nat := 76041201
private def scopeIdArt76AttributionInvalidMonths : Nat := 76080001
private def scopeIdArt76OccupationalBeforeStart : Nat := 76092026
private def scopeIdArt76FringeExcessDaysInMonth : Nat := 76040101
private def scopeIdArt76DuplicateChildAcrossItems : Nat := 76040102

private def factKeyArt76VehicleOwnedVal : FactKey :=
  .inputFact "item_company_vehicle_personal_use_owned_entry_value_lei" []
private def factKeyArt76VehicleRentVal : FactKey :=
  .inputFact "item_company_vehicle_personal_use_monthly_rent_lei" []
private def factKeyArt76VehiclePersonalKm : FactKey :=
  .inputFact "item_company_vehicle_personal_use_personal_non_commute_km" []
private def factKeyArt76VehicleTotalKm : FactKey :=
  .inputFact "item_company_vehicle_personal_use_total_km" []
private def factKeyArt76TourismDocsRequirement : FactKey :=
  .inputFact "f_benefit_tourism_art76_8_requires_supporting_docs" []
private def factKeyArt76TourismApprovalYear : FactKey :=
  .inputFact "f_benefit_tourism_art76_8_settlement_statement_approval_year" []
private def factKeyArt76TourismApprovalMonth : FactKey :=
  .inputFact "f_benefit_tourism_art76_8_settlement_statement_approval_month" []

private def ymLe (y1 m1 y2 m2 : Nat) : Bool :=
  y1 < y2 || (y1 == y2 && m1 ≤ m2)

private def ymValid (y m : Nat) : Bool :=
  y ≥ 1900 && m ≥ 1 && m ≤ 12

/-- The first day the stored law text of `Art. 76` covers. The corpus holds no dated text of the Fiscal
    Code before it, so a travel month, an attributed month or a benefit month that starts earlier is
    answered with `beforeCoverage` and this day. -/
def art76FirstCoveredDay : Day := dayCoverageStart

/-- Whether a calendar month starts before the first day the stored text of `Art. 76` covers. -/
private def isBeforeArt76Coverage (y m : Nat) : Bool :=
  decide (ymd (y : Int) m 1 < art76FirstCoveredDay)

private def listUniqueAux {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && listUniqueAux xs

/-!
## 3. Art. 76(1)-(5) Qualification, In-Kind Valuation, Exemptions & Employee Imputation
-/

inductive Art76EmploymentBasis where
  | individualEmploymentContract
  | civilServiceRelationship
  | secondmentAct
  | statutorySpecialStatus
deriving DecidableEq, Repr

inductive Art76AssimilatedCategory where
  | publicDignityFunctionArt76_2a
  | nonProfitElectedFunctionArt76_2b
  | militaryMonthlyPayArt76_2c
  | administratorOrManagerProfitShareArt76_2d
  | employeeProfitParticipationArt76_2e
  | mandateDirectorOrDualistBoardArt76_2f
  | ownersAssocPresidentMandateArt76_2g
  | publicSubscriptionFounderArt76_2h
  | censorAuditCouncilOrCommitteeArt76_2i
  | tripartiteBodyRepresentativeArt76_2j
  | companyAdminAgaOrBoardRepArt76_2o
  | courtOrderedSalaryOrInterestArt76_2p
  | nonCompeteMonthlyIndemnityArt76_2q
  | dayLaborerGrossRemunerationArt76_2r
  | diplomaticConsularCulturalLaw153Art76_2r1
  | otherAssimilatedCashOrKindArt76_2s
deriving DecidableEq, Repr

inductive Art76BenefitKind where
  | assetOrGoodsBelowMarketArt76_3b
  | nonReimbursableLoanArt76_3c
  | debtForgivenessByEmployerArt76_3d
  | personalTravelPassesArt76_3f
  | nonExemptInsuranceOrMedicalArt76_3g
  | valueTicketsTaxableArt76_3h
  | publicSectorFoodOrHolidayAllowanceLaw153Art76_3i
  | thirdPartyContractualBenefitArt76_3
  | otherBenefitInCashOrKindArt76_3
deriving DecidableEq, Repr

inductive Art76ExemptCategory where
  | socialAidOrCommuteInContractArt76_4a
  | statutoryFoodRightsArt76_4b
  | workplaceFoodWhereBringingFoodProhibitedArt76_4c
  | serviceOrMilitaryHousingOrRentCompArt76_4d
  | diplomaticOrPublicRepHousingAbroadArt76_4e
  | safetyEquipmentUniformsAndOshArt76_4f
  | interLocalityCommuteNoHousingArt76_4g
  | statutoryRelocationExpensesArt76_4m
  | jobRelatedProfessionalTrainingArt76_4p
  | stockOptionPlanGrantOrExerciseArt76_4r
  | preventiveIsolationEssentialRoleArt76_4u
  | epidemiologicalTestingOrVaccinationArt76_4y
deriving DecidableEq, Repr

inductive Art76IncomeItem where
  | salaryArt76_1
      (basis : Art76EmploymentBasis)
      (isRomanianResident : Bool)
      (isTemporaryIncapacityBenefit : Bool)
      (grossBani : Nat)
  | assimilatedArt76_2
      (category : Art76AssimilatedCategory)
      (grossBani : Nat)
  | benefitInCashOrKindArt76_3
      (kind : Art76BenefitKind)
      (chargedToEmployeeArt76_5 : Option Bool)
      (marketOrCostBani : Nat)
      (employeePartialPaymentBani : Nat)
  | companyVehiclePersonalUse
      (ownedEntryValueBani : Option Nat)
      (monthlyRentBani : Option Nat)
      (is50PctDeductibleOrMicroArt76_4t : Option Bool)
      (chargedToEmployeeArt76_5 : Option Bool)
      (mixedUse : Bool)
      (personalNonCommuteKm : Option Nat)
      (totalKm : Option Nat)
  | companyPhonePersonalUse
      (totalBillBani : Nat)
      (employerBusinessLimitBani : Option Nat)
      (chargedToEmployeeArt76_5 : Option Bool)
  | installationAllowanceArt76_4n
      (paidBani : Nat)
      (hiringBaseSalaryBani : Nat)
      (isPublicInstitutionSpecialLaw : Bool)
      (firstYearAfterGraduationOtherLocality : Option Bool)
      (isFirstGrant : Option Bool)
  | foreignWorkDependentArt76_4o
      (grossBani : Nat)
      (paidByRoResidentOrRoPermanentEstablishment : Option Bool)
      (hasTreatyWithWorkState : Option Bool)
      (stayExceedsTreatyThreshold : Option Bool)
      (borneByEmployerForeignPermanentEstablishment : Option Bool)
  | exemptBenefitArt76_4
      (category : Art76ExemptCategory)
      (amountBani : Nat)
      (statutoryConditionsMet : Option Bool)
deriving DecidableEq, Repr

inductive Art76QualificationStatus where
  | taxableSalaryIncomeArt76_1
  | taxableAssimilatedSalaryArt76_2
  | taxableBenefitArt76_3
  | noPersonalUseBenefitArt76_3a
  | exemptImputedToEmployeeArt76_5
  | exemptUnderArt76_4
  | partiallyExemptUnderArt76_4
  | nonTaxableForeignDependentWorkArt76_4o
  | taxableForeignWorkInRomaniaArt76_4o
  | needsEvidence
deriving DecidableEq, Repr

structure Art76QualificationResult where
  status : Art76QualificationStatus
  isTaxable : Option Bool
  grossEvaluatedBani : Option Rat
  exemptAmountBani : Option Rat
  taxableAmountBani : Option Rat
  countsAsSalaryOrAssimilated : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def openQualResult (missing : List FactKey) : Art76QualificationResult :=
  { status := .needsEvidence
    isTaxable := none
    grossEvaluatedBani := none
    exemptAmountBani := none
    taxableAmountBani := none
    countsAsSalaryOrAssimilated := none
    missingFacts := missing }

/-- Evaluates `Art. 76(1)` salary income, `Art. 76(2)` assimilated income, `Art. 76(3)` benefits
    with `HG 1/2016 Titlul IV pct. 12(4)-(9)` valuation (1.7%/mo vehicle, mixed-use km proration
    excluding home-work commute, phone limit excess, partial payment), `Art. 76(4)` exemptions
    (including `lit. n)` 1-salary cap, `lit. o)` foreign work & DTT/PE rules, 50%-deductible and microenterprise vehicles),
    and `Art. 76(5)` non-taxation of benefits imputed/charged to the employee. -/
def evalArt76QualificationAndExemptions (item : Art76IncomeItem) : Verdict Art76QualificationResult :=
  match item with
  | .salaryArt76_1 _ _ _ gross =>
      .value {
        status := .taxableSalaryIncomeArt76_1
        isTaxable := some (gross > 0)
        grossEvaluatedBani := some (gross : Rat)
        exemptAmountBani := some 0
        taxableAmountBani := some (gross : Rat)
        countsAsSalaryOrAssimilated := some true
      }
  | .assimilatedArt76_2 _ gross =>
      .value {
        status := .taxableAssimilatedSalaryArt76_2
        isTaxable := some (gross > 0)
        grossEvaluatedBani := some (gross : Rat)
        exemptAmountBani := some 0
        taxableAmountBani := some (gross : Rat)
        countsAsSalaryOrAssimilated := some true
      }
  | .benefitInCashOrKindArt76_3 _ chargedOpt marketCost partialPaid =>
      match chargedOpt with
      | none =>
          .value (openQualResult [.inputFact "item_benefit_in_cash_or_kind_art76_3_charged_to_employee_art76_5" []])
      | some true =>
          .value {
            status := .exemptImputedToEmployeeArt76_5
            isTaxable := some false
            grossEvaluatedBani := some (marketCost : Rat)
            exemptAmountBani := some (marketCost : Rat)
            taxableAmountBani := some 0
            countsAsSalaryOrAssimilated := some false
          }
      | some false =>
          let netAdvantage : Nat := marketCost - partialPaid
          let deducted : Nat := marketCost - netAdvantage
          .value {
            status := if netAdvantage == 0 then .exemptImputedToEmployeeArt76_5 else .taxableBenefitArt76_3
            isTaxable := some (netAdvantage > 0)
            grossEvaluatedBani := some (marketCost : Rat)
            exemptAmountBani := some (deducted : Rat)
            taxableAmountBani := some (netAdvantage : Rat)
            countsAsSalaryOrAssimilated := some (netAdvantage > 0)
          }
  | .companyVehiclePersonalUse ownedOpt rentOpt is50OrMicroOpt chargedOpt mixedUse personalKmOpt totalKmOpt =>
      let kmInvalid : Bool :=
        mixedUse && (totalKmOpt == some 0 ||
          match personalKmOpt, totalKmOpt with
          | some personalKm, some totalKm => personalKm > totalKm
          | _, _ => false)
      if ownedOpt.isSome && rentOpt.isSome then
        .blocked (.conflict scopeIdArt76VehicleCostConflict 7603)
      else if kmInvalid then
        .blocked (.conflict scopeIdArt76VehicleKmInvalid 7603)
      else
        let monthlyBaseOpt : Option Rat :=
          match ownedOpt, rentOpt with
          | some entryVal, _ => some (((entryVal * 17 : Nat) : Rat) / 1000)
          | none, some rentVal => some (rentVal : Rat)
          | none, none => none
        let personalShareOpt : Option Rat :=
          if !mixedUse then some 1
          else
            match personalKmOpt, totalKmOpt with
            | some personalKm, some totalKm => some ((personalKm : Rat) / (totalKm : Rat))
            | _, _ => none
        let valueOpt : Option Rat :=
          match monthlyBaseOpt, personalShareOpt with
          | some base, some share => some (base * share)
          | _, _ => none
        -- The exemption does not depend on the value, so an unknown value stays blank.
        let nonTaxable (st : Art76QualificationStatus) : Verdict Art76QualificationResult :=
          .value {
            status := st
            isTaxable := some false
            grossEvaluatedBani := valueOpt
            exemptAmountBani := valueOpt
            taxableAmountBani := some 0
            countsAsSalaryOrAssimilated := some false
          }
        match chargedOpt, is50OrMicroOpt with
        | some true, _ => nonTaxable .exemptImputedToEmployeeArt76_5
        | _, some true => nonTaxable .exemptUnderArt76_4
        | some false, some false =>
            -- Art. 76(3)(a) excludes the home-work commute from personal use.
            if mixedUse && personalKmOpt == some 0 then
              .value {
                status := .noPersonalUseBenefitArt76_3a
                isTaxable := some false
                grossEvaluatedBani := some 0
                exemptAmountBani := some 0
                taxableAmountBani := some 0
                countsAsSalaryOrAssimilated := some false
              }
            else
              match valueOpt with
              | some value =>
                  .value {
                    status := .taxableBenefitArt76_3
                    isTaxable := some (value != 0)
                    grossEvaluatedBani := some value
                    exemptAmountBani := some 0
                    taxableAmountBani := some value
                    countsAsSalaryOrAssimilated := some (value != 0)
                  }
              | none =>
                  .blocked (.missing (
                    (if monthlyBaseOpt.isNone then [factKeyArt76VehicleOwnedVal, factKeyArt76VehicleRentVal] else []) ++
                    (if personalShareOpt.isNone then
                      (if personalKmOpt.isNone then [factKeyArt76VehiclePersonalKm] else []) ++
                      (if totalKmOpt.isNone then [factKeyArt76VehicleTotalKm] else [])
                     else [])))
        | _, _ =>
            .value (openQualResult (
              (if is50OrMicroOpt.isNone then
                [.inputFact "item_company_vehicle_personal_use_is50_pct_deductible_or_micro_art76_4t" []]
               else []) ++
              (if chargedOpt.isNone then
                [.inputFact "item_company_vehicle_personal_use_charged_to_employee_art76_5" []]
               else [])))
  | .companyPhonePersonalUse totalBill limitOpt chargedOpt =>
      match chargedOpt with
      | some true =>
          .value {
            status := .exemptImputedToEmployeeArt76_5
            isTaxable := some false
            grossEvaluatedBani := some (totalBill : Rat)
            exemptAmountBani := some (totalBill : Rat)
            taxableAmountBani := some 0
            countsAsSalaryOrAssimilated := some false
          }
      | none =>
          .value (openQualResult (
            (if limitOpt.isNone then
              [.inputFact "item_company_phone_personal_use_employer_business_limit_lei" []]
             else []) ++
            [.inputFact "item_company_phone_personal_use_charged_to_employee_art76_5" []]))
      | some false =>
          match limitOpt with
          | none =>
              .value (openQualResult [.inputFact "item_company_phone_personal_use_employer_business_limit_lei" []])
          | some lim =>
              let exempt : Nat := min totalBill lim
              let taxable : Nat := totalBill - exempt
              .value {
                status :=
                  if taxable == 0 then .exemptUnderArt76_4
                  else if exempt == 0 then .taxableBenefitArt76_3
                  else .partiallyExemptUnderArt76_4
                isTaxable := some (taxable > 0)
                grossEvaluatedBani := some (totalBill : Rat)
                exemptAmountBani := some (exempt : Rat)
                taxableAmountBani := some (taxable : Rat)
                countsAsSalaryOrAssimilated := some (taxable > 0)
              }
  | .installationAllowanceArt76_4n paid hiringSal isPublic firstYearOpt firstGrantOpt =>
      if isPublic then
        .value {
          status := .exemptUnderArt76_4
          isTaxable := some false
          grossEvaluatedBani := some (paid : Rat)
          exemptAmountBani := some (paid : Rat)
          taxableAmountBani := some 0
          countsAsSalaryOrAssimilated := some false
        }
      else
        match firstYearOpt, firstGrantOpt with
        | some true, some true =>
            let exempt : Nat := min paid hiringSal
            let taxable : Nat := paid - exempt
            .value {
              status :=
                if taxable == 0 then .exemptUnderArt76_4
                else if exempt == 0 then .taxableSalaryIncomeArt76_1
                else .partiallyExemptUnderArt76_4
              isTaxable := some (taxable > 0)
              grossEvaluatedBani := some (paid : Rat)
              exemptAmountBani := some (exempt : Rat)
              taxableAmountBani := some (taxable : Rat)
              countsAsSalaryOrAssimilated := some (taxable > 0)
            }
        | some false, _ | _, some false =>
            .value {
              status := .taxableSalaryIncomeArt76_1
              isTaxable := some (paid > 0)
              grossEvaluatedBani := some (paid : Rat)
              exemptAmountBani := some 0
              taxableAmountBani := some (paid : Rat)
              countsAsSalaryOrAssimilated := some true
            }
        | _, _ =>
            .value (openQualResult (
              (if firstYearOpt.isNone then
                [.inputFact "item_installation_allowance_art76_4n_first_year_after_graduation_other_locality" []]
               else []) ++
              (if firstGrantOpt.isNone then
                [.inputFact "item_installation_allowance_art76_4n_is_first_grant" []]
               else [])))
  | .foreignWorkDependentArt76_4o gross paidByRoOpt hasDttOpt stayExceedsOpt borneForeignPeOpt =>
      match paidByRoOpt with
      | none =>
          .value (openQualResult
            [.inputFact "item_foreign_work_dependent_art76_4o_paid_by_ro_resident_or_ro_permanent_establishment" []])
      | some false =>
          -- HG pct. 12(19): work performed abroad paid by non-resident without RO PE -> non-taxable in RO
          .value {
            status := .nonTaxableForeignDependentWorkArt76_4o
            isTaxable := some false
            grossEvaluatedBani := some (gross : Rat)
            exemptAmountBani := some (gross : Rat)
            taxableAmountBani := some 0
            countsAsSalaryOrAssimilated := some false
          }
      | some true =>
          match hasDttOpt with
          | none =>
              .value (openQualResult
                [.inputFact "item_foreign_work_dependent_art76_4o_has_treaty_with_work_state" []])
          | some false =>
              -- HG pct. 12(25): no DTT + paid by RO resident/PE -> taxable in RO regardless of stay
              .value {
                status := .taxableForeignWorkInRomaniaArt76_4o
                isTaxable := some (gross > 0)
                grossEvaluatedBani := some (gross : Rat)
                exemptAmountBani := some 0
                taxableAmountBani := some (gross : Rat)
                countsAsSalaryOrAssimilated := some true
              }
          | some true =>
              -- HG pct. 12(20),(22),(24): foreign state taxes if borne by foreign PE OR stay > DTT threshold
              if borneForeignPeOpt == some true || stayExceedsOpt == some true then
                .value {
                  status := .nonTaxableForeignDependentWorkArt76_4o
                  isTaxable := some false
                  grossEvaluatedBani := some (gross : Rat)
                  exemptAmountBani := some (gross : Rat)
                  taxableAmountBani := some 0
                  countsAsSalaryOrAssimilated := some false
                }
              else if borneForeignPeOpt == some false && stayExceedsOpt == some false then
                .value {
                  status := .taxableForeignWorkInRomaniaArt76_4o
                  isTaxable := some (gross > 0)
                  grossEvaluatedBani := some (gross : Rat)
                  exemptAmountBani := some 0
                  taxableAmountBani := some (gross : Rat)
                  countsAsSalaryOrAssimilated := some true
                }
              else
                .value (openQualResult (
                  (if stayExceedsOpt.isNone then
                    [.inputFact "item_foreign_work_dependent_art76_4o_stay_exceeds_treaty_threshold" []]
                   else []) ++
                  (if borneForeignPeOpt.isNone then
                    [.inputFact "item_foreign_work_dependent_art76_4o_borne_by_employer_foreign_permanent_establishment" []]
                   else [])))
  | .exemptBenefitArt76_4 _ amount condOpt =>
      match condOpt with
      | none =>
          .value (openQualResult [.inputFact "item_exempt_benefit_art76_4_statutory_conditions_met" []])
      | some true =>
          .value {
            status := .exemptUnderArt76_4
            isTaxable := some false
            grossEvaluatedBani := some (amount : Rat)
            exemptAmountBani := some (amount : Rat)
            taxableAmountBani := some 0
            countsAsSalaryOrAssimilated := some false
          }
      | some false =>
          .value {
            status := .taxableBenefitArt76_3
            isTaxable := some (amount > 0)
            grossEvaluatedBani := some (amount : Rat)
            exemptAmountBani := some 0
            taxableAmountBani := some (amount : Rat)
            countsAsSalaryOrAssimilated := some true
          }

/-!
## 4. Art. 76(2)(k)-(n), (4)(h)-(l), (6) & (7) Delegation, Secondment & Director Travel Allowances
-/

inductive Art76TravelFilingRegime where
  | domesticEmployerMonthlyArt80_1
  | domesticEmployerQuarterlyArt80_2
  | foreignEmployerIndividualMonthlyArt82
deriving DecidableEq, Repr

private def toSalaryFilingFacts : Art76TravelFilingRegime → SalaryFilingFacts
  | .domesticEmployerMonthlyArt80_1 => .domestic .monthly
  | .domesticEmployerQuarterlyArt80_2 => .domestic .quarterly
  | .foreignEmployerIndividualMonthlyArt82 => .foreignSalaryForWorkInRomania

inductive Art76TravelCategory where
  /-- `Art. 76(2) lit. k)` & `(4) lit. h)` & `(6)`: employee delegation (domestic/abroad), 2.5x public & 3 base salaries. -/
  | employeeDelegationArt76_2k_6
      (baseSalaryBani : Nat)
      (publicDailyAllowanceBani : Option Nat)
      (settlementStatementApprovalYear : Nat)
      (settlementStatementApprovalMonth : Nat)
  /-- `Art. 76(2) lit. k)` & `(4) lit. h)` & `(7)`: employee secondment / mobile workers HG 38/2008, withheld at each payment. -/
  | employeeSecondmentOrMobileArt76_2k_7
      (baseSalaryBani : Nat)
      (publicDailyAllowanceBani : Option Nat)
      (paymentYear : Nat)
      (paymentMonth : Nat)
  /-- `Art. 76(2) lit. l)` & `(4) lit. i)`: non-resident employer's employee in Romania (1x public abroad per diem).
      A delegation is attributed to the expense-report approval month under `(6)`, a secondment is taxed at each payment under `(7)`. -/
  | nonResidentEmployerEmployeeInRoArt76_2l
      (roPublicAbroadPerDiemBani : Option Nat)
      (isDelegation : Bool)
      (taxEventYear : Nat)
      (taxEventMonth : Nat)
  /-- `Art. 76(2) lit. m)` & `(4) lit. j)` & `(7)`: administrator/director/manager travel (>12h gate, 2.5x public & 3 contractual remunerations). -/
  | directorOrManagerTravelArt76_2m_7
      (contractualRemunerationBani : Nat)
      (publicDailyAllowanceBani : Option Nat)
      (exceeds12HoursArt76_4j : Option Bool)
      (paymentYear : Nat)
      (paymentMonth : Nat)
  /-- `Art. 76(2) lit. n)` & `(4) lit. k)` & `(7)`: non-resident entity administrator/director traveling to Romania (>12h gate, 1x public abroad per diem). -/
  | nonResidentEntityDirectorInRoArt76_2n_7
      (roPublicAbroadPerDiemBani : Option Nat)
      (exceeds12HoursArt76_4k : Option Bool)
      (paymentYear : Nat)
      (paymentMonth : Nat)
  /-- `Art. 76(4) lit. l)` & `(6)/(7)`: special-statute personnel travel under special-act limit. -/
  | specialStatuteTravelArt76_4l
      (specialActLimitBani : Option Nat)
      (isDelegationWithExpenseReport : Bool)
      (taxEventYear : Nat)
      (taxEventMonth : Nat)
deriving DecidableEq, Repr

/-- The month whose rules tax the allowance: the expense-report approval month under `Art. 76(6)`, or the
    month of payment under `Art. 76(7)` ("impozitul se calculează și se reține la fiecare plată"). -/
private def Art76TravelCategory.attributedMonth : Art76TravelCategory → Nat × Nat
  | .employeeDelegationArt76_2k_6 _ _ y m => (y, m)
  | .employeeSecondmentOrMobileArt76_2k_7 _ _ y m => (y, m)
  | .nonResidentEmployerEmployeeInRoArt76_2l _ _ y m => (y, m)
  | .directorOrManagerTravelArt76_2m_7 _ _ _ y m => (y, m)
  | .nonResidentEntityDirectorInRoArt76_2n_7 _ _ y m => (y, m)
  | .specialStatuteTravelArt76_4l _ _ y m => (y, m)

structure Art76TravelFacts where
  category : Art76TravelCategory
  travelYear : Nat
  travelMonth : Nat
  workingDaysInMonth : Nat
  travelDaysInMonth : Nat
  allowancePaidBani : Nat
  transportAndLodgingBani : Nat
  filingRegime : Art76TravelFilingRegime
deriving DecidableEq, Repr

inductive Art76WithholdingTiming where
  | cumulativeInExpenseReportApprovalMonthArt76_6
  | withheldAtEachPaymentArt76_7
  | noTaxableExcess
deriving DecidableEq, Repr

structure Art76TravelResult where
  dailyMultiplierCapBani : Option Rat
  threeSalaryMonthlyCapBani : Option Rat
  nonTaxableAllowanceCeilingExactBani : Rat
  nonTaxableAllowanceExactBani : Rat
  taxableAllowanceExcessExactBani : Rat
  exemptTransportAndLodgingBani : Nat
  withholdingTiming : Art76WithholdingTiming
  attributedYear : Nat
  attributedMonth : Nat
  taxFiler : SalaryFiler
  /-- `none` when no allowance exceeds the ceiling, so this allowance creates no tax to pay. -/
  paymentDeadlineDay : Option Day
deriving DecidableEq, Repr

/-- Evaluates `Art. 76(2) lit. k)-n)`, `Art. 76(4) lit. h)-l)`, `Art. 76(6)` and `Art. 76(7)` with
    exact `2.5×` public daily caps, exact `3-salary / workingDays × travelDays` monthly ceilings,
    the `> 12h` gate for administrators/directors (`lit. j)-k)`), separate exempt transport/lodging,
    delegation expense-report approval attribution (`(6)`) vs at-each-payment withholding (`(7)`),
    and `Art. 80`/`82` + `CPF Art. 75`/`155(2)` working-day-adjusted deadlines (Dec 21/19 for Nov). -/
def evalArt76TravelAllowances (f : Art76TravelFacts) : Verdict Art76TravelResult :=
  if !ymValid f.travelYear f.travelMonth then
    .blocked (.outOfScope scopeIdArt76TravelInvalidCalendar)
  else if isBeforeArt76Coverage f.travelYear f.travelMonth then
    .blocked (.beforeCoverage art76FirstCoveredDay)
  else
    let (attrY, attrM) := f.category.attributedMonth
    let mDays := daysInMonth (Int.ofNat f.travelYear) f.travelMonth
    if !ymValid attrY attrM then
      .blocked (.outOfScope scopeIdArt76TravelInvalidCalendar)
    else if isBeforeArt76Coverage attrY attrM then
      .blocked (.beforeCoverage art76FirstCoveredDay)
    else if f.workingDaysInMonth == 0 || f.workingDaysInMonth > mDays || f.travelDaysInMonth > mDays then
      .blocked (.conflict scopeIdArt76TravelInvalidCalendar 7602)
    else
      let computeAndSchedule
          (dailyCapOpt : Option Rat)
          (salCapOpt : Option Rat)
          (ceiling : Rat)
          (isDelegation : Bool) : Verdict Art76TravelResult :=
        if isDelegation && !ymLe f.travelYear f.travelMonth attrY attrM then
          .blocked (.conflict scopeIdArt76DelegationPreTravelApproval 7606)
        else
          let paidRat : Rat := (f.allowancePaidBani : Rat)
          let exemptAllow : Rat := RatUtil.minRat paidRat ceiling
          let taxableExcess : Rat := paidRat - exemptAllow
          let timing : Art76WithholdingTiming :=
            if taxableExcess == 0 then .noTaxableExcess
            else if isDelegation then .cumulativeInExpenseReportApprovalMonthArt76_6
            else .withheldAtEachPaymentArt76_7
          Core.Verdict.bind (salaryFilingWithDeadline (evalSalaryFiling attrY attrM (toSalaryFilingFacts f.filingRegime)))
            fun (filingRes, dueDay) =>
              .value {
                dailyMultiplierCapBani := dailyCapOpt
                threeSalaryMonthlyCapBani := salCapOpt
                nonTaxableAllowanceCeilingExactBani := ceiling
                nonTaxableAllowanceExactBani := exemptAllow
                taxableAllowanceExcessExactBani := taxableExcess
                exemptTransportAndLodgingBani := f.transportAndLodgingBani
                withholdingTiming := timing
                attributedYear := attrY
                attributedMonth := attrM
                taxFiler := filingRes.liable
                paymentDeadlineDay := if taxableExcess == 0 then none else some dueDay
              }
      match f.category with
      | .employeeDelegationArt76_2k_6 baseSal perDiemOpt _ _ =>
          if f.travelDaysInMonth == 0 then
            computeAndSchedule (some 0) (some 0) 0 true
          else
            match perDiemOpt with
            | none =>
                .blocked (.missing [.inputFact "f_category_employee_delegation_art76_2k_6_public_daily_allowance_lei" []])
            | some perDiem =>
                let dailyCap : Rat := ((5 * perDiem * f.travelDaysInMonth : Nat) : Rat) / 2
                let salCap : Rat := ((3 * baseSal * f.travelDaysInMonth : Nat) : Rat) / (f.workingDaysInMonth : Rat)
                computeAndSchedule (some dailyCap) (some salCap) (RatUtil.minRat dailyCap salCap) true
      | .employeeSecondmentOrMobileArt76_2k_7 baseSal perDiemOpt _ _ =>
          if f.travelDaysInMonth == 0 then
            computeAndSchedule (some 0) (some 0) 0 false
          else
            match perDiemOpt with
            | none =>
                .blocked (.missing [.inputFact "f_category_employee_secondment_or_mobile_art76_2k_7_public_daily_allowance_lei" []])
            | some perDiem =>
                let dailyCap : Rat := ((5 * perDiem * f.travelDaysInMonth : Nat) : Rat) / 2
                let salCap : Rat := ((3 * baseSal * f.travelDaysInMonth : Nat) : Rat) / (f.workingDaysInMonth : Rat)
                computeAndSchedule (some dailyCap) (some salCap) (RatUtil.minRat dailyCap salCap) false
      | .nonResidentEmployerEmployeeInRoArt76_2l perDiemOpt isDel _ _ =>
          if f.travelDaysInMonth == 0 then
            computeAndSchedule (some 0) none 0 isDel
          else
            match perDiemOpt with
            | none =>
                .blocked (.missing [.inputFact "f_category_non_resident_employer_employee_in_ro_art76_2l_ro_public_abroad_per_diem_lei" []])
            | some perDiem =>
                let dailyCap : Rat := ((perDiem * f.travelDaysInMonth : Nat) : Rat)
                computeAndSchedule (some dailyCap) none dailyCap isDel
      | .directorOrManagerTravelArt76_2m_7 remun perDiemOpt gt12Opt _ _ =>
          if f.allowancePaidBani == 0 && f.travelDaysInMonth == 0 then
            computeAndSchedule (some 0) (some 0) 0 false
          else
            match gt12Opt with
            | none =>
                .blocked (.missing [.inputFact "f_category_director_or_manager_travel_art76_2m_7_exceeds12_hours_art76_4j" []])
            | some false =>
                computeAndSchedule (some 0) (some 0) 0 false
            | some true =>
                if f.travelDaysInMonth == 0 then
                  .blocked (.conflict scopeIdArt76DirectorDaysConflict 7604)
                else
                  match perDiemOpt with
                  | none =>
                      .blocked (.missing [.inputFact "f_category_director_or_manager_travel_art76_2m_7_public_daily_allowance_lei" []])
                  | some perDiem =>
                      let dailyCap : Rat := ((5 * perDiem * f.travelDaysInMonth : Nat) : Rat) / 2
                      let salCap : Rat := ((3 * remun * f.travelDaysInMonth : Nat) : Rat) / (f.workingDaysInMonth : Rat)
                      computeAndSchedule (some dailyCap) (some salCap) (RatUtil.minRat dailyCap salCap) false
      | .nonResidentEntityDirectorInRoArt76_2n_7 perDiemOpt gt12Opt _ _ =>
          if f.allowancePaidBani == 0 && f.travelDaysInMonth == 0 then
            computeAndSchedule (some 0) none 0 false
          else
            match gt12Opt with
            | none =>
                .blocked (.missing [.inputFact "f_category_non_resident_entity_director_in_ro_art76_2n_7_exceeds12_hours_art76_4k" []])
            | some false =>
                computeAndSchedule (some 0) none 0 false
            | some true =>
                if f.travelDaysInMonth == 0 then
                  .blocked (.conflict scopeIdArt76DirectorDaysConflict 7604)
                else
                  match perDiemOpt with
                  | none =>
                      .blocked (.missing [.inputFact "f_category_non_resident_entity_director_in_ro_art76_2n_7_ro_public_abroad_per_diem_lei" []])
                  | some perDiem =>
                      let dailyCap : Rat := ((perDiem * f.travelDaysInMonth : Nat) : Rat)
                      computeAndSchedule (some dailyCap) none dailyCap false
      | .specialStatuteTravelArt76_4l limOpt isDel _ _ =>
          match limOpt with
          | none =>
              .blocked (.missing [.inputFact "f_category_special_statute_travel_art76_4l_special_act_limit_lei" []])
          | some lim =>
              computeAndSchedule none none (lim : Rat) isDel

/-!
## 5. Art. 76(8)-(14) Statutory Month Attribution & Withholding / Payment Schedule
-/

structure Art76YearMonth where
  year : Nat
  month : Nat
deriving DecidableEq, Repr

inductive Art76InterestEvent where
  | loanDueMonths (dueMonths : List Art76YearMonth)
  | depositCreditedMonth (creditYear : Nat) (creditMonth : Nat)
deriving DecidableEq, Repr

inductive Art76TimedBenefit where
  | tourismArt76_8
      (grantYear : Nat)
      (grantMonth : Nat)
      (requiresSupportingDocs : Option Bool)
      (settlementStatementApprovalYear : Option Nat)
      (settlementStatementApprovalMonth : Option Nat)
  | pensionContributionArt76_9
      (isOccupationalPensionOug8 : Bool)
      (paymentDay : Day)
      (hasJustifyingDocuments : Option Bool)
      (coveredMonths : List Art76YearMonth)
  | healthInsuranceOrMedicalSubArt76_10
      (paymentYear : Nat)
      (paymentMonth : Nat)
      (hasJustifyingDocuments : Option Bool)
      (coveredMonths : List Art76YearMonth)
  | sportSubscriptionArt76_11
      (paymentYear : Nat)
      (paymentMonth : Nat)
      (hasJustifyingDocuments : Option Bool)
      (coveredMonths : List Art76YearMonth)
  | earlyEducationArt76_12
      (paymentYear : Nat)
      (paymentMonth : Nat)
      (hasJustifyingDocuments : Option Bool)
      (coveredMonths : List Art76YearMonth)
  | preferentialInterestArt76_13
      (event : Art76InterestEvent)
  | ceiContributionArt76_13s1
      (paymentDay : Day)
deriving DecidableEq, Repr

structure Art76AttributionFacts where
  benefit : Art76TimedBenefit
  totalAmountBani : Nat
  filingRegime : Art76TravelFilingRegime
deriving DecidableEq, Repr

inductive Art76AttributionStatus where
  | attributedToExpenseReportApprovalMonthArt76_8
  | attributedToGrantMonthNoDocsArt76_8
  | allocatedToDocumentedCoveredMonthsArt76_9To12
  | undocumentedTaxableInPaymentMonth
  | attributedToLoanDueMonthsArt76_13
  | attributedToDepositCreditMonthArt76_13
  | attributedToPaymentMonthArt76_13s1
deriving DecidableEq, Repr

structure Art76AttributionResult where
  status : Art76AttributionStatus
  attributedMonthCount : Nat
  firstAttributedYear : Nat
  firstAttributedMonth : Nat
  lastAttributedYear : Nat
  lastAttributedMonth : Nat
  /-- Equal share of one payment over its documented months. `none` for several loan due months:
      `(13)` names the months, while each month's interest difference follows the repayment schedule. -/
  perMonthAllocatedBani : Option Rat
  cumulativeWithholdingInAttributedMonth : Bool
  taxFiler : SalaryFiler
  firstMonthPaymentDeadlineDay : Day
  lastMonthPaymentDeadlineDay : Day
deriving DecidableEq, Repr

private def earliestYm : List Art76YearMonth → Art76YearMonth → Art76YearMonth
  | [], best => best
  | m :: ms, best =>
      let best' := if ymLe m.year m.month best.year best.month then m else best
      earliestYm ms best'

private def latestYm : List Art76YearMonth → Art76YearMonth → Art76YearMonth
  | [], best => best
  | m :: ms, best =>
      let best' := if ymLe best.year best.month m.year m.month then m else best
      latestYm ms best'

/-- Evaluates `Art. 76(8)-(14)` statutory month attribution across tourism (`(8)`), voluntary and
    occupational pensions (`(9)` with `OUG 8/2026` March 1, 2026 gate), voluntary health/medical (`(10)`),
    sports/fitness subscriptions (`(11)`), early education (`(12)`), preferential loan/deposit
    interest (`(13)`), and employer CEI-D contributions paid from `2027-01-01` (`(13^1)`),
    computing cumulative-withholding payment deadlines under `Art. 76(14)`,
    `Arts. 80/82`, and `CPF Arts. 75 & 155(2)` (Dec 21/19 for November). -/
def evalArt76BenefitMonthAttribution (f : Art76AttributionFacts) : Verdict Art76AttributionResult :=
  let finalize (st : Art76AttributionStatus) (months : List Art76YearMonth) : Verdict Art76AttributionResult :=
    match months with
    | [] => .blocked (.conflict scopeIdArt76AttributionInvalidMonths 7608)
    | m0 :: rest =>
        if !(months.all fun ym => ymValid ym.year ym.month) then
          .blocked (.conflict scopeIdArt76AttributionInvalidMonths 7608)
        else if !listUniqueAux months then
          .blocked (.conflict scopeIdArt76AttributionInvalidMonths 7608)
        else if months.any (fun ym => isBeforeArt76Coverage ym.year ym.month) then
          .blocked (.beforeCoverage art76FirstCoveredDay)
        else
          let firstM := earliestYm rest m0
          let lastM := latestYm rest m0
          let perMonth : Option Rat :=
            if st == .attributedToLoanDueMonthsArt76_13 && months.length > 1 then none
            else some ((f.totalAmountBani : Rat) / (months.length : Rat))
          let filing := toSalaryFilingFacts f.filingRegime
          Core.Verdict.bind (salaryFilingWithDeadline (evalSalaryFiling firstM.year firstM.month filing))
            fun (fRes, firstDue) =>
              Core.Verdict.bind (salaryFilingWithDeadline (evalSalaryFiling lastM.year lastM.month filing))
                fun (_, lastDue) =>
                  .value {
                    status := st
                    attributedMonthCount := months.length
                    firstAttributedYear := firstM.year
                    firstAttributedMonth := firstM.month
                    lastAttributedYear := lastM.year
                    lastAttributedMonth := lastM.month
                    perMonthAllocatedBani := perMonth
                    cumulativeWithholdingInAttributedMonth := true
                    taxFiler := fRes.liable
                    firstMonthPaymentDeadlineDay := firstDue
                    lastMonthPaymentDeadlineDay := lastDue
                  }
  let handleDocumented (docsKey : FactKey) (payY payM : Nat) (hasDocsOpt : Option Bool) (covered : List Art76YearMonth) :
      Verdict Art76AttributionResult :=
    if !ymValid payY payM then
      .blocked (.conflict scopeIdArt76AttributionInvalidMonths 7609)
    else
      match hasDocsOpt with
      | none => .blocked (.missing [docsKey])
      | some false =>
          finalize .undocumentedTaxableInPaymentMonth [⟨payY, payM⟩]
      | some true =>
          finalize .allocatedToDocumentedCoveredMonthsArt76_9To12 covered
  match f.benefit with
  | .tourismArt76_8 gY gM reqDocsOpt decYOpt decMOpt =>
      if !ymValid gY gM then
        .blocked (.conflict scopeIdArt76AttributionInvalidMonths 7608)
      else
        match reqDocsOpt with
        | none => .blocked (.missing [factKeyArt76TourismDocsRequirement])
        | some false =>
            finalize .attributedToGrantMonthNoDocsArt76_8 [⟨gY, gM⟩]
        | some true =>
            match decYOpt, decMOpt with
            | some dY, some dM =>
                if !ymValid dY dM then
                  .blocked (.conflict scopeIdArt76AttributionInvalidMonths 7608)
                else
                  finalize .attributedToExpenseReportApprovalMonthArt76_8 [⟨dY, dM⟩]
            | _, _ =>
                .blocked (.missing (
                  (if decYOpt.isNone then [factKeyArt76TourismApprovalYear] else []) ++
                  (if decMOpt.isNone then [factKeyArt76TourismApprovalMonth] else [])))
  | .pensionContributionArt76_9 isOcc payDay hasDocsOpt covered =>
      let (pYInt, pM, _) := Core.dayToYmd payDay
      if pYInt < 0 then
        .blocked (.conflict scopeIdArt76AttributionInvalidMonths 7609)
      else
        let pY := Int.toNat pYInt
        if isOcc && (payDay < ymd 2026 3 1 || covered.any (fun ym => !ymLe 2026 3 ym.year ym.month)) then
          .blocked (.outOfScope scopeIdArt76OccupationalBeforeStart)
        else
          handleDocumented (.inputFact "f_benefit_pension_contribution_art76_9_has_justifying_documents" []) pY pM hasDocsOpt covered
  | .healthInsuranceOrMedicalSubArt76_10 pY pM hasDocsOpt covered =>
      handleDocumented (.inputFact "f_benefit_health_insurance_or_medical_sub_art76_10_has_justifying_documents" []) pY pM hasDocsOpt covered
  | .sportSubscriptionArt76_11 pY pM hasDocsOpt covered =>
      handleDocumented (.inputFact "f_benefit_sport_subscription_art76_11_has_justifying_documents" []) pY pM hasDocsOpt covered
  | .earlyEducationArt76_12 pY pM hasDocsOpt covered =>
      handleDocumented (.inputFact "f_benefit_early_education_art76_12_has_justifying_documents" []) pY pM hasDocsOpt covered
  | .preferentialInterestArt76_13 ev =>
      match ev with
      | .loanDueMonths ms => finalize .attributedToLoanDueMonthsArt76_13 ms
      | .depositCreditedMonth cY cM => finalize .attributedToDepositCreditMonthArt76_13 [⟨cY, cM⟩]
  | .ceiContributionArt76_13s1 payDay =>
      -- `Legea 202/2026 Art. 18, 20`: CEI accounts and `(13^1)` start on 2027-01-01.
      Core.Verdict.bind (evalCeiContributionMonth payDay) fun (year, month) =>
        finalize .attributedToPaymentMonthArt76_13s1 [⟨Int.toNat year, month⟩]

/-!
## 6. Art. 76(4^1) & (4^2) Employer-Ordered 33% Cap Allowing Repeated Categories Without Sub-Cap Double-Dipping
-/

private structure Art76SubCapUsage where
  lodgingUsedExactBani : Rat := 0
  tourismUsedExactBani : Rat := 0
  voluntaryPensionUsedExactBani : Rat := 0
  occupationalPensionUsedExactBani : Rat := 0
  medicalUsedExactBani : Rat := 0
  sportUsedExactBani : Rat := 0
  mobilityDaysUsed : Nat := 0
  mealDaysUsed : Nat := 0
  earlyEdChildIds : List Nat := []

private def eurAnnualRemRon (limitEur : Nat) (priorOpt bnrOpt : Option Nat) : Rat :=
  match priorOpt, bnrOpt with
  | some priorCents, some ron4 =>
      let limitCents := limitEur * 100
      if priorCents ≥ limitCents then 0
      else ((limitCents - priorCents) * ron4 : Nat) / (10000 : Rat)
  | _, _ => 0

private def evalCumulativeSubCap
    (monthDays lowestMinimumWage : Nat)
    (bnrEurRon4 : Option Nat)
    (st : Art76SubCapUsage)
    (item : FringeBenefitItem)
    (rawAdm : Rat) : Verdict (Rat × Art76SubCapUsage) :=
  match item with
  | .mobility _ days _ =>
      if st.mobilityDaysUsed + days > monthDays then
        .blocked (.conflict scopeIdArt76FringeExcessDaysInMonth 760401)
      else
        .value (rawAdm, { st with mobilityDaysUsed := st.mobilityDaysUsed + days })
  | .meals daily _ =>
      if st.mealDaysUsed + daily.length > monthDays then
        .blocked (.conflict scopeIdArt76FringeExcessDaysInMonth 760401)
      else
        .value (rawAdm, { st with mealDaysUsed := st.mealDaysUsed + daily.length })
  | .lodging _ _ =>
      let fullCap : Rat := ((lowestMinimumWage * 20 : Nat) : Rat) / 100
      let rem := RatUtil.clampNonneg (fullCap - st.lodgingUsedExactBani)
      let adm := RatUtil.minRat rawAdm rem
      .value (adm, { st with lodgingUsedExactBani := st.lodgingUsedExactBani + adm })
  | .tourism _ priorYtd avgGrossOpt =>
      match avgGrossOpt with
      | none => .value (rawAdm, st)
      | some avgGross =>
          let annualRem : Rat := ((avgGross - min priorYtd avgGross : Nat) : Rat)
          let rem := RatUtil.clampNonneg (annualRem - st.tourismUsedExactBani)
          let adm := RatUtil.minRat rawAdm rem
          .value (adm, { st with tourismUsedExactBani := st.tourismUsedExactBani + adm })
  | .voluntaryPension claim =>
      let remTotal := eurAnnualRemRon 400 claim.priorUsedEurCents bnrEurRon4
      let rem := RatUtil.clampNonneg (remTotal - st.voluntaryPensionUsedExactBani)
      let adm := RatUtil.minRat rawAdm rem
      .value (adm, { st with voluntaryPensionUsedExactBani := st.voluntaryPensionUsedExactBani + adm })
  | .occupationalPension claim =>
      let remTotal := eurAnnualRemRon 400 claim.priorUsedEurCents bnrEurRon4
      let rem := RatUtil.clampNonneg (remTotal - st.occupationalPensionUsedExactBani)
      let adm := RatUtil.minRat rawAdm rem
      .value (adm, { st with occupationalPensionUsedExactBani := st.occupationalPensionUsedExactBani + adm })
  | .medical claim =>
      let remTotal := eurAnnualRemRon 400 claim.priorUsedEurCents bnrEurRon4
      let rem := RatUtil.clampNonneg (remTotal - st.medicalUsedExactBani)
      let adm := RatUtil.minRat rawAdm rem
      .value (adm, { st with medicalUsedExactBani := st.medicalUsedExactBani + adm })
  | .sport claim =>
      let remTotal := eurAnnualRemRon 100 claim.priorUsedEurCents bnrEurRon4
      let rem := RatUtil.clampNonneg (remTotal - st.sportUsedExactBani)
      let adm := RatUtil.minRat rawAdm rem
      .value (adm, { st with sportUsedExactBani := st.sportUsedExactBani + adm })
  | .earlyEducation children =>
      let newIds := children.map (·.childId)
      if newIds.any (fun cid => st.earlyEdChildIds.any (· == cid)) then
        .blocked (.outOfScope scopeIdArt76DuplicateChildAcrossItems)
      else
        .value (rawAdm, { st with earlyEdChildIds := newIds ++ st.earlyEdChildIds })
  | .telework _ => .value (0, st)
  | .preferentialInterest _ => .value (rawAdm, st)
  | .ceiDeductibleAccount .. => .value (rawAdm, st)

private def allocateOrderedLoop
    (d : Day) (monthDays lowestMinimumWage : Nat)
    (receivesMealVouchers receivesHolidayVouchers : Bool)
    (bnrEurRon4 : Option Nat) (globalCap : Rat) :
    Nat → List FringeBenefitItem → Rat → Art76SubCapUsage → List AllocatedFringeItem → Nat → Rat → Rat →
    Verdict Fringe33Result
  | _, [], _, _, accRev, totPaid, totEx, totTax =>
      .value {
        allocated := accRev.reverse
        globalCap33ExactBani := globalCap
        totalPaidBani := totPaid
        totalExemptExactBani := totEx
        totalTaxableExactBani := totTax
      }
  | outerIdx, item :: rest, remCap, st, accRev, totPaid, totEx, totTax =>
      Core.Verdict.bind
        (evalFringeItemWith fringeKeysForOrderedItems [outerIdx] d lowestMinimumWage receivesMealVouchers
          receivesHolidayVouchers bnrEurRon4 item)
        fun (gross, rawAdm) =>
          Core.Verdict.bind (evalCumulativeSubCap monthDays lowestMinimumWage bnrEurRon4 st item rawAdm)
            fun (adm, st') =>
              let ex := RatUtil.minRat remCap adm
              let tax := (gross : Rat) - ex
              let entry : AllocatedFringeItem := {
                kind := item.kind
                grossPaidBani := gross
                subCapAdmissibleExactBani := adm
                exemptWithin33CapExactBani := ex
                taxableExactBani := tax
              }
              allocateOrderedLoop d monthDays lowestMinimumWage receivesMealVouchers receivesHolidayVouchers
                bnrEurRon4 globalCap (outerIdx + 1) rest (remCap - ex) st' (entry :: accRev)
                (totPaid + gross) (totEx + ex) (totTax + tax)

/-- Public catalog rule for `Art. 76(4^1)` & `(4^2)`: allocates employer-ordered benefits within
    individual sub-caps and the monthly `33% × contractBaseSalaryBani` ceiling, supporting repeated
    categories in the employer-chosen priority order while preventing sub-cap double-dipping. -/
def evalArt76FringeOrderAndCap
    (incomeMonthDay : Day)
    (contractBaseSalaryBani : Nat)
    (receivesMealVouchers : Bool)
    (receivesHolidayVouchers : Bool)
    (bnrEurRon4 : Option Nat)
    (orderedItems : List FringeBenefitItem) : Verdict Fringe33Result :=
  match lowestActiveMinimumWageBani incomeMonthDay with
  | none => .blocked beforeWageCoverage
  | some lowestMW =>
      let (y, m, _) := Core.dayToYmd incomeMonthDay
      let mDays := daysInMonth y m
      let globalCap : Rat := ((contractBaseSalaryBani * 33 : Nat) : Rat) / 100
      allocateOrderedLoop incomeMonthDay mDays lowestMW receivesMealVouchers receivesHolidayVouchers
        bnrEurRon4 globalCap 0 orderedItems globalCap {} [] 0 0 0

/-!
## 7. Kernel-Verified Conservation & Regression Theorems
-/

private theorem rat_sub_nonneg_of_le (a b : Rat) (h : a ≤ b) : (0 : Rat) ≤ b - a := by
  have h1 : a + -a ≤ b + -a := (Rat.add_le_add_right (c := -a)).mpr h
  rw [Rat.add_neg_cancel] at h1
  rw [Rat.sub_eq_add_neg]
  exact h1

private theorem allocateOrderedLoop_conservation
    (d : Day) (monthDays lowestMW : Nat)
    (mv hv : Bool) (bnr : Option Nat) (globalCap : Rat)
    (outerIdx : Nat) (items : List FringeBenefitItem) (remCap : Rat) (st : Art76SubCapUsage)
    (acc : List AllocatedFringeItem) (totPaid : Nat) (totEx totTax : Rat) (r : Fringe33Result)
    (hSum : totEx + totTax = (totPaid : Rat))
    (hCap : totEx + remCap = globalCap)
    (hRem : (0 : Rat) ≤ remCap)
    (heval : allocateOrderedLoop d monthDays lowestMW mv hv bnr globalCap outerIdx items remCap st acc totPaid totEx totTax = .value r) :
    r.totalExemptExactBani + r.totalTaxableExactBani = (r.totalPaidBani : Rat) ∧
    r.totalExemptExactBani ≤ r.globalCap33ExactBani := by
  induction items generalizing outerIdx remCap st acc totPaid totEx totTax with
  | nil =>
      unfold allocateOrderedLoop at heval
      simp only [Verdict.value.injEq] at heval
      rw [← heval]
      refine ⟨hSum, ?_⟩
      dsimp only
      have h1 : totEx + 0 ≤ totEx + remCap := (Rat.add_le_add_left (c := totEx)).mpr hRem
      rw [Rat.add_zero, hCap] at h1
      exact h1
  | cons item rest ih =>
      unfold allocateOrderedLoop at heval
      cases h1 : evalFringeItemWith fringeKeysForOrderedItems [outerIdx] d lowestMW mv hv bnr item with
      | blocked b => simp [Core.Verdict.bind, h1] at heval
      | ask q t e => simp [Core.Verdict.bind, h1] at heval
      | value pair =>
          rcases pair with ⟨gross, rawAdm⟩
          simp only [Core.Verdict.bind, h1] at heval
          cases h2 : evalCumulativeSubCap monthDays lowestMW bnr st item rawAdm with
          | blocked b => simp [Core.Verdict.bind, h2] at heval
          | ask q t e => simp [Core.Verdict.bind, h2] at heval
          | value pair2 =>
              rcases pair2 with ⟨adm, st'⟩
              simp only [Core.Verdict.bind, h2] at heval
              have hexLe : RatUtil.minRat remCap adm ≤ remCap := RatUtil.minRat_le_left remCap adm
              have hRem' : (0 : Rat) ≤ remCap - RatUtil.minRat remCap adm := rat_sub_nonneg_of_le _ _ hexLe
              have hCap' : totEx + RatUtil.minRat remCap adm + (remCap - RatUtil.minRat remCap adm) = globalCap := by
                rw [Rat.sub_eq_add_neg]
                calc totEx + RatUtil.minRat remCap adm + (remCap + -RatUtil.minRat remCap adm)
                    = totEx + (RatUtil.minRat remCap adm + (remCap + -RatUtil.minRat remCap adm)) := by rw [Rat.add_assoc]
                  _ = totEx + (remCap + (RatUtil.minRat remCap adm + -RatUtil.minRat remCap adm)) := by
                        rw [Rat.add_left_comm (RatUtil.minRat remCap adm) remCap]
                  _ = totEx + remCap := by rw [Rat.add_neg_cancel, Rat.add_zero]
                  _ = globalCap := hCap
              have hSum' : totEx + RatUtil.minRat remCap adm + (totTax + ((gross : Rat) - RatUtil.minRat remCap adm)) =
                  ((totPaid + gross : Nat) : Rat) := by
                rw [Rat.natCast_add, ← hSum, Rat.sub_eq_add_neg]
                calc totEx + RatUtil.minRat remCap adm + (totTax + ((gross : Rat) + -RatUtil.minRat remCap adm))
                    = totEx + (RatUtil.minRat remCap adm + (totTax + ((gross : Rat) + -RatUtil.minRat remCap adm))) := by
                        rw [Rat.add_assoc]
                  _ = totEx + (totTax + (RatUtil.minRat remCap adm + ((gross : Rat) + -RatUtil.minRat remCap adm))) := by
                        rw [Rat.add_left_comm (RatUtil.minRat remCap adm) totTax]
                  _ = totEx + (totTax + ((gross : Rat) + (RatUtil.minRat remCap adm + -RatUtil.minRat remCap adm))) := by
                        rw [Rat.add_left_comm (RatUtil.minRat remCap adm) (gross : Rat)]
                  _ = totEx + (totTax + (gross : Rat)) := by
                        rw [Rat.add_neg_cancel, Rat.add_zero]
                  _ = totEx + totTax + (gross : Rat) := by
                        rw [Rat.add_assoc]
              exact ih (outerIdx + 1) (remCap - RatUtil.minRat remCap adm) st' _ (totPaid + gross)
                (totEx + RatUtil.minRat remCap adm) (totTax + ((gross : Rat) - RatUtil.minRat remCap adm))
                hSum' hCap' hRem' heval

/-- Universal conservation theorem for `evalArt76FringeOrderAndCap`:
    for ANY employer-ordered list of `Art. 76(4^1)` benefits (including repeated categories),
    `totalExemptExactBani + totalTaxableExactBani = totalPaidBani` AND `totalExemptExactBani ≤ globalCap33ExactBani`. -/
theorem art76_fringe_order_universal_conservation
    (d : Day) (baseSal : Nat) (mv hv : Bool) (bnr : Option Nat)
    (items : List FringeBenefitItem) (r : Fringe33Result)
    (h : evalArt76FringeOrderAndCap d baseSal mv hv bnr items = .value r) :
    r.totalExemptExactBani + r.totalTaxableExactBani = (r.totalPaidBani : Rat) ∧
    r.totalExemptExactBani ≤ r.globalCap33ExactBani := by
  unfold evalArt76FringeOrderAndCap at h
  cases hm : lowestActiveMinimumWageBani d with
  | none => rw [hm] at h; cases h
  | some mw =>
      rw [hm] at h
      dsimp only at h
      have hCapNonneg : (0 : Rat) ≤ ((baseSal * 33 : Nat) : Rat) / 100 := by
        rw [Rat.div_def]
        exact Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)
      exact allocateOrderedLoop_conservation d _ mw mv hv bnr _ 0 items _ {} [] 0 0 0 r
        (by decide +kernel) (Rat.zero_add _) hCapNonneg h

/-- Kernel-verified regression bundle covering `Art. 76(1)-(14)` statutory boundaries:
    - `Art. 76(5)` imputed benefit -> `0` taxable; `HG pct. 12(5)-(6)` 1.7%/mo mixed vehicle proration.
    - `Art. 76(4)(n)` installation allowance capped at 1 hiring salary; `(4)(o)` foreign work DTT/PE rules.
    - `Art. 76(2)(k)` & `(6)` delegation 2.5x/3-salary ceiling + expense-report month + `CPF Art. 155(2)` Nov -> Dec 21/19.
    - `Art. 76(2)(m)` & `(4)(j)` & `(7)` director 12-hour gate + at-payment withholding.
    - `Art. 76(8)-(14)` tourism, `OUG 8/2026` occupational pension gate, documented multi-month allocation, and loan/deposit interest.
    - `Art. 76(4^2)` repeated category ordering without sub-cap double-dipping.
    - `Art. 76(2)(l)` delegation vs secondment timing, unknown vehicle value, commute-only use, loan months and reimbursed tourism. -/
theorem art76_kernel_checks :
    -- 1. Art. 76(5) imputed benefit -> 0 taxable; non-imputed partial payment -> difference taxable
    (evalArt76QualificationAndExemptions (.benefitInCashOrKindArt76_3 .assetOrGoodsBelowMarketArt76_3b (some true) 50000 0) =
      .value ⟨.exemptImputedToEmployeeArt76_5, some false, some 50000, some 50000, some 0, some false, []⟩) ∧
    -- 2. Vehicle 1.7%/mo owned 100,000 lei (10,000,000 bani), 50% deduct = false, mixed 200/1000 km -> 340 lei (34,000 bani)
    (evalArt76QualificationAndExemptions (.companyVehiclePersonalUse (some 10000000) none (some false) (some false) true (some 200) (some 1000)) =
      .value ⟨.taxableBenefitArt76_3, some true, some 34000, some 0, some 34000, some true, []⟩) ∧
    -- 3. Art. 76(2)(k) & (6) delegation: Nov 2026 approval -> CPF Art. 155(2) due 2026-12-21; 2025-11 -> 2025-12-19
    (evalArt76TravelAllowances {
      category := .employeeDelegationArt76_2k_6 500000 (some 2300) 2026 11
      travelYear := 2026, travelMonth := 10, workingDaysInMonth := 22, travelDaysInMonth := 10
      allowancePaidBani := 70000, transportAndLodgingBani := 120000
      filingRegime := .domesticEmployerMonthlyArt80_1
    } = .value {
      dailyMultiplierCapBani := some 57500
      threeSalaryMonthlyCapBani := some ((3 * 500000 * 10 : Nat) / (22 : Rat))
      nonTaxableAllowanceCeilingExactBani := 57500
      nonTaxableAllowanceExactBani := 57500
      taxableAllowanceExcessExactBani := 12500
      exemptTransportAndLodgingBani := 120000
      withholdingTiming := .cumulativeInExpenseReportApprovalMonthArt76_6
      attributedYear := 2026, attributedMonth := 11
      taxFiler := .payer, paymentDeadlineDay := some (ymd 2026 12 21)
    }) ∧
    -- 4. Art. 76(4)(j) director <=12h -> 0 non-taxable ceiling
    (evalArt76TravelAllowances {
      category := .directorOrManagerTravelArt76_2m_7 1000000 (some 2300) (some false) 2025 11
      travelYear := 2025, travelMonth := 11, workingDaysInMonth := 20, travelDaysInMonth := 1
      allowancePaidBani := 5000, transportAndLodgingBani := 0
      filingRegime := .domesticEmployerMonthlyArt80_1
    } = .value {
      dailyMultiplierCapBani := some 0
      threeSalaryMonthlyCapBani := some 0
      nonTaxableAllowanceCeilingExactBani := 0
      nonTaxableAllowanceExactBani := 0
      taxableAllowanceExcessExactBani := 5000
      exemptTransportAndLodgingBani := 0
      withholdingTiming := .withheldAtEachPaymentArt76_7
      attributedYear := 2025, attributedMonth := 11
      taxFiler := .payer, paymentDeadlineDay := some (ymd 2025 12 19)
    }) ∧
    -- 5. Art. 76(9) OUG 8/2026 pre-Mar 2026 occupational pension blocked outOfScope
    (evalArt76BenefitMonthAttribution {
      benefit := .pensionContributionArt76_9 true (ymd 2026 2 15) (some true) [⟨2026, 2⟩]
      totalAmountBani := 50000, filingRegime := .domesticEmployerMonthlyArt80_1
    } = .blocked (.outOfScope scopeIdArt76OccupationalBeforeStart)) ∧
    -- 6. Art. 76(4^2) repeated lodging items share the 20% * 4,050 = 810 lei (81,000 bani) monthly sub-cap
    (match evalArt76FringeOrderAndCap (ymd 2026 3 15) 1000000 false false none [
      .lodging 60000 (some true),
      .lodging 50000 (some true)
    ] with
    | .value r => r.totalPaidBani == 110000 && r.totalExemptExactBani == 81000 && r.totalTaxableExactBani == 29000
    | _ => false) = true ∧
    -- 7. Art. 76(2)(l): the same excess follows (6) for a delegation and (7) for a secondment
    ([true, false].map fun isDel =>
      match evalArt76TravelAllowances {
        category := .nonResidentEmployerEmployeeInRoArt76_2l (some 17500) isDel 2026 11
        travelYear := 2026, travelMonth := 10, workingDaysInMonth := 22, travelDaysInMonth := 4
        allowancePaidBani := 90000, transportAndLodgingBani := 0
        filingRegime := .domesticEmployerMonthlyArt80_1
      } with
      | .value r => some (r.taxableAllowanceExcessExactBani, r.withholdingTiming, r.paymentDeadlineDay)
      | _ => none) =
      [some (20000, .cumulativeInExpenseReportApprovalMonthArt76_6, some (ymd 2026 12 21)),
       some (20000, .withheldAtEachPaymentArt76_7, some (ymd 2026 12 21))] ∧
    -- 8. An exempt vehicle keeps its unknown value blank; a taxable one asks for the missing facts; commuting is no benefit
    (evalArt76QualificationAndExemptions (.companyVehiclePersonalUse none none (some true) none true none none) =
      .value ⟨.exemptUnderArt76_4, some false, none, none, some 0, some false, []⟩) ∧
    (evalArt76QualificationAndExemptions (.companyVehiclePersonalUse none none (some false) (some false) true none none) =
      .blocked (.missing [factKeyArt76VehicleOwnedVal, factKeyArt76VehicleRentVal, factKeyArt76VehiclePersonalKm, factKeyArt76VehicleTotalKm])) ∧
    (evalArt76QualificationAndExemptions (.companyVehiclePersonalUse none none (some false) (some false) true (some 0) none) =
      .value ⟨.noPersonalUseBenefitArt76_3a, some false, some 0, some 0, some 0, some false, []⟩) ∧
    -- 9. Art. 76(13) several loan due months keep their own amounts; Art. 76(8) reimbursement after approval
    ((match evalArt76BenefitMonthAttribution {
        benefit := .preferentialInterestArt76_13 (.loanDueMonths [⟨2026, 5⟩, ⟨2026, 6⟩])
        totalAmountBani := 30000, filingRegime := .domesticEmployerMonthlyArt80_1
      } with
      | .value r => some (r.attributedMonthCount, r.perMonthAllocatedBani)
      | _ => none) = some (2, none)) ∧
    ((match evalArt76BenefitMonthAttribution {
        benefit := .tourismArt76_8 2026 6 (some true) (some 2026) (some 5)
        totalAmountBani := 250000, filingRegime := .domesticEmployerMonthlyArt80_1
      } with
      | .value r => some (r.firstAttributedMonth, r.perMonthAllocatedBani)
      | _ => none) = some (5, some 250000)) := by
  decide +kernel

private def secondmentMonth (travelYear travelMonth paymentYear paymentMonth : Nat) : Art76TravelFacts := {
  category := .employeeSecondmentOrMobileArt76_2k_7 500000 (some 2300) paymentYear paymentMonth
  travelYear := travelYear, travelMonth := travelMonth, workingDaysInMonth := 22, travelDaysInMonth := 10
  allowancePaidBani := 70000, transportAndLodgingBani := 0
  filingRegime := .domesticEmployerMonthlyArt80_1
}

private def depositInterestMonth (year month : Nat) : Art76AttributionFacts := {
  benefit := .preferentialInterestArt76_13 (.depositCreditedMonth year month)
  totalAmountBani := 10000, filingRegime := .domesticEmployerMonthlyArt80_1
}

/-- The month before and the first month the stored text of `Art. 76` covers.
    - A secondment of December 2024 is before coverage, also when it is paid in January 2025. The same of
      January 2025, paid in January 2025, is taxed on `125 lei` above the ceiling of `575 lei`, due on
      `2025-02-25`.
    - A January 2025 secondment paid in December 2024 is before coverage: the allowance is taxed in the
      month of payment (`Art. 76(7)`). With no per diem stated the answer is the same, and the per diem is
      not asked.
    - Deposit interest credited in December 2024 is before coverage, and in January 2025 it is attributed
      to that month. Months that reach back to December 2024 are before coverage.
    - The `33%` ceiling reads the minimum wage, so December 2024 is before the first stored wage. -/
theorem art76_first_covered_month :
    evalArt76TravelAllowances (secondmentMonth 2024 12 2025 1) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    Core.Verdict.map (fun r => (r.nonTaxableAllowanceCeilingExactBani, r.taxableAllowanceExcessExactBani, r.paymentDeadlineDay))
      (evalArt76TravelAllowances (secondmentMonth 2025 1 2025 1)) =
      .value (57500, 12500, some (ymd 2025 2 25)) ∧
    evalArt76TravelAllowances (secondmentMonth 2025 1 2024 12) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt76TravelAllowances { secondmentMonth 2025 1 2024 12 with
      category := .employeeSecondmentOrMobileArt76_2k_7 500000 none 2024 12 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt76BenefitMonthAttribution (depositInterestMonth 2024 12) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    Core.Verdict.map (fun r => (r.firstAttributedYear, r.firstAttributedMonth))
      (evalArt76BenefitMonthAttribution (depositInterestMonth 2025 1)) = .value (2025, 1) ∧
    evalArt76BenefitMonthAttribution {
      benefit := .preferentialInterestArt76_13 (.loanDueMonths [⟨2025, 1⟩, ⟨2024, 12⟩])
      totalAmountBani := 10000, filingRegime := .domesticEmployerMonthlyArt80_1
    } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt76FringeOrderAndCap (ymd 2024 12 31) 1000000 false false none [] =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Nested row indices `[outerIdx, innerIdx]` on `ordered_items` early education and ordered `missingFacts` on `Art. 76` qualification. -/
theorem art76_input_fact_and_nested_row_indices :
    evalArt76FringeOrderAndCap (ymd 2026 7 15) 1000000 false false none [
      .lodging 50000 (some true),
      .earlyEducation [⟨1, 100000, 150000, some true⟩, ⟨2, 100000, 150000, none⟩]
    ] = .blocked (.missing [.inputFact "ordered_items_early_education_children_documented_single_parent_and_employer" [1, 1]]) ∧
    (match evalArt76QualificationAndExemptions (.foreignWorkDependentArt76_4o 500000 none none none none) with
     | .value r => r.status == .needsEvidence &&
         r.missingFacts == [.inputFact "item_foreign_work_dependent_art76_4o_paid_by_ro_resident_or_ro_permanent_establishment" []]
     | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art76
