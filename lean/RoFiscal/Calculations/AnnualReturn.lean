-- ABOUTME: Gold D212 Annual Engine unifying Spec A and Opus Spec B while fixing all 5 audited statutory bugs.
-- ABOUTME: Models Legea 227/2015 + Legea 141/2025 Art. VII(1)(c) with exact Rat arithmetic, Verdict trees, and kernel proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Core.Dated
import RoFiscal.Parameters.Income
import RoFiscal.Parameters.Payroll
import RoFiscal.Articles.Art58_72s1
import RoFiscal.Articles.Art94_97
import RoFiscal.Articles.Art118_123
import RoFiscal.Articles.Art153_183_Cass

namespace RoFiscal.Calculations.AnnualReturn

open RoFiscal.Core

/-!
# Gold D212 Annual Engine (`AnnualReturn`)

Synthesizes the strengths of blind formalizations `D212_SpecA` and `D212_SpecB` while
resolving all five statutory bugs uncovered by equivalence arbitration (`D212_Equiv`) and live audit:

1. **Bug 1 fixed (SpecA)**: `Art. 148(3)` & `Art. 118(2^2)` — non-salaried taxpayers cumulate
   `max pfaNet 0 + ipNet` for CAS and deduct CAS pro-rata (`casDue * pfaNet / casCumul`).
2. **Bug 2 fixed (SpecA)**: `Legea 141/2025 Art. VII(1)(c)` — dividend withholding rate is
   governed by the *distribution* year (`≤ 2025` -> 10%, `≥ 2026` -> 16%, or `explicitWithheldBani`),
   not the payment income year.
3. **Bug 3 fixed (Opus)**: `Art. 150(1)` — pensioners and own-pension-system insured persons
   are exempt from CAS on PFA and IP income (`casBase = 0`, `casDue = 0`).
4. **Bug 4 fixed (Opus)**: `Art. 150(2)` — salaried employees (`salaryBani > 0`) are exempt
   from CAS on IP income (`ipForCas = 0`).
5. **Bug 5 fixed (Opus CRITICAL)**: `Art. 118(2)(b), (2^4)` — when `pfaNet ≤ 0`, both
   `deductibleCas` and `deductibleCass` are `0` (never a negative `casShare`), so a PFA fiscal
   loss paired with positive IP income can NEVER yield positive taxable income or income tax.
-/

/-! ## 1. Statutory Constants, Tax Year, & Minimum Wage Selector (`Art. 135^1(3)`) -/

/-- L1 statutory gap identifier: `Art. 68(5) lit. n)` cross-references repealed `Art. 27(7) lit. b)`. -/
def refIdArt68_5_n_Art27_7_b : Nat := 680514

/-- The two `Art. 170(1)` rule sets of the annual return, each named by its first income year:
    income of 2025 (PFA CASS cap of 60 MW) and income from 2026 on (cap of 72 MW). -/
inductive TaxYear where
  | y2025
  | y2026
deriving DecidableEq, Repr

/-- The first income year of a rule set. -/
def TaxYear.toNat : TaxYear → Nat
  | .y2025 => 2025
  | .y2026 => 2026

/-- Art. 170(1) Bucket A PFA annual CASS cap multiplier of a rule set: 60 MW or 72 MW. -/
def TaxYear.pfaCassCapMultiplier : TaxYear → Nat
  | .y2025 => 60
  | .y2026 => 72

/-- The rule set of an income year: the one whose `Art. 170(1)` cap the dated schedule
    `cassCeilingInMinimumWages` holds on 1 January of that year. A year before the
    schedule starts is blocked with `beforeCoverage`. `Legea 239/2025 Art. XIII alin. (2) lit. b)`
    applies the 72 MW cap from income of 2026 and sets no end, so a later year keeps it. -/
def ruleSetForIncomeYear (incomeYear : Nat) : Verdict TaxYear :=
  (RoFiscal.Parameters.Income.cassCeilingInMinimumWages.eval (ymd incomeYear 1 1)).bind
    fun capMultiplier =>
      if capMultiplier = TaxYear.y2025.pfaCassCapMultiplier then .value .y2025 else .value .y2026

/-- Every income year gets the rule set that carries the cap of the schedule. A schedule step with
    a third cap makes this false, so the build stops until that cap has a rule set. -/
theorem ruleSetForIncomeYear_ceiling (incomeYear : Nat) (y : TaxYear)
    (h : ruleSetForIncomeYear incomeYear = .value y) :
    RoFiscal.Parameters.Income.cassCeilingInMinimumWages.eval (ymd incomeYear 1 1) =
      .value y.pfaCassCapMultiplier := by
  unfold ruleSetForIncomeYear at h
  rw [cassCeiling_eval] at h ⊢
  by_cases h1 : ymd incomeYear 1 1 < ymd 2025 1 1
  · simp [h1, Verdict.bind] at h
  · by_cases h2 : ymd incomeYear 1 1 < ymd 2026 1 1
    · simp [h1, h2, Verdict.bind, TaxYear.pfaCassCapMultiplier] at h
      simp [h1, h2, ← h, TaxYear.pfaCassCapMultiplier]
    · simp [h1, h2, Verdict.bind, TaxYear.pfaCassCapMultiplier] at h
      simp [h1, h2, ← h, TaxYear.pfaCassCapMultiplier]

/-- Income of 2024 is before coverage, 2025 has the 60 MW rule set, 2026 and 2027 the 72 MW one. -/
theorem ruleSetForIncomeYear_beforeCoverage :
    ruleSetForIncomeYear 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) := by decide +kernel

theorem ruleSetForIncomeYear_sixtyWages : ruleSetForIncomeYear 2025 = .value .y2025 := by
  decide +kernel

theorem ruleSetForIncomeYear_seventyTwoWages : ruleSetForIncomeYear 2026 = .value .y2026 := by
  decide +kernel

theorem ruleSetForIncomeYear_afterLastStep : ruleSetForIncomeYear 2027 = .value .y2026 := by
  decide +kernel

/-- Art. 138 lit. a): 25% CAS rate, read from `Parameters.Payroll.casEmployeeRate`. -/
def d212CasRate : Rate := RoFiscal.Parameters.Payroll.casEmployeeRate.earliest.value

/-- Art. 64(1) & Art. 123(1): 10% personal income tax rate, read from `Art58_72s1.incomeTaxRate`. -/
def evalD212IncomeTaxRate : Rate := RoFiscal.Articles.Art58_72s1.incomeTaxRate

/-- Art. 118(4): 70% annual cap on carried-forward prior fiscal losses, read from `Art118_123`. -/
def d212LossCapRate : Rate := RoFiscal.Articles.PitSscResidual.lossCarryforwardCapRate

/-- Dividend tax rate of `Art. 97(7)` for dividends distributed in a year, read from the dated
    schedule: `10%` from 1 January 2025 (`OUG 156/2024 Art. LXIV pct. 9`) and `16%` from 1 January 2026
    (`Legea 141/2025 Art. II pct. 5`). A year before the schedule starts is before coverage.
    `evalAnnualReturn` uses `dividendRateForDistribution` instead, which also
    handles modified-FY interim exceptions (`OUG 156/2024 Art. LXV(5)`, `Legea 141/2025 Art. VII(2)`)
    and blocks unsupported pre-2025 distributions lacking withholding evidence. -/
def evalDividendRateForDistributedYear (distributedYear : Nat) : Verdict Rate :=
  RoFiscal.Parameters.Income.dividendTaxRate.eval (ymd distributedYear 1 1)

/-- Exact nonnegative clamp `max(0, q)` on core Lean `Rat`. -/
def ratMaxZero (q : Rat) : Rat :=
  RatUtil.clampNonneg q

/-- Exact minimum of two `Rat` values. -/
def ratMin (a b : Rat) : Rat :=
  RatUtil.minRat a b

/-- Total structural sum over `List Rat`. -/
def sumRats : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRats xs

/-- Minimum wage schedule for an income year (Jan 1 statutory value + optional mid-year hike). -/
structure D212MinimumWageSchedule where
  jan1Bani : Nat
  midYearBani : Option Nat := none
deriving DecidableEq, Repr

/-- Art. 135^1(3): always select the gross national minimum wage in force on January 1. -/
def d212MinimumWageBani (s : D212MinimumWageSchedule) : Nat :=
  s.jan1Bani

/-- Reference Jan 1 minimum wage schedule: 4,050 RON = 405,000 bani. -/
def d212MinimumWage4050 : D212MinimumWageSchedule :=
  { jan1Bani := 405000, midYearBani := none }

/-! ## 2. Unified Input & Output Types (`AnnualReturnFacts`, `D212Result`) -/

/-- A dividend distribution with distribution year, optional payment status, optional explicit withholding,
    and optional modified-fiscal-year interim metadata (`OUG 156/2024 Art. LXV(5)`, `Legea 141/2025 Art. VII(2)`).
    - `paidInIncomeYear = none` and `grossBani > 0` blocks with `.missing [.dividendPaidStatus]`.
    - `paidInIncomeYear = some false` or `distributedYear < 2018` contributes `0` to Bucket B CASS (`Art. 170(4)(d)`).
    - Rate follows `statutoryDividendRatePctFor d`, overridden by `explicitWithheldBani` when provided. -/
structure DividendDistribution where
  grossBani : Nat
  distributedYear : Nat
  paidInIncomeYear : Option Bool := none
  explicitWithheldBani : Option Nat := none
  distributingEntityFiscalYearStartYear : Option Nat := none
  isInterimDistribution : Bool := false
deriving DecidableEq, Repr

/-- Whether `interimDividendTaxRate` carries a prior-year transitional step for distributions made in `distributedYear`. -/
private def hasPriorYearInterimDividendTransition (distributedYear : Nat) : Bool :=
  distributedYear > 0 &&
  match RoFiscal.Parameters.Income.interimDividendTaxRate.on (ymd ((distributedYear - 1 : Nat) : Int) 1 1) with
  | .inForce (some _) _ => true
  | _ => false

/-- Effective statutory dividend withholding rate in percent (`Art. 97(7)`, `OUG 156/2024 Art. LXV(5)`,
    `Legea 141/2025 Art. VII(1)(c),(2)`, `G05`):
    - Interim distribution in a transition year missing `distributingEntityFiscalYearStartYear` (`none`) blocks
      with `.blocked (.missing [.historicalText 97 7])` instead of silently assuming `16%`/`10%`.
    - An interim distribution in the year after the one in which its fiscal year began takes the dated
      schedule `interimDividendTaxRate` on 1 January of that first year: the `8%` of
      `OUG 156/2024 Art. LXV(5)` for 2024 and the `10%` of `Legea 141/2025 Art. VII(2)` for 2025.
    - Otherwise, and when that schedule holds no rate for the year, the percent of the dated schedule
      `dividendTaxRate` for the year of distribution, which is before coverage for a year before 2025. -/
def statutoryDividendRatePctFor (d : DividendDistribution) : Verdict Nat :=
  let byDistributionYear :=
    (evalDividendRateForDistributedYear d.distributedYear).map (fun rate => rate.num * 100 / rate.den)
  if d.isInterimDistribution && d.distributingEntityFiscalYearStartYear.isNone &&
      hasPriorYearInterimDividendTransition d.distributedYear then
    .blocked (.missing [.historicalText 97 7])
  else match d.isInterimDistribution, d.distributingEntityFiscalYearStartYear with
  | true, some fyStart =>
      if d.distributedYear == fyStart + 1 then
        match RoFiscal.Parameters.Income.interimDividendTaxRate.eval (ymd fyStart 1 1) with
        | .value (some rate) => .value (rate.num * 100 / rate.den)
        | _ => byDistributionYear
      else byDistributionYear
  | _, _ => byDistributionYear

/-- The schedule gives the `10%` of `OUG 156/2024 Art. LXIV pct. 9` for dividends distributed in 2025
    and the `16%` of `Legea 141/2025 Art. II pct. 5` from 1 January 2026, and nothing before 2025. -/
theorem dividendTaxRate_eval (d : Day) :
    RoFiscal.Parameters.Income.dividendTaxRate.eval d =
      if d < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
      else if d < ymd 2026 1 1 then .value { num := 1, den := 10, den_pos := by decide }
      else .value { num := 4, den := 25, den_pos := by decide } := by
  unfold Schedule.eval Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Income.dividendTaxRate, List.foldl,
    Option.any_none, Bool.false_eq_true, ite_false]
  by_cases h1 : d < ymd 2025 1 1
  · simp [h1]
  · by_cases h2 : d < ymd 2026 1 1
    · have h3 : ¬ ymd 2026 1 1 ≤ d := Int.not_le.mpr h2
      simp [h1, h2, h3]
    · have h3 : ymd 2026 1 1 ≤ d := Int.not_lt.mp h2
      simp [h1, h2, h3]

theorem dividendRateForDistributedYear_2025 :
    evalDividendRateForDistributedYear 2025 = .value { num := 1, den := 10, den_pos := by decide } := by
  decide +kernel

theorem dividendRateForDistributedYear_2026 :
    evalDividendRateForDistributedYear 2026 = .value { num := 4, den := 25, den_pos := by decide } := by
  decide +kernel

/-- Outside the interim exceptions, the percent the annual return applies is the rate of the dated
    schedule for the year of distribution: 10 for 2025, 16 from 2026, and before coverage earlier.
    `dividendRateForDistribution` takes its percent from `statutoryDividendRatePctFor`. -/
theorem statutoryDividendRatePctFor_scheduled :
    statutoryDividendRatePctFor { grossBani := 0, distributedYear := 2024 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    statutoryDividendRatePctFor { grossBani := 0, distributedYear := 2025 } = .value 10 ∧
    statutoryDividendRatePctFor { grossBani := 0, distributedYear := 2026 } = .value 16 ∧
    statutoryDividendRatePctFor { grossBani := 0, distributedYear := 2027 } = .value 16 := by
  decide +kernel

/-- Interim dividends paid in the year after their fiscal year began take the dated interim schedule:
    8 for a fiscal year that began in 2024, 10 for one that began in 2025, and the rate of the
    distribution date for one that began in 2026, for which no interim rate is stored. Interim
    statements of 2023 paid in 2024 stay before coverage. -/
theorem statutoryDividendRatePctFor_interim :
    let interim (fy year : Nat) : DividendDistribution :=
      { grossBani := 0, distributedYear := year, isInterimDistribution := true, distributingEntityFiscalYearStartYear := some fy }
    statutoryDividendRatePctFor (interim 2024 2025) = .value 8 ∧
    statutoryDividendRatePctFor (interim 2025 2026) = .value 10 ∧
    statutoryDividendRatePctFor (interim 2026 2027) = .value 16 ∧
    statutoryDividendRatePctFor (interim 2025 2025) = .value 10 ∧
    statutoryDividendRatePctFor (interim 2023 2024) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Dividends distributed in 2024 are before the schedule's coverage. -/
theorem dividendRateForDistributedYear_before_coverage :
    evalDividendRateForDistributedYear 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Exact dividend withholding tax `Rate` of a `DividendDistribution`: the percent of
    `statutoryDividendRatePctFor`, with its blocker for a distribution before coverage or an interim one
    without the fiscal year of its statements. -/
def dividendRateForDistribution (d : DividendDistribution) : Verdict Rate :=
  (statutoryDividendRatePctFor d).map fun pct => { num := pct, den := 100, den_pos := by decide }

/-- Exact dividend withholding tax in bani (`Art. 97(7)`, `OUG 156/2024 Art. LXV(5)`,
    `Legea 141/2025 Art. VII(1)(c),(2)`): the amount withheld when it is stated, else the rate of
    `dividendRateForDistribution` with its blocker. -/
def DividendDistribution.withholdingExactBani (d : DividendDistribution) : Verdict Rat :=
  match d.explicitWithheldBani with
  | some w => .value (w : Rat)
  | none => (dividendRateForDistribution d).map fun rate => rate.exactBani (d.grossBani : Int)

/-- Exact net paid dividend entering Bucket B CASS cumulation (`Art. 170(4)(d)`).
    Excludes unpaid dividends and dividends distributed before 2018. -/
def DividendDistribution.netForCassExactBani (d : DividendDistribution) : Verdict Rat :=
  match d.paidInIncomeYear with
  | some true =>
      if d.distributedYear < 2018 then .value 0
      else d.withholdingExactBani.map fun wh => ratMaxZero ((d.grossBani : Rat) - wh)
  | _ => .value 0

/-- Net paid dividend using `Art. 66` whole-leu half-down rounded withholding when `explicitWithheldBani = none` (`G04`). -/
def DividendDistribution.netForCassRoundedArt66Bani (d : DividendDistribution) : Verdict Rat :=
  match d.paidInIncomeYear with
  | some true =>
      if d.distributedYear < 2018 then .value 0
      else
        let wh : Verdict Rat :=
          match d.explicitWithheldBani with
          | some w => .value (w : Rat)
          | none => (dividendRateForDistribution d).map fun rate =>
              (roundArt66HalfDownRat (rate.exactBani (d.grossBani : Int)) : Rat)
        wh.map fun w => ratMaxZero ((d.grossBani : Rat) - w)
  | _ => .value 0

/-- Net paid dividend using whole-leu half-up rounded withholding when `explicitWithheldBani = none` (`G04`). -/
def DividendDistribution.netForCassRoundedHalfUpBani (d : DividendDistribution) : Verdict Rat :=
  match d.paidInIncomeYear with
  | some true =>
      if d.distributedYear < 2018 then .value 0
      else
        let wh : Verdict Rat :=
          match d.explicitWithheldBani with
          | some w => .value (w : Rat)
          | none => (dividendRateForDistribution d).map fun rate =>
              (roundHalfUpRat (rate.exactBani (d.grossBani : Int)) : Rat)
        wh.map fun w => ratMaxZero ((d.grossBani : Rat) - w)
  | _ => .value 0

/-- Dividend withholding attributable to paid dividends. -/
def DividendDistribution.withholdingPaidExactBani (d : DividendDistribution) : Verdict Rat :=
  match d.paidInIncomeYear with
  | some true => d.withholdingExactBani
  | _ => .value 0

/-- Dividend withholding attributable to distributed-but-unpaid dividends (due Jan 25, excluded from CASS). -/
def DividendDistribution.withholdingUnpaidExactBani (d : DividendDistribution) : Verdict Rat :=
  match d.paidInIncomeYear with
  | some false => d.withholdingExactBani
  | _ => .value 0

/-- The sum over the dividends of an amount each resolves to. A dividend whose amount is blocked adds
    nothing here: `evalAnnualReturnAtJanuaryWage` answers that blocker before it calls the core that sums
    (`hasHistoricalPreCoverageDividendMissingEvidence`, `hasMissingInterimDividendFiscalYear`). -/
def sumDividendAmounts (amount : DividendDistribution → Verdict Rat) (divs : List DividendDistribution) : Rat :=
  sumRats (divs.map fun d => match amount d with
    | .value v => v
    | _ => 0)

/-- A distribution of 2024 is before the coverage of the dividend rate, so its withholding is too. -/
theorem withholding_keeps_dividend_coverage :
    DividendDistribution.withholdingExactBani { grossBani := 1000000, distributedYear := 2024 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    DividendDistribution.withholdingExactBani { grossBani := 1000000, distributedYear := 2025 } = .value 100000 ∧
    DividendDistribution.withholdingExactBani
      { grossBani := 1000000, distributedYear := 2024, explicitWithheldBani := some 50000 } = .value 50000 := by
  decide +kernel

/-- True iff any dividend has `distributedYear > incomeYear` (chronologically impossible). -/
def hasFutureDividendDistribution (incomeYear : Nat) (divs : List DividendDistribution) : Bool :=
  divs.any (fun d => decide (incomeYear < d.distributedYear))

/-- True iff any dividend supplies `explicitWithheldBani = some w` with `w > grossBani`. -/
def hasExcessiveDividendWithholding (divs : List DividendDistribution) : Bool :=
  divs.any (fun d =>
    match d.explicitWithheldBani with
    | some w => decide (d.grossBani < w)
    | none => false)

/-- True iff any dividend with `grossBani > 0` has unknown payment status (`paidInIncomeYear = none`). -/
def hasUnknownDividendPayment (divs : List DividendDistribution) : Bool :=
  divs.any (fun d => d.paidInIncomeYear.isNone && decide (0 < d.grossBani))

/-- True iff any 2025/2026 interim dividend with `grossBani > 0` and no `explicitWithheldBani`
    omits `distributingEntityFiscalYearStartYear` (`Legea 141/2025 Art. VII(1)(c),(h),(2)`, `G05`). -/
def hasMissingInterimDividendFiscalYear (divs : List DividendDistribution) : Bool :=
  divs.any (fun d =>
    d.isInterimDistribution &&
    d.distributingEntityFiscalYearStartYear.isNone &&
    d.explicitWithheldBani.isNone &&
    decide (0 < d.grossBani) &&
    hasPriorYearInterimDividendTransition d.distributedYear)

/-- True iff any pre-2025 dividend (`distributedYear < 2025`, covering BOTH unpaid 2018–2024 and
    pre-2018 `≤ 2017` paid/unpaid distributions) with `grossBani > 0` lacks `explicitWithheldBani`.
    No rate is stored for such a distribution, so the annual return answers it with `beforeCoverage`. -/
def hasHistoricalPreCoverageDividendMissingEvidence (divs : List DividendDistribution) : Bool :=
  divs.any (fun d =>
    decide (d.distributedYear < 2025) && -- statutory-date: OUG nr. 156/2024 Art. LXIV pct. 9, Art. LXV(4)
    decide (0 < d.grossBani) &&
    d.explicitWithheldBani.isNone)

/-- An expense whose Art. 68(4) lit. j) business-purpose nexus is open-textured / disputed. -/
structure D212DisputedExpense where
  expenseId : Nat
  amountBani : Nat
deriving DecidableEq, Repr

/-- Unified D212 Gold annual taxpayer input facts covering Bucket A (PFA sistem real),
    Bucket B (c)-h) + dividends), CAS exemptions (`Art. 150(1)-(2)`), CASS floor exemptions
    (`Art. 174(7)-(8)`), and open-textured / L1-gap triggers. -/
structure AnnualReturnFacts where
  -- Bucket A (PFA sistem real, Art. 68 & Art. 118)
  pfaGrossBani : Nat := 0
  pfaDeductibleBani : Nat := 0
  /-- Art. 118(4) carried-forward prior fiscal losses (`Nat` prevents negative carried losses by construction). -/
  priorLossCarryforwardBani : Nat := 0
  disputedExpense : Option D212DisputedExpense := none
  /-- Positive non-bank FX loan interest triggers L1 gap `.blocked (.unresolvedRef 680514)`. -/
  fxLoanInterestBani : Option Nat := none
  -- CAS options & Art. 150(1)-(2) / Art. 174(7)-(8) status
  /-- Art. 148(2),(4) elected CAS base; `none` uses statutory minimum, `some c` opts in with floor `>= 12 MW`. -/
  casElectedBani : Option Nat := none
  /-- Art. 150(1) CAS exemption for pensioners or own pension system (e.g., CAA lawyers). -/
  casExemptPensionerOrOwnSystem : Bool := false
  /-- Annual gross salary (`Art. 150(2)`: `> 0` exempts IP from CAS; `Art. 174(7)(a)`: `>= 6 MW` waives PFA CASS floor). -/
  salaryBani : Nat := 0
  /-- Annual pension (`Art. 150(1)`: `> 0` exempts PFA & IP from CAS; `Art. 174(7)(c)`: `> 0` waives PFA CASS floor). -/
  pensionBani : Nat := 0
  /-- Art. 174(8): prior-year exemption under Art. 154(1)(a),(b),(e),(f) or Art. 180 opt-in. -/
  exemptPreviousYear : Bool := false
  -- Bucket B (Art. 155(1) lit. c)-h) & Art. 170(2)-(5), Art. 174^1)
  ipNetBani : Nat := 0
  associationsNetBani : Nat := 0
  rentsNetBani : Nat := 0
  dividends : List DividendDistribution := []
  otherInvestmentsNetBani : Nat := 0
  agricultureNetBani : Nat := 0
  otherSourcesBani : Nat := 0
  /-- Art. 170(5): Art. 93 & Art. 105 non-taxable income (strictly excluded from Bucket B CASS). -/
  exemptArt93_105Bani : Nat := 0
  /-- Art. 151(6): CAS already withheld at source (e.g., on IP income); deducted at settlement only,
      NEVER from annual `casDueExactBani` used in `Art. 118(2^2)` pro-rata deduction! -/
  casWithheldBani : Nat := 0
  /-- CASS reported withheld on IP, agricultural leases or qualifying associations (Art. 174^1(3)-(9)).
      The aggregate input does not establish whether the payer was required to withhold. -/
  bucketBCassWithheldBani : Nat := 0
  /-- `Art. 170(1)`, `Art. 148(1)`, `Art. 118(2)`: per-activity independent net incomes in bani.
      A single Art. 68 net keeps its sign before contributions and income tax.
      For several activities, a loss never offsets another activity's positive contribution base.
      Must not be combined with positive `pfaGrossBani` / `pfaDeductibleBani`. -/
  independentActivitiesNetBani : List Bani := []
  /-- `Art. 118(2)(a),(4)`: per-source carried-forward prior fiscal losses aligned 1-to-1 with
      `independentActivitiesNetBani`. Each `loss_i` offsets ONLY positive `net_i` from the SAME
      source (capped at `70% * net_i`), never another independent source. -/
  independentActivitiesPriorLossBani : List Nat := []
  /-- Multiple activities need a separate net for each source to prevent cross-source loss offset. -/
  hasMultipleIndependentActivities : Bool := false
  /-- `Art. 151(3)`: optional month (`1..12`) in which pensioner status starts during the tax year.
      `none` = full-year pensioner when `pensionBani > 0`; `some m` (`2 ≤ m ≤ 12`) prorates CAS to `m - 1` months. -/
  pensionStartMonth : Option Nat := none
  /-- `Art. 151(3)`: CAS-relevant net income earned specifically during the `m - 1` non-exempt
      months prior to mid-year retirement (`pensionStartMonth = some m`, `2 ≤ m ≤ 12`).
      Required whenever the pre-retirement gross upper bound reaches `(m - 1) * mw`; rejected
      with `.blocked (.conflict 1513 1513)` if supplied while `pensionStartMonth = none`. -/
  prePensionCasIncomeBani : Option Nat := none
  /-- `Art. 154(1) lit. a),(b)`: youth (<18), student (<26), or child-protection beneficiary CASS exemption.
      Exempts Bucket B investment/dividend/other categories while Bucket A independent (`lit. b`) and
      agricultural (`lit. f`) CASS continue to apply. -/
  exemptArt154_1_a_or_b : Bool := false
  /-- `Art. 180(1)-(2)` & `Art. 220^8(3)` (`Legea 141/2025`): explicit flag indicating that the
      taxpayer validly opted for same-year optional CASS (`6 MW × 10%`) even when zero cash was paid
      during the income year (e.g., July 2025 elector with payment due by May 25, 2026). -/
  exercisedArt180OptionSameYear : Bool := false
  /-- `Art. 174(9)`, `Art. 174^1(10)`, `Art. 180(2)`, `Art. 182`: cash paid in the same income year
      towards a same-year optional CASS election (must not exceed `6 MW × 10%`; e.g., `0` for a July
      2025 elector paying by May 25, 2026 under `Art. 220^8(3)`, `25%` first instalment `607.50 lei`,
      or full `2,430 lei`). Whenever `exercisedArt180OptionSameYear = true` or `> 0`, the full
      statutory `Art. 180(2)` liability (`6 MW × 10%`) is credited under `Art. 174(9)` (if any
      `Art. 155(1)(b)` PFA activity exists, even with zero/negative net) or `Art. 174^1(10)`
      (otherwise), and any unpaid instalment balance is exported separately in
      `art180OptionUnpaidBalanceExactBani`. -/
  sameYearOptionalCassPaidBani : Nat := 0
deriving DecidableEq, Repr

/-- Unified D212 Gold annual calculation output. -/
structure D212Result where
  year : TaxYear
  minimumWageBani : Nat
  -- PFA net & loss carryforward
  pfaNetBani : Int
  lossUsedExactBani : Rat
  recalcNetExactBani : Rat
  -- CAS (Art. 148, 150(1)-(2), 151, 138(a))
  ipForCasBani : Nat
  casCumulBani : Int
  casBaseBani : Nat
  casDueExactBani : Rat
  casSettlementBalanceExactBani : Rat
  casExcessWithheldExactBani : Rat
  -- Bucket A PFA CASS (Art. 170(1), 174(1)-(2),(6)-(9))
  cassABaseArt170_1Bani : Nat
  cassABaseEffectiveBani : Nat
  cassAArt174_1ExactBani : Rat
  cassATopUpExactBani : Rat
  cassATotalExactBani : Rat
  cassASettlementExactBani : Rat
  /-- `Art. 180(2)` & `Art. 182`: unpaid statutory instalment balance on a same-year optional CASS
      election (`max(0, 6 MW × 10% − sameYearOptionalCassPaidBani)` when opted in, `0` otherwise).
      Reported separately from `totalD212OwedExactBani` (additional D212 annual reconciliation payable). -/
  art180OptionUnpaidBalanceExactBani : Rat
  -- Bucket B c)-h) CASS & Dividends (Art. 97(7), Legea 141/2025 Art. VII(1)(c),(2), Art. 170(2)-(5), 174^1)
  dividendWithholdingPaidExactBani : Rat
  dividendWithholdingUnpaidExactBani : Rat
  dividendNetPaidForCassExactBani : Rat
  bucketBCumulExactBani : Rat
  bucketBCassBaseBani : Nat
  bucketBCassAnnualExactBani : Rat
  bucketBCassWithheldBani : Nat
  bucketBCassSettlementExactBani : Rat
  /-- Reported withholding above annual CASS on Art. 155(1)(c)-(h) income, before any offset or refund.
      The return does not verify the payer's withholding or a claim under CPF Arts. 167-168. -/
  bucketBCassExcessWithheldExactBani : Rat
  -- PFA Income Tax (Art. 118(2)(b), (2^2)-(2^4), (4) & Art. 64(1) & Art. 66)
  deductibleCasExactBani : Rat
  deductibleCassExactBani : Rat
  taxableBaseExactBani : Rat
  taxExactBani : Rat
  taxRoundedBani : Bani
  -- Totals
  totalD212OwedExactBani : Rat
deriving DecidableEq, Repr

/-! ## 3. Core Statutory Computation Functions -/

/-- Sum of strictly positive independent-activity net incomes (`Art. 170(1)`, `Art. 148(1)`, `Art. 118(2)`):
    annual fiscal losses from one independent activity NEVER offset positive net income from another. -/
def sumPositiveBani : List Bani → Int
  | [] => 0
  | x :: xs => (if 0 < x then x else 0) + sumPositiveBani xs

/-- Keep a single activity's signed Art. 68 net whether stated or computed from receipts and expenses.
    For several activities only positive sources contribute (Arts. 170(1), 148(1), 118(2)). -/
def effectivePfaNetBani (inp : AnnualReturnFacts) (extraDeductibleBani : Nat) : Int :=
  if inp.independentActivitiesNetBani.isEmpty then
    (inp.pfaGrossBani : Int) - ((inp.pfaDeductibleBani + extraDeductibleBani : Nat) : Int)
  else
    let net := match inp.independentActivitiesNetBani with
      | [amount] => amount
      | nets => sumPositiveBani nets
    net - (extraDeductibleBani : Int)

/-- True iff `pensionStartMonth` is outside `1..12` or set while `pensionBani == 0`. -/
def hasInvalidPensionStartMonth (inp : AnnualReturnFacts) : Bool :=
  match inp.pensionStartMonth with
  | none => false
  | some m => decide (m < 1) || decide (12 < m) || (inp.pensionBani == 0)

/-- True iff prior fiscal losses are ambiguously or incompatibly specified for independent activities
    (`Art. 118(2)(a),(4)` — prior fiscal losses offset ONLY positive net income from the SAME source):
    - Multi-activity (`hasMultipleIndependentActivities` or `independentActivitiesNetBani.length > 1`)
      with pooled `priorLossCarryforwardBani > 0` and empty `independentActivitiesPriorLossBani`;
    - Non-empty `independentActivitiesPriorLossBani` whose length mismatches `independentActivitiesNetBani`;
    - Both pooled `priorLossCarryforwardBani > 0` AND non-empty `independentActivitiesPriorLossBani`. -/
def hasInvalidMultiActivityPriorLoss (inp : AnnualReturnFacts) : Bool :=
  let isMulti := inp.hasMultipleIndependentActivities || decide (1 < inp.independentActivitiesNetBani.length)
  let pooledOnMulti := isMulti && decide (0 < inp.priorLossCarryforwardBani) && inp.independentActivitiesPriorLossBani.isEmpty
  let lengthMismatch := !inp.independentActivitiesPriorLossBani.isEmpty &&
    (inp.independentActivitiesPriorLossBani.length != inp.independentActivitiesNetBani.length)
  let bothSupplied := decide (0 < inp.priorLossCarryforwardBani) && !inp.independentActivitiesPriorLossBani.isEmpty
  pooledOnMulti || lengthMismatch || bothSupplied

/-- Number of non-exempt CAS months in the tax year (`Art. 150(1)` & `Art. 151(3)`):
    - `0` for full-year `Art. 150(1)` exemption (`casExemptPensionerOrOwnSystem` or `pensionBani > 0`
      with `pensionStartMonth = none` or `some 1`);
    - `m - 1` (`1..11`) when pensioner status begins mid-year in month `m` (`2..12`);
    - `12` otherwise (standard full-year CAS thresholds). -/
def casApplicableMonthsArt151_3 (inp : AnnualReturnFacts) : Nat :=
  if inp.casExemptPensionerOrOwnSystem then 0
  else if inp.pensionBani > 0 then
    match inp.pensionStartMonth with
    | none => 0
    | some m => if 1 < m && m ≤ 12 then m - 1 else 0
  else 12

/-- Full-year `Art. 150(1)` CAS exemption flag (ignoring `Art. 151(3)` mid-year proration;
    `evalAnnualReturn` uses `casApplicableMonthsArt151_3` to distinguish full-year vs mid-year retirees). -/
def isArt150Para1CasExempt (inp : AnnualReturnFacts) : Bool :=
  inp.casExemptPensionerOrOwnSystem || decide (0 < inp.pensionBani)

/-- `Art. 150(2)`: salaried employees (`salaryBani > 0`) are exempt from CAS on IP income. -/
def ipForCasArt150_2 (inp : AnnualReturnFacts) : Nat :=
  if inp.salaryBani > 0 then 0 else inp.ipNetBani

/-- `Art. 154(1) lit. h^1)`: salaried employees (`salaryBani > 0`) and pensioners (`pensionBani > 0`)
    are exempt from CASS on intellectual-property income (`ipForCass = 0`). -/
def ipForCassArt154_1_h1 (inp : AnnualReturnFacts) : Nat :=
  if inp.salaryBani > 0 || inp.pensionBani > 0 then 0 else inp.ipNetBani

/-- Salary or salary-equivalent income actually received in the IP income year. -/
structure SalaryIpContributionsFacts where
  hasSalaryIncome : Bool
deriving DecidableEq, Repr

/-- False means salary alone gives no exemption. Other exemptions and thresholds remain open. -/
structure SalaryIpContributionsResult where
  salaryExemptsIpFromCas : Bool
  salaryExemptsIpFromCass : Bool
deriving DecidableEq, Repr

/-- Art. 150(2) and Art. 154(1) lit. h^1): salary-based exclusions on IP income only. -/
def evalSalaryIpContributions (facts : SalaryIpContributionsFacts) : SalaryIpContributionsResult :=
  { salaryExemptsIpFromCas := facts.hasSalaryIncome
    salaryExemptsIpFromCass := facts.hasSalaryIncome }

/-- Recover both annual IP inputs for every return, preserving the independent pension exclusion. -/
theorem salaryIpContributions_agreesWithAnnualReturn (f : AnnualReturnFacts) :
    let result := evalSalaryIpContributions ⟨decide (f.salaryBani > 0)⟩
    ipForCasArt150_2 f = (if result.salaryExemptsIpFromCas then 0 else f.ipNetBani) ∧
    ipForCassArt154_1_h1 f =
      (if result.salaryExemptsIpFromCass || f.pensionBani > 0 then 0 else f.ipNetBani) := by
  simp [evalSalaryIpContributions, ipForCasArt150_2, ipForCassArt154_1_h1]

/-- `Art. 148(3)`: CAS cumulated base = `max pfaNet 0 + ipForCas` (fiscal losses contribute `0`). -/
def computeCasCumul (pfaNet : Int) (ipForCas : Nat) : Int :=
  max pfaNet 0 + (ipForCas : Int)

/-- True iff a pensioner (`pensionBani > 0`, not already marked `casExemptPensionerOrOwnSystem`)
    with positive CAS-relevant activity (`pfaGrossBani > 0`, multi-activity, or non-salaried IP)
    omitted `pensionStartMonth` (`Arts. 150(1), 151(3)`, `G06`). -/
def isMissingPensionStartMonth (inp : AnnualReturnFacts) : Bool :=
  !inp.casExemptPensionerOrOwnSystem &&
  decide (0 < inp.pensionBani) &&
  inp.pensionStartMonth.isNone &&
  (decide (0 < inp.pfaGrossBani) || !inp.independentActivitiesNetBani.isEmpty ||
    decide (0 < ipForCasArt150_2 inp))

/-- True iff a mid-year pensioner (`pensionStartMonth = some m`, `2 ≤ m ≤ 12`) omitted
    `prePensionCasIncomeBani` while pre-retirement CAS cannot be ruled out:
    - For one or more supplied annual net amounts, annual activity nets cannot
      upper-bound pre-retirement gross receipts (post-retirement expenses can mask high pre-retirement
      earnings), so timing evidence is ALWAYS required.
    - For gross receipts, requires evidence whenever `pfaGrossBani + ipForCasArt150_2 ≥ (m - 1) * mw`. -/
def isMissingPrePensionCasIncome (minimumWage : Nat) (inp : AnnualReturnFacts) : Bool :=
  if inp.casExemptPensionerOrOwnSystem || inp.pensionBani == 0 then false
  else match inp.pensionStartMonth with
    | some m =>
        if 1 < m && m ≤ 12 then
          if !inp.independentActivitiesNetBani.isEmpty then
            inp.prePensionCasIncomeBani.isNone
          else
            let minThr : Nat := (m - 1) * minimumWage
            let maxGrossPrePensionBound : Int :=
              (inp.pfaGrossBani : Int) + (ipForCasArt150_2 inp : Int)
            inp.prePensionCasIncomeBani.isNone && decide ((minThr : Int) ≤ maxGrossPrePensionBound)
        else false
    | none => false

/-- True iff `sameYearOptionalCassPaidBani` exceeds the `Art. 180(2)` statutory optional CASS
    liability (`6 * mw * 10%`, i.e., `2,430 lei` at `MW = 4,050 lei`). -/
def hasExcessiveOptionalCassPaid (minimumWage : Nat) (inp : AnnualReturnFacts) : Bool :=
  decide (0 < inp.sameYearOptionalCassPaidBani) &&
  decide (d212CassRate.exactBani ((6 * minimumWage : Nat) : Int) < ((inp.sameYearOptionalCassPaidBani : Int) : Rat))

/-- `Art. 148(1)-(4)` & `Art. 150(1)`: annual CAS base in bani (full-year 12 / 24 MW thresholds). -/
def computeD212CasBase (minimumWage : Nat) (casCumul : Int) (casExempt : Bool)
    (casElectedBani : Option Nat) : Nat :=
  if casExempt then 0
  else
    let floor :=
      if casCumul ≥ (24 * minimumWage : Int) then 24 * minimumWage
      else if casCumul ≥ (12 * minimumWage : Int) then 12 * minimumWage
      else 0
    match casElectedBani with
    | none => floor
    | some c => max (max floor (12 * minimumWage)) c

/-- `Art. 148(1)-(4)`, `Art. 150(1)`, & `Art. 151(3)`: annual CAS base in bani supporting mid-year
    pensioner proration:
    - `months = 0` -> `0` (`Art. 150(1)` full-year exempt);
    - `months = 12` -> standard `Art. 148(1)-(2)` 12 / 24 MW thresholds on `casIncome`;
    - `0 < months < 12` (`Art. 151(3)` mid-year retiree, express derogation from `Art. 148(1)-(2)`) ->
      SINGLE minimum threshold `minThr = months * mw` (NO `2 * months * mw` tier!) evaluated on
      pre-exemption income `casIncome`: `< minThr` -> `0`, `≥ minThr` -> `max minThr (casElectedBani.getD minThr)`. -/
def computeCasBaseProrated (minimumWage : Nat) (casIncome : Int) (months : Nat)
    (casElectedBani : Option Nat) : Nat :=
  if months == 0 then 0
  else if months == 12 then
    computeD212CasBase minimumWage casIncome false casElectedBani
  else
    let minThr := months * minimumWage
    if casIncome < (minThr : Int) then 0
    else max minThr (casElectedBani.getD minThr)

/-- `Art. 170(1)` & `Art. 174(2)`: Bucket A PFA CASS base before the `Art. 174(6)` 6 MW floor. -/
def computeCassABaseArt170_1 (year : TaxYear) (minimumWage : Nat) (pfaNet : Int) : Nat :=
  if pfaNet ≤ 0 then 0
  else min pfaNet.toNat (year.pfaCassCapMultiplier * minimumWage)

/-- `Art. 174(7)-(8)`: personal or Bucket B exemption waiving the `Art. 174(6)` 6 MW PFA CASS floor. -/
def isFloorExempt (minimumWage : Nat) (inp : AnnualReturnFacts) (bucketBCumul : Rat) : Bool :=
  decide (6 * minimumWage ≤ inp.salaryBani) ||
  decide (0 < inp.pensionBani) ||
  decide (((6 * minimumWage : Nat) : Rat) ≤ bucketBCumul) ||
  inp.exemptPreviousYear

/-- `Art. 170(1)` + `Art. 174(2),(6)-(8)`: effective Bucket A PFA CASS base including 6 MW floor. -/
def computeCassABaseEffective (year : TaxYear) (minimumWage : Nat) (pfaNet : Int)
    (floorExempt : Bool) : Nat :=
  if pfaNet ≤ 0 then 0
  else
    let base1 := computeCassABaseArt170_1 year minimumWage pfaNet
    if base1 < 6 * minimumWage && !floorExempt then 6 * minimumWage else base1

/-- True iff omitting `explicitWithheldBani` on a paid post-2017 dividend causes exact withholding
    vs whole-leu (`Art. 66` half-down / half-up) rounded withholding to straddle a `6/12/24 MW`
    Bucket B CASS threshold or the `Art. 174(7)(b)` Bucket A `6 MW` floor-waiver threshold (`G04`). -/
def hasDividendRoundingStraddlingThreshold (minimumWage : Nat) (inp : AnnualReturnFacts) : Bool :=
  let hasUnverifiedPaidDiv := inp.dividends.any (fun d =>
    d.paidInIncomeYear == some true &&
    d.explicitWithheldBani.isNone &&
    decide (2018 ≤ d.distributedYear) &&
    decide (0 < d.grossBani))
  if !hasUnverifiedPaidDiv then false
  else
    let nonDivB : Rat :=
      if inp.exemptArt154_1_a_or_b then (inp.agricultureNetBani : Rat)
      else
        (ipForCassArt154_1_h1 inp : Rat) +
        (inp.associationsNetBani : Rat) +
        (inp.rentsNetBani : Rat) +
        (inp.otherInvestmentsNetBani : Rat) +
        (inp.agricultureNetBani : Rat) +
        (inp.otherSourcesBani : Rat)
    let cExact :=
      if inp.exemptArt154_1_a_or_b then nonDivB
      else nonDivB + sumDividendAmounts DividendDistribution.netForCassExactBani inp.dividends
    let cArt66 :=
      if inp.exemptArt154_1_a_or_b then nonDivB
      else nonDivB + sumDividendAmounts DividendDistribution.netForCassRoundedArt66Bani inp.dividends
    let cHalfUp :=
      if inp.exemptArt154_1_a_or_b then nonDivB
      else nonDivB + sumDividendAmounts DividendDistribution.netForCassRoundedHalfUpBani inp.dividends
    (computeBucketBCassBase minimumWage cExact != computeBucketBCassBase minimumWage cArt66) ||
    (computeBucketBCassBase minimumWage cExact != computeBucketBCassBase minimumWage cHalfUp) ||
    (isFloorExempt minimumWage inp cExact != isFloorExempt minimumWage inp cArt66) ||
    (isFloorExempt minimumWage inp cExact != isFloorExempt minimumWage inp cHalfUp)

/-- `Art. 118(4)`: prior fiscal loss offset capped at 70% of positive PFA net income (`0` if `pfaNet ≤ 0`). -/
def computeLossUsed (pfaNet : Int) (priorLossBani : Nat) : Rat :=
  if pfaNet ≤ 0 then 0
  else ratMin (priorLossBani : Rat) ((pfaNet : Rat) * d212LossCapRate.toRat)

/-- `Art. 118(4)`: single-source recalculated net income after 70%-capped prior fiscal loss (`0` if `netBani ≤ 0`). -/
def evalPfaNetAfterLoss (netBani : Bani) (priorLossBani : Nat) : Rat :=
  if netBani ≤ 0 then 0
  else (netBani : Rat) - computeLossUsed netBani priorLossBani

/-- `Art. 118(2)(a)-(b),(4)`: sum of per-source prior fiscal losses used across distinct independent activities.
    Each source's prior loss `loss_i` offsets ONLY positive `net_i` from that SAME source (capped at `70% * net_i`). -/
def computePerSourceLossUsed : List Bani → List Nat → Rat
  | [], _ => 0
  | _, [] => 0
  | n :: ns, l :: ls => computeLossUsed n l + computePerSourceLossUsed ns ls

/-- `Art. 118(2)(a)-(b),(4)`: sum of per-source recalculated positive net incomes across distinct
    independent activities (applying each source's 70%-capped prior loss only to its own positive net). -/
def computePerSourceRecalcNet : List Bani → List Nat → Rat
  | [], _ => 0
  | n :: ns, [] => evalPfaNetAfterLoss n 0 + computePerSourceRecalcNet ns []
  | n :: ns, l :: ls => evalPfaNetAfterLoss n l + computePerSourceRecalcNet ns ls

/-- Core deterministic evaluator for a resolved income year, disputed expense, and rounding policy. -/
def evalD212Core (year : TaxYear) (minimumWage : Nat) (inp : AnnualReturnFacts)
    (extraDeductibleBani : Nat) (useArt66HalfDown : Bool) : D212Result :=
  -- 1. Bucket B: dividends (rate by statutoryDividendRatePctFor!) & c)-h) cumulation
  --    (excluding Art. 93/105, pre-2018, unpaid, Art. 154(1)(h^1) salaried/pensioner exempt IP,
  --     and Art. 154(1)(a),(b) student/youth-exempt non-agricultural Bucket B categories)
  let divTaxPaid : Rat := sumDividendAmounts DividendDistribution.withholdingPaidExactBani inp.dividends
  let divTaxUnpaid : Rat := sumDividendAmounts DividendDistribution.withholdingUnpaidExactBani inp.dividends
  let divNetPaid : Rat := sumDividendAmounts DividendDistribution.netForCassExactBani inp.dividends
  let ipForCass : Nat := ipForCassArt154_1_h1 inp
  let bucketBCumul : Rat :=
    if inp.exemptArt154_1_a_or_b then
      (inp.agricultureNetBani : Rat)
    else
      (ipForCass : Rat) +
      (inp.associationsNetBani : Rat) +
      (inp.rentsNetBani : Rat) +
      divNetPaid +
      (inp.otherInvestmentsNetBani : Rat) +
      (inp.agricultureNetBani : Rat) +
      (inp.otherSourcesBani : Rat)
  let bucketBCassBase : Nat := computeBucketBCassBase minimumWage bucketBCumul
  let bucketBCassAnnual : Rat := d212CassRate.exactBani (bucketBCassBase : Int)
  -- 2. Bucket A: PFA net (with multi-activity non-netting) & Art. 118(2),(4) per-source 70%-capped loss carryforward
  let pfaNet : Int := effectivePfaNetBani inp extraDeductibleBani
  let usePerSourceLoss : Bool :=
    !inp.independentActivitiesNetBani.isEmpty && !inp.independentActivitiesPriorLossBani.isEmpty
  let lossUsed : Rat :=
    if usePerSourceLoss then
      if pfaNet ≤ 0 then 0
      else computePerSourceLossUsed inp.independentActivitiesNetBani inp.independentActivitiesPriorLossBani
    else
      computeLossUsed pfaNet inp.priorLossCarryforwardBani
  let recalcNet : Rat :=
    if pfaNet ≤ 0 then 0
    else if usePerSourceLoss then
      ratMaxZero (computePerSourceRecalcNet inp.independentActivitiesNetBani inp.independentActivitiesPriorLossBani -
        (extraDeductibleBani : Rat))
    else
      (pfaNet : Rat) - lossUsed
  -- 3. CAS (Art. 148, 150(1)-(2), 151(3)-(4),(6), 138(a))
  let casMonths : Nat := casApplicableMonthsArt151_3 inp
  let ipForCas : Nat := ipForCasArt150_2 inp
  let casCumul : Int := computeCasCumul pfaNet ipForCas
  let casIncomeForBase : Int :=
    if 0 < casMonths && casMonths < 12 then (inp.prePensionCasIncomeBani.getD 0 : Int)
    else casCumul
  let casBase : Nat := computeCasBaseProrated minimumWage casIncomeForBase casMonths inp.casElectedBani
  let casDue : Rat := d212CasRate.exactBani (casBase : Int)
  -- Art. 151(4): when casDue == 0, paid/withheld CAS is non-refundable ("nu se restituie");
  -- D212 does not silently net excess CAS withholding against PIT or CASS (any statutory
  -- compensation across fiscal claims follows CPF Art. 167(2), never Art. 151(4) non-refundable CAS).
  let casSettlement : Rat :=
    if casDue == 0 then 0 else ratMaxZero (casDue - (inp.casWithheldBani : Rat))
  let casExcessWithheld : Rat :=
    if 0 < casDue then ratMaxZero ((inp.casWithheldBani : Rat) - casDue) else 0
  -- 4. Bucket A PFA CASS (Arts. 170(1), 174(1)-(2),(6)-(9)) and Bucket B settlement (Art. 174^1(6),(9)-(11)).
  let floorExempt : Bool := isFloorExempt minimumWage inp bucketBCumul
  let cassABase1 : Nat := computeCassABaseArt170_1 year minimumWage pfaNet
  let cassABaseEff : Nat := computeCassABaseEffective year minimumWage pfaNet floorExempt
  let cassA174_1 : Rat := d212CassRate.exactBani (cassABase1 : Int)
  let cassATotal : Rat := d212CassRate.exactBani (cassABaseEff : Int)
  let cassATopUp : Rat := cassATotal - cassA174_1
  let optCassStatutoryLiability : Rat := d212CassRate.exactBani ((6 * minimumWage : Nat) : Int)
  let exercisedArt180Option : Bool :=
    inp.exercisedArt180OptionSameYear || decide (0 < inp.sameYearOptionalCassPaidBani)
  let optCassCreditLiability : Rat :=
    if exercisedArt180Option then optCassStatutoryLiability else 0
  let art180Unpaid : Rat :=
    if exercisedArt180Option then
      ratMaxZero (optCassStatutoryLiability - (inp.sameYearOptionalCassPaidBani : Rat))
    else 0
  let hasPfaActivity : Bool :=
    decide (0 < inp.pfaGrossBani) || !inp.independentActivitiesNetBani.isEmpty
  -- Art. 174(9)(a)-(b) & Art. 174^1(10): when Art. 155(1)(b) independent activity exists (including
  -- zero-net or fiscal-loss PFAs), the Art. 180(2) statutory optional CASS obligation (`6 MW * 10%`)
  -- is taken into account on Bucket A ONLY and NEVER carries over to Bucket B; any unpaid Art. 182
  -- instalment balance is reported separately in `art180OptionUnpaidBalanceExactBani`.
  let cassASettlement : Rat :=
    if hasPfaActivity then ratMaxZero (cassATotal - optCassCreditLiability) else cassATotal
  let optCassRemForB : Rat :=
    if hasPfaActivity then 0 else optCassCreditLiability
  let bucketBCassSettlement : Rat :=
    ratMaxZero (bucketBCassAnnual - (inp.bucketBCassWithheldBani : Rat) - optCassRemForB)
  -- Art. 174(11)-(12) covers Art. 68^1 sports income. Art. 174^1(12) imports only Art. 174(14)-(18).
  -- OPANAF 2736/2025, Annex 2, pts. 52.1.9-52.1.11 and 56.3-56.4 govern eligible entries and the final balance.
  -- Keep this comparison separate from that balance and from any CPF Arts. 167-168 procedure.
  let bucketBCassExcessWithheld : Rat :=
    ratMaxZero ((inp.bucketBCassWithheldBani : Rat) - bucketBCassAnnual)
  -- 5. PFA Income Tax (Art. 118(2)(b), (2^2)-(2^4) & Art. 64(1) & Art. 66)
  -- CRITICAL FIX (Bug 5): if pfaNet <= 0, deductibleCas = 0 and deductibleCass = 0 (NEVER negative share!)
  let deductibleCas : Rat :=
    if pfaNet ≤ 0 then 0
    else if casCumul ≤ 0 then 0
    else casDue * (pfaNet : Rat) / (casCumul : Rat)
  let deductibleCass : Rat :=
    if pfaNet ≤ 0 then 0
    else cassA174_1
  -- Art. 118(2^4): exported deductible CAS + CASS cannot exceed recalculated annual net income!
  let recalcCap : Rat := ratMaxZero recalcNet
  let deductibleCasCapped : Rat := ratMin deductibleCas recalcCap
  let deductibleCassCapped : Rat := ratMin deductibleCass (ratMaxZero (recalcCap - deductibleCasCapped))
  let taxableBase : Rat := ratMaxZero (recalcNet - deductibleCasCapped - deductibleCassCapped)
  let taxExact : Rat := taxableBase / 10
  let taxRounded : Bani :=
    if useArt66HalfDown then roundArt66HalfDownRat taxExact else roundHalfUpRat taxExact
  let totalD212Owed : Rat := casSettlement + cassASettlement + (taxRounded : Rat) + bucketBCassSettlement
  { year := year
    minimumWageBani := minimumWage
    pfaNetBani := pfaNet
    lossUsedExactBani := lossUsed
    recalcNetExactBani := recalcNet
    ipForCasBani := ipForCas
    casCumulBani := casCumul
    casBaseBani := casBase
    casDueExactBani := casDue
    casSettlementBalanceExactBani := casSettlement
    casExcessWithheldExactBani := casExcessWithheld
    cassABaseArt170_1Bani := cassABase1
    cassABaseEffectiveBani := cassABaseEff
    cassAArt174_1ExactBani := cassA174_1
    cassATopUpExactBani := cassATopUp
    cassATotalExactBani := cassATotal
    cassASettlementExactBani := cassASettlement
    art180OptionUnpaidBalanceExactBani := art180Unpaid
    dividendWithholdingPaidExactBani := divTaxPaid
    dividendWithholdingUnpaidExactBani := divTaxUnpaid
    dividendNetPaidForCassExactBani := divNetPaid
    bucketBCumulExactBani := bucketBCumul
    bucketBCassBaseBani := bucketBCassBase
    bucketBCassAnnualExactBani := bucketBCassAnnual
    bucketBCassWithheldBani := inp.bucketBCassWithheldBani
    bucketBCassSettlementExactBani := bucketBCassSettlement
    bucketBCassExcessWithheldExactBani := bucketBCassExcessWithheld
    deductibleCasExactBani := deductibleCasCapped
    deductibleCassExactBani := deductibleCassCapped
    taxableBaseExactBani := taxableBase
    taxExactBani := taxExact
    taxRoundedBani := taxRounded
    totalD212OwedExactBani := totalD212Owed }

/-- Leaf Verdict builder: emits `.ask .roundingScopeArt66` iff `taxExactBani` lands on an exact
    50.00-ban tie (where `roundArt66HalfDownRat` and `roundHalfUpRat` diverge), collapsing otherwise. -/
def evalLeaf (year : TaxYear) (minimumWage : Nat) (inp : AnnualReturnFacts)
    (extraDeductibleBani : Nat) : Verdict D212Result :=
  let rArt66 := evalD212Core year minimumWage inp extraDeductibleBani true
  let rHalfUp := evalD212Core year minimumWage inp extraDeductibleBani false
  Verdict.collapse (.ask .roundingScopeArt66 (.value rArt66) (.value rHalfUp))

/-- Master Gold D212 Annual Engine returning `Verdict D212Result`:
    1. Income year before the first stored law text -> `.blocked (.beforeCoverage coveredFrom)`.
    1a. A dividend distributed before 2025 without `explicitWithheldBani` -> `.blocked (.beforeCoverage d)`,
        with `d` the first day of the schedule `dividendTaxRate` (1 January 2025): no earlier rate is
        stored. This comes before every other blocker and question of the rule.
    2. Positive non-bank FX loan interest -> `.blocked (.unresolvedRef 680514)` (`Art. 68(5)(n)`).
    3. Conflicting full-year own-system exemption with `pensionStartMonth` -> `.blocked (.conflict 1501 1513)`.
    4. Invalid `pensionStartMonth` (`< 1`, `> 12`, or `pensionBani == 0`) or orphan
       `prePensionCasIncomeBani` while `pensionStartMonth = none` -> `.blocked (.conflict 1513 1513)`.
    5. Mid-year pensioner (`2 ≤ m ≤ 12`) missing `prePensionCasIncomeBani` while the pre-retirement
       gross bound reaches `(m - 1) * mw` -> `.blocked (.missing [.historicalText 151 3])`.
    6. Per-activity nets or a multi-activity flag colliding with positive receipts or expenses
       -> `.blocked (.conflict 1700 1180)`. Multiple activities need at least two net entries.
    7. Ambiguous or mismatched multi-activity prior fiscal loss (`Art. 118(2)(a),(4)`) -> `.blocked (.conflict 1182 1184)`.
    8. Unattributed `disputedExpense` combined with non-empty `independentActivitiesNetBani` ->
       `.blocked (.conflict 1182 1700)`.
    9. `sameYearOptionalCassPaidBani` exceeding `6 MW × 10%` (`Art. 180(2)`) -> `.blocked (.conflict 1802 1749)`.
    10. Chronologically impossible dividend (`distributedYear > incomeYear`) -> `.blocked (.conflict 9707 9707)`.
    11. Dividend `explicitWithheldBani > grossBani` -> `.blocked (.conflict 9707 9708)`.
    12. Unknown dividend payment status (`paidInIncomeYear = none ∧ grossBani > 0`) -> `.blocked (.missing [.dividendPaidStatus])`.
    15. Disputed `Art. 68(4)(j)` expense -> `.ask (.businessPurpose id)` + `.collapse`.
    16. Exact 50.00-ban tie on `taxExact` -> `.ask .roundingScopeArt66` + `.collapse`.
    It computes with the wage `mw` it is given. The public rules `evalAnnualReturn` and `evalAnnualReturnFiling`
    give it the wage of the dated schedule (`d212_rules_read_the_stored_wage`). -/
def evalAnnualReturnAtJanuaryWage (incomeYear : Nat) (minimumWage : Nat)
    (inp : AnnualReturnFacts) : Verdict D212Result :=
  (ruleSetForIncomeYear incomeYear).bind fun y =>
      let fxBlocked :=
        match inp.fxLoanInterestBani with
        | some amt => decide (amt > 0)
        | none => false
      if hasHistoricalPreCoverageDividendMissingEvidence inp.dividends then
        .blocked (.beforeCoverage RoFiscal.Parameters.Income.dividendTaxRate.earliest.first)
      else if fxBlocked then
        .blocked (.unresolvedRef refIdArt68_5_n_Art27_7_b)
      else if inp.casExemptPensionerOrOwnSystem && inp.pensionStartMonth.isSome then
        .blocked (.conflict 1501 1513)
      else if hasInvalidPensionStartMonth inp then
        .blocked (.conflict 1513 1513)
      else if inp.pensionStartMonth.isNone && inp.prePensionCasIncomeBani.isSome then
        .blocked (.conflict 1513 1513)
      else if (inp.hasMultipleIndependentActivities && inp.independentActivitiesNetBani.length < 2) ||
              (!inp.independentActivitiesNetBani.isEmpty &&
               (decide (0 < inp.pfaGrossBani) || decide (0 < inp.pfaDeductibleBani))) then
        .blocked (.conflict 1700 1180)
      else if hasInvalidMultiActivityPriorLoss inp then
        .blocked (.conflict 1182 1184)
      else if !inp.independentActivitiesNetBani.isEmpty && inp.disputedExpense.isSome then
        .blocked (.conflict 1182 1700)
      else if hasExcessiveOptionalCassPaid minimumWage inp then
        .blocked (.conflict 1802 1749)
      else if hasFutureDividendDistribution incomeYear inp.dividends then
        .blocked (.conflict 9707 9707)
      else if hasExcessiveDividendWithholding inp.dividends then
        .blocked (.conflict 9707 9708)
      else if isMissingPensionStartMonth inp then
        .blocked (.missing [.historicalText 151 3])
      else if isMissingPrePensionCasIncome minimumWage inp then
        .blocked (.missing [.historicalText 151 3])
      else if hasUnknownDividendPayment inp.dividends then
        .blocked (.missing [.dividendPaidStatus])
      else if hasMissingInterimDividendFiscalYear inp.dividends then
        .blocked (.missing [.historicalText 97 7])
      else if hasDividendRoundingStraddlingThreshold minimumWage inp then
        .blocked (.missing [.dividendWithholdingEvidence])
      else
        match inp.disputedExpense with
        | none => evalLeaf y minimumWage inp 0
        | some disp =>
            Verdict.collapse (.ask (.businessPurpose disp.expenseId)
              (evalLeaf y minimumWage inp disp.amountBani)
              (evalLeaf y minimumWage inp 0))

/-- On 1 January of 2025 and of 2026 the wage is the `4,050 lei` of `HG 1506/2024`, on 1 January 2027
    the `4,325 lei` of `HG 146/2026`, and a given wage does not replace a published one. -/
theorem januaryMinimumWageBani_eq :
    januaryMinimumWageBani 2024 none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    januaryMinimumWageBani 2025 none = .value 405000 ∧
    januaryMinimumWageBani 2026 none = .value 405000 ∧
    januaryMinimumWageBani 2026 (some 432500) = .value 405000 ∧
    januaryMinimumWageBani 2027 none = .value 432500 := by
  decide +kernel

/-- A year whose wage the schedule holds keeps that wage, whatever wage is given. -/
theorem januaryMinimumWageBani_stored (year : Nat) (given : Option Nat) (mw : Nat)
    (hstored : januaryMinimumWageBani year none = .value mw) :
    januaryMinimumWageBani year given = .value mw := by
  unfold januaryMinimumWageBani at *
  rw [evalOr_none] at hstored
  rw [evalOr_not_pending]
  · exact hstored
  · intro stop hon
    simp [Schedule.eval, hon] at hstored

/-- The annual return of an income year, computed with the minimum wage in force on 1 January of
    that year (`Art. 135^1(3)`). The wage of `mwSched` stands in only where no wage act is published. -/
def evalAnnualReturn (incomeYear : Nat) (minimumWageSched : D212MinimumWageSchedule)
    (inp : AnnualReturnFacts) : Verdict D212Result :=
  (januaryMinimumWageBani incomeYear (some (d212MinimumWageBani minimumWageSched))).bind fun mw =>
    evalAnnualReturnAtJanuaryWage incomeYear mw inp

/-- Helper to read the Art. 66 branch from an unblocked, non-disputed `Verdict D212Result`. -/
def extractArt66Branch : Verdict D212Result → Option D212Result
  | .value r => some r
  | .ask .roundingScopeArt66 (.value rArt66) _ => some rArt66
  | _ => none

/-! ## 5. Universal Safety Theorem, Pre-2018 Dividends, & Official ANAF Examples -/

/-- **UNIVERSAL THEOREM (`Art. 118(2)(b),(2^4)` & `Art. 174(2)`)**:
    For ALL tax years, ALL minimum wages, ALL taxpayer inputs (including arbitrary IP income,
    elected CAS, dividends, or losses), and BOTH rounding policies: whenever effective PFA net income
    is `≤ 0`, `taxableBase = 0`, `taxExact = 0`, `taxRounded = 0`, `deductibleCas = 0`,
    `deductibleCass = 0`, and Bucket A PFA CASS (`cassAArt174_1`, `cassATopUp`) is `0`! -/
theorem loss_never_taxed (year : TaxYear) (mw : Nat) (inp : AnnualReturnFacts)
    (extraDed : Nat) (useArt66 : Bool)
    (hle : effectivePfaNetBani inp extraDed ≤ 0) :
    let r := evalD212Core year mw inp extraDed useArt66
    r.taxableBaseExactBani = 0 ∧
    r.taxExactBani = 0 ∧
    r.taxRoundedBani = 0 ∧
    r.deductibleCasExactBani = 0 ∧
    r.deductibleCassExactBani = 0 ∧
    r.cassAArt174_1ExactBani = 0 ∧
    r.cassATopUpExactBani = 0 := by
  simp only [evalD212Core, computeCassABaseArt170_1, computeCassABaseEffective,
             hle, ↓reduceIte, ratMaxZero, ratMin, ← RatUtil.clampNonneg_eq_if_le, RatUtil.minRat,
             d212CassRate, Rate.exactBani, Rate.toRat]
  have h0le : (0 : Rat) ≤ 0 := by decide +kernel
  have hzeroSub : (0 : Rat) - 0 ≤ 0 := by decide +kernel
  have hzeroTax : (0 : Rat) - 0 - 0 ≤ 0 := by decide +kernel
  simp only [h0le, hzeroSub, hzeroTax, ↓reduceIte]
  have hdiv0 : (0 : Rat) / 10 = 0 := by decide +kernel
  rw [hdiv0]
  have hr1 : roundArt66HalfDownRat 0 = 0 := by decide +kernel
  have hr2 : roundHalfUpRat 0 = 0 := by decide +kernel
  refine ⟨trivial, rfl, ?_, trivial, trivial, by grind, by grind⟩
  cases useArt66 <;> simp [hr1, hr2]

/-- **Art. 170(4)(d)**: Dividends distributed before 2018 (`distributedYear = 2017`) and paid in 2026
    contribute `0` to Bucket B CASS cumulation and `0` to Bucket B CASS. -/
theorem pre2018_dividends_excluded :
    let inp : AnnualReturnFacts :=
      { dividends :=
          [{ grossBani := 10000000
             distributedYear := 2017
             paidInIncomeYear := some true
             explicitWithheldBani := some 500000 }] }
    (match evalAnnualReturn 2026 d212MinimumWage4050 inp with
     | .value r =>
         decide (r.dividendNetPaidForCassExactBani = 0 ∧
                 r.bucketBCumulExactBani = 0 ∧
                 r.bucketBCassBaseBani = 0 ∧
                 r.bucketBCassAnnualExactBani = 0)
     | _ => false) = true := by
  decide +kernel

/-- **Official ANAF D212 Worked Examples (Example 2 & Example 3)** verified directly through `evalAnnualReturn`:
    - **ANAF Example 2 (2025, `mw = 4,050 RON`)**: Salaried employee (`salary >= 6 MW`) with `22,000 RON` PFI net:
      `cas = 0`, `cassA = 2,200 RON` (no 6 MW top-up per `Art. 174(7)(a)`), taxable `19,800 RON`, **`tax = 1,980 RON`**.
    - **ANAF Example 3 (2025, `mw = 4,050 RON`)**: Non-salaried taxpayer with `68,000 RON` PFA net, `20,000 RON`
      prior fiscal loss, `50,000 RON` IP net, `48,000 RON` net paid dividends (`4,860 RON` Bucket B CASS withheld at source):
      - `casCumul = 118,000 >= 24 MW` -> `casBase = 97,200 RON`, **`cas = 24,300 RON`**.
      - `cassA = 6,800 RON` (`Art. 170(1)` ignores prior fiscal loss!).
      - `bucketBCumul = 50,000 + 48,000 = 98,000 >= 24 MW` -> `bucketBCassBase = 97,200 RON`,
        **`cassB = 9,720 RON`**, settlement balance **`4,860 RON`**.
      - Pro-rated deductible CAS `24,300 * 68/118 = 826,200/59 RON`, `recalc = 48,000 RON`,
        `taxable = 1,604,600/59 RON`, `taxExact = 160,460/59 = 2,719.661... RON`, **`tax = 2,720 RON`**! -/
theorem anaf_example2_and_example3 :
    -- ANAF D212 Example 2: 22,000 RON PFI employee (salary >= 6 MW)
    let ex2 : AnnualReturnFacts :=
      { pfaGrossBani := 2200000
        salaryBani := 3000000 }
    -- ANAF D212 Example 3: 68k PFA - 20k loss + 50k IP + 48k net paid dividends (12,150 CAS & 4,860 CASS withheld)
    let ex3 : AnnualReturnFacts :=
      { pfaGrossBani := 6800000
        priorLossCarryforwardBani := 2000000
        ipNetBani := 5000000
        dividends :=
          [{ grossBani := 4800000
             distributedYear := 2025
             paidInIncomeYear := some true
             explicitWithheldBani := some 0 }]
        casWithheldBani := 1215000
        bucketBCassWithheldBani := 486000 }
    (match evalAnnualReturn 2025 d212MinimumWage4050 ex2 with
     | .value r2 =>
         decide (r2.casDueExactBani = 0 ∧
                 r2.cassAArt174_1ExactBani = 220000 ∧
                 r2.cassATopUpExactBani = 0 ∧
                 r2.cassATotalExactBani = 220000 ∧
                 r2.taxableBaseExactBani = 1980000 ∧
                 r2.taxExactBani = 198000 ∧
                 r2.taxRoundedBani = 198000 ∧
                 r2.totalD212OwedExactBani = 418000)
     | _ => false) = true ∧
    (match evalAnnualReturn 2025 d212MinimumWage4050 ex3 with
     | .value r3 =>
         decide (r3.recalcNetExactBani = 4800000 ∧
                 r3.casCumulBani = 11800000 ∧
                 r3.casBaseBani = 9720000 ∧
                 r3.casDueExactBani = 2430000 ∧
                 r3.casSettlementBalanceExactBani = 1215000 ∧
                 r3.cassAArt174_1ExactBani = 680000 ∧
                 r3.cassATopUpExactBani = 0 ∧
                 r3.cassATotalExactBani = 680000 ∧
                 r3.bucketBCumulExactBani = 9800000 ∧
                 r3.bucketBCassBaseBani = 9720000 ∧
                 r3.bucketBCassAnnualExactBani = 972000 ∧
                 r3.bucketBCassSettlementExactBani = 486000 ∧
                 r3.deductibleCasExactBani = (82620000 : Rat) / 59 ∧
                 r3.taxableBaseExactBani = (160460000 : Rat) / 59 ∧
                 r3.taxExactBani = (16046000 : Rat) / 59 ∧
                 r3.taxRoundedBani = 272000 ∧
                 r3.totalD212OwedExactBani = 2653000)
     | _ => false) = true := by
  decide +kernel

/-- **Astra Regression (`Art. 154(1) lit. h^1)`) — Salaried & Pensioner IP-CASS Exemption:**
    1. Salaried employee (`30,000 lei` salary) with `50,000 lei` IP and no other c)–h) income:
       `casDueExactBani = 0` (`Art. 150(2)`) AND **`bucketBCassAnnualExactBani = 0`** (`Art. 154(1)(h^1)`),
       NOT `4,860 lei` (`486,000` bani)!
    2. Pensioner (`30,000 lei` pension) with `50,000 lei` IP: `casDueExactBani = 0` AND
       **`bucketBCassAnnualExactBani = 0`**!
    3. `Art. 174(7)(b)` interaction: a salaried employee with salary `< 6 MW` (`10,000 lei`), `10,000 lei` PFA,
       and `50,000 lei` exempt IP cannot use the exempt IP to waive the 6 MW PFA CASS floor
       (`bucketBCumulExactBani = 0`, `cassABaseEffectiveBani = 24,300 lei`, `cassATotalExactBani = 2,430 lei`)! -/
theorem art154_1_h1_salaried_ip_cass_exempt :
    let salIp : AnnualReturnFacts :=
      { salaryBani := 3000000
        ipNetBani := 5000000 }
    let penIp : AnnualReturnFacts :=
      { pensionBani := 3000000
        pensionStartMonth := some 1
        ipNetBani := 5000000 }
    let lowSalPfaIp : AnnualReturnFacts :=
      { pfaGrossBani := 1000000
        salaryBani := 1000000
        ipNetBani := 5000000 }
    (match evalAnnualReturn 2026 d212MinimumWage4050 salIp,
           evalAnnualReturn 2026 d212MinimumWage4050 penIp,
           evalAnnualReturn 2026 d212MinimumWage4050 lowSalPfaIp with
     | .value rSal, .value rPen, .value rFloor =>
         decide (rSal.casDueExactBani = 0 ∧
                 rSal.bucketBCumulExactBani = 0 ∧
                 rSal.bucketBCassBaseBani = 0 ∧
                 rSal.bucketBCassAnnualExactBani = 0 ∧
                 rSal.bucketBCassAnnualExactBani ≠ 486000 ∧
                 rPen.casDueExactBani = 0 ∧
                 rPen.bucketBCumulExactBani = 0 ∧
                 rPen.bucketBCassAnnualExactBani = 0 ∧
                 rFloor.bucketBCumulExactBani = 0 ∧
                 rFloor.cassABaseEffectiveBani = 2430000 ∧
                 rFloor.cassATotalExactBani = 243000)
     | _, _, _ => false) = true := by
  decide +kernel

/-- **Astra Regression (`OUG 156/2024 Art. LXV(5)`) — Pre-2025 Dividend Distributions Require Withholding Evidence:**
    A `26,500 lei` (`2,650,000` bani) interim dividend distributed in 2024 and paid in 2025:
    1. Without `explicitWithheldBani` (`none`): returns `.blocked (.beforeCoverage (ymd 2025 1 1))`, because no
       rate of 2024 is stored, instead of silently assuming 10% (which would yield `23,850` net and `0` CASS!).
    2. With `explicitWithheldBani := some 212000` (protected 8% rate = `2,120 lei`): yields exact
       `net = 24,380 lei` (`2,438,000` bani `>= 6 MW = 24,300 lei`) -> **`bucketBCassAnnualExactBani = 2,430 lei`**! -/
theorem pre2025_dividend_requires_withheld :
    let missingEv : AnnualReturnFacts :=
      { dividends :=
          [{ grossBani := 2650000
             distributedYear := 2024
             paidInIncomeYear := some true
             explicitWithheldBani := none }] }
    let with8Pct : AnnualReturnFacts :=
      { dividends :=
          [{ grossBani := 2650000
             distributedYear := 2024
             paidInIncomeYear := some true
             explicitWithheldBani := some 212000 }] }
    evalAnnualReturn 2025 d212MinimumWage4050 missingEv = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (match evalAnnualReturn 2025 d212MinimumWage4050 with8Pct with
     | .value r =>
         decide (r.dividendWithholdingPaidExactBani = 212000 ∧
                 r.dividendNetPaidForCassExactBani = 2438000 ∧
                 r.bucketBCumulExactBani = 2438000 ∧
                 r.bucketBCassBaseBani = 2430000 ∧
                 r.bucketBCassAnnualExactBani = 243000)
     | _ => false) = true := by
  decide +kernel

/-! ## 6. Verdict Tree, Blockers, & Art. 135^1(3) Minimum Wage Invariance Theorems -/

/-- `Art. 135^1(3)`: Mid-year minimum wage hikes NEVER affect `evalAnnualReturn`. -/
theorem ignores_midyear_minimum_wage (year jan1 : Nat) (mid1 mid2 : Option Nat) (inp : AnnualReturnFacts) :
    evalAnnualReturn year { jan1Bani := jan1, midYearBani := mid1 } inp =
    evalAnnualReturn year { jan1Bani := jan1, midYearBani := mid2 } inp := by
  rfl

/-- An income year before the stored law text (e.g., 2024) blocks with `.beforeCoverage`. -/
theorem incomeYear_beforeCoverage_blocks (mwSched : D212MinimumWageSchedule) (inp : AnnualReturnFacts) :
    evalAnnualReturn 2024 mwSched inp = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  have hon : RoFiscal.Parameters.Payroll.minimumGrossWage.on (ymd 2024 1 1) =
      .beforeCoverage (ymd 2025 1 1) := by decide +kernel
  simp [evalAnnualReturn, januaryMinimumWageBani, Schedule.evalOr, Schedule.eval, hon, Verdict.bind]

/-- Positive non-bank FX loan interest (`Art. 68(5)(n) -> repealed Art. 27(7)(b)`) blocks with `.unresolvedRef 680514`
    once no dividend is before coverage. -/
theorem fx_loan_blocks_l1_gap (y : TaxYear) (mwSched : D212MinimumWageSchedule)
    (inp : AnnualReturnFacts) (amt : Nat) (hamt : amt > 0)
    (hdiv : hasHistoricalPreCoverageDividendMissingEvidence inp.dividends = false) :
    evalAnnualReturn y.toNat mwSched { inp with fxLoanInterestBani := some amt } =
    .blocked (.unresolvedRef refIdArt68_5_n_Art27_7_b) := by
  have h2025 := januaryMinimumWageBani_stored 2025 (some (d212MinimumWageBani mwSched)) 405000 (by decide +kernel)
  have h2026 := januaryMinimumWageBani_stored 2026 (some (d212MinimumWageBani mwSched)) 405000 (by decide +kernel)
  cases y <;> simp [evalAnnualReturn, evalAnnualReturnAtJanuaryWage, TaxYear.toNat, h2025, h2026,
    ruleSetForIncomeYear_sixtyWages, ruleSetForIncomeYear_seventyTwoWages, Verdict.bind, hamt, hdiv]

/-- Unknown dividend payment status (`paidInIncomeYear = none ∧ grossBani > 0`) blocks with `.missing [.dividendPaidStatus]`. -/
theorem unknown_dividend_payment_blocks :
    let inp : AnnualReturnFacts :=
      { dividends :=
          [{ grossBani := 5000000
             distributedYear := 2026
             paidInIncomeYear := none
             explicitWithheldBani := none }] }
    evalAnnualReturn 2026 d212MinimumWage4050 inp = .blocked (.missing [.dividendPaidStatus]) := by
  decide +kernel

/-- Verdict open-texture checks: exact 50.00-ban tie emits `.ask .roundingScopeArt66` (`3,604` vs `3,605` RON),
    and a disputed `Art. 68(4)(j)` expense emits `.ask (.businessPurpose 7)`. -/
theorem verdict_open_texture_branches :
    let vTie := evalAnnualReturn 2026 d212MinimumWage4050 { pfaGrossBani := 4005000 }
    let vDisp := evalAnnualReturn 2026 d212MinimumWage4050
      { pfaGrossBani := 6000000
        disputedExpense := some { expenseId := 7, amountBani := 1000000 } }
    (match vTie with
     | .ask .roundingScopeArt66 (.value rDown) (.value rUp) =>
         decide (rDown.taxExactBani = 360450 ∧
                 rDown.taxRoundedBani = 360400 ∧
                 rUp.taxRoundedBani = 360500)
     | _ => false) = true ∧
    (match vDisp with
     | .ask (.businessPurpose 7) (.value rYes) (.value rNo) =>
         decide (rYes.pfaNetBani = 5000000 ∧
                 rNo.pfaNetBani = 6000000 ∧
                 rYes.taxRoundedBani < rNo.taxRoundedBani)
     | _ => false) = true := by
  decide +kernel

/-! ## 8. Deep Adversarial Audit Regressions (`C-BLK-02`, `C-BLK-03`, `C-BUG-05`, Astra `B1/B2/D1/D2/D3`, Opus `B-3/B-4/B-5`) -/

/-- **Deep Audit Regression (`C-BLK-02` / Opus `B-3` & `R3`, `Art. 151(4)` & `Art. 174^1`)**:
    When `casDue == 0` (pensioner exempt under `Art. 150(1)` OR income `< 12 MW`), paid/withheld CAS is
    non-refundable (`"contribuția plătită nu se restituie"`), so `casSettlementBalanceExactBani = 0`,
    and this calculation reports excess withholding separately. The examples below do not establish
    a right to offset under CPF Art. 167 or a refund under CPF Art. 168.
    - Pensioner (`30,000 lei`) + `60,000 lei` PFA + `12,150 lei` CAS withheld:
      `casDue = 0`, `casSettlement = 0`, `cassATotal = 6,000 lei`, `taxRounded = 5,400 lei`,
      **`totalD212OwedExactBani = +11,400 lei`** (`1,140,000` bani, NOT `-750 lei`!).
    - Non-exempt IP (`30,000 lei < 12 MW`) + `9,720 lei` CAS withheld: `casDue = 0`, `casSettlement = 0`,
      `totalD212OwedExactBani = 2,430 lei` (Bucket B CASS only, NOT reduced by non-refundable CAS!).
    - Excess Bucket B CASS withheld (`10,000 lei` on `0` Bucket B CASS) + `60,000 lei` PFA pensioner:
      `bucketBCassSettlement = 0`, `bucketBCassExcessWithheldExactBani = 10,000 lei`,
      **`totalD212OwedExactBani = +11,400 lei`** before any separate offset.
    - Opus `R3`: Salaried employee (`30,000 lei`) with `50,000 lei` IP (`Art. 154(1)(h^1)` CASS-exempt)
      and `4,860 lei` Bucket B CASS withheld: `bucketBCassAnnual = 0`, `bucketBCassSettlement = 0`,
      **`bucketBCassExcessWithheldExactBani = 4,860 lei`** (`486,000` bani reported above the annual liability). -/
theorem art151_4_nonrefundable_cas_no_cross_netting :
    let pensionerWithheld : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pensionBani := 3000000
        pensionStartMonth := some 1
        casWithheldBani := 1215000 }
    let subThresholdIp : AnnualReturnFacts :=
      { ipNetBani := 3000000
        casWithheldBani := 972000 }
    let excessBucketB : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pensionBani := 3000000
        pensionStartMonth := some 1
        bucketBCassWithheldBani := 1000000 }
    let salariedIpExcessCass : AnnualReturnFacts :=
      { salaryBani := 3000000
        ipNetBani := 5000000
        bucketBCassWithheldBani := 486000 }
    (match evalAnnualReturn 2026 d212MinimumWage4050 pensionerWithheld,
           evalAnnualReturn 2026 d212MinimumWage4050 subThresholdIp,
           evalAnnualReturn 2026 d212MinimumWage4050 excessBucketB,
           evalAnnualReturn 2026 d212MinimumWage4050 salariedIpExcessCass with
     | .value rPen, .value rSub, .value rExB, .value rSalIp =>
         decide (rPen.casDueExactBani = 0 ∧
                 rPen.casSettlementBalanceExactBani = 0 ∧
                 rPen.casExcessWithheldExactBani = 0 ∧
                 rPen.cassATotalExactBani = 600000 ∧
                 rPen.taxRoundedBani = 540000 ∧
                 rPen.totalD212OwedExactBani = 1140000 ∧
                 rPen.totalD212OwedExactBani ≠ -75000 ∧
                 rSub.casDueExactBani = 0 ∧
                 rSub.casSettlementBalanceExactBani = 0 ∧
                 rSub.casExcessWithheldExactBani = 0 ∧
                 rSub.totalD212OwedExactBani = 243000 ∧
                 rExB.bucketBCassAnnualExactBani = 0 ∧
                 rExB.bucketBCassSettlementExactBani = 0 ∧
                 rExB.bucketBCassExcessWithheldExactBani = 1000000 ∧
                 rExB.totalD212OwedExactBani = 1140000 ∧
                 rSalIp.bucketBCassAnnualExactBani = 0 ∧
                 rSalIp.bucketBCassSettlementExactBani = 0 ∧
                 rSalIp.bucketBCassExcessWithheldExactBani = 486000 ∧
                 rSalIp.totalD212OwedExactBani = 0)
     | _, _, _, _ => false) = true := by
  decide +kernel

/-- **Deep Audit Regression (`C-BLK-03` / Astra `D3` / Opus `B-7`) — Dividend Chronology, Historical Evidence,
    & Modified-FY Interim Rates (`Legea 141/2025 Art. VII(2)` & `OUG 156/2024 Art. LXV(5)`)**:
    1. `2027` dividend marked in `2025` -> `.blocked (.conflict 9707 9707)`.
    2. `200` withheld on `100` gross -> `.blocked (.conflict 9707 9708)`.
    3. Unpaid `2024` dividend & paid `2017` dividend without `explicitWithheldBani` ->
       `.blocked (.beforeCoverage (ymd 2025 1 1))`.
    4. `2026` interim dividend (`28,000 lei`) of a `2025`-start modified FY -> taxed at **`10%`**
       (`2,800 lei`, NOT `16%` = `4,480 lei`), net `25,200 lei ≥ 24,300` -> **`2,430 lei` Bucket B CASS**!
    5. `2025` interim dividend (`26,500 lei`) of a `2024`-start modified FY -> taxed at **`8%`**
       (`2,120 lei`, NOT `10%`), net `24,380 lei ≥ 24,300` -> **`2,430 lei` Bucket B CASS**! -/
theorem dividend_chronology_and_modfy_interim :
    let futureDiv : AnnualReturnFacts :=
      { dividends := [{ grossBani := 3000000, distributedYear := 2027, paidInIncomeYear := some true }] }
    let excessiveWh : AnnualReturnFacts :=
      { dividends := [{ grossBani := 100, distributedYear := 2025, paidInIncomeYear := some true,
                        explicitWithheldBani := some 200 }] }
    let unpaid2024 : AnnualReturnFacts :=
      { dividends := [{ grossBani := 1000000, distributedYear := 2024, paidInIncomeYear := some false }] }
    let paid2017 : AnnualReturnFacts :=
      { dividends := [{ grossBani := 10000000, distributedYear := 2017, paidInIncomeYear := some true }] }
    let modFy2025Interim2026 : AnnualReturnFacts :=
      { dividends :=
          [{ grossBani := 2800000
             distributedYear := 2026
             paidInIncomeYear := some true
             distributingEntityFiscalYearStartYear := some 2025
             isInterimDistribution := true }] }
    let modFy2024Interim2025 : AnnualReturnFacts :=
      { dividends :=
          [{ grossBani := 2650000
             distributedYear := 2025
             paidInIncomeYear := some true
             distributingEntityFiscalYearStartYear := some 2024
             isInterimDistribution := true }] }
    evalAnnualReturn 2025 d212MinimumWage4050 futureDiv = .blocked (.conflict 9707 9707) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 excessiveWh = .blocked (.conflict 9707 9708) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 unpaid2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 paid2017 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050 modFy2025Interim2026,
           evalAnnualReturn 2025 d212MinimumWage4050 modFy2024Interim2025 with
     | .value r26, .value r25 =>
         decide (r26.dividendWithholdingPaidExactBani = 280000 ∧
                 r26.dividendNetPaidForCassExactBani = 2520000 ∧
                 r26.bucketBCassBaseBani = 2430000 ∧
                 r26.bucketBCassAnnualExactBani = 243000 ∧
                 r25.dividendWithholdingPaidExactBani = 212000 ∧
                 r25.dividendNetPaidForCassExactBani = 2438000 ∧
                 r25.bucketBCassBaseBani = 2430000 ∧
                 r25.bucketBCassAnnualExactBani = 243000)
     | _, _ => false) = true := by
  decide +kernel

/-- **Deep Audit Regression (Astra `B1` / Opus `R12`, `Art. 170(1)` / `Art. 148(1)` / `Art. 118(2),(4)`)**:
    Multi-activity independent fiscal losses (both current-year and carried-forward prior losses)
    NEVER net across distinct sources!
    - Activity A `+60,000 lei` + Activity B `-50,000 lei` + salary `30,000 lei`:
      Bucket A CASS base = `60,000 lei`, **Bucket A CASS = `6,000 lei`** (`600,000` bani, NOT `1,000 lei`!),
      and CAS base = `48,600 lei` (`casDue = 12,150 lei`).
    - Flagged multi-activity without per-activity list OR colliding `pfaGrossBani` + `independentActivitiesNetBani`
      blocks with `.blocked (.conflict 1700 1180)`.
    - **Astra `B1` / Opus `R12` exact prior-loss reproducer** (full-year pensioner, `[+60,000, -50,000]`):
      - Pooled `priorLossCarryforwardBani = 42,000` -> `.blocked (.conflict 1182 1184)` (cannot assign across sources);
      - Length-mismatched or both pooled + per-source losses -> `.blocked (.conflict 1182 1184)`;
      - Per-source `[0, 42,000]` (loss belongs to B) -> `recalc = 60,000`, `CASS = 6,000`, **`PIT = 5,400`** (NOT `1,200`!);
      - Per-source `[42,000, 0]` (loss belongs to A) -> `recalc = 18,000`, `CASS = 6,000`, **`PIT = 1,200`**! -/
theorem b1_multi_activity_no_cross_loss_netting :
    let multiAct : AnnualReturnFacts :=
      { independentActivitiesNetBani := [6000000, -5000000]
        salaryBani := 3000000 }
    let missingSplit : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pfaDeductibleBani := 5000000
        salaryBani := 3000000
        hasMultipleIndependentActivities := true }
    let fieldCollision : AnnualReturnFacts :=
      { pfaGrossBani := 9000000
        independentActivitiesNetBani := [1000000] }
    let pooledMultiLoss : AnnualReturnFacts :=
      { pensionBani := 3000000
        hasMultipleIndependentActivities := true
        independentActivitiesNetBani := [6000000, -5000000]
        priorLossCarryforwardBani := 4200000 }
    let badLenLoss : AnnualReturnFacts :=
      { pensionBani := 3000000
        independentActivitiesNetBani := [6000000, -5000000]
        independentActivitiesPriorLossBani := [4200000] }
    let bothLosses : AnnualReturnFacts :=
      { pensionBani := 3000000
        independentActivitiesNetBani := [6000000, -5000000]
        priorLossCarryforwardBani := 100000
        independentActivitiesPriorLossBani := [0, 4200000] }
    let lossOnSourceB : AnnualReturnFacts :=
      { pensionBani := 3000000
        pensionStartMonth := some 1
        hasMultipleIndependentActivities := true
        independentActivitiesNetBani := [6000000, -5000000]
        independentActivitiesPriorLossBani := [0, 4200000] }
    let lossOnSourceA : AnnualReturnFacts :=
      { pensionBani := 3000000
        pensionStartMonth := some 1
        hasMultipleIndependentActivities := true
        independentActivitiesNetBani := [6000000, -5000000]
        independentActivitiesPriorLossBani := [4200000, 0] }
    evalAnnualReturn 2026 d212MinimumWage4050 missingSplit = .blocked (.conflict 1700 1180) ∧
    evalAnnualReturn 2026 d212MinimumWage4050 fieldCollision = .blocked (.conflict 1700 1180) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 pooledMultiLoss = .blocked (.conflict 1182 1184) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 badLenLoss = .blocked (.conflict 1182 1184) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 bothLosses = .blocked (.conflict 1182 1184) ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050 multiAct,
           evalAnnualReturn 2025 d212MinimumWage4050 lossOnSourceB,
           evalAnnualReturn 2025 d212MinimumWage4050 lossOnSourceA with
     | .value r, .value rB, .value rA =>
         decide (r.pfaNetBani = 6000000 ∧
                 r.cassABaseArt170_1Bani = 6000000 ∧
                 r.cassATotalExactBani = 600000 ∧
                 r.cassATotalExactBani ≠ 100000 ∧
                 r.casBaseBani = 4860000 ∧
                 r.casDueExactBani = 1215000 ∧
                 -- Loss on Source B: cannot offset Source A!
                 rB.lossUsedExactBani = 0 ∧
                 rB.recalcNetExactBani = 6000000 ∧
                 rB.cassATotalExactBani = 600000 ∧
                 rB.taxRoundedBani = 540000 ∧
                 rB.taxRoundedBani ≠ 120000 ∧
                 -- Loss on Source A: offsets Source A (capped at 70% * 60k = 42k)!
                 rA.lossUsedExactBani = 4200000 ∧
                 rA.recalcNetExactBani = 1800000 ∧
                 rA.cassATotalExactBani = 600000 ∧
                 rA.taxRoundedBani = 120000)
     | _, _, _ => false) = true := by
  decide +kernel

/-- **Deep Audit Regression (Astra `B2` / Opus `R1`, `Art. 151(3)`) — Mid-Year Pensioner CAS Proration**:
    Verbatim `Art. 151(3)` derogates from `Art. 148(1)-(2)` with a SINGLE minimum threshold `months * mw`
    (NO `2 * months * mw` tier!) evaluated strictly on pre-retirement income (`prePensionCasIncomeBani`):
    1. July 1 retiree (`some 7`, `6` pre-retirement months, `60,000 lei` PFA earned before retirement,
       `prePensionCasIncomeBani = some 6000000`), with `elected = some 2430000` OR `elected = none`:
       `minThr = 6 × 4,050 = 24,300` -> `casBase = 24,300 lei`, **`CAS = 6,075 lei`** (NOT `12,150 lei`!).
    2. July 1 retiree (`some 7`, `60,000 lei` PFA earned AFTER retirement, `prePensionCasIncomeBani = some 0`):
       `0 < 24,300` -> **`casBase = 0`, `CAS = 0`**!
    3. July 1 retiree (`some 7`, `60,000 lei` PFA, `prePensionCasIncomeBani = none`):
       `casCumul ≥ 24,300` without pre-retirement evidence -> `.blocked (.missing [.historicalText 151 3])`!
    4. December retiree (`some 12`, `11` pre-retirement months, `100,000 lei` PFA earned before retirement):
       `minThr = 11 × 4,050 = 44,550` -> `casBase = 44,550 lei`, **`CAS = 11,137.50 lei`** (NOT `22,275 lei`!).
    5. Full-year pensioner (`pensionStartMonth = none` or `some 1`) -> **`CAS = 0`**.
    6. Conflicting `casExemptPensionerOrOwnSystem = true` with `pensionStartMonth = some 7` ->
       `.blocked (.conflict 1501 1513)`.
    7. Invalid `pensionStartMonth` (`some 0`, `some 13`, or `some 7` with `pensionBani = 0`) ->
       `.blocked (.conflict 1513 1513)`. -/
theorem b2_midyear_pensioner_art151_3_proration :
    let julyRetireeElected : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pensionBani := 10000
        pensionStartMonth := some 7
        prePensionCasIncomeBani := some 6000000
        casElectedBani := some 2430000 }
    let julyRetireeDefault : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pensionBani := 10000
        pensionStartMonth := some 7
        prePensionCasIncomeBani := some 6000000 }
    let julyRetireePostEarned : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pensionBani := 10000
        pensionStartMonth := some 7
        prePensionCasIncomeBani := some 0 }
    let julyRetireeMissingPre : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pensionBani := 10000
        pensionStartMonth := some 7
        prePensionCasIncomeBani := none }
    let decRetiree100k : AnnualReturnFacts :=
      { pfaGrossBani := 10000000
        pensionBani := 300000
        pensionStartMonth := some 12
        prePensionCasIncomeBani := some 10000000 }
    let fullYearNone : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pensionBani := 3000000
        pensionStartMonth := none }
    let fullYearJan : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pensionBani := 3000000
        pensionStartMonth := some 1 }
    let conflictOwnAndMonth : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        casExemptPensionerOrOwnSystem := true
        pensionBani := 10000
        pensionStartMonth := some 7 }
    let badMonthZero : AnnualReturnFacts :=
      { pfaGrossBani := 6000000, pensionBani := 10000, pensionStartMonth := some 0 }
    let badMonthNoPen : AnnualReturnFacts :=
      { pfaGrossBani := 6000000, pensionBani := 0, pensionStartMonth := some 7 }
    evalAnnualReturn 2025 d212MinimumWage4050 julyRetireeMissingPre = .blocked (.missing [.historicalText 151 3]) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 fullYearNone = .blocked (.missing [.historicalText 151 3]) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 conflictOwnAndMonth = .blocked (.conflict 1501 1513) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 badMonthZero = .blocked (.conflict 1513 1513) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 badMonthNoPen = .blocked (.conflict 1513 1513) ∧
    (match evalAnnualReturn 2025 d212MinimumWage4050 julyRetireeElected,
           evalAnnualReturn 2025 d212MinimumWage4050 julyRetireeDefault,
           evalAnnualReturn 2025 d212MinimumWage4050 julyRetireePostEarned,
           evalAnnualReturn 2025 d212MinimumWage4050 decRetiree100k,
           evalAnnualReturn 2025 d212MinimumWage4050 fullYearJan with
     | .ask .roundingScopeArt66 (.value rJulEl) (.value rJulElUp),
       .ask .roundingScopeArt66 (.value rJulDef) (.value rJulDefUp),
       .value rJulPost, .value rDec, .value rJan =>
         decide (rJulEl.casBaseBani = 2430000 ∧
                 rJulEl.casDueExactBani = 607500 ∧
                 rJulEl.casDueExactBani ≠ 1215000 ∧
                 rJulElUp.casBaseBani = 2430000 ∧
                 rJulElUp.casDueExactBani = 607500 ∧
                 rJulEl.taxExactBani = 479250 ∧
                 rJulDef.casBaseBani = 2430000 ∧
                 rJulDef.casDueExactBani = 607500 ∧
                 rJulDef.casDueExactBani ≠ 1215000 ∧
                 rJulDefUp.casBaseBani = 2430000 ∧
                 rJulDefUp.casDueExactBani = 607500 ∧
                 rJulPost.casBaseBani = 0 ∧
                 rJulPost.casDueExactBani = 0 ∧
                 rDec.casBaseBani = 4455000 ∧
                 rDec.casDueExactBani = 1113750 ∧
                 rDec.casDueExactBani ≠ 2227500 ∧
                 rJan.casBaseBani = 0 ∧
                 rJan.casDueExactBani = 0)
     | _, _, _, _, _ => false) = true := by
  decide +kernel

/-- **Deep Audit Regression (Opus `B-5`, `Art. 154(1) lit. a),(b)`) — Youth/Student Dividend CASS Exemption**:
    - `100,000 lei` 2026 dividends with `exemptArt154_1_a_or_b = true` ->
      **Bucket B CASS = `0`** (NOT `4,860 lei`!).
    - Contrast with `exemptArt154_1_a_or_b = false` -> Bucket B CASS = `4,860 lei`.
    - Bucket A independent (`30,000 lei` PFA) and agricultural (`30,000 lei`) CASS still apply! -/
theorem b5_art154_1_ab_student_dividend_cass_exempt :
    let studentDiv : AnnualReturnFacts :=
      { exemptPreviousYear := true
        exemptArt154_1_a_or_b := true
        dividends := [{ grossBani := 10000000, distributedYear := 2026, paidInIncomeYear := some true }] }
    let nonStudentDiv : AnnualReturnFacts :=
      { exemptPreviousYear := true
        exemptArt154_1_a_or_b := false
        dividends := [{ grossBani := 10000000, distributedYear := 2026, paidInIncomeYear := some true }] }
    let studentPfaAndDiv : AnnualReturnFacts :=
      { pfaGrossBani := 3000000
        exemptArt154_1_a_or_b := true
        dividends := [{ grossBani := 10000000, distributedYear := 2026, paidInIncomeYear := some true }] }
    (match evalAnnualReturn 2026 d212MinimumWage4050 studentDiv,
           evalAnnualReturn 2026 d212MinimumWage4050 nonStudentDiv,
           evalAnnualReturn 2026 d212MinimumWage4050 studentPfaAndDiv with
     | .value rStu, .value rNon, .value rBoth =>
         decide (rStu.bucketBCumulExactBani = 0 ∧
                 rStu.bucketBCassBaseBani = 0 ∧
                 rStu.bucketBCassAnnualExactBani = 0 ∧
                 rStu.bucketBCassAnnualExactBani ≠ 486000 ∧
                 rNon.bucketBCassAnnualExactBani = 486000 ∧
                 rBoth.cassATotalExactBani = 300000 ∧
                 rBoth.bucketBCassAnnualExactBani = 0)
     | _, _, _ => false) = true := by
  decide +kernel

/-- **Deep Audit Regression (Astra `D1` & `C-BUG-05`, `Art. 118(2^4)` + Astra `D2` / Opus `R2`, `Art. 174(9)(a)-(b)` & `174^1(10)`)**:
    1. `Art. 118(2^4)` deduction cap:
       - `100,000 lei` PFA − `70,000 lei` prior loss (`recalcNet = 30,000 lei`):
         `deductibleCas = 24,300 lei`, `deductibleCass = 5,700 lei`, sum = **`30,000 lei ≤ 30,000 lei`**!
       - `100 lei` PFA + `30,000 lei` salary + voluntary 12 MW CAS election (`casDue = 12,150 lei`):
         `deductibleCas = 100 lei`, `deductibleCass = 0`, sum = **`100 lei ≤ 100 lei`**!
    2. `Art. 174(9)(a)-(b)` & `Art. 174^1(10)` same-year `Art. 180(2)` optional CASS credit (non-transferable!):
       - `60,000 lei` PFA + `2,430 lei` same-year optional CASS paid (`Art. 174(9)(a)`):
         `cassATotal = 6,000 lei`, **`cassASettlement = 3,570 lei`** (NOT `6,000 lei`!).
       - **Astra `D2` / Opus `R2` exact reproducer**: `10,000 lei` salaried PFA (`cassATotal = 1,000 lei ≤ 6 MW`) +
         `30,000 lei` rents (`bucketBCassAnnual = 2,430 lei`) + `2,430 lei` optional CASS paid:
         `Art. 174(9)(b)` applies on Bucket A (`cassASettlement = 0`), and `Art. 174^1(10)` EXCLUDES applying
         the optional CASS again to Bucket B -> **`bucketBCassSettlement = 2,430 lei`** (NOT `1,000 lei`!).
       - Bucket B only (`pfa = 0` + `30,000 lei` rents + `2,430 lei` optional CASS paid):
         `Art. 174(9)` does not apply, so `Art. 174^1(10)` credits Bucket B -> **`bucketBCassSettlement = 0`**! -/
theorem d1_d2_art118_2_4_cap_and_art174_9_credit :
    let capLoss : AnnualReturnFacts :=
      { pfaGrossBani := 10000000
        priorLossCarryforwardBani := 7000000 }
    let capElect : AnnualReturnFacts :=
      { pfaGrossBani := 10000
        salaryBani := 3000000
        casElectedBani := some 4860000 }
    let optCreditA : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        sameYearOptionalCassPaidBani := 243000 }
    let optCreditAB : AnnualReturnFacts :=
      { pfaGrossBani := 1000000
        salaryBani := 3000000
        rentsNetBani := 3000000
        sameYearOptionalCassPaidBani := 243000 }
    let optCreditBOnly : AnnualReturnFacts :=
      { rentsNetBani := 3000000
        sameYearOptionalCassPaidBani := 243000 }
    (match evalAnnualReturn 2025 d212MinimumWage4050 capLoss,
           evalAnnualReturn 2025 d212MinimumWage4050 capElect,
           evalAnnualReturn 2025 d212MinimumWage4050 optCreditA,
           evalAnnualReturn 2025 d212MinimumWage4050 optCreditAB,
           evalAnnualReturn 2025 d212MinimumWage4050 optCreditBOnly with
     | .value rCap1, .value rCap2, .value rOptA, .value rOptAB, .value rOptB =>
         decide (rCap1.recalcNetExactBani = 3000000 ∧
                 rCap1.deductibleCasExactBani = 2430000 ∧
                 rCap1.deductibleCassExactBani = 570000 ∧
                 rCap1.deductibleCasExactBani + rCap1.deductibleCassExactBani = 3000000 ∧
                 rCap1.deductibleCasExactBani + rCap1.deductibleCassExactBani ≤ rCap1.recalcNetExactBani ∧
                 rCap2.recalcNetExactBani = 10000 ∧
                 rCap2.deductibleCasExactBani = 10000 ∧
                 rCap2.deductibleCassExactBani = 0 ∧
                 rCap2.deductibleCasExactBani + rCap2.deductibleCassExactBani ≤ rCap2.recalcNetExactBani ∧
                 rOptA.cassATotalExactBani = 600000 ∧
                 rOptA.cassASettlementExactBani = 357000 ∧
                 rOptA.cassASettlementExactBani ≠ 600000 ∧
                 rOptAB.cassATotalExactBani = 100000 ∧
                 rOptAB.cassASettlementExactBani = 0 ∧
                 rOptAB.bucketBCassAnnualExactBani = 243000 ∧
                 rOptAB.bucketBCassSettlementExactBani = 243000 ∧
                 rOptAB.bucketBCassSettlementExactBani ≠ 100000 ∧
                 rOptB.bucketBCassAnnualExactBani = 243000 ∧
                 rOptB.bucketBCassSettlementExactBani = 0)
     | _, _, _, _, _ => false) = true := by
  decide +kernel

/-- **Final Recheck Regression (Astra `B1` & Opus `F7`, `Art. 118(2),(4)` & `Art. 170(1)`)**:
    An unattributed single `disputedExpense` combined with non-empty `independentActivitiesNetBani`
    cannot be assigned to a specific source before per-source `Art. 118(4)` 70% loss caps and
    positive-sum `Art. 170(1)` aggregation, so `evalAnnualReturn` blocks cleanly with
    `.blocked (.conflict 1182 1700)` on BOTH Astra's (`[+60k, -50k]` + `[42k, 0]` + disputed `10k`)
    and Opus's (`[+100k, -50k]` + `[60k, 0]` + disputed `20k`) reproducers. -/
theorem final_b1_f7_disputed_expense_multi_activity_blocked :
    let astraB1 : AnnualReturnFacts :=
      { pensionBani := 3000000
        independentActivitiesNetBani := [6000000, -5000000]
        independentActivitiesPriorLossBani := [4200000, 0]
        disputedExpense := some { expenseId := 1, amountBani := 1000000 } }
    let opusF7 : AnnualReturnFacts :=
      { independentActivitiesNetBani := [10000000, -5000000]
        independentActivitiesPriorLossBani := [6000000, 0]
        disputedExpense := some { expenseId := 7, amountBani := 2000000 } }
    evalAnnualReturn 2025 d212MinimumWage4050 astraB1 = .blocked (.conflict 1182 1700) ∧
    evalAnnualReturn 2026 d212MinimumWage4050 opusF7 = .blocked (.conflict 1182 1700) := by
  decide +kernel

/-- **Final Recheck Regression (Astra `B2` & Opus `F1`, `Art. 151(3)`)**:
    1. **Astra `B2` gross-receipts bound**: July 1 retiree (`pensionStartMonth = some 7`, `pension = 100 lei`),
       `pfaGross = 60,000 lei`, `pfaDeductible = 50,000 lei` (annual net `10,000 < 24,300`, but all receipts
       could precede retirement and all expenses follow):
       - With `prePensionCasIncomeBani = none`: blocks with `.blocked (.missing [.historicalText 151 3])`
         (never silently returns `0` CAS!).
       - With `prePensionCasIncomeBani = some 6000000`: evaluates cleanly to **`casBase = 24,300 lei`,
         `CAS = 6,075 lei`** (`607,500` bani)!
    2. **Opus `F1` orphan `prePensionCasIncomeBani`**: supplying `prePensionCasIncomeBani = some 6000000`
       while `pensionStartMonth = none` blocks with `.blocked (.conflict 1513 1513)` (never silently ignored!). -/
theorem final_b2_f1_gross_bound_and_orphan_prepension :
    let astraB2Missing : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pfaDeductibleBani := 5000000
        pensionBani := 10000
        pensionStartMonth := some 7
        prePensionCasIncomeBani := none }
    let astraB2Supplied : AnnualReturnFacts :=
      { astraB2Missing with prePensionCasIncomeBani := some 6000000 }
    let opusF1Orphan : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pensionBani := 10000
        pensionStartMonth := none
        prePensionCasIncomeBani := some 6000000 }
    evalAnnualReturn 2025 d212MinimumWage4050 astraB2Missing = .blocked (.missing [.historicalText 151 3]) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 opusF1Orphan = .blocked (.conflict 1513 1513) ∧
    (match evalAnnualReturn 2025 d212MinimumWage4050 astraB2Supplied with
     | .ask .roundingScopeArt66 (.value rDown) (.value rUp) =>
         decide (rDown.casBaseBani = 2430000 ∧
                 rDown.casDueExactBani = 607500 ∧
                 rUp.casBaseBani = 2430000 ∧
                 rUp.casDueExactBani = 607500)
     | _ => false) = true := by
  decide +kernel

/-- **Final Recheck Regression (Astra `D2` & Opus `F2`, `Art. 174(9)(b)`, `Art. 174^1(10)`, `Art. 180(2)`, `Art. 182`)**:
    1. **Astra `D2` partial 25% `Art. 182` instalment**: `10,000 lei` PFA + `30,000 lei` salary + `30,000 lei`
       rents + `sameYearOptionalCassPaidBani = 60,750` (`607.50 lei` first instalment paid):
       - Credits the full statutory `2,430 lei` `Art. 180(2)` obligation on Bucket A -> **`cassASettlement = 0`**
         (NOT `392.50 lei`!), **`art180OptionUnpaidBalanceExactBani = 182,250`** (`1,822.50 lei`), and
         **`bucketBCassSettlement = 243,000`** (`2,430 lei`)!
    2. **Opus `F2` zero-discontinuity across `pfaNet < 0`, `= 0`, `= 0.01`**: `pfaGross = 10,000 lei`,
       `pfaDeductible ∈ {20,000; 10,000; 9,999.99}`, `rents = 30,000 lei`, `sameYearOptionalCassPaidBani = 2,430 lei`:
       - ALL THREE exercised `Art. 155(1)(b)` PFA activity (`hasPfaActivity = true`), so ALL THREE give
         **`cassASettlement = 0`**, **`art180OptionUnpaidBalanceExactBani = 0`**, and
         **`bucketBCassSettlement = 243,000`** (`2,430 lei`) — eliminating the 1-ban cliff!
    3. **Excessive optional CASS payment guard**: `sameYearOptionalCassPaidBani = 243,001 > 243,000`
       blocks with `.blocked (.conflict 1802 1749)`. -/
theorem final_d2_f2_art180_instalment_and_pfa_loss_continuity :
    let astraD2Partial : AnnualReturnFacts :=
      { pfaGrossBani := 1000000
        salaryBani := 3000000
        rentsNetBani := 3000000
        sameYearOptionalCassPaidBani := 60750 }
    let opusF2Loss : AnnualReturnFacts :=
      { pfaGrossBani := 1000000
        pfaDeductibleBani := 2000000
        rentsNetBani := 3000000
        sameYearOptionalCassPaidBani := 243000 }
    let opusF2Zero : AnnualReturnFacts :=
      { opusF2Loss with pfaDeductibleBani := 1000000 }
    let opusF2OneBan : AnnualReturnFacts :=
      { opusF2Loss with pfaDeductibleBani := 999999 }
    let excessiveOptPaid : AnnualReturnFacts :=
      { rentsNetBani := 3000000
        sameYearOptionalCassPaidBani := 243001 }
    evalAnnualReturn 2025 d212MinimumWage4050 excessiveOptPaid = .blocked (.conflict 1802 1749) ∧
    (match evalAnnualReturn 2025 d212MinimumWage4050 astraD2Partial,
           evalAnnualReturn 2025 d212MinimumWage4050 opusF2Loss,
           evalAnnualReturn 2025 d212MinimumWage4050 opusF2Zero,
           evalAnnualReturn 2025 d212MinimumWage4050 opusF2OneBan with
     | .value rPart, .value rLoss, .value rZero, .value rBan =>
         decide (rPart.cassATotalExactBani = 100000 ∧
                 rPart.cassASettlementExactBani = 0 ∧
                 rPart.cassASettlementExactBani ≠ 39250 ∧
                 rPart.art180OptionUnpaidBalanceExactBani = 182250 ∧
                 rPart.bucketBCassSettlementExactBani = 243000 ∧
                 rPart.totalD212OwedExactBani = 333000 ∧
                 rLoss.cassASettlementExactBani = 0 ∧
                 rLoss.art180OptionUnpaidBalanceExactBani = 0 ∧
                 rLoss.bucketBCassSettlementExactBani = 243000 ∧
                 rZero.cassASettlementExactBani = 0 ∧
                 rZero.art180OptionUnpaidBalanceExactBani = 0 ∧
                 rZero.bucketBCassSettlementExactBani = 243000 ∧
                 rBan.cassASettlementExactBani = 0 ∧
                 rBan.art180OptionUnpaidBalanceExactBani = 0 ∧
                 rBan.bucketBCassSettlementExactBani = 243000 ∧
                 rLoss.bucketBCassSettlementExactBani = rZero.bucketBCassSettlementExactBani ∧
                 rZero.bucketBCassSettlementExactBani = rBan.bucketBCassSettlementExactBani)
     | _, _, _, _ => false) = true := by
  decide +kernel

/-- **Final V2 Regression (Astra V2 `B2` multi-activity nets & `D2` zero-cash-paid July elector)**:
    1. **Astra V2 `B2` (`Art. 151(3)`)**: July 1 retiree with `independentActivitiesNetBani = [10,000, -1,000]`
       (where Activity A earned `60,000` before retirement and incurred `50,000` expenses after):
       - Omitting `prePensionCasIncomeBani` blocks with `.blocked (.missing [.historicalText 151 3])`
         instead of silently returning zero CAS;
       - Supplying `prePensionCasIncomeBani = some 6000000` returns `casBase = 24,300` and `CAS = 6,075`!
    2. **Astra V2 `D2` (`Art. 174(9)(b)` & `Art. 220^8(3)` `Legea 141/2025`)**: Uninsured July 15, 2025
       elector (`exercisedArt180OptionSameYear := true`, `sameYearOptionalCassPaidBani := 0`) earning
       `10,000` PFA, `30,000` salary, and `30,000` net rents:
       - Returns exact tuple `(cassASettlement = 0, art180OptionUnpaidBalance = 2,430, bucketBCassSettlement = 2,430)`! -/
theorem final_case2_b2_multinet_and_d2_zero_cash_option :
    let astraB2MultiOmitted : AnnualReturnFacts :=
      { pensionBani := 10000
        pensionStartMonth := some 7
        hasMultipleIndependentActivities := true
        independentActivitiesNetBani := [1000000, -100000] }
    let astraB2MultiSupplied : AnnualReturnFacts :=
      { astraB2MultiOmitted with prePensionCasIncomeBani := some 6000000 }
    let astraD2ZeroCashJulyElector : AnnualReturnFacts :=
      { pfaGrossBani := 1000000
        salaryBani := 3000000
        rentsNetBani := 3000000
        exercisedArt180OptionSameYear := true
        sameYearOptionalCassPaidBani := 0 }
    evalAnnualReturn 2025 d212MinimumWage4050 astraB2MultiOmitted =
      .blocked (.missing [.historicalText 151 3]) ∧
    (match evalAnnualReturn 2025 d212MinimumWage4050 astraB2MultiSupplied with
     | .value r => decide (r.casBaseBani = 2430000 ∧ r.casDueExactBani = 607500)
     | .ask _ (.value r1) (.value r2) =>
         decide (r1.casBaseBani = 2430000 ∧ r1.casDueExactBani = 607500 ∧
                 r2.casBaseBani = 2430000 ∧ r2.casDueExactBani = 607500)
     | _ => false) = true ∧
    (match evalAnnualReturn 2025 d212MinimumWage4050 astraD2ZeroCashJulyElector with
     | .value r =>
         decide (r.cassASettlementExactBani = 0 ∧
                 r.art180OptionUnpaidBalanceExactBani = 243000 ∧
                 r.bucketBCassSettlementExactBani = 243000)
     | _ => false) = true := by
  decide +kernel

/-- **Tier 0/1 Astra 6.3 Audit Closure Regressions (`G03`, `G04`, `G05`, `G06`)**:
    - `G03` (`Art. 170(4)(d)`): omitting `paidInIncomeYear` defaults to `none` and blocks with
      `.missing [.dividendPaidStatus]` on `30,000 lei` dividends; `some true` charges `2,430` CASS;
      `some false` charges `0` CASS.
    - `G04` (`Arts. 66, 135^1(3), 156, 170(3),(4)(d)`): `28,928.58` gross dividend with `explicitWithheldBani = none`
      straddles `6 MW = 24,300` (`24,300.0072` exact vs `24,299.58` Art. 66 rounded) -> blocks with
      `.missing [.dividendWithholdingEvidence]`; explicit `some 462900` gives `0` CASS; `some 462800` gives `2,430` CASS.
    - `G05` (`Legea 141/2025 Art. VII(1)(c),(h),(2)`): `27,500` paid 2026 interim dividend missing
      `distributingEntityFiscalYearStartYear` (`none`) blocks with `.missing [.historicalText 97 7]` in both
      `statutoryDividendRatePctFor` and `evalAnnualReturn`; `some 2025` gives `10%` and `2,430` CASS;
      `some 2026` gives `16%` and `0` CASS.
    - `G06` (`Arts. 150(1), 151(3)`): pensioner (`pensionBani = 6,000`, `pfaGrossBani = 60,000`) with
      omitted `pensionStartMonth = none` blocks with `.missing [.historicalText 151 3]`, while
      `some 1` gives `0` CAS and `some 7` + `prePensionCasIncomeBani = some 3000000` gives `6,075` CAS. -/
theorem check_G03_G04_G05_G06_closed :
    let div1 : DividendDistribution := { grossBani := 3000000, distributedYear := 2026 }
    let retired : AnnualReturnFacts := { pfaGrossBani := 6000000, pensionBani := 600000 }
    -- G03: omitted paidInIncomeYear blocks; some true -> 2,430 CASS; some false -> 0 CASS
    evalAnnualReturn 2026 d212MinimumWage4050 { dividends := [div1] } = .blocked (.missing [.dividendPaidStatus]) ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050 { dividends := [{ div1 with paidInIncomeYear := some true }] } with
     | .value r => r.bucketBCassAnnualExactBani == 243000 | _ => false) = true ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050 { dividends := [{ div1 with paidInIncomeYear := some false }] } with
     | .value r => r.bucketBCassAnnualExactBani == 0 | _ => false) = true ∧
    -- G04: 28,928.58 straddling 24,300 threshold blocks when explicitWithheldBani = none
    evalAnnualReturn 2026 d212MinimumWage4050
      { dividends := [{ div1 with grossBani := 2892858, paidInIncomeYear := some true, explicitWithheldBani := none }] } =
      .blocked (.missing [.dividendWithholdingEvidence]) ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050
      { dividends := [{ div1 with grossBani := 2892858, paidInIncomeYear := some true, explicitWithheldBani := some 462900 }] } with
     | .value r => r.bucketBCassAnnualExactBani == 0 | _ => false) = true ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050
      { dividends := [{ div1 with grossBani := 2892858, paidInIncomeYear := some true, explicitWithheldBani := some 462800 }] } with
     | .value r => r.bucketBCassAnnualExactBani == 243000 | _ => false) = true ∧
    -- G05: interim 2026 dividend missing distributingEntityFiscalYearStartYear blocks; some 2025 -> 10% & 2,430 CASS; some 2026 -> 16% & 0 CASS
    statutoryDividendRatePctFor { div1 with isInterimDistribution := true, distributingEntityFiscalYearStartYear := none } =
      .blocked (.missing [.historicalText 97 7]) ∧
    statutoryDividendRatePctFor { div1 with isInterimDistribution := true, distributingEntityFiscalYearStartYear := some 2025 } =
      .value 10 ∧
    evalAnnualReturn 2026 d212MinimumWage4050
      { dividends := [{ div1 with grossBani := 2750000, paidInIncomeYear := some true,
                                  isInterimDistribution := true, distributingEntityFiscalYearStartYear := none }] } =
      .blocked (.missing [.historicalText 97 7]) ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050
      { dividends := [{ div1 with grossBani := 2750000, paidInIncomeYear := some true,
                                  isInterimDistribution := true, distributingEntityFiscalYearStartYear := some 2025 }] } with
     | .value r => r.bucketBCassAnnualExactBani == 243000 | _ => false) = true ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050
      { dividends := [{ div1 with grossBani := 2750000, paidInIncomeYear := some true,
                                  isInterimDistribution := true, distributingEntityFiscalYearStartYear := some 2026 }] } with
     | .value r => r.bucketBCassAnnualExactBani == 0 | _ => false) = true ∧
    -- G06: pensioner with PFA and omitted pensionStartMonth blocks; some 1 -> 0 CAS; some 7 + 30k pre -> 6,075 CAS
    evalAnnualReturn 2026 d212MinimumWage4050 retired = .blocked (.missing [.historicalText 151 3]) ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050 { retired with pensionStartMonth := some 1 } with
     | .value r => r.casDueExactBani == 0 | _ => false) = true ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050 { retired with pensionStartMonth := some 7, prePensionCasIncomeBani := some 3000000 } with
     | .ask .roundingScopeArt66 (.value r1) (.value r2) =>
         r1.casDueExactBani == 607500 && r2.casDueExactBani == 607500
     | .value r => r.casDueExactBani == 607500
     | _ => false) = true := by
  decide +kernel

/-- Report the annual return separately from unpaid instalments under Arts. 180 and 182.
    Other-source inputs are considered for contributions only. -/
structure D212Filing extends D212Result where
  rentTaxDueExactBani : Rat
  rentFinalTaxExactBani : Rat
  cashStillDueExactBani : Rat
deriving DecidableEq, Repr

/-- An unverified fractional ban can move a dividend over a statutory threshold.
    Compare whole-leu rounding and withholding truncated to bani against the exact calculation. -/
def dividendBandNeedsEvidence (minimumWage : Nat) (inp : AnnualReturnFacts) (r : D212Result) : Bool :=
  if inp.exemptArt154_1_a_or_b then false
  else
    let floorDifference := sumDividendAmounts (fun d =>
      if d.paidInIncomeYear == some true && d.explicitWithheldBani.isNone && 2018 ≤ d.distributedYear then
        d.withholdingExactBani.map fun wh => wh - (wh.floor : Rat)
      else .value 0) inp.dividends
    hasDividendRoundingStraddlingThreshold minimumWage inp ||
    computeBucketBCassBase minimumWage (r.bucketBCumulExactBani + floorDifference) != r.bucketBCassBaseBani

/-- The calendar days of an income year. -/
def calendarDaysInYear (year : Nat) : Nat :=
  if isLeapYear year then 366 else 365

/-- Apply the disability reduction to the annual PFA base (Arts. 60.1, 122(5)), in proportion to
    the calendar days of the income year. Ordinary net rent bears 10% under
    Arts. 84, 84^1 and 123(2). Only self-assessed rent adds to the annual return. -/
def evalFiling (inp : AnnualReturnFacts) (rentWithheld : Bool) (daysInYear daysExempt : Nat)
    (r : D212Result) (art66 : Bool) : D212Filing :=
  let base := r.taxableBaseExactBani * ((daysInYear - daysExempt : Nat) : Rat) / (daysInYear : Rat)
  let exactTax := base / 10
  let rounded := if art66 then roundArt66HalfDownRat exactTax else roundHalfUpRat exactTax
  let rentTax := (inp.rentsNetBani : Rat) / 10
  let rentDue := if rentWithheld then 0 else rentTax
  let annual := r.totalD212OwedExactBani - (r.taxRoundedBani : Rat) + (rounded : Rat) + rentDue
  { toD212Result := { r with
        taxableBaseExactBani := base
        taxExactBani := exactTax
        taxRoundedBani := rounded
        totalD212OwedExactBani := annual }
    rentTaxDueExactBani := rentDue
    rentFinalTaxExactBani := rentTax - rentDue
    cashStillDueExactBani := annual + r.art180OptionUnpaidBalanceExactBani }

/-- `Art. 60 pct. 1`: the days of the income year on which the owner of independent income was a
    person "cu handicap grav sau accentuat". The annual return asks for them when it has a taxable
    base of independent income to reduce. -/
def factKeyPfaDisabilityExemptDays : FactKey := .transitionalAct 6001001

/-- Preserve upstream blockers and disputed expenses. Re-evaluate the rounding question
    on the reduced base and reject an elected CAS base below the applicable minimum. The disability
    days are asked only for a positive taxable base: `Art. 122(5)` reduces "venitul net anual sau
    venitul net anual impozabil", and a base of zero stays zero. -/
def filingVerdict (inp : AnnualReturnFacts) (rentWithheld : Bool) (daysInYear : Nat) (daysExempt : Option Nat) :
    Verdict D212Result → Verdict D212Filing
  | .blocked b => .blocked b
  | .ask .roundingScopeArt66 y _ => filingVerdict inp rentWithheld daysInYear daysExempt y
  | .ask q y n => Verdict.collapse (.ask q (filingVerdict inp rentWithheld daysInYear daysExempt y)
        (filingVerdict inp rentWithheld daysInYear daysExempt n))
  | .value r =>
    if dividendBandNeedsEvidence r.minimumWageBani inp r then .blocked (.missing [.dividendWithholdingEvidence])
    else if inp.casElectedBani.isSome && inp.casElectedBani != some r.casBaseBani then
      .blocked (.conflict 1482 1484)
    else if daysExempt.isNone && 0 < r.taxableBaseExactBani then
      .blocked (.missing [factKeyPfaDisabilityExemptDays])
    else
      let days := daysExempt.getD 0
      Verdict.collapse (.ask .roundingScopeArt66
        (.value (evalFiling inp rentWithheld daysInYear days r true))
        (.value (evalFiling inp rentWithheld daysInYear days r false)))

/-- The annual return of an income year, with the minimum wage in force on 1 January of that year.
    The coverage of the year is tested first, then every blocker of the return, the coverage of its dividends
    included, then more disability days than the year has, then the questions of the return. The disability
    days are asked last, and only when they can reduce a taxable base. -/
def evalAnnualReturnFiling (year : Nat) (givenJanuaryWageBani : Option Nat) (inp : AnnualReturnFacts)
    (rentWithheld : Bool) (daysExempt : Option Nat) : Verdict D212Filing :=
  (januaryMinimumWageBani year givenJanuaryWageBani).bind fun mw =>
    match evalAnnualReturnAtJanuaryWage year mw inp with
    | .blocked b => .blocked b
    | annual =>
        if daysExempt.any (calendarDaysInYear year < ·) then .blocked (.conflict 1225 6001)
        else filingVerdict inp rentWithheld (calendarDaysInYear year) daysExempt annual

/-- `Art. 135^1(3)`: both public rules of the annual return compute with the wage the schedule holds
    on 1 January of the income year, whatever wage the caller gives. A public rule that hands the
    core another wage for such a year makes this false. -/
theorem d212_rules_read_the_stored_wage (year mw : Nat)
    (hstored : januaryMinimumWageBani year none = .value mw)
    (given : D212MinimumWageSchedule) (givenBani : Option Nat) (inp : AnnualReturnFacts)
    (rentWithheld : Bool) (daysExempt : Nat) :
    evalAnnualReturn year given inp = evalAnnualReturnAtJanuaryWage year mw inp ∧
    evalAnnualReturnFiling year givenBani inp rentWithheld (some daysExempt) =
      (match evalAnnualReturnAtJanuaryWage year mw inp with
       | .blocked b => .blocked b
       | annual =>
           if calendarDaysInYear year < daysExempt then .blocked (.conflict 1225 6001)
           else filingVerdict inp rentWithheld (calendarDaysInYear year) (some daysExempt) annual) := by
  constructor
  · simp [evalAnnualReturn, januaryMinimumWageBani_stored year _ mw hstored, Verdict.bind]
  · simp [evalAnnualReturnFiling, januaryMinimumWageBani_stored year _ mw hstored, Verdict.bind]

/-- PFA receipts of 2024 are before coverage whether or not the disability days are given. For 2025
    the return asks for the days, and with none of them it computes. Receipts of 1,000 lei against
    2,000 lei of expenses leave no taxable base, so the return computes without the days. -/
theorem filing_asks_for_disability_days_after_coverage :
    evalAnnualReturnFiling 2024 none { pfaGrossBani := 4000000 } false none =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalAnnualReturnFiling 2025 none { pfaGrossBani := 4000000 } false none =
      .blocked (.missing [factKeyPfaDisabilityExemptDays]) ∧
    (match evalAnnualReturnFiling 2025 none { pfaGrossBani := 4000000 } false (some 0) with
     | .value _ => true
     | _ => false) = true ∧
    (match evalAnnualReturnFiling 2025 none { pfaGrossBani := 100000, pfaDeductibleBani := 200000 } false none with
     | .value r => r.taxableBaseExactBani == 0
     | _ => false) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- A 2025 return with PFA receipts and a 2024 dividend without withholding evidence is before
    coverage before the disability days are asked, and before the blocker of non-bank FX interest. -/
theorem filing_tests_dividend_coverage_first :
    let dividend2024 : DividendDistribution := { grossBani := 1000000, distributedYear := 2024 }
    let receipts : AnnualReturnFacts := { pfaGrossBani := 4000000, dividends := [dividend2024] }
    evalAnnualReturnFiling 2025 none receipts false none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalAnnualReturnFiling 2025 none receipts false (some 366) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalAnnualReturn 2025 d212MinimumWage4050 { receipts with fxLoanInterestBani := some 10000 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Net rent of 25,000 lei earned in 2027, with 4,050 lei given as the wage: the six wages of
    `Art. 170(2)` are 6 × 4,325 = 25,950 lei of `HG 146/2026`, so no CASS is due. -/
theorem rent_of_2027_reads_the_wage_of_2027 :
    (match extractArt66Branch (evalAnnualReturn 2027 d212MinimumWage4050 { rentsNetBani := 2500000 }) with
     | some r => r.minimumWageBani == 432500 && r.bucketBCassBaseBani == 0 &&
         r.bucketBCassAnnualExactBani == 0
     | none => false) = true := by
  decide +kernel

/-! ## 9. Catalog Single-Record Annual Return & Dated Dividend Entrypoints -/

/-- Ordinary rental income tax collection method (`Art. 84`, `Art. 84^1(6),(8)`). -/
inductive RentTaxMethodKind where
  | selfAssessed
  | finalWithholding
deriving DecidableEq, Repr

/-- Single-record catalog facts for annual return (`D212`) filing, packaging the five inputs
    of `evalAnnualReturnFiling` together with explicit rental collection method and consistency guards. -/
structure AnnualReturnFilingFacts where
  incomeYear : Nat
  givenJanuaryWageBani : Option Nat := none
  returnFacts : AnnualReturnFacts
  rentTaxMethod : Option RentTaxMethodKind := none
  pfaDisabilityExemptDays : Option Nat := none
deriving DecidableEq, Repr

/-- Certified annual return (`D212`) filing result extending `D212Filing` with the Bucket B CASS
    six-wage threshold, exact integer minimum-wage band multiple (`0`, `6`, `12`, or `24`), and explicit
    modeling assumptions. -/
structure AnnualReturnFilingResult extends D212Filing where
  bucketBCassThresholdBani : Nat
  bucketBCassMinimumWageCount : Nat
  assumptions : List Core.Assumption := []
deriving DecidableEq, Repr

private def fmtBaniAsLei (bani : Nat) : String :=
  let lei := bani / 100
  let rem := bani % 100
  if rem == 0 then toString lei
  else if rem < 10 then toString lei ++ ".0" ++ toString rem
  else toString lei ++ "." ++ toString rem

private def d212Assumptions (minimumWageBani : Nat) (rf : AnnualReturnFacts) : List Core.Assumption := [
  { key := "d212_jan1_minimum_wage_applied"
    field := some "facts_given_january_wage_lei"
    value := some (fmtBaniAsLei minimumWageBani) },
  { key := "d212_prior_losses_eligible_same_activity"
    field := some "facts_return_facts_prior_loss_carryforward_lei"
    value := none },
  { key := "d212_salary_pension_exemptions_reported_periods" },
  { key := "d212_prev_year_art174_8_separate_from_current_exemptions" }
] ++
(if rf.exercisedArt180OptionSameYear then
   [{ key := "d212_art180_option_valid_and_qualifies_for_credit" }]
 else [])

private def remapD212FilingBlocker (rf : AnnualReturnFacts) : Verdict D212Filing → Verdict D212Filing
  | .blocked (.conflict 1700 1180) =>
      if rf.hasMultipleIndependentActivities && rf.pfaGrossBani == 0 && rf.pfaDeductibleBani == 0 then
        .blocked (.missing [.inputFact "facts_return_facts_independent_activities_net_lei" []])
      else .blocked (.conflict 1700 1180)
  | .blocked (.missing keys) =>
      let expandKey (k : FactKey) : List FactKey :=
        if k == factKeyPfaDisabilityExemptDays then
          [.inputFact "facts_pfa_disability_exempt_days" []]
        else if k == .dividendPaidStatus then
          let rows := rf.dividends.zipIdx.filterMap fun (d, idx) =>
            if d.grossBani > 0 && d.paidInIncomeYear.isNone then
              some (.inputFact "facts_return_facts_dividends_paid_in_income_year" [idx])
            else none
          if rows.isEmpty then [.inputFact "facts_return_facts_dividends_paid_in_income_year" []] else rows
        else if k == .dividendWithholdingEvidence then
          let rows := rf.dividends.zipIdx.filterMap fun (d, idx) =>
            if d.grossBani > 0 && d.paidInIncomeYear == some true && d.explicitWithheldBani.isNone then
              some (.inputFact "facts_return_facts_dividends_explicit_withheld_lei" [idx])
            else none
          if rows.isEmpty then [.inputFact "facts_return_facts_dividends_explicit_withheld_lei" []] else rows
        else if k == .historicalText 97 7 then
          let rows := rf.dividends.zipIdx.filterMap fun (d, idx) =>
            if d.isInterimDistribution &&
               d.distributingEntityFiscalYearStartYear.isNone &&
               d.explicitWithheldBani.isNone &&
               decide (0 < d.grossBani) &&
               hasPriorYearInterimDividendTransition d.distributedYear then
              some (.inputFact "facts_return_facts_dividends_distributing_entity_fiscal_year_start_year" [idx])
            else none
          if rows.isEmpty then [k] else rows
        else if k == .historicalText 151 3 then
          if rf.pensionStartMonth.isNone then
            [.inputFact "facts_return_facts_pension_start_month" []]
          else
            [.inputFact "facts_return_facts_pre_pension_cas_income_lei" []]
        else [k]
      .blocked (.missing (keys.flatMap expandKey))
  | .ask q y n => .ask q (remapD212FilingBlocker rf y) (remapD212FilingBlocker rf n)
  | v => v

private def hasNonInterimWithFiscalYearStart (dividends : List DividendDistribution) : Bool :=
  dividends.any (fun d => !d.isInterimDistribution && d.distributingEntityFiscalYearStartYear.isSome)

private def hasOutOfWindowInterimFiscalYear (dividends : List DividendDistribution) : Bool :=
  dividends.any (fun d =>
    d.isInterimDistribution &&
    match d.distributingEntityFiscalYearStartYear with
    | none => false
    | some fyStart => !(fyStart == d.distributedYear || fyStart + 1 == d.distributedYear))

/-- Single-record catalog entrypoint for annual return (`D212`) filing: validates income-year
    and dividend coverage first, enforces interim-dividend fiscal-year consistency, `Art. 150(1)` /
    `Art. 151(3)` pension/own-system CAS consistency, `Art. 84^1(8)` rental method requirement,
    `Art. 180` optional CASS election consistency, and multi-activity bounds, then delegates to
    `evalAnnualReturnFiling` and certifies `bucketBCassThresholdBani` and `bucketBCassMinimumWageCount`. -/
def evalD212Filing (facts : AnnualReturnFilingFacts) : Verdict AnnualReturnFilingResult :=
  (januaryMinimumWageBani facts.incomeYear facts.givenJanuaryWageBani).bind fun _ =>
    (ruleSetForIncomeYear facts.incomeYear).bind fun _ =>
      let rf := facts.returnFacts
      if hasHistoricalPreCoverageDividendMissingEvidence rf.dividends then
        .blocked (.beforeCoverage RoFiscal.Parameters.Income.dividendTaxRate.earliest.first)
      else if hasNonInterimWithFiscalYearStart rf.dividends then
        .blocked (.conflict 9707 9709)
      else if hasOutOfWindowInterimFiscalYear rf.dividends then
        .blocked (.conflict 9707 9710)
      else if rf.pensionStartMonth.any (fun m => decide (m < 1) || decide (12 < m)) then
        .blocked (.conflict 151031 151031)
      else if rf.pensionBani == 0 && (rf.pensionStartMonth.isSome || rf.prePensionCasIncomeBani.isSome) then
        .blocked (.missing [.inputFact "facts_return_facts_pension_lei" []])
      else if rf.pensionStartMonth.isNone && rf.prePensionCasIncomeBani.isSome then
        .blocked (.missing [.inputFact "facts_return_facts_pension_start_month" []])
      else if rf.casExemptPensionerOrOwnSystem && rf.pensionStartMonth.any (1 < ·) then
        .blocked (.conflict 150011 151031)
      else
        let wholeYearCasExempt := rf.casExemptPensionerOrOwnSystem || rf.pensionStartMonth == some 1
        if wholeYearCasExempt && rf.prePensionCasIncomeBani.isSome then
          .blocked (.conflict 150011 151032)
        else if rf.independentActivitiesNetBani.isEmpty &&
            rf.prePensionCasIncomeBani.any (fun pre => decide (rf.pfaGrossBani + ipForCasArt150_2 rf < pre)) then
          .blocked (.conflict 151033 151033)
        else if 0 < rf.rentsNetBani && facts.rentTaxMethod.isNone then
          .blocked (.missing [.inputFact "facts_rent_tax_method" []])
        else if !rf.exercisedArt180OptionSameYear && 0 < rf.sameYearOptionalCassPaidBani then
          .blocked (.conflict 1802 1802)
        else
          let normalizedFacts : AnnualReturnFacts :=
            if wholeYearCasExempt then
              { rf with
                casExemptPensionerOrOwnSystem := true
                pensionStartMonth := none
                prePensionCasIncomeBani := none }
            else rf
          let rentWithheld := facts.rentTaxMethod == some .finalWithholding
          (remapD212FilingBlocker normalizedFacts
            (evalAnnualReturnFiling facts.incomeYear facts.givenJanuaryWageBani normalizedFacts
              rentWithheld facts.pfaDisabilityExemptDays)).map fun filing =>
            { toD212Filing := filing
              bucketBCassThresholdBani := 6 * filing.minimumWageBani
              bucketBCassMinimumWageCount :=
                if filing.minimumWageBani == 0 then 0 else filing.bucketBCassBaseBani / filing.minimumWageBani
              assumptions := d212Assumptions filing.minimumWageBani normalizedFacts }

/-- Single-year dated dividend burden facts (`Art. 97(7)`, `Art. 93(1)(e)`, `Art. 135^1(3)`,
    `Art. 154(1)(a),(b)`, `Art. 170(2)-(5)`). Every material fact (distribution year, payment status,
    interim status, separated agricultural vs non-agricultural Bucket B income, and Art. 154 exemption)
    must be supplied explicitly. -/
structure DividendAnnualFacts where
  incomeYear : Nat
  distributedYear : Nat
  grossDividendBani : Nat
  paidInIncomeYear : Option Bool
  isInterimDistribution : Bool
  distributingEntityFiscalYearStartYear : Option Nat := none
  explicitWithheldBani : Option Nat := none
  givenJanuaryWageBani : Option Nat := none
  otherBucketBInvestmentIncomeBani : Nat
  otherBucketBAgricultureIncomeBani : Nat
  exemptArt154Para1AOrB : Bool
  ceiIncomeDuringHolding : Option Bool := none
  ceiAdministratorInRomania : Option Bool := none
deriving DecidableEq, Repr

/-- Single-year dated dividend withholding, net dividend, Bucket B CASS, and total tax burden. -/
structure DividendAnnualResult where
  incomeYear : Nat
  distributedYear : Nat
  minimumWageBani : Nat
  dividendTaxRatePct : Nat
  ceiExempt : Bool
  withholdingExactBani : Rat
  netDividendExactBani : Rat
  bucketBCassThresholdBani : Nat
  bucketBCassBaseBani : Nat
  bucketBCassMinimumWageCount : Nat
  cassDueExactBani : Rat
  totalBurdenExactBani : Rat
  withholdingEvidenceRequired : Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Dated single-year dividend calculation (`Art. 97(7)`, `Legea 141/2025 Art. VII(1)(c),(2)`,
    `Legea 202/2026 Art. 19 pct. 11` / `Art. 93(1)(e)`, `Art. 135^1(3)`, `Art. 154(1)(a),(b)`,
    `Art. 170(2)-(5)`): supports distinct distribution vs payment/income years, protected interim
    distributions, CEI holding exemption (from 1 January 2027), and separate agricultural vs
    non-agricultural Bucket B income under `Art. 154(1)(a),(b)`. -/
def evalDividendAnnual (facts : DividendAnnualFacts) : Verdict DividendAnnualResult :=
  (ruleSetForIncomeYear facts.incomeYear).bind fun taxYear =>
    (januaryMinimumWageBani facts.incomeYear facts.givenJanuaryWageBani).bind fun minimumWage =>
      let wageConflict : Bool :=
        match januaryMinimumWageBani facts.incomeYear none, facts.givenJanuaryWageBani with
        | .value publishedWage, some suppliedWage => suppliedWage != publishedWage
        | _, _ => false
      if wageConflict then
        .blocked (.outOfScope 29001351)
      else if facts.incomeYear < facts.distributedYear then
        .blocked (.conflict 9707 1704)
      else if !facts.isInterimDistribution && facts.distributingEntityFiscalYearStartYear.isSome then
        .blocked (.conflict 9707 9709)
      else if facts.isInterimDistribution &&
          facts.distributingEntityFiscalYearStartYear.any
            (fun fyStart => !(fyStart == facts.distributedYear || fyStart + 1 == facts.distributedYear)) then
        .blocked (.conflict 9707 9710)
      else if facts.explicitWithheldBani.any (facts.grossDividendBani < ·) then
        .blocked (.conflict 9707 9708)
      else if facts.ceiIncomeDuringHolding == some true &&
          ymd facts.distributedYear 1 1 < RoFiscal.Parameters.Income.ceiDWithdrawalTaxRate.earliest.first then
        .blocked (.conflict 930105 202200)
      else if facts.grossDividendBani == 0 then
        let returnInput : AnnualReturnFacts :=
          { otherInvestmentsNetBani := facts.otherBucketBInvestmentIncomeBani
            agricultureNetBani := facts.otherBucketBAgricultureIncomeBani
            exemptArt154_1_a_or_b := facts.exemptArt154Para1AOrB }
        let core := evalD212Core taxYear minimumWage returnInput 0 true
        .value {
          incomeYear := facts.incomeYear
          distributedYear := facts.distributedYear
          minimumWageBani := minimumWage
          dividendTaxRatePct := 0
          ceiExempt := false
          withholdingExactBani := 0
          netDividendExactBani := 0
          bucketBCassThresholdBani := 6 * minimumWage
          bucketBCassBaseBani := core.bucketBCassBaseBani
          bucketBCassMinimumWageCount :=
            if minimumWage == 0 then 0 else core.bucketBCassBaseBani / minimumWage
          cassDueExactBani := core.bucketBCassAnnualExactBani
          totalBurdenExactBani := core.bucketBCassAnnualExactBani
          withholdingEvidenceRequired := false
        }
      else
        (RoFiscal.Articles.CapitalGains.ceiHoldingExemptWith
          (.inputFact "facts_cei_income_during_holding" [])
          (.inputFact "facts_cei_administrator_in_romania" [])
          (ymd facts.distributedYear 1 1)
          facts.ceiIncomeDuringHolding facts.ceiAdministratorInRomania).bind fun ceiExempt =>
          if ceiExempt then
            if facts.explicitWithheldBani.any (0 < ·) then
              .blocked (.conflict 930105 970701)
            else
              let returnInput : AnnualReturnFacts :=
                { otherInvestmentsNetBani := facts.otherBucketBInvestmentIncomeBani
                  agricultureNetBani := facts.otherBucketBAgricultureIncomeBani
                  exemptArt93_105Bani := facts.grossDividendBani
                  exemptArt154_1_a_or_b := facts.exemptArt154Para1AOrB }
              let core := evalD212Core taxYear minimumWage returnInput 0 true
              .value {
                incomeYear := facts.incomeYear
                distributedYear := facts.distributedYear
                minimumWageBani := minimumWage
                dividendTaxRatePct := 0
                ceiExempt := true
                withholdingExactBani := 0
                netDividendExactBani := (facts.grossDividendBani : Rat)
                bucketBCassThresholdBani := 6 * minimumWage
                bucketBCassBaseBani := core.bucketBCassBaseBani
                bucketBCassMinimumWageCount :=
                  if minimumWage == 0 then 0 else core.bucketBCassBaseBani / minimumWage
                cassDueExactBani := core.bucketBCassAnnualExactBani
                totalBurdenExactBani := core.bucketBCassAnnualExactBani
                withholdingEvidenceRequired := false
              }
          else if facts.paidInIncomeYear.isNone then
            .blocked (.missing [.inputFact "facts_paid_in_income_year" []])
          else
            let dist : DividendDistribution :=
              { grossBani := facts.grossDividendBani
                distributedYear := facts.distributedYear
                paidInIncomeYear := facts.paidInIncomeYear
                explicitWithheldBani := facts.explicitWithheldBani
                distributingEntityFiscalYearStartYear := facts.distributingEntityFiscalYearStartYear
                isInterimDistribution := facts.isInterimDistribution }
            let rateVerdict : Verdict Nat :=
              match statutoryDividendRatePctFor dist with
              | .blocked (.missing [.historicalText 97 7]) =>
                  if facts.isInterimDistribution && facts.distributingEntityFiscalYearStartYear.isNone then
                    .blocked (.missing [.inputFact "facts_distributing_entity_fiscal_year_start_year" []])
                  else .blocked (.missing [.historicalText 97 7])
              | v => v
            rateVerdict.bind fun ratePct =>
              let returnInput : AnnualReturnFacts :=
                { dividends := [dist]
                  otherInvestmentsNetBani := facts.otherBucketBInvestmentIncomeBani
                  agricultureNetBani := facts.otherBucketBAgricultureIncomeBani
                  exemptArt154_1_a_or_b := facts.exemptArt154Para1AOrB }
              let core := evalD212Core taxYear minimumWage returnInput 0 true
              let needsEvidence := dividendBandNeedsEvidence minimumWage returnInput core
              let withholding := core.dividendWithholdingPaidExactBani + core.dividendWithholdingUnpaidExactBani
              let netDiv := ratMaxZero ((facts.grossDividendBani : Rat) - withholding)
              .value {
                incomeYear := facts.incomeYear
                distributedYear := facts.distributedYear
                minimumWageBani := minimumWage
                dividendTaxRatePct := ratePct
                ceiExempt := false
                withholdingExactBani := withholding
                netDividendExactBani := netDiv
                bucketBCassThresholdBani := 6 * minimumWage
                bucketBCassBaseBani := core.bucketBCassBaseBani
                bucketBCassMinimumWageCount :=
                  if minimumWage == 0 then 0 else core.bucketBCassBaseBani / minimumWage
                cassDueExactBani := core.bucketBCassAnnualExactBani
                totalBurdenExactBani := withholding + core.bucketBCassAnnualExactBani
                withholdingEvidenceRequired := needsEvidence
                missingFacts := if needsEvidence then [.inputFact "facts_explicit_withheld_lei" []] else []
              }

/-- Sanity properties for `evalD212Filing`: certifies Bucket B minimum-wage band counts (`0`, `6`, `12`, `24`),
    missing rental tax method blocker, optional CASS without election conflict, non-interim fiscal year conflict,
    whole-year pension CAS exemption normalization, rejection of invalid pension month `0` under whole-year
    exemption, and rejection of pre-pension CAS income exceeding annual gross receipts. -/
theorem d212_filing_wage_count_and_guards :
    (match evalD212Filing {
        incomeYear := 2026
        returnFacts := { rentsNetBani := 5000000 }
        rentTaxMethod := some .selfAssessed
      } with
     | .value r =>
         r.bucketBCassThresholdBani == 2430000 && r.bucketBCassMinimumWageCount == 12 &&
         r.assumptions.length == 4 &&
         !(r.assumptions.any fun a => a.key == "d212_art180_option_valid_and_qualifies_for_credit") &&
         r.assumptions.head? == some {
           key := "d212_jan1_minimum_wage_applied"
           field := some "facts_given_january_wage_lei"
           value := some "4050" }
     | _ => false) = true ∧
    (match evalD212Filing {
        incomeYear := 2026
        returnFacts := { rentsNetBani := 5000000, exercisedArt180OptionSameYear := true }
        rentTaxMethod := some .selfAssessed
      } with
     | .value r =>
         r.assumptions.length == 5 &&
         r.assumptions.any fun a => a.key == "d212_art180_option_valid_and_qualifies_for_credit"
     | _ => false) = true ∧
    evalD212Filing {
      incomeYear := 2027
      returnFacts := {
        dividends := [
          { grossBani := 1000000, distributedYear := 2026, paidInIncomeYear := some true,
            isInterimDistribution := true, explicitWithheldBani := some 100000 },
          { grossBani := 1000000, distributedYear := 2027, paidInIncomeYear := some true,
            isInterimDistribution := true },
          { grossBani := 1000000, distributedYear := 2026, paidInIncomeYear := some true,
            isInterimDistribution := true }
        ]
      }
    } = .blocked (.missing [.inputFact "facts_return_facts_dividends_distributing_entity_fiscal_year_start_year" [2]]) ∧
    (match evalD212Filing {
        incomeYear := 2026
        returnFacts := { rentsNetBani := 1000000 }
        rentTaxMethod := some .selfAssessed
      } with
     | .value r => r.bucketBCassMinimumWageCount == 0
     | _ => false) = true ∧
    evalD212Filing {
      incomeYear := 2026
      returnFacts := { rentsNetBani := 1000000 }
      rentTaxMethod := none
    } = .blocked (.missing [.inputFact "facts_rent_tax_method" []]) ∧
    evalD212Filing {
      incomeYear := 2026
      returnFacts := { exercisedArt180OptionSameYear := false, sameYearOptionalCassPaidBani := 100000 }
    } = .blocked (.conflict 1802 1802) ∧
    evalD212Filing {
      incomeYear := 2026
      returnFacts := {
        dividends := [{ grossBani := 1000000, distributedYear := 2026, paidInIncomeYear := some true,
                        isInterimDistribution := false, distributingEntityFiscalYearStartYear := some 2025 }]
      }
    } = .blocked (.conflict 9707 9709) ∧
    evalD212Filing {
      incomeYear := 2026
      returnFacts := { pensionBani := 2000000, pensionStartMonth := some 1, prePensionCasIncomeBani := some 500000 }
    } = .blocked (.conflict 150011 151032) ∧
    evalD212Filing {
      incomeYear := 2026
      returnFacts := { casExemptPensionerOrOwnSystem := true, pensionStartMonth := some 0 }
    } = .blocked (.conflict 151031 151031) ∧
    evalD212Filing {
      incomeYear := 2026
      returnFacts := { pfaGrossBani := 1000000, pensionBani := 500000, pensionStartMonth := some 7,
                       prePensionCasIncomeBani := some 1500000 }
    } = .blocked (.conflict 151033 151033) := by
  decide +kernel

/-- A single Art. 68 net has the same filing as equivalent receipts less expenses.
    A loss stays signed and cannot rule out positive income before retirement. -/
theorem d212_single_activity_net :
    let file (rf : AnnualReturnFacts) := evalD212Filing {
      incomeYear := 2026, returnFacts := rf, pfaDisabilityExemptDays := some 0 }
    let single : AnnualReturnFacts := { independentActivitiesNetBani := [6000000] }
    let loss : AnnualReturnFacts := { independentActivitiesNetBani := [-12345] }
    file single = file { pfaGrossBani := 7000000, pfaDeductibleBani := 1000000 } ∧
    (match file loss with
     | .value r => r.pfaNetBani == -12345 && r.casBaseBani == 0 && r.cassABaseEffectiveBani == 0
     | _ => false) = true ∧
    file { loss with pensionBani := 500000, pensionStartMonth := some 7 } =
      .blocked (.missing [.inputFact "facts_return_facts_pre_pension_cas_income_lei" []]) ∧
    file { single with hasMultipleIndependentActivities := true } =
      .blocked (.missing [.inputFact "facts_return_facts_independent_activities_net_lei" []]) ∧
    file { single with pfaGrossBani := 7000000 } = .blocked (.conflict 1700 1180) ∧
    file { single with pfaDeductibleBani := 1 } = .blocked (.conflict 1700 1180) := by
  decide +kernel

/-- Sanity and regression properties for `evalDividendAnnual`: pre-coverage year blocks, 2025 uses `10%`,
    2026 uses `16%`, protected 2026 interim FY2025 dividend uses `10%`, cross-year 2025 distribution paid in
    2027 uses `10%` with the `HG 146/2026` January wage (`4,325 lei`), 2027 CEI holding exemption yields `0`
    tax and excludes dividend from CASS, and `30,000 lei` agricultural income with `Art. 154(1)(a),(b)`
    investment exemption yields `2,430 lei` CASS (not `0`). -/
theorem dividend_annual_dated_rates_and_evidence :
    let baseDiv (iy dy gross : Nat) : DividendAnnualFacts := {
      incomeYear := iy
      distributedYear := dy
      grossDividendBani := gross
      paidInIncomeYear := some true
      isInterimDistribution := false
      otherBucketBInvestmentIncomeBani := 0
      otherBucketBAgricultureIncomeBani := 0
      exemptArt154Para1AOrB := false
    }
    evalDividendAnnual (baseDiv 2024 2024 3000000) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalDividendAnnual { baseDiv 2026 2026 3000000 with givenJanuaryWageBani := some 432500 } =
      .blocked (.outOfScope 29001351) ∧
    evalDividendAnnual { baseDiv 2026 2026 3000000 with paidInIncomeYear := none } =
      .blocked (.missing [.inputFact "facts_paid_in_income_year" []]) ∧
    (match evalDividendAnnual (baseDiv 2025 2025 3000000) with
     | .value r =>
         r.dividendTaxRatePct == 10 && r.withholdingExactBani == 300000 &&
         r.netDividendExactBani == 2700000 && r.bucketBCassMinimumWageCount == 6 &&
         r.cassDueExactBani == 243000 && r.totalBurdenExactBani == 543000 && !r.withholdingEvidenceRequired
     | _ => false) = true ∧
    (match evalDividendAnnual (baseDiv 2026 2026 3000000) with
     | .value r =>
         r.dividendTaxRatePct == 16 && r.withholdingExactBani == 480000 &&
         r.netDividendExactBani == 2520000 && r.bucketBCassMinimumWageCount == 6 &&
         r.cassDueExactBani == 243000 && r.totalBurdenExactBani == 723000 && !r.withholdingEvidenceRequired
     | _ => false) = true ∧
    (match evalDividendAnnual { baseDiv 2026 2026 2750000 with
        isInterimDistribution := true, distributingEntityFiscalYearStartYear := some 2025 } with
     | .value r =>
         r.dividendTaxRatePct == 10 && r.withholdingExactBani == 275000 && r.cassDueExactBani == 243000
     | _ => false) = true ∧
    (match evalDividendAnnual (baseDiv 2027 2025 3000000) with
     | .value r =>
         r.dividendTaxRatePct == 10 && r.minimumWageBani == 432500 &&
         r.bucketBCassMinimumWageCount == 6 && r.cassDueExactBani == 259500
     | _ => false) = true ∧
    (match evalDividendAnnual { baseDiv 2026 2026 2892858 with } with
     | .value r =>
         r.withholdingEvidenceRequired &&
         r.missingFacts == [.inputFact "facts_explicit_withheld_lei" []]
     | _ => false) = true ∧
    evalDividendAnnual (baseDiv 2027 2027 3000000) =
      .blocked (.missing [.inputFact "facts_cei_income_during_holding" []]) ∧
    (match evalDividendAnnual { baseDiv 2027 2027 3000000 with
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true } with
     | .value r =>
         r.ceiExempt && r.dividendTaxRatePct == 0 && r.withholdingExactBani == 0 &&
         r.netDividendExactBani == 3000000 && r.cassDueExactBani == 0
     | _ => false) = true ∧
    evalDividendAnnual { baseDiv 2027 2027 3000000 with
      ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true,
      explicitWithheldBani := some 100000 } =
      .blocked (.conflict 930105 970701) ∧
    (match evalDividendAnnual { baseDiv 2027 2027 3000000 with
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true,
        explicitWithheldBani := some 0 } with
     | .value r => r.ceiExempt && r.withholdingExactBani == 0
     | _ => false) = true ∧
    evalDividendAnnual { baseDiv 2026 2026 3000000 with
      isInterimDistribution := true, distributingEntityFiscalYearStartYear := none,
      explicitWithheldBani := some 300000 } =
      .blocked (.missing [.inputFact "facts_distributing_entity_fiscal_year_start_year" []]) ∧
    (match evalDividendAnnual { baseDiv 2026 2026 3000000 with
        isInterimDistribution := true, distributingEntityFiscalYearStartYear := some 2025,
        explicitWithheldBani := some 300000 } with
     | .value r => r.dividendTaxRatePct == 10 && r.withholdingExactBani == 300000
     | _ => false) = true ∧
    (match evalDividendAnnual { baseDiv 2025 2025 1000000 with
        otherBucketBAgricultureIncomeBani := 3000000, exemptArt154Para1AOrB := true } with
     | .value r =>
         r.bucketBCassBaseBani == 2430000 && r.bucketBCassMinimumWageCount == 6 &&
         r.cassDueExactBani == 243000
     | _ => false) = true := by
  decide +kernel

end RoFiscal.Calculations.AnnualReturn
