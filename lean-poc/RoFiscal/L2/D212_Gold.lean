-- ABOUTME: Gold D212 Annual Engine unifying Spec A and Opus Spec B while fixing all 5 audited statutory bugs.
-- ABOUTME: Models Legea 227/2015 + Legea 141/2025 Art. VII(1)(c) with exact Rat arithmetic, Verdict trees, and kernel proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.Dated
import RoFiscal.Parameters.Income
import RoFiscal.Parameters.Payroll
import RoFiscal.L2.D212_SpecA
import RoFiscal.L2.D212_SpecB_Opus

namespace RoFiscal.L2.D212_Gold

open RoFiscal.Core

/-!
# Gold D212 Annual Engine (`D212_Gold`)

Synthesizes the strengths of blind formalizations `D212_SpecA` and `D212_SpecB_Opus` while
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
inductive GoldTaxYear where
  | y2025
  | y2026
deriving DecidableEq, Repr

/-- The first income year of a rule set. -/
def GoldTaxYear.toNat : GoldTaxYear → Nat
  | .y2025 => 2025
  | .y2026 => 2026

/-- Art. 170(1) Bucket A PFA annual CASS cap multiplier of a rule set: 60 MW or 72 MW. -/
def GoldTaxYear.pfaCassCapMultiplier : GoldTaxYear → Nat
  | .y2025 => 60
  | .y2026 => 72

/-- The rule set of an income year: the one whose `Art. 170(1)` cap the dated schedule
    `healthContributionCeilingInMinimumWages` holds on 1 January of that year. A year before the
    schedule starts is blocked with `beforeCoverage`. `Legea 239/2025 Art. XIII alin. (2) lit. b)`
    applies the 72 MW cap from income of 2026 and sets no end, so a later year keeps it. -/
def ruleSetForIncomeYear (incomeYear : Nat) : Verdict GoldTaxYear :=
  (RoFiscal.Parameters.Income.healthContributionCeilingInMinimumWages.eval (ymd incomeYear 1 1)).bind
    fun capMultiplier =>
      if capMultiplier = GoldTaxYear.y2025.pfaCassCapMultiplier then .value .y2025 else .value .y2026

/-- The schedule gives the cap of `Art. 170(1)` in force for income of 2025 and the cap of
    `Legea 239/2025 Art. XII pct. 19` from income of 2026, and nothing before 2025. -/
theorem healthContributionCeiling_eval (d : Day) :
    RoFiscal.Parameters.Income.healthContributionCeilingInMinimumWages.eval d =
      if d < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
      else if d < ymd 2026 1 1 then .value 60
      else .value 72 := by
  unfold Schedule.eval Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Income.healthContributionCeilingInMinimumWages, List.foldl,
    Option.any_none, Bool.false_eq_true, ite_false]
  by_cases h1 : d < ymd 2025 1 1
  · simp [h1]
  · by_cases h2 : d < ymd 2026 1 1
    · have h3 : ¬ ymd 2026 1 1 ≤ d := Int.not_le.mpr h2
      simp [h1, h2, h3]
    · have h3 : ymd 2026 1 1 ≤ d := Int.not_lt.mp h2
      simp [h1, h2, h3]

/-- Every income year gets the rule set that carries the cap of the schedule. A schedule step with
    a third cap makes this false, so the build stops until that cap has a rule set. -/
theorem ruleSetForIncomeYear_ceiling (incomeYear : Nat) (y : GoldTaxYear)
    (h : ruleSetForIncomeYear incomeYear = .value y) :
    RoFiscal.Parameters.Income.healthContributionCeilingInMinimumWages.eval (ymd incomeYear 1 1) =
      .value y.pfaCassCapMultiplier := by
  unfold ruleSetForIncomeYear at h
  rw [healthContributionCeiling_eval] at h ⊢
  by_cases h1 : ymd incomeYear 1 1 < ymd 2025 1 1
  · simp [h1, Verdict.bind] at h
  · by_cases h2 : ymd incomeYear 1 1 < ymd 2026 1 1
    · simp [h1, h2, Verdict.bind, GoldTaxYear.pfaCassCapMultiplier] at h
      simp [h1, h2, ← h, GoldTaxYear.pfaCassCapMultiplier]
    · simp [h1, h2, Verdict.bind, GoldTaxYear.pfaCassCapMultiplier] at h
      simp [h1, h2, ← h, GoldTaxYear.pfaCassCapMultiplier]

/-- Income of 2024 is before coverage, 2025 has the 60 MW rule set, 2026 and 2027 the 72 MW one. -/
theorem ruleSetForIncomeYear_beforeCoverage :
    ruleSetForIncomeYear 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) := by decide +kernel

theorem ruleSetForIncomeYear_sixtyWages : ruleSetForIncomeYear 2025 = .value .y2025 := by
  decide +kernel

theorem ruleSetForIncomeYear_seventyTwoWages : ruleSetForIncomeYear 2026 = .value .y2026 := by
  decide +kernel

theorem ruleSetForIncomeYear_afterLastStep : ruleSetForIncomeYear 2027 = .value .y2026 := by
  decide +kernel

/-- Art. 138 lit. a): 25% CAS rate. -/
def goldCasRate : Rate := { num := 25, den := 100, den_pos := by omega }

/-- Art. 156: 10% CASS rate. -/
def goldCassRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- Art. 64(1) & Art. 123(1): 10% personal income tax rate. -/
def goldIncomeTaxRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- Art. 118(4): 70% annual cap on carried-forward prior fiscal losses. -/
def goldLossCapRate : Rate := { num := 70, den := 100, den_pos := by omega }

/-- Dividend tax rate of `Art. 97(7)` for dividends distributed in a year, read from the dated
    schedule: `10%` from 1 January 2025 (`OUG 156/2024 Art. LXIV pct. 9`) and `16%` from 1 January 2026
    (`Legea 141/2025 Art. II pct. 5`). A year before the schedule starts is before coverage.
    `evalD212Gold` uses `dividendRateForDistribution` instead, which also
    handles modified-FY interim exceptions (`OUG 156/2024 Art. LXV(5)`, `Legea 141/2025 Art. VII(2)`)
    and blocks unsupported pre-2025 distributions lacking withholding evidence. -/
def dividendRateForDistributedYear (distributedYear : Nat) : Verdict Rate :=
  RoFiscal.Parameters.Income.dividendTaxRate.eval (ymd distributedYear 1 1)

/-- Exact nonnegative clamp `max(0, q)` on core Lean `Rat`. -/
def ratMaxZero (q : Rat) : Rat :=
  if q ≤ 0 then 0 else q

/-- Exact minimum of two `Rat` values. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Total structural sum over `List Rat`. -/
def sumRats : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRats xs

/-- Minimum wage schedule for an income year (Jan 1 statutory value + optional mid-year hike). -/
structure GoldMinWageSchedule where
  jan1Bani : Nat
  midYearBani : Option Nat := none
deriving DecidableEq, Repr

/-- Art. 135^1(3): always select the gross national minimum wage in force on January 1. -/
def d212MinWageBani (s : GoldMinWageSchedule) : Nat :=
  s.jan1Bani

/-- Reference Jan 1 minimum wage schedule: 4,050 RON = 405,000 bani. -/
def goldMw4050 : GoldMinWageSchedule :=
  { jan1Bani := 405000, midYearBani := none }

/-! ## 2. Unified Input & Output Types (`D212GoldInput`, `D212GoldResult`) -/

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
  distributingEntityFyStartYear : Option Nat := none
  isInterimDistribution : Bool := false
deriving DecidableEq, Repr

/-- Effective statutory dividend withholding rate in percent (`Art. 97(7)`, `OUG 156/2024 Art. LXV(5)`,
    `Legea 141/2025 Art. VII(1)(c),(2)`, `G05`):
    - Interim distribution in 2025 or 2026 missing `distributingEntityFyStartYear` (`none`) blocks
      with `.blocked (.missing [.historicalText 97 7])` instead of silently assuming `16%`/`10%`.
    - An interim distribution in the year after the one in which its fiscal year began takes the dated
      schedule `interimDividendTaxRate` on 1 January of that first year: the `8%` of
      `OUG 156/2024 Art. LXV(5)` for 2024 and the `10%` of `Legea 141/2025 Art. VII(2)` for 2025.
    - Otherwise, and when that schedule holds no rate for the year, the percent of the dated schedule
      `dividendTaxRate` for the year of distribution, which is before coverage for a year before 2025. -/
def statutoryDividendRatePctFor (d : DividendDistribution) : Verdict Nat :=
  let byDistributionYear :=
    (dividendRateForDistributedYear d.distributedYear).map (fun rate => rate.num * 100 / rate.den)
  if d.isInterimDistribution && d.distributingEntityFyStartYear.isNone &&
      (d.distributedYear == 2025 || d.distributedYear == 2026) then
    .blocked (.missing [.historicalText 97 7])
  else match d.isInterimDistribution, d.distributingEntityFyStartYear with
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
    dividendRateForDistributedYear 2025 = .value { num := 1, den := 10, den_pos := by decide } := by
  decide +kernel

theorem dividendRateForDistributedYear_2026 :
    dividendRateForDistributedYear 2026 = .value { num := 4, den := 25, den_pos := by decide } := by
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
      { grossBani := 0, distributedYear := year, isInterimDistribution := true, distributingEntityFyStartYear := some fy }
    statutoryDividendRatePctFor (interim 2024 2025) = .value 8 ∧
    statutoryDividendRatePctFor (interim 2025 2026) = .value 10 ∧
    statutoryDividendRatePctFor (interim 2026 2027) = .value 16 ∧
    statutoryDividendRatePctFor (interim 2025 2025) = .value 10 ∧
    statutoryDividendRatePctFor (interim 2023 2024) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Dividends distributed in 2024 are before the schedule's coverage. -/
theorem dividendRateForDistributedYear_before_coverage :
    dividendRateForDistributedYear 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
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
    nothing here: `evalD212GoldAtJanuaryWage` answers that blocker before it calls the core that sums
    (`hasHistoricalPre2025DividendMissingEvidence`, `hasMissingInterimDividendFy`). -/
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
    omits `distributingEntityFyStartYear` (`Legea 141/2025 Art. VII(1)(c),(h),(2)`, `G05`). -/
def hasMissingInterimDividendFy (divs : List DividendDistribution) : Bool :=
  divs.any (fun d =>
    d.isInterimDistribution &&
    d.distributingEntityFyStartYear.isNone &&
    d.explicitWithheldBani.isNone &&
    decide (0 < d.grossBani) &&
    (d.distributedYear == 2025 || d.distributedYear == 2026))

/-- True iff any pre-2025 dividend (`distributedYear < 2025`, covering BOTH unpaid 2018–2024 and
    pre-2018 `≤ 2017` paid/unpaid distributions) with `grossBani > 0` lacks `explicitWithheldBani`.
    No rate is stored for such a distribution, so the annual return answers it with `beforeCoverage`. -/
def hasHistoricalPre2025DividendMissingEvidence (divs : List DividendDistribution) : Bool :=
  divs.any (fun d =>
    decide (d.distributedYear < 2025) &&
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
structure D212GoldInput where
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
  /-- Art. 174^1(6): Bucket B CASS already withheld at source. -/
  bucketBCassWithheldBani : Nat := 0
  /-- `Art. 170(1)`, `Art. 148(1)`, `Art. 118(2)`: per-activity independent net incomes in bani.
      When non-empty, only strictly positive activities are summed for Bucket A CASS and CAS
      (fiscal losses from Activity B never offset positive net income from Activity A).
      Must not be combined with positive `pfaGrossBani` / `pfaDeductibleBani`. -/
  independentActivitiesNetBani : List Bani := []
  /-- `Art. 118(2)(a),(4)`: per-source carried-forward prior fiscal losses aligned 1-to-1 with
      `independentActivitiesNetBani`. Each `loss_i` offsets ONLY positive `net_i` from the SAME
      source (capped at `70% * net_i`), never another independent source. -/
  independentActivitiesPriorLossBani : List Nat := []
  /-- Guard flag: if `true` while `independentActivitiesNetBani` is empty, blocks with `.conflict 1700 1180`
      instead of silently netting distinct activities through single-activity `pfaGrossBani - pfaDeductibleBani`. -/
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
structure D212GoldResult where
  year : GoldTaxYear
  minWageBani : Nat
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
  /-- `Art. 174(12)` & `Art. 174^1`: excess Bucket B CASS withheld above annual Bucket B CASS liability,
      exported as refundable/compensable without silently netting against PIT or CAS in D212 settlement. -/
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

/-- Effective positive-aggregated PFA net income (`Art. 170(1)`, `Art. 148(1)`, `Art. 118(2)`):
    preserves single-activity `pfaGrossBani - (pfaDeductibleBani + extraDed)` when
    `independentActivitiesNetBani` is empty, and otherwise sums only strictly positive activities. -/
def effectivePfaNetBani (inp : D212GoldInput) (extraDeductibleBani : Nat) : Int :=
  if inp.independentActivitiesNetBani.isEmpty then
    (inp.pfaGrossBani : Int) - ((inp.pfaDeductibleBani + extraDeductibleBani : Nat) : Int)
  else
    sumPositiveBani inp.independentActivitiesNetBani - (extraDeductibleBani : Int)

/-- True iff `pensionStartMonth` is outside `1..12` or set while `pensionBani == 0`. -/
def hasInvalidPensionStartMonth (inp : D212GoldInput) : Bool :=
  match inp.pensionStartMonth with
  | none => false
  | some m => decide (m < 1) || decide (12 < m) || (inp.pensionBani == 0)

/-- True iff prior fiscal losses are ambiguously or incompatibly specified for independent activities
    (`Art. 118(2)(a),(4)` — prior fiscal losses offset ONLY positive net income from the SAME source):
    - Multi-activity (`hasMultipleIndependentActivities` or `independentActivitiesNetBani.length > 1`)
      with pooled `priorLossCarryforwardBani > 0` and empty `independentActivitiesPriorLossBani`;
    - Non-empty `independentActivitiesPriorLossBani` whose length mismatches `independentActivitiesNetBani`;
    - Both pooled `priorLossCarryforwardBani > 0` AND non-empty `independentActivitiesPriorLossBani`. -/
def hasInvalidMultiActivityPriorLoss (inp : D212GoldInput) : Bool :=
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
def casApplicableMonthsArt151_3 (inp : D212GoldInput) : Nat :=
  if inp.casExemptPensionerOrOwnSystem then 0
  else if inp.pensionBani > 0 then
    match inp.pensionStartMonth with
    | none => 0
    | some m => if 1 < m && m ≤ 12 then m - 1 else 0
  else 12

/-- Full-year `Art. 150(1)` CAS exemption flag (ignoring `Art. 151(3)` mid-year proration;
    `evalD212Gold` uses `casApplicableMonthsArt151_3` to distinguish full-year vs mid-year retirees). -/
def isCasExemptArt150_1 (inp : D212GoldInput) : Bool :=
  inp.casExemptPensionerOrOwnSystem || decide (0 < inp.pensionBani)

/-- `Art. 150(2)`: salaried employees (`salaryBani > 0`) are exempt from CAS on IP income. -/
def ipForCasArt150_2 (inp : D212GoldInput) : Nat :=
  if inp.salaryBani > 0 then 0 else inp.ipNetBani

/-- `Art. 154(1) lit. h^1)`: salaried employees (`salaryBani > 0`) and pensioners (`pensionBani > 0`)
    are exempt from CASS on intellectual-property income (`ipForCass = 0`). -/
def ipForCassArt154_1_h1 (inp : D212GoldInput) : Nat :=
  if inp.salaryBani > 0 || inp.pensionBani > 0 then 0 else inp.ipNetBani

/-- `Art. 148(3)`: CAS cumulated base = `max pfaNet 0 + ipForCas` (fiscal losses contribute `0`). -/
def computeGoldCasCumul (pfaNet : Int) (ipForCas : Nat) : Int :=
  max pfaNet 0 + (ipForCas : Int)

/-- True iff a pensioner (`pensionBani > 0`, not already marked `casExemptPensionerOrOwnSystem`)
    with positive CAS-relevant activity (`pfaGrossBani > 0`, multi-activity, or non-salaried IP)
    omitted `pensionStartMonth` (`Arts. 150(1), 151(3)`, `G06`). -/
def isMissingPensionStartMonth (inp : D212GoldInput) : Bool :=
  !inp.casExemptPensionerOrOwnSystem &&
  decide (0 < inp.pensionBani) &&
  inp.pensionStartMonth.isNone &&
  (decide (0 < inp.pfaGrossBani) || !inp.independentActivitiesNetBani.isEmpty ||
    decide (0 < ipForCasArt150_2 inp))

/-- True iff a mid-year pensioner (`pensionStartMonth = some m`, `2 ≤ m ≤ 12`) omitted
    `prePensionCasIncomeBani` while pre-retirement CAS cannot be ruled out:
    - For multi-activity inputs (`independentActivitiesNetBani ≠ []`), annual activity NETS cannot
      upper-bound pre-retirement gross receipts (post-retirement expenses can mask high pre-retirement
      earnings), so timing evidence is ALWAYS required.
    - For single-activity inputs, requires evidence whenever `pfaGrossBani + ipForCasArt150_2 ≥ (m - 1) * mw`. -/
def isMissingPrePensionCasIncome (mw : Nat) (inp : D212GoldInput) : Bool :=
  if inp.casExemptPensionerOrOwnSystem || inp.pensionBani == 0 then false
  else match inp.pensionStartMonth with
    | some m =>
        if 1 < m && m ≤ 12 then
          if !inp.independentActivitiesNetBani.isEmpty then
            inp.prePensionCasIncomeBani.isNone
          else
            let minThr : Nat := (m - 1) * mw
            let maxGrossPrePensionBound : Int :=
              (inp.pfaGrossBani : Int) + (ipForCasArt150_2 inp : Int)
            inp.prePensionCasIncomeBani.isNone && decide ((minThr : Int) ≤ maxGrossPrePensionBound)
        else false
    | none => false

/-- True iff `sameYearOptionalCassPaidBani` exceeds the `Art. 180(2)` statutory optional CASS
    liability (`6 * mw * 10%`, i.e., `2,430 lei` at `MW = 4,050 lei`). -/
def hasExcessiveOptionalCassPaid (mw : Nat) (inp : D212GoldInput) : Bool :=
  decide (0 < inp.sameYearOptionalCassPaidBani) &&
  decide (goldCassRate.exactBani ((6 * mw : Nat) : Int) < ((inp.sameYearOptionalCassPaidBani : Int) : Rat))

/-- `Art. 148(1)-(4)` & `Art. 150(1)`: annual CAS base in bani (full-year 12 / 24 MW thresholds). -/
def computeGoldCasBase (mw : Nat) (casCumul : Int) (casExempt : Bool)
    (casElectedBani : Option Nat) : Nat :=
  if casExempt then 0
  else
    let floor :=
      if casCumul ≥ (24 * mw : Int) then 24 * mw
      else if casCumul ≥ (12 * mw : Int) then 12 * mw
      else 0
    match casElectedBani with
    | none => floor
    | some c => max (max floor (12 * mw)) c

/-- `Art. 148(1)-(4)`, `Art. 150(1)`, & `Art. 151(3)`: annual CAS base in bani supporting mid-year
    pensioner proration:
    - `months = 0` -> `0` (`Art. 150(1)` full-year exempt);
    - `months = 12` -> standard `Art. 148(1)-(2)` 12 / 24 MW thresholds on `casIncome`;
    - `0 < months < 12` (`Art. 151(3)` mid-year retiree, express derogation from `Art. 148(1)-(2)`) ->
      SINGLE minimum threshold `minThr = months * mw` (NO `2 * months * mw` tier!) evaluated on
      pre-exemption income `casIncome`: `< minThr` -> `0`, `≥ minThr` -> `max minThr (casElectedBani.getD minThr)`. -/
def computeGoldCasBaseProrated (mw : Nat) (casIncome : Int) (months : Nat)
    (casElectedBani : Option Nat) : Nat :=
  if months == 0 then 0
  else if months == 12 then
    computeGoldCasBase mw casIncome false casElectedBani
  else
    let minThr := months * mw
    if casIncome < (minThr : Int) then 0
    else max minThr (casElectedBani.getD minThr)

/-- `Art. 170(1)` & `Art. 174(2)`: Bucket A PFA CASS base before the `Art. 174(6)` 6 MW floor. -/
def computeGoldCassABaseArt170_1 (year : GoldTaxYear) (mw : Nat) (pfaNet : Int) : Nat :=
  if pfaNet ≤ 0 then 0
  else min pfaNet.toNat (year.pfaCassCapMultiplier * mw)

/-- `Art. 174(7)-(8)`: personal or Bucket B exemption waiving the `Art. 174(6)` 6 MW PFA CASS floor. -/
def isFloorExempt (mw : Nat) (inp : D212GoldInput) (bucketBCumul : Rat) : Bool :=
  decide (6 * mw ≤ inp.salaryBani) ||
  decide (0 < inp.pensionBani) ||
  decide (((6 * mw : Nat) : Rat) ≤ bucketBCumul) ||
  inp.exemptPreviousYear

/-- `Art. 170(1)` + `Art. 174(2),(6)-(8)`: effective Bucket A PFA CASS base including 6 MW floor. -/
def computeGoldCassABaseEffective (year : GoldTaxYear) (mw : Nat) (pfaNet : Int)
    (floorExempt : Bool) : Nat :=
  if pfaNet ≤ 0 then 0
  else
    let base1 := computeGoldCassABaseArt170_1 year mw pfaNet
    if base1 < 6 * mw && !floorExempt then 6 * mw else base1

/-- `Art. 170(2)-(3)`: strict 6 / 12 / 24 MW step bands for Bucket B c)-h) CASS. -/
def computeGoldBucketBCassBase (mw : Nat) (cumulExactBani : Rat) : Nat :=
  if cumulExactBani < ((6 * mw : Nat) : Rat) then 0
  else if cumulExactBani < ((12 * mw : Nat) : Rat) then 6 * mw
  else if cumulExactBani < ((24 * mw : Nat) : Rat) then 12 * mw
  else 24 * mw

/-- True iff omitting `explicitWithheldBani` on a paid post-2017 dividend causes exact withholding
    vs whole-leu (`Art. 66` half-down / half-up) rounded withholding to straddle a `6/12/24 MW`
    Bucket B CASS threshold or the `Art. 174(7)(b)` Bucket A `6 MW` floor-waiver threshold (`G04`). -/
def hasDividendRoundingStraddlingThreshold (mw : Nat) (inp : D212GoldInput) : Bool :=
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
    (computeGoldBucketBCassBase mw cExact != computeGoldBucketBCassBase mw cArt66) ||
    (computeGoldBucketBCassBase mw cExact != computeGoldBucketBCassBase mw cHalfUp) ||
    (isFloorExempt mw inp cExact != isFloorExempt mw inp cArt66) ||
    (isFloorExempt mw inp cExact != isFloorExempt mw inp cHalfUp)

/-- `Art. 118(4)`: prior fiscal loss offset capped at 70% of positive PFA net income (`0` if `pfaNet ≤ 0`). -/
def computeGoldLossUsed (pfaNet : Int) (priorLossBani : Nat) : Rat :=
  if pfaNet ≤ 0 then 0
  else ratMin (priorLossBani : Rat) ((pfaNet : Rat) * goldLossCapRate.toRat)

/-- `Art. 118(4)`: single-source recalculated net income after 70%-capped prior fiscal loss (`0` if `netBani ≤ 0`). -/
def computePfaNetAfterLoss (netBani : Bani) (priorLossBani : Nat) : Rat :=
  if netBani ≤ 0 then 0
  else (netBani : Rat) - computeGoldLossUsed netBani priorLossBani

/-- `Art. 118(2)(a)-(b),(4)`: sum of per-source prior fiscal losses used across distinct independent activities.
    Each source's prior loss `loss_i` offsets ONLY positive `net_i` from that SAME source (capped at `70% * net_i`). -/
def computePerSourceLossUsed : List Bani → List Nat → Rat
  | [], _ => 0
  | _, [] => 0
  | n :: ns, l :: ls => computeGoldLossUsed n l + computePerSourceLossUsed ns ls

/-- `Art. 118(2)(a)-(b),(4)`: sum of per-source recalculated positive net incomes across distinct
    independent activities (applying each source's 70%-capped prior loss only to its own positive net). -/
def computePerSourceRecalcNet : List Bani → List Nat → Rat
  | [], _ => 0
  | n :: ns, [] => computePfaNetAfterLoss n 0 + computePerSourceRecalcNet ns []
  | n :: ns, l :: ls => computePfaNetAfterLoss n l + computePerSourceRecalcNet ns ls

/-- Core deterministic evaluator for a resolved income year, disputed expense, and rounding policy. -/
def evalGoldCore (year : GoldTaxYear) (mw : Nat) (inp : D212GoldInput)
    (extraDeductibleBani : Nat) (useArt66HalfDown : Bool) : D212GoldResult :=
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
  let bucketBCassBase : Nat := computeGoldBucketBCassBase mw bucketBCumul
  let bucketBCassAnnual : Rat := goldCassRate.exactBani (bucketBCassBase : Int)
  -- 2. Bucket A: PFA net (with multi-activity non-netting) & Art. 118(2),(4) per-source 70%-capped loss carryforward
  let pfaNet : Int := effectivePfaNetBani inp extraDeductibleBani
  let usePerSourceLoss : Bool :=
    !inp.independentActivitiesNetBani.isEmpty && !inp.independentActivitiesPriorLossBani.isEmpty
  let lossUsed : Rat :=
    if usePerSourceLoss then
      if pfaNet ≤ 0 then 0
      else computePerSourceLossUsed inp.independentActivitiesNetBani inp.independentActivitiesPriorLossBani
    else
      computeGoldLossUsed pfaNet inp.priorLossCarryforwardBani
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
  let casCumul : Int := computeGoldCasCumul pfaNet ipForCas
  let casIncomeForBase : Int :=
    if 0 < casMonths && casMonths < 12 then (inp.prePensionCasIncomeBani.getD 0 : Int)
    else casCumul
  let casBase : Nat := computeGoldCasBaseProrated mw casIncomeForBase casMonths inp.casElectedBani
  let casDue : Rat := goldCasRate.exactBani (casBase : Int)
  -- Art. 151(4): when casDue == 0, paid/withheld CAS is non-refundable ("nu se restituie");
  -- D212 does not silently net excess CAS withholding against PIT or CASS (any statutory
  -- compensation across fiscal claims follows CPF Art. 167(2), never Art. 151(4) non-refundable CAS).
  let casSettlement : Rat :=
    if casDue == 0 then 0 else ratMaxZero (casDue - (inp.casWithheldBani : Rat))
  let casExcessWithheld : Rat :=
    if 0 < casDue then ratMaxZero ((inp.casWithheldBani : Rat) - casDue) else 0
  -- 4. Bucket A PFA CASS (Art. 170(1), 174(1)-(2),(6)-(9)) & Bucket B settlement (Art. 174(12), Art. 174^1(6),(10))
  let floorExempt : Bool := isFloorExempt mw inp bucketBCumul
  let cassABase1 : Nat := computeGoldCassABaseArt170_1 year mw pfaNet
  let cassABaseEff : Nat := computeGoldCassABaseEffective year mw pfaNet floorExempt
  let cassA174_1 : Rat := goldCassRate.exactBani (cassABase1 : Int)
  let cassATotal : Rat := goldCassRate.exactBani (cassABaseEff : Int)
  let cassATopUp : Rat := cassATotal - cassA174_1
  let optCassStatutoryLiability : Rat := goldCassRate.exactBani ((6 * mw : Nat) : Int)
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
  -- Art. 174(12): excess Bucket B CASS withheld is refundable/compensable without silently netting PIT/CAS in D212.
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
    minWageBani := mw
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
def evalLeaf (year : GoldTaxYear) (mw : Nat) (inp : D212GoldInput)
    (extraDeductibleBani : Nat) : Verdict D212GoldResult :=
  let rArt66 := evalGoldCore year mw inp extraDeductibleBani true
  let rHalfUp := evalGoldCore year mw inp extraDeductibleBani false
  Verdict.collapse (.ask .roundingScopeArt66 (.value rArt66) (.value rHalfUp))

/-- Master Gold D212 Annual Engine returning `Verdict D212GoldResult`:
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
    6. Multi-activity flag with empty `independentActivitiesNetBani`, OR non-empty `independentActivitiesNetBani`
       colliding with positive `pfaGrossBani` / `pfaDeductibleBani` -> `.blocked (.conflict 1700 1180)`.
    7. Ambiguous or mismatched multi-activity prior fiscal loss (`Art. 118(2)(a),(4)`) -> `.blocked (.conflict 1182 1184)`.
    8. Unattributed `disputedExpense` combined with non-empty `independentActivitiesNetBani` ->
       `.blocked (.conflict 1182 1700)`.
    9. `sameYearOptionalCassPaidBani` exceeding `6 MW × 10%` (`Art. 180(2)`) -> `.blocked (.conflict 1802 1749)`.
    10. Chronologically impossible dividend (`distributedYear > incomeYear`) -> `.blocked (.conflict 9707 9707)`.
    11. Dividend `explicitWithheldBani > grossBani` -> `.blocked (.conflict 9707 9708)`.
    12. Unknown dividend payment status (`paidInIncomeYear = none ∧ grossBani > 0`) -> `.blocked (.missing [.dividendPaidStatus])`.
    15. Disputed `Art. 68(4)(j)` expense -> `.ask (.businessPurpose id)` + `.collapse`.
    16. Exact 50.00-ban tie on `taxExact` -> `.ask .roundingScopeArt66` + `.collapse`.
    It computes with the wage `mw` it is given. The public rules `evalD212Gold` and `evalD212GoldFiling`
    give it the wage of the dated schedule (`d212_rules_read_the_stored_wage`). -/
def evalD212GoldAtJanuaryWage (incomeYear : Nat) (mw : Nat)
    (inp : D212GoldInput) : Verdict D212GoldResult :=
  (ruleSetForIncomeYear incomeYear).bind fun y =>
      let fxBlocked :=
        match inp.fxLoanInterestBani with
        | some amt => decide (amt > 0)
        | none => false
      if hasHistoricalPre2025DividendMissingEvidence inp.dividends then
        .blocked (.beforeCoverage RoFiscal.Parameters.Income.dividendTaxRate.earliest.first)
      else if fxBlocked then
        .blocked (.unresolvedRef refIdArt68_5_n_Art27_7_b)
      else if inp.casExemptPensionerOrOwnSystem && inp.pensionStartMonth.isSome then
        .blocked (.conflict 1501 1513)
      else if hasInvalidPensionStartMonth inp then
        .blocked (.conflict 1513 1513)
      else if inp.pensionStartMonth.isNone && inp.prePensionCasIncomeBani.isSome then
        .blocked (.conflict 1513 1513)
      else if (inp.hasMultipleIndependentActivities && inp.independentActivitiesNetBani.isEmpty) ||
              (!inp.independentActivitiesNetBani.isEmpty &&
               (decide (0 < inp.pfaGrossBani) || decide (0 < inp.pfaDeductibleBani))) then
        .blocked (.conflict 1700 1180)
      else if hasInvalidMultiActivityPriorLoss inp then
        .blocked (.conflict 1182 1184)
      else if !inp.independentActivitiesNetBani.isEmpty && inp.disputedExpense.isSome then
        .blocked (.conflict 1182 1700)
      else if hasExcessiveOptionalCassPaid mw inp then
        .blocked (.conflict 1802 1749)
      else if hasFutureDividendDistribution incomeYear inp.dividends then
        .blocked (.conflict 9707 9707)
      else if hasExcessiveDividendWithholding inp.dividends then
        .blocked (.conflict 9707 9708)
      else if isMissingPensionStartMonth inp then
        .blocked (.missing [.historicalText 151 3])
      else if isMissingPrePensionCasIncome mw inp then
        .blocked (.missing [.historicalText 151 3])
      else if hasUnknownDividendPayment inp.dividends then
        .blocked (.missing [.dividendPaidStatus])
      else if hasMissingInterimDividendFy inp.dividends then
        .blocked (.missing [.historicalText 97 7])
      else if hasDividendRoundingStraddlingThreshold mw inp then
        .blocked (.missing [.dividendWithholdingEvidence])
      else
        match inp.disputedExpense with
        | none => evalLeaf y mw inp 0
        | some disp =>
            Verdict.collapse (.ask (.businessPurpose disp.expenseId)
              (evalLeaf y mw inp disp.amountBani)
              (evalLeaf y mw inp 0))

/-- `Art. 135^1(3)`: the gross national minimum wage in force on 1 January of the income year, in
    bani, read from its dated schedule. A wage the user gives stands in only for a year whose wage
    act is not published. A year before the schedule starts is blocked with `beforeCoverage`. -/
def januaryMinWageBani (incomeYear : Nat) (givenBani : Option Nat) : Verdict Nat :=
  RoFiscal.Parameters.Payroll.minimumGrossWage.evalOr givenBani (ymd incomeYear 1 1)

/-- On 1 January of 2025 and of 2026 the wage is the `4,050 lei` of `HG 1506/2024`, on 1 January 2027
    the `4,325 lei` of `HG 146/2026`, and a given wage does not replace a published one. -/
theorem januaryMinWageBani_eq :
    januaryMinWageBani 2024 none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    januaryMinWageBani 2025 none = .value 405000 ∧
    januaryMinWageBani 2026 none = .value 405000 ∧
    januaryMinWageBani 2026 (some 432500) = .value 405000 ∧
    januaryMinWageBani 2027 none = .value 432500 := by
  decide +kernel

/-- A year whose wage the schedule holds keeps that wage, whatever wage is given. -/
theorem januaryMinWageBani_stored (year : Nat) (given : Option Nat) (mw : Nat)
    (hstored : januaryMinWageBani year none = .value mw) :
    januaryMinWageBani year given = .value mw := by
  unfold januaryMinWageBani at *
  rw [evalOr_none] at hstored
  rw [evalOr_not_pending]
  · exact hstored
  · intro stop hon
    simp [Schedule.eval, hon] at hstored

/-- The annual return of an income year, computed with the minimum wage in force on 1 January of
    that year (`Art. 135^1(3)`). The wage of `mwSched` stands in only where no wage act is published. -/
def evalD212Gold (incomeYear : Nat) (mwSched : GoldMinWageSchedule)
    (inp : D212GoldInput) : Verdict D212GoldResult :=
  (januaryMinWageBani incomeYear (some (d212MinWageBani mwSched))).bind fun mw =>
    evalD212GoldAtJanuaryWage incomeYear mw inp

/-- Helper to read the Art. 66 branch from an unblocked, non-disputed `Verdict D212GoldResult`. -/
def extractArt66Branch : Verdict D212GoldResult → Option D212GoldResult
  | .value r => some r
  | .ask .roundingScopeArt66 (.value rArt66) _ => some rArt66
  | _ => none

/-! ## 4. Regression Proofs Fixing All 5 Audited Statutory Bugs (`decide +kernel`) -/

/-- **Bug 1 Fix (SpecA)**: Non-salaried taxpayer with `60,000 RON` PFA + `40,000 RON` IP.
    Under `Art. 148(3)` & `Art. 118(2^2)`:
    - Gold cumulates `60,000 + 40,000 = 100,000 >= 24 MW (97,200)` -> `casBase = 97,200 RON`, `cas = 24,300 RON`,
      pro-rated deductible CAS `24,300 * 60/100 = 14,580 RON`, taxable `39,420 RON`, tax `3,942 RON`.
    - SpecA omitted IP-CAS cumulation and gave `casBase = 48,600 RON`, `cas = 12,150 RON`. -/
theorem gold_bug1_nonsalaried_pfa_plus_ip_cas :
    let inp : D212GoldInput :=
      { pfaGrossBani := 10000000
        pfaDeductibleBani := 4000000
        ipNetBani := 4000000 }
    let vGold := evalD212Gold 2026 goldMw4050 inp
    let aSpecA := RoFiscal.L2.D212_SpecA.evalBucketAWithRounding .y2026 405000
      { grossRevenueBani := 10000000, deductibleExpensesBani := 4000000 } 0 true true
    (match vGold with
     | .value r =>
         decide (r.casCumulBani = 10000000 ∧
                 r.casBaseBani = 9720000 ∧
                 r.casDueExactBani = 2430000 ∧
                 r.deductibleCasExactBani = 1458000 ∧
                 r.cassAArt174_1ExactBani = 600000 ∧
                 r.bucketBCassBaseBani = 2430000 ∧
                 r.bucketBCassAnnualExactBani = 243000 ∧
                 r.taxableBaseExactBani = 3942000 ∧
                 r.taxRoundedBani = 394200)
     | _ => false) = true ∧
    -- Contrast with buggy SpecA (12 MW CAS instead of 24 MW):
    aSpecA.casBaseBani = 4860000 ∧
    aSpecA.casExactBani = 1215000 := by
  decide +kernel

/-- **Bug 2 Fix (SpecA)**: `28,000 RON` gross dividend distributed in 2025 and paid in 2026.
    Under `Legea 141/2025 Art. VII(1)(c)`:
    - Gold applies the **2025 distribution-year rate (10%)**: withholding `2,800 RON`,
      net paid `25,200 RON >= 6 MW (24,300 RON)` -> Bucket B CASS base `24,300 RON`, **CASS = `2,430 RON`**.
    - SpecA falsely applied the 2026 payment-year rate (16%): withholding `4,480 RON`,
      net paid `23,520 RON < 24,300 RON` -> **CASS = `0`**! -/
theorem gold_bug2_div_distributed_2025_paid_2026 :
    let inp : D212GoldInput :=
      { dividends :=
          [{ grossBani := 2800000
             distributedYear := 2025
             paidInIncomeYear := some true
             explicitWithheldBani := none }] }
    let vGold := evalD212Gold 2026 goldMw4050 inp
    let bSpecA := RoFiscal.L2.D212_SpecA.evalBucketB .y2026 405000
      { dividendsPaidGrossBani := 2800000 }
    (match vGold with
     | .value r =>
         decide (r.dividendWithholdingPaidExactBani = 280000 ∧
                 r.dividendNetPaidForCassExactBani = 2520000 ∧
                 r.bucketBCumulExactBani = 2520000 ∧
                 r.bucketBCassBaseBani = 2430000 ∧
                 r.bucketBCassAnnualExactBani = 243000)
     | _ => false) = true ∧
    -- Contrast with buggy SpecA (16% -> 23,520 net < 6 MW -> 0 CASS):
    bSpecA.dividendWithholdingPaidExactBani = 448000 ∧
    bSpecA.dividendNetPaidExactBani = 2352000 ∧
    bSpecA.cassBaseBani = 0 ∧
    bSpecA.cassAnnualExactBani = 0 := by
  decide +kernel

/-- **Bug 3 Fix (Opus)**: Pensioner (`pension = 30,000 RON`) with `60,000 RON` PFA net income.
    Under `Art. 150(1)`:
    - Gold exempts the pensioner from CAS (`casBase = 0`, `casDue = 0`), CASS = `6,000 RON`, tax = `5,400 RON`.
    - Opus omitted `Art. 150(1)` and charged `12,150 RON` CAS! -/
theorem gold_bug3_pensioner_art150_1_cas_zero :
    let inp : D212GoldInput :=
      { pfaGrossBani := 6000000
        pensionBani := 3000000
        pensionStartMonth := some 1 }
    let vGold := evalD212Gold 2026 goldMw4050 inp
    let rOpus := RoFiscal.BlindD212Opus.engine .y2026 RoFiscal.BlindD212Opus.mw4050
      { RoFiscal.BlindD212Opus.pfa (RoFiscal.BlindD212Opus.lei 60000) with
        pension := RoFiscal.BlindD212Opus.lei 30000 }
    (match vGold with
     | .value r =>
         decide (r.casBaseBani = 0 ∧
                 r.casDueExactBani = 0 ∧
                 r.cassATotalExactBani = 600000 ∧
                 r.taxRoundedBani = 540000)
     | _ => false) = true ∧
    -- Contrast with buggy Opus (charges 12,150 RON CAS to a pensioner):
    rOpus.casBase = 4860000 ∧
    rOpus.cas = 1215000 := by
  decide +kernel

/-- **Bug 4 Fix (Opus)**: Salaried employee (`salary = 30,000 RON`) with `40,000 RON` PFA + `20,000 RON` IP.
    Under `Art. 150(2)`:
    - Gold excludes IP from CAS (`ipForCas = 0`, `casCumul = 40,000 < 12 MW`) -> `casBase = 0`, `casDue = 0`.
    - Opus omitted `Art. 150(2)` and charged `12,150 RON` CAS on `40,000 + 20,000 = 60,000 >= 12 MW`! -/
theorem gold_bug4_salaried_ip_art150_2_cas_exempt :
    let inp : D212GoldInput :=
      { pfaGrossBani := 4000000
        salaryBani := 3000000
        ipNetBani := 2000000 }
    let vGold := evalD212Gold 2026 goldMw4050 inp
    let rOpus := RoFiscal.BlindD212Opus.engine .y2026 RoFiscal.BlindD212Opus.mw4050
      { RoFiscal.BlindD212Opus.pfa (RoFiscal.BlindD212Opus.lei 40000) with
        salary := RoFiscal.BlindD212Opus.lei 30000
        chItems := [RoFiscal.BlindD212Opus.item .intellectualProperty (RoFiscal.BlindD212Opus.lei 20000)] }
    (match vGold with
     | .value r =>
         decide (r.ipForCasBani = 0 ∧
                 r.casCumulBani = 4000000 ∧
                 r.casBaseBani = 0 ∧
                 r.casDueExactBani = 0)
     | _ => false) = true ∧
    -- Contrast with buggy Opus (overcharges 12,150 RON CAS on salaried IP):
    rOpus.casBase = 4860000 ∧
    rOpus.cas = 1215000 := by
  decide +kernel

/-- **Bug 5 Fix (Opus CRITICAL)**: `-10,000 RON` PFA fiscal loss paired with `50,000 RON` non-salaried IP.
    - Gold computes CAS on the `50,000 RON` IP (`12,150 RON`), sets `deductibleCas = 0` and `deductibleCass = 0`
      because `pfaNet ≤ 0`, and produces `taxableBase = 0`, `taxExact = 0`, `taxRounded = 0`.
    - Opus computed negative `casShare = -1/5` and charged `+243 RON` income tax on a `-10,000 RON` loss! -/
theorem gold_bug5_loss_plus_ip_zero_tax :
    let inp : D212GoldInput :=
      { pfaGrossBani := 0
        pfaDeductibleBani := 1000000
        ipNetBani := 5000000 }
    let vGold := evalD212Gold 2026 goldMw4050 inp
    let rOpus := RoFiscal.BlindD212Opus.engine .y2026 RoFiscal.BlindD212Opus.mw4050
      { RoFiscal.BlindD212Opus.pfa (RoFiscal.BlindD212Opus.lei 0) with
        pfaDeductible := RoFiscal.BlindD212Opus.lei 10000
        chItems := [RoFiscal.BlindD212Opus.item .intellectualProperty (RoFiscal.BlindD212Opus.lei 50000)] }
    (match vGold with
     | .value r =>
         decide (r.pfaNetBani = -1000000 ∧
                 r.casCumulBani = 5000000 ∧
                 r.casBaseBani = 4860000 ∧
                 r.casDueExactBani = 1215000 ∧
                 r.cassATotalExactBani = 0 ∧
                 r.deductibleCasExactBani = 0 ∧
                 r.deductibleCassExactBani = 0 ∧
                 r.taxableBaseExactBani = 0 ∧
                 r.taxExactBani = 0 ∧
                 r.taxRoundedBani = 0)
     | _ => false) = true ∧
    -- Contrast with buggy Opus (+243 RON tax on a -10,000 RON loss):
    rOpus.deductible = -243000 ∧
    rOpus.taxableBase = 243000 ∧
    rOpus.tax = 24300 := by
  decide +kernel

/-! ## 5. Universal Safety Theorem, Pre-2018 Dividends, & Official ANAF Examples -/

/-- **UNIVERSAL THEOREM (`Art. 118(2)(b),(2^4)` & `Art. 174(2)`)**:
    For ALL tax years, ALL minimum wages, ALL taxpayer inputs (including arbitrary IP income,
    elected CAS, dividends, or losses), and BOTH rounding policies: whenever effective PFA net income
    is `≤ 0`, `taxableBase = 0`, `taxExact = 0`, `taxRounded = 0`, `deductibleCas = 0`,
    `deductibleCass = 0`, and Bucket A PFA CASS (`cassAArt174_1`, `cassATopUp`) is `0`! -/
theorem gold_loss_never_taxed (year : GoldTaxYear) (mw : Nat) (inp : D212GoldInput)
    (extraDed : Nat) (useArt66 : Bool)
    (hle : effectivePfaNetBani inp extraDed ≤ 0) :
    let r := evalGoldCore year mw inp extraDed useArt66
    r.taxableBaseExactBani = 0 ∧
    r.taxExactBani = 0 ∧
    r.taxRoundedBani = 0 ∧
    r.deductibleCasExactBani = 0 ∧
    r.deductibleCassExactBani = 0 ∧
    r.cassAArt174_1ExactBani = 0 ∧
    r.cassATopUpExactBani = 0 := by
  simp only [evalGoldCore, computeGoldCassABaseArt170_1, computeGoldCassABaseEffective,
             hle, ↓reduceIte, ratMaxZero, ratMin, goldCassRate, Rate.exactBani, Rate.toRat]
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
theorem gold_pre2018_dividends_excluded :
    let inp : D212GoldInput :=
      { dividends :=
          [{ grossBani := 10000000
             distributedYear := 2017
             paidInIncomeYear := some true
             explicitWithheldBani := some 500000 }] }
    (match evalD212Gold 2026 goldMw4050 inp with
     | .value r =>
         decide (r.dividendNetPaidForCassExactBani = 0 ∧
                 r.bucketBCumulExactBani = 0 ∧
                 r.bucketBCassBaseBani = 0 ∧
                 r.bucketBCassAnnualExactBani = 0)
     | _ => false) = true := by
  decide +kernel

/-- **Official ANAF D212 Worked Examples (Example 2 & Example 3)** verified directly through `evalD212Gold`:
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
theorem gold_anaf_example2_and_example3 :
    -- ANAF D212 Example 2: 22,000 RON PFI employee (salary >= 6 MW)
    let ex2 : D212GoldInput :=
      { pfaGrossBani := 2200000
        salaryBani := 3000000 }
    -- ANAF D212 Example 3: 68k PFA - 20k loss + 50k IP + 48k net paid dividends (12,150 CAS & 4,860 CASS withheld)
    let ex3 : D212GoldInput :=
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
    (match evalD212Gold 2025 goldMw4050 ex2 with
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
    (match evalD212Gold 2025 goldMw4050 ex3 with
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
theorem gold_reg_art154_1_h1_salaried_ip_cass_exempt :
    let salIp : D212GoldInput :=
      { salaryBani := 3000000
        ipNetBani := 5000000 }
    let penIp : D212GoldInput :=
      { pensionBani := 3000000
        pensionStartMonth := some 1
        ipNetBani := 5000000 }
    let lowSalPfaIp : D212GoldInput :=
      { pfaGrossBani := 1000000
        salaryBani := 1000000
        ipNetBani := 5000000 }
    (match evalD212Gold 2026 goldMw4050 salIp,
           evalD212Gold 2026 goldMw4050 penIp,
           evalD212Gold 2026 goldMw4050 lowSalPfaIp with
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
theorem gold_reg_pre2025_dividend_requires_withheld :
    let missingEv : D212GoldInput :=
      { dividends :=
          [{ grossBani := 2650000
             distributedYear := 2024
             paidInIncomeYear := some true
             explicitWithheldBani := none }] }
    let with8Pct : D212GoldInput :=
      { dividends :=
          [{ grossBani := 2650000
             distributedYear := 2024
             paidInIncomeYear := some true
             explicitWithheldBani := some 212000 }] }
    evalD212Gold 2025 goldMw4050 missingEv = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (match evalD212Gold 2025 goldMw4050 with8Pct with
     | .value r =>
         decide (r.dividendWithholdingPaidExactBani = 212000 ∧
                 r.dividendNetPaidForCassExactBani = 2438000 ∧
                 r.bucketBCumulExactBani = 2438000 ∧
                 r.bucketBCassBaseBani = 2430000 ∧
                 r.bucketBCassAnnualExactBani = 243000)
     | _ => false) = true := by
  decide +kernel

/-! ## 6. Verdict Tree, Blockers, & Art. 135^1(3) Minimum Wage Invariance Theorems -/

/-- `Art. 135^1(3)`: Mid-year minimum wage hikes NEVER affect `evalD212Gold`. -/
theorem gold_ignores_midyear_mw (year jan1 : Nat) (mid1 mid2 : Option Nat) (inp : D212GoldInput) :
    evalD212Gold year { jan1Bani := jan1, midYearBani := mid1 } inp =
    evalD212Gold year { jan1Bani := jan1, midYearBani := mid2 } inp := by
  rfl

/-- An income year before the stored law text (e.g., 2024) blocks with `.beforeCoverage`. -/
theorem incomeYear_beforeCoverage_blocks (mwSched : GoldMinWageSchedule) (inp : D212GoldInput) :
    evalD212Gold 2024 mwSched inp = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  have hon : RoFiscal.Parameters.Payroll.minimumGrossWage.on (ymd 2024 1 1) =
      .beforeCoverage (ymd 2025 1 1) := by decide +kernel
  simp [evalD212Gold, januaryMinWageBani, Schedule.evalOr, Schedule.eval, hon, Verdict.bind]

/-- Positive non-bank FX loan interest (`Art. 68(5)(n) -> repealed Art. 27(7)(b)`) blocks with `.unresolvedRef 680514`
    once no dividend is before coverage. -/
theorem gold_fx_loan_blocks_l1_gap (y : GoldTaxYear) (mwSched : GoldMinWageSchedule)
    (inp : D212GoldInput) (amt : Nat) (hamt : amt > 0)
    (hdiv : hasHistoricalPre2025DividendMissingEvidence inp.dividends = false) :
    evalD212Gold y.toNat mwSched { inp with fxLoanInterestBani := some amt } =
    .blocked (.unresolvedRef refIdArt68_5_n_Art27_7_b) := by
  have h2025 := januaryMinWageBani_stored 2025 (some (d212MinWageBani mwSched)) 405000 (by decide +kernel)
  have h2026 := januaryMinWageBani_stored 2026 (some (d212MinWageBani mwSched)) 405000 (by decide +kernel)
  cases y <;> simp [evalD212Gold, evalD212GoldAtJanuaryWage, GoldTaxYear.toNat, h2025, h2026,
    ruleSetForIncomeYear_sixtyWages, ruleSetForIncomeYear_seventyTwoWages, Verdict.bind, hamt, hdiv]

/-- Unknown dividend payment status (`paidInIncomeYear = none ∧ grossBani > 0`) blocks with `.missing [.dividendPaidStatus]`. -/
theorem gold_unknown_dividend_payment_blocks :
    let inp : D212GoldInput :=
      { dividends :=
          [{ grossBani := 5000000
             distributedYear := 2026
             paidInIncomeYear := none
             explicitWithheldBani := none }] }
    evalD212Gold 2026 goldMw4050 inp = .blocked (.missing [.dividendPaidStatus]) := by
  decide +kernel

/-- Verdict open-texture checks: exact 50.00-ban tie emits `.ask .roundingScopeArt66` (`3,604` vs `3,605` RON),
    and a disputed `Art. 68(4)(j)` expense emits `.ask (.businessPurpose 7)`. -/
theorem gold_verdict_open_texture_branches :
    let vTie := evalD212Gold 2026 goldMw4050 { pfaGrossBani := 4005000 }
    let vDisp := evalD212Gold 2026 goldMw4050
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

/-! ## 7. Universal Bridge Theorem: Gold Agrees with Both SpecA & Opus on Shared Clean Domain -/

/-- Shared clean domain input where NONE of the 5 divergent statutory bugs fire:
    - non-pensioner (`pensionBani = 0`, `casExempt = false` — outside Opus Bug 3);
    - zero IP income (`ipNetBani = 0` — outside SpecA Bug 1, Opus Bug 4, and Opus Bug 5);
    - whole-leu dividends distributed in the SAME year as the income year (`distributedYear = y.toNat` — outside SpecA Bug 2);
    - no FX loan interest blocker, no disputed expense, known dividend payment status. -/
structure SharedCleanInput where
  grossBani : Nat
  deductibleBani : Nat
  priorLossBani : Nat := 0
  casElectedBani : Option Nat := none
  salaryBani : Nat := 0
  exemptPrevYear : Bool := false
  associationsBani : Nat := 0
  rentsBani : Nat := 0
  dividendsPaidGrossLei : Nat := 0
  dividendsUnpaidGrossLei : Nat := 0
  otherInvestmentsBani : Nat := 0
  agricultureBani : Nat := 0
  otherSourcesBani : Nat := 0
  exemptArt93_105Bani : Nat := 0
deriving DecidableEq, Repr

def GoldTaxYear.toSpecA : GoldTaxYear → RoFiscal.L2.D212_SpecA.TaxYearRule
  | .y2025 => .y2025
  | .y2026 => .y2026

def GoldTaxYear.toSpecB : GoldTaxYear → RoFiscal.BlindD212Opus.IncomeYear
  | .y2025 => .y2025
  | .y2026 => .y2026

def SharedCleanInput.toD212Input (y : GoldTaxYear) (s : SharedCleanInput) : D212GoldInput :=
  { pfaGrossBani := s.grossBani
    pfaDeductibleBani := s.deductibleBani
    priorLossCarryforwardBani := s.priorLossBani
    casElectedBani := s.casElectedBani
    casExemptPensionerOrOwnSystem := false
    salaryBani := s.salaryBani
    pensionBani := 0
    exemptPreviousYear := s.exemptPrevYear
    ipNetBani := 0
    associationsNetBani := s.associationsBani
    rentsNetBani := s.rentsBani
    dividends :=
      [ { grossBani := s.dividendsPaidGrossLei * 100
          distributedYear := y.toNat
          paidInIncomeYear := some true
          explicitWithheldBani := none }
      , { grossBani := s.dividendsUnpaidGrossLei * 100
          distributedYear := y.toNat
          paidInIncomeYear := some false
          explicitWithheldBani := none } ]
    otherInvestmentsNetBani := s.otherInvestmentsBani
    agricultureNetBani := s.agricultureBani
    otherSourcesBani := s.otherSourcesBani
    exemptArt93_105Bani := s.exemptArt93_105Bani
    bucketBCassWithheldBani := 0 }

def SharedCleanInput.toSpecAPfa (mw : RoFiscal.BlindD212Opus.MinWage)
    (s : SharedCleanInput) : RoFiscal.L2.D212_SpecA.PfaYearFacts :=
  { grossRevenueBani := s.grossBani
    deductibleExpensesBani := s.deductibleBani
    priorLossCarryforwardBani := s.priorLossBani
    floorExemptions :=
      { salaryAtLeast6MW := decide (mw.times 6 ≤ (s.salaryBani : Int))
        pensionIncome := false
        optedArt180PriorYear := s.exemptPrevYear }
    casExemptOwnSystemOrPensioner := false
    voluntaryCasElection := s.casElectedBani.isSome
    chosenCasBaseBani := s.casElectedBani }

def SharedCleanInput.toSpecAGroupCH (s : SharedCleanInput) : RoFiscal.L2.D212_SpecA.GroupCHFacts :=
  { associationsNetBani := s.associationsBani
    rentsNetBani := s.rentsBani
    dividendsPaidGrossBani := s.dividendsPaidGrossLei * 100
    dividendsDistributedUnpaidGrossBani := s.dividendsUnpaidGrossLei * 100
    otherInvestmentsNetBani := s.otherInvestmentsBani
    agricultureNetBani := s.agricultureBani
    otherSourcesBani := s.otherSourcesBani
    exemptArt93_105Bani := s.exemptArt93_105Bani }

def sharedDivWithheldBani (y : GoldTaxYear) (grossLei : Nat) : Nat :=
  match y with
  | .y2025 => grossLei * 10
  | .y2026 => grossLei * 16

def SharedCleanInput.toSpecBInput (y : GoldTaxYear)
    (s : SharedCleanInput) : RoFiscal.BlindD212Opus.D212Input :=
  { pfaGross := ⟨(s.grossBani : Int)⟩
    pfaDeductible := ⟨(s.deductibleBani : Int)⟩
    lossCarried := ⟨(s.priorLossBani : Int)⟩
    casElected := s.casElectedBani.map (fun c => ⟨(c : Int)⟩)
    salary := ⟨(s.salaryBani : Int)⟩
    pension := ⟨0⟩
    exemptPreviousYear := s.exemptPrevYear
    chItems :=
      [ { kind := .association, amount := ⟨(s.associationsBani : Int)⟩, withheld := ⟨0⟩, nonTaxable := false }
      , { kind := .rent, amount := ⟨(s.rentsBani : Int)⟩, withheld := ⟨0⟩, nonTaxable := false }
      , { kind := .dividend y.toNat true,
          amount := ⟨((s.dividendsPaidGrossLei * 100 : Nat) : Int)⟩,
          withheld := ⟨(sharedDivWithheldBani y s.dividendsPaidGrossLei : Int)⟩,
          nonTaxable := false }
      , { kind := .dividend y.toNat false,
          amount := ⟨((s.dividendsUnpaidGrossLei * 100 : Nat) : Int)⟩,
          withheld := ⟨(sharedDivWithheldBani y s.dividendsUnpaidGrossLei : Int)⟩,
          nonTaxable := false }
      , { kind := .investmentGain, amount := ⟨(s.otherInvestmentsBani : Int)⟩, withheld := ⟨0⟩, nonTaxable := false }
      , { kind := .agriculture, amount := ⟨(s.agricultureBani : Int)⟩, withheld := ⟨0⟩, nonTaxable := false }
      , { kind := .otherSources, amount := ⟨(s.otherSourcesBani : Int)⟩, withheld := ⟨0⟩, nonTaxable := false }
      , { kind := .interest, amount := ⟨(s.exemptArt93_105Bani : Int)⟩, withheld := ⟨0⟩, nonTaxable := true } ] }

/-! ### Private Arithmetic Helpers for the Universal Bridge Proof -/

private theorem rat_eq_num_div_den (q : Rat) :
    q = (q.num : Rat) / ((q.den : Int) : Rat) := by
  have h1 : Rat.divInt q.num (q.den : Int) = q := by
    cases q with
    | mk' n d hnz hred =>
      simp only [Rat.divInt, mkRat, Rat.normalize, hnz, ↓reduceDIte]
      have hgcd : n.natAbs.gcd d = 1 := hred
      simp [hgcd]
  rw [← Rat.divInt_eq_div, h1]

private theorem bridge_art66_eq (q : Rat) (hq0 : 0 ≤ q) :
    roundArt66HalfDownRat q = RoFiscal.BlindD212Opus.art66 q := by
  simp only [roundArt66HalfDownRat, roundArt66HalfDownPosRat, hq0, ↓reduceIte,
             RoFiscal.BlindD212Opus.art66]
  have hd_pos : (0 : Int) < (q.den : Int) := by have := q.den_nz; omega
  have hscale_pos : (0 : Int) < 100 * (q.den : Int) := by omega
  let d : Int := (q.den : Int)
  let scale : Int := 100 * d
  let leu : Int := q.num / scale
  let rem : Int := q.num % scale
  have hdivmod : scale * leu + rem = q.num := Int.mul_ediv_add_emod q.num scale
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg q.num (by omega)
  have hrem_lt : rem < scale := Int.emod_lt_of_pos q.num hscale_pos
  have hq : q = (q.num : Rat) / (d : Rat) := rat_eq_num_div_den q
  have hd_rat_pos : (0 : Rat) < (d : Rat) := Rat.intCast_lt_intCast.mpr hd_pos
  have hscale_rat_pos : (0 : Rat) < (scale : Rat) := Rat.intCast_lt_intCast.mpr hscale_pos
  have hsc : (scale : Rat) = 100 * (d : Rat) := by
    simp only [scale, Rat.intCast_mul]; rfl
  have hq100 : q / 100 = (q.num : Rat) / (scale : Rat) := by
    rw [hq, hsc]; grind
  have hle : (leu : Rat) ≤ q / 100 := by
    rw [hq100]
    have hnum : (leu : Rat) * (scale : Rat) ≤ (q.num : Rat) := by
      rw [← Rat.intCast_mul]
      exact Rat.intCast_le_intCast.mpr (by have : leu * scale = scale * leu := Int.mul_comm leu scale; omega)
    by_cases hlt : (q.num : Rat) / (scale : Rat) < (leu : Rat)
    · have h2 : (q.num : Rat) < (leu : Rat) * (scale : Rat) := (Rat.div_lt_iff hscale_rat_pos).mp hlt
      grind
    · grind
  have hlt : q / 100 < ((leu + 1 : Int) : Rat) := by
    rw [hq100, Rat.div_lt_iff hscale_rat_pos, ← Rat.intCast_mul]
    have hmul : (leu + 1) * scale = scale * leu + scale := by
      rw [Int.add_mul, Int.one_mul, Int.mul_comm]
    exact Rat.intCast_lt_intCast.mpr (by omega)
  have hfloor : (q / 100).floor = leu := by
    have h1 : leu ≤ (q / 100).floor := Rat.le_floor_iff.mpr hle
    have h2 : ((q / 100).floor : Rat) < ((leu + 1 : Int) : Rat) := by
      have hf := Rat.floor_le (q / 100)
      grind
    have h3 : (q / 100).floor < leu + 1 := Rat.intCast_lt_intCast.mp h2
    omega
  rw [hfloor]
  have hsub : q - 100 * (leu : Rat) = (rem : Rat) / (d : Rat) := by
    rw [hq]
    have hnum_eq : (q.num : Rat) = (scale : Rat) * (leu : Rat) + (rem : Rat) := by
      rw [← Rat.intCast_mul, ← Rat.intCast_add, hdivmod]
    rw [hnum_eq, hsc]
    grind
  have hiff : (2 * rem ≤ scale) ↔ (q - 100 * (leu : Rat) ≤ 50) := by
    rw [hsub]
    constructor
    · intro h2
      by_cases hgt : (50 : Rat) < (rem : Rat) / (d : Rat)
      · have h2' : (50 : Rat) * (d : Rat) < (rem : Rat) := (Rat.lt_div_iff hd_rat_pos).mp hgt
        have h3 : ((50 * d : Int) : Rat) < (rem : Rat) := by
          rw [Rat.intCast_mul]; exact h2'
        have h4 : 50 * d < rem := Rat.intCast_lt_intCast.mp h3
        omega
      · grind
    · intro hle50
      by_cases hgt2 : 2 * rem ≤ scale
      · exact hgt2
      · have h4 : 50 * d < rem := by omega
        have h3 : ((50 * d : Int) : Rat) < (rem : Rat) := Rat.intCast_lt_intCast.mpr h4
        have h2' : (50 : Rat) * (d : Rat) < (rem : Rat) := by
          rw [Rat.intCast_mul] at h3; exact h3
        have h1 : (50 : Rat) < (rem : Rat) / (d : Rat) := (Rat.lt_div_iff hd_rat_pos).mpr h2'
        grind
  change (if 2 * rem ≤ scale then leu * 100 else (leu + 1) * 100) =
    if q - 100 * (leu : Rat) ≤ 50 then 100 * leu else 100 * (leu + 1)
  by_cases hc : 2 * rem ≤ scale
  · have hc' : q - 100 * (leu : Rat) ≤ 50 := hiff.mp hc
    simp only [hc, hc', ↓reduceIte]; omega
  · have hc' : ¬(q - 100 * (leu : Rat) ≤ 50) := fun h => hc (hiff.mpr h)
    simp only [hc, hc', ↓reduceIte]; omega

private theorem bridge_mw_times (mw : RoFiscal.BlindD212Opus.MinWage) (k : Nat) :
    mw.times k = ((k * (mw.lei * 100) : Nat) : Int) := by
  simp only [RoFiscal.BlindD212Opus.MinWage.times, Int.natCast_mul]
  have h100 : ((100 : Nat) : Int) = 100 := rfl
  rw [h100, Int.mul_assoc]

private theorem bridge_extract_leaf (y : GoldTaxYear) (mw : Nat) (inp : D212GoldInput) :
    extractArt66Branch (evalLeaf y mw inp 0) = some (evalGoldCore y mw inp 0 true) := by
  simp only [evalLeaf, Verdict.collapse]
  by_cases h : (Verdict.value (evalGoldCore y mw inp 0 true) ==
                Verdict.value (evalGoldCore y mw inp 0 false)) = true
  · simp [h, extractArt66Branch]
  · simp [h, extractArt66Branch]

private theorem ratMaxZero_nonneg (q : Rat) : 0 ≤ ratMaxZero q := by
  simp only [ratMaxZero]
  by_cases hle : q ≤ 0
  · simp [hle]
  · simp only [hle, ↓reduceIte]; grind

private theorem computeGoldCasBaseProrated_12 (mw : Nat) (casCumul : Int) (casElected : Option Nat) :
    computeGoldCasBaseProrated mw casCumul 12 casElected =
    computeGoldCasBase mw casCumul false casElected := rfl

private theorem ratMaxZero_of_nonneg {q : Rat} (h : 0 ≤ q) : ratMaxZero q = q := by
  simp only [ratMaxZero]
  by_cases hle : q ≤ 0
  · have h0 : q = 0 := by grind
    simp [h0]
  · simp [hle]

private theorem ratMaxZero_capped_deductions_eq (recalc dedCas dedCass : Rat)
    (hrecalc : 0 ≤ recalc) (hcass : 0 ≤ dedCass) :
    let cap := ratMaxZero recalc
    let c1 := ratMin dedCas cap
    let c2 := ratMin dedCass (ratMaxZero (cap - c1))
    ratMaxZero (recalc - c1 - c2) = ratMaxZero (recalc - dedCas - dedCass) := by
  dsimp only
  rw [ratMaxZero_of_nonneg hrecalc]
  simp only [ratMin, ratMaxZero]
  by_cases h1 : dedCas ≤ recalc
  · have hsub : 0 ≤ recalc - dedCas := by grind
    have hsub_rmz : (if recalc - dedCas ≤ 0 then (0 : Rat) else recalc - dedCas) = recalc - dedCas := by
      by_cases hz : recalc - dedCas ≤ 0 <;> grind
    simp only [h1, ↓reduceIte, hsub_rmz]
    by_cases h2 : dedCass ≤ recalc - dedCas
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      have hle0 : recalc - dedCas - dedCass ≤ 0 := by grind
      have h0 : recalc - dedCas - (recalc - dedCas) ≤ 0 := by grind
      simp only [hle0, h0, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have hsub0 : recalc - recalc ≤ 0 := by grind
    simp only [hsub0, ↓reduceIte]
    by_cases h2 : dedCass ≤ 0
    · have hcass0 : dedCass = 0 := by grind
      have hle0 : recalc - dedCas - dedCass ≤ 0 := by grind
      have h0 : recalc - recalc - dedCass ≤ 0 := by grind
      simp only [h2, ↓reduceIte, hle0, h0]
    · have hle0 : recalc - dedCas - dedCass ≤ 0 := by grind
      have h0 : recalc - recalc - 0 ≤ 0 := by grind
      simp only [h2, ↓reduceIte, hle0, h0]

private theorem bridge_eval_gold_extract (y : GoldTaxYear) (mw : RoFiscal.BlindD212Opus.MinWage)
    (s : SharedCleanInput)
    (hNoStraddle : hasDividendRoundingStraddlingThreshold (mw.lei * 100) (s.toD212Input y) = false) :
    extractArt66Branch (evalD212GoldAtJanuaryWage y.toNat (mw.lei * 100) (s.toD212Input y)) =
      some (evalGoldCore y (mw.lei * 100) (s.toD212Input y) 0 true) := by
  unfold evalD212GoldAtJanuaryWage
  simp only [hNoStraddle, Bool.false_eq_true, ↓reduceIte]
  cases y <;> simp [GoldTaxYear.toNat, ruleSetForIncomeYear_sixtyWages,
                    ruleSetForIncomeYear_seventyTwoWages, Verdict.bind,
                    SharedCleanInput.toD212Input, hasInvalidPensionStartMonth,
                    isMissingPensionStartMonth, isMissingPrePensionCasIncome,
                    hasInvalidMultiActivityPriorLoss, hasExcessiveOptionalCassPaid,
                    hasFutureDividendDistribution, hasExcessiveDividendWithholding,
                    hasUnknownDividendPayment, hasMissingInterimDividendFy,
                    hasHistoricalPre2025DividendMissingEvidence,
                    bridge_extract_leaf]

/-- **UNIVERSAL BRIDGE THEOREM**:
    On the shared clean domain (`SharedCleanInput`, for ALL `y ∈ {2025, 2026}`, ALL positive
    minimum wages `mw`, and ALL taxpayer revenue/expense/loss/election/salary/Bucket-B facts whose
    unverified dividend withholding does not straddle a `6/12/24 MW` CASS threshold under Art. 66 rounding):
    `evalD212GoldAtJanuaryWage`'s Art. 66 result matches **BOTH** `D212_SpecA` (`evalBucketB` + `evalBucketAWithRounding`)
    **AND** `D212_SpecB_Opus` (`engine`) on EVERY single fiscal output (Bucket B cumulation,
    Bucket B CASS base & annual charge, CAS base & due, Bucket A CASS base, Art. 174(1) CASS,
    Art. 174(6) floor top-up, PFA taxable base, exact tax, and Art. 66 rounded tax)! -/
theorem gold_agrees_with_specA_and_opus_on_shared_domain
    (y : GoldTaxYear) (mw : RoFiscal.BlindD212Opus.MinWage) (hmw : 0 < mw.lei)
    (s : SharedCleanInput)
    (hNoStraddle : hasDividendRoundingStraddlingThreshold (mw.lei * 100) (s.toD212Input y) = false) :
    let mwB : Nat := mw.lei * 100
    let vGold := evalD212GoldAtJanuaryWage y.toNat mwB (s.toD212Input y)
    let g := evalGoldCore y mwB (s.toD212Input y) 0 true
    let bA := RoFiscal.L2.D212_SpecA.evalBucketB y.toSpecA mwB s.toSpecAGroupCH
    let gWaive := decide (0 < bA.cassBaseBani ∧ 6 * mwB ≤ bA.cassBaseBani)
    let aA := RoFiscal.L2.D212_SpecA.evalBucketAWithRounding y.toSpecA mwB (s.toSpecAPfa mw) 0 gWaive true
    let rB := RoFiscal.BlindD212Opus.engine y.toSpecB mw (s.toSpecBInput y)
    -- `evalD212GoldAtJanuaryWage` evaluates cleanly to `g` on its Art. 66 branch:
    extractArt66Branch vGold = some g ∧
    -- Gold = SpecA = Opus on Bucket B:
    g.bucketBCumulExactBani = bA.cumulatedIncomeExactBani ∧
    g.bucketBCumulExactBani = (rB.chIncome : Rat) ∧
    g.bucketBCassBaseBani = bA.cassBaseBani ∧
    (g.bucketBCassBaseBani : Int) = rB.chBase ∧
    g.bucketBCassAnnualExactBani = bA.cassAnnualExactBani ∧
    g.bucketBCassAnnualExactBani = rB.cassCH ∧
    -- Gold = SpecA = Opus on CAS:
    g.casBaseBani = aA.casBaseBani ∧
    (g.casBaseBani : Int) = rB.casBase ∧
    g.casDueExactBani = aA.casExactBani ∧
    g.casDueExactBani = rB.cas ∧
    -- Gold = SpecA = Opus on Bucket A PFA CASS & Art. 174(6) floor top-up:
    g.cassABaseArt170_1Bani = aA.cassBaseArt170_1Bani ∧
    (g.cassABaseArt170_1Bani : Int) = rB.cassBBase ∧
    g.cassAArt174_1ExactBani = aA.cassArt174_1ExactBani ∧
    g.cassAArt174_1ExactBani = rB.cassB ∧
    g.cassATopUpExactBani = aA.cassFloorDiffArt174_6ExactBani ∧
    g.cassATopUpExactBani = rB.cassBTopUp ∧
    -- Gold = SpecA = Opus on PFA Income Tax (taxable base, exact tax, Art. 66 rounded tax):
    g.taxableBaseExactBani = aA.taxableIncomeExactBani ∧
    g.taxableBaseExactBani = rB.taxableBase ∧
    g.taxExactBani = aA.incomeTaxExactBani ∧
    g.taxExactBani = rB.taxExact ∧
    g.taxRoundedBani = aA.incomeTaxRoundedBani ∧
    g.taxRoundedBani = rB.tax := by
  intro mwB vGold g bA gWaive aA rB
  have hExtract : extractArt66Branch vGold = some g := bridge_eval_gold_extract y mw s hNoStraddle
  -- 1. Bucket B cumulation: Gold = SpecA = Opus
  have hCumSpecA : g.bucketBCumulExactBani = bA.cumulatedIncomeExactBani := by
    have hIpCass0 : ipForCassArt154_1_h1 (s.toD212Input y) = 0 := by
      simp only [ipForCassArt154_1_h1, SharedCleanInput.toD212Input]
      split <;> rfl
    cases y with
    | y2025 =>
      have hnn : (0 : Rat) ≤ ((s.dividendsPaidGrossLei * 100 : Nat) : Rat) -
          (((s.dividendsPaidGrossLei * 100 : Nat) : Int) : Rat) * (((10 : Nat) : Rat) / ((100 : Nat) : Rat)) := by
        have h0 : (0 : Rat) ≤ ((s.dividendsPaidGrossLei * 100 : Nat) : Rat) := Rat.natCast_nonneg
        rw [Rat.intCast_natCast]
        grind
      have hrmz := ratMaxZero_of_nonneg hnn
      simp only [g, bA, evalGoldCore, RoFiscal.L2.D212_SpecA.evalBucketB]
      rw [hIpCass0]
      simp only [SharedCleanInput.toD212Input, SharedCleanInput.toSpecAGroupCH,
                 GoldTaxYear.toSpecA, GoldTaxYear.toNat,
                 RoFiscal.L2.D212_SpecA.dividendTaxRate, dividendRateForDistribution,
                 statutoryDividendRatePctFor, dividendRateForDistributedYear_2025,
                 Verdict.map, Nat.reduceMul, Nat.reduceDiv,
                 sumDividendAmounts, DividendDistribution.netForCassExactBani, DividendDistribution.withholdingExactBani,
                 Rate.exactBani, Rate.toRat, sumRats, List.map,
                 Bool.false_and, Bool.false_eq_true, Nat.reduceLT, ↓reduceIte, hrmz]
      simp only [Rat.intCast_natCast]
      grind
    | y2026 =>
      have hnn : (0 : Rat) ≤ ((s.dividendsPaidGrossLei * 100 : Nat) : Rat) -
          (((s.dividendsPaidGrossLei * 100 : Nat) : Int) : Rat) * (((16 : Nat) : Rat) / ((100 : Nat) : Rat)) := by
        have h0 : (0 : Rat) ≤ ((s.dividendsPaidGrossLei * 100 : Nat) : Rat) := Rat.natCast_nonneg
        rw [Rat.intCast_natCast]
        grind
      have hrmz := ratMaxZero_of_nonneg hnn
      simp only [g, bA, evalGoldCore, RoFiscal.L2.D212_SpecA.evalBucketB]
      rw [hIpCass0]
      simp only [SharedCleanInput.toD212Input, SharedCleanInput.toSpecAGroupCH,
                 GoldTaxYear.toSpecA, GoldTaxYear.toNat,
                 RoFiscal.L2.D212_SpecA.dividendTaxRate, dividendRateForDistribution,
                 statutoryDividendRatePctFor, dividendRateForDistributedYear_2026,
                 Verdict.map, Nat.reduceMul, Nat.reduceDiv,
                 sumDividendAmounts, DividendDistribution.netForCassExactBani, DividendDistribution.withholdingExactBani,
                 Rate.exactBani, Rate.toRat, sumRats, List.map,
                 Bool.false_and, Bool.false_eq_true, Nat.reduceLT, ↓reduceIte, hrmz]
      simp only [Rat.intCast_natCast]
      grind
  have hCumOpus : bA.cumulatedIncomeExactBani = (rB.chIncome : Rat) := by
    cases y with
    | y2025 =>
      have h2018t : (true && decide (2018 ≤ 2025)) = true := rfl
      have h2018f : (false && decide (2018 ≤ 2025)) = false := rfl
      have hdiv : ((s.dividendsPaidGrossLei * 100 : Nat) : Int) - ((s.dividendsPaidGrossLei * 10 : Nat) : Int) =
          ((s.dividendsPaidGrossLei * 90 : Nat) : Int) := by omega
      simp only [bA, rB, RoFiscal.L2.D212_SpecA.evalBucketB, RoFiscal.BlindD212Opus.engine,
                 SharedCleanInput.toSpecAGroupCH, SharedCleanInput.toSpecBInput,
                 GoldTaxYear.toSpecA, GoldTaxYear.toNat, sharedDivWithheldBani,
                 RoFiscal.L2.D212_SpecA.dividendTaxRate, Rate.exactBani, Rate.toRat,
                 RoFiscal.BlindD212Opus.chCumulated, RoFiscal.BlindD212Opus.ChItem.countable,
                 List.map, List.foldl, h2018t, h2018f, Bool.false_eq_true, ↓reduceIte, hdiv]
      simp only [Rat.intCast_add, Int.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      grind
    | y2026 =>
      have h2018t : (true && decide (2018 ≤ 2026)) = true := rfl
      have h2018f : (false && decide (2018 ≤ 2026)) = false := rfl
      have hdiv : ((s.dividendsPaidGrossLei * 100 : Nat) : Int) - ((s.dividendsPaidGrossLei * 16 : Nat) : Int) =
          ((s.dividendsPaidGrossLei * 84 : Nat) : Int) := by omega
      simp only [bA, rB, RoFiscal.L2.D212_SpecA.evalBucketB, RoFiscal.BlindD212Opus.engine,
                 SharedCleanInput.toSpecAGroupCH, SharedCleanInput.toSpecBInput,
                 GoldTaxYear.toSpecA, GoldTaxYear.toNat, sharedDivWithheldBani,
                 RoFiscal.L2.D212_SpecA.dividendTaxRate, Rate.exactBani, Rate.toRat,
                 RoFiscal.BlindD212Opus.chCumulated, RoFiscal.BlindD212Opus.ChItem.countable,
                 List.map, List.foldl, h2018t, h2018f, Bool.false_eq_true, ↓reduceIte, hdiv]
      simp only [Rat.intCast_add, Int.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      grind
  have hCumGoldOpus : g.bucketBCumulExactBani = (rB.chIncome : Rat) :=
    hCumSpecA.trans hCumOpus
  -- 2. Bucket B CASS base & annual charge
  have hBBaseSpecA : g.bucketBCassBaseBani = bA.cassBaseBani := by
    change computeGoldBucketBCassBase mwB g.bucketBCumulExactBani =
      RoFiscal.L2.D212_SpecA.computeGroupCHCassBase mwB bA.cumulatedIncomeExactBani
    rw [hCumSpecA]
    rfl
  have hBBaseOpus : (g.bucketBCassBaseBani : Int) = rB.chBase := by
    change (computeGoldBucketBCassBase mwB g.bucketBCumulExactBani : Int) =
      RoFiscal.BlindD212Opus.chBase mw rB.chIncome
    rw [hCumGoldOpus]
    simp only [computeGoldBucketBCassBase, RoFiscal.BlindD212Opus.chBase, bridge_mw_times]
    have h6 : (rB.chIncome : Rat) < ((6 * mwB : Nat) : Rat) ↔ rB.chIncome < ((6 * mwB : Nat) : Int) := by
      rw [← Rat.intCast_natCast, Rat.intCast_lt_intCast]
    have h12 : (rB.chIncome : Rat) < ((12 * mwB : Nat) : Rat) ↔ rB.chIncome < ((12 * mwB : Nat) : Int) := by
      rw [← Rat.intCast_natCast, Rat.intCast_lt_intCast]
    have h24 : (rB.chIncome : Rat) < ((24 * mwB : Nat) : Rat) ↔ rB.chIncome < ((24 * mwB : Nat) : Int) := by
      rw [← Rat.intCast_natCast, Rat.intCast_lt_intCast]
    by_cases c6 : rB.chIncome < ((6 * mwB : Nat) : Int)
    · have c6r := h6.mpr c6
      have n6 : ¬(((6 * mwB : Nat) : Int) ≤ rB.chIncome) := by omega
      have n12 : ¬(((12 * mwB : Nat) : Int) ≤ rB.chIncome) := by omega
      have n24 : ¬(((24 * mwB : Nat) : Int) ≤ rB.chIncome) := by omega
      simp only [mwB] at c6r n6 n12 n24 ⊢
      simp only [c6r, n6, n12, n24, ↓reduceIte]; rfl
    · have c6r : ¬((rB.chIncome : Rat) < ((6 * mwB : Nat) : Rat)) := fun h => c6 (h6.mp h)
      by_cases c12 : rB.chIncome < ((12 * mwB : Nat) : Int)
      · have c12r := h12.mpr c12
        have g6 : ((6 * mwB : Nat) : Int) ≤ rB.chIncome := by omega
        have n12 : ¬(((12 * mwB : Nat) : Int) ≤ rB.chIncome) := by omega
        have n24 : ¬(((24 * mwB : Nat) : Int) ≤ rB.chIncome) := by omega
        simp only [mwB] at c6r c12r g6 n12 n24 ⊢
        simp only [c6r, c12r, g6, n12, n24, ↓reduceIte]
      · have c12r : ¬((rB.chIncome : Rat) < ((12 * mwB : Nat) : Rat)) := fun h => c12 (h12.mp h)
        by_cases c24 : rB.chIncome < ((24 * mwB : Nat) : Int)
        · have c24r := h24.mpr c24
          have g12 : ((12 * mwB : Nat) : Int) ≤ rB.chIncome := by omega
          have n24 : ¬(((24 * mwB : Nat) : Int) ≤ rB.chIncome) := by omega
          simp only [mwB] at c6r c12r c24r g12 n24 ⊢
          simp only [c6r, c12r, c24r, g12, n24, ↓reduceIte]
        · have c24r : ¬((rB.chIncome : Rat) < ((24 * mwB : Nat) : Rat)) := fun h => c24 (h24.mp h)
          have g24 : ((24 * mwB : Nat) : Int) ≤ rB.chIncome := by omega
          simp only [mwB] at c6r c12r c24r g24 ⊢
          simp only [c6r, c12r, c24r, g24, ↓reduceIte]
  have hBAnnSpecA : g.bucketBCassAnnualExactBani = bA.cassAnnualExactBani := by
    change goldCassRate.exactBani (g.bucketBCassBaseBani : Int) =
      RoFiscal.L2.D212_SpecA.cassRate.exactBani (bA.cassBaseBani : Int)
    rw [hBBaseSpecA]; rfl
  have hBAnnOpus : g.bucketBCassAnnualExactBani = rB.cassCH := by
    change goldCassRate.exactBani (g.bucketBCassBaseBani : Int) =
      RoFiscal.BlindD212Opus.cassDue rB.chBase
    rw [hBBaseOpus]
    simp only [goldCassRate, Rate.exactBani, Rate.toRat, RoFiscal.BlindD212Opus.cassDue]
    grind
  -- 3. CAS base & due (Gold = SpecA = Opus, with ipNet = 0 and pension = 0)
  let net : Int := (s.grossBani : Int) - (s.deductibleBani : Int)
  have hNoIpOpus : RoFiscal.BlindD212Opus.ipNet (s.toSpecBInput y).chItems = 0 := by
    simp [SharedCleanInput.toSpecBInput, RoFiscal.BlindD212Opus.ipNet]
  have hCasCumGold : g.casCumulBani = max net 0 := by
    simp only [g, evalGoldCore, effectivePfaNetBani, computeGoldCasCumul, ipForCasArt150_2,
               SharedCleanInput.toD212Input, List.isEmpty_nil, ↓reduceIte, Nat.add_zero, net]
    by_cases hs : s.salaryBani > 0 <;> simp [hs]
  have hCasCumOpus : rB.casIncome = max net 0 := by
    simp only [rB, RoFiscal.BlindD212Opus.engine, RoFiscal.BlindD212Opus.casIncome,
               RoFiscal.BlindD212Opus.D212Input.pfaNet,
               SharedCleanInput.toSpecBInput, net]
    change max net 0 + RoFiscal.BlindD212Opus.ipNet (s.toSpecBInput y).chItems = max net 0
    rw [hNoIpOpus]; omega
  have hCasMonthsGold : casApplicableMonthsArt151_3 (s.toD212Input y) = 12 := by
    simp [casApplicableMonthsArt151_3, SharedCleanInput.toD212Input]
  have hCasBaseOpus : (g.casBaseBani : Int) = rB.casBase := by
    change (computeGoldCasBaseProrated mwB g.casCumulBani (casApplicableMonthsArt151_3 (s.toD212Input y)) s.casElectedBani : Int) =
      RoFiscal.BlindD212Opus.casBase mw rB.casIncome (s.casElectedBani.map (fun c => ⟨(c : Int)⟩))
    rw [hCasMonthsGold, computeGoldCasBaseProrated_12, hCasCumGold, hCasCumOpus]
    cases hEl : s.casElectedBani with
    | none =>
      have hmap : (Option.map (fun c => ({ minor := c } : RoFiscal.BlindD212Opus.Ron))
          (do let a ← (none : Option Nat); pure (a : Int))) = none := rfl
      rw [hmap]
      simp only [computeGoldCasBase, RoFiscal.BlindD212Opus.casBase, bridge_mw_times,
                 Bool.false_eq_true, ↓reduceIte, mwB]
      by_cases h24 : ((24 * (mw.lei * 100) : Nat) : Int) ≤ max net 0
      · have h24' : 24 * ((mw.lei * 100 : Nat) : Int) ≤ max net 0 := by omega
        simp only [ge_iff_le, h24, h24', ↓reduceIte]
      · have h24' : ¬(24 * ((mw.lei * 100 : Nat) : Int) ≤ max net 0) := by omega
        by_cases h12 : ((12 * (mw.lei * 100) : Nat) : Int) ≤ max net 0
        · have h12' : 12 * ((mw.lei * 100 : Nat) : Int) ≤ max net 0 := by omega
          simp only [ge_iff_le, h24, h24', h12, h12', ↓reduceIte]
        · have h12' : ¬(12 * ((mw.lei * 100 : Nat) : Int) ≤ max net 0) := by omega
          simp only [ge_iff_le, h24, h24', h12, h12', ↓reduceIte]; rfl
    | some c =>
      have hmap : (Option.map (fun x => ({ minor := x } : RoFiscal.BlindD212Opus.Ron))
          (do let a ← (some c : Option Nat); pure (a : Int))) = some ⟨(c : Int)⟩ := rfl
      rw [hmap]
      simp only [computeGoldCasBase, RoFiscal.BlindD212Opus.casBase, bridge_mw_times,
                 Bool.false_eq_true, ↓reduceIte, mwB]
      by_cases h24 : ((24 * (mw.lei * 100) : Nat) : Int) ≤ max net 0
      · have h24' : 24 * ((mw.lei * 100 : Nat) : Int) ≤ max net 0 := by omega
        simp only [ge_iff_le, h24, h24', ↓reduceIte]; omega
      · have h24' : ¬(24 * ((mw.lei * 100 : Nat) : Int) ≤ max net 0) := by omega
        by_cases h12 : ((12 * (mw.lei * 100) : Nat) : Int) ≤ max net 0
        · have h12' : 12 * ((mw.lei * 100 : Nat) : Int) ≤ max net 0 := by omega
          simp only [ge_iff_le, h24, h24', h12, h12', ↓reduceIte]; omega
        · have h12' : ¬(12 * ((mw.lei * 100 : Nat) : Int) ≤ max net 0) := by omega
          simp only [ge_iff_le, h24, h24', h12, h12', ↓reduceIte]; omega
  have hCasBaseSpecA : g.casBaseBani = aA.casBaseBani := by
    have hmwb_pos : 0 < mwB := by simp only [mwB]; omega
    change computeGoldCasBaseProrated mwB g.casCumulBani (casApplicableMonthsArt151_3 (s.toD212Input y)) s.casElectedBani =
      RoFiscal.L2.D212_SpecA.computeCasBase mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int))
        false s.casElectedBani.isSome s.casElectedBani
    rw [hCasMonthsGold, computeGoldCasBaseProrated_12, hCasCumGold]
    have hnetEq : ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) = net := by
      simp only [Nat.add_zero, net]
    rw [hnetEq]
    simp only [computeGoldCasBase, RoFiscal.L2.D212_SpecA.computeCasBase, Bool.false_eq_true, ↓reduceIte]
    cases s.casElectedBani with
    | none =>
      simp only [Option.isSome, Option.getD, Bool.false_eq_true, ↓reduceIte]
      by_cases h24 : net ≥ (24 * mwB : Int)
      · have h24' : max net 0 ≥ (24 * mwB : Int) := by omega
        simp only [h24, h24', ↓reduceIte, Nat.zero_max]
      · have h24' : ¬(max net 0 ≥ (24 * mwB : Int)) := by omega
        by_cases h12 : net ≥ (12 * mwB : Int)
        · have h12' : max net 0 ≥ (12 * mwB : Int) := by omega
          simp only [h24, h24', h12, h12', ↓reduceIte, Nat.zero_max]
        · have h12' : ¬(max net 0 ≥ (12 * mwB : Int)) := by omega
          simp only [h24, h24', h12, h12', ↓reduceIte]
    | some c =>
      simp only [Option.isSome, Option.getD, ↓reduceIte]
      by_cases h24 : net ≥ (24 * mwB : Int)
      · have h24' : max net 0 ≥ (24 * mwB : Int) := by omega
        simp only [h24, h24', ↓reduceIte]; omega
      · have h24' : ¬(max net 0 ≥ (24 * mwB : Int)) := by omega
        by_cases h12 : net ≥ (12 * mwB : Int)
        · have h12' : max net 0 ≥ (12 * mwB : Int) := by omega
          simp only [h24, h24', h12, h12', ↓reduceIte]; omega
        · have h12' : ¬(max net 0 ≥ (12 * mwB : Int)) := by omega
          simp only [h24, h24', h12, h12', ↓reduceIte]; omega
  have hCasDueSpecA : g.casDueExactBani = aA.casExactBani := by
    change goldCasRate.exactBani (g.casBaseBani : Int) =
      RoFiscal.L2.D212_SpecA.casRate.exactBani (aA.casBaseBani : Int)
    rw [hCasBaseSpecA]; rfl
  have hCasDueOpus : g.casDueExactBani = rB.cas := by
    change goldCasRate.exactBani (g.casBaseBani : Int) =
      RoFiscal.BlindD212Opus.casDue rB.casBase
    rw [hCasBaseOpus]
    simp only [goldCasRate, Rate.exactBani, Rate.toRat, RoFiscal.BlindD212Opus.casDue]
    grind
  -- 4. Bucket A PFA CASS base, Art. 174(1) CASS, & Art. 174(6) floor top-up
  have hCapSpecA : y.pfaCassCapMultiplier = RoFiscal.L2.D212_SpecA.pfaCassCapMultiplier y.toSpecA := by
    cases y <;> rfl
  have hCapOpus : y.pfaCassCapMultiplier = y.toSpecB.cassCapMultiple := by
    cases y <;> rfl
  have hCassABaseSpecA : g.cassABaseArt170_1Bani = aA.cassBaseArt170_1Bani := by
    change computeGoldCassABaseArt170_1 y mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) =
      RoFiscal.L2.D212_SpecA.computePfaCassBaseArt170_1 y.toSpecA mwB
        ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int))
    simp only [computeGoldCassABaseArt170_1, RoFiscal.L2.D212_SpecA.computePfaCassBaseArt170_1, hCapSpecA]
  have hCassABaseOpus : (g.cassABaseArt170_1Bani : Int) = rB.cassBBase := by
    change (computeGoldCassABaseArt170_1 y mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) : Int) =
      RoFiscal.BlindD212Opus.cassBBase y.toSpecB mw net
    have hnetEq : ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) = net := by
      simp only [Nat.add_zero, net]
    rw [hnetEq]
    simp only [computeGoldCassABaseArt170_1, RoFiscal.BlindD212Opus.cassBBase, hCapOpus, bridge_mw_times, mwB]
    by_cases hle : net ≤ 0
    · simp [hle]
    · simp only [hle, ↓reduceIte]; omega
  have hCassA174SpecA : g.cassAArt174_1ExactBani = aA.cassArt174_1ExactBani := by
    change goldCassRate.exactBani (g.cassABaseArt170_1Bani : Int) =
      RoFiscal.L2.D212_SpecA.cassRate.exactBani (aA.cassBaseArt170_1Bani : Int)
    rw [hCassABaseSpecA]; rfl
  have hCassA174Opus : g.cassAArt174_1ExactBani = rB.cassB := by
    change goldCassRate.exactBani (g.cassABaseArt170_1Bani : Int) =
      RoFiscal.BlindD212Opus.cassDue rB.cassBBase
    rw [hCassABaseOpus]
    simp only [goldCassRate, Rate.exactBani, Rate.toRat, RoFiscal.BlindD212Opus.cassDue]
    grind
  -- Floor exemption equality across Gold, SpecA, and Opus
  have hWaiveEq : gWaive = decide (((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani) := by
    have hmwb_pos : 0 < mwB := by simp only [mwB]; omega
    have hge6 : (6 * mwB : Nat) ≤ g.bucketBCassBaseBani ↔ ((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani := by
      change 6 * mwB ≤ computeGoldBucketBCassBase mwB g.bucketBCumulExactBani ↔
        ((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani
      simp only [computeGoldBucketBCassBase]
      by_cases hlt6 : g.bucketBCumulExactBani < ((6 * mwB : Nat) : Rat)
      · simp only [hlt6, ↓reduceIte]
        constructor <;> intro h <;> first | omega | grind
      · simp only [hlt6, ↓reduceIte]
        by_cases hlt12 : g.bucketBCumulExactBani < ((12 * mwB : Nat) : Rat)
        · simp only [hlt12, ↓reduceIte]; constructor <;> intro _ <;> first | omega | grind
        · simp only [hlt12, ↓reduceIte]
          by_cases hlt24 : g.bucketBCumulExactBani < ((24 * mwB : Nat) : Rat)
          · simp only [hlt24, ↓reduceIte]; constructor <;> intro _ <;> first | omega | grind
          · simp only [hlt24, ↓reduceIte]; constructor <;> intro _ <;> first | omega | grind
    simp only [gWaive, ← hBBaseSpecA]
    by_cases h6 : ((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani
    · have h6b : 6 * mwB ≤ g.bucketBCassBaseBani := hge6.mpr h6
      have hposb : 0 < g.bucketBCassBaseBani := by omega
      simp only [decide_eq_true (And.intro hposb h6b), decide_eq_true h6]
    · have hnot6b : ¬(6 * mwB ≤ g.bucketBCassBaseBani) := fun h => h6 (hge6.mp h)
      have hnotboth : ¬(0 < g.bucketBCassBaseBani ∧ 6 * mwB ≤ g.bucketBCassBaseBani) := fun h => hnot6b h.2
      simp only [decide_eq_false hnotboth, decide_eq_false h6]
  have hFloorSpecA :
      isFloorExempt mwB (s.toD212Input y) g.bucketBCumulExactBani =
      ((s.toSpecAPfa mw).floorExemptions.isPersonallyExempt || gWaive) := by
    dsimp only [isFloorExempt, SharedCleanInput.toD212Input,
                SharedCleanInput.toSpecAPfa,
                RoFiscal.L2.D212_SpecA.PfaFloorExemptions.isPersonallyExempt]
    rw [hWaiveEq]
    by_cases hsal : 6 * mwB ≤ s.salaryBani
    · have hsal' : mw.times 6 ≤ (s.salaryBani : Int) := by
        rw [bridge_mw_times]; simp only [mwB] at hsal; omega
      simp [hsal, hsal']
    · have hsal' : ¬(mw.times 6 ≤ (s.salaryBani : Int)) := by
        rw [bridge_mw_times]; simp only [mwB] at hsal; omega
      simp only [decide_eq_false hsal, decide_eq_false hsal']
      cases decide (((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani) <;>
        cases s.exemptPrevYear <;> rfl
  have hFloorOpus :
      isFloorExempt mwB (s.toD212Input y) g.bucketBCumulExactBani =
      RoFiscal.BlindD212Opus.floorExempt mw (s.toSpecBInput y) := by
    have hCh6 : decide (((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani) =
        decide (mw.times 6 ≤ RoFiscal.BlindD212Opus.chCumulated (s.toSpecBInput y).chItems) := by
      have hch : g.bucketBCumulExactBani = (RoFiscal.BlindD212Opus.chCumulated (s.toSpecBInput y).chItems : Rat) :=
        hCumGoldOpus
      rw [hch, bridge_mw_times]
      have hiff : ((6 * mwB : Nat) : Rat) ≤ (RoFiscal.BlindD212Opus.chCumulated (s.toSpecBInput y).chItems : Rat) ↔
          ((6 * mwB : Nat) : Int) ≤ RoFiscal.BlindD212Opus.chCumulated (s.toSpecBInput y).chItems := by
        rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
      by_cases h : ((6 * mwB : Nat) : Int) ≤ RoFiscal.BlindD212Opus.chCumulated (s.toSpecBInput y).chItems
      · have h' := hiff.mpr h
        simp only [mwB] at h h' ⊢
        rw [decide_eq_true h', decide_eq_true h]
      · have h' : ¬(((6 * mwB : Nat) : Rat) ≤ (RoFiscal.BlindD212Opus.chCumulated (s.toSpecBInput y).chItems : Rat)) :=
          fun hc => h (hiff.mp hc)
        simp only [mwB] at h h' ⊢
        rw [decide_eq_false h', decide_eq_false h]
    dsimp only [isFloorExempt, RoFiscal.BlindD212Opus.floorExempt, SharedCleanInput.toD212Input]
    have hsalO : (s.toSpecBInput y).salary.minor = (s.salaryBani : Int) := rfl
    have hpO : (s.toSpecBInput y).pension.minor = 0 := rfl
    have hexO : (s.toSpecBInput y).exemptPreviousYear = s.exemptPrevYear := rfl
    rw [hCh6, hsalO, hpO, hexO]
    by_cases hsal : 6 * mwB ≤ s.salaryBani
    · have hsal' : mw.times 6 ≤ (s.salaryBani : Int) := by
        rw [bridge_mw_times]; simp only [mwB] at hsal; omega
      simp [hsal, hsal']
    · have hsal' : ¬(mw.times 6 ≤ (s.salaryBani : Int)) := by
        rw [bridge_mw_times]; simp only [mwB] at hsal; omega
      simp only [decide_eq_false hsal, decide_eq_false hsal']
      cases decide (mw.times 6 ≤ RoFiscal.BlindD212Opus.chCumulated (s.toSpecBInput y).chItems) <;>
        cases s.exemptPrevYear <;> rfl
  have hTopUpSpecA : g.cassATopUpExactBani = aA.cassFloorDiffArt174_6ExactBani := by
    have hEff : g.cassABaseEffectiveBani = aA.cassBaseEffectiveBani := by
      have h1 : g.cassABaseEffectiveBani =
          computeGoldCassABaseEffective y mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int))
            (isFloorExempt mwB (s.toD212Input y) g.bucketBCumulExactBani) := rfl
      have h2 : aA.cassBaseEffectiveBani =
          RoFiscal.L2.D212_SpecA.computePfaCassBaseEffective y.toSpecA mwB
            ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int))
            ((s.toSpecAPfa mw).floorExemptions.isPersonallyExempt || gWaive) := rfl
      rw [h1, h2, hFloorSpecA]
      simp only [computeGoldCassABaseEffective, RoFiscal.L2.D212_SpecA.computePfaCassBaseEffective,
                 computeGoldCassABaseArt170_1, RoFiscal.L2.D212_SpecA.computePfaCassBaseArt170_1,
                 hCapSpecA]
      rfl
    change goldCassRate.exactBani (g.cassABaseEffectiveBani : Int) -
           goldCassRate.exactBani (g.cassABaseArt170_1Bani : Int) =
      RoFiscal.L2.D212_SpecA.cassRate.exactBani (aA.cassBaseEffectiveBani : Int) -
      RoFiscal.L2.D212_SpecA.cassRate.exactBani (aA.cassBaseArt170_1Bani : Int)
    rw [hEff, hCassABaseSpecA]; rfl
  have hTopUpOpus : g.cassATopUpExactBani = rB.cassBTopUp := by
    have hnetEq : ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) = net := by
      simp only [Nat.add_zero, net]
    have hbase1 : (computeGoldCassABaseArt170_1 y mwB net : Int) = rB.cassBBase := by
      simpa [g, evalGoldCore, effectivePfaNetBani, SharedCleanInput.toD212Input, hnetEq] using hCassABaseOpus
    change goldCassRate.exactBani (computeGoldCassABaseEffective y mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int))
             (isFloorExempt mwB (s.toD212Input y) g.bucketBCumulExactBani) : Int) -
           goldCassRate.exactBani (computeGoldCassABaseArt170_1 y mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) : Int) =
      RoFiscal.BlindD212Opus.cassBTopUp mw net rB.cassBBase (RoFiscal.BlindD212Opus.floorExempt mw (s.toSpecBInput y))
    rw [hnetEq, hFloorOpus, ← hbase1]
    simp only [computeGoldCassABaseEffective, RoFiscal.BlindD212Opus.cassBTopUp,
               goldCassRate, Rate.exactBani, Rate.toRat, RoFiscal.BlindD212Opus.cassDue]
    by_cases hle : net ≤ 0
    · have hb0 : computeGoldCassABaseArt170_1 y mwB net = 0 := by
        simp [computeGoldCassABaseArt170_1, hle]
      simp only [hle, hb0, decide_true, Bool.true_or, ↓reduceIte]
      grind
    · simp only [hle, ↓reduceIte]
      cases RoFiscal.BlindD212Opus.floorExempt mw (s.toSpecBInput y) with
      | true =>
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, Bool.or_true, ↓reduceIte]
        grind
      | false =>
        simp only [Bool.not_false, Bool.and_true, Bool.or_false, bridge_mw_times,
                   decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : computeGoldCassABaseArt170_1 y mwB net < 6 * mwB
        · have hltI : (computeGoldCassABaseArt170_1 y mwB net : Int) < ((6 * mwB : Nat) : Int) := by omega
          simp only [mwB] at hlt hltI ⊢
          simp only [decide_eq_true hlt, hltI, ↓reduceIte]
          rw [Rat.intCast_sub]
          grind
        · have hltI : ¬((computeGoldCassABaseArt170_1 y mwB net : Int) < ((6 * mwB : Nat) : Int)) := by omega
          simp only [mwB] at hlt hltI ⊢
          simp only [decide_eq_false hlt, hltI, Bool.false_eq_true, ↓reduceIte]
          grind
  -- 5. Taxable base, exact tax, & Art. 66 rounded tax (Gold = SpecA = Opus)
  have hTaxableSpecA : g.taxableBaseExactBani = aA.taxableIncomeExactBani := by
    have hnetEq : effectivePfaNetBani (s.toD212Input y) 0 = net := by
      simp only [effectivePfaNetBani, SharedCleanInput.toD212Input, List.isEmpty_nil,
                 ↓reduceIte, Nat.add_zero, net]
    have hnetEqA : ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) = net := by
      simp only [Nat.add_zero, net]
    by_cases hle : net ≤ 0
    · have hGold0 : g.taxableBaseExactBani = 0 :=
        (gold_loss_never_taxed y mwB (s.toD212Input y) 0 true (by rw [hnetEq]; exact hle)).1
      have hSpecA0 : aA.taxableIncomeExactBani = 0 := by
        have hcas_nn : (0 : Rat) ≤ aA.casExactBani := by
          rw [← hCasDueOpus, hCasDueSpecA] at *
          simp only [aA, RoFiscal.L2.D212_SpecA.evalBucketAWithRounding,
                     RoFiscal.L2.D212_SpecA.casRate, Rate.exactBani, Rate.toRat]
          have h0 : (0 : Rat) ≤ (RoFiscal.L2.D212_SpecA.computeCasBase mwB
              (((s.toSpecAPfa mw).grossRevenueBani : Int) - (((s.toSpecAPfa mw).deductibleExpensesBani + 0 : Nat) : Int))
              (s.toSpecAPfa mw).casExemptOwnSystemOrPensioner
              (s.toSpecAPfa mw).voluntaryCasElection
              (s.toSpecAPfa mw).chosenCasBaseBani : Rat) := Rat.natCast_nonneg
          rw [Rat.intCast_natCast]
          grind
        have hcass0 : aA.cassArt174_1ExactBani = 0 := by
          rw [← hCassA174SpecA]
          exact (gold_loss_never_taxed y mwB (s.toD212Input y) 0 true
            (by rw [hnetEq]; exact hle)).2.2.2.2.2.1
        have hnet_le : (net : Rat) ≤ 0 := Rat.intCast_le_intCast.mpr hle
        simp only [aA, RoFiscal.L2.D212_SpecA.evalBucketAWithRounding,
                   SharedCleanInput.toSpecAPfa, hnetEqA,
                   RoFiscal.L2.D212_SpecA.computePfaNetRecalculated, hle, ↓reduceIte,
                   RoFiscal.L2.D212_SpecA.ratMaxZero] at hcas_nn hcass0 ⊢
        grind
      rw [hGold0, hSpecA0]
    · have hpos : 0 < net := by omega
      have hmax_net : max net 0 = net := by omega
      have hnet_ne : (net : Rat) ≠ 0 := by
        intro h0
        have : net = 0 := Rat.intCast_inj.mp (by simpa using h0)
        omega
      have hRecalcEq : g.recalcNetExactBani = aA.netRecalculatedBani := by
        have hdef : g.recalcNetExactBani =
            if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
            else (effectivePfaNetBani (s.toD212Input y) 0 : Rat) -
                 computeGoldLossUsed (effectivePfaNetBani (s.toD212Input y) 0) s.priorLossBani := rfl
        have hdefA : aA.netRecalculatedBani =
            RoFiscal.L2.D212_SpecA.computePfaNetRecalculated ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) s.priorLossBani := rfl
        rw [hdef, hdefA, hnetEq, hnetEqA]
        simp only [computeGoldLossUsed, RoFiscal.L2.D212_SpecA.computePfaNetRecalculated,
                   hle, ↓reduceIte, ratMin, RoFiscal.L2.D212_SpecA.ratMin,
                   RoFiscal.L2.D212_SpecA.applyRateRat, goldLossCapRate,
                   RoFiscal.L2.D212_SpecA.lossCarryforwardCapRate, Rate.toRat]
        rfl
      have hRecalcNN : 0 ≤ g.recalcNetExactBani := by
        have hdef : g.recalcNetExactBani =
            if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
            else (effectivePfaNetBani (s.toD212Input y) 0 : Rat) -
                 computeGoldLossUsed (effectivePfaNetBani (s.toD212Input y) 0) s.priorLossBani := rfl
        rw [hdef, hnetEq]
        simp only [hle, ↓reduceIte, computeGoldLossUsed, ratMin, goldLossCapRate, Rate.toRat]
        have hnet_pos : (0 : Rat) < (net : Rat) := Rat.intCast_lt_intCast.mpr hpos
        by_cases hm : ((s.priorLossBani : Nat) : Rat) ≤ (net : Rat) * (((70 : Nat) : Rat) / ((100 : Nat) : Rat))
        · simp only [hm, ↓reduceIte]; grind
        · simp only [hm, ↓reduceIte]; grind
      have hCassNN : 0 ≤ (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0 else g.cassAArt174_1ExactBani) := by
        rw [hnetEq]
        simp only [hle, ↓reduceIte]
        change 0 ≤ goldCassRate.exactBani (g.cassABaseArt170_1Bani : Int)
        simp only [goldCassRate, Rate.exactBani, Rate.toRat]
        have h0 : (0 : Rat) ≤ (g.cassABaseArt170_1Bani : Rat) := Rat.natCast_nonneg
        rw [Rat.intCast_natCast]
        grind
      have hRawCasEq :
          (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
           else if g.casCumulBani ≤ 0 then 0
           else g.casDueExactBani * (effectivePfaNetBani (s.toD212Input y) 0 : Rat) / (g.casCumulBani : Rat)) =
          aA.deductibleCasExactBani := by
        have hcas_eq : g.casDueExactBani = aA.casExactBani := hCasDueSpecA
        have hcum : g.casCumulBani = net := by rw [hCasCumGold, hmax_net]
        rw [hnetEq, hcum]
        simp only [hle, ↓reduceIte, hcas_eq]
        change aA.casExactBani * (net : Rat) / (net : Rat) = aA.casExactBani
        grind
      have hRawCassEq :
          (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0 else g.cassAArt174_1ExactBani) =
          aA.deductibleCassExactBani := by
        rw [hnetEq]
        simp only [hle, ↓reduceIte, hCassA174SpecA]
        rfl
      have hUncap := ratMaxZero_capped_deductions_eq g.recalcNetExactBani
        (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
         else if g.casCumulBani ≤ 0 then 0
         else g.casDueExactBani * (effectivePfaNetBani (s.toD212Input y) 0 : Rat) / (g.casCumulBani : Rat))
        (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0 else g.cassAArt174_1ExactBani)
        hRecalcNN hCassNN
      change ratMaxZero (g.recalcNetExactBani -
          ratMin (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
                  else if g.casCumulBani ≤ 0 then 0
                  else g.casDueExactBani * (effectivePfaNetBani (s.toD212Input y) 0 : Rat) / (g.casCumulBani : Rat))
                 (ratMaxZero g.recalcNetExactBani) -
          ratMin (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0 else g.cassAArt174_1ExactBani)
                 (ratMaxZero (ratMaxZero g.recalcNetExactBani -
                   ratMin (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
                           else if g.casCumulBani ≤ 0 then 0
                           else g.casDueExactBani * (effectivePfaNetBani (s.toD212Input y) 0 : Rat) / (g.casCumulBani : Rat))
                          (ratMaxZero g.recalcNetExactBani)))) =
        RoFiscal.L2.D212_SpecA.ratMaxZero (aA.netRecalculatedBani - aA.deductibleCasExactBani - aA.deductibleCassExactBani)
      rw [hUncap, hRecalcEq, hRawCasEq, hRawCassEq]; rfl
  have hTaxableOpus : g.taxableBaseExactBani = rB.taxableBase := by
    have hnetEq : effectivePfaNetBani (s.toD212Input y) 0 = net := by
      simp only [effectivePfaNetBani, SharedCleanInput.toD212Input, List.isEmpty_nil,
                 ↓reduceIte, Nat.add_zero, net]
    by_cases hle : net ≤ 0
    · have hGold0 : g.taxableBaseExactBani = 0 :=
        (gold_loss_never_taxed y mwB (s.toD212Input y) 0 true (by rw [hnetEq]; exact hle)).1
      have hmax0 : max net 0 = 0 := by omega
      have hOpus0 : rB.taxableBase = 0 := by
        have hcum0 : rB.casIncome = 0 := by rw [hCasCumOpus, hmax0]
        change (if net ≤ 0 then 0 else (net : Rat) - RoFiscal.BlindD212Opus.lossUsed net ⟨(s.priorLossBani : Int)⟩) -
          RoFiscal.BlindD212Opus.deductibleContributions net rB.casIncome (max net 0) rB.cas rB.cassB
            (if net ≤ 0 then 0 else (net : Rat) - RoFiscal.BlindD212Opus.lossUsed net ⟨(s.priorLossBani : Int)⟩) = 0
        rw [hcum0, hmax0]
        simp only [hle, ↓reduceIte, RoFiscal.BlindD212Opus.deductibleContributions]
        grind
      rw [hGold0, hOpus0]
    · have hpos : 0 < net := by omega
      have hmax_net : max net 0 = net := by omega
      have hnet_ne : (net : Rat) ≠ 0 := by
        intro h0
        have : net = 0 := Rat.intCast_inj.mp (by simpa using h0)
        omega
      have hshare : (net : Rat) / (net : Rat) = 1 := by
        rw [Rat.div_def]; exact Rat.mul_inv_cancel (net : Rat) hnet_ne
      have hLossEq : g.lossUsedExactBani = rB.lossUsed := by
        change computeGoldLossUsed (effectivePfaNetBani (s.toD212Input y) 0) s.priorLossBani =
          RoFiscal.BlindD212Opus.lossUsed net ⟨(s.priorLossBani : Int)⟩
        rw [hnetEq]
        simp only [computeGoldLossUsed, RoFiscal.BlindD212Opus.lossUsed, hle, ↓reduceIte,
                   ratMin, min, goldLossCapRate, Rate.toRat, Rat.intCast_natCast]
        have h70 : (net : Rat) * (((70 : Nat) : Rat) / ((100 : Nat) : Rat)) = (net : Rat) * 70 / 100 := by grind
        simp only [h70]
      have hRecalcEq : g.recalcNetExactBani = (net : Rat) - rB.lossUsed := by
        have hdef : g.recalcNetExactBani =
            if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
            else (effectivePfaNetBani (s.toD212Input y) 0 : Rat) - g.lossUsedExactBani := rfl
        rw [hdef, hnetEq, hLossEq]
        simp only [hle, ↓reduceIte]
      have hRecalcNN : 0 ≤ g.recalcNetExactBani := by
        have hdef : g.recalcNetExactBani =
            if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
            else (effectivePfaNetBani (s.toD212Input y) 0 : Rat) -
                 computeGoldLossUsed (effectivePfaNetBani (s.toD212Input y) 0) s.priorLossBani := rfl
        rw [hdef, hnetEq]
        simp only [hle, ↓reduceIte, computeGoldLossUsed, ratMin, goldLossCapRate, Rate.toRat]
        have hnet_pos : (0 : Rat) < (net : Rat) := Rat.intCast_lt_intCast.mpr hpos
        by_cases hm : ((s.priorLossBani : Nat) : Rat) ≤ (net : Rat) * (((70 : Nat) : Rat) / ((100 : Nat) : Rat))
        · simp only [hm, ↓reduceIte]; grind
        · simp only [hm, ↓reduceIte]; grind
      have hCassNN : 0 ≤ (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0 else g.cassAArt174_1ExactBani) := by
        rw [hnetEq]
        simp only [hle, ↓reduceIte]
        change 0 ≤ goldCassRate.exactBani (g.cassABaseArt170_1Bani : Int)
        simp only [goldCassRate, Rate.exactBani, Rate.toRat]
        have h0 : (0 : Rat) ≤ (g.cassABaseArt170_1Bani : Rat) := Rat.natCast_nonneg
        rw [Rat.intCast_natCast]
        grind
      have hRawCasEq :
          (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
           else if g.casCumulBani ≤ 0 then 0
           else g.casDueExactBani * (effectivePfaNetBani (s.toD212Input y) 0 : Rat) / (g.casCumulBani : Rat)) =
          rB.cas := by
        have hcum : g.casCumulBani = net := by rw [hCasCumGold, hmax_net]
        rw [hnetEq, hcum, hCasDueOpus]
        simp only [hle, ↓reduceIte]
        grind
      have hRawCassEq :
          (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0 else g.cassAArt174_1ExactBani) =
          rB.cassB := by
        rw [hnetEq]
        simp only [hle, ↓reduceIte, hCassA174Opus]
      have hUncap := ratMaxZero_capped_deductions_eq g.recalcNetExactBani
        (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
         else if g.casCumulBani ≤ 0 then 0
         else g.casDueExactBani * (effectivePfaNetBani (s.toD212Input y) 0 : Rat) / (g.casCumulBani : Rat))
        (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0 else g.cassAArt174_1ExactBani)
        hRecalcNN hCassNN
      change ratMaxZero (g.recalcNetExactBani -
          ratMin (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
                  else if g.casCumulBani ≤ 0 then 0
                  else g.casDueExactBani * (effectivePfaNetBani (s.toD212Input y) 0 : Rat) / (g.casCumulBani : Rat))
                 (ratMaxZero g.recalcNetExactBani) -
          ratMin (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0 else g.cassAArt174_1ExactBani)
                 (ratMaxZero (ratMaxZero g.recalcNetExactBani -
                   ratMin (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
                           else if g.casCumulBani ≤ 0 then 0
                           else g.casDueExactBani * (effectivePfaNetBani (s.toD212Input y) 0 : Rat) / (g.casCumulBani : Rat))
                          (ratMaxZero g.recalcNetExactBani)))) =
        (if net ≤ 0 then 0 else (net : Rat) - rB.lossUsed) -
        RoFiscal.BlindD212Opus.deductibleContributions net rB.casIncome (max net 0) rB.cas rB.cassB
          (if net ≤ 0 then 0 else (net : Rat) - rB.lossUsed)
      rw [hUncap, hRecalcEq, hRawCasEq, hRawCassEq, hCasCumOpus, hmax_net]
      simp only [hle, ↓reduceIte, RoFiscal.BlindD212Opus.deductibleContributions, hshare,
                 ratMaxZero, min]
      by_cases hcmp : rB.cas * 1 + rB.cassB * 1 ≤ (net : Rat) - rB.lossUsed
      · have hnotle : ¬((net : Rat) - rB.lossUsed - rB.cas - rB.cassB ≤ 0) ∨
                      (net : Rat) - rB.lossUsed - rB.cas - rB.cassB = 0 := by grind
        rcases hnotle with hn | heq
        · simp only [hcmp, hn, ↓reduceIte]; grind
        · simp only [hcmp, heq, ↓reduceIte]; grind
      · have hle0 : (net : Rat) - rB.lossUsed - rB.cas - rB.cassB ≤ 0 := by grind
        simp only [hcmp, hle0, ↓reduceIte]; grind
  have hTaxExactSpecA : g.taxExactBani = aA.incomeTaxExactBani := by
    change g.taxableBaseExactBani / 10 =
      RoFiscal.L2.D212_SpecA.applyRateRat RoFiscal.L2.D212_SpecA.pfaIncomeTaxRate aA.taxableIncomeExactBani
    rw [hTaxableSpecA]
    simp only [RoFiscal.L2.D212_SpecA.applyRateRat, RoFiscal.L2.D212_SpecA.pfaIncomeTaxRate, Rate.toRat]
    grind
  have hTaxExactOpus : g.taxExactBani = rB.taxExact := by
    change g.taxableBaseExactBani / 10 = rB.taxableBase * 10 / 100
    rw [hTaxableOpus]
    grind
  have hTaxRoundedSpecA : g.taxRoundedBani = aA.incomeTaxRoundedBani := by
    change roundArt66HalfDownRat g.taxExactBani = roundArt66HalfDownRat aA.incomeTaxExactBani
    rw [hTaxExactSpecA]
  have hTaxRoundedOpus : g.taxRoundedBani = rB.tax := by
    change roundArt66HalfDownRat g.taxExactBani = RoFiscal.BlindD212Opus.art66 rB.taxExact
    have hTaxNN : 0 ≤ rB.taxExact := by
      rw [← hTaxExactOpus]
      have htbNN : 0 ≤ g.taxableBaseExactBani := ratMaxZero_nonneg _
      change 0 ≤ g.taxableBaseExactBani / 10
      grind
    rw [hTaxExactOpus]
    exact bridge_art66_eq rB.taxExact hTaxNN
  exact ⟨hExtract,
         hCumSpecA, hCumGoldOpus, hBBaseSpecA, hBBaseOpus, hBAnnSpecA, hBAnnOpus,
         hCasBaseSpecA, hCasBaseOpus, hCasDueSpecA, hCasDueOpus,
         hCassABaseSpecA, hCassABaseOpus, hCassA174SpecA, hCassA174Opus,
         hTopUpSpecA, hTopUpOpus,
         hTaxableSpecA, hTaxableOpus, hTaxExactSpecA, hTaxExactOpus,
         hTaxRoundedSpecA, hTaxRoundedOpus⟩

/-! ## 8. Deep Adversarial Audit Regressions (`C-BLK-02`, `C-BLK-03`, `C-BUG-05`, Astra `B1/B2/D1/D2/D3`, Opus `B-3/B-4/B-5`) -/

/-- **Deep Audit Regression (`C-BLK-02` / Opus `B-3` & `R3`, `Art. 151(4)` & `Art. 174(12)`)**:
    When `casDue == 0` (pensioner exempt under `Art. 150(1)` OR income `< 12 MW`), paid/withheld CAS is
    non-refundable (`"contribuția plătită nu se restituie"`), so `casSettlementBalanceExactBani = 0`,
    and D212 does not silently net excess withholding across obligations (statutory fiscal compensation
    follows `CPF Art. 167(2)`, never via non-refundable `Art. 151(4)` CAS).
    - Pensioner (`30,000 lei`) + `60,000 lei` PFA + `12,150 lei` CAS withheld:
      `casDue = 0`, `casSettlement = 0`, `cassATotal = 6,000 lei`, `taxRounded = 5,400 lei`,
      **`totalD212OwedExactBani = +11,400 lei`** (`1,140,000` bani, NOT `-750 lei`!).
    - Non-exempt IP (`30,000 lei < 12 MW`) + `9,720 lei` CAS withheld: `casDue = 0`, `casSettlement = 0`,
      `totalD212OwedExactBani = 2,430 lei` (Bucket B CASS only, NOT reduced by non-refundable CAS!).
    - Excess Bucket B CASS withheld (`10,000 lei` on `0` Bucket B CASS) + `60,000 lei` PFA pensioner:
      `bucketBCassSettlement = 0`, `bucketBCassExcessWithheldExactBani = 10,000 lei` (`Art. 174(12)`),
      **`totalD212OwedExactBani = +11,400 lei`** (no silent cross-budget netting!).
    - Opus `R3`: Salaried employee (`30,000 lei`) with `50,000 lei` IP (`Art. 154(1)(h^1)` CASS-exempt)
      and `4,860 lei` Bucket B CASS withheld: `bucketBCassAnnual = 0`, `bucketBCassSettlement = 0`,
      **`bucketBCassExcessWithheldExactBani = 4,860 lei`** (`486,000` bani refundable/compensable per `Art. 174(12)`!). -/
theorem gold_reg_art151_4_nonrefundable_cas_no_cross_netting :
    let pensionerWithheld : D212GoldInput :=
      { pfaGrossBani := 6000000
        pensionBani := 3000000
        pensionStartMonth := some 1
        casWithheldBani := 1215000 }
    let subThresholdIp : D212GoldInput :=
      { ipNetBani := 3000000
        casWithheldBani := 972000 }
    let excessBucketB : D212GoldInput :=
      { pfaGrossBani := 6000000
        pensionBani := 3000000
        pensionStartMonth := some 1
        bucketBCassWithheldBani := 1000000 }
    let salariedIpExcessCass : D212GoldInput :=
      { salaryBani := 3000000
        ipNetBani := 5000000
        bucketBCassWithheldBani := 486000 }
    (match evalD212Gold 2026 goldMw4050 pensionerWithheld,
           evalD212Gold 2026 goldMw4050 subThresholdIp,
           evalD212Gold 2026 goldMw4050 excessBucketB,
           evalD212Gold 2026 goldMw4050 salariedIpExcessCass with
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
theorem gold_reg_dividend_chronology_and_modfy_interim :
    let futureDiv : D212GoldInput :=
      { dividends := [{ grossBani := 3000000, distributedYear := 2027, paidInIncomeYear := some true }] }
    let excessiveWh : D212GoldInput :=
      { dividends := [{ grossBani := 100, distributedYear := 2025, paidInIncomeYear := some true,
                        explicitWithheldBani := some 200 }] }
    let unpaid2024 : D212GoldInput :=
      { dividends := [{ grossBani := 1000000, distributedYear := 2024, paidInIncomeYear := some false }] }
    let paid2017 : D212GoldInput :=
      { dividends := [{ grossBani := 10000000, distributedYear := 2017, paidInIncomeYear := some true }] }
    let modFy2025Interim2026 : D212GoldInput :=
      { dividends :=
          [{ grossBani := 2800000
             distributedYear := 2026
             paidInIncomeYear := some true
             distributingEntityFyStartYear := some 2025
             isInterimDistribution := true }] }
    let modFy2024Interim2025 : D212GoldInput :=
      { dividends :=
          [{ grossBani := 2650000
             distributedYear := 2025
             paidInIncomeYear := some true
             distributingEntityFyStartYear := some 2024
             isInterimDistribution := true }] }
    evalD212Gold 2025 goldMw4050 futureDiv = .blocked (.conflict 9707 9707) ∧
    evalD212Gold 2025 goldMw4050 excessiveWh = .blocked (.conflict 9707 9708) ∧
    evalD212Gold 2025 goldMw4050 unpaid2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalD212Gold 2025 goldMw4050 paid2017 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (match evalD212Gold 2026 goldMw4050 modFy2025Interim2026,
           evalD212Gold 2025 goldMw4050 modFy2024Interim2025 with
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
theorem gold_reg_b1_multi_activity_no_cross_loss_netting :
    let multiAct : D212GoldInput :=
      { independentActivitiesNetBani := [6000000, -5000000]
        salaryBani := 3000000 }
    let missingSplit : D212GoldInput :=
      { pfaGrossBani := 6000000
        pfaDeductibleBani := 5000000
        salaryBani := 3000000
        hasMultipleIndependentActivities := true }
    let fieldCollision : D212GoldInput :=
      { pfaGrossBani := 9000000
        independentActivitiesNetBani := [1000000] }
    let pooledMultiLoss : D212GoldInput :=
      { pensionBani := 3000000
        hasMultipleIndependentActivities := true
        independentActivitiesNetBani := [6000000, -5000000]
        priorLossCarryforwardBani := 4200000 }
    let badLenLoss : D212GoldInput :=
      { pensionBani := 3000000
        independentActivitiesNetBani := [6000000, -5000000]
        independentActivitiesPriorLossBani := [4200000] }
    let bothLosses : D212GoldInput :=
      { pensionBani := 3000000
        independentActivitiesNetBani := [6000000, -5000000]
        priorLossCarryforwardBani := 100000
        independentActivitiesPriorLossBani := [0, 4200000] }
    let lossOnSourceB : D212GoldInput :=
      { pensionBani := 3000000
        pensionStartMonth := some 1
        hasMultipleIndependentActivities := true
        independentActivitiesNetBani := [6000000, -5000000]
        independentActivitiesPriorLossBani := [0, 4200000] }
    let lossOnSourceA : D212GoldInput :=
      { pensionBani := 3000000
        pensionStartMonth := some 1
        hasMultipleIndependentActivities := true
        independentActivitiesNetBani := [6000000, -5000000]
        independentActivitiesPriorLossBani := [4200000, 0] }
    evalD212Gold 2026 goldMw4050 missingSplit = .blocked (.conflict 1700 1180) ∧
    evalD212Gold 2026 goldMw4050 fieldCollision = .blocked (.conflict 1700 1180) ∧
    evalD212Gold 2025 goldMw4050 pooledMultiLoss = .blocked (.conflict 1182 1184) ∧
    evalD212Gold 2025 goldMw4050 badLenLoss = .blocked (.conflict 1182 1184) ∧
    evalD212Gold 2025 goldMw4050 bothLosses = .blocked (.conflict 1182 1184) ∧
    (match evalD212Gold 2026 goldMw4050 multiAct,
           evalD212Gold 2025 goldMw4050 lossOnSourceB,
           evalD212Gold 2025 goldMw4050 lossOnSourceA with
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
theorem gold_reg_b2_midyear_pensioner_art151_3_proration :
    let julyRetireeElected : D212GoldInput :=
      { pfaGrossBani := 6000000
        pensionBani := 10000
        pensionStartMonth := some 7
        prePensionCasIncomeBani := some 6000000
        casElectedBani := some 2430000 }
    let julyRetireeDefault : D212GoldInput :=
      { pfaGrossBani := 6000000
        pensionBani := 10000
        pensionStartMonth := some 7
        prePensionCasIncomeBani := some 6000000 }
    let julyRetireePostEarned : D212GoldInput :=
      { pfaGrossBani := 6000000
        pensionBani := 10000
        pensionStartMonth := some 7
        prePensionCasIncomeBani := some 0 }
    let julyRetireeMissingPre : D212GoldInput :=
      { pfaGrossBani := 6000000
        pensionBani := 10000
        pensionStartMonth := some 7
        prePensionCasIncomeBani := none }
    let decRetiree100k : D212GoldInput :=
      { pfaGrossBani := 10000000
        pensionBani := 300000
        pensionStartMonth := some 12
        prePensionCasIncomeBani := some 10000000 }
    let fullYearNone : D212GoldInput :=
      { pfaGrossBani := 6000000
        pensionBani := 3000000
        pensionStartMonth := none }
    let fullYearJan : D212GoldInput :=
      { pfaGrossBani := 6000000
        pensionBani := 3000000
        pensionStartMonth := some 1 }
    let conflictOwnAndMonth : D212GoldInput :=
      { pfaGrossBani := 6000000
        casExemptPensionerOrOwnSystem := true
        pensionBani := 10000
        pensionStartMonth := some 7 }
    let badMonthZero : D212GoldInput :=
      { pfaGrossBani := 6000000, pensionBani := 10000, pensionStartMonth := some 0 }
    let badMonthNoPen : D212GoldInput :=
      { pfaGrossBani := 6000000, pensionBani := 0, pensionStartMonth := some 7 }
    evalD212Gold 2025 goldMw4050 julyRetireeMissingPre = .blocked (.missing [.historicalText 151 3]) ∧
    evalD212Gold 2025 goldMw4050 fullYearNone = .blocked (.missing [.historicalText 151 3]) ∧
    evalD212Gold 2025 goldMw4050 conflictOwnAndMonth = .blocked (.conflict 1501 1513) ∧
    evalD212Gold 2025 goldMw4050 badMonthZero = .blocked (.conflict 1513 1513) ∧
    evalD212Gold 2025 goldMw4050 badMonthNoPen = .blocked (.conflict 1513 1513) ∧
    (match evalD212Gold 2025 goldMw4050 julyRetireeElected,
           evalD212Gold 2025 goldMw4050 julyRetireeDefault,
           evalD212Gold 2025 goldMw4050 julyRetireePostEarned,
           evalD212Gold 2025 goldMw4050 decRetiree100k,
           evalD212Gold 2025 goldMw4050 fullYearJan with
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
theorem gold_reg_b5_art154_1_ab_student_dividend_cass_exempt :
    let studentDiv : D212GoldInput :=
      { exemptPreviousYear := true
        exemptArt154_1_a_or_b := true
        dividends := [{ grossBani := 10000000, distributedYear := 2026, paidInIncomeYear := some true }] }
    let nonStudentDiv : D212GoldInput :=
      { exemptPreviousYear := true
        exemptArt154_1_a_or_b := false
        dividends := [{ grossBani := 10000000, distributedYear := 2026, paidInIncomeYear := some true }] }
    let studentPfaAndDiv : D212GoldInput :=
      { pfaGrossBani := 3000000
        exemptArt154_1_a_or_b := true
        dividends := [{ grossBani := 10000000, distributedYear := 2026, paidInIncomeYear := some true }] }
    (match evalD212Gold 2026 goldMw4050 studentDiv,
           evalD212Gold 2026 goldMw4050 nonStudentDiv,
           evalD212Gold 2026 goldMw4050 studentPfaAndDiv with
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
theorem gold_reg_d1_d2_art118_2_4_cap_and_art174_9_credit :
    let capLoss : D212GoldInput :=
      { pfaGrossBani := 10000000
        priorLossCarryforwardBani := 7000000 }
    let capElect : D212GoldInput :=
      { pfaGrossBani := 10000
        salaryBani := 3000000
        casElectedBani := some 4860000 }
    let optCreditA : D212GoldInput :=
      { pfaGrossBani := 6000000
        sameYearOptionalCassPaidBani := 243000 }
    let optCreditAB : D212GoldInput :=
      { pfaGrossBani := 1000000
        salaryBani := 3000000
        rentsNetBani := 3000000
        sameYearOptionalCassPaidBani := 243000 }
    let optCreditBOnly : D212GoldInput :=
      { rentsNetBani := 3000000
        sameYearOptionalCassPaidBani := 243000 }
    (match evalD212Gold 2025 goldMw4050 capLoss,
           evalD212Gold 2025 goldMw4050 capElect,
           evalD212Gold 2025 goldMw4050 optCreditA,
           evalD212Gold 2025 goldMw4050 optCreditAB,
           evalD212Gold 2025 goldMw4050 optCreditBOnly with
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
    positive-sum `Art. 170(1)` aggregation, so `evalD212Gold` blocks cleanly with
    `.blocked (.conflict 1182 1700)` on BOTH Astra's (`[+60k, -50k]` + `[42k, 0]` + disputed `10k`)
    and Opus's (`[+100k, -50k]` + `[60k, 0]` + disputed `20k`) reproducers. -/
theorem gold_reg_final_b1_f7_disputed_expense_multi_activity_blocked :
    let astraB1 : D212GoldInput :=
      { pensionBani := 3000000
        independentActivitiesNetBani := [6000000, -5000000]
        independentActivitiesPriorLossBani := [4200000, 0]
        disputedExpense := some { expenseId := 1, amountBani := 1000000 } }
    let opusF7 : D212GoldInput :=
      { independentActivitiesNetBani := [10000000, -5000000]
        independentActivitiesPriorLossBani := [6000000, 0]
        disputedExpense := some { expenseId := 7, amountBani := 2000000 } }
    evalD212Gold 2025 goldMw4050 astraB1 = .blocked (.conflict 1182 1700) ∧
    evalD212Gold 2026 goldMw4050 opusF7 = .blocked (.conflict 1182 1700) := by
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
theorem gold_reg_final_b2_f1_gross_bound_and_orphan_prepension :
    let astraB2Missing : D212GoldInput :=
      { pfaGrossBani := 6000000
        pfaDeductibleBani := 5000000
        pensionBani := 10000
        pensionStartMonth := some 7
        prePensionCasIncomeBani := none }
    let astraB2Supplied : D212GoldInput :=
      { astraB2Missing with prePensionCasIncomeBani := some 6000000 }
    let opusF1Orphan : D212GoldInput :=
      { pfaGrossBani := 6000000
        pensionBani := 10000
        pensionStartMonth := none
        prePensionCasIncomeBani := some 6000000 }
    evalD212Gold 2025 goldMw4050 astraB2Missing = .blocked (.missing [.historicalText 151 3]) ∧
    evalD212Gold 2025 goldMw4050 opusF1Orphan = .blocked (.conflict 1513 1513) ∧
    (match evalD212Gold 2025 goldMw4050 astraB2Supplied with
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
theorem gold_reg_final_d2_f2_art180_instalment_and_pfa_loss_continuity :
    let astraD2Partial : D212GoldInput :=
      { pfaGrossBani := 1000000
        salaryBani := 3000000
        rentsNetBani := 3000000
        sameYearOptionalCassPaidBani := 60750 }
    let opusF2Loss : D212GoldInput :=
      { pfaGrossBani := 1000000
        pfaDeductibleBani := 2000000
        rentsNetBani := 3000000
        sameYearOptionalCassPaidBani := 243000 }
    let opusF2Zero : D212GoldInput :=
      { opusF2Loss with pfaDeductibleBani := 1000000 }
    let opusF2OneBan : D212GoldInput :=
      { opusF2Loss with pfaDeductibleBani := 999999 }
    let excessiveOptPaid : D212GoldInput :=
      { rentsNetBani := 3000000
        sameYearOptionalCassPaidBani := 243001 }
    evalD212Gold 2025 goldMw4050 excessiveOptPaid = .blocked (.conflict 1802 1749) ∧
    (match evalD212Gold 2025 goldMw4050 astraD2Partial,
           evalD212Gold 2025 goldMw4050 opusF2Loss,
           evalD212Gold 2025 goldMw4050 opusF2Zero,
           evalD212Gold 2025 goldMw4050 opusF2OneBan with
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
theorem gold_reg_final_v2_astra_b2_multinet_and_d2_zero_cash_option :
    let astraB2MultiOmitted : D212GoldInput :=
      { pensionBani := 10000
        pensionStartMonth := some 7
        hasMultipleIndependentActivities := true
        independentActivitiesNetBani := [1000000, -100000] }
    let astraB2MultiSupplied : D212GoldInput :=
      { astraB2MultiOmitted with prePensionCasIncomeBani := some 6000000 }
    let astraD2ZeroCashJulyElector : D212GoldInput :=
      { pfaGrossBani := 1000000
        salaryBani := 3000000
        rentsNetBani := 3000000
        exercisedArt180OptionSameYear := true
        sameYearOptionalCassPaidBani := 0 }
    evalD212Gold 2025 goldMw4050 astraB2MultiOmitted =
      .blocked (.missing [.historicalText 151 3]) ∧
    (match evalD212Gold 2025 goldMw4050 astraB2MultiSupplied with
     | .value r => decide (r.casBaseBani = 2430000 ∧ r.casDueExactBani = 607500)
     | .ask _ (.value r1) (.value r2) =>
         decide (r1.casBaseBani = 2430000 ∧ r1.casDueExactBani = 607500 ∧
                 r2.casBaseBani = 2430000 ∧ r2.casDueExactBani = 607500)
     | _ => false) = true ∧
    (match evalD212Gold 2025 goldMw4050 astraD2ZeroCashJulyElector with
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
      `distributingEntityFyStartYear` (`none`) blocks with `.missing [.historicalText 97 7]` in both
      `statutoryDividendRatePctFor` and `evalD212Gold`; `some 2025` gives `10%` and `2,430` CASS;
      `some 2026` gives `16%` and `0` CASS.
    - `G06` (`Arts. 150(1), 151(3)`): pensioner (`pensionBani = 6,000`, `pfaGrossBani = 60,000`) with
      omitted `pensionStartMonth = none` blocks with `.missing [.historicalText 151 3]`, while
      `some 1` gives `0` CAS and `some 7` + `prePensionCasIncomeBani = some 3000000` gives `6,075` CAS. -/
theorem gold_audit_astra63_G03_G04_G05_G06_closed :
    let div1 : DividendDistribution := { grossBani := 3000000, distributedYear := 2026 }
    let retired : D212GoldInput := { pfaGrossBani := 6000000, pensionBani := 600000 }
    -- G03: omitted paidInIncomeYear blocks; some true -> 2,430 CASS; some false -> 0 CASS
    evalD212Gold 2026 goldMw4050 { dividends := [div1] } = .blocked (.missing [.dividendPaidStatus]) ∧
    (match evalD212Gold 2026 goldMw4050 { dividends := [{ div1 with paidInIncomeYear := some true }] } with
     | .value r => r.bucketBCassAnnualExactBani == 243000 | _ => false) = true ∧
    (match evalD212Gold 2026 goldMw4050 { dividends := [{ div1 with paidInIncomeYear := some false }] } with
     | .value r => r.bucketBCassAnnualExactBani == 0 | _ => false) = true ∧
    -- G04: 28,928.58 straddling 24,300 threshold blocks when explicitWithheldBani = none
    evalD212Gold 2026 goldMw4050
      { dividends := [{ div1 with grossBani := 2892858, paidInIncomeYear := some true, explicitWithheldBani := none }] } =
      .blocked (.missing [.dividendWithholdingEvidence]) ∧
    (match evalD212Gold 2026 goldMw4050
      { dividends := [{ div1 with grossBani := 2892858, paidInIncomeYear := some true, explicitWithheldBani := some 462900 }] } with
     | .value r => r.bucketBCassAnnualExactBani == 0 | _ => false) = true ∧
    (match evalD212Gold 2026 goldMw4050
      { dividends := [{ div1 with grossBani := 2892858, paidInIncomeYear := some true, explicitWithheldBani := some 462800 }] } with
     | .value r => r.bucketBCassAnnualExactBani == 243000 | _ => false) = true ∧
    -- G05: interim 2026 dividend missing distributingEntityFyStartYear blocks; some 2025 -> 10% & 2,430 CASS; some 2026 -> 16% & 0 CASS
    statutoryDividendRatePctFor { div1 with isInterimDistribution := true, distributingEntityFyStartYear := none } =
      .blocked (.missing [.historicalText 97 7]) ∧
    statutoryDividendRatePctFor { div1 with isInterimDistribution := true, distributingEntityFyStartYear := some 2025 } =
      .value 10 ∧
    evalD212Gold 2026 goldMw4050
      { dividends := [{ div1 with grossBani := 2750000, paidInIncomeYear := some true,
                                  isInterimDistribution := true, distributingEntityFyStartYear := none }] } =
      .blocked (.missing [.historicalText 97 7]) ∧
    (match evalD212Gold 2026 goldMw4050
      { dividends := [{ div1 with grossBani := 2750000, paidInIncomeYear := some true,
                                  isInterimDistribution := true, distributingEntityFyStartYear := some 2025 }] } with
     | .value r => r.bucketBCassAnnualExactBani == 243000 | _ => false) = true ∧
    (match evalD212Gold 2026 goldMw4050
      { dividends := [{ div1 with grossBani := 2750000, paidInIncomeYear := some true,
                                  isInterimDistribution := true, distributingEntityFyStartYear := some 2026 }] } with
     | .value r => r.bucketBCassAnnualExactBani == 0 | _ => false) = true ∧
    -- G06: pensioner with PFA and omitted pensionStartMonth blocks; some 1 -> 0 CAS; some 7 + 30k pre -> 6,075 CAS
    evalD212Gold 2026 goldMw4050 retired = .blocked (.missing [.historicalText 151 3]) ∧
    (match evalD212Gold 2026 goldMw4050 { retired with pensionStartMonth := some 1 } with
     | .value r => r.casDueExactBani == 0 | _ => false) = true ∧
    (match evalD212Gold 2026 goldMw4050 { retired with pensionStartMonth := some 7, prePensionCasIncomeBani := some 3000000 } with
     | .ask .roundingScopeArt66 (.value r1) (.value r2) =>
         r1.casDueExactBani == 607500 && r2.casDueExactBani == 607500
     | .value r => r.casDueExactBani == 607500
     | _ => false) = true := by
  decide +kernel

/-- Report the annual return separately from unpaid instalments under Arts. 180 and 182.
    Other-source inputs are considered for contributions only. -/
structure D212Filing extends D212GoldResult where
  rentTaxDueExactBani : Rat
  rentFinalTaxExactBani : Rat
  cashStillDueExactBani : Rat
deriving DecidableEq, Repr

/-- An unverified fractional ban can move a dividend over a statutory threshold.
    Compare whole-leu rounding and withholding truncated to bani against the exact calculation. -/
def dividendBandNeedsEvidence (mw : Nat) (inp : D212GoldInput) (r : D212GoldResult) : Bool :=
  if inp.exemptArt154_1_a_or_b then false
  else
    let floorDifference := sumDividendAmounts (fun d =>
      if d.paidInIncomeYear == some true && d.explicitWithheldBani.isNone && 2018 ≤ d.distributedYear then
        d.withholdingExactBani.map fun wh => wh - (wh.floor : Rat)
      else .value 0) inp.dividends
    hasDividendRoundingStraddlingThreshold mw inp ||
    computeGoldBucketBCassBase mw (r.bucketBCumulExactBani + floorDifference) != r.bucketBCassBaseBani

/-- The calendar days of an income year. -/
def calendarDaysInYear (year : Nat) : Nat :=
  if isLeapYear year then 366 else 365

/-- Apply the disability reduction to the annual PFA base (Arts. 60.1, 122(5)), in proportion to
    the calendar days of the income year. Ordinary net rent bears 10% under
    Arts. 84, 84^1 and 123(2). Only self-assessed rent adds to the annual return. -/
def evalFiling (inp : D212GoldInput) (rentWithheld : Bool) (daysInYear daysExempt : Nat)
    (r : D212GoldResult) (art66 : Bool) : D212Filing :=
  let base := r.taxableBaseExactBani * ((daysInYear - daysExempt : Nat) : Rat) / (daysInYear : Rat)
  let exactTax := base / 10
  let rounded := if art66 then roundArt66HalfDownRat exactTax else roundHalfUpRat exactTax
  let rentTax := (inp.rentsNetBani : Rat) / 10
  let rentDue := if rentWithheld then 0 else rentTax
  let annual := r.totalD212OwedExactBani - (r.taxRoundedBani : Rat) + (rounded : Rat) + rentDue
  { toD212GoldResult := { r with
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
def filingVerdict (inp : D212GoldInput) (rentWithheld : Bool) (daysInYear : Nat) (daysExempt : Option Nat) :
    Verdict D212GoldResult → Verdict D212Filing
  | .blocked b => .blocked b
  | .ask .roundingScopeArt66 y _ => filingVerdict inp rentWithheld daysInYear daysExempt y
  | .ask q y n => Verdict.collapse (.ask q (filingVerdict inp rentWithheld daysInYear daysExempt y)
        (filingVerdict inp rentWithheld daysInYear daysExempt n))
  | .value r =>
    if dividendBandNeedsEvidence r.minWageBani inp r then .blocked (.missing [.dividendWithholdingEvidence])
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
def evalD212GoldFiling (year : Nat) (givenJanuaryWageBani : Option Nat) (inp : D212GoldInput)
    (rentWithheld : Bool) (daysExempt : Option Nat) : Verdict D212Filing :=
  (januaryMinWageBani year givenJanuaryWageBani).bind fun mw =>
    match evalD212GoldAtJanuaryWage year mw inp with
    | .blocked b => .blocked b
    | annual =>
        if daysExempt.any (calendarDaysInYear year < ·) then .blocked (.conflict 1225 6001)
        else filingVerdict inp rentWithheld (calendarDaysInYear year) daysExempt annual

/-- `Art. 135^1(3)`: both public rules of the annual return compute with the wage the schedule holds
    on 1 January of the income year, whatever wage the caller gives. A public rule that hands the
    core another wage for such a year makes this false. -/
theorem d212_rules_read_the_stored_wage (year mw : Nat)
    (hstored : januaryMinWageBani year none = .value mw)
    (given : GoldMinWageSchedule) (givenBani : Option Nat) (inp : D212GoldInput)
    (rentWithheld : Bool) (daysExempt : Nat) :
    evalD212Gold year given inp = evalD212GoldAtJanuaryWage year mw inp ∧
    evalD212GoldFiling year givenBani inp rentWithheld (some daysExempt) =
      (match evalD212GoldAtJanuaryWage year mw inp with
       | .blocked b => .blocked b
       | annual =>
           if calendarDaysInYear year < daysExempt then .blocked (.conflict 1225 6001)
           else filingVerdict inp rentWithheld (calendarDaysInYear year) (some daysExempt) annual) := by
  constructor
  · simp [evalD212Gold, januaryMinWageBani_stored year _ mw hstored, Verdict.bind]
  · simp [evalD212GoldFiling, januaryMinWageBani_stored year _ mw hstored, Verdict.bind]

/-- PFA receipts of 2024 are before coverage whether or not the disability days are given. For 2025
    the return asks for the days, and with none of them it computes. Receipts of 1,000 lei against
    2,000 lei of expenses leave no taxable base, so the return computes without the days. -/
theorem filing_asks_for_disability_days_after_coverage :
    evalD212GoldFiling 2024 none { pfaGrossBani := 4000000 } false none =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalD212GoldFiling 2025 none { pfaGrossBani := 4000000 } false none =
      .blocked (.missing [factKeyPfaDisabilityExemptDays]) ∧
    (match evalD212GoldFiling 2025 none { pfaGrossBani := 4000000 } false (some 0) with
     | .value _ => true
     | _ => false) = true ∧
    (match evalD212GoldFiling 2025 none { pfaGrossBani := 100000, pfaDeductibleBani := 200000 } false none with
     | .value r => r.taxableBaseExactBani == 0
     | _ => false) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- A 2025 return with PFA receipts and a 2024 dividend without withholding evidence is before
    coverage before the disability days are asked, and before the blocker of non-bank FX interest. -/
theorem filing_tests_dividend_coverage_first :
    let dividend2024 : DividendDistribution := { grossBani := 1000000, distributedYear := 2024 }
    let receipts : D212GoldInput := { pfaGrossBani := 4000000, dividends := [dividend2024] }
    evalD212GoldFiling 2025 none receipts false none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalD212GoldFiling 2025 none receipts false (some 366) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalD212Gold 2025 goldMw4050 { receipts with fxLoanInterestBani := some 10000 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Net rent of 25,000 lei earned in 2027, with 4,050 lei given as the wage: the six wages of
    `Art. 170(2)` are 6 × 4,325 = 25,950 lei of `HG 146/2026`, so no CASS is due. -/
theorem rent_of_2027_reads_the_wage_of_2027 :
    (match extractArt66Branch (evalD212Gold 2027 goldMw4050 { rentsNetBani := 2500000 }) with
     | some r => r.minWageBani == 432500 && r.bucketBCassBaseBani == 0 &&
         r.bucketBCassAnnualExactBani == 0
     | none => false) = true := by
  decide +kernel

end RoFiscal.L2.D212_Gold
