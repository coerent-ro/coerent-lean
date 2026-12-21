-- ABOUTME: Dated PFA vs Micro-SRL extraction comparison built on shared CompanyPayout and article owner calculations.
-- ABOUTME: Preserves signed fiscal losses explicitly, never crediting a dividend tax refund on corporate deficits.

import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Calculations.CompanyPayout
import RoFiscal.Articles.Art135_150_Cas
import RoFiscal.Articles.Art153_183_Cass
import RoFiscal.Articles.Art46s1_57_Micro
import RoFiscal.Articles.Art94_97
import RoFiscal.Articles.Art58_72s1
import RoFiscal.Calculations.AnnualReturn

namespace RoFiscal.Calculations.PfaOrMicro

open RoFiscal.Core

/-- Art. 174(7)(a) salary floor waiver for PFA CASS: gross salary at least `6 * mwJan1Bani`.
    Delegates to `CompanyPayout.isPfaFloorExempt` with zero other Bucket B income and no other waiver. -/
def pfaFloorExempt (minimumWageJan1Bani salaryBani : Bani) : Bool :=
  RoFiscal.Calculations.CompanyPayout.isPfaFloorExempt minimumWageJan1Bani.toNat 0 (decide (6 * minimumWageJan1Bani ≤ salaryBani)) false false

/-- Exact rational PFA net cash kept (in bani) for a dated fiscal year under `Art. 64(1)`, `Art. 68`,
    `Art. 118(2)(b)`, `Art. 138(a)`, `Art. 148(2)`, `Art. 156`, `Art. 170(1)`, `Art. 174(6)-(7)`.
    Built on `CompanyPayout.evalPfaExactRat` while preserving signed losses explicitly (`profit ≤ 0`
    keeps the signed cash outflow with zero tax and contribution due). -/
def pfaNetKeptExact (year : Nat) (minimumWage : Bani) (profit : Bani) (floorExempt : Bool := false) : Rat :=
  let breakdown := RoFiscal.Calculations.CompanyPayout.evalPfaExactRat year minimumWage.toNat floorExempt false false (profit : Rat)
  (profit : Rat) - breakdown.totalTaxRat

/-- Exact-Rat intermediate deductions with `Art. 66` whole-leu half-down rounding on both CASS and income tax
    for PFA net cash kept (in bani), preserving the `Art. 118(2)(b)` non-deductible `Art. 174(6)` 6-MW
    floor top-up and signed fiscal losses (`profit ≤ 0`).
    Note: the `pfa_vs_micro` `Art. 66` comparison rounds CASS as well as income tax, whereas `AnnualReturn`
    keeps exact CASS and rounds income tax only. -/
def pfaNetKeptArt66 (year : Nat) (minimumWage : Bani) (profit : Bani) (floorExempt : Bool := false) : Int :=
  if profit ≤ 0 then profit
  else
    let breakdown := RoFiscal.Calculations.CompanyPayout.evalPfaExactRat year minimumWage.toNat floorExempt false false (profit : Rat)
    let casB : Int := RoFiscal.Articles.Art135_150_Cas.minDueBani minimumWage profit
    let cassRounded : Int := roundArt66HalfDownRat breakdown.cassPaidRat
    let ivRounded : Int := roundArt66HalfDownRat breakdown.pitRat
    profit - (casB + cassRounded + ivRounded)

private def microSrlNetFromTax (year : Nat) (minimumWage rev exp : Bani) (microTax : Rat) : Rat :=
  let mandate := RoFiscal.Calculations.CompanyPayout.computeMicroMandatoryEmployment year minimumWage.toNat false false
  let grossDiv : Rat := (rev : Rat) - (exp : Rat) - mandate.employerCostRat - microTax
  let netDiv : Rat :=
    if grossDiv ≤ 0 then grossDiv else grossDiv * RoFiscal.Calculations.CompanyPayout.dividendKeepFactor year
  let divCass : Rat := RoFiscal.Calculations.CompanyPayout.bucketBCassExact minimumWage.toNat netDiv
  mandate.ownerNetRat + netDiv - divCass

/-- Dated signed PFA vs Micro-SRL comparison result (in bani). -/
structure PfaOrMicroSignedResult where
  microCapBani : Nat
  pfaNetExactRat : Rat
  pfaNetArt66Bani : Int
  microSrlNetExactRat : Rat
  pfaMinusMicroExactRat : Rat
  microEligibleCap : Bool
deriving DecidableEq, Repr

/-- Dated Micro-SRL + dividend extraction net cash kept (in bani), propagating `Verdict` blockers
    for pre-coverage years (`< 2025`), unpublished previous-year-end BNR EUR/RON rates (`pendingAct`
    unless `givenRon4` is supplied), missing or conflicting FY 2025 `Art. 51(1)` turnover-tax facts,
    and invalid statutory January 1 minimum wages. Preserves signed operating and corporate losses
    explicitly (`(rev : Rat) - (exp : Rat)`) without crediting a dividend tax refund when `grossDiv ≤ 0`. -/
def evalMicroSrlNetKeptExact (year : Nat) (minimumWage rev exp : Bani)
    (givenRon4 : Option Nat := none)
    (micro2025HasListedCaen : Option Bool := none)
    (micro2025QuarterlyRevenuesBani : Option (Nat × Nat × Nat × Nat) := none)
    (micro2025QuarterlyListedCaen : Option (Bool × Bool × Bool × Bool) := none) : Verdict Rat :=
  Core.Verdict.bind (RoFiscal.Calculations.CompanyPayout.evalPayoutYearCoverage year year) fun _ =>
    Core.Verdict.bind (RoFiscal.Calculations.CompanyPayout.evalPreviousYearEndEurRon4 year givenRon4) fun eurRon4 =>
      Core.Verdict.bind
        (RoFiscal.Calculations.CompanyPayout.evalMicroTurnoverTax
          (RoFiscal.Calculations.CompanyPayout.microHigherRateTier year eurRon4)
          rev.toNat
          micro2025HasListedCaen
          micro2025QuarterlyRevenuesBani
          micro2025QuarterlyListedCaen) fun microTax =>
        Core.Verdict.bind (RoFiscal.Calculations.CompanyPayout.evalDividendYearMinimumWageBani year) fun statutoryMw =>
          if minimumWage != (statutoryMw : Bani) then
            .blocked (.outOfScope RoFiscal.Calculations.CompanyPayout.scopeIdInvalidMinimumWage)
          else
            .value (microSrlNetFromTax year minimumWage rev exp microTax)

/-- Dated signed PFA vs Micro-SRL comparison (`Verdict`-propagating), combining `pfaNetKeptExact`,
    `pfaNetKeptArt66`, dated microenterprise turnover tax (`Art. 51(1)`), dividend withholding
    (`Art. 97(7)`), Bucket B dividend CASS (`Art. 170(2)-(4)`), and `Art. 47(1)(c)` turnover cap.
    Blocks before coverage (`< 2025`), blocks when a fiscal year lacks a published previous-year-end
    BNR EUR/RON rate (`pendingAct` unless `givenRon4` is supplied), blocks when FY 2025 turnover-tax
    facts are missing or conflicting, and validates the January 1 statutory minimum wage. -/
def evalPfaOrMicroSigned (year : Nat) (minimumWage rev exp : Bani) (floorExempt : Bool := false)
    (givenRon4 : Option Nat := none)
    (micro2025HasListedCaen : Option Bool := none)
    (micro2025QuarterlyRevenuesBani : Option (Nat × Nat × Nat × Nat) := none)
    (micro2025QuarterlyListedCaen : Option (Bool × Bool × Bool × Bool) := none) :
    Verdict PfaOrMicroSignedResult :=
  Core.Verdict.bind (RoFiscal.Calculations.CompanyPayout.evalPayoutYearCoverage year year) fun ceilingEur =>
    Core.Verdict.bind (RoFiscal.Calculations.CompanyPayout.evalPreviousYearEndEurRon4 year givenRon4) fun eurRon4 =>
      Core.Verdict.bind
        (RoFiscal.Calculations.CompanyPayout.evalMicroTurnoverTax
          (RoFiscal.Calculations.CompanyPayout.microHigherRateTier year eurRon4)
          rev.toNat
          micro2025HasListedCaen
          micro2025QuarterlyRevenuesBani
          micro2025QuarterlyListedCaen) fun microTax =>
        Core.Verdict.bind (RoFiscal.Calculations.CompanyPayout.evalDividendYearMinimumWageBani year) fun statutoryMw =>
          if minimumWage != (statutoryMw : Bani) then
            .blocked (.outOfScope RoFiscal.Calculations.CompanyPayout.scopeIdInvalidMinimumWage)
          else
            let profit : Bani := rev - exp
            let pfaExact : Rat := pfaNetKeptExact year minimumWage profit floorExempt
            let pfaArt66 : Int := pfaNetKeptArt66 year minimumWage profit floorExempt
            let microExact : Rat := microSrlNetFromTax year minimumWage rev exp microTax
            let capBani : Nat := RoFiscal.Calculations.CompanyPayout.eurToBani ceilingEur eurRon4
            .value {
              microCapBani := capBani
              pfaNetExactRat := pfaExact
              pfaNetArt66Bani := pfaArt66
              microSrlNetExactRat := microExact
              pfaMinusMicroExactRat := pfaExact - microExact
              microEligibleCap := decide (rev.toNat ≤ capBani)
            }

/-- Unchecked exact rational Micro-SRL + dividend extraction net cash kept (in bani) for callers
    that have already validated fiscal-year coverage, BNR FX, and micro turnover-tax eligibility
    (such as the 2026 `pfa_vs_micro` engine and `Z3Witnesses`). Delegates to `evalMicroSrlNetKeptExact`;
    for general dated evaluation with coverage, BNR, and FY 2025 CAEN guards, use `evalPfaOrMicroSigned`. -/
def microSrlNetKeptExact (year : Nat) (minimumWage : Bani) (rev exp : Bani) : Rat :=
  match evalMicroSrlNetKeptExact year minimumWage rev exp with
  | .value net => net
  | _ => 0

/-- Dated microenterprise turnover ceiling in bani (`Art. 47(1)(c)`), read from the dated ceiling and
    previous-year-end BNR EUR/RON schedules via `CompanyPayout`. -/
def evalMicroCapBani (year : Nat) (givenRon4 : Option Nat := none) : Verdict Nat :=
  Core.Verdict.bind (RoFiscal.Calculations.CompanyPayout.evalPayoutYearCoverage year year) fun ceilingEur =>
    Core.Verdict.bind (RoFiscal.Calculations.CompanyPayout.evalPreviousYearEndEurRon4 year givenRon4) fun ron4 =>
      .value (RoFiscal.Calculations.CompanyPayout.eurToBani ceilingEur ron4)

/-- Signed loss preservation: a PFA loss stays negative with zero taxes, and a Micro-SRL deficit
    preserves negative cash without crediting a 16% dividend tax refund. -/
theorem pfa_and_micro_signed_losses_no_dividend_refund :
    let mw : Bani := 405000
    pfaNetKeptExact 2026 mw (-1000000) false = -1000000 ∧
    pfaNetKeptArt66 2026 mw (-1000000) false = -1000000 ∧
    microSrlNetKeptExact 2026 mw 1000000 0 = (-2416875 : Rat) / 2 ∧
    microSrlNetKeptExact 2026 mw 1000000 2000000 = (-6416875 : Rat) / 2 ∧
    pfaNetKeptExact 2026 mw (-1000000) false - microSrlNetKeptExact 2026 mw 1000000 2000000 =
      (4416875 : Rat) / 2 := by
  decide +kernel

/-- Salary floor cutover at `6 * MW = 24,300` lei (`24,299.99` vs `24,300.00`) and salary independence
    once PFA net profit reaches `6 * MW` (`24,300` and `360,000` lei). -/
theorem pfa_salary_floor_cutover_and_independence :
    let mw : Bani := 405000
    pfaFloorExempt mw 2429999 = false ∧
    pfaFloorExempt mw 2430000 = true ∧
    pfaNetKeptExact 2026 mw 2000000 false = 1577000 ∧
    pfaNetKeptArt66 2026 mw 2000000 false = 1577000 ∧
    pfaNetKeptExact 2026 mw 2000000 true = 1620000 ∧
    pfaNetKeptArt66 2026 mw 2000000 true = 1620000 ∧
    pfaNetKeptExact 2026 mw 2430000 false = pfaNetKeptExact 2026 mw 2430000 true ∧
    pfaNetKeptArt66 2026 mw 2430000 false = pfaNetKeptArt66 2026 mw 2430000 true ∧
    pfaNetKeptExact 2026 mw 36000000 false = pfaNetKeptExact 2026 mw 36000000 true ∧
    pfaNetKeptArt66 2026 mw 36000000 false = pfaNetKeptArt66 2026 mw 36000000 true := by
  decide +kernel

/-- Dated 2026 microenterprise ceiling (`509,850.00` lei at BNR `5.0985`) agrees with `Art46s1_57_Micro`
    at the exact `509,850.00` / `509,850.01` boundary. -/
theorem micro_ceiling_boundary_and_owner_agreement :
    evalMicroCapBani 2026 none = .value 50985000 ∧
    RoFiscal.Articles.Art46s1_57_Micro.eligible47c 50985000 50985 = true ∧
    RoFiscal.Articles.Art46s1_57_Micro.eligible47c 50985001 50985 = false ∧
    RoFiscal.Articles.Art46s1_57_Micro.exits52 50985000 50985 = false ∧
    RoFiscal.Articles.Art46s1_57_Micro.exits52 50985001 50985 = true := by
  decide +kernel

/-- Consistency with article owners (`Art135_150_Cas`, `Art153_183_Cass`, `Art94_97`,
    `Art58_72s1`) and `AnnualReturn.evalAnnualReturn` on loss, salary floor cutover, and crossover points. -/
theorem pfa_or_micro_agrees_with_owners_and_d212 :
    let mw : Bani := 405000
    let sched : RoFiscal.Calculations.AnnualReturn.D212MinimumWageSchedule := { jan1Bani := 405000, midYearBani := none }
    let d212Owed (rev exp sal : Nat) : Option Rat :=
      match RoFiscal.Calculations.AnnualReturn.evalAnnualReturn 2026 sched { pfaGrossBani := rev, pfaDeductibleBani := exp, salaryBani := sal } with
      | .value r => some r.totalD212OwedExactBani
      | _ => none
    RoFiscal.Articles.Art135_150_Cas.minDueBani mw 4860000 = 1215000 ∧
    RoFiscal.Articles.Art153_183_Cass.pfaBase mw 2000000 false = 2430000 ∧
    RoFiscal.Articles.Art153_183_Cass.pfaBase mw 2000000 true = 2000000 ∧
    RoFiscal.Articles.Art94_97.dividendNetExactRat 2026 2892858 =
      .value ((2892858 : Rat) * RoFiscal.Calculations.CompanyPayout.dividendKeepFactor 2026) ∧
    RoFiscal.Articles.Art153_183_Cass.cassInvestmentDueExactRat 405000 2026 2892858 =
      .value (RoFiscal.Calculations.CompanyPayout.bucketBCassExact 405000 ((2892858 : Rat) * RoFiscal.Calculations.CompanyPayout.dividendKeepFactor 2026)) ∧
    RoFiscal.Articles.Art58_72s1.incomeTaxRate.toRat = (1 : Rat) / 10 ∧
    d212Owed 1000000 2000000 0 = some 0 ∧
    d212Owed 2000000 0 2429999 = some 423000 ∧
    d212Owed 2000000 0 2430000 = some 380000 ∧
    d212Owed 36009540 0 0 = some 8412400 ∧
    (36009540 : Int) - 8412400 = pfaNetKeptArt66 2026 mw 36009540 false := by
  decide +kernel

/-- Exact 2026 PFA vs Micro-SRL differences at all seven boundary and crossover points. -/
theorem pfa_vs_micro_seven_crossover_points :
    let mw : Bani := 405000
    pfaNetKeptExact 2026 mw 5189963 - microSrlNetKeptExact 2026 mw 5189963 0 = (106715187 : Rat) / 625 ∧
    pfaNetKeptExact 2026 mw 9719999 - microSrlNetKeptExact 2026 mw 9719999 0 = (197434701 : Rat) / 625 ∧
    pfaNetKeptExact 2026 mw 9720000 - microSrlNetKeptExact 2026 mw 9720000 0 = (-1555209 : Rat) / 2 ∧
    pfaNetKeptExact 2026 mw 11034117 - microSrlNetKeptExact 2026 mw 11034117 0 = (-503743392 : Rat) / 625 ∧
    pfaNetKeptExact 2026 mw 36009539 - microSrlNetKeptExact 2026 mw 36009539 0 = (-81 : Rat) / 2500 ∧
    pfaNetKeptExact 2026 mw 36009540 - microSrlNetKeptExact 2026 mw 36009540 0 = (9 : Rat) / 250 ∧
    pfaNetKeptExact 2026 mw (11034117 - 1314118) - microSrlNetKeptExact 2026 mw 11034117 1314118 =
      (408667641 : Rat) / 1250 := by
  decide +kernel

/-- Dated `Verdict` regressions: 2024 blocks before coverage, 2025 blocks without `Art. 51(1)` CAEN or
    quarterly split evidence (and evaluates when supplied), 2027 blocks without a BNR year-end EUR/RON rate
    (and validates the `HG 146/2026` statutory minimum wage when BNR is supplied), and 2026 agrees with
    the unchecked 2026 helpers including on signed losses. -/
theorem pfa_or_micro_dated_verdict_guards :
    let mw25 : Bani := 405000
    let mw27 : Bani := 432500
    let isValueCap (v : Verdict PfaOrMicroSignedResult) (cap : Nat) : Bool :=
      match v with
      | .value r => r.microCapBani == cap
      | _ => false
    -- 2024: before coverage
    evalPfaOrMicroSigned 2024 mw25 10000000 0 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMicroSrlNetKeptExact 2024 mw25 10000000 0 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 2025: missing CAEN activity status, missing quarterly split above 60,000 EUR, and valid below 60,000 EUR
    evalPfaOrMicroSigned 2025 mw25 10000000 0 =
      .blocked (.missing [RoFiscal.Calculations.CompanyPayout.factKeyMicroTransitionalActivityStatus]) ∧
    evalMicroSrlNetKeptExact 2025 mw25 10000000 0 =
      .blocked (.missing [RoFiscal.Calculations.CompanyPayout.factKeyMicroTransitionalActivityStatus]) ∧
    evalPfaOrMicroSigned 2025 mw25 30000000 0 (micro2025HasListedCaen := some false) =
      .blocked (.missing [RoFiscal.Calculations.CompanyPayout.factKeyMicroTransitionalQuarterlySplit]) ∧
    isValueCap (evalPfaOrMicroSigned 2025 mw25 20000000 0 (micro2025HasListedCaen := some false)) 124352500 = true ∧
    -- 2027: pending BNR year-end rate, zero-FX rejection (conflict 52102), statutory wage check, and explicit given rate
    evalPfaOrMicroSigned 2027 mw27 10000000 0 =
      .blocked (.pendingAct "bnrYearEndEurRate" (ymd 2026 12 31)) ∧
    evalMicroSrlNetKeptExact 2027 mw27 10000000 0 =
      .blocked (.pendingAct "bnrYearEndEurRate" (ymd 2026 12 31)) ∧
    evalPfaOrMicroSigned 2027 mw27 10000000 0 (givenRon4 := some 0) =
      .blocked (.conflict 52102 52102) ∧
    evalMicroSrlNetKeptExact 2027 mw27 10000000 0 (givenRon4 := some 0) =
      .blocked (.conflict 52102 52102) ∧
    evalMicroCapBani 2027 (givenRon4 := some 0) =
      .blocked (.conflict 52102 52102) ∧
    evalPfaOrMicroSigned 2027 mw25 10000000 0 (givenRon4 := some 51000) =
      .blocked (.outOfScope RoFiscal.Calculations.CompanyPayout.scopeIdInvalidMinimumWage) ∧
    isValueCap (evalPfaOrMicroSigned 2027 mw27 10000000 0 (givenRon4 := some 51000)) 51000000 = true ∧
    -- 2026: exact agreement on signed loss and upper crossover point
    evalPfaOrMicroSigned 2026 mw25 1000000 2000000 = .value {
      microCapBani := 50985000
      pfaNetExactRat := -1000000
      pfaNetArt66Bani := -1000000
      microSrlNetExactRat := (-6416875 : Rat) / 2
      pfaMinusMicroExactRat := (4416875 : Rat) / 2
      microEligibleCap := true
    } ∧
    evalPfaOrMicroSigned 2026 mw25 36009540 0 = .value {
      microCapBani := 50985000
      pfaNetExactRat := pfaNetKeptExact 2026 mw25 36009540 false
      pfaNetArt66Bani := pfaNetKeptArt66 2026 mw25 36009540 false
      microSrlNetExactRat := microSrlNetKeptExact 2026 mw25 36009540 0
      pfaMinusMicroExactRat := (9 : Rat) / 250
      microEligibleCap := true
    } := by
  decide +kernel

/-! ## Catalog Single-Record PFA vs Micro-SRL Comparison (`evalPfaVsMicro`) -/

/-- Winner of a comparable PFA vs Micro-SRL extraction scenario. -/
inductive RegimeWinnerKind where
  | pfa
  | microSrl
  | tie
deriving DecidableEq, Repr

/-- Whether the Micro-SRL turnover ceiling permits a comparable full-year regime comparison. -/
inductive ComparisonStatus where
  | comparable
  | counterfactualOnlyMicroIneligible
deriving DecidableEq, Repr

/-- Single-record catalog facts for the dated PFA vs Micro-SRL extraction comparison. -/
structure PfaVsMicroFacts where
  taxYear : Nat
  annualRevenueBani : Nat
  annualExpensesBani : Nat
  outsideSalaryBani : Option Nat := none
  givenJanuaryWageBani : Option Nat := none
  givenPreviousYearEndEurRon4 : Option Nat := none
  microTransitionalHasListedCaen : Option Bool := none
  microTransitionalQuarterlyRevenuesBani : Option (Nat × Nat × Nat × Nat) := none
  microTransitionalQuarterlyListedCaen : Option (Bool × Bool × Bool × Bool) := none
deriving DecidableEq, Repr

/-- Certified PFA vs Micro-SRL comparison result with exact difference, winner enum,
    counterfactual status, and `AnnualReturn` D212 cross-check. -/
structure PfaVsMicroResult where
  taxYear : Nat
  minimumWageJan1Bani : Nat
  previousYearEndEurRon4 : Nat
  pfaProfitBani : Bani
  pfaSalaryWaivesCassFloor : Option Bool
  pfaNetKeptExactBani : Rat
  pfaNetKeptArt66Bani : Bani
  microSrlNetKeptExactBani : Rat
  differenceExactBani : Rat
  microEligibleTurnoverCap : Bool
  microCapBani : Nat
  comparisonStatus : ComparisonStatus
  winner : Option RegimeWinnerKind
  d212TotalOwedExactBani : Rat
  assumptions : List Core.Assumption := []
deriving DecidableEq, Repr

private def fmtBaniAsLei (bani : Nat) : String :=
  let lei := bani / 100
  let rem := bani % 100
  if rem == 0 then toString lei
  else if rem < 10 then toString lei ++ ".0" ++ toString rem
  else toString lei ++ "." ++ toString rem

private def pfaVsMicroAssumptions (statutoryMinimumWage eurRon4 : Nat)
    (outsideSalaryBani : Option Nat) : List Core.Assumption := [
  { key := "pfa_vs_micro_jan1_minimum_wage_applied"
    field := some "facts_given_january_wage_lei"
    value := some (fmtBaniAsLei statutoryMinimumWage) },
  { key := "pfa_vs_micro_bnr_prev_year_end_eur_rate"
    field := some "facts_given_previous_year_end_eur_ron4"
    value := some (toString eurRon4) },
  match outsideSalaryBani with
  | some sal =>
      { key := "pfa_vs_micro_outside_salary_affects_pfa_cass_floor_only"
        field := some "facts_outside_salary_lei"
        value := some (fmtBaniAsLei sal) }
  | none =>
      { key := "pfa_vs_micro_outside_salary_immaterial_at_profit_level" },
  { key := "pfa_vs_micro_single_real_system_pfa_baseline" },
  { key := "pfa_vs_micro_micro_srl_eligibility_conditions_assumed" },
  { key := "pfa_vs_micro_revenue_equals_turnover_and_tax_base" },
  { key := "pfa_vs_micro_owner_administrator_mandate_at_minimum_wage" },
  { key := "pfa_vs_micro_full_profit_distributed_exact_arithmetic" }
]

private def remapPfaVsMicroTaxBlocker (facts : PfaVsMicroFacts) : Verdict Rat → Verdict Rat
  | .blocked (.missing keys) =>
      let expandKey (k : FactKey) : List FactKey :=
        if k == RoFiscal.Calculations.CompanyPayout.factKeyMicroTransitionalActivityStatus then
          [.inputFact "facts_micro_transitional_has_listed_caen" []]
        else if k == RoFiscal.Calculations.CompanyPayout.factKeyMicroTransitionalQuarterlySplit then
          let missingRev :=
            if facts.microTransitionalQuarterlyRevenuesBani.isSome then []
            else [
              .inputFact "facts_micro_transitional_quarterly_revenues_bani_first_lei" [],
              .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_first_lei" [],
              .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_first_lei" [],
              .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_second_lei" []
            ]
          let missingCaen :=
            if facts.microTransitionalQuarterlyListedCaen.isSome || facts.microTransitionalHasListedCaen.isSome then []
            else [
              .inputFact "facts_micro_transitional_quarterly_listed_caen_first" [],
              .inputFact "facts_micro_transitional_quarterly_listed_caen_second_first" [],
              .inputFact "facts_micro_transitional_quarterly_listed_caen_second_second_first" [],
              .inputFact "facts_micro_transitional_quarterly_listed_caen_second_second_second" []
            ]
          missingRev ++ missingCaen
        else [k]
      .blocked (.missing (keys.flatMap expandKey))
  | v => v

private def regimeWinnerForDiff (diffExactBani : Rat) : RegimeWinnerKind :=
  if 0 < diffExactBani then .pfa
  else if diffExactBani < 0 then .microSrl
  else .tie

/-- Single-record catalog entrypoint for dated PFA vs Micro-SRL extraction comparison:
    validates coverage, published BNR previous-year-end EUR/RON rate (`Arts. 47(1)(c), 52(5)`),
    January 1 statutory minimum wage (`Art. 135^1(3)`), dated microenterprise dual-rate schedule
    and annual-vs-quarterly CAEN consistency (`Art. 51(1)`), and mandatory outside-salary evidence
    when positive PFA profit lies strictly below `6 * MW` (`Art. 174(6)-(7)`), then certifies
    PFA net kept (exact and `Art. 66`), Micro-SRL net kept, exact difference, turnover cap
    eligibility, counterfactual status, winner, and `AnnualReturn` D212 total owed while preserving
    D212 `.ask` (rounding tie) and `.blocked` verdicts cleanly. -/
def evalPfaVsMicro (facts : PfaVsMicroFacts) : Verdict PfaVsMicroResult :=
  Core.Verdict.bind (RoFiscal.Calculations.CompanyPayout.evalPayoutYearCoverage facts.taxYear facts.taxYear) fun ceilingEur =>
    let publishedRateConflict : Bool :=
      match RoFiscal.Calculations.CompanyPayout.evalPreviousYearEndEurRon4 facts.taxYear none,
            facts.givenPreviousYearEndEurRon4 with
      | .value publishedRate, some suppliedRate => suppliedRate != publishedRate
      | _, _ => false
    if publishedRateConflict then
      .blocked (.conflict 520501 520502)
    else
      Core.Verdict.bind
        (RoFiscal.Calculations.CompanyPayout.evalPreviousYearEndEurRon4 facts.taxYear facts.givenPreviousYearEndEurRon4)
        fun eurRon4 =>
          Core.Verdict.bind (RoFiscal.Calculations.CompanyPayout.evalDividendYearMinimumWageBani facts.taxYear)
            fun statutoryMinimumWage =>
              let wageConflict : Bool :=
                match facts.givenJanuaryWageBani with
                | some suppliedWage => suppliedWage != statutoryMinimumWage
                | none => false
              if wageConflict then
                .blocked (.outOfScope RoFiscal.Calculations.CompanyPayout.scopeIdInvalidMinimumWage)
              else if !RoFiscal.Calculations.CompanyPayout.hasMicroHigherRateTier facts.taxYear &&
                  (facts.microTransitionalHasListedCaen.isSome ||
                   facts.microTransitionalQuarterlyRevenuesBani.isSome ||
                   facts.microTransitionalQuarterlyListedCaen.isSome) then
                .blocked (.conflict 5101 5101)
              else if facts.microTransitionalHasListedCaen.isSome &&
                  facts.microTransitionalQuarterlyListedCaen.isSome then
                .blocked (.conflict 5101 5102)
              else
                let minimumWageInt : Bani := (statutoryMinimumWage : Int)
                let revInt : Bani := (facts.annualRevenueBani : Int)
                let expInt : Bani := (facts.annualExpensesBani : Int)
                let profit : Bani := revInt - expInt
                if facts.outsideSalaryBani.isNone && 0 < profit && profit < 6 * minimumWageInt then
                  .blocked (.missing [.inputFact "facts_outside_salary_lei" []])
                else
                  Core.Verdict.bind
                    (remapPfaVsMicroTaxBlocker facts <|
                      RoFiscal.Calculations.CompanyPayout.evalMicroTurnoverTax
                        (RoFiscal.Calculations.CompanyPayout.microHigherRateTier facts.taxYear eurRon4)
                        facts.annualRevenueBani
                        facts.microTransitionalHasListedCaen
                        facts.microTransitionalQuarterlyRevenuesBani
                        facts.microTransitionalQuarterlyListedCaen) fun microTax =>
                    let salaryWaivesOpt : Option Bool :=
                      facts.outsideSalaryBani.map fun sal => pfaFloorExempt minimumWageInt (sal : Int)
                    let floorExempt : Bool := salaryWaivesOpt.getD false
                    let pfaExact : Rat := pfaNetKeptExact facts.taxYear minimumWageInt profit floorExempt
                    let pfaArt66 : Bani := pfaNetKeptArt66 facts.taxYear minimumWageInt profit floorExempt
                    let microExact : Rat := microSrlNetFromTax facts.taxYear minimumWageInt revInt expInt microTax
                    let diffExact : Rat := pfaExact - microExact
                    let capBani : Nat := RoFiscal.Calculations.CompanyPayout.eurToBani ceilingEur eurRon4
                    let eligibleCap : Bool := decide (facts.annualRevenueBani ≤ capBani)
                    let status : ComparisonStatus :=
                      if eligibleCap then .comparable else .counterfactualOnlyMicroIneligible
                    let winnerOpt : Option RegimeWinnerKind :=
                      if eligibleCap then some (regimeWinnerForDiff diffExact) else none
                    let d212Verdict :=
                      RoFiscal.Calculations.AnnualReturn.evalAnnualReturn facts.taxYear
                        { jan1Bani := statutoryMinimumWage, midYearBani := none }
                        { pfaGrossBani := facts.annualRevenueBani
                          pfaDeductibleBani := facts.annualExpensesBani
                          salaryBani := facts.outsideSalaryBani.getD 0 }
                    d212Verdict.map fun d212Res => {
                      taxYear := facts.taxYear
                      minimumWageJan1Bani := statutoryMinimumWage
                      previousYearEndEurRon4 := eurRon4
                      pfaProfitBani := profit
                      pfaSalaryWaivesCassFloor := salaryWaivesOpt
                      pfaNetKeptExactBani := pfaExact
                      pfaNetKeptArt66Bani := pfaArt66
                      microSrlNetKeptExactBani := microExact
                      differenceExactBani := diffExact
                      microEligibleTurnoverCap := eligibleCap
                      microCapBani := capBani
                      comparisonStatus := status
                      winner := winnerOpt
                      d212TotalOwedExactBani := d212Res.totalD212OwedExactBani
                      assumptions := pfaVsMicroAssumptions statutoryMinimumWage eurRon4 facts.outsideSalaryBani
                    }

/-- Winner/tie symmetry for `regimeWinnerForDiff`: positive favors PFA, negative favors Micro-SRL, zero ties. -/
theorem regime_winner_symmetry :
    regimeWinnerForDiff ((9 : Rat) / 250) = .pfa ∧
    regimeWinnerForDiff ((-9 : Rat) / 250) = .microSrl ∧
    regimeWinnerForDiff 0 = .tie := by
  decide +kernel

/-- Sanity and regression properties for `evalPfaVsMicro`: winner switch across the upper crossover,
    counterfactual status above the EUR 100,000 turnover cap, mandatory outside salary below `6 * MW`,
    salary independence at/above `6 * MW`, contradictory annual vs quarterly CAEN rejection at 67,000 lei
    in 2025, preservation of D212 `.ask .roundingScopeArt66` ties, and statutory BNR/wage conflict guards. -/
theorem pfa_vs_micro_winner_and_guards :
    (match evalPfaVsMicro { taxYear := 2026, annualRevenueBani := 36009539, annualExpensesBani := 0 } with
     | .value r =>
         r.winner == some .microSrl && r.comparisonStatus == .comparable &&
         r.differenceExactBani == (-81 : Rat) / 2500 && r.pfaSalaryWaivesCassFloor == none &&
         r.assumptions.length == 8 &&
         r.assumptions.any (fun a => a.key == "pfa_vs_micro_outside_salary_immaterial_at_profit_level")
     | _ => false) = true ∧
    (match evalPfaVsMicro { taxYear := 2026, annualRevenueBani := 36009540, annualExpensesBani := 0 } with
     | .value r =>
         r.winner == some .pfa && r.comparisonStatus == .comparable &&
         r.differenceExactBani == (9 : Rat) / 250 && r.d212TotalOwedExactBani == 8412400
     | _ => false) = true ∧
    (match evalPfaVsMicro { taxYear := 2026, annualRevenueBani := 50985001, annualExpensesBani := 0 } with
     | .value r =>
         !r.microEligibleTurnoverCap && r.comparisonStatus == .counterfactualOnlyMicroIneligible &&
         r.winner == none
     | _ => false) = true ∧
    (match evalPfaVsMicro { taxYear := 2026, annualRevenueBani := 2505000, annualExpensesBani := 0 } with
     | .ask .roundingScopeArt66 (.value rArt66) (.value rHalfUp) =>
         rArt66.d212TotalOwedExactBani == 475900 && rHalfUp.d212TotalOwedExactBani == 476000
     | _ => false) = true ∧
    evalPfaVsMicro {
      taxYear := 2025
      annualRevenueBani := 6700000
      annualExpensesBani := 0
      microTransitionalHasListedCaen := some false
      microTransitionalQuarterlyRevenuesBani := some (1675000, 1675000, 1675000, 1675000)
      microTransitionalQuarterlyListedCaen := some (true, true, true, true)
    } = .blocked (.conflict 5101 5102) ∧
    evalPfaVsMicro { taxYear := 2026, annualRevenueBani := 2000000, annualExpensesBani := 0 } =
      .blocked (.missing [.inputFact "facts_outside_salary_lei" []]) ∧
    evalPfaVsMicro { taxYear := 2026, annualRevenueBani := 10000000, annualExpensesBani := 0, givenPreviousYearEndEurRon4 := some 50000 } =
      .blocked (.conflict 520501 520502) ∧
    evalPfaVsMicro { taxYear := 2026, annualRevenueBani := 10000000, annualExpensesBani := 0, givenJanuaryWageBani := some 432500 } =
      .blocked (.outOfScope RoFiscal.Calculations.CompanyPayout.scopeIdInvalidMinimumWage) ∧
    evalPfaVsMicro {
      taxYear := 2025, annualRevenueBani := 40000000, annualExpensesBani := 0
      microTransitionalHasListedCaen := some false
    } = .blocked (.missing [
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_second_lei" []
    ]) ∧
    evalPfaVsMicro {
      taxYear := 2025, annualRevenueBani := 10000000, annualExpensesBani := 0
      microTransitionalQuarterlyListedCaen := some (true, false, false, false)
    } = .blocked (.missing [
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_second_lei" []
    ]) ∧
    (match evalPfaVsMicro {
        taxYear := 2026, annualRevenueBani := 2000000, annualExpensesBani := 0
        outsideSalaryBani := some 123456 } with
     | .value r =>
         r.assumptions.any fun a =>
           a.key == "pfa_vs_micro_outside_salary_affects_pfa_cass_floor_only" &&
           a.value == some "1234.56"
     | _ => false) = true ∧
    (match evalPfaVsMicro {
        taxYear := 2026, annualRevenueBani := 2000000, annualExpensesBani := 0
        outsideSalaryBani := some 123405 } with
     | .value r =>
         r.assumptions.any fun a =>
           a.key == "pfa_vs_micro_outside_salary_affects_pfa_cass_floor_only" &&
           a.value == some "1234.05"
     | _ => false) = true := by
  decide +kernel

end RoFiscal.Calculations.PfaOrMicro
