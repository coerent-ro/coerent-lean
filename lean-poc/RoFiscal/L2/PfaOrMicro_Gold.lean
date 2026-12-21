-- ABOUTME: Dated PFA vs Micro-SRL extraction comparison built on shared CompanyPayout and article owner calculations.
-- ABOUTME: Preserves signed fiscal losses explicitly, never crediting a dividend tax refund on corporate deficits.

import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.L2.CompanyPayout_Gold
import RoFiscal.L2.Art135_150_Cas_Gold
import RoFiscal.L2.Art153_183_Cass_Gold
import RoFiscal.L2.Art46s1_57_Micro_Gold
import RoFiscal.L2.Art94_97_Gold
import RoFiscal.L2.Art58_72s1_Gold
import RoFiscal.L2.D212_Gold

namespace RoFiscal.L2.PfaOrMicro_Gold

open RoFiscal.Core

/-- Art. 174(7)(a) salary floor waiver for PFA CASS: gross salary at least `6 * mwJan1Bani`.
    Delegates to `CompanyPayout_Gold.isPfaFloorExempt` with zero other Bucket B income and no other waiver. -/
def pfaFloorExempt (mwJan1Bani salaryBani : Bani) : Bool :=
  CompanyPayout_Gold.isPfaFloorExempt mwJan1Bani.toNat 0 (decide (6 * mwJan1Bani ≤ salaryBani)) false false

/-- Exact rational PFA net cash kept (in bani) for a dated fiscal year under `Art. 64(1)`, `Art. 68`,
    `Art. 118(2)(b)`, `Art. 138(a)`, `Art. 148(2)`, `Art. 156`, `Art. 170(1)`, `Art. 174(6)-(7)`.
    Built on `CompanyPayout_Gold.evalPfaExactRat` while preserving signed losses explicitly (`profit ≤ 0`
    keeps the signed cash outflow with zero tax and contribution due). -/
def pfaNetKeptExact (year : Nat) (mw : Bani) (profit : Bani) (floorExempt : Bool := false) : Rat :=
  let breakdown := CompanyPayout_Gold.evalPfaExactRat year mw.toNat floorExempt false false (profit : Rat)
  (profit : Rat) - breakdown.totalTaxRat

/-- Exact-Rat intermediate deductions with `Art. 66` whole-leu half-down rounding on CASS and income tax
    for PFA net cash kept (in bani), preserving the `Art. 118(2)(b)` non-deductible `Art. 174(6)` 6-MW
    floor top-up and signed fiscal losses (`profit ≤ 0`). -/
def pfaNetKeptArt66 (year : Nat) (mw : Bani) (profit : Bani) (floorExempt : Bool := false) : Int :=
  if profit ≤ 0 then profit
  else
    let breakdown := CompanyPayout_Gold.evalPfaExactRat year mw.toNat floorExempt false false (profit : Rat)
    let casB : Int := Art135_150_Cas_Gold.minDueBani mw profit
    let cassRounded : Int := roundArt66HalfDownRat breakdown.cassPaidRat
    let ivRounded : Int := roundArt66HalfDownRat breakdown.pitRat
    profit - (casB + cassRounded + ivRounded)

/-- Exact rational Micro-SRL + dividend extraction net cash kept (in bani) for a dated fiscal year with
    an owner-administrator mandate (`Art. 51(4)(b)`), dated turnover tax (`Art. 51(1)`), dated dividend
    withholding (`Art. 97(7)`), and Bucket B dividend CASS (`Art. 170(2)-(4)`).
    Preserves signed operating and corporate losses explicitly (`(rev : Rat) - (exp : Rat)` without
    clamping negative surplus to zero) and never credits a dividend tax refund when `grossDiv ≤ 0`. -/
def microSrlNetKeptExact (year : Nat) (mw : Bani) (rev exp : Bani) : Rat :=
  let mandate := CompanyPayout_Gold.computeMicroMandatoryEmployment year mw.toNat false false
  let eurRon4 : Nat :=
    match CompanyPayout_Gold.evalPreviousYearEndEurRon4 year none with
    | .value r => r
    | _ => 0
  let microTax : Rat :=
    match CompanyPayout_Gold.resolveMicroTurnoverTax
        (CompanyPayout_Gold.microHigherRateTier year eurRon4) rev.toNat none none none with
    | .value t => t
    | _ => (rev : Rat) / 100
  let grossDiv : Rat := (rev : Rat) - (exp : Rat) - mandate.employerCostRat - microTax
  let netDiv : Rat :=
    if grossDiv ≤ 0 then grossDiv else grossDiv * CompanyPayout_Gold.dividendKeepFactor year
  let divCass : Rat := CompanyPayout_Gold.bucketBCassExact mw.toNat netDiv
  mandate.ownerNetRat + netDiv - divCass

/-- Dated microenterprise turnover ceiling in bani (`Art. 47(1)(c)`), read from the dated ceiling and
    previous-year-end BNR EUR/RON schedules via `CompanyPayout_Gold`. -/
def evalMicroCapBani (year : Nat) (givenRon4 : Option Nat := none) : Verdict Nat :=
  Core.Verdict.bind (CompanyPayout_Gold.evalPayoutYearCoverage year year) fun ceilingEur =>
    Core.Verdict.bind (CompanyPayout_Gold.evalPreviousYearEndEurRon4 year givenRon4) fun ron4 =>
      .value (CompanyPayout_Gold.eurToBani ceilingEur ron4)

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

/-- Dated 2026 microenterprise ceiling (`509,850.00` lei at BNR `5.0985`) agrees with `Art46s1_57_Micro_Gold`
    at the exact `509,850.00` / `509,850.01` boundary. -/
theorem micro_ceiling_boundary_and_owner_agreement :
    evalMicroCapBani 2026 none = .value 50985000 ∧
    Art46s1_57_Micro_Gold.eligible47c 50985000 50985 = true ∧
    Art46s1_57_Micro_Gold.eligible47c 50985001 50985 = false ∧
    Art46s1_57_Micro_Gold.exits52 50985000 50985 = false ∧
    Art46s1_57_Micro_Gold.exits52 50985001 50985 = true := by
  decide +kernel

/-- Consistency with article owners (`Art135_150_Cas_Gold`, `Art153_183_Cass_Gold`, `Art94_97_Gold`,
    `Art58_72s1_Gold`) and `D212_Gold.evalD212Gold` on loss, salary floor cutover, and crossover points. -/
theorem pfa_or_micro_agrees_with_owners_and_d212 :
    let mw : Bani := 405000
    let sched : D212_Gold.GoldMinWageSchedule := { jan1Bani := 405000, midYearBani := none }
    let d212Owed (rev exp sal : Nat) : Option Rat :=
      match D212_Gold.evalD212Gold 2026 sched { pfaGrossBani := rev, pfaDeductibleBani := exp, salaryBani := sal } with
      | .value r => some r.totalD212OwedExactBani
      | _ => none
    Art135_150_Cas_Gold.minDueBani mw 4860000 = 1215000 ∧
    Art153_183_Cass_Gold.pfaBase mw 2000000 false = 2430000 ∧
    Art153_183_Cass_Gold.pfaBase mw 2000000 true = 2000000 ∧
    Art94_97_Gold.dividendNetExactRat 2026 2892858 =
      .value ((2892858 : Rat) * CompanyPayout_Gold.dividendKeepFactor 2026) ∧
    Art153_183_Cass_Gold.cassInvestmentDueExactRat 405000 2026 2892858 =
      .value (CompanyPayout_Gold.bucketBCassExact 405000 ((2892858 : Rat) * CompanyPayout_Gold.dividendKeepFactor 2026)) ∧
    Art58_72s1_Gold.incomeTaxRate.toRat = (1 : Rat) / 10 ∧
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

end RoFiscal.L2.PfaOrMicro_Gold
