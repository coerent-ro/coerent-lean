-- ABOUTME: Cross-check proofs for CompanyPayout against Examples.Anaf historical pins and Z3Witnesses crossover points.
-- ABOUTME: Keeps CompanyPayout free of oracle and witness imports while preserving theorem FQNs under RoFiscal.Calculations.CompanyPayout.

import RoFiscal.Calculations.CompanyPayout
import RoFiscal.Examples.Anaf
import RoFiscal.Findings.Z3Witnesses

namespace RoFiscal.Calculations.CompanyPayout

open RoFiscal.Core
open RoFiscal.Corpus.BatchAProvenance
open RoFiscal.Corpus.BatchBProvenance

/-- Helper: extract `.value` check for forward company payout into a decidable `Bool`. -/
private def checkBudgetValue (inp : CompanyPayoutBudgetFacts) (p : CompanyPayoutComparison → Bool) : Bool :=
  match evalCompanyPayoutBudget inp with
  | .value res => p res
  | _ => false

/-- Helper: construct a clean baseline 2026 forward input for cross-check theorems. -/
private def mkCleanBudget (rev exp : Nat) : CompanyPayoutBudgetFacts := {
  taxYear := 2026
  dividendDistributionYear := 2026
  annualRevenueBani := rev
  annualDeductibleExpensesBani := exp
  minimumWageJan1Bani := 405000
  otherBucketBIncomeBani := 0
  hasQualifyingSalaryAtLeast6MinimumWage := false
  isPensioner := false
  hasArt174_7OtherExemption := false
  linkedEnterpriseRevenueBani := 0
  eligibleBonus3Pct := false
  micro2025HasListedCaen := none
  micro2025QuarterlyRevenuesBani := none
  micro2025QuarterlyListedCaen := none
  microUseEmploymentContractInsteadOfMandate := false
  salarySliceEligible := true
  workingDaysPerMonth := 20
  monthlyFringeBenefitsBani := 0
  mealVouchersMonthlyBani := 0
  reinvestedProfitBani := 0
  legalReserveAttributableBani := 0
  sponsorshipBani := 0
  accountingTurnoverBani := none
  sponsorshipNgoRegistered := none
}

/-- Theorem 4: Companion Batch A acts (7), Batch B meal-voucher acts (5), 2025 historical regime pins
    (`Arts. 47, 51, 97, 170` from `RoFiscal.Examples.Anaf.historicalAmendmentPins`), BNR 2025 XML closing
    rate (`5.0985`), and the 2026 employment baselines. -/
theorem companyPayout_gold_companion_acts_pinned :
    (findBatchAActPin "hg_1506_2024").isSome = true ∧
    (findBatchAActPin "hg_146_2026").isSome = true ∧
    (findBatchAActPin "oug_156_2024").isSome = true ∧
    (findBatchAActPin "legea_141_2025").isSome = true ∧
    (findBatchAActPin "oug_89_2025").isSome = true ∧
    (findBatchAActPin "oug_8_2026").isSome = true ∧
    (findBatchAActPin "legea_239_2025").isSome = true ∧
    (findBatchBActPin "legea_165_2018").isSome = true ∧
    (findBatchBActPin "omf_4679_2024").isSome = true ∧
    (findBatchBActPin "omf_484_280_2025").isSome = true ∧
    (findBatchBActPin "legea_201_2025").isSome = true ∧
    (findBatchBActPin "omf_1254_1188_2026").isSome = true ∧
    ([4700, 5100, 9700, 17000].all fun a =>
      (RoFiscal.Examples.Anaf.historicalAmendmentPins.find? (fun p => p.art == a)).isSome) = true ∧
    (findFxFeedPin "bnr_2025_annual_eur_xml").map (·.rateRon4) = some bnrPriorYearEndEurRon4 ∧
    (computeMandatoryMandateAnnual 2026 405000).grossBani = 5025000 ∧
    (computeMandatoryMandateAnnual 2026 405000).employerCostRat = (10276125 : Rat) / 2 ∧
    (computeMandatoryMandateAnnual 2026 405000).ownerNetRat = 2939625 ∧
    (computeMandatoryEmploymentContractAnnual 2026 405000 true).employerCostRat = (10262625 : Rat) / 2 ∧
    (computeMandatoryEmploymentContractAnnual 2026 405000 true).ownerNetRat = 3164625 := by
  decide +kernel

/-- Theorem 11 (Independent Numeric Expectations & Cross-Consistency with `Z3Witnesses.lean`):
    At ALL 7 Z3-certified 2026 PFA-vs-Micro crossover points (`51,899.63`, `97,199.99`, `97,200.00`,
    `110,341.17`, `360,095.39`, `360,095.40` lei, and the expense-ratio flip at `110,341.17 / 13,141.18`),
    `evalCompanyPayoutBudget` matches BOTH explicit independent exact rational expectations AND
    `Z3Witnesses.pfaNetKeptExact` / `Z3Witnesses.microSrlNetKeptExact` using signed `(rev : Int) - (exp : Int)`
    profit arithmetic (no `Nat` subtraction truncation). Also checks corporate mandate-deficit and
    signed operating-loss expectations directly. -/
theorem cross_consistency_with_z3witnesses_360095 :
    let checkPt (rev exp : Nat) (expectedPfa expectedMicro : Rat)
        (expectedBest : PayoutRouteId) (pfaBeatsMicro : Bool) : Bool :=
      checkBudgetValue (mkCleanBudget rev exp) fun res =>
        (res.pfa.netInPocketRat == expectedPfa) &&
        (res.microSrl.netInPocketRat == expectedMicro) &&
        (res.pfa.netInPocketRat == RoFiscal.Findings.Z3Witnesses.pfaNetKeptExact 405000 ((rev : Int) - (exp : Int))) &&
        (res.microSrl.netInPocketRat == RoFiscal.Findings.Z3Witnesses.microSrlNetKeptExact 405000 rev exp) &&
        (decide (res.microSrl.netInPocketRat < res.pfa.netInPocketRat) == pfaBeatsMicro) &&
        (res.bestRoute == expectedBest)
    checkPt 5189963 0 ((311037003 : Rat) / 100) ((7349064327 : Rat) / 2500) .profitSrl true = true ∧
    checkPt 9719999 0 ((677969919 : Rat) / 100) ((16159509171 : Rat) / 2500) .pfa true = true ∧
    checkPt 9720000 0 (5686200 : Rat) ((12927609 : Rat) / 2) .microSrl false = true ∧
    checkPt 11034117 0 ((675063477 : Rat) / 100) ((18891560493 : Rat) / 2500) .microSrl false = true ∧
    checkPt 36009539 0 ((275971851 : Rat) / 10) ((68992962831 : Rat) / 2500) .microSrl false = true ∧
    checkPt 36009540 0 (27597186 : Rat) ((6899296491 : Rat) / 250) .pfa true = true ∧
    checkPt 11034117 1314118 ((677969919 : Rat) / 100) ((16131912693 : Rat) / 2500) .pfa true = true ∧
    -- Mandate deficit (`rev = 10,000` lei, `exp = 0`): no negative dividend-tax refund
    checkBudgetValue (mkCleanBudget 1000000 0) (fun res =>
      (res.microSrl.eligible == false) &&
      (res.microSrl.netInPocketRat == (-2416875 : Rat) / 2) &&
      (res.microSrl.netInPocketRat == RoFiscal.Findings.Z3Witnesses.microSrlNetKeptExact 405000 1000000 0)) = true ∧
    -- Operating loss (`rev = 10,000` lei, `exp = 20,000` lei): signed profit `-1,000,000` without `Nat` truncation
    RoFiscal.Findings.Z3Witnesses.pfaNetKeptExact 405000 ((1000000 : Int) - (2000000 : Int)) = -1000000 ∧
    RoFiscal.Findings.Z3Witnesses.microSrlNetKeptExact 405000 1000000 2000000 = (-6416875 : Rat) / 2 ∧
    checkBudgetValue (mkCleanBudget 1000000 2000000) (fun res =>
      (res.pfa.netInPocketRat == 0) &&
      (res.microSrl.eligible == false) &&
      (res.microSrl.netInPocketRat == (-4416875 : Rat) / 2)) = true := by
  decide +kernel

end RoFiscal.Calculations.CompanyPayout
