-- ABOUTME: Cross-check proofs for CompanyPayout_Gold against Oracles.ANAF historical pins and Z3Witnesses crossover points.
-- ABOUTME: Keeps CompanyPayout_Gold free of oracle and witness imports while preserving theorem FQNs under RoFiscal.L2.CompanyPayout_Gold.

import RoFiscal.L2.CompanyPayout_Gold
import RoFiscal.Oracles.ANAF
import RoFiscal.L2.Z3Witnesses

namespace RoFiscal.L2.CompanyPayout_Gold

open RoFiscal.Core
open RoFiscal.BatchA.Provenance
open RoFiscal.BatchB.Provenance

/-- Helper: extract `.value` check for forward company payout into a decidable `Bool`. -/
private def checkBudgetValue (inp : CompanyPayoutBudgetInput) (p : CompanyPayoutComparison → Bool) : Bool :=
  match evalCompanyPayoutBudget inp with
  | .value res => p res
  | _ => false

/-- Helper: construct a clean baseline 2026 forward input for cross-check theorems. -/
private def mkCleanBudget2026 (rev exp : Nat) : CompanyPayoutBudgetInput := {
  taxYear := 2026
  dividendDistributionYear := 2026
  annualRevenueBani := rev
  annualDeductibleExpensesBani := exp
  minWageJan1Bani := 405000
  otherBucketBIncomeBani := 0
  hasQualifyingSalaryAtLeast6Mw := false
  isPensioner := false
  hasArt174_7OtherExemption := false
  linkedEnterpriseRevenueBani := 0
  eligibleBonus3Pct := false
  micro2025HasListedCaen := none
  micro2025QuarterlyRevenuesBani := none
  micro2025QuarterlyListedCaen := none
  microUseCimInsteadOfMandate := false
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
    (`Arts. 47, 51, 97, 170` from `RoFiscal.Oracles.ANAF.historical2025vs2026Pins`), BNR 2025 XML closing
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
      (RoFiscal.Oracles.ANAF.historical2025vs2026Pins.find? (fun p => p.art == a)).isSome) = true ∧
    (findFxFeedPin "bnr_2025_annual_eur_xml").map (·.rateRon4) = some bnr2025CloseEurRon4 ∧
    (computeMandatoryMandateAnnual 2026 405000).grossBani = 5025000 ∧
    (computeMandatoryMandateAnnual 2026 405000).employerCostRat = (10276125 : Rat) / 2 ∧
    (computeMandatoryMandateAnnual 2026 405000).ownerNetRat = 2939625 ∧
    (computeMandatoryCimAnnual 2026 405000 true).employerCostRat = (10262625 : Rat) / 2 ∧
    (computeMandatoryCimAnnual 2026 405000 true).ownerNetRat = 3164625 := by
  decide +kernel

/-- Theorem 11 (Exact Cross-Consistency with `Z3Witnesses.lean`!):
    At ALL 7 Z3-certified 2026 PFA-vs-Micro crossover points (`51,899.63`, `97,199.99`, `97,200.00`,
    `110,341.17`, `360,095.39`, `360,095.40` lei, and the expense-ratio flip at `110,341.17 / 13,141.18`),
    `evalCompanyPayoutBudget` matches `Z3Witnesses.pfaNetKeptExact2026` and `Z3Witnesses.microSrlNetKeptExact2026`
    BIT-FOR-BIT with ZERO discrepancy! -/
theorem cross_consistency_with_z3witnesses_360095 :
    let checkPt (rev exp : Nat) (expectedBest : PayoutRouteId) (pfaBeatsMicro : Bool) : Bool :=
      checkBudgetValue (mkCleanBudget2026 rev exp) fun res =>
        (res.pfa.netInPocketRat == RoFiscal.L2.Z3Witnesses.pfaNetKeptExact2026 405000 ((rev - exp : Nat) : Int)) &&
        (res.microSrl.netInPocketRat == RoFiscal.L2.Z3Witnesses.microSrlNetKeptExact2026 405000 rev exp) &&
        (decide (res.microSrl.netInPocketRat < res.pfa.netInPocketRat) == pfaBeatsMicro) &&
        (res.bestRoute == expectedBest)
    checkPt 5189963 0 .profitSrl true = true ∧
    checkPt 9719999 0 .pfa true = true ∧
    checkPt 9720000 0 .microSrl false = true ∧
    checkPt 11034117 0 .microSrl false = true ∧
    checkPt 36009539 0 .microSrl false = true ∧
    checkPt 36009540 0 .pfa true = true ∧
    checkPt 11034117 1314118 .pfa true = true := by
  decide +kernel

end RoFiscal.L2.CompanyPayout_Gold
