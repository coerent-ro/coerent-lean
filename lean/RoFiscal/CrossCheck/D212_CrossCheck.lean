-- ABOUTME: Cross-check adapters and agreement proofs comparing AnnualReturn against independent specs D212_SpecA and D212_SpecB.
-- ABOUTME: Keeps AnnualReturn free of independent-spec imports while preserving exact theorem names under namespace RoFiscal.Calculations.AnnualReturn.

import RoFiscal.Calculations.AnnualReturn
import RoFiscal.CrossCheck.D212_SpecA
import RoFiscal.CrossCheck.D212_SpecB

namespace RoFiscal.Calculations.AnnualReturn

open RoFiscal.Core

/-! ## 4. Regression Proofs Fixing All 5 Audited Statutory Bugs (`decide +kernel`) -/

/-- **Bug 1 Fix (SpecA)**: Non-salaried taxpayer with `60,000 RON` PFA + `40,000 RON` IP.
    Under `Art. 148(3)` & `Art. 118(2^2)`:
    - Gold cumulates `60,000 + 40,000 = 100,000 >= 24 MW (97,200)` -> `casBase = 97,200 RON`, `cas = 24,300 RON`,
      pro-rated deductible CAS `24,300 * 60/100 = 14,580 RON`, taxable `39,420 RON`, tax `3,942 RON`.
    - SpecA omitted IP-CAS cumulation and gave `casBase = 48,600 RON`, `cas = 12,150 RON`. -/
theorem bug1_nonsalaried_pfa_plus_ip_cas :
    let inp : AnnualReturnFacts :=
      { pfaGrossBani := 10000000
        pfaDeductibleBani := 4000000
        ipNetBani := 4000000 }
    let vGold := evalAnnualReturn 2026 d212MinimumWage4050 inp
    let aSpecA := RoFiscal.CrossCheck.D212_SpecA.evalBucketAWithRounding .y2026 405000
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
theorem bug2_div_distributed_2025_paid_2026 :
    let inp : AnnualReturnFacts :=
      { dividends :=
          [{ grossBani := 2800000
             distributedYear := 2025
             paidInIncomeYear := some true
             explicitWithheldBani := none }] }
    let vGold := evalAnnualReturn 2026 d212MinimumWage4050 inp
    let bSpecA := RoFiscal.CrossCheck.D212_SpecA.evalBucketB .y2026 405000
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
theorem bug3_pensioner_art150_1_cas_zero :
    let inp : AnnualReturnFacts :=
      { pfaGrossBani := 6000000
        pensionBani := 3000000
        pensionStartMonth := some 1 }
    let vGold := evalAnnualReturn 2026 d212MinimumWage4050 inp
    let rOpus := RoFiscal.CrossCheck.D212_SpecB.engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050
      { RoFiscal.CrossCheck.D212_SpecB.pfa (RoFiscal.CrossCheck.D212_SpecB.lei 60000) with
        pension := RoFiscal.CrossCheck.D212_SpecB.lei 30000 }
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
theorem bug4_salaried_ip_art150_2_cas_exempt :
    let inp : AnnualReturnFacts :=
      { pfaGrossBani := 4000000
        salaryBani := 3000000
        ipNetBani := 2000000 }
    let vGold := evalAnnualReturn 2026 d212MinimumWage4050 inp
    let rOpus := RoFiscal.CrossCheck.D212_SpecB.engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050
      { RoFiscal.CrossCheck.D212_SpecB.pfa (RoFiscal.CrossCheck.D212_SpecB.lei 40000) with
        salary := RoFiscal.CrossCheck.D212_SpecB.lei 30000
        chItems := [RoFiscal.CrossCheck.D212_SpecB.item .intellectualProperty (RoFiscal.CrossCheck.D212_SpecB.lei 20000)] }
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
theorem bug5_loss_plus_ip_zero_tax :
    let inp : AnnualReturnFacts :=
      { pfaGrossBani := 0
        pfaDeductibleBani := 1000000
        ipNetBani := 5000000 }
    let vGold := evalAnnualReturn 2026 d212MinimumWage4050 inp
    let rOpus := RoFiscal.CrossCheck.D212_SpecB.engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050
      { RoFiscal.CrossCheck.D212_SpecB.pfa (RoFiscal.CrossCheck.D212_SpecB.lei 0) with
        pfaDeductible := RoFiscal.CrossCheck.D212_SpecB.lei 10000
        chItems := [RoFiscal.CrossCheck.D212_SpecB.item .intellectualProperty (RoFiscal.CrossCheck.D212_SpecB.lei 50000)] }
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

/-! ## 7. Universal Bridge Theorem: Gold Agrees with Both SpecA & Opus on Shared Clean Domain -/

/-- Shared clean domain input where NONE of the 5 divergent statutory bugs fire:
    - non-pensioner (`pensionBani = 0`, `casExempt = false` — outside Opus Bug 3);
    - zero IP income (`ipNetBani = 0` — outside SpecA Bug 1, Opus Bug 4, and Opus Bug 5);
    - whole-leu dividends distributed in the SAME year as the income year (`distributedYear = y.toNat` — outside SpecA Bug 2);
    - no FX loan interest blocker, no disputed expense, known dividend payment status. -/
structure SharedCleanFacts where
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

def TaxYear.toSpecA : TaxYear → RoFiscal.CrossCheck.D212_SpecA.TaxYearRule
  | .y2025 => .y2025
  | .y2026 => .y2026

def TaxYear.toSpecB : TaxYear → RoFiscal.CrossCheck.D212_SpecB.IncomeYear
  | .y2025 => .y2025
  | .y2026 => .y2026

def SharedCleanFacts.toD212Input (y : TaxYear) (s : SharedCleanFacts) : AnnualReturnFacts :=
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

def SharedCleanFacts.toSpecAPfa (minimumWage : RoFiscal.CrossCheck.D212_SpecB.MinimumWage)
    (s : SharedCleanFacts) : RoFiscal.CrossCheck.D212_SpecA.PfaYearFacts :=
  { grossRevenueBani := s.grossBani
    deductibleExpensesBani := s.deductibleBani
    priorLossCarryforwardBani := s.priorLossBani
    floorExemptions :=
      { salaryAtLeast6MinimumWage := decide (minimumWage.times 6 ≤ (s.salaryBani : Int))
        pensionIncome := false
        optedArt180PriorYear := s.exemptPrevYear }
    casExemptOwnSystemOrPensioner := false
    voluntaryCasElection := s.casElectedBani.isSome
    chosenCasBaseBani := s.casElectedBani }

def SharedCleanFacts.toSpecAGroupCH (s : SharedCleanFacts) : RoFiscal.CrossCheck.D212_SpecA.GroupCHFacts :=
  { associationsNetBani := s.associationsBani
    rentsNetBani := s.rentsBani
    dividendsPaidGrossBani := s.dividendsPaidGrossLei * 100
    dividendsDistributedUnpaidGrossBani := s.dividendsUnpaidGrossLei * 100
    otherInvestmentsNetBani := s.otherInvestmentsBani
    agricultureNetBani := s.agricultureBani
    otherSourcesBani := s.otherSourcesBani
    exemptArt93_105Bani := s.exemptArt93_105Bani }

def sharedDivWithheldBani (y : TaxYear) (grossLei : Nat) : Nat :=
  match y with
  | .y2025 => grossLei * 10
  | .y2026 => grossLei * 16

def SharedCleanFacts.toSpecBInput (y : TaxYear)
    (s : SharedCleanFacts) : RoFiscal.CrossCheck.D212_SpecB.D212Facts :=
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
    roundArt66HalfDownRat q = RoFiscal.CrossCheck.D212_SpecB.art66 q := by
  simp only [roundArt66HalfDownRat, roundArt66HalfDownPosRat, hq0, ↓reduceIte,
             RoFiscal.CrossCheck.D212_SpecB.art66]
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

private theorem bridge_minimum_wage_times (mw : RoFiscal.CrossCheck.D212_SpecB.MinimumWage) (k : Nat) :
    mw.times k = ((k * (mw.lei * 100) : Nat) : Int) := by
  simp only [RoFiscal.CrossCheck.D212_SpecB.MinimumWage.times, Int.natCast_mul]
  have h100 : ((100 : Nat) : Int) = 100 := rfl
  rw [h100, Int.mul_assoc]

private theorem bridge_extract_leaf (y : TaxYear) (mw : Nat) (inp : AnnualReturnFacts) :
    extractArt66Branch (evalLeaf y mw inp 0) = some (evalD212Core y mw inp 0 true) := by
  simp only [evalLeaf, Verdict.collapse]
  by_cases h : (Verdict.value (evalD212Core y mw inp 0 true) ==
                Verdict.value (evalD212Core y mw inp 0 false)) = true
  · simp [h, extractArt66Branch]
  · simp [h, extractArt66Branch]

private theorem ratMaxZero_nonneg (q : Rat) : 0 ≤ ratMaxZero q :=
  RatUtil.clampNonneg_nonneg q

private theorem computeCasBaseProrated_12 (mw : Nat) (casCumul : Int) (casElected : Option Nat) :
    computeCasBaseProrated mw casCumul 12 casElected =
    computeD212CasBase mw casCumul false casElected := rfl

private theorem ratMaxZero_of_nonneg {q : Rat} (h : 0 ≤ q) : ratMaxZero q = q :=
  RatUtil.clampNonneg_of_nonneg h

private theorem ratMaxZero_capped_deductions_eq (recalc dedCas dedCass : Rat)
    (hrecalc : 0 ≤ recalc) (hcass : 0 ≤ dedCass) :
    let cap := ratMaxZero recalc
    let c1 := ratMin dedCas cap
    let c2 := ratMin dedCass (ratMaxZero (cap - c1))
    ratMaxZero (recalc - c1 - c2) = ratMaxZero (recalc - dedCas - dedCass) := by
  dsimp only
  rw [ratMaxZero_of_nonneg hrecalc]
  simp only [ratMin, ratMaxZero, RatUtil.minRat, ← RatUtil.clampNonneg_eq_if_le]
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

private theorem bridge_eval_extract (y : TaxYear) (mw : RoFiscal.CrossCheck.D212_SpecB.MinimumWage)
    (s : SharedCleanFacts)
    (hNoStraddle : hasDividendRoundingStraddlingThreshold (mw.lei * 100) (s.toD212Input y) = false) :
    extractArt66Branch (evalAnnualReturnAtJanuaryWage y.toNat (mw.lei * 100) (s.toD212Input y)) =
      some (evalD212Core y (mw.lei * 100) (s.toD212Input y) 0 true) := by
  unfold evalAnnualReturnAtJanuaryWage
  simp only [hNoStraddle, Bool.false_eq_true, ↓reduceIte]
  cases y <;> simp [TaxYear.toNat, ruleSetForIncomeYear_sixtyWages,
                    ruleSetForIncomeYear_seventyTwoWages, Verdict.bind,
                    SharedCleanFacts.toD212Input, hasInvalidPensionStartMonth,
                    isMissingPensionStartMonth, isMissingPrePensionCasIncome,
                    hasInvalidMultiActivityPriorLoss, hasExcessiveOptionalCassPaid,
                    hasFutureDividendDistribution, hasExcessiveDividendWithholding,
                    hasUnknownDividendPayment, hasMissingInterimDividendFiscalYear,
                    hasHistoricalPreCoverageDividendMissingEvidence,
                    bridge_extract_leaf]

/-- **UNIVERSAL BRIDGE THEOREM**:
    On the shared clean domain (`SharedCleanFacts`, for ALL `y ∈ {2025, 2026}`, ALL positive
    minimum wages `mw`, and ALL taxpayer revenue/expense/loss/election/salary/Bucket-B facts whose
    unverified dividend withholding does not straddle a `6/12/24 MW` CASS threshold under Art. 66 rounding):
    `evalAnnualReturnAtJanuaryWage`'s Art. 66 result matches **BOTH** `D212_SpecA` (`evalBucketB` + `evalBucketAWithRounding`)
    **AND** `D212_SpecB` (`engine`) on EVERY single fiscal output (Bucket B cumulation,
    Bucket B CASS base & annual charge, CAS base & due, Bucket A CASS base, Art. 174(1) CASS,
    Art. 174(6) floor top-up, PFA taxable base, exact tax, and Art. 66 rounded tax)! -/
theorem agrees_with_specA_and_on_shared_domain
    (y : TaxYear) (mw : RoFiscal.CrossCheck.D212_SpecB.MinimumWage) (hmw : 0 < mw.lei)
    (s : SharedCleanFacts)
    (hNoStraddle : hasDividendRoundingStraddlingThreshold (mw.lei * 100) (s.toD212Input y) = false) :
    let mwB : Nat := mw.lei * 100
    let vGold := evalAnnualReturnAtJanuaryWage y.toNat mwB (s.toD212Input y)
    let g := evalD212Core y mwB (s.toD212Input y) 0 true
    let bA := RoFiscal.CrossCheck.D212_SpecA.evalBucketB y.toSpecA mwB s.toSpecAGroupCH
    let gWaive := decide (0 < bA.cassBaseBani ∧ 6 * mwB ≤ bA.cassBaseBani)
    let aA := RoFiscal.CrossCheck.D212_SpecA.evalBucketAWithRounding y.toSpecA mwB (s.toSpecAPfa mw) 0 gWaive true
    let rB := RoFiscal.CrossCheck.D212_SpecB.engine y.toSpecB mw (s.toSpecBInput y)
    -- `evalAnnualReturnAtJanuaryWage` evaluates cleanly to `g` on its Art. 66 branch:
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
  have hExtract : extractArt66Branch vGold = some g := bridge_eval_extract y mw s hNoStraddle
  -- 1. Bucket B cumulation: Gold = SpecA = Opus
  have hCumSpecA : g.bucketBCumulExactBani = bA.cumulatedIncomeExactBani := by
    have hIpCass0 : ipForCassArt154_1_h1 (s.toD212Input y) = 0 := by
      simp only [ipForCassArt154_1_h1, SharedCleanFacts.toD212Input]
      split <;> rfl
    cases y with
    | y2025 =>
      have hnn : (0 : Rat) ≤ ((s.dividendsPaidGrossLei * 100 : Nat) : Rat) -
          (((s.dividendsPaidGrossLei * 100 : Nat) : Int) : Rat) * (((10 : Nat) : Rat) / ((100 : Nat) : Rat)) := by
        have h0 : (0 : Rat) ≤ ((s.dividendsPaidGrossLei * 100 : Nat) : Rat) := Rat.natCast_nonneg
        rw [Rat.intCast_natCast]
        grind
      have hrmz := ratMaxZero_of_nonneg hnn
      simp only [g, bA, evalD212Core, RoFiscal.CrossCheck.D212_SpecA.evalBucketB]
      rw [hIpCass0]
      simp only [SharedCleanFacts.toD212Input, SharedCleanFacts.toSpecAGroupCH,
                 TaxYear.toSpecA, TaxYear.toNat,
                 RoFiscal.CrossCheck.D212_SpecA.dividendTaxRate, dividendRateForDistribution,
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
      simp only [g, bA, evalD212Core, RoFiscal.CrossCheck.D212_SpecA.evalBucketB]
      rw [hIpCass0]
      simp only [SharedCleanFacts.toD212Input, SharedCleanFacts.toSpecAGroupCH,
                 TaxYear.toSpecA, TaxYear.toNat,
                 RoFiscal.CrossCheck.D212_SpecA.dividendTaxRate, dividendRateForDistribution,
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
      simp only [bA, rB, RoFiscal.CrossCheck.D212_SpecA.evalBucketB, RoFiscal.CrossCheck.D212_SpecB.engine,
                 SharedCleanFacts.toSpecAGroupCH, SharedCleanFacts.toSpecBInput,
                 TaxYear.toSpecA, TaxYear.toNat, sharedDivWithheldBani,
                 RoFiscal.CrossCheck.D212_SpecA.dividendTaxRate, Rate.exactBani, Rate.toRat,
                 RoFiscal.CrossCheck.D212_SpecB.chCumulated, RoFiscal.CrossCheck.D212_SpecB.ChItem.countable,
                 List.map, List.foldl, h2018t, h2018f, Bool.false_eq_true, ↓reduceIte, hdiv]
      simp only [Rat.intCast_add, Int.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      grind
    | y2026 =>
      have h2018t : (true && decide (2018 ≤ 2026)) = true := rfl
      have h2018f : (false && decide (2018 ≤ 2026)) = false := rfl
      have hdiv : ((s.dividendsPaidGrossLei * 100 : Nat) : Int) - ((s.dividendsPaidGrossLei * 16 : Nat) : Int) =
          ((s.dividendsPaidGrossLei * 84 : Nat) : Int) := by omega
      simp only [bA, rB, RoFiscal.CrossCheck.D212_SpecA.evalBucketB, RoFiscal.CrossCheck.D212_SpecB.engine,
                 SharedCleanFacts.toSpecAGroupCH, SharedCleanFacts.toSpecBInput,
                 TaxYear.toSpecA, TaxYear.toNat, sharedDivWithheldBani,
                 RoFiscal.CrossCheck.D212_SpecA.dividendTaxRate, Rate.exactBani, Rate.toRat,
                 RoFiscal.CrossCheck.D212_SpecB.chCumulated, RoFiscal.CrossCheck.D212_SpecB.ChItem.countable,
                 List.map, List.foldl, h2018t, h2018f, Bool.false_eq_true, ↓reduceIte, hdiv]
      simp only [Rat.intCast_add, Int.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      grind
  have hCumGoldOpus : g.bucketBCumulExactBani = (rB.chIncome : Rat) :=
    hCumSpecA.trans hCumOpus
  -- 2. Bucket B CASS base & annual charge
  have hBBaseSpecA : g.bucketBCassBaseBani = bA.cassBaseBani := by
    change computeBucketBCassBase mwB g.bucketBCumulExactBani =
      RoFiscal.CrossCheck.D212_SpecA.computeGroupCHCassBase mwB bA.cumulatedIncomeExactBani
    rw [hCumSpecA]
    rfl
  have hBBaseOpus : (g.bucketBCassBaseBani : Int) = rB.chBase := by
    change (computeBucketBCassBase mwB g.bucketBCumulExactBani : Int) =
      RoFiscal.CrossCheck.D212_SpecB.chBase mw rB.chIncome
    rw [hCumGoldOpus]
    simp only [computeBucketBCassBase, RoFiscal.CrossCheck.D212_SpecB.chBase, bridge_minimum_wage_times]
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
    change d212CassRate.exactBani (g.bucketBCassBaseBani : Int) =
      RoFiscal.CrossCheck.D212_SpecA.cassRate.exactBani (bA.cassBaseBani : Int)
    rw [hBBaseSpecA]; rfl
  have hBAnnOpus : g.bucketBCassAnnualExactBani = rB.cassCH := by
    change d212CassRate.exactBani (g.bucketBCassBaseBani : Int) =
      RoFiscal.CrossCheck.D212_SpecB.cassDue rB.chBase
    rw [hBBaseOpus]
    simp only [d212CassRate, Rate.exactBani, Rate.toRat, RoFiscal.CrossCheck.D212_SpecB.cassDue]
    grind
  -- 3. CAS base & due (Gold = SpecA = Opus, with ipNet = 0 and pension = 0)
  let net : Int := (s.grossBani : Int) - (s.deductibleBani : Int)
  have hNoIpOpus : RoFiscal.CrossCheck.D212_SpecB.ipNet (s.toSpecBInput y).chItems = 0 := by
    simp [SharedCleanFacts.toSpecBInput, RoFiscal.CrossCheck.D212_SpecB.ipNet]
  have hCasCumGold : g.casCumulBani = max net 0 := by
    simp only [g, evalD212Core, effectivePfaNetBani, computeCasCumul, ipForCasArt150_2,
               SharedCleanFacts.toD212Input, List.isEmpty_nil, ↓reduceIte, Nat.add_zero, net]
    by_cases hs : s.salaryBani > 0 <;> simp [hs]
  have hCasCumOpus : rB.casIncome = max net 0 := by
    simp only [rB, RoFiscal.CrossCheck.D212_SpecB.engine, RoFiscal.CrossCheck.D212_SpecB.casIncome,
               RoFiscal.CrossCheck.D212_SpecB.D212Facts.pfaNet,
               SharedCleanFacts.toSpecBInput, net]
    change max net 0 + RoFiscal.CrossCheck.D212_SpecB.ipNet (s.toSpecBInput y).chItems = max net 0
    rw [hNoIpOpus]; omega
  have hCasMonthsGold : casApplicableMonthsArt151_3 (s.toD212Input y) = 12 := by
    simp [casApplicableMonthsArt151_3, SharedCleanFacts.toD212Input]
  have hCasBaseOpus : (g.casBaseBani : Int) = rB.casBase := by
    change (computeCasBaseProrated mwB g.casCumulBani (casApplicableMonthsArt151_3 (s.toD212Input y)) s.casElectedBani : Int) =
      RoFiscal.CrossCheck.D212_SpecB.casBase mw rB.casIncome (s.casElectedBani.map (fun c => ⟨(c : Int)⟩))
    rw [hCasMonthsGold, computeCasBaseProrated_12, hCasCumGold, hCasCumOpus]
    cases hEl : s.casElectedBani with
    | none =>
      have hmap : (Option.map (fun c => ({ minor := c } : RoFiscal.CrossCheck.D212_SpecB.Ron))
          (do let a ← (none : Option Nat); pure (a : Int))) = none := rfl
      rw [hmap]
      simp only [computeD212CasBase, RoFiscal.CrossCheck.D212_SpecB.casBase, bridge_minimum_wage_times,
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
      have hmap : (Option.map (fun x => ({ minor := x } : RoFiscal.CrossCheck.D212_SpecB.Ron))
          (do let a ← (some c : Option Nat); pure (a : Int))) = some ⟨(c : Int)⟩ := rfl
      rw [hmap]
      simp only [computeD212CasBase, RoFiscal.CrossCheck.D212_SpecB.casBase, bridge_minimum_wage_times,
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
    change computeCasBaseProrated mwB g.casCumulBani (casApplicableMonthsArt151_3 (s.toD212Input y)) s.casElectedBani =
      RoFiscal.CrossCheck.D212_SpecA.computeCasBase mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int))
        false s.casElectedBani.isSome s.casElectedBani
    rw [hCasMonthsGold, computeCasBaseProrated_12, hCasCumGold]
    have hnetEq : ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) = net := by
      simp only [Nat.add_zero, net]
    rw [hnetEq]
    simp only [computeD212CasBase, RoFiscal.CrossCheck.D212_SpecA.computeCasBase, Bool.false_eq_true, ↓reduceIte]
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
    change d212CasRate.exactBani (g.casBaseBani : Int) =
      RoFiscal.CrossCheck.D212_SpecA.casRate.exactBani (aA.casBaseBani : Int)
    rw [hCasBaseSpecA]
    simp only [d212CasRate, RoFiscal.Parameters.Payroll.casEmployeeRate,
      RoFiscal.CrossCheck.D212_SpecA.casRate, Rate.exactBani, Rate.toRat]
    grind
  have hCasDueOpus : g.casDueExactBani = rB.cas := by
    change d212CasRate.exactBani (g.casBaseBani : Int) =
      RoFiscal.CrossCheck.D212_SpecB.casDue rB.casBase
    rw [hCasBaseOpus]
    simp only [d212CasRate, RoFiscal.Parameters.Payroll.casEmployeeRate,
      Rate.exactBani, Rate.toRat, RoFiscal.CrossCheck.D212_SpecB.casDue]
    grind
  -- 4. Bucket A PFA CASS base, Art. 174(1) CASS, & Art. 174(6) floor top-up
  have hCapSpecA : y.pfaCassCapMultiplier = RoFiscal.CrossCheck.D212_SpecA.pfaCassCapMultiplier y.toSpecA := by
    cases y <;> rfl
  have hCapOpus : y.pfaCassCapMultiplier = y.toSpecB.cassCapMultiple := by
    cases y <;> rfl
  have hCassABaseSpecA : g.cassABaseArt170_1Bani = aA.cassBaseArt170_1Bani := by
    change computeCassABaseArt170_1 y mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) =
      RoFiscal.CrossCheck.D212_SpecA.computePfaCassBaseArt170_1 y.toSpecA mwB
        ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int))
    simp only [computeCassABaseArt170_1, RoFiscal.CrossCheck.D212_SpecA.computePfaCassBaseArt170_1, hCapSpecA]
  have hCassABaseOpus : (g.cassABaseArt170_1Bani : Int) = rB.cassBBase := by
    change (computeCassABaseArt170_1 y mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) : Int) =
      RoFiscal.CrossCheck.D212_SpecB.cassBBase y.toSpecB mw net
    have hnetEq : ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) = net := by
      simp only [Nat.add_zero, net]
    rw [hnetEq]
    simp only [computeCassABaseArt170_1, RoFiscal.CrossCheck.D212_SpecB.cassBBase, hCapOpus, bridge_minimum_wage_times, mwB]
    by_cases hle : net ≤ 0
    · simp [hle]
    · simp only [hle, ↓reduceIte]; omega
  have hCassA174SpecA : g.cassAArt174_1ExactBani = aA.cassArt174_1ExactBani := by
    change d212CassRate.exactBani (g.cassABaseArt170_1Bani : Int) =
      RoFiscal.CrossCheck.D212_SpecA.cassRate.exactBani (aA.cassBaseArt170_1Bani : Int)
    rw [hCassABaseSpecA]; rfl
  have hCassA174Opus : g.cassAArt174_1ExactBani = rB.cassB := by
    change d212CassRate.exactBani (g.cassABaseArt170_1Bani : Int) =
      RoFiscal.CrossCheck.D212_SpecB.cassDue rB.cassBBase
    rw [hCassABaseOpus]
    simp only [d212CassRate, Rate.exactBani, Rate.toRat, RoFiscal.CrossCheck.D212_SpecB.cassDue]
    grind
  -- Floor exemption equality across Gold, SpecA, and Opus
  have hWaiveEq : gWaive = decide (((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani) := by
    have hmwb_pos : 0 < mwB := by simp only [mwB]; omega
    have hge6 : (6 * mwB : Nat) ≤ g.bucketBCassBaseBani ↔ ((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani := by
      change 6 * mwB ≤ computeBucketBCassBase mwB g.bucketBCumulExactBani ↔
        ((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani
      simp only [computeBucketBCassBase]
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
    dsimp only [isFloorExempt, SharedCleanFacts.toD212Input,
                SharedCleanFacts.toSpecAPfa,
                RoFiscal.CrossCheck.D212_SpecA.PfaFloorExemptions.isPersonallyExempt]
    rw [hWaiveEq]
    by_cases hsal : 6 * mwB ≤ s.salaryBani
    · have hsal' : mw.times 6 ≤ (s.salaryBani : Int) := by
        rw [bridge_minimum_wage_times]; simp only [mwB] at hsal; omega
      simp [hsal, hsal']
    · have hsal' : ¬(mw.times 6 ≤ (s.salaryBani : Int)) := by
        rw [bridge_minimum_wage_times]; simp only [mwB] at hsal; omega
      simp only [decide_eq_false hsal, decide_eq_false hsal']
      cases decide (((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani) <;>
        cases s.exemptPrevYear <;> rfl
  have hFloorOpus :
      isFloorExempt mwB (s.toD212Input y) g.bucketBCumulExactBani =
      RoFiscal.CrossCheck.D212_SpecB.floorExempt mw (s.toSpecBInput y) := by
    have hCh6 : decide (((6 * mwB : Nat) : Rat) ≤ g.bucketBCumulExactBani) =
        decide (mw.times 6 ≤ RoFiscal.CrossCheck.D212_SpecB.chCumulated (s.toSpecBInput y).chItems) := by
      have hch : g.bucketBCumulExactBani = (RoFiscal.CrossCheck.D212_SpecB.chCumulated (s.toSpecBInput y).chItems : Rat) :=
        hCumGoldOpus
      rw [hch, bridge_minimum_wage_times]
      have hiff : ((6 * mwB : Nat) : Rat) ≤ (RoFiscal.CrossCheck.D212_SpecB.chCumulated (s.toSpecBInput y).chItems : Rat) ↔
          ((6 * mwB : Nat) : Int) ≤ RoFiscal.CrossCheck.D212_SpecB.chCumulated (s.toSpecBInput y).chItems := by
        rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
      by_cases h : ((6 * mwB : Nat) : Int) ≤ RoFiscal.CrossCheck.D212_SpecB.chCumulated (s.toSpecBInput y).chItems
      · have h' := hiff.mpr h
        simp only [mwB] at h h' ⊢
        rw [decide_eq_true h', decide_eq_true h]
      · have h' : ¬(((6 * mwB : Nat) : Rat) ≤ (RoFiscal.CrossCheck.D212_SpecB.chCumulated (s.toSpecBInput y).chItems : Rat)) :=
          fun hc => h (hiff.mp hc)
        simp only [mwB] at h h' ⊢
        rw [decide_eq_false h', decide_eq_false h]
    dsimp only [isFloorExempt, RoFiscal.CrossCheck.D212_SpecB.floorExempt, SharedCleanFacts.toD212Input]
    have hsalO : (s.toSpecBInput y).salary.minor = (s.salaryBani : Int) := rfl
    have hpO : (s.toSpecBInput y).pension.minor = 0 := rfl
    have hexO : (s.toSpecBInput y).exemptPreviousYear = s.exemptPrevYear := rfl
    rw [hCh6, hsalO, hpO, hexO]
    by_cases hsal : 6 * mwB ≤ s.salaryBani
    · have hsal' : mw.times 6 ≤ (s.salaryBani : Int) := by
        rw [bridge_minimum_wage_times]; simp only [mwB] at hsal; omega
      simp [hsal, hsal']
    · have hsal' : ¬(mw.times 6 ≤ (s.salaryBani : Int)) := by
        rw [bridge_minimum_wage_times]; simp only [mwB] at hsal; omega
      simp only [decide_eq_false hsal, decide_eq_false hsal']
      cases decide (mw.times 6 ≤ RoFiscal.CrossCheck.D212_SpecB.chCumulated (s.toSpecBInput y).chItems) <;>
        cases s.exemptPrevYear <;> rfl
  have hTopUpSpecA : g.cassATopUpExactBani = aA.cassFloorDiffArt174_6ExactBani := by
    have hEff : g.cassABaseEffectiveBani = aA.cassBaseEffectiveBani := by
      have h1 : g.cassABaseEffectiveBani =
          computeCassABaseEffective y mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int))
            (isFloorExempt mwB (s.toD212Input y) g.bucketBCumulExactBani) := rfl
      have h2 : aA.cassBaseEffectiveBani =
          RoFiscal.CrossCheck.D212_SpecA.computePfaCassBaseEffective y.toSpecA mwB
            ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int))
            ((s.toSpecAPfa mw).floorExemptions.isPersonallyExempt || gWaive) := rfl
      rw [h1, h2, hFloorSpecA]
      simp only [computeCassABaseEffective, RoFiscal.CrossCheck.D212_SpecA.computePfaCassBaseEffective,
                 computeCassABaseArt170_1, RoFiscal.CrossCheck.D212_SpecA.computePfaCassBaseArt170_1,
                 hCapSpecA]
      rfl
    change d212CassRate.exactBani (g.cassABaseEffectiveBani : Int) -
           d212CassRate.exactBani (g.cassABaseArt170_1Bani : Int) =
      RoFiscal.CrossCheck.D212_SpecA.cassRate.exactBani (aA.cassBaseEffectiveBani : Int) -
      RoFiscal.CrossCheck.D212_SpecA.cassRate.exactBani (aA.cassBaseArt170_1Bani : Int)
    rw [hEff, hCassABaseSpecA]; rfl
  have hTopUpOpus : g.cassATopUpExactBani = rB.cassBTopUp := by
    have hnetEq : ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) = net := by
      simp only [Nat.add_zero, net]
    have hbase1 : (computeCassABaseArt170_1 y mwB net : Int) = rB.cassBBase := by
      simpa [g, evalD212Core, effectivePfaNetBani, SharedCleanFacts.toD212Input, hnetEq] using hCassABaseOpus
    change d212CassRate.exactBani (computeCassABaseEffective y mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int))
             (isFloorExempt mwB (s.toD212Input y) g.bucketBCumulExactBani) : Int) -
           d212CassRate.exactBani (computeCassABaseArt170_1 y mwB ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) : Int) =
      RoFiscal.CrossCheck.D212_SpecB.cassBTopUp mw net rB.cassBBase (RoFiscal.CrossCheck.D212_SpecB.floorExempt mw (s.toSpecBInput y))
    rw [hnetEq, hFloorOpus, ← hbase1]
    simp only [computeCassABaseEffective, RoFiscal.CrossCheck.D212_SpecB.cassBTopUp,
               d212CassRate, Rate.exactBani, Rate.toRat, RoFiscal.CrossCheck.D212_SpecB.cassDue]
    by_cases hle : net ≤ 0
    · have hb0 : computeCassABaseArt170_1 y mwB net = 0 := by
        simp [computeCassABaseArt170_1, hle]
      simp only [hle, hb0, decide_true, Bool.true_or, ↓reduceIte]
      grind
    · simp only [hle, ↓reduceIte]
      cases RoFiscal.CrossCheck.D212_SpecB.floorExempt mw (s.toSpecBInput y) with
      | true =>
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, Bool.or_true, ↓reduceIte]
        grind
      | false =>
        simp only [Bool.not_false, Bool.and_true, Bool.or_false, bridge_minimum_wage_times,
                   decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : computeCassABaseArt170_1 y mwB net < 6 * mwB
        · have hltI : (computeCassABaseArt170_1 y mwB net : Int) < ((6 * mwB : Nat) : Int) := by omega
          simp only [mwB] at hlt hltI ⊢
          simp only [decide_eq_true hlt, hltI, ↓reduceIte]
          rw [Rat.intCast_sub]
          grind
        · have hltI : ¬((computeCassABaseArt170_1 y mwB net : Int) < ((6 * mwB : Nat) : Int)) := by omega
          simp only [mwB] at hlt hltI ⊢
          simp only [decide_eq_false hlt, hltI, Bool.false_eq_true, ↓reduceIte]
          grind
  -- 5. Taxable base, exact tax, & Art. 66 rounded tax (Gold = SpecA = Opus)
  have hTaxableSpecA : g.taxableBaseExactBani = aA.taxableIncomeExactBani := by
    have hnetEq : effectivePfaNetBani (s.toD212Input y) 0 = net := by
      simp only [effectivePfaNetBani, SharedCleanFacts.toD212Input, List.isEmpty_nil,
                 ↓reduceIte, Nat.add_zero, net]
    have hnetEqA : ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) = net := by
      simp only [Nat.add_zero, net]
    by_cases hle : net ≤ 0
    · have hGold0 : g.taxableBaseExactBani = 0 :=
        (loss_never_taxed y mwB (s.toD212Input y) 0 true (by rw [hnetEq]; exact hle)).1
      have hSpecA0 : aA.taxableIncomeExactBani = 0 := by
        have hcas_nn : (0 : Rat) ≤ aA.casExactBani := by
          rw [← hCasDueOpus, hCasDueSpecA] at *
          simp only [aA, RoFiscal.CrossCheck.D212_SpecA.evalBucketAWithRounding,
                     RoFiscal.CrossCheck.D212_SpecA.casRate, Rate.exactBani, Rate.toRat]
          have h0 : (0 : Rat) ≤ (RoFiscal.CrossCheck.D212_SpecA.computeCasBase mwB
              (((s.toSpecAPfa mw).grossRevenueBani : Int) - (((s.toSpecAPfa mw).deductibleExpensesBani + 0 : Nat) : Int))
              (s.toSpecAPfa mw).casExemptOwnSystemOrPensioner
              (s.toSpecAPfa mw).voluntaryCasElection
              (s.toSpecAPfa mw).chosenCasBaseBani : Rat) := Rat.natCast_nonneg
          rw [Rat.intCast_natCast]
          grind
        have hcass0 : aA.cassArt174_1ExactBani = 0 := by
          rw [← hCassA174SpecA]
          exact (loss_never_taxed y mwB (s.toD212Input y) 0 true
            (by rw [hnetEq]; exact hle)).2.2.2.2.2.1
        have hnet_le : (net : Rat) ≤ 0 := Rat.intCast_le_intCast.mpr hle
        simp only [aA, RoFiscal.CrossCheck.D212_SpecA.evalBucketAWithRounding,
                   SharedCleanFacts.toSpecAPfa, hnetEqA,
                   RoFiscal.CrossCheck.D212_SpecA.computePfaNetRecalculated, hle, ↓reduceIte,
                   RoFiscal.CrossCheck.D212_SpecA.ratMaxZero] at hcas_nn hcass0 ⊢
        grind
      rw [hGold0, hSpecA0]
    · have hpos : 0 < net := by omega
      have hmax_net : max net 0 = net := by omega
      have hnet_ne : (net : Rat) ≠ 0 := by
        intro h0
        have : net = 0 := Rat.intCast_inj.mp (by simpa using h0)
        omega
      have hRecalcEq : g.recalcNetExactBani = aA.netRecalculatedExactBani := by
        have hdef : g.recalcNetExactBani =
            if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
            else (effectivePfaNetBani (s.toD212Input y) 0 : Rat) -
                 computeLossUsed (effectivePfaNetBani (s.toD212Input y) 0) s.priorLossBani := rfl
        have hdefA : aA.netRecalculatedExactBani =
            RoFiscal.CrossCheck.D212_SpecA.computePfaNetRecalculated ((s.grossBani : Int) - ((s.deductibleBani + 0 : Nat) : Int)) s.priorLossBani := rfl
        rw [hdef, hdefA, hnetEq, hnetEqA]
        simp only [computeLossUsed, RoFiscal.CrossCheck.D212_SpecA.computePfaNetRecalculated,
                   hle, ↓reduceIte, ratMin, RatUtil.minRat, RoFiscal.CrossCheck.D212_SpecA.ratMin,
                   RoFiscal.CrossCheck.D212_SpecA.applyRateRat, d212LossCapRate,
                   RoFiscal.Articles.PitSscResidual.lossCarryforwardCapRate,
                   RoFiscal.CrossCheck.D212_SpecA.lossCarryforwardCapRate, Rate.toRat]
        rfl
      have hRecalcNN : 0 ≤ g.recalcNetExactBani := by
        have hdef : g.recalcNetExactBani =
            if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0
            else (effectivePfaNetBani (s.toD212Input y) 0 : Rat) -
                 computeLossUsed (effectivePfaNetBani (s.toD212Input y) 0) s.priorLossBani := rfl
        rw [hdef, hnetEq]
        simp only [hle, ↓reduceIte, computeLossUsed, ratMin, RatUtil.minRat, d212LossCapRate,
                   RoFiscal.Articles.PitSscResidual.lossCarryforwardCapRate, Rate.toRat]
        have hnet_pos : (0 : Rat) < (net : Rat) := Rat.intCast_lt_intCast.mpr hpos
        by_cases hm : ((s.priorLossBani : Nat) : Rat) ≤ (net : Rat) * (((70 : Nat) : Rat) / ((100 : Nat) : Rat))
        · simp only [hm, ↓reduceIte]; grind
        · simp only [hm, ↓reduceIte]; grind
      have hCassNN : 0 ≤ (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0 else g.cassAArt174_1ExactBani) := by
        rw [hnetEq]
        simp only [hle, ↓reduceIte]
        change 0 ≤ d212CassRate.exactBani (g.cassABaseArt170_1Bani : Int)
        simp only [d212CassRate, Rate.exactBani, Rate.toRat]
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
        RoFiscal.CrossCheck.D212_SpecA.ratMaxZero (aA.netRecalculatedExactBani - aA.deductibleCasExactBani - aA.deductibleCassExactBani)
      rw [hUncap, hRecalcEq, hRawCasEq, hRawCassEq]
      exact (RatUtil.clampNonneg_eq_if_le _).symm
  have hTaxableOpus : g.taxableBaseExactBani = rB.taxableBase := by
    have hnetEq : effectivePfaNetBani (s.toD212Input y) 0 = net := by
      simp only [effectivePfaNetBani, SharedCleanFacts.toD212Input, List.isEmpty_nil,
                 ↓reduceIte, Nat.add_zero, net]
    by_cases hle : net ≤ 0
    · have hGold0 : g.taxableBaseExactBani = 0 :=
        (loss_never_taxed y mwB (s.toD212Input y) 0 true (by rw [hnetEq]; exact hle)).1
      have hmax0 : max net 0 = 0 := by omega
      have hOpus0 : rB.taxableBase = 0 := by
        have hcum0 : rB.casIncome = 0 := by rw [hCasCumOpus, hmax0]
        change (if net ≤ 0 then 0 else (net : Rat) - RoFiscal.CrossCheck.D212_SpecB.lossUsed net ⟨(s.priorLossBani : Int)⟩) -
          RoFiscal.CrossCheck.D212_SpecB.deductibleContributions net rB.casIncome (max net 0) rB.cas rB.cassB
            (if net ≤ 0 then 0 else (net : Rat) - RoFiscal.CrossCheck.D212_SpecB.lossUsed net ⟨(s.priorLossBani : Int)⟩) = 0
        rw [hcum0, hmax0]
        simp only [hle, ↓reduceIte, RoFiscal.CrossCheck.D212_SpecB.deductibleContributions]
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
        change computeLossUsed (effectivePfaNetBani (s.toD212Input y) 0) s.priorLossBani =
          RoFiscal.CrossCheck.D212_SpecB.lossUsed net ⟨(s.priorLossBani : Int)⟩
        rw [hnetEq]
        simp only [computeLossUsed, RoFiscal.CrossCheck.D212_SpecB.lossUsed, hle, ↓reduceIte,
                   ratMin, RatUtil.minRat, min, d212LossCapRate,
                   RoFiscal.Articles.PitSscResidual.lossCarryforwardCapRate, Rate.toRat, Rat.intCast_natCast]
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
                 computeLossUsed (effectivePfaNetBani (s.toD212Input y) 0) s.priorLossBani := rfl
        rw [hdef, hnetEq]
        simp only [hle, ↓reduceIte, computeLossUsed, ratMin, RatUtil.minRat, d212LossCapRate,
                   RoFiscal.Articles.PitSscResidual.lossCarryforwardCapRate, Rate.toRat]
        have hnet_pos : (0 : Rat) < (net : Rat) := Rat.intCast_lt_intCast.mpr hpos
        by_cases hm : ((s.priorLossBani : Nat) : Rat) ≤ (net : Rat) * (((70 : Nat) : Rat) / ((100 : Nat) : Rat))
        · simp only [hm, ↓reduceIte]; grind
        · simp only [hm, ↓reduceIte]; grind
      have hCassNN : 0 ≤ (if effectivePfaNetBani (s.toD212Input y) 0 ≤ 0 then 0 else g.cassAArt174_1ExactBani) := by
        rw [hnetEq]
        simp only [hle, ↓reduceIte]
        change 0 ≤ d212CassRate.exactBani (g.cassABaseArt170_1Bani : Int)
        simp only [d212CassRate, Rate.exactBani, Rate.toRat]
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
        RoFiscal.CrossCheck.D212_SpecB.deductibleContributions net rB.casIncome (max net 0) rB.cas rB.cassB
          (if net ≤ 0 then 0 else (net : Rat) - rB.lossUsed)
      rw [hUncap, hRecalcEq, hRawCasEq, hRawCassEq, hCasCumOpus, hmax_net]
      simp only [hle, ↓reduceIte, RoFiscal.CrossCheck.D212_SpecB.deductibleContributions, hshare,
                 ratMaxZero, ← RatUtil.clampNonneg_eq_if_le, min]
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
      RoFiscal.CrossCheck.D212_SpecA.applyRateRat RoFiscal.CrossCheck.D212_SpecA.pfaIncomeTaxRate aA.taxableIncomeExactBani
    rw [hTaxableSpecA]
    simp only [RoFiscal.CrossCheck.D212_SpecA.applyRateRat, RoFiscal.CrossCheck.D212_SpecA.pfaIncomeTaxRate, Rate.toRat]
    grind
  have hTaxExactOpus : g.taxExactBani = rB.taxExact := by
    change g.taxableBaseExactBani / 10 = rB.taxableBase * 10 / 100
    rw [hTaxableOpus]
    grind
  have hTaxRoundedSpecA : g.taxRoundedBani = aA.incomeTaxRoundedBani := by
    change roundArt66HalfDownRat g.taxExactBani = roundArt66HalfDownRat aA.incomeTaxExactBani
    rw [hTaxExactSpecA]
  have hTaxRoundedOpus : g.taxRoundedBani = rB.tax := by
    change roundArt66HalfDownRat g.taxExactBani = RoFiscal.CrossCheck.D212_SpecB.art66 rB.taxExact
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

end RoFiscal.Calculations.AnnualReturn
