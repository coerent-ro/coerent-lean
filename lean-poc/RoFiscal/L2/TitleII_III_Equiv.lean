-- ABOUTME: Blind Equivalence Arbiter comparing Spec A (TitleII_III_SpecA) and Spec B (TitleII_III_SpecB_Astra).
-- ABOUTME: Proves universal shared-domain equivalences and kernel-checked separating witnesses for all divergences.

import RoFiscal.L2.TitleII_III_SpecA
import RoFiscal.L2.TitleII_III_SpecB_Astra

namespace RoFiscal.L2.TitleII_III_Equiv

open RoFiscal.Core
open RoFiscal.L2.TitleII_III_SpecA
open RoFiscal.Blind.TitleIIIII

/-! ## 0. Core Rational & List Helper Lemmas (Zero Mathlib) -/

private theorem rat_le_antisymm {a b : Rat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  exact Rat.le_antisymm h1 h2

private theorem ratMin_eq_min (a b : Rat) : ratMin a b = min a b := by
  unfold ratMin
  change (if a ≤ b then a else b) = (if a ≤ b then a else b)
  rfl

private theorem ratMin_comm (a b : Rat) : ratMin a b = ratMin b a := by
  unfold ratMin
  by_cases hab : a ≤ b
  · by_cases hba : b ≤ a
    · simp only [hab, hba, ↓reduceIte]; exact rat_le_antisymm hab hba
    · simp only [hab, hba, ↓reduceIte]
  · have hba : b ≤ a := Rat.le_of_lt (Rat.not_le.mp hab)
    simp only [hab, hba, ↓reduceIte]

private theorem min_eq_ratMin_comm (a b : Rat) : min a b = ratMin b a := by
  rw [← ratMin_eq_min, ratMin_comm]

private theorem rat_zero_le_natCast (n : Nat) : (0 : Rat) ≤ (n : Rat) :=
  Rat.natCast_nonneg

private theorem rat_sub_nonneg_of_le {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := Rat.add_le_add_right (c := -b) |>.mpr h
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
  exact h1

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg]
  have h0 : -(0 : Rat) = 0 := by decide +kernel
  rw [h0, Rat.add_zero]

private theorem rat_add_min_sub (a b r : Rat) (_hab : a ≤ b) :
    a + ratMin (b - a) r = ratMin b (a + r) := by
  unfold ratMin
  by_cases h : b - a ≤ r
  · have hb : b ≤ a + r := by
      have h1 := Rat.add_le_add_left (c := a) |>.mpr h
      rw [Rat.sub_eq_add_neg, Rat.add_comm b (-a), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add] at h1
      exact h1
    simp only [h, hb, ↓reduceIte]
    rw [Rat.sub_eq_add_neg, Rat.add_comm b (-a), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  · have hnb : ¬ (b ≤ a + r) := by
      intro hb
      apply h
      have h1 := Rat.add_le_add_left (c := -a) |>.mpr hb
      rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_comm (-a) b, ← Rat.sub_eq_add_neg] at h1
      exact h1
    simp only [h, hnb, ↓reduceIte]

private theorem rat_le_add_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a ≤ b + c := by
  have h1 : b + 0 ≤ b + c := Rat.add_le_add_left.mpr hc
  rw [Rat.add_zero] at h1
  exact Rat.le_trans hab h1

private theorem rat_foldl_add_eq_sum (f : α → Rat) (xs : List α) (init : Rat) :
    xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp [Rat.add_zero]
  | cons x rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (init + f x), Rat.add_assoc]

private theorem nat_foldl_add_eq_add_zero (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl_cons]
      rw [ih (init + f x), ih (0 + f x)]
      omega

private theorem rat_mul_inv100_eq_div100 (x : Rat) :
    x * ((1 : Rat) / (100 : Rat)) = x / 100 := by
  rw [Rat.div_def, Rat.one_mul, ← Rat.div_def]

/-! ## 1. Universal Equivalence Theorems on the Shared Domain -/

/-! ### 1.1 Art. 51(1) Microenterprise 1% Tax Rate & Art. 53 Taxable Base -/

/-- Canonical mapping from Spec A's `Art53Base` to Spec B's `MicroBase` on the shared domain. -/
def toMicroBase (b : Art53Base) (isQ4OrFinalQuarter : Bool) : MicroBase where
  allRevenue := (b.totalRevenuesAnySource : Rat)
  art53Exclusions := (b.deductionsTotal : Rat)
  otherAdditions :=
    ((b.a_a_discountsReceived609 + b.a_c_reducedTaxedReserves + b.a_d_usedFacilityReserves : Nat) : Rat)
  ytdFxGains := (b.a_b_q4OrFinalNetFxFav : Rat)
  ytdFxCosts := 0
  microYearEndOrCessation := isQ4OrFinalQuarter

/-- Universal equivalence of Art. 53 taxable base when raw base is non-negative (shared domain),
    allowing arbitrary YTD FX gains/costs whose positive net matches `a_b_q4OrFinalNetFxFav`. -/
theorem equiv_art53_base_general (b : Art53Base) (isQ4 : Bool) (fxGains fxCosts : Rat)
    (hFx : max 0 (fxGains - fxCosts) = (b.a_b_q4OrFinalNetFxFav : Rat))
    (hNonNeg : 0 ≤ b.totalRevenuesAnySource - (b.deductionsTotal : Int) + (b.additionsTotal isQ4 : Int)) :
    (b.taxableBaseBani isQ4 : Rat) =
      microBase { toMicroBase b isQ4 with ytdFxGains := fxGains, ytdFxCosts := fxCosts } := by
  unfold Art53Base.taxableBaseBani microBase toMicroBase
  dsimp only
  unfold Bani at *
  have hBaseInt :
      (if b.totalRevenuesAnySource - (b.deductionsTotal : Int) + (b.additionsTotal isQ4 : Int) ≤ 0 then (0 : Int)
       else b.totalRevenuesAnySource - (b.deductionsTotal : Int) + (b.additionsTotal isQ4 : Int)) =
      b.totalRevenuesAnySource - (b.deductionsTotal : Int) + (b.additionsTotal isQ4 : Int) := by
    by_cases hle : b.totalRevenuesAnySource - (b.deductionsTotal : Int) + (b.additionsTotal isQ4 : Int) ≤ 0
    · simp only [hle, ↓reduceIte]; exact Int.le_antisymm hNonNeg hle
    · simp only [hle, ↓reduceIte]
  rw [hBaseInt, hFx]
  unfold Art53Base.additionsTotal
  cases isQ4 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Rat.add_zero]
      rw [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast]
  | true =>
      simp only [↓reduceIte]
      rw [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast]
      have hAdd : b.a_a_discountsReceived609 + b.a_b_q4OrFinalNetFxFav +
            b.a_c_reducedTaxedReserves + b.a_d_usedFacilityReserves =
          (b.a_a_discountsReceived609 + b.a_c_reducedTaxedReserves + b.a_d_usedFacilityReserves) +
            b.a_b_q4OrFinalNetFxFav := by omega
      rw [hAdd, Rat.natCast_add, Rat.add_assoc]

/-- Universal equivalence of Art. 53 taxable base under the canonical `toMicroBase` map. -/
theorem equiv_art53_base (b : Art53Base) (isQ4 : Bool)
    (hNonNeg : 0 ≤ b.totalRevenuesAnySource - (b.deductionsTotal : Int) + (b.additionsTotal isQ4 : Int)) :
    (b.taxableBaseBani isQ4 : Rat) = microBase (toMicroBase b isQ4) := by
  have hFx : max (0 : Rat) ((b.a_b_q4OrFinalNetFxFav : Rat) - 0) = (b.a_b_q4OrFinalNetFxFav : Rat) := by
    rw [rat_sub_zero]
    change (if (0 : Rat) ≤ (b.a_b_q4OrFinalNetFxFav : Rat) then (b.a_b_q4OrFinalNetFxFav : Rat) else 0) = _
    simp [Rat.natCast_nonneg]
  exact equiv_art53_base_general b isQ4 (b.a_b_q4OrFinalNetFxFav : Rat) 0 hFx hNonNeg

/-- Universal equivalence of Art. 51(1) exact 1% microenterprise tax on the shared non-negative domain. -/
theorem equiv_art51_microTax (b : Art53Base) (isQ4 : Bool)
    (hNonNeg : 0 ≤ b.totalRevenuesAnySource - (b.deductionsTotal : Int) + (b.additionsTotal isQ4 : Int)) :
    microTaxDueRat b isQ4 = microTax (toMicroBase b isQ4) := by
  unfold microTaxDueRat microTax microRate2026 Rate.exactBani Rate.toRat
  rw [equiv_art53_base b isQ4 hNonNeg]
  exact rat_mul_inv100_eq_div100 (microBase (toMicroBase b isQ4))

/-! ### 1.2 Art. 47(3) Excluded Sectors & Secondary Insurance Intermediary 15% Boundary -/

/-- Canonical mapping from Spec A's `ExcludedSector` to Spec B's `MicroSector`. -/
def toMicroSector : ExcludedSector → MicroSector
  | .none => .ordinary
  | .depositGuaranteeFund
  | .investorCompensationFund
  | .privatePensionGuaranteeFund
  | .policyholderGuaranteeFund
  | .fiscallyTransparentEntity => .excludedFundOrTransparentEntity
  | .banking | .gambling | .oilAndGas => .bankingGamblingOrOilAndGas
  | .insuranceOrCapitalMarkets => .insuranceCapitalMarketsOrIntermediation
  | .secondaryInsuranceIntermediary d t => .secondaryInsuranceIntermediary (d : Rat) (t : Rat)

/-- Universal Boolean equivalence of the Art. 47(3)(g) secondary insurance intermediary 15% boundary
    for ALL natural-number revenue pairs `(distRev, totalRev)`. -/
theorem equiv_art47_3_secondary_intermediary (distRev totalRev : Nat) :
    isExcludedMicroSector (.secondaryInsuranceIntermediary distRev totalRev) =
      MicroSector.excluded (.secondaryInsuranceIntermediary (distRev : Rat) (totalRev : Rat)) := by
  unfold isExcludedMicroSector MicroSector.excluded
  dsimp only
  have hLHS : ((100 : Rat) * (distRev : Rat)) = ((100 * distRev : Nat) : Rat) := by
    rw [Rat.natCast_mul]; rfl
  have hRHS : ((15 : Rat) * (totalRev : Rat)) = ((15 * totalRev : Nat) : Rat) := by
    rw [Rat.natCast_mul]; rfl
  by_cases h : distRev * 100 ≤ totalRev * 15
  · have hRat : ¬ ((15 : Rat) * (totalRev : Rat) < (100 : Rat) * (distRev : Rat)) := by
      rw [hLHS, hRHS]
      intro hlt
      have hnat : 15 * totalRev < 100 * distRev := Rat.natCast_lt_natCast.mp hlt
      omega
    simp only [h, decide_true, Bool.not_true, gt_iff_lt, hRat, decide_false]
  · have hRat : (15 : Rat) * (totalRev : Rat) < (100 : Rat) * (distRev : Rat) := by
      rw [hLHS, hRHS]
      exact Rat.natCast_lt_natCast.mpr (by omega)
    simp only [h, decide_false, Bool.not_false, gt_iff_lt, hRat, decide_true]

/-- Universal Boolean equivalence across ALL Art. 47(3) sector variants. -/
theorem equiv_art47_3_all_sectors (s : ExcludedSector) :
    isExcludedMicroSector s = (toMicroSector s).excluded := by
  cases s with
  | secondaryInsuranceIntermediary d t =>
      exact equiv_art47_3_secondary_intermediary d t
  | _ => rfl

/-! ### 1.3 Art. 51(4) Employee Staffing & Statutory Grace/Suspension Clocks -/

/-- Canonical mapping from Spec A's `List EmploymentContract` to Spec B's `Staffing`. -/
def toStaffing (contracts : List EmploymentContract) (minWageBani : Nat) : Staffing where
  fullTimeCount := (contracts.filter (fun c => match c with | .fullTimeCIM => true | _ => false)).length
  partTime := contracts.filterMap (fun c => match c with
    | .partTimeCIM h n _ => some ((h : Rat) / (n : Rat))
    | _ => none)
  mandateRemunerations := contracts.filterMap (fun c => match c with
    | .mandateContract rem => some (rem : Rat)
    | _ => none)
  minimumWage := (minWageBani : Rat)

private theorem fullTime_any_iff_count_pos (contracts : List EmploymentContract) :
    contracts.any (fun c => match c with | .fullTimeCIM => true | _ => false) =
      decide ((contracts.filter (fun c => match c with | .fullTimeCIM => true | _ => false)).length > 0) := by
  induction contracts with
  | nil => rfl
  | cons c rest ih =>
      cases c <;> simp [ih]

private theorem partTime_sum_eq_filterMap_sum (contracts : List EmploymentContract) :
    partTimeFteSum contracts =
      (contracts.filterMap (fun c => match c with
        | .partTimeCIM h n _ => some ((h : Rat) / (n : Rat))
        | _ => none)).sum := by
  unfold partTimeFteSum
  rw [rat_foldl_add_eq_sum, Rat.zero_add]
  induction contracts with
  | nil => rfl
  | cons c rest ih =>
      cases c with
      | fullTimeCIM =>
          simp [partTimeFraction, Rat.zero_add, ih]
      | partTimeCIM h n hpos =>
          simp [partTimeFraction, ih]
      | mandateContract rem =>
          simp [partTimeFraction, Rat.zero_add, ih]

private theorem mandate_any_eq (contracts : List EmploymentContract) (minWageBani : Nat) :
    contracts.any (fun c => match c with
        | .mandateContract rem => decide (minWageBani ≤ rem)
        | _ => false) =
      (contracts.filterMap (fun c => match c with
        | .mandateContract rem => some (rem : Rat)
        | _ => none)).any (fun pay => decide (pay ≥ (minWageBani : Rat))) := by
  induction contracts with
  | nil => rfl
  | cons c rest ih =>
      cases c with
      | fullTimeCIM => simp [ih]
      | partTimeCIM _ _ _ => simp [ih]
      | mandateContract rem =>
          simp only [List.any_cons, List.filterMap_cons, ih]
          congr 1
          by_cases h : minWageBani ≤ rem
          · have hr : (minWageBani : Rat) ≤ (rem : Rat) := Rat.natCast_le_natCast.mpr h
            simp [h, hr]
          · have hr : ¬ ((minWageBani : Rat) ≤ (rem : Rat)) := fun hle => h (Rat.natCast_le_natCast.mp hle)
            simp [h, hr]

/-- Universal Boolean equivalence of Art. 51(4) employee staffing condition (full-time CIM,
    part-time FTE sum ≥ 1, and mandate remuneration ≥ minimum wage). -/
theorem equiv_art51_4_staffing (contracts : List EmploymentContract) (minWageBani : Nat) :
    hasActiveEmployee contracts minWageBani = (toStaffing contracts minWageBani).meets := by
  unfold hasActiveEmployee Staffing.meets toStaffing
  dsimp only
  have h1 := fullTime_any_iff_count_pos contracts
  have h2 := partTime_sum_eq_filterMap_sum contracts
  have h3 := mandate_any_eq contracts minWageBani
  exact congr (congrArg (· || ·) (congr (congrArg (· || ·) h1) (by rw [h2]))) h3

/-- Universal Boolean equivalence of statutory grace, suspension, sick-leave, and replacement clocks
    (Art. 48(3), (3^1), (3^2), (3^3), and Art. 52(3)). -/
theorem equiv_employee_clocks (days : Nat) (first : Bool) (term : ReplacementTerm) :
    (EmployeeGraceStatus.suspended days first).satisfiesEmployeeRule =
      (EmployeeEvidence.ordinarySuspension days first).meets ∧
    (EmployeeGraceStatus.medicalLeave days).satisfiesEmployeeRule =
      (EmployeeEvidence.certifiedSickness days).meets ∧
    (EmployeeGraceStatus.newlyIncorporated days).satisfiesEmployeeRule =
      byDay 90 (some days) ∧
    (EmployeeGraceStatus.resumedFromInactivity days).satisfiesEmployeeRule =
      byDay 30 (some days) ∧
    (EmployeeGraceStatus.singleEmployeeReplaced days
      (match term with | .indefinite => true | .months n => decide (n ≥ 12))).satisfiesEmployeeRule =
      validReplacement ⟨days, term⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold EmployeeGraceStatus.satisfiesEmployeeRule validReplacement
  cases term <;> simp [Bool.and_comm]

/-! ### 1.4 Art. 19(1) Fiscal Result Before Loss Carryforward -/

/-- Canonical mapping from Spec A's `FiscalResultInputs` to Spec B's `ProfitLedger`. -/
def toProfitLedger (inp : FiscalResultInputs) : ProfitLedger where
  revenue := (inp.accountingRevenues : Rat)
  expenses := (inp.accountingExpenses : Rat)
  exemptRevenue := (inp.nonTaxableRevenues : Rat)
  fiscalDeductions := (inp.taxDeductions : Rat)
  nondeductibleExpenses := (inp.nonDeductibleExpenses : Rat)
  similarRevenue := (inp.revenueLikeItems : Rat)
  similarExpenses := (inp.expenseLikeItems : Rat)

/-- Universal exact equality of Art. 19(1) gross fiscal result before loss carryforward. -/
theorem equiv_art19_1_fiscal_result (inp : FiscalResultInputs) :
    (fiscalResult inp : Rat) = beforeLoss (toProfitLedger inp) := by
  unfold fiscalResult accountingResult beforeLoss toProfitLedger
  dsimp only
  have hInt :
      ((inp.accountingRevenues : Int) - inp.accountingExpenses + inp.nonDeductibleExpenses -
        inp.nonTaxableRevenues - inp.taxDeductions + inp.revenueLikeItems - inp.expenseLikeItems) =
      ((inp.accountingRevenues : Int) + inp.revenueLikeItems - inp.accountingExpenses -
        inp.expenseLikeItems - inp.nonTaxableRevenues - inp.taxDeductions + inp.nonDeductibleExpenses) := by
    unfold Bani at *
    omega
  have hRat := congrArg (fun z : Int => (z : Rat)) hInt
  simp only [Rat.intCast_add, Rat.intCast_sub] at hRat ⊢
  exact hRat

/-! ### 1.5 Art. 31(1),(7),(8) 70% Loss Carryforward Cap & 5-Year / 7-Year Window -/

/-- Shared calendar-year mapping from Spec A's `LossEntry` to Spec B's `LossVintage`. -/
def toLossVintage (e : LossEntry) : LossVintage where
  originPeriod := e.originYear
  originFYStartYear := e.originYear
  balance := (e.amountBani : Rat)

/-- Universal equality of carryforward window (5 years post-2024, 7 years pre-2024). -/
theorem equiv_art31_window (y : Nat) :
    lossCarryforwardYears y = (if y < 2024 then 7 else 5) := by
  unfold lossCarryforwardYears
  by_cases h : y < 2024
  · have h2 : ¬ (2024 ≤ y) := by omega
    simp [h, h2]
  · have h2 : 2024 ≤ y := by omega
    simp [h, h2]

/-- Universal equality of the 70% profit cap (`lossCap70Rat` vs `max 0 profit * 7 / 10`). -/
theorem equiv_art31_cap70 (profitBani : Bani) :
    lossCap70Rat profitBani = max 0 (profitBani : Rat) * 7 / 10 := by
  unfold lossCap70Rat
  by_cases hp : profitBani ≤ 0
  · have hpRat : (profitBani : Rat) ≤ 0 := by
      have : (profitBani : Rat) ≤ ((0 : Int) : Rat) := Rat.intCast_le_intCast.mpr hp
      exact this
    have hmax : max (0 : Rat) (profitBani : Rat) = 0 := by
      change (if (0 : Rat) ≤ (profitBani : Rat) then (profitBani : Rat) else 0) = 0
      by_cases h0 : (0 : Rat) ≤ (profitBani : Rat)
      · simp only [h0, ↓reduceIte]; exact rat_le_antisymm hpRat h0
      · simp [h0]
    simp only [hp, ↓reduceIte, hmax]
    decide +kernel
  · have hpPos : (0 : Int) ≤ profitBani := by unfold Bani at *; omega
    have hpRat : (0 : Rat) ≤ (profitBani : Rat) := Rat.intCast_nonneg.mpr hpPos
    have hmax : max (0 : Rat) (profitBani : Rat) = (profitBani : Rat) := by
      change (if (0 : Rat) ≤ (profitBani : Rat) then (profitBani : Rat) else 0) = _
      simp [hpRat]
    simp only [hp, ↓reduceIte, hmax]
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_assoc]
    have h70 : (70 : Rat) * 100⁻¹ = 7 * 10⁻¹ := by decide +kernel
    rw [h70]

private theorem isLossEligible_eq_available (currentYear : Nat) (e : LossEntry) :
    isLossEligibleInYear currentYear e =
      (decide (e.originYear < currentYear) &&
       decide (currentYear ≤ e.originYear + (if e.originYear < 2024 then 7 else 5))) := by
  unfold isLossEligibleInYear
  rw [equiv_art31_window]
  by_cases h1 : e.originYear < currentYear <;>
  by_cases h2 : currentYear ≤ e.originYear + (if e.originYear < 2024 then 7 else 5) <;>
  simp [h1, h2]

/-- Universal equality of FIFO total loss draw between Spec A's `consumeLossesFIFO` and Spec B's `drawOldest`. -/
theorem equiv_art31_fifo_total (currentYear : Nat) (budget : Rat) (losses : List LossEntry) :
    (consumeLossesFIFO currentYear budget losses).1 =
      (drawOldest currentYear budget (losses.map toLossVintage)).sum := by
  induction losses generalizing budget with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.map_cons, consumeLossesFIFO, drawOldest, List.sum_cons, toLossVintage]
      rw [isLossEligible_eq_available]
      cases hAv : (decide (e.originYear < currentYear) &&
          decide (currentYear ≤ e.originYear + (if e.originYear < 2024 then 7 else 5))) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, rat_sub_zero, Rat.zero_add]
          exact ih budget
      | true =>
          simp only [↓reduceIte]
          have hMin : ratMin budget (e.amountBani : Rat) = min (e.amountBani : Rat) budget :=
            (min_eq_ratMin_comm (e.amountBani : Rat) budget).symm
          rw [hMin, ih (budget - min (e.amountBani : Rat) budget)]

private theorem eligibleAvailableLossBani_cons (currentYear : Nat) (e : LossEntry) (rest : List LossEntry) :
    eligibleAvailableLossBani currentYear (e :: rest) =
      (if isLossEligibleInYear currentYear e then e.amountBani else 0) +
        eligibleAvailableLossBani currentYear rest := by
  unfold eligibleAvailableLossBani
  simp only [List.filter_cons]
  cases isLossEligibleInYear currentYear e with
  | false => simp
  | true =>
      simp only [↓reduceIte, List.foldl_cons, Nat.zero_add]
      exact nat_foldl_add_eq_add_zero (fun x => x.amountBani)
        (rest.filter (isLossEligibleInYear currentYear)) e.amountBani

private theorem drawOldest_sum_eq_ratMin_eligible (currentYear : Nat) (budget : Rat) (hb : 0 ≤ budget)
    (losses : List LossEntry) :
    (drawOldest currentYear budget (losses.map toLossVintage)).sum =
      ratMin budget (eligibleAvailableLossBani currentYear losses : Rat) := by
  induction losses generalizing budget with
  | nil =>
      simp only [List.map_nil, drawOldest, List.sum_nil, eligibleAvailableLossBani, List.filter_nil,
        List.foldl_nil]
      change (0 : Rat) = ratMin budget 0
      unfold ratMin
      by_cases h0 : budget ≤ 0
      · simp only [h0, ↓reduceIte]; exact rat_le_antisymm hb h0
      · simp only [h0, ↓reduceIte]
  | cons e rest ih =>
      rw [eligibleAvailableLossBani_cons]
      simp only [List.map_cons, drawOldest, List.sum_cons, toLossVintage]
      rw [isLossEligible_eq_available]
      cases hAv : (decide (e.originYear < currentYear) &&
          decide (currentYear ≤ e.originYear + (if e.originYear < 2024 then 7 else 5))) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, rat_sub_zero, Rat.zero_add, Nat.zero_add]
          exact ih budget hb
      | true =>
          simp only [↓reduceIte, Rat.natCast_add]
          have hMin : min (e.amountBani : Rat) budget = ratMin (e.amountBani : Rat) budget :=
            (ratMin_eq_min _ _).symm
          rw [hMin]
          by_cases hab : (e.amountBani : Rat) ≤ budget
          · have hdraw : ratMin (e.amountBani : Rat) budget = (e.amountBani : Rat) := by
              simp [ratMin, hab]
            rw [hdraw]
            have hrem : 0 ≤ budget - (e.amountBani : Rat) := rat_sub_nonneg_of_le hab
            rw [ih (budget - (e.amountBani : Rat)) hrem]
            exact rat_add_min_sub (e.amountBani : Rat) budget
              (eligibleAvailableLossBani currentYear rest : Rat) hab
          · have hba : budget ≤ (e.amountBani : Rat) := Rat.le_of_lt (Rat.not_le.mp hab)
            have hdraw : ratMin (e.amountBani : Rat) budget = budget := by
              simp [ratMin, hab]
            rw [hdraw, Rat.sub_self]
            rw [ih 0 Rat.le_refl]
            have hzero : ratMin 0 (eligibleAvailableLossBani currentYear rest : Rat) = 0 := by
              simp [ratMin, rat_zero_le_natCast]
            rw [hzero, Rat.add_zero]
            have hle : budget ≤ (e.amountBani : Rat) + (eligibleAvailableLossBani currentYear rest : Rat) :=
              rat_le_add_of_nonneg_right hba (rat_zero_le_natCast _)
            simp [ratMin, hle]

private theorem lossCap70Rat_nonneg (profitBani : Bani) : 0 ≤ lossCap70Rat profitBani := by
  unfold lossCap70Rat
  by_cases hp : profitBani ≤ 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    have hpInt : (0 : Int) ≤ profitBani := by unfold Bani at *; omega
    have hpRat : (0 : Rat) ≤ (profitBani : Rat) := Rat.intCast_nonneg.mpr hpInt
    have h70 : (0 : Rat) ≤ (70 : Rat) / 100 := by decide +kernel
    rw [Rat.div_def, Rat.mul_assoc, ← Rat.div_def]
    exact Rat.mul_nonneg hpRat h70

/-- Universal multi-vintage equivalence of Art. 31(1),(7),(8) shared 70% cap across ANY list of
    pre-2024 (7yr) and post-2024 (5yr) loss vintages. -/
theorem equiv_art31_multi_vintage_shared_cap (currentYear : Nat) (profitBani : Bani)
    (losses : List LossEntry) :
    (drawOldest currentYear (max 0 (profitBani : Rat) * 7 / 10) (losses.map toLossVintage)).sum =
      lossCarryforward70 profitBani (eligibleAvailableLossBani currentYear losses) := by
  rw [← equiv_art31_cap70 profitBani]
  unfold lossCarryforward70
  exact drawOldest_sum_eq_ratMin_eligible currentYear (lossCap70Rat profitBani)
    (lossCap70Rat_nonneg profitBani) losses

/-- Universal single-vintage corollary of Art. 31(1),(7),(8) loss recovery equivalence. -/
theorem equiv_art31_single_vintage (currentYear : Nat) (profitBani : Bani) (e : LossEntry) :
    (drawOldest currentYear (max 0 (profitBani : Rat) * 7 / 10) [toLossVintage e]).sum =
      lossCarryforward70 profitBani (eligibleAvailableLossBani currentYear [e]) :=
  equiv_art31_multi_vintage_shared_cap currentYear profitBani [e]

/-- End-to-end Art. 19(1) + Art. 31(1),(7),(8) equivalence: Spec B's `PermittedFiscalResult`
    equals Spec A's `fiscalResult - lossCarryforward70` on the shared calendar-year domain. -/
theorem equiv_art19_31_fiscal_result_after_loss
    (inp : FiscalResultInputs) (currentYear : Nat) (losses : List LossEntry)
    (hYear : 2024 ≤ currentYear)
    (hSorted : losses.Pairwise (fun a b => a.originYear < b.originYear)) :
    PermittedFiscalResult (toProfitLedger inp) ⟨currentYear, currentYear⟩ (losses.map toLossVintage)
      (drawOldest currentYear (max 0 (fiscalResult inp : Rat) * 7 / 10) (losses.map toLossVintage))
      ((fiscalResult inp : Rat) -
        lossCarryforward70 (fiscalResult inp) (eligibleAvailableLossBani currentYear losses)) := by
  unfold PermittedFiscalResult PermittedLossCarryforward70
  rw [← equiv_art19_1_fiscal_result inp]
  refine ⟨⟨hYear, ?_, ?_, rfl⟩, ?_⟩
  · exact List.pairwise_map.mpr hSorted
  · simp only [List.all_map, List.all_eq_true, Function.comp_apply, toLossVintage]
    intro e _
    exact decide_eq_true (rat_zero_le_natCast e.amountBani)
  · rw [equiv_art31_multi_vintage_shared_cap currentYear (fiscalResult inp) losses]

/-! ### 1.6 Art. 18^1(1),(3),(4),(16),(17) IMCA Rate, Sunset & Standalone Formula -/

/-- Universal IMCA rate and sunset equivalence for ALL calendar fiscal years `y` and in-period days `day`. -/
theorem equiv_imca_rate_calendar (y : Nat) (day : Day)
    (hGe : (calendarFY y).startDay ≤ day) (hLt : day < (calendarFY y).endDayExcl) :
    (imcaRateForFY (calendarFY y)).map Rate.toRat = periodRate (calendarFY y) day := by
  unfold calendarFY at hGe hLt
  unfold imcaRateForFY periodRate calendarFY imcaApplicability Applicability.matches
    imcaRate2026 imcaRateStandard Rate.toRat
  dsimp only at hGe hLt ⊢
  unfold Day at *
  have h1 : decide (day < ymd (y : Int) 1 1) = false := decide_eq_false (by omega)
  have h2 : decide (day ≥ ymd ((y + 1 : Nat) : Int) 1 1) = false := decide_eq_false (by omega)
  simp only [h1, h2, Bool.false_or, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
  by_cases hLt2024 : y < 2024
  · have hGe2024 : ¬ (2024 ≤ y) := by omega
    simp [hLt2024, hGe2024]
  · have hGe2024 : 2024 ≤ y := by omega
    by_cases hGt2026 : y > 2026
    · have hLe2026 : ¬ (y ≤ 2026) := by omega
      simp [hLt2024, hGe2024, hGt2026, hLe2026]
    · have hLe2026 : y ≤ 2026 := by omega
      by_cases hEq2026 : y = 2026
      · subst hEq2026; decide +kernel
      · have hne : (y == 2026) = false := beq_false_of_ne hEq2026
        simp [hLt2024, hGe2024, hGt2026, hLe2026, hne]

/-- Universal IMCA rate and sunset equivalence for ALL modified fiscal years on the shared sunset domain
    where `fy.endYear ≤ 2027 ↔ fy.endDayExcl ≤ ymd 2028 1 1` (covering all standard 12-month modified FYs
    starting in 2024–2026 ending in 2025–2027, as well as 2027+ modified FYs ending in 2028+). -/
theorem equiv_imca_rate_modified (fy : FiscalYear) (day : Day)
    (hMod : fy.isModified = true)
    (hGe : fy.startDay ≤ day) (hLt : day < fy.endDayExcl)
    (hSunsetAligned : fy.endYear ≤ 2027 ↔ fy.endDayExcl ≤ ymd 2028 1 1) :
    (imcaRateForFY fy).map Rate.toRat = periodRate fy day := by
  unfold imcaRateForFY periodRate imcaApplicability Applicability.matches
    imcaRate2026 imcaRateStandard Rate.toRat
  unfold Day at *
  have h1 : decide (day < fy.startDay) = false := decide_eq_false (by omega)
  have h2 : decide (day ≥ fy.endDayExcl) = false := decide_eq_false (by omega)
  simp only [hMod, h1, h2, Bool.false_or, Bool.not_true, Bool.false_and, Bool.true_and, ↓reduceIte]
  by_cases hLt2024 : fy.startYear < 2024
  · have hGe2024 : ¬ (2024 ≤ fy.startYear) := by omega
    simp [hLt2024, hGe2024]
  · have hGe2024 : 2024 ≤ fy.startYear := by omega
    by_cases hEnd : fy.endYear ≤ 2027
    · have hEndDay : ¬ (fy.endDayExcl > ymd 2028 1 1) :=
        Int.not_lt.mpr (hSunsetAligned.mp hEnd)
      by_cases hEq2026 : fy.startYear = 2026
      · simp only [hEnd, hEndDay, hEq2026, BEq.refl,
          decide_true, decide_false, Bool.and_true, ↓reduceIte]
        decide +kernel
      · have hne : (fy.startYear == 2026) = false := beq_false_of_ne hEq2026
        simp [hLt2024, hGe2024, hEnd, hEndDay, hne]
    · have hEndDay : fy.endDayExcl > ymd 2028 1 1 :=
        Int.lt_of_not_ge (fun h => hEnd (hSunsetAligned.mpr h))
      simp [hLt2024, hGe2024, hEnd, hEndDay]

/-- Explicit IMCA rate schedule summary across 2024–2025 (1%), 2026 calendar & 2026-start modified FY (0.5%),
    and 2027+ sunset (`none`) verified identically in both specs. -/
theorem equiv_imca_rate_schedule (sm sd em ed : Nat) (day26 day27 : Day)
    (h26Ge : (modifiedFY 2026 sm sd 2027 em ed).startDay ≤ day26)
    (h26Lt : day26 < (modifiedFY 2026 sm sd 2027 em ed).endDayExcl)
    (h26End : ymd 2027 em ed ≤ ymd 2028 1 1)
    (h27Ge : (modifiedFY 2027 sm sd 2028 em ed).startDay ≤ day27)
    (h27Lt : day27 < (modifiedFY 2027 sm sd 2028 em ed).endDayExcl)
    (h27End : ymd 2028 em ed > ymd 2028 1 1) :
    ((imcaRateForFY (calendarFY 2024)).map Rate.toRat = some (1 / 100) ∧
     periodRate (calendarFY 2024) (ymd 2024 6 1) = some (1 / 100)) ∧
    ((imcaRateForFY (calendarFY 2025)).map Rate.toRat = some (1 / 100) ∧
     periodRate (calendarFY 2025) (ymd 2025 6 1) = some (1 / 100)) ∧
    ((imcaRateForFY (calendarFY 2026)).map Rate.toRat = some (1 / 200) ∧
     periodRate (calendarFY 2026) (ymd 2026 6 1) = some (1 / 200)) ∧
    ((imcaRateForFY (modifiedFY 2026 sm sd 2027 em ed)).map Rate.toRat = some (1 / 200) ∧
     periodRate (modifiedFY 2026 sm sd 2027 em ed) day26 = some (1 / 200)) ∧
    ((imcaRateForFY (calendarFY 2027)).map Rate.toRat = none ∧
     periodRate (calendarFY 2027) (ymd 2027 6 1) = none) ∧
    ((imcaRateForFY (modifiedFY 2027 sm sd 2028 em ed)).map Rate.toRat = none ∧
     periodRate (modifiedFY 2027 sm sd 2028 em ed) day27 = none) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel, ?_⟩
  · have hA : (imcaRateForFY (modifiedFY 2026 sm sd 2027 em ed)).map Rate.toRat = some (1 / 200) :=
      (imca_rate_2026_is_half_percent sm sd em ed).2
    have hEq := equiv_imca_rate_modified (modifiedFY 2026 sm sd 2027 em ed) day26 rfl h26Ge h26Lt
      ⟨fun _ => h26End, fun _ => by simp [modifiedFY]⟩
    exact ⟨hA, hEq.symm.trans hA⟩
  · have hA : (imcaRateForFY (modifiedFY 2027 sm sd 2028 em ed)).map Rate.toRat = none := by
      rw [(imca_sunset_after_2026 sm sd em ed).2]; rfl
    have hEq := equiv_imca_rate_modified (modifiedFY 2027 sm sd 2028 em ed) day27 rfl h27Ge h27Lt
      ⟨fun h => by simp [modifiedFY] at h,
       fun h => by
         have h' : ymd 2028 em ed ≤ ymd 2028 1 1 := h
         exact absurd h27End (Int.not_lt.mpr h')⟩
    exact ⟨hA, hEq.symm.trans hA⟩

/-- Universal exact equality of the EUR 50,000,000 IMCA threshold in bani. -/
theorem equiv_imca_50m_threshold (bnr : BnrRate) :
    ((eur50mInBani bnr : Int) : Rat) = (bnr.ron4 : Rat) * 500000 := by
  unfold eur50mInBani
  rw [Rat.intCast_natCast, Rat.natCast_mul]
  rfl

/-- Universal exact equality of the standalone Art. 18^1(3),(4) IMCA floor formula
    `rate * max 0 (VT - Vs - I - A)`. -/
theorem equiv_imca_standalone_formula (r : Rate) (ind : ImcaIndicators) :
    (if ind.rawBaseBani ≤ 0 then (0 : Rat) else r.exactBani ind.rawBaseBani) =
      r.toRat * max 0 ((ind.vtBani : Rat) - (ind.vsTotalBani : Rat) -
        (ind.iWipAssetsBani : Rat) - (ind.aDepreciationBani : Rat)) := by
  have hRaw : (ind.rawBaseBani : Rat) =
      (ind.vtBani : Rat) - (ind.vsTotalBani : Rat) -
        (ind.iWipAssetsBani : Rat) - (ind.aDepreciationBani : Rat) := by
    unfold ImcaIndicators.rawBaseBani
    simp only [Rat.intCast_sub, Rat.intCast_natCast]
  rw [← hRaw]
  by_cases hle : ind.rawBaseBani ≤ 0
  · have hRat : (ind.rawBaseBani : Rat) ≤ 0 := Rat.intCast_le_intCast.mpr hle
    have hmax : max (0 : Rat) (ind.rawBaseBani : Rat) = 0 := by
      change (if (0 : Rat) ≤ (ind.rawBaseBani : Rat) then (ind.rawBaseBani : Rat) else 0) = 0
      by_cases h0 : (0 : Rat) ≤ (ind.rawBaseBani : Rat)
      · simp only [h0, ↓reduceIte]; exact rat_le_antisymm hRat h0
      · simp [h0]
    simp only [hle, ↓reduceIte, hmax, Rat.mul_zero]
  · have hPos : (0 : Int) ≤ ind.rawBaseBani := by unfold Bani at *; omega
    have hRat : (0 : Rat) ≤ (ind.rawBaseBani : Rat) := Rat.intCast_nonneg.mpr hPos
    have hmax : max (0 : Rat) (ind.rawBaseBani : Rat) = (ind.rawBaseBani : Rat) := by
      change (if (0 : Rat) ≤ (ind.rawBaseBani : Rat) then (ind.rawBaseBani : Rat) else 0) = _
      simp [hRat]
    simp only [hle, ↓reduceIte, hmax, Rate.exactBani, Rat.mul_comm]

/-- End-to-end standalone IMCA scope and floor equivalence between Spec A's `imcaDue` and
    Spec B's `PermittedIMCA` on the shared domain (single entity, BNR present, non-ANRE, aligned sunset). -/
theorem equiv_imca_standalone_end_to_end (f : ProfitFacts) (bnr : BnrRate) (day : Day)
    (cmpTax : Rat)
    (hBnr : f.bnrClosePrevFY = some bnr)
    (hNoAnre : f.isAnreRegulatedOver95Pct = false)
    (hRateEq : (imcaRateForFY f.fy).map Rate.toRat = periodRate f.fy day) :
    let m : ImcaMember := {
      previousVT := (f.prevYearImcaTurnoverBani : Rat)
      previousVs := 0
      currentVT := (f.imcaIndicators.vtBani : Rat)
      currentVs := (f.imcaIndicators.vsTotalBani : Rat)
      qualifyingInvestment := (f.imcaIndicators.iWipAssetsBani : Rat)
      qualifyingDepreciationOutsideI := (f.imcaIndicators.aDepreciationBani : Rat)
    }
    let fb : ImcaFacts := {
      fy := f.fy
      periodDay := day
      closeFX := bnr
      excludedArt15 := f.isArt15ExemptEntity
      regulatedEnergyReceipts := none
      members := [m]
      comparator := .ordinary cmpTax 0 0
    }
    match imcaDue f with
    | .value none => PermittedIMCA fb .outside
    | .value (some floor) =>
        PermittedIMCA fb (if cmpTax < floor then .minimumBinds floor else .ordinaryApplies floor)
    | _ => False := by
  dsimp only
  unfold imcaDue PermittedIMCA
  simp only [hBnr, hNoAnre, Bool.or_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.add_zero, rat_sub_zero, Option.any_none, ne_eq, reduceCtorEq, not_false_eq_true,
    Option.isSome_none, Bool.false_eq_true, false_implies, true_and]
  rw [← hRateEq]
  cases hArt15 : f.isArt15ExemptEntity with
  | true =>
      cases imcaRateForFY f.fy <;> simp
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      cases hR : imcaRateForFY f.fy with
      | none => simp
      | some imcaRate =>
          simp only [Option.map_some]
          rw [← equiv_imca_50m_threshold bnr]
          by_cases hGt : f.prevYearImcaTurnoverBani > (eur50mInBani bnr : Int)
          · have hNotLe : ¬ ((f.prevYearImcaTurnoverBani : Rat) ≤ ((eur50mInBani bnr : Int) : Rat)) := by
              intro hle
              have := Rat.intCast_le_intCast.mp hle
              unfold Bani at *
              omega
            simp only [hGt, hNotLe, decide_false, Bool.false_eq_true, ↓reduceIte, imcaComparison]
            rw [equiv_imca_standalone_formula imcaRate f.imcaIndicators]
          · have hLe : (f.prevYearImcaTurnoverBani : Rat) ≤ ((eur50mInBani bnr : Int) : Rat) :=
              Rat.intCast_le_intCast.mpr (by unfold Bani at *; omega)
            simp only [hGt, hLe, decide_true, ↓reduceIte]

/-! ### 1.7 Art. 52(1)-(4),(7) Mid-Year Microenterprise Exit Quarter -/

/-- Maps Spec A's `MicroQuarterExit` to Spec B's consecutive quarter ordinal (`Option Nat`),
    where Q4's next-year switch corresponds to `some 5 = some (4 + 1)`. -/
def exitToQuarterNat : MicroQuarterExit → Option Nat
  | .staysMicro => none
  | .switchToProfitFrom q _ => some q.toNat
  | .switchToProfitNextYear _ => some 5

private theorem quarter_next_toNat (q : Quarter) :
    match q.next with
    | some nq => nq.toNat = q.toNat + 1
    | none => q.toNat + 1 = 5 := by
  cases q <;> rfl

/-- Universal equivalence of Art. 52(1)-(4),(7) & Art. 48(2^3),(3) mid-year exit quarter on the shared domain
    (same quarter, inactivity flag, non-BNR triggers, employee-loss/cure flag, and matching YTD total). -/
theorem equiv_art52_midyear_exit_quarter
    (inTempInactivity : Bool) (fx : BnrRate) (ev : MicroQuarterEvents) (fb : QuarterEvents)
    (hQ : fb.quarter = ev.quarter.toNat)
    (hInact : fb.temporarilyInactiveOnRegister = inTempInactivity)
    (hFx : fb.previousCloseFX = fx)
    (hLate : fb.accountsRequiredAndLate = ev.failedAnnualStatementsDeadline)
    (hExcl : fb.beganArt47_3_f_to_i = ev.startedExcludedActivityFI)
    (hMulti : fb.selectedToExitUnder52_7 = ev.designatedExitMultiMicro)
    (hEmp : (fb.lostStaffCondition && !(fb.wasSingleEmployee && fb.replacement.any validReplacement)) =
              ev.employeeLostUnreplaced)
    (hNew90 : fb.newEntity90DayDeadlineMissed = ev.newEntity90DayExpiredNoEmp)
    (hNodup : (fb.ytdRevenue.candidates.map Candidate.id).Nodup)
    (hNoSelf : fb.ytdRevenue.subject ∉ fb.ytdRevenue.candidates.map Candidate.id)
    (hTotal : fb.ytdRevenue.ownExitMeasureYtd +
        (fb.ytdRevenue.candidates.map (linkedAmount .exitYtd fb.ytdRevenue)).sum =
      (ev.cumulatedTurnover.forMidYearCap : Rat) + (ev.linkedNormPfaAnnualBani : Rat) / 4) :
    ∃ exitA,
      evalMicroQuarterExit inTempInactivity (some fx) ev = .value exitA ∧
      PermittedMicroExit fb (exitToQuarterNat exitA) := by
  unfold evalMicroQuarterExit PermittedMicroExit PermittedLinkedRevenue
  rw [hQ, hInact, hFx, hLate, hExcl, hMulti, hEmp, hNew90, hTotal]
  cases inTempInactivity with
  | true =>
      exact ⟨.staysMicro, rfl, ⟨hNodup, hNoSelf, rfl⟩, rfl⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h1 : ev.startedExcludedActivityFI with
      | true =>
          refine ⟨.switchToProfitFrom ev.quarter .excludedActivityFI_52_4, rfl, ⟨hNodup, hNoSelf, trivial⟩, ?_⟩
          simp [exitToQuarterNat]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
          cases h2 : ev.failedAnnualStatementsDeadline with
          | true =>
              refine ⟨.switchToProfitFrom ev.quarter .lateFinancialStatements_52_2, rfl, ⟨hNodup, hNoSelf, trivial⟩, ?_⟩
              simp [exitToQuarterNat]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
              cases h3 : ev.designatedExitMultiMicro with
              | true =>
                  refine ⟨.switchToProfitFrom ev.quarter .multiMicroShareholder_52_7, rfl, ⟨hNodup, hNoSelf, trivial⟩, ?_⟩
                  simp [exitToQuarterNat]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
                  unfold breachesMidYear100kCap
                  by_cases h4 : (ev.cumulatedTurnover.forMidYearCap : Rat) +
                      (ev.linkedNormPfaAnnualBani : Rat) / 4 > (eur100kInBani fx : Rat)
                  · refine ⟨.switchToProfitFrom ev.quarter .turnoverOver100k_52_1, ?_, ⟨hNodup, hNoSelf, trivial⟩, ?_⟩
                    · simp [h4]
                    · simp [h4, exitToQuarterNat]
                  · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
                    cases h5 : ev.employeeLostUnreplaced with
                    | true =>
                        have hNext := quarter_next_toNat ev.quarter
                        cases hN : ev.quarter.next with
                        | some nq =>
                            rw [hN] at hNext
                            refine ⟨.switchToProfitFrom nq .employeeLost_52_3, rfl, ⟨hNodup, hNoSelf, trivial⟩, ?_⟩
                            simp [exitToQuarterNat, hNext]
                        | none =>
                            rw [hN] at hNext
                            refine ⟨.switchToProfitNextYear .employeeLost_52_3, rfl, ⟨hNodup, hNoSelf, trivial⟩, ?_⟩
                            simp [exitToQuarterNat, hNext]
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
                        cases h6 : ev.newEntity90DayExpiredNoEmp with
                        | true =>
                            have hNext := quarter_next_toNat ev.quarter
                            cases hN : ev.quarter.next with
                            | some nq =>
                                rw [hN] at hNext
                                refine ⟨.switchToProfitFrom nq .newEntityMissed90Days_48_3, rfl, ⟨hNodup, hNoSelf, trivial⟩, ?_⟩
                                simp [exitToQuarterNat, hNext]
                            | none =>
                                rw [hN] at hNext
                                refine ⟨.switchToProfitNextYear .newEntityMissed90Days_48_3, rfl, ⟨hNodup, hNoSelf, trivial⟩, ?_⟩
                                simp [exitToQuarterNat, hNext]
                        | false =>
                            exact ⟨.staysMicro, rfl, ⟨hNodup, hNoSelf, trivial⟩, rfl⟩

/-! ### 1.8 Art. 47(1^1)(d) Appointment Rights on PFA — Universal Agreement Proof -/

/-- Both Spec A and Spec B independently agree on Art. 47(1^1)(d): board/administrator appointment rights
    alone NEVER link a shareholder's PFA unless the shareholder holds strictly `> 25%` stake/votes! -/
theorem equiv_art47_1_1_d_appointment_rights_agree
    (shareNum shareDen : Nat) (hPos : 0 < shareDen) (appoint : Bool) :
    let gA : LinkedEntityGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 1000 },
        { id := 2, kind := .pfaUnincorporated, turnoverBani := 500 }
      ]
      controls := [
        { holder := 9, target := 1, shareNum := shareNum, shareDen := shareDen,
          shareDen_pos := hPos, canAppointBoard := appoint }
      ]
      pfaLinks := [(9, 2)]
    }
    let fB : RevenueFacts := {
      subject := 1
      owners := [{ holder := 9, percent := (shareNum : Rat) * 100 / (shareDen : Rat),
                   appointOrRemove := appoint }]
      ownAccountingTurnover := 1000
      ownExitMeasureYtd := 1000
      candidates := [{ id := 2, business := .actualPfa 9 500 }]
    }
    gA.linkedLitD 1 2 = operatorLink fB 9 ∧
    (shareNum * 4 ≤ shareDen → gA.linkedLitD 1 2 = false ∧ operatorLink fB 9 = false) := by
  dsimp only
  unfold LinkedEntityGraph.linkedLitD LinkedEntityGraph.isRoLegal LinkedEntityGraph.isPfa
    LinkedEntityGraph.hasOver25Share ControlEdge.exceeds25Pct operatorLink
  simp only [List.any_cons, List.any_nil, Bool.or_false, BEq.refl, Bool.and_true, Bool.true_and]
  have h12 : (1 == 2) = false := by decide +kernel
  have h21 : (2 == 1) = false := by decide +kernel
  simp only [h12, h21, Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_and]
  have hDenPosRat : (0 : Rat) < (shareDen : Rat) := Rat.natCast_lt_natCast.mpr hPos
  have hPctIff : shareNum * 4 > shareDen ↔ (25 : Rat) < (shareNum : Rat) * 100 / (shareDen : Rat) := by
    constructor
    · intro hgt
      have hMul : (25 : Rat) * (shareDen : Rat) < (shareNum : Rat) * 100 := by
        have hnat : 25 * shareDen < shareNum * 100 := by omega
        have hcast : ((25 * shareDen : Nat) : Rat) < ((shareNum * 100 : Nat) : Rat) :=
          Rat.natCast_lt_natCast.mpr hnat
        simpa [Rat.natCast_mul] using hcast
      have hne : (shareDen : Rat) ≠ 0 := fun h0 => by
        rw [h0] at hDenPosRat; exact absurd hDenPosRat (by decide +kernel)
      have h2 : (25 : Rat) * (shareDen : Rat) < ((shareNum : Rat) * 100 / (shareDen : Rat)) * (shareDen : Rat) := by
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one]
        exact hMul
      exact Rat.lt_of_mul_lt_mul_right h2 (Rat.le_of_lt hDenPosRat)
    · intro hlt
      have h2 : (25 : Rat) * (shareDen : Rat) < ((shareNum : Rat) * 100 / (shareDen : Rat)) * (shareDen : Rat) :=
        Rat.mul_lt_mul_of_pos_right hlt hDenPosRat
      have hne : (shareDen : Rat) ≠ 0 := fun h0 => by
        rw [h0] at hDenPosRat; exact absurd hDenPosRat (by decide +kernel)
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one] at h2
      have hcast : ((25 * shareDen : Nat) : Rat) < ((shareNum * 100 : Nat) : Rat) := by
        simpa [Rat.natCast_mul] using h2
      have hnat : 25 * shareDen < shareNum * 100 := Rat.natCast_lt_natCast.mp hcast
      omega
  constructor
  · by_cases h : shareNum * 4 > shareDen
    · have hr := hPctIff.mp h
      simp [h, hr]
    · have hr : ¬ ((25 : Rat) < (shareNum : Rat) * 100 / (shareDen : Rat)) := fun x => h (hPctIff.mpr x)
      simp [h, hr]
  · intro hle
    have hnot : ¬ (shareNum * 4 > shareDen) := by omega
    have hr : ¬ ((25 : Rat) < (shareNum : Rat) * 100 / (shareDen : Rat)) := fun x => hnot (hPctIff.mpr x)
    simp [hnot, hr]

/-- Concrete kernel-checked witness of Art. 47(1^1)(d) agreement: at exact 25% + appointment rights,
    NEITHER Spec A nor Spec B cumulates the shareholder's PFA turnover. -/
theorem witness_art47_1_1_d_agreement :
    let gA : LinkedEntityGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 1000000 },
        { id := 2, kind := .pfaUnincorporated, turnoverBani := 500000 }
      ]
      controls := [
        { holder := 9, target := 1, shareNum := 25, shareDen := 100,
          shareDen_pos := by omega, canAppointBoard := true }
      ]
      pfaLinks := [(9, 2)]
    }
    let fB : RevenueFacts := {
      subject := 1
      owners := [{ holder := 9, percent := 25, appointOrRemove := true }]
      ownAccountingTurnover := 1000000
      ownExitMeasureYtd := 1000000
      candidates := [{ id := 2, business := .actualPfa 9 500000 }]
    }
    gA.cumulatedTurnoverOneHop 1 = 1000000 ∧
    gA.cumulatedTurnoverClosure 1 = 1000000 ∧
    PermittedLinkedRevenue .entry fB 1000000 := by
  decide +kernel

/-! ## 2. Separating Counterexample Theorems (Genuine Statutory & Modeling Divergences) -/

private def fx5 : BnrRate := ⟨50000, by decide⟩ -- 5.0000 RON/EUR -> 100k EUR = 50,000,000 bani

/-- **Divergence 1 — Art. 52(5^2) Quarterly PFA Income Norm (Q2 cumulative vs single 1/4):**
    Own Q2 YTD turnover = 440,000 RON (`44,000,000` bani); linked norm PFA annual norm = 200,000 RON (`20,000,000` bani).
    - Spec A (literal reading): adds `annualNorm / 4 = 50,000 RON` -> `490,000 ≤ 500,000` -> `.staysMicro`.
    - Spec B (cumulative Q2 reading, `prior = 50,000 RON`): adds `prior + annualNorm / 4 = 100,000 RON` -> `540,000 > 500,000` -> exits in Q2 (`some 2`). -/
theorem divergence1_art52_5_2_quarterly_norm_pfa :
    let evA : MicroQuarterEvents := {
      quarter := .q2
      cumulatedTurnover := { accountingTurnoverBani := 44000000 }
      linkedNormPfaAnnualBani := 20000000
    }
    let revB : RevenueFacts := {
      subject := 1
      owners := [{ holder := 9, percent := 100, appointOrRemove := false }]
      ownAccountingTurnover := 44000000
      ownExitMeasureYtd := 44000000
      candidates := [{ id := 2, business := .normPfa 9 20000000 5000000 }]
    }
    let evB : QuarterEvents := {
      quarter := 2
      temporarilyInactiveOnRegister := false
      ytdRevenue := revB
      previousCloseFX := fx5
      accountsRequiredAndLate := false
      beganArt47_3_f_to_i := false
      selectedToExitUnder52_7 := false
      lostStaffCondition := false
      wasSingleEmployee := false
      replacement := none
      newEntity90DayDeadlineMissed := false
    }
    evalMicroQuarterExit false (some fx5) evA = .value .staysMicro ∧
    PermittedMicroExit evB (some 2) := by
  decide +kernel

/-- **Divergence 2 — Art. 47(1^1) Multi-Hop Transitivity (A → 50% → B → 50% → C, effective indirect A→C = 25% ≤ 25%):**
    Each of A, B, C has 200,000 RON (`20,000,000` bani) turnover; 100k EUR cap = 500,000 RON (`50,000,000` bani).
    - Spec A (`useTransitiveLinkedClosure := true`): transitive closure includes C -> `60,000,000 > 50,000,000` -> `.ineligible [.turnoverOver100kEur]`.
    - Spec B (1-hop effective indirect holding: A holds 50% of B and only 25% indirect in C): excludes C -> `40,000,000 ≤ 50,000,000` -> `allowed = true`.
    - Note: Spec A's default (`useTransitiveLinkedClosure := false`) agrees with Spec B (`40,000,000`, `.eligible`). -/
theorem divergence2_art47_1_1_multihop_transitivity :
    let gA : LinkedEntityGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 20000000 },
        { id := 2, kind := .romanianLegalPerson, turnoverBani := 20000000 },
        { id := 3, kind := .romanianLegalPerson, turnoverBani := 20000000 }
      ]
      controls := [
        { holder := 1, target := 2, shareNum := 50, shareDen := 100, shareDen_pos := by omega },
        { holder := 2, target := 3, shareNum := 50, shareDen := 100, shareDen_pos := by omega }
      ]
      pfaLinks := []
    }
    let factsA_closure : MicroFacts := {
      entityId := 1, taxYear := 2026, isRomanianLegalPerson := true, optedIn := true,
      contracts := [.fullTimeCIM], minWageBani := 405000, linkedGraph := gA,
      useTransitiveLinkedClosure := true, bnrClosePrevFY := some fx5
    }
    let factsA_oneHop : MicroFacts := { factsA_closure with useTransitiveLinkedClosure := false }
    let revB : RevenueFacts := {
      subject := 1, owners := [], ownAccountingTurnover := 20000000, ownExitMeasureYtd := 20000000,
      candidates := [
        { id := 2, business := .romanianCompany 20000000 [{ holder := 1, percent := 50 }] },
        { id := 3, business := .romanianCompany 20000000 [{ holder := 2, percent := 50 },
                                                         { holder := 1, percent := 25 }] }
      ]
    }
    let entryB : MicroEntry := {
      romanianLegalPerson := true, sector := .ordinary, nonPublicCapital := true,
      shareholderChoices := [],
      route := .annual 2026 revB fx5 false (.current ⟨1, [], [], 405000⟩) true true none true
    }
    gA.cumulatedTurnoverClosure 1 = 60000000 ∧
    evalMicroEligibility factsA_closure = .value (.ineligible [.turnoverOver100kEur]) ∧
    gA.cumulatedTurnoverOneHop 1 = 40000000 ∧
    evalMicroEligibility factsA_oneHop = .value .eligible ∧
    PermittedLinkedRevenue .entry revB 40000000 ∧
    PermittedMicroEligibility entryB true := by
  decide +kernel

/-- **Divergence 3 — Art. 48(2^2) HoReCa Legacy "Once-in-a-Lifetime" Condition (Dangling Cross-Reference):**
    Art. 48(2^2) still cites a "never previously micro" condition in Art. 48(2) that was removed from Art. 48(2) in 2026.
    - Spec A omits an Art. 48(2^2) gate -> `.value .eligible`.
    - Spec B enforces `legacyArt48_2_2ConditionSatisfied : Bool` -> `allowed = false` when `false`. -/
theorem divergence3_art48_2_2_horeca_legacy_gate :
    let gA : LinkedEntityGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 }]
      controls := [], pfaLinks := []
    }
    let factsA : MicroFacts := {
      entityId := 1, taxYear := 2026, isRomanianLegalPerson := true, optedIn := true,
      contracts := [.fullTimeCIM], minWageBani := 405000, linkedGraph := gA,
      bnrClosePrevFY := some fx5
    }
    let revB : RevenueFacts := ⟨1, [], 10000000, 10000000, []⟩
    let entryB : MicroEntry := {
      romanianLegalPerson := true, sector := .ordinary, nonPublicCapital := true,
      shareholderChoices := [],
      route := .annual 2026 revB fx5 false (.current ⟨1, [], [], 405000⟩) true true none false
    }
    evalMicroEligibility factsA = .value .eligible ∧
    PermittedMicroEligibility entryB false := by
  decide +kernel

/-- **Divergence 4 — Art. 47(1)(i) & Art. 48(2) FY 2026 March 31 Late-Filing Concession:**
    For FY 2026, annual statements filed after the statutory accounting deadline (`filedOnTime = false`)
    but on or before `2026-03-31` satisfy Art. 47(1)(i) under Art. 48(2) sentence 2.
    - Spec B explicitly models `y == 2026 && filed.any (· ≤ ymd 2026 3 31)` -> `allowed = true`.
    - Spec A takes a single pre-evaluated `annualStatementsFiledOnTime : Bool`, so passing raw `false`
      yields `.ineligible [.lateAnnualFinancialStatements]`. -/
theorem divergence4_art48_2_2026_march31_filing_grace :
    let gA : LinkedEntityGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 }]
      controls := [], pfaLinks := []
    }
    let factsA : MicroFacts := {
      entityId := 1, taxYear := 2026, isRomanianLegalPerson := true, optedIn := true,
      contracts := [.fullTimeCIM], minWageBani := 405000,
      hasFilingObligation := true, annualStatementsFiledOnTime := false,
      linkedGraph := gA, bnrClosePrevFY := some fx5
    }
    let revB : RevenueFacts := ⟨1, [], 10000000, 10000000, []⟩
    let entryB : MicroEntry := {
      romanianLegalPerson := true, sector := .ordinary, nonPublicCapital := true,
      shareholderChoices := [],
      route := .annual 2026 revB fx5 false (.current ⟨1, [], [], 405000⟩)
        true false (some (ymd 2026 3 31)) true
    }
    evalMicroEligibility factsA = .value (.ineligible [.lateAnnualFinancialStatements]) ∧
    PermittedMicroEligibility entryB true := by
  decide +kernel

/-- **Divergence 5 — Art. 18^1(14) Regulated Energy > 95% Exclusion Boundary (Computed Ratio vs Opaque Bool):**
    At exact 95% regulated energy receipts (`e = 95/100 * turnover`), Art. 18^1(14) requires strictly `> 95%`.
    - Spec B explicitly computes `100 * e > 95 * turnover` -> NOT excluded at exact 95% (`.minimumBinds 5000`),
      excluded at `95% + 1` (`.outside`).
    - Spec A takes an unchecked Boolean `isAnreRegulatedOver95Pct`, so an upstream `≥ 95%` misclassification
      flips Spec A to `.value none` with no internal ratio guard. -/
theorem divergence5_art18_1_14_energy_95pct_boundary :
    let turn : Nat := 25000000001
    let exact95 : Rat := (turn : Rat) * 95 / 100
    let imcaB : ImcaFacts := {
      fy := calendarFY 2026
      periodDay := ymd 2026 6 30
      closeFX := fx5
      excludedArt15 := false
      regulatedEnergyReceipts := some exact95
      members := [⟨(turn : Rat), 0, 2000000, 300000, 500000, 200000⟩]
      comparator := .ordinary 4000 0 0
    }
    let imcaA_misclassified : ProfitFacts := {
      fy := calendarFY 2026
      isAnreRegulatedOver95Pct := true -- e.g. caller mistakenly used ≥ 95%
      prevYearImcaTurnoverBani := (turn : Int)
      bnrClosePrevFY := some fx5
      resultInputs := { accountingRevenues := 2000000, accountingExpenses := 1975000 }
      imcaIndicators := { vtBani := 2000000, vsNonTaxable23_24 := 300000,
                          iWipAssetsBani := 500000, aDepreciationBani := 200000 }
    }
    PermittedIMCA imcaB (.minimumBinds 5000) ∧
    PermittedIMCA { imcaB with regulatedEnergyReceipts := some (exact95 + 1) } .outside ∧
    imcaDue imcaA_misclassified = .value none := by
  decide +kernel

/-- **Divergence 6 — Art. 53 Negative Microenterprise Base Clamping:**
    When Art. 53(1) exclusions exceed total revenues (e.g., 1,000 bani revenue and 1,500 bani subsidy deduction):
    - Spec A clamps `taxableBaseBani` to `0` (`microTaxDueRat = 0`).
    - Spec B leaves `microBase` unclamped (`-500` bani, `microTax = -5` bani), assuming a non-negative precondition. -/
theorem divergence6_art53_negative_base_floor :
    let bA : Art53Base := { totalRevenuesAnySource := 1000, d_d_subsidies := 1500 }
    let bB : MicroBase := toMicroBase bA false
    bA.taxableBaseBani false = 0 ∧
    microTaxDueRat bA false = 0 ∧
    microBase bB = (-500 : Rat) ∧
    microTax bB = (-5 : Rat) := by
  decide +kernel

/-- **Divergence 7 — Art. 18^1(17) Modified FY Ending on 2027-12-31 (`endDayExcl = 2028-01-01` vs `endYear = 2028`):**
    Because `modifiedFY` sets `endYear := ey`, a modified FY whose last inclusive day is `2027-12-31`
    has half-open `endDayExcl = ymd 2028 1 1` and `endYear = 2028`:
    - For `modifiedFY 2026 12 31 2028 1 1`, Spec A checks `endYear ≤ 2027` -> `none`, while Spec B checks
      `endDayExcl ≤ ymd 2028 1 1` -> `some (1/200)` (0.5%).
    - For a 2027-start stub `modifiedFY 2027 4 1 2028 1 1`, Spec A gives `none`, while Spec B falls through
      `startYear == 2026` to the `else` branch and returns `some (1/100)` (1%)! -/
theorem divergence7_art18_1_17_modified_fy_end_boundary :
    let fy26 : FiscalYear := modifiedFY 2026 12 31 2028 1 1
    let fy27stub : FiscalYear := modifiedFY 2027 4 1 2028 1 1
    let day := ymd 2027 6 30
    imcaRateForFY fy26 = none ∧
    periodRate fy26 day = some (1 / 200) ∧
    imcaRateForFY fy27stub = none ∧
    periodRate fy27stub day = some (1 / 100) := by
  decide +kernel

/-- **Divergence 8 — Art. 48(3^2) Resumed Activity from Temporary Inactivity (Turnover Cap Applicability):**
    Art. 48(3^2) requires meeting Art. 47(1) lit. d), h), i) plus lit. g) within 30 days, omitting lit. c) (100k EUR cap).
    - Spec B (`EntryRoute.resumeActivity`): checks only `common && filed && byDay 30 days` -> `allowed = true`.
    - Spec A (`evalMicroEligibility` with `employeeGrace := .resumedFromInactivity 15`): still tests the
      100,000 EUR turnover cap -> `.ineligible [.turnoverOver100kEur]`. -/
theorem divergence8_art48_3_2_resumed_activity_turnover_check :
    let gA : LinkedEntityGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 60000000 }]
      controls := [], pfaLinks := []
    }
    let factsA : MicroFacts := {
      entityId := 1, taxYear := 2026, isRomanianLegalPerson := true, optedIn := true,
      contracts := [], minWageBani := 405000,
      employeeGrace := .resumedFromInactivity 15,
      annualStatementsFiledOnTime := true,
      linkedGraph := gA, bnrClosePrevFY := some fx5
    }
    let entryB : MicroEntry := {
      romanianLegalPerson := true, sector := .ordinary, nonPublicCapital := true,
      shareholderChoices := [],
      route := .resumeActivity true (some 15)
    }
    evalMicroEligibility factsA = .value (.ineligible [.turnoverOver100kEur]) ∧
    PermittedMicroEligibility entryB true := by
  decide +kernel

/-- **Divergence 9 — Art. 18^1(5) Comparison Tax Clamping When IMCA Floor Is Zero:**
    When `VT - Vs - I - A ≤ 0` (`floor = 0`) and `otherSpecialLawDeductions > stdTaxBeforeCredits`
    (e.g., `stdTax = 160`, `other = 200`):
    - Spec A clamps `cmpTax = ratNonNeg (160 - 200) = 0`, checks `0 < 0` (`false`) -> `imcaApplied = false`.
    - Spec B leaves `160 - 0 - 200 = -40` unclamped, checks `-40 < 0` (`true`) -> `.minimumBinds 0`. -/
theorem divergence9_art18_1_5_negative_comparison_tax_at_zero_floor :
    let fA : ProfitFacts := {
      fy := calendarFY 2026
      prevYearImcaTurnoverBani := 30000000000
      bnrClosePrevFY := some fx5
      resultInputs := { accountingRevenues := 1000, accountingExpenses := 0 } -- profit = 1000 -> 16% = 160
      imcaIndicators := { vtBani := 1000, iWipAssetsBani := 1000 }            -- rawBase = 0 -> floor = 0
      otherSpecialLawDeductionsBani := 200
    }
    let fB : ImcaFacts := {
      fy := calendarFY 2026
      periodDay := ymd 2026 6 30
      closeFX := fx5
      excludedArt15 := false
      regulatedEnergyReceipts := none
      members := [⟨30000000000, 0, 1000, 0, 1000, 0⟩]
      comparator := .ordinary 160 0 200
    }
    (match profitTaxDueCore fA with
      | .value out => out.imcaGrossRat == some 0 && !out.imcaApplied
      | _ => false) = true ∧
    PermittedIMCA fB (.minimumBinds 0) := by
  decide +kernel

end RoFiscal.L2.TitleII_III_Equiv
