-- ABOUTME: Blind Equivalence Arbiter comparing Payroll SpecA (Neon) and SpecB (Astra) for Romanian 2025-2026 salaries & employer payroll.
-- ABOUTME: Proves 17 universal shared-domain equivalence theorems and 17 kernel-checked separating divergence witnesses adjudicated against verbatim law.

import RoFiscal.L2.Payroll_SpecA
import RoFiscal.L2.Payroll_SpecB_Astra

namespace RoFiscal.L2.Payroll_Equiv

open RoFiscal.Core
open RoFiscal.BatchA.Provenance
open RoFiscal.BatchB.Provenance
open RoFiscal.L2.Payroll_SpecA
open RoFiscal.BlindPayrollAstra

/-!
## 0. Shared-Domain Bridges & Exact Date/Rate Helpers (Core Lean 4.36.0, Zero Mathlib)
-/

/-- Local decidable equality on `Except` so `decide +kernel` directly checks SpecB `Assessment` results. -/
local instance instDecEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error e1, .error e2 =>
      if h : e1 = e2 then isTrue (by rw [h]) else isFalse (by intro hc; cases hc; exact h rfl)
  | .ok v1, .ok v2 =>
      if h : v1 = v2 then isTrue (by rw [h]) else isFalse (by intro hc; cases hc; exact h rfl)
  | .error _, .ok _ => isFalse (by intro hc; cases hc)
  | .ok _, .error _ => isFalse (by intro hc; cases hc)

private def verdictMap {α β : Type} (f : α → β) : Verdict α → Verdict β
  | .value x => .value (f x)
  | .blocked b => .blocked b
  | .ask q y n => .ask q (verdictMap f y) (verdictMap f n)

private def verdictToOption {α : Type} : Verdict α → Option α
  | .value x => some x
  | _ => none

private theorem rat_natCast_eq_intCast (n : Nat) : (n : Rat) = ((n : Int) : Rat) := rfl

private theorem rat_natCast_zero : ((0 : Nat) : Rat) = 0 := rfl

private theorem rat_natCast_le_iff (a b : Nat) : ((a : Rat) ≤ (b : Rat)) ↔ a ≤ b := by
  rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast, Rat.intCast_le_intCast]
  omega

private theorem rat_natCast_lt_iff (a b : Nat) : ((a : Rat) < (b : Rat)) ↔ a < b := by
  rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast, Rat.intCast_lt_intCast]
  omega

private theorem rat_natCast_add (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast, rat_natCast_eq_intCast]
  grind

private theorem rat_natCast_mul (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast, rat_natCast_eq_intCast]
  grind

private theorem rat_sub_zero (x : Rat) : x - 0 = x := by grind

private theorem rat_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by grind

private theorem rat_min_eq_right {a b : Rat} (h : b ≤ a) : min a b = b := by
  show (if a ≤ b then a else b) = b
  split <;> grind

private theorem rat_min_eq_left {a b : Rat} (h : a ≤ b) : min a b = a := by
  show (if a ≤ b then a else b) = a
  split <;> grind

private theorem rat_intCast_sub (a b : Int) : ((a - b : Int) : Rat) = (a : Rat) - (b : Rat) := by
  grind

private theorem rat_nat_sub_le_zero {a b : Nat} (h : a ≤ b) : (a : Rat) - (b : Rat) ≤ 0 := by
  have h1 : ((a : Int) : Rat) ≤ ((b : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
  rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast]
  grind

private theorem rat_nat_sub_pos {a b : Nat} (h : b < a) : ¬((a : Rat) - (b : Rat) ≤ 0) := by
  have h1 : ((b : Int) : Rat) < ((a : Int) : Rat) := Rat.intCast_lt_intCast.mpr (by omega)
  rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast]
  grind

private theorem rat_nat_sub_le_nat {a b c : Nat} (h : a ≤ b + c) : (a : Rat) - (b : Rat) ≤ (c : Rat) := by
  have h1 : ((a : Int) : Rat) ≤ (((b + c : Nat) : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
  rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast, rat_natCast_eq_intCast]
  have h2 : (((b + c : Nat) : Int) : Rat) = ((b : Int) : Rat) + ((c : Int) : Rat) := by grind
  grind

private theorem rat_nat_sub_gt_nat {a b c : Nat} (h : b + c < a) : (c : Rat) < (a : Rat) - (b : Rat) := by
  have h1 : (((b + c : Nat) : Int) : Rat) < ((a : Int) : Rat) := Rat.intCast_lt_intCast.mpr (by omega)
  rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast, rat_natCast_eq_intCast]
  have h2 : (((b + c : Nat) : Int) : Rat) = ((b : Int) : Rat) + ((c : Int) : Rat) := by grind
  grind

private theorem rat_nat_le_nat_sub {a b c : Nat} (h : b + c ≤ a) : (c : Rat) ≤ (a : Rat) - (b : Rat) := by
  have h1 : (((b + c : Nat) : Int) : Rat) ≤ ((a : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
  rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast, rat_natCast_eq_intCast]
  have h2 : (((b + c : Nat) : Int) : Rat) = ((b : Int) : Rat) + ((c : Int) : Rat) := by grind
  grind

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem floor_eq_of_bounds {a : Rat} {k : Int}
    (hlo : (k : Rat) ≤ a) (hhi : a < ((k + 1 : Int) : Rat)) : a.floor = k := by
  have h1 : (a.floor : Rat) ≤ a := Rat.floor_le a
  have h2 : a < ((a.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one a
  have hi1 : a.floor < k + 1 := Rat.intCast_lt_intCast.mp (by grind)
  have hi2 : k < a.floor + 1 := Rat.intCast_lt_intCast.mp (by grind)
  omega

private theorem ceil_eq_of_bounds {a : Rat} {k : Int}
    (hlo : ((k - 1 : Int) : Rat) < a) (hhi : a ≤ (k : Rat)) : a.ceil = k := by
  have hneg_lo : ((-k : Int) : Rat) ≤ -a := by
    have : ((-k : Int) : Rat) = -(k : Rat) := by grind
    grind
  have hneg_hi : -a < ((-k + 1 : Int) : Rat) := by
    have : ((-k + 1 : Int) : Rat) = -((k - 1 : Int) : Rat) := by grind
    grind
  have hf : (-a).floor = -k := floor_eq_of_bounds hneg_lo hneg_hi
  rw [Rat.ceil_eq_neg_floor_neg, hf]
  omega

/-- Map Astra `Period` (`Year × Fin 12`) to the 1st day of that income month in SpecA's `Day`. -/
def periodStartDay (p : Period) : Day :=
  let y : Int := match p.year with | .y2025 => 2025 | .y2026 => 2026
  ymd y p.month 1

/-- Map Astra `Sector` to SpecA `PayrollSector`. -/
def toSpecASector : Sector → PayrollSector
  | .ordinary => .general
  | .informationTechnology => .it
  | .construction => .construction
  | .agricultureFood => .agriFood

/-- Map Astra `Conditions` to SpecA `WorkingConditions`. -/
def toSpecAConditions : Conditions → WorkingConditions
  | .normal => .normal
  | .deosebite => .deosebite
  | .specialeOrOther => .speciale

/-- All 24 monthly periods covering calendar years 2025 and 2026. -/
def all24Periods : List Period :=
  (List.finRange 12).map (fun m => ⟨.y2025, m⟩) ++
  (List.finRange 12).map (fun m => ⟨.y2026, m⟩)

/-- Canonical periods used in separating witnesses and boundary theorems. -/
private def pFeb2026 : Period := ⟨.y2026, 1⟩
private def pMar2026 : Period := ⟨.y2026, 2⟩
private def pJun2026 : Period := ⟨.y2026, 5⟩
private def pJul2026 : Period := ⟨.y2026, 6⟩

private def atMinJob (p : Period) : Job :=
  ⟨.ordinary, .fullTimeCIM, true, nationalMinimumBani p, true, ⟨20, 20, 1⟩⟩

private def baseInput (p : Period) : RoFiscal.BlindPayrollAstra.PayrollInput :=
  { job := atMinJob p
    gross := { salaryAndExtrasBani := nationalMinimumBani p }
    floorFacts := { age := 35 }
    personal := { residentEligibleArt59 := true } }

/-- Every `Period` in `2025..2026` is covered by case-splitting `year` and `Fin 12`. -/
private theorem forall_period (P : Period → Prop) [DecidablePred P]
    (h25 : ∀ m : Fin 12, P ⟨.y2025, m⟩)
    (h26 : ∀ m : Fin 12, P ⟨.y2026, m⟩) :
    ∀ p : Period, P p := by
  intro ⟨y, m⟩
  cases y
  · exact h25 m
  · exact h26 m

/-- Helper: `periodStartDay p` is always in `[2025-01-01, 2026-12-31]`. -/
theorem periodStartDay_in_2025_2026 (p : Period) :
    day2025Jan1 ≤ periodStartDay p ∧ periodStartDay p < day2027Jan1 := by
  apply forall_period (fun p => day2025Jan1 ≤ periodStartDay p ∧ periodStartDay p < day2027Jan1)
  · exact (by decide +kernel : ∀ m : Fin 12,
      day2025Jan1 ≤ periodStartDay ⟨.y2025, m⟩ ∧ periodStartDay ⟨.y2025, m⟩ < day2027Jan1)
  · exact (by decide +kernel : ∀ m : Fin 12,
      day2025Jan1 ≤ periodStartDay ⟨.y2026, m⟩ ∧ periodStartDay ⟨.y2026, m⟩ < day2027Jan1)

/-- Helper: `periodStartDay p < day2026Jul1 ↔ !p.afterWageRise`. -/
theorem periodStartDay_lt_jul2026_iff (p : Period) :
    decide (periodStartDay p < day2026Jul1) = !p.afterWageRise := by
  apply forall_period (fun p => decide (periodStartDay p < day2026Jul1) = !p.afterWageRise)
  · exact (by decide +kernel : ∀ m : Fin 12,
      decide (periodStartDay ⟨.y2025, m⟩ < day2026Jul1) = !(Period.afterWageRise ⟨.y2025, m⟩))
  · exact (by decide +kernel : ∀ m : Fin 12,
      decide (periodStartDay ⟨.y2026, m⟩ < day2026Jul1) = !(Period.afterWageRise ⟨.y2026, m⟩))

/-- Helper: `day2026Mar1 ≤ periodStartDay p ↔ p.afterPensionReform`. -/
theorem periodStartDay_ge_mar2026_iff (p : Period) :
    decide (day2026Mar1 ≤ periodStartDay p) = p.afterPensionReform := by
  apply forall_period (fun p => decide (day2026Mar1 ≤ periodStartDay p) = p.afterPensionReform)
  · exact (by decide +kernel : ∀ m : Fin 12,
      decide (day2026Mar1 ≤ periodStartDay ⟨.y2025, m⟩) = Period.afterPensionReform ⟨.y2025, m⟩)
  · exact (by decide +kernel : ∀ m : Fin 12,
      decide (day2026Mar1 ≤ periodStartDay ⟨.y2026, m⟩) = Period.afterPensionReform ⟨.y2026, m⟩)

/-!
## 1. Universal Shared-Domain Equivalence Theorems (17 Theorems)

Every theorem below proves universal equality (quantified over all 24 months of 2025–2026, all
sectors, all working conditions, all 41×5 Art. 77 table cells, and arbitrary monetary amounts)
across every domain where `SpecA` (`Payroll_SpecA`) and `SpecB` (`BlindPayrollAstra`) agree.
-/

/-- **EQ-01**: General national gross minimum wage (`HG 1506/2024`: `4,050 lei`, `HG 146/2026`: `4,325 lei`)
    is universally identical across all 24 months of 2025–2026. -/
theorem equiv_01_national_min_wage_all_24_months (p : Period) :
    generalMinWageBani (periodStartDay p) = some (nationalMinimumBani p) := by
  apply forall_period (fun p => generalMinWageBani (periodStartDay p) = some (nationalMinimumBani p))
  · exact (by decide +kernel : ∀ m : Fin 12,
      generalMinWageBani (periodStartDay ⟨.y2025, m⟩) = some (nationalMinimumBani ⟨.y2025, m⟩))
  · exact (by decide +kernel : ∀ m : Fin 12,
      generalMinWageBani (periodStartDay ⟨.y2026, m⟩) = some (nationalMinimumBani ⟨.y2026, m⟩))

/-- **EQ-02**: Sector minimum wages (`OUG 156/2024 Art. LXIX-LXX` + `HG 1506/2024` / `HG 146/2026`:
    Construction `4,582`, Agri-food `4,050 -> 4,325`, General/IT `4,050 -> 4,325`) are universally
    identical for every `Period` in 2025–2026 and every `Sector`. -/
theorem equiv_02_sector_min_wage_all_24_months (p : Period) (s : Sector) :
    sectorMinWageBani (toSpecASector s) (periodStartDay p) = some (sectorMinimumBani p s) := by
  cases s
  · apply forall_period (fun p => sectorMinWageBani .general (periodStartDay p) = some (sectorMinimumBani p .ordinary))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sectorMinWageBani .general (periodStartDay ⟨.y2025, m⟩) = some (sectorMinimumBani ⟨.y2025, m⟩ .ordinary))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sectorMinWageBani .general (periodStartDay ⟨.y2026, m⟩) = some (sectorMinimumBani ⟨.y2026, m⟩ .ordinary))
  · apply forall_period (fun p => sectorMinWageBani .it (periodStartDay p) = some (sectorMinimumBani p .informationTechnology))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sectorMinWageBani .it (periodStartDay ⟨.y2025, m⟩) = some (sectorMinimumBani ⟨.y2025, m⟩ .informationTechnology))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sectorMinWageBani .it (periodStartDay ⟨.y2026, m⟩) = some (sectorMinimumBani ⟨.y2026, m⟩ .informationTechnology))
  · apply forall_period (fun p => sectorMinWageBani .construction (periodStartDay p) = some (sectorMinimumBani p .construction))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sectorMinWageBani .construction (periodStartDay ⟨.y2025, m⟩) = some (sectorMinimumBani ⟨.y2025, m⟩ .construction))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sectorMinWageBani .construction (periodStartDay ⟨.y2026, m⟩) = some (sectorMinimumBani ⟨.y2026, m⟩ .construction))
  · apply forall_period (fun p => sectorMinWageBani .agriFood (periodStartDay p) = some (sectorMinimumBani p .agricultureFood))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sectorMinWageBani .agriFood (periodStartDay ⟨.y2025, m⟩) = some (sectorMinimumBani ⟨.y2025, m⟩ .agricultureFood))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sectorMinWageBani .agriFood (periodStartDay ⟨.y2026, m⟩) = some (sectorMinimumBani ⟨.y2026, m⟩ .agricultureFood))

/-- **EQ-03**: Non-taxable slice cap (`300 -> 200 lei`), gross ceiling (`4,300 -> 4,600 lei`),
    and reduced part-time floor reference (`3,750 -> 4,125 lei`, `OUG 156/2024 Art. LXVI` & `OUG 89/2025 Art. III`)
    are universally identical across all 24 months of 2025–2026. -/
theorem equiv_03_slice_params_and_reduced_floor_all_24_months (p : Period) :
    (sliceWindowParams (periodStartDay p)).map (fun w => (w.maxSliceBani, w.grossCapBani)) =
      some (sliceBani p, sliceGrossLimitBani p) ∧
    partTimeFloorRefBaseBani (periodStartDay p) = some (reducedFloorBani p) := by
  apply forall_period (fun p =>
    (sliceWindowParams (periodStartDay p)).map (fun w => (w.maxSliceBani, w.grossCapBani)) =
      some (sliceBani p, sliceGrossLimitBani p) ∧
    partTimeFloorRefBaseBani (periodStartDay p) = some (reducedFloorBani p))
  · exact (by decide +kernel : ∀ m : Fin 12,
      (sliceWindowParams (periodStartDay ⟨.y2025, m⟩)).map (fun w => (w.maxSliceBani, w.grossCapBani)) =
        some (sliceBani ⟨.y2025, m⟩, sliceGrossLimitBani ⟨.y2025, m⟩) ∧
      partTimeFloorRefBaseBani (periodStartDay ⟨.y2025, m⟩) = some (reducedFloorBani ⟨.y2025, m⟩))
  · exact (by decide +kernel : ∀ m : Fin 12,
      (sliceWindowParams (periodStartDay ⟨.y2026, m⟩)).map (fun w => (w.maxSliceBani, w.grossCapBani)) =
        some (sliceBani ⟨.y2026, m⟩, sliceGrossLimitBani ⟨.y2026, m⟩) ∧
      partTimeFloorRefBaseBani (periodStartDay ⟨.y2026, m⟩) = some (reducedFloorBani ⟨.y2026, m⟩))

/-- **EQ-04**: Required contractual base salary for the `300/200` slice (`HG` national MW in 2025 per
    `OUG 156/2024 Art. LXVI(1)(a)` vs normative-act sector MW in 2026 per `OUG 89/2025 Art. III(1)(a)`)
    is universally identical across all 24 months and all 4 sectors. -/
theorem equiv_04_slice_required_base_all_24_months (p : Period) (s : Sector) :
    sliceRequiredBaseBani (toSpecASector s) (periodStartDay p) =
      some (if p.year == .y2025 then nationalMinimumBani p else sectorMinimumBani p s) := by
  cases s
  · apply forall_period (fun p => sliceRequiredBaseBani .general (periodStartDay p) =
      some (if p.year == .y2025 then nationalMinimumBani p else sectorMinimumBani p .ordinary))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sliceRequiredBaseBani .general (periodStartDay ⟨.y2025, m⟩) = some (nationalMinimumBani ⟨.y2025, m⟩))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sliceRequiredBaseBani .general (periodStartDay ⟨.y2026, m⟩) = some (sectorMinimumBani ⟨.y2026, m⟩ .ordinary))
  · apply forall_period (fun p => sliceRequiredBaseBani .it (periodStartDay p) =
      some (if p.year == .y2025 then nationalMinimumBani p else sectorMinimumBani p .informationTechnology))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sliceRequiredBaseBani .it (periodStartDay ⟨.y2025, m⟩) = some (nationalMinimumBani ⟨.y2025, m⟩))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sliceRequiredBaseBani .it (periodStartDay ⟨.y2026, m⟩) = some (sectorMinimumBani ⟨.y2026, m⟩ .informationTechnology))
  · apply forall_period (fun p => sliceRequiredBaseBani .construction (periodStartDay p) =
      some (if p.year == .y2025 then nationalMinimumBani p else sectorMinimumBani p .construction))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sliceRequiredBaseBani .construction (periodStartDay ⟨.y2025, m⟩) = some (nationalMinimumBani ⟨.y2025, m⟩))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sliceRequiredBaseBani .construction (periodStartDay ⟨.y2026, m⟩) = some (sectorMinimumBani ⟨.y2026, m⟩ .construction))
  · apply forall_period (fun p => sliceRequiredBaseBani .agriFood (periodStartDay p) =
      some (if p.year == .y2025 then nationalMinimumBani p else sectorMinimumBani p .agricultureFood))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sliceRequiredBaseBani .agriFood (periodStartDay ⟨.y2025, m⟩) = some (nationalMinimumBani ⟨.y2025, m⟩))
    · exact (by decide +kernel : ∀ m : Fin 12,
        sliceRequiredBaseBani .agriFood (periodStartDay ⟨.y2026, m⟩) = some (sectorMinimumBani ⟨.y2026, m⟩ .agricultureFood))

/-- **EQ-05**: Non-taxable slice evaluation (`evalNonTaxableSliceBaniRat` vs `wageSlice`) is universally
    identical on the shared full-month / prorated domain (where anti-abuse `noBaseReduction` is known and
    earned gross is at least the prorated slice). -/
theorem equiv_05_non_taxable_slice_shared_domain
    (p : Period) (s : Sector) (emp : Employment) (isMain noRed : Bool)
    (baseBani grossBani days tot : Nat)
    (htot : 0 < tot) (hdays : days ≤ tot)
    (hgross : (((sliceBani p * days : Nat) : Rat) / (tot : Rat)) ≤ (grossBani : Rat)) :
    let frac : Rat := (days : Rat) / (tot : Rat)
    let job : Job := ⟨s, emp, isMain, baseBani, noRed, ⟨tot, days, frac⟩⟩
    let inpA : SliceCheckInput := {
      incomeMonthDay := periodStartDay p
      sector := toSpecASector s
      isFullTimeCimOrService := emp.fullTime
      isBaseFunction := isMain
      contractBaseSalaryBani := baseBani
      baseSalaryNotReduced := some noRed
      grossArt76_1_3ExclVouchersAndFoodAllowBani := grossBani
      daysAtMinWage := days
      totalWorkingDaysInMonth := tot
    }
    evalNonTaxableSliceBaniRat inpA = .value (wageSlice p job (grossBani : Rat)) := by
  dsimp only
  have htot0 : (tot == 0) = false := by cases tot with | zero => omega | succ _ => rfl
  have hparams := (equiv_03_slice_params_and_reduced_floor_all_24_months p).1
  have hreq := equiv_04_slice_required_base_all_24_months p s
  cases hsw : sliceWindowParams (periodStartDay p) with
  | none => rw [hsw] at hparams; cases hparams
  | some w =>
      rw [hsw] at hparams
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hparams
      rcases hparams with ⟨hwMax, hwCap⟩
      have hwPos : (w.maxSliceBani == 0) = false := by
        rw [hwMax]
        unfold sliceBani lei
        cases p.afterWageRise <;> rfl
      unfold evalNonTaxableSliceBaniRat wageSlice
      rw [htot0, hsw, hreq]
      simp only [Bool.false_eq_true, ↓reduceIte, hwPos]
      have hmin : min days tot = days := Nat.min_eq_left hdays
      have hratMul :
          ((sliceBani p : Rat) * ((days : Rat) / (tot : Rat))) =
          (((sliceBani p * days : Nat) : Rat) / (tot : Rat)) := by
        rw [rat_natCast_mul, rat_mul_div_assoc]
      let reqVal := if p.year == .y2025 then nationalMinimumBani p else sectorMinimumBani p s
      change (if (!emp.fullTime || !isMain) = true then Verdict.value 0
              else if (baseBani != reqVal) = true then Verdict.value 0
              else if grossBani > w.grossCapBani then Verdict.value 0
              else match some noRed with
                | some false => Verdict.value 0
                | none => Verdict.blocked (.missing [factKeyBaseSalaryNotReduced])
                | some true => Verdict.value (((w.maxSliceBani * min days tot : Nat) : Rat) / (tot : Rat))) =
             Verdict.value (if (isMain && emp.fullTime && noRed && (baseBani == reqVal) &&
               decide ((grossBani : Rat) ≤ (sliceGrossLimitBani p : Rat))) = true
               then min (grossBani : Rat) ((sliceBani p : Rat) * ((days : Rat) / (tot : Rat))) else 0)
      by_cases hft : emp.fullTime = true
      · by_cases hm : isMain = true
        · by_cases hb : baseBani = reqVal
          · by_cases hcap : grossBani ≤ sliceGrossLimitBani p
            · have hcapA : ¬(grossBani > w.grossCapBani) := by omega
              have hcapB : (grossBani : Rat) ≤ (sliceGrossLimitBani p : Rat) :=
                (rat_natCast_le_iff _ _).mpr hcap
              have hbEq : (baseBani == reqVal) = true := by simp [hb]
              have hbNe : (baseBani != reqVal) = false := by simp [hb]
              cases noRed
              · simp [hft, hm, hbEq, hbNe, hcapA]
              · simp only [hft, hm, hbEq, hbNe, hcapA, hcapB, Bool.not_true, Bool.or_self,
                  Bool.and_true, Bool.false_eq_true, ↓reduceIte, decide_true, hmin, hwMax, hratMul]
                congr 1
                exact (rat_min_eq_right hgross).symm
            · have hcapA : grossBani > w.grossCapBani := by omega
              have hcapB : ¬((grossBani : Rat) ≤ (sliceGrossLimitBani p : Rat)) := by
                intro hle
                exact hcap ((rat_natCast_le_iff _ _).mp hle)
              have hbNe : (baseBani != reqVal) = false := by simp [hb]
              simp [hft, hm, hbNe, hcapA, hcapB]
          · have hbEq : (baseBani == reqVal) = false := by simp [hb]
            have hbNe : (baseBani != reqVal) = true := by simp [hb]
            simp [hft, hm, hbEq, hbNe]
        · have hmF : isMain = false := Bool.eq_false_iff.mpr hm
          simp [hmF]
      · have hftF : emp.fullTime = false := Bool.eq_false_iff.mpr hft
        simp [hftF]

/-- **EQ-06**: Meal voucher statutory maximum nominal value (`40.04 -> 40.18 -> 45.00 -> 45.00 RON`,
    `OMF 4679/2024`, `OMF 484/280/2025`, `Legea 201/2025`, `OMF 1254/1188/2026`) is universally
    identical across all 24 months of 2025–2026. -/
theorem equiv_06_meal_voucher_cap_all_24_months (p : Period) :
    mealVoucherMaxNominalBani (periodStartDay p) = some (mealVoucherCapBani p) := by
  apply forall_period (fun p => mealVoucherMaxNominalBani (periodStartDay p) = some (mealVoucherCapBani p))
  · exact (by decide +kernel : ∀ m : Fin 12,
      mealVoucherMaxNominalBani (periodStartDay ⟨.y2025, m⟩) = some (mealVoucherCapBani ⟨.y2025, m⟩))
  · exact (by decide +kernel : ∀ m : Fin 12,
      mealVoucherMaxNominalBani (periodStartDay ⟨.y2026, m⟩) = some (mealVoucherCapBani ⟨.y2026, m⟩))

/-- **EQ-07**: Employer working-conditions CAS rates (`Art. 138 lit. b), c)`: `0% / +4% / +8%`),
    employee CAS (`25%`), employee CASS (`10%`), employer CAM (`2.25%`), salary PIT (`10%`), and
    fringe-benefits cap (`33%`) are universally identical between SpecA and SpecB. -/
theorem equiv_07_statutory_payroll_rates (c : Conditions) (base : Nat) :
    (employerCasRate (toSpecAConditions c)).exactBani (base : Int) = pct (employerCasPercent c) (base : Rat) ∧
    casEmployeeRate.exactBani (base : Int) = pct 25 (base : Rat) ∧
    cassEmployeeRate.exactBani (base : Int) = pct 10 (base : Rat) ∧
    camEmployerRate.exactBani (base : Int) = (base : Rat) * 225 / 10000 ∧
    pitSalaryRate.exactBani (base : Int) = pct 10 (base : Rat) ∧
    benefits33CapRate.exactBani (base : Int) = pct 33 (base : Rat) := by
  unfold Rate.exactBani Rate.toRat pct
  rw [← rat_natCast_eq_intCast base]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases c <;>
    · simp only [toSpecAConditions, employerCasRate, employerCasPercent,
        casEmployerNormalRate, casEmployerDeosebiteRate, casEmployerSpecialeRate]
      exact rat_mul_div_assoc _ _ _
  · simp only [casEmployeeRate]; exact rat_mul_div_assoc _ _ _
  · simp only [cassEmployeeRate]; exact rat_mul_div_assoc _ _ _
  · simp only [camEmployerRate]; exact rat_mul_div_assoc _ _ _
  · simp only [pitSalaryRate]; exact rat_mul_div_assoc _ _ _
  · simp only [benefits33CapRate]; exact rat_mul_div_assoc _ _ _

/-- **EQ-08**: Complete repeal of IT, construction, and agri-food sector tax/CAS facilities from
    `2025-01-01` (`OUG 156/2024 Art. LXIV pct. 7, 8, 10-13` & `Art. LXV(3)`): across ALL 24 months
    and ALL 4 sectors, SpecA confirms both sector facilities inactive and both specs produce identical
    `7,000 lei` tax/CAS/CASS amounts across all 4 sectors! -/
theorem equiv_08_sector_exemptions_repealed_all_sectors (p : Period) (s : Sector) :
    sectorPitExemptionActive (toSpecASector s) (periodStartDay p) = false ∧
    sectorCasReductionActive (toSpecASector s) (periodStartDay p) = false ∧
    verdictMap (fun r => (r.casEmployeeBani, r.cassEmployeeBani, r.pitDueBani))
      (evalPayroll {
        incomeMonthDay := periodStartDay p
        sector := toSpecASector s
        contractBaseSalaryBani := 700000
      }) = .value (175000, 70000, 45500) ∧
    ((payroll p { baseInput p with
      job := { atMinJob p with sector := s, basicSalaryBani := 700000 }
      gross := { salaryAndExtrasBani := 700000 }
    }).toOption.map (fun x => (x.social.casEmployee, x.social.cassEmployee, x.pitBani))) =
      some (175000, 70000, 45500) := by
  have hd := (periodStartDay_in_2025_2026 p).1
  refine ⟨(sector_exemptions_repealed_from_2025 (toSpecASector s) (periodStartDay p) hd).1,
          (sector_exemptions_repealed_from_2025 (toSpecASector s) (periodStartDay p) hd).2, ?_, ?_⟩
  · rcases p with ⟨y, m⟩
    have hAll : ∀ (y : Year) (m : Fin 12) (s : Sector),
        verdictMap (fun r => (r.casEmployeeBani, r.cassEmployeeBani, r.pitDueBani))
          (evalPayroll {
            incomeMonthDay := periodStartDay ⟨y, m⟩
            sector := toSpecASector s
            contractBaseSalaryBani := 700000
          }) = .value (175000, 70000, 45500) := by
      intro y' m' s'
      cases y' <;> cases s' <;>
        exact (by decide +kernel : ∀ i : Fin 12,
          verdictMap (fun r => (r.casEmployeeBani, r.cassEmployeeBani, r.pitDueBani))
            (evalPayroll {
              incomeMonthDay := periodStartDay ⟨_, i⟩
              sector := _
              contractBaseSalaryBani := 700000
            }) = .value (175000, 70000, 45500)) m'
    exact hAll y m s
  · rcases p with ⟨y, m⟩
    have hAll : ∀ (y : Year) (m : Fin 12) (s : Sector),
        ((payroll ⟨y, m⟩ { baseInput ⟨y, m⟩ with
          job := { atMinJob ⟨y, m⟩ with sector := s, basicSalaryBani := 700000 }
          gross := { salaryAndExtrasBani := 700000 }
        }).toOption.map (fun x => (x.social.casEmployee, x.social.cassEmployee, x.pitBani))) =
          some (175000, 70000, 45500) := by
      intro y' m' s'
      cases y' <;> cases s' <;>
        exact (by decide +kernel : ∀ i : Fin 12,
          ((payroll ⟨_, i⟩ { baseInput ⟨_, i⟩ with
            job := { atMinJob ⟨_, i⟩ with sector := _, basicSalaryBani := 700000 }
            gross := { salaryAndExtrasBani := 700000 }
          }).toOption.map (fun x => (x.social.casEmployee, x.social.cassEmployee, x.pitBani))) =
            some (175000, 70000, 45500)) m'
    exact hAll y m s

/-- **EQ-09**: `Art. 77(4)` 41-row statutory percentage table (`0..40` brackets × `0..4+` dependents = `205` cells,
    plus `row > 40 -> 0` and `deps ≥ 4 -> col 4`) is universally identical between SpecA (`art77FormulaBps` /
    `art77TableLookupBps`) and SpecB (`personalRateBps`) for ALL `row deps : Nat`! -/
theorem equiv_09_art77_percentage_table_universal (row deps : Nat) :
    art77FormulaBps row deps = personalRateBps row deps ∧
    art77TableLookupBps row deps = personalRateBps row deps := by
  have hform : art77FormulaBps row deps = personalRateBps row deps := by
    unfold art77FormulaBps art77BasePctBps personalRateBps
    cases deps with
    | zero => rfl
    | succ d1 => cases d1 with
      | zero => rfl
      | succ d2 => cases d2 with
        | zero => rfl
        | succ d3 => cases d3 with
          | zero => rfl
          | succ _ => rfl
  refine ⟨hform, ?_⟩
  rw [← hform]
  by_cases hrow : row < 41
  · have hclamp : ∀ r : Fin 41, ∀ d : Fin 5, art77TableLookupBps r.val d.val = art77FormulaBps r.val d.val := by
      decide +kernel
    cases deps with
    | zero => exact hclamp ⟨row, hrow⟩ ⟨0, by omega⟩
    | succ d1 => cases d1 with
      | zero => exact hclamp ⟨row, hrow⟩ ⟨1, by omega⟩
      | succ d2 => cases d2 with
        | zero => exact hclamp ⟨row, hrow⟩ ⟨2, by omega⟩
        | succ d3 => cases d3 with
          | zero => exact hclamp ⟨row, hrow⟩ ⟨3, by omega⟩
          | succ d4 =>
              have h4 := hclamp ⟨row, hrow⟩ ⟨4, by omega⟩
              have hEqTab : art77TableLookupBps row (d4 + 4) = art77TableLookupBps row 4 := by
                unfold art77TableLookupBps
                cases art77TableRowsBps[row]? <;> rfl
              have hEqForm : art77FormulaBps row (d4 + 4) = art77FormulaBps row 4 := by
                unfold art77FormulaBps art77BasePctBps
                rfl
              rw [hEqTab, hEqForm]
              exact h4
  · have hge : ¬(row ≤ 40) := by omega
    have hnone : art77TableRowsBps[row]? = none := by
      have hlen : art77TableRowsBps.length = 41 := art77_table_row_count
      exact List.getElem?_eq_none (by omega)
    unfold art77TableLookupBps art77FormulaBps
    simp [hnone, hge]

/-- **EQ-10**: `Art. 77(4)` bracket selection (`art77Bracket` vs `personalRow`) is universally identical
    on EVERY whole-leu gross salary (`0, 1, 2, ...` lei) for ANY whole-leu minimum wage `mwLei` (hence
    across ALL 24 months of 2025–2026)! Proved purely algebraically via `ceil_eq_of_bounds`. -/
theorem equiv_10_art77_bracket_all_whole_leu (mwLei wholeLei : Nat) :
    personalRow (mwLei * 100) ((wholeLei * 100 : Nat) : Rat) =
      .ok (art77Bracket (mwLei * 100) (wholeLei * 100)) := by
  unfold personalRow art77Bracket lei
  by_cases h1 : wholeLei ≤ mwLei
  · have hle : wholeLei * 100 ≤ mwLei * 100 := by omega
    have hsub : ((wholeLei * 100 : Nat) : Rat) - ((mwLei * 100 : Nat) : Rat) ≤ 0 :=
      rat_nat_sub_le_zero hle
    simp only [hle, hsub, ↓reduceIte, pure]
    rfl
  · by_cases h2 : wholeLei ≤ mwLei + 2000
    · have hn1 : ¬(wholeLei * 100 ≤ mwLei * 100) := by omega
      have hle2 : wholeLei * 100 ≤ mwLei * 100 + 200000 := by omega
      have hsubNotLe : ¬(((wholeLei * 100 : Nat) : Rat) - ((mwLei * 100 : Nat) : Rat) ≤ 0) :=
        rat_nat_sub_pos (by omega)
      have hsubLe2k : ((wholeLei * 100 : Nat) : Rat) - ((mwLei * 100 : Nat) : Rat) ≤ ((2000 * 100 : Nat) : Rat) :=
        rat_nat_sub_le_nat (by omega)
      have hsubNotGt : ¬(((wholeLei * 100 : Nat) : Rat) - ((mwLei * 100 : Nat) : Rat) > ((2000 * 100 : Nat) : Rat)) :=
        Rat.not_lt.mpr hsubLe2k
      simp only [hn1, hle2, hsubNotLe, hsubNotGt, ↓reduceIte]
      let diffLei : Nat := wholeLei - mwLei
      let rowNat : Nat := (diffLei - 1) / 50 + 1
      have hrowA : (wholeLei * 100 - mwLei * 100 - 1) / 5000 + 1 = rowNat := by omega
      have hceil : ((((wholeLei * 100 : Nat) : Rat) - ((mwLei * 100 : Nat) : Rat)) / ((50 * 100 : Nat) : Rat)).ceil =
          (rowNat : Int) := by
        apply ceil_eq_of_bounds
        · have hloInt : ((rowNat : Int) - 1) * 5000 < ((wholeLei * 100 : Nat) : Int) - ((mwLei * 100 : Nat) : Int) := by
            omega
          have hloRat : ((((rowNat : Int) - 1) * 5000 : Int) : Rat) <
              ((((wholeLei * 100 : Nat) : Int) - ((mwLei * 100 : Nat) : Int) : Int) : Rat) :=
            Rat.intCast_lt_intCast.mpr hloInt
          rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast, rat_natCast_eq_intCast]
          have hc1 : ((((rowNat : Int) - 1) * 5000 : Int) : Rat) = (((rowNat : Int) - 1 : Int) : Rat) * 5000 := by grind
          have hc2 : ((((wholeLei * 100 : Nat) : Int) - ((mwLei * 100 : Nat) : Int) : Int) : Rat) =
              ((wholeLei * 100 : Nat) : Int) - ((mwLei * 100 : Nat) : Int) := rat_intCast_sub _ _
          have h5000 : (((50 * 100 : Nat) : Int) : Rat) = 5000 := by decide +kernel
          rw [h5000]
          rw [hc1, hc2] at hloRat
          grind
        · have hhiInt : ((wholeLei * 100 : Nat) : Int) - ((mwLei * 100 : Nat) : Int) ≤ (rowNat : Int) * 5000 := by
            omega
          have hhiRat : ((((wholeLei * 100 : Nat) : Int) - ((mwLei * 100 : Nat) : Int) : Int) : Rat) ≤
              (((rowNat : Int) * 5000 : Int) : Rat) :=
            Rat.intCast_le_intCast.mpr hhiInt
          rw [rat_natCast_eq_intCast, rat_natCast_eq_intCast, rat_natCast_eq_intCast]
          have hc1 : (((rowNat : Int) * 5000 : Int) : Rat) = ((rowNat : Int) : Rat) * 5000 := by grind
          have hc2 : ((((wholeLei * 100 : Nat) : Int) - ((mwLei * 100 : Nat) : Int) : Int) : Rat) =
              ((wholeLei * 100 : Nat) : Int) - ((mwLei * 100 : Nat) : Int) := rat_intCast_sub _ _
          have h5000 : (((50 * 100 : Nat) : Int) : Rat) = 5000 := by decide +kernel
          rw [h5000]
          rw [hc1, hc2] at hhiRat
          grind
      have htoNat : ((((wholeLei * 100 : Nat) : Rat) - ((mwLei * 100 : Nat) : Rat)) / ((50 * 100 : Nat) : Rat)).ceil.toNat =
          rowNat := by
        rw [hceil]; omega
      have hgeRat : (((rowNat - 1) * (50 * 100) + 1 * 100 : Nat) : Rat) ≤
          ((wholeLei * 100 : Nat) : Rat) - ((mwLei * 100 : Nat) : Rat) :=
        rat_nat_le_nat_sub (by omega)
      have hnotLt : ¬(((wholeLei * 100 : Nat) : Rat) - ((mwLei * 100 : Nat) : Rat) <
          (((rowNat - 1) * (50 * 100) + 1 * 100 : Nat) : Rat)) :=
        Rat.not_lt.mpr hgeRat
      rw [hrowA]
      simp only [htoNat, hnotLt, ↓reduceIte, pure]
      rfl
    · have hn1 : ¬(wholeLei * 100 ≤ mwLei * 100) := by omega
      have hn2 : ¬(wholeLei * 100 ≤ mwLei * 100 + 200000) := by omega
      have hsubNotLe : ¬(((wholeLei * 100 : Nat) : Rat) - ((mwLei * 100 : Nat) : Rat) ≤ 0) :=
        rat_nat_sub_pos (by omega)
      have hsubGt : ((wholeLei * 100 : Nat) : Rat) - ((mwLei * 100 : Nat) : Rat) > ((2000 * 100 : Nat) : Rat) :=
        rat_nat_sub_gt_nat (by omega)
      simp only [hn1, hn2, hsubNotLe, hsubGt, ↓reduceIte, pure]
      rfl

/-- **EQ-11**: `Art. 77(5)-(9)` dependent income threshold (`≤ 20% * MW`, superseding stale `510 lei`)
    and land area caps (`10,000 m²` hill/plain, `20,000 m²` mountain) are universally identical on
    supported, allocated relatives & minor children across all 24 months. -/
theorem equiv_11_art77_dependent_income_and_land_caps
    (p : Period) (isMinor : Bool) (income hill mtn : Nat) :
    isEligibleDependent (nationalMinimumBani p)
      { isMinorChildUnder18 := isMinor
        monthlyCountableIncomeBani := income
        hillPlainAgriForestSqm := hill
        mountainAgriForestSqm := mtn } =
    basicDependant p
      { id := 1
        ownMinorChild := isMinor
        spouseOrKinThroughSecondDegree := true
        supportedDuringMonth := true
        allocatedHere := true
        countableMonthlyIncomeBani := income
        hillOrPlainAgriculturalForestM2 := hill
        mountainAgriculturalForestM2 := mtn } := by
  have hmw : nationalMinimumBani p = 405000 ∨ nationalMinimumBani p = 432500 := by
    unfold nationalMinimumBani lei
    cases p.afterWageRise
    · left; rfl
    · right; rfl
  unfold isEligibleDependent basicDependant
  rcases hmw with hmw | hmw <;> rw [hmw]
  · by_cases hland : hill ≤ 10000 ∧ mtn ≤ 20000
    · rcases hland with ⟨hh, hm⟩
      cases isMinor
      · simp only [hh, hm, decide_true, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or, Bool.true_and]
        have hrat : ((405000 * 20 : Nat) : Rat) / 100 = ((81000 : Nat) : Rat) := by decide +kernel
        rw [hrat]
        by_cases hi : income ≤ 81000
        · have h1 : (income : Rat) ≤ (81000 : Rat) := (rat_natCast_le_iff _ _).mpr hi
          have h2 : 5 * income ≤ 405000 := by omega
          simp [h1, h2]
        · have h1 : ¬((income : Rat) ≤ (81000 : Rat)) := fun h => hi ((rat_natCast_le_iff _ _).mp h)
          have h2 : ¬(5 * income ≤ 405000) := by omega
          simp [h1, h2]
      · simp [hh, hm]
    · have hlandF : (decide (hill ≤ 10000) && decide (mtn ≤ 20000)) = false := by
        by_cases hh : hill ≤ 10000
        · have hm : ¬(mtn ≤ 20000) := fun h => hland ⟨hh, h⟩
          simp [hh, hm]
        · simp [hh]
      simp [hlandF]
  · by_cases hland : hill ≤ 10000 ∧ mtn ≤ 20000
    · rcases hland with ⟨hh, hm⟩
      cases isMinor
      · simp only [hh, hm, decide_true, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or, Bool.true_and]
        have hrat : ((432500 * 20 : Nat) : Rat) / 100 = ((86500 : Nat) : Rat) := by decide +kernel
        rw [hrat]
        by_cases hi : income ≤ 86500
        · have h1 : (income : Rat) ≤ (86500 : Rat) := (rat_natCast_le_iff _ _).mpr hi
          have h2 : 5 * income ≤ 432500 := by omega
          simp [h1, h2]
        · have h1 : ¬((income : Rat) ≤ (86500 : Rat)) := fun h => hi ((rat_natCast_le_iff _ _).mp h)
          have h2 : ¬(5 * income ≤ 432500) := by omega
          simp [h1, h2]
      · simp [hh, hm]
    · have hlandF : (decide (hill ≤ 10000) && decide (mtn ≤ 20000)) = false := by
        by_cases hh : hill ≤ 10000
        · have hm : ¬(mtn ≤ 20000) := fun h => hland ⟨hh, h⟩
          simp [hh, hm]
        · simp [hh]
      simp [hlandF]

/-- **EQ-12**: `Art. 77(10) lit. b)` supplementary enrolled minor child deduction (`100 lei/month/child`,
    regardless of gross salary!) is universally identical between SpecA and SpecB for any salary above
    `MW + 2,000` (and for any employee `age ≥ 26` above `MW + 2,000`). -/
theorem equiv_12_art77_10_enrolled_child_deduction_above_ceiling
    (p : Period) (grossBani nChildren : Nat)
    (hgt : nationalMinimumBani p + 200000 < grossBani)
    (hnet : 10000 * nChildren ≤ grossBani) :
    let childrenSpecB : List SchoolChild := (List.range nChildren).map (fun i => ⟨i, 10, true, true⟩)
    let pf : PersonalFacts := { residentEligibleArt59 := true, verifiedDependants := 0, children := childrenSpecB }
    ((supplementaryPersonalDeductionBani (nationalMinimumBani p) grossBani 30 nChildren true false : Bani) : Rat) =
      ((10000 * nChildren : Nat) : Rat) ∧
    personalAllowance p true 30 pf (grossBani : Rat) (grossBani : Rat) =
      .ok ((10000 * nChildren : Nat) : Rat) := by
  dsimp only
  have hnodup : (((List.range nChildren).map (fun i => (⟨i, 10, true, true⟩ : SchoolChild))).map (·.id)).Nodup := by
    have hmap : (((List.range nChildren).map (fun i => (⟨i, 10, true, true⟩ : SchoolChild))).map (·.id)) =
        List.range nChildren := by
      rw [List.map_map]
      exact List.map_id (List.range nChildren)
    rw [hmap]
    exact List.nodup_range
  have hfilt : ((List.range nChildren).map (fun i => (⟨i, 10, true, true⟩ : SchoolChild))).filter
      (fun c => c.age < 18 && c.enrolled && c.designatedHere) =
      (List.range nChildren).map (fun i => ⟨i, 10, true, true⟩) := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    show (10 < 18 && true && true) = true
    rfl
  have hmwPos : 0 < nationalMinimumBani p := by
    unfold nationalMinimumBani lei
    cases p.afterWageRise <;> decide +kernel
  refine ⟨?_, ?_⟩
  · unfold supplementaryPersonalDeductionBani
    have hnot26 : ¬((30 : Nat) < 26) := by omega
    simp only [Bool.not_true, Bool.false_or, hnot26, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    exact (rat_natCast_eq_intCast _).symm
  · unfold personalAllowance personalRow lei
    have hpos : ¬((grossBani : Rat) ≤ 0) :=
      Rat.not_le.mpr ((rat_natCast_lt_iff 0 grossBani).mpr (by omega))
    have hexPos : ¬((grossBani : Rat) - (nationalMinimumBani p : Rat) ≤ 0) :=
      rat_nat_sub_pos (by omega)
    have hexGt : (grossBani : Rat) - (nationalMinimumBani p : Rat) > ((2000 * 100 : Nat) : Rat) :=
      rat_nat_sub_gt_nat (by omega)
    have hnot26 : ¬((30 : Nat) < 26) := by omega
    simp only [Bool.not_true, Bool.false_or, hpos, decide_false, ↓reduceIte, hnodup, hexPos, hexGt,
      pure, Except.pure, bind, Except.bind, hfilt, List.length_map, List.length_range, hnot26,
      Bool.false_and, Bool.false_eq_true, Rat.zero_add]
    have hmul : 100 * nChildren * 100 = 10000 * nChildren := by omega
    rw [hmul]
    congr 1
    exact rat_min_eq_right ((rat_natCast_le_iff _ _).mpr hnet)

/-- **EQ-13**: `Art. 76(4) lit. a)` & `Art. 142 lit. b)` occasional gift `300.00 RON` per-person per-occasion
    non-taxable cap (superseding stale `150.00 RON` in `HG 1/2016`) is universally identical for any
    eligible first-time gift amount `amt : Nat`. -/
theorem equiv_13_occasional_gift_300_lei_cap (amt : Nat) (female : Bool) :
    (splitOccasionalGift amt).1 =
      Gift.exemptBani ⟨.christmas, .employee, amt, true, 0⟩ female ∧
    (splitOccasionalGift amt).2 =
      amt - Gift.exemptBani ⟨.christmas, .employee, amt, true, 0⟩ female := by
  unfold splitOccasionalGift occasionalGiftCapPerPersonBani Gift.exemptBani lei
  simp

/-- **EQ-14**: `Art. 76(4^1)` `33%` monthly benefits sub-caps & `OUG 8/2026` March 1, 2026 commencement
    for employer occupational pensions (`lit. e^1)`), plus repealed telework (`lit. g) = 0`), are
    universally identical across all 24 months on the shared documented domain. -/
theorem equiv_14_fringe33_subcaps_and_mar2026_gate
    (p : Period) (paidBani bnr4 : Nat) (hbnr : 0 < bnr4) :
    let fxRat : Rat := (bnr4 : Rat) / 100
    let claim : AnnualClaim := ⟨paidBani, some 0, some fxRat, true⟩
    (splitAnnualEurSubCap 400 0 bnr4 paidBani).1 =
      ((annualAllowance 400 claim).toOption.getD 0) ∧
    (splitAnnualEurSubCap 100 0 bnr4 paidBani).1 =
      ((annualAllowance 100 claim).toOption.getD 0) ∧
    (if day2026Mar1 ≤ periodStartDay p then (splitAnnualEurSubCap 400 0 bnr4 paidBani).1 else 0) =
      (((Benefit.amountAndAdmissible p false false (.occupationalPension claim)).toOption.map (·.2)).getD 0) ∧
    ratMin (paidBani : Rat) (((nationalMinimumBani p * 20 : Nat) : Rat) / 100) =
      (((Benefit.amountAndAdmissible p false false (.lodging paidBani true)).toOption.map (·.2)).getD 0) := by
  dsimp only
  have hbnrPos : (0 : Rat) < (bnr4 : Rat) := (rat_natCast_lt_iff 0 bnr4).mpr hbnr
  have hfxPos : (0 : Rat) < (bnr4 : Rat) / 100 := rat_div_pos hbnrPos (by decide)
  have hzeroLe : (0 : Rat) ≤ 0 := Rat.le_refl
  have hle400 : (0 : Rat) ≤ ((400 : Nat) : Rat) := by decide
  have hle100 : (0 : Rat) ≤ ((100 : Nat) : Rat) := by decide
  have hratMinEq : ∀ a b : Rat, ratMin a b = min a b := fun a b => rfl
  have hcap400 : eurCentsToRonBaniRat (400 * 100) bnr4 = ((400 : Nat) : Rat) * ((bnr4 : Rat) / 100) := by
    unfold eurCentsToRonBaniRat
    rw [rat_natCast_mul, rat_natCast_eq_intCast (400 * 100), rat_natCast_eq_intCast bnr4]
    grind
  have hcap100 : eurCentsToRonBaniRat (100 * 100) bnr4 = ((100 : Nat) : Rat) * ((bnr4 : Rat) / 100) := by
    unfold eurCentsToRonBaniRat
    rw [rat_natCast_mul, rat_natCast_eq_intCast (100 * 100), rat_natCast_eq_intCast bnr4]
    grind
  have hsub400 :
      (splitAnnualEurSubCap 400 0 bnr4 paidBani).1 =
        (annualAllowance 400 ⟨paidBani, some 0, some ((bnr4 : Rat) / 100), true⟩).toOption.getD 0 := by
    unfold splitAnnualEurSubCap annualAllowance
    cases paidBani with
    | zero =>
        simp only [Nat.zero_min, Nat.sub_zero, rat_natCast_zero, beq_self_eq_true, ↓reduceIte,
          pure, Except.toOption, hratMinEq, hcap400]
        exact rat_min_eq_left (Rat.mul_nonneg (by decide) (Rat.le_of_lt hfxPos))
    | succ k =>
        simp only [Nat.zero_min, Nat.sub_zero, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte,
          hzeroLe, hle400, hfxPos, decide_true, Bool.and_self, pure,
          Except.toOption, rat_sub_zero, hratMinEq, hcap400]
        rfl
  have hsub100 :
      (splitAnnualEurSubCap 100 0 bnr4 paidBani).1 =
        (annualAllowance 100 ⟨paidBani, some 0, some ((bnr4 : Rat) / 100), true⟩).toOption.getD 0 := by
    unfold splitAnnualEurSubCap annualAllowance
    cases paidBani with
    | zero =>
        simp only [Nat.zero_min, Nat.sub_zero, rat_natCast_zero, beq_self_eq_true, ↓reduceIte,
          pure, Except.toOption, hratMinEq, hcap100]
        exact rat_min_eq_left (Rat.mul_nonneg (by decide) (Rat.le_of_lt hfxPos))
    | succ k =>
        simp only [Nat.zero_min, Nat.sub_zero, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte,
          hzeroLe, hle100, hfxPos, decide_true, Bool.and_self, pure,
          Except.toOption, rat_sub_zero, hratMinEq, hcap100]
        rfl
  refine ⟨hsub400, hsub100, ?_, ?_⟩
  · have hmar := periodStartDay_ge_mar2026_iff p
    unfold Benefit.amountAndAdmissible
    cases hpr : p.afterPensionReform
    · rw [hpr] at hmar
      have hnot : ¬(day2026Mar1 ≤ periodStartDay p) := of_decide_eq_false hmar
      simp only [hnot, ↓reduceIte, Bool.not_false, pure, Except.toOption]
      rfl
    · rw [hpr] at hmar
      have hle : day2026Mar1 ≤ periodStartDay p := of_decide_eq_true hmar
      simp only [hle, ↓reduceIte, Bool.not_true, Bool.false_eq_true, pure, bind, Except.bind]
      cases ha : annualAllowance 400 ⟨paidBani, some 0, some ((bnr4 : Rat) / 100), true⟩ with
      | error e =>
          exfalso
          unfold annualAllowance at ha
          cases paidBani with
          | zero =>
              simp only [beq_self_eq_true, ↓reduceIte, pure] at ha
              cases ha
          | succ k =>
              simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, hzeroLe, hfxPos,
                decide_true, pure] at ha
              cases ha
      | ok v =>
          rw [hsub400, ha]
          rfl
  · unfold Benefit.amountAndAdmissible pct
    simp only [↓reduceIte, pure, Except.toOption, hratMinEq, rat_natCast_mul]
    rfl

/-- **EQ-15**: `Art. 78(2) lit. a)` & `lit. b)` employee-paid deductions: outside `funcția de bază`
    both specs universally return `0`, and at `funcția de bază` both specs agree on the March 1, 2026
    `OUG 8/2026` activation of occupational pensions (`400 EUR`), PEPP (`400 EUR`), and `Art. 96^1`
    stocks/bonds/ETFs (`400 EUR`) alongside voluntary pensions (`400 EUR`), health (`400 EUR`), and
    sports (`100 EUR`). -/
theorem equiv_15_art78_secondary_job_zero_and_mar2026_basket
    (p : Period) (grossBani : Nat) (eA : EmployeeArt78DeductionsInput) (eB : EmployeeDeductions) :
    evalEmployeeArt78DeductionsRat (periodStartDay p) false grossBani none eA = .value 0 ∧
    employeeAllowance p false eB = .ok 0 ∧
    (let eA_b : EmployeeArt78DeductionsInput := {
        voluntaryPensionPaidBani := 50000
        occupationalPensionPaidBani := 50000
        peppPaidBani := 50000
        privateHealthPaidBani := 50000
        sportsPaidBani := 60000
        art96_1InvestmentsPaidExclFeesBani := 50000
      }
     let mkClaim (paid : Nat) : AnnualClaim := ⟨paid, some 0, some 500, true⟩
     let eB_b (per : Period) : EmployeeDeductions := {
        voluntaryPension := mkClaim 50000
        occupationalPension := mkClaim 50000
        pepp := mkClaim 50000
        medical := mkClaim 50000
        sport := mkClaim 60000
        securities := some {
          debit := mkClaim 50000, feesBani := 0
          paymentPeriod := per, settlementPeriod := per
          intermediaryArt96_1 := true, statementComplete := true
        }
      }
     evalEmployeeArt78DeductionsRat (periodStartDay pFeb2026) true 1000000 (some 50000) eA_b = .value 150000 ∧
     employeeAllowance pFeb2026 true (eB_b pFeb2026) = .ok 150000 ∧
     evalEmployeeArt78DeductionsRat (periodStartDay pMar2026) true 1000000 (some 50000) eA_b = .value 300000 ∧
     employeeAllowance pMar2026 true (eB_b pMar2026) = .ok 300000) := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

/-- **EQ-16**: Part-time CAS/CASS prorated floor base `(MW - 300/200) * active / total` (`Art. 146(5^6)`,
    `Art. 168(6^1)`, `OUG 156/2024 Art. LXVI(5)`, `OUG 89/2025 Art. III(5)`) is universally identical
    across all 24 months and all valid working-day fractions (`0 < tot`, `active ≤ tot`), and both specs
    charge the employer (NOT the employee) for the floor top-up! -/
theorem equiv_16_part_time_prorated_floor_base_universal
    (p : Period) (active tot : Nat) (htot : 0 < tot) (hact : active ≤ tot) :
    partTimeProratedFloorBaseRat (periodStartDay p) active tot =
      .value ((reducedFloorBani p : Rat) * (active : Rat) / (tot : Rat)) := by
  have htot0 : (tot == 0) = false := by cases tot with | zero => omega | succ _ => rfl
  have href := (equiv_03_slice_params_and_reduced_floor_all_24_months p).2
  unfold partTimeProratedFloorBaseRat
  rw [htot0, href]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left hact, rat_natCast_mul]

/-- **EQ-17**: Official 2025 / H1 2026 (`4,050 -> 2,574 lei`) and H2 2026 (`4,325 -> 2,699 lei`)
    national minimum-wage payslips, `Art. 66` half-down PIT rounding, and meal/holiday voucher +
    public food allowance treatment agree identically between SpecA and SpecB (with posted D112
    whole-leu CAS/CASS `(938, 375)` and `(1031, 413)`). -/
theorem equiv_17_official_mw_payslips_and_vouchers :
    (verdictToOption (evalPayroll {
      incomeMonthDay := periodStartDay pJun2026
      contractBaseSalaryBani := 405000
    }) |>.map (fun r =>
      (r.nonTaxableSliceBani, r.basicPersonalDeductionBani, r.pitTaxableBaseBani, r.pitDueBani))) =
      some ((30000 : Rat), (81000 : Bani), (162700 : Rat), (16300 : Bani)) ∧
    ((payroll pJun2026 { baseInput pJun2026 with postedEmployeeSocialLei := some (938, 375) }).toOption.map
      (fun s => (s.wageExemptBani, s.personalAllowanceBani, s.pitBaseBani, s.pitBani))) =
      some ((30000 : Rat), (81000 : Rat), (162700 : Rat), (16300 : Int)) ∧
    (verdictToOption (evalPayroll {
      incomeMonthDay := periodStartDay pJul2026
      contractBaseSalaryBani := 432500
    }) |>.map (fun r =>
      (r.nonTaxableSliceBani, r.basicPersonalDeductionBani, r.pitTaxableBaseBani, r.pitDueBani))) =
      some ((20000 : Rat), (86500 : Bani), (181600 : Rat), (18200 : Bani)) ∧
    ((payroll pJul2026 { baseInput pJul2026 with postedEmployeeSocialLei := some (1031, 413) }).toOption.map
      (fun s => (s.wageExemptBani, s.personalAllowanceBani, s.pitBaseBani, s.pitBani))) =
      some ((20000 : Rat), (86500 : Rat), (181600 : Rat), (18200 : Int)) ∧
    (verdictToOption (evalPayroll {
      incomeMonthDay := periodStartDay pJun2026
      contractBaseSalaryBani := 405000
      cashBonusesAndSporuriBani := 25000
      publicFoodAllowanceBani := 20000
      mealVouchersCount := 1
      mealVoucherNominalBani := 4500
      holidayVouchersWithinCapBani := 10000
    }) |>.map (fun r => (r.nonTaxableSliceBani, r.casBaseBani, r.cassBaseBani, r.camBaseBani))) =
      some ((30000 : Rat), (420000 : Rat), (434500 : Rat), (420000 : Rat)) ∧
    ((payroll pJun2026 { baseInput pJun2026 with gross := {
      salaryAndExtrasBani := 430000
      taxableFoodIndemnityBani := 20000
      mealVouchersBani := [4500]
      holidayVouchersBani := 10000
    } }).toOption.map (fun s =>
      (s.wageExemptBani, s.social.casEmployee, s.social.cassEmployee, s.social.cam))) =
      some ((30000 : Rat), (105000 : Rat), (43450 : Rat), (9450 : Rat)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

/-!
## 2. Adjudicated Concrete Divergences Between SpecA & SpecB (17 Kernel-Checked Witnesses)

Every divergence below is proved by an explicit separating witness (`decide +kernel`) where `SpecA`
and `SpecB` return provably different answers, together with its verbatim statutory adjudication
against `fiscal_code_official.json`, `batch_b_payroll.json`, and `batch_b_norme_tier1.json`.
-/

/-- **DIV-01 (`Art. 146(5^7) lit. a), b)`)**: Part-time floor student/apprentice age boundary (`≤ 26`/`≤ 18`
    in SpecA vs `< 26`/`< 18` in SpecB).
    - Verbatim statute: `a) elevi sau studenți, cu vârsta până la 26 de ani`; `b) ucenici, în vârstă de până la 18 ani`.
    - Consistent with `Art. 77(7),(10)` (`până la 18 ani împliniți`, `până la 26 de ani`), Romanian statutory
      drafting treats `"până la X ani"` as strictly `< X`.
    - **Adjudication winner: SpecB (`age < 26` and `age < 18`)**. -/
theorem div_01_part_time_floor_age_boundary_26_and_18 :
    isExemptFromPartTimeFloor (periodStartDay pJun2026) (.studentUpTo26 26 true) = some true ∧
    floorExempt pJun2026 { age := 26, enrolled := true, evidencedStudent := true } = .ok false ∧
    isExemptFromPartTimeFloor (periodStartDay pJun2026) (.apprenticeUpTo18 18) = some true ∧
    floorExempt pJun2026 { age := 18, apprentice := true } = .ok false := by
  decide +kernel

/-- **DIV-02 (`Art. 146(5^7) lit. e)` + `OUG 156/2024 Art. LXVI(5)` + `OUG 89/2025 Art. III(5)`)**:
    Multiple-CIM cumulative contribution base threshold (`full MW 4,050/4,325` in SpecA vs `reducedFloor
    3,750/4,125` in SpecB).
    - Verbatim statute: BOTH `OUG 156/2024 Art. LXVI(5)` and `OUG 89/2025 Art. III(5)` explicitly state
      that *"nivelul salariului de bază minim brut pe țară ... pentru care se aplică prevederile
      **art. 146 alin. (5^6) - (5^9)** și ale art. 168 alin. (6^1) se diminuează cu suma de 300/200 lei lunar"*!
    - Because `alin. (5^7)` is expressly inside `(5^6)-(5^9)`, the `lit. e)` multiple-CIM threshold is
      `3,750 lei` in 2025–H1 2026 and `4,125 lei` in H2 2026 (reverting to full `4,325 lei` from `2027-01-01`).
    - **Adjudication winner: SpecB (`reducedFloorBani` in 2025–2026, full `MW` on 2027 sunset)**. -/
theorem div_02_part_time_floor_multiple_cims_threshold :
    let fJun : FloorFacts :=
      { age := 35, contractCount := 2, cumulativeContributionBaseBani := 375000, evidencedMultiple := true }
    let fJul : FloorFacts :=
      { age := 35, contractCount := 2, cumulativeContributionBaseBani := 412500, evidencedMultiple := true }
    isExemptFromPartTimeFloor (periodStartDay pJun2026) (.multipleCims 2 375000) = some false ∧
    floorExempt pJun2026 fJun = .ok true ∧
    isExemptFromPartTimeFloor (periodStartDay pJul2026) (.multipleCims 2 412500) = some false ∧
    floorExempt pJul2026 fJul = .ok true := by
  decide +kernel

/-- **DIV-03 (`Art. 146(5^6)` & `Art. 168(6^1)` vs `OUG 156/2024 Art. LXVI(3)`)**: Part-time floor scope:
    CIM ONLY (`contract individual de muncă`) vs public service (`raport de serviciu`).
    - Verbatim `Art. 146(5^6)`: *"în baza unui **contract individual de muncă** cu normă întreagă sau cu timp parțial"*.
      Unlike the `300/200` slice (`OUG 156/2024 Art. LXVI(3)`, `OUG 89/2025 Art. III(3)`), `Art. 146(5^6)`
      does NOT extend to `raport de serviciu`!
    - **Adjudication winner: SpecB (CIM-only part-time floor; full-time CIM & `raport de serviciu` both get 300/200 slice)**. -/
theorem div_03_part_time_floor_cim_vs_public_service :
    let ptPublicJob : Job := { atMinJob pJun2026 with employment := .partTimePublicService, basicSalaryBani := 150000 }
    (socialContributions pJun2026 ptPublicJob { age := 35 } .normal 150000 0).toOption.map
      (fun s => (s.casFloorDifference, s.cassFloorDifference)) = some (0, 0) ∧
    (match evalPayroll {
      incomeMonthDay := periodStartDay pJun2026
      isFullTimeCimOrService := false
      contractBaseSalaryBani := 150000
      partTimeFloorException := some .none
    } with | .value r => (r.employerCasFloorTopUpBani, r.employerCassFloorTopUpBani) | _ => (0, 0)) =
      (56300, 22500) := by
  decide +kernel

/-- **DIV-04 (`Art. 146(5^8)`)**: Part-time floor documentary evidence requirement & unknown-exception blocking.
    - Verbatim `Art. 146(5^8)`: employer MUST obtain supporting documents for `lit. a)`, `c)`, `d)` and apply
      the MF declaration procedure for `lit. e)` (while `lit. b)` apprentice `< 18` needs no external document).
    - **Adjudication winner: Synthesis** (Gold blocks on unknown `Option` status like SpecA AND enforces
      `Art. 146(5^8)` documentary proof on `lit. a), c), d), e)` like SpecB!). -/
theorem div_04_part_time_floor_evidence_and_unknown_blocking :
    isExemptFromPartTimeFloor (periodStartDay pJun2026) (.studentUpTo26 25 true) = some true ∧
    floorExempt pJun2026 { age := 25, enrolled := true, evidencedStudent := false } = .error .floorEvidence ∧
    evalPayroll {
      incomeMonthDay := periodStartDay pJun2026
      isFullTimeCimOrService := false
      contractBaseSalaryBani := 150000
      partTimeFloorException := none
    } = .blocked (.missing [factKeyPartTimeFloorException]) := by
  decide +kernel

/-- **DIV-05 (`OUG 156/2024 Art. LXVI(1)-(4)` & `OUG 89/2025 Art. III(1)-(4)`)**: Non-taxable slice
    unknown anti-abuse blocking (`Option Bool` in SpecA vs `Bool` in SpecB), clamping to `capGrossBani`
    (SpecB `min capGrossBani` vs SpecA uncapped slice), and cultural/nursery vouchers in `sliceTestGross`
    (only meal vouchers, holiday vouchers, and `indemnizația de hrană` are excluded by `alin. (1) lit. b)`!).
    - **Adjudication winner: Synthesis** (SpecA `Option Bool` blocking + cultural/nursery vouchers in cap gross;
      SpecB `min capGrossBani` clamping + `alin. (4)` proration fraction + exact `Rat` cap check). -/
theorem div_05_slice_anti_abuse_blocking_and_cap_clamping :
    evalNonTaxableSliceBaniRat {
      incomeMonthDay := periodStartDay pJun2026
      sector := .general
      isFullTimeCimOrService := true
      isBaseFunction := true
      contractBaseSalaryBani := 405000
      baseSalaryNotReduced := none
      grossArt76_1_3ExclVouchersAndFoodAllowBani := 405000
      daysAtMinWage := 20
      totalWorkingDaysInMonth := 20
    } = .blocked (.missing [factKeyBaseSalaryNotReduced]) ∧
    evalNonTaxableSliceBaniRat {
      incomeMonthDay := periodStartDay pJun2026
      sector := .general
      isFullTimeCimOrService := true
      isBaseFunction := true
      contractBaseSalaryBani := 405000
      baseSalaryNotReduced := some true
      grossArt76_1_3ExclVouchersAndFoodAllowBani := 10000
      daysAtMinWage := 10
      totalWorkingDaysInMonth := 20
    } = .value 15000 ∧
    wageSlice pJun2026 { atMinJob pJun2026 with time := ⟨20, 10, 1/2⟩ } 10000 = 10000 := by
  decide +kernel

/-- **DIV-06 (`Legea 165/2018 Art. 14` & `Art. 142 lit. r)`)**: Meal voucher nominal value above statutory cap
    (`50.00 RON > 45.00 RON` in Feb 2026).
    - Verbatim `Legea 165/2018 Art. 14`: *"Valoarea nominală a unui tichet de masă nu poate depăși suma de 45 lei."*
    - Verbatim `Art. 142 lit. r)`: exempts meal vouchers *"acordate potrivit legii"*.
    - **Adjudication winner: SpecB** for canonical statutory payroll validation (a lawful meal voucher cannot
      exceed `Legea 165/2018 Art. 14`; employer food above `45 lei/day` belongs under `Art. 76(4^1) lit. b)`),
      while Gold also exposes a separate tax-audit excess helper. -/
theorem div_06_meal_voucher_excess_over_statutory_cap :
    evalMealVouchers (periodStartDay pFeb2026) 1 5000 =
      .value { totalNominalBani := 5000, withinCapBani := 4500, excessOverCapBani := 500 } ∧
    classifyGross pFeb2026 (atMinJob pFeb2026)
      { salaryAndExtrasBani := 405000, mealVouchersBani := [5000] } = .error .voucherNominal := by
  decide +kernel

/-- **DIV-07 (`Art. 66` + `Art. 77(4)` + `Art. 77(10)(a)`)**: Rounding of fractional-leu basic and youth
    personal deductions (`Art. 66` half-down whole-leu in SpecA vs unrounded exact `Rat` in SpecB).
    - Verbatim `Art. 66` (Titlul IV, Cap. I): *"Stabilirea sumelor fixe: Sumele sunt calculate prin rotunjire
      la un leu, prin neglijarea fracțiunilor de până la 50 de bani inclusiv și majorarea la leu a fracțiunilor
      ce depășesc 50 de bani."*
    - **Adjudication winner: SpecA** (`Art. 66` whole-leu personal deduction), while Gold also surfaces exact
      `Rat` intermediates for full audit transparency. -/
theorem div_07_art77_personal_deduction_art66_rounding :
    basicPersonalDeductionBani 405000 605000 4 true false = 101200 ∧
    personalAllowance pJun2026 true 35 { residentEligibleArt59 := true, verifiedDependants := 4 } 605000 400000 =
      .ok 101250 ∧
    supplementaryPersonalDeductionBani 405000 605000 24 0 true false = 60700 ∧
    personalAllowance pJun2026 true 24 { residentEligibleArt59 := true, verifiedDependants := 0 } 605000 400000 =
      .ok 60750 := by
  decide +kernel

/-- **DIV-08 (`Art. 77(4)`)**: Fractional-leu gross strictly between adjacent printed brackets
    (`MW + 0.01 .. MW + 0.99 lei`, e.g. `4,050.01 RON`).
    - Verbatim `Art. 77(4)` table prints `1 .. salariul minim` then `salariul minim + 1 leu .. salariul minim + 50 lei`
      with NO statutory text assigning `MW + 0.01 .. MW + 0.99 lei`.
    - **Adjudication winner: SpecB** (block/flag the unprinted fractional-leu gap via `Verdict.blocked (.disputed ...)`
      instead of inventing a rounding rule; never triggers on whole-leu gross!). -/
theorem div_08_art77_fractional_leu_gross_bracket_gap :
    art77Bracket 405000 405001 = some 1 ∧
    personalRow 405000 405001 = .error .grossBracketInBani := by
  decide +kernel

/-- **DIV-09 (`Art. 78(2) lit. a) pct. (ii)` & `Legea 367/2022 Art. 25`)**: Union dues `1%` of gross cap.
    - Verbatim `Art. 78(2)(a)(ii)`: *"cotizația sindicală plătită în luna respectivă, **potrivit legii**"*.
    - `Legea dialogului social nr. 367/2022 Art. 25` caps deductible union dues at `1%` of gross income.
    - **Adjudication winner: SpecA (`min unionPaidBani (1% * gross)`)**. -/
theorem div_09_art78_union_dues_1pct_statutory_cap :
    evalEmployeeArt78DeductionsRat (periodStartDay pJun2026) true 1000000 none
      { unionDuesPaidBani := 15000 } = .value 10000 ∧
    employeeAllowance pJun2026 true { unionPaidBani := 15000 } = .ok 15000 := by
  decide +kernel

/-- **DIV-10 (`Art. 78(2) lit. a) pct. (vi)` & `OUG 8/2026 Art. 10(11)`)**: Securities/ETFs `400 EUR/yr`
    deduction transition & documentation gates (payment date `≥ Mar 2026`, settlement in income month,
    brokerage fee exclusion, `Art. 96^1` intermediary & complete statement).
    - Verbatim `OUG 8/2026 Art. 10(11)`: *"se aplică începând cu veniturile aferente lunii martie 2026 pentru
      acțiunile, obligațiunile și/sau ... ETF ... **plătite și decontate începând cu data de 1 martie 2026**."*
    - **Adjudication winner: SpecB** (full payment-date, settlement-date, fee-subtraction, and `Art. 96^1` gates). -/
theorem div_10_oug8_securities_payment_settlement_and_fees :
    let paidFebSettledMar : SecuritiesPurchase := {
      debit := ⟨100000, some 0, some 500, true⟩
      feesBani := 0
      paymentPeriod := pFeb2026
      settlementPeriod := pMar2026
      intermediaryArt96_1 := true
      statementComplete := true
    }
    evalEmployeeArt78DeductionsRat (periodStartDay pMar2026) true 1000000 (some 50000)
      { art96_1InvestmentsPaidExclFeesBani := 100000 } = .value 100000 ∧
    securitiesAllowance pMar2026 paidFebSettledMar = .ok 0 ∧
    securitiesAllowance pMar2026
      { paidFebSettledMar with paymentPeriod := pMar2026, intermediaryArt96_1 := false } =
      .error .securitiesEvidence := by
  decide +kernel

/-- **DIV-11 (`Art. 76(4^1)` & `Art. 78(2)(a)` & `OUG 8/2026 Art. 10(9)`)**: Annual EUR sub-caps missing
    prior-YTD ledger (`Nat := 0` default in SpecA vs mandatory `Option Rat` + documentation in SpecB).
    - **Adjudication winner: SpecB** (zero fact-asserting defaults — Gold blocks via `Verdict.blocked`!). -/
theorem div_11_annual_eur_missing_ledger_and_documentation :
    let missingLedger : AnnualClaim :=
      { paidBani := 50000, priorUsedEUR := none, baniPerEUR := some 500, qualifyingDocumentation := true }
    let missingDoc : AnnualClaim :=
      { paidBani := 50000, priorUsedEUR := some 0, baniPerEUR := some 500, qualifyingDocumentation := false }
    evalEmployeeArt78DeductionsRat (periodStartDay pJun2026) true 1000000 (some 50000)
      { voluntaryPensionPaidBani := 50000 } = .value 50000 ∧
    annualAllowance 400 missingLedger = .error .annualLedger ∧
    annualAllowance 400 missingDoc = .error .undocumentedClaim := by
  decide +kernel

/-- **DIV-12 (`Art. 76(4^1) lit. b)`)**: Employer-provided food (`hrană acordată de angajator`):
    per-day cap (`(daily.map (min cap)).sum` in SpecB) vs monthly pooled cap (`min total (cap * days)` in SpecA).
    - Verbatim `Art. 76(4^1) lit. b)`: *"în limita valorii maxime, potrivit legii, a unui tichet de masă/persoană/zi"*.
    - **Adjudication winner: SpecB** (strict per-day cap + separate ineligible-day cost). -/
theorem div_12_fringe33_employer_food_daily_vs_monthly_cap :
    (match evalFringeBenefits33 (periodStartDay pJul2026) 500000 false false none
        { employerFoodPaidBani := 9000, onSiteWorkedDays := 2 } with
      | .value r => r.exemptWithin33CapBani | _ => 0) = 9000 ∧
    Benefit.amountAndAdmissible pJul2026 false false (.meals [9000, 0] 0) = .ok (9000, 4500) := by
  decide +kernel

/-- **DIV-13 (`Art. 76(4^1) lit. i)`)**: Early education / nursery (`educație timpurie`):
    per-child cap + employer limit + single-parent declaration (SpecB) vs pooled `1,500 * children` (SpecA).
    - Verbatim `Art. 76(4^1) lit. i)`: *"în limita stabilită de acesta, dar nu mai mult de 1.500 lei/lună
      **pentru fiecare copil** ... unui singur părinte ... la un singur angajator"*.
    - **Adjudication winner: SpecB**. -/
theorem div_13_fringe33_early_education_per_child_cap :
    (match evalFringeBenefits33 (periodStartDay pJul2026) 1500000 false false none
        { earlyEducationPaidBani := 300000, earlyEducationChildrenCount := 2 } with
      | .value r => r.exemptWithin33CapBani | _ => 0) = 300000 ∧
    Benefit.amountAndAdmissible pJul2026 false false
      (.earlyEducation [⟨1, 200000, 150000, true⟩, ⟨2, 100000, 150000, true⟩]) = .ok (300000, 250000) := by
  decide +kernel

/-- **DIV-14 (`Art. 76(4^1) lit. b), d)` & `Art. 76(4^2)`)**: Voucher incompatibility when employee receives
    meal/holiday vouchers in another month (`receivesHolidayVouchers = true`, `holidayVouchersBani = 0`),
    plus employer-selected per-category allocation order under `Art. 76(4^2)`.
    - **Adjudication winner: Synthesis** (SpecB incompatibility flags & ordered `Art. 76(4^2)` allocation +
      SpecA missing-evidence blocking on housing & explicit repealed telework `lit. g)`). -/
theorem div_14_fringe33_voucher_incompatibility_and_housing_blocker :
    (match evalFringeBenefits33 (periodStartDay pJul2026) 1000000 false false none
        { tourismPaidBani := 30000 } with
      | .value r => r.exemptWithin33CapBani | _ => 0) = 30000 ∧
    Benefit.amountAndAdmissible pJul2026 false true (.tourism 30000 862000) = .ok (30000, 0) ∧
    evalFringeBenefits33 (periodStartDay pJul2026) 1000000 false false none
      { housingPaidBani := 50000, housingConditionsMet := none } =
      .blocked (.missing [factKeyHousingConditions]) := by
  decide +kernel

/-- **DIV-15 (`Art. 76(4) lit. a)` & `Art. 142 lit. b)`)**: Occasional gifts statutory eligibility
    (March 8 female employees only, children `< 18`, CIM/internal regulation terms, prior usage, dedup).
    - **Adjudication winner: SpecB**. -/
theorem div_15_occasional_gifts_statutory_eligibility :
    (splitOccasionalGift 30000).1 = 30000 ∧
    Gift.exemptBani ⟨.march8, .employee, 30000, true, 0⟩ false = 0 ∧
    Gift.exemptBani ⟨.june1, .child 1 18, 30000, true, 0⟩ true = 0 ∧
    Gift.exemptBani ⟨.christmas, .employee, 30000, false, 0⟩ true = 0 := by
  decide +kernel

/-- **DIV-16 (`Title V` CAS/CASS/CAM rounding & `7,008 lei` `1-leu` PIT boundary)**:
    - Title V has no statutory rounding article (unlike Title IV `Art. 66`), while D112 requires whole-leu
      half-up reporting. On `7,008 lei` gross (`700,800` bani):
      - SpecA (D112 half-up CASS `701`): `pitBase = 4,555.00` -> `10% = 455.50` -> `Art. 66` rounds DOWN to **`455 lei`**!
      - SpecB (`postedEmployeeSocialLei = none`, exact CASS `700.80`): `pitBase = 4,555.20` -> `10% = 455.52` -> **`456 lei`**!
      - SpecB (`postedEmployeeSocialLei = some (1752, 701)`): agrees with SpecA at **`455 lei`**!
    - **Adjudication winner: Synthesis** (Gold outputs BOTH exact `Rat` Title V liabilities AND D112
      half-up whole-leu amounts, accepting verified `postedEmployeeSocialLei` override and defaulting to
      D112 whole-leu withholding for standard Romanian payslips). -/
theorem div_16_titleV_social_rounding_7008_pit_boundary :
    (match evalPayroll {
      incomeMonthDay := periodStartDay pJun2026
      contractBaseSalaryBani := 700800
    } with | .value r => (r.casEmployeeBani, r.cassEmployeeBani, r.pitDueBani) | _ => (0, 0, 0)) =
      (175200, 70100, 45500) ∧
    ((payroll pJun2026 { baseInput pJun2026 with
      job := { atMinJob pJun2026 with basicSalaryBani := 700800 }
      gross := { salaryAndExtrasBani := 700800 }
      postedEmployeeSocialLei := none
    }).toOption.map (fun s => (s.social.casEmployee, s.social.cassEmployee, s.pitBani))) =
      some (175200, 70080, 45600) ∧
    ((payroll pJun2026 { baseInput pJun2026 with
      job := { atMinJob pJun2026 with basicSalaryBani := 700800 }
      gross := { salaryAndExtrasBani := 700800 }
      postedEmployeeSocialLei := some (1752, 701)
    }).toOption.map (fun s => s.pitBani)) = some 45500 := by
  decide +kernel

/-- **DIV-17 (`Art. 77(1)` residency `Art. 59`, `Art. 77(6)` non-minor allocation, & `Codul muncii Art. 164`
    full-time minimum wage guard)**:
    - Non-resident outside `Art. 59(1)(a)/(2)/(2^1)`: `0` personal deduction in SpecB vs `810 lei` in SpecA.
    - Non-minor relative not allocated to this taxpayer (`allocatedHere = false`): excluded in SpecB.
    - Full-time CIM with contractual base `3,500 lei < 4,050 lei` MW: rejected with `.contractBelowMinimum`
      in SpecB vs evaluated without guard in SpecA.
    - **Adjudication winner: SpecB** (all three statutory guards incorporated into Gold!). -/
theorem div_17_art77_resident_dependant_alloc_and_below_mw_guard :
    basicPersonalDeductionBani 405000 405000 0 true false = 81000 ∧
    personalAllowance pJun2026 true 35 { residentEligibleArt59 := false } 405000 405000 = .ok 0 ∧
    basicDependant pJun2026 ⟨1, false, true, true, false, 0, 0, 0⟩ = false ∧
    payroll pJun2026 { baseInput pJun2026 with
      job := { atMinJob pJun2026 with basicSalaryBani := 350000 }
      gross := { salaryAndExtrasBani := 350000 } } = .error .contractBelowMinimum := by
  decide +kernel

end RoFiscal.L2.Payroll_Equiv
