-- ABOUTME: Civil-day calendar arithmetic, half-open validity windows, and fiscal-year applicability.
-- ABOUTME: Models the four time axes (valid time, applicability, event time, knowledge time) in Lean 4 core.

namespace RoFiscal.Core

/-- Civil day count since 1970-01-01 (Howard Hinnant's algorithm, supports day addition for 15/30/90-day deadlines). -/
abbrev Day := Int

def ymd (y : Int) (m d : Nat) : Day :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := y' / 400
  let yoe : Int := y' - era * 400
  let mp : Int := (m : Int) + (if m > 2 then -3 else 9)
  let doy : Int := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Howard Hinnant's `civil_from_days`, qualified to avoid shadowing local calendar helpers. -/
protected def dayToYmd (z : Day) : Int × Nat × Nat :=
  let z' : Int := z + 719468
  let era : Int := z' / 146097
  let doe : Int := z' - era * 146097
  let yoe : Int := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y : Int := yoe + era * 400
  let doy : Int := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp : Int := (5 * doy + 2) / 153
  let dom : Int := doy - (153 * mp + 2) / 5 + 1
  let m : Int := mp + (if mp < 10 then 3 else -9)
  let year : Int := y + (if m ≤ 2 then 1 else 0)
  (year, m.toNat, dom.toNat)

/-- Calendar year of a civil `Day`. -/
def yearOfDay (z : Day) : Int := (RoFiscal.Core.dayToYmd z).1

/-- Calendar month (`1..12`) of a civil `Day`. -/
def monthOfDay (z : Day) : Nat := (RoFiscal.Core.dayToYmd z).2.1

/-- Day of month (`1..31`) of a civil `Day`. -/
def dayOfMonth (z : Day) : Nat := (RoFiscal.Core.dayToYmd z).2.2

def isLeapYear (y : Int) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

def daysInMonth (y : Int) (m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

def validDate (y : Int) (m d : Nat) : Bool :=
  1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ daysInMonth y m

theorem ymd_epoch : ymd 1970 1 1 = 0 := by decide +kernel
theorem ymd_y2k_mar1 : ymd 2000 3 1 = 11017 := by decide +kernel
theorem ymd_deadline_30 : ymd 2026 1 1 + 30 = ymd 2026 1 31 := by decide +kernel
theorem validDate_feb29_2024 : validDate 2024 2 29 = true := by decide +kernel
theorem validDate_feb29_2026 : validDate 2026 2 29 = false := by decide +kernel

theorem dayToYmd_epoch : RoFiscal.Core.dayToYmd 0 = (1970, 1, 1) := by decide +kernel
theorem dayToYmd_leap_day : RoFiscal.Core.dayToYmd (ymd 2000 2 29) = (2000, 2, 29) := by decide +kernel
theorem dayToYmd_neg_year : RoFiscal.Core.dayToYmd (ymd (-1) 3 1 - 1) = (-1, 2, 28) := by decide +kernel

/-- Decompose the 400-year era once to prove both the inverse and the calendar bounds. -/
private theorem dayToYmd_spec (z : Day) :
    let (y, m, dom) := RoFiscal.Core.dayToYmd z
    ymd y m dom = z ∧ validDate y m dom = true := by
  unfold RoFiscal.Core.dayToYmd
  extract_lets z' era doe yoe y doy mp dom m year
  -- The March-based day index reaches 365 only on February 29 of the following year.
  have hdoy : 0 ≤ doy ∧ doy < 366 ∧ (doy = 365 → isLeapYear (y + 1) = true) := by
    have hdoe : 0 ≤ doe ∧ doe < 146097 := by omega
    clear_value doe
    have h4 : yoe / 4 ≤ doe / 1460 ∧ doe / 1460 ≤ yoe / 4 + 1 := by omega
    have h100 : yoe / 100 = doe / 36524 - doe / 146096 := by
      have h : 25 * (yoe / 100) ≤ yoe / 4 := by omega
      by_cases hlast : doe = 146096 <;> omega
    refine ⟨by omega, by omega, ?_⟩
    intro hleapDay
    have hdiv4 : yoe + 1 = 4 * (yoe / 4 + 1) := by omega
    have hcent : yoe + 1 = 400 ∨ yoe + 1 < 100 * (yoe / 100 + 1) := by omega
    unfold y
    delta isLeapYear
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    omega
  constructor
  · have he : y / 400 = era := by omega
    have hyoe : y - era * 400 = yoe := by omega
    -- Undo the March-based month numbering and the January/February year shift.
    have hd : (153 * mp + 2) / 5 + (dom.toNat : Int) - 1 = doy := by
      clear_value doy
      omega
    have hm : (m.toNat : Int) + (if m.toNat > 2 then -3 else 9) = mp := by
      clear_value doy
      omega
    have hy : (if m.toNat ≤ 2 then year - 1 else year) = y := by
      clear_value m y
      omega
    -- Unfold directly so generating the equation lemma stays local to downstream proofs.
    delta ymd
    simp only [hm, hy, he, hyoe, hd, Day]
    omega
  · clear_value doy y
    delta validDate
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hm : 1 ≤ m.toNat ∧ m.toNat ≤ 12 := by omega
    refine ⟨⟨hm, by omega⟩, ?_⟩
    -- Month lengths are fixed except in February.
    delta daysInMonth
    split <;> try omega
    · have hy : year = y + 1 := by omega
      rw [hy]
      split
      · omega
      · next hn =>
        have hshort : doy ≠ 365 := fun h => hn (hdoy.2.2 h)
        omega
    · clear_value m
      grind

/-- Every signed day count round-trips through its civil date. -/
theorem ymd_dayToYmd (z : Day) :
    let (y, m, dom) := RoFiscal.Core.dayToYmd z
    ymd y m dom = z := (dayToYmd_spec z).1

/-- Every signed day count decodes to a valid Gregorian date. -/
theorem validDate_dayToYmd (z : Day) :
    let (y, m, dom) := RoFiscal.Core.dayToYmd z
    validDate y m dom = true := (dayToYmd_spec z).2

/-- Regression (`C-BUG-01`): Lean's `Int` `/` is already Euclidean floor division, so `y' / 400`
    must not double-floor negative years (year `-1` is non-leap and has no phantom Feb 29). -/
theorem ymd_neg_year_no_phantom_feb29 :
    isLeapYear (-1) = false ∧ validDate (-1) 2 29 = false ∧ ymd (-1) 3 1 - ymd (-1) 2 28 = 1 := by
  decide +kernel

/-- Positive-year continuity & exact match for `y ≥ 1` (e.g., `1400..2600` non-negative `y'`,
    where `y' / 400` agrees identically with `(if y' ≥ 0 then y' else y' - 399) / 400`). -/
theorem ymd_nonneg_era_equiv (y : Int) (m : Nat) (hy : 1 ≤ y) :
    let y' : Int := if m ≤ 2 then y - 1 else y
    (if y' ≥ 0 then y' else y' - 399) / 400 = y' / 400 := by
  dsimp only
  split
  · simp [hy]
  · have h2 : 0 ≤ y := by omega
    simp [h2]

/-- 1 January of a later year is a later day, so a value read from a schedule on 1 January of a year
    follows the order of the schedule's steps. -/
theorem ymd_jan1_lt {a b : Int} (h : a < b) : ymd a 1 1 < ymd b 1 1 := by
  unfold ymd
  simp
  omega

theorem ymd_jan1_le {a b : Int} (h : a ≤ b) : ymd a 1 1 ≤ ymd b 1 1 := by
  rcases Int.lt_or_eq_of_le h with hlt | rfl
  · exact Int.le_of_lt (ymd_jan1_lt hlt)
  · exact Int.le_refl _

theorem ymd_dec31_add_one (y : Int) : ymd y 12 31 + 1 = ymd (y + 1) 1 1 := by
  unfold ymd
  simp only [Day]
  simp
  omega

theorem validDate_iff (y : Int) (m d : Nat) :
    validDate y m d = true ↔ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m := by
  unfold validDate
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem daysInMonth_bounds (y : Int) {m : Nat} (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    28 ≤ daysInMonth y m ∧ daysInMonth y m ≤ 31 := by
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => simp [daysInMonth]
  | 4 | 6 | 9 | 11 => simp [daysInMonth]
  | 2 => unfold daysInMonth; cases isLeapYear y <;> decide
  | 0 | _ + 13 => omega

theorem validDate_jan1 (y : Int) : validDate y 1 1 = true := by
  simp [validDate, daysInMonth]

theorem validDate_dec31 (y : Int) : validDate y 12 31 = true := by
  simp [validDate, daysInMonth]

theorem validDate_monthEnd (y : Int) {m : Nat} (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    validDate y m (daysInMonth y m) = true := by
  rw [validDate_iff]
  have h := daysInMonth_bounds y hm1 hm2
  omega

theorem monthOfDay_bounds (z : Day) : 1 ≤ monthOfDay z ∧ monthOfDay z ≤ 12 := by
  have h := (validDate_iff _ _ _).mp (validDate_dayToYmd z)
  exact ⟨h.1, h.2.1⟩

theorem dayOfMonth_bounds (z : Day) :
    1 ≤ dayOfMonth z ∧ dayOfMonth z ≤ daysInMonth (yearOfDay z) (monthOfDay z) := by
  have h := (validDate_iff _ _ _).mp (validDate_dayToYmd z)
  exact ⟨h.2.2.1, h.2.2.2⟩

private theorem ymd_mar1_eq_febEnd_add_one (y : Int) :
    ymd y 3 1 = ymd y 2 (if isLeapYear y then 29 else 28) + 1 := by
  unfold ymd isLeapYear
  simp only [Day, show (3 : Nat) > 2 by decide, show ¬((3 : Nat) ≤ 2) by decide,
    show (2 : Nat) ≤ 2 by decide, show ¬((2 : Nat) > 2) by decide, ite_true, ite_false]
  let q : Int := (y - 1) / 400
  let r : Int := (y - 1) - q * 400
  have hr : 0 ≤ r ∧ r < 400 := by omega
  by_cases hr399 : r = 399
  · have hy400 : y = (q + 1) * 400 := by omega
    have hleap : ((y % 4 == 0 && y % 100 != 0) || y % 400 == 0) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      omega
    rw [hleap]
    simp only [ite_true]
    omega
  · have hq : y / 400 = q := by omega
    have hr1 : y - q * 400 = r + 1 := by omega
    by_cases hleap : ((y % 4 == 0 && y % 100 != 0) || y % 400 == 0) = true
    · rw [hleap]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hleap
      simp only [ite_true]
      omega
    · have hfalse : ((y % 4 == 0 && y % 100 != 0) || y % 400 == 0) = false :=
        Bool.eq_false_iff.mpr hleap
      rw [hfalse]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hleap
      simp only [Bool.false_eq_true, ite_false]
      omega

private theorem monthOffset_step {m₁ m₂ : Nat} (h1 : 3 ≤ m₁) (h2 : m₁ < m₂) (h3 : m₂ ≤ 12) (y : Int) :
    (153 * ((m₁ : Int) + -3) + 2) / 5 + (daysInMonth y m₁ : Int) - 1 <
    (153 * ((m₂ : Int) + -3) + 2) / 5 := by
  match m₁ with
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    simp [daysInMonth]
    omega
  | 0 | 1 | 2 | _ + 12 => omega

private theorem ymd_lt_same_year {y : Int} {m₁ d₁ m₂ d₂ : Nat}
    (h₁ : validDate y m₁ d₁ = true) (h₂ : validDate y m₂ d₂ = true)
    (hlt : m₁ < m₂ ∨ (m₁ = m₂ ∧ d₁ < d₂)) :
    ymd y m₁ d₁ < ymd y m₂ d₂ := by
  rw [validDate_iff] at h₁ h₂
  rcases h₁ with ⟨hm1a, hm1b, hd1a, hd1b⟩
  rcases h₂ with ⟨hm2a, hm2b, hd2a, hd2b⟩
  have hmar := ymd_mar1_eq_febEnd_add_one y
  by_cases hle1 : m₁ ≤ 2
  · by_cases hle2 : m₂ ≤ 2
    · unfold ymd
      simp only [Day, hle1, hle2, show ¬(m₁ > 2) by omega, show ¬(m₂ > 2) by omega, ite_true, ite_false]
      rcases hlt with hm | ⟨rfl, hd⟩
      · have hm1 : m₁ = 1 := by omega
        have hm2 : m₂ = 2 := by omega
        subst hm1; subst hm2
        simp [daysInMonth] at hd1b
        omega
      · omega
    · have h1_le_feb : ymd y m₁ d₁ ≤ ymd y 2 (if isLeapYear y then 29 else 28) := by
        have hm1cases : m₁ = 1 ∨ m₁ = 2 := by omega
        rcases hm1cases with rfl | rfl
        · unfold ymd
          simp only [Day, show (1 : Nat) ≤ 2 by decide, show ¬((1 : Nat) > 2) by decide,
            show (2 : Nat) ≤ 2 by decide, show ¬((2 : Nat) > 2) by decide, ite_true, ite_false]
          simp [daysInMonth] at hd1b
          cases isLeapYear y <;> simp <;> omega
        · unfold ymd
          simp only [Day, show (2 : Nat) ≤ 2 by decide, show ¬((2 : Nat) > 2) by decide,
            ite_true, ite_false]
          cases hleap : isLeapYear y <;> simp [daysInMonth, hleap] at hd1b ⊢ <;> omega
      have hmar_le_2 : ymd y 3 1 ≤ ymd y m₂ d₂ := by
        unfold ymd
        simp only [Day, show ¬((3 : Nat) ≤ 2) by decide, show (3 : Nat) > 2 by decide,
          show ¬(m₂ ≤ 2) by omega, show m₂ > 2 by omega, ite_true, ite_false]
        omega
      simp only [Day] at hmar h1_le_feb hmar_le_2 ⊢
      omega
  · have hgt2 : ¬(m₂ ≤ 2) := by omega
    unfold ymd
    simp only [Day, hle1, hgt2, show m₁ > 2 by omega, show m₂ > 2 by omega, ite_true, ite_false]
    rcases hlt with hm | ⟨rfl, hd⟩
    · have hstep := monthOffset_step (by omega) hm hm2b y
      omega
    · omega

private theorem ymd_in_year_bounds {y : Int} {m d : Nat} (hv : validDate y m d = true) :
    ymd y 1 1 ≤ ymd y m d ∧ ymd y m d ≤ ymd y 12 31 := by
  have h := (validDate_iff y m d).mp hv
  constructor
  · by_cases h1 : m = 1 ∧ d = 1
    · rcases h1 with ⟨rfl, rfl⟩; exact Int.le_refl _
    · exact Int.le_of_lt (ymd_lt_same_year (validDate_jan1 y) hv (by omega))
  · by_cases h2 : m = 12 ∧ d = 31
    · rcases h2 with ⟨rfl, rfl⟩; exact Int.le_refl _
    · have hd31 : m = 12 → d ≤ 31 := by
        intro hm; subst hm; simpa [daysInMonth] using h.2.2.2
      exact Int.le_of_lt (ymd_lt_same_year hv (validDate_dec31 y) (by omega))

/-- `ymd` is strictly monotone in lexicographic `(year, month, day)` order on valid Gregorian dates. -/
theorem ymd_lt_of_valid {y₁ y₂ : Int} {m₁ d₁ m₂ d₂ : Nat}
    (h₁ : validDate y₁ m₁ d₁ = true) (h₂ : validDate y₂ m₂ d₂ = true)
    (hlt : y₁ < y₂ ∨ (y₁ = y₂ ∧ (m₁ < m₂ ∨ (m₁ = m₂ ∧ d₁ < d₂)))) :
    ymd y₁ m₁ d₁ < ymd y₂ m₂ d₂ := by
  rcases hlt with hy | ⟨rfl, hmd⟩
  · have hb1 := (ymd_in_year_bounds h₁).2
    have hb2 := (ymd_in_year_bounds h₂).1
    have hstep := ymd_dec31_add_one y₁
    have hjan := ymd_jan1_le (show y₁ + 1 ≤ y₂ by omega)
    simp only [Day] at hb1 hb2 hstep hjan ⊢
    omega
  · exact ymd_lt_same_year h₁ h₂ hmd

/-- `ymd` is injective on valid Gregorian dates. -/
theorem ymd_injective {y₁ y₂ : Int} {m₁ d₁ m₂ d₂ : Nat}
    (h₁ : validDate y₁ m₁ d₁ = true) (h₂ : validDate y₂ m₂ d₂ = true)
    (heq : ymd y₁ m₁ d₁ = ymd y₂ m₂ d₂) :
    y₁ = y₂ ∧ m₁ = m₂ ∧ d₁ = d₂ := by
  have hlt12 : ¬(y₁ < y₂ ∨ (y₁ = y₂ ∧ (m₁ < m₂ ∨ (m₁ = m₂ ∧ d₁ < d₂)))) := by
    intro h
    have := ymd_lt_of_valid h₁ h₂ h
    simp only [Day] at heq this
    omega
  have hlt21 : ¬(y₂ < y₁ ∨ (y₂ = y₁ ∧ (m₂ < m₁ ∨ (m₂ = m₁ ∧ d₂ < d₁)))) := by
    intro h
    have := ymd_lt_of_valid h₂ h₁ h
    simp only [Day] at heq this
    omega
  omega

/-- Every valid Gregorian date round-trips through `ymd` and `RoFiscal.Core.dayToYmd`. -/
theorem dayToYmd_ymd {y : Int} {m d : Nat} (hv : validDate y m d = true) :
    RoFiscal.Core.dayToYmd (ymd y m d) = (y, m, d) := by
  have heq : ymd (RoFiscal.Core.dayToYmd (ymd y m d)).1
      (RoFiscal.Core.dayToYmd (ymd y m d)).2.1
      (RoFiscal.Core.dayToYmd (ymd y m d)).2.2 = ymd y m d :=
    ymd_dayToYmd (ymd y m d)
  have hvalid : validDate (RoFiscal.Core.dayToYmd (ymd y m d)).1
      (RoFiscal.Core.dayToYmd (ymd y m d)).2.1
      (RoFiscal.Core.dayToYmd (ymd y m d)).2.2 = true :=
    validDate_dayToYmd (ymd y m d)
  rcases ymd_injective hvalid hv heq with ⟨hy, hm, hd⟩
  cases h : RoFiscal.Core.dayToYmd (ymd y m d) with
  | mk y' md' =>
    cases md' with
    | mk m' d' =>
      rw [h] at hy hm hd
      simp only at hy hm hd
      rw [hy, hm, hd]

theorem yearOfDay_ymd {y : Int} {m d : Nat} (hv : validDate y m d = true) :
    yearOfDay (ymd y m d) = y := by
  simp [yearOfDay, dayToYmd_ymd hv]

theorem monthOfDay_ymd {y : Int} {m d : Nat} (hv : validDate y m d = true) :
    monthOfDay (ymd y m d) = m := by
  simp [monthOfDay, dayToYmd_ymd hv]

theorem dayOfMonth_ymd {y : Int} {m d : Nat} (hv : validDate y m d = true) :
    dayOfMonth (ymd y m d) = d := by
  simp [dayOfMonth, dayToYmd_ymd hv]

/-- Canonical Gregorian civil calendar date `(year, month, day)`.
    Qualified as `Core.Date` via `protected` so local boundary date records do not shadow or clash,
    while keeping `Day` as the signed serial representation. -/
protected structure Date where
  year : Int
  month : Nat
  day : Nat
deriving DecidableEq, Repr

/-- Whether a `Core.Date` is a valid Gregorian calendar date (`1 <= month <= 12`, `1 <= day <= daysInMonth`). -/
def Date.isValid (d : Core.Date) : Bool :=
  validDate d.year d.month d.day

/-- Signed civil `Day` count since `1970-01-01` for a `Core.Date`. -/
def Date.serial (d : Core.Date) : Day :=
  ymd d.year d.month d.day

/-- Decode a signed civil `Day` into its canonical `Core.Date`. -/
def Date.ofDay (z : Day) : Core.Date :=
  let (y, m, dom) := RoFiscal.Core.dayToYmd z
  { year := y, month := m, day := dom }

@[simp] theorem Date.isValid_mk (y : Int) (m d : Nat) :
    Core.Date.isValid { year := y, month := m, day := d } = validDate y m d := rfl

@[simp] theorem Date.serial_mk (y : Int) (m d : Nat) :
    Core.Date.serial { year := y, month := m, day := d } = ymd y m d := rfl

theorem Date.isValid_iff (d : Core.Date) :
    d.isValid = true ↔ 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysInMonth d.year d.month :=
  validDate_iff d.year d.month d.day

theorem Date.isValid_ofDay (z : Day) : (Core.Date.ofDay z).isValid = true :=
  validDate_dayToYmd z

theorem Date.serial_ofDay (z : Day) : (Core.Date.ofDay z).serial = z :=
  ymd_dayToYmd z

theorem Date.ofDay_serial {d : Core.Date} (hv : d.isValid = true) :
    Core.Date.ofDay d.serial = d := by
  cases d with
  | mk y m dom =>
    unfold Core.Date.ofDay Core.Date.serial
    rw [dayToYmd_ymd hv]

theorem Date.serial_injective {a b : Core.Date} (ha : a.isValid = true) (hb : b.isValid = true)
    (h : a.serial = b.serial) : a = b := by
  cases a with
  | mk y₁ m₁ d₁ =>
    cases b with
    | mk y₂ m₂ d₂ =>
      rcases ymd_injective ha hb h with ⟨rfl, rfl, rfl⟩
      rfl

theorem ymd_jan1_le_iff (y : Int) (z : Day) :
    ymd y 1 1 ≤ z ↔ y ≤ yearOfDay z := by
  have hz : ymd (yearOfDay z) (monthOfDay z) (dayOfMonth z) = z := ymd_dayToYmd z
  have hv : validDate (yearOfDay z) (monthOfDay z) (dayOfMonth z) = true := validDate_dayToYmd z
  have hbounds := ymd_in_year_bounds hv
  constructor
  · intro hle
    by_cases hlt : yearOfDay z < y
    · have hltDay := ymd_lt_of_valid hv (validDate_jan1 y) (Or.inl hlt)
      simp only [Day] at hz hle hltDay
      omega
    · omega
  · intro hy
    have hjan := ymd_jan1_le hy
    simp only [Day] at hz hbounds hjan ⊢
    omega

theorem lt_ymd_jan1_iff (z : Day) (y : Int) :
    z < ymd y 1 1 ↔ yearOfDay z < y := by
  have h := ymd_jan1_le_iff y z
  simp only [Day] at h ⊢
  omega

theorem yearOfDay_eq_iff (z : Day) (y : Int) :
    yearOfDay z = y ↔ ymd y 1 1 ≤ z ∧ z ≤ ymd y 12 31 := by
  have hge := ymd_jan1_le_iff y z
  have hlt := lt_ymd_jan1_iff z (y + 1)
  have hstep := ymd_dec31_add_one y
  simp only [Day] at hge hlt hstep ⊢
  omega

theorem yearOfDay_mono {a b : Day} (h : a ≤ b) : yearOfDay a ≤ yearOfDay b := by
  have ha := (ymd_jan1_le_iff (yearOfDay a) a).mpr (Int.le_refl _)
  exact (ymd_jan1_le_iff (yearOfDay a) b).mp (Int.le_trans ha h)

/-- For civil days on or after `0000-03-01` (`-719468 ≤ z`), the negative-era branch and `Nat`
    intermediate arithmetic agree identically with `RoFiscal.Core.dayToYmd`. -/
theorem dayToYmd_nonneg_era_equiv (z : Day) (hz : -719468 ≤ z) :
    let z' : Int := z + 719468
    let era : Int := (if z' ≥ 0 then z' else z' - 146096) / 146097
    let doe : Nat := (z' - era * 146097).toNat
    let yoe : Nat := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
    let y : Int := (yoe : Int) + era * 400
    let doy : Nat := doe - (365 * yoe + yoe / 4 - yoe / 100)
    let mp : Nat := (5 * doy + 2) / 153
    let d : Nat := doy - (153 * mp + 2) / 5 + 1
    let m : Nat := if mp < 10 then mp + 3 else mp - 9
    let yFinal : Int := if m ≤ 2 then y + 1 else y
    (yFinal, m, d) = RoFiscal.Core.dayToYmd z := by
  extract_lets z' eraN doeN yoeN yN doyN mpN dN mN yFinal
  unfold RoFiscal.Core.dayToYmd
  extract_lets eraI doeI yoeI yI doyI mpI domI mI yearI
  simp only [Day] at hz
  have hera : eraN = eraI := by
    change ((if z' ≥ 0 then z' else z' - 146096) / 146097) = z' / 146097
    have hz' : z' ≥ 0 := by omega
    simp [hz']
  have hdoeBounds : 0 ≤ doeI ∧ doeI < 146097 := by omega
  have hdoeEq : (doeN : Int) = doeI := by
    have hdoeDef : doeN = (z' - eraI * 146097).toNat := by
      change (z' - eraN * 146097).toNat = (z' - eraI * 146097).toNat
      rw [hera]
    omega
  clear_value eraN doeN eraI doeI
  have hyoeEq : (yoeN : Int) = yoeI := by omega
  have hyoeBounds : 0 ≤ yoeI ∧ yoeI ≤ 399 := by omega
  have hdoyBounds : 0 ≤ doyI ∧ doyI < 366 := by
    have h4 : yoeI / 4 ≤ doeI / 1460 ∧ doeI / 1460 ≤ yoeI / 4 + 1 := by omega
    have h100 : yoeI / 100 = doeI / 36524 - doeI / 146096 := by
      have h : 25 * (yoeI / 100) ≤ yoeI / 4 := by omega
      by_cases hlast : doeI = 146096 <;> omega
    omega
  clear_value yoeN yoeI
  have h4eq : ((yoeN / 4 : Nat) : Int) = yoeI / 4 := by omega
  have h100eq : ((yoeN / 100 : Nat) : Int) = yoeI / 100 := by omega
  have hdoyEq : (doyN : Int) = doyI := by omega
  clear_value doyN doyI
  have hmpEq : (mpN : Int) = mpI := by omega
  have hdomEq : (dN : Int) = domI := by omega
  have hmEq : (mN : Int) = mI := by
    by_cases h10 : mpN < 10
    · have h10I : mpI < 10 := by omega
      change ((if mpN < 10 then mpN + 3 else mpN - 9 : Nat) : Int) =
        mpI + (if mpI < 10 then 3 else -9)
      simp only [h10, h10I, ite_true]
      omega
    · have h10I : ¬(mpI < 10) := by omega
      change ((if mpN < 10 then mpN + 3 else mpN - 9 : Nat) : Int) =
        mpI + (if mpI < 10 then 3 else -9)
      simp only [h10, h10I, ite_false]
      omega
  have hyEq : yN = yI := by omega
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change yFinal = yearI
    omega
  · change mN = mI.toNat
    omega
  · change dN = domI.toNat
    omega

/-- Half-open validity window `[first, stop)`. `stop = none` denotes open-ended validity. -/
structure Window where
  first : Day
  stop : Option Day
deriving DecidableEq, Repr

def Window.wellFormed (w : Window) : Bool :=
  match w.stop with
  | none => true
  | some u => decide (w.first < u)

def Window.contains (w : Window) (d : Day) : Bool :=
  decide (w.first ≤ d) &&
  match w.stop with
  | none => true
  | some u => decide (d < u)

/-- Generic theorem: adjacent half-open windows `[a, b)` and `[b, c)` exclude `b` from the first and include `b` in the second. -/
theorem adjacent_unique (a b c : Day) (_hab : a < b) (hbc : b < c) :
    (Window.mk a (some b)).contains b = false ∧
    (Window.mk b (some c)).contains b = true := by
  simp only [Window.contains]
  grind

/-- Generic theorem: two non-overlapping adjacent windows never both contain the same day `d`. -/
theorem adjacent_disjoint (a b c d : Day) :
    ¬((Window.mk a (some b)).contains d = true ∧ (Window.mk b (some c)).contains d = true) := by
  simp only [Window.contains]
  grind

/-- Taxpayer fiscal year per Art. 16 alin. (1) and (5): calendar year or modified 12-month year. -/
structure FiscalYear where
  startDay : Day
  endDayExcl : Day
  startYear : Nat
  endYear : Nat
  isModified : Bool
deriving DecidableEq, Repr

def mkCalendarFiscalYear (y : Nat) : FiscalYear :=
  { startDay := ymd (y : Int) 1 1
    endDayExcl := ymd ((y + 1 : Nat) : Int) 1 1
    startYear := y
    endYear := y
    isModified := false }

/-- Modified fiscal year from the day `(sy, sm, sd)` up to, but not including, the day `(ey, em, ed)`. Its `endYear`
    is the calendar year of its last day, so a year that runs up to 1 January closes on 31 December of the year
    before (`Art. 16(5^1) lit. a)`). -/
def mkModifiedFiscalYear (sy : Nat) (sm sd : Nat) (ey : Nat) (em ed : Nat) : FiscalYear :=
  { startDay := ymd (sy : Int) sm sd
    endDayExcl := ymd (ey : Int) em ed
    startYear := sy
    endYear := (yearOfDay (ymd (ey : Int) em ed - 1)).toNat
    isModified := true }

/-- Rule applicability axis (distinct from text valid-time). -/
inductive Applicability where
  | always
  | fiscalYearsStartingFrom (year : Nat)               -- Art. 45 alin. (23): FY 2025 or modified FY starting in 2025
  | fiscalYearsStartingUntil (year : Nat)              -- OUG 89/2025 Art. I pct. 52: FY 2028 or modified FY starting in 2028
  | untilEnd (calendarStopYear : Nat) (modEndYear : Nat) -- Art. 18^1 alin. (17): 31.12.2026 or modified FY ending in 2027
  | startingFromUntilEnd (firstYear : Nat) (calendarStopYear : Nat) (modEndYear : Nat) -- Art. 46^2 alin. (10), OG 3/2025 Art. III(2): FY 2025 to 31.12.2028, modified FY starting from 2025 and ending by 2029
  | cohortIncomeYear (year : Nat)                      -- Art. 133 alin. (28): 2023 income cohort
  | modifiedFiscalYearStartedIn (year : Nat)                   -- OG 3/2025 Art. IV: modified FY begun in 2024
deriving DecidableEq, Repr

def Applicability.matches (app : Applicability) (fiscalYear : FiscalYear) (incomeYear : Nat) : Bool :=
  match app with
  | .always => true
  | .fiscalYearsStartingFrom y => decide (y ≤ fiscalYear.startYear)
  | .fiscalYearsStartingUntil y => decide (fiscalYear.startYear ≤ y)
  | .untilEnd calStop modStop =>
      if fiscalYear.isModified then decide (fiscalYear.endYear ≤ modStop)
      else decide (fiscalYear.endYear ≤ calStop)
  | .startingFromUntilEnd first calStop modStop =>
      decide (first ≤ fiscalYear.startYear ∧
        fiscalYear.endYear ≤ if fiscalYear.isModified then modStop else calStop)
  | .cohortIncomeYear y => decide (incomeYear == y)
  | .modifiedFiscalYearStartedIn y => fiscalYear.isModified && decide (fiscalYear.startYear == y)

/-- The closing year of a modified fiscal year on both sides of 1 January: a year that closes on 31 December 2029 still
    meets a limit set for years that end in 2029, and a year that closes on 1 January 2030 or later does not. The same
    holds for 31 December 2027. -/
theorem modifiedFiscalYear_endYear_is_year_of_last_day :
    (mkModifiedFiscalYear 2028 7 1 2030 1 1).endYear = 2029 ∧
    (mkModifiedFiscalYear 2028 7 1 2030 1 2).endYear = 2030 ∧
    (Applicability.untilEnd 2028 2029).matches (mkModifiedFiscalYear 2028 7 1 2030 1 1) 2028 = true ∧
    (Applicability.untilEnd 2028 2029).matches (mkModifiedFiscalYear 2028 7 1 2030 2 1) 2028 = false ∧
    (Applicability.untilEnd 2026 2027).matches (mkModifiedFiscalYear 2026 7 1 2028 1 1) 2026 = true ∧
    (Applicability.untilEnd 2026 2027).matches (mkModifiedFiscalYear 2026 7 1 2028 2 1) 2026 = false := by
  decide +kernel

/-- A rule for fiscal years that start until a given year covers the whole modified year that starts in it. -/
theorem fiscalYearsStartingUntil_covers_the_year_that_starts_in_time :
    (Applicability.fiscalYearsStartingUntil 2028).matches (mkCalendarFiscalYear 2028) 2028 = true ∧
    (Applicability.fiscalYearsStartingUntil 2028).matches (mkModifiedFiscalYear 2028 7 1 2029 7 1) 2028 = true ∧
    (Applicability.fiscalYearsStartingUntil 2028).matches (mkCalendarFiscalYear 2029) 2029 = false ∧
    (Applicability.fiscalYearsStartingUntil 2028).matches (mkModifiedFiscalYear 2029 7 1 2030 7 1) 2029 = false := by
  decide +kernel

/-- A rule from fiscal year 2025 to 31 December 2028, or to the last day of a modified year that ends in 2029, leaves out
    the modified year that began in 2024 and the calendar year 2029. -/
theorem startingFromUntilEnd_covers_years_between_both_limits :
    let applies := fun (fiscalYear : FiscalYear) =>
      (Applicability.startingFromUntilEnd 2025 2028 2029).matches fiscalYear fiscalYear.startYear
    [mkCalendarFiscalYear 2025, mkCalendarFiscalYear 2028, mkModifiedFiscalYear 2025 7 1 2026 7 1,
      mkModifiedFiscalYear 2028 7 1 2030 1 1].all applies = true ∧
    [mkCalendarFiscalYear 2024, mkCalendarFiscalYear 2029, mkModifiedFiscalYear 2024 7 1 2025 7 1,
      mkModifiedFiscalYear 2028 7 1 2030 2 1].any applies = false := by
  decide +kernel

end RoFiscal.Core
