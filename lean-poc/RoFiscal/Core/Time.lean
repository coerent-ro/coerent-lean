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

def calendarFY (y : Nat) : FiscalYear :=
  { startDay := ymd (y : Int) 1 1
    endDayExcl := ymd ((y + 1 : Nat) : Int) 1 1
    startYear := y
    endYear := y
    isModified := false }

def modifiedFY (sy : Nat) (sm sd : Nat) (ey : Nat) (em ed : Nat) : FiscalYear :=
  { startDay := ymd (sy : Int) sm sd
    endDayExcl := ymd (ey : Int) em ed
    startYear := sy
    endYear := ey
    isModified := true }

/-- Rule applicability axis (distinct from text valid-time). -/
inductive Applicability where
  | always
  | fiscalYearsStartingFrom (year : Nat)               -- Art. 45 alin. (23): FY 2025 or modified FY starting in 2025
  | untilEnd (calendarStopYear : Nat) (modEndYear : Nat) -- Art. 18^1 alin. (17): 31.12.2026 or modified FY ending in 2027
  | cohortIncomeYear (year : Nat)                      -- Art. 133 alin. (28): 2023 income cohort
  | modifiedFYStartedIn (year : Nat)                   -- OG 3/2025 Art. IV: modified FY begun in 2024
deriving DecidableEq, Repr

def Applicability.matches (app : Applicability) (fy : FiscalYear) (incomeYear : Nat) : Bool :=
  match app with
  | .always => true
  | .fiscalYearsStartingFrom y => decide (y ≤ fy.startYear)
  | .untilEnd calStop modStop =>
      if fy.isModified then decide (fy.endYear ≤ modStop)
      else decide (fy.endYear ≤ calStop)
  | .cohortIncomeYear y => decide (incomeYear == y)
  | .modifiedFYStartedIn y => fy.isModified && decide (fy.startYear == y)

end RoFiscal.Core
