-- ABOUTME: Exact rational bounds, sums and basis-point conversion for fiscal calculations.
-- ABOUTME: Proves the order and arithmetic laws used by rules without opening names in Core.

import Init.Data.Rat

namespace RoFiscal.Core.RatUtil

def minRat (a b : Rat) : Rat := if a ≤ b then a else b

def maxRat (a b : Rat) : Rat := if a ≤ b then b else a

def clampNonneg (x : Rat) : Rat := if 0 ≤ x then x else 0

def subNonneg (a b : Rat) : Rat := clampNonneg (a - b)

def sumRat (xs : List Rat) : Rat := xs.foldl (· + ·) 0

def bpsToRat (bps : Nat) : Rat := (bps : Rat) / 10000

theorem minRat_le_left (a b : Rat) : minRat a b ≤ a := by
  unfold minRat
  split
  · exact Rat.le_refl
  · next h => exact Rat.le_total.resolve_left h

theorem minRat_le_right (a b : Rat) : minRat a b ≤ b := by
  unfold minRat
  split
  · assumption
  · exact Rat.le_refl

theorem minRat_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ minRat a b := by
  unfold minRat
  split <;> assumption

theorem le_maxRat_left (a b : Rat) : a ≤ maxRat a b := by
  unfold maxRat
  split
  · assumption
  · exact Rat.le_refl

theorem le_maxRat_right (a b : Rat) : b ≤ maxRat a b := by
  unfold maxRat
  split
  · exact Rat.le_refl
  · next h => exact Rat.le_total.resolve_left h

theorem clampNonneg_nonneg (x : Rat) : 0 ≤ clampNonneg x := le_maxRat_left 0 x

theorem clampNonneg_eq_maxRat (x : Rat) : clampNonneg x = maxRat 0 x := rfl

theorem clampNonneg_eq_if_le (x : Rat) : (if x ≤ 0 then 0 else x) = clampNonneg x := by
  unfold clampNonneg
  split
  · next h =>
    split
    · next h' => exact Rat.le_antisymm h' h
    · rfl
  · next h => exact (ite_eq_left (Rat.le_total.resolve_left h)).symm

theorem clampNonneg_of_nonneg {x : Rat} (h : 0 ≤ x) : clampNonneg x = x :=
  ite_eq_left h

theorem clampNonneg_eq_lt (x : Rat) : (if x < 0 then 0 else x) = clampNonneg x := by
  unfold clampNonneg
  by_cases h : x < 0
  · rw [ite_eq_left h, ite_eq_right (Rat.not_le.mpr h)]
  · rw [ite_eq_right h, ite_eq_left (Rat.not_lt.mp h)]

theorem subNonneg_nonneg (a b : Rat) : 0 ≤ subNonneg a b :=
  clampNonneg_nonneg (a - b)

/-- The left fold satisfies the same recursion as the fiscal rules' list sums. -/
theorem sumRat_cons (x : Rat) (xs : List Rat) : sumRat (x :: xs) = x + sumRat xs := by
  unfold sumRat
  rw [List.foldl_cons, Rat.add_comm 0 x, List.foldl_assoc]

theorem div_nonneg_of_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem sub_nonneg_of_le {a b : Rat} (h : b ≤ a) : 0 ≤ a - b :=
  (Rat.le_iff_sub_nonneg b a).mp h

theorem sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem add_sub_cancel (a b : Rat) : a + b - b = a := Rat.add_sub_cancel

theorem sub_add_cancel (a b : Rat) : a - b + b = a := Rat.sub_add_cancel

theorem subNonneg_eq_if_le (a b : Rat) : (if a ≤ b then 0 else a - b) = subNonneg a b := by
  unfold subNonneg
  by_cases h : a ≤ b
  · rw [ite_eq_left h, ← clampNonneg_eq_if_le]
    have hsub : a - b ≤ 0 := by
      have h0 : 0 ≤ b - a := sub_nonneg_of_le h
      have hneg : -(b - a) ≤ -0 := Rat.neg_le_neg h0
      simpa [Rat.neg_sub, Rat.neg_zero] using hneg
    exact (ite_eq_left hsub).symm
  · have hge : b ≤ a := Rat.le_total.resolve_left h
    rw [ite_eq_right h, clampNonneg_of_nonneg (sub_nonneg_of_le hge)]

theorem subNonneg_of_le {a b : Rat} (h : a ≤ b) : subNonneg a b = 0 := by
  rw [← subNonneg_eq_if_le, ite_eq_left h]

theorem subNonneg_of_ge {a b : Rat} (h : b ≤ a) : subNonneg a b = a - b :=
  clampNonneg_of_nonneg (sub_nonneg_of_le h)

theorem minRat_add_subNonneg (a b : Rat) : minRat a b + subNonneg a b = a := by
  rw [← subNonneg_eq_if_le]
  unfold minRat
  split
  · rw [Rat.add_zero]
  · rw [Rat.add_comm, Rat.sub_add_cancel]

end RoFiscal.Core.RatUtil
