-- ABOUTME: Exact rational bounds, sums and basis-point conversion for fiscal calculations.
-- ABOUTME: Proves the order and arithmetic laws used by rules without opening names in Core.

import Init.Data.Rat

namespace RoFiscal.Core.RatUtil

def minRat (a b : Rat) : Rat := if a ≤ b then a else b

def maxRat (a b : Rat) : Rat := if a ≤ b then b else a

def clampNonneg (x : Rat) : Rat := if 0 ≤ x then x else 0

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

end RoFiscal.Core.RatUtil
