-- ABOUTME: Exact money, rate, BNR exchange-rate, and cited statutory rounding operators.
-- ABOUTME: Uses Int minor units (bani) for linear omega proofs and core Init.Data.Rat for exact intermediates.

import Init.Data.Rat

namespace RoFiscal.Core

inductive Currency where
  | RON
  | EUR
deriving DecidableEq, Repr

/-- Signed minor units (bani for RON, euro-cents for EUR) so losses, credits, and settlements are exact. -/
structure Cash (c : Currency) where
  minor : Int
deriving DecidableEq, Repr

abbrev Bani := Int

/-- Exact statutory rate `num / den` with positive denominator proof. -/
structure Rate where
  num : Nat
  den : Nat
  den_pos : 0 < den
deriving DecidableEq

def Rate.toRat (r : Rate) : Rat :=
  (r.num : Rat) / (r.den : Rat)

/-- Exact charge in minor units (bani) as a core Lean `Rat` — never silently truncated! -/
def Rate.exactBani (r : Rate) (baseBani : Bani) : Rat :=
  (baseBani : Rat) * r.toRat

/-- Exact charge in major units (lei) as a core Lean `Rat`. -/
def Rate.exactLei (r : Rate) (baseBani : Bani) : Rat :=
  ((baseBani : Rat) * r.toRat) / 100

/-- BNR official exchange rate stored with 4 decimals (e.g., 5.0912 RON/EUR = 50912). -/
structure BnrRate where
  ron4 : Nat
  pos : 0 < ron4
deriving Repr

/-- Exact RON equivalent in bani of `eurAmount` whole EUR at `rate` (4 decimals):
    `eurAmount * (ron4 / 10000) * 100 = eurAmount * ron4 / 100`.
    For EUR 100,000, `100000 * ron4 / 100 = 1000 * ron4` bani EXACTLY without rounding! -/
def eur100kInBani (rate : BnrRate) : Nat :=
  rate.ron4 * 1000

/-- Art. 66 (Titlul IV, Cap. I): "prin neglijarea fractiunilor de pana la 50 de bani inclusiv
    si majorarea la leu a fractiunilor ce depasesc 50 de bani." Returns value in bani (multiple of 100). -/
def roundArt66HalfDownBani (b : Nat) : Nat :=
  let rem := b % 100
  if rem ≤ 50 then b - rem else b + (100 - rem)

/-- Contrast policy: standard half-up rounding to whole leu (returns bani, multiple of 100). -/
def roundHalfUpBani (b : Nat) : Nat :=
  let rem := b % 100
  if rem < 50 then b - rem else b + (100 - rem)

/-- Nonnegative exact-Rat helper for Art. 66 half-DOWN rounding (`q ≥ 0` in bani). -/
def roundArt66HalfDownPosRat (q : Rat) : Bani :=
  let d : Int := (q.den : Int)
  let scale : Int := 100 * d
  let leu : Int := q.num / scale
  let rem : Int := q.num % scale
  if 2 * rem ≤ scale then leu * 100 else (leu + 1) * 100

/-- Exact Rat -> whole-leu (in bani) under Art. 66 (half-DOWN at exact 50.00 bani, > 50.00 bani rounds UP,
    magnitude-symmetric on negative rationals).
    Eliminates ALL pre-rounding integer truncation (catches 50.1 bani and 123,450.5 bani exact!). -/
def roundArt66HalfDownRat (q : Rat) : Bani :=
  if 0 ≤ q then roundArt66HalfDownPosRat q else -roundArt66HalfDownPosRat (-q)

/-- Nonnegative exact-Rat helper for standard half-UP rounding (`q ≥ 0` in bani). -/
def roundHalfUpPosRat (q : Rat) : Bani :=
  let d : Int := (q.den : Int)
  let scale : Int := 100 * d
  let leu : Int := q.num / scale
  let rem : Int := q.num % scale
  if 2 * rem < scale then leu * 100 else (leu + 1) * 100

/-- Exact Rat -> whole-leu (in bani) under standard half-UP (< 50.00 bani down, >= 50.00 bani up,
    magnitude-symmetric on negative rationals). -/
def roundHalfUpRat (q : Rat) : Bani :=
  if 0 ≤ q then roundHalfUpPosRat q else -roundHalfUpPosRat (-q)

/-- Half-UP division of natural numbers (`< 1/2` down, `≥ 1/2` up; returns `0` when `den = 0`). -/
def roundHalfUpDivNat (num den : Nat) : Nat :=
  if den = 0 then 0
  else
    let whole := num / den
    let rem := num % den
    if 2 * rem < den then whole else whole + 1

/-- Nonnegative exact-Rat helper for half-UP rounding to the nearest integer unit
    (`< 1/2` down, `≥ 1/2` up; valid for `q ≥ 0`). -/
def roundHalfUpPosUnit (q : Rat) : Int :=
  let d : Int := (q.den : Int)
  let whole : Int := q.num / d
  let rem : Int := q.num % d
  if 2 * rem < d then whole else whole + 1

/-- Exact Rat -> nearest integer unit under magnitude-symmetric half-UP
    (`< 1/2` toward zero, `≥ 1/2` away from zero). Used for whole-leu rounding on lei amounts
    and single-ban rounding on bani amounts. -/
def roundHalfUpUnit (q : Rat) : Int :=
  if 0 ≤ q then roundHalfUpPosUnit q else -roundHalfUpPosUnit (-q)

/-- Exact Rat in bani -> single ban under magnitude-symmetric half-UP. -/
abbrev roundHalfUpBan (q : Rat) : Bani :=
  roundHalfUpUnit q

/-- Nonnegative exact-Rat half-UP rounding to the nearest `Nat` (`q ≤ 0` clamps to `0`;
    `< 1/2` down, `≥ 1/2` up). -/
def roundHalfUpNat (q : Rat) : Nat :=
  if q ≤ 0 then 0 else roundHalfUpDivNat q.num.toNat q.den

/-- Exact Rat -> nearest hundredth (`1/100`) as a `Rat`, under magnitude-symmetric half-UP
    (`< 0.005` toward zero, `≥ 0.005` away from zero). -/
def roundHalfUpHundredths (q : Rat) : Rat :=
  (roundHalfUpUnit (100 * q) : Rat) / 100

theorem roundHalfUpDivNat_eq_add_half {num den : Nat} (hden : 0 < den) :
    roundHalfUpDivNat num den = (2 * num + den) / (2 * den) := by
  unfold roundHalfUpDivNat
  have hne : den ≠ 0 := Nat.ne_of_gt hden
  simp only [hne, ↓reduceIte]
  have hdm : den * (num / den) + num % den = num := Nat.div_add_mod num den
  have hrem_lt : num % den < den := Nat.mod_lt num hden
  have hdm2 : 2 * den * ((2 * num + den) / (2 * den)) + (2 * num + den) % (2 * den) = 2 * num + den :=
    Nat.div_add_mod (2 * num + den) (2 * den)
  have hrem2_lt : (2 * num + den) % (2 * den) < 2 * den := Nat.mod_lt (2 * num + den) (by omega)
  split
  · have hmul : 2 * den * ((2 * num + den) / (2 * den)) + (2 * num + den) % (2 * den) =
        2 * den * (num / den) + (2 * (num % den) + den) := by grind
    have hdiff_lt : 2 * (num % den) + den < 2 * den := by omega
    by_cases hgt : (2 * num + den) / (2 * den) > num / den
    · have h1 : (2 * num + den) / (2 * den) ≥ num / den + 1 := hgt
      have h2 : 2 * den * ((2 * num + den) / (2 * den)) ≥ 2 * den * (num / den + 1) :=
        Nat.mul_le_mul_left (2 * den) h1
      have h3 : 2 * den * (num / den + 1) = 2 * den * (num / den) + 2 * den := Nat.mul_succ (2 * den) (num / den)
      omega
    · by_cases hlt : (2 * num + den) / (2 * den) < num / den
      · have h1 : (2 * num + den) / (2 * den) + 1 ≤ num / den := hlt
        have h2 : 2 * den * ((2 * num + den) / (2 * den) + 1) ≤ 2 * den * (num / den) :=
          Nat.mul_le_mul_left (2 * den) h1
        have h3 : 2 * den * ((2 * num + den) / (2 * den) + 1) =
            2 * den * ((2 * num + den) / (2 * den)) + 2 * den := Nat.mul_succ _ _
        omega
      · omega
  · have hmul : 2 * den * ((2 * num + den) / (2 * den)) + (2 * num + den) % (2 * den) =
        2 * den * (num / den + 1) + (2 * (num % den) - den) := by grind
    have hdiff_lt : 2 * (num % den) - den < 2 * den := by omega
    by_cases hgt : (2 * num + den) / (2 * den) > num / den + 1
    · have h1 : (2 * num + den) / (2 * den) ≥ num / den + 2 := hgt
      have h2 : 2 * den * ((2 * num + den) / (2 * den)) ≥ 2 * den * (num / den + 2) :=
        Nat.mul_le_mul_left (2 * den) h1
      have h3 : 2 * den * (num / den + 2) = 2 * den * (num / den + 1) + 2 * den :=
        Nat.mul_succ (2 * den) (num / den + 1)
      omega
    · by_cases hlt : (2 * num + den) / (2 * den) < num / den + 1
      · have h1 : (2 * num + den) / (2 * den) + 1 ≤ num / den + 1 := hlt
        have h2 : 2 * den * ((2 * num + den) / (2 * den) + 1) ≤ 2 * den * (num / den + 1) :=
          Nat.mul_le_mul_left (2 * den) h1
        have h3 : 2 * den * ((2 * num + den) / (2 * den) + 1) =
            2 * den * ((2 * num + den) / (2 * den)) + 2 * den := Nat.mul_succ _ _
        omega
      · omega

theorem roundHalfUpBani_eq_divNat (b : Nat) :
    roundHalfUpBani b = roundHalfUpDivNat b 100 * 100 := by
  unfold roundHalfUpBani roundHalfUpDivNat
  simp only [show (100 : Nat) ≠ 0 by omega, ↓reduceIte]
  split <;> split <;> omega

theorem roundHalfUpPosUnit_nonneg {q : Rat} (hq : 0 ≤ q) : 0 ≤ roundHalfUpPosUnit q := by
  unfold roundHalfUpPosUnit
  dsimp only
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hden : (0 : Int) < (q.den : Int) := by
    have := q.den_nz
    omega
  have hdiv : 0 ≤ q.num / (q.den : Int) := Int.ediv_nonneg hnum (Int.le_of_lt hden)
  split <;> omega

theorem roundHalfUpUnit_nonneg {q : Rat} (hq : 0 ≤ q) : 0 ≤ roundHalfUpUnit q := by
  unfold roundHalfUpUnit
  rw [ite_eq_left hq]
  exact roundHalfUpPosUnit_nonneg hq

theorem roundHalfUpUnit_neg (q : Rat) : roundHalfUpUnit (-q) = -roundHalfUpUnit q := by
  unfold roundHalfUpUnit
  by_cases hq : 0 ≤ q
  · by_cases hnq : 0 ≤ -q
    · have h0 : q = 0 := by grind
      subst h0
      decide +kernel
    · rw [ite_eq_left hq, ite_eq_right hnq, Rat.neg_neg]
  · have hnq : 0 ≤ -q := by grind
    rw [ite_eq_right hq, ite_eq_left hnq, Int.neg_neg]

theorem roundHalfUpPosUnit_intCast (z : Int) :
    roundHalfUpPosUnit (z : Rat) = z := by
  have hden : ((z : Rat)).den = 1 := rfl
  have hnum : ((z : Rat)).num = z := rfl
  unfold roundHalfUpPosUnit
  simp only [hden, hnum, Int.ofNat_one, Int.emod_one, Int.ediv_one]
  simp only [show 2 * (0 : Int) < 1 by omega, ↓reduceIte]

theorem roundHalfUpUnit_intCast (z : Int) : roundHalfUpUnit (z : Rat) = z := by
  unfold roundHalfUpUnit
  by_cases hz : 0 ≤ z
  · have hzR : (0 : Rat) ≤ (z : Rat) := Rat.intCast_le_intCast.mpr hz
    rw [ite_eq_left hzR]
    exact roundHalfUpPosUnit_intCast z
  · have hzR : ¬ ((0 : Rat) ≤ (z : Rat)) := fun h => hz (Rat.intCast_le_intCast.mp h)
    rw [ite_eq_right hzR]
    have hneg : (-(z : Rat)) = ((-z : Int) : Rat) := (Rat.intCast_neg z).symm
    rw [hneg, roundHalfUpPosUnit_intCast (-z), Int.neg_neg]

private theorem rat_eq_num_div_den (q : Rat) :
    q = (q.num : Rat) / ((q.den : Int) : Rat) := by
  have h1 : Rat.divInt q.num (q.den : Int) = q := by
    cases q with
    | mk' n d hnz hred =>
      simp only [Rat.divInt, mkRat, Rat.normalize, hnz, ↓reduceDIte]
      have hgcd : n.natAbs.gcd d = 1 := hred
      simp [hgcd]
  rw [← Rat.divInt_eq_div, h1]

theorem roundHalfUpPosUnit_eq_floor_add_half (q : Rat) :
    roundHalfUpPosUnit q = (q + 1 / 2).floor := by
  have hd_pos : (0 : Int) < (q.den : Int) := by
    have := q.den_nz
    omega
  let d : Int := (q.den : Int)
  let whole : Int := q.num / d
  let rem : Int := q.num % d
  have hdiv_mod : d * whole + rem = q.num := Int.mul_ediv_add_emod q.num d
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg q.num (by omega)
  have hrem_lt : rem < d := Int.emod_lt_of_pos q.num hd_pos
  have hq : q = (q.num : Rat) / (d : Rat) := rat_eq_num_div_den q
  have h2d_pos : (0 : Int) < 2 * d := by omega
  have h2d_rat_pos : (0 : Rat) < ((2 * d : Int) : Rat) := Rat.intCast_lt_intCast.mpr h2d_pos
  have hq_half : q + 1 / 2 = ((2 * q.num + d : Int) : Rat) / ((2 * d : Int) : Rat) := by
    have hd_rat_pos : (0 : Rat) < (d : Rat) := Rat.intCast_lt_intCast.mpr hd_pos
    have hnum_cast : ((2 * q.num + d : Int) : Rat) = 2 * (q.num : Rat) + (d : Rat) := by
      simp only [Rat.intCast_add, Rat.intCast_mul]; rfl
    have hden_cast : ((2 * d : Int) : Rat) = 2 * (d : Rat) := by
      simp only [Rat.intCast_mul]; rfl
    rw [hnum_cast, hden_cast]
    calc q + 1 / 2 = (q.num : Rat) / (d : Rat) + 1 / 2 := congrArg (· + 1 / 2) hq
      _ = (2 * (q.num : Rat) + (d : Rat)) / (2 * (d : Rat)) := by grind
  have hle_of_int : ∀ k : Int, k * (2 * d) ≤ 2 * q.num + d → (k : Rat) ≤ q + 1 / 2 := by
    intro k hk
    rw [hq_half]
    have hmul : (k : Rat) * ((2 * d : Int) : Rat) ≤ ((2 * q.num + d : Int) : Rat) := by
      rw [← Rat.intCast_mul]
      exact Rat.intCast_le_intCast.mpr hk
    by_cases hlt : ((2 * q.num + d : Int) : Rat) / ((2 * d : Int) : Rat) < (k : Rat)
    · have h2 := (Rat.div_lt_iff h2d_rat_pos).mp hlt
      grind
    · grind
  have hlt_of_int : ∀ k : Int, 2 * q.num + d < k * (2 * d) → q + 1 / 2 < (k : Rat) := by
    intro k hk
    rw [hq_half, Rat.div_lt_iff h2d_rat_pos, ← Rat.intCast_mul]
    exact Rat.intCast_lt_intCast.mpr hk
  let r : Int := roundHalfUpPosUnit q
  have hbounds : (r : Rat) ≤ q + 1 / 2 ∧ q + 1 / 2 < ((r + 1 : Int) : Rat) := by
    dsimp only [r, roundHalfUpPosUnit]
    split
    · constructor
      · apply hle_of_int; grind
      · apply hlt_of_int; grind
    · constructor
      · apply hle_of_int; grind
      · apply hlt_of_int; grind
  have h1 : r ≤ (q + 1 / 2).floor := Rat.le_floor_iff.mpr hbounds.1
  have h2 : ((q + 1 / 2).floor : Rat) < ((r + 1 : Int) : Rat) := by
    have hf := Rat.floor_le (q + 1 / 2)
    grind
  have h3 : (q + 1 / 2).floor < r + 1 := Rat.intCast_lt_intCast.mp h2
  omega

theorem roundHalfUpNat_eq_toNat_roundHalfUpUnit (q : Rat) :
    roundHalfUpNat q = (roundHalfUpUnit q).toNat := by
  unfold roundHalfUpNat roundHalfUpUnit
  by_cases hle : q ≤ 0
  · rw [ite_eq_left hle]
    by_cases h0 : 0 ≤ q
    · have hq0 : q = 0 := Rat.le_antisymm hle h0
      subst hq0
      decide +kernel
    · rw [ite_eq_right h0]
      have hpos : 0 ≤ roundHalfUpPosUnit (-q) :=
        roundHalfUpPosUnit_nonneg (by grind)
      omega
  · have hpos : 0 ≤ q := by grind
    rw [ite_eq_right hle, ite_eq_left hpos]
    unfold roundHalfUpDivNat roundHalfUpPosUnit
    dsimp only
    have hden_ne : q.den ≠ 0 := q.den_nz
    have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hpos
    simp only [hden_ne, ↓reduceIte]
    have hn : q.num = (q.num.toNat : Int) := by omega
    have hdiv : q.num / (q.den : Int) = ((q.num.toNat / q.den : Nat) : Int) :=
      Eq.trans (congrArg (· / (q.den : Int)) hn) (Int.natCast_ediv q.num.toNat q.den)
    have hmod : q.num % (q.den : Int) = ((q.num.toNat % q.den : Nat) : Int) :=
      Eq.trans (congrArg (· % (q.den : Int)) hn) (Int.natCast_emod q.num.toNat q.den)
    rw [hdiv, hmod]
    by_cases hlt : 2 * (q.num.toNat % q.den) < q.den
    · have hltI : 2 * ((q.num.toNat % q.den : Nat) : Int) < (q.den : Int) := by omega
      rw [ite_eq_left hlt, ite_eq_left hltI, Int.toNat_natCast]
    · have hltI : ¬ (2 * ((q.num.toNat % q.den : Nat) : Int) < (q.den : Int)) := by omega
      rw [ite_eq_right hlt, ite_eq_right hltI]
      exact (Int.toNat_natCast (q.num.toNat / q.den + 1)).symm

theorem roundHalfUpUnit_sanity :
    roundHalfUpUnit 0 = 0 ∧
    roundHalfUpUnit (1 / 2) = 1 ∧
    roundHalfUpUnit (49 / 100) = 0 ∧
    roundHalfUpUnit (-1 / 2) = -1 ∧
    roundHalfUpUnit (-3 / 2) = -2 ∧
    roundHalfUpBan (125 / 2) = 63 ∧
    roundHalfUpNat (-1 / 2) = 0 ∧
    roundHalfUpNat (5 / 2) = 3 ∧
    roundHalfUpHundredths (-1005 / 1000) = -101 / 100 ∧
    roundHalfUpHundredths (1004 / 1000) = 100 / 100 ∧
    roundHalfUpDivNat 15000 10000 = 2 ∧
    roundHalfUpDivNat 14999 10000 = 1 := by
  decide +kernel

/-- Core Rat sanity check: zero Mathlib, kernel-checked exact rational arithmetic! -/
theorem rat_core_sanity : (1 : Rat) / 3 + 1 / 6 = 1 / 2 := by
  decide +kernel

/-- Exact 10% of 1 ban is 1/10 ban (not truncated to 0 as with Int division!). -/
theorem rate_ten_percent_one_ban :
    ({ num := 10, den := 100, den_pos := by omega : Rate }).exactBani 1 = (1 : Rat) / 10 := by
  decide +kernel

end RoFiscal.Core
