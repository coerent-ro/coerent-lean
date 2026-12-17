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

/-- Core Rat sanity check: zero Mathlib, kernel-checked exact rational arithmetic! -/
theorem rat_core_sanity : (1 : Rat) / 3 + 1 / 6 = 1 / 2 := by
  decide +kernel

/-- Exact 10% of 1 ban is 1/10 ban (not truncated to 0 as with Int division!). -/
theorem rate_ten_percent_one_ban :
    ({ num := 10, den := 100, den_pos := by omega : Rate }).exactBani 1 = (1 : Rat) / 10 := by
  decide +kernel

end RoFiscal.Core
