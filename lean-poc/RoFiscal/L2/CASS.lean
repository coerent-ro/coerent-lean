-- ABOUTME: Level 2 formalization of health insurance contribution (CASS) for PFA and investment/other income.
-- ABOUTME: Proves PFA 72 MW cap & Lipschitz/zero-cliff, Art. 170(3) step cliffs, and official ANAF D212 Example 3.

import RoFiscal.Core.Money

namespace RoFiscal.L2.CASS

open RoFiscal.Core

/-- Art. 156: 10% CASS rate. -/
def cassRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-! ## Part A: PFA Independent Activities (Art. 170 alin. (1), Art. 174 alin. (2), (6)-(8), 2026 72 MW cap) -/

/-- PFA annual CASS base in bani.
    - `floorExempt = true` models Art. 174 alin. (7)-(8) exceptions (e.g., employee earning >= 6 MW, student, disabled).
    - `floorExempt = false` applies the mandatory 6 MW floor for any strictly positive net income `x > 0`.
    - Capped at 72 minimum gross wages in 2026 per Art. 170 alin. (1)! -/
def pfaBase (mw x : Bani) (floorExempt : Bool) : Bani :=
  if x ≤ 0 then 0
  else if x ≥ 72 * mw then 72 * mw
  else if floorExempt then x
  else if x < 6 * mw then 6 * mw
  else x

/-- Universal smoothness when floor-exempt: +1 ban of net income increases PFA CASS base by 0 or 1 ban (1-Lipschitz!). -/
theorem pfa_exempt_lipschitz (mw x : Bani) (hmw : 0 < mw) (hx : 0 ≤ x) :
    0 ≤ pfaBase mw (x + 1) true - pfaBase mw x true ∧
    pfaBase mw (x + 1) true - pfaBase mw x true ≤ 1 := by
  unfold pfaBase
  grind

/-- Universal cliff at zero when NOT floor-exempt: earning the very first ban of profit triggers a 6*MW base jump! -/
theorem pfa_cliff_at_zero (mw : Bani) (hmw : 0 < mw) :
    pfaBase mw 1 false - pfaBase mw 0 false = 6 * mw := by
  unfold pfaBase
  grind

/-- 2026 statutory cap invariant: PFA CASS base never exceeds `72 * mw` (Art. 170 alin. (1)). -/
theorem pfa_capped_at_72_mw (mw x : Bani) (hmw : 0 < mw) (fe : Bool) :
    pfaBase mw x fe ≤ 72 * mw := by
  unfold pfaBase
  grind

/-- Year-aware PFA annual CASS base in bani (`Art. 170 alin. (1)`, `mw` in bani):
    - `incomeYear == 2025` (or earlier): 60 minimum gross wages cap (`60 * mw`).
    - `incomeYear ≥ 2026`: 72 minimum gross wages cap (`72 * mw`, Law 239/2025 XII.19 and XIII).
    - `hasExempt = true` models `Art. 174 alin. (7)-(8)` floor exemptions; `false` applies the 6 MW floor. -/
def pfaBaseForYear (incomeYear : Nat) (mw : Nat) (netPfaBani : Bani) (hasExempt : Bool) : Bani :=
  let mwB : Bani := (mw : Int)
  let capMul : Bani := if incomeYear == 2025 then 60 else if incomeYear ≥ 2026 then 72 else 60
  if netPfaBani ≤ 0 then 0
  else if netPfaBani ≥ capMul * mwB then capMul * mwB
  else if hasExempt then netPfaBani
  else if netPfaBani < 6 * mwB then 6 * mwB
  else netPfaBani

/-- Backwards compatibility: `pfaBaseForYear` for 2026 agrees identically with `pfaBase`. -/
theorem pfaBaseForYear_2026_eq_pfaBase (mw : Nat) (x : Bani) (fe : Bool) :
    pfaBaseForYear 2026 mw x fe = pfaBase (mw : Int) x fe := by
  unfold pfaBaseForYear pfaBase
  rfl

/-- Year-cap witness (`mw = 4,050 lei`): 300,000 lei PFA net caps at 60 MW (243,000 lei) in 2025
    and at 72 MW (291,600 lei) in 2026. -/
theorem pfaBaseForYear_2025_vs_2026_cap :
    pfaBaseForYear 2025 405000 30000000 false = 24300000 ∧
    pfaBaseForYear 2026 405000 30000000 false = 29160000 := by
  decide +kernel

/-! ## Part B: Art. 155 alin. (1) lit. c)-h) Aggregate (Dividends, IP, Rents, Investments — Art. 170(2)-(3), Art. 174^1(1)) -/

/-- Mandatory annual CASS band base (in bani) for qualified Art. 155(1)(c)-(h) aggregate `x` and January MW `mw`. -/
def bandBase (mw x : Bani) : Bani :=
  if x < 6 * mw then 0
  else if x < 12 * mw then 6 * mw
  else if x < 24 * mw then 12 * mw
  else 24 * mw

/-- Independently authored relational specification of Art. 170 alin. (3). -/
def PermittedBand (mw x b : Bani) : Prop :=
  (x < 6 * mw ∧ b = 0) ∨
  (6 * mw ≤ x ∧ x < 12 * mw ∧ b = 6 * mw) ∨
  (12 * mw ≤ x ∧ x < 24 * mw ∧ b = 12 * mw) ∨
  (24 * mw ≤ x ∧ b = 24 * mw)

/-- Exact rational annual CASS charge in LEI (`bandBase / 100 * 10 / 100 = bandBase / 1000`). -/
def annualChargeLei (mw x : Bani) : Rat :=
  cassRate.exactLei (bandBase mw x)

/-- Exact rational annual CASS charge in BANI (`bandBase * 10 / 100`). -/
def annualChargeBani (mw x : Bani) : Rat :=
  cassRate.exactBani (bandBase mw x)

/-- Specification equivalence: proves exhaustiveness, uniqueness, and exact inclusive/exclusive endpoints! -/
theorem band_spec (mw x b : Bani) (hmw : 0 < mw) :
    PermittedBand mw x b ↔ b = bandBase mw x := by
  unfold PermittedBand bandBase
  grind

/-- Base monotonicity: higher qualifying aggregate never lowers the CASS base. -/
theorem band_monotone (mw x y : Bani) (hmw : 0 < mw) (hxy : x ≤ y) :
    bandBase mw x ≤ bandBase mw y := by
  unfold bandBase
  grind

/-- Universal one-ban base cliffs at 6, 12, and 24 MW (for ALL `mw > 0`). -/
theorem inv_cliffs_6_12_24 (mw : Bani) (hmw : 0 < mw) :
    (bandBase mw (6 * mw - 1) = 0 ∧ bandBase mw (6 * mw) = 6 * mw) ∧
    (bandBase mw (12 * mw - 1) = 6 * mw ∧ bandBase mw (12 * mw) = 12 * mw) ∧
    (bandBase mw (24 * mw - 1) = 12 * mw ∧ bandBase mw (24 * mw) = 24 * mw) := by
  unfold bandBase
  grind

/-- Exact rational cliff witness at illustrative 2025/2026 MW = 4,050 lei (405,000 bani):
    +1 ban from 24,299.99 lei to 24,300.00 lei jumps annual CASS from 0 to 2,430 lei,
    reducing net post-CASS cash by exactly 2,429.99 lei! -/
theorem net_drops_at_six_exact :
    let w : Bani := 405000
    annualChargeLei w (6 * w - 1) = 0 ∧
    annualChargeLei w (6 * w) = 2430 ∧
    (((6 * w : Rat) / 100 - annualChargeLei w (6 * w)) -
     (((6 * w - 1 : Bani) : Rat) / 100 - annualChargeLei w (6 * w - 1))) = -((242999 : Rat) / 100) := by
  decide +kernel

/-- D212 multi-bucket isolation model: PFA income (Art. 155(1)(b)) is NEVER summed into the c)-h) bucket! -/
structure D212Input where
  januaryMW : Bani
  pfaNetBani : Bani
  ipNetBani : Bani
  dividendsNetPaidBani : Bani
  otherCHBani : Bani
  cassAlreadyWithheldLei : Rat

def groupCHAggregate (inp : D212Input) : Bani :=
  inp.ipNetBani + inp.dividendsNetPaidBani + inp.otherCHBani

def groupCHSettlementLei (inp : D212Input) : Rat :=
  annualChargeLei inp.januaryMW (groupCHAggregate inp) - inp.cassAlreadyWithheldLei

/-- Official ANAF AJFP Ilfov D212 Worked Example 3 (2025 income, filed in 2026; MW = 4,050 lei per Art. 135^1(3)):
    - IP income: 50,000 lei + Paid net dividends: 48,000 lei = 98,000 lei aggregate in c)-h)
    - PFA income: 68,000 lei sits in its separate bucket (excluded from c)-h)!)
    - Base: 24 * 4,050 = 97,200 lei -> Annual CASS: 9,720 lei -> Withheld: 4,860 lei -> Balance due: 4,860 lei! -/
theorem anaf_ex3_group_b :
    let ex3 : D212Input :=
      { januaryMW := 405000
        pfaNetBani := 6800000
        ipNetBani := 5000000
        dividendsNetPaidBani := 4800000
        otherCHBani := 0
        cassAlreadyWithheldLei := 4860 }
    groupCHAggregate ex3 = 9800000 ∧
    bandBase ex3.januaryMW (groupCHAggregate ex3) = 9720000 ∧
    annualChargeLei ex3.januaryMW (groupCHAggregate ex3) = 9720 ∧
    groupCHSettlementLei ex3 = 4860 := by
  decide +kernel

end RoFiscal.L2.CASS
