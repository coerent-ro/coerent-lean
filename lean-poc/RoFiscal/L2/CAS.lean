-- ABOUTME: Level 2 formalization of mandatory pension contribution (CAS) for independent activities (PFA).
-- ABOUTME: Proves universal 3*MW tax cliffs and net-income drops at 12 MW and 24 MW (Art. 138, 148, 151).

import RoFiscal.Core.Money

namespace RoFiscal.L2.CAS

open RoFiscal.Core

/-- Art. 148 alin. (2): minimum mandatory annual CAS base (in bani) for PFA net income `x` and January MW `mw` (Art. 135^1(3)). -/
def minBase (mw x : Bani) : Bani :=
  if x < 12 * mw then 0
  else if x < 24 * mw then 12 * mw
  else 24 * mw

/-- Independent relational specification of Art. 148 alin. (2) (blind-authored pattern). -/
def PermittedMinBase (mw x b : Bani) : Prop :=
  (x < 12 * mw ∧ b = 0) ∨
  (12 * mw ≤ x ∧ x < 24 * mw ∧ b = 12 * mw) ∨
  (24 * mw ≤ x ∧ b = 24 * mw)

/-- Art. 138 lit. a): 25% CAS rate. -/
def casRate : Rate := { num := 25, den := 100, den_pos := by omega }

/-- Exact rational minimum CAS due in bani (`minBase * 25 / 100`). -/
def minDueExact (mw x : Bani) : Rat :=
  casRate.exactBani (minBase mw x)

/-- Integer minimum CAS due when `minBase` is a multiple of 4 (always true since 0, 12, 24 are divisible by 4!). -/
def minDueBani (mw x : Bani) : Bani :=
  if x < 12 * mw then 0
  else if x < 24 * mw then 3 * mw
  else 6 * mw

/-- Equivalence between the functional rule and the independent relational spec (for all `mw > 0`). -/
theorem minBase_spec (mw x b : Bani) (hmw : 0 < mw) :
    PermittedMinBase mw x b ↔ b = minBase mw x := by
  unfold PermittedMinBase minBase
  grind

/-- Exactness bridge: `minDueBani` equals exact `25%` of `minBase` with ZERO truncation error for all `mw, x`! -/
theorem minDueBani_exact (mw x : Bani) :
    minDueBani mw x * 4 = minBase mw x := by
  unfold minDueBani minBase
  grind

/-- Universal tax cliff at 12 MW: earning 1 extra ban increases mandatory CAS by exactly `3 * mw`! -/
theorem cliff12 (mw : Bani) (hmw : 0 < mw) :
    minDueBani mw (12 * mw) - minDueBani mw (12 * mw - 1) = 3 * mw := by
  unfold minDueBani
  grind

/-- Universal tax cliff at 24 MW: earning 1 extra ban increases mandatory CAS by exactly `3 * mw`! -/
theorem cliff24 (mw : Bani) (hmw : 0 < mw) :
    minDueBani mw (24 * mw) - minDueBani mw (24 * mw - 1) = 3 * mw := by
  unfold minDueBani
  grind

/-- Universal strict non-monotonicity: earning +1 ban across `12 * mw` strictly LOWERS net-of-CAS income for ALL `mw > 0`! -/
theorem net_of_cas_drops_at_12 (mw : Bani) (hmw : 0 < mw) :
    12 * mw - minDueBani mw (12 * mw) < (12 * mw - 1) - minDueBani mw (12 * mw - 1) := by
  have hc := cliff12 mw hmw
  grind

/-- Universal strict non-monotonicity at `24 * mw`. -/
theorem net_of_cas_drops_at_24 (mw : Bani) (hmw : 0 < mw) :
    24 * mw - minDueBani mw (24 * mw) < (24 * mw - 1) - minDueBani mw (24 * mw - 1) := by
  have hc := cliff24 mw hmw
  grind

end RoFiscal.L2.CAS
