-- ABOUTME: Blind Equivalence Arbiter between Spec A (D212_SpecA) and Spec B (D212_SpecB) for the D212 Annual Engine.
-- ABOUTME: Proves universal equivalence theorems on the shared domain and formal separating counterexample witnesses for every divergence.

import RoFiscal.CrossCheck.D212_SpecA
import RoFiscal.CrossCheck.D212_SpecB

namespace RoFiscal.CrossCheck.D212_Equiv

open RoFiscal.Core
open RoFiscal.CrossCheck.D212_SpecA
open RoFiscal.CrossCheck.D212_SpecB

/-!
# Blind Equivalence Arbitration: Spec A (`D212_SpecA`) vs Spec B (`D212_SpecB`)

This module imports BOTH independently authored D212 specifications without modifying either spec
and proves:

## Part I — Universal Equivalence Theorems on the Shared Domain
(Single PFA sistem real source, no IP–CAS cross-interaction, post-2018 paid dividends, non-exempt CAS,
nonnegative revenue/expenses/carried losses):
1. `equiv_art66_all_rat` — Exact-Rat Art. 66 half-down rounding (`∀ q : Rat, 0 ≤ q`).
2. `equiv_cas_mandatory`, `equiv_cas_elected`, `equiv_cas_base_and_due` — Art. 148(1)–(4) & Art. 138(a) CAS.
3. `equiv_pfa_cass_base_and_due` — Art. 170(1) & Art. 174(1)–(2) Bucket A PFA CASS (2025 60 MW & 2026 72 MW).
4. `equiv_pfa_cass_floor_topup` & `equiv_art174_7_b_waiver` — Art. 174(6)–(8) 6 MW floor top-up & Bucket B waiver.
5. `equiv_groupCH_cass_band_and_due` — Art. 170(2)–(5) & Art. 174^1(1) Bucket B c)–h) CASS bands (6/12/24 MW).
6. `equiv_loss_carryforward_70pct`, `equiv_full_bucketA_engine`, `equiv_full_shared_domain` —
   Art. 118(4) 70% loss carryforward, Art. 118(2)(b)/(2^4) deductibility (excluding Art. 174(6) top-up),
   Art. 64(1) 10% income tax, and Art. 66 rounded tax.
7. `specA_meets_contracts_on_shared_domain` — Spec A satisfies Opus's independent relational contracts.
8. `equiv_art135_1_3_jan1_minimum_wage_invariance` — Joint Art. 135^1(3) Jan 1 minimum wage invariance.

## Part II — Explicit Formal Separating Counterexample Witnesses (`decide +kernel`)
1. **Divergence 1 (`Art. 148(3)` + `Art. 118(2^2)`)** — Non-salaried PFA + IP: Opus cumulates IP into CAS
   and pro-rates deductible CAS (matching ANAF Example 3); Spec A isolates Bucket A CAS.
2. **Divergence 2 (`Art. 150(2)` statutory exemption!)** — Salaried PFA + IP: Spec A keeps IP out of CAS
   (matching `Art. 150(2)`); Opus omits `Art. 150(2)` and overcharges CAS by +12,150 RON!
3. **Divergence 3 (`Art. 150(1)` statutory exemption!)** — Pensioner with PFA: Spec A exempts CAS via
   `casExemptOwnSystemOrPensioner` (matching `Art. 150(1)`); Opus omits `Art. 150(1)` and charges 12,150 RON CAS
   even when `pension > 0`!
4. **Divergence 4 (`Art. 118(2)(b), (2^4)` CRITICAL BUG)** — PFA fiscal loss + IP >= 12 MW: Opus computes a
   NEGATIVE `casShare` and charges +243 RON income tax on a -10,000 RON PFA loss, formally violating Opus's OWN
   `PermittedPfaTaxableBase` contract!
5. **Divergence 5 (`Art. 170(4)(d)`)** — Pre-2018 distributed dividends paid in 2026: Opus filters
   `distributedYear < 2018` in-engine; Spec A relies on caller pre-filtering.
6. **Divergence 6 (Open-Texture, L1 Gaps, & Temporal Boundaries)** — Spec A emits
   `.ask .roundingScopeArt66`, `.blocked (.unresolvedRef 680514)`, `.blocked (.missing [.dividendPaidStatus])`,
   and `.ask (.businessPurpose id)`; Opus commits to `art66` directly and blocks unknown tax years
   (`2024 -> .blocked (.missing [.historicalText 170 1])`).
7. **Divergence 7 (Input-Type & Election-Flag Boundaries)** — Negative `lossCarried : Ron` in Opus vs `Nat`
   in Spec A; decoupled `voluntary : Bool` vs `Option.isSome` in `casElected`.
-/

/-! ## 1. Domain Translation Bridge & Arithmetic Helpers -/

/-- Bijection between Opus's `IncomeYear` and Spec A's `TaxYearRule`. -/
def toSpecAYear : IncomeYear → TaxYearRule
  | .y2025 => .y2025
  | .y2026 => .y2026

/-- Convert Opus's whole-lei `MinimumWage` into Spec A's bani `Nat`. -/
def minimumWageBani (minimumWage : MinimumWage) : Nat := minimumWage.lei * 100

theorem minimum_wage_times_eq (mw : MinimumWage) (k : Nat) :
    mw.times k = ((k * minimumWageBani mw : Nat) : Int) := by
  simp only [MinimumWage.times, minimumWageBani, Int.natCast_mul]
  have h100 : ((100 : Nat) : Int) = 100 := rfl
  rw [h100, Int.mul_assoc]

theorem minimum_wage_times_rat_eq (mw : MinimumWage) (k : Nat) :
    (mw.times k : Rat) = ((k * minimumWageBani mw : Nat) : Rat) := by
  rw [minimum_wage_times_eq, Rat.intCast_natCast]

private theorem rat_eq_num_div_den (q : Rat) :
    q = (q.num : Rat) / ((q.den : Int) : Rat) := by
  have h1 : Rat.divInt q.num (q.den : Int) = q := by
    cases q with
    | mk' n d hnz hred =>
      simp only [Rat.divInt, mkRat, Rat.normalize, hnz, ↓reduceDIte]
      have hgcd : n.natAbs.gcd d = 1 := hred
      simp [hgcd]
  rw [← Rat.divInt_eq_div, h1]

private theorem casRate_exactBani_eq_casDue (b : Int) :
    casRate.exactBani b = casDue b := by
  simp only [casRate, Rate.exactBani, Rate.toRat, casDue]
  grind

private theorem cassRate_exactBani_eq_cassDue (b : Int) :
    cassRate.exactBani b = cassDue b := by
  simp only [cassRate, Rate.exactBani, Rate.toRat, cassDue]
  grind

private theorem ratMin_eq_min (a b : Rat) :
    ratMin a b = min a b := by
  simp only [ratMin, min]

private theorem ratMaxZero_eq_max (q : Rat) :
    ratMaxZero q = max 0 q := by
  simp only [ratMaxZero, max]
  by_cases h : q ≤ 0
  · have h' : ¬(0 ≤ q) ∨ q = 0 := by grind
    rcases h' with hlt | heq
    · simp only [h, hlt, ↓reduceIte]
    · subst heq; simp
  · have h' : (0 : Rat) ≤ q := by grind
    simp only [h, h', ↓reduceIte]

/-! ## 2. Universal Equivalence Theorems on the Shared Domain -/

/-! ### 2.1 Art. 66 Exact-Rat Half-Down Rounding (for ALL nonnegative `q : Rat`) -/

/-- Universal exact-`Rat` Art. 66 equivalence on all nonnegative tax amounts:
    `Core.roundArt66HalfDownRat` (used by Spec A, magnitude-symmetric on negatives) and
    `Opus.art66` (used by Spec B, floor-based) compute the EXACT same integer bani for EVERY
    `q : Rat` with `0 ≤ q`. -/
theorem equiv_art66_all_rat (q : Rat) (hq_nn : 0 ≤ q) :
    roundArt66HalfDownRat q = art66 q := by
  simp only [roundArt66HalfDownRat, hq_nn, ↓reduceIte, roundArt66HalfDownPosRat, art66]
  have hd_pos : (0 : Int) < (q.den : Int) := by have := q.den_nz; omega
  have hscale_pos : (0 : Int) < 100 * (q.den : Int) := by omega
  let d : Int := (q.den : Int)
  let scale : Int := 100 * d
  let leu : Int := q.num / scale
  let rem : Int := q.num % scale
  have hdivmod : scale * leu + rem = q.num := Int.mul_ediv_add_emod q.num scale
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg q.num (by omega)
  have hrem_lt : rem < scale := Int.emod_lt_of_pos q.num hscale_pos
  have hq : q = (q.num : Rat) / (d : Rat) := rat_eq_num_div_den q
  have hd_rat_pos : (0 : Rat) < (d : Rat) := Rat.intCast_lt_intCast.mpr hd_pos
  have hscale_rat_pos : (0 : Rat) < (scale : Rat) := Rat.intCast_lt_intCast.mpr hscale_pos
  have hsc : (scale : Rat) = 100 * (d : Rat) := by
    simp only [scale, Rat.intCast_mul]; rfl
  have hq100 : q / 100 = (q.num : Rat) / (scale : Rat) := by
    rw [hq, hsc]; grind
  have hle : (leu : Rat) ≤ q / 100 := by
    rw [hq100]
    have hnum : (leu : Rat) * (scale : Rat) ≤ (q.num : Rat) := by
      rw [← Rat.intCast_mul]
      exact Rat.intCast_le_intCast.mpr (by have : leu * scale = scale * leu := Int.mul_comm leu scale; omega)
    by_cases hlt : (q.num : Rat) / (scale : Rat) < (leu : Rat)
    · have h2 : (q.num : Rat) < (leu : Rat) * (scale : Rat) := (Rat.div_lt_iff hscale_rat_pos).mp hlt
      grind
    · grind
  have hlt : q / 100 < ((leu + 1 : Int) : Rat) := by
    rw [hq100, Rat.div_lt_iff hscale_rat_pos, ← Rat.intCast_mul]
    have hmul : (leu + 1) * scale = scale * leu + scale := by
      rw [Int.add_mul, Int.one_mul, Int.mul_comm]
    exact Rat.intCast_lt_intCast.mpr (by omega)
  have hfloor : (q / 100).floor = leu := by
    have h1 : leu ≤ (q / 100).floor := Rat.le_floor_iff.mpr hle
    have h2 : ((q / 100).floor : Rat) < ((leu + 1 : Int) : Rat) := by
      have hf := Rat.floor_le (q / 100)
      grind
    have h3 : (q / 100).floor < leu + 1 := Rat.intCast_lt_intCast.mp h2
    omega
  rw [hfloor]
  have hsub : q - 100 * (leu : Rat) = (rem : Rat) / (d : Rat) := by
    rw [hq]
    have hnum_eq : (q.num : Rat) = (scale : Rat) * (leu : Rat) + (rem : Rat) := by
      rw [← Rat.intCast_mul, ← Rat.intCast_add, hdivmod]
    rw [hnum_eq, hsc]
    grind
  have hiff : (2 * rem ≤ scale) ↔ (q - 100 * (leu : Rat) ≤ 50) := by
    rw [hsub]
    constructor
    · intro h2
      by_cases hgt : (50 : Rat) < (rem : Rat) / (d : Rat)
      · have h2' : (50 : Rat) * (d : Rat) < (rem : Rat) := (Rat.lt_div_iff hd_rat_pos).mp hgt
        have h3 : ((50 * d : Int) : Rat) < (rem : Rat) := by
          rw [Rat.intCast_mul]; exact h2'
        have h4 : 50 * d < rem := Rat.intCast_lt_intCast.mp h3
        omega
      · grind
    · intro hle50
      by_cases hgt2 : 2 * rem ≤ scale
      · exact hgt2
      · have h4 : 50 * d < rem := by omega
        have h3 : ((50 * d : Int) : Rat) < (rem : Rat) := Rat.intCast_lt_intCast.mpr h4
        have h2' : (50 : Rat) * (d : Rat) < (rem : Rat) := by
          rw [Rat.intCast_mul] at h3; exact h3
        have h1 : (50 : Rat) < (rem : Rat) / (d : Rat) := (Rat.lt_div_iff hd_rat_pos).mpr h2'
        grind
  change (if 2 * rem ≤ scale then leu * 100 else (leu + 1) * 100) =
    if q - 100 * (leu : Rat) ≤ 50 then 100 * leu else 100 * (leu + 1)
  by_cases hc : 2 * rem ≤ scale
  · have hc' : q - 100 * (leu : Rat) ≤ 50 := hiff.mp hc
    simp only [hc, hc', ↓reduceIte]; omega
  · have hc' : ¬(q - 100 * (leu : Rat) ≤ 50) := fun h => hc (hiff.mpr h)
    simp only [hc, hc', ↓reduceIte]; omega

/-! ### 2.2 Art. 148(1)–(4) & Art. 138(a) CAS Base & 25% Due -/

/-- Universal CAS equivalence (statutory minimum, no voluntary election):
    Exact equality of CAS base AND exact 25% CAS due for all `mw : MinimumWage` and all `net : Int`. -/
theorem equiv_cas_mandatory (mw : MinimumWage) (net : Int) :
    (computeCasBase (minimumWageBani mw) net false false none : Int) = casBase mw net none ∧
    casRate.exactBani (computeCasBase (minimumWageBani mw) net false false none : Int) =
      casDue (casBase mw net none) := by
  have hbase : (computeCasBase (minimumWageBani mw) net false false none : Int) = casBase mw net none := by
    simp only [computeCasBase, casBase, Option.getD, Bool.false_eq_true, ↓reduceIte, minimum_wage_times_eq]
    have h24eq : (24 * (minimumWageBani mw : Int)) = ((24 * minimumWageBani mw : Nat) : Int) := by omega
    have h12eq : (12 * (minimumWageBani mw : Int)) = ((12 * minimumWageBani mw : Nat) : Int) := by omega
    rw [h24eq, h12eq]
    by_cases h24 : ((24 * minimumWageBani mw : Nat) : Int) ≤ net
    · simp only [ge_iff_le, h24, ↓reduceIte, Nat.zero_max]
    · by_cases h12 : ((12 * minimumWageBani mw : Nat) : Int) ≤ net
      · simp only [ge_iff_le, h24, h12, ↓reduceIte, Nat.zero_max]
      · simp only [ge_iff_le, h24, h12, ↓reduceIte]; rfl
  refine ⟨hbase, ?_⟩
  rw [hbase, casRate_exactBani_eq_casDue]

/-- Universal CAS equivalence (voluntary / chosen base `chosenBani : Nat`):
    Exact equality of CAS base AND exact 25% CAS due for all `mw : MinimumWage`, `net : Int`, `chosenBani : Nat`. -/
theorem equiv_cas_elected (mw : MinimumWage) (net : Int) (chosenBani : Nat) :
    (computeCasBase (minimumWageBani mw) net false true (some chosenBani) : Int) =
      casBase mw net (some ⟨(chosenBani : Int)⟩) ∧
    casRate.exactBani (computeCasBase (minimumWageBani mw) net false true (some chosenBani) : Int) =
      casDue (casBase mw net (some ⟨(chosenBani : Int)⟩)) := by
  have hbase : (computeCasBase (minimumWageBani mw) net false true (some chosenBani) : Int) =
      casBase mw net (some ⟨(chosenBani : Int)⟩) := by
    simp only [computeCasBase, casBase, Option.getD, Bool.false_eq_true, ↓reduceIte, minimum_wage_times_eq]
    have h24eq : (24 * (minimumWageBani mw : Int)) = ((24 * minimumWageBani mw : Nat) : Int) := by omega
    have h12eq : (12 * (minimumWageBani mw : Int)) = ((12 * minimumWageBani mw : Nat) : Int) := by omega
    rw [h24eq, h12eq]
    by_cases h24 : ((24 * minimumWageBani mw : Nat) : Int) ≤ net
    · simp only [ge_iff_le, h24, ↓reduceIte]; omega
    · by_cases h12 : ((12 * minimumWageBani mw : Nat) : Int) ≤ net
      · simp only [ge_iff_le, h24, h12, ↓reduceIte]; omega
      · simp only [ge_iff_le, h24, h12, ↓reduceIte]; omega
  refine ⟨hbase, ?_⟩
  rw [hbase, casRate_exactBani_eq_casDue]

/-- Unified universal CAS equivalence over any `elected : Option Nat`. -/
theorem equiv_cas_base_and_due (mw : MinimumWage) (net : Int) (elected : Option Nat) :
    (computeCasBase (minimumWageBani mw) net false elected.isSome elected : Int) =
      casBase mw net (elected.map (fun c => ⟨(c : Int)⟩)) ∧
    casRate.exactBani (computeCasBase (minimumWageBani mw) net false elected.isSome elected : Int) =
      casDue (casBase mw net (elected.map (fun c => ⟨(c : Int)⟩))) := by
  cases elected with
  | none => exact equiv_cas_mandatory mw net
  | some c => exact equiv_cas_elected mw net c

/-- When `net < 0` and no IP income exists, Opus clamps `casIncome = max net 0 = 0`, which yields
    the exact same CAS base as passing signed `net` to Spec A (for any `mw : MinimumWage`). -/
theorem equiv_cas_base_with_max_zero (mw : MinimumWage) (net : Int) (elected : Option Nat) :
    (computeCasBase (minimumWageBani mw) net false elected.isSome elected : Int) =
      casBase mw (max net 0) (elected.map (fun c => ⟨(c : Int)⟩)) := by
  by_cases h : 0 ≤ net
  · have hmax : max net 0 = net := by omega
    rw [hmax]
    exact (equiv_cas_base_and_due mw net elected).1
  · have hmax : max net 0 = 0 := by omega
    rw [hmax]
    cases elected with
    | none =>
      have hmap : (Option.map (fun c => ({ minor := c } : Ron)) (do let a ← (none : Option Nat); pure (a : Int))) = none := rfl
      rw [hmap]
      simp only [computeCasBase, casBase, Option.isSome, Option.getD,
                 Bool.false_eq_true, ↓reduceIte, minimum_wage_times_eq]
      have h24n : ¬(net ≥ 24 * (minimumWageBani mw : Int)) := by omega
      have h12n : ¬(net ≥ 12 * (minimumWageBani mw : Int)) := by omega
      simp only [h24n, h12n, ↓reduceIte]
      by_cases h0 : minimumWageBani mw = 0
      · simp [h0]
      · have h24z : ¬(((24 * minimumWageBani mw : Nat) : Int) ≤ 0) := by omega
        have h12z : ¬(((12 * minimumWageBani mw : Nat) : Int) ≤ 0) := by omega
        simp only [h24z, h12z, ↓reduceIte]; rfl
    | some c =>
      have hmap : (Option.map (fun x => ({ minor := x } : Ron)) (do let a ← (some c : Option Nat); pure (a : Int))) = some ⟨(c : Int)⟩ := rfl
      rw [hmap]
      simp only [computeCasBase, casBase, Option.isSome, Option.getD,
                 Bool.false_eq_true, ↓reduceIte, minimum_wage_times_eq]
      have h24n : ¬(net ≥ 24 * (minimumWageBani mw : Int)) := by omega
      have h12n : ¬(net ≥ 12 * (minimumWageBani mw : Int)) := by omega
      simp only [h24n, h12n, ↓reduceIte]
      by_cases h0 : minimumWageBani mw = 0
      · simp [h0]
      · have h24z : ¬(((24 * minimumWageBani mw : Nat) : Int) ≤ 0) := by omega
        have h12z : ¬(((12 * minimumWageBani mw : Nat) : Int) ≤ 0) := by omega
        simp only [h24z, h12z, ↓reduceIte]; omega

/-! ### 2.3 Art. 170(1) & Art. 174(1)–(2) Bucket A PFA CASS Base & 10% Due (2025 60 MW & 2026 72 MW) -/

/-- Universal Bucket A PFA CASS base & 10% due equivalence across BOTH 2025 (60 MW cap)
    and 2026 (72 MW cap), for ALL `mw : MinimumWage` and ALL `net : Int`. -/
theorem equiv_pfa_cass_base_and_due (y : IncomeYear) (mw : MinimumWage) (net : Int) :
    (computePfaCassBaseArt170_1 (toSpecAYear y) (minimumWageBani mw) net : Int) =
      cassBBase y mw net ∧
    cassRate.exactBani (computePfaCassBaseArt170_1 (toSpecAYear y) (minimumWageBani mw) net : Int) =
      cassDue (cassBBase y mw net) := by
  have hcap : pfaCassCapMultiplier (toSpecAYear y) = y.cassCapMultiple := by
    cases y <;> rfl
  have hbase : (computePfaCassBaseArt170_1 (toSpecAYear y) (minimumWageBani mw) net : Int) =
      cassBBase y mw net := by
    simp only [computePfaCassBaseArt170_1, cassBBase, hcap, minimum_wage_times_eq]
    by_cases hle : net ≤ 0
    · simp only [hle, ↓reduceIte]; rfl
    · simp only [hle, ↓reduceIte]; omega
  refine ⟨hbase, ?_⟩
  rw [hbase, cassRate_exactBani_eq_cassDue]

/-! ### 2.4 Art. 174(6)–(8) PFA 6 MW Floor Top-Up & Exemptions (incl. Art. 174(7)(b) Waiver) -/

/-- Universal Art. 174(6)–(8) PFA 6 MW floor top-up equivalence across BOTH 2025 and 2026,
    for ALL `mw : MinimumWage`, ALL `net : Int`, and ALL `exempt : Bool`. -/
theorem equiv_pfa_cass_floor_topup (y : IncomeYear) (mw : MinimumWage) (net : Int) (exempt : Bool) :
    let base1 := computePfaCassBaseArt170_1 (toSpecAYear y) (minimumWageBani mw) net
    let baseEff := computePfaCassBaseEffective (toSpecAYear y) (minimumWageBani mw) net exempt
    cassRate.exactBani (baseEff : Int) - cassRate.exactBani (base1 : Int) =
      cassBTopUp mw net (cassBBase y mw net) exempt := by
  have hbase := (equiv_pfa_cass_base_and_due y mw net).1
  simp only [computePfaCassBaseEffective, cassBTopUp, cassRate_exactBani_eq_cassDue, ← hbase]
  by_cases hle : net ≤ 0
  · have hb0 : computePfaCassBaseArt170_1 (toSpecAYear y) (minimumWageBani mw) net = 0 := by
      simp [computePfaCassBaseArt170_1, hle]
    simp only [hle, hb0, decide_true, Bool.true_or, ↓reduceIte, cassDue]
    grind
  · simp only [hle, ↓reduceIte]
    cases exempt with
    | true =>
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      grind
    | false =>
      simp only [Bool.not_false, Bool.and_true, minimum_wage_times_eq]
      by_cases hlt : computePfaCassBaseArt170_1 (toSpecAYear y) (minimumWageBani mw) net < 6 * minimumWageBani mw
      · have hltI : (computePfaCassBaseArt170_1 (toSpecAYear y) (minimumWageBani mw) net : Int) <
            ((6 * minimumWageBani mw : Nat) : Int) := by omega
        simp only [decide_eq_true hlt, hltI, ↓reduceIte, cassDue]
        rw [Rat.intCast_sub]
        grind
      · have hltI : ¬((computePfaCassBaseArt170_1 (toSpecAYear y) (minimumWageBani mw) net : Int) <
            ((6 * minimumWageBani mw : Nat) : Int)) := by omega
        simp only [decide_eq_false hlt, hltI, Bool.false_eq_true, ↓reduceIte]
        grind

/-! ### 2.5 Art. 170(2)–(5) & Art. 174^1(1) Bucket B c)–h) CASS Bands (6/12/24 MW) & 10% Due -/

/-- Universal Bucket B c)–h) CASS band & 10% due equivalence:
    Exact equality for ALL `mw : MinimumWage` and ALL integer qualifying cumulations `chCum : Int`. -/
theorem equiv_groupCH_cass_band_and_due (mw : MinimumWage) (chCum : Int) :
    (computeGroupCHCassBase (minimumWageBani mw) (chCum : Rat) : Int) = chBase mw chCum ∧
    cassRate.exactBani (computeGroupCHCassBase (minimumWageBani mw) (chCum : Rat) : Int) =
      cassDue (chBase mw chCum) := by
  have hbase : (computeGroupCHCassBase (minimumWageBani mw) (chCum : Rat) : Int) = chBase mw chCum := by
    simp only [computeGroupCHCassBase, chBase, minimum_wage_times_eq]
    have h6 : (chCum : Rat) < ((6 * minimumWageBani mw : Nat) : Rat) ↔ chCum < ((6 * minimumWageBani mw : Nat) : Int) := by
      rw [← Rat.intCast_natCast, Rat.intCast_lt_intCast]
    have h12 : (chCum : Rat) < ((12 * minimumWageBani mw : Nat) : Rat) ↔ chCum < ((12 * minimumWageBani mw : Nat) : Int) := by
      rw [← Rat.intCast_natCast, Rat.intCast_lt_intCast]
    have h24 : (chCum : Rat) < ((24 * minimumWageBani mw : Nat) : Rat) ↔ chCum < ((24 * minimumWageBani mw : Nat) : Int) := by
      rw [← Rat.intCast_natCast, Rat.intCast_lt_intCast]
    by_cases c6 : chCum < ((6 * minimumWageBani mw : Nat) : Int)
    · have c6r : (chCum : Rat) < ((6 * minimumWageBani mw : Nat) : Rat) := h6.mpr c6
      have n6 : ¬(((6 * minimumWageBani mw : Nat) : Int) ≤ chCum) := by omega
      have n12 : ¬(((12 * minimumWageBani mw : Nat) : Int) ≤ chCum) := by omega
      have n24 : ¬(((24 * minimumWageBani mw : Nat) : Int) ≤ chCum) := by omega
      simp only [c6r, n6, n12, n24, ↓reduceIte]; rfl
    · have c6r : ¬((chCum : Rat) < ((6 * minimumWageBani mw : Nat) : Rat)) := fun h => c6 (h6.mp h)
      by_cases c12 : chCum < ((12 * minimumWageBani mw : Nat) : Int)
      · have c12r : (chCum : Rat) < ((12 * minimumWageBani mw : Nat) : Rat) := h12.mpr c12
        have g6 : ((6 * minimumWageBani mw : Nat) : Int) ≤ chCum := by omega
        have n12 : ¬(((12 * minimumWageBani mw : Nat) : Int) ≤ chCum) := by omega
        have n24 : ¬(((24 * minimumWageBani mw : Nat) : Int) ≤ chCum) := by omega
        simp only [c6r, c12r, g6, n12, n24, ↓reduceIte]
      · have c12r : ¬((chCum : Rat) < ((12 * minimumWageBani mw : Nat) : Rat)) := fun h => c12 (h12.mp h)
        by_cases c24 : chCum < ((24 * minimumWageBani mw : Nat) : Int)
        · have c24r : (chCum : Rat) < ((24 * minimumWageBani mw : Nat) : Rat) := h24.mpr c24
          have g12 : ((12 * minimumWageBani mw : Nat) : Int) ≤ chCum := by omega
          have n24 : ¬(((24 * minimumWageBani mw : Nat) : Int) ≤ chCum) := by omega
          simp only [c6r, c12r, c24r, g12, n24, ↓reduceIte]
        · have c24r : ¬((chCum : Rat) < ((24 * minimumWageBani mw : Nat) : Rat)) := fun h => c24 (h24.mp h)
          have g24 : ((24 * minimumWageBani mw : Nat) : Int) ≤ chCum := by omega
          simp only [c6r, c12r, c24r, g24, ↓reduceIte]
  refine ⟨hbase, ?_⟩
  rw [hbase, cassRate_exactBani_eq_cassDue]

/-- Universal Art. 174(7) lit. b) Bucket B `>= 6 MW` floor-waiver equivalence:
    For ANY `mw : MinimumWage` with `0 < mw.lei` and ANY `chCum : Int`, Spec A's condition
    `0 < b.cassBaseBani ∧ 6 * mw ≤ b.cassBaseBani` is Boolean-identical to Opus's `mw.times 6 ≤ chCum`. -/
theorem equiv_art174_7_b_waiver (mw : MinimumWage) (hmw : 0 < mw.lei) (chCum : Int) :
    let baseA := computeGroupCHCassBase (minimumWageBani mw) (chCum : Rat)
    decide (0 < baseA ∧ 6 * minimumWageBani mw ≤ baseA) = decide (mw.times 6 ≤ chCum) := by
  have hbase := (equiv_groupCH_cass_band_and_due mw chCum).1
  simp only [chBase, minimum_wage_times_eq] at hbase ⊢
  have hmwb : 0 < minimumWageBani mw := by simp only [minimumWageBani]; omega
  by_cases h6 : ((6 * minimumWageBani mw : Nat) : Int) ≤ chCum
  · have hge : 6 * minimumWageBani mw ≤ computeGroupCHCassBase (minimumWageBani mw) (chCum : Rat) := by
      split at hbase <;> omega
    have hpos : 0 < computeGroupCHCassBase (minimumWageBani mw) (chCum : Rat) := by omega
    simp only [decide_eq_true (And.intro hpos hge), decide_eq_true h6]
  · have hzero : computeGroupCHCassBase (minimumWageBani mw) (chCum : Rat) = 0 := by
      split at hbase <;> omega
    simp only [hzero, decide_eq_false h6]
    simp

/-! ### 2.6 Art. 118(4) 70% Loss Carryforward, Art. 118(2)(b) Deductibility, Art. 64(1) Tax, & Full Shared-Domain Engine Equivalence -/

/-- Universal Art. 118(4) 70% loss carryforward equivalence:
    For ALL `net : Int` (`0 < net`) and ALL `priorLoss : Nat`, Spec A's `computePfaNetRecalculated`
    equals Opus's `(net : Rat) - lossUsed net ⟨priorLoss⟩`. -/
theorem equiv_loss_carryforward_70pct (net : Int) (priorLoss : Nat) (hpos : 0 < net) :
    computePfaNetRecalculated net priorLoss = (net : Rat) - lossUsed net ⟨(priorLoss : Int)⟩ := by
  have hnotle : ¬(net ≤ 0) := by omega
  simp only [computePfaNetRecalculated, lossUsed, hnotle, ↓reduceIte,
             applyRateRat, lossCarryforwardCapRate, Rate.toRat, ratMin_eq_min]
  have hcap : (net : Rat) * ((70 : Nat) : Rat) / ((100 : Nat) : Rat) =
      (net : Rat) * (70 : Rat) / 100 := by rfl
  have hmul : (net : Rat) * (((70 : Nat) : Rat) / ((100 : Nat) : Rat)) =
      (net : Rat) * 70 / 100 := by grind
  rw [hmul, Rat.intCast_natCast]

/-- Full Bucket A Universal Equivalence Theorem (`evalBucketAWithRounding` vs `Opus.engine`):
    For ANY `y : IncomeYear` (2025 or 2026), ANY `mw : MinimumWage` (`0 < mw.lei`),
    ANY nonnegative PFA gross/deductible/prior-loss (`Nat`), ANY optional CAS election (`Option Nat`),
    ANY salary/pension/prior-year exemption flags, and ANY Bucket B items with ZERO IP income
    (`ipNet chItems = 0`):
    Spec A's `evalBucketAWithRounding` (with Art. 66 rounding) and Opus's `engine` produce
    IDENTICAL `netIncome`, `casBase`, `cas`, `cassBBase`, `cassB`, `cassBTopUp`, `cassTotal`,
    `taxableBase`, `taxExact`, AND `art66` rounded `tax`! -/
theorem equiv_full_bucketA_engine
    (y : IncomeYear) (mw : MinimumWage) (hmw : 0 < mw.lei)
    (gross deductible priorLoss : Nat)
    (elected : Option Nat)
    (salaryBani pensionBani : Nat)
    (exemptPrev : Bool)
    (chItems : List ChItem)
    (hNoIp : ipNet chItems = 0) :
    let chCum := chCumulated chItems
    let chBaseA := computeGroupCHCassBase (minimumWageBani mw) (chCum : Rat)
    let gWaive := decide (0 < chBaseA ∧ 6 * minimumWageBani mw ≤ chBaseA)
    let pfaA : PfaYearFacts :=
      { grossRevenueBani := gross
        deductibleExpensesBani := deductible
        priorLossCarryforwardBani := priorLoss
        floorExemptions :=
          { salaryAtLeast6MinimumWage := decide (mw.times 6 ≤ (salaryBani : Int))
            pensionIncome := decide (0 < (pensionBani : Int))
            optedArt180PriorYear := exemptPrev }
        casExemptOwnSystemOrPensioner := false
        voluntaryCasElection := elected.isSome
        chosenCasBaseBani := elected }
    let inpB : D212Facts :=
      { pfaGross := ⟨(gross : Int)⟩
        pfaDeductible := ⟨(deductible : Int)⟩
        lossCarried := ⟨(priorLoss : Int)⟩
        casElected := elected.map (fun c => ⟨(c : Int)⟩)
        salary := ⟨(salaryBani : Int)⟩
        pension := ⟨(pensionBani : Int)⟩
        exemptPreviousYear := exemptPrev
        chItems := chItems }
    let a := evalBucketAWithRounding (toSpecAYear y) (minimumWageBani mw) pfaA 0 gWaive true
    let r := engine y mw inpB
    a.netIncomeBani = inpB.pfaNet ∧
    (a.casBaseBani : Int) = r.casBase ∧
    a.casExactBani = r.cas ∧
    (a.cassBaseArt170_1Bani : Int) = r.cassBBase ∧
    a.cassArt174_1ExactBani = r.cassB ∧
    a.cassFloorDiffArt174_6ExactBani = r.cassBTopUp ∧
    a.cassTotalExactBani = r.cassB + r.cassBTopUp ∧
    a.taxableIncomeExactBani = r.taxableBase ∧
    a.incomeTaxExactBani = r.taxExact ∧
    a.incomeTaxRoundedBani = r.tax := by
  intro chCum chBaseA gWaive pfaA inpB a r
  let net : Int := (gross : Int) - (deductible : Int)
  have hnet_eq : inpB.pfaNet = net := rfl
  have hnetA_eq : (pfaA.grossRevenueBani : Int) - ((pfaA.deductibleExpensesBani + 0 : Nat) : Int) = net := by
    simp only [pfaA, Nat.add_zero]; rfl
  have hcasInc : casIncome inpB = max net 0 := by
    simp only [casIncome, inpB, D212Facts.pfaNet, hNoIp, Int.add_zero]; rfl
  have hcasBase : (a.casBaseBani : Int) = r.casBase := by
    simp only [a, r, evalBucketAWithRounding, engine, hnetA_eq, hcasInc, pfaA, inpB]
    exact equiv_cas_base_with_max_zero mw net elected
  have hcasExact : a.casExactBani = r.cas := by
    simp only [a, r, evalBucketAWithRounding, engine]
    have hb : (computeCasBase (minimumWageBani mw) ((pfaA.grossRevenueBani : Int) - ((pfaA.deductibleExpensesBani + 0 : Nat) : Int))
        pfaA.casExemptOwnSystemOrPensioner pfaA.voluntaryCasElection pfaA.chosenCasBaseBani : Int) =
        casBase mw (casIncome inpB) inpB.casElected := hcasBase
    rw [hb, casRate_exactBani_eq_casDue]
  have hcassBase : (a.cassBaseArt170_1Bani : Int) = r.cassBBase := by
    simp only [a, r, evalBucketAWithRounding, engine, hnetA_eq, hnet_eq]
    exact (equiv_pfa_cass_base_and_due y mw net).1
  have hcass174_1 : a.cassArt174_1ExactBani = r.cassB := by
    simp only [a, r, evalBucketAWithRounding, engine, hnetA_eq, hnet_eq]
    exact (equiv_pfa_cass_base_and_due y mw net).2
  have hexempt_eq : (pfaA.floorExemptions.isPersonallyExempt || gWaive) = floorExempt mw inpB := by
    have hwaive : gWaive = decide (mw.times 6 ≤ chCum) := equiv_art174_7_b_waiver mw hmw chCum
    simp only [pfaA, inpB, PfaFloorExemptions.isPersonallyExempt, floorExempt, hwaive, chCum]
    cases decide (mw.times 6 ≤ (salaryBani : Int)) <;>
      cases decide (0 < (pensionBani : Int)) <;>
      cases exemptPrev <;>
      cases decide (mw.times 6 ≤ chCumulated chItems) <;> rfl
  have htopup : a.cassFloorDiffArt174_6ExactBani = r.cassBTopUp := by
    simp only [a, r, evalBucketAWithRounding, engine, hnetA_eq, hnet_eq, hexempt_eq]
    exact equiv_pfa_cass_floor_topup y mw net (floorExempt mw inpB)
  have hcassTotal : a.cassTotalExactBani = r.cassB + r.cassBTopUp := by
    have hdiff : a.cassFloorDiffArt174_6ExactBani = a.cassTotalExactBani - a.cassArt174_1ExactBani := rfl
    grind
  have htaxable : a.taxableIncomeExactBani = r.taxableBase := by
    by_cases hle : net ≤ 0
    · -- Fiscal loss or zero net income: both engines produce taxableBase = 0
      have hmax0 : max net 0 = 0 := by omega
      have hcas_nn : (0 : Rat) ≤ a.casExactBani := by
        rw [hcasExact]
        simp only [r, engine, casDue, hcasInc, hmax0]
        have hcb_nn : 0 ≤ casBase mw 0 inpB.casElected := by
          cases inpB.casElected with
          | none => simp [casBase, minimum_wage_times_eq]; omega
          | some e => simp [casBase, minimum_wage_times_eq]; omega
        have hcb_r : (0 : Rat) ≤ (casBase mw 0 inpB.casElected : Rat) := Rat.intCast_le_intCast.mpr hcb_nn
        grind
      have hcass0 : a.cassArt174_1ExactBani = 0 := by
        rw [hcass174_1]
        simp only [r, engine, cassBBase, hnet_eq, hle, ↓reduceIte, cassDue]
        grind
      have ha_zero : a.taxableIncomeExactBani = 0 := by
        have hrecalc : a.netRecalculatedExactBani = (net : Rat) := by
          simp only [a, evalBucketAWithRounding, hnetA_eq, computePfaNetRecalculated, hle, ↓reduceIte]
        have hnet_le : (net : Rat) ≤ 0 := Rat.intCast_le_intCast.mpr hle
        simp only [a, evalBucketAWithRounding, ratMaxZero] at hrecalc hcas_nn hcass0 ⊢
        grind
      have hr_zero : r.taxableBase = 0 := by
        simp only [r, engine, hnet_eq, hcasInc, hmax0, hle, ↓reduceIte, deductibleContributions]
        grind
      rw [ha_zero, hr_zero]
    · -- Strictly positive net income: casInc = cassInc = net > 0, so both shares = 1!
      have hpos : 0 < net := by omega
      have hmax_net : max net 0 = net := by omega
      have hnet_ne : (net : Rat) ≠ 0 := by
        intro h0
        have : net = 0 := Rat.intCast_inj.mp (by simpa using h0)
        omega
      have hrecalc : computePfaNetRecalculated net priorLoss =
          (net : Rat) - lossUsed net ⟨(priorLoss : Int)⟩ :=
        equiv_loss_carryforward_70pct net priorLoss hpos
      have hshare : (net : Rat) / (net : Rat) = 1 := by
        rw [Rat.div_def]
        exact Rat.mul_inv_cancel (net : Rat) hnet_ne
      simp only [a, r, evalBucketAWithRounding, engine, hnetA_eq, hnet_eq, hcasInc, hmax_net,
                 hle, ↓reduceIte, deductibleContributions, hshare, pfaA, inpB] at hcasExact hcass174_1 ⊢
      rw [hrecalc]
      have hcas_eq : casRate.exactBani (computeCasBase (minimumWageBani mw) net false elected.isSome elected : Int) =
          casDue (casBase mw net (elected.map fun c => { minor := ↑c })) := hcasExact
      have hcass_eq : cassRate.exactBani (computePfaCassBaseArt170_1 (toSpecAYear y) (minimumWageBani mw) net : Int) =
          cassDue (cassBBase y mw net) := hcass174_1
      rw [hcas_eq, hcass_eq, ratMaxZero_eq_max]
      let recalcR : Rat := (net : Rat) - lossUsed net ⟨(priorLoss : Int)⟩
      let totDed : Rat := casDue (casBase mw net (elected.map fun c => { minor := ↑c })) +
                          cassDue (cassBBase y mw net)
      have hmul1 : casDue (casBase mw net (elected.map fun c => { minor := ↑c })) * 1 +
                   cassDue (cassBBase y mw net) * 1 = totDed := by grind
      rw [hmul1]
      change max 0 (recalcR - casDue (casBase mw net (elected.map fun c => { minor := ↑c })) -
                    cassDue (cassBBase y mw net)) = recalcR - min totDed recalcR
      simp only [max, min]
      by_cases hcmp : totDed ≤ recalcR
      · have h0le' : (0 : Rat) ≤ recalcR - casDue (casBase mw net (elected.map fun c => { minor := ↑c })) -
            cassDue (cassBBase y mw net) := by grind
        simp only [hcmp, h0le', ↓reduceIte]
        grind
      · have h0notle : ¬((0 : Rat) ≤ recalcR - casDue (casBase mw net (elected.map fun c => { minor := ↑c })) -
            cassDue (cassBBase y mw net)) := by grind
        simp only [hcmp, h0notle, ↓reduceIte]
        grind
  have htaxExact : a.incomeTaxExactBani = r.taxExact := by
    simp only [a, r, evalBucketAWithRounding, engine, applyRateRat, pfaIncomeTaxRate, Rate.toRat] at htaxable ⊢
    rw [htaxable]
    grind
  have htaxRounded : a.incomeTaxRoundedBani = r.tax := by
    change roundArt66HalfDownRat a.incomeTaxExactBani = art66 r.taxExact
    rw [← htaxExact]
    have htax_nn : (0 : Rat) ≤ a.incomeTaxExactBani := by
      have htb_nn : (0 : Rat) ≤ a.taxableIncomeExactBani := by
        simp only [a, evalBucketAWithRounding, ratMaxZero]
        split <;> grind
      simp only [a, evalBucketAWithRounding, applyRateRat, pfaIncomeTaxRate, Rate.toRat] at htb_nn ⊢
      grind
    exact equiv_art66_all_rat a.incomeTaxExactBani htax_nn
  exact ⟨by rw [hnet_eq]; exact hnetA_eq,
         hcasBase, hcasExact, hcassBase, hcass174_1, htopup, hcassTotal,
         htaxable, htaxExact, htaxRounded⟩

/-- Structured shared-domain input covering BOTH Bucket A (single PFA sistem real) AND Bucket B
    (rents, associations, post-2018 whole-leu paid dividends, unpaid dividends, other investments,
    agriculture, other sources, and Art. 93/105 exempt income, with zero IP). -/
structure SharedDomainFacts where
  grossBani : Nat
  deductibleBani : Nat
  priorLossBani : Nat := 0
  casElectedBani : Option Nat := none
  salaryBani : Nat := 0
  pensionBani : Nat := 0
  exemptPrevYear : Bool := false
  associationsBani : Nat := 0
  rentsBani : Nat := 0
  /-- Whole-leu paid gross dividends distributed >= 2018 (exact integer bani withholding for both 10% and 16%). -/
  dividendsPaidGrossLei : Nat := 0
  /-- Unpaid distributed gross dividends (excluded from Bucket B CASS in both specs). -/
  dividendsUnpaidGrossLei : Nat := 0
  otherInvestmentsBani : Nat := 0
  agricultureBani : Nat := 0
  otherSourcesBani : Nat := 0
  exemptArt93_105Bani : Nat := 0
deriving DecidableEq, Repr

/-- Exact Art. 97(7) dividend withholding in whole bani for whole-leu gross dividends (10% in 2025, 16% in 2026). -/
def dividendWithheldBani (y : IncomeYear) (grossLei : Nat) : Nat :=
  match y with
  | .y2025 => grossLei * 10
  | .y2026 => grossLei * 16

def SharedDomainFacts.toSpecAPfa (minimumWage : MinimumWage) (s : SharedDomainFacts) : PfaYearFacts :=
  { grossRevenueBani := s.grossBani
    deductibleExpensesBani := s.deductibleBani
    priorLossCarryforwardBani := s.priorLossBani
    floorExemptions :=
      { salaryAtLeast6MinimumWage := decide (minimumWage.times 6 ≤ (s.salaryBani : Int))
        pensionIncome := decide (0 < (s.pensionBani : Int))
        optedArt180PriorYear := s.exemptPrevYear }
    casExemptOwnSystemOrPensioner := false
    voluntaryCasElection := s.casElectedBani.isSome
    chosenCasBaseBani := s.casElectedBani }

def SharedDomainFacts.toSpecAGroupCH (s : SharedDomainFacts) : GroupCHFacts :=
  { associationsNetBani := s.associationsBani
    rentsNetBani := s.rentsBani
    dividendsPaidGrossBani := s.dividendsPaidGrossLei * 100
    dividendsDistributedUnpaidGrossBani := s.dividendsUnpaidGrossLei * 100
    otherInvestmentsNetBani := s.otherInvestmentsBani
    agricultureNetBani := s.agricultureBani
    otherSourcesBani := s.otherSourcesBani
    exemptArt93_105Bani := s.exemptArt93_105Bani }

def SharedDomainFacts.toOpusInput (y : IncomeYear) (s : SharedDomainFacts) : D212Facts :=
  { pfaGross := ⟨(s.grossBani : Int)⟩
    pfaDeductible := ⟨(s.deductibleBani : Int)⟩
    lossCarried := ⟨(s.priorLossBani : Int)⟩
    casElected := s.casElectedBani.map (fun c => ⟨(c : Int)⟩)
    salary := ⟨(s.salaryBani : Int)⟩
    pension := ⟨(s.pensionBani : Int)⟩
    exemptPreviousYear := s.exemptPrevYear
    chItems :=
      [ { kind := .association, amount := ⟨(s.associationsBani : Int)⟩, withheld := ⟨0⟩, nonTaxable := false }
      , { kind := .rent, amount := ⟨(s.rentsBani : Int)⟩, withheld := ⟨0⟩, nonTaxable := false }
      , { kind := .dividend 2025 true,
          amount := ⟨((s.dividendsPaidGrossLei * 100 : Nat) : Int)⟩,
          withheld := ⟨(dividendWithheldBani y s.dividendsPaidGrossLei : Int)⟩,
          nonTaxable := false }
      , { kind := .dividend 2025 false,
          amount := ⟨((s.dividendsUnpaidGrossLei * 100 : Nat) : Int)⟩,
          withheld := ⟨(dividendWithheldBani y s.dividendsUnpaidGrossLei : Int)⟩,
          nonTaxable := false }
      , { kind := .investmentGain, amount := ⟨(s.otherInvestmentsBani : Int)⟩, withheld := ⟨0⟩, nonTaxable := false }
      , { kind := .agriculture, amount := ⟨(s.agricultureBani : Int)⟩, withheld := ⟨0⟩, nonTaxable := false }
      , { kind := .otherSources, amount := ⟨(s.otherSourcesBani : Int)⟩, withheld := ⟨0⟩, nonTaxable := false }
      , { kind := .interest, amount := ⟨(s.exemptArt93_105Bani : Int)⟩, withheld := ⟨0⟩, nonTaxable := true } ] }

/-- Full End-to-End Shared-Domain Equivalence (BOTH Bucket A AND Bucket B, including Art. 174(7)(b)
    waiver, Art. 170(4)(d) net paid dividends, unpaid dividend exclusion, and Art. 170(5) exclusion):
    For ALL `y : IncomeYear`, ALL `mw : MinimumWage` (`0 < mw.lei`), and ALL `s : SharedDomainFacts`,
    Spec A (`evalBucketB` + `evalBucketAWithRounding`) and Opus (`engine`) agree on EVERY single
    fiscal output! -/
theorem equiv_full_shared_domain (y : IncomeYear) (mw : MinimumWage) (hmw : 0 < mw.lei)
    (s : SharedDomainFacts) :
    let bA := evalBucketB (toSpecAYear y) (minimumWageBani mw) s.toSpecAGroupCH
    let gWaive := decide (0 < bA.cassBaseBani ∧ 6 * minimumWageBani mw ≤ bA.cassBaseBani)
    let aA := evalBucketAWithRounding (toSpecAYear y) (minimumWageBani mw) (s.toSpecAPfa mw) 0 gWaive true
    let rB := engine y mw (s.toOpusInput y)
    -- Bucket B equivalence
    bA.cumulatedIncomeExactBani = (rB.chIncome : Rat) ∧
    (bA.cassBaseBani : Int) = rB.chBase ∧
    bA.cassAnnualExactBani = rB.cassCH ∧
    -- Bucket A equivalence (CAS, CASS, top-up, taxable base, exact tax, Art. 66 rounded tax)
    (aA.casBaseBani : Int) = rB.casBase ∧
    aA.casExactBani = rB.cas ∧
    (aA.cassBaseArt170_1Bani : Int) = rB.cassBBase ∧
    aA.cassArt174_1ExactBani = rB.cassB ∧
    aA.cassFloorDiffArt174_6ExactBani = rB.cassBTopUp ∧
    aA.taxableIncomeExactBani = rB.taxableBase ∧
    aA.incomeTaxExactBani = rB.taxExact ∧
    aA.incomeTaxRoundedBani = rB.tax := by
  intro bA gWaive aA rB
  have hNoIp : ipNet (s.toOpusInput y).chItems = 0 := by
    simp [SharedDomainFacts.toOpusInput, ipNet]
  have hCum : bA.cumulatedIncomeExactBani = (chCumulated (s.toOpusInput y).chItems : Rat) := by
    have h2018t : (true && decide (2018 ≤ 2025)) = true := rfl
    have h2018f : (false && decide (2018 ≤ 2025)) = false := rfl
    cases y with
    | y2025 =>
      have hdiv : ((s.dividendsPaidGrossLei * 100 : Nat) : Int) - ((s.dividendsPaidGrossLei * 10 : Nat) : Int) =
          ((s.dividendsPaidGrossLei * 90 : Nat) : Int) := by omega
      simp only [bA, evalBucketB, SharedDomainFacts.toSpecAGroupCH, SharedDomainFacts.toOpusInput,
                 toSpecAYear, dividendTaxRate, dividendWithheldBani, Rate.exactBani, Rate.toRat,
                 chCumulated, ChItem.countable, List.map, List.foldl, h2018t, h2018f,
                 Bool.false_eq_true, ↓reduceIte, hdiv]
      simp only [Rat.intCast_add, Int.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      grind
    | y2026 =>
      have hdiv : ((s.dividendsPaidGrossLei * 100 : Nat) : Int) - ((s.dividendsPaidGrossLei * 16 : Nat) : Int) =
          ((s.dividendsPaidGrossLei * 84 : Nat) : Int) := by omega
      simp only [bA, evalBucketB, SharedDomainFacts.toSpecAGroupCH, SharedDomainFacts.toOpusInput,
                 toSpecAYear, dividendTaxRate, dividendWithheldBani, Rate.exactBani, Rate.toRat,
                 chCumulated, ChItem.countable, List.map, List.foldl, h2018t, h2018f,
                 Bool.false_eq_true, ↓reduceIte, hdiv]
      simp only [Rat.intCast_add, Int.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      grind
  have hChBase : (bA.cassBaseBani : Int) = rB.chBase ∧ bA.cassAnnualExactBani = rB.cassCH := by
    simp only [bA, rB, evalBucketB, engine] at hCum ⊢
    rw [hCum]
    exact equiv_groupCH_cass_band_and_due mw (chCumulated (s.toOpusInput y).chItems)
  have hgWaive_eq : gWaive =
      decide (0 < computeGroupCHCassBase (minimumWageBani mw) (chCumulated (s.toOpusInput y).chItems : Rat) ∧
              6 * minimumWageBani mw ≤ computeGroupCHCassBase (minimumWageBani mw) (chCumulated (s.toOpusInput y).chItems : Rat)) := by
    simp only [gWaive, bA, evalBucketB] at hCum ⊢
    rw [hCum]
  have hA := equiv_full_bucketA_engine y mw hmw
    s.grossBani s.deductibleBani s.priorLossBani s.casElectedBani
    s.salaryBani s.pensionBani s.exemptPrevYear (s.toOpusInput y).chItems hNoIp
  simp only [aA, rB, SharedDomainFacts.toSpecAPfa, SharedDomainFacts.toOpusInput, hgWaive_eq] at hA ⊢
  exact ⟨hCum, hChBase.1, hChBase.2,
         hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1,
         hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2⟩

/-! ### 2.7 Spec A Satisfies Opus's Independent Relational Contracts on the Shared Domain -/

/-- Spec A's Bucket A CAS, Bucket A CASS (incl. Art. 174(6) top-up), and Bucket B CASS
    universally satisfy Opus's independent relational contracts (`PermittedPfaCas`, `PermittedPfaCass`,
    `PermittedGroupCHCass`) on the shared domain! -/
theorem specA_meets_contracts_on_shared_domain
    (y : IncomeYear) (mw : MinimumWage) (hmw : 0 < mw.lei) (s : SharedDomainFacts) :
    let bA := evalBucketB (toSpecAYear y) (minimumWageBani mw) s.toSpecAGroupCH
    let gWaive := decide (0 < bA.cassBaseBani ∧ 6 * minimumWageBani mw ≤ bA.cassBaseBani)
    let aA := evalBucketAWithRounding (toSpecAYear y) (minimumWageBani mw) (s.toSpecAPfa mw) 0 gWaive true
    let inp := s.toOpusInput y
    PermittedPfaCas mw (casIncome inp) inp.casElected.isSome (aA.casBaseBani : Int) aA.casExactBani ∧
    PermittedPfaCass y.cassCapMultiple mw aA.netIncomeBani (floorExempt mw inp)
      (aA.cassBaseArt170_1Bani : Int) aA.cassArt174_1ExactBani aA.cassFloorDiffArt174_6ExactBani ∧
    PermittedGroupCHCass mw inp.chItems (bA.cassBaseBani : Int) bA.cassAnnualExactBani := by
  intro bA gWaive aA inp
  have hEq := equiv_full_shared_domain y mw hmw s
  have hCas : PermittedPfaCas mw (casIncome inp) inp.casElected.isSome
      (aA.casBaseBani : Int) aA.casExactBani := by
    rw [hEq.2.2.2.1, hEq.2.2.2.2.1]
    exact engine_cas_permitted y mw inp
  have hCh : PermittedGroupCHCass mw inp.chItems (bA.cassBaseBani : Int) bA.cassAnnualExactBani := by
    rw [hEq.2.1, hEq.2.2.1]
    exact engine_ch_permitted y mw inp
  have hCass : PermittedPfaCass y.cassCapMultiple mw aA.netIncomeBani (floorExempt mw inp)
      (aA.cassBaseArt170_1Bani : Int) aA.cassArt174_1ExactBani aA.cassFloorDiffArt174_6ExactBani := by
    have hnet : aA.netIncomeBani = inp.pfaNet := by
      simp [aA, inp, evalBucketAWithRounding, SharedDomainFacts.toSpecAPfa,
            SharedDomainFacts.toOpusInput, D212Facts.pfaNet]
    have hBBase : (aA.cassBaseArt170_1Bani : Int) = cassBBase y mw inp.pfaNet := hEq.2.2.2.2.2.1
    have hBDue : aA.cassArt174_1ExactBani = cassDue (cassBBase y mw inp.pfaNet) := hEq.2.2.2.2.2.2.1
    have hBTop : aA.cassFloorDiffArt174_6ExactBani =
        cassBTopUp mw inp.pfaNet (cassBBase y mw inp.pfaNet) (floorExempt mw inp) := hEq.2.2.2.2.2.2.2.1
    rw [hnet, hBBase, hBDue, hBTop]
    simp only [PermittedPfaCass, cassBTopUp, cassDue]
    refine ⟨by grind, ?_, ?_, ?_, ?_⟩
    · intro hle
      have hb0 : cassBBase y mw inp.pfaNet = 0 := by simp [cassBBase, hle]
      simp only [hb0, hle, decide_true, Bool.true_or, ↓reduceIte]
      exact ⟨trivial, trivial⟩
    · intro hpos
      have hnotle : ¬(inp.pfaNet ≤ 0) := by omega
      simp only [cassBBase, hnotle, ↓reduceIte]
      omega
    · intro hpos hex
      simp only [hex, Bool.or_true, ↓reduceIte]
    · intro hpos hnoex
      have hnotle : ¬(inp.pfaNet ≤ 0) := by omega
      have hdec : decide (inp.pfaNet ≤ 0) = false := decide_eq_false hnotle
      simp only [hdec, hnoex, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : cassBBase y mw inp.pfaNet < mw.times 6
      · have hmax : max (cassBBase y mw inp.pfaNet) (mw.times 6) = mw.times 6 := by omega
        simp only [hlt, hmax, ↓reduceIte]
        rw [Rat.intCast_sub]
        grind
      · have hmax : max (cassBBase y mw inp.pfaNet) (mw.times 6) = cassBBase y mw inp.pfaNet := by omega
        simp only [hlt, hmax, ↓reduceIte]
        grind
  exact ⟨hCas, hCass, hCh⟩

/-! ### 2.8 Art. 135^1(3) Jan 1 Minimum Wage Selector Invariance (Joint Theorem) -/

/-- Joint Art. 135^1(3) invariance: BOTH Spec A (`statutoryMinimumWageBani`) and Opus (`minimumWageForIncomeYear`)
    unconditionally ignore any mid-year minimum wage hike after January 1, selecting the exact same
    Jan 1 statutory minimum wage (`4,050 RON = 405,000 bani` for 2026). -/
theorem equiv_art135_1_3_jan1_minimum_wage_invariance
    (midBani : Option Nat) (laterStep : MinimumWageStep)
    (hAfterJan1 : ymd 2026 1 1 < laterStep.effective) :
    let schedA : MinimumWageSchedule := { jan1Bani := 405000, midYearBani := midBani }
    let schedB : List MinimumWageStep := [⟨ymd 2025 1 1, ⟨4050⟩⟩, laterStep]
    statutoryMinimumWageBani schedA = 405000 ∧
    minimumWageForIncomeYear schedB 2026 = some ⟨4050⟩ ∧
    (minimumWageForIncomeYear schedB 2026).map minimumWageBani = some (statutoryMinimumWageBani schedA) := by
  have hB : minimumWageForIncomeYear ([⟨ymd 2025 1 1, ⟨4050⟩⟩] ++ [laterStep]) 2026 =
      minimumWageForIncomeYear [⟨ymd 2025 1 1, ⟨4050⟩⟩] 2026 :=
    minimumWage_ignores_later_steps [⟨ymd 2025 1 1, ⟨4050⟩⟩] laterStep 2026 hAfterJan1
  have hBase : minimumWageForIncomeYear [⟨ymd 2025 1 1, ⟨4050⟩⟩] 2026 = some ⟨4050⟩ := by
    decide +kernel
  have hB' : minimumWageForIncomeYear [⟨ymd 2025 1 1, ⟨4050⟩⟩, laterStep] 2026 = some ⟨4050⟩ := by
    simpa using hB.trans hBase
  refine ⟨rfl, hB', ?_⟩
  rw [hB']
  rfl

/-! ## 3. Formal Separating Counterexample Witnesses (`decide +kernel`)

Every statutory or modeling divergence between Spec A and Spec B is proved below by a concrete,
kernel-checked counterexample witness with explicit statutory adjudication.
-/

/-! ### Divergence 1 — Non-Salaried PFA + IP (`Art. 148(3)` + `Art. 118(2^2)`)
**Ruling: Opus (Spec B) matches statute (`Art. 148(3)` + `Art. 118(2^2)`, ANAF Example 3);
Spec A isolates Bucket A CAS from `ch.ipNetBani`.**
Witness: `mw = 4,050 RON`, PFA net = `68,000 RON`, IP net = `50,000 RON`, salary = `0`, pension = `0`.
- Opus cumulates `68,000 + 50,000 = 118,000 RON >= 24 MW (97,200)` -> CAS base `24 MW`, CAS `24,300 RON`,
  pro-rated deductible CAS `24,300 * 68/118 = 826,200/59 RON`, tax `4,720 RON`.
- Spec A sees only PFA `68,000 RON` (`< 24 MW`) -> CAS base `12 MW`, CAS `12,150 RON`, tax `4,905 RON`. -/
theorem divergence1_nonsalaried_pfa_plus_ip :
    let pfaA : PfaYearFacts := { grossRevenueBani := 6800000, deductibleExpensesBani := 0 }
    let chA : GroupCHFacts := { ipNetBani := 5000000 }
    let bA := evalBucketB .y2026 405000 chA
    let aA := evalBucketAWithRounding .y2026 405000 pfaA 0
                (decide (0 < bA.cassBaseBani ∧ 6 * 405000 ≤ bA.cassBaseBani)) true
    let inpB : D212Facts :=
      { pfa (lei 68000) with chItems := [item .intellectualProperty (lei 50000)] }
    let rB := engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 inpB
    -- Opus cumulates IP into 24 MW CAS + pro-rated Art. 118(2^2) deduction:
    rB.casIncome = 11800000 ∧
    rB.casBase = 9720000 ∧
    rB.cas = 2430000 ∧
    rB.deductible = (122740000 : Rat) / 59 ∧
    rB.tax = 472000 ∧
    -- Spec A keeps Bucket A CAS isolated at 12 MW:
    aA.casBaseBani = 4860000 ∧
    aA.casExactBani = 1215000 ∧
    aA.incomeTaxRoundedBani = 490500 ∧
    -- Formal separation:
    (aA.casBaseBani : Int) ≠ rB.casBase ∧
    aA.casExactBani ≠ rB.cas ∧
    aA.incomeTaxRoundedBani ≠ rB.tax := by
  decide +kernel

/-! ### Divergence 2 — Salaried PFA + IP (`Art. 150(2)` Statutory Exemption!)
**Ruling: Spec A matches statute (`Art. 150(2)`); Opus (Spec B) OMITS `Art. 150(2)` and overcharges CAS!**
Verbatim statutory text in `fiscal_code_official.json` (`Art. 150(2)`, SHA
`59fe03cb8b8cd4c5838622a7422211d5a23dbc27839a13cc2fe9e7a2eac8b16b`):
*"Persoanele fizice care realizeaza venituri din salarii si asimilate salariilor nu datoreaza
contributia de asigurari sociale pentru veniturile prevazute la art. 137 alin. (1) lit. b^1)."*
- Witness 2a: Salaried (`30,000 RON >= 6 MW`), PFA net `40,000 RON (< 12 MW)`, IP net `20,000 RON`.
  Under `Art. 150(2)`, IP is exempt from CAS -> only PFA `40,000 < 48,600` counts -> **CAS = 0**.
  Opus cumulates IP (`40,000 + 20,000 = 60,000 >= 12 MW`) and overcharges **+12,150 RON CAS**!
- Witness 2b: Salaried (`30,000 RON >= 6 MW`), PFA net `68,000 RON`, IP net `50,000 RON`.
  Under `Art. 150(2)`, only PFA `68,000` counts -> **12 MW CAS (12,150 RON)**.
  Opus jumps to 24 MW (`24,300 RON`), overcharging **+12,150 RON CAS**! -/
theorem divergence2_salaried_pfa_plus_ip_art150_2 :
    -- Witness 2a: PFA 40,000 (< 12 MW) + IP 20,000 + salary 30,000 (>= 6 MW)
    let pfaA1 : PfaYearFacts :=
      { grossRevenueBani := 4000000, deductibleExpensesBani := 0,
        floorExemptions := { salaryAtLeast6MinimumWage := true } }
    let aA1 := evalBucketAWithRounding .y2026 405000 pfaA1 0 false true
    let inpB1 : D212Facts :=
      { pfa (lei 40000) with
        salary := lei 30000,
        chItems := [item .intellectualProperty (lei 20000)] }
    let rB1 := engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 inpB1
    -- Witness 2b: PFA 68,000 + IP 50,000 + salary 30,000 (>= 6 MW)
    let pfaA2 : PfaYearFacts :=
      { grossRevenueBani := 6800000, deductibleExpensesBani := 0,
        floorExemptions := { salaryAtLeast6MinimumWage := true } }
    let aA2 := evalBucketAWithRounding .y2026 405000 pfaA2 0 true true
    let inpB2 : D212Facts :=
      { pfa (lei 68000) with
        salary := lei 30000,
        chItems := [item .intellectualProperty (lei 50000)] }
    let rB2 := engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 inpB2
    -- Witness 2a: Statute & Spec A owe 0 CAS; Opus overcharges 12,150 RON CAS!
    aA1.casBaseBani = 0 ∧ aA1.casExactBani = 0 ∧
    rB1.casBase = 4860000 ∧ rB1.cas = 1215000 ∧
    rB1.cas - aA1.casExactBani = 1215000 ∧
    -- Witness 2b: Statute & Spec A owe 12 MW CAS (12,150 RON); Opus overcharges 24 MW (24,300 RON)!
    aA2.casBaseBani = 4860000 ∧ aA2.casExactBani = 1215000 ∧
    rB2.casBase = 9720000 ∧ rB2.cas = 2430000 ∧
    rB2.cas - aA2.casExactBani = 1215000 := by
  decide +kernel

/-! ### Divergence 3 — Pensioner with PFA (`Art. 150(1)` Statutory Exemption!)
**Ruling: Spec A matches statute (`Art. 150(1)`); Opus (Spec B) OMITS `Art. 150(1)` despite taking
`pension : Ron` as an input!**
Verbatim statutory text in `fiscal_code_official.json` (`Art. 150(1)`, SHA
`95c8087ffc644ce70b9a11f190cf6e2449eb1dca77a3a715008bc0345aa69cc8`):
*"...precum si persoanele care au calitatea de pensionari nu datoreaza contributia de asigurari sociale
pentru veniturile prevazute la art. 137 alin. (1) lit. b) si b^1)."*
Witness: Pensioner (`pension = 30,000 RON`), PFA net `60,000 RON`.
- Spec A (`casExemptOwnSystemOrPensioner := true`): CAS = `0`, tax = `5,400 RON`.
- Opus (`pension := lei 30000`): uses `pension` ONLY in `floorExempt` (Art. 174(7)(c)), still charges
  **12,150 RON CAS**! -/
theorem divergence3_pensioner_pfa_art150_1 :
    let pfaA : PfaYearFacts :=
      { grossRevenueBani := 6000000, deductibleExpensesBani := 0,
        floorExemptions := { pensionIncome := true },
        casExemptOwnSystemOrPensioner := true }
    let aA := evalBucketAWithRounding .y2026 405000 pfaA 0 false true
    let inpB : D212Facts := { pfa (lei 60000) with pension := lei 30000 }
    let rB := engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 inpB
    aA.casBaseBani = 0 ∧ aA.casExactBani = 0 ∧ aA.incomeTaxRoundedBani = 540000 ∧
    rB.casBase = 4860000 ∧ rB.cas = 1215000 ∧ rB.tax = 418500 ∧
    (aA.casBaseBani : Int) ≠ rB.casBase ∧ aA.casExactBani ≠ rB.cas := by
  decide +kernel

/-! ### Divergence 4 — Opus Negative-Share Bug on PFA Fiscal Loss + IP (`Art. 118(2)(b), (2^4)`)
**Ruling: CRITICAL BUG in Opus (`deductibleContributions`)! Spec A matches statute (`taxable = 0`, `tax = 0`).**
When `pfaNet < 0` (fiscal loss `-10,000 RON`) and non-salaried `ipNet = 50,000 RON >= 12 MW`:
- Opus computes `casInc = 50,000 > 0`, `casShare = (-10,000) / 50,000 = -1/5 < 0`,
  `deductible = min (-2,430) 0 = -2,430 RON` (NEGATIVE!), `taxableBase = 0 - (-2,430) = +2,430 RON`,
  and charges **+243 RON income tax on a -10,000 RON PFA fiscal loss!**
- Moreover, this witness formally **refutes Opus's own relational contract `PermittedPfaTaxableBase`**! -/
theorem divergence4_negative_share_bug_on_loss_plus_ip :
    let pfaA : PfaYearFacts := { grossRevenueBani := 0, deductibleExpensesBani := 1000000 }
    let aA := evalBucketAWithRounding .y2026 405000 pfaA 0 true true
    let inpB : D212Facts :=
      { pfa (lei 0) with
        pfaDeductible := lei 10000,
        chItems := [item .intellectualProperty (lei 50000)] }
    let rB := engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 inpB
    -- Spec A: 0 taxable income, 0 income tax on a PFA fiscal loss
    aA.netIncomeBani = -1000000 ∧
    aA.taxableIncomeExactBani = 0 ∧
    aA.incomeTaxExactBani = 0 ∧
    aA.incomeTaxRoundedBani = 0 ∧
    -- Opus: negative deduction (-2,430 RON) -> POSITIVE taxable (+2,430 RON) -> +243 RON tax on a LOSS!
    inpB.pfaNet = -1000000 ∧
    rB.cas = 1215000 ∧
    rB.deductible = -243000 ∧
    rB.taxableBase = 243000 ∧
    rB.taxExact = 24300 ∧
    rB.tax = 24300 ∧
    -- Formal separation:
    aA.taxableIncomeExactBani ≠ rB.taxableBase ∧
    aA.incomeTaxRoundedBani ≠ rB.tax := by
  decide +kernel

/-- Bonus proof: Opus's `engine` formally violates Opus's OWN `PermittedPfaTaxableBase` contract
    on the PFA-loss + IP witness! -/
theorem divergence4_violates_own_taxable_contract :
    let inpB : D212Facts :=
      { pfa (lei 0) with
        pfaDeductible := lei 10000,
        chItems := [item .intellectualProperty (lei 50000)] }
    let rB := engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 inpB
    ¬ PermittedPfaTaxableBase inpB.pfaNet (casIncome inpB) inpB.lossCarried
        rB.cas rB.cassB rB.lossUsed rB.taxableBase := by
  unfold PermittedPfaTaxableBase
  decide +kernel

/-! ### Divergence 5 — Pre-2018 Distributed Dividends Paid in 2026 (`Art. 170(4)(d)`)
**Ruling: Opus enforces the `distributedYear >= 2018` statutory cutoff in-engine (`Art. 170(4)(d)`);
Spec A lacks a `distributedYear` field and relies on callers to pre-filter pre-2018 dividends.**
Witness: `100,000 RON` gross dividends distributed in `2017` and paid in `2026` (`16,000 RON` withheld).
- Opus (`ChKind.dividend 2017 true`): `chIncome = 0`, `chBase = 0`, `cassCH = 0`.
- Spec A (if passed unfiltered in `dividendsPaidGrossBani`): `cumul = 84,000 RON`, `chBase = 12 MW`, `cassCH = 4,860 RON`. -/
theorem divergence5_pre2018_dividends_paid_in_2026 :
    let chA : GroupCHFacts := { dividendsPaidGrossBani := 10000000 }
    let bA := evalBucketB .y2026 405000 chA
    let inpB : D212Facts :=
      { pfa (lei 0) with chItems := [item (.dividend 2017 true) (lei 100000) (lei 16000)] }
    let rB := engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 inpB
    rB.chIncome = 0 ∧ rB.chBase = 0 ∧ rB.cassCH = 0 ∧
    bA.cumulatedIncomeExactBani = 8400000 ∧ bA.cassBaseBani = 4860000 ∧ bA.cassAnnualExactBani = 486000 ∧
    (bA.cassBaseBani : Int) ≠ rB.chBase ∧ bA.cassAnnualExactBani ≠ rB.cassCH := by
  decide +kernel

/-! ### Divergence 6 — Open-Texture Verdicts, L1 Statutory Gaps, & Temporal Year Boundaries
- **6a. Exact 50.00-ban tie (`pfaNet = 40,050 RON`, `taxExact = 3,604.50 RON`)**:
  Spec A preserves `Question.roundingScopeArt66` as `Verdict.ask .roundingScopeArt66` (`3,604` vs `3,605` RON),
  whereas Opus returns `Verdict.value` directly committing to `art66` (`3,604` RON).
- **6b. L1 unresolved cross-reference (`Art. 68(5)(n) -> repealed Art. 27(7)(b)` FX loan interest)**:
  Spec A blocks with `.blocked (.unresolvedRef 680514)`; Opus has no FX-loan gate and returns `.value`.
- **6c. Historical / unknown tax year (`year = 2024`)**:
  Opus `d212 2024` returns `.blocked (.missing [.historicalText 170 1])`; Spec A restricts years statically
  via `TaxYearRule`.
- **6d. Missing dividend payment status (`Art. 170(4)(d)`) & disputed expense (`Art. 68(4)(j)`)**:
  Spec A blocks with `.blocked (.missing [.dividendPaidStatus])` and asks `.ask (.businessPurpose 7)`. -/
theorem divergence6_open_texture_and_l1_gaps :
    -- 6a: Exact 50.00-ban tie (PFA net 40,050 RON -> taxExact = 3,604.50 RON)
    let pfaTie : PfaYearFacts := { grossRevenueBani := 4005000, deductibleExpensesBani := 0 }
    let vA_tie := evalD212 .y2026 RoFiscal.CrossCheck.D212_SpecA.minimumWage4050 pfaTie {}
    let vB_tie := d212 2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 (pfa (lei 40050))
    -- 6b: L1 gap on positive FX loan interest (Art. 68(5)(n) -> repealed Art. 27(7)(b))
    let pfaFx : PfaYearFacts :=
      { grossRevenueBani := 5000000, deductibleExpensesBani := 0, fxLoanInterestBani := some 50000 }
    let vA_fx := evalD212 .y2026 RoFiscal.CrossCheck.D212_SpecA.minimumWage4050 pfaFx {}
    let vB_fx := d212 2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 (pfa (lei 50000))
    -- 6c: Unknown tax year 2024 in Opus
    let vB_2024 := d212 2024 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 (pfa (lei 50000))
    -- 6d: Missing dividend payment status & disputed Art. 68(4)(j) expense in Spec A
    let vA_divUnk := evalD212 .y2026 RoFiscal.CrossCheck.D212_SpecA.minimumWage4050
      { grossRevenueBani := 5000000, deductibleExpensesBani := 0 }
      { dividendsPaidGrossBani := 5000000, dividendPaymentStatusKnown := false }
    let vA_disp := evalD212 .y2026 RoFiscal.CrossCheck.D212_SpecA.minimumWage4050
      { grossRevenueBani := 6000000, deductibleExpensesBani := 0,
        disputedExpense := some { expenseId := 7, amountBani := 1000000 } } {}
    -- Check all separating verdict shapes:
    vA_tie.questions = [.roundingScopeArt66] ∧
    vB_tie.questions = [] ∧
    (match vB_tie with | .value r => decide (r.taxExact = 360450 ∧ r.tax = 360400) | _ => false) = true ∧
    vA_fx = .blocked (.unresolvedRef 680514) ∧
    vB_fx.isComplete = true ∧
    vB_2024 = .blocked (.missing [.historicalText 170 1]) ∧
    vA_divUnk = .blocked (.missing [.dividendPaidStatus]) ∧
    vA_disp.questions = [.businessPurpose 7] := by
  decide +kernel

/-! ### Divergence 7 — Input-Type & Election-Flag Domain Edges
1. **Negative `lossCarried : Ron` in Opus**: Because Opus types `lossCarried : Ron` (`Int`) without
   clamping negative carried losses to `0`, a negative `lossCarried` (`-1,000 RON`) yields
   `lossUsed = -1,000 RON` and INFLATES `taxableBase` above `pfaNet`! Spec A prevents this by construction
   via `priorLossCarryforwardBani : Nat`.
2. **Decoupled `voluntary` flag vs `Option.isSome`**: Below 12 MW, Spec A ignores `chosenCasBaseBani = some c`
   when `voluntaryCasElection = false` (base `0`), whereas Opus treats `casElected = some c` as opting in
   (base `max c (12 MW)`). -/
theorem divergence7_type_and_election_edges :
    -- 7a: Negative lossCarried in Opus inflates recalculated net income (+1,000 RON)
    let rNegLoss := engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050
      { pfa (lei 60000) with lossCarried := lei (-1000) }
    let rZeroLoss := engine .y2026 RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 (pfa (lei 60000))
    rNegLoss.lossUsed = -100000 ∧
    rNegLoss.taxableBase = rZeroLoss.taxableBase + 100000 ∧
    -- 7b: Decoupled voluntary flag below 12 MW
    computeCasBase 405000 1000000 false false (some 5000000) = 0 ∧
    casBase RoFiscal.CrossCheck.D212_SpecB.minimumWage4050 1000000 (some ⟨5000000⟩) = 5000000 := by
  decide +kernel

end RoFiscal.CrossCheck.D212_Equiv
