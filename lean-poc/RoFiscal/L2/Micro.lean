-- ABOUTME: Level 2 formalization of Microenterprise threshold consistency (Art. 47(1)(c) vs Art. 52(1))
-- ABOUTME: and live Level 1 -> Level 2 propagation of the Art. 68(5)(n) repealed-reference gap.

import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Generated.CF
import RoFiscal.L1.Resolve
import RoFiscal.L1.Findings

namespace RoFiscal.L2.Micro

open RoFiscal.Core
open RoFiscal.Generated.CF
open RoFiscal.L1
open RoFiscal.L1.Findings

/-- Art. 47 alin. (1) lit. c) [2026]: "a realizat venituri care nu au depasit echivalentul in lei a 100.000 euro."
    Exact integer cross-multiplication: `revBani ≤ ron4 * 1000` (zero threshold rounding!). -/
def eligible47c (revBani : Nat) (ron4 : Nat) : Bool :=
  decide (revBani ≤ ron4 * 1000)

/-- Art. 52 alin. (1) [2026]: "daca in cursul unui an fiscal o microintreprindere realizeaza venituri
    mai mari de 100.000 euro..." (exit condition, formalized independently!). -/
def exits52 (revBani : Nat) (ron4 : Nat) : Bool :=
  decide (ron4 * 1000 < revBani)

/-- Universal boundary consistency theorem: for ANY eligible aggregate revenue and ANY 4-decimal BNR quote,
    Art. 52(1) exit is the EXACT Boolean complement of Art. 47(1)(c) eligibility (no gap or overlap at equality!). -/
theorem boundary_consistent (revBani ron4 : Nat) :
    exits52 revBani ron4 = !eligible47c revBani ron4 := by
  unfold exits52 eligible47c
  by_cases h : revBani ≤ ron4 * 1000
  · have h1 : ¬(ron4 * 1000 < revBani) := by omega
    simp [h, h1]
  · have h1 : ron4 * 1000 < revBani := by omega
    simp [h, h1]

/-- Exact equality and +1 ban witnesses at illustrative BNR rate 5.0000 RON/EUR (`ron4 = 50000` -> cap = 500,000.00 RON). -/
theorem micro_boundary_witnesses :
    eligible47c 50000000 50000 = true ∧
    exits52 50000000 50000 = false ∧
    eligible47c 50000001 50000 = false ∧
    exits52 50000001 50000 = true := by
  decide +kernel

/-- Arithmetic cumulation helper (takes already-linked enterprise revenues per Art. 47(1^1) as inputs). -/
def cumulatedRevenueBani (srlRevBani : Nat) (linkedRevsBani : List Nat) : Nat :=
  srlRevBani + linkedRevsBani.foldl (· + ·) 0

/-- Arithmetic witness showing a standalone-eligible SRL (80k EUR) pushed above 100k EUR by a linked 30k EUR revenue. -/
theorem linked_pfa_arithmetic_witness :
    let ron4 := 50000
    let srlRev := 40000000   -- 400,000 lei (80,000 EUR <= 100,000 EUR alone!)
    let pfaRev := 15000000   -- 150,000 lei (30,000 EUR linked revenue!)
    eligible47c srlRev ron4 = true ∧
    eligible47c (cumulatedRevenueBani srlRev [pfaRev]) ron4 = false := by
  decide +kernel

/-- Genuine Level 1 -> Level 2 propagation (Round 3 fix 1B.8!):
    `evalPfaFxLoanInterestCap` consumes the LIVE Level 1 resolution of `ref_68_5_n` in `corpus`!
    If Parliament ever repairs Art. 68(5)(n), this L2 evaluator automatically flips from `.blocked` to `.value`! -/
def evalPfaFxLoanInterestCap (ctx : EvalCtx) (isForeignCurrency : Bool)
    (bnrRefRateBps : Nat) (fxStatutoryCapBps : Nat) : Verdict Nat :=
  if !isForeignCurrency then .value bnrRefRateBps
  else match resolveVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctx ref_68_5_n with
    | .value .ok => .value fxStatutoryCapBps
    | _ => .blocked (.unresolvedRef ref_68_5_n.id)

theorem art68_5_n_propagates_from_live_L1 (bnrRefRateBps fxStatutoryCapBps : Nat) :
    evalPfaFxLoanInterestCap ctx2026Cal true bnrRefRateBps fxStatutoryCapBps = .blocked (.unresolvedRef 1) := by
  unfold evalPfaFxLoanInterestCap
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [art68_5_n_repealed_ancestor.1]
  rfl

end RoFiscal.L2.Micro
