-- ABOUTME: Level 2 statutory rounding verification (Art. 66 half-down vs standard half-up) on exact Rat.
-- ABOUTME: Zero pre-rounding truncation; includes Round 3 regression theorems (501 bani & 1,234,505 bani).

import RoFiscal.Core.Money
import RoFiscal.Core.Verdict

namespace RoFiscal.L2.Rounding

open RoFiscal.Core

/-- Art. 64: 10% Title IV income tax rate. -/
def incomeTaxRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- Art. 66 specification theorem over integer bani: result is whole lei (multiple of 100 bani),
    and differs from input by at most +49 / -50 bani (strictly half-DOWN at 50 bani!). -/
theorem art66_half_down_spec (b : Nat) :
    roundArt66HalfDownBani b % 100 = 0 ∧
    roundArt66HalfDownBani b ≤ b + 49 ∧
    b ≤ roundArt66HalfDownBani b + 50 := by
  unfold roundArt66HalfDownBani
  dsimp only
  split <;> omega

/-- Exact-Rat evaluator for a Titlul IV 10% tax line when Art. 66 scope over computed tax is an open question.
    Clamps fiscal losses (`netTaxableBani ≤ 0`) to `0` and NEVER truncates `Rate.exactBani` before rounding! -/
def evalTitleIVTaxRounded (netTaxableBani : Bani) : Verdict Int :=
  let posBase : Bani := max 0 netTaxableBani
  let exactTaxBani : Rat := incomeTaxRate.exactBani posBase
  let vArt66 := roundArt66HalfDownRat exactTaxBani
  let vHalfUp := roundHalfUpRat exactTaxBani
  (Verdict.ask .roundingScopeArt66 (.value vArt66) (.value vHalfUp)).collapse

/-- The Art. 66 D212 trap vector + Round 3 exact-Rat regressions (Astra's 501 bani & Opus's 1,234,505 bani!):
    - 12,345.00 lei -> exact 10% = 1,234.500 lei (exact 50 bani tie!): Art. 66 gives 1,234 lei, half-up gives 1,235 lei -> `.ask`!
    - 12,345.05 lei -> exact 10% = 1,234.505 lei (50.5 bani > 50!): BOTH policies give 1,235 lei -> collapsed `.value 123500`!
    - 5.01 lei      -> exact 10% = 0.501 lei (50.1 bani > 50!):     BOTH policies give 1 leu     -> collapsed `.value 100`!
    - 12,340.00 lei -> exact 10% = 1,234.000 lei (exact whole leu): BOTH policies give 1,234 lei -> collapsed `.value 123400`! -/
theorem d212_trap_vector_and_exact_rat_regressions :
    roundArt66HalfDownRat (incomeTaxRate.exactBani 1234500) = 123400 ∧
    roundHalfUpRat (incomeTaxRate.exactBani 1234500) = 123500 ∧
    evalTitleIVTaxRounded 1234500 = .ask .roundingScopeArt66 (.value 123400) (.value 123500) ∧
    evalTitleIVTaxRounded 1234505 = .value 123500 ∧
    evalTitleIVTaxRounded 501 = .value 100 ∧
    evalTitleIVTaxRounded 1234000 = .value 123400 := by
  decide +kernel

/-- Magnitude symmetry on negative rationals for both exact-Rat rounders, plus fiscal-loss zero-tax clamping. -/
theorem art66_negative_symmetry_and_loss_zero :
    roundArt66HalfDownRat 50 = 0 ∧
    roundArt66HalfDownRat (-50) = 0 ∧
    roundHalfUpRat 50 = 100 ∧
    roundHalfUpRat (-50) = -100 ∧
    evalTitleIVTaxRounded (-1234500) = .value 0 := by
  decide +kernel

end RoFiscal.L2.Rounding
