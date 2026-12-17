-- ABOUTME: Checks Gemini 4 Neon's independent translation against the corresponding fiscal rule.
-- ABOUTME: Compares the exact results including the rule's limiting cases.

import RoFiscal.Core.RatUtil
import RoFiscal.L2.TitleII_III_Gold

namespace RoFiscal.L2.TitleII_III_Exit_Neon

open RoFiscal.Core RoFiscal.L2.TitleII_III_Gold

namespace NeonMicroExit

/-- Converts a non-negative integer amount (in bani) to an exact rational number. -/
def natToRat (n : Nat) : Rat :=
  Rat.ofInt (Int.ofNat n)

/-- Microenterprise income tax rate (Cotele de impozitare, alin. (1)): 1%.
    Alin. (1^1), (2), (3), (4^1)-(4^3), (5), and (6) are abrogated in the supplied 2026 text. -/
def microTaxRate : Rat :=
  (1 : Rat) / (100 : Rat)

/-- Standard profits tax rate (Cota de impozitare): 16% applied to taxable profit. -/
def profitTaxRate : Rat :=
  (16 : Rat) / (100 : Rat)

/-- Exact microenterprise tax due (in bani) for the pre-exit period at 1%. -/
def microTaxDue (microBaseBani : Nat) : Rat :=
  natToRat microBaseBani * microTaxRate

/-- Exact profits tax due (in bani) from the exit quarter onward at 16% (alin. (6)). -/
def profitTaxDue (taxableProfitBani : Nat) : Rat :=
  natToRat taxableProfitBani * profitTaxRate

/-- Positive balance payable for one tax, flooring overpayments at zero with no cross-offset. -/
def positiveTaxBalance (due paid : Rat) : Rat :=
  if due ≤ paid then (0 : Rat) else due - paid

structure SeparateTaxBalances where
  microDueBani : Rat
  profitDueBani : Rat
  microPayableBani : Rat
  profitPayableBani : Rat
  aggregatePayableBani : Rat

/-- Computes separate tax liabilities and their non-cross-offset aggregate positive balance. -/
def computeSeparateBalances
    (microBaseBani taxableProfitBani microPaidBani profitPaidBani : Nat) :
    SeparateTaxBalances :=
  let microDue := microTaxDue microBaseBani
  let profitDue := profitTaxDue taxableProfitBani
  let microPayable := positiveTaxBalance microDue (natToRat microPaidBani)
  let profitPayable := positiveTaxBalance profitDue (natToRat profitPaidBani)
  { microDueBani := microDue
    profitDueBani := profitDue
    microPayableBani := microPayable
    profitPayableBani := profitPayable
    aggregatePayableBani := microPayable + profitPayable }

end NeonMicroExit

/-- Aggregate positive balance payable (in exact bani) across microenterprise tax (1%) and
    profits tax (16%) for a 2026 turnover-threshold exit with confirmed period bases,
    booked per-tax payments, and no cross-offset between taxes. -/
def neonMicroExitBalance (microBaseBani taxableProfitBani microPaidBani profitPaidBani : Nat) : Rat :=
  (NeonMicroExit.computeSeparateBalances
    microBaseBani taxableProfitBani microPaidBani profitPaidBani).aggregatePayableBani

private theorem unpaid (due paid : Rat) :
    ratNonNeg (due - paid) = NeonMicroExit.positiveTaxBalance due paid := by
  unfold ratNonNeg ratMax RatUtil.maxRat NeonMicroExit.positiveTaxBalance
  split <;> split <;> grind

theorem balance_agrees (m t pm pt : Nat) :
    microExitBalance m t pm pt = neonMicroExitBalance m t pm pt := by
  unfold microExitBalance
  rw [unpaid, unpaid]
  rfl

end RoFiscal.L2.TitleII_III_Exit_Neon
