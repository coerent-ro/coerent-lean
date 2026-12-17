-- ABOUTME: Checks Gemini 4 Neon's independent translation against the corresponding fiscal rule.
-- ABOUTME: Compares the exact results including the rule's limiting cases.

import RoFiscal.L2.PitSscResidual_Gold

namespace RoFiscal.L2.PitSscResidual_Eur_Neon

open RoFiscal.Core RoFiscal.L2.PitSscResidual_Gold

def neonPayment (p : RentalEurPayment) : Option (Rat × Rat × Rat × Rat) :=
  if p.rateDay = p.paymentDay - 1 then
    let toRat (n : Nat) : Rat := OfNat.ofNat n
    let rentBani : Rat := (toRat p.rentCents * toRat p.bnrRate.ron4) / (10000 : Rat)
    let grossBani : Rat := rentBani + toRat p.landlordExpensesPaidByTenantBani
    let deductionBani : Rat := grossBani * ((20 : Rat) / (100 : Rat))
    let netBani : Rat := grossBani - deductionBani
    let withholdingBani : Rat := netBani * ((10 : Rat) / (100 : Rat))
    some (grossBani, deductionBani, netBani, withholdingBani)
  else
    none

def amounts : Verdict RentalEurResult → Option (Rat × Rat × Rat × Rat)
  | .value r => some (r.grossExactBani, r.flatDeduction20ExactBani, r.netIncomeExactBani, r.pitDueExactBani)
  | _ => none

theorem payment_agrees (p : RentalEurPayment) (year other : Nat)
    (hy : year = 2025 ∨ year = 2026)
    (lo : ¬ p.paymentDay < ymd year 1 1)
    (hi : ¬ ymd (year + 1) 1 1 ≤ p.paymentDay) :
    amounts (evalArt84_sup1_CompanyEur year [p] other) = neonPayment p := by
  have supported : (year == 2025 || year == 2026) = true := by
    rcases hy with he | he <;> simp [he]
  by_cases rate : p.rateDay = p.paymentDay - 1
  · simp [evalArt84_sup1_CompanyEur, neonPayment, lo, hi, supported, rate, amounts, Rat.zero_add]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp [evalArt84_sup1_CompanyEur, neonPayment, lo, hi, supported, rate, amounts]

end RoFiscal.L2.PitSscResidual_Eur_Neon
