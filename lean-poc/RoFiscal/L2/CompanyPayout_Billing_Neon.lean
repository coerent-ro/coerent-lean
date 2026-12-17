-- ABOUTME: Checks Gemini 4 Neon's independent translation against the corresponding fiscal rule.
-- ABOUTME: Compares the exact results including the rule's limiting cases.

import RoFiscal.L2.CompanyPayout_Gold

namespace RoFiscal.L2.CompanyPayout_Billing_Neon

open RoFiscal.Core RoFiscal.L2.CompanyPayout_Gold

/-- Exact 2026 Romanian microenterprise billing calculation in bani.
    Derived from the supplied Fiscal Code snapshot:
    - Cotele de impozitare, alin. (1): flat 1% tax rate (all other rate paragraphs repealed).
    - Baza impozabila, alin. (1)-(2): taxable base is gross revenue from any source;
      operating overhead, payroll, and dividends are not deductible from this base.
      Under the assumption that revenue equals taxable turnover (no exclusions or additions),
      `microTax = (1 / 100) * grossRevenue` and `grossRevenue - microTax - overhead = cashNeeded`,
      giving `grossRevenue = (cashNeeded + overhead) / (99 / 100)` and `microTax = grossRevenue * (1 / 100)`. -/
def neonMicroBilling2026 (cashNeeded : Rat) (overheadBani : Nat) : Rat × Rat :=
  let microTaxRate : Rat := (1 : Rat) / (100 : Rat)
  let netRetentionRate : Rat := (1 : Rat) - microTaxRate
  let overhead : Rat := Rat.ofInt (Int.ofNat overheadBani)
  let requiredAfterMicroTax : Rat := cashNeeded + overhead
  let grossRevenue : Rat := requiredAfterMicroTax / netRetentionRate
  let microTax : Rat := grossRevenue * microTaxRate
  (grossRevenue, microTax)

theorem billing_agrees (payroll dividend : Rat) (expenses : Nat) (listed : Bool) (prior : Nat) :
    solveMicroRevenueForPreTaxNeed .y2026 listed prior ((expenses : Rat) + payroll + dividend) =
      neonMicroBilling2026 (payroll + dividend) expenses := by
  have hc : Rat.ofInt (Int.ofNat expenses) = (expenses : Rat) := rfl
  have rate : (1 : Rat) / 100 = (100 : Rat)⁻¹ := by decide +kernel
  have keep : ((1 : Rat) - 1 / 100)⁻¹ = 100 * (99 : Rat)⁻¹ := by decide +kernel
  simp only [solveMicroRevenueForPreTaxNeed, neonMicroBilling2026, hc]
  rw [Rat.add_assoc, Rat.add_comm (expenses : Rat), Rat.div_def _ (1 - 1 / 100), keep, rate]
  simp only [Rat.div_def, Rat.mul_assoc]

end RoFiscal.L2.CompanyPayout_Billing_Neon
