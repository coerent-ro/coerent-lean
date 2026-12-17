-- ABOUTME: Checks the independent Gemini 4 Neon translation of the Article 25 shareholder restriction.
-- ABOUTME: Proves the same decision for every role and every combination of known or unknown market evidence.

import RoFiscal.L2.CitResidual_Gold

namespace RoFiscal.L2.CitResidual_Purchase_Neon

open RoFiscal.L2.CitResidual_Gold

def neonArt25Shareholder (f : ShareholderFacts) : ShareholderDecision :=
  match f.role with
  | .remuneration => .payrollRules
  | .ordinarySupplier => .ordinaryExpenseRules
  | .unknown => .needsEvidence
  | .ownerBenefit =>
    let carveOutEvidence : Option Bool :=
      match f.goodsOrServicesReceived, f.atMarketPrice with
      | some true, some true => some true
      | some false, _ => some false
      | _, some false => some false
      | some true, none => none
      | none, some true => none
      | none, none => none
    match carveOutEvidence with
    | some true => .marketPriceException
    | some false => .ownerBenefitExcluded
    | none => .needsEvidence

theorem shareholder_restriction_agrees (f : ShareholderFacts) :
    evalArt25Shareholder f = neonArt25Shareholder f := by
  rcases f with ⟨role, received, price⟩
  cases role <;> try rfl
  rcases received with _ | (_ | _) <;> rcases price with _ | (_ | _) <;> rfl

end RoFiscal.L2.CitResidual_Purchase_Neon
