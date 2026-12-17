-- ABOUTME: Checks the independent Gemini 4 Neon translation of Article 68 for ordinary purchases.
-- ABOUTME: Exercises the entire input domain, including unresolved special rules and mixed-use evidence.

import RoFiscal.L2.PitSscResidual_Gold

namespace RoFiscal.L2.PitSscResidual_Purchase_Neon

open RoFiscal.L2.PitSscResidual_Gold

open PurchaseDecision PurchaseUse in
def neonArt68Purchase (f : PurchaseFacts) : PurchaseDecision :=
  match f.specialTreatment, f.purpose, f.documented, f.paidInYear, f.businessShareSubstantiated with
  | some true,  _,                _,          _,          _          => separateRule
  | none,       _,                _,          _,          _          => needsEvidence
  | some false, personalOrFamily, _,          _,          _          => personalExcluded
  | some false, unknown,          _,          _,          _          => needsEvidence
  | some false, businessOnly,     some false, _,          _          => undocumented
  | some false, mixed,            some false, _,          _          => undocumented
  | some false, businessOnly,     none,       _,          _          => needsEvidence
  | some false, mixed,            none,       _,          _          => needsEvidence
  | some false, businessOnly,     some true,  some false, _          => wrongPaymentYear
  | some false, mixed,            some true,  some false, _          => wrongPaymentYear
  | some false, businessOnly,     some true,  none,       _          => needsEvidence
  | some false, mixed,            some true,  none,       _          => needsEvidence
  | some false, businessOnly,     some true,  some true,  _          => fullExpense
  | some false, mixed,            some true,  some true,  some true  => businessShareOnly
  | some false, mixed,            some true,  some true,  some false => needsEvidence
  | some false, mixed,            some true,  some true,  none       => needsEvidence

theorem purchase_decision_agrees (f : PurchaseFacts) :
    evalArt68Purchase f = neonArt68Purchase f := by
  rcases f with ⟨purpose, special, documented, paid, share⟩
  rcases special with _ | (_ | _) <;> try rfl
  cases purpose <;> try rfl
  all_goals rcases documented with _ | (_ | _) <;> try rfl
  all_goals rcases paid with _ | (_ | _) <;> try rfl
  all_goals rcases share with _ | (_ | _) <;> rfl

end RoFiscal.L2.PitSscResidual_Purchase_Neon
