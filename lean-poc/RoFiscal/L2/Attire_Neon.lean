-- ABOUTME: Compares Gemini 4 Neon's independent professional-attire implementation with the Art. 68 rule.
-- ABOUTME: Proves agreement on all professional contexts, purchase decisions, costs and exact allocation rates.

import RoFiscal.L2.Attire_Gold

namespace RoFiscal.L2.Attire_Neon

open RoFiscal.Core RoFiscal.L2.PitSscResidual_Gold RoFiscal.L2.Attire_Gold

def neonDuty (c : AttireContext) (g : Garment) : AttireDuty :=
  match c, g with
  | .notary, _ => .notarialDutiesOnly
  | .lawyerBeforeCourt, .lawyerRobe => .courtRobeRequired
  | .lawyerDelegatedRepresentation, .lawyerRobe => .delegatedRobePermitted
  | .lawyerOutsideWithoutException, .lawyerRobe => .outsideRobeProhibited
  | .lawyerOther, .lawyerRobe => .robeContextUnclear
  | _, _ => .noSpecificMandateEstablished

def neonDecision (d : AttireDuty) (base : PurchaseDecision) : PurchaseDecision :=
  match d, base with
  | .outsideRobeProhibited, _ => .separateRule
  | .robeContextUnclear, .fullExpense => .needsEvidence
  | .robeContextUnclear, .businessShareOnly => .needsEvidence
  | .robeContextUnclear, _ => base
  | .courtRobeRequired, _ => base
  | .delegatedRobePermitted, _ => base
  | .notarialDutiesOnly, _ => base
  | .noSpecificMandateEstablished, _ => base

def neonAmount
    (p : PurchaseDecision)
    (cost : Option Nat)
    (share : Option Rate) : AttireAmountStatus × Option Rat :=
  match p with
  | .separateRule => (.unresolved, .none)
  | .needsEvidence => (.unresolved, .none)
  | .personalExcluded =>
      match share with
      | .some r =>
          if 0 < r.num then
            (.conflictingShare, .none)
          else
            (.determined, .some (0 : Rat))
      | .none => (.determined, .some (0 : Rat))
  | .undocumented => (.determined, .some (0 : Rat))
  | .wrongPaymentYear => (.determined, .some (0 : Rat))
  | .fullExpense =>
      let shareValid :=
        match share with
        | .none => true
        | .some r => r.num == r.den
      if shareValid then
        match cost with
        | .some c => (.determined, .some (Rat.ofInt (Int.ofNat c)))
        | .none => (.needCost, .none)
      else
        (.conflictingShare, .none)
  | .businessShareOnly =>
      match share with
      | .none => (.needBusinessShare, .none)
      | .some r =>
          if 0 < r.num ∧ r.num < r.den then
            match cost with
            | .some c => (.determined, .some (r.exactBani (Int.ofNat c)))
            | .none => (.needCost, .none)
          else
            (.conflictingShare, .none)

def neonAttire (f : AttireFacts) : AttireResult :=
  let duty := neonDuty f.context f.garment
  let base := evalArt68Purchase f.purchase
  let decision := neonDecision duty base
  let (amountStatus, deductibleBani) := neonAmount decision f.costBani f.businessShare
  { duty := duty
    decision := decision
    amountStatus := amountStatus
    deductibleBani := deductibleBani }

theorem duty_agrees (c : AttireContext) (g : Garment) :
    attireDuty c g = neonDuty c g := by
  cases c <;> cases g <;> rfl

theorem decision_agrees (d : AttireDuty) (base : PurchaseDecision) :
    attireDecision d base = neonDecision d base := by
  cases d <;> cases base <;> rfl

theorem amount_agrees (p : PurchaseDecision) (cost : Option Nat) (share : Option Rate) :
    attireAmount p cost share = neonAmount p cost share := by
  cases p <;> try rfl
  · cases share with
    | none => rfl
    | some r =>
      by_cases h : r.num = 0
      · simp [attireAmount, neonAmount, Option.any, h]
      · simp [attireAmount, neonAmount, Option.any, h, Nat.pos_of_ne_zero h]
  · cases share with
    | none => cases cost <;> rfl
    | some r =>
      by_cases h : r.num = r.den
      · cases cost <;> simp [attireAmount, neonAmount, Option.any, h] <;> rfl
      · simp [attireAmount, neonAmount, Option.any, h]
  · cases share with
    | none => rfl
    | some r =>
      by_cases h : 0 < r.num ∧ r.num < r.den
      · have valid : ¬(r.num = 0 ∨ r.den ≤ r.num) := by omega
        cases cost <;> simp [attireAmount, neonAmount, h, valid] <;> rfl
      · have bad : r.num = 0 ∨ r.den ≤ r.num := by omega
        simp [attireAmount, neonAmount, h, bad]

/-- Universal agreement including classification-only, conflicting and partial inputs. -/
theorem attire_agrees (f : AttireFacts) : evalArt68Attire f = neonAttire f := by
  simp only [evalArt68Attire, neonAttire, duty_agrees, decision_agrees, amount_agrees]

end RoFiscal.L2.Attire_Neon
