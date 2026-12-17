-- ABOUTME: Separates statutory robe duties from the Art. 68 test for a self-employed person's clothing expense.
-- ABOUTME: Quantifies only established current-year deductions, using exact documented business shares.

import RoFiscal.L2.PitSscResidual_Gold

namespace RoFiscal.Articles.Art068_Gold

open RoFiscal.Core RoFiscal.L2.PitSscResidual_Gold

/-- Delegation requires a professional body's mandate to represent the bar or U.N.B.R.
    at an occasion requiring the robe. The outside case excludes this exception. -/
inductive AttireContext where
  | lawyerBeforeCourt
  | lawyerDelegatedRepresentation
  | lawyerOutsideWithoutException
  | lawyerOther
  | notaryOffice
  | otherOrUnknown
deriving DecidableEq, Repr

inductive GarmentKind where
  | lawyerRobe
  | ordinaryClothes
  | otherProfessionalGear
  | unknown
deriving DecidableEq, Repr

inductive AttireDuty where
  | courtRobeRequired
  | delegatedRobePermitted
  | outsideRobeProhibited
  | robeContextUnclear
  | notarialDutiesOnly
  | noSpecificMandateEstablished
deriving DecidableEq, Repr

inductive AttireAmountStatus where
  | determined
  | needCost
  | needBusinessShare
  | conflictingShare
  | unresolved
deriving DecidableEq, Repr

structure AttireFacts where
  context : AttireContext
  garment : GarmentKind
  purchase : PurchaseFacts
  purchaseCostBani : Option Nat
  businessShare : Option Rate
deriving DecidableEq

structure AttireResult where
  dutyStatus : AttireDuty
  decision : PurchaseDecision
  amountStatus : AttireAmountStatus
  deductibleBani : Option Rat
deriving DecidableEq, Repr

/-- Law 51/1995 Art. 46(1)-(3) addresses the statutory robe. Law 36/1995 Art. 72(1)(g),(2)
    requires dignified conduct and subjects professional costs to the applicable law.
    These provisions establish no specific mandate to purchase an ordinary suit. -/
def attireDutyFor (c : AttireContext) (g : GarmentKind) : AttireDuty :=
  match c, g with
  | .lawyerBeforeCourt, .lawyerRobe => .courtRobeRequired
  | .lawyerDelegatedRepresentation, .lawyerRobe => .delegatedRobePermitted
  | .lawyerOutsideWithoutException, .lawyerRobe => .outsideRobeProhibited
  | .lawyerOther, .lawyerRobe => .robeContextUnclear
  | .notaryOffice, _ => .notarialDutiesOnly
  | _, _ => .noSpecificMandateEstablished

/-- A prohibited use calls for separate review. For an unspecified use of a lawyer's robe
    request the context before accepting a claim. Neither condition creates a tax exclusion. -/
def attireDecision (d : AttireDuty) (base : PurchaseDecision) : PurchaseDecision :=
  match d, base with
  | .outsideRobeProhibited, _ => .separateRule
  | .robeContextUnclear, .fullExpense | .robeContextUnclear, .businessShareOnly => .needsEvidence
  | _, _ => base

/-- Art. 68(4)(a)-(b), (5)(i), (7)(a). A numeric allocation cannot establish business use.
    Zero is the amount claimable on the current record in the payment year under review.
    A missing or contradictory allocation leaves the amount open. -/
def attireAmount (p : PurchaseDecision) (cost : Option Nat) (share : Option Rate) :
    AttireAmountStatus × Option Rat :=
  match p with
  | .separateRule | .needsEvidence => (.unresolved, none)
  | .undocumented | .wrongPaymentYear => (.determined, some 0)
  | .personalExcluded =>
    if share.any (fun r => r.num != 0) then (.conflictingShare, none)
    else (.determined, some 0)
  | .fullExpense =>
    if share.any (fun r => r.num != r.den) then (.conflictingShare, none)
    else match cost with
      | none => (.needCost, none)
      | some amount => (.determined, some amount)
  | .businessShareOnly =>
    match share with
    | none => (.needBusinessShare, none)
    | some r =>
      if r.num = 0 ∨ r.den ≤ r.num then (.conflictingShare, none)
      else match cost with
        | none => (.needCost, none)
        | some amount => (.determined, some (r.exactBani amount))

/-- Current operating cost of a self-employed person under the real system.
    Neither the occupation nor the garment supplies facts missing from the purchase. -/
def evalArt68ProfessionalAttire (f : AttireFacts) : AttireResult :=
  let duty := attireDutyFor f.context f.garment
  let decision := attireDecision duty (evalArt68Purchase f.purchase)
  let amount := attireAmount decision f.purchaseCostBani f.businessShare
  ⟨duty, decision, amount.1, amount.2⟩

/-- A suit remains subject to exactly the same fiscal test in every profession. -/
theorem ordinary_clothing_preserves_purchase (f : AttireFacts) (h : f.garment = .ordinaryClothes) :
    (evalArt68ProfessionalAttire f).decision = evalArt68Purchase f.purchase := by
  change attireDecision (attireDutyFor f.context f.garment) _ = _
  rw [h]
  cases f.context <;> rfl

theorem court_robe_requires_purchase_evidence (f : AttireFacts)
    (c : f.context = .lawyerBeforeCourt) (g : f.garment = .lawyerRobe) :
    (evalArt68ProfessionalAttire f).dutyStatus = .courtRobeRequired ∧
    (evalArt68ProfessionalAttire f).decision = evalArt68Purchase f.purchase := by
  simp [evalArt68ProfessionalAttire, c, g, attireDutyFor, attireDecision]

/-- Every positive classification still needs the evidence encoded by Art. 68. -/
theorem attire_eligibility_requires_purchase (f : AttireFacts)
    (h : (evalArt68ProfessionalAttire f).decision = .fullExpense ∨
         (evalArt68ProfessionalAttire f).decision = .businessShareOnly) :
    f.purchase.specialTreatment = some false ∧ f.purchase.documented = some true ∧
    f.purchase.paidInYear = some true ∧
    (f.purchase.purpose = .businessOnly ∨
     (f.purchase.purpose = .mixed ∧ f.purchase.businessShareSubstantiated = some true)) := by
  have preserve (d : AttireDuty) (p : PurchaseDecision)
      (hp : attireDecision d p = .fullExpense ∨ attireDecision d p = .businessShareOnly) :
      p = .fullExpense ∨ p = .businessShareOnly := by
    cases d <;> cases p <;> simp [attireDecision] at *
  rcases preserve (attireDutyFor f.context f.garment) (evalArt68Purchase f.purchase) h with full | mixed
  · obtain ⟨hu, hs, hd, hp⟩ := (art68_purchase_full_iff _).mp full
    exact ⟨hs, hd, hp, .inl hu⟩
  · obtain ⟨hu, hs, hd, hp, hm⟩ := (art68_purchase_share_iff _).mp mixed
    exact ⟨hs, hd, hp, .inr ⟨hu, hm⟩⟩

/-- No nonzero deduction can be returned on an exclusion, incomplete evidence or an
    unresolved case. The preceding theorem then supplies the actual purchase conditions. -/
theorem nonzero_attire_requires_eligibility (f : AttireFacts) (v : Rat)
    (h : (evalArt68ProfessionalAttire f).deductibleBani = some v) (hv : v ≠ 0) :
    (evalArt68ProfessionalAttire f).decision = .fullExpense ∨
    (evalArt68ProfessionalAttire f).decision = .businessShareOnly := by
  change (attireAmount (evalArt68ProfessionalAttire f).decision f.purchaseCostBani f.businessShare).2 = some v at h
  generalize (evalArt68ProfessionalAttire f).decision = p at *
  cases p <;> simp [attireAmount] at h ⊢
  all_goals try split at h
  all_goals simp_all [Ne.symm hv]

theorem quantified_attire_uses_supplied_cost (f : AttireFacts) (v : Rat)
    (h : (evalArt68ProfessionalAttire f).deductibleBani = some v) (hv : v ≠ 0) :
    ∃ cost, f.purchaseCostBani = some cost ∧
      (((evalArt68ProfessionalAttire f).decision = .fullExpense ∧ v = (cost : Rat)) ∨
       ((evalArt68ProfessionalAttire f).decision = .businessShareOnly ∧
        ∃ r, f.businessShare = some r ∧ 0 < r.num ∧ r.num < r.den ∧ v = r.exactBani cost)) := by
  have eligible := nonzero_attire_requires_eligibility f v h hv
  change (attireAmount (evalArt68ProfessionalAttire f).decision f.purchaseCostBani f.businessShare).2 = some v at h
  rcases eligible with full | mixed
  · rw [full] at h
    simp only [attireAmount] at h
    split at h
    · contradiction
    · cases hc : f.purchaseCostBani with
      | none => simp [hc] at h
      | some amount =>
        simp [hc] at h
        exact ⟨amount, rfl, .inl ⟨full, h.symm⟩⟩
  · rw [mixed] at h
    cases hs : f.businessShare with
    | none => simp [attireAmount, hs] at h
    | some r =>
      by_cases good : r.num = 0 ∨ r.den ≤ r.num
      · simp [attireAmount, hs, good] at h
      · cases hc : f.purchaseCostBani with
        | none => simp [attireAmount, hs, hc, good] at h
        | some amount =>
          simp [attireAmount, hs, hc, good] at h
          exact ⟨amount, rfl, .inr ⟨mixed, r, rfl, by omega, by omega, h.symm⟩⟩

theorem unresolved_attire_has_no_amount (f : AttireFacts)
    (h : (evalArt68ProfessionalAttire f).decision = .needsEvidence ∨
         (evalArt68ProfessionalAttire f).decision = .separateRule) :
    (evalArt68ProfessionalAttire f).deductibleBani = none := by
  change (attireAmount (evalArt68ProfessionalAttire f).decision f.purchaseCostBani f.businessShare).2 = none
  rcases h with h | h <;> rw [h] <;> rfl

/-- Only the substantiated mixed-use percentage is applied. No vehicle cap or rounding. -/
theorem mixed_attire_exact (f : AttireFacts) (cost : Nat) (r : Rate)
    (h : (evalArt68ProfessionalAttire f).decision = .businessShareOnly)
    (hc : f.purchaseCostBani = some cost) (hr : f.businessShare = some r)
    (h0 : 0 < r.num) (h1 : r.num < r.den) :
    (evalArt68ProfessionalAttire f).deductibleBani = some (r.exactBani cost) := by
  change (attireAmount (evalArt68ProfessionalAttire f).decision f.purchaseCostBani f.businessShare).2 = _
  rw [h, hc, hr]
  simp [attireAmount, Nat.ne_of_gt h0, Nat.not_le_of_lt h1]

theorem attire_examples :
    let work : PurchaseFacts := ⟨.businessOnly, some false, some true, some true, none⟩
    let robe : AttireFacts := ⟨.lawyerBeforeCourt, .lawyerRobe, work, some 80000, none⟩
    let mixed : PurchaseFacts := { work with purpose := .mixed, businessShareSubstantiated := some true }
    let suit : AttireFacts := ⟨.notaryOffice, .ordinaryClothes, mixed, some 100001, some ⟨1, 4, by decide⟩⟩
    evalArt68ProfessionalAttire robe = ⟨.courtRobeRequired, .fullExpense, .determined, some 80000⟩ ∧
    evalArt68ProfessionalAttire { robe with purchase := { work with purpose := .unknown } } =
      ⟨.courtRobeRequired, .needsEvidence, .unresolved, none⟩ ∧
    evalArt68ProfessionalAttire { robe with context := .lawyerOutsideWithoutException } =
      ⟨.outsideRobeProhibited, .separateRule, .unresolved, none⟩ ∧
    evalArt68ProfessionalAttire { robe with context := .lawyerDelegatedRepresentation } =
      ⟨.delegatedRobePermitted, .fullExpense, .determined, some 80000⟩ ∧
    evalArt68ProfessionalAttire suit = ⟨.notarialDutiesOnly, .businessShareOnly, .determined, some (100001 / 4)⟩ ∧
    (evalArt68ProfessionalAttire { suit with businessShare := some ⟨2, 2, by decide⟩ }).amountStatus =
      .conflictingShare ∧
    (evalArt68ProfessionalAttire { suit with purchase := { mixed with businessShareSubstantiated := none } }).deductibleBani =
      none := by
  decide +kernel

end RoFiscal.Articles.Art068_Gold
