-- ABOUTME: Level 2 Gold formalization of Fiscal Code Art. 143(1)-(5) with Art. 146(5)-(6) per-place 5x BASS ceiling (Titlul V — CAS on unemployment insurance budget entitlements and unemployed persons' sickness allowances).
-- ABOUTME: Scopes every calculation to one entitlement month and one place of income (excluding suspended rights), halts on shared-cap overflow without statutory priority, preserves known rate/bearer facts, and uses typed Option values instead of false 0%/false defaults.

import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T06

namespace RoFiscal.Articles.Art143

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (9 Active Title V Statutory Nodes in `T06`)

Pins `Art. 136`, `Art. 138`, `Art. 143(1)-(5)`, and `Art. 146(5)-(6)` against
`RoFiscal.Generated.CF.T06.tree` using their exact `normalize_v1` SHA-256 digests
from the 10 Dec 2026 Fiscal Code snapshot.
-/

/-- Active Title V (`T06`) statutory nodes pinned for Fiscal Code Art. 143 (including Art. 146(5)-(6) cap). -/
def art143_cites : List Cite := [
  { art := 13600, para :=   0, textSha := 0xdf6017c4e5a3229c15debbf657975c0f9b0053aeb96851ef997719e595418d49 }, -- Art. 136
  { art := 13800, para :=   0, textSha := 0xc50ccfa322b72cc2c1405ebc2183a0d0576db99919b34907025ebb5e59e4bf4b }, -- Art. 138
  { art := 14300, para := 100, textSha := 0xb08ce221488bd50b7f947a41316b914bf03b3e775a32e88af30a2370c2b4b362 }, -- Art. 143(1)
  { art := 14300, para := 200, textSha := 0x7110ac7accf0099fbf01e41a12c5cf8d8fd8f15d9855a3621bd31b58b8b75dfc }, -- Art. 143(2)
  { art := 14300, para := 300, textSha := 0xebba086323d8c6312000d0afee63842d2c9716efe726edd53b4d637a9c300f85 }, -- Art. 143(3)
  { art := 14300, para := 400, textSha := 0xf93894d2df4a87d2867428cdfb22186c9e26788961c54ba0ed010c76de050547 }, -- Art. 143(4)
  { art := 14300, para := 500, textSha := 0x1e60d968a1b47e51c659be3f84f1e88f85f3b0d6a21633a77502a03f11cc0892 }, -- Art. 143(5)
  { art := 14600, para := 500, textSha := 0xd48e330d625e5211128b9f4a033dfce5a81dece2c29ce7a3d156dd88a8b16294 }, -- Art. 146(5)
  { art := 14600, para := 600, textSha := 0x676537c3f3999c1e1244cb0b309f472b068e5ce300b427eef63a955865b3a77b }  -- Art. 146(6)
]

/-- Check that a pinned `Cite` exists, is active, and matches its SHA-256 digest in `T06.tree`. -/
def citeMatchesT06 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T06.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Every pinned Art. 136, Art. 138, Art. 143(1)-(5), and Art. 146(5)-(6) node matches `T06.tree`. -/
theorem art143_cites_fresh :
    art143_cites.length = 9 ∧
    art143_cites.all citeMatchesT06 = true := by
  decide +kernel

/-- Negative control: flipping a single bit in an Art. 143 or Art. 146(6) digest fails verification immediately. -/
theorem art143_cites_catches_single_bit_mutation :
    citeMatchesT06
      { art := 14300, para := 200
        textSha := 0x7110ac7accf0099fbf01e41a12c5cf8d8fd8f15d9855a3621bd31b58b8b75dfc ^^^ 1 } = false ∧
    citeMatchesT06
      { art := 14600, para := 600
        textSha := 0x676537c3f3999c1e1244cb0b309f472b068e5ce300b427eef63a955865b3a77b ^^^ 1 } = false := by
  decide +kernel

/-!
## 2. Statutory Constants and Shared Types
-/

/-- Art. 138 lit. a) / Art. 143(3)-(5): 25% CAS rate (normal working conditions rate, no employer surcharge). -/
def art143CasRate : Rate := { num := 25, den := 100, den_pos := by omega }

/-- Art. 143(2) & Art. 146(6): monthly per-place CAS base ceiling multiplier (5x BASS average gross salary). -/
def art143CeilingMultiplier : Nat := 5

/-- Who bears the CAS contribution under Art. 143. -/
inductive Art143CasBearer where
  | unemploymentInsuranceBudget
  | withheldFromSicknessBenefit
  | notApplicableUnderArt143
  | unresolved
deriving DecidableEq, Repr

/-!
## 3. Art. 143(1), (2), (3) and (5) — Unemployment Benefits and Compensatory Payments from BAS (One Month, One Place)
-/

/-- Category of monthly cash entitlement at one place of income assessed under Art. 143(1)-(3), (5). -/
inductive Art143EntitlementKind where
  | unemploymentBenefit
  | compensatoryPayment
  | unemploymentAndCompensatory
  | otherBasMonthlyEntitlement
  | outsideArt136d
deriving DecidableEq, Repr

/-- Decision status for Art. 143(1)-(3), (5) monthly CAS on unemployment insurance budget entitlements
    for one entitlement month and one place of income (excluding suspended rights). -/
inductive Art143UnemploymentStatus where
  | calculated
  | sharedCeilingAllocationUnresolved
  | separateLegalProvisionApplies
  | outsideArt136dScope
  | needsMonthlyEntitlementAmount
  | needsAverageGrossSalary
  | invalidAverageGrossSalary
  | needsStatutoryDepartureCheck
deriving DecidableEq, Repr

/-- Inputs scoped to ONE entitlement month and ONE place of income under Art. 136 lit. d) / Art. 143(1)-(3), (5).
    - `monthlyEntitlementBani`: total active qualifying Art. 143(1) monthly cash rights at this place in this month
      (excluding suspended rights).
    - `otherActiveSicknessBaseSamePlaceBani`: active covered Art. 143(4) sickness allowance at the SAME place in the
      SAME entitlement month (`0` if none or if only one stream is active). When positive and the combined month/place
      total exceeds `5 * G`, calculation halts because Art. 143 / Art. 146(6) provides no statutory priority ordering. -/
structure Art143UnemploymentFacts where
  entitlementKind : Art143EntitlementKind
  monthlyEntitlementBani : Option Nat
  otherActiveSicknessBaseSamePlaceBani : Nat
  avgGrossSalaryBani : Option Nat
  statutoryDeparture : Option Bool
deriving DecidableEq, Repr

/-- Structured result for Art. 143(1)-(3), (5) monthly CAS at one place of income.
    Undetermined facts use `Option` (`none`) rather than false `0%` or `false` defaults;
    independently established rate (`25%`) and funding bearer are always preserved! -/
structure Art143UnemploymentResult where
  status : Art143UnemploymentStatus
  bearer : Art143CasBearer
  ceilingApplied : Option Bool
  casRatePct : Option Nat
  ceilingBani : Option Nat
  uncappedBaseBani : Option Nat
  cappedCasBaseBani : Option Nat
  casDueExactBani : Option Rat
  casDueRoundedBani : Option Bani
  budgetBorneCasBani : Option Rat
  withheldFromBenefitBani : Option Rat
  netBenefitAfterCasBani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art143UnemploymentMissingFacts (f : Art143UnemploymentFacts)
    (st : Art143UnemploymentStatus) : List FactKey :=
  match st with
  | .needsStatutoryDepartureCheck | .needsMonthlyEntitlementAmount | .needsAverageGrossSalary =>
      let m1 := if f.monthlyEntitlementBani.isNone then [.inputFact "f_monthly_entitlement_lei" []] else []
      let m2 := if f.avgGrossSalaryBani.isNone && f.monthlyEntitlementBani != some 0
        then [.inputFact "f_avg_gross_salary_lei" []] else []
      let m3 := if f.statutoryDeparture.isNone then [.inputFact "f_statutory_departure" []] else []
      m1 ++ m2 ++ m3
  | _ => []

/-- Art. 143(1)-(3), (5) & Art. 146(6): Monthly CAS base, strict `5 * G` per-place ceiling, and full
    unemployment insurance budget funding at 25% normal working conditions rate for ONE entitlement month
    and ONE place of income (excluding suspended rights).
    - Art. 143(3) unconditionally establishes `bearer = .unemploymentInsuranceBudget` and `casRatePct = some 25`
      for `unemploymentBenefit` even when numeric base or `G` is still missing.
    - When `monthlyEntitlementBani > 0` and `otherActiveSicknessBaseSamePlaceBani > 0` together exceed `5 * G`,
      returns `.sharedCeilingAllocationUnresolved` (preserving known `ceilingBani`, `ceilingApplied = some true`,
      `bearer`, and `casRatePct = some 25`) rather than certifying an arbitrary split or double-counting `5 * G`. -/
def evalArt143UnemploymentCas (f : Art143UnemploymentFacts) : Art143UnemploymentResult :=
  let partialRes (st : Art143UnemploymentStatus) (br : Art143CasBearer)
      (rateOpt : Option Nat) (capHitOpt : Option Bool) (capOpt : Option Nat)
      (uncappedOpt : Option Nat) : Art143UnemploymentResult := {
    status := st
    bearer := br
    ceilingApplied := capHitOpt
    casRatePct := rateOpt
    ceilingBani := capOpt
    uncappedBaseBani := uncappedOpt
    cappedCasBaseBani := none
    casDueExactBani := none
    casDueRoundedBani := none
    budgetBorneCasBani := none
    withheldFromBenefitBani := none
    netBenefitAfterCasBani := none
    missingFacts := art143UnemploymentMissingFacts f st
  }
  match f.entitlementKind with
  | .outsideArt136d =>
      partialRes .outsideArt136dScope .notApplicableUnderArt143 none none none none
  | kind =>
      -- Art. 143(3) unconditionally fixes budget incidence and 25% rate for unemployment benefit.
      let knownBearerWithoutDep : Art143CasBearer :=
        if kind == .unemploymentBenefit then .unemploymentInsuranceBudget else .unresolved
      let knownRateWithoutDep : Option Nat :=
        if kind == .unemploymentBenefit then some 25 else none
      match f.statutoryDeparture with
      | some true =>
          partialRes .separateLegalProvisionApplies .unresolved none none none none
      | none =>
          partialRes .needsStatutoryDepartureCheck knownBearerWithoutDep knownRateWithoutDep none none f.monthlyEntitlementBani
      | some false =>
          -- With statutoryDeparture = some false, bearer and 25% rate are established for all covered kinds.
          let knownCap : Option Nat :=
            match f.avgGrossSalaryBani with
            | some avg => if avg > 0 then some (art143CeilingMultiplier * avg) else none
            | none => none
          match f.monthlyEntitlementBani with
          | none =>
              partialRes .needsMonthlyEntitlementAmount .unemploymentInsuranceBudget (some 25) none knownCap none
          | some 0 =>
              match f.avgGrossSalaryBani with
              | some 0 =>
                  partialRes .invalidAverageGrossSalary .unemploymentInsuranceBudget (some 25) none none (some 0)
              | some avg => {
                  status := .calculated
                  bearer := .unemploymentInsuranceBudget
                  ceilingApplied := some false
                  casRatePct := some 25
                  ceilingBani := some (art143CeilingMultiplier * avg)
                  uncappedBaseBani := some 0
                  cappedCasBaseBani := some 0
                  casDueExactBani := some 0
                  casDueRoundedBani := some 0
                  budgetBorneCasBani := some 0
                  withheldFromBenefitBani := some 0
                  netBenefitAfterCasBani := some 0
                  missingFacts := []
                }
              | none => {
                  status := .calculated
                  bearer := .unemploymentInsuranceBudget
                  ceilingApplied := some false
                  casRatePct := some 25
                  ceilingBani := none
                  uncappedBaseBani := some 0
                  cappedCasBaseBani := some 0
                  casDueExactBani := some 0
                  casDueRoundedBani := some 0
                  budgetBorneCasBani := some 0
                  withheldFromBenefitBani := some 0
                  netBenefitAfterCasBani := some 0
                  missingFacts := []
                }
          | some amt =>
              match f.avgGrossSalaryBani with
              | none =>
                  partialRes .needsAverageGrossSalary .unemploymentInsuranceBudget (some 25) none none (some amt)
              | some 0 =>
                  partialRes .invalidAverageGrossSalary .unemploymentInsuranceBudget (some 25) none none (some amt)
              | some avg =>
                  let cap : Nat := art143CeilingMultiplier * avg
                  let combinedSamePlace : Nat := amt + f.otherActiveSicknessBaseSamePlaceBani
                  if f.otherActiveSicknessBaseSamePlaceBani > 0 && cap < combinedSamePlace then
                    -- Both budget-borne unemployment rights and withheld sickness benefit share the single 5*G
                    -- Art. 146(6) ceiling at this place in this month; Art. 143 specifies no priority order!
                    partialRes .sharedCeilingAllocationUnresolved .unemploymentInsuranceBudget
                      (some 25) (some true) (some cap) (some amt)
                  else
                    let capped : Nat := min amt cap
                    let capHit : Bool := decide (cap < amt)
                    let casExact : Rat := art143CasRate.exactBani (capped : Bani)
                    let casRounded : Bani := roundHalfUpRat casExact
                    {
                      status := .calculated
                      bearer := .unemploymentInsuranceBudget
                      ceilingApplied := some capHit
                      casRatePct := some 25
                      ceilingBani := some cap
                      uncappedBaseBani := some amt
                      cappedCasBaseBani := some capped
                      casDueExactBani := some casExact
                      casDueRoundedBani := some casRounded
                      budgetBorneCasBani := some casExact
                      withheldFromBenefitBani := some 0
                      netBenefitAfterCasBani := some (amt : Rat)
                      missingFacts := []
                    }

/-!
## 4. Art. 143(4) & Art. 146(5)-(6) — Sickness Allowances Received by Unemployed Individuals (One Month, One Place)
-/

/-- Cause of medical leave and social health insurance allowance for an unemployed person (Art. 143(4)). -/
inductive Art143MedicalLeaveCause where
  | ordinarySicknessOrMaternity
  | occupationalAccident
  | occupationalDisease
  | unknownCause
deriving DecidableEq, Repr

/-- Decision status for Art. 143(4) & Art. 146(6) CAS on sickness allowances of unemployed recipients
    for one entitlement month and one place of income. -/
inductive Art143SicknessStatus where
  | calculated
  | sharedCeilingAllocationUnresolved
  | excludedOccupationalAccident
  | excludedOccupationalDisease
  | outsideScopeNotUnemployed
  | needsLeaveCause
  | needsSicknessBenefitAmount
  | needsAverageGrossSalary
  | invalidAverageGrossSalary
deriving DecidableEq, Repr

/-- Inputs scoped to ONE entitlement month and ONE place of income under Art. 143(4) & Art. 146(5)-(6).
    - `sicknessBenefitBani`: raw monthly social health insurance allowance received under law (Art. 143(4)).
    - `otherActiveUnemploymentBaseSamePlaceBani`: active non-suspended Art. 143(1) unemployment/compensatory base
      at the SAME place in the SAME entitlement month (`0` when unemployment benefit is suspended during leave).
    - `avgGrossSalaryBani`: BASS-approved monthly average gross salary (`G`) required by Art. 146(6) to apply the
      `5 * G` per-place CAS calculation ceiling whenever `sicknessBenefitBani > 0`. -/
structure Art143SicknessFacts where
  recipientIsUnemployed : Bool
  leaveCause : Art143MedicalLeaveCause
  sicknessBenefitBani : Option Nat
  otherActiveUnemploymentBaseSamePlaceBani : Nat
  avgGrossSalaryBani : Option Nat
deriving DecidableEq, Repr

/-- Structured result for Art. 143(4) & Art. 146(5)-(6) monthly CAS on unemployed persons' sickness allowances.
    Preserves BOTH the raw Art. 143(4) allowance (`rawSicknessBaseBani`) AND the Art. 146(6) `5 * G` capped
    calculation base (`cappedCasBaseBani`), with typed `Option` rate/ceiling fields (no false `0%` on unknown facts). -/
structure Art143SicknessResult where
  status : Art143SicknessStatus
  bearer : Art143CasBearer
  ceilingApplied : Option Bool
  casRatePct : Option Nat
  ceilingBani : Option Nat
  rawSicknessBaseBani : Option Nat
  cappedCasBaseBani : Option Nat
  casDueExactBani : Option Rat
  casDueRoundedBani : Option Bani
  withheldFromBenefitBani : Option Rat
  budgetBorneCasBani : Option Rat
  netBenefitAfterCasBani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art143SicknessMissingFacts (f : Art143SicknessFacts)
    (st : Art143SicknessStatus) : List FactKey :=
  match st with
  | .needsSicknessBenefitAmount | .needsAverageGrossSalary =>
      let m1 := if f.sicknessBenefitBani.isNone then [.inputFact "f_sickness_benefit_lei" []] else []
      let m2 := if f.avgGrossSalaryBani.isNone && f.sicknessBenefitBani != some 0
        then [.inputFact "f_avg_gross_salary_lei" []] else []
      m1 ++ m2
  | _ => []

/-- Art. 143(4) & Art. 146(5)-(6): During medical leave of unemployed persons (excluding occupational accidents
    and occupational diseases), Art. 143(4) sets the raw monthly base to the social health insurance allowance,
    and Art. 146(5)-(6) caps the monthly CAS calculation base at `5 * G` per place of income before applying
    25% (Art. 138 lit. a)) and withholding CAS from the sickness allowance (`net = raw - withheld`, 0 budget cost).
    - Preserves `bearer = .withheldFromSicknessBenefit` and `casRatePct = some 25` once ordinary leave is confirmed,
      even when the allowance amount or `G` is missing.
    - Halts with `.sharedCeilingAllocationUnresolved` if active sickness and active non-suspended unemployment
      bases at the same place and month together exceed `5 * G`. -/
def evalArt143SicknessCas (f : Art143SicknessFacts) : Art143SicknessResult :=
  let partialRes (st : Art143SicknessStatus) (br : Art143CasBearer)
      (rateOpt : Option Nat) (capHitOpt : Option Bool) (capOpt : Option Nat)
      (rawOpt : Option Nat) : Art143SicknessResult := {
    status := st
    bearer := br
    ceilingApplied := capHitOpt
    casRatePct := rateOpt
    ceilingBani := capOpt
    rawSicknessBaseBani := rawOpt
    cappedCasBaseBani := none
    casDueExactBani := none
    casDueRoundedBani := none
    withheldFromBenefitBani := none
    budgetBorneCasBani := none
    netBenefitAfterCasBani := none
    missingFacts := art143SicknessMissingFacts f st
  }
  let excluded (st : Art143SicknessStatus) : Art143SicknessResult := {
    status := st
    bearer := .notApplicableUnderArt143
    ceilingApplied := none
    casRatePct := some 0
    ceilingBani := none
    rawSicknessBaseBani := some 0
    cappedCasBaseBani := some 0
    casDueExactBani := some 0
    casDueRoundedBani := some 0
    withheldFromBenefitBani := some 0
    budgetBorneCasBani := some 0
    netBenefitAfterCasBani := f.sicknessBenefitBani.map (fun amt => (amt : Rat))
    missingFacts := []
  }
  if !f.recipientIsUnemployed then
    partialRes .outsideScopeNotUnemployed .notApplicableUnderArt143 none none none none
  else
    match f.leaveCause with
    | .occupationalAccident => excluded .excludedOccupationalAccident
    | .occupationalDisease => excluded .excludedOccupationalDisease
    | .unknownCause =>
        partialRes .needsLeaveCause .unresolved none none none f.sicknessBenefitBani
    | .ordinarySicknessOrMaternity =>
        let knownCap : Option Nat :=
          match f.avgGrossSalaryBani with
          | some avg => if avg > 0 then some (art143CeilingMultiplier * avg) else none
          | none => none
        match f.sicknessBenefitBani with
        | none =>
            partialRes .needsSicknessBenefitAmount .withheldFromSicknessBenefit (some 25) none knownCap none
        | some 0 =>
            match f.avgGrossSalaryBani with
            | some 0 =>
                partialRes .invalidAverageGrossSalary .withheldFromSicknessBenefit (some 25) none none (some 0)
            | some avg => {
                status := .calculated
                bearer := .withheldFromSicknessBenefit
                ceilingApplied := some false
                casRatePct := some 25
                ceilingBani := some (art143CeilingMultiplier * avg)
                rawSicknessBaseBani := some 0
                cappedCasBaseBani := some 0
                casDueExactBani := some 0
                casDueRoundedBani := some 0
                withheldFromBenefitBani := some 0
                budgetBorneCasBani := some 0
                netBenefitAfterCasBani := some 0
                missingFacts := []
              }
            | none => {
                status := .calculated
                bearer := .withheldFromSicknessBenefit
                ceilingApplied := some false
                casRatePct := some 25
                ceilingBani := none
                rawSicknessBaseBani := some 0
                cappedCasBaseBani := some 0
                casDueExactBani := some 0
                casDueRoundedBani := some 0
                withheldFromBenefitBani := some 0
                budgetBorneCasBani := some 0
                netBenefitAfterCasBani := some 0
                missingFacts := []
              }
        | some amt =>
            match f.avgGrossSalaryBani with
            | none =>
                partialRes .needsAverageGrossSalary .withheldFromSicknessBenefit (some 25) none none (some amt)
            | some 0 =>
                partialRes .invalidAverageGrossSalary .withheldFromSicknessBenefit (some 25) none none (some amt)
            | some avg =>
                let cap : Nat := art143CeilingMultiplier * avg
                let combinedSamePlace : Nat := amt + f.otherActiveUnemploymentBaseSamePlaceBani
                if f.otherActiveUnemploymentBaseSamePlaceBani > 0 && cap < combinedSamePlace then
                  partialRes .sharedCeilingAllocationUnresolved .withheldFromSicknessBenefit
                    (some 25) (some true) (some cap) (some amt)
                else
                  let capped : Nat := min amt cap
                  let capHit : Bool := decide (cap < amt)
                  let casExact : Rat := art143CasRate.exactBani (capped : Bani)
                  let casRounded : Bani := roundHalfUpRat casExact
                  let netExact : Rat := (amt : Rat) - casExact
                  {
                    status := .calculated
                    bearer := .withheldFromSicknessBenefit
                    ceilingApplied := some capHit
                    casRatePct := some 25
                    ceilingBani := some cap
                    rawSicknessBaseBani := some amt
                    cappedCasBaseBani := some capped
                    casDueExactBani := some casExact
                    casDueRoundedBani := some casRounded
                    withheldFromBenefitBani := some casExact
                    budgetBorneCasBani := some 0
                    netBenefitAfterCasBani := some netExact
                    missingFacts := []
                  }

/-!
## 5. Universal Invariants, Boundary Theorems, and Kernel-Checked Examples
-/

/-- Payments outside Art. 136 lit. d) short-circuit with `casRatePct = none` and `ceilingApplied = none` (never false `0%` or `false`). -/
theorem unemployment_outside_art136d_short_circuits (f : Art143UnemploymentFacts)
    (h : f.entitlementKind = .outsideArt136d) :
    (evalArt143UnemploymentCas f).status = .outsideArt136dScope ∧
    (evalArt143UnemploymentCas f).bearer = .notApplicableUnderArt143 ∧
    (evalArt143UnemploymentCas f).casRatePct = none ∧
    (evalArt143UnemploymentCas f).ceilingApplied = none ∧
    (evalArt143UnemploymentCas f).casDueExactBani = none := by
  simp [evalArt143UnemploymentCas, h]

/-- Art. 143(3) preserves budget incidence and 25% rate for `unemploymentBenefit` even when `G` is missing,
    while keeping `ceilingApplied = none` (never falsely reporting `false`). -/
theorem unemployment_benefit_preserves_rate_and_bearer_when_G_missing (amt other : Nat) (hamt : 0 < amt) :
    let r := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some amt, other, none, some false⟩
    r.status = .needsAverageGrossSalary ∧
    r.bearer = .unemploymentInsuranceBudget ∧
    r.casRatePct = some 25 ∧
    r.ceilingApplied = none ∧
    r.casDueExactBani = none := by
  cases amt with
  | zero => omega
  | succ n => simp [evalArt143UnemploymentCas]

/-- A confirmed statutory departure under Art. 143(1) or Art. 143(5) halts calculation with no fabricated rate or amount. -/
theorem unemployment_statutory_departure_halts (f : Art143UnemploymentFacts)
    (hk : f.entitlementKind ≠ .outsideArt136d)
    (hd : f.statutoryDeparture = some true) :
    (evalArt143UnemploymentCas f).status = .separateLegalProvisionApplies ∧
    (evalArt143UnemploymentCas f).bearer = .unresolved ∧
    (evalArt143UnemploymentCas f).casRatePct = none ∧
    (evalArt143UnemploymentCas f).ceilingApplied = none ∧
    (evalArt143UnemploymentCas f).casDueExactBani = none := by
  cases he : f.entitlementKind with
  | outsideArt136d => exact absurd he hk
  | unemploymentBenefit | compensatoryPayment | unemploymentAndCompensatory | otherBasMonthlyEntitlement =>
      simp [evalArt143UnemploymentCas, he, hd]

/-- Every calculated Art. 143(1)-(3), (5) outcome uses the 25% normal working conditions rate,
    assigns 100% of CAS to the unemployment insurance budget, and withholds zero from the beneficiary. -/
theorem unemployment_calculated_never_withholds (f : Art143UnemploymentFacts)
    (h : (evalArt143UnemploymentCas f).status = .calculated) :
    (evalArt143UnemploymentCas f).bearer = .unemploymentInsuranceBudget ∧
    (evalArt143UnemploymentCas f).casRatePct = some 25 ∧
    (evalArt143UnemploymentCas f).withheldFromBenefitBani = some 0 ∧
    (evalArt143UnemploymentCas f).budgetBorneCasBani = (evalArt143UnemploymentCas f).casDueExactBani ∧
    ∃ amt, f.monthlyEntitlementBani = some amt ∧
      (evalArt143UnemploymentCas f).netBenefitAfterCasBani = some (amt : Rat) := by
  rcases f with ⟨kind, amtOpt, other, avgOpt, depOpt⟩
  cases kind <;> simp [evalArt143UnemploymentCas] at h ⊢
  all_goals cases depOpt
  all_goals try simp at h ⊢
  all_goals rename_i dep
  all_goals cases dep <;> try simp at h ⊢
  all_goals cases amtOpt
  all_goals try simp at h ⊢
  all_goals rename_i amt
  all_goals cases amt with
  | zero =>
      cases avgOpt with
      | none => simp
      | some avg =>
          cases avg with
          | zero => simp at h
          | succ n => simp
  | succ m =>
      cases avgOpt with
      | none => simp at h
      | some avg =>
          cases avg with
          | zero => simp at h
          | succ n =>
              dsimp only at h ⊢
              by_cases hcoll : other > 0 ∧ art143CeilingMultiplier * (n + 1) < (m + 1) + other
              · simp [hcoll] at h
              · simp [hcoll]

/-- Universal Art. 143(2) & Art. 146(6) ceiling transition theorem for BOTH unemployment entitlements
    AND sickness allowances at one place of income: for EVERY `avg > 0`, `5 * avg` is NOT capped
    (`ceilingApplied = some false`) while `5 * avg + 1` IS capped (`ceilingApplied = some true`) at `5 * avg`
    with identical exact CAS due! -/
theorem art143_ceiling_boundary_transition_both_rules
    (kind : Art143EntitlementKind) (hk : kind ≠ .outsideArt136d)
    (avg : Nat) (havg : 0 < avg) :
    let uAt := evalArt143UnemploymentCas ⟨kind, some (5 * avg), 0, some avg, some false⟩
    let uOver := evalArt143UnemploymentCas ⟨kind, some (5 * avg + 1), 0, some avg, some false⟩
    let sAt := evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, some (5 * avg), 0, some avg⟩
    let sOver := evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, some (5 * avg + 1), 0, some avg⟩
    uAt.status = .calculated ∧ uAt.ceilingApplied = some false ∧ uAt.cappedCasBaseBani = some (5 * avg) ∧
    uOver.status = .calculated ∧ uOver.ceilingApplied = some true ∧ uOver.cappedCasBaseBani = some (5 * avg) ∧
    uOver.casDueExactBani = uAt.casDueExactBani ∧
    sAt.status = .calculated ∧ sAt.ceilingApplied = some false ∧ sAt.cappedCasBaseBani = some (5 * avg) ∧
    sOver.status = .calculated ∧ sOver.ceilingApplied = some true ∧ sOver.cappedCasBaseBani = some (5 * avg) ∧
    sOver.rawSicknessBaseBani = some (5 * avg + 1) ∧
    sOver.withheldFromBenefitBani = sAt.withheldFromBenefitBani := by
  cases avg with
  | zero => omega
  | succ n =>
      have hmin1 : min (5 * (n + 1)) (5 * (n + 1)) = 5 * (n + 1) := by omega
      have hmin2 : min (5 * (n + 1) + 1) (5 * (n + 1)) = 5 * (n + 1) := by omega
      have hlt1 : ¬ (5 * (n + 1) < 5 * (n + 1)) := by omega
      have hlt2 : 5 * (n + 1) < 5 * (n + 1) + 1 := by omega
      cases kind with
      | outsideArt136d => exact absurd rfl hk
      | unemploymentBenefit | compensatoryPayment | unemploymentAndCompensatory | otherBasMonthlyEntitlement =>
          simp [evalArt143UnemploymentCas, evalArt143SicknessCas, art143CeilingMultiplier, hmin1, hmin2, hlt1, hlt2]

/-- Shared-cap guard: when positive active unemployment and positive active sickness bases at the SAME
    place and month together exceed `5 * avg`, BOTH rules halt with `sharedCeilingAllocationUnresolved`
    instead of double-counting the Art. 146(6) ceiling or fabricating a priority order. -/
theorem shared_ceiling_overflow_halts_both_rules (uAmt sAmt avg : Nat)
    (hu : 0 < uAmt) (hs : 0 < sAmt) (havg : 0 < avg) (hover : 5 * avg < uAmt + sAmt) :
    let ru := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some uAmt, sAmt, some avg, some false⟩
    let rs := evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, some sAmt, uAmt, some avg⟩
    ru.status = .sharedCeilingAllocationUnresolved ∧
    ru.ceilingApplied = some true ∧
    ru.bearer = .unemploymentInsuranceBudget ∧
    ru.casRatePct = some 25 ∧
    ru.casDueExactBani = none ∧
    rs.status = .sharedCeilingAllocationUnresolved ∧
    rs.ceilingApplied = some true ∧
    rs.bearer = .withheldFromSicknessBenefit ∧
    rs.casRatePct = some 25 ∧
    rs.withheldFromBenefitBani = none := by
  cases uAmt with
  | zero => omega
  | succ u =>
      cases sAmt with
      | zero => omega
      | succ s =>
          cases avg with
          | zero => omega
          | succ a =>
              have h1 : 5 * (a + 1) < (u + 1) + (s + 1) := hover
              have h2 : 5 * (a + 1) < (s + 1) + (u + 1) := by omega
              simp [evalArt143UnemploymentCas, evalArt143SicknessCas, art143CeilingMultiplier, h1, h2]

/-- Non-unemployed recipients short-circuit outside Art. 143(4) with `casRatePct = none` (never `0%`). -/
theorem sickness_not_unemployed_short_circuits (f : Art143SicknessFacts)
    (h : f.recipientIsUnemployed = false) :
    (evalArt143SicknessCas f).status = .outsideScopeNotUnemployed ∧
    (evalArt143SicknessCas f).bearer = .notApplicableUnderArt143 ∧
    (evalArt143SicknessCas f).casRatePct = none ∧
    (evalArt143SicknessCas f).ceilingApplied = none ∧
    (evalArt143SicknessCas f).casDueExactBani = none := by
  simp [evalArt143SicknessCas, h]

/-- Occupational accidents and occupational diseases are explicitly excluded from Art. 143(4)
    with zero CAS base and zero withholding even when the allowance amount and `G` are omitted. -/
theorem sickness_occupational_exclusions_zero_art143_cas (f : Art143SicknessFacts)
    (hu : f.recipientIsUnemployed = true)
    (hc : f.leaveCause = .occupationalAccident ∨ f.leaveCause = .occupationalDisease) :
    (evalArt143SicknessCas f).bearer = .notApplicableUnderArt143 ∧
    (evalArt143SicknessCas f).casRatePct = some 0 ∧
    (evalArt143SicknessCas f).rawSicknessBaseBani = some 0 ∧
    (evalArt143SicknessCas f).cappedCasBaseBani = some 0 ∧
    (evalArt143SicknessCas f).casDueExactBani = some 0 ∧
    (evalArt143SicknessCas f).withheldFromBenefitBani = some 0 ∧
    (evalArt143SicknessCas f).budgetBorneCasBani = some 0 := by
  rcases hc with h | h <;> simp [evalArt143SicknessCas, hu, h]

/-- Kernel-checked concrete vectors covering astra-3's counterexamples (June 2026 G = 9,192 lei, 5G = 45,960 lei),
    exact ceiling boundaries, shared-cap mixed-month halts, known-rate preservation on missing G, and rounding. -/
theorem art143_unemployment_examples :
    -- 1. Art. 143(1)-(3): 1,200.00 lei at Feb 2026 G = 8,620.00 lei (5G = 43,100.00 lei)
    let uBelow := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 120000, 0, some 862000, some false⟩
    -- 2. Strict June 2026 boundary (Law 44/2026 G = 9,192 lei -> 5G = 45,960 lei): 45,959.99 / 45,960 / 45,960.01
    let uPreCap := evalArt143UnemploymentCas ⟨.unemploymentAndCompensatory, some 4595999, 0, some 919200, some false⟩
    let uAtCap := evalArt143UnemploymentCas ⟨.unemploymentAndCompensatory, some 4596000, 0, some 919200, some false⟩
    let uOverCap := evalArt143UnemploymentCas ⟨.unemploymentAndCompensatory, some 4596001, 0, some 919200, some false⟩
    -- 3. Compensatory payment 50,000 lei at G = 9,192 -> capped at 45,960, CAS 11,490 borne by BAS, net 50,000
    let uComp := evalArt143UnemploymentCas ⟨.compensatoryPayment, some 5000000, 0, some 919200, some false⟩
    -- 4. Shared-cap mixed month at same place: 30,000 unemployment + 20,000 active sickness > 45,960 -> halts cleanly
    let uMixedOver := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 3000000, 2000000, some 919200, some false⟩
    -- 5. Shared-cap mixed month within cap: 30,000 unemployment + 10,000 active sickness <= 45,960 -> 7,500 budget CAS
    let uMixedOk := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 3000000, 1000000, some 919200, some false⟩
    -- 6. Missing G on 50,000 unemployment benefit: preserves 25% & budget bearer, ceilingApplied = none (NOT false!)
    let uNeedAvg := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 5000000, 0, none, some false⟩
    -- 7. Exact Rat precision and half-up rounding (1,001.99 / 1,002.00 / 1,002.01)
    let uFracDown := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 100199, 0, some 919200, some false⟩
    let uFracTie := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 100200, 0, some 919200, some false⟩
    let uFracUp := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 100201, 0, some 919200, some false⟩
    -- 8. Zero entitlement without G, zero G invalid, statutory departure, outside scope
    let uZero := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 0, 0, none, some false⟩
    let uBadAvg := evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 120000, 0, some 0, some false⟩
    let uDepart := evalArt143UnemploymentCas ⟨.compensatoryPayment, some 500000, 0, some 919200, some true⟩
    let uOutside := evalArt143UnemploymentCas ⟨.outsideArt136d, none, 0, none, none⟩
    uBelow.status = .calculated ∧ uBelow.ceilingApplied = some false ∧ uBelow.casRatePct = some 25 ∧
    uBelow.cappedCasBaseBani = some 120000 ∧ uBelow.casDueExactBani = some 30000 ∧
    uBelow.withheldFromBenefitBani = some 0 ∧ uBelow.netBenefitAfterCasBani = some 120000 ∧
    uPreCap.ceilingApplied = some false ∧ uPreCap.casDueExactBani = some (4595999 / 4) ∧
    uAtCap.ceilingApplied = some false ∧ uAtCap.cappedCasBaseBani = some 4596000 ∧ uAtCap.casDueExactBani = some 1149000 ∧
    uOverCap.ceilingApplied = some true ∧ uOverCap.cappedCasBaseBani = some 4596000 ∧ uOverCap.casDueExactBani = some 1149000 ∧
    uOverCap.netBenefitAfterCasBani = some 4596001 ∧
    uComp.status = .calculated ∧ uComp.cappedCasBaseBani = some 4596000 ∧ uComp.casDueExactBani = some 1149000 ∧
    uComp.netBenefitAfterCasBani = some 5000000 ∧
    uMixedOver.status = .sharedCeilingAllocationUnresolved ∧ uMixedOver.ceilingApplied = some true ∧
    uMixedOver.bearer = .unemploymentInsuranceBudget ∧ uMixedOver.casRatePct = some 25 ∧
    uMixedOver.casDueExactBani = none ∧
    uMixedOk.status = .calculated ∧ uMixedOk.ceilingApplied = some false ∧ uMixedOk.casDueExactBani = some 750000 ∧
    uNeedAvg.status = .needsAverageGrossSalary ∧ uNeedAvg.bearer = .unemploymentInsuranceBudget ∧
    uNeedAvg.casRatePct = some 25 ∧ uNeedAvg.ceilingApplied = none ∧
    uFracDown.casDueExactBani = some (100199 / 4) ∧ uFracDown.casDueRoundedBani = some 25000 ∧
    uFracTie.casDueExactBani = some 25050 ∧ uFracTie.casDueRoundedBani = some 25100 ∧
    uFracUp.casDueExactBani = some (100201 / 4) ∧ uFracUp.casDueRoundedBani = some 25100 ∧
    uZero.status = .calculated ∧ uZero.casDueExactBani = some 0 ∧
    uBadAvg.status = .invalidAverageGrossSalary ∧ uDepart.status = .separateLegalProvisionApplies ∧
    uDepart.casRatePct = none ∧ uOutside.status = .outsideArt136dScope ∧ uOutside.casRatePct = none := by
  decide +kernel

/-- Kernel-checked concrete vectors for Art. 143(4) & Art. 146(5)-(6) sickness allowances, including
    astra-3's exact 50,000 lei / G = 9,192 counterexample (raw 50,000, capped 45,960, withheld 11,490, net 38,510). -/
theorem art143_sickness_examples :
    -- 1. Ordinary sickness 2,400 lei at G = 9,192 (below 5G = 45,960) -> 600 withheld, 1,800 net
    let sBelow := evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, some 240000, 0, some 919200⟩
    -- 2. astra-3 counterexample: 50,000 lei at June 2026 G = 9,192 -> raw 50,000, capped 45,960, withheld 11,490, net 38,510!
    let sCapped := evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, some 5000000, 0, some 919200⟩
    -- 3. Strict June 2026 boundary: 45,960.00 (uncapped) vs 45,960.01 (capped at 45,960, withheld 11,490, net 34,470.01)
    let sAtCap := evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, some 4596000, 0, some 919200⟩
    let sOverCap := evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, some 4596001, 0, some 919200⟩
    -- 4. Shared-cap mixed month at same place: 20,000 sickness + 30,000 active unemployment > 45,960 -> halts cleanly
    let sMixedOver := evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, some 2000000, 3000000, some 919200⟩
    -- 5. Missing G or missing allowance preserves 25% & withheld bearer, ceilingApplied = none
    let sNeedAvg := evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, some 5000000, 0, none⟩
    let sNeedAmt := evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, none, 0, some 919200⟩
    -- 6. Unknown cause & non-unemployed: casRatePct = none (NOT 0%!)
    let sUnknown := evalArt143SicknessCas ⟨true, .unknownCause, some 240000, 0, some 919200⟩
    let sNotUnemp := evalArt143SicknessCas ⟨false, .unknownCause, none, 0, none⟩
    -- 7. Occupational exclusions: 0 base, 0 withheld, 0 budget cost, net = raw if supplied
    let sAccident := evalArt143SicknessCas ⟨true, .occupationalAccident, some 240000, 0, none⟩
    let sDisease := evalArt143SicknessCas ⟨true, .occupationalDisease, none, 0, none⟩
    sBelow.status = .calculated ∧ sBelow.ceilingApplied = some false ∧ sBelow.rawSicknessBaseBani = some 240000 ∧
    sBelow.cappedCasBaseBani = some 240000 ∧ sBelow.withheldFromBenefitBani = some 60000 ∧
    sBelow.budgetBorneCasBani = some 0 ∧ sBelow.netBenefitAfterCasBani = some 180000 ∧
    sCapped.status = .calculated ∧ sCapped.ceilingApplied = some true ∧ sCapped.ceilingBani = some 4596000 ∧
    sCapped.rawSicknessBaseBani = some 5000000 ∧ sCapped.cappedCasBaseBani = some 4596000 ∧
    sCapped.casDueExactBani = some 1149000 ∧ sCapped.withheldFromBenefitBani = some 1149000 ∧
    sCapped.budgetBorneCasBani = some 0 ∧ sCapped.netBenefitAfterCasBani = some 3851000 ∧
    sAtCap.ceilingApplied = some false ∧ sAtCap.withheldFromBenefitBani = some 1149000 ∧
    sAtCap.netBenefitAfterCasBani = some 3447000 ∧
    sOverCap.ceilingApplied = some true ∧ sOverCap.cappedCasBaseBani = some 4596000 ∧
    sOverCap.withheldFromBenefitBani = some 1149000 ∧ sOverCap.netBenefitAfterCasBani = some 3447001 ∧
    sMixedOver.status = .sharedCeilingAllocationUnresolved ∧ sMixedOver.ceilingApplied = some true ∧
    sMixedOver.bearer = .withheldFromSicknessBenefit ∧ sMixedOver.casRatePct = some 25 ∧
    sMixedOver.withheldFromBenefitBani = none ∧
    sNeedAvg.status = .needsAverageGrossSalary ∧ sNeedAvg.bearer = .withheldFromSicknessBenefit ∧
    sNeedAvg.casRatePct = some 25 ∧ sNeedAvg.ceilingApplied = none ∧
    sNeedAmt.status = .needsSicknessBenefitAmount ∧ sNeedAmt.bearer = .withheldFromSicknessBenefit ∧
    sNeedAmt.casRatePct = some 25 ∧ sNeedAmt.ceilingApplied = none ∧
    sUnknown.status = .needsLeaveCause ∧ sUnknown.casRatePct = none ∧ sUnknown.ceilingApplied = none ∧
    sNotUnemp.status = .outsideScopeNotUnemployed ∧ sNotUnemp.casRatePct = none ∧
    sAccident.status = .excludedOccupationalAccident ∧ sAccident.withheldFromBenefitBani = some 0 ∧
    sAccident.netBenefitAfterCasBani = some 240000 ∧
    sDisease.status = .excludedOccupationalDisease ∧ sDisease.netBenefitAfterCasBani = none := by
  decide +kernel

theorem art143_missing_facts_examples :
    (evalArt143UnemploymentCas ⟨.unemploymentBenefit, none, 0, none, none⟩).missingFacts =
      [.inputFact "f_monthly_entitlement_lei" [], .inputFact "f_avg_gross_salary_lei" [],
       .inputFact "f_statutory_departure" []] ∧
    (evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 0, 0, none, none⟩).missingFacts =
      [.inputFact "f_statutory_departure" []] ∧
    (evalArt143UnemploymentCas ⟨.unemploymentBenefit, some 500000, 0, none, some false⟩).missingFacts =
      [.inputFact "f_avg_gross_salary_lei" []] ∧
    (evalArt143UnemploymentCas ⟨.outsideArt136d, none, 0, none, none⟩).missingFacts = [] ∧
    (evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, none, 0, none⟩).missingFacts =
      [.inputFact "f_sickness_benefit_lei" [], .inputFact "f_avg_gross_salary_lei" []] ∧
    (evalArt143SicknessCas ⟨true, .ordinarySicknessOrMaternity, some 500000, 0, none⟩).missingFacts =
      [.inputFact "f_avg_gross_salary_lei" []] ∧
    (evalArt143SicknessCas ⟨true, .unknownCause, none, 0, none⟩).missingFacts = [] := by
  decide +kernel

end RoFiscal.Articles.Art143
