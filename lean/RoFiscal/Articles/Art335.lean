-- ABOUTME: Classifies harmonized excise scope, statutory product groups, and state-budget collection under Art. 335.
-- ABOUTME: Separates Title VIII Chapter I harmonized excises from Chapter II non-harmonized excises and missing evidence.

import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve

namespace RoFiscal.Articles.Art335

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

Pins the active 10 Dec 2026 Fiscal Code (Legea 227/2015) text digests for Art. 335(1) and Art. 335(2)
directly against `RoFiscal.Generated.CF.T09.tree` inside the Lean kernel.
-/

private def art335Cites : List Cite := [
  { art := 33500, para := 100, textSha := 0x8ae572cebefac6f4a48d3b60af0aeb44d6c0b7c5aa0783e7cef5ad342f5dc1da }, -- Art. 335(1)
  { art := 33500, para := 200, textSha := 0x68375d929df560afad41731009315ae53707a561473e6a7b554606fe5eb0e8ea }  -- Art. 335(2)
]

theorem art335_cites_fresh :
    art335Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art335_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 33500, para := 200, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Domain Types for Art. 335 Scope & Classification
-/

/-- Statutory product category established under Title VIII Chapter I Sections 4–7 (Arts. 349–358),
    Title VIII Chapter II non-harmonized excises (Art. 439), or outside Title VIII excises.
    Underlying CN tariff code, ABV/pressure, tobacco roll, or fuel-use verification remains
    governed by the referenced Section 4–7 articles. -/
inductive Art335Product where
  | beer
  | wines
  | otherFermentedBeverages
  | intermediateProducts
  | ethylAlcohol
  | cigarettes
  | cigarsAndCigarillos
  | smokingTobacco
  | energyProducts
  | naturalGas
  | coalCokeLignite
  | electricity
  | nonHarmonizedExciseProduct
  | otherNonExcisable
deriving DecidableEq, Repr

/-- Top-level Art. 335 harmonized excise scope outcome. -/
inductive Art335ScopeStatus where
  | inHarmonizedScope
  | nonHarmonizedChapterII
  | outsideExciseScope
  | needsProductClassification
deriving DecidableEq, Repr

/-- The three harmonized excise product groups enumerated by Art. 335(2) lit. a), b), and c). -/
inductive Art335HarmonizedGroup where
  | alcoholAndBeverages
  | manufacturedTobacco
  | energyProductsAndElectricity
deriving DecidableEq, Repr

/-- Title VIII section or chapter governing the product's statutory definition. -/
inductive Art335GoverningSection where
  | section4Alcohol
  | section5Tobacco
  | section6EnergyProducts
  | section7Electricity
  | chapterIINonHarmonized
deriving DecidableEq, Repr

/-- Tax nature defined by Art. 335(2): special taxes levied directly or indirectly on consumption. -/
inductive Art335TaxNature where
  | specialConsumptionTaxDirectOrIndirect
deriving DecidableEq, Repr

/-- Budget destination designated by Art. 335(1) for harmonized excises. -/
inductive Art335BudgetDestination where
  | stateBudget
deriving DecidableEq, Repr

/-- Collection regime designated by Art. 335(1) ("prezentul capitol" — Title VIII Chapter I),
    distinguished from Chapter II non-harmonized excises (Art. 439) and non-excisable items. -/
inductive Art335CollectionRegime where
  | titleVIIIChapterI
  | separateChapterIIArt439
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Structured Art. 335(1)–(2) scope, product-group, section, and state-budget collection decision. -/
structure Art335ScopeResult where
  status : Art335ScopeStatus
  harmonizedGroup : Option Art335HarmonizedGroup
  governingSection : Option Art335GoverningSection
  taxNature : Option Art335TaxNature
  budgetDestination : Option Art335BudgetDestination
  collectionRegime : Art335CollectionRegime
  isArt335Para2LitA : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-!
## 3. Executable Art. 335 Scope, Group & Budget Collection Classifier
-/

private def harmonizedResult
    (grp : Art335HarmonizedGroup)
    (sec : Art335GoverningSection)
    (isLitA : Bool) : Art335ScopeResult :=
  { status := .inHarmonizedScope
    harmonizedGroup := some grp
    governingSection := some sec
    taxNature := some .specialConsumptionTaxDirectOrIndirect
    budgetDestination := some .stateBudget
    collectionRegime := .titleVIIIChapterI
    isArt335Para2LitA := some isLitA
    missingFacts := [] }

/-- Evaluates Fiscal Code Art. 335(1) and Art. 335(2) for an optional product classification.
    - Section 4 products (Arts. 349–353) fall under Art. 335(2)(a), state budget, Chapter I.
    - Section 5 products (Art. 354) fall under Art. 335(2)(b), state budget, Chapter I.
    - Section 6 energy products (Arts. 355–357) and Section 7 electricity (Art. 358) fall under
      Art. 335(2)(c), state budget, Chapter I.
    - Chapter II non-harmonized excisable products (Art. 439) and other non-excisable goods/services
      are outside Art. 335 harmonized scope.
    - Omitted product classification (`none`) stays unresolved instead of defaulting. -/
def evalArt335Scope (product : Option Art335Product) : Art335ScopeResult :=
  match product with
  | none =>
      { status := .needsProductClassification
        harmonizedGroup := none
        governingSection := none
        taxNature := none
        budgetDestination := none
        collectionRegime := .unresolved
        isArt335Para2LitA := none
        missingFacts := [.inputFact "product" []] }
  | some .beer
  | some .wines
  | some .otherFermentedBeverages
  | some .intermediateProducts
  | some .ethylAlcohol =>
      harmonizedResult .alcoholAndBeverages .section4Alcohol true
  | some .cigarettes
  | some .cigarsAndCigarillos
  | some .smokingTobacco =>
      harmonizedResult .manufacturedTobacco .section5Tobacco false
  | some .energyProducts
  | some .naturalGas
  | some .coalCokeLignite =>
      harmonizedResult .energyProductsAndElectricity .section6EnergyProducts false
  | some .electricity =>
      harmonizedResult .energyProductsAndElectricity .section7Electricity false
  | some .nonHarmonizedExciseProduct =>
      { status := .nonHarmonizedChapterII
        harmonizedGroup := none
        governingSection := some .chapterIINonHarmonized
        taxNature := none
        budgetDestination := none
        collectionRegime := .separateChapterIIArt439
        isArt335Para2LitA := some false
        missingFacts := [] }
  | some .otherNonExcisable =>
      { status := .outsideExciseScope
        harmonizedGroup := none
        governingSection := none
        taxNature := none
        budgetDestination := none
        collectionRegime := .notApplicable
        isArt335Para2LitA := some false
        missingFacts := [] }

/-!
## 4. Kernel-Checked Invariants & Statutory Boundary Proofs
-/

/-- Missing product evidence never defaults into or out of harmonized excise scope. -/
theorem missing_product_is_unresolved :
    evalArt335Scope none =
      { status := .needsProductClassification
        harmonizedGroup := none
        governingSection := none
        taxNature := none
        budgetDestination := none
        collectionRegime := .unresolved
        isArt335Para2LitA := none
        missingFacts := [.inputFact "product" []] } := by
  decide +kernel

/-- Art. 335(1) equivalence: a product is in harmonized excise scope iff Art. 335(1) designates
    state-budget revenue collected under Title VIII Chapter I. -/
theorem harmonized_scope_iff_state_budget_and_chapter_i (p : Option Art335Product) :
    (evalArt335Scope p).status = .inHarmonizedScope ↔
      (evalArt335Scope p).budgetDestination = some .stateBudget ∧
      (evalArt335Scope p).collectionRegime = .titleVIIIChapterI := by
  cases p with
  | none => simp [evalArt335Scope]
  | some prod => cases prod <;> simp [evalArt335Scope, harmonizedResult]

/-- Every harmonized excisable product receives an Art. 335(2) group, Section 4–7 pointer, and
    direct-or-indirect special consumption tax nature. -/
theorem harmonized_scope_implies_tax_nature_and_group (p : Option Art335Product)
    (h : (evalArt335Scope p).status = .inHarmonizedScope) :
    (evalArt335Scope p).taxNature = some .specialConsumptionTaxDirectOrIndirect ∧
    (evalArt335Scope p).harmonizedGroup.isSome = true ∧
    (evalArt335Scope p).governingSection.isSome = true := by
  cases p with
  | none => simp [evalArt335Scope] at h
  | some prod => cases prod <;> simp [evalArt335Scope, harmonizedResult] at h ⊢

/-- Art. 335(2)(a) aligns exactly with Section 4 (Arts. 349–353) and the cross-reference flag used by
    Arts. 349(7), 350(7), 351(12), 353(9) and Art. 397(1). -/
theorem letter_a_iff_section4_and_flag (p : Option Art335Product) :
    (evalArt335Scope p).harmonizedGroup = some .alcoholAndBeverages ↔
      (evalArt335Scope p).governingSection = some .section4Alcohol ∧
      (evalArt335Scope p).isArt335Para2LitA = some true := by
  cases p with
  | none => simp [evalArt335Scope]
  | some prod => cases prod <;> simp [evalArt335Scope, harmonizedResult]

/-- Art. 335(2)(b) aligns exactly with Section 5 manufactured tobacco (Art. 354). -/
theorem letter_b_iff_section5 (p : Option Art335Product) :
    (evalArt335Scope p).harmonizedGroup = some .manufacturedTobacco ↔
      (evalArt335Scope p).governingSection = some .section5Tobacco := by
  cases p with
  | none => simp [evalArt335Scope]
  | some prod => cases prod <;> simp [evalArt335Scope, harmonizedResult]

/-- Art. 335(2)(c) covers exactly Section 6 energy products (Arts. 355–357) and Section 7 electricity (Art. 358). -/
theorem letter_c_iff_section6_or_section7 (p : Option Art335Product) :
    (evalArt335Scope p).harmonizedGroup = some .energyProductsAndElectricity ↔
      (evalArt335Scope p).governingSection = some .section6EnergyProducts ∨
      (evalArt335Scope p).governingSection = some .section7Electricity := by
  cases p with
  | none => simp [evalArt335Scope]
  | some prod => cases prod <;> simp [evalArt335Scope, harmonizedResult]

/-- Chapter II non-harmonized excisable products (Art. 439) and other non-excisable goods never enter
    Art. 335 harmonized scope or Art. 335(1) Chapter I collection. -/
theorem excluded_products_never_in_harmonized_scope :
    (evalArt335Scope (some .nonHarmonizedExciseProduct)).status = .nonHarmonizedChapterII ∧
    (evalArt335Scope (some .nonHarmonizedExciseProduct)).collectionRegime = .separateChapterIIArt439 ∧
    (evalArt335Scope (some .nonHarmonizedExciseProduct)).budgetDestination = none ∧
    (evalArt335Scope (some .nonHarmonizedExciseProduct)).harmonizedGroup = none ∧
    (evalArt335Scope (some .nonHarmonizedExciseProduct)).isArt335Para2LitA = some false ∧
    (evalArt335Scope (some .otherNonExcisable)).status = .outsideExciseScope ∧
    (evalArt335Scope (some .otherNonExcisable)).collectionRegime = .notApplicable ∧
    (evalArt335Scope (some .otherNonExcisable)).budgetDestination = none ∧
    (evalArt335Scope (some .otherNonExcisable)).harmonizedGroup = none ∧
    (evalArt335Scope (some .otherNonExcisable)).isArt335Para2LitA = some false := by
  decide +kernel

/-- Concrete boundary witnesses across all four Title VIII Chapter I sections (4, 5, 6, 7). -/
theorem section_witnesses_verified :
    (evalArt335Scope (some .beer)).harmonizedGroup = some .alcoholAndBeverages ∧
    (evalArt335Scope (some .beer)).governingSection = some .section4Alcohol ∧
    (evalArt335Scope (some .cigarettes)).harmonizedGroup = some .manufacturedTobacco ∧
    (evalArt335Scope (some .cigarettes)).governingSection = some .section5Tobacco ∧
    (evalArt335Scope (some .naturalGas)).harmonizedGroup = some .energyProductsAndElectricity ∧
    (evalArt335Scope (some .naturalGas)).governingSection = some .section6EnergyProducts ∧
    (evalArt335Scope (some .electricity)).harmonizedGroup = some .energyProductsAndElectricity ∧
    (evalArt335Scope (some .electricity)).governingSection = some .section7Electricity := by
  decide +kernel

end RoFiscal.Articles.Art335
