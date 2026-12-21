-- ABOUTME: Kernel-verified Gold evaluators for Legea 227/2015 Article 32 (Titlul II - Domestic Reorganizations: mergers, divisions, asset transfers, share exchanges).
-- ABOUTME: Covers (1)-(7), HG 1/2016 pct. 34 independent branch, share-basis allocation (6)(b)-(d), Art. 32(5) open question, Art. 32(6)(f) protection, and Art. 31 / HG pct. 33(4) loss continuity.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02

namespace RoFiscal.Articles.Art32

open RoFiscal.Core
open RoFiscal.Corpus

/-! ## 1. Provenance Pinning for All 7 Active Paragraphs of Article 32 -/

private def art32_cites : List Cite := [
  { art := 3200, para := 100, textSha := 0x2ff4ee4e8aba3f3ff0567195c229b49668c70b5069b58b14c3f5740dfec34786 }, -- Art. 32(1)
  { art := 3200, para := 200, textSha := 0xf669d96cb9a2c20a38b2672c7b2e63e4bc1f248fe5ee4bd291005072aa39ce76 }, -- Art. 32(2)
  { art := 3200, para := 300, textSha := 0x733bc66d3527e06faadab246746d1153ef15546d8c65373fadde34d1070649fc }, -- Art. 32(3)
  { art := 3200, para := 400, textSha := 0xd8ccc8aae36c7f84d8fa389352e6ccc783e02bb652c11348f1d5b51f1e7620ac }, -- Art. 32(4)
  { art := 3200, para := 500, textSha := 0xb9e98d62e0093cc6dc80ee6604e5ac94f51d20e327f91ae1b946052cb1bf5e9a }, -- Art. 32(5)
  { art := 3200, para := 600, textSha := 0x0b3440f78fdccb2622520d9d0a54b58a65eaf758affb945d5bb4e41275966cfc }, -- Art. 32(6)
  { art := 3200, para := 700, textSha := 0x1fb100b370e900f1dfafc514228519b767dfd3e607498f7f3d8c839278030649 }  -- Art. 32(7)
]

private def citeMatchesT02 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T02.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem art32_cites_fresh :
    art32_cites.all citeMatchesT02 = true := by
  decide +kernel

/-! ## Shared Helpers -/

/-- Exact `Art. 32(1)` 10% cash-boot ceiling against issued nominal value (or equivalent
    accounting par value only when nominal value is absent): `0 ≤ cash` and either `cash = 0`
    or `0 < nominal ∧ 10 * cash ≤ nominal`. Negative inputs are rejected separately. -/
private def withinCashBoot32 (cash nominal : Rat) : Bool :=
  decide (0 ≤ cash ∧ 0 ≤ nominal) &&
  (decide (cash = 0) || decide (0 < nominal ∧ 10 * cash ≤ nominal))

private def credibleYear32 (y : Nat) : Bool :=
  decide (2000 ≤ y ∧ y ≤ 2100)

private def validMonth32 (m : Nat) : Bool :=
  decide (1 ≤ m ∧ m ≤ 12)

/-! ## 2. Definitions, Party Roles & Independent Business Branch Test (`Art. 32(2)` & `HG 1/2016 Titlul II pct. 34`) -/

inductive Art32OperationKind where
  | mergerByAbsorptionArt32s1a1
  | mergerByNewCompanyArt32s1a2
  | mergerUpstreamSoleOwnerArt32s1a3
  | totalDivisionArt32s1b
  | partialDivisionArt32s1c
  | transferOfAssetsArt32s1d
  | shareExchangeArt32s1e
deriving DecidableEq, Repr

inductive Art32PartyRolePair where
  | transferorAndBeneficiaryArt32s2a_b
  | acquiredAndAcquiringArt32s2c_d
deriving DecidableEq, Repr

inductive Art32BranchStatus where
  | qualifiesAsIndependentBranch
  | qualifiesWholeBusinessAssetTransferArt32s1d
  | qualifiesWholePatrimonyTransferArt32s2e
  | failsNotDistinctOrgStructure
  | failsNotIndependentlyFunctioning
  | failsNotActivelyOperatingAtControllingDate
  | excludedContainsOtherBranchElements
  | excludedContainsPatrimonialManagementElements
  | excludedIsolatedAssetsOrLiabilities
  | failsTransferredElementsNotInBeneficiaryTaxBase
  | notApplicableToShareExchange
  | needsEvidence
deriving DecidableEq, Repr

structure Art32BranchAndDefinitionsFacts where
  operationKind : Art32OperationKind
  -- Art. 32(1)(d) whole-business transfer (totalitatea activitatii) needs no separate division:
  transfersWholeBusinessActivity : Option Bool
  -- HG 1/2016 Titlul II pct. 34(a)(i)-(iii) cumulative positive criteria (at transferor):
  distinctOrganizationalStructure : Option Bool
  functionsAsIndependentWhole : Option Bool
  -- HG pct. 34(a)(iii): effective date of reorganization if different from approval date; else approval date:
  activelyOperatingAtControllingDate : Option Bool
  -- HG 1/2016 Titlul II pct. 34(b)(i)-(iii) exclusions:
  includesOtherBranchElements : Option Bool
  includesPatrimonialManagementElements : Option Bool
  consistsOfIsolatedAssetsOrLiabilities : Option Bool
  -- Art. 32(2)(e) tax-base contribution applies ONLY to mergers, total divisions, and partial divisions:
  contributesToBeneficiaryTaxBase : Option Bool
deriving DecidableEq, Repr

structure Art32BranchAndDefinitionsResult where
  status : Art32BranchStatus
  statutoryPartyRoles : Art32PartyRolePair
  qualifiesIndependentBranch : Option Bool
  qualifiesTransferredElementsArt32s2e : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 32(2) lit. a)-g)` and `HG 1/2016 Titlul II pct. 34`:
    - Separates `Art. 32(2)(e)` (which statutorily lists mergers, total divisions, and partial
      divisions only) from standalone `Art. 32(1)(d)` asset transfers (where `qualifiesTransferredElementsArt32s2e`
      remains `none` and `contributesToBeneficiaryTaxBase` is neither certified nor demanded).
    - Allows whole-business `Art. 32(1)(d)` transfers (`transfersWholeBusinessActivity = some true`)
      without demanding proof of a separate division inside the company.
    - Evaluates all 3 positive `HG pct. 34(a)` criteria (on the controlling date under `(a)(iii)`)
      and all 3 `HG pct. 34(b)` exclusions for branch-based partial divisions and asset transfers. -/
def evalArt32BranchAndDefinitions (f : Art32BranchAndDefinitionsFacts) :
    Art32BranchAndDefinitionsResult :=
  match f.operationKind with
  | .shareExchangeArt32s1e =>
      ⟨.notApplicableToShareExchange, .acquiredAndAcquiringArt32s2c_d, none, none, []⟩
  | .mergerByAbsorptionArt32s1a1 | .mergerByNewCompanyArt32s1a2
  | .mergerUpstreamSoleOwnerArt32s1a3 | .totalDivisionArt32s1b =>
      let roles := Art32PartyRolePair.transferorAndBeneficiaryArt32s2a_b
      match f.contributesToBeneficiaryTaxBase with
      | none =>
          ⟨.needsEvidence, roles, none, none, [.inputFact "f_contributes_to_beneficiary_tax_base" []]⟩
      | some false => ⟨.failsTransferredElementsNotInBeneficiaryTaxBase, roles, none, some false, []⟩
      | some true => ⟨.qualifiesWholePatrimonyTransferArt32s2e, roles, none, some true, []⟩
  | .partialDivisionArt32s1c =>
      let roles := Art32PartyRolePair.transferorAndBeneficiaryArt32s2a_b
      if f.includesOtherBranchElements == some true then
        ⟨.excludedContainsOtherBranchElements, roles, some false, f.contributesToBeneficiaryTaxBase, []⟩
      else if f.includesPatrimonialManagementElements == some true then
        ⟨.excludedContainsPatrimonialManagementElements, roles, some false, f.contributesToBeneficiaryTaxBase, []⟩
      else if f.consistsOfIsolatedAssetsOrLiabilities == some true then
        ⟨.excludedIsolatedAssetsOrLiabilities, roles, some false, f.contributesToBeneficiaryTaxBase, []⟩
      else if f.distinctOrganizationalStructure == some false then
        ⟨.failsNotDistinctOrgStructure, roles, some false, f.contributesToBeneficiaryTaxBase, []⟩
      else if f.functionsAsIndependentWhole == some false then
        ⟨.failsNotIndependentlyFunctioning, roles, some false, f.contributesToBeneficiaryTaxBase, []⟩
      else if f.activelyOperatingAtControllingDate == some false then
        ⟨.failsNotActivelyOperatingAtControllingDate, roles, some false, f.contributesToBeneficiaryTaxBase, []⟩
      else if f.distinctOrganizationalStructure == none ||
              f.functionsAsIndependentWhole == none ||
              f.activelyOperatingAtControllingDate == none ||
              f.includesOtherBranchElements == none ||
              f.includesPatrimonialManagementElements == none ||
              f.consistsOfIsolatedAssetsOrLiabilities == none then
        let missing : List FactKey :=
          (if f.distinctOrganizationalStructure.isNone then [.inputFact "f_distinct_organizational_structure" []] else []) ++
          (if f.functionsAsIndependentWhole.isNone then [.inputFact "f_functions_as_independent_whole" []] else []) ++
          (if f.activelyOperatingAtControllingDate.isNone then [.inputFact "f_actively_operating_at_controlling_date" []] else []) ++
          (if f.includesOtherBranchElements.isNone then [.inputFact "f_includes_other_branch_elements" []] else []) ++
          (if f.includesPatrimonialManagementElements.isNone then [.inputFact "f_includes_patrimonial_management_elements" []] else []) ++
          (if f.consistsOfIsolatedAssetsOrLiabilities.isNone then [.inputFact "f_consists_of_isolated_assets_or_liabilities" []] else []) ++
          (if f.contributesToBeneficiaryTaxBase.isNone then [.inputFact "f_contributes_to_beneficiary_tax_base" []] else [])
        ⟨.needsEvidence, roles, none, f.contributesToBeneficiaryTaxBase, missing⟩
      else
        match f.contributesToBeneficiaryTaxBase with
        | none =>
            ⟨.needsEvidence, roles, some true, none, [.inputFact "f_contributes_to_beneficiary_tax_base" []]⟩
        | some false => ⟨.failsTransferredElementsNotInBeneficiaryTaxBase, roles, some true, some false, []⟩
        | some true => ⟨.qualifiesAsIndependentBranch, roles, some true, some true, []⟩
  | .transferOfAssetsArt32s1d =>
      let roles := Art32PartyRolePair.transferorAndBeneficiaryArt32s2a_b
      -- Art. 32(2)(e) does not list (1)(d); always keep qualifiesTransferredElementsArt32s2e = none.
      if f.transfersWholeBusinessActivity == some true then
        ⟨.qualifiesWholeBusinessAssetTransferArt32s1d, roles, none, none, []⟩
      else if f.includesOtherBranchElements == some true then
        ⟨.excludedContainsOtherBranchElements, roles, some false, none, []⟩
      else if f.includesPatrimonialManagementElements == some true then
        ⟨.excludedContainsPatrimonialManagementElements, roles, some false, none, []⟩
      else if f.consistsOfIsolatedAssetsOrLiabilities == some true then
        ⟨.excludedIsolatedAssetsOrLiabilities, roles, some false, none, []⟩
      else if f.distinctOrganizationalStructure == some false then
        ⟨.failsNotDistinctOrgStructure, roles, some false, none, []⟩
      else if f.functionsAsIndependentWhole == some false then
        ⟨.failsNotIndependentlyFunctioning, roles, some false, none, []⟩
      else if f.activelyOperatingAtControllingDate == some false then
        ⟨.failsNotActivelyOperatingAtControllingDate, roles, some false, none, []⟩
      else if f.distinctOrganizationalStructure == some true &&
              f.functionsAsIndependentWhole == some true &&
              f.activelyOperatingAtControllingDate == some true &&
              f.includesOtherBranchElements == some false &&
              f.includesPatrimonialManagementElements == some false &&
              f.consistsOfIsolatedAssetsOrLiabilities == some false then
        ⟨.qualifiesAsIndependentBranch, roles, some true, none, []⟩
      else
        let missing : List FactKey :=
          (if f.transfersWholeBusinessActivity.isNone then [.inputFact "f_transfers_whole_business_activity" []] else []) ++
          (if f.distinctOrganizationalStructure.isNone then [.inputFact "f_distinct_organizational_structure" []] else []) ++
          (if f.functionsAsIndependentWhole.isNone then [.inputFact "f_functions_as_independent_whole" []] else []) ++
          (if f.activelyOperatingAtControllingDate.isNone then [.inputFact "f_actively_operating_at_controlling_date" []] else []) ++
          (if f.includesOtherBranchElements.isNone then [.inputFact "f_includes_other_branch_elements" []] else []) ++
          (if f.includesPatrimonialManagementElements.isNone then [.inputFact "f_includes_patrimonial_management_elements" []] else []) ++
          (if f.consistsOfIsolatedAssetsOrLiabilities.isNone then [.inputFact "f_consists_of_isolated_assets_or_liabilities" []] else [])
        ⟨.needsEvidence, roles, none, none, missing⟩

/-! ## 3. Domestic Asset/Liability Transfer Neutrality (`Art. 32(1)(a)-(d)`, `(2)(e)`, `(3)`, `(6)(a),(e)`, `(7)`) -/

inductive Art32AssetDealKind where
  | mergerByAbsorption
  | mergerByNewCompany
  | mergerUpstreamSoleOwner
  | totalDivision
  | partialDivision
  | transferOfAssets
deriving DecidableEq, Repr

/-- Explicit corporate dissolution / survival status of the transferor (`Art. 32(1)(a)-(d)`):
    a false "dissolved without liquidation" flag alone never establishes survival, because a
    liquidation dissolution fails both dissolving and non-dissolving reorganization paths. -/
inductive Art32DissolutionStatus where
  | dissolvedWithoutLiquidation
  | survivesWithoutDissolution
  | dissolvedWithLiquidation
  | unknown
deriving DecidableEq, Repr

inductive Art32AssetNeutralityStatus where
  | neutralNonTaxableTransfer
  | outsideArt32NotDomesticCheckArt33
  | ineligibleCashBootExceeds10PctLimit
  | ineligibleAssetTransferCashBootForbidden
  | ineligibleStructuralDealConditionFailed
  | ineligibleElementsNotInBeneficiaryTaxBase
  | ineligibleNoTaxValueOrDepreciationContinuity
  | excludedFraudOrTaxEvasionArt32s7
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art32AssetTransferFacts where
  dealKind : Art32AssetDealKind
  allRomanianLegalPersons : Option Bool
  transferorDissolutionStatus : Art32DissolutionStatus
  participatingCompanyCount : Option Nat      -- Merging count for a)2 (>=2), beneficiary count for b) (>=2)
  parentHoldsAllCapital : Option Bool         -- Required true for a)3
  transfersWholeBusinessActivity : Option Bool -- Sufficient for d) without proving a separate division
  transfersIndependentBranch : Option Bool    -- Required true for c), or for d) if not whole business
  retainsAtLeastOneBranch : Option Bool       -- Required true for c)
  cashBootLei : Rat
  issuedNominalOrParValueLei : Rat            -- Nominal value, or equivalent book par ONLY when nominal is absent
  contributesToBeneficiaryTaxBase : Option Bool -- Art. 32(2)(e) applies to mergers and divisions only
  continuesTaxValuesAndDepreciation : Option Bool
  isFraudOrTaxEvasionArt32s7 : Option Bool
  marketValueLei : Rat
  fiscalValueLei : Rat
deriving DecidableEq, Repr

structure Art32AssetTransferResult where
  status : Art32AssetNeutralityStatus
  isTaxNeutral : Option Bool
  builtInGainOrLossLei : Option Rat
  immediateTaxableGainLei : Option Rat
  beneficiaryFiscalValueLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 32(1) lit. a)-d)`, `(2)(e)`, `(3)`, `(6)(a),(e)`, and `(7)`:
    - Computes the arithmetic `builtInGainOrLossLei = market - fiscal`, and certifies
      `immediateTaxableGainLei = some 0` and `beneficiaryFiscalValueLei = some fiscal` ONLY when
      domestic `Art. 32` neutrality is established.
    - When `allRomanianLegalPersons = some false`, returns `.outsideArt32NotDomesticCheckArt33`
      with `isTaxNeutral/immediateTaxableGainLei/beneficiaryFiscalValueLei = none` (directing EU
      cross-border deals to `Art. 33` rather than inferring taxability or step-up basis).
    - When domestic `Art. 32` fails (including `Art. 32(7)` fraud), returns `isTaxNeutral = some false`
      with `immediateTaxableGainLei = none` and `beneficiaryFiscalValueLei = none`, because failure
      of `Art. 32` does not independently establish ordinary Title II taxable profit or market basis.
    - Does not require `Art. 32(2)(e)` tax-base contribution for standalone `(1)(d)` asset transfers. -/
def evalArt32AssetTransferNeutrality (f : Art32AssetTransferFacts) :
    Art32AssetTransferResult :=
  if f.cashBootLei < 0 || f.issuedNominalOrParValueLei < 0 ||
     f.marketValueLei < 0 || f.fiscalValueLei < 0 then
    ⟨.invalidInput, none, none, none, none, []⟩
  else
    let signedDiff := f.marketValueLei - f.fiscalValueLei
    let ineligibleRes (st : Art32AssetNeutralityStatus) : Art32AssetTransferResult :=
      ⟨st, some false, some signedDiff, none, none, []⟩
    if f.allRomanianLegalPersons == some false then
      ⟨.outsideArt32NotDomesticCheckArt33, none, some signedDiff, none, none, []⟩
    else if f.allRomanianLegalPersons == none then
      ⟨.needsEvidence, none, some signedDiff, none, none, [.inputFact "f_all_romanian_legal_persons" []]⟩
    else if f.isFraudOrTaxEvasionArt32s7 == some true then
      ineligibleRes .excludedFraudOrTaxEvasionArt32s7
    else
      let structCheck : Option (Option Art32AssetNeutralityStatus) :=
        match f.dealKind with
        | .mergerByAbsorption =>
            if !withinCashBoot32 f.cashBootLei f.issuedNominalOrParValueLei then
              some (some .ineligibleCashBootExceeds10PctLimit)
            else match f.transferorDissolutionStatus with
              | .unknown => none
              | .dissolvedWithoutLiquidation => some none
              | .survivesWithoutDissolution | .dissolvedWithLiquidation =>
                  some (some .ineligibleStructuralDealConditionFailed)
        | .mergerByNewCompany =>
            if !withinCashBoot32 f.cashBootLei f.issuedNominalOrParValueLei then
              some (some .ineligibleCashBootExceeds10PctLimit)
            else match f.participatingCompanyCount, f.transferorDissolutionStatus with
              | some n, _ =>
                  if n < 2 then some (some .ineligibleStructuralDealConditionFailed)
                  else match f.transferorDissolutionStatus with
                    | .unknown => none
                    | .dissolvedWithoutLiquidation => some none
                    | .survivesWithoutDissolution | .dissolvedWithLiquidation =>
                        some (some .ineligibleStructuralDealConditionFailed)
              | none, .survivesWithoutDissolution | none, .dissolvedWithLiquidation =>
                  some (some .ineligibleStructuralDealConditionFailed)
              | none, _ => none
        | .mergerUpstreamSoleOwner =>
            if f.cashBootLei ≠ 0 then
              some (some .ineligibleStructuralDealConditionFailed)
            else match f.transferorDissolutionStatus, f.parentHoldsAllCapital with
              | .survivesWithoutDissolution, _ | .dissolvedWithLiquidation, _ | _, some false =>
                  some (some .ineligibleStructuralDealConditionFailed)
              | .dissolvedWithoutLiquidation, some true => some none
              | _, _ => none
        | .totalDivision =>
            if !withinCashBoot32 f.cashBootLei f.issuedNominalOrParValueLei then
              some (some .ineligibleCashBootExceeds10PctLimit)
            else match f.participatingCompanyCount, f.transferorDissolutionStatus with
              | some n, _ =>
                  if n < 2 then some (some .ineligibleStructuralDealConditionFailed)
                  else match f.transferorDissolutionStatus with
                    | .unknown => none
                    | .dissolvedWithoutLiquidation => some none
                    | .survivesWithoutDissolution | .dissolvedWithLiquidation =>
                        some (some .ineligibleStructuralDealConditionFailed)
              | none, .survivesWithoutDissolution | none, .dissolvedWithLiquidation =>
                  some (some .ineligibleStructuralDealConditionFailed)
              | none, _ => none
        | .partialDivision =>
            if !withinCashBoot32 f.cashBootLei f.issuedNominalOrParValueLei then
              some (some .ineligibleCashBootExceeds10PctLimit)
            else match f.transferorDissolutionStatus, f.transfersIndependentBranch, f.retainsAtLeastOneBranch with
              | .dissolvedWithoutLiquidation, _, _ | .dissolvedWithLiquidation, _, _
              | _, some false, _ | _, _, some false =>
                  some (some .ineligibleStructuralDealConditionFailed)
              | .survivesWithoutDissolution, some true, some true => some none
              | _, _, _ => none
        | .transferOfAssets =>
            if f.cashBootLei ≠ 0 then
              some (some .ineligibleAssetTransferCashBootForbidden)
            else match f.transferorDissolutionStatus with
              | .dissolvedWithoutLiquidation | .dissolvedWithLiquidation =>
                  some (some .ineligibleStructuralDealConditionFailed)
              | .unknown =>
                  if f.transfersWholeBusinessActivity == some false && f.transfersIndependentBranch == some false then
                    some (some .ineligibleStructuralDealConditionFailed)
                  else none
              | .survivesWithoutDissolution =>
                  if f.transfersWholeBusinessActivity == some true || f.transfersIndependentBranch == some true then
                    some none
                  else if f.transfersWholeBusinessActivity == some false && f.transfersIndependentBranch == some false then
                    some (some .ineligibleStructuralDealConditionFailed)
                  else none
      match structCheck with
      | some (some failSt) => ineligibleRes failSt
      | none =>
          let missing : List FactKey :=
            (match f.dealKind with
             | .mergerByNewCompany | .totalDivision =>
                 if f.participatingCompanyCount.isNone then [.inputFact "f_participating_company_count" []] else []
             | .mergerUpstreamSoleOwner =>
                 if f.parentHoldsAllCapital.isNone then [.inputFact "f_parent_holds_all_capital" []] else []
             | .partialDivision =>
                 (if f.transfersIndependentBranch.isNone then [.inputFact "f_transfers_independent_branch" []] else []) ++
                 (if f.retainsAtLeastOneBranch.isNone then [.inputFact "f_retains_at_least_one_branch" []] else [])
             | .transferOfAssets =>
                 if f.transfersWholeBusinessActivity == some true || f.transfersIndependentBranch == some true then []
                 else
                   (if f.transfersWholeBusinessActivity.isNone then [.inputFact "f_transfers_whole_business_activity" []] else []) ++
                   (if f.transfersIndependentBranch.isNone then [.inputFact "f_transfers_independent_branch" []] else [])
             | .mergerByAbsorption => []) ++
            (if f.transferorDissolutionStatus == .unknown then [.inputFact "f_transferor_dissolution_status" []] else [])
          ⟨.needsEvidence, none, some signedDiff, none, none, missing⟩
      | some none =>
          let needsArt32s2e : Bool := f.dealKind != .transferOfAssets
          if needsArt32s2e && f.contributesToBeneficiaryTaxBase == some false then
            ineligibleRes .ineligibleElementsNotInBeneficiaryTaxBase
          else if f.continuesTaxValuesAndDepreciation == some false then
            ineligibleRes .ineligibleNoTaxValueOrDepreciationContinuity
          else if (needsArt32s2e && f.contributesToBeneficiaryTaxBase == none) ||
                  f.continuesTaxValuesAndDepreciation == none ||
                  f.isFraudOrTaxEvasionArt32s7 == none then
            let missing : List FactKey :=
              (if needsArt32s2e && f.contributesToBeneficiaryTaxBase.isNone then [.inputFact "f_contributes_to_beneficiary_tax_base" []] else []) ++
              (if f.continuesTaxValuesAndDepreciation.isNone then [.inputFact "f_continues_tax_values_and_depreciation" []] else []) ++
              (if f.isFraudOrTaxEvasionArt32s7.isNone then [.inputFact "f_is_fraud_or_tax_evasion_art32s7" []] else [])
            ⟨.needsEvidence, none, some signedDiff, none, none, missing⟩
          else
            ⟨.neutralNonTaxableTransfer, some true, some signedDiff, some 0, some f.fiscalValueLei, []⟩

theorem art32_asset_transfer_cash_boot_always_disqualifies (f : Art32AssetTransferFacts)
    (hDeal : f.dealKind = .transferOfAssets)
    (hRo : f.allRomanianLegalPersons = some true)
    (hNoFraud : f.isFraudOrTaxEvasionArt32s7 = some false)
    (hCashPos : 0 < f.cashBootLei)
    (hNom : 0 ≤ f.issuedNominalOrParValueLei)
    (hMkt : 0 ≤ f.marketValueLei)
    (hFisc : 0 ≤ f.fiscalValueLei) :
    (evalArt32AssetTransferNeutrality f).status = .ineligibleAssetTransferCashBootForbidden ∧
    (evalArt32AssetTransferNeutrality f).immediateTaxableGainLei = none := by
  unfold evalArt32AssetTransferNeutrality
  have hNotCashNeg : ¬ f.cashBootLei < 0 := Rat.not_lt.mpr (Rat.le_of_lt hCashPos)
  have hNotNomNeg : ¬ f.issuedNominalOrParValueLei < 0 := Rat.not_lt.mpr hNom
  have hNotMktNeg : ¬ f.marketValueLei < 0 := Rat.not_lt.mpr hMkt
  have hNotFiscNeg : ¬ f.fiscalValueLei < 0 := Rat.not_lt.mpr hFisc
  have hCashNe : f.cashBootLei ≠ 0 := Rat.ne_of_gt hCashPos
  simp [hDeal, hRo, hNoFraud, hNotCashNeg, hNotNomNeg, hNotMktNeg, hNotFiscNeg, hCashNe]

/-! ## 4. Participant Replacement Shares & All Four Share-Basis Rules (`Art. 32(4)` & `Art. 32(6)(b)-(d)`) -/

inductive Art32ShareDealKind where
  | mergerArt32s6c
  | shareExchangeArt32s6c
  | totalDivisionArt32s6b
  | partialDivisionArt32s6b
  | transferOfAssetsCedentSharesArt32s6d
deriving DecidableEq, Repr

inductive Art32ParticipantTaxTitle where
  | titleII_corporateProfitTax
  | titleIV_personalIncomeTax
deriving DecidableEq, Repr

inductive Art32ShareBasisStatus where
  | neutralReplacementSharesExactCarryover
  | neutralDivisionProportionalBasisAllocation
  | assetTransferCedentShareBasisArt32s6d
  | outsideArt32NotDomesticCheckArt33
  | ineligibleCashBootExceedsLimit
  | ineligibleMajorityNotAcquiredOrIncreased
  | ineligibleDivisionOrAssetConditionFailed
  | excludedFraudOrTaxEvasionArt32s7
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art32ParticipantSharesFacts where
  dealKind : Art32ShareDealKind
  participantTaxTitle : Art32ParticipantTaxTitle
  allRomanianLegalPersons : Option Bool
  isFraudOrTaxEvasionArt32s7 : Option Bool
  cashBootLei : Rat
  issuedNominalOrParValueLei : Rat
  -- Share exchange (Art. 32(1)(e)):
  acquiresOrIncreasesMajorityVotesOrShares : Option Bool
  -- Division / asset-transfer structural confirmation:
  qualifiesUnderlyingDivisionOrAssetTransfer : Option Bool
  -- Basis inputs:
  oldShareFiscalValueLei : Option Rat
  -- Art. 32(6)(b) division proportional allocation (using consistent registration or market values):
  beneficiaryIssuedSharesValueLei : Option Rat
  preDivisionCedentSharesValueLei : Option Rat
  -- Art. 32(6)(d) transfer of assets (fiscal value of transferred assets & liabilities):
  transferredNetAssetsFiscalValueLei : Option Rat
deriving DecidableEq, Repr

structure Art32ParticipantSharesResult where
  status : Art32ShareBasisStatus
  applicableTaxTitle : Art32ParticipantTaxTitle
  -- Art. 32(4) covers mergers, divisions, and share exchanges only; ALWAYS `none` on (1)(d) and out-of-scope/failed branches:
  art32s4ParticipantIssuanceNonTaxable : Option Bool
  newBeneficiarySharesFiscalValueLei : Option Rat
  remainingOtherOrRetainedShareBasisLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 32(1)(a)-(e)`, `(4)`, `(6)(b)-(d)`, and `(7)`:
    - Certifies `art32s4ParticipantIssuanceNonTaxable = some true` ONLY for qualifying domestic
      mergers, share exchanges, and total/partial divisions covered by `Art. 32(4)` (under Title II
      or Title IV).
    - Keeps `art32s4ParticipantIssuanceNonTaxable = none` on `transferOfAssetsCedentSharesArt32s6d`
      (where shares go to the transferor company under `(6)(d)` rather than to participants under `(4)`),
      and on out-of-scope / non-qualifying / fraud branches (never inferring ordinary taxability from
      failure of `Art. 32`). -/
def evalArt32ParticipantSharesAndBasis (f : Art32ParticipantSharesFacts) :
    Art32ParticipantSharesResult :=
  let badNeg : Bool :=
    f.cashBootLei < 0 || f.issuedNominalOrParValueLei < 0 ||
    (match f.oldShareFiscalValueLei with | some v => v < 0 | none => false) ||
    (match f.beneficiaryIssuedSharesValueLei with | some v => v < 0 | none => false) ||
    (match f.preDivisionCedentSharesValueLei with | some v => v ≤ 0 | none => false) ||
    (match f.transferredNetAssetsFiscalValueLei with | some v => v < 0 | none => false)
  let badDivRatio : Bool :=
    match f.beneficiaryIssuedSharesValueLei, f.preDivisionCedentSharesValueLei with
    | some b, some p => p < b
    | _, _ => false
  if badNeg || badDivRatio ||
     (f.dealKind == .transferOfAssetsCedentSharesArt32s6d &&
      f.participantTaxTitle == .titleIV_personalIncomeTax) then
    ⟨.invalidInput, f.participantTaxTitle, none, none, none, []⟩
  else if f.allRomanianLegalPersons == some false then
    ⟨.outsideArt32NotDomesticCheckArt33, f.participantTaxTitle, none, none, none, []⟩
  else if f.allRomanianLegalPersons == none then
    ⟨.needsEvidence, f.participantTaxTitle, none, none, none, [.inputFact "f_all_romanian_legal_persons" []]⟩
  else if f.isFraudOrTaxEvasionArt32s7 == some true then
    ⟨.excludedFraudOrTaxEvasionArt32s7, f.participantTaxTitle, none, none, none, []⟩
  else
    match f.dealKind with
    | .mergerArt32s6c =>
        if !withinCashBoot32 f.cashBootLei f.issuedNominalOrParValueLei then
          ⟨.ineligibleCashBootExceedsLimit, f.participantTaxTitle, none, none, none, []⟩
        else if f.isFraudOrTaxEvasionArt32s7 == none then
          let missing : List FactKey :=
            [.inputFact "f_is_fraud_or_tax_evasion_art32s7" []] ++
            (if f.oldShareFiscalValueLei.isNone then [.inputFact "f_old_share_fiscal_value_lei" []] else [])
          ⟨.needsEvidence, f.participantTaxTitle, none, none, none, missing⟩
        else match f.oldShareFiscalValueLei with
          | none =>
              ⟨.needsEvidence, f.participantTaxTitle, none, none, none,
                [.inputFact "f_old_share_fiscal_value_lei" []]⟩
          | some oldB =>
              ⟨.neutralReplacementSharesExactCarryover, f.participantTaxTitle, some true, some oldB, some 0, []⟩
    | .shareExchangeArt32s6c =>
        if !withinCashBoot32 f.cashBootLei f.issuedNominalOrParValueLei then
          ⟨.ineligibleCashBootExceedsLimit, f.participantTaxTitle, none, none, none, []⟩
        else if f.acquiresOrIncreasesMajorityVotesOrShares == some false then
          ⟨.ineligibleMajorityNotAcquiredOrIncreased, f.participantTaxTitle, none, none, none, []⟩
        else if f.acquiresOrIncreasesMajorityVotesOrShares == none ||
                f.isFraudOrTaxEvasionArt32s7 == none then
          let missing : List FactKey :=
            (if f.isFraudOrTaxEvasionArt32s7.isNone then [.inputFact "f_is_fraud_or_tax_evasion_art32s7" []] else []) ++
            (if f.acquiresOrIncreasesMajorityVotesOrShares.isNone then [.inputFact "f_acquires_or_increases_majority_votes_or_shares" []] else []) ++
            (if f.oldShareFiscalValueLei.isNone then [.inputFact "f_old_share_fiscal_value_lei" []] else [])
          ⟨.needsEvidence, f.participantTaxTitle, none, none, none, missing⟩
        else match f.oldShareFiscalValueLei with
          | none =>
              ⟨.needsEvidence, f.participantTaxTitle, none, none, none,
                [.inputFact "f_old_share_fiscal_value_lei" []]⟩
          | some oldB =>
              ⟨.neutralReplacementSharesExactCarryover, f.participantTaxTitle, some true, some oldB, some 0, []⟩
    | .totalDivisionArt32s6b | .partialDivisionArt32s6b =>
        if !withinCashBoot32 f.cashBootLei f.issuedNominalOrParValueLei then
          ⟨.ineligibleCashBootExceedsLimit, f.participantTaxTitle, none, none, none, []⟩
        else if f.qualifiesUnderlyingDivisionOrAssetTransfer == some false then
          ⟨.ineligibleDivisionOrAssetConditionFailed, f.participantTaxTitle, none, none, none, []⟩
        else if f.qualifiesUnderlyingDivisionOrAssetTransfer == none ||
                f.isFraudOrTaxEvasionArt32s7 == none then
          let missing : List FactKey :=
            (if f.isFraudOrTaxEvasionArt32s7.isNone then [.inputFact "f_is_fraud_or_tax_evasion_art32s7" []] else []) ++
            (if f.qualifiesUnderlyingDivisionOrAssetTransfer.isNone then [.inputFact "f_qualifies_underlying_division_or_asset_transfer" []] else []) ++
            (if f.oldShareFiscalValueLei.isNone then [.inputFact "f_old_share_fiscal_value_lei" []] else []) ++
            (if f.beneficiaryIssuedSharesValueLei.isNone then [.inputFact "f_beneficiary_issued_shares_value_lei" []] else []) ++
            (if f.preDivisionCedentSharesValueLei.isNone then [.inputFact "f_pre_division_cedent_shares_value_lei" []] else [])
          ⟨.needsEvidence, f.participantTaxTitle, none, none, none, missing⟩
        else match f.oldShareFiscalValueLei, f.beneficiaryIssuedSharesValueLei, f.preDivisionCedentSharesValueLei with
          | some oldB, some benVal, some preVal =>
              let alloc := oldB * (benVal / preVal)
              let rem := oldB - alloc
              ⟨.neutralDivisionProportionalBasisAllocation, f.participantTaxTitle, some true, some alloc, some rem, []⟩
          | _, _, _ =>
              let missing : List FactKey :=
                (if f.oldShareFiscalValueLei.isNone then [.inputFact "f_old_share_fiscal_value_lei" []] else []) ++
                (if f.beneficiaryIssuedSharesValueLei.isNone then [.inputFact "f_beneficiary_issued_shares_value_lei" []] else []) ++
                (if f.preDivisionCedentSharesValueLei.isNone then [.inputFact "f_pre_division_cedent_shares_value_lei" []] else [])
              ⟨.needsEvidence, f.participantTaxTitle, none, none, none, missing⟩
    | .transferOfAssetsCedentSharesArt32s6d =>
        if f.cashBootLei ≠ 0 then
          ⟨.ineligibleCashBootExceedsLimit, f.participantTaxTitle, none, none, none, []⟩
        else if f.qualifiesUnderlyingDivisionOrAssetTransfer == some false then
          ⟨.ineligibleDivisionOrAssetConditionFailed, f.participantTaxTitle, none, none, none, []⟩
        else if f.qualifiesUnderlyingDivisionOrAssetTransfer == none ||
                f.isFraudOrTaxEvasionArt32s7 == none then
          let missing : List FactKey :=
            (if f.isFraudOrTaxEvasionArt32s7.isNone then [.inputFact "f_is_fraud_or_tax_evasion_art32s7" []] else []) ++
            (if f.qualifiesUnderlyingDivisionOrAssetTransfer.isNone then [.inputFact "f_qualifies_underlying_division_or_asset_transfer" []] else []) ++
            (if f.transferredNetAssetsFiscalValueLei.isNone then [.inputFact "f_transferred_net_assets_fiscal_value_lei" []] else [])
          ⟨.needsEvidence, f.participantTaxTitle, none, none, none, missing⟩
        else match f.transferredNetAssetsFiscalValueLei with
          | none =>
              ⟨.needsEvidence, f.participantTaxTitle, none, none, none,
                [.inputFact "f_transferred_net_assets_fiscal_value_lei" []]⟩
          | some netFisc =>
              ⟨.assetTransferCedentShareBasisArt32s6d, f.participantTaxTitle, none, some netFisc, none, []⟩

/-- Real evaluator invariant (`Art. 32(6)(b)`): on any qualifying domestic partial division with
    valid positive denominator (`0 ≤ benVal ≤ preVal`, `0 < preVal`), the evaluated beneficiary
    share basis and remaining basis sum exactly to the pre-division basis `oldB`. -/
theorem art32_6b_division_basis_conservation (f : Art32ParticipantSharesFacts)
    (oldB benVal preVal : Rat)
    (hDeal : f.dealKind = .partialDivisionArt32s6b)
    (hRo : f.allRomanianLegalPersons = some true)
    (hNoFraud : f.isFraudOrTaxEvasionArt32s7 = some false)
    (hQual : f.qualifiesUnderlyingDivisionOrAssetTransfer = some true)
    (hCash : 0 ≤ f.cashBootLei)
    (hNom : 0 ≤ f.issuedNominalOrParValueLei)
    (hBoot : withinCashBoot32 f.cashBootLei f.issuedNominalOrParValueLei = true)
    (hOld : f.oldShareFiscalValueLei = some oldB) (hOldNn : 0 ≤ oldB)
    (hBen : f.beneficiaryIssuedSharesValueLei = some benVal) (hBenNn : 0 ≤ benVal)
    (hPre : f.preDivisionCedentSharesValueLei = some preVal) (hPrePos : 0 < preVal)
    (hLe : benVal ≤ preVal)
    (hNet : f.transferredNetAssetsFiscalValueLei = none) :
    ∃ alloc rem,
      (evalArt32ParticipantSharesAndBasis f).status = .neutralDivisionProportionalBasisAllocation ∧
      (evalArt32ParticipantSharesAndBasis f).newBeneficiarySharesFiscalValueLei = some alloc ∧
      (evalArt32ParticipantSharesAndBasis f).remainingOtherOrRetainedShareBasisLei = some rem ∧
      alloc + rem = oldB := by
  unfold evalArt32ParticipantSharesAndBasis
  have h1 : ¬ f.cashBootLei < 0 := Rat.not_lt.mpr hCash
  have h2 : ¬ f.issuedNominalOrParValueLei < 0 := Rat.not_lt.mpr hNom
  have h3 : ¬ oldB < 0 := Rat.not_lt.mpr hOldNn
  have h4 : ¬ benVal < 0 := Rat.not_lt.mpr hBenNn
  have h5 : ¬ preVal ≤ 0 := Rat.not_le.mpr hPrePos
  have h6 : ¬ preVal < benVal := Rat.not_lt.mpr hLe
  refine ⟨oldB * (benVal / preVal), oldB - oldB * (benVal / preVal), ?_, ?_, ?_, by grind⟩
  all_goals simp [hDeal, hRo, hNoFraud, hQual, hBoot, hOld, hBen, hPre, hNet, h1, h2, h3, h4, h5, h6]

/-! ## 5. Cancellation of Participation Income & Open-Question Dual Readings (`Art. 32(5)`) -/

inductive Art32CancellationStatus where
  | exemptHoldingOver10Pct
  | taxableHoldingNotOver10Pct
  | disputedNeutralityConditionDependency
  | outsideArt32NotDomesticCheckArt33
  | outsideArt32Scope
  | excludedFraudOrTaxEvasionArt32s7
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art32CancellationFacts where
  allRomanianLegalPersons : Option Bool
  isQualifyingArt32s1Operation : Option Bool
  cashBootLei : Rat
  issuedNominalOrParValueLei : Rat
  isFraudOrTaxEvasionArt32s7 : Option Bool
  beneficiaryHoldingPct : Rat             -- Percentage 0..100; strict > 10% required!
  cancellationIncomeLei : Rat
  -- Separate asset-level neutrality conditions driving the Art. 32(5) open question:
  transferredElementsContributeToTaxBase : Option Bool
  beneficiaryContinuesTaxValuesAndDepreciation : Option Bool
deriving DecidableEq, Repr

structure Art32CancellationResult where
  status : Art32CancellationStatus
  isCancellationIncomeExempt : Option Bool
  taxableCancellationIncomeLei : Option Rat
  -- Populated ONLY when `10 < beneficiaryHoldingPct` and the two statutory readings diverge:
  readingA_integratedNeutralityExempt : Option Bool
  readingA_taxableLei : Option Rat
  readingB_standalonePara5Exempt : Option Bool
  readingB_taxableLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 32(1)`, `(5)`, and `(7)` — Open Question Explicitly Preserved:
    - Out-of-scope foreign deals (`allRomanianLegalPersons = some false`) return
      `.outsideArt32NotDomesticCheckArt33` with ALL tax/exemption fields `none` (directing EU
      reorganizations to `Art. 33(7)` rather than falsely taxing cancellation income!).
    - Non-qualifying operations / bad cash boot return `.outsideArt32Scope` with ALL tax fields `none`.
    - `Art. 32(7)` fraud revokes `Art. 32(5)` exemption (`isCancellationIncomeExempt = some false`)
      without fabricating an ordinary taxable amount (`taxableCancellationIncomeLei = none`).
    - On a qualifying domestic non-fraudulent operation:
      * `≤ 10%` holding -> `.taxableHoldingNotOver10Pct` (`some false, some cancellationIncomeLei`).
      * `> 10%` with BOTH `(2)(e)` and `(6)(a),(e)` -> unanimous `.exemptHoldingOver10Pct` (`0` taxable;
        disputed reading fields kept `none` so summaries do not repeat a single reading).
      * `> 10%` with EITHER failing -> `.disputedNeutralityConditionDependency` exposing BOTH Reading A
        (`some false, some cancellationIncomeLei`) and Reading B (`some true, some 0`). -/
def evalArt32ParticipationCancellation (f : Art32CancellationFacts) : Art32CancellationResult :=
  if f.beneficiaryHoldingPct < 0 || 100 < f.beneficiaryHoldingPct ||
     f.cancellationIncomeLei < 0 || f.cashBootLei < 0 || f.issuedNominalOrParValueLei < 0 then
    ⟨.invalidInput, none, none, none, none, none, none, []⟩
  else if f.allRomanianLegalPersons == some false then
    ⟨.outsideArt32NotDomesticCheckArt33, none, none, none, none, none, none, []⟩
  else if f.isQualifyingArt32s1Operation == some false ||
          !withinCashBoot32 f.cashBootLei f.issuedNominalOrParValueLei then
    ⟨.outsideArt32Scope, none, none, none, none, none, none, []⟩
  else if f.isFraudOrTaxEvasionArt32s7 == some true then
    ⟨.excludedFraudOrTaxEvasionArt32s7, some false, none, none, none, none, none, []⟩
  else if f.allRomanianLegalPersons == none ||
          f.isQualifyingArt32s1Operation == none ||
          f.isFraudOrTaxEvasionArt32s7 == none then
    let missing : List FactKey :=
      (if f.allRomanianLegalPersons.isNone then [.inputFact "f_all_romanian_legal_persons" []] else []) ++
      (if f.isQualifyingArt32s1Operation.isNone then [.inputFact "f_is_qualifying_art32s1_operation" []] else []) ++
      (if f.isFraudOrTaxEvasionArt32s7.isNone then [.inputFact "f_is_fraud_or_tax_evasion_art32s7" []] else [])
    ⟨.needsEvidence, none, none, none, none, none, none, missing⟩
  else if f.beneficiaryHoldingPct ≤ 10 then
    ⟨.taxableHoldingNotOver10Pct, some false, some f.cancellationIncomeLei, none, none, none, none, []⟩
  else
    match f.transferredElementsContributeToTaxBase, f.beneficiaryContinuesTaxValuesAndDepreciation with
    | some true, some true =>
        ⟨.exemptHoldingOver10Pct, some true, some 0, none, none, none, none, []⟩
    | some false, _ | _, some false =>
        ⟨.disputedNeutralityConditionDependency, none, none,
          some false, some f.cancellationIncomeLei, some true, some 0, []⟩
    | _, _ =>
        let missing : List FactKey :=
          (if f.transferredElementsContributeToTaxBase.isNone then [.inputFact "f_transferred_elements_contribute_to_tax_base" []] else []) ++
          (if f.beneficiaryContinuesTaxValuesAndDepreciation.isNone then [.inputFact "f_beneficiary_continues_tax_values_and_depreciation" []] else [])
        ⟨.needsEvidence, none, none, none, none, none, none, missing⟩

theorem art32_5_exact_10pct_always_taxable (f : Art32CancellationFacts)
    (hHoldLo : 0 ≤ f.beneficiaryHoldingPct)
    (hHoldLe : f.beneficiaryHoldingPct ≤ 10)
    (hInc : 0 ≤ f.cancellationIncomeLei)
    (hCash : 0 ≤ f.cashBootLei)
    (hNom : 0 ≤ f.issuedNominalOrParValueLei)
    (hBoot : withinCashBoot32 f.cashBootLei f.issuedNominalOrParValueLei = true)
    (hRo : f.allRomanianLegalPersons = some true)
    (hQual : f.isQualifyingArt32s1Operation = some true)
    (hNoFraud : f.isFraudOrTaxEvasionArt32s7 = some false) :
    (evalArt32ParticipationCancellation f).status = .taxableHoldingNotOver10Pct ∧
    (evalArt32ParticipationCancellation f).taxableCancellationIncomeLei = some f.cancellationIncomeLei := by
  unfold evalArt32ParticipationCancellation
  have h1 : ¬ f.beneficiaryHoldingPct < 0 := Rat.not_lt.mpr hHoldLo
  have h2 : ¬ 100 < f.beneficiaryHoldingPct := Rat.not_lt.mpr (Rat.le_trans hHoldLe (by decide : (10 : Rat) ≤ 100))
  have h3 : ¬ f.cancellationIncomeLei < 0 := Rat.not_lt.mpr hInc
  have h4 : ¬ f.cashBootLei < 0 := Rat.not_lt.mpr hCash
  have h5 : ¬ f.issuedNominalOrParValueLei < 0 := Rat.not_lt.mpr hNom
  simp [h1, h2, h3, h4, h5, hBoot, hRo, hQual, hNoFraud, hHoldLe]

/-! ## 6. Provision & Reserve Continuity Without Art. 26(5) Recapture (`Art. 32(6)(f)` & `Art. 26(5)`) -/

inductive Art32ReserveTransferStatus where
  | protectedUnderArt32s6fNoTransferRecapture
  | protectedUnderArt32s6fRemainderRetainedUnchanged
  | protectedForAssumedPortionRemainderUnestablished
  | partialCarryoverWithConfirmedArt26s5Recapture
  | noPreviouslyDeductedAmountNothingToShield
  | zeroDeductedTakeoverUnprotected
  | art32s6fUnavailableNotAssumedSameConditions
  | art32s6fUnavailableOriginatesFromForeignPermanentEstablishment
  | outsideArt32ScopeOrFraudRecaptureDeferred
  | invalidAssumedOrReducedAmount
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art32ProvisionReserveFacts where
  isQualifyingArt32s1Operation : Option Bool
  isFraudOrTaxEvasionArt32s7 : Option Bool
  totalProvisionOrReserveLei : Rat
  previouslyDeductedAmountLei : Rat
  originatesFromForeignPermanentEstablishment : Option Bool                -- Art. 32(6)(f): MUST be false for (6)(f) shield
  assumedUnderSameDeductionConditions : Option Bool
  assumedDeductedAmountLei : Option Rat
  -- Previously deducted portion ACTUALLY reduced or cancelled (rather than retained unchanged at transferor):
  actuallyReducedOrCancelledDeductedLei : Option Rat
deriving DecidableEq, Repr

structure Art32ProvisionReserveResult where
  status : Art32ReserveTransferStatus
  art32s6fProtectionApplies : Option Bool
  taxableRecaptureArt26s5Lei : Option Rat
  carriedOverToBeneficiaryLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 32(6) lit. f)`, `Art. 32(7)`, `Art. 26(5)`, and `HG 1/2016 Titlul II pct. 21`:
    - Separates whether `Art. 32(6)(f)` shields the transferred & assumed portion from actual
      `Art. 26(5)` recapture!
    - Never taxes an unassumed balance without confirmed actual reduction/cancellation (e.g., a
      partial division can leave part of the reserve unchanged at the surviving transferor).
    - Never taxes foreign-PE origin, out-of-scope, fraud, or non-same-conditions reserves
      automatically — returns `art32s6fProtectionApplies = some false` and defers actual
      `Art. 26(5)` recapture (including the separate `Art. 26(5)` sentence 2 merger/division
      assumption exception and `HG pct. 21` documentation duties). -/
def evalArt32ProvisionReserveTransfer (f : Art32ProvisionReserveFacts) :
    Art32ProvisionReserveResult :=
  if f.totalProvisionOrReserveLei < 0 || f.previouslyDeductedAmountLei < 0 ||
     f.totalProvisionOrReserveLei < f.previouslyDeductedAmountLei then
    ⟨.invalidInput, none, none, none, []⟩
  else
    let badAssumed : Bool :=
      match f.assumedDeductedAmountLei with
      | none => false
      | some a =>
          a < 0 || f.previouslyDeductedAmountLei < a ||
          (f.assumedUnderSameDeductionConditions == some false && a ≠ 0)
    let badReduced : Bool :=
      match f.actuallyReducedOrCancelledDeductedLei with
      | none => false
      | some r => r < 0 || f.previouslyDeductedAmountLei < r
    let badSum : Bool :=
      match f.assumedDeductedAmountLei, f.actuallyReducedOrCancelledDeductedLei with
      | some a, some r => f.previouslyDeductedAmountLei < a + r
      | _, _ => false
    if badAssumed || badReduced || badSum then
      ⟨.invalidAssumedOrReducedAmount, none, none, none, []⟩
    else if f.isQualifyingArt32s1Operation == some false ||
            f.isFraudOrTaxEvasionArt32s7 == some true then
      ⟨.outsideArt32ScopeOrFraudRecaptureDeferred, some false, none, none, []⟩
    else if f.isQualifyingArt32s1Operation == none ||
            f.isFraudOrTaxEvasionArt32s7 == none then
      let missing : List FactKey :=
        (if f.isQualifyingArt32s1Operation.isNone then [.inputFact "f_is_qualifying_art32s1_operation" []] else []) ++
        (if f.isFraudOrTaxEvasionArt32s7.isNone then [.inputFact "f_is_fraud_or_tax_evasion_art32s7" []] else []) ++
        (if f.originatesFromForeignPermanentEstablishment.isNone then [.inputFact "f_originates_from_foreign_permanent_establishment" []] else [])
      ⟨.needsEvidence, none, none, none, missing⟩
    else
      match f.originatesFromForeignPermanentEstablishment with
      | none =>
          ⟨.needsEvidence, none, none, none,
            [.inputFact "f_originates_from_foreign_permanent_establishment" []]⟩
      | some true =>
          ⟨.art32s6fUnavailableOriginatesFromForeignPermanentEstablishment, some false, none, none, []⟩
      | some false =>
          if f.previouslyDeductedAmountLei == 0 then
            -- No previously deducted provision/reserve exists to shield under Art. 32(6)(f).
            ⟨.noPreviouslyDeductedAmountNothingToShield, some false, some 0, some 0, []⟩
          else
            match f.assumedUnderSameDeductionConditions with
            | none =>
                ⟨.needsEvidence, none, none, none,
                  [.inputFact "f_assumed_under_same_deduction_conditions" []]⟩
            | some false =>
                ⟨.art32s6fUnavailableNotAssumedSameConditions, some false, none, none, []⟩
            | some true =>
                match f.assumedDeductedAmountLei with
                | none =>
                    ⟨.needsEvidence, none, none, none,
                      [.inputFact "f_assumed_deducted_amount_lei" []]⟩
                | some assumed =>
                    if assumed == 0 then
                      -- Zero deducted takeover provides no Art. 32(6)(f) shield (inconsistent with
                      -- assumedUnderSameDeductionConditions = true); keep any confirmed release separate.
                      ⟨.zeroDeductedTakeoverUnprotected, some false,
                        f.actuallyReducedOrCancelledDeductedLei, some 0, []⟩
                    else if assumed == f.previouslyDeductedAmountLei then
                      ⟨.protectedUnderArt32s6fNoTransferRecapture, some true, some 0, some assumed, []⟩
                    else
                      match f.actuallyReducedOrCancelledDeductedLei with
                      | none =>
                          ⟨.protectedForAssumedPortionRemainderUnestablished, some true, none, some assumed, []⟩
                      | some red =>
                          if red == 0 then
                            ⟨.protectedUnderArt32s6fRemainderRetainedUnchanged, some true, some 0, some assumed, []⟩
                          else
                            ⟨.partialCarryoverWithConfirmedArt26s5Recapture, some true, some red, some assumed, []⟩

/-! ## 7. Depreciation, Subsequent Gain/Loss & Art. 31(2)-(3) / HG pct. 33(4) Loss Continuity (`Art. 32(6)(a),(e),(g)`) -/

inductive Art32LossReorganizationKind where
  | mergerOrTotalDivisionDissolving
  | statutoryPartialDivisionOrSpinOffNonDissolving
  | genericAssetTransferNonDissolving
deriving DecidableEq, Repr

inductive Art32FiscalLossOriginKind where
  | priorAnnualCarriedLossesArt31
  | currentYearStubLossUpToEffectiveDate
  | noUnrecoveredLoss
deriving DecidableEq, Repr

inductive Art32ContinuityStatus where
  | continuityCalculated
  | continuityCalculatedConservationContinues
  | assetContinuityCalculatedLossTransferDeferredArt31
  | assetContinuityCalculatedConservationContinuesLossDeferred
  | spinOffNotIndependentBranchLossRetainedByCedent
  | outsideArt32ScopeOrFraud
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art32ContinuityFacts where
  isQualifyingArt32s1Operation : Option Bool
  isFraudOrTaxEvasionArt32s7 : Option Bool
  reorganizationKind : Art32LossReorganizationKind
  transferredAsIndependentBranch : Option Bool          -- Required for HG pct. 33(4) statutory spin-off test
  -- Art. 32(6)(a),(e) & Art. 28(12)(k),(l) ordinary depreciable asset continuity (excluding Art. 28(14)):
  cedentRemainingFiscalValueLei : Rat
  cedentRemainingUsefulLifeMonths : Nat
  assetInConservationArt28s12k : Option Bool            -- If true, conservation continues; depreciation resumes after release
  transferYear : Nat
  transferMonth : Nat
  disposalOccurredAfterTransfer : Option Bool
  subsequentDisposalProceedsLei : Option Rat
  remainingFiscalValueAtDisposalLei : Option Rat
  -- Art. 32(6)(g) & Art. 31(2)-(3) loss carryforward:
  lossOriginKind : Art32FiscalLossOriginKind
  cedentUnrecoveredFiscalLossLei : Rat
  transferredAssetsValueLei : Rat                       -- Assets transferred to THIS beneficiary
  totalTransferredAssetsAllBeneficiariesLei : Option Rat -- Aggregate assets transferred across ALL beneficiaries (for non-dissolving retention)
  totalCedentAssetsValueLei : Rat
deriving DecidableEq, Repr

structure Art32ContinuityResult where
  status : Art32ContinuityStatus
  inheritedAssetFiscalValueLei : Option Rat
  inheritedRemainingUsefulLifeMonths : Option Nat
  depreciationStartYear : Option Nat
  depreciationStartMonth : Option Nat
  subsequentDisposalGainOrLossLei : Option Rat
  lossTransferredToBeneficiaryLei : Option Rat
  lossRetainedByCedentLei : Option Rat
  subjectToArt31Cap70PctAndCarryWindow : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 32(6)(a),(e),(g)`, `Art. 28(12)(k),(l)`, `Art. 31(2)-(3)`, and `HG 1/2016 Titlul II pct. 33(4)`:
    - Validates `subsequentDisposalProceedsLei` and `remainingFiscalValueAtDisposalLei` independently
      (neither masks the other when `disposalOccurredAfterTransfer = none`).
    - Rejects positive remaining fiscal value with zero remaining useful life (`LifeZeroLife`) and
      handles `Art. 28(12)(k),(l)` asset conservation (withholding `transferMonth` depreciation start
      when the asset is in conservation).
    - Applies `HG pct. 33(4)` non-branch spin-off loss retention independently on
      `statutoryPartialDivisionOrSpinOffNonDissolving` when `transferredAsIndependentBranch = some false`
      (even when `isQualifyingArt32s1Operation = some false`), leaving ALL `Art. 32(6)(a),(e)` asset,
      depreciation, and disposal fields `none`.
    - Separates this beneficiary's `transferredAssetsValueLei` from aggregate
      `totalTransferredAssetsAllBeneficiariesLei` so multi-beneficiary partial divisions never
      overstate the transferor's retained loss.
    - Distinguishes prior-year annual carried losses (`subjectToArt31Cap70PctAndCarryWindow = some true`)
      from current-year stub losses (`some false`, absorbed directly in the current fiscal result). -/
def evalArt32DepreciationGainAndLossContinuity (f : Art32ContinuityFacts) :
    Art32ContinuityResult :=
  let badProceeds : Bool :=
    match f.subsequentDisposalProceedsLei with
    | some p => p < 0 || f.disposalOccurredAfterTransfer == some false
    | none => false
  let badResidual : Bool :=
    match f.remainingFiscalValueAtDisposalLei with
    | some rv => rv < 0 || f.cedentRemainingFiscalValueLei < rv || f.disposalOccurredAfterTransfer == some false
    | none => false
  let badAggTransfer : Bool :=
    match f.totalTransferredAssetsAllBeneficiariesLei with
    | some tot => tot < f.transferredAssetsValueLei || f.totalCedentAssetsValueLei < tot
    | none => false
  let badZeroLife : Bool :=
    0 < f.cedentRemainingFiscalValueLei && f.cedentRemainingUsefulLifeMonths == 0
  let badLossKind : Bool :=
    f.lossOriginKind == .noUnrecoveredLoss && f.cedentUnrecoveredFiscalLossLei ≠ 0
  if !credibleYear32 f.transferYear || !validMonth32 f.transferMonth ||
     f.cedentRemainingFiscalValueLei < 0 || f.cedentUnrecoveredFiscalLossLei < 0 ||
     f.transferredAssetsValueLei < 0 || f.totalCedentAssetsValueLei < 0 ||
     f.totalCedentAssetsValueLei < f.transferredAssetsValueLei ||
     (0 < f.cedentUnrecoveredFiscalLossLei && f.totalCedentAssetsValueLei == 0) ||
     badProceeds || badResidual || badAggTransfer || badZeroLife || badLossKind then
    ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
  else
    let lossCapFlag : Option Bool :=
      match f.lossOriginKind with
      | .priorAnnualCarriedLossesArt31 => some true
      | .currentYearStubLossUpToEffectiveDate => some false
      | .noUnrecoveredLoss => none
    -- HG 1/2016 Titlul II pct. 33(4): statutory spin-off not transferring an independent branch
    -- retains 100% of fiscal loss at transferor WITHOUT granting Art. 32(6)(a),(e) asset continuity!
    if f.reorganizationKind == .statutoryPartialDivisionOrSpinOffNonDissolving &&
       f.transferredAsIndependentBranch == some false then
      ⟨.spinOffNotIndependentBranchLossRetainedByCedent,
        none, none, none, none, none,
        some 0, some f.cedentUnrecoveredFiscalLossLei, lossCapFlag, []⟩
    else if f.isQualifyingArt32s1Operation == some false ||
            f.isFraudOrTaxEvasionArt32s7 == some true then
      ⟨.outsideArt32ScopeOrFraud, none, none, none, none, none, none, none, none, []⟩
    else if f.isQualifyingArt32s1Operation == none ||
            f.isFraudOrTaxEvasionArt32s7 == none then
      let missing : List FactKey :=
        (if f.isQualifyingArt32s1Operation.isNone then [.inputFact "f_is_qualifying_art32s1_operation" []] else []) ++
        (if f.isFraudOrTaxEvasionArt32s7.isNone then [.inputFact "f_is_fraud_or_tax_evasion_art32s7" []] else [])
      ⟨.needsEvidence, none, none, none, none, none, none, none, none, missing⟩
    else if f.reorganizationKind == .statutoryPartialDivisionOrSpinOffNonDissolving &&
            f.transferredAsIndependentBranch == none then
      ⟨.needsEvidence, none, none, none, none, none, none, none, none,
        [.inputFact "f_transferred_as_independent_branch" []]⟩
    else if 0 < f.cedentRemainingFiscalValueLei && f.assetInConservationArt28s12k == none then
      ⟨.needsEvidence, none, none, none, none, none, none, none, none,
        [.inputFact "f_asset_in_conservation_art28s12k" []]⟩
    else
      let dispGainOpt : Option (Option Rat) :=
        match f.disposalOccurredAfterTransfer with
        | none => none
        | some false => some none
        | some true =>
            match f.subsequentDisposalProceedsLei, f.remainingFiscalValueAtDisposalLei with
            | some p, some rv => some (some (p - rv))
            | _, _ => none
      match dispGainOpt with
      | none =>
          let missing : List FactKey :=
            match f.disposalOccurredAfterTransfer with
            | none => [.inputFact "f_disposal_occurred_after_transfer" []]
            | _ =>
                (if f.subsequentDisposalProceedsLei.isNone then [.inputFact "f_subsequent_disposal_proceeds_lei" []] else []) ++
                (if f.remainingFiscalValueAtDisposalLei.isNone then [.inputFact "f_remaining_fiscal_value_at_disposal_lei" []] else [])
          ⟨.needsEvidence, none, none, none, none, none, none, none, none, missing⟩
      | some dispGain =>
          let loss := f.cedentUnrecoveredFiscalLossLei
          let ratio : Rat :=
            if f.totalCedentAssetsValueLei == 0 then 0
            else f.transferredAssetsValueLei / f.totalCedentAssetsValueLei
          let toBen := loss * ratio
          let inCons := f.assetInConservationArt28s12k == some true
          let hasActiveDep := 0 < f.cedentRemainingFiscalValueLei && !inCons
          let depY : Option Nat := if hasActiveDep then some f.transferYear else none
          let depM : Option Nat := if hasActiveDep then some f.transferMonth else none
          let outStatus : Art32ContinuityStatus :=
            if inCons then .continuityCalculatedConservationContinues else .continuityCalculated
          match f.reorganizationKind with
          | .mergerOrTotalDivisionDissolving =>
              ⟨outStatus,
                some f.cedentRemainingFiscalValueLei,
                some f.cedentRemainingUsefulLifeMonths,
                depY, depM, dispGain,
                some toBen, some 0, lossCapFlag, []⟩
          | .statutoryPartialDivisionOrSpinOffNonDissolving =>
              if loss == 0 then
                ⟨outStatus,
                  some f.cedentRemainingFiscalValueLei,
                  some f.cedentRemainingUsefulLifeMonths,
                  depY, depM, dispGain,
                  some 0, some 0, lossCapFlag, []⟩
              else if f.transferredAssetsValueLei == f.totalCedentAssetsValueLei then
                ⟨outStatus,
                  some f.cedentRemainingFiscalValueLei,
                  some f.cedentRemainingUsefulLifeMonths,
                  depY, depM, dispGain,
                  some loss, some 0, lossCapFlag, []⟩
              else
                match f.totalTransferredAssetsAllBeneficiariesLei with
                | none =>
                    ⟨.needsEvidence, none, none, none, none, none, none, none, none,
                      [.inputFact "f_total_transferred_assets_all_beneficiaries_lei" []]⟩
                | some totXfr =>
                    let retained :=
                      loss * ((f.totalCedentAssetsValueLei - totXfr) / f.totalCedentAssetsValueLei)
                    ⟨outStatus,
                      some f.cedentRemainingFiscalValueLei,
                      some f.cedentRemainingUsefulLifeMonths,
                      depY, depM, dispGain,
                      some toBen, some retained, lossCapFlag, []⟩
          | .genericAssetTransferNonDissolving =>
              -- Art. 32(6)(a),(e) asset continuity applies independently to qualifying Art. 32(1)(d)
              -- transfers (whole business or branch), but Art. 31(2) loss transfer requires a statutory
              -- spin-off/division plan: defer loss migration (`none, none`) whenever `0 < loss`!
              if loss == 0 then
                ⟨outStatus,
                  some f.cedentRemainingFiscalValueLei,
                  some f.cedentRemainingUsefulLifeMonths,
                  depY, depM, dispGain,
                  some 0, some 0, lossCapFlag, []⟩
              else
                let genStatus : Art32ContinuityStatus :=
                  if inCons then .assetContinuityCalculatedConservationContinuesLossDeferred
                  else .assetContinuityCalculatedLossTransferDeferredArt31
                ⟨genStatus,
                  some f.cedentRemainingFiscalValueLei,
                  some f.cedentRemainingUsefulLifeMonths,
                  depY, depM, dispGain,
                  none, none, none, []⟩

/-- Real evaluator invariant (`Art. 32(6)(g)` & `Art. 31(2)`): for a single-recipient qualifying
    non-dissolving partial division (`totalTransferredAssetsAllBeneficiariesLei = some transferred`),
    the evaluated beneficiary loss share and cedent retained loss sum exactly to `cedentUnrecoveredFiscalLossLei`. -/
theorem art32_non_dissolving_loss_conservation (f : Art32ContinuityFacts)
    (hQual : f.isQualifyingArt32s1Operation = some true)
    (hNoFraud : f.isFraudOrTaxEvasionArt32s7 = some false)
    (hKind : f.reorganizationKind = .statutoryPartialDivisionOrSpinOffNonDissolving)
    (hBranch : f.transferredAsIndependentBranch = some true)
    (hYear : credibleYear32 f.transferYear = true)
    (hMonth : validMonth32 f.transferMonth = true)
    (hVal : f.cedentRemainingFiscalValueLei = 0)
    (hLife : f.cedentRemainingUsefulLifeMonths = 0)
    (hCons : f.assetInConservationArt28s12k = some false)
    (hDisp : f.disposalOccurredAfterTransfer = some false)
    (hP : f.subsequentDisposalProceedsLei = none)
    (hRv : f.remainingFiscalValueAtDisposalLei = none)
    (hLossKind : f.lossOriginKind = .priorAnnualCarriedLossesArt31)
    (hLossPos : 0 < f.cedentUnrecoveredFiscalLossLei)
    (hXfrNn : 0 ≤ f.transferredAssetsValueLei)
    (hXfrLt : f.transferredAssetsValueLei < f.totalCedentAssetsValueLei)
    (hSingle : f.totalTransferredAssetsAllBeneficiariesLei = some f.transferredAssetsValueLei) :
    ∃ toBen ret,
      (evalArt32DepreciationGainAndLossContinuity f).status = .continuityCalculated ∧
      (evalArt32DepreciationGainAndLossContinuity f).lossTransferredToBeneficiaryLei = some toBen ∧
      (evalArt32DepreciationGainAndLossContinuity f).lossRetainedByCedentLei = some ret ∧
      toBen + ret = f.cedentUnrecoveredFiscalLossLei := by
  unfold evalArt32DepreciationGainAndLossContinuity
  have hTotPos : 0 < f.totalCedentAssetsValueLei := by grind
  have hTotNe : f.totalCedentAssetsValueLei ≠ 0 := Rat.ne_of_gt hTotPos
  have hTotNn : 0 ≤ f.totalCedentAssetsValueLei := Rat.le_of_lt hTotPos
  have hLossNn : 0 ≤ f.cedentUnrecoveredFiscalLossLei := Rat.le_of_lt hLossPos
  have hLossNe : f.cedentUnrecoveredFiscalLossLei ≠ 0 := Rat.ne_of_gt hLossPos
  have hXfrNe : f.transferredAssetsValueLei ≠ f.totalCedentAssetsValueLei := Rat.ne_of_lt hXfrLt
  have h1 : ¬ f.cedentUnrecoveredFiscalLossLei < 0 := Rat.not_lt.mpr hLossNn
  have h2 : ¬ f.transferredAssetsValueLei < 0 := Rat.not_lt.mpr hXfrNn
  have h3 : ¬ f.totalCedentAssetsValueLei < 0 := Rat.not_lt.mpr hTotNn
  have h4 : ¬ f.totalCedentAssetsValueLei < f.transferredAssetsValueLei := Rat.not_lt.mpr (Rat.le_of_lt hXfrLt)
  have h5 : ¬ f.transferredAssetsValueLei < f.transferredAssetsValueLei := by grind
  have hSum :
      f.cedentUnrecoveredFiscalLossLei * (f.transferredAssetsValueLei / f.totalCedentAssetsValueLei) +
      f.cedentUnrecoveredFiscalLossLei * ((f.totalCedentAssetsValueLei - f.transferredAssetsValueLei) / f.totalCedentAssetsValueLei) =
      f.cedentUnrecoveredFiscalLossLei := by
    have hDiv :
        f.transferredAssetsValueLei / f.totalCedentAssetsValueLei +
        (f.totalCedentAssetsValueLei - f.transferredAssetsValueLei) / f.totalCedentAssetsValueLei = 1 := by
      rw [Rat.div_def, Rat.div_def, ← Rat.add_mul]
      have hSub : f.transferredAssetsValueLei + (f.totalCedentAssetsValueLei - f.transferredAssetsValueLei) =
          f.totalCedentAssetsValueLei := by grind
      rw [hSub, Rat.mul_inv_cancel _ hTotNe]
    calc f.cedentUnrecoveredFiscalLossLei * (f.transferredAssetsValueLei / f.totalCedentAssetsValueLei) +
         f.cedentUnrecoveredFiscalLossLei * ((f.totalCedentAssetsValueLei - f.transferredAssetsValueLei) / f.totalCedentAssetsValueLei)
        = f.cedentUnrecoveredFiscalLossLei *
          (f.transferredAssetsValueLei / f.totalCedentAssetsValueLei +
           (f.totalCedentAssetsValueLei - f.transferredAssetsValueLei) / f.totalCedentAssetsValueLei) := by grind
      _ = f.cedentUnrecoveredFiscalLossLei * 1 := by rw [hDiv]
      _ = f.cedentUnrecoveredFiscalLossLei := Rat.mul_one _
  refine ⟨f.cedentUnrecoveredFiscalLossLei * (f.transferredAssetsValueLei / f.totalCedentAssetsValueLei),
          f.cedentUnrecoveredFiscalLossLei * ((f.totalCedentAssetsValueLei - f.transferredAssetsValueLei) / f.totalCedentAssetsValueLei),
          ?_, ?_, ?_, hSum⟩
  all_goals simp [hQual, hNoFraud, hKind, hBranch, hYear, hMonth, hVal, hLife, hCons, hDisp, hP, hRv,
    hLossKind, hSingle, hTotNe, hLossNe, hXfrNe, h1, h2, h3, h4, h5]

/-! ## 8. Kernel-Verified Boundary & Worked-Example Suite -/

theorem art32_worked_examples :
    -- 1. Art. 32(2) + HG pct. 34: partial division independent branch + (2)(e)
    (evalArt32BranchAndDefinitions {
      operationKind := .partialDivisionArt32s1c
      transfersWholeBusinessActivity := none
      distinctOrganizationalStructure := some true
      functionsAsIndependentWhole := some true
      activelyOperatingAtControllingDate := some true
      includesOtherBranchElements := some false
      includesPatrimonialManagementElements := some false
      consistsOfIsolatedAssetsOrLiabilities := some false
      contributesToBeneficiaryTaxBase := some true
    }).status = .qualifiesAsIndependentBranch ∧
    -- 2. Finding 3: (1)(d) transfer of assets never certifies or demands (2)(e), and whole business needs no division
    (evalArt32BranchAndDefinitions {
      operationKind := .transferOfAssetsArt32s1d
      transfersWholeBusinessActivity := some true
      distinctOrganizationalStructure := none
      functionsAsIndependentWhole := none
      activelyOperatingAtControllingDate := none
      includesOtherBranchElements := none
      includesPatrimonialManagementElements := none
      consistsOfIsolatedAssetsOrLiabilities := none
      contributesToBeneficiaryTaxBase := none
    }) = ⟨.qualifiesWholeBusinessAssetTransferArt32s1d, .transferorAndBeneficiaryArt32s2a_b, none, none, []⟩ ∧
    -- 3. Finding 2: foreign party returns outsideArt32NotDomesticCheckArt33 with none tax/basis (never 20k/50k!)
    (evalArt32AssetTransferNeutrality {
      dealKind := .mergerByAbsorption
      allRomanianLegalPersons := some false
      transferorDissolutionStatus := .dissolvedWithoutLiquidation
      participatingCompanyCount := none
      parentHoldsAllCapital := none
      transfersWholeBusinessActivity := none
      transfersIndependentBranch := none
      retainsAtLeastOneBranch := none
      cashBootLei := 0
      issuedNominalOrParValueLei := 1000
      contributesToBeneficiaryTaxBase := some true
      continuesTaxValuesAndDepreciation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      marketValueLei := 50000
      fiscalValueLei := 30000
    }) = ⟨.outsideArt32NotDomesticCheckArt33, none, some 20000, none, none, []⟩ ∧
    -- 4. Finding 3: (1)(d) cedent shares basis under (6)(d) leaves Art. 32(4) issuance neutrality = none!
    (evalArt32ParticipantSharesAndBasis {
      dealKind := .transferOfAssetsCedentSharesArt32s6d
      participantTaxTitle := .titleII_corporateProfitTax
      allRomanianLegalPersons := some true
      isFraudOrTaxEvasionArt32s7 := some false
      cashBootLei := 0
      issuedNominalOrParValueLei := 1000
      acquiresOrIncreasesMajorityVotesOrShares := none
      qualifiesUnderlyingDivisionOrAssetTransfer := some true
      oldShareFiscalValueLei := none
      beneficiaryIssuedSharesValueLei := none
      preDivisionCedentSharesValueLei := none
      transferredNetAssetsFiscalValueLei := some (12345 / 100 : Rat)
    }) = ⟨.assetTransferCedentShareBasisArt32s6d, .titleII_corporateProfitTax, none, some (12345 / 100 : Rat), none, []⟩ ∧
    -- 5. Finding 2: foreign cancellation returns outsideArt32NotDomesticCheckArt33 with none tax (never 5,000!)
    (evalArt32ParticipationCancellation {
      allRomanianLegalPersons := some false
      isQualifyingArt32s1Operation := some true
      cashBootLei := 0
      issuedNominalOrParValueLei := 1000
      isFraudOrTaxEvasionArt32s7 := some false
      beneficiaryHoldingPct := 15
      cancellationIncomeLei := 5000
      transferredElementsContributeToTaxBase := some true
      beneficiaryContinuesTaxValuesAndDepreciation := some true
    }) = ⟨.outsideArt32NotDomesticCheckArt33, none, none, none, none, none, none, []⟩ ∧
    -- 6. Finding 4 (AssumeRetained & AssumeAllTrue): partial assumption without confirmed reduction leaves recapture none;
    --    foreign PE origin marks (6)(f) unavailable without fabricating 4,000 recapture!
    (evalArt32ProvisionReserveTransfer {
      isQualifyingArt32s1Operation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      totalProvisionOrReserveLei := 10000
      previouslyDeductedAmountLei := 4000
      originatesFromForeignPermanentEstablishment := some false
      assumedUnderSameDeductionConditions := some true
      assumedDeductedAmountLei := some 2400
      actuallyReducedOrCancelledDeductedLei := none
    }) = ⟨.protectedForAssumedPortionRemainderUnestablished, some true, none, some 2400, []⟩ ∧
    (evalArt32ProvisionReserveTransfer {
      isQualifyingArt32s1Operation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      totalProvisionOrReserveLei := 10000
      previouslyDeductedAmountLei := 4000
      originatesFromForeignPermanentEstablishment := some true
      assumedUnderSameDeductionConditions := some true
      assumedDeductedAmountLei := some 4000
      actuallyReducedOrCancelledDeductedLei := none
    }) = ⟨.art32s6fUnavailableOriginatesFromForeignPermanentEstablishment, some false, none, none, []⟩ ∧
    -- 7. Finding 5 (NonBranch & 30/20/50 split): HG II.33(4) retains 50k loss with NO asset/depreciation/disposal;
    --    multi-beneficiary 30/20/50 split gives 30 to beneficiary and 50 retained (not 70)!
    (evalArt32DepreciationGainAndLossContinuity {
      isQualifyingArt32s1Operation := some false
      isFraudOrTaxEvasionArt32s7 := some false
      reorganizationKind := .statutoryPartialDivisionOrSpinOffNonDissolving
      transferredAsIndependentBranch := some false
      cedentRemainingFiscalValueLei := 20000
      cedentRemainingUsefulLifeMonths := 24
      assetInConservationArt28s12k := some false
      transferYear := 2026
      transferMonth := 3
      disposalOccurredAfterTransfer := some true
      subsequentDisposalProceedsLei := some 30000
      remainingFiscalValueAtDisposalLei := some 20000
      lossOriginKind := .priorAnnualCarriedLossesArt31
      cedentUnrecoveredFiscalLossLei := 50000
      transferredAssetsValueLei := 30000
      totalTransferredAssetsAllBeneficiariesLei := some 30000
      totalCedentAssetsValueLei := 100000
    }) = ⟨.spinOffNotIndependentBranchLossRetainedByCedent, none, none, none, none, none, some 0, some 50000, some true, []⟩ ∧
    (evalArt32DepreciationGainAndLossContinuity {
      isQualifyingArt32s1Operation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      reorganizationKind := .statutoryPartialDivisionOrSpinOffNonDissolving
      transferredAsIndependentBranch := some true
      cedentRemainingFiscalValueLei := 0
      cedentRemainingUsefulLifeMonths := 0
      assetInConservationArt28s12k := some false
      transferYear := 2026
      transferMonth := 3
      disposalOccurredAfterTransfer := some false
      subsequentDisposalProceedsLei := none
      remainingFiscalValueAtDisposalLei := none
      lossOriginKind := .priorAnnualCarriedLossesArt31
      cedentUnrecoveredFiscalLossLei := 100
      transferredAssetsValueLei := 30
      totalTransferredAssetsAllBeneficiariesLei := some 50
      totalCedentAssetsValueLei := 100
    }) = ⟨.continuityCalculated, some 0, some 0, none, none, none, some 30, some 50, some true, []⟩ ∧
    -- 8. Finding 6 (LifeZeroLife & SoldHighUnknown): both rejected as invalidInput!
    (evalArt32DepreciationGainAndLossContinuity {
      isQualifyingArt32s1Operation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      reorganizationKind := .mergerOrTotalDivisionDissolving
      transferredAsIndependentBranch := none
      cedentRemainingFiscalValueLei := 20000
      cedentRemainingUsefulLifeMonths := 0
      assetInConservationArt28s12k := some false
      transferYear := 2026
      transferMonth := 3
      disposalOccurredAfterTransfer := some false
      subsequentDisposalProceedsLei := none
      remainingFiscalValueAtDisposalLei := none
      lossOriginKind := .noUnrecoveredLoss
      cedentUnrecoveredFiscalLossLei := 0
      transferredAssetsValueLei := 100
      totalTransferredAssetsAllBeneficiariesLei := none
      totalCedentAssetsValueLei := 100
    }).status = .invalidInput ∧
    (evalArt32DepreciationGainAndLossContinuity {
      isQualifyingArt32s1Operation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      reorganizationKind := .mergerOrTotalDivisionDissolving
      transferredAsIndependentBranch := none
      cedentRemainingFiscalValueLei := 20000
      cedentRemainingUsefulLifeMonths := 24
      assetInConservationArt28s12k := some false
      transferYear := 2026
      transferMonth := 3
      disposalOccurredAfterTransfer := none
      subsequentDisposalProceedsLei := some 1000
      remainingFiscalValueAtDisposalLei := some 21000
      lossOriginKind := .noUnrecoveredLoss
      cedentUnrecoveredFiscalLossLei := 0
      transferredAssetsValueLei := 100
      totalTransferredAssetsAllBeneficiariesLei := none
      totalCedentAssetsValueLei := 100
    }).status = .invalidInput ∧
    -- 9. Re-review regressions: GenericWhole preserves asset continuity & defers loss,
    --    Undeducted & ProvUnprotected never certify Art. 32(6)(f) protection true.
    (evalArt32DepreciationGainAndLossContinuity {
      isQualifyingArt32s1Operation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      reorganizationKind := .genericAssetTransferNonDissolving
      transferredAsIndependentBranch := some false
      cedentRemainingFiscalValueLei := 20000
      cedentRemainingUsefulLifeMonths := 24
      assetInConservationArt28s12k := some false
      transferYear := 2026
      transferMonth := 3
      disposalOccurredAfterTransfer := some false
      subsequentDisposalProceedsLei := none
      remainingFiscalValueAtDisposalLei := none
      lossOriginKind := .priorAnnualCarriedLossesArt31
      cedentUnrecoveredFiscalLossLei := 100
      transferredAssetsValueLei := 100
      totalTransferredAssetsAllBeneficiariesLei := none
      totalCedentAssetsValueLei := 100
    }) = ⟨.assetContinuityCalculatedLossTransferDeferredArt31, some 20000, some 24, some 2026, some 3, none, none, none, none, []⟩ ∧
    (evalArt32ProvisionReserveTransfer {
      isQualifyingArt32s1Operation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      totalProvisionOrReserveLei := 10000
      previouslyDeductedAmountLei := 0
      originatesFromForeignPermanentEstablishment := some false
      assumedUnderSameDeductionConditions := some true
      assumedDeductedAmountLei := some 0
      actuallyReducedOrCancelledDeductedLei := none
    }) = ⟨.noPreviouslyDeductedAmountNothingToShield, some false, some 0, some 0, []⟩ ∧
    (evalArt32ProvisionReserveTransfer {
      isQualifyingArt32s1Operation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      totalProvisionOrReserveLei := 10000
      previouslyDeductedAmountLei := 4000
      originatesFromForeignPermanentEstablishment := some false
      assumedUnderSameDeductionConditions := some true
      assumedDeductedAmountLei := some 0
      actuallyReducedOrCancelledDeductedLei := some 4000
    }) = ⟨.zeroDeductedTakeoverUnprotected, some false, some 4000, some 0, []⟩ ∧
    -- 10. Missing-fact reporting checks across Art. 32
    (evalArt32AssetTransferNeutrality {
      dealKind := .mergerByAbsorption
      allRomanianLegalPersons := some true
      transferorDissolutionStatus := .unknown
      participatingCompanyCount := none
      parentHoldsAllCapital := none
      transfersWholeBusinessActivity := none
      transfersIndependentBranch := none
      retainsAtLeastOneBranch := none
      cashBootLei := 0
      issuedNominalOrParValueLei := 1000
      contributesToBeneficiaryTaxBase := some true
      continuesTaxValuesAndDepreciation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      marketValueLei := 50000
      fiscalValueLei := 30000
    }).missingFacts = [.inputFact "f_transferor_dissolution_status" []] ∧
    (evalArt32AssetTransferNeutrality {
      dealKind := .mergerByNewCompany
      allRomanianLegalPersons := some true
      transferorDissolutionStatus := .unknown
      participatingCompanyCount := none
      parentHoldsAllCapital := none
      transfersWholeBusinessActivity := none
      transfersIndependentBranch := none
      retainsAtLeastOneBranch := none
      cashBootLei := 0
      issuedNominalOrParValueLei := 1000
      contributesToBeneficiaryTaxBase := some true
      continuesTaxValuesAndDepreciation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      marketValueLei := 50000
      fiscalValueLei := 30000
    }).missingFacts =
      [.inputFact "f_participating_company_count" [], .inputFact "f_transferor_dissolution_status" []] ∧
    (evalArt32DepreciationGainAndLossContinuity {
      isQualifyingArt32s1Operation := some true
      isFraudOrTaxEvasionArt32s7 := some false
      reorganizationKind := .statutoryPartialDivisionOrSpinOffNonDissolving
      transferredAsIndependentBranch := some true
      cedentRemainingFiscalValueLei := 0
      cedentRemainingUsefulLifeMonths := 0
      assetInConservationArt28s12k := some false
      transferYear := 2026
      transferMonth := 3
      disposalOccurredAfterTransfer := some false
      subsequentDisposalProceedsLei := none
      remainingFiscalValueAtDisposalLei := none
      lossOriginKind := .priorAnnualCarriedLossesArt31
      cedentUnrecoveredFiscalLossLei := 100
      transferredAssetsValueLei := 30
      totalTransferredAssetsAllBeneficiariesLei := none
      totalCedentAssetsValueLei := 100
    }).missingFacts = [.inputFact "f_total_transferred_assets_all_beneficiaries_lei" []] := by
  decide +kernel

end RoFiscal.Articles.Art32
