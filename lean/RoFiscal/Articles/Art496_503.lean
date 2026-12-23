-- ABOUTME: Verified formalization of Fiscal Code Titles X (Arts. 496-498), X^1 (Arts. 500^1-500^3) and XI (Arts. 501-503).
-- ABOUTME: Covers Title X taxpayer/Group 1 scope, 0.5%/0.25% disjoint starting-pool base with Art. 498(1^3)/(2)/(3)/(4) & HG Titlul X pct. 1-2, Title X^1 0.3%(2025)/0.9%(2026+) Form 216 tax with CPF 47 notice & share-first sensitivity, and Title XI entry-into-force & repeals.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T11
import RoFiscal.Corpus.CF.T12
import RoFiscal.Corpus.CF.T13
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Profit
import RoFiscal.Articles.Art499

namespace RoFiscal.Articles.Art496_503

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict roHolidaysFullSpan)

/-! ## 1. Corpus SHA-256 Pins (Pinned 10 Dec 2026 Snapshot — T11, T12 & T13 Leaves) -/

/-- Exact statutory leaves pinned from `RoFiscal.Generated.CF.T11`, `T12`, and `T13`. -/
private def art496_503Pins : List (Nat × Nat × Nat) := [
  -- Title X (Arts. 496, 497, 498)
  (49600, 100, 0xaf5a2bff606706dbf965e279305a5fc3aee660533e2202b63ef8fec326e70b45),
  (49600, 200, 0x115b964bf7af2b21ad4d05b8b695735dfa9cf99964bfb93b6d59c301ad9c6f8d),
  (49700,   0, 0x5fc9f9752b40380b18b7568dab22c4cdbf2c39c8b359dd635f539c077d566918),
  (49800, 100, 0x136d38af6a4c2269ab1f8e0fb33cc11a11ca09bbbe53a13fbc7aaead71be0c20),
  (49800, 101, 0x20b303cf569d5fbf926a9280b5f1a74d32aa9da44b5a3a1d83fe6b816b3070e6),
  (49800, 102, 0x2d510fe1e75e81d074db323df41a8240cb06929cdf79438fc1b07dd8c4ff45fe),
  (49800, 103, 0x22158a61906842f3f004244e5b595f589a36a701de385f8f4a2f71866e6e682d),
  (49800, 104, 0x634e0363a5d6be8bfd9163c838a4a62ad070fead144aa6c0f19747a7b9fa6e7e),
  (49800, 200, 0x635555454da0d172af4e82f11b635d8d107616cfa44226163db5ba18e5a78864),
  (49800, 201, 0xbd72cf4bc7ceeb8a2b6a77d12a6471359c1cf7e18105570f1b5019996be3ea9b),
  (49800, 202, 0xc4d964fed7196b99b30cafef2da20b0c4eed0ebfcf2f27b102b99586fe05a364),
  (49800, 300, 0xd8926ef537b9594247cbaeea867e4e46761ace62213a9850f8bf7b2bb9ded4f1),
  (49800, 400, 0x0dba9f6adf2614ca22d02b091a97b8e7c4f80934ed8270e8e1a2fa890bf071d7),
  -- Title X^1 (Arts. 500^1, 500^2, 500^3)
  (50001, 100, 0x49ca733aa38e26e6319edd6462aa419f35834e96244ab71147c25c672602b0f5),
  (50001, 200, 0xfa40bb842f694197b681a25a6f11cf1bc85d16cc8461687ea56058115fdea60b),
  (50002,   0, 0x379155e8684d80424462427552c68879fd9bb5b3806753459c12128e7c68a0a1),
  (50003, 100, 0x8454f1ca818313e5e82ba6b491980d2b15ca5cefedea8fbdcc55a1b74ba12697),
  (50003, 200, 0x6083aaa57d314d4e6882d181bafcae54fb7a0127c59ddd4098f167607426d410),
  (50003, 300, 0x4a08d6768c650680c491cfc8b7c1b94dc920b1db8cd4b71d364b0b44e168b19c),
  (50003, 400, 0x92acafe2ce5d093c98a0c31b5f7cc818932ce47cb15b43ef2cfa0f127d0b5f9c),
  (50003, 500, 0x01d1f5ba67b943caf0fa9fa7810c409545ab6cfb93a3c3c21449a702dad1c2c5),
  -- Title XI (Arts. 501, 502, 503)
  (50100,   0, 0x61efe166d2be3d5693d35fd50d5250aa13811b7ae6abea7e6dcb707d9b7c9d4c),
  (50200, 100, 0x5e13f93780db95b09a3467f10c09ed16cbb947353dcd3b1839a5c77ed2c903e9),
  (50200, 101, 0x08c0b0444d308af5900318fcb15d552b32313fae542895b8afed5927ebb5e131),
  (50200, 200, 0xdee6385aac54cbf0495709c4c1f8fd1892c75c926246360bf9e07c47003cd9b5),
  (50200, 300, 0xb7ad7369cedca53c18532bbb6dab46ab0c20a65270a28856364d8e85631f316a),
  (50300,   0, 0xd3c818a3185ba604e25d25acffc10b16f71ca54dc1c9b40220e9e52aa37a724d)
]

private def pinMatchesTree (art para sha : Nat) : Bool :=
  let treeOpt :=
    if art < 50001 then RoFiscal.Generated.CF.T11.tree.find art
    else if art < 50100 then RoFiscal.Generated.CF.T12.tree.find art
    else RoFiscal.Generated.CF.T13.tree.find art
  match treeOpt with
  | none => false
  | some rec =>
      if para == 0 then rec.textSha == sha
      else
        match rec.paras.find para with
        | none => false
        | some pr => pr.textSha == sha

/-- Kernel-checked verification that all 27 active statutory leaves across `T11` (Arts. 496-498),
    `T12` (Arts. 500^1-500^3) and `T13` (Arts. 501-503) match the pinned 10 Dec 2026 corpus. -/
theorem art496_503_corpus_pins_verified :
    art496_503Pins.all (fun (a, p, s) => pinMatchesTree a p s) = true := by
  decide +kernel

/-! ## 2. Statutory Constants & Helpers -/

/-- `Art. 498(1)(a)` rate: `0.5%` on own-patrimony net construction value. -/
def rateTitleXOwnNet : Rat := 5 / 1000

/-- `Art. 498(1)(b)` rate: `0.25%` on public/private state/UAT domain contractual construction value. -/
def rateTitleXPublicDomainContract : Rat := 25 / 10000

/-- First year whose Title X and Title X^1 wording the corpus holds. The rules compare the year number with
    it, so a statement about every later year needs no calendar arithmetic. -/
def titleXFirstCoveredYear : Nat := 2025

/-- The answer for a year before `titleXFirstCoveredYear`. -/
def titleXBeforeCoverage : Blocker := .beforeCoverage (ymd titleXFirstCoveredYear 1 1)

/-- Title X^1 rate of a tax year (`Art. 500^2`), read from the schedule `highValueGoodsTaxRate` on 1 January
    of that year: `0.3%` for 2025 and `0.9%` from 2026 (`Legea nr. 239/2025 Art. XII pct. 51`). A tax year
    before the schedule starts is blocked with `beforeCoverage`. -/
private def titleX1RateForYear (taxYear : Nat) : Verdict Rat :=
  Core.Verdict.bind (Parameters.Profit.highValueGoodsTaxRate.eval (ymd taxYear 1 1)) fun rate =>
    .value rate.toRat

/-- `Art. 500^1(1)(a)` & `Art. 500^2(a)` residential building threshold: `2,500,000 lei`. -/
def thresholdBuildingTitleX1Lei : Rat := 2500000

/-- `Art. 500^1(1)(b)` & `Art. 500^2(b)` passenger car acquisition threshold: `375,000 lei`. -/
def thresholdCarTitleX1Lei : Rat := 375000

private def fiscalYearMonth (startYear startMonth offset : Nat) : Int × Nat :=
  let total := (startMonth - 1) + offset
  ((startYear + total / 12 : Nat), total % 12 + 1)

private def fiscalYearEndDay (startYear startMonth : Nat) : Day :=
  let (ey, em) := fiscalYearMonth startYear startMonth 12
  ymd ey em 1 - 1

/-! ## 3. Rule 1 — Title X Taxpayer Scope, Group 1 Construction Definition & Contractual Investment Exclusions (`Arts. 496, 497, 498(1^1),(1^3),(1^4)`, `HG Titlul X pct. 1-2`) -/

/-- Disjoint taxpayer legal category under `Art. 496(1)`. -/
inductive Art496TaxpayerCategory where
  | romanianLegalPersonCommercial
  | foreignLegalPersonWithRoPermanentEstablishment
  | euLawCompanySeatInRo
  | publicInstitutionExempt
  | nationalResearchInstituteExempt
  | nonProfitAssociationOrFoundationExempt
  | foreignLegalPersonWithoutRoPermanentEstablishment
  | euLawCompanySeatOutsideRoWithoutRoPermanentEstablishment
  | naturalPersonNotInScope
  | unknown
deriving DecidableEq, Repr

/-- Leasing arrangement under `Art. 496(2)`. -/
inductive Art496LeaseMode where
  | noLease
  | financialLeasing
  | operatingLeasing
deriving DecidableEq, Repr

/-- Party bearing construction tax liability under `Art. 496(2)`. -/
inductive Art496LiableLeaseParty where
  | ownerOrRightHolderDirect
  | lesseeFinancialLeasingArt496_2
  | lessorOperatingLeasingArt496_2
  | notApplicableOutOfScope
deriving DecidableEq, Repr

/-- Territorial location of the construction (`Art. 498(1^1)`). -/
inductive Art498TerritorialLocation where
  | romanianLandOrInlandWaters
  | romanianTerritorialSeaExcludedArt498_1_1
  | outsideRomaniaExcludedArt498_1_1
deriving DecidableEq, Repr

/-- Title IX building tax / building fee status of the construction (`Art. 498(1)` & `(1^4)`). -/
inductive Art498TitleIXBuildingStatus where
  | subjectToTitleIXBuildingTaxOrFee
  | exemptFromTitleIXBuildingTaxOrFeeArt498_1_4
  | notSubjectToTitleIXBuildingTaxOrFee
deriving DecidableEq, Repr

/-- Holding basis of the asset (`Art. 498(1)(a)` vs `(1)(b)` vs `(1^3)`). -/
inductive Art498HoldingBasis where
  | ownPatrimonyOnBalanceSheetArt498_1_a
  | ownPatrimonyOffBalanceSheetHg2_1
  | publicOrPrivateDomainStateOrUatContractArt498_1_b
  | investmentInContractuallyUsedConstructionArt498_1_3
      (resultingConstructionInStateOrUatDomainCoveredByRight : Option Bool := none)
deriving DecidableEq, Repr

/-- Resulting Title X rate bucket for a single construction asset. -/
inductive Art498RateBucket where
  | rate0_5PctOwnNetValueArt498_1_a
  | rate0_25PctPublicDomainContractArt498_1_b
  | exemptOrExcludedZeroTax
deriving DecidableEq, Repr

/-- Result of `evalArt496And497ConstructionScopeAndAssetEligibility`.
    Asset-level flags are `Option Bool` (`none` when taxpayer is out of scope or when a prior
    decisive exclusion settles non-taxability without asserting untested asset facts). -/
structure Art496_497ScopeResult where
  taxpayerInScopeArt496 : Bool
  liablePartyArt496_2 : Art496LiableLeaseParty
  qualifiesAsArt497Construction : Option Bool
  excludedAsUnmaterializedInvestmentArt498_1_3 : Option Bool
  excludedTerritoriallyArt498_1_1 : Option Bool
  excludedByTitleIXTaxOrExemptionArt498_1_4 : Option Bool
  subjectToTitleXConstructionTax : Bool
  rateBucket : Art498RateBucket
deriving DecidableEq, Repr

/-- Evaluates `Art. 496(1)-(2)`, `Art. 497` (`HG Titlul X pct. 1(1)-(2)`), `Art. 498(1^1)`, `(1^3)`, `(1^4)`,
    and `HG Titlul X pct. 2(1)` for a taxpayer and construction asset:
    - Avoids certifying false asset-level facts when the taxpayer is excluded (`Option.none`).
    - Resolves decisive exclusions (HG Titlul X pct. 1(1) scrapped mineral-resource constructions under
      IFRS sector depreciation policy, pct. 1(2) WIP, explicit non-materialization by prior FY-end under
      Art. 498(1^3), territorial exclusion, Title IX exclusion, off-balance-sheet exclusion) BEFORE requesting
      missing Group 1 catalogue or materialization evidence.
    - Requires establishing that a materialized contractual investment's resulting construction itself belongs
      to the state/UAT public or private domain and is covered by the qualifying right before assigning 0.25%
      under `Art. 498(1)(b)`.
    - The answer is for a fiscal year that starts from `Art499.constructionTaxFirstCoveredYear` to
      `Art499.constructionTaxLastYear`. When `fiscalYearStartYear` is given, another year is refused
      (`OUG nr. 54/2026 art. 11`). -/
def evalArt496And497ConstructionScopeAndAssetEligibility
    (taxpayerKind : Art496TaxpayerCategory)
    (leaseMode : Art496LeaseMode)
    (inCatalogueGroup1Art497 : Option Bool)
    (isWorkInProgressTangibleAssetHg1_2 : Bool)
    (isScrappedMineralExtractionAssetUnderIfrsSectorPolicyHg1_1 : Bool)
    (holdingBasis : Art498HoldingBasis)
    (investmentMaterializedIntoArt497ByPriorFiscalYearEnd : Option Bool)
    (location : Art498TerritorialLocation)
    (titleIXStatus : Art498TitleIXBuildingStatus)
    (fiscalYearStartYear : Option Nat := none) :
    Verdict Art496_497ScopeResult :=
  Core.Verdict.bind (Art499.evalConstructionTaxYearCoverage fiscalYearStartYear) fun _ =>
  let inScopeOpt : Option Bool :=
    match taxpayerKind with
    | .romanianLegalPersonCommercial | .foreignLegalPersonWithRoPermanentEstablishment | .euLawCompanySeatInRo => some true
    | .publicInstitutionExempt | .nationalResearchInstituteExempt | .nonProfitAssociationOrFoundationExempt
    | .foreignLegalPersonWithoutRoPermanentEstablishment | .euLawCompanySeatOutsideRoWithoutRoPermanentEstablishment | .naturalPersonNotInScope => some false
    | .unknown => none
  match inScopeOpt with
  | none => .blocked (.missing [FactKey.inputFact "taxpayer_kind" []])
  | some false =>
      .value ⟨false, .notApplicableOutOfScope, none, none, none, none, false, .exemptOrExcludedZeroTax⟩
  | some true =>
      let liableParty : Art496LiableLeaseParty :=
        match leaseMode with
        | .noLease => .ownerOrRightHolderDirect
        | .financialLeasing => .lesseeFinancialLeasingArt496_2
        | .operatingLeasing => .lessorOperatingLeasingArt496_2
      let terrExcl := location != .romanianLandOrInlandWaters
      let t9Excl := titleIXStatus != .notSubjectToTitleIXBuildingTaxOrFee
      let offBalExcl := holdingBasis == .ownPatrimonyOffBalanceSheetHg2_1
      -- HG Titlul X pct. 1(1)-(2): WIP and scrapped (casated) oil/gas/mineral-extraction assets under IFRS sector depreciation policy are NOT Art. 497 constructions.
      let hg1Excl := isWorkInProgressTangibleAssetHg1_2 || isScrappedMineralExtractionAssetUnderIfrsSectorPolicyHg1_1
      let isContractInv :=
        match holdingBasis with
        | .investmentInContractuallyUsedConstructionArt498_1_3 _ => true
        | _ => false
      let art497Known : Option Bool :=
        if hg1Excl then some false else inCatalogueGroup1Art497
      let invUnmatKnown : Option Bool :=
        if isContractInv then investmentMaterializedIntoArt497ByPriorFiscalYearEnd.map (fun b => !b)
        else some false
      let qualifiesKnown : Option Bool :=
        match art497Known, invUnmatKnown with
        | some false, _ | _, some true => some false
        | some true, some false => some true
        | _, _ => none
      -- Resolve any decisive exclusion FIRST without asking irrelevant missing facts.
      if qualifiesKnown == some false || terrExcl || t9Excl || offBalExcl then
        .value {
          taxpayerInScopeArt496 := true
          liablePartyArt496_2 := liableParty
          qualifiesAsArt497Construction := qualifiesKnown
          excludedAsUnmaterializedInvestmentArt498_1_3 := invUnmatKnown
          excludedTerritoriallyArt498_1_1 := some terrExcl
          excludedByTitleIXTaxOrExemptionArt498_1_4 := some t9Excl
          subjectToTitleXConstructionTax := false
          rateBucket := .exemptOrExcludedZeroTax
        }
      else
        match art497Known with
        | none => .blocked (.missing [FactKey.inputFact "in_catalogue_group1_art497" []])
        | some _ =>
            match invUnmatKnown with
            | none => .blocked (.missing [FactKey.inputFact "investment_materialized_into_art497_by_prior_fiscal_year_end" []])
            | some _ =>
                let bucketV : Verdict Art498RateBucket :=
                  match holdingBasis with
                  | .publicOrPrivateDomainStateOrUatContractArt498_1_b =>
                      .value .rate0_25PctPublicDomainContractArt498_1_b
                  | .investmentInContractuallyUsedConstructionArt498_1_3 resultingInDomainCoveredOpt =>
                      -- OUG 21/2025 Art. I / Art. 498(1)(a)-(b), (1^3): 0.25% requires the resulting construction itself
                      -- to belong to the state/UAT public or private domain and be covered by the qualifying right;
                      -- separately owned additions or private contracts fall under 0.5% (1)(a).
                      match resultingInDomainCoveredOpt with
                      | none =>
                          .blocked (.missing [FactKey.inputFact "holding_basis_investment_in_contractually_used_construction_art498_1_3_resulting_construction_in_state_or_uat_domain_covered_by_right" []])
                      | some true => .value .rate0_25PctPublicDomainContractArt498_1_b
                      | some false => .value .rate0_5PctOwnNetValueArt498_1_a
                  | _ => .value .rate0_5PctOwnNetValueArt498_1_a
                Core.Verdict.bind bucketV fun bucket =>
                  .value {
                    taxpayerInScopeArt496 := true
                    liablePartyArt496_2 := liableParty
                    qualifiesAsArt497Construction := some true
                    excludedAsUnmaterializedInvestmentArt498_1_3 := some false
                    excludedTerritoriallyArt498_1_1 := some false
                    excludedByTitleIXTaxOrExemptionArt498_1_4 := some false
                    subjectToTitleXConstructionTax := true
                    rateBucket := bucket
                  }

/-! ## 4. Rule 2 — Title X Taxable Base, 0.5%/0.25% Tax, Mid-Year Value Changes, Proration & Title II CIT Deductibility (`Art. 498(1)-(4)`, `HG Titlul X pct. 2`) -/

/-- Entity lifecycle for `Art. 498(2^1)` and `(2^2)`. -/
inductive Art498Lifecycle where
  | ongoing
  | ceasing (cessationDay : Day)
  | newEntity (registrationDay : Day)
deriving DecidableEq, Repr

/-- Inputs for `evalArt498ConstructionBaseMidYearAndCitDeductibility`.
    `ownPatrimonyGrossBookLei` is the starting gross debit balance of own-patrimony Group 1 accounts.
    Off-balance-sheet amounts (`HG Titlul X pct. 2(1)`) and unmaterialized contractual investments
    (`Art. 498(1^3)`) are subtracted from `ownPatrimonyGrossBookLei` ONLY when confirmed as included
    in that starting pool; if reported outside the starting pool (`some false`), they are excluded
    without reducing the on-balance-sheet pool; if positive and inclusion is omitted (`none`), the
    rule blocks and asks explicitly. -/
structure Art498AssessmentFacts where
  startYear : Nat
  startMonth : Nat
  art16_5EligibilityConfirmedIfModifiedFiscalYear : Option Bool
  lifecycle : Art498Lifecycle
  ownPatrimonyGrossBookLei : Rat
  ownPatrimonyAccumulatedDepreciationLei : Rat
  bookValueOfTitleIXTaxedOrExemptBuildingsHg2_2Lei : Rat := 0
  accumulatedDepreciationOfTitleIXExcludedBuildingsLei : Rat := 0
  offBalanceSheetExcludedHg2_1Lei : Rat := 0
  offBalanceSheetIncludedInStartingPool : Option Bool := none
  publicDomainContractValueNotSubjectToTitleIXLei : Rat := 0
  unmaterializedContractualInvestmentsExcludedArt498_1_3Lei : Rat := 0
  unmaterializedInvestmentsIncludedInStartingPool : Option Bool := none
  currentYearOwnNetValueIncreaseLei : Rat := 0
  currentYearOwnNetValueDecreaseLei : Rat := 0
deriving DecidableEq, Repr

/-- Result of `evalArt498ConstructionBaseMidYearAndCitDeductibility`. -/
structure Art498AssessmentResult where
  fiscalYearStartDay : Day
  fiscalYearEndDay : Day
  observationDay : Day
  ownPatrimonyNetBaseArt498_1_aLei : Rat
  publicDomainBaseArt498_1_bLei : Rat
  annualTaxAt0_5PctLei : Rat
  annualTaxAt0_25PctLei : Rat
  fullAnnualConstructionTaxLei : Rat
  prorationDays : Nat
  assessedConstructionTaxLei : Rat
  currentYearRecalculatedForValueChangesArt498_2 : Bool
  nextYearCarriedOwnNetBaseArt498_2Lei : Option Rat
  deductibleExpenseUnderTitleIIArt498_3 : Bool
  deductibleAmountTitleIIArt498_3Lei : Rat
  /-- True for a fiscal year that starts in the last year of the construction tax (`Art499.constructionTaxLastYear`). -/
  titleXRepealedForNextYearIfStart2026 : Bool
deriving DecidableEq, Repr

/-- Evaluates `Art. 498(1)-(4)` and `HG Titlul X pct. 2(1)-(2)`:
    - A year before `titleXFirstCoveredYear` is before coverage: the stored Title X starts with fiscal year 2025
      (`Art. 498(4)`, `OUG nr. 156/2024 Art. LXIV pct. 17`). Checks the repeal of Title X (`Art499.constructionTaxLastYear`),
      and requires `Art. 16(5)` modified-FY confirmation when `startMonth > 1`.
    - Computes `0.5%` on own-patrimony net book value: gross minus accumulated depreciation minus the net
      accounting value of Title IX-taxed/exempt buildings (`bookValueOfTitleIXTaxedOrExemptBuildingsHg2_2Lei -
      accumulatedDepreciationOfTitleIXExcludedBuildingsLei`, preventing double deduction under `HG pct. 2(2)`)
      minus off-balance-sheet items (`HG pct. 2(1)`) minus `Art. 498(1^3)` unmaterialized contractual investments,
      plus `0.25%` on public/private domain contractual value (`Art. 498(1)(b)`).
    - Enforces `Art. 498(2)`: current-year value increases/decreases NEVER recalculate current-year tax; carries
      them into `nextYearCarriedOwnNetBaseArt498_2Lei` (returning `none` on ceasing entities and blocking impossible
      net decreases exceeding `ownNet + increase`).
    - Applies `Art. 498(2^1)` cessation proration and `Art. 498(2^2)` new-entity 30th-day observation + proration.
    - Certifies Title II CIT expense deductibility under `Art. 498(3)`. -/
def evalArt498ConstructionBaseMidYearAndCitDeductibility (inp : Art498AssessmentFacts) :
    Verdict Art498AssessmentResult :=
  if inp.startYear < titleXFirstCoveredYear then
    .blocked titleXBeforeCoverage
  else if Art499.constructionTaxLastYear < inp.startYear then
    .blocked (.outOfScope 4962027)
  else if inp.startMonth < 1 || 12 < inp.startMonth then
    .blocked (.conflict 49840 49840)
  else if inp.ownPatrimonyGrossBookLei < 0 || inp.ownPatrimonyAccumulatedDepreciationLei < 0 ||
          inp.bookValueOfTitleIXTaxedOrExemptBuildingsHg2_2Lei < 0 ||
          inp.accumulatedDepreciationOfTitleIXExcludedBuildingsLei < 0 ||
          inp.bookValueOfTitleIXTaxedOrExemptBuildingsHg2_2Lei < inp.accumulatedDepreciationOfTitleIXExcludedBuildingsLei ||
          inp.ownPatrimonyAccumulatedDepreciationLei < inp.accumulatedDepreciationOfTitleIXExcludedBuildingsLei ||
          inp.offBalanceSheetExcludedHg2_1Lei < 0 ||
          inp.publicDomainContractValueNotSubjectToTitleIXLei < 0 ||
          inp.unmaterializedContractualInvestmentsExcludedArt498_1_3Lei < 0 ||
          inp.currentYearOwnNetValueIncreaseLei < 0 || inp.currentYearOwnNetValueDecreaseLei < 0 then
    .blocked (.conflict 49812 49812)
  else
    let fy16_5V : Verdict Unit :=
      if inp.startMonth == 1 then .value ()
      else
        match inp.art16_5EligibilityConfirmedIfModifiedFiscalYear with
        | none => .blocked (.missing [FactKey.inputFact "inp_art16_5_eligibility_confirmed_if_modified_fiscal_year" []])
        | some true => .value ()
        | some false => .blocked (.conflict 49840 49840)
    Core.Verdict.bind fy16_5V fun _ =>
      -- Subtract off-balance-sheet (HG pct. 2(1)) and unmaterialized contractual investments (Art. 498(1^3))
      -- ONLY when confirmed as included in the starting gross pool; require explicit pool-inclusion confirmation
      -- when positive so amounts reported separately outside the starting balance are never double-excluded.
      let effOffBalV : Verdict Rat :=
        if inp.offBalanceSheetExcludedHg2_1Lei == 0 then .value 0
        else
          match inp.offBalanceSheetIncludedInStartingPool with
          | none => .blocked (.missing [FactKey.inputFact "inp_off_balance_sheet_included_in_starting_pool" []])
          | some true => .value inp.offBalanceSheetExcludedHg2_1Lei
          | some false => .value 0
      Core.Verdict.bind effOffBalV fun effOffBal =>
        let effUnmatV : Verdict Rat :=
          if inp.unmaterializedContractualInvestmentsExcludedArt498_1_3Lei == 0 then .value 0
          else
            match inp.unmaterializedInvestmentsIncludedInStartingPool with
            | none => .blocked (.missing [FactKey.inputFact "inp_unmaterialized_investments_included_in_starting_pool" []])
            | some true => .value inp.unmaterializedContractualInvestmentsExcludedArt498_1_3Lei
            | some false => .value 0
        Core.Verdict.bind effUnmatV fun effUnmat =>
          let effectiveTitleIXDeduction :=
            inp.bookValueOfTitleIXTaxedOrExemptBuildingsHg2_2Lei -
            inp.accumulatedDepreciationOfTitleIXExcludedBuildingsLei
          let deductions := inp.ownPatrimonyAccumulatedDepreciationLei +
                            effectiveTitleIXDeduction +
                            effOffBal +
                            effUnmat
          if inp.ownPatrimonyGrossBookLei < deductions then
            .blocked (.conflict 49812 49812)
          else
            let ownNet := inp.ownPatrimonyGrossBookLei - deductions
            let pubBase := inp.publicDomainContractValueNotSubjectToTitleIXLei
            let taxOwn := ownNet * rateTitleXOwnNet
            let taxPub := pubBase * rateTitleXPublicDomainContract
            let fullAnnual := taxOwn + taxPub
            let fyStart := ymd (inp.startYear : Int) inp.startMonth 1
            let fyEnd := fiscalYearEndDay inp.startYear inp.startMonth
            let lifeAndCarryV : Verdict (Day × Nat × Rat × Option Rat) :=
              match inp.lifecycle with
              | .ongoing =>
                  let carriedRaw := ownNet + inp.currentYearOwnNetValueIncreaseLei - inp.currentYearOwnNetValueDecreaseLei
                  if carriedRaw < 0 then .blocked (.conflict 49812 49812)
                  else .value (fyStart - 1, 365, fullAnnual, some carriedRaw)
              | .ceasing cessDay =>
                  if cessDay < fyStart || fyEnd < cessDay then
                    .blocked (.conflict 49821 4993)
                  else
                    let d := Int.toNat (cessDay - fyStart + 1)
                    .value (fyStart - 1, d, fullAnnual * (d : Rat) / 365, none)
              | .newEntity regDay =>
                  if regDay < fyStart || fyEnd < regDay then
                    .blocked (.conflict 49822 4994)
                  else
                    let obs := regDay + 29
                    if fyEnd < obs then
                      -- Day 30 falls outside the first fiscal year (no year-end inventory established at fyEnd):
                      -- zero first-FY tax and withhold next-year carry-forward (`none`).
                      .value (obs, 0, 0, none)
                    else if obs == fyEnd then
                      -- Day 30 falls exactly on fiscal year-end (e.g. 2 Dec -> 31 Dec or 1 Jun -> 30 Jun):
                      -- `ownNet` already is the closing year-end balance, so carry `ownNet` once without re-applying movements.
                      let d := Int.toNat (fyEnd - regDay + 1)
                      .value (obs, d, fullAnnual * (d : Rat) / 365, some ownNet)
                    else
                      let carriedRaw := ownNet + inp.currentYearOwnNetValueIncreaseLei - inp.currentYearOwnNetValueDecreaseLei
                      if carriedRaw < 0 then .blocked (.conflict 49812 49812)
                      else
                        let d := Int.toNat (fyEnd - regDay + 1)
                        .value (obs, d, fullAnnual * (d : Rat) / 365, some carriedRaw)
            Core.Verdict.bind lifeAndCarryV fun (obsDay, pDays, assessed, carriedNextOpt) =>
              .value {
                fiscalYearStartDay := fyStart
                fiscalYearEndDay := fyEnd
                observationDay := obsDay
                ownPatrimonyNetBaseArt498_1_aLei := ownNet
                publicDomainBaseArt498_1_bLei := pubBase
                annualTaxAt0_5PctLei := taxOwn
                annualTaxAt0_25PctLei := taxPub
                fullAnnualConstructionTaxLei := fullAnnual
                prorationDays := pDays
                assessedConstructionTaxLei := assessed
                currentYearRecalculatedForValueChangesArt498_2 := false
                nextYearCarriedOwnNetBaseArt498_2Lei := carriedNextOpt
                deductibleExpenseUnderTitleIIArt498_3 := true
                deductibleAmountTitleIIArt498_3Lei := assessed
                titleXRepealedForNextYearIfStart2026 := inp.startYear == Art499.constructionTaxLastYear
              }

/-! ## 5. Rule 3 — Title X^1 Special Tax on High-Value Buildings & Cars, CPF Art. 47 Communication & Inter-Authority Duties (`Arts. 500^1–500^3`) -/

/-- Co-ownership allocation policy for `Art. 500^1(1)(a)` / `Art. 500^2(a)` (matches `TitleIIs1_Xs1.CoOwnershipPolicy`,
    exposing BOTH the literal building-level pro-rata excess `(V - 2,500,000) * share` AND the alternative per-owner threshold reading,
    while blocking unresolved co-ownership). -/
inductive Art500CoOwnershipPolicy where
  | soleOwner
  | coOwnedUnresolvedPolicy
  | proRataBuildingExcess (sharePct : Rat)
  | perOwnerShareThreshold (sharePct : Rat)
deriving DecidableEq, Repr

/-- Scenario selector for `Art. 500^1–500^3`. -/
inductive Art500SpecialTaxScenario where
  | residentialBuildingArt500_1_a
      (taxYear : Nat)
      (ownerIsNaturalPersonOnDec31PriorYear : Bool)
      (isResidentialInRomaniaArt453_f : Bool)
      (communicatedArt457TaxableValueLei : Option Rat)
      (noticeHasAllFiveStatutoryElementsArt500_1_1_a : Option Bool)
      (communicatedUnderCpfArt47 : Option Bool)
      (coOwnership : Art500CoOwnershipPolicy)
  | passengerCarArt500_1_b
      (taxYear : Nat)
      (ownerIsNaturalOrLegalPerson : Bool)
      (registeredOrEnrolledInRomania : Bool)
      (individualAcquisitionValueLei : Rat)
      (handoverYear : Nat)
      (ownerIsLegalPersonForCompetence : Bool := false)
deriving DecidableEq, Repr

/-- Competent central ANAF office for filing under `Art. 500^3(2)`. -/
inductive Art500FilingOfficeCompetence where
  | centralTaxAuthorityAtDomicileArt500_3_2_a
  | centralTaxAuthorityAtDomicileArt500_3_2_b
  | centralTaxAuthorityAtRegisteredOfficeArt500_3_2_b
  | notApplicableZeroTax
deriving DecidableEq, Repr

/-- Result of `evalArt500SpecialHighValueAssetTax`.
    Under `OPANAF 3738/2024` (instructions 10.1.4) and `OPANAF 917/2026` (Form 216 III.1.B rows 3-4),
    `taxable`, `excessBaseLei`, `specialTaxDueLei`, deadlines and `competentFilingOfficeArt500_3_2` ALWAYS
    reflect the statutory Form 216 pro-rata building-excess calculation; when `perOwnerShareThreshold` is
    selected, the alternative share-first threshold calculation is isolated in the hypothetical sensitivity fields. -/
structure Art500SpecialTaxResult where
  taxable : Bool
  rateApplied : Rat
  excessBaseLei : Rat
  specialTaxDueLei : Rat
  hypotheticalShareFirstExcessBaseLei : Option Rat
  hypotheticalShareFirstTaxLei : Option Rat
  prorationAppliedArt500_3_1 : Bool
  localAuthorityNoticeStatutoryDeadlineDay : Option Day
  localAuthorityNoticeEffectiveDeadlineDay : Option Day
  localAuthorityMustRequestAnafAndTransmitArt500_1_2 : Bool
  filingAndPaymentStatutoryDeadlineDay : Option Day
  filingAndPaymentEffectiveDeadlineDay : Option Day
  competentFilingOfficeArt500_3_2 : Art500FilingOfficeCompetence
  stateBudgetAnafCpfLaw207_2015Art500_3_4 : Bool
  formAndInterAuthorityProcedureByAnafPresidentOrderArt500_3_5 : Bool
deriving DecidableEq, Repr

/-- Evaluates `Arts. 500^1–500^3` (`0.3%` in 2025, `0.9%` from 2026 under `Legea 239/2025`, a tax year before 2025 is before coverage):
    - Checks contradictions and known notice failures BEFORE shortcuts or missing-evidence prompts.
    - For residential buildings (`> 2,500,000 lei`): verifies all 5 mandatory notice elements AND `CPF Art. 47`
      communication, preserves statutory Form 216 (`OPANAF 3738/2024` instr. 10.1.4 / `OPANAF 917/2026` III.1.B rows 3-4)
      pro-rata building-excess liability, 30 September deadline and domicile ANAF competence across both co-ownership
      policies while isolating `perOwnerShareThreshold` in dedicated hypothetical sensitivity fields (and blocking
      `.coOwnedUnresolvedPolicy` on `disputed 50002`).
    - For passenger cars (`> 375,000 lei`): rejects contradictory non-person legal-person inputs before shortcuts,
      checks Romanian registration and the 5-year handover window (`handoverYear ≤ taxYear ≤ handoverYear + 4`)
      with zero proration (`Art. 500^3(1)`), 31 December filing/payment, and domicile vs registered-office ANAF competence. -/
def evalArt500SpecialHighValueAssetTax (scenario : Art500SpecialTaxScenario) :
    Verdict Art500SpecialTaxResult :=
  match scenario with
  | .residentialBuildingArt500_1_a taxYear isNat isResRo valOpt elem5Opt cpf47Opt coOwn =>
      let badCoOwnShare : Bool :=
        match coOwn with
        | .proRataBuildingExcess pct | .perOwnerShareThreshold pct => pct ≤ 0 || 100 < pct
        | _ => false
      if taxYear < titleXFirstCoveredYear then
        .blocked titleXBeforeCoverage
      else if badCoOwnShare then
        .blocked (.conflict 50001 50001)
      else if !isNat || !isResRo then
        .value ⟨false, 0, 0, 0, none, none, false, none, none, false, none, none, .notApplicableZeroTax, true, true⟩
      else
        match valOpt with
        | none =>
            .blocked (.missing [FactKey.inputFact "scenario_residential_building_art500_1_a_communicated_art457_taxable_value_lei" []])
        | some valLei =>
            if valLei < 0 then
              .blocked (.conflict 50001 50001)
            else if valLei ≤ thresholdBuildingTitleX1Lei then
              .value ⟨false, 0, 0, 0, none, none, false, none, none, false, none, none, .notApplicableZeroTax, true, true⟩
            else
              Core.Verdict.bind (titleX1RateForYear taxYear) fun rate =>
                -- Check known notice failures (some false) BEFORE missing-evidence prompts (none).
                match elem5Opt, cpf47Opt with
                | some false, _ | _, some false => .blocked (.conflict 50001 47)
                | none, _ | _, none =>
                    let mf :=
                      (if elem5Opt.isNone then [FactKey.inputFact "scenario_residential_building_art500_1_a_notice_has_all_five_statutory_elements_art500_1_1_a" []] else []) ++
                      (if cpf47Opt.isNone then [FactKey.inputFact "scenario_residential_building_art500_1_a_communicated_under_cpf_art47" []] else [])
                    .blocked (.missing mf)
                | some true, some true =>
                    let basesV : Verdict (Rat × Option Rat) :=
                      match coOwn with
                      | .soleOwner => .value (valLei - thresholdBuildingTitleX1Lei, none)
                      | .coOwnedUnresolvedPolicy => .blocked (.disputed 50002)
                      | .proRataBuildingExcess pct =>
                          .value ((valLei - thresholdBuildingTitleX1Lei) * pct / 100, none)
                      | .perOwnerShareThreshold pct =>
                          let statExcess := (valLei - thresholdBuildingTitleX1Lei) * pct / 100
                          let shareVal := valLei * pct / 100
                          let hypExcess := if shareVal ≤ thresholdBuildingTitleX1Lei then 0 else shareVal - thresholdBuildingTitleX1Lei
                          .value (statExcess, some hypExcess)
                    Core.Verdict.bind basesV fun (excess, hypExcessOpt) =>
                      let statMay30 := ymd (taxYear : Int) 5 30
                      let statSep30 := ymd (taxYear : Int) 9 30
                      Core.Verdict.bind (evalNextWorkingDayVerdict statMay30) fun effMay30 =>
                        Core.Verdict.bind (evalNextWorkingDayVerdict statSep30) fun effSep30 =>
                          let tax := excess * rate
                          let hypTaxOpt := hypExcessOpt.map (fun h => h * rate)
                          .value {
                            taxable := true
                            rateApplied := rate
                            excessBaseLei := excess
                            specialTaxDueLei := tax
                            hypotheticalShareFirstExcessBaseLei := hypExcessOpt
                            hypotheticalShareFirstTaxLei := hypTaxOpt
                            prorationAppliedArt500_3_1 := false
                            localAuthorityNoticeStatutoryDeadlineDay := some statMay30
                            localAuthorityNoticeEffectiveDeadlineDay := some effMay30
                            localAuthorityMustRequestAnafAndTransmitArt500_1_2 := true
                            filingAndPaymentStatutoryDeadlineDay := some statSep30
                            filingAndPaymentEffectiveDeadlineDay := some effSep30
                            competentFilingOfficeArt500_3_2 := .centralTaxAuthorityAtDomicileArt500_3_2_a
                            stateBudgetAnafCpfLaw207_2015Art500_3_4 := true
                            formAndInterAuthorityProcedureByAnafPresidentOrderArt500_3_5 := true
                          }
  | .passengerCarArt500_1_b taxYear isPerson isRegRo acqLei handoverYear isLegalPerson =>
      if taxYear < titleXFirstCoveredYear then
        .blocked titleXBeforeCoverage
      else if acqLei < 0 || (!isPerson && isLegalPerson) then
        .blocked (.conflict 50001 50001)
      else if !isPerson || !isRegRo || acqLei ≤ thresholdCarTitleX1Lei ||
              taxYear < handoverYear || handoverYear + 4 < taxYear then
        .value ⟨false, 0, 0, 0, none, none, false, none, none, false, none, none, .notApplicableZeroTax, true, true⟩
      else
        Core.Verdict.bind (titleX1RateForYear taxYear) fun rate =>
          let statDec31 := ymd (taxYear : Int) 12 31
          Core.Verdict.bind (evalNextWorkingDayVerdict statDec31) fun effDec31 =>
            let excess := acqLei - thresholdCarTitleX1Lei
            let tax := excess * rate
            .value {
              taxable := true
              rateApplied := rate
              excessBaseLei := excess
              specialTaxDueLei := tax
              hypotheticalShareFirstExcessBaseLei := none
              hypotheticalShareFirstTaxLei := none
              prorationAppliedArt500_3_1 := false
              localAuthorityNoticeStatutoryDeadlineDay := none
              localAuthorityNoticeEffectiveDeadlineDay := none
              localAuthorityMustRequestAnafAndTransmitArt500_1_2 := false
              filingAndPaymentStatutoryDeadlineDay := some statDec31
              filingAndPaymentEffectiveDeadlineDay := some effDec31
              competentFilingOfficeArt500_3_2 :=
                if isLegalPerson then .centralTaxAuthorityAtRegisteredOfficeArt500_3_2_b
                else .centralTaxAuthorityAtDomicileArt500_3_2_b
              stateBudgetAnafCpfLaw207_2015Art500_3_4 := true
              formAndInterAuthorityProcedureByAnafPresidentOrderArt500_3_5 := true
            }

/-! ## 6. Rule 4 — Title XI Entry into Force, Statutory Repeals & Legislative Redirections (`Arts. 501 & 502`) -/

/-- The 15 named enactments repealed on 1 Jan 2016 (`Art. 502(1)` items 1-15) and the 3 provisions repealed on 1 Jan 2026 (`Art. 502(1^1)`). -/
inductive Art502RepealedProvision where
  | law571_2003OldFiscalCode_502_1_1
  | law383_2013BeekeepingArt16_502_1_2
  | law44_1994VeteransArt16_e_502_1_3
  | law46_2008ForestryArt130_502_1_4
  | law448_2006DisabilityArt26_502_1_5
  | law123_2012EnergyArt12_13_502_1_6
  | dl118_1990PersecutedArt8_1_502_1_7
  | law114_1996HousingArt10_2_3_502_1_8
  | law15_2003YouthHousingArt7_2_502_1_9
  | law139_1995RedCrossArt15_2_502_1_10
  | law247_2005PropertyReformArt5_1_b_502_1_11
  | oug57_2007ProtectedAreasArt26_3_502_1_12
  | law77_2012NotariesArtV_5_6_502_1_13
  | law266_2008PharmacyArt17_3_502_1_14
  | law422_2001MonumentsArt41_1_2_502_1_15
  | law56_2020CovidMedicalStaffArt4_1_d_502_1_1_a
  | law566_2004AgriculturalCoopArt76_1_e_e1_502_1_1_b
  | law350_2006YouthArt17_3_502_1_1_c
deriving DecidableEq, Repr

/-- Statutory reference redirection under `Art. 502(2)` and `(3)`. -/
inductive Art502LegacyReferenceKind where
  | referenceToLaw571_2003Art502_2
  | referenceToIndividualCasArt502_3
  | referenceToIndividualCassArt502_3
deriving DecidableEq, Repr

/-- Replaced modern statutory reference under `Art. 502(2)-(3)`. -/
inductive Art502RedirectedReference where
  | law227_2015CurrentFiscalCodeArt502_2
  | socialInsuranceContributionCasArt502_3
  | healthSocialInsuranceContributionCassArt502_3
  | notApplicable
deriving DecidableEq, Repr

/-- Scenario selector for `Art. 501` and `Art. 502`. -/
inductive Art501_502Scenario where
  | entryIntoForceArt501 (queryDay : Day) (specialProvisionEffectiveDay : Option Day := none)
  | namedProvisionRepealArt502_1_and_1_1 (provision : Art502RepealedProvision) (queryDay : Day)
  | statutoryReferenceRedirectionArt502_2_3 (legacyRef : Art502LegacyReferenceKind)
deriving DecidableEq, Repr

/-- Result of `evalArt501And502EntryIntoForceAndRepeals`. -/
structure Art501_502Result where
  effectiveOrRepealDay : Option Day
  codeInForceOnQueryDayArt501 : Option Bool
  provisionRepealedOnQueryDayArt502 : Option Bool
  redirectedReferenceArt502_2_3 : Art502RedirectedReference
deriving DecidableEq, Repr

/-- Exact repeal date of each enumerated provision under `Art. 502(1)` (`2016-01-01`) and `Art. 502(1^1)` (`2026-01-01`). -/
def repealDateArt502 : Art502RepealedProvision → Day
  | .law56_2020CovidMedicalStaffArt4_1_d_502_1_1_a
  | .law566_2004AgriculturalCoopArt76_1_e_e1_502_1_1_b
  | .law350_2006YouthArt17_3_502_1_1_c => ymd 2026 1 1
  | _ => ymd 2016 1 1

/-- Evaluates `Art. 501` (default `2016-01-01` entry into force unless otherwise provided), `Art. 502(1)` (15 listed
    2016 repeals), `Art. 502(1^1)` (3 listed 1 January 2026 repeals), and `Art. 502(2)-(3)` statutory reference redirections. -/
def evalArt501And502EntryIntoForceAndRepeals (scenario : Art501_502Scenario) :
    Verdict Art501_502Result :=
  match scenario with
  | .entryIntoForceArt501 queryDay specialOpt =>
      let eff := specialOpt.getD (ymd 2016 1 1)
      .value ⟨some eff, some (decide (eff ≤ queryDay)), none, .notApplicable⟩
  | .namedProvisionRepealArt502_1_and_1_1 prov queryDay =>
      let rep := repealDateArt502 prov
      .value ⟨some rep, none, some (decide (rep ≤ queryDay)), .notApplicable⟩
  | .statutoryReferenceRedirectionArt502_2_3 refKind =>
      let target : Art502RedirectedReference :=
        match refKind with
        | .referenceToLaw571_2003Art502_2 => .law227_2015CurrentFiscalCodeArt502_2
        | .referenceToIndividualCasArt502_3 => .socialInsuranceContributionCasArt502_3
        | .referenceToIndividualCassArt502_3 => .healthSocialInsuranceContributionCassArt502_3
      .value ⟨none, none, none, target⟩

/-! ## 7. Universal Proofs & Kernel Regression Suite -/

/-- **U1 (`Art. 498(1)(a)-(b)`)**: The `0.25%` public-domain rate is universally half of the `0.5%` own-patrimony rate. -/
theorem art498_public_domain_rate_is_half_own_rate (base : Rat) :
    base * rateTitleXPublicDomainContract + base * rateTitleXPublicDomainContract =
    base * rateTitleXOwnNet := by
  rw [← Rat.mul_add]
  have h : rateTitleXPublicDomainContract + rateTitleXPublicDomainContract = rateTitleXOwnNet := by decide +kernel
  rw [h]

/-- **U2 (`Art. 502(1^1)`)**: All three enumerated provisions in `Art. 502(1^1)` take repeal effect on `2026-01-01`
    for every query day `d`: repealed iff `ymd 2026 1 1 ≤ d`. -/
theorem art502_1_1_repeal_jan1_2026 (d : Day) :
    evalArt501And502EntryIntoForceAndRepeals (.namedProvisionRepealArt502_1_and_1_1 .law56_2020CovidMedicalStaffArt4_1_d_502_1_1_a d) =
      .value ⟨some (ymd 2026 1 1), none, some (decide (ymd 2026 1 1 ≤ d)), .notApplicable⟩ ∧
    evalArt501And502EntryIntoForceAndRepeals (.namedProvisionRepealArt502_1_and_1_1 .law566_2004AgriculturalCoopArt76_1_e_e1_502_1_1_b d) =
      .value ⟨some (ymd 2026 1 1), none, some (decide (ymd 2026 1 1 ≤ d)), .notApplicable⟩ ∧
    evalArt501And502EntryIntoForceAndRepeals (.namedProvisionRepealArt502_1_and_1_1 .law350_2006YouthArt17_3_502_1_1_c d) =
      .value ⟨some (ymd 2026 1 1), none, some (decide (ymd 2026 1 1 ≤ d)), .notApplicable⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-- **U3 (`Art. 501`)**: Without an overriding provision, Law 227/2015 is in force on query day `d` iff `2016-01-01 ≤ d`. -/
theorem art501_default_entry_into_force_2016 (d : Day) :
    evalArt501And502EntryIntoForceAndRepeals (.entryIntoForceArt501 d none) =
      .value ⟨some (ymd 2016 1 1), some (decide (ymd 2016 1 1 ≤ d)), none, .notApplicable⟩ := by
  rfl

/-- **U4 (`Art. 500^2`)**: Universally, for every covered tax year, every non-negative building value `v ≤ 2,500,000 lei`
    (sole owner) and every non-negative passenger-car value `c ≤ 375,000 lei`, Title X^1 certifies zero tax and non-taxability.
    The year is compared with `titleXFirstCoveredYear`, not with a day of the rate schedule. -/
theorem art500_2_below_or_at_threshold_zero_tax
    (taxYear : Nat) (hYr : titleXFirstCoveredYear ≤ taxYear)
    (v : Rat) (hv0 : ¬ (v < 0)) (hvMax : v ≤ thresholdBuildingTitleX1Lei)
    (elem5 cpf47 : Option Bool)
    (c : Rat) (hc0 : ¬ (c < 0)) (hcMax : c ≤ thresholdCarTitleX1Lei)
    (handoverYear : Nat) (isLegal : Bool) :
    evalArt500SpecialHighValueAssetTax
      (.residentialBuildingArt500_1_a taxYear true true (some v) elem5 cpf47 .soleOwner) =
      .value ⟨false, 0, 0, 0, none, none, false, none, none, false, none, none, .notApplicableZeroTax, true, true⟩ ∧
    evalArt500SpecialHighValueAssetTax
      (.passengerCarArt500_1_b taxYear true true c handoverYear isLegal) =
      .value ⟨false, 0, 0, 0, none, none, false, none, none, false, none, none, .notApplicableZeroTax, true, true⟩ := by
  have hYrNotLt : ¬ (taxYear < titleXFirstCoveredYear) := Nat.not_lt.mpr hYr
  constructor
  · simp [evalArt500SpecialHighValueAssetTax, hYrNotLt, hv0, hvMax]
  · simp [evalArt500SpecialHighValueAssetTax, hYrNotLt, hc0, hcMax]

/-- `OUG nr. 54/2026 art. 11`: a construction of the company is taxed in a fiscal year that starts in 2028, and the
    question is refused for a year that starts in 2029. -/
theorem construction_scope_follows_the_repeal :
    let answer := fun (year : Option Nat) =>
      (evalArt496And497ConstructionScopeAndAssetEligibility .romanianLegalPersonCommercial .noLease
        (some true) false false .ownPatrimonyOnBalanceSheetArt498_1_a none
        .romanianLandOrInlandWaters .notSubjectToTitleIXBuildingTaxOrFee year).map (·.subjectToTitleXConstructionTax)
    answer none = .value true ∧
    answer (some 2024) = .blocked titleXBeforeCoverage ∧
    answer (some 2028) = .value true ∧
    answer (some 2029) = .blocked (.outOfScope 4962027) := by
  decide +kernel

/-- **R1 (Title X `Arts. 496–498` & `HG Titlul X pct. 1–2`)**:
    Covers `NotMatNoCat`, `InvWIP`, `ConcessionOwn`, `CasatedOtherMineral`, `DecommissionedOnly`, `ExcludedOwner`,
    `Gross100`, `Gross100Off`, `Gross100Inv`, `RightInvest`, `LateDec31`, inclusive-pool controls, and Title IX depreciation bounds. -/
theorem art496_498_title_x_verified :
    (match evalArt496And497ConstructionScopeAndAssetEligibility .romanianLegalPersonCommercial .financialLeasing
        none false false (.investmentInContractuallyUsedConstructionArt498_1_3 none) (some false)
        .romanianLandOrInlandWaters .notSubjectToTitleIXBuildingTaxOrFee,
      evalArt496And497ConstructionScopeAndAssetEligibility .romanianLegalPersonCommercial .noLease
        none true false (.investmentInContractuallyUsedConstructionArt498_1_3 none) none
        .romanianLandOrInlandWaters .notSubjectToTitleIXBuildingTaxOrFee,
      evalArt496And497ConstructionScopeAndAssetEligibility .romanianLegalPersonCommercial .noLease
        (some true) false false (.investmentInContractuallyUsedConstructionArt498_1_3 (some true)) (some true)
        .romanianLandOrInlandWaters .notSubjectToTitleIXBuildingTaxOrFee,
      evalArt496And497ConstructionScopeAndAssetEligibility .romanianLegalPersonCommercial .noLease
        (some true) false false (.investmentInContractuallyUsedConstructionArt498_1_3 (some false)) (some true)
        .romanianLandOrInlandWaters .notSubjectToTitleIXBuildingTaxOrFee,
      evalArt496And497ConstructionScopeAndAssetEligibility .romanianLegalPersonCommercial .noLease
        (some true) false false (.investmentInContractuallyUsedConstructionArt498_1_3 none) (some true)
        .romanianLandOrInlandWaters .notSubjectToTitleIXBuildingTaxOrFee,
      evalArt496And497ConstructionScopeAndAssetEligibility .publicInstitutionExempt .noLease
        (some true) false false .ownPatrimonyOnBalanceSheetArt498_1_a none
        .outsideRomaniaExcludedArt498_1_1 .exemptFromTitleIXBuildingTaxOrFeeArt498_1_4,
      evalArt496And497ConstructionScopeAndAssetEligibility .romanianLegalPersonCommercial .noLease
        (some true) false true .ownPatrimonyOnBalanceSheetArt498_1_a none
        .romanianLandOrInlandWaters .notSubjectToTitleIXBuildingTaxOrFee,
      evalArt496And497ConstructionScopeAndAssetEligibility .romanianLegalPersonCommercial .noLease
        (some true) false false .ownPatrimonyOnBalanceSheetArt498_1_a none
        .romanianLandOrInlandWaters .notSubjectToTitleIXBuildingTaxOrFee with
     | .value rNotMatNoCat, .value rInvWIP, .value rInvDomain, .value rConcessionOwn,
       .blocked (.missing [FactKey.inputFact "holding_basis_investment_in_contractually_used_construction_art498_1_3_resulting_construction_in_state_or_uat_domain_covered_by_right" []]),
       .value rExclOwner, .value rCasatedMin, .value rDecommOnly =>
         rNotMatNoCat.excludedAsUnmaterializedInvestmentArt498_1_3 == some true && rNotMatNoCat.subjectToTitleXConstructionTax == false &&
         rInvWIP.qualifiesAsArt497Construction == some false && rInvWIP.excludedAsUnmaterializedInvestmentArt498_1_3 == none &&
         rInvWIP.subjectToTitleXConstructionTax == false &&
         rInvDomain.subjectToTitleXConstructionTax == true && rInvDomain.rateBucket == .rate0_25PctPublicDomainContractArt498_1_b &&
         rConcessionOwn.subjectToTitleXConstructionTax == true && rConcessionOwn.rateBucket == .rate0_5PctOwnNetValueArt498_1_a &&
         rExclOwner.taxpayerInScopeArt496 == false && rExclOwner.excludedTerritoriallyArt498_1_1 == none &&
         rExclOwner.excludedByTitleIXTaxOrExemptionArt498_1_4 == none && rExclOwner.qualifiesAsArt497Construction == none &&
         rCasatedMin.subjectToTitleXConstructionTax == false && rCasatedMin.qualifiesAsArt497Construction == some false &&
         rDecommOnly.subjectToTitleXConstructionTax == true && rDecommOnly.rateBucket == .rate0_5PctOwnNetValueArt498_1_a
     | _, _, _, _, _, _, _, _ => false) = true ∧
    (match evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .ongoing, ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 20000
      },
      -- Gross100Off: 30,000 off-balance outside starting pool -> still 400 lei
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .ongoing, ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 20000,
        offBalanceSheetExcludedHg2_1Lei := 30000, offBalanceSheetIncludedInStartingPool := some false
      },
      -- Gross100Inv: 20,000 unmaterialized outside starting pool -> still 400 lei
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .ongoing, ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 20000,
        unmaterializedContractualInvestmentsExcludedArt498_1_3Lei := 20000, unmaterializedInvestmentsIncludedInStartingPool := some false
      },
      -- RightInvest: 0 own + 100,000 qualifying right + 20,000 separate unfinished work -> 250 lei (no 49812 conflict!)
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .ongoing, ownPatrimonyGrossBookLei := 0, ownPatrimonyAccumulatedDepreciationLei := 0,
        publicDomainContractValueNotSubjectToTitleIXLei := 100000,
        unmaterializedContractualInvestmentsExcludedArt498_1_3Lei := 20000, unmaterializedInvestmentsIncludedInStartingPool := some false
      },
      -- Inclusive-pool controls preserved: 1M - 400k = 600k (3,000 lei) & 2M > 1M -> conflict 49812
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .ongoing, ownPatrimonyGrossBookLei := 1000000, ownPatrimonyAccumulatedDepreciationLei := 0,
        unmaterializedContractualInvestmentsExcludedArt498_1_3Lei := 400000, unmaterializedInvestmentsIncludedInStartingPool := some true
      },
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .ongoing, ownPatrimonyGrossBookLei := 1000000, ownPatrimonyAccumulatedDepreciationLei := 0,
        unmaterializedContractualInvestmentsExcludedArt498_1_3Lei := 2000000, unmaterializedInvestmentsIncludedInStartingPool := some true
      },
      -- Omitted pool-inclusion flags block explicitly on 498121 / 498122
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .ongoing, ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 20000,
        offBalanceSheetExcludedHg2_1Lei := 30000
      },
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .ongoing, ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 20000,
        unmaterializedContractualInvestmentsExcludedArt498_1_3Lei := 20000
      },
      -- LateDec31: regDay 2025-12-31 -> obs 2026-01-29 > fyEnd -> 0 tax AND nextYearCarriedOwnNetBaseArt498_2Lei = none
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .newEntity (ymd 2025 12 31), ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 0
      },
      -- D2BoughtAll / D2Added / D2Sold: regDay 2025-12-02 -> obs 2025-12-31 == fyEnd -> 30/365 tax & carry 100,000 once!
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .newEntity (ymd 2025 12 2), ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 0,
        currentYearOwnNetValueIncreaseLei := 100000
      },
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .newEntity (ymd 2025 12 2), ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 0,
        currentYearOwnNetValueDecreaseLei := 20000
      },
      -- J1Added / J1Sold: July-start modified FY, regDay 2026-06-01 -> obs 2026-06-30 == fyEnd -> 30/365 tax & carry 100,000 once!
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 7, art16_5EligibilityConfirmedIfModifiedFiscalYear := some true,
        lifecycle := .newEntity (ymd 2026 6 1), ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 0,
        currentYearOwnNetValueIncreaseLei := 20000
      },
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 7, art16_5EligibilityConfirmedIfModifiedFiscalYear := some true,
        lifecycle := .newEntity (ymd 2026 6 1), ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 0,
        currentYearOwnNetValueDecreaseLei := 20000
      },
      -- Title IX depreciation bound control: 1.5M gross, 300k dep, 500k Title IX gross, 200k Title IX dep -> 900k net
      evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := 2025, startMonth := 1, art16_5EligibilityConfirmedIfModifiedFiscalYear := none,
        lifecycle := .ongoing, ownPatrimonyGrossBookLei := 1500000, ownPatrimonyAccumulatedDepreciationLei := 300000,
        bookValueOfTitleIXTaxedOrExemptBuildingsHg2_2Lei := 500000,
        accumulatedDepreciationOfTitleIXExcludedBuildingsLei := 200000
      } with
     | .value rG100, .value rOff, .value rInv, .value rRight, .value rB1, .blocked (.conflict 49812 49812),
       .blocked (.missing [FactKey.inputFact "inp_off_balance_sheet_included_in_starting_pool" []]),
       .blocked (.missing [FactKey.inputFact "inp_unmaterialized_investments_included_in_starting_pool" []]), .value rLateDec31,
       .value rD2Buy, .value rD2Sold, .value rJ1Add, .value rJ1Sold, .value rB4 =>
         rG100.assessedConstructionTaxLei == 400 &&
         rOff.assessedConstructionTaxLei == 400 &&
         rInv.assessedConstructionTaxLei == 400 &&
         rRight.ownPatrimonyNetBaseArt498_1_aLei == 0 && rRight.assessedConstructionTaxLei == 250 &&
         rB1.ownPatrimonyNetBaseArt498_1_aLei == 600000 && rB1.assessedConstructionTaxLei == 3000 &&
         rLateDec31.prorationDays == 0 && rLateDec31.assessedConstructionTaxLei == 0 &&
         rLateDec31.nextYearCarriedOwnNetBaseArt498_2Lei == none &&
         rD2Buy.observationDay == ymd 2025 12 31 && rD2Buy.prorationDays == 30 &&
         rD2Buy.assessedConstructionTaxLei == (500 : Rat) * 30 / 365 &&
         rD2Buy.nextYearCarriedOwnNetBaseArt498_2Lei == some 100000 &&
         rD2Sold.nextYearCarriedOwnNetBaseArt498_2Lei == some 100000 &&
         rJ1Add.observationDay == ymd 2026 6 30 && rJ1Add.prorationDays == 30 &&
         rJ1Add.assessedConstructionTaxLei == (500 : Rat) * 30 / 365 &&
         rJ1Add.nextYearCarriedOwnNetBaseArt498_2Lei == some 100000 &&
         rJ1Sold.nextYearCarriedOwnNetBaseArt498_2Lei == some 100000 &&
         rB4.ownPatrimonyNetBaseArt498_1_aLei == 900000 && rB4.assessedConstructionTaxLei == 4500
     | _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false) = true := by
  decide +kernel

/-- `Art. 498` on both sides of the repeal of Title X (`OUG nr. 89/2025 Art. I pct. 52`, as changed by `OUG nr. 54/2026
    Art. 11`): fiscal years that start in 2026 to 2028 are taxed at `0.5%`, only the year that starts in 2028 is
    followed by the repeal, and a year that starts in 2029 owes no construction tax. A cessation on 30 June 2028
    holds the constructions 182 days of the leap year and pays 182/365 of the annual tax (`Art. 498(2^1)`). -/
theorem art498_construction_tax_until_repeal :
    let assess := fun (year month : Nat) (life : Art498Lifecycle) =>
      (evalArt498ConstructionBaseMidYearAndCitDeductibility {
        startYear := year, startMonth := month, art16_5EligibilityConfirmedIfModifiedFiscalYear := some true,
        lifecycle := life, ownPatrimonyGrossBookLei := 100000, ownPatrimonyAccumulatedDepreciationLei := 20000
      }).map (fun r => (r.assessedConstructionTaxLei, r.titleXRepealedForNextYearIfStart2026))
    assess 2026 1 .ongoing = .value (400, false) ∧
    assess 2027 1 .ongoing = .value (400, false) ∧
    assess 2028 1 .ongoing = .value (400, true) ∧
    assess 2028 7 .ongoing = .value (400, true) ∧
    assess 2028 1 (.ceasing (ymd 2028 6 30)) = .value (400 * 182 / 365, true) ∧
    assess 2029 1 .ongoing = .blocked (.outOfScope 4962027) ∧
    assess 2029 7 .ongoing = .blocked (.outOfScope 4962027) := by
  decide +kernel

/-- **R2 (Title X^1 `Arts. 500^1–500^3` & Title XI `Arts. 501–502`)**:
    Covers `ProNormal` (3M @ 50% -> 2,250), `PerNormal` (3M @ 50% -> statutory 2,250 + Sep 30 + ANAF office, hypothetical 0),
    6M @ 50% (statutory 15,750, hypothetical 4,500), `ContradictPerson`, `PartialBadCpf`, `PartialBadNotice`,
    2025 `0.3%` vs 2026 `0.9%`, 2024 before coverage, and Title XI `Ref0/1/2` & `Art. 502(1^1)`. -/
theorem art500_502_title_x1_and_xi_verified :
    (match evalArt500SpecialHighValueAssetTax
        (.residentialBuildingArt500_1_a 2026 true true (some 3000000) (some true) (some true) (.proRataBuildingExcess 50)),
      evalArt500SpecialHighValueAssetTax
        (.residentialBuildingArt500_1_a 2026 true true (some 3000000) (some true) (some true) (.perOwnerShareThreshold 50)),
      evalArt500SpecialHighValueAssetTax
        (.residentialBuildingArt500_1_a 2026 true true (some 6000000) (some true) (some true) (.perOwnerShareThreshold 50)),
      evalArt500SpecialHighValueAssetTax
        (.residentialBuildingArt500_1_a 2025 true true (some 3000000) (some true) (some true) .soleOwner),
      evalArt500SpecialHighValueAssetTax
        (.residentialBuildingArt500_1_a 2026 true true (some 3000000) none (some false) .soleOwner),
      evalArt500SpecialHighValueAssetTax
        (.residentialBuildingArt500_1_a 2026 true true (some 3000000) (some false) none .soleOwner),
      evalArt500SpecialHighValueAssetTax
        (.passengerCarArt500_1_b 2026 false true 575000 2024 true),
      evalArt500SpecialHighValueAssetTax
        (.passengerCarArt500_1_b 2026 true true 475000 2022 false),
      evalArt500SpecialHighValueAssetTax
        (.passengerCarArt500_1_b 2025 true true 475000 2022 true) with
     | .value rProNormal, .value rPerNormal, .value rPer6M, .value rb25,
       .blocked (.conflict 50001 47), .blocked (.conflict 50001 47), .blocked (.conflict 50001 50001),
       .value rc26, .value rc25 =>
         rProNormal.taxable == true && rProNormal.specialTaxDueLei == 2250 && rProNormal.hypotheticalShareFirstTaxLei == none &&
         rPerNormal.taxable == true && rPerNormal.excessBaseLei == 250000 && rPerNormal.specialTaxDueLei == 2250 &&
         rPerNormal.filingAndPaymentEffectiveDeadlineDay == some (ymd 2026 9 30) &&
         rPerNormal.competentFilingOfficeArt500_3_2 == .centralTaxAuthorityAtDomicileArt500_3_2_a &&
         rPerNormal.hypotheticalShareFirstExcessBaseLei == some 0 && rPerNormal.hypotheticalShareFirstTaxLei == some 0 &&
         rPer6M.taxable == true && rPer6M.excessBaseLei == 1750000 && rPer6M.specialTaxDueLei == 15750 &&
         rPer6M.hypotheticalShareFirstExcessBaseLei == some 500000 && rPer6M.hypotheticalShareFirstTaxLei == some 4500 &&
         rb25.rateApplied == 3 / 1000 && rb25.specialTaxDueLei == 1500 &&
         rc26.taxable == true && rc26.specialTaxDueLei == 900 &&
         rc26.competentFilingOfficeArt500_3_2 == .centralTaxAuthorityAtDomicileArt500_3_2_b &&
         rc25.taxable == true && rc25.rateApplied == 3 / 1000 && rc25.specialTaxDueLei == 300 &&
         rc25.competentFilingOfficeArt500_3_2 == .centralTaxAuthorityAtRegisteredOfficeArt500_3_2_b
     | _, _, _, _, _, _, _, _, _ => false) = true ∧
    (evalArt500SpecialHighValueAssetTax
        (.residentialBuildingArt500_1_a 2026 true true (some 3000000) (some true) (some true) .coOwnedUnresolvedPolicy)
      = .blocked (.disputed 50002)) ∧
    (evalArt500SpecialHighValueAssetTax
        (.residentialBuildingArt500_1_a 2024 false true (some 3000000) (some true) (some true) .soleOwner)
      = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt500SpecialHighValueAssetTax (.passengerCarArt500_1_b 2024 true true 475000 2022 true)
      = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (match evalArt501And502EntryIntoForceAndRepeals (.namedProvisionRepealArt502_1_and_1_1 .law56_2020CovidMedicalStaffArt4_1_d_502_1_1_a (ymd 2025 12 31)),
      evalArt501And502EntryIntoForceAndRepeals (.namedProvisionRepealArt502_1_and_1_1 .law56_2020CovidMedicalStaffArt4_1_d_502_1_1_a (ymd 2026 1 1)) with
     | .value rBefore, .value rOn =>
         rBefore.provisionRepealedOnQueryDayArt502 == some false &&
         rOn.provisionRepealedOnQueryDayArt502 == some true
     | _, _ => false) = true ∧
    evalArt500SpecialHighValueAssetTax
      (.residentialBuildingArt500_1_a 2026 true true none none none .soleOwner) =
      .blocked (.missing [FactKey.inputFact "scenario_residential_building_art500_1_a_communicated_art457_taxable_value_lei" []]) ∧
    evalArt500SpecialHighValueAssetTax
      (.residentialBuildingArt500_1_a 2026 true true (some 3000000) none (some true) .soleOwner) =
      .blocked (.missing [FactKey.inputFact "scenario_residential_building_art500_1_a_notice_has_all_five_statutory_elements_art500_1_1_a" []]) := by
  decide +kernel

end RoFiscal.Articles.Art496_503
