-- ABOUTME: Implements Fiscal Code Arts. 255-264 (Titlul VI Chapter V — EU Interest and Royalties Directive 2003/49/EC: definitions, Art. 258/263 EU company & 25%/2-year association, PE deductibility/exclusivity/third-state/CIT rules, attestation/cessation/refund/CPF Art. 75 & 219 deadlines, and Art. 259-261 exclusions, arm's-length excess, anti-abuse, and delimitation).
-- ABOUTME: Pins all 26 active statutory leaves against RoFiscal.Generated.CF.T07.tree with 2025-2032 CPF Art. 75 holiday guard, explicit pendingEvidence vs notApplicable vs outsideHolidayCalendar2025_2032 outcomes, pure-delegation/transposition boundaries (Arts. 262 & 264), and universal kernel-checked Lean proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T07
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art255_264

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict civilFromDays)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T07.tree`)

All 26 active leaves of Fiscal Code Arts. 255 (15), 256 (1), 257 (1), 258 (1), 259 (2),
260 (2), 261 (1), 262 (1), 263 (1), and 264 (1) from the 10 Dec 2026 snapshot pinned and
kernel-verified against `RoFiscal.Generated.CF.T07.tree`.
-/

private def art255_264Cites : List Cite := [
  -- Art. 255 (15 active leaves)
  { art := 25500, para :=  100, textSha := 0x1b0f23dcfed165674f738ec5e2b5374cd6541063a1755902c5e25403f9c8b646 }, -- Art. 255(1)
  { art := 25500, para :=  200, textSha := 0x0d3593e25390e01f05753f9698b57a45d20176a8aa08679ff42a5bd9231b7c7a }, -- Art. 255(2)
  { art := 25500, para :=  300, textSha := 0x262a27d80fdabb0280505007efb82db04471cb902861febac6e5bafcd6ffd746 }, -- Art. 255(3)
  { art := 25500, para :=  400, textSha := 0xc0f60faea00cb8d10784502064efe83a82cff08a9449a7a90158b0a980d0366b }, -- Art. 255(4)
  { art := 25500, para :=  500, textSha := 0xb4c907461bb75913858ee7e7187790a9d80500c014cda6c7a51fe788269bee53 }, -- Art. 255(5)
  { art := 25500, para :=  600, textSha := 0x06149b4995520fb9fa19b16561032978afa8398dd7731fe6ce24b30c79144b32 }, -- Art. 255(6)
  { art := 25500, para :=  700, textSha := 0xbab68d77cc147c5759cf2d226fa1abccb91625f9da8702cde5508c5ae53ffd87 }, -- Art. 255(7)
  { art := 25500, para :=  800, textSha := 0xc8b31df8ce3669d4daa1e47fefb38e550a9e3d1275f1db416e025b70ce97c083 }, -- Art. 255(8)
  { art := 25500, para :=  900, textSha := 0xd5023b98982272a14f73acb47442494baca08504e7073d1df5f5144183abf420 }, -- Art. 255(9)
  { art := 25500, para := 1000, textSha := 0xac7dd28ce8c06e3073f0e21c84429cd6c03f44d0cff056778fdb6a7ec7225331 }, -- Art. 255(10)
  { art := 25500, para := 1100, textSha := 0xa3d2bb07c6de8a72e08d95ac512880f705d566ee3b6a1eb3324458f1bf404570 }, -- Art. 255(11)
  { art := 25500, para := 1200, textSha := 0x143cdb6619b42b7d9168d69325fc8ceb93168626219df19ba9e9467da014b53b }, -- Art. 255(12)
  { art := 25500, para := 1300, textSha := 0x5197a9983d87b4f655d23071665547ded500e5180abe3d8fc8a23c1b20fda5f6 }, -- Art. 255(13)
  { art := 25500, para := 1400, textSha := 0x96e2ffb8e9850c195da76daa2bfe3d2454782e29cb0dc7f411254b9e7083b59d }, -- Art. 255(14)
  { art := 25500, para := 1500, textSha := 0x7511e278a77be5fd70ef8a048559ce9634c0fe81f6c61fb80bacff3f879c5134 }, -- Art. 255(15)
  -- Arts. 256-264 (11 active leaves)
  { art := 25600, para :=    0, textSha := 0x6eaeb9270a57a8f2103298ebb537e0247c5ebdd560b490cbb4c82435980f5734 }, -- Art. 256
  { art := 25700, para :=    0, textSha := 0x983b7a536ab7b9620aea40722b58e96ecfbb1c49db1c33c2d54bc03641b83518 }, -- Art. 257
  { art := 25800, para :=    0, textSha := 0x7803ba75f193072ca45186b37cc539e5883b21a3e6034fa517f4f94f948062bc }, -- Art. 258
  { art := 25900, para :=  100, textSha := 0x5fa3dd168fae9440af66f60d8a6309ae54669a5f77407fc39626e804c34160d0 }, -- Art. 259(1)
  { art := 25900, para :=  200, textSha := 0x13adbd86b236a9492c3904d14ddfd7462b25bbbd98b584bf8fa0bf783a77e309 }, -- Art. 259(2)
  { art := 26000, para :=  100, textSha := 0x54451b0f617a47dcfcb7227aa0bd014d974b2e2fce91324147fb4ce946cab7d5 }, -- Art. 260(1)
  { art := 26000, para :=  200, textSha := 0xd24ed22ba2546a46b71ba7d209b0653bc9a67ed59e599d6bec61ed3cbfe98703 }, -- Art. 260(2)
  { art := 26100, para :=    0, textSha := 0xf7b37d8534212bdc34f3f2ee09a4129fd5ce579a0a25205623a98aafbc772e95 }, -- Art. 261
  { art := 26200, para :=    0, textSha := 0x5602df1c0352d7df836307e3efde2020167fbf3e78ce3d6f8682edecd27791e6 }, -- Art. 262
  { art := 26300, para :=    0, textSha := 0xcb5a83677f114219287c2b339c8953af6ea66ea85e78bb112387723d13d2e248 }, -- Art. 263
  { art := 26400, para :=    0, textSha := 0x4bbb6b011dab08de4ad08940e0ad8813928a413121ae9bf95141a59ca8185606 }  -- Art. 264
]

theorem art255_264_cites_count : art255_264Cites.length = 26 := by
  decide +kernel

theorem art255_264_cites_fresh :
    art255_264Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T07.tree) = true := by
  decide +kernel

/-!
## 2. Shared Helper Types & Date Utilities
-/

inductive Art255BoolStatus where
  | yes
  | no
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

inductive Art255AmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

inductive Art255DateStatus where
  | determined (day : Day)
  | outside2025_2032HolidayTable
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

private def optAnd (a b : Option Bool) : Option Bool :=
  match a, b with
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private def toBoolOutcome : Option Bool → Art255BoolStatus
  | some true => .yes
  | some false => .no
  | none => .pendingEvidence

private def addCalendarYears (d : Day) (years : Nat) : Day :=
  let (y, m, dom) := civilFromDays d
  let targetY : Int := y + (years : Int)
  ymd targetY m (Nat.min dom (daysInMonth targetY m))

private def adjustCpf75 (d : Day) : Art255DateStatus :=
  match evalNextWorkingDayVerdict d with
  | .value rolled => .determined rolled
  | .blocked _ => .outside2025_2032HolidayTable
  | .ask _ _ _ => .outside2025_2032HolidayTable

/-!
## 3. Rule 1: Definition of Interest & Royalties (Title VI Chapter V, Arts. 256-257)
-/

/-- Payment nature classified under Fiscal Code Arts. 256 (interest) and 257 (royalties). -/
inductive Art256_257PaymentNature where
  | ordinaryDebtClaimInterest
  | mortgageBackedDebtClaimInterest
  | profitParticipatingDebtClaimInterest
  | governmentSecuritiesOrBondsInterest
  | securitiesPremiumOrPrize
  | latePaymentPenalty
  | copyrightLiteraryArtisticScientific
  | copyrightCinematographicFilm
  | copyrightComputerSoftware
  | patentTrademarkDesignPlanSecretFormula
  | industrialCommercialScientificKnowHow
  | industrialCommercialScientificEquipmentUse
  | otherNonInterestNonRoyaltyPayment
  deriving DecidableEq, Repr

inductive Art256_257Classification where
  | qualifyingInterestArt256
  | interestSubjectToArt259_1_bExclusion
  | qualifyingRoyaltyArt257
  | excludedLatePaymentPenaltyArt256
  | outsideChapterVDefinitions
  deriving DecidableEq, Repr

structure Art256_257PaymentKindFacts where
  paymentNature : Art256_257PaymentNature
  deriving DecidableEq, Repr

structure Art256_257ClassificationResult where
  chapterVClassification : Art256_257Classification
  isInterestArt256 : Bool
  isRoyaltyArt257 : Bool
  triggersArt259_1_bWarning : Bool
  eligibleForChapterVScope : Bool
  deriving DecidableEq, Repr

/--
Evaluates Fiscal Code Title VI Chapter V Art. 256 (definition of interest, incl. debt claims
with/without mortgage or profit-participation clause, government securities/bonds/premiums/prizes,
excluding late-payment penalties) and Art. 257 (definition of royalties: literary/artistic/scientific
copyright incl. films and software, industrial property, secret formulas, know-how, and
industrial/commercial/scientific equipment). Profit-participating debt claims are definitionally
interest under Art. 256 (`isInterestArt256 = true`), while `eligibleForChapterVScope = false` flags
their benefit exclusion under Art. 259(1)(b).
-/
def evalArt256And257InterestAndRoyaltyClassification
    (f : Art256_257PaymentKindFacts) : Art256_257ClassificationResult :=
  match f.paymentNature with
  | .ordinaryDebtClaimInterest
  | .mortgageBackedDebtClaimInterest
  | .governmentSecuritiesOrBondsInterest
  | .securitiesPremiumOrPrize =>
      { chapterVClassification := .qualifyingInterestArt256
      , isInterestArt256 := true
      , isRoyaltyArt257 := false
      , triggersArt259_1_bWarning := false
      , eligibleForChapterVScope := true }
  | .profitParticipatingDebtClaimInterest =>
      { chapterVClassification := .interestSubjectToArt259_1_bExclusion
      , isInterestArt256 := true
      , isRoyaltyArt257 := false
      , triggersArt259_1_bWarning := true
      , eligibleForChapterVScope := false }
  | .latePaymentPenalty =>
      { chapterVClassification := .excludedLatePaymentPenaltyArt256
      , isInterestArt256 := false
      , isRoyaltyArt257 := false
      , triggersArt259_1_bWarning := false
      , eligibleForChapterVScope := false }
  | .copyrightLiteraryArtisticScientific
  | .copyrightCinematographicFilm
  | .copyrightComputerSoftware
  | .patentTrademarkDesignPlanSecretFormula
  | .industrialCommercialScientificKnowHow
  | .industrialCommercialScientificEquipmentUse =>
      { chapterVClassification := .qualifyingRoyaltyArt257
      , isInterestArt256 := false
      , isRoyaltyArt257 := true
      , triggersArt259_1_bWarning := false
      , eligibleForChapterVScope := true }
  | .otherNonInterestNonRoyaltyPayment =>
      { chapterVClassification := .outsideChapterVDefinitions
      , isInterestArt256 := false
      , isRoyaltyArt257 := false
      , triggersArt259_1_bWarning := false
      , eligibleForChapterVScope := false }

/-!
## 4. Rule 2: EU Member State Company, Art. 263 List, Associated Companies & 2-Year Holding
(Fiscal Code Title VI Chapter V Arts. 255(1)-(2), (7), (10), 258, 263; HG 1/2016 Title VI pct. 17(1)-(2))
-/

/-- Jurisdictions mapped against Fiscal Code Art. 258(a)(iii) and Art. 263(a)-(z). -/
inductive Art263Jurisdiction where
  | belgium
  | denmark
  | germany
  | greece
  | spain
  | france
  | ireland
  | italy
  | luxembourg
  | netherlands
  | austria
  | portugal
  | finland
  | sweden
  | unitedKingdomPostBrexit
  | czechRepublic
  | estonia
  | cyprus
  | latvia
  | lithuania
  | hungary
  | malta
  | poland
  | slovenia
  | slovakia
  | romania
  | bulgaria
  | croatia
  | nonEuThirdState
  deriving DecidableEq, Repr

/-- Exact statutory paragraph letter in Fiscal Code Art. 263(a)-(z). -/
inductive Art263LetterCode where
  | litA_Belgium
  | litB_Denmark
  | litC_Germany
  | litD_Greece
  | litE_Spain
  | litF_France
  | litG_Ireland
  | litH_Italy
  | litI_Luxembourg
  | litJ_Netherlands
  | litK_Austria
  | litL_Portugal
  | litM_Finland
  | litN_Sweden
  | litO_UnitedKingdomPostBrexitNotEu
  | litP_CzechRepublic
  | litQ_Estonia
  | litR_Cyprus
  | litS_Latvia
  | litSComma_Lithuania
  | litT_Hungary
  | litTComma_Malta
  | litU_Poland
  | litV_Slovenia
  | litW_Slovakia
  | litX_Romania
  | litY_Bulgaria
  | litZ_Croatia
  | notListedInArt263
  deriving DecidableEq, Repr

private def isCurrentEuMemberState : Art263Jurisdiction → Bool
  | .unitedKingdomPostBrexit => false
  | .nonEuThirdState => false
  | _ => true

private def art263LetterOf : Art263Jurisdiction → Art263LetterCode
  | .belgium => .litA_Belgium
  | .denmark => .litB_Denmark
  | .germany => .litC_Germany
  | .greece => .litD_Greece
  | .spain => .litE_Spain
  | .france => .litF_France
  | .ireland => .litG_Ireland
  | .italy => .litH_Italy
  | .luxembourg => .litI_Luxembourg
  | .netherlands => .litJ_Netherlands
  | .austria => .litK_Austria
  | .portugal => .litL_Portugal
  | .finland => .litM_Finland
  | .sweden => .litN_Sweden
  | .unitedKingdomPostBrexit => .litO_UnitedKingdomPostBrexitNotEu
  | .czechRepublic => .litP_CzechRepublic
  | .estonia => .litQ_Estonia
  | .cyprus => .litR_Cyprus
  | .latvia => .litS_Latvia
  | .lithuania => .litSComma_Lithuania
  | .hungary => .litT_Hungary
  | .malta => .litTComma_Malta
  | .poland => .litU_Poland
  | .slovenia => .litV_Slovenia
  | .slovakia => .litW_Slovakia
  | .romania => .litX_Romania
  | .bulgaria => .litY_Bulgaria
  | .croatia => .litZ_Croatia
  | .nonEuThirdState => .notListedInArt263

inductive Art258PartyKind where
  | company
  | permanentEstablishmentOfEuCompany
  deriving DecidableEq, Repr

inductive Art258AssociationStructure where
  | payerHoldsDirectInBeneficiary
  | beneficiaryHoldsDirectInPayer
  | commonThirdCompanyHoldsDirectInBoth
  | sameSingleCompanyOrIndirectOnly
  deriving DecidableEq, Repr

inductive Art258QualificationStatus where
  | qualifiesForChapterVAtPayment
  | deniedAtPaymentRefundAfter2YearsHg17_2
  | failsEuMemberStateOrArt263CompanyStatus
  | failsAssociation25PctOrEuParentRule
  | failsUninterruptedTwoYearHolding
  | invalidInput
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art258_263EntityAndAssociationFacts where
  payerEntityKind : Art258PartyKind
  payerCompanyJurisdiction : Art263Jurisdiction
  payerCompanyFormListedInArt263 : Option Bool
  payerTaxResidentWithoutThirdStateTieBreak : Option Bool
  payerSubjectToListedCorporateTaxWithoutExemption : Option Bool
  beneficiaryEntityKind : Art258PartyKind
  beneficiaryCompanyJurisdiction : Art263Jurisdiction
  beneficiaryCompanyFormListedInArt263 : Option Bool
  beneficiaryTaxResidentWithoutThirdStateTieBreak : Option Bool
  beneficiarySubjectToListedCorporateTaxWithoutExemption : Option Bool
  beneficiaryPermanentEstablishmentJurisdiction : Option Art263Jurisdiction
  beneficiaryPermanentEstablishmentFixedPlaceOfBusiness : Option Bool
  beneficiaryPermanentEstablishmentSubjectToQualifyingTax : Option Bool
  associationStructure : Art258AssociationStructure
  commonParentJurisdiction : Option Art263Jurisdiction
  commonParentQualifiesArt258_a : Option Bool
  directHoldingLeg1Percent : Option Rat
  directHoldingLeg2Percent : Option Rat
  holdingLeg1StartDay : Option Day
  holdingLeg2StartDay : Option Day
  holdingUninterruptedThroughoutPeriod : Option Bool
  paymentDay : Day
  holdingCompletedTwoYearsPostPayment : Option Bool
  deriving DecidableEq, Repr

structure Art258_263EntityAndAssociationResult where
  overallQualificationStatus : Art258QualificationStatus
  payerArt263Letter : Art263LetterCode
  beneficiaryArt263Letter : Art263LetterCode
  payerQualifiesAsEuCompanyArt258_a : Art255BoolStatus
  beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 : Art255BoolStatus
  associatedCompaniesArt258_b : Art255BoolStatus
  twoYearHoldingMetAtPaymentArt255_10 : Art255BoolStatus
  postPaymentDenkavitRefundEligibleHg17_2 : Art255BoolStatus
  deriving DecidableEq, Repr

private def companyQualifiesArt258_a
    (jur : Art263Jurisdiction)
    (formListed residentNoTieBreak taxSubject : Option Bool) : Option Bool :=
  if !isCurrentEuMemberState jur then
    some false
  else
    optAnd (optAnd formListed residentNoTieBreak) taxSubject

/--
Evaluates Fiscal Code Title VI Chapter V Arts. 255(1)-(2), (7), (10), 258(a)-(c), 263(a)-(z),
and HG 1/2016 Title VI pct. 17(1)-(2) (CJEU Denkavit rule):
- Enforces `Art. 255(1)-(2)` Romanian source-state nexus using `payerEntityKind`: when `payerEntityKind`
  is `.company`, the payer MUST be a Romanian resident company (`payerCompanyJurisdiction = .romania`);
  when `payerEntityKind` is `.permanentEstablishmentOfEuCompany`, the payer is a Romanian PE of a
  company of another current EU Member State (`payerCompanyJurisdiction ≠ .romania`).
- Checks `Art. 258(b)` direct ≥ 25% association across all 3 structures, enforcing EU-only capital
  holdings AND verifying `commonParentQualifiesArt258_a` for a common third EU parent company.
- Never certifies `postPaymentDenkavitRefundEligibleHg17_2 = .yes` while core payer/beneficiary/association
  status is unknown, and keeps `overallQualificationStatus = .pendingEvidence` when holding is short of
  2 years at payment and `holdingCompletedTwoYearsPostPayment` or core status remains pending.
-/
def evalArt258To263EuCompanyAndAssociation
    (f : Art258_263EntityAndAssociationFacts) : Art258_263EntityAndAssociationResult :=
  let payerLetter := art263LetterOf f.payerCompanyJurisdiction
  let benLetter := art263LetterOf f.beneficiaryCompanyJurisdiction
  let pctInvalid : Bool :=
    (match f.directHoldingLeg1Percent with | some p => decide (p < 0 || p > 100) | none => false) ||
    (match f.directHoldingLeg2Percent with | some p => decide (p < 0 || p > 100) | none => false)
  let leg1DateInvalid : Bool :=
    match f.holdingLeg1StartDay with | some s => decide (f.paymentDay < s) | none => false
  let leg2DateInvalid : Bool :=
    match f.holdingLeg2StartDay with | some s => decide (f.paymentDay < s) | none => false
  if f.paymentDay < ymd 2016 1 1 || pctInvalid || leg1DateInvalid || leg2DateInvalid then
    { overallQualificationStatus := .invalidInput
    , payerArt263Letter := payerLetter
    , beneficiaryArt263Letter := benLetter
    , payerQualifiesAsEuCompanyArt258_a := .notApplicable
    , beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 := .notApplicable
    , associatedCompaniesArt258_b := .notApplicable
    , twoYearHoldingMetAtPaymentArt255_10 := .notApplicable
    , postPaymentDenkavitRefundEligibleHg17_2 := .notApplicable }
  else
    let payerCompanyOkOpt :=
      companyQualifiesArt258_a f.payerCompanyJurisdiction f.payerCompanyFormListedInArt263
        f.payerTaxResidentWithoutThirdStateTieBreak f.payerSubjectToListedCorporateTaxWithoutExemption
    -- Art. 255(1)-(2): payment must arise in Romania -> either a Romanian resident company
    -- OR a Romanian PE of a company of another EU Member State.
    let payerOkOpt : Option Bool :=
      match f.payerEntityKind with
      | .company =>
          if f.payerCompanyJurisdiction != .romania then some false
          else payerCompanyOkOpt
      | .permanentEstablishmentOfEuCompany =>
          if f.payerCompanyJurisdiction == .romania then some false
          else payerCompanyOkOpt
    let benCompanyOkOpt :=
      companyQualifiesArt258_a f.beneficiaryCompanyJurisdiction f.beneficiaryCompanyFormListedInArt263
        f.beneficiaryTaxResidentWithoutThirdStateTieBreak f.beneficiarySubjectToListedCorporateTaxWithoutExemption
    -- Art. 255(1): beneficial owner must be a company of ANOTHER Member State (not Romania) or a PE
    -- situated in ANOTHER Member State (not Romania) of a Member State company.
    let benOkOpt : Option Bool :=
      match f.beneficiaryEntityKind with
      | .company =>
          if f.beneficiaryCompanyJurisdiction == .romania then some false
          else benCompanyOkOpt
      | .permanentEstablishmentOfEuCompany =>
          let peJurOk : Option Bool :=
            match f.beneficiaryPermanentEstablishmentJurisdiction with
            | none => none
            | some peJ =>
                some (isCurrentEuMemberState peJ &&
                      peJ != .romania &&
                      peJ != f.beneficiaryCompanyJurisdiction)
          optAnd (optAnd benCompanyOkOpt peJurOk)
            (optAnd f.beneficiaryPermanentEstablishmentFixedPlaceOfBusiness f.beneficiaryPermanentEstablishmentSubjectToQualifyingTax)
    -- Art. 258(b): direct >= 25% holding; capital holdings must be strictly in EU-resident companies.
    let assocOkOpt : Option Bool :=
      match f.associationStructure with
      | .sameSingleCompanyOrIndirectOnly => some false
      | .payerHoldsDirectInBeneficiary | .beneficiaryHoldsDirectInPayer =>
          if !isCurrentEuMemberState f.payerCompanyJurisdiction ||
             !isCurrentEuMemberState f.beneficiaryCompanyJurisdiction then
            some false
          else
            f.directHoldingLeg1Percent.map (fun p => decide (p ≥ 25))
      | .commonThirdCompanyHoldsDirectInBoth =>
          let parentEuOk : Option Bool :=
            match f.commonParentJurisdiction with
            | none => none
            | some pj =>
                if !isCurrentEuMemberState pj then some false
                else f.commonParentQualifiesArt258_a
          let legsEuOk : Option Bool :=
            if !isCurrentEuMemberState f.payerCompanyJurisdiction ||
               !isCurrentEuMemberState f.beneficiaryCompanyJurisdiction then
              some false
            else parentEuOk
          let leg1Ok := f.directHoldingLeg1Percent.map (fun p => decide (p ≥ 25))
          let leg2Ok := f.directHoldingLeg2Percent.map (fun p => decide (p ≥ 25))
          optAnd legsEuOk (optAnd leg1Ok leg2Ok)
    -- Art. 255(10): uninterrupted >= 2 years at paymentDay.
    let twoYearAtPaymentOpt : Option Bool :=
      match f.associationStructure with
      | .sameSingleCompanyOrIndirectOnly => some false
      | .payerHoldsDirectInBeneficiary | .beneficiaryHoldsDirectInPayer =>
          let dur1 := f.holdingLeg1StartDay.map (fun s => decide (addCalendarYears s 2 ≤ f.paymentDay))
          optAnd dur1 f.holdingUninterruptedThroughoutPeriod
      | .commonThirdCompanyHoldsDirectInBoth =>
          let dur1 := f.holdingLeg1StartDay.map (fun s => decide (addCalendarYears s 2 ≤ f.paymentDay))
          let dur2 := f.holdingLeg2StartDay.map (fun s => decide (addCalendarYears s 2 ≤ f.paymentDay))
          optAnd (optAnd dur1 dur2) f.holdingUninterruptedThroughoutPeriod
    let payerOut := toBoolOutcome payerOkOpt
    let benOut := toBoolOutcome benOkOpt
    let assocOut := toBoolOutcome assocOkOpt
    let twoYrOut := toBoolOutcome (optAnd assocOkOpt twoYearAtPaymentOpt)
    if payerOkOpt == some false || benOkOpt == some false then
      { overallQualificationStatus := .failsEuMemberStateOrArt263CompanyStatus
      , payerArt263Letter := payerLetter
      , beneficiaryArt263Letter := benLetter
      , payerQualifiesAsEuCompanyArt258_a := payerOut
      , beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 := benOut
      , associatedCompaniesArt258_b := assocOut
      , twoYearHoldingMetAtPaymentArt255_10 := twoYrOut
      , postPaymentDenkavitRefundEligibleHg17_2 := .no }
    else if assocOkOpt == some false then
      { overallQualificationStatus := .failsAssociation25PctOrEuParentRule
      , payerArt263Letter := payerLetter
      , beneficiaryArt263Letter := benLetter
      , payerQualifiesAsEuCompanyArt258_a := payerOut
      , beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 := benOut
      , associatedCompaniesArt258_b := assocOut
      , twoYearHoldingMetAtPaymentArt255_10 := twoYrOut
      , postPaymentDenkavitRefundEligibleHg17_2 := .no }
    else if twoYearAtPaymentOpt == some false then
      if f.holdingUninterruptedThroughoutPeriod == some false then
        { overallQualificationStatus := .failsUninterruptedTwoYearHolding
        , payerArt263Letter := payerLetter
        , beneficiaryArt263Letter := benLetter
        , payerQualifiesAsEuCompanyArt258_a := payerOut
        , beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 := benOut
        , associatedCompaniesArt258_b := assocOut
        , twoYearHoldingMetAtPaymentArt255_10 := .no
        , postPaymentDenkavitRefundEligibleHg17_2 := .no }
      else
        let coreAllTrue : Bool :=
          payerOkOpt == some true && benOkOpt == some true && assocOkOpt == some true
        -- A single short leg establishes failure at payment. A later refund requires
        -- evidence of continuity and commencement for every qualifying holding.
        let allLegsKnown := f.holdingLeg1StartDay.isSome &&
          (f.associationStructure != .commonThirdCompanyHoldsDirectInBoth || f.holdingLeg2StartDay.isSome)
        if !coreAllTrue || !allLegsKnown || f.holdingUninterruptedThroughoutPeriod.isNone then
          { overallQualificationStatus := .pendingEvidence
          , payerArt263Letter := payerLetter
          , beneficiaryArt263Letter := benLetter
          , payerQualifiesAsEuCompanyArt258_a := payerOut
          , beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 := benOut
          , associatedCompaniesArt258_b := assocOut
          , twoYearHoldingMetAtPaymentArt255_10 := .no
          , postPaymentDenkavitRefundEligibleHg17_2 := .pendingEvidence }
        else
          match f.holdingCompletedTwoYearsPostPayment with
          | some true =>
              { overallQualificationStatus := .deniedAtPaymentRefundAfter2YearsHg17_2
              , payerArt263Letter := payerLetter
              , beneficiaryArt263Letter := benLetter
              , payerQualifiesAsEuCompanyArt258_a := .yes
              , beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 := .yes
              , associatedCompaniesArt258_b := .yes
              , twoYearHoldingMetAtPaymentArt255_10 := .no
              , postPaymentDenkavitRefundEligibleHg17_2 := .yes }
          | some false =>
              { overallQualificationStatus := .failsUninterruptedTwoYearHolding
              , payerArt263Letter := payerLetter
              , beneficiaryArt263Letter := benLetter
              , payerQualifiesAsEuCompanyArt258_a := .yes
              , beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 := .yes
              , associatedCompaniesArt258_b := .yes
              , twoYearHoldingMetAtPaymentArt255_10 := .no
              , postPaymentDenkavitRefundEligibleHg17_2 := .no }
          | none =>
              { overallQualificationStatus := .pendingEvidence
              , payerArt263Letter := payerLetter
              , beneficiaryArt263Letter := benLetter
              , payerQualifiesAsEuCompanyArt258_a := .yes
              , beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 := .yes
              , associatedCompaniesArt258_b := .yes
              , twoYearHoldingMetAtPaymentArt255_10 := .no
              , postPaymentDenkavitRefundEligibleHg17_2 := .pendingEvidence }
    else if payerOkOpt == some true && benOkOpt == some true &&
            assocOkOpt == some true && twoYearAtPaymentOpt == some true then
      { overallQualificationStatus := .qualifiesForChapterVAtPayment
      , payerArt263Letter := payerLetter
      , beneficiaryArt263Letter := benLetter
      , payerQualifiesAsEuCompanyArt258_a := .yes
      , beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 := .yes
      , associatedCompaniesArt258_b := .yes
      , twoYearHoldingMetAtPaymentArt255_10 := .yes
      , postPaymentDenkavitRefundEligibleHg17_2 := .notApplicable }
    else
      { overallQualificationStatus := .pendingEvidence
      , payerArt263Letter := payerLetter
      , beneficiaryArt263Letter := benLetter
      , payerQualifiesAsEuCompanyArt258_a := payerOut
      , beneficiaryQualifiesAsEuCompanyOrPermanentEstablishmentArt258 := benOut
      , associatedCompaniesArt258_b := assocOut
      , twoYearHoldingMetAtPaymentArt255_10 := twoYrOut
      , postPaymentDenkavitRefundEligibleHg17_2 :=
          if twoYearAtPaymentOpt.isNone then .pendingEvidence else .notApplicable }

/-!
## 5. Rule 3: PE Deductibility Attribution, Exclusivity, Third-State PE & Romanian CIT Preservation
(Fiscal Code Title VI Chapter V Art. 255(1), (3), (6), (8), (9))
-/

inductive Art255CitRecipientKind where
  | romanianResidentCompany
  | permanentEstablishmentOfRomanianResidentCompany
  | permanentEstablishmentSituatedInRomania
  | foreignCompanyWithoutRomanianPermanentEstablishment
  deriving DecidableEq, Repr

inductive Art255PermanentEstablishmentPayerStatus where
  | fullPaymentAttributedToRomanianPermanentEstablishment
  | partialDeductiblePortionAttributedToRomanianPermanentEstablishment
  | notTreatedAsPayerZeroDeductibility
  | excludedByThirdStatePermanentEstablishmentArt255_8
  | notApplicableResidentCompanyPayer
  | invalidInput
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art255PermanentEstablishmentAttributionFacts where
  payerIsRomanianPermanentEstablishment : Bool
  grossPaymentAmountLei : Rat
  romanianPermanentEstablishmentDeductibleExpenseAmountLei : Option Rat
  permanentEstablishmentTreatedAsPayerOrBeneficialOwner : Option Bool
  paidByOrToThirdStatePermanentEstablishmentOfEuCompany : Option Bool
  companyActivityCarriedThroughThirdStatePermanentEstablishment : Option Bool
  recipientForCitPreservationCheck : Art255CitRecipientKind
  deriving DecidableEq, Repr

structure Art255PermanentEstablishmentAttributionResult where
  romanianPermanentEstablishmentPayerStatusArt255_3 : Art255PermanentEstablishmentPayerStatus
  permanentEstablishmentAttributedPayerAmountLei : Art255AmountStatus
  nonDeductibleUnattributedAmountLei : Art255AmountStatus
  otherCompanyPartsExcludedArt255_6 : Art255BoolStatus
  thirdStatePermanentEstablishmentExclusionTriggeredArt255_8 : Art255BoolStatus
  romanianCitInclusionPreservedArt255_9 : Art255BoolStatus
  deriving DecidableEq, Repr

/--
Evaluates Fiscal Code Art. 255(3), (6), (8), and (9):
- Rejects `grossPaymentAmountLei ≤ 0` or invalid deductibility (`< 0` or `> gross`) as `invalidInput`
  with `.notApplicable` across dependent Art. 255(6)/(8)/(9) outputs.
- Enforces `Art. 255(8)` third-state PE total exclusion BEFORE certifying `Art. 255(3)` PE payer
  attribution or `Art. 255(6)` exclusivity (while preserving `Art. 255(9)` Romanian CIT taxation).
-/
def evalArt255PermanentEstablishmentAttributionAndScopeBoundaries
    (f : Art255PermanentEstablishmentAttributionFacts) : Art255PermanentEstablishmentAttributionResult :=
  let badDed : Bool :=
    match f.romanianPermanentEstablishmentDeductibleExpenseAmountLei with
    | some ded => decide (ded < 0 || ded > f.grossPaymentAmountLei || (!f.payerIsRomanianPermanentEstablishment && ded > 0))
    | none => false
  if f.grossPaymentAmountLei ≤ 0 || badDed then
    { romanianPermanentEstablishmentPayerStatusArt255_3 := .invalidInput
    , permanentEstablishmentAttributedPayerAmountLei := .notApplicable
    , nonDeductibleUnattributedAmountLei := .notApplicable
    , otherCompanyPartsExcludedArt255_6 := .notApplicable
    , thirdStatePermanentEstablishmentExclusionTriggeredArt255_8 := .notApplicable
    , romanianCitInclusionPreservedArt255_9 := .notApplicable }
  else
    let thirdStateExcl : Art255BoolStatus :=
      toBoolOutcome (optAnd f.paidByOrToThirdStatePermanentEstablishmentOfEuCompany f.companyActivityCarriedThroughThirdStatePermanentEstablishment)
    let citPreserved : Art255BoolStatus :=
      match f.recipientForCitPreservationCheck with
      | .romanianResidentCompany
      | .permanentEstablishmentOfRomanianResidentCompany
      | .permanentEstablishmentSituatedInRomania => .yes
      | .foreignCompanyWithoutRomanianPermanentEstablishment => .notApplicable
    match thirdStateExcl with
    | .yes =>
        -- Art. 255(8) excludes the entire Art. 255 regime, blocking Art. 255(3) attribution & (6) exclusivity.
        { romanianPermanentEstablishmentPayerStatusArt255_3 := .excludedByThirdStatePermanentEstablishmentArt255_8
        , permanentEstablishmentAttributedPayerAmountLei := .notApplicable
        , nonDeductibleUnattributedAmountLei := .notApplicable
        , otherCompanyPartsExcludedArt255_6 := .notApplicable
        , thirdStatePermanentEstablishmentExclusionTriggeredArt255_8 := .yes
        , romanianCitInclusionPreservedArt255_9 := citPreserved }
    | .pendingEvidence =>
        { romanianPermanentEstablishmentPayerStatusArt255_3 := .pendingEvidence
        , permanentEstablishmentAttributedPayerAmountLei := .pendingEvidence
        , nonDeductibleUnattributedAmountLei := .pendingEvidence
        , otherCompanyPartsExcludedArt255_6 := .pendingEvidence
        , thirdStatePermanentEstablishmentExclusionTriggeredArt255_8 := .pendingEvidence
        , romanianCitInclusionPreservedArt255_9 := citPreserved }
    | _ =>
        let otherPartsExcluded : Art255BoolStatus :=
          -- Art. 258(c) PE of an EU company. Positive attribution under (3)
          -- suffices for (6) on that portion, independently of any other PE role.
          let payerRole := if f.payerIsRomanianPermanentEstablishment then
              f.romanianPermanentEstablishmentDeductibleExpenseAmountLei.map (fun d => decide (0 < d))
            else some false
          match payerRole, f.permanentEstablishmentTreatedAsPayerOrBeneficialOwner with
          | some true, _ | _, some true => .yes
          | some false, some false => .notApplicable
          | _, _ => .pendingEvidence
        let (peStatus, attAmt, unattAmt) : Art255PermanentEstablishmentPayerStatus × Art255AmountStatus × Art255AmountStatus :=
          if !f.payerIsRomanianPermanentEstablishment then
            (.notApplicableResidentCompanyPayer, .notApplicable, .notApplicable)
          else
            match f.romanianPermanentEstablishmentDeductibleExpenseAmountLei with
            | none => (.pendingEvidence, .pendingEvidence, .pendingEvidence)
            | some ded =>
                if ded == 0 then
                  (.notTreatedAsPayerZeroDeductibility, .determined 0, .determined f.grossPaymentAmountLei)
                else if ded == f.grossPaymentAmountLei then
                  (.fullPaymentAttributedToRomanianPermanentEstablishment, .determined ded, .determined 0)
                else
                  (.partialDeductiblePortionAttributedToRomanianPermanentEstablishment, .determined ded, .determined (f.grossPaymentAmountLei - ded))
        { romanianPermanentEstablishmentPayerStatusArt255_3 := peStatus
        , permanentEstablishmentAttributedPayerAmountLei := attAmt
        , nonDeductibleUnattributedAmountLei := unattAmt
        , otherCompanyPartsExcludedArt255_6 := otherPartsExcluded
        , thirdStatePermanentEstablishmentExclusionTriggeredArt255_8 := .no
        , romanianCitInclusionPreservedArt255_9 := citPreserved }

/-!
## 6. Rule 4: Attestation at Payment, Cessation Notice & Refund / CPF Interest
(Fiscal Code Title VI Chapter V Art. 255(11)-(15), HG pct. 17(2), CPF Arts. 75 & 219(1))
-/

inductive Art255ProcedureStage where
  | attestationAtPaymentArt255_11_12
  | cessationNoticeArt255_13
  | refundApplicationAndInterestArt255_14_15
  deriving DecidableEq, Repr

inductive Art255RefundApplicantKind where
  | payingCompanyOrPermanentEstablishmentArt255_14
  | nonResidentBeneficialOwnerDenkavitHg17_2
  | otherUnauthorizedApplicant
  deriving DecidableEq, Repr

inductive Art255ProcedureStatus where
  | validAttestationExemptionAtPayment
  | invalidOrExpiredAttestationWithholdingApplies
  | immediateNoticeObligationCompliant
  | immediateNoticeRequiredToPayer
  | cessationNoticeNotApplicable
  | refundEligibleWithinOneYearWindow
  | refundOverdueRecipientEntitledToCpfInterest
  | refundCompletedTimely
  | refundClaimTimeBarredCpf219
  | refundClaimIneligibleOrIncomplete
  | outsideHolidayCalendar2025_2032
  | invalidInput
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art255ProcedureFacts where
  procedureStage : Art255ProcedureStage
  paymentDay : Option Day
  attestationIssueDay : Option Day
  attestationPresentedForThisContract : Option Bool
  beneficiaryIsPermanentEstablishment : Option Bool
  hasTaxResidenceProofArt255_12_a : Option Bool
  hasPermanentEstablishmentExistenceProofArt255_12_a : Option Bool
  hasBeneficialOwnerOrPermanentEstablishmentConditionsArt255_12_b : Option Bool
  hasTaxSubjectionProofArt255_12_c : Option Bool
  hasMinimumHoldingProofArt255_12_d : Option Bool
  hasHoldingDurationProofArt255_12_e : Option Bool
  exemptionRequirementsCeased : Option Bool
  immediateNoticeSentToPayer : Option Bool
  withholdingWithheldOnExemptIncome : Option Bool
  refundApplicantKind : Option Art255RefundApplicantKind
  refundIncludesArt255_12Info : Option Bool
  supportingInfoReasonablyRequestedProvided : Option Bool
  entitlementYear : Option Nat
  refundClaimFiledDay : Option Day
  completeRequestAndProofReceivedDay : Option Day
  asOfDay : Option Day
  refundPaidByOneYearDeadline : Option Bool
  deriving DecidableEq, Repr

structure Art255ProcedureResult where
  procedureStatus : Art255ProcedureStatus
  withholdingAppliesAtPaymentArt255_11 : Art255BoolStatus
  attestationValidThroughDayArt255_12 : Art255DateStatus
  immediateNotificationRequiredArt255_13 : Art255BoolStatus
  prescriptionLastDayCpf219 : Art255DateStatus
  oneYearRefundDeadlineArt255_15 : Art255DateStatus
  recipientEntitledToCpfInterestArt255_15 : Art255BoolStatus
  deriving DecidableEq, Repr

private def invalidProcedureDates : Art255ProcedureResult :=
  { procedureStatus := .invalidInput
  , withholdingAppliesAtPaymentArt255_11 := .notApplicable
  , attestationValidThroughDayArt255_12 := .notApplicable
  , immediateNotificationRequiredArt255_13 := .notApplicable
  , prescriptionLastDayCpf219 := .notApplicable
  , oneYearRefundDeadlineArt255_15 := .notApplicable
  , recipientEntitledToCpfInterestArt255_15 := .notApplicable }

/--
Evaluates Fiscal Code Art. 255(11)-(15), HG 1/2016 Title VI pct. 17(2), and CPF Arts. 75 & 219(1):
- `Art. 255(11)-(12)`: an attestation issued *after* the payment date is NOT invalidInput — it proves
  exemption requirements were not attested at payment, so withholding applies at payment
  (`withholdingAppliesAtPaymentArt255_11 = .yes`, leaving refund under Art. 255(14)).
- `Art. 255(13)`: when requirements ceased and `immediateNoticeSentToPayer = none`, returns
  `procedureStatus = .pendingEvidence` with `immediateNotificationRequiredArt255_13 = .yes` so
  clarification asks whether immediate notice has been sent.
- `Art. 255(14)-(15)`: enforces full chronology (`filed >= entitlementYear`, `received >= filed`,
  `asOfDay >= received` and `>= filed`) and surfaces `outsideHolidayCalendar2025_2032` explicitly
  when CPF Art. 75 deadline adjustment falls outside 2025-2032.
-/
def evalArt255AttestationNoticeAndRefund
    (f : Art255ProcedureFacts) : Art255ProcedureResult :=
  match f.procedureStage with
  | .attestationAtPaymentArt255_11_12 =>
      -- Art. 501: the Fiscal Code applies from 1 January 2016.
      if f.paymentDay.any (· < ymd 2016 1 1) then
        invalidProcedureDates
      else
      let validThroughOpt : Option Day := f.attestationIssueDay.map (fun d => addCalendarYears d 1)
      let validThroughOut : Art255DateStatus :=
        match validThroughOpt with
        | some d => .determined d
        | none => if f.attestationPresentedForThisContract == some false then .notApplicable else .pendingEvidence
      let windowOk : Option Bool :=
        match f.attestationIssueDay, validThroughOpt, f.paymentDay with
        | some iss, some exp, some pay => some (decide (iss ≤ pay && pay ≤ exp))
        | _, _, _ => none
      let peProofOk : Option Bool :=
        match f.beneficiaryIsPermanentEstablishment with
        | some true => f.hasPermanentEstablishmentExistenceProofArt255_12_a
        | some false => some true
        | none => if f.hasPermanentEstablishmentExistenceProofArt255_12_a == some true then some true else none
      let itemsOk : Option Bool :=
        optAnd
          (optAnd (optAnd f.attestationPresentedForThisContract f.hasTaxResidenceProofArt255_12_a) peProofOk)
          (optAnd
            (optAnd f.hasBeneficialOwnerOrPermanentEstablishmentConditionsArt255_12_b f.hasTaxSubjectionProofArt255_12_c)
            (optAnd f.hasMinimumHoldingProofArt255_12_d f.hasHoldingDurationProofArt255_12_e))
      let allOk := optAnd windowOk itemsOk
      match allOk with
      | some true =>
          { procedureStatus := .validAttestationExemptionAtPayment
          , withholdingAppliesAtPaymentArt255_11 := .no
          , attestationValidThroughDayArt255_12 := validThroughOut
          , immediateNotificationRequiredArt255_13 := .notApplicable
          , prescriptionLastDayCpf219 := .notApplicable
          , oneYearRefundDeadlineArt255_15 := .notApplicable
          , recipientEntitledToCpfInterestArt255_15 := .notApplicable }
      | some false =>
          { procedureStatus := .invalidOrExpiredAttestationWithholdingApplies
          , withholdingAppliesAtPaymentArt255_11 := .yes
          , attestationValidThroughDayArt255_12 := validThroughOut
          , immediateNotificationRequiredArt255_13 := .notApplicable
          , prescriptionLastDayCpf219 := .notApplicable
          , oneYearRefundDeadlineArt255_15 := .notApplicable
          , recipientEntitledToCpfInterestArt255_15 := .notApplicable }
      | none =>
          { procedureStatus := .pendingEvidence
          , withholdingAppliesAtPaymentArt255_11 := .pendingEvidence
          , attestationValidThroughDayArt255_12 := validThroughOut
          , immediateNotificationRequiredArt255_13 := .notApplicable
          , prescriptionLastDayCpf219 := .notApplicable
          , oneYearRefundDeadlineArt255_15 := .notApplicable
          , recipientEntitledToCpfInterestArt255_15 := .notApplicable }
  | .cessationNoticeArt255_13 =>
      match f.exemptionRequirementsCeased with
      | some false =>
          { procedureStatus := .cessationNoticeNotApplicable
          , withholdingAppliesAtPaymentArt255_11 := .notApplicable
          , attestationValidThroughDayArt255_12 := .notApplicable
          , immediateNotificationRequiredArt255_13 := .no
          , prescriptionLastDayCpf219 := .notApplicable
          , oneYearRefundDeadlineArt255_15 := .notApplicable
          , recipientEntitledToCpfInterestArt255_15 := .notApplicable }
      | some true =>
          let st : Art255ProcedureStatus :=
            match f.immediateNoticeSentToPayer with
            | some true => .immediateNoticeObligationCompliant
            | some false => .immediateNoticeRequiredToPayer
            | none => .pendingEvidence
          { procedureStatus := st
          , withholdingAppliesAtPaymentArt255_11 := .notApplicable
          , attestationValidThroughDayArt255_12 := .notApplicable
          , immediateNotificationRequiredArt255_13 := .yes
          , prescriptionLastDayCpf219 := .notApplicable
          , oneYearRefundDeadlineArt255_15 := .notApplicable
          , recipientEntitledToCpfInterestArt255_15 := .notApplicable }
      | none =>
          { procedureStatus := .pendingEvidence
          , withholdingAppliesAtPaymentArt255_11 := .notApplicable
          , attestationValidThroughDayArt255_12 := .notApplicable
          , immediateNotificationRequiredArt255_13 := .pendingEvidence
          , prescriptionLastDayCpf219 := .notApplicable
          , oneYearRefundDeadlineArt255_15 := .notApplicable
          , recipientEntitledToCpfInterestArt255_15 := .notApplicable }
  | .refundApplicationAndInterestArt255_14_15 =>
      -- CPF Art. 219(1): 5 years starting 1 January of (entitlementYear + 1) -> ends 31 Dec (entitlementYear + 5)
      -- Compare each supplied date even when another step is undocumented.
      let badEntYear := f.entitlementYear.any fun ey =>
        decide (ey < 2016) ||
        f.asOfDay.any (fun d => decide ((civilFromDays d).1 < (ey : Int))) ||
        f.paymentDay.any (fun d => decide ((civilFromDays d).1 > (ey : Int)))
      let paymentOutOfOrder := f.paymentDay.any fun pay =>
        decide (pay < ymd 2016 1 1) ||
        f.refundClaimFiledDay.any (fun d => decide (d < pay)) ||
        f.completeRequestAndProofReceivedDay.any (fun d => decide (d < pay)) ||
        f.asOfDay.any (fun d => decide (d < pay))
      let prescOut : Art255DateStatus :=
        match f.entitlementYear with
        | none => .pendingEvidence
        | some 0 => .notApplicable
        | some ey => adjustCpf75 (ymd ((ey + 5 : Nat) : Int) 12 31)
      let oneYrOut : Art255DateStatus :=
        match f.completeRequestAndProofReceivedDay with
        | none => .pendingEvidence
        | some rcv => adjustCpf75 (addCalendarYears rcv 1)
      let applicantOk : Option Bool :=
        match f.refundApplicantKind with
        | some .payingCompanyOrPermanentEstablishmentArt255_14 => some true
        | some .nonResidentBeneficialOwnerDenkavitHg17_2 => some true
        | some .otherUnauthorizedApplicant => some false
        | none => none
      let baseEligibility :=
        optAnd
          (optAnd f.withholdingWithheldOnExemptIncome applicantOk)
          (optAnd f.refundIncludesArt255_12Info f.supportingInfoReasonablyRequestedProvided)
      let receiptBeforeFilingInvalid : Bool :=
        match f.refundClaimFiledDay, f.completeRequestAndProofReceivedDay with
        | some filed, some rcv => decide (rcv < filed)
        | _, _ => false
      let asOfBeforeClaimInvalid : Bool :=
        (match f.completeRequestAndProofReceivedDay, f.asOfDay with
         | some rcv, some today => decide (today < rcv)
         | _, _ => false) ||
        (match f.refundClaimFiledDay, f.asOfDay with
         | some filed, some today => decide (today < filed)
         | _, _ => false)
      let filedBeforeEntitlementInvalid : Bool :=
        match f.entitlementYear, f.refundClaimFiledDay with
        | some ey, some filed => decide ((civilFromDays filed).1 < (ey : Int))
        | _, _ => false
      let receivedBeforeEntitlementInvalid : Bool :=
        match f.entitlementYear, f.completeRequestAndProofReceivedDay with
        | some ey, some rcv => decide ((civilFromDays rcv).1 < (ey : Int))
        | _, _ => false
      if badEntYear || paymentOutOfOrder || receiptBeforeFilingInvalid || asOfBeforeClaimInvalid ||
         filedBeforeEntitlementInvalid || receivedBeforeEntitlementInvalid then
        invalidProcedureDates
      else if baseEligibility == some false then
        { procedureStatus := .refundClaimIneligibleOrIncomplete
        , withholdingAppliesAtPaymentArt255_11 := .notApplicable
        , attestationValidThroughDayArt255_12 := .notApplicable
        , immediateNotificationRequiredArt255_13 := .notApplicable
        , prescriptionLastDayCpf219 := .notApplicable
        , oneYearRefundDeadlineArt255_15 := .notApplicable
        , recipientEntitledToCpfInterestArt255_15 := .no }
      else if prescOut == .outside2025_2032HolidayTable && f.refundClaimFiledDay.isSome then
        { procedureStatus := .outsideHolidayCalendar2025_2032
        , withholdingAppliesAtPaymentArt255_11 := .notApplicable
        , attestationValidThroughDayArt255_12 := .notApplicable
        , immediateNotificationRequiredArt255_13 := .notApplicable
        , prescriptionLastDayCpf219 := .outside2025_2032HolidayTable
        , oneYearRefundDeadlineArt255_15 := .pendingEvidence
        , recipientEntitledToCpfInterestArt255_15 := .notApplicable }
      else
        let filedInTimeOpt : Option Bool :=
          match f.refundClaimFiledDay, prescOut with
          | some filed, .determined lastDay => some (decide (filed ≤ lastDay))
          | _, _ => none
        if filedInTimeOpt == some false then
          { procedureStatus := .refundClaimTimeBarredCpf219
          , withholdingAppliesAtPaymentArt255_11 := .notApplicable
          , attestationValidThroughDayArt255_12 := .notApplicable
          , immediateNotificationRequiredArt255_13 := .notApplicable
          , prescriptionLastDayCpf219 := prescOut
          , oneYearRefundDeadlineArt255_15 := .notApplicable
          , recipientEntitledToCpfInterestArt255_15 := .no }
        else if baseEligibility == some true && filedInTimeOpt == some true then
          if oneYrOut == .outside2025_2032HolidayTable then
            { procedureStatus := .outsideHolidayCalendar2025_2032
            , withholdingAppliesAtPaymentArt255_11 := .notApplicable
            , attestationValidThroughDayArt255_12 := .notApplicable
            , immediateNotificationRequiredArt255_13 := .notApplicable
            , prescriptionLastDayCpf219 := prescOut
            , oneYearRefundDeadlineArt255_15 := .outside2025_2032HolidayTable
            , recipientEntitledToCpfInterestArt255_15 := .notApplicable }
          else
            match oneYrOut, f.asOfDay, f.refundPaidByOneYearDeadline with
            | .determined deadline, _, some true =>
                { procedureStatus := .refundCompletedTimely
                , withholdingAppliesAtPaymentArt255_11 := .notApplicable
                , attestationValidThroughDayArt255_12 := .notApplicable
                , immediateNotificationRequiredArt255_13 := .notApplicable
                , prescriptionLastDayCpf219 := prescOut
                , oneYearRefundDeadlineArt255_15 := .determined deadline
                , recipientEntitledToCpfInterestArt255_15 := .no }
            | .determined deadline, some today, some false =>
                if today > deadline then
                  { procedureStatus := .refundOverdueRecipientEntitledToCpfInterest
                  , withholdingAppliesAtPaymentArt255_11 := .notApplicable
                  , attestationValidThroughDayArt255_12 := .notApplicable
                  , immediateNotificationRequiredArt255_13 := .notApplicable
                  , prescriptionLastDayCpf219 := prescOut
                  , oneYearRefundDeadlineArt255_15 := .determined deadline
                  , recipientEntitledToCpfInterestArt255_15 := .yes }
                else
                  { procedureStatus := .refundEligibleWithinOneYearWindow
                  , withholdingAppliesAtPaymentArt255_11 := .notApplicable
                  , attestationValidThroughDayArt255_12 := .notApplicable
                  , immediateNotificationRequiredArt255_13 := .notApplicable
                  , prescriptionLastDayCpf219 := prescOut
                  , oneYearRefundDeadlineArt255_15 := .determined deadline
                  , recipientEntitledToCpfInterestArt255_15 := .no }
            | .determined deadline, some today, none =>
                if today ≤ deadline then
                  { procedureStatus := .refundEligibleWithinOneYearWindow
                  , withholdingAppliesAtPaymentArt255_11 := .notApplicable
                  , attestationValidThroughDayArt255_12 := .notApplicable
                  , immediateNotificationRequiredArt255_13 := .notApplicable
                  , prescriptionLastDayCpf219 := prescOut
                  , oneYearRefundDeadlineArt255_15 := .determined deadline
                  , recipientEntitledToCpfInterestArt255_15 := .no }
                else
                  { procedureStatus := .pendingEvidence
                  , withholdingAppliesAtPaymentArt255_11 := .notApplicable
                  , attestationValidThroughDayArt255_12 := .notApplicable
                  , immediateNotificationRequiredArt255_13 := .notApplicable
                  , prescriptionLastDayCpf219 := prescOut
                  , oneYearRefundDeadlineArt255_15 := .determined deadline
                  , recipientEntitledToCpfInterestArt255_15 := .pendingEvidence }
            | _, _, _ =>
                { procedureStatus := .pendingEvidence
                , withholdingAppliesAtPaymentArt255_11 := .notApplicable
                , attestationValidThroughDayArt255_12 := .notApplicable
                , immediateNotificationRequiredArt255_13 := .notApplicable
                , prescriptionLastDayCpf219 := prescOut
                , oneYearRefundDeadlineArt255_15 := oneYrOut
                , recipientEntitledToCpfInterestArt255_15 := .pendingEvidence }
        else
          { procedureStatus := .pendingEvidence
          , withholdingAppliesAtPaymentArt255_11 := .notApplicable
          , attestationValidThroughDayArt255_12 := .notApplicable
          , immediateNotificationRequiredArt255_13 := .notApplicable
          , prescriptionLastDayCpf219 := prescOut
          , oneYearRefundDeadlineArt255_15 := .pendingEvidence
          , recipientEntitledToCpfInterestArt255_15 := .pendingEvidence }

/-!
## 7. Rule 5: Chapter V Exclusions, Arm's-Length Excess, Anti-Abuse & Delimitation
(Fiscal Code Title VI Chapter V Arts. 259(1)-(2), 260(1)-(2), 261)
-/

inductive Art259_261BenefitStatus where
  | fullAmountEligibleForChapterV
  | partialArmsLengthAmountEligibleArt259_2
  | noArmsLengthAmountEligibleArt259_2
  | excludedArt259_1_aProfitOrCapital
  | excludedArt259_1_bProfitParticipatingDebt
  | excludedArt259_1_cConvertibleToProfitShare
  | excludedArt259_1_dNoRepaymentOrOver50Years
  | excludedArt260_2FraudEvasionOrAbuse
  | invalidInput
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art259_261ExclusionsFacts where
  grossPaymentAmountLei : Rat
  isDebtClaimPayment : Bool
  treatedAsProfitDistributionOrCapitalRepaymentArt259_1_a : Option Bool
  debtGivesProfitParticipationRightArt259_1_b : Option Bool
  debtConvertibleToProfitParticipationArt259_1_c : Option Bool
  hasPrincipalRepaymentProvisionArt259_1_d : Option Bool
  principalRepaymentTermYearsArt259_1_d : Option Rat
  specialRelationshipExistsArt259_2 : Option Bool
  armsLengthAmountLeiArt259_2 : Option Rat
  legallyEstablishedFraudEvasionOrAbuseArt260_2 : Option Bool
  deriving DecidableEq, Repr

structure Art259_261ExclusionsResult where
  chapterVBenefitStatus : Art259_261BenefitStatus
  exemptEligibleAmountLei : Art255AmountStatus
  taxableExcessOrExcludedAmountLei : Art255AmountStatus
  domesticAndTreatyAntiAbusePreservedArt260_1 : Art255BoolStatus
  domesticAndTreatyDoubleTaxReliefPreservedArt261 : Art255BoolStatus
  deriving DecidableEq, Repr

/--
Evaluates Fiscal Code Title VI Chapter V Arts. 259(1)(a)-(d), 259(2), 260(1)-(2), and 261:
- Rejects contradictory `hasPrincipalRepaymentProvisionArt259_1_d = false` combined with a supplied
  `principalRepaymentTermYearsArt259_1_d` as `invalidInput`.
- Applies `Art. 260(2)` fraud/evasion/abuse denial, `Art. 259(1)(a)-(d)` exclusions (including
  strict `> 50` years boundary), and `Art. 259(2)` arm's-length split (`exempt = min(gross, al)`,
  `excess = max(0, gross - al)`).
- Preserves domestic/treaty anti-abuse (`Art. 260(1)`) and double-taxation relief (`Art. 261`).
-/
def evalArt259To261ExclusionsArmsLengthAndDelimitation
    (f : Art259_261ExclusionsFacts) : Art259_261ExclusionsResult :=
  let invalidTerm : Bool :=
    match f.principalRepaymentTermYearsArt259_1_d with
    | some yrs => decide (yrs < 0)
    | none => false
  let contradictoryNoRepaymentWithTerm : Bool :=
    f.isDebtClaimPayment &&
    f.hasPrincipalRepaymentProvisionArt259_1_d == some false &&
    f.principalRepaymentTermYearsArt259_1_d.isSome
  let conflictingDebtFacts := !f.isDebtClaimPayment &&
    (f.debtGivesProfitParticipationRightArt259_1_b == some true ||
     f.debtConvertibleToProfitParticipationArt259_1_c == some true ||
     f.hasPrincipalRepaymentProvisionArt259_1_d == some true ||
     f.principalRepaymentTermYearsArt259_1_d.isSome)
  let invalidArmsLen : Bool :=
    match f.armsLengthAmountLeiArt259_2 with
    | some al => decide (al < 0)
    | none => false
  let (st, exemptAmt, excessAmt) : Art259_261BenefitStatus × Art255AmountStatus × Art255AmountStatus :=
    if f.grossPaymentAmountLei ≤ 0 then
      (.invalidInput, .notApplicable, .notApplicable)
    else if f.legallyEstablishedFraudEvasionOrAbuseArt260_2 == some true then
      (.excludedArt260_2FraudEvasionOrAbuse, .determined 0, .determined f.grossPaymentAmountLei)
    else if invalidTerm || contradictoryNoRepaymentWithTerm || conflictingDebtFacts || invalidArmsLen then
      (.invalidInput, .notApplicable, .notApplicable)
    else if f.treatedAsProfitDistributionOrCapitalRepaymentArt259_1_a == some true then
      (.excludedArt259_1_aProfitOrCapital, .determined 0, .determined f.grossPaymentAmountLei)
    else if f.isDebtClaimPayment && f.debtGivesProfitParticipationRightArt259_1_b == some true then
      (.excludedArt259_1_bProfitParticipatingDebt, .determined 0, .determined f.grossPaymentAmountLei)
    else if f.isDebtClaimPayment && f.debtConvertibleToProfitParticipationArt259_1_c == some true then
      (.excludedArt259_1_cConvertibleToProfitShare, .determined 0, .determined f.grossPaymentAmountLei)
    else if f.isDebtClaimPayment &&
            (f.hasPrincipalRepaymentProvisionArt259_1_d == some false ||
             (match f.principalRepaymentTermYearsArt259_1_d with
              | some yrs => decide (yrs > 50)
              | none => false)) then
      (.excludedArt259_1_dNoRepaymentOrOver50Years, .determined 0, .determined f.grossPaymentAmountLei)
    else
      let debtChecksClear : Bool :=
        if !f.isDebtClaimPayment then true
        else
          f.debtGivesProfitParticipationRightArt259_1_b == some false &&
          f.debtConvertibleToProfitParticipationArt259_1_c == some false &&
          f.hasPrincipalRepaymentProvisionArt259_1_d == some true &&
          (match f.principalRepaymentTermYearsArt259_1_d with
           | some yrs => decide (yrs ≤ 50)
           | none => false)
      let coreClear : Bool :=
        f.legallyEstablishedFraudEvasionOrAbuseArt260_2 == some false &&
        f.treatedAsProfitDistributionOrCapitalRepaymentArt259_1_a == some false &&
        debtChecksClear
      if !coreClear then
        (.pendingEvidence, .pendingEvidence, .pendingEvidence)
      else
        match f.specialRelationshipExistsArt259_2 with
        | none => (.pendingEvidence, .pendingEvidence, .pendingEvidence)
        | some false => (.fullAmountEligibleForChapterV, .determined f.grossPaymentAmountLei, .determined 0)
        | some true =>
            match f.armsLengthAmountLeiArt259_2 with
            | none => (.pendingEvidence, .pendingEvidence, .pendingEvidence)
            | some al =>
                if al = 0 then
                  (.noArmsLengthAmountEligibleArt259_2, .determined 0, .determined f.grossPaymentAmountLei)
                else if f.grossPaymentAmountLei ≤ al then
                  (.fullAmountEligibleForChapterV, .determined f.grossPaymentAmountLei, .determined 0)
                else
                  (.partialArmsLengthAmountEligibleArt259_2, .determined al, .determined (f.grossPaymentAmountLei - al))
  { chapterVBenefitStatus := st
  , exemptEligibleAmountLei := exemptAmt
  , taxableExcessOrExcludedAmountLei := excessAmt
  , domesticAndTreatyAntiAbusePreservedArt260_1 := .yes
  , domesticAndTreatyDoubleTaxReliefPreservedArt261 := .yes }

/-!
## 8. Universal Kernel-Checked Lean Proofs
-/

/-- Art. 256: late-payment penalties are NEVER considered interest under Chapter V. -/
theorem art256_late_payment_penalty_never_interest :
    (evalArt256And257InterestAndRoyaltyClassification ⟨.latePaymentPenalty⟩).isInterestArt256 = false ∧
    (evalArt256And257InterestAndRoyaltyClassification ⟨.latePaymentPenalty⟩).eligibleForChapterVScope = false := by
  decide +kernel

/-- Art. 255(8): when gross payment and deductibility are valid, payments by or to a third-state PE
of an EU company through which the company's business is carried on ALWAYS exclude Art. 255 and
prevent Art. 255(3) PE attribution & Art. 255(6) exclusivity. -/
theorem art255_8_third_state_permanent_establishment_blocks_art255_attribution
    (f : Art255PermanentEstablishmentAttributionFacts)
    (hGross : ¬ (f.grossPaymentAmountLei ≤ 0))
    (hDed : (match f.romanianPermanentEstablishmentDeductibleExpenseAmountLei with
       | some ded => decide (ded < 0 || ded > f.grossPaymentAmountLei || (!f.payerIsRomanianPermanentEstablishment && ded > 0))
       | none => false) = false)
    (hPaid : f.paidByOrToThirdStatePermanentEstablishmentOfEuCompany = some true)
    (hAct : f.companyActivityCarriedThroughThirdStatePermanentEstablishment = some true) :
    (evalArt255PermanentEstablishmentAttributionAndScopeBoundaries f).thirdStatePermanentEstablishmentExclusionTriggeredArt255_8 = .yes ∧
    (evalArt255PermanentEstablishmentAttributionAndScopeBoundaries f).romanianPermanentEstablishmentPayerStatusArt255_3 = .excludedByThirdStatePermanentEstablishmentArt255_8 ∧
    (evalArt255PermanentEstablishmentAttributionAndScopeBoundaries f).otherCompanyPartsExcludedArt255_6 = .notApplicable := by
  simp only [evalArt255PermanentEstablishmentAttributionAndScopeBoundaries, hDed, hPaid, hAct]
  simp [hGross, optAnd, toBoolOutcome]

/-- Art. 255(13): whenever exemption requirements cease to be met, immediate notification to the
paying company or paying PE is always required. -/
theorem art255_13_ceased_requirements_always_require_immediate_notice
    (f : Art255ProcedureFacts)
    (hStage : f.procedureStage = .cessationNoticeArt255_13)
    (hCeased : f.exemptionRequirementsCeased = some true) :
    (evalArt255AttestationNoticeAndRefund f).immediateNotificationRequiredArt255_13 = .yes := by
  simp [evalArt255AttestationNoticeAndRefund, hStage, hCeased]

/-- Art. 260(1) & Art. 261: Chapter V NEVER excludes domestic or treaty anti-fraud/anti-abuse
provisions (`Art. 260(1)`) or domestic/treaty double-taxation relief rules (`Art. 261`). -/
theorem art260_1_and_art261_always_preserved
    (f : Art259_261ExclusionsFacts) :
    (evalArt259To261ExclusionsArmsLengthAndDelimitation f).domesticAndTreatyAntiAbusePreservedArt260_1 = .yes ∧
    (evalArt259To261ExclusionsArmsLengthAndDelimitation f).domesticAndTreatyDoubleTaxReliefPreservedArt261 = .yes := by
  exact ⟨rfl, rfl⟩

/-- Art. 258(a) & Art. 263(o): a post-Brexit UK or non-EU third-state company cannot qualify as a
company of an EU Member State under Art. 258(a). -/
theorem art258_non_eu_or_uk_company_fails_eu_status
    (jur : Art263Jurisdiction)
    (hNonEu : jur = .unitedKingdomPostBrexit ∨ jur = .nonEuThirdState)
    (a b c : Option Bool) :
    companyQualifiesArt258_a jur a b c = some false := by
  rcases hNonEu with rfl | rfl <;> rfl

/-!
## 9. Kernel-Checked Concrete Regressions
-/

example :
    -- B1: Germany -> France company payment (no Romanian nexus) fails; unknown-core Denkavit stays pendingEvidence
    let company : Art258_263EntityAndAssociationFacts := {
      payerEntityKind := .company
      payerCompanyJurisdiction := .germany
      payerCompanyFormListedInArt263 := some true
      payerTaxResidentWithoutThirdStateTieBreak := some true
      payerSubjectToListedCorporateTaxWithoutExemption := some true
      beneficiaryEntityKind := .company
      beneficiaryCompanyJurisdiction := .france
      beneficiaryCompanyFormListedInArt263 := some true
      beneficiaryTaxResidentWithoutThirdStateTieBreak := some true
      beneficiarySubjectToListedCorporateTaxWithoutExemption := some true
      beneficiaryPermanentEstablishmentJurisdiction := none
      beneficiaryPermanentEstablishmentFixedPlaceOfBusiness := none
      beneficiaryPermanentEstablishmentSubjectToQualifyingTax := none
      associationStructure := .beneficiaryHoldsDirectInPayer
      commonParentJurisdiction := none
      commonParentQualifiesArt258_a := none
      directHoldingLeg1Percent := some 100
      directHoldingLeg2Percent := none
      holdingLeg1StartDay := some (ymd 2020 1 1)
      holdingLeg2StartDay := none
      holdingUninterruptedThroughoutPeriod := some true
      paymentDay := ymd 2026 6 1
      holdingCompletedTwoYearsPostPayment := none
    }
    let noRo := evalArt258To263EuCompanyAndAssociation company
    let short := evalArt258To263EuCompanyAndAssociation { company with
      payerCompanyJurisdiction := .romania
      holdingLeg1StartDay := some (ymd 2024 6 2)
      holdingUninterruptedThroughoutPeriod := none
      holdingCompletedTwoYearsPostPayment := some true }
    let unkDenk := evalArt258To263EuCompanyAndAssociation {
      payerEntityKind := .company
      payerCompanyJurisdiction := .romania
      payerCompanyFormListedInArt263 := none
      payerTaxResidentWithoutThirdStateTieBreak := none
      payerSubjectToListedCorporateTaxWithoutExemption := none
      beneficiaryEntityKind := .company
      beneficiaryCompanyJurisdiction := .france
      beneficiaryCompanyFormListedInArt263 := none
      beneficiaryTaxResidentWithoutThirdStateTieBreak := none
      beneficiarySubjectToListedCorporateTaxWithoutExemption := none
      beneficiaryPermanentEstablishmentJurisdiction := none
      beneficiaryPermanentEstablishmentFixedPlaceOfBusiness := none
      beneficiaryPermanentEstablishmentSubjectToQualifyingTax := none
      associationStructure := .beneficiaryHoldsDirectInPayer
      commonParentJurisdiction := none
      commonParentQualifiesArt258_a := none
      directHoldingLeg1Percent := none
      directHoldingLeg2Percent := none
      holdingLeg1StartDay := some (ymd 2025 1 1)
      holdingLeg2StartDay := none
      holdingUninterruptedThroughoutPeriod := some true
      paymentDay := ymd 2026 6 1
      holdingCompletedTwoYearsPostPayment := some true
    }
    noRo.overallQualificationStatus = .failsEuMemberStateOrArt263CompanyStatus ∧
    short.twoYearHoldingMetAtPaymentArt255_10 = .no ∧
    short.postPaymentDenkavitRefundEligibleHg17_2 = .pendingEvidence ∧
    unkDenk.overallQualificationStatus = .pendingEvidence ∧
    unkDenk.postPaymentDenkavitRefundEligibleHg17_2 = .pendingEvidence := by
  decide +kernel

example :
    -- B2 + B3: Post-payment attestation -> WHT applies (not invalidInput); 2028 entitlementYear -> outsideHolidayCalendar2025_2032
    let postAtt := evalArt255AttestationNoticeAndRefund {
      procedureStage := .attestationAtPaymentArt255_11_12
      paymentDay := some (ymd 2026 6 1)
      attestationIssueDay := some (ymd 2026 6 15)
      attestationPresentedForThisContract := some true
      beneficiaryIsPermanentEstablishment := some false
      hasTaxResidenceProofArt255_12_a := some true
      hasPermanentEstablishmentExistenceProofArt255_12_a := none
      hasBeneficialOwnerOrPermanentEstablishmentConditionsArt255_12_b := some true
      hasTaxSubjectionProofArt255_12_c := some true
      hasMinimumHoldingProofArt255_12_d := some true
      hasHoldingDurationProofArt255_12_e := some true
      exemptionRequirementsCeased := none
      immediateNoticeSentToPayer := none
      withholdingWithheldOnExemptIncome := none
      refundApplicantKind := none
      refundIncludesArt255_12Info := none
      supportingInfoReasonablyRequestedProvided := none
      entitlementYear := none
      refundClaimFiledDay := none
      completeRequestAndProofReceivedDay := none
      asOfDay := none
      refundPaidByOneYearDeadline := none
    }
    let claim : Art255ProcedureFacts := {
      procedureStage := .refundApplicationAndInterestArt255_14_15
      paymentDay := none
      attestationIssueDay := none
      attestationPresentedForThisContract := none
      beneficiaryIsPermanentEstablishment := none
      hasTaxResidenceProofArt255_12_a := none
      hasPermanentEstablishmentExistenceProofArt255_12_a := none
      hasBeneficialOwnerOrPermanentEstablishmentConditionsArt255_12_b := none
      hasTaxSubjectionProofArt255_12_c := none
      hasMinimumHoldingProofArt255_12_d := none
      hasHoldingDurationProofArt255_12_e := none
      exemptionRequirementsCeased := none
      immediateNoticeSentToPayer := none
      withholdingWithheldOnExemptIncome := some true
      refundApplicantKind := some .payingCompanyOrPermanentEstablishmentArt255_14
      refundIncludesArt255_12Info := some true
      supportingInfoReasonablyRequestedProvided := some true
      entitlementYear := some 2028
      refundClaimFiledDay := some (ymd 2029 1 10)
      completeRequestAndProofReceivedDay := some (ymd 2029 1 10)
      asOfDay := some (ymd 2029 6 1)
      refundPaidByOneYearDeadline := some false
    }
    let out2028 := evalArt255AttestationNoticeAndRefund claim
    let premature := evalArt255AttestationNoticeAndRefund { claim with
      entitlementYear := some 2026
      paymentDay := some (ymd 2026 6 2)
      refundClaimFiledDay := some (ymd 2026 6 1)
      completeRequestAndProofReceivedDay := some (ymd 2026 6 6) }
    premature.procedureStatus = .invalidInput ∧
    premature.oneYearRefundDeadlineArt255_15 = .notApplicable ∧
    premature.recipientEntitledToCpfInterestArt255_15 = .notApplicable ∧
    postAtt.procedureStatus = .invalidOrExpiredAttestationWithholdingApplies ∧
    postAtt.withholdingAppliesAtPaymentArt255_11 = .yes ∧
    out2028.procedureStatus = .outsideHolidayCalendar2025_2032 := by
  decide +kernel

example :
    -- B4 + N2: Art. 255(8) third-state PE blocks Art. 255(3)/(6) attribution; Art. 259(1)(d) false + term 10 -> invalidInput
    let pe : Art255PermanentEstablishmentAttributionFacts := {
      payerIsRomanianPermanentEstablishment := true
      grossPaymentAmountLei := 100000
      romanianPermanentEstablishmentDeductibleExpenseAmountLei := some 100000
      permanentEstablishmentTreatedAsPayerOrBeneficialOwner := some true
      paidByOrToThirdStatePermanentEstablishmentOfEuCompany := some true
      companyActivityCarriedThroughThirdStatePermanentEstablishment := some true
      recipientForCitPreservationCheck := .permanentEstablishmentSituatedInRomania
    }
    let ts := evalArt255PermanentEstablishmentAttributionAndScopeBoundaries pe
    let attributed := evalArt255PermanentEstablishmentAttributionAndScopeBoundaries { pe with
      paidByOrToThirdStatePermanentEstablishmentOfEuCompany := none
      companyActivityCarriedThroughThirdStatePermanentEstablishment := some false
      romanianPermanentEstablishmentDeductibleExpenseAmountLei := some 1
      permanentEstablishmentTreatedAsPayerOrBeneficialOwner := none }
    let debt : Art259_261ExclusionsFacts := {
      grossPaymentAmountLei := 50000
      isDebtClaimPayment := true
      treatedAsProfitDistributionOrCapitalRepaymentArt259_1_a := some false
      debtGivesProfitParticipationRightArt259_1_b := some false
      debtConvertibleToProfitParticipationArt259_1_c := some false
      hasPrincipalRepaymentProvisionArt259_1_d := some false
      principalRepaymentTermYearsArt259_1_d := some 10
      specialRelationshipExistsArt259_2 := some false
      armsLengthAmountLeiArt259_2 := none
      legallyEstablishedFraudEvasionOrAbuseArt260_2 := some false
    }
    let badDebt := evalArt259To261ExclusionsArmsLengthAndDelimitation debt
    let contradictory := evalArt259To261ExclusionsArmsLengthAndDelimitation { debt with
      isDebtClaimPayment := false }
    let zero := evalArt259To261ExclusionsArmsLengthAndDelimitation { debt with
      isDebtClaimPayment := false
      principalRepaymentTermYearsArt259_1_d := none
      specialRelationshipExistsArt259_2 := some true
      armsLengthAmountLeiArt259_2 := some 0 }
    contradictory.chapterVBenefitStatus = .invalidInput ∧
    zero.chapterVBenefitStatus = .noArmsLengthAmountEligibleArt259_2 ∧
    zero.taxableExcessOrExcludedAmountLei = .determined 50000 ∧
    attributed.otherCompanyPartsExcludedArt255_6 = .yes ∧
    attributed.nonDeductibleUnattributedAmountLei = .determined 99999 ∧
    ts.romanianPermanentEstablishmentPayerStatusArt255_3 = .excludedByThirdStatePermanentEstablishmentArt255_8 ∧
    ts.permanentEstablishmentAttributedPayerAmountLei = .notApplicable ∧
    ts.otherCompanyPartsExcludedArt255_6 = .notApplicable ∧
    badDebt.chapterVBenefitStatus = .invalidInput := by
  decide +kernel

end RoFiscal.Articles.Art255_264
