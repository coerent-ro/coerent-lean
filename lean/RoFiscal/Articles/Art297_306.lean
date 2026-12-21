-- ABOUTME: Formalization of Romanian Fiscal Code Title VII Chapter X (Arts. 297, 299, 301, 302, 303, 304, 305 and 306) and HG 1/2016 Titlul VII pct. 67, 69, 71-80, 83-84.
-- ABOUTME: Covers deduction scope and pre-registration, documentary formalities and exercise timing, non-registered/EU refunds, D300 regularizations/reorganizations, non-capital and stateful capital-good adjustments, and Art. 306 transitional rules.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T08
import RoFiscal.Resolve.Resolve
import RoFiscal.Corpus.BatchAProvenance
import RoFiscal.Articles.Art269_270s1
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.VatResidual

open RoFiscal.Core

/-- Advance a `Core.Date` by `months` calendar months, clamping day to `daysInMonth` of the target month. -/
def dateShift (d : Core.Date) (months : Nat) : Core.Date :=
  let m0 : Nat := if d.month ≥ 1 then d.month - 1 else 0
  let total : Nat := m0 + months
  let y : Int := d.year + (total / 12 : Nat)
  let m : Nat := total % 12 + 1
  { year := y, month := m, day := min d.day (daysInMonth y m) }

/-- Given a date in month `(y, m)`, return the civil `Day` of day `dayNum` in the following month. -/
def dateNext (d : Core.Date) (dayNum : Nat) : Day :=
  let nxt := dateShift d 1
  ymd nxt.year nxt.month dayNum

/-- `Art. 301(2)` 1-year correction-invoice cutoff adjusted for weekends and Romanian public holidays
    per `CPF Art. 75` & `CPC Art. 181(1) pct. 3, (2)` using `CpfBridge.evalNextWorkingDayVerdict`. -/
def art301CorrectionExpiryVerdict (correctionReceived : Core.Date) : Verdict Day :=
  if !correctionReceived.isValid then .blocked (.outOfScope 30102)
  else RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (dateShift correctionReceived 12).serial

/-- **Div 13 Resolution (`Art. 301(1)-(3)`)**: enforces `registered316`, `formalitiesMet ≤ filing`,
    `filing.year ≤ arose.year + 3 || lateConditionsMet`, CPF prescription, and 1-year correction-invoice clock
    adjusted to the first working day per `CPF Art. 75` & `CPC Art. 181(1) pct. 3, (2)` via the shared guarded
    `art301CorrectionExpiryVerdict` (blocking with missing holiday data outside `2025..2032` rather than refusing). -/
def canArt301ClaimDeduction (registered316 : Bool) (arose : Core.Date) (formalitiesMet : Option Day)
    (filing : Core.Date) (prescription : Day) (correctionReceived : Option Core.Date)
    (lateConditionsMet : Bool) : Verdict Bool :=
  let baseOk : Bool :=
    registered316 && arose.isValid && filing.isValid && decide (arose.serial ≤ filing.serial) &&
    formalitiesMet.any (fun d => decide (d ≤ filing.serial)) &&
    (decide (filing.year ≤ arose.year + 3) || lateConditionsMet)
  if !baseOk then
    .value false
  else match correctionReceived with
    | none => .value (decide (filing.serial ≤ prescription))
    | some d =>
        if !d.isValid || decide (filing.serial < d.serial) then
          .value false
        else match art301CorrectionExpiryVerdict d with
          | .blocked b => .blocked b
          | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
          | .value cutoff => .value (decide (filing.serial ≤ cutoff))

end RoFiscal.Articles.VatResidual

namespace RoFiscal.Articles.VatSpecial

open RoFiscal.Core

/-- Repeal date of former `Art. 305(9)` `1,000 lei` (`100,000 bani`) capital-goods adjustment de minimis (`2024-07-01`). -/
def art305DeMinimisRepealDay : Day := ymd 2024 7 1
def art305FormerDeMinimisExactBani : Rat := 100000 -- 1,000.00 lei (former Art. 305(9), HG VII pct. 79(4))

/-- F6 (former `Art. 305(9)`, repealed `2024-07-01`, `HG 1/2016 Titlul VII pct. 79(4)`):
    For events strictly prior to `2024-07-01`, an adjustment whose magnitude is strictly below
    `1,000 lei` (`100,000 bani`) is suppressed to `0`; adjustments with `|adj| ≥ 100,000 bani`
    (and all adjustments on/after `2024-07-01`) remain due in full. -/
def applyArt305DeMinimis (eventDay : Day) (adjExactBani : Rat) : Rat :=
  if eventDay < art305DeMinimisRepealDay then
    if -art305FormerDeMinimisExactBani < adjExactBani && adjExactBani < art305FormerDeMinimisExactBani then 0
    else adjExactBani
  else adjExactBani

end RoFiscal.Articles.VatSpecial

namespace RoFiscal.Articles.Art297_306

open RoFiscal.Core RoFiscal.Corpus RoFiscal.Resolve

/-- The first day the stored text of Title VII governs. -/
private def firstCoveredDay : Day := RoFiscal.Articles.VatSpecial.vatRateMinValidDay
private def roEuAccessionDay : Day := ymd 2007 1 1
private def art306CutoffDay : Day := ymd 2015 12 31

/-- Exact Gregorian calendar date `(year, month, day)` of a civil `Day`. -/
private def dayToDate297 (d : Day) : Core.Date :=
  Core.Date.ofDay d

/-- Exact T08 corpus pins for all 43 active leaves of `Arts. 297, 299, 301, 302, 303, 304, 305, 306`. -/
def art297_306_cites : List Cite := [
  { art := 29700, para := 100, textSha := 0x32308d91a43ea94ef674e6cc541bc99887116cc8da8cbabff2d90d5eca724397 }, -- fiscal_code:297(1)
  { art := 29700, para := 200, textSha := 0x21c68b5f7e08c85d37bedb329e12896be9d3558728bde9a25fde853cd3c52a7e }, -- fiscal_code:297(2)
  { art := 29700, para := 300, textSha := 0x8655e1048d1b6414a0f1029b563a87f4cb2dddd9316332a32d8e16678221a030 }, -- fiscal_code:297(3)
  { art := 29700, para := 400, textSha := 0x16676fbb23ebd4d152db5883555f43284a20c1be1252dd19657390e9eac6b35e }, -- fiscal_code:297(4)
  { art := 29700, para := 500, textSha := 0xf5873ca987efd4d1615c4014cd9cdf34cbd3504f6f723dfd90d59ac658d2bbff }, -- fiscal_code:297(5)
  { art := 29700, para := 600, textSha := 0x404268b13cd0e568750f9a04f54663f4b93b6c4ab1a6427886f1818aa72ca375 }, -- fiscal_code:297(6)
  { art := 29700, para := 700, textSha := 0x4705771ee85d3982a3646dcfe7589161a1912a81d83d3779ea684bd5695c853e }, -- fiscal_code:297(7)
  { art := 29700, para := 800, textSha := 0xc76faa55b7109d8d0c24a6571f281e0d140b67f81111dfe4b5104a0a664a5c28 }, -- fiscal_code:297(8)
  { art := 29900, para := 100, textSha := 0xc80df3dc846c95cdae5db479a585a1dcdc921a43d3b8416ce8695c5d7e913945 }, -- fiscal_code:299(1)
  { art := 29900, para := 200, textSha := 0x6608a149d0c886dd3b12d7c983ec35f72fffd366b932e3652a6ef7fff29d0784 }, -- fiscal_code:299(2)
  { art := 30100, para := 100, textSha := 0xf315a57e25aaff78ad3688fec5e9c44f451b777d07f23ddbd532f4b6c56a1df1 }, -- fiscal_code:301(1)
  { art := 30100, para := 200, textSha := 0x74c59cc5a2f3d93adb9b552f98c187fbb12f4892b8dc85625b85ac4ed33c0295 }, -- fiscal_code:301(2)
  { art := 30100, para := 300, textSha := 0x8b4e07ad768a27c12d358cad78b6b4372123e5b8b771da6fe2e76a34d0d27daf }, -- fiscal_code:301(3)
  { art := 30100, para := 400, textSha := 0xf4e5d69324a2a317eca225649bb1f4d6c3827760772f9e2369622a75b7e574a8 }, -- fiscal_code:301(4)
  { art := 30200, para := 100, textSha := 0xf4ab6f320b6c699b87ac1c94cc511cc6f5e349c0b106357284a5f1e21d6a2704 }, -- fiscal_code:302(1)
  { art := 30200, para := 200, textSha := 0xd1faa3eaf67b217d2ee47d5a4caccdb917c97bf171c458c6ddc212165a9451d3 }, -- fiscal_code:302(2)
  { art := 30200, para := 300, textSha := 0x485164abc789d7a45a7e5dd1df6bc3b817699159dbc5e152bc5ff7808c337312 }, -- fiscal_code:302(3)
  { art := 30200, para := 400, textSha := 0x83140b6263814df5e542d7d4485c483fedea81702f2da602655d3803954cb54f }, -- fiscal_code:302(4)
  { art := 30300, para := 100, textSha := 0x22f93d81e17664ce4eb9a5baa76037645eb86e4d1e381a850e5dab6df4fb312b }, -- fiscal_code:303(1)
  { art := 30300, para := 200, textSha := 0x23daf52cad6e0758a1d75a781e1c5fe8c64e043fea2086d43614f1e2aa1ca44c }, -- fiscal_code:303(2)
  { art := 30300, para := 300, textSha := 0xafa8fcc0c6121d04ab6a388b6c0832ed348469a53e9ee545f0bcd945b8a51cc5 }, -- fiscal_code:303(3)
  { art := 30300, para := 400, textSha := 0xba2f8227f8d109b6afaac09306438cdb9f201b30bad6167cad4e1b4d028a5936 }, -- fiscal_code:303(4)
  { art := 30300, para := 500, textSha := 0x420eec772b955d6c2f144dd7bba41d31c0596d8697af5b6c3c4ea76033ffb59c }, -- fiscal_code:303(5)
  { art := 30300, para := 600, textSha := 0xc8325b64d7e204d20e7d31bd55bde811f8938d97a0e6eec2bcabcdaafb3740a7 }, -- fiscal_code:303(6)
  { art := 30300, para := 700, textSha := 0x46c226274a4a8107a3593777c2c4b764fcecccb095ebf5febbb0c4633862fd58 }, -- fiscal_code:303(7)
  { art := 30300, para := 800, textSha := 0x722b30f08d6e4547c160166302ccd29843ba7ba119515bf3b2dea429c43b0aaa }, -- fiscal_code:303(8)
  { art := 30300, para := 900, textSha := 0x0fcb66d6525f6006719d672f39b432a9fa13ef8bb10e341367b6e236ab445cbc }, -- fiscal_code:303(9)
  { art := 30300, para := 1000, textSha := 0x2f9b6d466d3bf74cfc9bff7bb602801185a960649796166b4cdf4110f62bf7a5 }, -- fiscal_code:303(10)
  { art := 30300, para := 1100, textSha := 0x4d52355901229a4b0d91b75e3249696174085854e00cf711f638bdeceb204054 }, -- fiscal_code:303(11)
  { art := 30300, para := 1200, textSha := 0x42e5052cda3acf8e3e6f223d14e37e91153aecc3a57ba88bd92a65dbf9b85696 }, -- fiscal_code:303(12)
  { art := 30400, para := 100, textSha := 0x28a034b5bb5931000b10ff26b29f7eb633f350a5bdfde4137d790eb2c70ec4af }, -- fiscal_code:304(1)
  { art := 30400, para := 200, textSha := 0x12624ea2e259c52935e99bfe37a9147cc5c7c74efebc4983d42982b783df9728 }, -- fiscal_code:304(2)
  { art := 30500, para := 100, textSha := 0xcbd03e8ba8e3d05b35a3adc55f4dd8cf013d5dc7bf32f68501b33a505b682fc3 }, -- fiscal_code:305(1)
  { art := 30500, para := 200, textSha := 0x4a29203b9e9a12375a5c377ebc3c72e1fb3dc06813e98c1924705d014caeefdf }, -- fiscal_code:305(2)
  { art := 30500, para := 300, textSha := 0x6703ca9c681b4650e9b6e8bc6507daad9e1a8bfe31ce0259d4b45a7cea7dd2e7 }, -- fiscal_code:305(3)
  { art := 30500, para := 400, textSha := 0xfe3433d610a197f7fae18788077f4889e1c76e39d96ca71de2e8e1c30fcb0327 }, -- fiscal_code:305(4)
  { art := 30500, para := 500, textSha := 0x00bf3491f30257679c2de29f5dc58ac567fbbb2c4759b7786aa55a224a367512 }, -- fiscal_code:305(5)
  { art := 30500, para := 501, textSha := 0x0073e361963afe6e8c3c2b0d6a258a1c5438186722e80bf955aa57f75da6600d }, -- fiscal_code:305(5^1)
  { art := 30500, para := 600, textSha := 0xe1b9f5e75385a449798abd243e1fb94d76ebe3ff32b11dbd54be0da7ac2f57d0 }, -- fiscal_code:305(6)
  { art := 30500, para := 700, textSha := 0xa1041fbe64d97e816b0892bb052b4fc54322e448ded307ae743a2035a62d84dc }, -- fiscal_code:305(7)
  { art := 30500, para := 800, textSha := 0xe8e8bfa8f2117541374bf0e7a15ef72acb6417eca264141d605e1a456d0eed03 }, -- fiscal_code:305(8)
  { art := 30600, para := 100, textSha := 0x0945bd1bb90f8d2deaf4154a6aa7288f741e1ff8a256c633f3426dfab30099a8 }, -- fiscal_code:306(1)
  { art := 30600, para := 200, textSha := 0xd05004f25db8e957b7b49c37cd3dfc4de87dc8d8202916e6fd2bc1f32abb7095 }  -- fiscal_code:306(2)
]

theorem art297_306_cites_fresh :
    art297_306_cites.length = 43 ∧
    art297_306_cites.all (citeFresh RoFiscal.Generated.CF.T08.tree) = true := by
  decide +kernel

/-!
## 1. `Art. 297(4)-(8)` & `HG 1/2016 pct. 67, 83-84`: Deduction Scope, Pre-Registration, Exclusions & Fraud Refusal
-/

inductive IntendedUse297_4To6 where
  | taxableOperationsArt297_4a
  | abroadEconomicActivityArt297_4b
  | exemptWithDeductionArt292_1_294_295_296Art297_4c
  | financialOrInsuranceNonEuOrExportArt297_4d
  | goingConcernTransferArt270_7_271_6Art297_4e
  | excludedFreeGoodsOrServicesArt270_8_271_5Art297_5
  | preRegistrationPurchaseArt297_6
  | exemptWithoutDeductionOrNonEconomic
deriving DecidableEq, Repr

/-- Statutory exceptions to the `Art. 297(7)(b)` alcohol/tobacco deduction bar:
    only resale, service provision, and `Art. 270(8)(b)` / `Art. 271(5)(b)` (promotion, advertising,
    samples, and qualifying business purposes) are excepted; protocol/sponsorship falls under
    `Art. 270(8)(c)` / `Art. 271(5)(a)` and does NOT qualify for alcohol/tobacco deduction. -/
inductive AlcoholTobaccoException297_7b where
  | forResale
  | forServiceProvision
  | promotionAdvertisingOrBusinessPurposeArt270_8b_271_5b
  | protocolOrSponsorshipNotInArt297_7b
  | noStatutoryException
deriving DecidableEq, Repr

structure DeductionScope297Facts where
  operationDay : Day
  intendedUse : IntendedUse297_4To6
  /-- `Art. 297(8)`: tax authorities proved beyond any doubt that buyer knew or should have known of VAT fraud in the chain. -/
  fraudRefusalProvenBeyondDoubtArt297_8 : Option Bool := none
  /-- `Art. 297(8)`: whether the tax authorities have actually exercised their power to refuse deduction. -/
  taxAuthorityActuallyRefusedDeductionArt297_8 : Option Bool := none
  /-- `Art. 297(7)(a)`: VAT on pass-through sums paid/collected in the name and on behalf of another person (`Art. 286(4)(e)`). -/
  isPassThroughAmountArt297_7a : Option Bool := none
  /-- `Art. 297(7)(b)`: acquisition of alcoholic beverages or tobacco products. -/
  isAlcoholOrTobaccoArt297_7b : Option Bool := none
  /-- Required when `isAlcoholOrTobaccoArt297_7b = some true`: specific statutory exception under `Art. 297(7)(b)`. -/
  alcoholTobaccoException : Option AlcoholTobaccoException297_7b := none
  -- For Art. 297(4)(b) abroad economic activity:
  appliesSmallEnterpriseRegimeAbroad : Option Bool := none
  wouldBeDeductibleIfPerformedInRomania : Option Bool := none
  -- For Art. 297(4)(d) Art. 292(2)(a) pts. 1-5 & (b) financial/insurance operations & disclosed intermediaries:
  clientOutsideEuOrDirectExportLink : Option Bool := none
  disclosedIntermediaryForSuchOperations : Option Bool := none
  /-- For `disclosedIntermediaryForSuchOperations = some true`: underlying transaction is a qualifying `Art. 292(2)(a) pts. 1-5` or `(b)` operation. -/
  underlyingOperationQualifiesArt292_2a1To5Or2b : Option Bool := none
  -- For Art. 297(4)(e) going-concern transfer (Art. 270(7) / Art. 271(6)):
  vatWouldHaveAppliedToTransfer : Option Bool := none
  -- For Art. 297(5) Art. 270(8) / Art. 271(5):
  doesNotContraveneArt297_4 : Option Bool := none
  -- For Art. 297(6), HG pct. 67(4),(14)-(16) (ordinary pre-reg) & HG pct. 83(11)-(12)/84 (SME transition):
  subsequentlyRegisteredArt316 : Option Bool := none
  /-- Whether the taxpayer applied the `Art. 310` small-enterprise exemption before `Art. 316` registration (`HG pct. 83(11)-(12)` vs `HG pct. 67(14)`). -/
  appliedSmallEnterpriseExemptionArt310BeforeReg : Option Bool := none
  /-- `HG pct. 67(4),(14)`: objective evidence confirming economic-activity intent at the time of preparatory purchase (ordinary pre-reg). -/
  preparatoryIntentConfirmedByObjectiveEvidenceHg67_4 : Option Bool := none
  /-- `HG pct. 83(11)`: goods in stock, unexpired capital assets, WIP or unused services at SME transition to `Art. 316`. -/
  goodsInStockOrCapitalAssetsOrUnusedServicesAtReg : Option Bool := none
  intendedForArt297_4OperationsAfterReg : Option Bool := none
  /-- `HG pct. 67(14)` / `Art. 301(2)`: deduction exercised within the statutory prescription period. -/
  withinArt301_2PrescriptionPeriod : Option Bool := none
  /-- `HG pct. 67(15)`: VAT already claimed/recovered under `Art. 302` (blocks duplicate deduction via D300). -/
  alreadyClaimedOrRefundedUnderArt302 : Option Bool := none
deriving DecidableEq, Repr

inductive DeductionScope297Status where
  | deductibleUnderArt297_4
  | deductibleUnderArt297_5FreeGoodsOrServices
  | deductibleOrdinaryPreRegistrationArt297_6Hg67_14
  | deductibleSmallEnterpriseTransitionPreRegistrationArt297_6Hg83
  | refusedFraudProvenBeyondDoubtArt297_8
  | authorityEmpoweredToRefuseFraudArt297_8
  | deniedPassThroughAmountArt297_7a
  | deniedAlcoholOrTobaccoArt297_7b
  | deniedPreRegistrationPrescriptionExpiredArt297_6
  | deniedPreRegistrationAlreadyClaimedArt302Hg67_15
  | deniedNonDeductibleUseOrConditionsNotMet
  | conflictingArt297Facts
  | missingDeductionScopeEvidence
deriving DecidableEq, Repr

structure DeductionScope297Result where
  status : DeductionScope297Status
  deductionRightAllowed : Option Bool
  /-- `Art. 297(6)` / `HG pct. 83(11)-(12)`: `some true` only for SME transition adjustments (entered in the first or a subsequent D300 within prescription); `some false` for ordinary pre-registration under `HG pct. 67(4),(14)`. -/
  preRegistrationAdjustmentRequired : Option Bool
  /-- `Art. 297(8)`: whether tax authorities have the statutory power to refuse deduction based on proved fraud knowledge. -/
  taxAuthorityMayRefuseArt297_8 : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art297DeductionScopeMissingFacts (f : DeductionScope297Facts) : List FactKey :=
  if f.fraudRefusalProvenBeyondDoubtArt297_8 == some true then
    if f.taxAuthorityActuallyRefusedDeductionArt297_8.isNone then
      [.inputFact "f_tax_authority_actually_refused_deduction_art297_8" []]
    else []
  else
    let base : List FactKey :=
      (if f.fraudRefusalProvenBeyondDoubtArt297_8.isNone then [.inputFact "f_fraud_refusal_proven_beyond_doubt_art297_8" []] else []) ++
      (if f.isPassThroughAmountArt297_7a.isNone then [.inputFact "f_is_pass_through_amount_art297_7a" []] else []) ++
      (if f.isAlcoholOrTobaccoArt297_7b.isNone then [.inputFact "f_is_alcohol_or_tobacco_art297_7b" []] else []) ++
      (if f.isAlcoholOrTobaccoArt297_7b == some true && f.alcoholTobaccoException.isNone then
        [.inputFact "f_alcohol_tobacco_exception" []]
       else [])
    let extra : List FactKey := match f.intendedUse with
      | .abroadEconomicActivityArt297_4b =>
          (if f.appliesSmallEnterpriseRegimeAbroad.isNone then [.inputFact "f_applies_small_enterprise_regime_abroad" []] else []) ++
          (if f.wouldBeDeductibleIfPerformedInRomania.isNone then [.inputFact "f_would_be_deductible_if_performed_in_romania" []] else [])
      | .financialOrInsuranceNonEuOrExportArt297_4d =>
          (if f.disclosedIntermediaryForSuchOperations.isNone then [.inputFact "f_disclosed_intermediary_for_such_operations" []] else []) ++
          (if f.clientOutsideEuOrDirectExportLink.isNone then [.inputFact "f_client_outside_eu_or_direct_export_link" []] else []) ++
          (if f.disclosedIntermediaryForSuchOperations == some true && f.underlyingOperationQualifiesArt292_2a1To5Or2b.isNone then
            [.inputFact "f_underlying_operation_qualifies_art292_2a1_to5_or2b" []]
           else [])
      | .goingConcernTransferArt270_7_271_6Art297_4e =>
          if f.vatWouldHaveAppliedToTransfer.isNone then [.inputFact "f_vat_would_have_applied_to_transfer" []] else []
      | .excludedFreeGoodsOrServicesArt270_8_271_5Art297_5 =>
          if f.doesNotContraveneArt297_4.isNone then [.inputFact "f_does_not_contravene_art297_4" []] else []
      | .preRegistrationPurchaseArt297_6 =>
          (if f.subsequentlyRegisteredArt316.isNone then [.inputFact "f_subsequently_registered_art316" []] else []) ++
          (if f.intendedForArt297_4OperationsAfterReg.isNone then [.inputFact "f_intended_for_art297_4_operations_after_reg" []] else []) ++
          (if f.withinArt301_2PrescriptionPeriod.isNone then [.inputFact "f_within_art301_2_prescription_period" []] else []) ++
          (if f.alreadyClaimedOrRefundedUnderArt302.isNone then [.inputFact "f_already_claimed_or_refunded_under_art302" []] else []) ++
          (if f.appliedSmallEnterpriseExemptionArt310BeforeReg.isNone then [.inputFact "f_applied_small_enterprise_exemption_art310_before_reg" []] else []) ++
          (if f.appliedSmallEnterpriseExemptionArt310BeforeReg == some false &&
              f.preparatoryIntentConfirmedByObjectiveEvidenceHg67_4.isNone then
            [.inputFact "f_preparatory_intent_confirmed_by_objective_evidence_hg67_4" []]
           else if f.appliedSmallEnterpriseExemptionArt310BeforeReg == some true &&
              f.goodsInStockOrCapitalAssetsOrUnusedServicesAtReg.isNone then
            [.inputFact "f_goods_in_stock_or_capital_assets_or_unused_services_at_reg" []]
           else [])
      | _ => []
    base ++ extra

/-- Evaluates `Art. 297(4)-(8)`, `HG 1/2016 pct. 67(4),(14)-(16)` and `HG pct. 83(11)-(12)/84`:
    - Separates the tax authorities' statutory power to refuse upon proved fraud (`Art. 297(8)`) from an actual refusal;
    - Enforces `Art. 297(7)(a)` pass-through bar and `Art. 297(7)(b)` alcohol/tobacco exceptions strictly (`Art. 270(8)(b)/271(5)(b)`, NOT protocol/sponsorship);
    - Distinguishes principal vs disclosed intermediary conditions under `Art. 297(4)(d)`;
    - Separates ordinary pre-registration (`HG pct. 67(4),(14)-(16)`, where consumed preparatory services qualify without remaining stock and without an SME transition adjustment) from SME transition (`HG pct. 83(11)-(12)/84`, first or subsequent D300 within prescription, excluding prior `Art. 302` claims). -/
def evalArt297DeductionScopeAndPreReg (f : DeductionScope297Facts) : Verdict DeductionScope297Result :=
  if f.operationDay < firstCoveredDay then
    .blocked (.beforeCoverage firstCoveredDay)
  else if f.fraudRefusalProvenBeyondDoubtArt297_8 == some true then
    match f.taxAuthorityActuallyRefusedDeductionArt297_8 with
    | some true => .value ⟨.refusedFraudProvenBeyondDoubtArt297_8, some false, none, some true, []⟩
    | some false => .value ⟨.authorityEmpoweredToRefuseFraudArt297_8, none, none, some true, []⟩
    | none => .value ⟨.missingDeductionScopeEvidence, none, none, some true, art297DeductionScopeMissingFacts f⟩
  else if f.fraudRefusalProvenBeyondDoubtArt297_8 == some false &&
          f.taxAuthorityActuallyRefusedDeductionArt297_8 == some true then
    .value ⟨.conflictingArt297Facts, none, none, some false, []⟩
  else if f.isPassThroughAmountArt297_7a == some true then
    .value ⟨.deniedPassThroughAmountArt297_7a, some false, none, f.fraudRefusalProvenBeyondDoubtArt297_8, []⟩
  else if f.isAlcoholOrTobaccoArt297_7b == some true &&
          (f.alcoholTobaccoException == some .noStatutoryException ||
           f.alcoholTobaccoException == some .protocolOrSponsorshipNotInArt297_7b) then
    .value ⟨.deniedAlcoholOrTobaccoArt297_7b, some false, none, f.fraudRefusalProvenBeyondDoubtArt297_8, []⟩
  else if f.isAlcoholOrTobaccoArt297_7b == some true && f.alcoholTobaccoException.isNone then
    .value ⟨.missingDeductionScopeEvidence, none, none, f.fraudRefusalProvenBeyondDoubtArt297_8, art297DeductionScopeMissingFacts f⟩
  else
    let commonMissing :=
      f.fraudRefusalProvenBeyondDoubtArt297_8.isNone ||
      f.isPassThroughAmountArt297_7a.isNone ||
      f.isAlcoholOrTobaccoArt297_7b.isNone
    let mayRef := f.fraudRefusalProvenBeyondDoubtArt297_8
    match f.intendedUse with
    | .exemptWithoutDeductionOrNonEconomic =>
        .value ⟨.deniedNonDeductibleUseOrConditionsNotMet, some false, none, mayRef, []⟩
    | .taxableOperationsArt297_4a | .exemptWithDeductionArt292_1_294_295_296Art297_4c =>
        if commonMissing then .value ⟨.missingDeductionScopeEvidence, none, none, mayRef, art297DeductionScopeMissingFacts f⟩
        else .value ⟨.deductibleUnderArt297_4, some true, some false, some false, []⟩
    | .abroadEconomicActivityArt297_4b =>
        if f.appliesSmallEnterpriseRegimeAbroad == some true ||
           f.wouldBeDeductibleIfPerformedInRomania == some false then
          .value ⟨.deniedNonDeductibleUseOrConditionsNotMet, some false, none, mayRef, []⟩
        else if commonMissing || f.appliesSmallEnterpriseRegimeAbroad.isNone ||
                f.wouldBeDeductibleIfPerformedInRomania.isNone then
          .value ⟨.missingDeductionScopeEvidence, none, none, mayRef, art297DeductionScopeMissingFacts f⟩
        else
          .value ⟨.deductibleUnderArt297_4, some true, some false, some false, []⟩
    | .financialOrInsuranceNonEuOrExportArt297_4d =>
        if f.clientOutsideEuOrDirectExportLink == some false then
          .value ⟨.deniedNonDeductibleUseOrConditionsNotMet, some false, none, mayRef, []⟩
        else match f.disclosedIntermediaryForSuchOperations with
          | none => .value ⟨.missingDeductionScopeEvidence, none, none, mayRef, art297DeductionScopeMissingFacts f⟩
          | some false =>
              if commonMissing || f.clientOutsideEuOrDirectExportLink.isNone then
                .value ⟨.missingDeductionScopeEvidence, none, none, mayRef, art297DeductionScopeMissingFacts f⟩
              else
                .value ⟨.deductibleUnderArt297_4, some true, some false, some false, []⟩
          | some true =>
              if f.underlyingOperationQualifiesArt292_2a1To5Or2b == some false then
                .value ⟨.deniedNonDeductibleUseOrConditionsNotMet, some false, none, mayRef, []⟩
              else if commonMissing || f.clientOutsideEuOrDirectExportLink.isNone ||
                      f.underlyingOperationQualifiesArt292_2a1To5Or2b.isNone then
                .value ⟨.missingDeductionScopeEvidence, none, none, mayRef, art297DeductionScopeMissingFacts f⟩
              else
                .value ⟨.deductibleUnderArt297_4, some true, some false, some false, []⟩
    | .goingConcernTransferArt270_7_271_6Art297_4e =>
        if f.vatWouldHaveAppliedToTransfer == some false then
          .value ⟨.deniedNonDeductibleUseOrConditionsNotMet, some false, none, mayRef, []⟩
        else if commonMissing || f.vatWouldHaveAppliedToTransfer.isNone then
          .value ⟨.missingDeductionScopeEvidence, none, none, mayRef, art297DeductionScopeMissingFacts f⟩
        else
          .value ⟨.deductibleUnderArt297_4, some true, some false, some false, []⟩
    | .excludedFreeGoodsOrServicesArt270_8_271_5Art297_5 =>
        if f.doesNotContraveneArt297_4 == some false then
          .value ⟨.deniedNonDeductibleUseOrConditionsNotMet, some false, none, mayRef, []⟩
        else if commonMissing || f.doesNotContraveneArt297_4.isNone then
          .value ⟨.missingDeductionScopeEvidence, none, none, mayRef, art297DeductionScopeMissingFacts f⟩
        else
          .value ⟨.deductibleUnderArt297_5FreeGoodsOrServices, some true, some false, some false, []⟩
    | .preRegistrationPurchaseArt297_6 =>
        if f.withinArt301_2PrescriptionPeriod == some false then
          .value ⟨.deniedPreRegistrationPrescriptionExpiredArt297_6, some false, some false, mayRef, []⟩
        else if f.alreadyClaimedOrRefundedUnderArt302 == some true then
          .value ⟨.deniedPreRegistrationAlreadyClaimedArt302Hg67_15, some false, some false, mayRef, []⟩
        else if f.subsequentlyRegisteredArt316 == some false ||
                f.intendedForArt297_4OperationsAfterReg == some false then
          .value ⟨.deniedNonDeductibleUseOrConditionsNotMet, some false, some false, mayRef, []⟩
        else match f.appliedSmallEnterpriseExemptionArt310BeforeReg with
          | none => .value ⟨.missingDeductionScopeEvidence, none, none, mayRef, art297DeductionScopeMissingFacts f⟩
          | some false =>
              -- Ordinary pre-registration (HG pct. 67(4),(14)-(16)): documented preparatory purchases
              -- qualify even if services were already consumed before Art. 316 registration; no SME transition adjustment.
              if f.preparatoryIntentConfirmedByObjectiveEvidenceHg67_4 == some false then
                .value ⟨.deniedNonDeductibleUseOrConditionsNotMet, some false, some false, mayRef, []⟩
              else if commonMissing || f.subsequentlyRegisteredArt316.isNone ||
                      f.intendedForArt297_4OperationsAfterReg.isNone ||
                      f.withinArt301_2PrescriptionPeriod.isNone ||
                      f.alreadyClaimedOrRefundedUnderArt302.isNone ||
                      f.preparatoryIntentConfirmedByObjectiveEvidenceHg67_4.isNone then
                .value ⟨.missingDeductionScopeEvidence, none, none, mayRef, art297DeductionScopeMissingFacts f⟩
              else
                .value ⟨.deductibleOrdinaryPreRegistrationArt297_6Hg67_14, some true, some false, some false, []⟩
          | some true =>
              -- SME transition (Art. 310(11) & HG pct. 83(11)-(12), 84): requires inventory / unexpired capital assets /
              -- unused services at registration; positive adjustment entered in the first or a subsequent D300 within prescription.
              if f.goodsInStockOrCapitalAssetsOrUnusedServicesAtReg == some false then
                .value ⟨.deniedNonDeductibleUseOrConditionsNotMet, some false, some false, mayRef, []⟩
              else if commonMissing || f.subsequentlyRegisteredArt316.isNone ||
                      f.intendedForArt297_4OperationsAfterReg.isNone ||
                      f.withinArt301_2PrescriptionPeriod.isNone ||
                      f.alreadyClaimedOrRefundedUnderArt302.isNone ||
                      f.goodsInStockOrCapitalAssetsOrUnusedServicesAtReg.isNone then
                .value ⟨.missingDeductionScopeEvidence, none, none, mayRef, art297DeductionScopeMissingFacts f⟩
              else
                .value ⟨.deductibleSmallEnterpriseTransitionPreRegistrationArt297_6Hg83, some true, some true, some false, []⟩

/-!
## 2. `Art. 299(1)-(2)` & `Art. 301(1)-(3)` (`HG pct. 69, 71`): Documentary Formalities, Exercise Timing & Prescription
-/

inductive AcquisitionDocRoute299 where
  | domesticStandardOrCashVatArt299_1a
  | reverseChargeArt307_2To6Art299_1b
  | importPaidVatArt299_1c
  | importDeferredVatArt326_4_5Art299_1d
  | icaArt299_1e
  | deemedIcaTransferArt273_2aArt299_1f
  | alternativeDocumentHg69Art299_2
deriving DecidableEq, Repr

/-- Typed alternative-document categories under `HG pct. 69(3)-(6)` tied to the actual acquisition type
    so cash-VAT payment proof and import VAT statements are never bypassed. -/
inductive Hg69AlternativeDocKind where
  | simplifiedInvoiceOrFiscalReceiptHg69_3_6
  | supplierDuplicateReplacingLostOriginalHg69_4
  | customsDuplicateOrStampedAutomatedImportDeclarationHg69_4_5
deriving DecidableEq, Repr

structure ExerciseAndDocs299_301Facts where
  route : AcquisitionDocRoute299
  /-- Date on which the deduction right arose (`Art. 297(1)-(3)`). -/
  entitlementDay : Day
  /-- Date on which all required `Art. 299` documents and formalities were satisfied (optional if unmet). -/
  formalitiesMetDay : Option Day := none
  /-- Date of filing the D300 VAT return claiming the deduction (`Art. 301(1)-(2)`). -/
  returnFilingDay : Day
  /-- Statutory CPF prescription end date for the entitlement period (`Art. 301(2)`). -/
  prescriptionEndDay : Day
  taxpayerRegisteredArt316 : Option Bool := none
  substantiveEntitlementArt297To300 : Option Bool := none
  -- Art. 299(1)(a)-(f) & (2) documentary evidence:
  hasArt319Invoice : Option Bool := none
  cashVatAppliesArt297_2_3 : Option Bool := none
  hasPaymentProofArt299_1a : Option Bool := none
  hasArt320_1SelfInvoice : Option Bool := none
  hasCustomsImportDeclarationOrActNamingImporter : Option Bool := none
  /-- `Art. 299(1)(d)`: customs import declaration or ascertaining act states the amount of VAT due. -/
  customsDeclarationOrActStatesVatDueArt299_1d : Option Bool := none
  holdsSingleAuthOrNoCustomsDeclarationDuty : Option Bool := none
  hasImportVatExciseDeclaration : Option Bool := none
  hasImportVatPaymentProof : Option Bool := none
  /-- Output VAT recorded in the chargeability period for an import, reverse charge or
      intra-EU acquisition. Missing reporting can be corrected under HG 69(8)-(9). -/
  recordedOutputVatInChargeabilityD300 : Option Bool := none
  hasOriginMsArt319_9Document : Option Bool := none
  -- Art. 299(2) & HG pct. 69(3)-(6) typed alternative document evidence:
  hg69AlternativeDocKind : Option Hg69AlternativeDocKind := none
  holdsAlternativeDocumentUnderHg69 : Option Bool := none
  /-- `HG pct. 69(3),(6)`: simplified invoice or fiscal receipt shows the beneficiary's VAT code and VAT amount. -/
  alternativeDocShowsBeneficiaryVatCodeAndVatHg69 : Option Bool := none
  /-- For `customsDuplicateOrStampedAutomatedImportDeclarationHg69_4_5`: whether import VAT is deferred under `Art. 326(4)-(5)`. -/
  importIsDeferredArt326_4_5 : Option Bool := none
  -- Art. 301(2) corrective-invoice 1-year rule (computed via `VatResidual.art301CorrectionExpiryVerdict`) & Art. 301(3) / HG pct. 71(3):
  isCorrectiveInvoiceFromSupplierArt301_2 : Option Bool := none
  correctiveInvoiceReceivedDay : Option Day := none
  hg71_3RegisteredMailNotificationAndCopiesSent : Option Bool := none
deriving DecidableEq, Repr

inductive ExerciseAndDocs299_301Status where
  | exercisableSamePeriodOrWithinPrescriptionArt301_1_2
  | exercisableDelayedOver3YearsHg71_3MetArt301_3
  | exercisablePostPrescriptionCorrectiveInvoiceArt301_2
  | substantiveDocsMetD300ReportingCorrectionRequiredHg69_8
  | cannotExerciseNotRegisteredArt316
  | deniedNoSubstantiveEntitlementArt297To300
  | deniedMissingRequiredArt299Documents
  | deniedFormalitiesNotMetByFilingDay
  | deniedMissingOver3YearsHg71_3NotificationArt301_3
  | deniedPrescribedOrCorrectiveForfeitedArt301_2
  | conflictingExerciseFacts
  | missingExerciseOrDocumentEvidence
deriving DecidableEq, Repr

structure ExerciseAndDocs299_301Result where
  status : ExerciseAndDocs299_301Status
  art299DocumentsSatisfied : Option Bool
  overThreeConsecutiveYearsRuleTriggered : Option Bool
  canExerciseInThisReturn : Option Bool
  /-- `Art. 301(2)`: exact 1-year corrective-invoice deadline computed via `VatResidual.art301CorrectionExpiryVerdict` (`CPF Art. 75` working-day rollover). -/
  computedCorrectiveInvoiceCutoffDay : Option Day
  /-- `HG pct. 69(8)-(9)`: substantive documents are met but missing D300 output reporting requires correction without forfeiting the deduction right. -/
  d300ReportingCorrectionRequiredHg69_8 : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art299ImportPaidMissingFacts (f : ExerciseAndDocs299_301Facts) : List FactKey :=
  (if f.holdsSingleAuthOrNoCustomsDeclarationDuty.isNone then [.inputFact "f_holds_single_auth_or_no_customs_declaration_duty" []] else []) ++
  (if f.hasImportVatPaymentProof.isNone then [.inputFact "f_has_import_vat_payment_proof" []] else []) ++
  (if f.holdsSingleAuthOrNoCustomsDeclarationDuty == some true && f.hasImportVatExciseDeclaration.isNone then
    [.inputFact "f_has_import_vat_excise_declaration" []]
   else if f.holdsSingleAuthOrNoCustomsDeclarationDuty == some false && f.hasCustomsImportDeclarationOrActNamingImporter.isNone then
    [.inputFact "f_has_customs_import_declaration_or_act_naming_importer" []]
   else [])

private def art299ImportDeferredMissingFacts (f : ExerciseAndDocs299_301Facts) : List FactKey :=
  (if f.hasCustomsImportDeclarationOrActNamingImporter.isNone then [.inputFact "f_has_customs_import_declaration_or_act_naming_importer" []] else []) ++
  (if f.customsDeclarationOrActStatesVatDueArt299_1d.isNone then [.inputFact "f_customs_declaration_or_act_states_vat_due_art299_1d" []] else []) ++
  (if f.recordedOutputVatInChargeabilityD300.isNone then [.inputFact "f_recorded_output_vat_in_chargeability_d300" []] else [])

private def art299And301MissingFacts (f : ExerciseAndDocs299_301Facts) (over3Yrs : Bool) : List FactKey :=
  let base : List FactKey :=
    (if f.taxpayerRegisteredArt316.isNone then [.inputFact "f_taxpayer_registered_art316" []] else []) ++
    (if f.substantiveEntitlementArt297To300.isNone then [.inputFact "f_substantive_entitlement_art297_to300" []] else []) ++
    (if f.formalitiesMetDay.isNone then [.inputFact "f_formalities_met_date" []] else [])
  let routeFacts : List FactKey := match f.route with
    | .domesticStandardOrCashVatArt299_1a =>
        (if f.hasArt319Invoice.isNone then [.inputFact "f_has_art319_invoice" []] else []) ++
        (if f.cashVatAppliesArt297_2_3.isNone then [.inputFact "f_cash_vat_applies_art297_2_3" []] else []) ++
        (if f.cashVatAppliesArt297_2_3 == some true && f.hasPaymentProofArt299_1a.isNone then
          [.inputFact "f_has_payment_proof_art299_1a" []]
         else [])
    | .reverseChargeArt307_2To6Art299_1b | .icaArt299_1e =>
        if !(f.hasArt319Invoice == some true || f.hasArt320_1SelfInvoice == some true) then
          (if f.hasArt319Invoice.isNone then [.inputFact "f_has_art319_invoice" []] else []) ++
          (if f.hasArt320_1SelfInvoice.isNone then [.inputFact "f_has_art320_1_self_invoice" []] else [])
        else if f.recordedOutputVatInChargeabilityD300.isNone then
          [.inputFact "f_recorded_output_vat_in_chargeability_d300" []]
        else []
    | .importPaidVatArt299_1c =>
        art299ImportPaidMissingFacts f
    | .importDeferredVatArt326_4_5Art299_1d =>
        art299ImportDeferredMissingFacts f
    | .deemedIcaTransferArt273_2aArt299_1f =>
        if !(f.hasOriginMsArt319_9Document == some true || f.hasArt320_1SelfInvoice == some true) then
          (if f.hasOriginMsArt319_9Document.isNone then [.inputFact "f_has_origin_ms_art319_9_document" []] else []) ++
          (if f.hasArt320_1SelfInvoice.isNone then [.inputFact "f_has_art320_1_self_invoice" []] else [])
        else if f.recordedOutputVatInChargeabilityD300.isNone then
          [.inputFact "f_recorded_output_vat_in_chargeability_d300" []]
        else []
    | .alternativeDocumentHg69Art299_2 =>
        (if f.holdsAlternativeDocumentUnderHg69.isNone then [.inputFact "f_holds_alternative_document_under_hg69" []] else []) ++
        (if f.hg69AlternativeDocKind.isNone then [.inputFact "f_hg69_alternative_doc_kind" []] else []) ++
        (match f.hg69AlternativeDocKind with
         | some .simplifiedInvoiceOrFiscalReceiptHg69_3_6 =>
             (if f.alternativeDocShowsBeneficiaryVatCodeAndVatHg69.isNone then [.inputFact "f_alternative_doc_shows_beneficiary_vat_code_and_vat_hg69" []] else []) ++
             (if f.cashVatAppliesArt297_2_3.isNone then [.inputFact "f_cash_vat_applies_art297_2_3" []] else []) ++
             (if f.cashVatAppliesArt297_2_3 == some true && f.hasPaymentProofArt299_1a.isNone then
               [.inputFact "f_has_payment_proof_art299_1a" []]
              else [])
         | some .supplierDuplicateReplacingLostOriginalHg69_4 =>
             (if f.cashVatAppliesArt297_2_3.isNone then [.inputFact "f_cash_vat_applies_art297_2_3" []] else []) ++
             (if f.cashVatAppliesArt297_2_3 == some true && f.hasPaymentProofArt299_1a.isNone then
               [.inputFact "f_has_payment_proof_art299_1a" []]
              else [])
         | some .customsDuplicateOrStampedAutomatedImportDeclarationHg69_4_5 =>
             (if f.importIsDeferredArt326_4_5.isNone then [.inputFact "f_import_is_deferred_art326_4_5" []] else []) ++
             (match f.importIsDeferredArt326_4_5 with
              | some false => art299ImportPaidMissingFacts f
              | some true => art299ImportDeferredMissingFacts f
              | none => [])
         | none => [])
  let nominalPlus1Yr : Day := (RoFiscal.Articles.VatResidual.dateShift (dayToDate297 f.entitlementDay) 12).serial
  let needsCorrFlag : Bool :=
    f.correctiveInvoiceReceivedDay.isSome ||
    decide (f.prescriptionEndDay < f.returnFilingDay) ||
    decide (nominalPlus1Yr < f.returnFilingDay)
  let corrFacts : List FactKey :=
    (if needsCorrFlag && f.isCorrectiveInvoiceFromSupplierArt301_2.isNone then
      [.inputFact "f_is_corrective_invoice_from_supplier_art301_2" []]
     else []) ++
    (if f.isCorrectiveInvoiceFromSupplierArt301_2 == some true && f.correctiveInvoiceReceivedDay.isNone then
      [.inputFact "f_corrective_invoice_received_date" []]
     else []) ++
    (if over3Yrs && f.hg71_3RegisteredMailNotificationAndCopiesSent.isNone then
      [.inputFact "f_hg71_3_registered_mail_notification_and_copies_sent" []]
     else [])
  base ++ routeFacts ++ corrFacts

private inductive Docs299Status where
  | met
  | metNeedsD300ReportingHg69_8
  | metD300ReportingUnknown
  | missingDoc
  | incomplete

private def checkOutputReporting299 (f : ExerciseAndDocs299_301Facts) : Docs299Status :=
  match f.recordedOutputVatInChargeabilityD300 with
  | some true => .met
  | some false => .metNeedsD300ReportingHg69_8
  | none => .metD300ReportingUnknown

private def checkImportPaidVatDocs299 (f : ExerciseAndDocs299_301Facts) : Docs299Status :=
  if f.hasImportVatPaymentProof == some false then .missingDoc
  else match f.holdsSingleAuthOrNoCustomsDeclarationDuty with
    | none => .incomplete
    | some true =>
        -- Single-authorization / no customs-declaration-duty importer MUST hold the VAT & excise declaration.
        if f.hasImportVatExciseDeclaration == some false then .missingDoc
        else match f.hasImportVatExciseDeclaration, f.hasImportVatPaymentProof with
          | some true, some true => .met
          | _, _ => .incomplete
    | some false =>
        if f.hasCustomsImportDeclarationOrActNamingImporter == some false then .missingDoc
        else match f.hasCustomsImportDeclarationOrActNamingImporter, f.hasImportVatPaymentProof with
          | some true, some true => .met
          | _, _ => .incomplete

private def checkImportDeferredVatDocs299 (f : ExerciseAndDocs299_301Facts) : Docs299Status :=
  -- Art. 299(1)(d) substantive document requires naming importer AND stating VAT due;
  -- missing D300 reporting is handled separately under HG pct. 69(8)-(9) (correctable, does not extinguish right).
  if f.hasCustomsImportDeclarationOrActNamingImporter == some false ||
     f.customsDeclarationOrActStatesVatDueArt299_1d == some false then .missingDoc
  else match f.hasCustomsImportDeclarationOrActNamingImporter, f.customsDeclarationOrActStatesVatDueArt299_1d with
    | some true, some true => checkOutputReporting299 f
    | _, _ => .incomplete

private def checkArt299DocsDetailed (f : ExerciseAndDocs299_301Facts) : Docs299Status :=
  match f.route with
  | .domesticStandardOrCashVatArt299_1a =>
      if f.hasArt319Invoice == some false then .missingDoc
      else if f.cashVatAppliesArt297_2_3 == some true && f.hasPaymentProofArt299_1a == some false then .missingDoc
      else match f.hasArt319Invoice, f.cashVatAppliesArt297_2_3, f.hasPaymentProofArt299_1a with
        | some true, some false, _ => .met
        | some true, some true, some true => .met
        | _, _, _ => .incomplete
  | .reverseChargeArt307_2To6Art299_1b | .icaArt299_1e =>
      if f.hasArt319Invoice == some true || f.hasArt320_1SelfInvoice == some true then
        checkOutputReporting299 f
      else if f.hasArt319Invoice == some false && f.hasArt320_1SelfInvoice == some false then .missingDoc
      else .incomplete
  | .importPaidVatArt299_1c =>
      checkImportPaidVatDocs299 f
  | .importDeferredVatArt326_4_5Art299_1d =>
      checkImportDeferredVatDocs299 f
  | .deemedIcaTransferArt273_2aArt299_1f =>
      if f.hasOriginMsArt319_9Document == some true || f.hasArt320_1SelfInvoice == some true then
        checkOutputReporting299 f
      else if f.hasOriginMsArt319_9Document == some false && f.hasArt320_1SelfInvoice == some false then .missingDoc
      else .incomplete
  | .alternativeDocumentHg69Art299_2 =>
      if f.holdsAlternativeDocumentUnderHg69 == some false then .missingDoc
      else match f.hg69AlternativeDocKind with
        | none => .incomplete
        | some .simplifiedInvoiceOrFiscalReceiptHg69_3_6 =>
            if f.alternativeDocShowsBeneficiaryVatCodeAndVatHg69 == some false then .missingDoc
            else if f.cashVatAppliesArt297_2_3 == some true && f.hasPaymentProofArt299_1a == some false then .missingDoc
            else match f.holdsAlternativeDocumentUnderHg69, f.alternativeDocShowsBeneficiaryVatCodeAndVatHg69,
                       f.cashVatAppliesArt297_2_3, f.hasPaymentProofArt299_1a with
              | some true, some true, some false, _ => .met
              | some true, some true, some true, some true => .met
              | _, _, _, _ => .incomplete
        | some .supplierDuplicateReplacingLostOriginalHg69_4 =>
            if f.cashVatAppliesArt297_2_3 == some true && f.hasPaymentProofArt299_1a == some false then .missingDoc
            else match f.holdsAlternativeDocumentUnderHg69, f.cashVatAppliesArt297_2_3, f.hasPaymentProofArt299_1a with
              | some true, some false, _ => .met
              | some true, some true, some true => .met
              | _, _, _ => .incomplete
        | some .customsDuplicateOrStampedAutomatedImportDeclarationHg69_4_5 =>
            -- HG pct. 69(4)-(5) changes ONLY the form of the customs document; all substantive Art. 299(1)(c)/(d)
            -- import conditions (importer identification, single-auth VAT/excise declaration, payment proof / VAT due & D300) still apply!
            let docs := match f.importIsDeferredArt326_4_5 with
              | none => Docs299Status.incomplete
              | some false => checkImportPaidVatDocs299 f
              | some true => checkImportDeferredVatDocs299 f
            match docs with
            | .missingDoc => .missingDoc
            | _ => if f.holdsAlternativeDocumentUnderHg69 == some true then docs else .incomplete

/-- Evaluates `Art. 299(1)(a)-(f)`, `Art. 299(2)` (`HG pct. 69`), and `Art. 301(1)-(3)` (`HG pct. 71`):
    - Computes the `Art. 301(2)` 1-year corrective-invoice cutoff strictly via `VatResidual.art301CorrectionExpiryVerdict`
      (working-day rollover under `CPF Art. 75` & `CPC Art. 181`, blocking outside `2025..2032` holiday calendar);
    - Enforces the 1-year corrective-invoice cutoff both within AND past prescription;
    - Enforces the `HG pct. 71(3)` `>3` consecutive years registered-mail notice on BOTH within-prescription and post-prescription branches;
    - Separates missing D300 reporting (correctable under `HG pct. 69(8)-(9)`) from missing substantive documents. -/
def evalArt299And301ExerciseAndFormalities (f : ExerciseAndDocs299_301Facts) :
    Verdict ExerciseAndDocs299_301Result :=
  -- `Art. 301(2)`: the right is exercised through a return, so the law of the filing day governs. A right that
  -- arose earlier comes in as `substantiveEntitlementArt297To300` and is not decided here.
  if f.returnFilingDay < firstCoveredDay then
    .blocked (.beforeCoverage firstCoveredDay)
  else
    let docsOutcome := checkArt299DocsDetailed f
    let docsOk : Option Bool := match docsOutcome with
      | .met | .metNeedsD300ReportingHg69_8 | .metD300ReportingUnknown => some true
      | .missingDoc => some false
      | .incomplete => none
    let entYr := yearOfDay f.entitlementDay
    let filYr := yearOfDay f.returnFilingDay
    let over3Yrs : Bool := decide (entYr + 3 < filYr)
    let corrDayConflict : Bool :=
      (f.isCorrectiveInvoiceFromSupplierArt301_2 == some false && f.correctiveInvoiceReceivedDay.isSome) ||
      match f.correctiveInvoiceReceivedDay with
      | some rd => decide (f.returnFilingDay < rd) || decide (rd < f.entitlementDay)
      | none => false
    if f.returnFilingDay < f.entitlementDay || f.prescriptionEndDay < f.entitlementDay || corrDayConflict then
      .value ⟨.conflictingExerciseFacts, docsOk, some over3Yrs, none, none, none, []⟩
    else if f.taxpayerRegisteredArt316 == some false then
      .value ⟨.cannotExerciseNotRegisteredArt316, docsOk, some over3Yrs, some false, none, none, []⟩
    else if f.substantiveEntitlementArt297To300 == some false then
      .value ⟨.deniedNoSubstantiveEntitlementArt297To300, docsOk, some over3Yrs, some false, none, none, []⟩
    else match docsOutcome with
      | .missingDoc =>
          .value ⟨.deniedMissingRequiredArt299Documents, some false, some over3Yrs, some false, none, some false, []⟩
      | .metNeedsD300ReportingHg69_8 =>
          .value ⟨.substantiveDocsMetD300ReportingCorrectionRequiredHg69_8, some true, some over3Yrs, some false, none, some true, []⟩
      | .metD300ReportingUnknown | .incomplete =>
          .value ⟨.missingExerciseOrDocumentEvidence, docsOk, some over3Yrs, none, none, none, art299And301MissingFacts f over3Yrs⟩
      | .met =>
          if f.taxpayerRegisteredArt316.isNone || f.substantiveEntitlementArt297To300.isNone then
            .value ⟨.missingExerciseOrDocumentEvidence, some true, some over3Yrs, none, none, some false, art299And301MissingFacts f over3Yrs⟩
          else match f.formalitiesMetDay with
            | none =>
                .value ⟨.missingExerciseOrDocumentEvidence, some true, some over3Yrs, none, none, some false, art299And301MissingFacts f over3Yrs⟩
            | some fmDay =>
                if f.returnFilingDay < fmDay then
                  .value ⟨.deniedFormalitiesNotMetByFilingDay, some true, some over3Yrs, some false, none, some false, []⟩
                else
                  -- Helper: enforce HG pct. 71(3) >3 consecutive years notice on ALL branches before certifying!
                  let finalizeAllowed (st : ExerciseAndDocs299_301Status) (cutoffOpt : Option Day) :
                      Verdict ExerciseAndDocs299_301Result :=
                    if over3Yrs then
                      match f.hg71_3RegisteredMailNotificationAndCopiesSent with
                      | some true =>
                          .value ⟨st, some true, some true, some true, cutoffOpt, some false, []⟩
                      | some false =>
                          .value ⟨.deniedMissingOver3YearsHg71_3NotificationArt301_3, some true, some true, some false, cutoffOpt, some false, []⟩
                      | none =>
                          .value ⟨.missingExerciseOrDocumentEvidence, some true, some true, none, cutoffOpt, some false, art299And301MissingFacts f over3Yrs⟩
                    else
                      .value ⟨st, some true, some false, some true, cutoffOpt, some false, []⟩
                  -- Whenever a corrective invoice from the supplier applies (within OR past prescription),
                  -- enforce the exact 1-year cutoff computed by VatResidual.art301CorrectionExpiryVerdict!
                  if f.isCorrectiveInvoiceFromSupplierArt301_2.isNone && f.correctiveInvoiceReceivedDay.isSome then
                    .value ⟨.missingExerciseOrDocumentEvidence, some true, some over3Yrs, none, none, some false, art299And301MissingFacts f over3Yrs⟩
                  else if f.isCorrectiveInvoiceFromSupplierArt301_2 == some true then
                    match f.correctiveInvoiceReceivedDay with
                    | none =>
                        .value ⟨.missingExerciseOrDocumentEvidence, some true, some over3Yrs, none, none, some false, art299And301MissingFacts f over3Yrs⟩
                    | some recvDay =>
                        match RoFiscal.Articles.VatResidual.art301CorrectionExpiryVerdict (dayToDate297 recvDay) with
                        | .blocked b => .blocked b
                        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                        | .value cutoff =>
                            if cutoff < f.returnFilingDay then
                              .value ⟨.deniedPrescribedOrCorrectiveForfeitedArt301_2, some true, some over3Yrs, some false, some cutoff, some false, []⟩
                            else if f.prescriptionEndDay < f.returnFilingDay then
                              finalizeAllowed .exercisablePostPrescriptionCorrectiveInvoiceArt301_2 (some cutoff)
                            else
                              let st := if over3Yrs then .exercisableDelayedOver3YearsHg71_3MetArt301_3
                                        else .exercisableSamePeriodOrWithinPrescriptionArt301_1_2
                              finalizeAllowed st (some cutoff)
                  else if f.returnFilingDay ≤ f.prescriptionEndDay then
                    -- Even within ordinary prescription, Art. 301(2) forfeits a supplier corrective invoice
                    -- filed more than 1 year after receipt (rolled forward under CPF Art. 75). If a corrective
                    -- invoice received on/after `entitlementDay` could already be expired by `returnFilingDay`,
                    -- withhold certification until `isCorrectiveInvoiceFromSupplierArt301_2` is established!
                    let correctiveCouldBeExpired : Bool :=
                      let entDate := dayToDate297 f.entitlementDay
                      let nominalPlus1Yr : Day := (RoFiscal.Articles.VatResidual.dateShift entDate 12).serial
                      if f.returnFilingDay ≤ nominalPlus1Yr then false
                      else match RoFiscal.Articles.VatResidual.art301CorrectionExpiryVerdict entDate with
                        | .value earliestCutoff => decide (earliestCutoff < f.returnFilingDay)
                        | _ => true
                    if f.isCorrectiveInvoiceFromSupplierArt301_2.isNone && correctiveCouldBeExpired then
                      .value ⟨.missingExerciseOrDocumentEvidence, some true, some over3Yrs, none, none, some false, art299And301MissingFacts f over3Yrs⟩
                    else
                      let st := if over3Yrs then .exercisableDelayedOver3YearsHg71_3MetArt301_3
                                else .exercisableSamePeriodOrWithinPrescriptionArt301_1_2
                      finalizeAllowed st none
                  else
                    -- Past prescription with isCorrectiveInvoiceFromSupplierArt301_2 ≠ some true:
                    match f.isCorrectiveInvoiceFromSupplierArt301_2 with
                    | some false =>
                        .value ⟨.deniedPrescribedOrCorrectiveForfeitedArt301_2, some true, some over3Yrs, some false, none, some false, []⟩
                    | _ =>
                        .value ⟨.missingExerciseOrDocumentEvidence, some true, some over3Yrs, none, none, some false, art299And301MissingFacts f over3Yrs⟩

/-!
## 3. `Art. 302(1)-(3)` (`HG pct. 72-76`): Non-Registered / Non-Established / Outbound EU Refunds & Recovery
-/

inductive RefundRoute302 where
  | euEstablishedInRoArt302_1a
  | nonEuEstablishedInRoArt302_1b
  | unregisteredNewVehicleIcsArt302_1c
  | roEstablishedUnregisteredArt297_4dArt302_1d
  | roEstablishedClaimingInOtherEuMsArt302_2
  | improperOrFraudulentRefundRecoveryArt302_3
deriving DecidableEq, Repr

structure Refund302Facts where
  operationDay : Day
  route : RefundRoute302
  establishedInRomania : Option Bool := none
  establishedInOtherEuMs : Option Bool := none
  registeredOrObligatedArt316InRo : Option Bool := none
  -- Period, calendar-year remainder, EUR threshold & deadline facts for HG pct. 72, 73 & 74:
  /-- Calendar year needed to verify completion and the following September deadline on HG 72-74 claims. -/
  refundPeriodYear : Option Nat := none
  /-- Optional start month (`1..12`) of the refund period (resolves duration and year-end remainder overlaps). -/
  claimStartMonth : Option Nat := none
  /-- Optional end month (`1..12`) of the refund period (`12` indicates remainder/end of calendar year). -/
  claimEndMonth : Option Nat := none
  claimDurationMonths : Option Nat := none
  /-- Not needed when `claimDurationMonths = 12` (full year) or when `claimStartMonth`/`claimEndMonth` are supplied. -/
  isRemainderOfCalendarYear : Option Bool := none
  claimedAmountEurCents : Option Nat := none
  filedWithinStatutoryDeadlineHg72_74 : Option Bool := none
  -- For (1)(a) & (1)(b) inbound HG pct. 72(1)(c),(2),(5) & HG pct. 74(1)(b),(2):
  /-- `HG pct. 72(1)(c)` / `74(1)(b)`: made taxable supplies in Romania other than permitted exceptions (exempt transport, reverse charge, OSS/IOSS). -/
  hadDisqualifyingSuppliesInRoHg72_1c_74_1b : Option Bool := none
  /-- `HG pct. 72(2)` / `74(2)`: claim includes excluded VAT (incorrectly invoiced, exemptable under Arts. 294-296, Art. 311 travel agency, post-316). -/
  claimContainsExcludedVatHg72_2_74_2 : Option Bool := none
  /-- `HG pct. 72(5)`: EU claimant performs operations giving a right of deduction in its Member State of establishment. -/
  hasDeductionRightInHomeMsHg72_5 : Option Bool := none
  /-- `HG pct. 72(3)-(5)` / `74(3)`: the claimed Romanian purchases or imports are used for qualifying deductible operations under `Arts. 297-299` (not exclusively for exempt operations without deduction right). -/
  claimedPurchasesUsedForQualifyingDeductibleOpsHg72_3_74_3 : Option Bool := none
  -- For (1)(b) non-EU special scheme waiver (`Art. 314(12)` / `Art. 315^2(24)` / `HG pct. 74(5)`), reciprocity & fiscal rep:
  /-- `Art. 314(12)` / `Art. 315^2(24)` / `HG pct. 74(5)`: special-scheme claimant is waived from BOTH reciprocity AND appointing a Romanian fiscal representative. -/
  usesSpecialSchemeArt314Or315_2 : Option Bool := none
  reciprocityExistsForThirdCountry : Option Bool := none
  fiscalRepresentativeAppointedInRoHg74 : Option Bool := none
  /-- `HG pct. 74(16)`: non-EU claimant is within the 10-year ban following a prior fraudulent refund claim. -/
  subjectToTenYearFraudRefundBarHg74_16 : Option Bool := none
  -- For (1)(c) new means of transport ICS cap & delivery-date exercise:
  exemptNewVehicleIcsPerformedArt294_2 : Option Bool := none
  icsDeliveryDay : Option Day := none
  vatPaidOnAcquisitionBani : Option Nat := none
  hypotheticalOutputVatOnIcsBani : Option Nat := none
  -- For (1)(d) Art. 297(4)(d) / HG pct. 76:
  relatesToArt297_4dOrHg76Operations : Option Bool := none
  -- For (2) outbound EU refund (`HG pct. 73(11)-(15)`):
  performsDeductibleOperationsInRoHg73 : Option Bool := none
  /-- `HG pct. 73(15)(a)`: applicant was a VAT taxable person during the refund period. -/
  isVatTaxablePersonInPeriodHg73_15a : Option Bool := none
  /-- `HG pct. 73(15)(b)`: applicant performed ONLY `Art. 292` exempt operations without deduction right (forwarding bar). -/
  onlyArt292ExemptOpsInPeriodHg73_15b : Option Bool := none
  /-- `HG pct. 73(15)(c)`: applicant applied the `Art. 310` small-enterprise exemption during the refund period (forwarding bar). -/
  appliedArt310SmallEnterpriseInPeriodHg73_15c : Option Bool := none
  -- For (3) erroneous/fraudulent Art. 302(1)(a) recovery:
  obtainedByFraudOrImproperMethodArt302_3 : Option Bool := none
  erroneousRefundPrincipalBani : Option Nat := none
  accruedInterestBani : Option Nat := none
  imposedPenaltiesBani : Option Nat := none
deriving DecidableEq, Repr

inductive Refund302Status where
  | eligibleForRefundArt302
  | ineligibleEstablishmentOrRegistrationCondition
  | ineligibleSuppliesOrExcludedVatHg72_74
  | ineligibleForwardingBarHg73_15
  | ineligiblePrematureOrFutureRefundPeriodHg72_74
  | ineligibleBelowMinimumThresholdOrLateFilingHg72_74
  | ineligibleMissingReciprocityOrFiscalRepArt302_1b
  | ineligibleTenYearFraudBarHg74_16
  | ineligibleNewVehicleNotYetDeliveredOrNotExemptArt302_1c
  | ineligibleOutsideArt297_4dOrNoDeductibleOps
  | recoveryEnforcedArt302_3
  | noImproperRefundRecoveryArt302_3
  | conflictingRefund302Facts
  | missingRefund302Evidence
deriving DecidableEq, Repr

structure Refund302Result where
  status : Refund302Status
  refundEligible : Option Bool
  /-- `Art. 302(1)(c)`: capped reimbursable VAT (`min(vatPaid, hypotheticalOutputVat)`). -/
  cappedRefundBaniArt302_1c : Option Rat
  /-- `Art. 302(3)`: total recoverable amount (`principal + interest + penalties`). -/
  totalRecoverableBaniArt302_3 : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def emptyRefund302 (st : Refund302Status) (missing : List FactKey := []) : Refund302Result :=
  ⟨st, none, none, none, missing⟩

private def art302PeriodMissingFacts (f : Refund302Facts) : List FactKey :=
  let spanFacts : List FactKey := match f.claimStartMonth, f.claimEndMonth with
    | some _, none => [.inputFact "f_claim_end_month" []]
    | none, some _ => [.inputFact "f_claim_start_month" []]
    | none, none =>
        (if f.claimDurationMonths.isNone then [.inputFact "f_claim_duration_months" []] else []) ++
        (match f.claimDurationMonths with
         | some dur =>
             if dur != 12 then
               (if f.isRemainderOfCalendarYear.isNone then [.inputFact "f_is_remainder_of_calendar_year" []] else []) ++
               (if f.isRemainderOfCalendarYear == some false then
                 match f.refundPeriodYear with
                 | some refYr =>
                     if yearOfDay f.operationDay == (refYr : Int) then [.inputFact "f_claim_end_month" []] else []
                 | none => []
                else [])
             else []
         | none => [])
    | some _, some _ => []
  spanFacts ++
  (if f.claimedAmountEurCents.isNone then [.inputFact "f_claimed_amount_eur" []] else []) ++
  (if f.refundPeriodYear.isNone then [.inputFact "f_refund_period_year" []] else [])

private def art302RefundMissingFacts (f : Refund302Facts) : List FactKey :=
  match f.route with
  | .euEstablishedInRoArt302_1a =>
      (if f.establishedInRomania.isNone then [.inputFact "f_established_in_romania" []] else []) ++
      (if f.establishedInOtherEuMs.isNone then [.inputFact "f_established_in_other_eu_ms" []] else []) ++
      (if f.registeredOrObligatedArt316InRo.isNone then [.inputFact "f_registered_or_obligated_art316_in_ro" []] else []) ++
      (if f.hadDisqualifyingSuppliesInRoHg72_1c_74_1b.isNone then [.inputFact "f_had_disqualifying_supplies_in_ro_hg72_1c_74_1b" []] else []) ++
      (if f.claimContainsExcludedVatHg72_2_74_2.isNone then [.inputFact "f_claim_contains_excluded_vat_hg72_2_74_2" []] else []) ++
      (if f.hasDeductionRightInHomeMsHg72_5.isNone then [.inputFact "f_has_deduction_right_in_home_ms_hg72_5" []] else []) ++
      (if f.claimedPurchasesUsedForQualifyingDeductibleOpsHg72_3_74_3.isNone then [.inputFact "f_claimed_purchases_used_for_qualifying_deductible_ops_hg72_3_74_3" []] else []) ++
      art302PeriodMissingFacts f
  | .nonEuEstablishedInRoArt302_1b =>
      (if f.establishedInRomania.isNone then [.inputFact "f_established_in_romania" []] else []) ++
      (if f.establishedInOtherEuMs.isNone then [.inputFact "f_established_in_other_eu_ms" []] else []) ++
      (if f.registeredOrObligatedArt316InRo.isNone then [.inputFact "f_registered_or_obligated_art316_in_ro" []] else []) ++
      (if f.subjectToTenYearFraudRefundBarHg74_16.isNone then [.inputFact "f_subject_to_ten_year_fraud_refund_bar_hg74_16" []] else []) ++
      (if f.hadDisqualifyingSuppliesInRoHg72_1c_74_1b.isNone then [.inputFact "f_had_disqualifying_supplies_in_ro_hg72_1c_74_1b" []] else []) ++
      (if f.claimContainsExcludedVatHg72_2_74_2.isNone then [.inputFact "f_claim_contains_excluded_vat_hg72_2_74_2" []] else []) ++
      (if f.claimedPurchasesUsedForQualifyingDeductibleOpsHg72_3_74_3.isNone then [.inputFact "f_claimed_purchases_used_for_qualifying_deductible_ops_hg72_3_74_3" []] else []) ++
      (if f.usesSpecialSchemeArt314Or315_2.isNone then [.inputFact "f_uses_special_scheme_art314_or315_2" []] else []) ++
      (if f.usesSpecialSchemeArt314Or315_2 == some false then
        (if f.reciprocityExistsForThirdCountry.isNone then [.inputFact "f_reciprocity_exists_for_third_country" []] else []) ++
        (if f.fiscalRepresentativeAppointedInRoHg74.isNone then [.inputFact "f_fiscal_representative_appointed_in_ro_hg74" []] else [])
       else []) ++
      art302PeriodMissingFacts f
  | .unregisteredNewVehicleIcsArt302_1c =>
      (if f.registeredOrObligatedArt316InRo.isNone then [.inputFact "f_registered_or_obligated_art316_in_ro" []] else []) ++
      (if f.exemptNewVehicleIcsPerformedArt294_2.isNone then [.inputFact "f_exempt_new_vehicle_ics_performed_art294_2" []] else []) ++
      (if f.icsDeliveryDay.isNone then [.inputFact "f_ics_delivery_date" []] else []) ++
      (if f.vatPaidOnAcquisitionBani.isNone then [.inputFact "f_vat_paid_on_acquisition_lei" []] else []) ++
      (if f.hypotheticalOutputVatOnIcsBani.isNone then [.inputFact "f_hypothetical_output_vat_on_ics_lei" []] else [])
  | .roEstablishedUnregisteredArt297_4dArt302_1d =>
      (if f.establishedInRomania.isNone then [.inputFact "f_established_in_romania" []] else []) ++
      (if f.registeredOrObligatedArt316InRo.isNone then [.inputFact "f_registered_or_obligated_art316_in_ro" []] else []) ++
      (if f.relatesToArt297_4dOrHg76Operations.isNone then [.inputFact "f_relates_to_art297_4d_or_hg76_operations" []] else [])
  | .roEstablishedClaimingInOtherEuMsArt302_2 =>
      (if f.establishedInRomania.isNone then [.inputFact "f_established_in_romania" []] else []) ++
      (if f.isVatTaxablePersonInPeriodHg73_15a.isNone then [.inputFact "f_is_vat_taxable_person_in_period_hg73_15a" []] else []) ++
      (if f.onlyArt292ExemptOpsInPeriodHg73_15b.isNone then [.inputFact "f_only_art292_exempt_ops_in_period_hg73_15b" []] else []) ++
      (if f.appliedArt310SmallEnterpriseInPeriodHg73_15c.isNone then [.inputFact "f_applied_art310_small_enterprise_in_period_hg73_15c" []] else []) ++
      (if f.performsDeductibleOperationsInRoHg73.isNone then [.inputFact "f_performs_deductible_operations_in_ro_hg73" []] else []) ++
      art302PeriodMissingFacts f
  | .improperOrFraudulentRefundRecoveryArt302_3 =>
      (if f.obtainedByFraudOrImproperMethodArt302_3.isNone then [.inputFact "f_obtained_by_fraud_or_improper_method_art302_3" []] else []) ++
      (if f.obtainedByFraudOrImproperMethodArt302_3 == some true then
        (if f.erroneousRefundPrincipalBani.isNone then [.inputFact "f_erroneous_refund_principal_lei" []] else []) ++
        (if f.accruedInterestBani.isNone then [.inputFact "f_accrued_interest_lei" []] else []) ++
        (if f.imposedPenaltiesBani.isNone then [.inputFact "f_imposed_penalties_lei" []] else [])
       else [])

private inductive PeriodCheck302 where
  | ok
  | premature
  | ineligible
  | conflict
  | missing

/-- Unified `HG pct. 72(15)-(20)`, `73(9)-(14)`, `74(4),(9)-(11)` period chronology, deadline and EUR 400 / EUR 50 threshold check,
    strictly aligned with `VatResidual.hasArt302HgRefundThresholdsMet`:
    - Any full calendar year (`12` months, no remainder flag needed) OR any remainder of a calendar year (`1..11` months,
      including a 4-month Sep–Dec remainder!) uses the `EUR 50` (`5,000` cents) floor;
    - A non-remainder `3..11`-month period uses the `EUR 400` (`40,000` cents) floor;
    - A non-remainder `<3`-month period is inadmissible;
    - Rejects premature filing before the refund period has ended (`operationDay ≤ periodEndDay`) on ALL routes;
    - Verifies period completion and the following September deadline from the refund year. -/
private def checkHgPeriodDeadlineThreshold302 (f : Refund302Facts) : PeriodCheck302 :=
  -- 1. Reconcile start/end months vs claimDurationMonths & isRemainderOfCalendarYear
  let spanRes : Option (Option (Nat × Option Bool × Option Nat)) :=
    match f.claimStartMonth, f.claimEndMonth with
    | some s, some e =>
        if s == 0 || 12 < s || e == 0 || 12 < e || e < s then some none -- conflict
        else
          let dur := e - s + 1
          let derivedRem : Bool := decide (e == 12 && 1 < s)
          let durConflict := match f.claimDurationMonths with
            | some m => decide (m != dur)
            | none => false
          let remConflict := match f.isRemainderOfCalendarYear with
            | some r => (e < 12 && r) || (1 < s && e == 12 && !r)
            | none => false
          if durConflict || remConflict then some none
          else some (some (dur, some (decide (dur == 12) || derivedRem), some e))
    | some s, none =>
        if s == 0 || 12 < s then some none else none
    | none, some e =>
        if e == 0 || 12 < e then some none else none
    | none, none =>
        match f.claimDurationMonths with
        | none => none
        | some m =>
            if m == 0 || 12 < m then some none
            else if m == 12 then
              -- 12 months is a full calendar year: ends Dec 31, EUR 50 floor, NO remainder prompt needed!
              some (some (12, some true, some 12))
            else
              let endOpt : Option Nat := if f.isRemainderOfCalendarYear == some true then some 12 else none
              some (some (m, f.isRemainderOfCalendarYear, endOpt))
  -- The filing deadline alone cannot establish that the claim period has ended.
  let chronoAndDeadline : PeriodCheck302 :=
    match f.refundPeriodYear with
    | some refYr =>
        let yrEndDay : Day := ymd (refYr : Int) 12 31
        let sept30 : Day := ymd ((refYr + 1 : Nat) : Int) 9 30
        if yearOfDay f.operationDay < (refYr : Int) then .premature
        else
          -- Determine whether the refund period has already ended by `f.operationDay`
          let periodEnded : Option Bool :=
            if yrEndDay < f.operationDay then some true -- filed in refYr + 1 or later: every period in refYr has ended
            else match spanRes with
              | some (some (m, fullOrRemOpt, endMonthOpt)) =>
                  match endMonthOpt with
                  | some e =>
                      let endDay : Day := ymd (refYr : Int) e (daysInMonth (refYr : Int) e)
                      some (decide (endDay < f.operationDay))
                  | none =>
                      if fullOrRemOpt == some true then
                        some false -- remainder/full-year ends Dec 31, and operationDay <= yrEndDay
                      else
                        -- Earliest possible m-month period in refYr ends on the last day of month m
                        let earliestEndDay : Day := ymd (refYr : Int) m (daysInMonth (refYr : Int) m)
                        if f.operationDay ≤ earliestEndDay then some false
                        else none -- mid-year filing without claimEndMonth: need end month to verify chronology
              | _ => none
          match periodEnded with
          | some false => .premature
          | none => .missing
          | some true =>
              let timelyByDate : Bool := decide (f.operationDay ≤ sept30)
              match f.filedWithinStatutoryDeadlineHg72_74 with
              | some flag =>
                  if flag != timelyByDate then .conflict
                  else if timelyByDate then .ok else .ineligible
              | none => if timelyByDate then .ok else .ineligible
    | none => if f.filedWithinStatutoryDeadlineHg72_74 == some false then .ineligible else .missing
  match spanRes, chronoAndDeadline with
  | some none, _ | _, .conflict => .conflict
  | _, .premature => .premature
  | _, .ineligible => .ineligible
  | some (some (m, some fullOrRem, _)), timing =>
      let minCents : Nat := if fullOrRem then 5000 else 40000
      if (!fullOrRem && m < 3) || f.claimedAmountEurCents.any (· < minCents) then .ineligible
      else if f.claimedAmountEurCents.isNone then .missing
      else timing
  | _, _ => .missing

/-- Evaluates `Art. 302(1)(a)-(d)`, `Art. 302(2)`, and `Art. 302(3)` (`HG pct. 72-76`). -/
def evalArt302NonRegisteredAndCrossBorderRefund (f : Refund302Facts) : Verdict Refund302Result :=
  if f.operationDay < firstCoveredDay then
    .blocked (.beforeCoverage firstCoveredDay)
  else
    match f.route with
    | .euEstablishedInRoArt302_1a =>
        match checkHgPeriodDeadlineThreshold302 f with
        | .conflict => .value (emptyRefund302 .conflictingRefund302Facts)
        | periodRes =>
            if f.establishedInRomania == some true || f.establishedInOtherEuMs == some false ||
               f.registeredOrObligatedArt316InRo == some true then
              .value ⟨.ineligibleEstablishmentOrRegistrationCondition, some false, none, none, []⟩
            else if f.hadDisqualifyingSuppliesInRoHg72_1c_74_1b == some true ||
                    f.claimContainsExcludedVatHg72_2_74_2 == some true then
              .value ⟨.ineligibleSuppliesOrExcludedVatHg72_74, some false, none, none, []⟩
            else if f.hasDeductionRightInHomeMsHg72_5 == some false ||
                    f.claimedPurchasesUsedForQualifyingDeductibleOpsHg72_3_74_3 == some false then
              .value ⟨.ineligibleOutsideArt297_4dOrNoDeductibleOps, some false, none, none, []⟩
            else match periodRes with
              | .premature => .value ⟨.ineligiblePrematureOrFutureRefundPeriodHg72_74, some false, none, none, []⟩
              | .ineligible => .value ⟨.ineligibleBelowMinimumThresholdOrLateFilingHg72_74, some false, none, none, []⟩
              | .conflict => .value (emptyRefund302 .conflictingRefund302Facts)
              | .missing => .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))
              | .ok =>
                  match f.establishedInRomania, f.establishedInOtherEuMs, f.registeredOrObligatedArt316InRo,
                        f.hadDisqualifyingSuppliesInRoHg72_1c_74_1b, f.claimContainsExcludedVatHg72_2_74_2,
                        f.hasDeductionRightInHomeMsHg72_5, f.claimedPurchasesUsedForQualifyingDeductibleOpsHg72_3_74_3 with
                  | some false, some true, some false, some false, some false, some true, some true =>
                      .value ⟨.eligibleForRefundArt302, some true, none, none, []⟩
                  | _, _, _, _, _, _, _ =>
                      .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))
    | .nonEuEstablishedInRoArt302_1b =>
        match checkHgPeriodDeadlineThreshold302 f with
        | .conflict => .value (emptyRefund302 .conflictingRefund302Facts)
        | periodRes =>
            if f.establishedInRomania == some true || f.establishedInOtherEuMs == some true ||
               f.registeredOrObligatedArt316InRo == some true then
              .value ⟨.ineligibleEstablishmentOrRegistrationCondition, some false, none, none, []⟩
            else if f.subjectToTenYearFraudRefundBarHg74_16 == some true then
              .value ⟨.ineligibleTenYearFraudBarHg74_16, some false, none, none, []⟩
            else if f.hadDisqualifyingSuppliesInRoHg72_1c_74_1b == some true ||
                    f.claimContainsExcludedVatHg72_2_74_2 == some true then
              .value ⟨.ineligibleSuppliesOrExcludedVatHg72_74, some false, none, none, []⟩
            else if f.claimedPurchasesUsedForQualifyingDeductibleOpsHg72_3_74_3 == some false then
              .value ⟨.ineligibleOutsideArt297_4dOrNoDeductibleOps, some false, none, none, []⟩
            else
              -- Separate ordinary third-country reciprocity + fiscal rep from Art. 314(12)/315^2(24) + HG pct. 74(5) waiver!
              let schemeOrRecipRep : Option Bool :=
                match f.usesSpecialSchemeArt314Or315_2 with
                | some true => some true -- BOTH reciprocity and Romanian fiscal representative are waived!
                | some false =>
                    if f.reciprocityExistsForThirdCountry == some false ||
                       f.fiscalRepresentativeAppointedInRoHg74 == some false then some false
                    else match f.reciprocityExistsForThirdCountry, f.fiscalRepresentativeAppointedInRoHg74 with
                      | some true, some true => some true
                      | _, _ => none
                | none => none
              if schemeOrRecipRep == some false then
                .value ⟨.ineligibleMissingReciprocityOrFiscalRepArt302_1b, some false, none, none, []⟩
              else match periodRes with
                | .premature => .value ⟨.ineligiblePrematureOrFutureRefundPeriodHg72_74, some false, none, none, []⟩
                | .ineligible => .value ⟨.ineligibleBelowMinimumThresholdOrLateFilingHg72_74, some false, none, none, []⟩
                | .conflict => .value (emptyRefund302 .conflictingRefund302Facts)
                | .missing => .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))
                | .ok =>
                    match f.establishedInRomania, f.establishedInOtherEuMs, f.registeredOrObligatedArt316InRo,
                          f.subjectToTenYearFraudRefundBarHg74_16, f.hadDisqualifyingSuppliesInRoHg72_1c_74_1b,
                          f.claimContainsExcludedVatHg72_2_74_2, f.claimedPurchasesUsedForQualifyingDeductibleOpsHg72_3_74_3,
                          schemeOrRecipRep with
                    | some false, some false, some false, some false, some false, some false, some true, some true =>
                        .value ⟨.eligibleForRefundArt302, some true, none, none, []⟩
                    | _, _, _, _, _, _, _, _ =>
                        .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))
    | .unregisteredNewVehicleIcsArt302_1c =>
        if f.registeredOrObligatedArt316InRo == some true then
          .value ⟨.ineligibleEstablishmentOrRegistrationCondition, some false, none, none, []⟩
        else if f.exemptNewVehicleIcsPerformedArt294_2 == some false then
          .value ⟨.ineligibleNewVehicleNotYetDeliveredOrNotExemptArt302_1c, some false, none, none, []⟩
        else match f.icsDeliveryDay with
          | some delDay =>
              if f.operationDay < delDay then
                .value ⟨.ineligibleNewVehicleNotYetDeliveredOrNotExemptArt302_1c, some false, none, none, []⟩
              else match f.registeredOrObligatedArt316InRo, f.exemptNewVehicleIcsPerformedArt294_2,
                         f.vatPaidOnAcquisitionBani, f.hypotheticalOutputVatOnIcsBani with
                | some false, some true, some paid, some hyp =>
                    let capped : Rat := (if paid ≤ hyp then paid else hyp : Nat)
                    .value ⟨.eligibleForRefundArt302, some true, some capped, none, []⟩
                | _, _, _, _ =>
                    .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))
          | none =>
              .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))
    | .roEstablishedUnregisteredArt297_4dArt302_1d =>
        if f.establishedInRomania == some false || f.registeredOrObligatedArt316InRo == some true then
          .value ⟨.ineligibleEstablishmentOrRegistrationCondition, some false, none, none, []⟩
        else if f.relatesToArt297_4dOrHg76Operations == some false then
          .value ⟨.ineligibleOutsideArt297_4dOrNoDeductibleOps, some false, none, none, []⟩
        else match f.establishedInRomania, f.registeredOrObligatedArt316InRo, f.relatesToArt297_4dOrHg76Operations with
          | some true, some false, some true => .value ⟨.eligibleForRefundArt302, some true, none, none, []⟩
          | _, _, _ => .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))
    | .roEstablishedClaimingInOtherEuMsArt302_2 =>
        -- Outbound EU refund (`Art. 302(2)` & `HG pct. 73(11)-(15)`): enforces forwarding bars, Sept 30 deadline, period & EUR 400/50 floor!
        match checkHgPeriodDeadlineThreshold302 f with
        | .conflict => .value (emptyRefund302 .conflictingRefund302Facts)
        | periodRes =>
            if f.establishedInRomania == some false then
              .value ⟨.ineligibleEstablishmentOrRegistrationCondition, some false, none, none, []⟩
            else if f.isVatTaxablePersonInPeriodHg73_15a == some false ||
                    f.onlyArt292ExemptOpsInPeriodHg73_15b == some true ||
                    f.appliedArt310SmallEnterpriseInPeriodHg73_15c == some true then
              .value ⟨.ineligibleForwardingBarHg73_15, some false, none, none, []⟩
            else if f.performsDeductibleOperationsInRoHg73 == some false then
              .value ⟨.ineligibleOutsideArt297_4dOrNoDeductibleOps, some false, none, none, []⟩
            else match periodRes with
              | .premature => .value ⟨.ineligiblePrematureOrFutureRefundPeriodHg72_74, some false, none, none, []⟩
              | .ineligible => .value ⟨.ineligibleBelowMinimumThresholdOrLateFilingHg72_74, some false, none, none, []⟩
              | .conflict => .value (emptyRefund302 .conflictingRefund302Facts)
              | .missing => .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))
              | .ok =>
                  match f.establishedInRomania, f.isVatTaxablePersonInPeriodHg73_15a,
                        f.onlyArt292ExemptOpsInPeriodHg73_15b, f.appliedArt310SmallEnterpriseInPeriodHg73_15c,
                        f.performsDeductibleOperationsInRoHg73 with
                  | some true, some true, some false, some false, some true =>
                      .value ⟨.eligibleForRefundArt302, some true, none, none, []⟩
                  | _, _, _, _, _ =>
                      .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))
    | .improperOrFraudulentRefundRecoveryArt302_3 =>
        match f.obtainedByFraudOrImproperMethodArt302_3 with
        | none => .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))
        | some false => .value ⟨.noImproperRefundRecoveryArt302_3, none, none, some 0, []⟩
        | some true =>
            match f.erroneousRefundPrincipalBani, f.accruedInterestBani, f.imposedPenaltiesBani with
            | some p, some i, some pen =>
                let tot : Rat := ((p + i + pen : Nat) : Rat)
                .value ⟨.recoveryEnforcedArt302_3, some false, none, some tot, []⟩
            | _, _, _ =>
                .value (emptyRefund302 .missingRefund302Evidence (art302RefundMissingFacts f))

/-!
## 4. `Art. 303(2)-(5),(7)-(10),(12)`: D300 Regularization, Waiver, Merger/Demerger Balance Transfer & Unregistered `Art. 294` Refund
-/

inductive Art303Mode where
  | d300RegularizationAndRefundElectionArt303_2To7
  | refundWaiverNotificationArt303_8
  | mergerBalanceTransferArt303_9
  | demergerBalanceTransferArt303_10
  | unregisteredArt294ExemptRefundArt303_12
deriving DecidableEq, Repr

/-- `Art. 303(12)` lists strictly `Art. 294(1)(b),(j),(l),(m),(p)`.
    `Art. 294(1)(k)` (EU institutions) is NOT listed in `Art. 303(12)`; `Art. 294(1)(l)` covers
    other qualifying international bodies recognized by Romanian public authorities. -/
inductive Art294ExemptLetter303_12 where
  | letterB_ExportByNonEstablishedBuyer
  | letterJ_DiplomaticOrConsular
  | letterL_OtherQualifyingIntlBodies
  | letterM_NatoForces
  | letterP_OtherListedArt294_1p
  | letterK_EuInstitutionsNotInArt303_12
  | otherArt294LetterNotInArt303_12
deriving DecidableEq, Repr

structure Art303Facts where
  operationDay : Day
  mode : Art303Mode
  taxpayerRegisteredArt316 : Option Bool := none
  -- For D300 regularization (303(2)-(7)):
  currentPeriodOutputVatBani : Option Nat := none
  currentPeriodDeductibleVatBani : Option Nat := none
  priorNegativeBalanceBani : Option Nat := none
  priorNegativeAlreadyRequestedRefund : Option Bool := none
  insolvencyOpenedInCurrentPeriod : Option Bool := none
  inspectionNegativeDiffCommunicatedByFilingBani : Option Nat := none
  inspectionNegativeDiffStayedByCourt : Option Bool := none
  priorUnpaidPayableByFilingBani : Option Nat := none
  inspectionUnpaidPayableCommunicatedByFilingBani : Option Nat := none
  nonOverdueCpf157_2ExcludedBani : Option Nat := none
  creditorTableLaw85_2014ExcludedBani : Option Nat := none
  electsRefundInD300Checkbox : Option Bool := none
  -- For (8) refund waiver notification:
  waiverNotificationDay : Option Day := none
  /-- `Art. 303(8)`: whether the refund decision OR tax inspection assessment decision (`decizie de impunere`) was already communicated. -/
  refundOrInspectionDecisionCommunicated : Option Bool := none
  /-- Date of communication of the refund decision or tax inspection assessment decision (`decizie de impunere`). -/
  refundOrInspectionDecisionCommunicatedDay : Option Day := none
  /-- `Art. 303(8)`: whether the D300 being evaluated is for the fiscal period FOLLOWING `waiverNotificationDay`. -/
  returnIsForPeriodFollowingWaiverNotification : Option Bool := none
  waivedRequestedNegativeBani : Option Nat := none
  -- For (9) merger & (10) demerger:
  transferablePayableVatBani : Option Nat := none
  transferableUnrequestedNegativeVatBani : Option Nat := none
  transferablePendingRefundClaimBani : Option Nat := none
  demergerShareNumerator : Option Nat := none
  demergerShareDenominator : Option Nat := none
  -- For (12) unregistered Art. 294(1)(b),(j),(l),(m),(p) refund:
  art294ExemptLetter : Option Art294ExemptLetter303_12 := none
deriving DecidableEq, Repr

inductive Art303Status where
  | d300NetVatPayableDue
  | d300RefundElectedOver5000LeiArt303_7
  | d300MandatoryCarryforwardAtOrBelow5000LeiArt303_7
  | d300VoluntaryCarryforwardOver5000LeiArt303_7
  | d300BalancedZero
  | waiverValidRestoresCreditInFollowingPeriodArt303_8
  | waiverAcceptedDeferredToFollowingPeriodArt303_8
  | waiverNotYetNotifiedOnEvaluatedDayArt303_8
  | waiverTooLateAfterDecisionCommunicatedArt303_8
  | mergerBalancesTransferred100PctArt303_9
  | demergerBalancesAllocatedProportionallyArt303_10
  | unregisteredArt294RefundEligibleArt303_12
  | unregisteredArt294RefundIneligibleArt303_12
  | requiresArt316RegistrationForD300
  | conflictingArt303Facts
  | missingArt303Evidence
deriving DecidableEq, Repr

structure Art303Result where
  status : Art303Status
  cumulativeNegativeVatBani : Option Rat
  cumulativePayableVatBani : Option Rat
  netPayableBalanceBani : Option Rat
  netNegativeBalanceBani : Option Rat
  carryforwardToNextD300Bani : Option Rat
  priorInsolvencyNegativeNeedsPriorD300CorrectionBani : Option Rat
  allocatedPayableTransferBani : Option Rat
  allocatedUnrequestedNegativeTransferBani : Option Rat
  allocatedPendingRefundTransferBani : Option Rat
  /-- `Art. 303(8)`: waived negative balance eligible for restoration in the D300 of the fiscal period following notification. -/
  waivedAmountRestorableInFollowingPeriodBani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def emptyArt303 (st : Art303Status) (missing : List FactKey := []) : Art303Result :=
  ⟨st, none, none, none, none, none, none, none, none, none, none, missing⟩

private def art303MissingFacts (f : Art303Facts) : List FactKey :=
  match f.mode with
  | .d300RegularizationAndRefundElectionArt303_2To7 =>
      let base : List FactKey :=
        (if f.taxpayerRegisteredArt316.isNone then [.inputFact "f_taxpayer_registered_art316" []] else []) ++
        (if f.currentPeriodOutputVatBani.isNone then [.inputFact "f_current_period_output_vat_lei" []] else []) ++
        (if f.currentPeriodDeductibleVatBani.isNone then [.inputFact "f_current_period_deductible_vat_lei" []] else []) ++
        (if f.priorNegativeBalanceBani.isNone then [.inputFact "f_prior_negative_balance_lei" []] else []) ++
        (if f.priorNegativeAlreadyRequestedRefund.isNone then [.inputFact "f_prior_negative_already_requested_refund" []] else []) ++
        (if f.insolvencyOpenedInCurrentPeriod.isNone then [.inputFact "f_insolvency_opened_in_current_period" []] else []) ++
        (if f.inspectionNegativeDiffCommunicatedByFilingBani.isNone then [.inputFact "f_inspection_negative_diff_communicated_by_filing_lei" []] else []) ++
        (if f.inspectionNegativeDiffStayedByCourt.isNone then [.inputFact "f_inspection_negative_diff_stayed_by_court" []] else []) ++
        (if f.priorUnpaidPayableByFilingBani.isNone then [.inputFact "f_prior_unpaid_payable_by_filing_lei" []] else []) ++
        (if f.inspectionUnpaidPayableCommunicatedByFilingBani.isNone then [.inputFact "f_inspection_unpaid_payable_communicated_by_filing_lei" []] else []) ++
        (if f.nonOverdueCpf157_2ExcludedBani.isNone then [.inputFact "f_non_overdue_cpf157_2_excluded_lei" []] else []) ++
        (if f.creditorTableLaw85_2014ExcludedBani.isNone then [.inputFact "f_creditor_table_law85_2014_excluded_lei" []] else [])
      if !base.isEmpty then base
      else if f.electsRefundInD300Checkbox.isNone then [.inputFact "f_elects_refund_in_d300_checkbox" []]
      else []
  | .refundWaiverNotificationArt303_8 =>
      (if f.taxpayerRegisteredArt316.isNone then [.inputFact "f_taxpayer_registered_art316" []] else []) ++
      (if f.waiverNotificationDay.isNone then [.inputFact "f_waiver_notification_date" []] else []) ++
      (if f.waivedRequestedNegativeBani.isNone then [.inputFact "f_waived_requested_negative_lei" []] else []) ++
      (if f.refundOrInspectionDecisionCommunicated.isNone then [.inputFact "f_refund_or_inspection_decision_communicated" []] else []) ++
      (if f.refundOrInspectionDecisionCommunicated == some true && f.refundOrInspectionDecisionCommunicatedDay.isNone then
        [.inputFact "f_refund_or_inspection_decision_communicated_date" []]
       else []) ++
      (match f.waiverNotificationDay with
       | some notifDay =>
           if notifDay < f.operationDay && f.returnIsForPeriodFollowingWaiverNotification.isNone then
             [.inputFact "f_return_is_for_period_following_waiver_notification" []]
           else []
       | none => [])
  | .mergerBalanceTransferArt303_9 =>
      (if f.transferablePayableVatBani.isNone then [.inputFact "f_transferable_payable_vat_lei" []] else []) ++
      (if f.transferableUnrequestedNegativeVatBani.isNone then [.inputFact "f_transferable_unrequested_negative_vat_lei" []] else []) ++
      (if f.transferablePendingRefundClaimBani.isNone then [.inputFact "f_transferable_pending_refund_claim_lei" []] else [])
  | .demergerBalanceTransferArt303_10 =>
      (if f.transferablePayableVatBani.isNone then [.inputFact "f_transferable_payable_vat_lei" []] else []) ++
      (if f.transferableUnrequestedNegativeVatBani.isNone then [.inputFact "f_transferable_unrequested_negative_vat_lei" []] else []) ++
      (if f.transferablePendingRefundClaimBani.isNone then [.inputFact "f_transferable_pending_refund_claim_lei" []] else []) ++
      (if f.demergerShareNumerator.isNone then [.inputFact "f_demerger_share_numerator" []] else []) ++
      (if f.demergerShareDenominator.isNone then [.inputFact "f_demerger_share_denominator" []] else [])
  | .unregisteredArt294ExemptRefundArt303_12 =>
      (if f.taxpayerRegisteredArt316.isNone then [.inputFact "f_taxpayer_registered_art316" []] else []) ++
      (if f.art294ExemptLetter.isNone then [.inputFact "f_art294_exempt_letter" []] else [])

def art303RefundThresholdBani : Nat := 500000 -- 5,000.00 lei (Art. 303(7))

/-- Evaluates `Art. 303(2)-(5),(7)-(10),(12)`:
    - D300 cumulative regularization with `Art. 303(3)` stayed-credit exclusion, `Art. 303(4)-(5)` CPF Art. 157(2)
      and Law 85/2014 exclusions, `5,000 lei` refund threshold and insolvency-opening prior-balance rule (`Art. 303(7)`);
    - `Art. 303(8)` waiver notification timeliness vs refund decision or tax inspection assessment decision communication,
      anchoring restoration strictly to the fiscal period following actual notification;
    - `Art. 303(9)-(10)` merger (100%) and demerger (exact proportional `Rat`) transfers;
    - `Art. 303(12)` unregistered-person refund strictly for `Art. 294(1)(b),(j),(l),(m),(p)` (excluding `(k)` EU institutions). -/
def evalArt303D300RegularizationReorganizationAndUnregisteredArt294 (f : Art303Facts) : Verdict Art303Result :=
  if f.operationDay < firstCoveredDay then
    .blocked (.beforeCoverage firstCoveredDay)
  else
    match f.mode with
    | .d300RegularizationAndRefundElectionArt303_2To7 =>
        if f.taxpayerRegisteredArt316 == some false then
          .value (emptyArt303 .requiresArt316RegistrationForD300)
        else match f.taxpayerRegisteredArt316, f.currentPeriodOutputVatBani, f.currentPeriodDeductibleVatBani,
                   f.priorNegativeBalanceBani, f.priorNegativeAlreadyRequestedRefund,
                   f.insolvencyOpenedInCurrentPeriod, f.inspectionNegativeDiffCommunicatedByFilingBani,
                   f.inspectionNegativeDiffStayedByCourt, f.priorUnpaidPayableByFilingBani,
                   f.inspectionUnpaidPayableCommunicatedByFilingBani,
                   f.nonOverdueCpf157_2ExcludedBani, f.creditorTableLaw85_2014ExcludedBani with
          | some true, some outVat, some dedVat, some priorNeg, some priorReq, some insolv,
            some inspNeg, some stayed, some priorPay, some inspPay, some exclCpf, some exclCred =>
              let rawPayGross : Nat := priorPay + inspPay
              let totalExcl : Nat := exclCpf + exclCred
              if rawPayGross < totalExcl then
                .value (emptyArt303 .conflictingArt303Facts)
              else
                let curNeg : Nat := if outVat < dedVat then dedVat - outVat else 0
                let curPay : Nat := if dedVat < outVat then outVat - dedVat else 0
                let priorNegForD300 : Nat := if priorReq || insolv then 0 else priorNeg
                let priorInsolvCorr : Nat := if insolv && !priorReq then priorNeg else 0
                let inspNegAdded : Nat := if stayed then 0 else inspNeg
                let cumNeg : Nat := curNeg + priorNegForD300 + inspNegAdded
                let cumPay : Nat := curPay + (rawPayGross - totalExcl)
                if cumNeg < cumPay then
                  let netPay : Rat := ((cumPay - cumNeg : Nat) : Rat)
                  .value ⟨.d300NetVatPayableDue, some (cumNeg : Rat), some (cumPay : Rat),
                          some netPay, some 0, some 0, some (priorInsolvCorr : Rat), none, none, none, none, []⟩
                else if cumPay == cumNeg then
                  .value ⟨.d300BalancedZero, some (cumNeg : Rat), some (cumPay : Rat),
                          some 0, some 0, some 0, some (priorInsolvCorr : Rat), none, none, none, none, []⟩
                else
                  let netNegNat : Nat := cumNeg - cumPay
                  let netNeg : Rat := (netNegNat : Rat)
                  if netNegNat ≤ art303RefundThresholdBani then
                    .value ⟨.d300MandatoryCarryforwardAtOrBelow5000LeiArt303_7,
                            some (cumNeg : Rat), some (cumPay : Rat), some 0, some netNeg,
                            some netNeg, some (priorInsolvCorr : Rat), none, none, none, none, []⟩
                  else match f.electsRefundInD300Checkbox with
                    | none =>
                        .value ⟨.missingArt303Evidence, some (cumNeg : Rat), some (cumPay : Rat),
                                some 0, some netNeg, none, some (priorInsolvCorr : Rat), none, none, none, none, art303MissingFacts f⟩
                    | some true =>
                        .value ⟨.d300RefundElectedOver5000LeiArt303_7,
                                some (cumNeg : Rat), some (cumPay : Rat), some 0, some netNeg,
                                some 0, some (priorInsolvCorr : Rat), none, none, none, none, []⟩
                    | some false =>
                        .value ⟨.d300VoluntaryCarryforwardOver5000LeiArt303_7,
                                some (cumNeg : Rat), some (cumPay : Rat), some 0, some netNeg,
                                some netNeg, some (priorInsolvCorr : Rat), none, none, none, none, []⟩
          | _, _, _, _, _, _, _, _, _, _, _, _ =>
              .value (emptyArt303 .missingArt303Evidence (art303MissingFacts f))
    | .refundWaiverNotificationArt303_8 =>
        if f.taxpayerRegisteredArt316 == some false then
          .value (emptyArt303 .requiresArt316RegistrationForD300)
        else if f.refundOrInspectionDecisionCommunicated == some false &&
                f.refundOrInspectionDecisionCommunicatedDay.isSome then
          .value (emptyArt303 .conflictingArt303Facts)
        else match f.taxpayerRegisteredArt316, f.waiverNotificationDay, f.waivedRequestedNegativeBani,
                   f.refundOrInspectionDecisionCommunicated, f.refundOrInspectionDecisionCommunicatedDay with
          | some true, some notifDay, some amt, some decComm, decDayOpt =>
              if notifDay < firstCoveredDay then
                .blocked (.beforeCoverage firstCoveredDay)
              else
                let timely : Option Bool :=
                  if !decComm then some true
                  else match decDayOpt with
                    | some decDay => some (decide (notifDay ≤ decDay))
                    | none => none
                match timely with
                | none => .value (emptyArt303 .missingArt303Evidence (art303MissingFacts f))
                | some false =>
                    .value ⟨.waiverTooLateAfterDecisionCommunicatedArt303_8, none, none, none, none,
                            some 0, none, none, none, none, some 0, []⟩
                | some true =>
                    -- Art. 303(8): restoration occurs ONLY in the D300 for the fiscal period FOLLOWING actual notification!
                    if f.operationDay ≤ notifDay && f.returnIsForPeriodFollowingWaiverNotification == some true then
                      .value (emptyArt303 .conflictingArt303Facts)
                    else if f.operationDay < notifDay then
                      .value ⟨.waiverNotYetNotifiedOnEvaluatedDayArt303_8, none, none, none, none,
                              some 0, none, none, none, none, some (amt : Rat), []⟩
                    else if f.operationDay == notifDay then
                      .value ⟨.waiverAcceptedDeferredToFollowingPeriodArt303_8, none, none, none, none,
                              some 0, none, none, none, none, some (amt : Rat), []⟩
                    else match f.returnIsForPeriodFollowingWaiverNotification with
                      | some true =>
                          .value ⟨.waiverValidRestoresCreditInFollowingPeriodArt303_8, none, none, none, none,
                                  some (amt : Rat), none, none, none, none, some (amt : Rat), []⟩
                      | some false =>
                          .value ⟨.waiverAcceptedDeferredToFollowingPeriodArt303_8, none, none, none, none,
                                  some 0, none, none, none, none, some (amt : Rat), []⟩
                      | none =>
                          .value ⟨.missingArt303Evidence, none, none, none, none,
                                  none, none, none, none, none, some (amt : Rat), art303MissingFacts f⟩
          | _, _, _, _, _ =>
              .value (emptyArt303 .missingArt303Evidence (art303MissingFacts f))
    | .mergerBalanceTransferArt303_9 =>
        match f.transferablePayableVatBani, f.transferableUnrequestedNegativeVatBani,
              f.transferablePendingRefundClaimBani with
        | some pay, some unreq, some pend =>
            .value ⟨.mergerBalancesTransferred100PctArt303_9, none, none, none, none, none, none,
                    some (pay : Rat), some (unreq : Rat), some (pend : Rat), none, []⟩
        | _, _, _ =>
            .value (emptyArt303 .missingArt303Evidence (art303MissingFacts f))
    | .demergerBalanceTransferArt303_10 =>
        match f.transferablePayableVatBani, f.transferableUnrequestedNegativeVatBani,
              f.transferablePendingRefundClaimBani, f.demergerShareNumerator, f.demergerShareDenominator with
        | some pay, some unreq, some pend, some num, some den =>
            if den == 0 || den < num then
              .value (emptyArt303 .conflictingArt303Facts)
            else
              let allocPay : Rat := mkRat ((pay * num : Nat) : Int) den
              let allocUnreq : Rat := mkRat ((unreq * num : Nat) : Int) den
              let allocPend : Rat := mkRat ((pend * num : Nat) : Int) den
              .value ⟨.demergerBalancesAllocatedProportionallyArt303_10, none, none, none, none, none, none,
                      some allocPay, some allocUnreq, some allocPend, none, []⟩
        | _, _, _, _, _ =>
            .value (emptyArt303 .missingArt303Evidence (art303MissingFacts f))
    | .unregisteredArt294ExemptRefundArt303_12 =>
        if f.taxpayerRegisteredArt316 == some true then
          .value (emptyArt303 .unregisteredArt294RefundIneligibleArt303_12)
        else match f.taxpayerRegisteredArt316, f.art294ExemptLetter with
          | some false, some .letterK_EuInstitutionsNotInArt303_12
          | some false, some .otherArt294LetterNotInArt303_12 =>
              .value (emptyArt303 .unregisteredArt294RefundIneligibleArt303_12)
          | some false, some _ =>
              .value (emptyArt303 .unregisteredArt294RefundEligibleArt303_12)
          | _, _ =>
              .value (emptyArt303 .missingArt303Evidence (art303MissingFacts f))

/-!
## 5. `Art. 304(1)-(2)` (`HG pct. 78`): Adjustment of Deductible VAT on Services & Non-Capital Goods
-/

inductive NonCapitalAdjCause304 where
  | initialDeductionErrorArt304_1a
  | postFilingElementChangeOrArt287Art304_1b
  | lostOrGainedDeductionUndeliveredGoodsOrUnusedServicesArt304_1c
  | destroyedOrLostGoodsArt304_2a
  | stolenGoodsArt304_2a
  | freeGoodsOrServicesArt270_8_271_5Art304_2b
deriving DecidableEq, Repr

structure NonCapitalAdj304Facts where
  eventDay : Day
  selfSupplyRulesApply : Option Bool := none
  isCapitalGoodArt305 : Option Bool := none
  cause : NonCapitalAdjCause304
  /-- For `destroyedOrLostGoodsArt304_2a`: properly demonstrated or confirmed by the taxable person. -/
  lossOrDestructionProperlyDemonstrated : Option Bool := none
  /-- For `stolenGoodsArt304_2a`: demonstrated by evidentiary acts issued by judicial authorities (`organe judiciare`). -/
  theftProvenByJudicialAuthorityActs : Option Bool := none
  /-- For `postFilingElementChangeOrArt287Art304_1b`: whether the adjustment is the year-end definitive pro-rata regularization under `Art. 300(13)-(14)` & `HG pct. 78(5)(b)` (where BOTH positive and negative regularizations are mandatory, absent the `Art. 300(13)` exception). -/
  isAnnualProRataRegularizationHg78_5b : Option Bool := none
  initiallyDeductedVatBani : Option Nat := none
  /-- Supplied revised allowable VAT in bani (reflecting remaining inventory/WIP, unamortized intangible residual value under `HG pct. 78(2)`, and supplier-paid VAT under cash-VAT per `HG pct. 78(7)`). -/
  revisedAllowableVatBani : Option Nat := none
deriving DecidableEq, Repr

inductive NonCapitalAdj304Status where
  | mandatoryNegativeAdjustmentInStateFavorArt304_1
  | optionalPositiveAdjustmentInTaxpayerFavorArt304_1
  | noAdjustmentZeroDifferenceArt304_1
  | noAdjustmentExemptedUnderArt304_2
  | governedByArt300AnnualProRataRegularization
  | governedBySelfSupplyNotArt304
  | governedByArt305CapitalGoodsNotArt304
  | conflictingArt304Facts
  | missingArt304Evidence
deriving DecidableEq, Repr

structure NonCapitalAdj304Result where
  status : NonCapitalAdj304Status
  /-- `HG pct. 78(4),(6)`: `some true` ONLY for mandatory negative adjustments; `some false` for optional positive adjustments or zero/exempt cases. -/
  adjustmentRequired : Option Bool
  /-- `HG pct. 78(4),(6)`: `some true` when a positive (permitted) or negative (mandatory) adjustment may/must be recorded; `some false` when zero or exempted. -/
  adjustmentPermitted : Option Bool
  /-- Signed VAT adjustment in bani (`positive` = additional deduction in taxpayer favor; `negative` = payback to state). -/
  signedAdjustmentBani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art304MissingFacts (f : NonCapitalAdj304Facts) : List FactKey :=
  let gate : List FactKey :=
    (if f.selfSupplyRulesApply.isNone then [.inputFact "f_self_supply_rules_apply" []] else []) ++
    (if f.isCapitalGoodArt305.isNone then [.inputFact "f_is_capital_good_art305" []] else [])
  if !gate.isEmpty then gate
  else
    let amounts : List FactKey :=
      (if f.initiallyDeductedVatBani.isNone then [.inputFact "f_initially_deducted_vat_lei" []] else []) ++
      (if f.revisedAllowableVatBani.isNone then [.inputFact "f_revised_allowable_vat_lei" []] else [])
    match f.cause with
    | .destroyedOrLostGoodsArt304_2a =>
        if f.lossOrDestructionProperlyDemonstrated.isNone then [.inputFact "f_loss_or_destruction_properly_demonstrated" []]
        else amounts
    | .stolenGoodsArt304_2a =>
        if f.theftProvenByJudicialAuthorityActs.isNone then [.inputFact "f_theft_proven_by_judicial_authority_acts" []]
        else amounts
    | .postFilingElementChangeOrArt287Art304_1b =>
        if f.isAnnualProRataRegularizationHg78_5b.isNone then [.inputFact "f_is_annual_pro_rata_regularization_hg78_5b" []]
        else amounts
    | _ => amounts

/-- Evaluates `Art. 304(1)-(2)` and `HG 1/2016 pct. 78` for services and non-capital goods,
    separating permitted positive corrections from mandatory negative adjustments (`HG pct. 78(4),(6)`). -/
def evalArt304NonCapitalAdjustment (f : NonCapitalAdj304Facts) : Verdict NonCapitalAdj304Result :=
  if f.eventDay < firstCoveredDay then
    .blocked (.beforeCoverage firstCoveredDay)
  else if f.selfSupplyRulesApply == some true then
    .value ⟨.governedBySelfSupplyNotArt304, some false, some false, some 0, []⟩
  else if f.isCapitalGoodArt305 == some true then
    .value ⟨.governedByArt305CapitalGoodsNotArt304, some false, some false, none, []⟩
  else if f.selfSupplyRulesApply.isNone || f.isCapitalGoodArt305.isNone then
    .value ⟨.missingArt304Evidence, none, none, none, art304MissingFacts f⟩
  else
    let classifyDelta (initV revV : Nat) : NonCapitalAdj304Result :=
      let delta : Rat := ((revV : Int) - (initV : Int) : Rat)
      if revV < initV then
        ⟨.mandatoryNegativeAdjustmentInStateFavorArt304_1, some true, some true, some delta, []⟩
      else if initV < revV then
        ⟨.optionalPositiveAdjustmentInTaxpayerFavorArt304_1, some false, some true, some delta, []⟩
      else
        ⟨.noAdjustmentZeroDifferenceArt304_1, some false, some false, some 0, []⟩
    match f.cause with
    | .freeGoodsOrServicesArt270_8_271_5Art304_2b =>
        .value ⟨.noAdjustmentExemptedUnderArt304_2, some false, some false, some 0, []⟩
    | .destroyedOrLostGoodsArt304_2a =>
        match f.lossOrDestructionProperlyDemonstrated with
        | some true => .value ⟨.noAdjustmentExemptedUnderArt304_2, some false, some false, some 0, []⟩
        | none => .value ⟨.missingArt304Evidence, none, none, none, art304MissingFacts f⟩
        | some false =>
            match f.initiallyDeductedVatBani, f.revisedAllowableVatBani with
            | some initV, some revV =>
                if initV < revV then .value ⟨.conflictingArt304Facts, none, none, none, []⟩
                else .value (classifyDelta initV revV)
            | _, _ => .value ⟨.missingArt304Evidence, none, none, none, art304MissingFacts f⟩
    | .stolenGoodsArt304_2a =>
        match f.theftProvenByJudicialAuthorityActs with
        | some true => .value ⟨.noAdjustmentExemptedUnderArt304_2, some false, some false, some 0, []⟩
        | none => .value ⟨.missingArt304Evidence, none, none, none, art304MissingFacts f⟩
        | some false =>
            match f.initiallyDeductedVatBani, f.revisedAllowableVatBani with
            | some initV, some revV =>
                if initV < revV then .value ⟨.conflictingArt304Facts, none, none, none, []⟩
                else .value (classifyDelta initV revV)
            | _, _ => .value ⟨.missingArt304Evidence, none, none, none, art304MissingFacts f⟩
    | .initialDeductionErrorArt304_1a
    | .lostOrGainedDeductionUndeliveredGoodsOrUnusedServicesArt304_1c =>
        if f.isAnnualProRataRegularizationHg78_5b == some true then
          .value ⟨.conflictingArt304Facts, none, none, none, []⟩
        else match f.initiallyDeductedVatBani, f.revisedAllowableVatBani with
          | some initV, some revV => .value (classifyDelta initV revV)
          | _, _ => .value ⟨.missingArt304Evidence, none, none, none, art304MissingFacts f⟩
    | .postFilingElementChangeOrArt287Art304_1b =>
        match f.isAnnualProRataRegularizationHg78_5b with
        | none => .value ⟨.missingArt304Evidence, none, none, none, art304MissingFacts f⟩
        | some true => .value ⟨.governedByArt300AnnualProRataRegularization, none, none, none, []⟩
        | some false =>
            match f.initiallyDeductedVatBani, f.revisedAllowableVatBani with
            | some initV, some revV => .value (classifyDelta initV revV)
            | _, _ => .value ⟨.missingArt304Evidence, none, none, none, art304MissingFacts f⟩

/-!
## 6. `Art. 305(1)-(8),(5^1)` & `Art. 306(1)-(2)` (`HG pct. 79-80`): Capital Goods Period, Stateful Adjustments, Register & Transitional Rules
-/

inductive Art305_306Mode where
  | capitalGoodQualificationStartAndRegisterArt305_1To3_8
  | capitalGoodSuccessiveEventsArt305_4To7
  | transitionalUnamortizedAssetArt306_1_2
deriving DecidableEq, Repr

inductive CapitalAssetClass305 where
  | tangibleFixedAssetOther5YrArt305_2a
  | immovableAcquired20YrArt305_2b_3c
  | immovableConstructed20YrArt305_2b_3b
  | immovableModernization20YrArt305_1a_2b_3d
  | repairsMaintenanceOrSparePartsExcludedArt305_1d
  | reusablePackagingExcludedArt305_1c
deriving DecidableEq, Repr

inductive CapitalOwnerRule305_1b where
  | ownerDirect
  | lessorOwnerOfLeasedAssetArt305_1b
  | lesseeOwnerOfModernizationUntilContractEndArt305_1b
  | excludedNotCapitalGood
deriving DecidableEq, Repr

inductive CapitalAdjEventKind305_4 where
  /-- `Art. 305(4)(a)(1)-(3)` & `(5)(a)`: annual `1/5` or `1/20` negative adjustment of that year's currently deducted VAT. -/
  | annualNegativeUseChangeArt305_4a_5a
  /-- `Art. 305(4)(a)(1)` exception: vehicle subject to `Art. 298` 50% cap -> zero adjustment. -/
  | nonEconomicUseArt298CappedVehicleExempt
  /-- `Art. 305(5)(a)` reversible regime change: transition to `Art. 310` SME exemption -> full remaining period negative lump sum (asset still owned; later SME exit recovers remaining years). -/
  | lumpSumNegativeSmallEnterpriseEntryArt305_5a
  /-- `Art. 305(5)(a)` terminal disposal: exempt `Art. 292` sale without deduction right -> full remaining period negative lump sum (terminates asset tracking). -/
  | lumpSumNegativeExemptSaleArt305_5a
  /-- `Art. 305(4)(b)` & `(5)(b)`: annual pro-rata change in last fiscal period of year (`1/5` or `1/20` adjusted to `newProRataPct`). -/
  | annualProRataDeltaArt305_4b_5b
  /-- `Art. 305(4)(c)` & `(5)(c)`: annual `1/5` or `1/20` positive adjustment of that year's currently undeducted VAT. -/
  | annualPositiveUseChangeArt305_4c_5c
  /-- `Art. 305(4)(c)` & `(5)(c)` terminal disposal: taxable sale of an undeducted capital good -> remaining period positive lump sum capped at collected output VAT. -/
  | lumpSumPositiveTaxableSaleArt305_4c_5c
  /-- `Art. 305(5)(c)` reversible regime change: exit from `Art. 310` SME exemption / return to normal VAT regime -> full remaining period positive lump sum of currently undeducted VAT. -/
  | lumpSumPositiveSmallEnterpriseExitArt305_5c
  /-- `Art. 305(4)(d)` & `(5)(d)` terminal cessation: unexcused cessation of existence -> full remaining period negative lump sum. -/
  | cessationOfExistenceNegativeArt305_4d_5d
  /-- `Art. 305(4)(d)` pts. 1-4 terminal cessation: taxable supply/self-supply, proven loss/destruction/judicial theft, `Art. 270(8)`, or scrapping -> zero adjustment. -/
  | cessationExemptedTaxableLossTheftOrScrappingArt305_4d
  /-- `Art. 305(4)(e)` & `(5)(e)`: `Art. 287` taxable-base adjustment applied directly in the event period. -/
  | art287TaxableBaseAdjustmentArt305_4e_5e
deriving DecidableEq, Repr

structure CapitalAdjEvent305 where
  eventDay : Day
  kind : CapitalAdjEventKind305_4
  /-- For `(4)(a)(1)-(3)` or `(4)(c)`: percentage (`0..100`) of the annual fraction affected. -/
  affectedSharePct : Option Nat := none
  /-- For `(4)(b)` annual pro-rata change: definitive pro-rata percentage (`0..100`) for this calendar year. -/
  newProRataPct : Option Nat := none
  /-- For `(4)(c)` taxable sale: output VAT collected on the taxable sale in bani (caps positive adjustment). -/
  collectedVatOnTaxableSaleBani : Option Nat := none
  /-- Signed VAT on the supplier's Art. 287 correction invoice in bani, before deduction limits. -/
  art287VatDeltaBani : Option Int := none
deriving DecidableEq, Repr

structure Art305_306Facts where
  mode : Art305_306Mode
  -- For qualification, period start & register (305(1)-(3),(8)):
  assetClass : Option CapitalAssetClass305 := none
  isLeasedOrMadeAvailable : Option Bool := none
  modernizationByLessee : Option Bool := none
  modernizationValueBani : Option Nat := none
  postModernizationTotalValueBani : Option Nat := none
  recordedAsInventoryInAccounting : Option Bool := none
  /-- Acquisition/reception origin year (`Art. 305(3)(a)` 5-yr asset, `(3)(b)` constructed immovable reception year, `(3)(c)` acquired immovable). -/
  originYearArt305_3 : Option Nat := none
  /-- Year of first use (starts period ONLY for `(3)(d)` immovable modernization; tests post-2007 accession for `(3)(b)` constructed immovables) or chargeable event (tests post-2007 accession for `(3)(c)` acquired immovables). -/
  firstUseOrChargeableEventYear : Option Nat := none
  chargeabilityYear : Option Nat := none
  maintainsCapitalGoodsRegisterAndDocsArt305_8 : Option Bool := none
  -- For successive events (305(4)-(7),(5^1)):
  selfSupplyRulesApply : Option Bool := none
  adjustmentPeriodYears : Option Nat := none -- 5 or 20
  adjustmentStartYear : Option Nat := none
  totalAssetVatBani : Option Nat := none
  initiallyDeductedVatBani : Option Nat := none
  initialProRataPct : Option Nat := none
  events : Option (List CapitalAdjEvent305) := none
  -- For Art. 306(1)-(2) & HG pct. 80 transitional unamortized fixed assets (acquired 2007-01-01..2015-12-31):
  transitionalAcquisitionDay : Option Day := none
  transitionalEventDay : Option Day := none
  /-- `Art. 306(1)(a)` (non-leased asset): normal tax useful life `< 5` years. -/
  normalTaxUsefulLifeUnder5Years : Option Bool := none
  /-- `Art. 306(1)(b)` (leased asset): minimum limit of the normal tax useful life `< 5` years. -/
  leasedAssetMinUsefulLifeUnder5YearsArt306_1b : Option Bool := none
  /-- `HG pct. 80(5)` (leased asset): remaining unamortized value is computed using hypothetical accounting depreciation over the minimum normal useful life. -/
  remainingUnamortizedUsesHypotheticalMinLifeHg80_5 : Option Bool := none
  /-- `HG pct. 80(2)`: whether a qualifying `Art. 305(4)` adjustment event occurred. -/
  transitionalEventQualifiesArt305_4 : Option Bool := none
  /-- `HG pct. 80(2)(d)`: whether an `Art. 305(4)(d)` / `Art. 298` exemption applies (zero adjustment). -/
  transitionalEventExemptedArt305_4d : Option Bool := none
  /-- `HG pct. 80(2)(c)`: whether the positive adjustment arises from a taxable sale (caps gain at collected output VAT). -/
  transitionalEventIsTaxableSale : Option Bool := none
  transitionalCollectedVatOnSaleBani : Option Nat := none
  /-- Whether `Art. 297(2)-(3)` cash-VAT (paid-VAT basis under `HG pct. 79(18)-(20)` / `HG pct. 80(4)`) applies to the asset purchase. -/
  cashVatAppliedArt297_2_3 : Option Bool := none
  initialAssetValueBani : Option Nat := none
  remainingUnamortizedValueBani : Option Nat := none
  /-- VAT actually paid to supplier in bani (bounds eligible VAT under `HG pct. 79(18)-(20)` / `HG pct. 80(4)` ONLY when `cashVatAppliedArt297_2_3 = true`). -/
  vatPaidToSupplierBani : Option Nat := none
  adjustmentIsInStateFavor : Option Bool := none
  /-- `Art. 306(1)-(2)` & `HG pct. 80(2)(a)(3),(3)-(4)`: new deductible entitlement percentage (`0..100`) after the transitional event (required for non-sale gains and losses to handle partial changes such as 25% -> 50%). -/
  newDeductibleEntitlementPctArt306 : Option Nat := none
deriving DecidableEq, Repr

inductive Art305_306Status where
  | capitalGoodQualifiedRegisterCompliantArt305
  | capitalGoodQualifiedRegisterNonCompliantArt305_8
  | notCapitalGoodExcludedArt305_1
  | preAccessionNotSubjectToArt305_3
  | successiveAdjustmentsComputedArt305_4To7
  | governedBySelfSupplyNotArt305
  | transitionalAdjustmentComputedArt306_1_2
  | transitionalFullyAmortizedNoAdjustmentArt306
  | noAdjustmentArt306EventNotSubjectOrExempt
  | ineligibleForArt306TransitionalRule
  | conflictingArt305_306Facts
  | missingArt305_306Evidence
  | supplierCorrectionNeedsAllocationArt305_4e
deriving DecidableEq, Repr

structure Art305_306Result where
  status : Art305_306Status
  isCapitalGood : Option Bool
  ownerRuleArt305_1b : Option CapitalOwnerRule305_1b
  adjustmentPeriodYears : Option Nat
  adjustmentStartYear : Option Nat
  adjustmentEndYear : Option Nat
  registerRetainFromYearArt305_8 : Option Nat
  registerRetainThroughYearArt305_8 : Option Nat
  includesPreAccessionVatArt305_3 : Option Bool
  /-- Exact signed total VAT adjustment in bani across all processed events (`positive` = taxpayer favor, `negative` = state favor). -/
  totalSignedAdjustmentBani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def emptyArt305 (st : Art305_306Status) (missing : List FactKey := []) : Art305_306Result :=
  ⟨st, none, none, none, none, none, none, none, none, none, missing⟩

private def scanArt305EventMissingFacts (endYrExclOpt : Option Nat) (initPrOpt : Option Nat)
    (idx : Nat) : List CapitalAdjEvent305 → List FactKey
  | [] => []
  | ev :: rest =>
      let expiredNon287 : Bool := match endYrExclOpt with
        | some endYrExcl =>
            let evYrInt := yearOfDay ev.eventDay
            decide (0 ≤ evYrInt) && decide (endYrExcl ≤ evYrInt.toNat) &&
            ev.kind != .art287TaxableBaseAdjustmentArt305_4e_5e
        | none => false
      if expiredNon287 then
        scanArt305EventMissingFacts endYrExclOpt initPrOpt (idx + 1) rest
      else
        let rowMissing : List FactKey := match ev.kind with
          | .annualNegativeUseChangeArt305_4a_5a | .annualPositiveUseChangeArt305_4c_5c =>
              if ev.affectedSharePct.isNone then [.inputFact "f_events_affected_share_pct" [idx]] else []
          | .annualProRataDeltaArt305_4b_5b =>
              (if initPrOpt.isNone then [.inputFact "f_initial_pro_rata_pct" []] else []) ++
              (if ev.newProRataPct.isNone then [.inputFact "f_events_new_pro_rata_pct" [idx]] else [])
          | .lumpSumPositiveTaxableSaleArt305_4c_5c =>
              if ev.collectedVatOnTaxableSaleBani.isNone then [.inputFact "f_events_collected_vat_on_taxable_sale_lei" [idx]] else []
          | .art287TaxableBaseAdjustmentArt305_4e_5e =>
              if ev.art287VatDeltaBani.isNone then [.inputFact "f_events_art287_vat_delta_lei" [idx]] else []
          | _ => []
        if !rowMissing.isEmpty then rowMissing
        else scanArt305EventMissingFacts endYrExclOpt initPrOpt (idx + 1) rest

private def art305And306MissingFacts (f : Art305_306Facts) : List FactKey :=
  match f.mode with
  | .capitalGoodQualificationStartAndRegisterArt305_1To3_8 =>
      match f.assetClass with
      | none => [.inputFact "f_asset_class" []]
      | some .immovableModernization20YrArt305_1a_2b_3d =>
          (if f.modernizationValueBani.isNone then [.inputFact "f_modernization_value_lei" []] else []) ++
          (if f.postModernizationTotalValueBani.isNone then [.inputFact "f_post_modernization_total_value_lei" []] else []) ++
          (if f.modernizationByLessee.isNone then [.inputFact "f_modernization_by_lessee" []] else []) ++
          (if f.firstUseOrChargeableEventYear.isNone then [.inputFact "f_first_use_or_chargeable_event_year" []] else []) ++
          (if f.modernizationByLessee == some false && f.isLeasedOrMadeAvailable.isNone then
            [.inputFact "f_is_leased_or_made_available" []]
           else []) ++
          (if f.chargeabilityYear.isNone then [.inputFact "f_chargeability_year" []] else []) ++
          (if f.maintainsCapitalGoodsRegisterAndDocsArt305_8.isNone then [.inputFact "f_maintains_capital_goods_register_and_docs_art305_8" []] else [])
      | some cls =>
          (if f.isLeasedOrMadeAvailable.isNone then [.inputFact "f_is_leased_or_made_available" []] else []) ++
          (if f.originYearArt305_3.isNone then [.inputFact "f_origin_year_art305_3_year" []] else []) ++
          (match f.originYearArt305_3 with
           | some origYr =>
               if cls != .tangibleFixedAssetOther5YrArt305_2a && origYr < 2007 && f.firstUseOrChargeableEventYear.isNone then
                 [.inputFact "f_first_use_or_chargeable_event_year" []]
               else []
           | none => []) ++
          (if f.chargeabilityYear.isNone then [.inputFact "f_chargeability_year" []] else []) ++
          (if f.maintainsCapitalGoodsRegisterAndDocsArt305_8.isNone then [.inputFact "f_maintains_capital_goods_register_and_docs_art305_8" []] else [])
  | .capitalGoodSuccessiveEventsArt305_4To7 =>
      let base : List FactKey :=
        (if f.selfSupplyRulesApply.isNone then [.inputFact "f_self_supply_rules_apply" []] else []) ++
        (if f.adjustmentPeriodYears.isNone then [.inputFact "f_adjustment_period_years" []] else []) ++
        (if f.adjustmentStartYear.isNone then [.inputFact "f_adjustment_start_year" []] else []) ++
        (if f.totalAssetVatBani.isNone then [.inputFact "f_total_asset_vat_lei" []] else []) ++
        (if f.initiallyDeductedVatBani.isNone then [.inputFact "f_initially_deducted_vat_lei" []] else []) ++
        (if f.events.isNone then [.inputFact "f_events" []] else []) ++
        (if f.cashVatAppliedArt297_2_3.isNone then [.inputFact "f_cash_vat_applied_art297_2_3" []] else []) ++
        (if f.cashVatAppliedArt297_2_3 == some true && f.vatPaidToSupplierBani.isNone then
          [.inputFact "f_vat_paid_to_supplier_lei" []]
         else [])
      if !base.isEmpty then base
      else
        let endYrExclOpt : Option Nat := match f.adjustmentStartYear, f.adjustmentPeriodYears with
          | some sy, some per => some (sy + per)
          | _, _ => none
        scanArt305EventMissingFacts endYrExclOpt f.initialProRataPct 0 (f.events.getD [])
  | .transitionalUnamortizedAssetArt306_1_2 =>
      let base : List FactKey :=
        (if f.transitionalEventDay.isNone then [.inputFact "f_transitional_event_date" []] else []) ++
        (if f.transitionalAcquisitionDay.isNone then [.inputFact "f_transitional_acquisition_date" []] else []) ++
        (if f.isLeasedOrMadeAvailable.isNone then [.inputFact "f_is_leased_or_made_available" []] else []) ++
        (if f.isLeasedOrMadeAvailable == some true then
          (if f.leasedAssetMinUsefulLifeUnder5YearsArt306_1b.isNone then [.inputFact "f_leased_asset_min_useful_life_under5_years_art306_1b" []] else []) ++
          (if f.remainingUnamortizedUsesHypotheticalMinLifeHg80_5.isNone then [.inputFact "f_remaining_unamortized_uses_hypothetical_min_life_hg80_5" []] else [])
         else if f.isLeasedOrMadeAvailable == some false then
          (if f.normalTaxUsefulLifeUnder5Years.isNone then [.inputFact "f_normal_tax_useful_life_under5_years" []] else [])
         else []) ++
        (if f.remainingUnamortizedValueBani.isNone then [.inputFact "f_remaining_unamortized_value_lei" []] else []) ++
        (if f.initialAssetValueBani.isNone then [.inputFact "f_initial_asset_value_lei" []] else [])
      if f.remainingUnamortizedValueBani == some 0 then base
      else
        base ++
        (if f.transitionalEventQualifiesArt305_4.isNone then [.inputFact "f_transitional_event_qualifies_art305_4" []] else []) ++
        (if f.transitionalEventExemptedArt305_4d.isNone then [.inputFact "f_transitional_event_exempted_art305_4d" []] else []) ++
        (if f.cashVatAppliedArt297_2_3.isNone then [.inputFact "f_cash_vat_applied_art297_2_3" []] else []) ++
        (if f.totalAssetVatBani.isNone then [.inputFact "f_total_asset_vat_lei" []] else []) ++
        (if f.initiallyDeductedVatBani.isNone then [.inputFact "f_initially_deducted_vat_lei" []] else []) ++
        (if f.adjustmentIsInStateFavor.isNone then [.inputFact "f_adjustment_is_in_state_favor" []] else []) ++
        (if f.cashVatAppliedArt297_2_3 == some true && f.vatPaidToSupplierBani.isNone then
          [.inputFact "f_vat_paid_to_supplier_lei" []]
         else []) ++
        (if f.adjustmentIsInStateFavor == some true then
          (if f.newDeductibleEntitlementPctArt306.isNone then [.inputFact "f_new_deductible_entitlement_pct_art306_pct" []] else [])
         else if f.adjustmentIsInStateFavor == some false then
          (if f.transitionalEventIsTaxableSale.isNone then [.inputFact "f_transitional_event_is_taxable_sale" []] else []) ++
          (if f.transitionalEventIsTaxableSale == some true && f.transitionalCollectedVatOnSaleBani.isNone then
            [.inputFact "f_transitional_collected_vat_on_sale_lei" []]
           else if f.transitionalEventIsTaxableSale == some false && f.newDeductibleEntitlementPctArt306.isNone then
            [.inputFact "f_new_deductible_entitlement_pct_art306_pct" []]
           else [])
         else [])

private structure FoldState305 where
  /-- Per-year currently deducted VAT in bani across `[startYr, startYr + period - 1]`. -/
  yearDeducted : List (Nat × Rat)
  /-- Per-year maximum deductible VAT ceiling in bani (`eligibleVat / period`, reconciled on `Art. 287` credit/debit notes under `HG pct. 79(9)`). -/
  yearCap : Rat
  /-- Under HG 79(18)-(20), a supplier note can affect both paid and unpaid VAT. -/
  hasUnpaidCashVat : Bool
  /-- Cumulative signed adjustment in bani across all processed events. -/
  cumDelta : Rat
  /-- True after any terminal disposal or cessation (`exempt sale`, `taxable sale`, `cessation`). -/
  terminated : Bool
  /-- True while in `Art. 310` SME exemption after an SME-entry lump-sum reversal. -/
  inSmallEnterpriseRegime : Bool
  /-- True after an `Art. 310` SME-exit positive lump-sum adjustment until a subsequent SME entry occurs. -/
  hasExitedSmallEnterprise : Bool
  /-- Years that already received an annual adjustment (`(4)(a)/(b)/(c)`). -/
  annualAdjustedYears : List Nat

private inductive EventFold305 where
  | ok (st : FoldState305)
  | conflict
  | missing
  | needsAllocation

private def mkInitialYearDeducted (startYr period : Nat) (perYearDeduction : Rat) : List (Nat × Rat) :=
  (List.range period).map (fun i => (startYr + i, perYearDeduction))

private def getYearDeduction (tbl : List (Nat × Rat)) (yr : Nat) : Rat :=
  match tbl.find? (fun p => p.1 == yr) with
  | some (_, v) => v
  | none => 0

private def setYearDeduction (tbl : List (Nat × Rat)) (yr : Nat) (v : Rat) : List (Nat × Rat) :=
  tbl.map (fun p => if p.1 == yr then (p.1, v) else p)

private def sumFromYear (tbl : List (Nat × Rat)) (fromYr : Nat) (fn : Rat → Rat) : Rat :=
  tbl.foldl (fun acc p => if fromYr ≤ p.1 then acc + fn p.2 else acc) 0

private def mapFromYear (tbl : List (Nat × Rat)) (fromYr : Nat) (fn : Rat → Rat) : List (Nat × Rat) :=
  tbl.map (fun p => if fromYr ≤ p.1 then (p.1, fn p.2) else p)

private def insertEventSorted (ev : CapitalAdjEvent305) : List CapitalAdjEvent305 → List CapitalAdjEvent305
  | [] => [ev]
  | h :: t => if ev.eventDay ≤ h.eventDay then ev :: h :: t else h :: insertEventSorted ev t

private def sortEvents305 : List CapitalAdjEvent305 → List CapitalAdjEvent305
  | [] => []
  | h :: t => insertEventSorted h (sortEvents305 t)

private def hasDuplicateEventDay : List CapitalAdjEvent305 → Bool
  | [] | [_] => false
  | a :: b :: rest => (a.eventDay == b.eventDay) || hasDuplicateEventDay (b :: rest)

private def applyArt287Delta305 (period : Nat) (st : FoldState305) (d : Int) : EventFold305 :=
  -- HG 79(9) puts the supplier correction in the event period. Only a fully
  -- deductible asset has a one-to-one mapping between invoice and deduction.
  -- A capped sale, partial payment or changed use needs a separate allocation.
  if d == 0 then .ok st
  else if st.hasUnpaidCashVat then .needsAllocation
  else
    let newCap := st.yearCap + mkRat d period
    if newCap < 0 then .conflict
    else if st.terminated || st.inSmallEnterpriseRegime || st.yearDeducted.any (fun p => p.2 != st.yearCap) then
      .needsAllocation
    else
      .ok { st with yearDeducted := st.yearDeducted.map (fun p => (p.1, newCap)),
                    yearCap := newCap, cumDelta := st.cumDelta + (d : Rat) }

private def stepEvent305 (period startYr : Nat) (initPrOpt : Option Nat)
    (st : FoldState305) (ev : CapitalAdjEvent305) : EventFold305 :=
    let evYrInt := yearOfDay ev.eventDay
    if evYrInt < (startYr : Int) then
      .conflict
    else if st.terminated && ev.kind != .art287TaxableBaseAdjustmentArt305_4e_5e then
      -- Terminal disposal/cessation already occurred: any subsequent disposal, cessation, or use-change event conflicts!
      .conflict
    else
      let evYr : Nat := evYrInt.toNat
      let endYrExcl : Nat := startYr + period
      if endYrExcl ≤ evYr then
        -- Outside the adjustment window: expired events contribute 0 without needing active-event parameters.
        match ev.kind with
        | .art287TaxableBaseAdjustmentArt305_4e_5e =>
            match ev.art287VatDeltaBani with
            | some d => applyArt287Delta305 period st d
            | none => .missing
        | .lumpSumNegativeExemptSaleArt305_5a
        | .lumpSumPositiveTaxableSaleArt305_4c_5c
        | .cessationOfExistenceNegativeArt305_4d_5d
        | .cessationExemptedTaxableLossTheftOrScrappingArt305_4d =>
            .ok { st with terminated := true }
        | _ => .ok st
      else
        match ev.kind with
        | .nonEconomicUseArt298CappedVehicleExempt =>
            .ok st
        | .cessationExemptedTaxableLossTheftOrScrappingArt305_4d =>
            .ok { st with terminated := true }
        | .art287TaxableBaseAdjustmentArt305_4e_5e =>
            match ev.art287VatDeltaBani with
            | some d => applyArt287Delta305 period st d
            | none => .missing
        | .annualNegativeUseChangeArt305_4a_5a =>
            if st.inSmallEnterpriseRegime || st.annualAdjustedYears.contains evYr then .conflict
            else match ev.affectedSharePct with
              | none => .missing
              | some pct =>
                  if 100 < pct then .conflict
                  else
                    let curY := getYearDeduction st.yearDeducted evYr
                    let raw : Rat := -(curY * mkRat (pct : Int) 100)
                    let adj := RoFiscal.Articles.VatSpecial.applyArt305DeMinimis ev.eventDay raw
                    let tbl' := if adj == 0 then st.yearDeducted else setYearDeduction st.yearDeducted evYr (curY + adj)
                    .ok { st with yearDeducted := tbl', cumDelta := st.cumDelta + adj,
                                  annualAdjustedYears := evYr :: st.annualAdjustedYears }
        | .annualPositiveUseChangeArt305_4c_5c =>
            if st.inSmallEnterpriseRegime || st.annualAdjustedYears.contains evYr then .conflict
            else match ev.affectedSharePct with
              | none => .missing
              | some pct =>
                  if 100 < pct then .conflict
                  else
                    let curY := getYearDeduction st.yearDeducted evYr
                    let availY := st.yearCap - curY
                    let raw : Rat := availY * mkRat (pct : Int) 100
                    let adj := RoFiscal.Articles.VatSpecial.applyArt305DeMinimis ev.eventDay raw
                    let tbl' := if adj == 0 then st.yearDeducted else setYearDeduction st.yearDeducted evYr (curY + adj)
                    .ok { st with yearDeducted := tbl', cumDelta := st.cumDelta + adj,
                                  annualAdjustedYears := evYr :: st.annualAdjustedYears }
        | .annualProRataDeltaArt305_4b_5b =>
            if st.inSmallEnterpriseRegime || st.annualAdjustedYears.contains evYr then .conflict
            else match initPrOpt, ev.newProRataPct with
              | some initPr, some newPr =>
                  if 100 < initPr || 100 < newPr then .conflict
                  else
                    let curY := getYearDeduction st.yearDeducted evYr
                    let targetY : Rat := st.yearCap * mkRat (newPr : Int) 100
                    let raw : Rat := targetY - curY
                    let adj := RoFiscal.Articles.VatSpecial.applyArt305DeMinimis ev.eventDay raw
                    let tbl' := if adj == 0 then st.yearDeducted else setYearDeduction st.yearDeducted evYr (curY + adj)
                    .ok { st with yearDeducted := tbl', cumDelta := st.cumDelta + adj,
                                  annualAdjustedYears := evYr :: st.annualAdjustedYears }
              | _, _ => .missing
        | .lumpSumNegativeSmallEnterpriseEntryArt305_5a =>
            if st.inSmallEnterpriseRegime then .conflict
            else
              let remDed := sumFromYear st.yearDeducted evYr (fun v => v)
              let raw : Rat := -remDed
              let adj := RoFiscal.Articles.VatSpecial.applyArt305DeMinimis ev.eventDay raw
              let tbl' := if adj == 0 then st.yearDeducted else mapFromYear st.yearDeducted evYr (fun _ => 0)
              .ok { st with yearDeducted := tbl', cumDelta := st.cumDelta + adj,
                            inSmallEnterpriseRegime := true, hasExitedSmallEnterprise := false }
        | .lumpSumPositiveSmallEnterpriseExitArt305_5c =>
            let remAvail := sumFromYear st.yearDeducted evYr (fun v => st.yearCap - v)
            if st.hasExitedSmallEnterprise || (!st.inSmallEnterpriseRegime && remAvail == 0) then .conflict
            else
              let raw : Rat := remAvail
              let adj := RoFiscal.Articles.VatSpecial.applyArt305DeMinimis ev.eventDay raw
              let tbl' := if adj == 0 then st.yearDeducted else mapFromYear st.yearDeducted evYr (fun _ => st.yearCap)
              .ok { st with yearDeducted := tbl', cumDelta := st.cumDelta + adj,
                            inSmallEnterpriseRegime := false, hasExitedSmallEnterprise := true }
        | .lumpSumNegativeExemptSaleArt305_5a
        | .cessationOfExistenceNegativeArt305_4d_5d =>
            let remDed := sumFromYear st.yearDeducted evYr (fun v => v)
            let raw : Rat := -remDed
            let adj := RoFiscal.Articles.VatSpecial.applyArt305DeMinimis ev.eventDay raw
            let tbl' := if adj == 0 then st.yearDeducted else mapFromYear st.yearDeducted evYr (fun _ => 0)
            .ok { st with yearDeducted := tbl', cumDelta := st.cumDelta + adj, terminated := true }
        | .lumpSumPositiveTaxableSaleArt305_4c_5c =>
            if st.inSmallEnterpriseRegime then .conflict
            else match ev.collectedVatOnTaxableSaleBani with
              | none => .missing
              | some cap =>
                  let remAvail := sumFromYear st.yearDeducted evYr (fun v => st.yearCap - v)
                  let capRat : Rat := (cap : Rat)
                  let raw : Rat := if capRat < remAvail then capRat else remAvail
                  let adj := RoFiscal.Articles.VatSpecial.applyArt305DeMinimis ev.eventDay raw
                  -- The sale settles the remaining period. A cap on this gain
                  -- gives no evidence that every year reached its full ceiling.
                  .ok { st with cumDelta := st.cumDelta + adj, terminated := true }

private def foldEvents305 (period startYr : Nat) (initPrOpt : Option Nat)
    (st : FoldState305) : List CapitalAdjEvent305 → EventFold305
  | [] => .ok st
  | ev :: rest =>
      match stepEvent305 period startYr initPrOpt st ev with
      | .ok st' => foldEvents305 period startYr initPrOpt st' rest
      | err => err

/-- Evaluates `Art. 305(1)-(8),(5^1)` and `Art. 306(1)-(2)` (`HG pct. 79-80`). -/
def evalArt305And306CapitalAndTransitionalAdjustment (f : Art305_306Facts) : Verdict Art305_306Result :=
  match f.mode with
  | .capitalGoodQualificationStartAndRegisterArt305_1To3_8 =>
      -- Reject direct ownership contradiction: modernization by lessee requires the asset to be leased/made available.
      if f.modernizationByLessee == some true && f.isLeasedOrMadeAvailable == some false then
        .value (emptyArt305 .conflictingArt305_306Facts)
      else match f.assetClass with
      | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
      | some .repairsMaintenanceOrSparePartsExcludedArt305_1d
      | some .reusablePackagingExcludedArt305_1c =>
          .value ⟨.notCapitalGoodExcludedArt305_1, some false, some .excludedNotCapitalGood,
                  some 0, none, none, none, none, none, none, []⟩
      | some cls =>
          if cls == .tangibleFixedAssetOther5YrArt305_2a && f.recordedAsInventoryInAccounting == some true then
            .value ⟨.notCapitalGoodExcludedArt305_1, some false, some .excludedNotCapitalGood,
                    some 0, none, none, none, none, none, none, []⟩
          else
          let period : Nat := if cls == .tangibleFixedAssetOther5YrArt305_2a then 5 else 20
          let modCheck : Option (Option Bool) :=
            if cls != .immovableModernization20YrArt305_1a_2b_3d then some (some true)
            else match f.modernizationValueBani, f.postModernizationTotalValueBani with
              | some mVal, some postVal =>
                  if postVal == 0 || postVal < mVal then some none
                  else some (some (decide (postVal ≤ 5 * mVal)))
              | _, _ => none
          match modCheck with
          | some none => .value (emptyArt305 .conflictingArt305_306Facts)
          | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
          | some (some false) =>
              .value ⟨.notCapitalGoodExcludedArt305_1, some false, some .excludedNotCapitalGood,
                      some 0, none, none, none, none, none, none, []⟩
          | some (some true) =>
              let ownerOpt : Option CapitalOwnerRule305_1b :=
                if cls == .immovableModernization20YrArt305_1a_2b_3d then
                  match f.modernizationByLessee with
                  | some true => some .lesseeOwnerOfModernizationUntilContractEndArt305_1b
                  | some false =>
                      match f.isLeasedOrMadeAvailable with
                      | some true => some .lessorOwnerOfLeasedAssetArt305_1b
                      | some false => some .ownerDirect
                      | none => none
                  | none => none
                else match f.isLeasedOrMadeAvailable with
                  | some true => some .lessorOwnerOfLeasedAssetArt305_1b
                  | some false => some .ownerDirect
                  | none => none
              -- Derive the statutory Art. 305(3) start year cleanly per asset class:
              -- (3)(d) modernization -> firstUseOrChargeableEventYear!
              -- (3)(b) constructed immovable -> reception year (`originYearArt305_3`); first use tests post-2007 accession ONLY!
              -- (3)(a) 5-yr asset & (3)(c) acquired immovable -> `originYearArt305_3` (reconciled with firstUse/chargeableEvent).
              let startAndAccOpt : Option (Option (Nat × Nat)) :=
                match cls with
                | .immovableModernization20YrArt305_1a_2b_3d =>
                    match f.firstUseOrChargeableEventYear, f.originYearArt305_3 with
                    | some fy, some origYr =>
                        if fy < origYr then some none else some (some (fy, fy))
                    | some fy, none => some (some (fy, fy))
                    | none, _ => none
                | .immovableConstructed20YrArt305_2b_3b
                | .immovableAcquired20YrArt305_2b_3c =>
                    match f.originYearArt305_3, f.firstUseOrChargeableEventYear with
                    | some origYr, some fy =>
                        if fy < origYr then some none else some (some (origYr, fy))
                    | some origYr, none =>
                        if origYr < 2007 then none else some (some (origYr, origYr))
                    | none, _ => none
                | _ =>
                    match f.originYearArt305_3, f.firstUseOrChargeableEventYear with
                    | some origYr, some fy =>
                        if fy < origYr then some none else some (some (origYr, origYr))
                    | some origYr, none => some (some (origYr, origYr))
                    | none, _ => none
              match ownerOpt, startAndAccOpt with
              | some _, some none => .value (emptyArt305 .conflictingArt305_306Facts)
              | some ownerRule, some (some (startYr, accYr)) =>
                  if accYr < 2007 then
                    .value ⟨.preAccessionNotSubjectToArt305_3, some false, some ownerRule,
                            some 0, none, none, none, none, some false, none, []⟩
                  else
                    let endYr := startYr + period - 1
                    let retainThrough := endYr + 5
                    -- Keep pre-accession VAT inclusion UNKNOWN (none) if chargeabilityYear is absent!
                    let incPreAccOpt : Option Bool :=
                      match f.chargeabilityYear with
                      | none => none
                      | some ey =>
                          if cls == .tangibleFixedAssetOther5YrArt305_2a then some false
                          else some (decide (ey < 2007))
                    match f.chargeabilityYear with
                    | some exYr =>
                        -- Chronology check: chargeabilityYear cannot exceed the adjustment start year (never after endYr/retainThrough!).
                        if startYr < exYr then
                          .value (emptyArt305 .conflictingArt305_306Facts)
                        else match f.maintainsCapitalGoodsRegisterAndDocsArt305_8 with
                          | some true =>
                              .value ⟨.capitalGoodQualifiedRegisterCompliantArt305, some true, some ownerRule,
                                      some period, some startYr, some endYr, some exYr, some retainThrough,
                                      incPreAccOpt, none, []⟩
                          | some false =>
                              .value ⟨.capitalGoodQualifiedRegisterNonCompliantArt305_8, some true, some ownerRule,
                                      some period, some startYr, some endYr, some exYr, some retainThrough,
                                      incPreAccOpt, none, []⟩
                          | none =>
                              .value ⟨.missingArt305_306Evidence, some true, some ownerRule,
                                      some period, some startYr, some endYr, some exYr, some retainThrough,
                                      incPreAccOpt, none, art305And306MissingFacts f⟩
                    | none =>
                        .value ⟨.missingArt305_306Evidence, some true, some ownerRule,
                                some period, some startYr, some endYr, none, some retainThrough,
                                none, none, art305And306MissingFacts f⟩
              | _, _ =>
                  .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
  | .capitalGoodSuccessiveEventsArt305_4To7 =>
      -- Each adjustment follows the law of its event day, so an event before coverage is refused first.
      if (f.events.getD []).any (fun ev => decide (ev.eventDay < firstCoveredDay)) then
        .blocked (.beforeCoverage firstCoveredDay)
      else if f.selfSupplyRulesApply == some true then
        .value ⟨.governedBySelfSupplyNotArt305, none, none, f.adjustmentPeriodYears,
                f.adjustmentStartYear, none, none, none, none, some 0, []⟩
      else match f.selfSupplyRulesApply, f.adjustmentPeriodYears, f.adjustmentStartYear,
                 f.totalAssetVatBani, f.initiallyDeductedVatBani, f.events with
        | some false, some period, some startYr, some totVat, some initDed, some evs =>
            -- Reconcile optional assetClass, origin/firstUse/exigibility years, and duplicate dates BEFORE asking cash-VAT!
            let classConflict : Bool := match f.assetClass with
              | some .repairsMaintenanceOrSparePartsExcludedArt305_1d
              | some .reusablePackagingExcludedArt305_1c => true
              | some .tangibleFixedAssetOther5YrArt305_2a => period != 5
              | some _ => period != 20
              | none => false
            let originConflict : Bool :=
              let exConflict : Bool := match f.chargeabilityYear with
                | some exYr => decide (startYr < exYr)
                | none => false
              let classOriginConflict : Bool := match f.assetClass with
                | some .immovableModernization20YrArt305_1a_2b_3d =>
                    (match f.firstUseOrChargeableEventYear with | some fy => decide (fy != startYr) | none => false) ||
                    (match f.originYearArt305_3 with | some oy => decide (startYr < oy) | none => false)
                | _ =>
                    (match f.originYearArt305_3 with | some oy => decide (oy != startYr) | none => false) ||
                    (match f.firstUseOrChargeableEventYear with | some fy => decide (fy < startYr) | none => false)
              exConflict || classOriginConflict
            let sortedEvs := sortEvents305 evs
            if (period != 5 && period != 20) || totVat < initDed || startYr < 2007 || evs.isEmpty ||
               classConflict || originConflict || hasDuplicateEventDay sortedEvs then
              .value (emptyArt305 .conflictingArt305_306Facts)
            else match f.cashVatAppliedArt297_2_3 with
              | none =>
                  .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
              | some cashVat =>
                  let eligibleVatOpt : Option (Option Nat) :=
                    if !cashVat then
                      -- Standard VAT regime (`Art. 297(2)-(3)` does not apply): basis is total VAT due (`totVat`), even if unpaid (`paid = 0`).
                      match f.vatPaidToSupplierBani with
                      | some paid => if totVat < paid then some none else some (some totVat)
                      | none => some (some totVat)
                    else
                      -- Cash-VAT / paid-basis (`Art. 297(2)-(3)` & `HG pct. 79(18)-(20)`): paid VAT is REQUIRED and bounds eligible VAT!
                      match f.vatPaidToSupplierBani with
                      | none => none
                      | some paid => if totVat < paid || paid < initDed then some none else some (some paid)
                  match eligibleVatOpt with
                  | some none => .value (emptyArt305 .conflictingArt305_306Facts)
                  | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                  | some (some eligibleVat) =>
                      let prConflict : Bool := match f.initialProRataPct with
                        | some pr =>
                            if 100 < pr then true
                            else
                              let lhs : Int := ((initDed * 100 : Nat) : Int)
                              let rhs : Int := ((eligibleVat * pr : Nat) : Int)
                              let diff : Int := if lhs ≤ rhs then rhs - lhs else lhs - rhs
                              decide (100 < diff)
                        | none => false
                      if prConflict then
                        .value (emptyArt305 .conflictingArt305_306Facts)
                      else
                        let endYr := startYr + period - 1
                        let yearCap : Rat := mkRat (eligibleVat : Int) period
                        let perYearInitDed : Rat := mkRat (initDed : Int) period
                        let initState : FoldState305 := {
                          yearDeducted := mkInitialYearDeducted startYr period perYearInitDed,
                          yearCap := yearCap,
                          hasUnpaidCashVat := cashVat && eligibleVat < totVat,
                          cumDelta := 0,
                          terminated := false,
                          inSmallEnterpriseRegime := false,
                          hasExitedSmallEnterprise := false,
                          annualAdjustedYears := []
                        }
                        match foldEvents305 period startYr f.initialProRataPct initState sortedEvs with
                        | .conflict => .value (emptyArt305 .conflictingArt305_306Facts)
                        | .missing => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                        | .needsAllocation => .value (emptyArt305 .supplierCorrectionNeedsAllocationArt305_4e)
                        | .ok finalSt =>
                            .value ⟨.successiveAdjustmentsComputedArt305_4To7, some true, none,
                                    some period, some startYr, some endYr, none, some (endYr + 5), none, some finalSt.cumDelta, []⟩
        | _, _, _, _, _, _ =>
            .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
  | .transitionalUnamortizedAssetArt306_1_2 =>
      match f.transitionalEventDay with
      | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
      | some evDay =>
          if evDay < firstCoveredDay then
            .blocked (.beforeCoverage firstCoveredDay)
          else match f.transitionalAcquisitionDay with
            | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
            | some acqDay =>
                if evDay < acqDay then
                  .value (emptyArt305 .conflictingArt305_306Facts)
                else if acqDay < roEuAccessionDay || art306CutoffDay < acqDay then
                  .value ⟨.ineligibleForArt306TransitionalRule, some false, none, none, none, none,
                          none, none, none, some 0, []⟩
                else
                  -- Distinguish leased minimum-life test (`Art. 306(1)(b)`) from owned asset normal-life test (`Art. 306(1)(a)`)
                  let lifeUnder5Opt : Option Bool :=
                    match f.isLeasedOrMadeAvailable with
                    | some true => f.leasedAssetMinUsefulLifeUnder5YearsArt306_1b
                    | some false => f.normalTaxUsefulLifeUnder5Years
                    | none => none
                  match lifeUnder5Opt with
                  | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                  | some false =>
                      .value ⟨.ineligibleForArt306TransitionalRule, some false, none, none, none, none,
                              none, none, none, some 0, []⟩
                  | some true =>
                      -- Check leased hypothetical depreciation rule (`HG pct. 80(5)`) and value bounds FIRST,
                      -- so established full amortization (`remainingUnamortizedValueBani = 0`) short-circuits without asking event questions!
                      if f.isLeasedOrMadeAvailable == some true &&
                         f.remainingUnamortizedUsesHypotheticalMinLifeHg80_5 == some false then
                        .value (emptyArt305 .conflictingArt305_306Facts)
                      else if f.isLeasedOrMadeAvailable == some true &&
                              f.remainingUnamortizedUsesHypotheticalMinLifeHg80_5.isNone then
                        .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                      else if f.initialAssetValueBani == some 0 then
                        .value (emptyArt305 .conflictingArt305_306Facts)
                      else match f.initialAssetValueBani, f.remainingUnamortizedValueBani with
                        | some iv, some rv =>
                            if iv < rv then .value (emptyArt305 .conflictingArt305_306Facts)
                            else if rv == 0 then
                              -- HG pct. 80(4): established full amortization short-circuits directly to 0!
                              .value ⟨.transitionalFullyAmortizedNoAdjustmentArt306, some true, none, none, none, none,
                                      none, none, none, some 0, []⟩
                            else if f.transitionalEventQualifiesArt305_4 == some false ||
                                    f.transitionalEventExemptedArt305_4d == some true then
                              .value ⟨.noAdjustmentArt306EventNotSubjectOrExempt, some true, none, none, none, none,
                                      none, none, none, some 0, []⟩
                            else if f.transitionalEventQualifiesArt305_4.isNone ||
                                    f.transitionalEventExemptedArt305_4d.isNone then
                              .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                            else if (f.transitionalEventIsTaxableSale == some false && f.transitionalCollectedVatOnSaleBani.isSome) ||
                                    ((f.transitionalEventIsTaxableSale == some true || f.transitionalCollectedVatOnSaleBani.isSome) &&
                                     f.adjustmentIsInStateFavor == some true) then
                              -- Contradiction: a taxable sale cannot be combined with a state-favor negative adjustment,
                              -- and sale VAT cap cannot be supplied when `transitionalEventIsTaxableSale = false`!
                              .value (emptyArt305 .conflictingArt305_306Facts)
                            else match f.cashVatAppliedArt297_2_3, f.totalAssetVatBani,
                                       f.initiallyDeductedVatBani, f.adjustmentIsInStateFavor with
                              | some cashVat, some totVat, some initDed, some inStateFavor =>
                                  if totVat < initDed then
                                    .value (emptyArt305 .conflictingArt305_306Facts)
                                  else
                                    let eligibleVatOpt : Option (Option Nat) :=
                                      if !cashVat then
                                        match f.vatPaidToSupplierBani with
                                        | some paid => if totVat < paid then some none else some (some totVat)
                                        | none => some (some totVat)
                                      else match f.vatPaidToSupplierBani with
                                        | none => none
                                        | some paid =>
                                            if totVat < paid || paid < initDed then some none
                                            else some (some paid)
                                    match eligibleVatOpt with
                                    | some none => .value (emptyArt305 .conflictingArt305_306Facts)
                                    | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                                    | some (some eligibleVat) =>
                                        if inStateFavor then
                                          match f.newDeductibleEntitlementPctArt306 with
                                          | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                                          | some newPct =>
                                              if 100 < newPct then
                                                .value (emptyArt305 .conflictingArt305_306Facts)
                                              else
                                                let targetDed : Rat := (eligibleVat : Rat) * mkRat (newPct : Int) 100
                                                let entDelta : Rat := targetDed - (initDed : Rat)
                                                if 0 < entDelta then
                                                  .value (emptyArt305 .conflictingArt305_306Facts)
                                                else
                                                  let negAdj : Rat := entDelta * mkRat (rv : Int) iv
                                                  .value ⟨.transitionalAdjustmentComputedArt306_1_2, some true, none, none, none,
                                                          none, none, none, none, some negAdj, []⟩
                                        else
                                          match f.transitionalEventIsTaxableSale with
                                          | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                                          | some true =>
                                              -- Taxable sale: 100% taxable output capped at collected output VAT (`HG pct. 80(2)(c)`)
                                              match f.newDeductibleEntitlementPctArt306 with
                                              | some p =>
                                                  if p != 100 then .value (emptyArt305 .conflictingArt305_306Facts)
                                                  else match f.transitionalCollectedVatOnSaleBani with
                                                    | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                                                    | some saleCap =>
                                                        let rawGain : Rat := mkRat (((eligibleVat - initDed) * rv : Nat) : Int) iv
                                                        let capRat : Rat := (saleCap : Rat)
                                                        let cappedGain : Rat := if capRat < rawGain then capRat else rawGain
                                                        .value ⟨.transitionalAdjustmentComputedArt306_1_2, some true, none, none, none,
                                                                none, none, none, none, some cappedGain, []⟩
                                              | none =>
                                                  match f.transitionalCollectedVatOnSaleBani with
                                                  | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                                                  | some saleCap =>
                                                      let rawGain : Rat := mkRat (((eligibleVat - initDed) * rv : Nat) : Int) iv
                                                      let capRat : Rat := (saleCap : Rat)
                                                      let cappedGain : Rat := if capRat < rawGain then capRat else rawGain
                                                      .value ⟨.transitionalAdjustmentComputedArt306_1_2, some true, none, none, none,
                                                              none, none, none, none, some cappedGain, []⟩
                                          | some false =>
                                              match f.newDeductibleEntitlementPctArt306 with
                                              | none => .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                                              | some newPct =>
                                                  if 100 < newPct then
                                                    .value (emptyArt305 .conflictingArt305_306Facts)
                                                  else
                                                    let targetDed : Rat := (eligibleVat : Rat) * mkRat (newPct : Int) 100
                                                    let entDelta : Rat := targetDed - (initDed : Rat)
                                                    if entDelta < 0 then
                                                      .value (emptyArt305 .conflictingArt305_306Facts)
                                                    else
                                                      let gainAdj : Rat := entDelta * mkRat (rv : Int) iv
                                                      .value ⟨.transitionalAdjustmentComputedArt306_1_2, some true, none, none, none,
                                                              none, none, none, none, some gainAdj, []⟩
                              | _, _, _, _ =>
                                  .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))
                        | none, some 0 =>
                            -- Fully amortized asset short-circuits to 0 even if initial asset value and event flags are omitted
                            .value ⟨.transitionalFullyAmortizedNoAdjustmentArt306, some true, none, none, none, none,
                                    none, none, none, some 0, []⟩
                        | _, _ =>
                            if f.transitionalEventQualifiesArt305_4 == some false ||
                               f.transitionalEventExemptedArt305_4d == some true then
                              .value ⟨.noAdjustmentArt306EventNotSubjectOrExempt, some true, none, none, none, none,
                                      none, none, none, some 0, []⟩
                            else
                              .value (emptyArt305 .missingArt305_306Evidence (art305And306MissingFacts f))

/-!
## 7. Universal Kernel-Verified Invariants & Statutory Boundary Proofs (`Arts. 297, 299, 301-306`)
-/

/-- **Universal `Art. 297(8)` Proven-Fraud Actual Refusal Theorem**:
    For any post-2015 purchase where tax authorities both proved VAT fraud knowledge beyond doubt
    and exercised their refusal power, `evalArt297DeductionScopeAndPreReg` always returns
    `refusedFraudProvenBeyondDoubtArt297_8` with `deductionRightAllowed = some false` and `taxAuthorityMayRefuseArt297_8 = some true`. -/
theorem art297_8_proven_fraud_actual_refusal_denies (f : DeductionScope297Facts)
    (hDate : ¬ f.operationDay < firstCoveredDay)
    (hFraud : f.fraudRefusalProvenBeyondDoubtArt297_8 = some true)
    (hRefused : f.taxAuthorityActuallyRefusedDeductionArt297_8 = some true) :
    evalArt297DeductionScopeAndPreReg f =
      .value ⟨.refusedFraudProvenBeyondDoubtArt297_8, some false, none, some true, []⟩ := by
  unfold evalArt297DeductionScopeAndPreReg
  simp [hDate, hFraud, hRefused]

/-- **`Art. 302(1)(c)` New-Vehicle Refund Cap Theorem (on `2026-06-15`)**:
    For any acquisition VAT `paid` and hypothetical ICS output VAT `hyp` on `2026-06-15` (same-day delivery),
    an unregistered taxable person's reimbursable VAT under `Art. 302(1)(c)` equals `min paid hyp`. -/
theorem art302_1c_new_vehicle_refund_capped_on_2026_06_15 (paid hyp : Nat) :
    evalArt302NonRegisteredAndCrossBorderRefund {
      operationDay := ymd 2026 6 15,
      route := .unregisteredNewVehicleIcsArt302_1c,
      registeredOrObligatedArt316InRo := some false,
      exemptNewVehicleIcsPerformedArt294_2 := some true,
      icsDeliveryDay := some (ymd 2026 6 15),
      vatPaidOnAcquisitionBani := some paid,
      hypotheticalOutputVatOnIcsBani := some hyp
    } = .value ⟨.eligibleForRefundArt302, some true, some ((if paid ≤ hyp then paid else hyp : Nat) : Rat), none, []⟩ := by
  have h1 : ¬ ymd 2026 6 15 < firstCoveredDay := by decide
  have h2 : ¬ ymd 2026 6 15 < ymd 2026 6 15 := by decide
  unfold evalArt302NonRegisteredAndCrossBorderRefund
  simp [h1, h2]

/-- **`Art. 303(9)` Merger 100% Balance Transfer Theorem (on `2026-06-15`)**:
    For any payable, unrequested negative, and pending refund amounts on `2026-06-15`,
    `evalArt303D300RegularizationReorganizationAndUnregisteredArt294` transfers all three components at `100%`. -/
theorem art303_9_merger_transfers_full_balances_on_2026_06_15 (pay unreq pend : Nat) :
    evalArt303D300RegularizationReorganizationAndUnregisteredArt294 {
      operationDay := ymd 2026 6 15,
      mode := .mergerBalanceTransferArt303_9,
      transferablePayableVatBani := some pay,
      transferableUnrequestedNegativeVatBani := some unreq,
      transferablePendingRefundClaimBani := some pend
    } = .value ⟨.mergerBalancesTransferred100PctArt303_9, none, none, none, none, none, none,
                some (pay : Rat), some (unreq : Rat), some (pend : Rat), none, []⟩ := by
  have h1 : ¬ ymd 2026 6 15 < firstCoveredDay := by decide
  unfold evalArt303D300RegularizationReorganizationAndUnregisteredArt294
  simp [h1]

/-- **`Art. 305(8)` Five-Year Non-Leased Asset Register Retention Theorem**:
    For any non-leased 5-year fixed tangible asset (`tangibleFixedAssetOther5YrArt305_2a`) with
    `originYearArt305_3 = origYr ≥ 2007`, `chargeabilityYear = exYr ≤ origYr`, and compliant register,
    the register retention window spans `exYr` through `origYr + 9` (`(origYr + 5 - 1) + 5`). -/
theorem art305_8_five_year_asset_register_retention (origYr exYr : Nat)
    (hAcc : 2007 ≤ origYr) (hEx : exYr ≤ origYr) :
    evalArt305And306CapitalAndTransitionalAdjustment {
      mode := .capitalGoodQualificationStartAndRegisterArt305_1To3_8,
      assetClass := some .tangibleFixedAssetOther5YrArt305_2a,
      isLeasedOrMadeAvailable := some false,
      originYearArt305_3 := some origYr,
      chargeabilityYear := some exYr,
      maintainsCapitalGoodsRegisterAndDocsArt305_8 := some true
    } = .value ⟨.capitalGoodQualifiedRegisterCompliantArt305, some true, some .ownerDirect,
                some 5, some origYr, some (origYr + 5 - 1), some exYr, some (origYr + 5 - 1 + 5),
                some false, none, []⟩ := by
  have hNotLt1 : ¬ origYr < 2007 := by omega
  have hNotLt2 : ¬ origYr < exYr := by omega
  unfold evalArt305And306CapitalAndTransitionalAdjustment
  simp [hNotLt1, hNotLt2]

/-- The filing flag cannot date an undated refund period. A supplier credit
    after a capped sale cannot reverse the full face value of that credit. -/
theorem art302_305_refund_year_and_capped_sale :
    (evalArt302NonRegisteredAndCrossBorderRefund {
        operationDay := ymd 2025 11 15, route := .roEstablishedClaimingInOtherEuMsArt302_2,
        establishedInRomania := some true, isVatTaxablePersonInPeriodHg73_15a := some true,
        onlyArt292ExemptOpsInPeriodHg73_15b := some false, appliedArt310SmallEnterpriseInPeriodHg73_15c := some false,
        performsDeductibleOperationsInRoHg73 := some true, claimStartMonth := some 9,
        claimEndMonth := some 12, claimedAmountEurCents := some 5000,
        filedWithinStatutoryDeadlineHg72_74 := some true
      } = .value ⟨.missingRefund302Evidence, none, none, none, [.inputFact "f_refund_period_year" []]⟩) ∧
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .capitalGoodSuccessiveEventsArt305_4To7,
        selfSupplyRulesApply := some false, adjustmentPeriodYears := some 5,
        adjustmentStartYear := some 2023, totalAssetVatBani := some 1000000,
        initiallyDeductedVatBani := some 0, cashVatAppliedArt297_2_3 := some false,
        events := some [
          { eventDay := ymd 2025 7 1, kind := .art287TaxableBaseAdjustmentArt305_4e_5e,
            art287VatDeltaBani := some (-500000) },
          { eventDay := ymd 2025 4 1, kind := .lumpSumPositiveTaxableSaleArt305_4c_5c,
            collectedVatOnTaxableSaleBani := some 35000 }]
      } = .value ⟨.supplierCorrectionNeedsAllocationArt305_4e, none, none, none, none, none,
                  none, none, none, none, []⟩) := by
  decide +kernel

/-- **Kernel-Verified Regression & Boundary Suite (`Arts. 297, 299, 301-306`)**:
    Verifies the exact 10 concrete boundary cases below in the Lean kernel:
    1. `Art. 297(6)` ordinary pre-reg consumed preparatory service (`HG pct. 67(4),(14)`) vs `Art. 297(7)(b)` protocol denial;
    2. `Art. 299(1)(c)` single-auth missing VAT/excise declaration denied & `Art. 301(2)` Saturday anniversary rollover to Monday `2026-03-23`;
    3. `Art. 301(2)+(3)` post-prescription corrective invoice denied when `HG pct. 71(3)` notice is false;
    4. `Art. 302(1)(b)` special-scheme non-EU claimant waived from fiscal rep & reciprocity (`HG pct. 74(5)`), and 4-month remainder EUR 100 eligible;
    5. `Art. 303(12)` `Art. 294(1)(k)` EU institutions denied vs `(l)` qualifying other international bodies allowed, and `Art. 303(8)` pre-notice day does not restore;
    6. `Art. 304(1)` positive `+100.25` error is permitted (`adjustmentRequired = false`, `adjustmentPermitted = true`);
    7. `Art. 305(4)-(7)` successive events: four sequences with an event in 2024 (SME entry and exit, an exempt sale with an
       `Art. 287` credit, same-day opposite transitions, duplicate cessation) are before coverage;
    8. Former `Art. 305(9)` `1,000 lei` threshold: its three events of 30 June and 1 July 2024 are before coverage;
    9. `Art. 305(3)(b)` constructed immovable starts in its reception year and `Art. 305(3)(d)` modernization starts in its
       first-use year (`2025`, not `2020`);
    10. `Art. 306(1)-(2)` transitional assets with an event of 15 March 2017 are before coverage. -/
theorem art297_306_statutory_boundaries_verified :
    let d2026 := ymd 2026 6 15
    -- 1a. Art. 297(6) ordinary pre-reg consumed preparatory service passes without remaining stock
    (evalArt297DeductionScopeAndPreReg {
        operationDay := d2026, intendedUse := .preRegistrationPurchaseArt297_6,
        fraudRefusalProvenBeyondDoubtArt297_8 := some false,
        isPassThroughAmountArt297_7a := some false,
        isAlcoholOrTobaccoArt297_7b := some false,
        subsequentlyRegisteredArt316 := some true,
        appliedSmallEnterpriseExemptionArt310BeforeReg := some false,
        preparatoryIntentConfirmedByObjectiveEvidenceHg67_4 := some true,
        goodsInStockOrCapitalAssetsOrUnusedServicesAtReg := some false,
        intendedForArt297_4OperationsAfterReg := some true,
        withinArt301_2PrescriptionPeriod := some true,
        alreadyClaimedOrRefundedUnderArt302 := some false
      } = .value ⟨.deductibleOrdinaryPreRegistrationArt297_6Hg67_14, some true, some false, some false, []⟩) ∧
    -- 1b. Art. 297(7)(b) alcohol for protocol/sponsorship is DENIED
    (evalArt297DeductionScopeAndPreReg {
        operationDay := d2026, intendedUse := .excludedFreeGoodsOrServicesArt270_8_271_5Art297_5,
        fraudRefusalProvenBeyondDoubtArt297_8 := some false,
        isPassThroughAmountArt297_7a := some false,
        isAlcoholOrTobaccoArt297_7b := some true,
        alcoholTobaccoException := some .protocolOrSponsorshipNotInArt297_7b,
        doesNotContraveneArt297_4 := some true
      } = .value ⟨.deniedAlcoholOrTobaccoArt297_7b, some false, none, some false, []⟩) ∧
    -- 2a. Art. 299(1)(c) simplified/single-auth without VAT/excise declaration is DENIED even if customs decl flag is true
    (evalArt299And301ExerciseAndFormalities {
        route := .importPaidVatArt299_1c,
        entitlementDay := ymd 2026 1 15, formalitiesMetDay := some (ymd 2026 1 15),
        returnFilingDay := ymd 2026 2 25, prescriptionEndDay := ymd 2031 12 31,
        taxpayerRegisteredArt316 := some true, substantiveEntitlementArt297To300 := some true,
        hasCustomsImportDeclarationOrActNamingImporter := some true,
        holdsSingleAuthOrNoCustomsDeclarationDuty := some true,
        hasImportVatExciseDeclaration := some false,
        hasImportVatPaymentProof := some true
      } = .value ⟨.deniedMissingRequiredArt299Documents, some false, some false, some false, none, some false, []⟩) ∧
    -- 2b. Art. 301(2) Saturday anniversary (2025-03-21 -> Sat 2026-03-21) rolls to Mon 2026-03-23 and PASSES
    (evalArt299And301ExerciseAndFormalities {
        route := .domesticStandardOrCashVatArt299_1a,
        entitlementDay := ymd 2025 3 21, formalitiesMetDay := some (ymd 2025 3 21),
        returnFilingDay := ymd 2026 3 23, prescriptionEndDay := ymd 2030 12 31,
        taxpayerRegisteredArt316 := some true, substantiveEntitlementArt297To300 := some true,
        hasArt319Invoice := some true, cashVatAppliesArt297_2_3 := some false,
        isCorrectiveInvoiceFromSupplierArt301_2 := some true,
        correctiveInvoiceReceivedDay := some (ymd 2025 3 21)
      } = .value ⟨.exercisableSamePeriodOrWithinPrescriptionArt301_1_2, some true, some false, some true, some (ymd 2026 3 23), some false, []⟩) ∧
    -- 3. Art. 301(2)+(3) post-prescription corrective invoice (2019 -> 2026) DENIED when HG 71(3) notice is false
    (evalArt299And301ExerciseAndFormalities {
        route := .domesticStandardOrCashVatArt299_1a,
        entitlementDay := ymd 2019 6 1, formalitiesMetDay := some (ymd 2026 2 1),
        returnFilingDay := d2026, prescriptionEndDay := ymd 2024 12 31,
        taxpayerRegisteredArt316 := some true, substantiveEntitlementArt297To300 := some true,
        hasArt319Invoice := some true, cashVatAppliesArt297_2_3 := some false,
        isCorrectiveInvoiceFromSupplierArt301_2 := some true,
        correctiveInvoiceReceivedDay := some (ymd 2026 2 1),
        hg71_3RegisteredMailNotificationAndCopiesSent := some false
      } = .value ⟨.deniedMissingOver3YearsHg71_3NotificationArt301_3, some true, some true, some false, some (ymd 2027 2 1), some false, []⟩) ∧
    -- 4. Art. 302(1)(b) non-EU Art. 314/315^2 special-scheme claimant with fiscalRep=false & 4-month remainder EUR 100 PASSES;
    --    premature Sep-Dec 2025 claim filed 2025-02-15 is DENIED; 10-year fraud bar is DENIED
    (evalArt302NonRegisteredAndCrossBorderRefund {
        operationDay := d2026, route := .nonEuEstablishedInRoArt302_1b,
        establishedInRomania := some false, establishedInOtherEuMs := some false,
        registeredOrObligatedArt316InRo := some false,
        hadDisqualifyingSuppliesInRoHg72_1c_74_1b := some false,
        claimContainsExcludedVatHg72_2_74_2 := some false,
        claimedPurchasesUsedForQualifyingDeductibleOpsHg72_3_74_3 := some true,
        subjectToTenYearFraudRefundBarHg74_16 := some false,
        usesSpecialSchemeArt314Or315_2 := some true,
        reciprocityExistsForThirdCountry := some false,
        fiscalRepresentativeAppointedInRoHg74 := some false,
        refundPeriodYear := some 2025, claimDurationMonths := some 4, isRemainderOfCalendarYear := some true,
        claimedAmountEurCents := some 10000, filedWithinStatutoryDeadlineHg72_74 := some true
      } = .value ⟨.eligibleForRefundArt302, some true, none, none, []⟩) ∧
    (evalArt302NonRegisteredAndCrossBorderRefund {
        operationDay := ymd 2025 2 15, route := .euEstablishedInRoArt302_1a,
        establishedInRomania := some false, establishedInOtherEuMs := some true,
        registeredOrObligatedArt316InRo := some false,
        hadDisqualifyingSuppliesInRoHg72_1c_74_1b := some false,
        claimContainsExcludedVatHg72_2_74_2 := some false,
        hasDeductionRightInHomeMsHg72_5 := some true,
        claimedPurchasesUsedForQualifyingDeductibleOpsHg72_3_74_3 := some true,
        refundPeriodYear := some 2025, claimStartMonth := some 9, claimEndMonth := some 12,
        claimedAmountEurCents := some 5000
      } = .value ⟨.ineligiblePrematureOrFutureRefundPeriodHg72_74, some false, none, none, []⟩) ∧
    -- 5a. Art. 303(12) EU institutions (letter k) DENIED
    (evalArt303D300RegularizationReorganizationAndUnregisteredArt294 {
        operationDay := d2026, mode := .unregisteredArt294ExemptRefundArt303_12,
        taxpayerRegisteredArt316 := some false,
        art294ExemptLetter := some .letterK_EuInstitutionsNotInArt303_12
      } = .value (emptyArt303 .unregisteredArt294RefundIneligibleArt303_12)) ∧
    -- 5b. Art. 303(8) evaluated day 2026-03-19 BEFORE 2026-03-20 notice does NOT restore 5,500 lei
    (evalArt303D300RegularizationReorganizationAndUnregisteredArt294 {
        operationDay := ymd 2026 3 19, mode := .refundWaiverNotificationArt303_8,
        taxpayerRegisteredArt316 := some true,
        waiverNotificationDay := some (ymd 2026 3 20),
        refundOrInspectionDecisionCommunicated := some false,
        waivedRequestedNegativeBani := some 550000
      } = .value ⟨.waiverNotYetNotifiedOnEvaluatedDayArt303_8, none, none, none, none,
                  some 0, none, none, none, none, some 550000, []⟩) ∧
    -- 6. Art. 304(1) positive error (+100.25 lei) is PERMITTED; year-end definitive pro-rata refers to Art. 300
    (evalArt304NonCapitalAdjustment {
        eventDay := d2026, selfSupplyRulesApply := some false, isCapitalGoodArt305 := some false,
        cause := .initialDeductionErrorArt304_1a,
        initiallyDeductedVatBani := some 100000, revisedAllowableVatBani := some 110025
      } = .value ⟨.optionalPositiveAdjustmentInTaxpayerFavorArt304_1, some false, some true, some 10025, []⟩) ∧
    (evalArt304NonCapitalAdjustment {
        eventDay := ymd 2025 12 31, selfSupplyRulesApply := some false, isCapitalGoodArt305 := some false,
        cause := .postFilingElementChangeOrArt287Art304_1b,
        isAnnualProRataRegularizationHg78_5b := some true,
        initiallyDeductedVatBani := some 100000, revisedAllowableVatBani := some 110000
      } = .value ⟨.governedByArt300AnnualProRataRegularization, none, none, none, []⟩) ∧
    -- 7a. Art. 305(4)-(7) successive events: a sequence with an event before 2025 is before coverage, whether it is
    --     SME entry and exit, an Art. 287 credit with a 2025 exempt sale, or same-day opposite transitions
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .capitalGoodSuccessiveEventsArt305_4To7,
        selfSupplyRulesApply := some false, adjustmentPeriodYears := some 5,
        adjustmentStartYear := some 2023, totalAssetVatBani := some 1000000,
        initiallyDeductedVatBani := some 1000000, cashVatAppliedArt297_2_3 := some false,
        events := some [
          { eventDay := ymd 2024 7 15, kind := .lumpSumNegativeSmallEnterpriseEntryArt305_5a },
          { eventDay := ymd 2025 6 1, kind := .lumpSumPositiveSmallEnterpriseExitArt305_5c }
        ]
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .capitalGoodSuccessiveEventsArt305_4To7,
        selfSupplyRulesApply := some false, adjustmentPeriodYears := some 5,
        adjustmentStartYear := some 2023, totalAssetVatBani := some 1000000,
        initiallyDeductedVatBani := some 1000000, cashVatAppliedArt297_2_3 := some false,
        events := some [
          { eventDay := ymd 2025 3 19, kind := .lumpSumNegativeExemptSaleArt305_5a },
          { eventDay := ymd 2024 12 1, kind := .art287TaxableBaseAdjustmentArt305_4e_5e, art287VatDeltaBani := some (-500000) }
        ]
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .capitalGoodSuccessiveEventsArt305_4To7,
        selfSupplyRulesApply := some false, adjustmentPeriodYears := some 5,
        adjustmentStartYear := some 2023, totalAssetVatBani := some 1000000,
        initiallyDeductedVatBani := some 1000000, cashVatAppliedArt297_2_3 := some false,
        events := some [
          { eventDay := ymd 2024 9 1, kind := .lumpSumNegativeSmallEnterpriseEntryArt305_5a },
          { eventDay := ymd 2024 9 1, kind := .lumpSumPositiveSmallEnterpriseExitArt305_5c }
        ]
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    -- 7b. Art. 305(4)-(7) duplicate cessation with a first cessation in 2024 is before coverage
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .capitalGoodSuccessiveEventsArt305_4To7,
        selfSupplyRulesApply := some false, adjustmentPeriodYears := some 5,
        adjustmentStartYear := some 2023, totalAssetVatBani := some 1000000,
        initiallyDeductedVatBani := some 1000000, cashVatAppliedArt297_2_3 := some false,
        events := some [
          { eventDay := ymd 2024 7 15, kind := .cessationOfExistenceNegativeArt305_4d_5d },
          { eventDay := ymd 2025 6 1, kind := .cessationOfExistenceNegativeArt305_4d_5d }
        ]
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    -- 8. Former Art. 305(9) 1,000 lei floor: its 2024 events are before coverage
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .capitalGoodSuccessiveEventsArt305_4To7,
        selfSupplyRulesApply := some false, adjustmentPeriodYears := some 5,
        adjustmentStartYear := some 2023, totalAssetVatBani := some 400000,
        initiallyDeductedVatBani := some 400000, cashVatAppliedArt297_2_3 := some false,
        events := some [{ eventDay := ymd 2024 6 30, kind := .annualNegativeUseChangeArt305_4a_5a, affectedSharePct := some 100 }]
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .capitalGoodSuccessiveEventsArt305_4To7,
        selfSupplyRulesApply := some false, adjustmentPeriodYears := some 5,
        adjustmentStartYear := some 2023, totalAssetVatBani := some 400000,
        initiallyDeductedVatBani := some 400000, cashVatAppliedArt297_2_3 := some false,
        events := some [{ eventDay := ymd 2024 7 1, kind := .annualNegativeUseChangeArt305_4a_5a, affectedSharePct := some 100 }]
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .capitalGoodSuccessiveEventsArt305_4To7,
        selfSupplyRulesApply := some false, adjustmentPeriodYears := some 5,
        adjustmentStartYear := some 2023, totalAssetVatBani := some 500000,
        initiallyDeductedVatBani := some 500000, cashVatAppliedArt297_2_3 := some false,
        events := some [{ eventDay := ymd 2024 6 30, kind := .annualNegativeUseChangeArt305_4a_5a, affectedSharePct := some 100 }]
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    -- 9. Art. 305(3)(b) constructed immovable starts in reception year (2020-2039, retain through 2044),
    --    while Art. 305(3)(d) modernization starts in first-use year (2025-2044, retain through 2049)
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .capitalGoodQualificationStartAndRegisterArt305_1To3_8,
        assetClass := some .immovableConstructed20YrArt305_2b_3b,
        isLeasedOrMadeAvailable := some false,
        originYearArt305_3 := some 2020, firstUseOrChargeableEventYear := some 2025,
        chargeabilityYear := some 2020, maintainsCapitalGoodsRegisterAndDocsArt305_8 := some true
      } = .value ⟨.capitalGoodQualifiedRegisterCompliantArt305, some true, some .ownerDirect,
                  some 20, some 2020, some 2039, some 2020, some 2044, some false, none, []⟩) ∧
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .capitalGoodQualificationStartAndRegisterArt305_1To3_8,
        assetClass := some .immovableModernization20YrArt305_1a_2b_3d,
        isLeasedOrMadeAvailable := some false, modernizationByLessee := some false,
        modernizationValueBani := some 25000000, postModernizationTotalValueBani := some 100000000,
        originYearArt305_3 := some 2020, firstUseOrChargeableEventYear := some 2025,
        chargeabilityYear := some 2025, maintainsCapitalGoodsRegisterAndDocsArt305_8 := some true
      } = .value ⟨.capitalGoodQualifiedRegisterCompliantArt305, some true, some .ownerDirect,
                  some 20, some 2025, some 2044, some 2025, some 2049, some false, none, []⟩) ∧
    -- 10. Art. 306(1)-(2) partial gain, full gain and consumed value, each with an event of 2017, are before coverage
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .transitionalUnamortizedAssetArt306_1_2,
        transitionalAcquisitionDay := some (ymd 2015 12 31),
        transitionalEventDay := some (ymd 2017 3 15),
        isLeasedOrMadeAvailable := some false, normalTaxUsefulLifeUnder5Years := some true,
        transitionalEventQualifiesArt305_4 := some true, transitionalEventExemptedArt305_4d := some false,
        transitionalEventIsTaxableSale := some false,
        cashVatAppliedArt297_2_3 := some false,
        initialAssetValueBani := some 1000000, remainingUnamortizedValueBani := some 500000,
        totalAssetVatBani := some 240000, initiallyDeductedVatBani := some 60000,
        adjustmentIsInStateFavor := some false, newDeductibleEntitlementPctArt306 := some 50
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .transitionalUnamortizedAssetArt306_1_2,
        transitionalAcquisitionDay := some (ymd 2015 12 31),
        transitionalEventDay := some (ymd 2017 3 15),
        isLeasedOrMadeAvailable := some false, normalTaxUsefulLifeUnder5Years := some true,
        transitionalEventQualifiesArt305_4 := some true, transitionalEventExemptedArt305_4d := some false,
        transitionalEventIsTaxableSale := some false,
        cashVatAppliedArt297_2_3 := some false,
        initialAssetValueBani := some 1000000, remainingUnamortizedValueBani := some 500000,
        totalAssetVatBani := some 240000, initiallyDeductedVatBani := some 0,
        adjustmentIsInStateFavor := some false, newDeductibleEntitlementPctArt306 := some 100
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt305And306CapitalAndTransitionalAdjustment {
        mode := .transitionalUnamortizedAssetArt306_1_2,
        transitionalAcquisitionDay := some (ymd 2015 12 31),
        transitionalEventDay := some (ymd 2017 3 15),
        isLeasedOrMadeAvailable := some false, normalTaxUsefulLifeUnder5Years := some true,
        initialAssetValueBani := some 1000000, remainingUnamortizedValueBani := some 0
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) := by
  decide +kernel

example :
    (match evalArt297DeductionScopeAndPreReg {
      operationDay := ymd 2026 6 15, intendedUse := .taxableOperationsArt297_4a,
      fraudRefusalProvenBeyondDoubtArt297_8 := some true
    } with
    | .value r => r.missingFacts == [.inputFact "f_tax_authority_actually_refused_deduction_art297_8" []]
    | _ => false) = true := by
  decide +kernel

example :
    (match evalArt305And306CapitalAndTransitionalAdjustment {
      mode := .capitalGoodSuccessiveEventsArt305_4To7,
      selfSupplyRulesApply := some false, adjustmentPeriodYears := some 5,
      adjustmentStartYear := some 2025, totalAssetVatBani := some 500000,
      initiallyDeductedVatBani := some 500000, cashVatAppliedArt297_2_3 := some false,
      events := some [
        { eventDay := ymd 2025 6 1, kind := .nonEconomicUseArt298CappedVehicleExempt },
        { eventDay := ymd 2026 6 1, kind := .annualNegativeUseChangeArt305_4a_5a }
      ]
    } with
    | .value r => r.missingFacts == [.inputFact "f_events_affected_share_pct" [1]]
    | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art297_306
