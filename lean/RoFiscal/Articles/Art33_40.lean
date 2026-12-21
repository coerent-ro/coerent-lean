-- ABOUTME: Level 2 Gold formalization of Fiscal Code Arts. 33, 34, 35, 36, 37, 38, 39 & 40 (Title II Cross-Border Reorganizations, Partnerships, Foreign/PE CIT, Double Taxation Relief & External Losses).
-- ABOUTME: Covers EU mergers/divisions/asset transfers/share exchanges/SE-SCE moves, domestic & foreign associations, European-law & POEM assimilation, single/multi-PE CIT & VAT fixed-establishment designation, Art. 38 direct source CIT, Art. 39 DTT/EU-EEA credit & exemption, and Art. 40 per-PE source loss ring-fencing.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Profit

namespace RoFiscal.Articles.Art33_40

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (37 Active Title II Statutory Nodes in `T02`)

Pins all 37 active statutory nodes across Fiscal Code Arts. 33(1)-(13), 34(1)-(3), 35,
36(1)-(5), 37(1)-(5), 38(1)-(2), 39(1)-(7), and 40 against `RoFiscal.Generated.CF.T02.tree`
using their exact `normalize_v1` SHA-256 digests from the 10 Dec 2026 Fiscal Code snapshot.
-/

/-- All 37 active Title II (`T02`) statutory nodes pinned for Arts. 33–40. -/
def art33_40_cites : List Cite := [
  { art := 3300, para :=  100, textSha := 112363258689677440772963828558360784871391165631387352688461878413191092340122 }, -- Art. 33(1)
  { art := 3300, para :=  200, textSha := 57127825267682748953743749210269352042033130732032119943755501433306222675759 }, -- Art. 33(2)
  { art := 3300, para :=  300, textSha := 96735362244767460925098626992686504404513950789121547679467583208328361266058 }, -- Art. 33(3)
  { art := 3300, para :=  400, textSha := 91560236244545285932920670099738709567783193149191968766298624129799645131640 }, -- Art. 33(4)
  { art := 3300, para :=  500, textSha := 87488389201762264831973513645989135233722822368028890358570895507816711525113 }, -- Art. 33(5)
  { art := 3300, para :=  600, textSha := 55525475613086929933784949233095332796065584061224404858808839133105901304708 }, -- Art. 33(6)
  { art := 3300, para :=  700, textSha := 58189713147094103674648029014603668268865455373091991756642456078930821114211 }, -- Art. 33(7)
  { art := 3300, para :=  800, textSha := 160061160417365947004032428573806147873288868043198921790357643762958548554 }, -- Art. 33(8)
  { art := 3300, para :=  900, textSha := 65882972104189738696251510870957931811385858860065641036805417212276582395397 }, -- Art. 33(9)
  { art := 3300, para := 1000, textSha := 66418263360000989508852497974236241919031483053455016391732728600609747462689 }, -- Art. 33(10)
  { art := 3300, para := 1100, textSha := 25886034742185942935780744646736569726041069845041467949280337533824097410513 }, -- Art. 33(11)
  { art := 3300, para := 1200, textSha := 68841699119072519731147916789198745764613994401725635166498548664369803335904 }, -- Art. 33(12)
  { art := 3300, para := 1300, textSha := 11481991413738166326315680122363599747524370902243605858846986665814757453313 }, -- Art. 33(13)
  { art := 3400, para :=  100, textSha := 46433369423483575467956556432781842991193509883080317449520871739757169609348 }, -- Art. 34(1)
  { art := 3400, para :=  200, textSha := 56501060360742333841630302186186288023875465182503347677640087363893166422925 }, -- Art. 34(2)
  { art := 3400, para :=  300, textSha := 14650044986620156913593973784265727147670685694641661908338299578320639433984 }, -- Art. 34(3)
  { art := 3500, para :=    0, textSha := 38937373173938777260368954006340735802026866312094911642352274041981651244644 }, -- Art. 35
  { art := 3600, para :=  100, textSha := 65183001063981249922435736530676783721168214750694481520045708698812879831920 }, -- Art. 36(1)
  { art := 3600, para :=  200, textSha := 48858513111084903772632359673598151201217572969938895174247502283684122020074 }, -- Art. 36(2)
  { art := 3600, para :=  300, textSha := 95294567139893966531304905270844279789945478489425760152417241354181153946872 }, -- Art. 36(3)
  { art := 3600, para :=  400, textSha := 77960871199658190755334030256452062169257149749782199826022391135578653728714 }, -- Art. 36(4)
  { art := 3600, para :=  500, textSha := 59905069940891955632694220572382268262481127328369547359788904104611815612179 }, -- Art. 36(5)
  { art := 3700, para :=  100, textSha := 23835077113284488534087359448957593789099729098233932444141440118578494124304 }, -- Art. 37(1)
  { art := 3700, para :=  200, textSha := 80413785677520991440443354887514238485248796277842310547708184237347261510137 }, -- Art. 37(2)
  { art := 3700, para :=  300, textSha := 86672700845506131516925905885500342042361539641256557603525959727432662221389 }, -- Art. 37(3)
  { art := 3700, para :=  400, textSha := 91415002388559334864116879119932163031468138708784978389462903199161671848009 }, -- Art. 37(4)
  { art := 3700, para :=  500, textSha := 97738503217835031691264751822525073010220276799104323035753214036418634386553 }, -- Art. 37(5)
  { art := 3800, para :=  100, textSha := 57639351863476265546735937688356801895937879622792703845803081614207595712736 }, -- Art. 38(1)
  { art := 3800, para :=  200, textSha := 82274917728173112652046861701079884734029851040285015468770047977539063779426 }, -- Art. 38(2)
  { art := 3900, para :=  100, textSha := 82287893624659009027812638249785377249737541313697903486064666253705889394005 }, -- Art. 39(1)
  { art := 3900, para :=  200, textSha := 73459613294910535596151819212241363744012644486020850276777073129814367467229 }, -- Art. 39(2)
  { art := 3900, para :=  300, textSha := 65437379127715708394112397732547467830181369796228198943387947846662241414741 }, -- Art. 39(3)
  { art := 3900, para :=  400, textSha := 48439618447169244676531366916994853305736309741687376345965882047500521284541 }, -- Art. 39(4)
  { art := 3900, para :=  500, textSha := 53071241134030914819513050964293616388696549204098764414382564934471680761811 }, -- Art. 39(5)
  { art := 3900, para :=  600, textSha := 56198699766359393867234308283227559454664437325383839158698701054899008635685 }, -- Art. 39(6)
  { art := 3900, para :=  700, textSha := 103064755247077236733500914710709818208726257813947136674910397341618910986983 }, -- Art. 39(7)
  { art := 4000, para :=    0, textSha := 77308064412334756196476716759079641674944468096212309107067867364615372056766 }  -- Art. 40
]

/-- Check that a pinned `Cite` exists, is active, and matches its SHA-256 digest in `T02.tree`. -/
def citeMatchesT02 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T02.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Kernel proof that all 37 Arts. 33–40 citations match the pinned 10 Dec 2026 Title II corpus tree. -/
theorem art33_40_cites_verified :
    art33_40_cites.length = 37 ∧
    art33_40_cites.all citeMatchesT02 = true := by
  decide +kernel

/-- Kernel-checked single-bit mutation detector across all 37 pinned Arts. 33–40 digests. -/
theorem art33_40_cites_mutation_detected :
    art33_40_cites.all (fun c => !citeMatchesT02 { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Shared Arithmetic & Calendar Helpers
-/

private def citRate16 : Rat := 16 / 100

private def cit16 (base : Rat) : Rat :=
  RatUtil.clampNonneg base * citRate16

private def adjustWorkingDayBounded (nominal : Day) : Option Day :=
  if nominal < RoFiscal.Procedure.CpfBridge.holidayTableMinDay ||
      nominal > RoFiscal.Procedure.CpfBridge.holidayTableMaxDay then
    none
  else
    some (RoFiscal.Procedure.CpfBridge.nextWorkingDay nominal RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan)

private def annualD101DueNextYear (fiscalYear : Nat) : Day × Option Day :=
  let m : Nat := if fiscalYear ≥ 2021 then 6 else 3
  let d : Day := ymd (Int.ofNat (fiscalYear + 1)) m 25
  (d, adjustWorkingDayBounded d)

private def sumRats (xs : List Rat) : Rat :=
  xs.foldl (· + ·) 0

/-!
## 3. Article 33 — Cross-Border EU Reorganizations (`Art. 33(1)-(10), (12)-(13)`)

Models all five cross-border reorganization forms (merger, total division, partial division,
transfer of assets, share exchange), enforcing:
- `Art. 33(1)(a)` & `(2) pct. 12`: >= 2 EU Member States including Romania, Annex 3 legal form,
  EU tax residence without third-country DTT tie-breaker outside EU, Annex 4 CIT without option/exemption.
- `Art. 33(2) pct. 1–6, 11`: transaction-specific dissolution / proportionality / independent branch /
  retained branch / majority voting control / cash boot ceiling (`<= 10%` nominal/accounting value;
  `0` cash boot for transfer of assets).
- `Art. 33(3)-(4)`: neutrality for `marketValue - taxValue` ONLY IF beneficiary computes BOTH
  depreciation AND gains/losses under the transferor's pre-reorganization rules.
- `Art. 33(5)`: previously deducted transferor provisions/reserves NOT originating from foreign PEs
  taken over by beneficiary's Romanian PE under the same deduction conditions.
- `Art. 33(6)`: transferor fiscal losses recovered by beneficiary's Romanian PE (proportional on
  divisions and transfers of assets per Art. 31(2) and HG 1/2016 Titlul II pct. 33(2)-(3)).
- `Art. 33(7)`: cancellation gain on beneficiary's holding in transferor exempt ONLY if holding `> 10%`
  strictly. Art. 33(4) conditions only the asset gain relief in (3).
- `Art. 33(8)`: shareholder-level neutrality under Title II/IV:
  - `(a)+(c)` merger / total division / share exchange: `receivedBasis ≤ priorBasis`;
  - `(b)+(d)` partial division: `receivedBasis + retainedBasis ≤ priorBasis`;
  - `(e)` subsequent disposal gain remains taxable under Title II / Title IV.
- `Art. 33(9)`: full extension of `Art. 33(3)-(8)` to transfers of assets.
- `Art. 33(10)`: taxing right over a transferred foreign EU PE of a Romanian transferor belongs
  to the beneficiary's EU Member State.
- `Art. 33(12)`: exclusion for legally established fraud/evasion OR lost employee board representation
  without equivalent EU rules.
- `Art. 33(13)`: legislative transposition confirmation of Council Directive 2009/133/EC.
-/

/-- Cross-border EU reorganization operation type (`Art. 33(1)(a), (2)`). -/
inductive Art33OperationKind where
  | mergerAbsorptionOrNewCo
  | mergerIntoParent100Pct
  | totalDivision
  | partialDivision
  | transferOfAssets
  | shareExchange
deriving DecidableEq, Repr

/-- Typed status for `Art. 33(1)-(10), (12)-(13)` evaluation. -/
inductive Art33ReorganizationStatus where
  | neutralQualified
  | excludedFraudOrEvasionArt33_12a
  | excludedEmployeeRepresentationArt33_12b
  | ineligibleNonEuOrCompanyCriteriaArt33_1_2
  | ineligibleOperationConditionsOrCashBootArt33_2
  | ineligibleContinuityRulesArt33_4
  | ineligibleShareholderBasisCeilingArt33_8
  | needsEvidenceFraudOrEmployeeRepresentation
  | needsEvidenceContinuityRulesArt33_4
  | needsEvidenceCompanyOrOperationConditions
  | needsEvidenceReservesOrForeignPermanentEstablishment
  | invalidInputs
deriving DecidableEq, Repr

/-- Input facts for cross-border EU reorganizations (`Art. 33(1)-(10), (12)-(13)`). -/
structure Art33CrossBorderReorganizationFacts where
  operationKind : Art33OperationKind
  involvesRomaniaAndOtherEuMemberState : Option Bool
  allCompaniesMeetAnnex3ResidenceAndAnnex4Cit : Option Bool
  dissolutionWithoutLiquidationSatisfied : Option Bool
  proportionalShareIssuanceSatisfied : Option Bool
  transfersIndependentBranchOfActivity : Option Bool
  retainsAtLeastOneBranchInTransferor : Option Bool
  integratedIntoTransferorStatePermanentEstablishment : Option Bool
  acquirerObtainsOrIncreasesMajorityControl : Option Bool
  cashBootLei : Rat
  issuedSharesNominalOrAccountingValueLei : Rat
  beneficiaryContinuesTransferorDepreciationRules : Option Bool
  beneficiaryContinuesTransferorGainLossRules : Option Bool
  transferredAssetsMarketValueLei : Rat
  transferredAssetsTaxValueLei : Rat
  priorDeductedReservesTotalLei : Rat
  priorDeductedReservesFromForeignPesLei : Rat
  reservesTakenOverUnderSameConditionsByRoPermanentEstablishment : Option Bool
  transferorRomanianFiscalLossLei : Rat
  transferredAssetRatioPct : Rat
  beneficiaryHoldingInTransferorPct : Rat
  shareholderPriorTaxBasisLei : Rat
  shareholderReceivedSharesTaxBasisLei : Rat
  shareholderRetainedCedentSharesTaxBasisLei : Rat
  includesTransferredForeignEuPermanentEstablishment : Bool
  beneficiaryEuMemberStateId : Option Nat
  legallyEstablishedFraudOrTaxEvasion : Option Bool
  losesEmployeeBoardRepresentation : Option Bool
  equivalentEuEmployeeRepRulesApply : Option Bool
  transfersEntireActivity : Option Bool := none
deriving DecidableEq, Repr

/-- Structured result for cross-border EU reorganizations (`Art. 33(1)-(10), (12)-(13)`). -/
structure Art33CrossBorderReorganizationResult where
  status : Art33ReorganizationStatus
  isTaxNeutral : Option Bool
  immediateTaxableCapitalGainLei : Option Rat
  roPermanentEstablishmentTakeoverEligibleReservesLei : Option Rat
  excludedForeignPermanentEstablishmentReservesLei : Option Rat
  roPermanentEstablishmentRecoverableFiscalLossLei : Option Rat
  transferorRetainedFiscalLossLei : Option Rat
  cancellationGainExemptArt33_7 : Option Bool
  shareholderExchangeNeutralArt33_8 : Option Bool
  subsequentShareDisposalTaxableArt33_8e : Option Bool
  foreignEuPermanentEstablishmentTaxedByBeneficiaryMemberStateArt33_10 : Option Bool
  taxingMemberStateIdArt33_10 : Option Nat := none
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art33MkPending (st : Art33ReorganizationStatus) (hasForeignPermanentEstablishment : Bool)
    (missing : List FactKey := []) : Art33CrossBorderReorganizationResult :=
  { status := st
    isTaxNeutral := none
    immediateTaxableCapitalGainLei := none
    roPermanentEstablishmentTakeoverEligibleReservesLei := none
    excludedForeignPermanentEstablishmentReservesLei := none
    roPermanentEstablishmentRecoverableFiscalLossLei := none
    transferorRetainedFiscalLossLei := none
    cancellationGainExemptArt33_7 := none
    shareholderExchangeNeutralArt33_8 := none
    subsequentShareDisposalTaxableArt33_8e := none
    foreignEuPermanentEstablishmentTaxedByBeneficiaryMemberStateArt33_10 := if hasForeignPermanentEstablishment then none else some false
    missingFacts := missing }

private def art33MkNonNeutral (st : Art33ReorganizationStatus) (inp : Art33CrossBorderReorganizationFacts) : Art33CrossBorderReorganizationResult :=
  let gain := match inp.operationKind with
    | .shareExchange => none
    | _ => some (RatUtil.clampNonneg (inp.transferredAssetsMarketValueLei - inp.transferredAssetsTaxValueLei))
  let retainedNonNeutral : Rat := match inp.operationKind with
    | .mergerAbsorptionOrNewCo | .mergerIntoParent100Pct | .totalDivision => 0
    | _ => inp.transferorRomanianFiscalLossLei
  let noAllotment := inp.operationKind == .transferOfAssets || inp.operationKind == .mergerIntoParent100Pct
  { status := st
    isTaxNeutral := some false
    immediateTaxableCapitalGainLei := gain
    roPermanentEstablishmentTakeoverEligibleReservesLei := some 0
    excludedForeignPermanentEstablishmentReservesLei := some inp.priorDeductedReservesFromForeignPesLei
    roPermanentEstablishmentRecoverableFiscalLossLei := some 0
    transferorRetainedFiscalLossLei := some retainedNonNeutral
    cancellationGainExemptArt33_7 := some false
    shareholderExchangeNeutralArt33_8 := if noAllotment then none else some false
    subsequentShareDisposalTaxableArt33_8e := if noAllotment then none else some true
    foreignEuPermanentEstablishmentTaxedByBeneficiaryMemberStateArt33_10 := some false }

/-- Evaluate cross-border EU reorganization neutrality, Art. 33(4) depreciation/gain-loss continuity,
    Art. 33(5) domestic vs foreign-PE reserve takeover, Art. 33(6) Romanian PE loss succession,
    Art. 33(7) >10% cancellation exemption, Art. 33(8) shareholder basis ceiling, Art. 33(9) asset
    transfer extension, Art. 33(10) foreign EU PE taxing right, and Art. 33(12) exclusions. -/
def evalArt33CrossBorderReorganization (inp : Art33CrossBorderReorganizationFacts) : Art33CrossBorderReorganizationResult :=
  if inp.cashBootLei < 0 || inp.issuedSharesNominalOrAccountingValueLei < 0 ||
      inp.transferredAssetsMarketValueLei < 0 || inp.transferredAssetsTaxValueLei < 0 ||
      inp.priorDeductedReservesTotalLei < 0 || inp.priorDeductedReservesFromForeignPesLei < 0 ||
      inp.priorDeductedReservesFromForeignPesLei > inp.priorDeductedReservesTotalLei ||
      inp.transferorRomanianFiscalLossLei < 0 ||
      inp.transferredAssetRatioPct < 0 || inp.transferredAssetRatioPct > 100 ||
      inp.beneficiaryHoldingInTransferorPct < 0 || inp.beneficiaryHoldingInTransferorPct > 100 ||
      inp.shareholderPriorTaxBasisLei < 0 || inp.shareholderReceivedSharesTaxBasisLei < 0 ||
      inp.shareholderRetainedCedentSharesTaxBasisLei < 0 then
    art33MkPending .invalidInputs inp.includesTransferredForeignEuPermanentEstablishment
  else
    -- Decisive disqualifiers FIRST before any `needsEvidence*` prompt:
    let cashLimitOk : Bool := match inp.operationKind with
      | .mergerIntoParent100Pct =>
          inp.cashBootLei == 0 && inp.issuedSharesNominalOrAccountingValueLei == 0 &&
            inp.beneficiaryHoldingInTransferorPct == 100
      | .transferOfAssets =>
          inp.cashBootLei == 0 && decide (inp.issuedSharesNominalOrAccountingValueLei > 0)
      | _ =>
          decide (inp.issuedSharesNominalOrAccountingValueLei > 0) &&
            decide (inp.cashBootLei * 10 ≤ inp.issuedSharesNominalOrAccountingValueLei)
    -- The ratio refers to this beneficiary. A total division has multiple recipients.
    let structureOk : Bool := match inp.operationKind with
      | .mergerAbsorptionOrNewCo | .mergerIntoParent100Pct => inp.transferredAssetRatioPct == 100
      | .totalDivision => inp.transferredAssetRatioPct > 0 && inp.transferredAssetRatioPct < 100
      | .partialDivision => inp.dissolutionWithoutLiquidationSatisfied != some true &&
          inp.transferredAssetRatioPct > 0 && inp.transferredAssetRatioPct < 100
      | .transferOfAssets =>
          inp.dissolutionWithoutLiquidationSatisfied != some true && inp.transferredAssetRatioPct > 0 &&
            (inp.transfersEntireActivity != some true || inp.transferredAssetRatioPct == 100)
      | .shareExchange => true
    let opCheck : Option Bool := match inp.operationKind with
      | .mergerAbsorptionOrNewCo | .mergerIntoParent100Pct =>
          match inp.dissolutionWithoutLiquidationSatisfied, inp.integratedIntoTransferorStatePermanentEstablishment with
          | some false, _ | _, some false => some false
          | some true, some true => some true
          | _, _ => none
      | .totalDivision =>
          match inp.dissolutionWithoutLiquidationSatisfied, inp.proportionalShareIssuanceSatisfied,
              inp.integratedIntoTransferorStatePermanentEstablishment with
          | some false, _, _ | _, some false, _ | _, _, some false => some false
          | some true, some true, some true => some true
          | _, _, _ => none
      | .partialDivision =>
          match inp.transfersIndependentBranchOfActivity, inp.retainsAtLeastOneBranchInTransferor,
              inp.proportionalShareIssuanceSatisfied, inp.integratedIntoTransferorStatePermanentEstablishment with
          | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some false => some false
          | some true, some true, some true, some true => some true
          | _, _, _, _ => none
      | .transferOfAssets =>
          let business := if inp.transfersEntireActivity == some true then some true
            else if inp.transfersIndependentBranchOfActivity == some false &&
                inp.transferredAssetRatioPct == 100 && inp.transfersEntireActivity.isNone then none
            else inp.transfersIndependentBranchOfActivity
          match business, inp.integratedIntoTransferorStatePermanentEstablishment with
          | some false, _ | _, some false => some false
          | some true, some true => some true
          | _, _ => none
      | .shareExchange =>
          inp.acquirerObtainsOrIncreasesMajorityControl
    let continuityOk : Option Bool := match inp.operationKind with
      | .shareExchange => some true
      | _ =>
          match inp.beneficiaryContinuesTransferorDepreciationRules,
              inp.beneficiaryContinuesTransferorGainLossRules with
          | some false, _ | _, some false => some false
          | some true, some true => some true
          | _, _ => none
    let shareholderNeutral? : Option Bool := match inp.operationKind with
      | .transferOfAssets | .mergerIntoParent100Pct => none
      | .partialDivision =>
          some (decide (inp.shareholderReceivedSharesTaxBasisLei +
            inp.shareholderRetainedCedentSharesTaxBasisLei ≤ inp.shareholderPriorTaxBasisLei))
      | _ =>
          some (decide (inp.shareholderReceivedSharesTaxBasisLei ≤ inp.shareholderPriorTaxBasisLei))
    if inp.legallyEstablishedFraudOrTaxEvasion == some true then
      art33MkNonNeutral .excludedFraudOrEvasionArt33_12a inp
    else if inp.losesEmployeeBoardRepresentation == some true &&
        inp.equivalentEuEmployeeRepRulesApply == some false then
      art33MkNonNeutral .excludedEmployeeRepresentationArt33_12b inp
    else if inp.involvesRomaniaAndOtherEuMemberState == some false ||
        inp.allCompaniesMeetAnnex3ResidenceAndAnnex4Cit == some false then
      art33MkNonNeutral .ineligibleNonEuOrCompanyCriteriaArt33_1_2 inp
    else if !cashLimitOk || !structureOk || opCheck == some false then
      art33MkNonNeutral .ineligibleOperationConditionsOrCashBootArt33_2 inp
    else if inp.operationKind == .shareExchange && shareholderNeutral? == some false then
      art33MkNonNeutral .ineligibleShareholderBasisCeilingArt33_8 inp
    else if inp.involvesRomaniaAndOtherEuMemberState.isNone ||
        inp.allCompaniesMeetAnnex3ResidenceAndAnnex4Cit.isNone || opCheck.isNone then
      let opMissing : List FactKey := match inp.operationKind with
        | .mergerAbsorptionOrNewCo | .mergerIntoParent100Pct =>
            (if inp.dissolutionWithoutLiquidationSatisfied.isNone then
              [.inputFact "inp_dissolution_without_liquidation_satisfied" []] else []) ++
            (if inp.integratedIntoTransferorStatePermanentEstablishment.isNone then
              [.inputFact "inp_integrated_into_transferor_state_permanent_establishment" []] else [])
        | .totalDivision =>
            (if inp.dissolutionWithoutLiquidationSatisfied.isNone then
              [.inputFact "inp_dissolution_without_liquidation_satisfied" []] else []) ++
            (if inp.proportionalShareIssuanceSatisfied.isNone then
              [.inputFact "inp_proportional_share_issuance_satisfied" []] else []) ++
            (if inp.integratedIntoTransferorStatePermanentEstablishment.isNone then
              [.inputFact "inp_integrated_into_transferor_state_permanent_establishment" []] else [])
        | .partialDivision =>
            (if inp.transfersIndependentBranchOfActivity.isNone then
              [.inputFact "inp_transfers_independent_branch_of_activity" []] else []) ++
            (if inp.retainsAtLeastOneBranchInTransferor.isNone then
              [.inputFact "inp_retains_at_least_one_branch_in_transferor" []] else []) ++
            (if inp.proportionalShareIssuanceSatisfied.isNone then
              [.inputFact "inp_proportional_share_issuance_satisfied" []] else []) ++
            (if inp.integratedIntoTransferorStatePermanentEstablishment.isNone then
              [.inputFact "inp_integrated_into_transferor_state_permanent_establishment" []] else [])
        | .transferOfAssets =>
            (if inp.integratedIntoTransferorStatePermanentEstablishment.isNone then
              [.inputFact "inp_integrated_into_transferor_state_permanent_establishment" []] else []) ++
            (if inp.transfersEntireActivity != some true then
              if inp.transfersIndependentBranchOfActivity == some false then
                if inp.transfersEntireActivity.isNone then [.inputFact "inp_transfers_entire_activity" []] else []
              else if inp.transfersIndependentBranchOfActivity.isNone then
                [.inputFact "inp_transfers_independent_branch_of_activity" []]
              else []
            else [])
        | .shareExchange =>
            if inp.acquirerObtainsOrIncreasesMajorityControl.isNone then
              [.inputFact "inp_acquirer_obtains_or_increases_majority_control" []]
            else []
      let missing : List FactKey :=
        (if inp.involvesRomaniaAndOtherEuMemberState.isNone then
          [.inputFact "inp_involves_romania_and_other_eu_member_state" []] else []) ++
        (if inp.allCompaniesMeetAnnex3ResidenceAndAnnex4Cit.isNone then
          [.inputFact "inp_all_companies_meet_annex3_residence_and_annex4_cit" []] else []) ++
        opMissing
      art33MkPending .needsEvidenceCompanyOrOperationConditions inp.includesTransferredForeignEuPermanentEstablishment missing
    else if continuityOk.isNone then
      let missing : List FactKey :=
        (if inp.beneficiaryContinuesTransferorDepreciationRules.isNone then
          [.inputFact "inp_beneficiary_continues_transferor_depreciation_rules" []] else []) ++
        (if inp.beneficiaryContinuesTransferorGainLossRules.isNone then
          [.inputFact "inp_beneficiary_continues_transferor_gain_loss_rules" []] else [])
      art33MkPending .needsEvidenceContinuityRulesArt33_4 inp.includesTransferredForeignEuPermanentEstablishment missing
    else if inp.legallyEstablishedFraudOrTaxEvasion.isNone ||
        (inp.losesEmployeeBoardRepresentation.isNone && inp.equivalentEuEmployeeRepRulesApply != some true) ||
        (inp.losesEmployeeBoardRepresentation == some true && inp.equivalentEuEmployeeRepRulesApply.isNone) then
      let missing : List FactKey :=
        (if inp.legallyEstablishedFraudOrTaxEvasion.isNone then
          [.inputFact "inp_legally_established_fraud_or_tax_evasion" []] else []) ++
        (if inp.equivalentEuEmployeeRepRulesApply != some true && inp.losesEmployeeBoardRepresentation.isNone then
          [.inputFact "inp_loses_employee_board_representation" []] else []) ++
        (if inp.losesEmployeeBoardRepresentation == some true && inp.equivalentEuEmployeeRepRulesApply.isNone then
          [.inputFact "inp_equivalent_eu_employee_rep_rules_apply" []] else [])
      art33MkPending .needsEvidenceFraudOrEmployeeRepresentation inp.includesTransferredForeignEuPermanentEstablishment missing
    else
      let domesticReserves := inp.priorDeductedReservesTotalLei - inp.priorDeductedReservesFromForeignPesLei
      let resOrPeMissing : List FactKey :=
        (if inp.operationKind != .shareExchange && domesticReserves > 0 &&
            inp.reservesTakenOverUnderSameConditionsByRoPermanentEstablishment.isNone then
          [.inputFact "inp_reserves_taken_over_under_same_conditions_by_ro_permanent_establishment" []] else []) ++
        (if inp.operationKind != .shareExchange && inp.includesTransferredForeignEuPermanentEstablishment &&
            inp.beneficiaryEuMemberStateId.isNone then
          [.inputFact "inp_beneficiary_eu_member_state_id" []] else [])
      if !resOrPeMissing.isEmpty then
        art33MkPending .needsEvidenceReservesOrForeignPermanentEstablishment inp.includesTransferredForeignEuPermanentEstablishment resOrPeMissing
      else
        let eligibleReserves : Rat := match inp.operationKind with
          | .shareExchange => 0
          | _ =>
              if inp.reservesTakenOverUnderSameConditionsByRoPermanentEstablishment == some true then domesticReserves else 0
        let ratio : Rat := match inp.operationKind with
          | .totalDivision | .partialDivision | .transferOfAssets => inp.transferredAssetRatioPct / 100
          | .shareExchange => 0
          | _ => 1
        let roPeLoss : Rat := inp.transferorRomanianFiscalLossLei * ratio
        let retainedLoss : Rat := if inp.operationKind == .totalDivision then 0
          else inp.transferorRomanianFiscalLossLei - roPeLoss
        let cancelExempt : Bool := match inp.operationKind with
          | .shareExchange => false
          | _ => decide (inp.beneficiaryHoldingInTransferorPct > 10)
        let foreignPeToBeneficiary : Bool :=
          inp.includesTransferredForeignEuPermanentEstablishment && inp.operationKind != .shareExchange
        let neutral := continuityOk == some true
        let gain := if neutral then 0 else RatUtil.clampNonneg (inp.transferredAssetsMarketValueLei - inp.transferredAssetsTaxValueLei)
        { status := if neutral then .neutralQualified else .ineligibleContinuityRulesArt33_4
          isTaxNeutral := some neutral
          immediateTaxableCapitalGainLei := if inp.operationKind == .shareExchange then none else some gain
          roPermanentEstablishmentTakeoverEligibleReservesLei := some eligibleReserves
          excludedForeignPermanentEstablishmentReservesLei := some inp.priorDeductedReservesFromForeignPesLei
          roPermanentEstablishmentRecoverableFiscalLossLei := some roPeLoss
          transferorRetainedFiscalLossLei := some retainedLoss
          cancellationGainExemptArt33_7 := some cancelExempt
          shareholderExchangeNeutralArt33_8 := shareholderNeutral?
          subsequentShareDisposalTaxableArt33_8e := shareholderNeutral?.map (fun _ => true)
          foreignEuPermanentEstablishmentTaxedByBeneficiaryMemberStateArt33_10 := some foreignPeToBeneficiary
          taxingMemberStateIdArt33_10 := if foreignPeToBeneficiary then inp.beneficiaryEuMemberStateId else none }

/-!
## 4. Article 33(1)(b), (2) pct. 13 & (11) — SE / SCE Registered Office Transfer Out of Romania

Covers all five sub-rules of `Art. 33(11)(a)-(e)`:
- `(a)` neutrality for assets/liabilities remaining effectively connected to a Romanian PE of the SE/SCE
  (non-PE assets are NOT neutral under Art. 33(11) and are flagged as outside neutrality / exit-tax scope);
- `(b)` separate verification of depreciation AND gain/loss continuity;
- `(c)` takeover of previously deducted domestic provisions/reserves (excluding foreign PE reserves)
  by the Romanian PE of the SE/SCE under the same deduction conditions;
- `(d)` recovery of the SE/SCE's Romanian fiscal loss by its Romanian PE;
- `(e)` registered office transfer triggers NO shareholder taxation on income, profit, or capital gain.
-/

/-- Legal form for `Art. 33(1)(b), (11)` registered office transfer. -/
inductive Art33SeSceEntityKind where
  | societasEuropaeaReg2157_2001
  | societasCooperativaEuropaeaReg1435_2003
  | otherEntityNotSeOrSce
deriving DecidableEq, Repr

/-- Status for `Art. 33(11)` SE/SCE registered office transfer (Art. 33(12) applies strictly to Art. 33(1)(a) reorganizations). -/
inductive Art33OfficeMoveStatus where
  | neutralForRomanianPermanentEstablishmentAssetsArt33_11
  | ineligibleNotSeOrSceOrNotEuMove
  | ineligibleNoLiquidationOrNewCoCondition
  | ineligibleContinuityRulesArt33_11b
  | needsEvidenceExclusionsOrContinuity
  | invalidInputs
deriving DecidableEq, Repr

/-- Input facts for `Art. 33(1)(b), (2) pct. 13, (11)` SE/SCE registered office transfer. -/
structure Art33SeSceOfficeTransferFacts where
  entityType : Art33SeSceEntityKind
  movesRegisteredOfficeFromRoToOtherEuState : Option Bool
  withoutLiquidationOrNewCompanyCreation : Option Bool
  roPermanentEstablishmentAssetsMarketValueLei : Rat
  roPermanentEstablishmentAssetsTaxValueLei : Rat
  nonPermanentEstablishmentTransferredAssetsMarketValueLei : Rat
  nonPermanentEstablishmentTransferredAssetsTaxValueLei : Rat
  roPermanentEstablishmentAssetsEffectivelyConnectedAndContributeToRoTaxBase : Option Bool
  continuesDepreciationAndGainLossAsIfNoMove : Option Bool
  priorDeductedReservesTotalLei : Rat
  priorDeductedReservesFromForeignPesLei : Rat
  reservesKeptUnderSameConditionsInRoPermanentEstablishment : Option Bool
  seSceRomanianFiscalLossLei : Rat
  romanianPermanentEstablishmentRemainsAfterMove : Option Bool := none
deriving DecidableEq, Repr

/-- Structured result for `Art. 33(11)` SE/SCE registered office transfer. -/
structure Art33SeSceOfficeTransferResult where
  status : Art33OfficeMoveStatus
  roPermanentEstablishmentTransferNeutralArt33_11a : Option Bool
  roPermanentEstablishmentCarryoverTaxBasisLei : Option Rat
  roPermanentEstablishmentGainOutsideArt33_11NeutralityLei : Option Rat := none
  nonPermanentEstablishmentGainOutsideArt33_11NeutralityLei : Option Rat
  roPermanentEstablishmentTakeoverEligibleReservesLei : Option Rat
  excludedForeignPermanentEstablishmentReservesLei : Option Rat
  roPermanentEstablishmentRecoverableFiscalLossLei : Option Rat
  shareholderTaxTriggeredArt33_11e : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art33MovePending (st : Art33OfficeMoveStatus) (missing : List FactKey := []) : Art33SeSceOfficeTransferResult :=
  { status := st
    roPermanentEstablishmentTransferNeutralArt33_11a := none
    roPermanentEstablishmentCarryoverTaxBasisLei := none
    nonPermanentEstablishmentGainOutsideArt33_11NeutralityLei := none
    roPermanentEstablishmentTakeoverEligibleReservesLei := none
    excludedForeignPermanentEstablishmentReservesLei := none
    roPermanentEstablishmentRecoverableFiscalLossLei := none
    shareholderTaxTriggeredArt33_11e := none
    missingFacts := missing }

private def art33MoveDenied (st : Art33OfficeMoveStatus) (inp : Art33SeSceOfficeTransferFacts) :
    Art33SeSceOfficeTransferResult :=
  let nonPeGain := RatUtil.clampNonneg (inp.nonPermanentEstablishmentTransferredAssetsMarketValueLei - inp.nonPermanentEstablishmentTransferredAssetsTaxValueLei)
  { status := st
    roPermanentEstablishmentTransferNeutralArt33_11a := some false
    roPermanentEstablishmentCarryoverTaxBasisLei := none
    nonPermanentEstablishmentGainOutsideArt33_11NeutralityLei := some nonPeGain
    roPermanentEstablishmentTakeoverEligibleReservesLei := some 0
    excludedForeignPermanentEstablishmentReservesLei := some inp.priorDeductedReservesFromForeignPesLei
    roPermanentEstablishmentRecoverableFiscalLossLei := some 0
    shareholderTaxTriggeredArt33_11e := none }

/-- Evaluate `Art. 33(1)(b), (2) pct. 13, (11)(a)-(e)` SE/SCE registered office transfer
    from Romania to another EU Member State. Note: Art. 33(12) exclusions apply strictly
    to Art. 33(1)(a) mergers/divisions/asset transfers/share exchanges, not SE/SCE office moves. -/
def evalArt33SeSceOfficeTransfer (inp : Art33SeSceOfficeTransferFacts) : Art33SeSceOfficeTransferResult :=
  if inp.roPermanentEstablishmentAssetsMarketValueLei < 0 || inp.roPermanentEstablishmentAssetsTaxValueLei < 0 ||
      inp.nonPermanentEstablishmentTransferredAssetsMarketValueLei < 0 || inp.nonPermanentEstablishmentTransferredAssetsTaxValueLei < 0 ||
      inp.priorDeductedReservesTotalLei < 0 || inp.priorDeductedReservesFromForeignPesLei < 0 ||
      inp.priorDeductedReservesFromForeignPesLei > inp.priorDeductedReservesTotalLei ||
      inp.seSceRomanianFiscalLossLei < 0 then
    art33MovePending .invalidInputs
  else if inp.entityType == .otherEntityNotSeOrSce ||
      inp.movesRegisteredOfficeFromRoToOtherEuState == some false then
    art33MoveDenied .ineligibleNotSeOrSceOrNotEuMove inp
  else if inp.withoutLiquidationOrNewCompanyCreation == some false then
    art33MoveDenied .ineligibleNoLiquidationOrNewCoCondition inp
  else
    let domesticRes := inp.priorDeductedReservesTotalLei - inp.priorDeductedReservesFromForeignPesLei
    let connected := inp.roPermanentEstablishmentAssetsEffectivelyConnectedAndContributeToRoTaxBase
    let hasPe := connected == some true || inp.romanianPermanentEstablishmentRemainsAfterMove == some true
    let needsPe := domesticRes > 0 || inp.seSceRomanianFiscalLossLei > 0
    if connected == some true && inp.romanianPermanentEstablishmentRemainsAfterMove == some false then
      art33MovePending .invalidInputs
    else if inp.movesRegisteredOfficeFromRoToOtherEuState.isNone ||
        inp.withoutLiquidationOrNewCompanyCreation.isNone ||
        (connected.isNone && inp.romanianPermanentEstablishmentRemainsAfterMove != some false) ||
        (connected == some true && inp.continuesDepreciationAndGainLossAsIfNoMove.isNone) ||
        (connected == some false && needsPe && inp.romanianPermanentEstablishmentRemainsAfterMove.isNone) ||
        (hasPe && domesticRes > 0 && inp.reservesKeptUnderSameConditionsInRoPermanentEstablishment.isNone) then
      let missing : List FactKey :=
        (if inp.movesRegisteredOfficeFromRoToOtherEuState.isNone then
          [.inputFact "inp_moves_registered_office_from_ro_to_other_eu_state" []] else []) ++
        (if inp.withoutLiquidationOrNewCompanyCreation.isNone then
          [.inputFact "inp_without_liquidation_or_new_company_creation" []] else []) ++
        (if inp.romanianPermanentEstablishmentRemainsAfterMove != some false && connected.isNone then
          [.inputFact "inp_ro_permanent_establishment_assets_effectively_connected_and_contribute_to_ro_tax_base" []] else []) ++
        (if connected == some true && inp.continuesDepreciationAndGainLossAsIfNoMove.isNone then
          [.inputFact "inp_continues_depreciation_and_gain_loss_as_if_no_move" []] else []) ++
        (if connected == some false && needsPe && inp.romanianPermanentEstablishmentRemainsAfterMove.isNone then
          [.inputFact "inp_romanian_permanent_establishment_remains_after_move" []] else []) ++
        (if hasPe && domesticRes > 0 && inp.reservesKeptUnderSameConditionsInRoPermanentEstablishment.isNone then
          [.inputFact "inp_reserves_kept_under_same_conditions_in_ro_permanent_establishment" []] else [])
      art33MovePending .needsEvidenceExclusionsOrContinuity missing
    else
      -- Paragraph (b) governs asset neutrality. The separate rules in (c)-(e) still apply.
      let neutral := connected == some true && inp.continuesDepreciationAndGainLossAsIfNoMove == some true
      let eligibleRes : Rat :=
        if hasPe && inp.reservesKeptUnderSameConditionsInRoPermanentEstablishment == some true then domesticRes else 0
      let nonPeGain := RatUtil.clampNonneg (inp.nonPermanentEstablishmentTransferredAssetsMarketValueLei - inp.nonPermanentEstablishmentTransferredAssetsTaxValueLei)
      { status := if neutral then .neutralForRomanianPermanentEstablishmentAssetsArt33_11 else .ineligibleContinuityRulesArt33_11b
        roPermanentEstablishmentTransferNeutralArt33_11a := some neutral
        roPermanentEstablishmentCarryoverTaxBasisLei := if neutral then some inp.roPermanentEstablishmentAssetsTaxValueLei else none
        roPermanentEstablishmentGainOutsideArt33_11NeutralityLei := some (if neutral then 0 else
          RatUtil.clampNonneg (inp.roPermanentEstablishmentAssetsMarketValueLei - inp.roPermanentEstablishmentAssetsTaxValueLei))
        nonPermanentEstablishmentGainOutsideArt33_11NeutralityLei := some nonPeGain
        roPermanentEstablishmentTakeoverEligibleReservesLei := some eligibleRes
        excludedForeignPermanentEstablishmentReservesLei := some inp.priorDeductedReservesFromForeignPesLei
        roPermanentEstablishmentRecoverableFiscalLossLei := some (if hasPe then inp.seSceRomanianFiscalLossLei else 0)
        shareholderTaxTriggeredArt33_11e := some false }

/-!
## 5. Article 34 — Associations With or Without Legal Personality (`Art. 34(1)-(3)`)

Models:
- `Art. 34(1)-(2)`: Domestic association without legal personality between >= 2 Romanian legal persons
  (or Art. 35 assimilated entities): contractual share validation (nonnegative, summing to 100%),
  transmission via accounting settlement statement (`decont`) backed by supporting documents recorded
  by the designated associate, and inclusion of allocated revenues & expenses in each partner's
  taxable profit.
- `Art. 34(3)` & HG 1/2016 Titlul II pct. 36: Romanian legal person (or Art. 35 entity) partner in
  a foreign association WITH legal personality registered abroad includes contractually attributed
  revenues/expenses or profit distributions received in its Romanian fiscal result (and foreign tax
  paid abroad follows the Art. 39 credit procedure).
-/

/-- Association regime under `Art. 34`. -/
inductive Art34AssociationKind where
  | domesticWithoutLegalPersonalityArt34_1_2
  | foreignWithLegalPersonalityArt34_3
deriving DecidableEq, Repr

/-- Alternative contractual inclusion basis under `Art. 34(3)` (attributed flows OR profit distributions, never double-counted). -/
inductive Art34ForeignInclusionBasis where
  | attributedRevenuesAndExpenses
  | profitDistributionsReceived
deriving DecidableEq, Repr

/-- Typed status for `Art. 34(1)-(3)` evaluation. -/
inductive Art34Status where
  | allocatedAndIncludedInTaxableProfit
  | foreignAssociationIncludedInFiscalResult
  | ineligiblePartnerQualificationOrCount
  | missingSettlementStatementOrSupportingDocsArt34_2
  | invalidContractualShares
  | conflictForeignInclusionBasisArt34_3
  | needsEvidenceQualificationOrDocumentation
  | invalidInputs
deriving DecidableEq, Repr

/-- Input facts for `Art. 34(1)-(3)` association fiscal result allocation. -/
structure Art34AssociationFacts where
  associationKind : Art34AssociationKind
  allPartnersRomanianOrArt35LegalPersons : Option Bool
  focusPartnerIsRomanianOrArt35LegalPerson : Option Bool
  domesticPartnerSharesPct : List Rat
  focusPartnerIndex : Nat
  associationTotalRevenuesLei : Rat
  associationTotalExpensesLei : Rat
  transmittedViaAccountingSettlementStatement : Option Bool
  designatedAssociateHoldsSupportingDocs : Option Bool
  focusPartnerOwnFiscalResultBeforeAssocLei : Rat
  foreignInclusionBasisArt34_3 : Option Art34ForeignInclusionBasis
  foreignAttributedRevenuesLei : Rat
  foreignAttributedExpensesLei : Rat
  foreignProfitDistributionReceivedLei : Rat
  foreignProfitTaxPaidAbroadLei : Rat
deriving DecidableEq, Repr

/-- Structured result for `Art. 34(1)-(3)` association fiscal result allocation. -/
structure Art34AssociationResult where
  status : Art34Status
  focusPartnerSharePct : Option Rat
  partnerAllocatedRevenueLei : Option Rat
  partnerAllocatedExpenseLei : Option Rat
  partnerNetAssociationEffectLei : Option Rat
  partnerTotalFiscalResultLei : Option Rat
  partnerEstimatedCit16Lei : Option Rat
  art39CreditProcedureApplicableHgPct36 : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art34MkEmpty (st : Art34Status) (missing : List FactKey := []) : Art34AssociationResult :=
  { status := st
    focusPartnerSharePct := none
    partnerAllocatedRevenueLei := none
    partnerAllocatedExpenseLei := none
    partnerNetAssociationEffectLei := none
    partnerTotalFiscalResultLei := none
    partnerEstimatedCit16Lei := none
    art39CreditProcedureApplicableHgPct36 := none
    missingFacts := missing }

/-- Evaluate `Art. 34(1)-(3)` revenue/expense attribution, settlement-statement (`decont`) inclusion,
    and foreign association with legal personality fiscal-result inclusion. -/
def evalArt34AssociationFiscalResult (inp : Art34AssociationFacts) : Art34AssociationResult :=
  if inp.associationTotalRevenuesLei < 0 || inp.associationTotalExpensesLei < 0 ||
      inp.foreignAttributedRevenuesLei < 0 || inp.foreignAttributedExpensesLei < 0 ||
      inp.foreignProfitDistributionReceivedLei < 0 || inp.foreignProfitTaxPaidAbroadLei < 0 ||
      (inp.allPartnersRomanianOrArt35LegalPersons == some true &&
        inp.focusPartnerIsRomanianOrArt35LegalPerson == some false) then
    art34MkEmpty .invalidInputs
  else
    match inp.associationKind with
    | .domesticWithoutLegalPersonalityArt34_1_2 =>
        if inp.domesticPartnerSharesPct.length < 2 ||
            inp.allPartnersRomanianOrArt35LegalPersons == some false ||
            inp.focusPartnerIsRomanianOrArt35LegalPerson == some false then
          art34MkEmpty .ineligiblePartnerQualificationOrCount
        else if inp.domesticPartnerSharesPct.any (fun s => decide (s < 0 || s > 100)) ||
            sumRats inp.domesticPartnerSharesPct != 100 ||
            inp.focusPartnerIndex ≥ inp.domesticPartnerSharesPct.length then
          art34MkEmpty .invalidContractualShares
        else if inp.transmittedViaAccountingSettlementStatement == some false ||
            inp.designatedAssociateHoldsSupportingDocs == some false then
          art34MkEmpty .missingSettlementStatementOrSupportingDocsArt34_2
        else if inp.allPartnersRomanianOrArt35LegalPersons.isNone ||
            inp.transmittedViaAccountingSettlementStatement.isNone || inp.designatedAssociateHoldsSupportingDocs.isNone then
          let missing : List FactKey :=
            if inp.allPartnersRomanianOrArt35LegalPersons.isNone then
              [.inputFact "inp_all_partners_romanian_or_art35_legal_persons" []]
            else
              (if inp.transmittedViaAccountingSettlementStatement.isNone then
                [.inputFact "inp_transmitted_via_accounting_settlement_statement" []] else []) ++
              (if inp.designatedAssociateHoldsSupportingDocs.isNone then
                [.inputFact "inp_designated_associate_holds_supporting_docs" []] else [])
          art34MkEmpty .needsEvidenceQualificationOrDocumentation missing
        else
          let sharePct := inp.domesticPartnerSharesPct.getD inp.focusPartnerIndex 0
          let frac := sharePct / 100
          let allocRev := inp.associationTotalRevenuesLei * frac
          let allocExp := inp.associationTotalExpensesLei * frac
          let netEff := allocRev - allocExp
          let totalRes := inp.focusPartnerOwnFiscalResultBeforeAssocLei + netEff
          { status := .allocatedAndIncludedInTaxableProfit
            focusPartnerSharePct := some sharePct
            partnerAllocatedRevenueLei := some allocRev
            partnerAllocatedExpenseLei := some allocExp
            partnerNetAssociationEffectLei := some netEff
            partnerTotalFiscalResultLei := some totalRes
            partnerEstimatedCit16Lei := some (cit16 totalRes)
            art39CreditProcedureApplicableHgPct36 := some false }
    | .foreignWithLegalPersonalityArt34_3 =>
        -- Art. 34(3): applies to a Romanian (or Art. 35) partner regardless of co-partners' nationality;
        -- attributed revenues/expenses and profit distributions are alternative ("respectiv ... dupa caz"), never double-counted!
        let focusPartnerOk : Option Bool :=
          match inp.focusPartnerIsRomanianOrArt35LegalPerson with
          | some b => some b
          | none => if inp.allPartnersRomanianOrArt35LegalPersons == some true then some true else none
        match focusPartnerOk with
        | some false => art34MkEmpty .ineligiblePartnerQualificationOrCount
        | none => art34MkEmpty .needsEvidenceQualificationOrDocumentation [.inputFact "inp_focus_partner_is_romanian_or_art35_legal_person" []]
        | some true =>
            let hasAttr : Bool := inp.foreignAttributedRevenuesLei > 0 || inp.foreignAttributedExpensesLei > 0
            let hasDist : Bool := inp.foreignProfitDistributionReceivedLei > 0
            let conflictBasis : Bool :=
              (hasAttr && hasDist) ||
              (inp.foreignInclusionBasisArt34_3 == some .attributedRevenuesAndExpenses && hasDist) ||
              (inp.foreignInclusionBasisArt34_3 == some .profitDistributionsReceived && hasAttr)
            if conflictBasis then
              art34MkEmpty .conflictForeignInclusionBasisArt34_3
            else
              let useDist : Bool := match inp.foreignInclusionBasisArt34_3 with
                | some .profitDistributionsReceived => true
                | some .attributedRevenuesAndExpenses => false
                | none => hasDist
              let (allocRev, allocExp) :=
                if useDist then (inp.foreignProfitDistributionReceivedLei, (0 : Rat))
                else (inp.foreignAttributedRevenuesLei, inp.foreignAttributedExpensesLei)
              let netEff := allocRev - allocExp
              let totalRes := inp.focusPartnerOwnFiscalResultBeforeAssocLei + netEff
              { status := .foreignAssociationIncludedInFiscalResult
                focusPartnerSharePct := none
                partnerAllocatedRevenueLei := some allocRev
                partnerAllocatedExpenseLei := some allocExp
                partnerNetAssociationEffectLei := some netEff
                partnerTotalFiscalResultLei := some totalRes
                partnerEstimatedCit16Lei := some (cit16 totalRes)
                art39CreditProcedureApplicableHgPct36 := some (decide (inp.foreignProfitTaxPaidAbroadLei > 0)) }

/-!
## 6. Article 35 — European-Law Entities Seated in Romania & POEM Residents

Verbatim scope of `Art. 35`:
- Applies Romanian-legal-person provisions of `Arts. 23, 24, 32, 34, 38, 39, and 43` in the same
  conditions and situations to:
  1. legal persons with registered office in Romania incorporated under European legislation (e.g. SE/SCE);
  2. foreign legal persons resident in Romania according to place of effective management (POEM).
- Sentence 2 Annex gate: For foreign legal persons resident in Romania by POEM, applying `Art. 24`
  requires an organizational form listed in **Annex 1** of Title II, and applying `Art. 33` requires
  an organizational form listed in **Annex 3** of Title II.
-/

/-- Taxpayer category for `Art. 35` assimilation check. -/
inductive Art35EntityCategory where
  | europeanLawEntitySeatedInRomania
  | foreignEntityResidentInRomaniaByPoem
  | foreignEntityNotResidentInRomania
deriving DecidableEq, Repr

/-- Target Title II article evaluated under `Art. 35`. -/
inductive Art35TargetArticle where
  | art23NonTaxableIncome
  | art24ParentSubsidiaryDividends
  | art32DomesticReorganizations
  | art33EuCrossBorderReorganizations
  | art34Associations
  | art38ForeignSourceCit
  | art39DoubleTaxationRelief
  | art43DividendTax
  | otherArticleOutsideArt35List
deriving DecidableEq, Repr

/-- Typed status for `Art. 35` assimilation. -/
inductive Art35Status where
  | assimilatedToRomanianLegalPerson
  | assimilatedWithAnnexFormVerified
  | deniedMissingAnnex1FormForPoemArt24
  | deniedMissingAnnex3FormForPoemArt33
  | notCoveredByArt35EntityOrArticle
  | needsEvidencePoemOrAnnexForm
deriving DecidableEq, Repr

/-- Input facts for `Art. 35` entity assimilation. -/
structure Art35EntityAssimilationFacts where
  entityCategory : Art35EntityCategory
  targetArticle : Art35TargetArticle
  romaniasEffectiveManagementConfirmed : Option Bool
  hasTitleIIAnnex1Form : Option Bool
  hasTitleIIAnnex3Form : Option Bool
deriving DecidableEq, Repr

/-- Structured result for `Art. 35` entity assimilation. -/
structure Art35EntityAssimilationResult where
  status : Art35Status
  treatedAsRomanianLegalPerson : Option Bool
  annex1FormRequired : Option Bool := some false
  annex3FormRequired : Option Bool := some false
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Evaluate `Art. 35` assimilation of European-law entities seated in Romania and POEM-resident
    foreign legal persons to Romanian legal persons, enforcing the POEM Annex 1 (`Art. 24`) and
    Annex 3 (`Art. 33`) organizational-form gates. -/
def evalArt35EntityAssimilation (inp : Art35EntityAssimilationFacts) : Art35EntityAssimilationResult :=
  let outside : Art35EntityAssimilationResult :=
    { status := .notCoveredByArt35EntityOrArticle, treatedAsRomanianLegalPerson := some false }
  let covered : Art35EntityAssimilationResult :=
    { status := .assimilatedToRomanianLegalPerson, treatedAsRomanianLegalPerson := some true }
  let art24 := inp.targetArticle == .art24ParentSubsidiaryDividends
  let art33 := inp.targetArticle == .art33EuCrossBorderReorganizations
  if inp.targetArticle == .otherArticleOutsideArt35List then outside
  else match inp.entityCategory with
  | .foreignEntityNotResidentInRomania => outside
  | .europeanLawEntitySeatedInRomania => if art33 then outside else covered
  | .foreignEntityResidentInRomaniaByPoem =>
      match inp.romaniasEffectiveManagementConfirmed with
      | some false => outside
      | none =>
          { status := .needsEvidencePoemOrAnnexForm
            treatedAsRomanianLegalPerson := none
            annex1FormRequired := if art24 then none else some false
            annex3FormRequired := if art33 then none else some false
            missingFacts := [.inputFact "inp_romanias_effective_management_confirmed" []] }
      | some true =>
          if !art24 && !art33 then covered
          else
            let form := if art24 then inp.hasTitleIIAnnex1Form else inp.hasTitleIIAnnex3Form
            let status : Art35Status := match form with
              | none => .needsEvidencePoemOrAnnexForm
              | some true => .assimilatedWithAnnexFormVerified
              | some false => if art24 then .deniedMissingAnnex1FormForPoemArt24
                  else .deniedMissingAnnex3FormForPoemArt33
            let missing : List FactKey := match form with
              | none => [if art24 then .inputFact "inp_has_title_ii_annex1_form" [] else .inputFact "inp_has_title_ii_annex3_form" []]
              | some _ => []
            { status, treatedAsRomanianLegalPerson := form
              annex1FormRequired := some art24, annex3FormRequired := some art33
              missingFacts := missing }

/-!
## 7. Articles 36 & 37 — Single & Multiple Romanian Permanent Establishments (`Arts. 36(1)-(2),(4)-(5), 37(1)-(5)`)

Models:
- `Art. 36(1)` & `(2)`: general PE 16% CIT liability and strict Chapter II attribution filters
  (only revenues attributable to the PE and only expenses incurred to obtain those revenues,
  excluding non-attributable head-office revenues/expenses).
- `Art. 36(4)`: deferred year-end duration determination across year-end (defer year-1 revenues &
  expenses to year-2 when pending; once 6-month or treaty duration is exceeded, compute CIT from
  activity commencement and credit verified Title VI WHT actually paid before PE registration).
- `Art. 36(5)`: automatic designation of a sole Romanian PE for Title II obligations.
- `Art. 37(1)-(4)`: multiple same-owner Romanian PEs — mandatory designation of one PE, separate
  consolidation of total attributable revenues and total attributable expenses across all PEs,
  supplied arm's-length market-value transfer adjustments (`Art. 37(3)`), consolidated 16% CIT, and
  designated PE obligation to calculate, declare, and pay Title II tax.
- `Art. 37(5)`: mandatory automatic designation of a Title VII VAT fixed establishment (`sediu fix`)
  when it also constitutes an Art. 8 permanent establishment.
-/

/-- Duration assessment stage for Romanian PE activities (`Art. 36(1),(4)`). -/
inductive Art36PermanentEstablishmentActivityStage where
  | establishedOngoingPermanentEstablishment
  | deferredPendingAtYearEndArt36_4
  | deferredDurationNotExceededArt36_4
  | deferredDurationExceededArt36_4
deriving DecidableEq, Repr

/-- Per-PE fiscal accounting record for `Arts. 36–37` attribution and consolidation. -/
structure Art36PermanentEstablishmentSiteRecord where
  permanentEstablishmentId : Nat
  foreignOwnerId : Nat
  isVatFixedEstablishmentAlsoArt8PermanentEstablishment : Bool
  attributableRevenuesLei : Rat
  excludedNonAttributableRevenuesLei : Rat
  attributableExpensesLei : Rat
  excludedNonAttributableExpensesLei : Rat
  ch2NonTaxableRevenuesLei : Rat
  ch2NonDeductibleExpensesLei : Rat
  ch2OtherTaxDeductionsLei : Rat
  armLengthTransferAdjustmentLei : Rat
deriving DecidableEq, Repr

/-- Typed status for `Arts. 36–37` PE CIT and designation evaluation. -/
inductive Art36_37PermanentEstablishmentStatus where
  | calculatedSolePermanentEstablishmentAutoDesignatedArt36_5
  | calculatedVatFixedEstAutoDesignatedArt37_5
  | calculatedDesignatedMultiPermanentEstablishmentArt37_1_4
  | deferredToNextFiscalYearArt36_4
  | outsidePermanentEstablishmentCitDurationNotExceededArt36_4
  | missingDesignationForMultiplePesArt37_1
  | conflictCrossOwnerOrDuplicatePermanentEstablishmentIds
  | conflictMultipleVatFixedEstablishments
  | needsEvidencePriorWithholdingPaymentProofArt36_4
  | invalidInputs
deriving DecidableEq, Repr

/-- Input facts for `Arts. 36–37` Romanian PE CIT, attribution, and designation. -/
structure Art36_37RomanianPermanentEstablishmentFacts where
  activityStage : Art36PermanentEstablishmentActivityStage
  foreignOwnerId : Nat
  chosenDesignatedPermanentEstablishmentId : Option Nat
  permanentEstablishmentSites : List Art36PermanentEstablishmentSiteRecord
  priorYearCarryoverAttributableRevenuesLei : Rat
  priorYearCarryoverAttributableExpensesLei : Rat
  priorTitleVIWithholdingPaidBeforeRegLei : Rat
  priorTitleVIWithholdingPaymentVerified : Option Bool
deriving DecidableEq, Repr

/-- Structured result for `Arts. 36–37` Romanian PE CIT, attribution, and designation. -/
structure Art36_37RomanianPermanentEstablishmentResult where
  status : Art36_37PermanentEstablishmentStatus
  designatedPermanentEstablishmentId : Option Nat
  designatedByVatFixedEstRuleArt37_5 : Option Bool
  designatedPermanentEstablishmentMustCalculateDeclarePayArt37_4 : Option Bool
  consolidatedAttributableRevenuesLei : Option Rat
  consolidatedAttributableExpensesLei : Option Rat
  excludedNonAttributableRevenuesTotalLei : Option Rat
  excludedNonAttributableExpensesTotalLei : Option Rat
  consolidatedFiscalResultLei : Option Rat
  grossCit16Lei : Option Rat
  creditedPriorTitleVIWithholdingLei : Option Rat
  netCitPayableLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art36MkEmpty (st : Art36_37PermanentEstablishmentStatus) (missing : List FactKey := []) : Art36_37RomanianPermanentEstablishmentResult :=
  { status := st
    designatedPermanentEstablishmentId := none
    designatedByVatFixedEstRuleArt37_5 := none
    designatedPermanentEstablishmentMustCalculateDeclarePayArt37_4 := none
    consolidatedAttributableRevenuesLei := none
    consolidatedAttributableExpensesLei := none
    excludedNonAttributableRevenuesTotalLei := none
    excludedNonAttributableExpensesTotalLei := none
    consolidatedFiscalResultLei := none
    grossCit16Lei := none
    creditedPriorTitleVIWithholdingLei := none
    netCitPayableLei := none
    missingFacts := missing }

private def siteValid (s : Art36PermanentEstablishmentSiteRecord) : Bool :=
  decide (s.attributableRevenuesLei ≥ 0 ∧ s.excludedNonAttributableRevenuesLei ≥ 0 ∧
    s.attributableExpensesLei ≥ 0 ∧ s.excludedNonAttributableExpensesLei ≥ 0 ∧
    s.ch2NonTaxableRevenuesLei ≥ 0 ∧ s.ch2NonDeductibleExpensesLei ≥ 0 ∧
    s.ch2OtherTaxDeductionsLei ≥ 0 ∧
    s.ch2NonTaxableRevenuesLei ≤ s.attributableRevenuesLei ∧
    s.ch2NonDeductibleExpensesLei ≤ s.attributableExpensesLei)

/-- Evaluate `Arts. 36(1)-(2),(4)-(5)` and `37(1)-(5)` Romanian PE CIT, Chapter II attribution
    filtering, Art. 36(4) deferred year-end carryover & Title VI WHT credit, sole-PE auto-designation,
    multi-PE revenue/expense consolidation, and Art. 37(5) VAT fixed-establishment auto-designation. -/
def evalArt36And37RomanianPermanentEstablishmentCit (inp : Art36_37RomanianPermanentEstablishmentFacts) : Art36_37RomanianPermanentEstablishmentResult :=
  if inp.permanentEstablishmentSites.isEmpty || inp.priorYearCarryoverAttributableRevenuesLei < 0 ||
      inp.priorYearCarryoverAttributableExpensesLei < 0 ||
      inp.priorTitleVIWithholdingPaidBeforeRegLei < 0 ||
      ((inp.activityStage == .establishedOngoingPermanentEstablishment || inp.activityStage == .deferredPendingAtYearEndArt36_4) &&
        (inp.priorYearCarryoverAttributableRevenuesLei != 0 || inp.priorYearCarryoverAttributableExpensesLei != 0)) ||
      inp.permanentEstablishmentSites.any (fun s => !siteValid s) then
    art36MkEmpty .invalidInputs
  else
    let ids := inp.permanentEstablishmentSites.map (·.permanentEstablishmentId)
    if !ids.Nodup || inp.permanentEstablishmentSites.any (fun s => s.foreignOwnerId != inp.foreignOwnerId) then
      art36MkEmpty .conflictCrossOwnerOrDuplicatePermanentEstablishmentIds
    else
      let carryRev := match inp.activityStage with
        | .deferredDurationExceededArt36_4 => inp.priorYearCarryoverAttributableRevenuesLei
        | _ => 0
      let carryExp := match inp.activityStage with
        | .deferredDurationExceededArt36_4 => inp.priorYearCarryoverAttributableExpensesLei
        | _ => 0
      let totRev := sumRats (inp.permanentEstablishmentSites.map (·.attributableRevenuesLei)) + carryRev
      let totExp := sumRats (inp.permanentEstablishmentSites.map (·.attributableExpensesLei)) + carryExp
      let exclRev := sumRats (inp.permanentEstablishmentSites.map (·.excludedNonAttributableRevenuesLei))
      let exclExp := sumRats (inp.permanentEstablishmentSites.map (·.excludedNonAttributableExpensesLei))
      match inp.activityStage with
      | .deferredPendingAtYearEndArt36_4 =>
          { status := .deferredToNextFiscalYearArt36_4
            designatedPermanentEstablishmentId := none
            designatedByVatFixedEstRuleArt37_5 := none
            designatedPermanentEstablishmentMustCalculateDeclarePayArt37_4 := some false
            consolidatedAttributableRevenuesLei := some totRev
            consolidatedAttributableExpensesLei := some totExp
            excludedNonAttributableRevenuesTotalLei := some exclRev
            excludedNonAttributableExpensesTotalLei := some exclExp
            consolidatedFiscalResultLei := none
            grossCit16Lei := none
            creditedPriorTitleVIWithholdingLei := none
            netCitPayableLei := none }
      | .deferredDurationNotExceededArt36_4 =>
          { status := .outsidePermanentEstablishmentCitDurationNotExceededArt36_4
            designatedPermanentEstablishmentId := none
            designatedByVatFixedEstRuleArt37_5 := some false
            designatedPermanentEstablishmentMustCalculateDeclarePayArt37_4 := some false
            consolidatedAttributableRevenuesLei := some 0
            consolidatedAttributableExpensesLei := some 0
            excludedNonAttributableRevenuesTotalLei := some exclRev
            excludedNonAttributableExpensesTotalLei := some exclExp
            consolidatedFiscalResultLei := some 0
            grossCit16Lei := some 0
            creditedPriorTitleVIWithholdingLei := some 0
            netCitPayableLei := some 0 }
      | .establishedOngoingPermanentEstablishment | .deferredDurationExceededArt36_4 =>
          -- Validate explicit chosenDesignatedPermanentEstablishmentId even when a VAT fixed establishment exists (F3 Bug 2)
          let invalidChosenId : Bool := match inp.chosenDesignatedPermanentEstablishmentId with
            | some cid => !ids.contains cid
            | none => false
          if invalidChosenId then
            art36MkEmpty .invalidInputs
          else
            -- Art. 36(5) designates the sole PE. Art. 37 governs only multiple PEs.
            let vatFixedPes := inp.permanentEstablishmentSites.filter (·.isVatFixedEstablishmentAlsoArt8PermanentEstablishment)
            if vatFixedPes.length > 1 then
              art36MkEmpty .conflictMultipleVatFixedEstablishments
            else
              let desig? : Option (Nat × Bool × Art36_37PermanentEstablishmentStatus) :=
                match inp.permanentEstablishmentSites with
                | [sole] => some (sole.permanentEstablishmentId, false, .calculatedSolePermanentEstablishmentAutoDesignatedArt36_5)
                | _ =>
                    match vatFixedPes with
                    | [vf] => some (vf.permanentEstablishmentId, true, .calculatedVatFixedEstAutoDesignatedArt37_5)
                    | _ => inp.chosenDesignatedPermanentEstablishmentId.map (fun cid => (cid, false, .calculatedDesignatedMultiPermanentEstablishmentArt37_1_4))
              match desig? with
              | none => art36MkEmpty .missingDesignationForMultiplePesArt37_1 [.inputFact "inp_chosen_designated_permanent_establishment_id" []]
              | some (desigId, byVatFe, okStatus) =>
                  -- Art. 36(4) sentence 2: prior Title VI WHT paid before PE registration is creditable on BOTH
                  -- single-year established PEs and cross-year deferred PEs when payment is verified!
                  let whtCredit? : Option Rat :=
                    if inp.priorTitleVIWithholdingPaidBeforeRegLei == 0 then
                      some 0
                    else
                      match inp.priorTitleVIWithholdingPaymentVerified with
                      | some true => some inp.priorTitleVIWithholdingPaidBeforeRegLei
                      | some false => some 0
                      | none => none
                match whtCredit? with
                | none => art36MkEmpty .needsEvidencePriorWithholdingPaymentProofArt36_4 [.inputFact "inp_prior_title_vi_withholding_payment_verified" []]
                | some whtPaid =>
                    let ch2NonTax := sumRats (inp.permanentEstablishmentSites.map (·.ch2NonTaxableRevenuesLei))
                    let ch2NonDed := sumRats (inp.permanentEstablishmentSites.map (·.ch2NonDeductibleExpensesLei))
                    let ch2Ded := sumRats (inp.permanentEstablishmentSites.map (·.ch2OtherTaxDeductionsLei))
                    let tpAdj := sumRats (inp.permanentEstablishmentSites.map (·.armLengthTransferAdjustmentLei))
                    let fiscalResult := totRev - totExp - ch2NonTax + ch2NonDed - ch2Ded + tpAdj
                    let grossCit := cit16 fiscalResult
                    let creditedWht := min grossCit whtPaid
                    let netCit := grossCit - creditedWht
                    { status := okStatus
                      designatedPermanentEstablishmentId := some desigId
                      designatedByVatFixedEstRuleArt37_5 := some byVatFe
                      designatedPermanentEstablishmentMustCalculateDeclarePayArt37_4 := some true
                      consolidatedAttributableRevenuesLei := some totRev
                      consolidatedAttributableExpensesLei := some totExp
                      excludedNonAttributableRevenuesTotalLei := some exclRev
                      excludedNonAttributableExpensesTotalLei := some exclExp
                      consolidatedFiscalResultLei := some fiscalResult
                      grossCit16Lei := some grossCit
                      creditedPriorTitleVIWithholdingLei := some creditedWht
                      netCitPayableLei := some netCit }

/-!
## 8. Article 38 — Foreign Legal Person Direct Romanian-Source Income & Arts. 41/42 Filing (`Art. 38(1)-(2)`)

Models all three source categories of `Art. 38(1)` plus HG 1/2016 Titlul II pct. 38 fiscal-result
formulas and `Art. 38(2)` declaration & payment duty under Arts. 41 and 42 (annual D101 by June 25
of the following year with CPF Art. 75 rollover bounded to the 2025–2032 holiday table):
- `realEstateSale`: `(grossProceeds - commissionsAndFees) - (costBasis - taxDepreciation)`;
- `realEstateRentalOrUse`: `grossProceeds - relatedExpenses` (excluded if subject to Title VI WHT per HG pct. 38(3));
- `naturalResourcesOrRights`: `grossProceeds - relatedExpenses`;
- `romanianSharesSale`: exempt if `Art. 23(i)` satisfied; otherwise taxable if no residence proof in
  DTT state, no DTT with residence state, or DTT grants taxing right to Romania; fiscal result =
  `grossProceeds - costBasis - commissionsAndFees`.
-/

/-- Romanian-source direct income category for a foreign legal person (`Art. 38(1)`). -/
inductive Art38DirectSourceCategory where
  | realEstateSaleArt38_1a
  | realEstateRentalOrUseArt38_1a
  | romanianSharesSaleArt38_1b
  | naturalResourcesOrRightsArt38_1c
deriving DecidableEq, Repr

/-- Typed status for `Art. 38(1)-(2)` direct source CIT evaluation. -/
inductive Art38DirectStatus where
  | taxableCitDueMustDeclareArt41_42
  | taxableZeroOrLossMustDeclareArt41_42
  | exemptUnderArt23iParticipationExemption
  | exemptUnderTreatyExclusiveResidenceStateTaxingRight
  | outsideArt38SubjectToTitleVIWithholdingHgPct38_3
  | needsEvidenceArt23iOrTreatyTaxingRight
  | needsEvidenceTitleVIWithholdingScope
  | invalidInputs
deriving DecidableEq, Repr

/-- Input facts for `Art. 38(1)-(2)` foreign legal person direct Romanian-source CIT. -/
structure Art38ForeignDirectSourceFacts where
  fiscalYear : Nat
  sourceCategory : Art38DirectSourceCategory
  grossProceedsOrRevenueLei : Rat
  acquisitionOrImprovementCostLei : Rat
  accumulatedTaxDepreciationLei : Rat
  commissionsFeesOrRelatedExpensesLei : Rat
  rentalSubjectToTitleVIWithholding : Option Bool
  art23iExemptionConditionsMet : Option Bool
  treatyResidenceCertificateProvided : Option Bool
  romaniaHasTreatyWithResidenceState : Option Bool
  treatyGrantsRomaniaTaxingRight : Option Bool
deriving DecidableEq, Repr

/-- Structured result for `Art. 38(1)-(2)` foreign legal person direct Romanian-source CIT. -/
structure Art38ForeignDirectSourceResult where
  status : Art38DirectStatus
  taxableInRomaniaArt38_1 : Option Bool
  mustDeclareAndPayCitArt38_2 : Option Bool
  quarterlyD100ObligationAppliesArt41 : Option Bool
  fiscalResultLei : Option Rat
  citDue16Lei : Option Rat
  annualD101NominalDueDay : Option Day
  annualD101AdjustedDueDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art38MkPending (st : Art38DirectStatus) (missing : List FactKey := []) : Art38ForeignDirectSourceResult :=
  { status := st
    taxableInRomaniaArt38_1 := none
    mustDeclareAndPayCitArt38_2 := none
    quarterlyD100ObligationAppliesArt41 := none
    fiscalResultLei := none
    citDue16Lei := none
    annualD101NominalDueDay := none
    annualD101AdjustedDueDay := none
    missingFacts := missing }

private def art38MkExempt (st : Art38DirectStatus) : Art38ForeignDirectSourceResult :=
  { status := st
    taxableInRomaniaArt38_1 := some false
    mustDeclareAndPayCitArt38_2 := some false
    quarterlyD100ObligationAppliesArt41 := some false
    fiscalResultLei := some 0
    citDue16Lei := some 0
    annualD101NominalDueDay := none
    annualD101AdjustedDueDay := none }

private def art38MkTaxable (fiscalYear : Nat) (fiscalRes : Rat) : Art38ForeignDirectSourceResult :=
  let cit := cit16 fiscalRes
  let (nom, adj?) := annualD101DueNextYear fiscalYear
  { status := if fiscalRes > 0 then .taxableCitDueMustDeclareArt41_42 else .taxableZeroOrLossMustDeclareArt41_42
    taxableInRomaniaArt38_1 := some true
    mustDeclareAndPayCitArt38_2 := some true
    quarterlyD100ObligationAppliesArt41 := some true
    fiscalResultLei := some fiscalRes
    citDue16Lei := some cit
    annualD101NominalDueDay := some nom
    annualD101AdjustedDueDay := adj? }

/-- Evaluate `Art. 38(1)-(2)` and HG 1/2016 Titlul II pct. 38 taxability, fiscal result, 16% CIT,
    and Arts. 41–42 declaration and payment obligations (quarterly D100 under Art. 41 plus annual D101
    on March 25 for FY 2016–2020 and June 25 from FY 2021 onward). -/
private def art38Outcome (inp : Art38ForeignDirectSourceFacts) : Art38ForeignDirectSourceResult :=
  let badDep : Bool :=
    inp.sourceCategory == .realEstateSaleArt38_1a &&
    inp.accumulatedTaxDepreciationLei > inp.acquisitionOrImprovementCostLei
  if inp.fiscalYear < 2016 || inp.fiscalYear > 9998 || inp.grossProceedsOrRevenueLei < 0 ||
      inp.acquisitionOrImprovementCostLei < 0 || inp.accumulatedTaxDepreciationLei < 0 ||
      badDep || inp.commissionsFeesOrRelatedExpensesLei < 0 then
    art38MkPending .invalidInputs
  else
    match inp.sourceCategory with
    | .realEstateSaleArt38_1a =>
        let netProceeds := inp.grossProceedsOrRevenueLei - inp.commissionsFeesOrRelatedExpensesLei
        let remTaxValue := inp.acquisitionOrImprovementCostLei - inp.accumulatedTaxDepreciationLei
        art38MkTaxable inp.fiscalYear (netProceeds - remTaxValue)
    | .realEstateRentalOrUseArt38_1a =>
        match inp.rentalSubjectToTitleVIWithholding with
        | some true => art38MkExempt .outsideArt38SubjectToTitleVIWithholdingHgPct38_3
        | none => art38MkPending .needsEvidenceTitleVIWithholdingScope [.inputFact "inp_rental_subject_to_title_vi_withholding" []]
        | some false =>
            art38MkTaxable inp.fiscalYear (inp.grossProceedsOrRevenueLei - inp.commissionsFeesOrRelatedExpensesLei)
    | .naturalResourcesOrRightsArt38_1c =>
        art38MkTaxable inp.fiscalYear (inp.grossProceedsOrRevenueLei - inp.commissionsFeesOrRelatedExpensesLei)
    | .romanianSharesSaleArt38_1b =>
        let shareGain := inp.grossProceedsOrRevenueLei - inp.acquisitionOrImprovementCostLei -
          inp.commissionsFeesOrRelatedExpensesLei
        -- Art. 23(i), last sentence, excludes sellers resident in a non-treaty state.
        if inp.romaniaHasTreatyWithResidenceState == some false then
          art38MkTaxable inp.fiscalYear shareGain
        else if inp.art23iExemptionConditionsMet == some true then
          art38MkExempt .exemptUnderArt23iParticipationExemption
        else if inp.romaniaHasTreatyWithResidenceState == some true &&
            inp.treatyResidenceCertificateProvided == some true &&
            inp.treatyGrantsRomaniaTaxingRight == some false then
          art38MkExempt .exemptUnderTreatyExclusiveResidenceStateTaxingRight
        else if inp.art23iExemptionConditionsMet == some false &&
            (inp.treatyResidenceCertificateProvided == some false ||
             inp.treatyGrantsRomaniaTaxingRight == some true) then
          art38MkTaxable inp.fiscalYear shareGain
        else
          let missing : List FactKey :=
            if inp.romaniaHasTreatyWithResidenceState.isNone then
              [.inputFact "inp_romania_has_treaty_with_residence_state" []]
            else if inp.art23iExemptionConditionsMet.isNone then
              [.inputFact "inp_art23i_exemption_conditions_met" []]
            else if inp.treatyResidenceCertificateProvided.isNone then
              [.inputFact "inp_treaty_residence_certificate_provided" []]
            else if inp.treatyGrantsRomaniaTaxingRight.isNone then
              [.inputFact "inp_treaty_grants_romania_taxing_right" []]
            else []
          art38MkPending .needsEvidenceArt23iOrTreatyTaxingRight missing

/-!
## 9. Article 39 — Double Taxation Relief: Treaty Credit, EU/EEA Romanian PE Credit, Statutory Proof & Treaty Exemption (`Art. 39(1)-(7)`)

Models EVERY paragraph of `Art. 39`:
- `Art. 39(1)-(2)`: Romanian legal person (or Art. 35 assimilated entity) receiving foreign PE profit
  OR foreign WHT-subject income under a DTT granting taxing right to the foreign state with the credit method.
- `Art. 39(3)-(4)`: Exception for Romanian PE of a foreign legal person resident in an EU or EEA state
  receiving income from another EU or EEA state taxed in both Romania and the source state.
- `Art. 39(5)`: Exclusion of Romanian PEs of non-EU EEA residents when Romania lacks a legal
  instrument for exchange of information with that non-EU EEA state.
- `Art. 39(6)`:
  - One source country and channel per calculation (HG pct. 39(5)-(6)), bounded by the
    available Romanian CIT and `min(foreignTaxPaid, 16% * roRulesBase)`.
  - Year-matching: credit granted from CIT of the fiscal year in which foreign tax was paid (noting
    rectifying return D101 per HG pct. 39(4) if certificate arrives post-filing);
  - Exact statutory proof rules:
    - WHT income: foreign competent authority certificate OR payer/withholding-agent document ONLY when
      foreign authority does not issue a certificate;
    - Non-WHT income (e.g., PE profit): foreign competent authority certificate OR copy of foreign tax
      return + payment proof ONLY when foreign authority does not issue a certificate.
- `Art. 39(7)` & HG pct. 39(8): Foreign PE profits of a Romanian legal person under a DTT granting
  taxing right to the foreign state with the **exemption method** are exempt from Romanian CIT
  (revenues non-taxable Art. 23(n), expenses non-deductible Art. 25(4)(e); tracks HG pct. 39(8)
  foreign tax certificate separately so statutory vs norm proof stays explicit).
-/

/-- Taxpayer status for `Art. 39` double-taxation relief. -/
inductive Art39TaxpayerKind where
  | romanianLegalPersonOrArt35
  | romanianPermanentEstablishmentOfEuMemberStateCompany
  | romanianPermanentEstablishmentOfNonEuEeaCompany
  | romanianPermanentEstablishmentOfNonEuNonEeaCompany
deriving DecidableEq, Repr

/-- Foreign income channel under `Art. 39`. -/
inductive Art39IncomeChannel where
  | foreignPermanentEstablishmentProfit
  | foreignWithholdingTaxIncome
deriving DecidableEq, Repr

/-- Applicable DTT method for Romanian legal person (`Art. 39(1),(2),(7)`). -/
inductive Art39TreatyReliefMethod where
  | creditMethodUnderTreaty
  | exemptionMethodUnderTreaty
  | noApplicableTreaty
deriving DecidableEq, Repr

/-- Statutory proof document presented for foreign tax paid (`Art. 39(6)` sentences 3–4). -/
inductive Art39ProofDocumentKind where
  | foreignCompetentAuthorityCertificate
  | payerOrWithholdingAgentDocument
  | foreignTaxReturnCopyWithPaymentProof
  | noSupportingDocument
deriving DecidableEq, Repr

/-- Typed status for `Art. 39(1)-(7)` double-taxation relief evaluation. -/
inductive Art39ReliefStatus where
  | creditGrantedArt39_2_6
  | creditGrantedEuEeaRomanianPermanentEstablishmentArt39_3_4_6
  | creditGrantedViaRectifyingReturnHgPct39_4
  | exemptForeignPermanentEstablishmentProfitArt39_7
  | exemptForeignPermanentEstablishmentPendingHgCertArt39_7
  | exemptionMethodNotApplicableToWithholdingChannelArt39_7
  | deniedNoApplicableTreatyArt39_1
  | deniedNonEuEeaNoInfoExchangeArt39_5
  | deniedRomanianPermanentEstablishmentConditionNotMetArt39_3_4
  | deniedWrongPaymentYearArt39_6
  | deniedInsufficientStatutoryProofArt39_6
  | deniedTreatyDoesNotGrantForeignTaxingRight
  | noCreditAvailableArt39_6
  | needsEvidenceRomanianFiscalResult
  | needsEvidenceTreatyOrExchangeOrProof
  | invalidInputs
deriving DecidableEq, Repr

/-- Input facts for `Art. 39(1)-(7)` double-taxation relief evaluation. -/
structure Art39DoubleTaxationFacts where
  currentFiscalYear : Nat
  foreignTaxPaidYear : Nat
  taxpayerKind : Art39TaxpayerKind
  incomeChannel : Art39IncomeChannel
  treatyMethod : Option Art39TreatyReliefMethod
  foreignStateMayTaxUnderTreaty : Option Bool
  sourceStateIsOtherEuOrEeaState : Option Bool
  incomeTaxedInBothRoAndSourceState : Option Bool
  roHasInfoExchangeWithNonEuEeaResidenceState : Option Bool
  proofDocumentKind : Option Art39ProofDocumentKind
  foreignAuthorityDoesNotIssueCert : Option Bool
  certificateReceivedAfterInitialD101Filing : Bool
  foreignPermanentEstablishmentProfitAlreadyExcludedUnderArt23n : Option Bool
  roRulesForeignTaxableBaseLei : Rat
  foreignTaxPaidLei : Rat
  totalRomanianCitBeforeCreditLei : Rat
  romanianFiscalResultBeforeReliefLei : Option Rat := none
deriving DecidableEq, Repr

/-- Structured result for `Art. 39(1)-(7)` double-taxation relief evaluation. -/
structure Art39DoubleTaxationResult where
  status : Art39ReliefStatus
  creditEligible : Option Bool
  exemptionEligibleArt39_7 : Option Bool
  perItemOrdinaryCreditCapLei : Option Rat
  allowedForeignTaxCreditLei : Option Rat
  unusedForeignTaxNonCarryforwardLei : Option Rat
  exemptForeignPermanentEstablishmentProfitLei : Option Rat
  netRomanianCitAfterReliefLei : Option Rat
  requiresRectifyingD101HgPct39_4 : Option Bool
  romanianFiscalResultAfterExemptionLei : Option Rat := none
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art39MkPending (st : Art39ReliefStatus) (missing : List FactKey := []) : Art39DoubleTaxationResult :=
  { status := st
    creditEligible := none
    exemptionEligibleArt39_7 := none
    perItemOrdinaryCreditCapLei := none
    allowedForeignTaxCreditLei := none
    unusedForeignTaxNonCarryforwardLei := none
    exemptForeignPermanentEstablishmentProfitLei := none
    netRomanianCitAfterReliefLei := none
    requiresRectifyingD101HgPct39_4 := none
    missingFacts := missing }

private def art39MkDenied (st : Art39ReliefStatus) (inp : Art39DoubleTaxationFacts) : Art39DoubleTaxationResult :=
  { status := st
    creditEligible := some false
    exemptionEligibleArt39_7 := some false
    perItemOrdinaryCreditCapLei := some 0
    allowedForeignTaxCreditLei := some 0
    unusedForeignTaxNonCarryforwardLei := some inp.foreignTaxPaidLei
    exemptForeignPermanentEstablishmentProfitLei := some 0
    netRomanianCitAfterReliefLei := some inp.totalRomanianCitBeforeCreditLei
    requiresRectifyingD101HgPct39_4 := some false }

/-- Validate `Art. 39(6)` sentences 3–4 statutory proof mode:
    - Foreign competent authority certificate always suffices;
    - WHT income: payer/withholding-agent document suffices ONLY if foreign authority does not issue cert;
    - Non-WHT income (PE profit): return copy + payment proof suffices ONLY if foreign authority does not issue cert. -/
private def checkArt39_6Proof (ch : Art39IncomeChannel) (doc? : Option Art39ProofDocumentKind)
    (authDoesNotIssue? : Option Bool) : Option Bool :=
  match doc? with
  | none => none
  | some .foreignCompetentAuthorityCertificate => some true
  | some .noSupportingDocument => some false
  | some .payerOrWithholdingAgentDocument =>
      match ch with
      | .foreignWithholdingTaxIncome => authDoesNotIssue?
      | .foreignPermanentEstablishmentProfit => some false
  | some .foreignTaxReturnCopyWithPaymentProof =>
      match ch with
      | .foreignPermanentEstablishmentProfit => authDoesNotIssue?
      | .foreignWithholdingTaxIncome => some false

/-- HG pct. 39(8) excludes both the PE's income and its costs. A zero CIT amount cannot
    distinguish break-even from a loss, so a change to that base needs its signed value. -/
private def art39Exemption (inp : Art39DoubleTaxationFacts) : Art39DoubleTaxationResult :=
  match inp.proofDocumentKind, inp.foreignPermanentEstablishmentProfitAlreadyExcludedUnderArt23n with
  | none, _ => art39MkPending .needsEvidenceTreatyOrExchangeOrProof [.inputFact "inp_proof_document_kind" []]
  | some _, none =>
      art39MkPending .needsEvidenceTreatyOrExchangeOrProof
        [.inputFact "inp_foreign_permanent_establishment_profit_already_excluded_under_art23n" []]
  | some doc, some excluded =>
      let certified := doc == .foreignCompetentAuthorityCertificate && inp.foreignTaxPaidLei > 0
      let pe := inp.roRulesForeignTaxableBaseLei
      let adjustment := if certified == excluded then 0 else if certified then -pe else pe
      let before := inp.romanianFiscalResultBeforeReliefLei.orElse fun _ =>
        if inp.totalRomanianCitBeforeCreditLei > 0 then some (inp.totalRomanianCitBeforeCreditLei / citRate16)
        else none
      if before.any (fun base => cit16 base != inp.totalRomanianCitBeforeCreditLei) then
        art39MkPending .invalidInputs
      else if before.isNone && adjustment != 0 then
        art39MkPending .needsEvidenceRomanianFiscalResult [.inputFact "inp_romanian_fiscal_result_before_relief_lei" []]
      else
        let after := before.map (· + adjustment)
        { status := if certified then .exemptForeignPermanentEstablishmentProfitArt39_7 else .exemptForeignPermanentEstablishmentPendingHgCertArt39_7
          creditEligible := some false
          exemptionEligibleArt39_7 := some certified
          perItemOrdinaryCreditCapLei := some 0
          allowedForeignTaxCreditLei := some 0
          unusedForeignTaxNonCarryforwardLei := some inp.foreignTaxPaidLei
          exemptForeignPermanentEstablishmentProfitLei := some (if certified then RatUtil.clampNonneg pe else 0)
          romanianFiscalResultAfterExemptionLei := after
          netRomanianCitAfterReliefLei := some ((after.map cit16).getD inp.totalRomanianCitBeforeCreditLei)
          requiresRectifyingD101HgPct39_4 := some false }

/-- Evaluate `Art. 39(1)-(7)` double-taxation relief (treaty credit, EU/EEA Romanian PE credit
    with non-EU EEA information-exchange gate, exact Art. 39(6) proof & year matching, and
    Art. 39(7) foreign PE exemption method). -/
private def art39Outcome (inp : Art39DoubleTaxationFacts) : Art39DoubleTaxationResult :=
  if inp.currentFiscalYear < 2016 || inp.foreignTaxPaidYear < 2016 ||
      inp.foreignTaxPaidLei < 0 || inp.totalRomanianCitBeforeCreditLei < 0 ||
      (inp.proofDocumentKind == some .foreignCompetentAuthorityCertificate &&
       inp.foreignAuthorityDoesNotIssueCert == some true) then
    art39MkPending .invalidInputs
  else
    match inp.taxpayerKind with
    | .romanianLegalPersonOrArt35 =>
        match inp.treatyMethod with
        | none => art39MkPending .needsEvidenceTreatyOrExchangeOrProof [.inputFact "inp_treaty_method" []]
        | some .noApplicableTreaty => art39MkDenied .deniedNoApplicableTreatyArt39_1 inp
        | some .exemptionMethodUnderTreaty =>
            match inp.incomeChannel with
            | .foreignWithholdingTaxIncome =>
                -- Art. 39(7) exemption applies specifically to foreign PE profits, NOT WHT income channels
                art39MkDenied .exemptionMethodNotApplicableToWithholdingChannelArt39_7 inp
            | .foreignPermanentEstablishmentProfit =>
                match inp.foreignStateMayTaxUnderTreaty with
                | some false => art39MkDenied .deniedTreatyDoesNotGrantForeignTaxingRight inp
                | none => art39MkPending .needsEvidenceTreatyOrExchangeOrProof [.inputFact "inp_foreign_state_may_tax_under_treaty" []]
                | some true => art39Exemption inp
        | some .creditMethodUnderTreaty =>
            match inp.foreignStateMayTaxUnderTreaty with
            | some false => art39MkDenied .deniedTreatyDoesNotGrantForeignTaxingRight inp
            | _ => finalizeCredit inp .creditGrantedArt39_2_6
    | .romanianPermanentEstablishmentOfNonEuNonEeaCompany =>
        art39MkDenied .deniedRomanianPermanentEstablishmentConditionNotMetArt39_3_4 inp
    | .romanianPermanentEstablishmentOfEuMemberStateCompany =>
        evalRomanianPeEeaCredit inp
    | .romanianPermanentEstablishmentOfNonEuEeaCompany =>
        -- Art. 39(5): non-EU EEA requires legal instrument for information exchange with Romania
        match inp.roHasInfoExchangeWithNonEuEeaResidenceState with
        | some false => art39MkDenied .deniedNonEuEeaNoInfoExchangeArt39_5 inp
        | _ => evalRomanianPeEeaCredit inp
where
  evalRomanianPeEeaCredit (inp : Art39DoubleTaxationFacts) : Art39DoubleTaxationResult :=
    match inp.sourceStateIsOtherEuOrEeaState, inp.incomeTaxedInBothRoAndSourceState with
    | some false, _ | _, some false =>
        art39MkDenied .deniedRomanianPermanentEstablishmentConditionNotMetArt39_3_4 inp
    | _, _ => finalizeCredit inp .creditGrantedEuEeaRomanianPermanentEstablishmentArt39_3_4_6
  finalizeCredit (inp : Art39DoubleTaxationFacts) (okSt : Art39ReliefStatus) : Art39DoubleTaxationResult :=
    if inp.foreignTaxPaidYear != inp.currentFiscalYear then
      art39MkDenied .deniedWrongPaymentYearArt39_6 inp
    else if (inp.incomeChannel == .foreignWithholdingTaxIncome && inp.roRulesForeignTaxableBaseLei < 0) ||
        inp.foreignPermanentEstablishmentProfitAlreadyExcludedUnderArt23n == some true then
      art39MkPending .invalidInputs
    else if inp.foreignTaxPaidLei == 0 || inp.roRulesForeignTaxableBaseLei ≤ 0 ||
        inp.totalRomanianCitBeforeCreditLei == 0 then
      { art39MkDenied .noCreditAvailableArt39_6 inp with
        perItemOrdinaryCreditCapLei := some (min inp.foreignTaxPaidLei (cit16 inp.roRulesForeignTaxableBaseLei)) }
    else
      match checkArt39_6Proof inp.incomeChannel inp.proofDocumentKind inp.foreignAuthorityDoesNotIssueCert with
      | some false => art39MkDenied .deniedInsufficientStatutoryProofArt39_6 inp
      | none => art39MkPending .needsEvidenceTreatyOrExchangeOrProof (art39CreditMissing inp)
      | some true =>
          if (inp.taxpayerKind == .romanianLegalPersonOrArt35 && inp.foreignStateMayTaxUnderTreaty.isNone) ||
              (inp.taxpayerKind != .romanianLegalPersonOrArt35 &&
                (inp.sourceStateIsOtherEuOrEeaState.isNone || inp.incomeTaxedInBothRoAndSourceState.isNone)) ||
              (inp.taxpayerKind == .romanianPermanentEstablishmentOfNonEuEeaCompany &&
                inp.roHasInfoExchangeWithNonEuEeaResidenceState.isNone) then
            art39MkPending .needsEvidenceTreatyOrExchangeOrProof (art39CreditMissing inp)
          else
            let itemCap := min inp.foreignTaxPaidLei (cit16 inp.roRulesForeignTaxableBaseLei)
            let allowed := min inp.totalRomanianCitBeforeCreditLei itemCap
            let unused := inp.foreignTaxPaidLei - allowed
            let netCit := inp.totalRomanianCitBeforeCreditLei - allowed
            let finalSt := if inp.certificateReceivedAfterInitialD101Filing then
              .creditGrantedViaRectifyingReturnHgPct39_4 else okSt
            { status := finalSt
              creditEligible := some true
              exemptionEligibleArt39_7 := some false
              perItemOrdinaryCreditCapLei := some itemCap
              allowedForeignTaxCreditLei := some allowed
              unusedForeignTaxNonCarryforwardLei := some unused
              exemptForeignPermanentEstablishmentProfitLei := some 0
              netRomanianCitAfterReliefLei := some netCit
              requiresRectifyingD101HgPct39_4 := some inp.certificateReceivedAfterInitialD101Filing }
  art39CreditMissing (inp : Art39DoubleTaxationFacts) : List FactKey :=
    if inp.taxpayerKind == .romanianLegalPersonOrArt35 then
      if inp.foreignStateMayTaxUnderTreaty.isNone then
        [.inputFact "inp_foreign_state_may_tax_under_treaty" []]
      else if inp.proofDocumentKind.isNone then
        [.inputFact "inp_proof_document_kind" []]
      else if (inp.proofDocumentKind == some .payerOrWithholdingAgentDocument ||
          inp.proofDocumentKind == some .foreignTaxReturnCopyWithPaymentProof) &&
          inp.foreignAuthorityDoesNotIssueCert.isNone then
        [.inputFact "inp_foreign_authority_does_not_issue_cert" []]
      else []
    else
      if inp.taxpayerKind == .romanianPermanentEstablishmentOfNonEuEeaCompany &&
          inp.roHasInfoExchangeWithNonEuEeaResidenceState.isNone then
        [.inputFact "inp_ro_has_info_exchange_with_non_eu_eea_residence_state" []]
      else
        let peMissing : List FactKey :=
          (if inp.sourceStateIsOtherEuOrEeaState.isNone then
            [.inputFact "inp_source_state_is_other_eu_or_eea_state" []] else []) ++
          (if inp.incomeTaxedInBothRoAndSourceState.isNone then
            [.inputFact "inp_income_taxed_in_both_ro_and_source_state" []] else [])
        if !peMissing.isEmpty then peMissing
        else if inp.proofDocumentKind.isNone then
          [.inputFact "inp_proof_document_kind" []]
        else if (inp.proofDocumentKind == some .payerOrWithholdingAgentDocument ||
            inp.proofDocumentKind == some .foreignTaxReturnCopyWithPaymentProof) &&
            inp.foreignAuthorityDoesNotIssueCert.isNone then
          [.inputFact "inp_foreign_authority_does_not_issue_cert" []]
        else []

/-!
## 10. Article 40 — Per-PE / Per-Source (Country) External Fiscal Loss Isolation (`Art. 40`)

Complements `CitResidual.evalForeignPermanentEstablishmentLoss` with explicit per-PE & per-source-country
isolation (`HG 1/2016 Titlul II pct. 40`: "prin sursa de venit se intelege tara in care este situat
sediul permanent"):
- Trigger: foreign PE situated in a state that is NOT an EU Member State, NOT an EFTA state, OR does
  NOT have a DTT with Romania;
- Ring-fenced loss can ONLY offset taxable profit of the **same PE and same source country** over
  the next **5 consecutive fiscal years** (`originYear < currentYear ≤ originYear + 5`), never
  offsetting another PE's profit or domestic Romanian profit;
- Non-ring-fenced PE (EU/EFTA + DTT) routes outside Art. 40 to general `Art. 31` loss recovery.
-/

/-- A single foreign PE loss vintage tagged with its `permanentEstablishmentId` and `sourceCountryId` (`Art. 40`). -/
structure Art40PermanentEstablishmentLossVintage where
  permanentEstablishmentId : Nat
  sourceCountryId : Nat
  originYear : Nat
  lossAmountLei : Rat
deriving DecidableEq, Repr

/-- Typed status for `Art. 40` external loss isolation. -/
inductive Art40IsolationStatus where
  | ringFencedRecoveredSamePermanentEstablishmentOnlyArt40
  | notRingFencedRouteToArt31
  | needsEvidenceJurisdictionStatus
  | invalidInputsOrUnsortedVintages
deriving DecidableEq, Repr

/-- Input facts for `Art. 40` per-PE / per-source external loss recovery. -/
structure Art40ForeignPermanentEstablishmentLossFacts where
  currentFiscalYear : Nat
  targetPermanentEstablishmentId : Nat
  targetSourceCountryId : Nat
  permanentEstablishmentStateIsEuMember : Option Bool
  permanentEstablishmentStateIsEftaMember : Option Bool
  romaniaHasTreatyWithPermanentEstablishmentState : Option Bool
  targetPermanentEstablishmentSameSourceTaxableProfitLei : Rat
  otherPesAndDomesticRoProfitLei : Rat
  lossVintages : List Art40PermanentEstablishmentLossVintage
deriving DecidableEq, Repr

/-- Structured result for `Art. 40` per-PE / per-source external loss recovery. -/
structure Art40ForeignPermanentEstablishmentLossResult where
  status : Art40IsolationStatus
  isRingFencedArt40 : Option Bool
  samePermanentEstablishmentRecoveryCapAppliedPct : Option Rat
  offsetAgainstSamePermanentEstablishmentProfitLei : Option Rat
  offsetAgainstOtherPermanentEstablishmentOrDomesticRoLei : Option Rat
  remainingOtherPermanentEstablishmentAndDomesticProfitLei : Option Rat
  expiredVintagesDroppedLei : Option Rat
  otherPermanentEstablishmentOrCountryVintagesExcludedLei : Option Rat
  remainingCarryforwardSamePermanentEstablishmentLei : Option Rat
  remainingTargetPermanentEstablishmentTaxableProfitLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art40MkEmpty (st : Art40IsolationStatus) (missing : List FactKey := []) : Art40ForeignPermanentEstablishmentLossResult :=
  { status := st
    isRingFencedArt40 := none
    samePermanentEstablishmentRecoveryCapAppliedPct := none
    offsetAgainstSamePermanentEstablishmentProfitLei := none
    offsetAgainstOtherPermanentEstablishmentOrDomesticRoLei := none
    remainingOtherPermanentEstablishmentAndDomesticProfitLei := none
    expiredVintagesDroppedLei := none
    otherPermanentEstablishmentOrCountryVintagesExcludedLei := none
    remainingCarryforwardSamePermanentEstablishmentLei := none
    remainingTargetPermanentEstablishmentTaxableProfitLei := none
    missingFacts := missing }

private def art40VintagesSorted : List Art40PermanentEstablishmentLossVintage → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a.originYear ≤ b.originYear) && art40VintagesSorted (b :: rest)

private def art40FifoRecover (curYear : Nat) (availProfit : Rat) :
    List Art40PermanentEstablishmentLossVintage → Rat × Rat × Rat
  | [] => (0, 0, 0) -- (used, expired, remainingCarryforward)
  | v :: vs =>
      if v.originYear ≥ curYear then
        -- Current or future year vintage cannot be recovered yet in curYear
        let (u, ex, rem) := art40FifoRecover curYear availProfit vs
        (u, ex, v.lossAmountLei + rem)
      else if curYear > v.originYear + 5 then
        let (u, ex, rem) := art40FifoRecover curYear availProfit vs
        (u, v.lossAmountLei + ex, rem)
      else
        let usedHere := min availProfit v.lossAmountLei
        let remHere := v.lossAmountLei - usedHere
        let (u, ex, rem) := art40FifoRecover curYear (availProfit - usedHere) vs
        -- Year five is usable, but its unused balance expires at this year-end.
        if curYear == v.originYear + 5 then (usedHere + u, remHere + ex, rem)
        else (usedHere + u, ex, remHere + rem)

/-- Evaluate `Art. 40` external foreign PE loss ring-fencing and strict 5-year per-PE / per-country
    FIFO recovery in a covered fiscal year (applying HG 1/2016 Titlul II pct. 40 + the Art. 31(1)/(7) 70% cap,
    rejecting future loss vintages, and preserving zero offset against other PEs or domestic profits). -/
private def art40LossOutcome (inp : Art40ForeignPermanentEstablishmentLossFacts) : Art40ForeignPermanentEstablishmentLossResult :=
  if inp.targetPermanentEstablishmentSameSourceTaxableProfitLei < 0 ||
      inp.otherPesAndDomesticRoProfitLei < 0 ||
      inp.lossVintages.any (fun v => decide (v.lossAmountLei < 0) || v.originYear > inp.currentFiscalYear) then
    art40MkEmpty .invalidInputsOrUnsortedVintages
  else
    let samePeVs := inp.lossVintages.filter (fun v =>
      v.permanentEstablishmentId == inp.targetPermanentEstablishmentId && v.sourceCountryId == inp.targetSourceCountryId)
    let otherVs := inp.lossVintages.filter (fun v =>
      !(v.permanentEstablishmentId == inp.targetPermanentEstablishmentId && v.sourceCountryId == inp.targetSourceCountryId))
    if !art40VintagesSorted samePeVs then
      art40MkEmpty .invalidInputsOrUnsortedVintages
    else
      -- Ring-fenced iff !(eu || efta) || !hasTreaty
      let ringFenced? : Option Bool :=
        match inp.romaniaHasTreatyWithPermanentEstablishmentState with
        | some false => some true
        | some true =>
            match inp.permanentEstablishmentStateIsEuMember, inp.permanentEstablishmentStateIsEftaMember with
            | some true, _ | _, some true => some false
            | some false, some false => some true
            | _, _ => none
        | none =>
            match inp.permanentEstablishmentStateIsEuMember, inp.permanentEstablishmentStateIsEftaMember with
            | some false, some false => some true
            | _, _ => none
      match ringFenced? with
      | none =>
          let missing : List FactKey :=
            (if inp.romaniaHasTreatyWithPermanentEstablishmentState.isNone then
              [.inputFact "inp_romania_has_treaty_with_permanent_establishment_state" []] else []) ++
            (if inp.permanentEstablishmentStateIsEuMember != some true &&
                inp.permanentEstablishmentStateIsEftaMember != some true then
              (if inp.permanentEstablishmentStateIsEuMember.isNone then
                [.inputFact "inp_permanent_establishment_state_is_eu_member" []] else []) ++
              (if inp.permanentEstablishmentStateIsEftaMember.isNone then
                [.inputFact "inp_permanent_establishment_state_is_efta_member" []] else [])
            else [])
          art40MkEmpty .needsEvidenceJurisdictionStatus missing
      | some false =>
          { art40MkEmpty .notRingFencedRouteToArt31 with isRingFencedArt40 := some false }
      | some true =>
          let capPct : Rat := 70
          let availCap : Rat := inp.targetPermanentEstablishmentSameSourceTaxableProfitLei * capPct / 100
          let (used, expired, remCarry) := art40FifoRecover inp.currentFiscalYear availCap samePeVs
          let otherTotal := sumRats (otherVs.map (·.lossAmountLei))
          { status := .ringFencedRecoveredSamePermanentEstablishmentOnlyArt40
            isRingFencedArt40 := some true
            samePermanentEstablishmentRecoveryCapAppliedPct := some capPct
            offsetAgainstSamePermanentEstablishmentProfitLei := some used
            offsetAgainstOtherPermanentEstablishmentOrDomesticRoLei := some 0
            remainingOtherPermanentEstablishmentAndDomesticProfitLei := some inp.otherPesAndDomesticRoProfitLei
            expiredVintagesDroppedLei := some expired
            otherPermanentEstablishmentOrCountryVintagesExcludedLei := some otherTotal
            remainingCarryforwardSamePermanentEstablishmentLei := some remCarry
            remainingTargetPermanentEstablishmentTaxableProfitLei := some (inp.targetPermanentEstablishmentSameSourceTaxableProfitLei - used) }

/-- The first day the stored profit tax law covers: the first stored profit tax rate. -/
def art38_39CoveredFrom : Day := Parameters.Profit.standardProfitTaxRate.earliest.first

/-- `Art. 38`: the profit tax of a fiscal year that starts before `art38_39CoveredFrom` is before coverage,
    whatever the other facts say. Every other case is `art38Outcome`. -/
def evalArt38ForeignDirectSourceCit (inp : Art38ForeignDirectSourceFacts) : Verdict Art38ForeignDirectSourceResult :=
  if ymd inp.fiscalYear 1 1 < art38_39CoveredFrom then .blocked (.beforeCoverage art38_39CoveredFrom)
  else .value (art38Outcome inp)

/-- `Art. 39`: a foreign tax credit or exemption against the profit tax of a fiscal year that starts before
    `art38_39CoveredFrom` is before coverage, whatever the other facts say. Every other case is `art39Outcome`. -/
def evalArt39DoubleTaxationRelief (inp : Art39DoubleTaxationFacts) : Verdict Art39DoubleTaxationResult :=
  if ymd inp.currentFiscalYear 1 1 < art38_39CoveredFrom then .blocked (.beforeCoverage art38_39CoveredFrom)
  else .value (art39Outcome inp)

/-- First fiscal year whose `Art. 40` and `Art. 31` wording the corpus holds. -/
def art40FirstCoveredYear : Nat := 2025

/-- `Art. 40`: a fiscal year before `art40FirstCoveredYear` is before coverage, whatever the other facts say.
    Every other case is `art40LossOutcome`. -/
def evalArt40ForeignPermanentEstablishmentLossIsolation (inp : Art40ForeignPermanentEstablishmentLossFacts) : Verdict Art40ForeignPermanentEstablishmentLossResult :=
  if inp.currentFiscalYear < art40FirstCoveredYear then
    .blocked (.beforeCoverage (ymd art40FirstCoveredYear 1 1))
  else .value (art40LossOutcome inp)

/-!
## 11. Universal Theorems & Kernel-Checked Regression Proofs
-/

/-- Universal theorem (`Art. 33(12)(a)`): Legally established fraud or tax evasion always revokes
    Art. 33 tax neutrality on valid inputs. -/
theorem art33_fraud_revokes_neutrality (inp : Art33CrossBorderReorganizationFacts)
    (hValid : (inp.cashBootLei < 0 || inp.issuedSharesNominalOrAccountingValueLei < 0 ||
      inp.transferredAssetsMarketValueLei < 0 || inp.transferredAssetsTaxValueLei < 0 ||
      inp.priorDeductedReservesTotalLei < 0 || inp.priorDeductedReservesFromForeignPesLei < 0 ||
      inp.priorDeductedReservesFromForeignPesLei > inp.priorDeductedReservesTotalLei ||
      inp.transferorRomanianFiscalLossLei < 0 ||
      inp.transferredAssetRatioPct < 0 || inp.transferredAssetRatioPct > 100 ||
      inp.beneficiaryHoldingInTransferorPct < 0 || inp.beneficiaryHoldingInTransferorPct > 100 ||
      inp.shareholderPriorTaxBasisLei < 0 || inp.shareholderReceivedSharesTaxBasisLei < 0 ||
      inp.shareholderRetainedCedentSharesTaxBasisLei < 0) = false)
    (hFraud : inp.legallyEstablishedFraudOrTaxEvasion = some true) :
    (evalArt33CrossBorderReorganization inp).status = .excludedFraudOrEvasionArt33_12a ∧
    (evalArt33CrossBorderReorganization inp).isTaxNeutral = some false := by
  unfold evalArt33CrossBorderReorganization
  simp [hValid, hFraud, art33MkNonNeutral]

/-- Universal theorem (`Art. 35` sentence 2): A foreign legal person resident in Romania by POEM
    cannot apply Art. 24 without an Annex 1 form, nor Art. 33 without an Annex 3 form. -/
theorem art35_poem_annex_gates (poemOk : Bool) :
    (evalArt35EntityAssimilation {
      entityCategory := .foreignEntityResidentInRomaniaByPoem
      targetArticle := .art24ParentSubsidiaryDividends
      romaniasEffectiveManagementConfirmed := some true
      hasTitleIIAnnex1Form := some false
      hasTitleIIAnnex3Form := some poemOk }).treatedAsRomanianLegalPerson = some false ∧
    (evalArt35EntityAssimilation {
      entityCategory := .foreignEntityResidentInRomaniaByPoem
      targetArticle := .art33EuCrossBorderReorganizations
      romaniasEffectiveManagementConfirmed := some true
      hasTitleIIAnnex1Form := some poemOk
      hasTitleIIAnnex3Form := some false }).treatedAsRomanianLegalPerson = some false := by
  cases poemOk <;> decide

/-- Universal theorem (`Art. 39(5)`): Romanian PE of a non-EU EEA company without an information-exchange
    instrument with Romania is always denied Art. 39(3)-(4) credit on valid inputs. -/
theorem art39_5_non_eu_eea_no_exchange_denies_credit (inp : Art39DoubleTaxationFacts)
    (hValid : (inp.currentFiscalYear < 2016 || inp.foreignTaxPaidYear < 2016 ||
      inp.foreignTaxPaidLei < 0 || inp.totalRomanianCitBeforeCreditLei < 0 ||
      (inp.proofDocumentKind == some .foreignCompetentAuthorityCertificate &&
       inp.foreignAuthorityDoesNotIssueCert == some true)) = false)
    (hKind : inp.taxpayerKind = .romanianPermanentEstablishmentOfNonEuEeaCompany)
    (hNoExch : inp.roHasInfoExchangeWithNonEuEeaResidenceState = some false) :
    (art39Outcome inp).status = .deniedNonEuEeaNoInfoExchangeArt39_5 ∧
    (art39Outcome inp).allowedForeignTaxCreditLei = some 0 := by
  unfold art39Outcome
  simp [hValid, hKind, hNoExch, art39MkDenied]

/-- Universal theorem (`Art. 39(6)`): Ordinary credit cap `min(paid, 16% * pos(base))` never exceeds
    `paid` or `16% * pos(base)` and is always nonnegative for nonnegative `paid`. -/
theorem art39_6_credit_cap_bounds (paid base : Rat) (hPaid : 0 ≤ paid) :
    0 ≤ min paid (cit16 base) ∧
    min paid (cit16 base) ≤ paid ∧
    min paid (cit16 base) ≤ cit16 base := by
  unfold cit16 citRate16 RatUtil.clampNonneg
  grind

/-- Universal theorem (`Art. 40`): FIFO recovery respects the available same-PE profit
    and partitions every loss into recovered, expired and remaining amounts. -/
theorem art40_fifo_conservation (curYear : Nat) :
    ∀ (vs : List Art40PermanentEstablishmentLossVintage) (avail : Rat),
      0 ≤ avail →
      (∀ v ∈ vs, 0 ≤ v.lossAmountLei) →
      let res := art40FifoRecover curYear avail vs
      0 ≤ res.1 ∧ res.1 ≤ avail ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2 ∧
      res.1 + res.2.1 + res.2.2 = (vs.map (·.lossAmountLei)).sum := by
  intro vs
  induction vs with
  | nil =>
      intro avail hAvail _
      simp [art40FifoRecover, hAvail]
      decide +kernel
  | cons v rest ih =>
      intro avail hAvail hPos
      have hv : 0 ≤ v.lossAmountLei := hPos v (by simp)
      have hRest : ∀ x ∈ rest, 0 ≤ x.lossAmountLei := fun x hx => hPos x (by simp [hx])
      simp only [art40FifoRecover, List.map_cons, List.sum_cons]
      by_cases h1 : v.originYear ≥ curYear
      · simp only [h1, ↓reduceIte]
        have h := ih avail hAvail hRest
        rcases hEq : art40FifoRecover curYear avail rest with ⟨u, ex, rem⟩
        rw [hEq] at h
        dsimp only at h ⊢
        grind
      · simp only [h1, ↓reduceIte]
        by_cases h2 : curYear > v.originYear + 5
        · simp only [h2, ↓reduceIte]
          have h := ih avail hAvail hRest
          rcases hEq : art40FifoRecover curYear avail rest with ⟨u, ex, rem⟩
          rw [hEq] at h
          dsimp only at h ⊢
          grind
        · simp only [h2, ↓reduceIte]
          have hUsedLe : min avail v.lossAmountLei ≤ avail := by grind
          have hRemAvail : 0 ≤ avail - min avail v.lossAmountLei := by grind
          have h := ih (avail - min avail v.lossAmountLei) hRemAvail hRest
          rcases hEq : art40FifoRecover curYear (avail - min avail v.lossAmountLei) rest with ⟨u, ex, rem⟩
          rw [hEq] at h
          dsimp only at h ⊢
          grind

/-- Kernel-checked regression battery across all 8 Arts. 33–40 evaluators, boundary conditions,
    and HG 1/2016 worked examples (including pct. 39(6) Country X PE + WHT and pct. 38 real estate). -/
theorem art33_40_kernel_checks :
    -- 1. Art. 33 cross-border partial division: neutral, domestic vs foreign-PE reserve split, 40% loss ratio, >10% vs 10% exact, partial-division shareholder ceiling, foreign EU PE taxing right
    (let r := evalArt33CrossBorderReorganization {
        operationKind := .partialDivision
        involvesRomaniaAndOtherEuMemberState := some true
        allCompaniesMeetAnnex3ResidenceAndAnnex4Cit := some true
        dissolutionWithoutLiquidationSatisfied := none
        proportionalShareIssuanceSatisfied := some true
        transfersIndependentBranchOfActivity := some true
        retainsAtLeastOneBranchInTransferor := some true
        integratedIntoTransferorStatePermanentEstablishment := some true
        acquirerObtainsOrIncreasesMajorityControl := none
        cashBootLei := 10000
        issuedSharesNominalOrAccountingValueLei := 100000
        beneficiaryContinuesTransferorDepreciationRules := some true
        beneficiaryContinuesTransferorGainLossRules := some true
        transferredAssetsMarketValueLei := 500000
        transferredAssetsTaxValueLei := 300000
        priorDeductedReservesTotalLei := 80000
        priorDeductedReservesFromForeignPesLei := 20000
        reservesTakenOverUnderSameConditionsByRoPermanentEstablishment := some true
        transferorRomanianFiscalLossLei := 100000
        transferredAssetRatioPct := 40
        beneficiaryHoldingInTransferorPct := 10
        shareholderPriorTaxBasisLei := 200000
        shareholderReceivedSharesTaxBasisLei := 80000
        shareholderRetainedCedentSharesTaxBasisLei := 120000
        includesTransferredForeignEuPermanentEstablishment := true
        beneficiaryEuMemberStateId := some 276
        legallyEstablishedFraudOrTaxEvasion := some false
        losesEmployeeBoardRepresentation := some false
        equivalentEuEmployeeRepRulesApply := none };
      r.status = .neutralQualified ∧
      r.immediateTaxableCapitalGainLei = some 0 ∧
      r.roPermanentEstablishmentTakeoverEligibleReservesLei = some 60000 ∧
      r.excludedForeignPermanentEstablishmentReservesLei = some 20000 ∧
      r.roPermanentEstablishmentRecoverableFiscalLossLei = some 40000 ∧
      r.transferorRetainedFiscalLossLei = some 60000 ∧
      r.cancellationGainExemptArt33_7 = some false ∧
      r.shareholderExchangeNeutralArt33_8 = some true ∧
      r.foreignEuPermanentEstablishmentTaxedByBeneficiaryMemberStateArt33_10 = some true ∧
      r.taxingMemberStateIdArt33_10 = some 276) ∧
    -- 2. Art. 33(11) SE registered office move: RO PE neutral, non-PE gain outside neutrality, shareholder non-taxation
    (let m := evalArt33SeSceOfficeTransfer {
        entityType := .societasEuropaeaReg2157_2001
        movesRegisteredOfficeFromRoToOtherEuState := some true
        withoutLiquidationOrNewCompanyCreation := some true
        roPermanentEstablishmentAssetsMarketValueLei := 400000
        roPermanentEstablishmentAssetsTaxValueLei := 250000
        nonPermanentEstablishmentTransferredAssetsMarketValueLei := 150000
        nonPermanentEstablishmentTransferredAssetsTaxValueLei := 100000
        roPermanentEstablishmentAssetsEffectivelyConnectedAndContributeToRoTaxBase := some true
        continuesDepreciationAndGainLossAsIfNoMove := some true
        priorDeductedReservesTotalLei := 50000
        priorDeductedReservesFromForeignPesLei := 10000
        reservesKeptUnderSameConditionsInRoPermanentEstablishment := some true
        seSceRomanianFiscalLossLei := 75000 };
      m.status = .neutralForRomanianPermanentEstablishmentAssetsArt33_11 ∧
      m.roPermanentEstablishmentCarryoverTaxBasisLei = some 250000 ∧
      m.nonPermanentEstablishmentGainOutsideArt33_11NeutralityLei = some 50000 ∧
      m.roPermanentEstablishmentTakeoverEligibleReservesLei = some 40000 ∧
      m.roPermanentEstablishmentRecoverableFiscalLossLei = some 75000 ∧
      m.shareholderTaxTriggeredArt33_11e = some false) ∧
    -- 3. Art. 34(1)-(2) domestic association 60/40 allocation + decont inclusion
    (let a := evalArt34AssociationFiscalResult {
        associationKind := .domesticWithoutLegalPersonalityArt34_1_2
        allPartnersRomanianOrArt35LegalPersons := some true
        focusPartnerIsRomanianOrArt35LegalPerson := some true
        domesticPartnerSharesPct := [60, 40]
        focusPartnerIndex := 0
        associationTotalRevenuesLei := 500000
        associationTotalExpensesLei := 300000
        transmittedViaAccountingSettlementStatement := some true
        designatedAssociateHoldsSupportingDocs := some true
        focusPartnerOwnFiscalResultBeforeAssocLei := 50000
        foreignInclusionBasisArt34_3 := none
        foreignAttributedRevenuesLei := 0
        foreignAttributedExpensesLei := 0
        foreignProfitDistributionReceivedLei := 0
        foreignProfitTaxPaidAbroadLei := 0 };
      a.status = .allocatedAndIncludedInTaxableProfit ∧
      a.partnerAllocatedRevenueLei = some 300000 ∧
      a.partnerAllocatedExpenseLei = some 180000 ∧
      a.partnerTotalFiscalResultLei = some 170000 ∧
      a.partnerEstimatedCit16Lei = some 27200) ∧
    -- 4. Art. 35 POEM Annex 1 / Annex 3 gates
    (evalArt35EntityAssimilation {
        entityCategory := .foreignEntityResidentInRomaniaByPoem
        targetArticle := .art24ParentSubsidiaryDividends
        romaniasEffectiveManagementConfirmed := some true
        hasTitleIIAnnex1Form := some true
        hasTitleIIAnnex3Form := none }).status = .assimilatedWithAnnexFormVerified ∧
    -- 5. Arts. 36-37 multi-PE with Art. 37(5) VAT fixed establishment auto-designation
    (let p := evalArt36And37RomanianPermanentEstablishmentCit {
        activityStage := .establishedOngoingPermanentEstablishment
        foreignOwnerId := 10
        chosenDesignatedPermanentEstablishmentId := some 1
        permanentEstablishmentSites := [
          ⟨1, 10, false, 300000, 50000, 180000, 20000, 0, 10000, 0, 0⟩,
          ⟨2, 10, true,  200000, 0,     150000, 0,     0, 0,     0, 20000⟩
        ]
        priorYearCarryoverAttributableRevenuesLei := 0
        priorYearCarryoverAttributableExpensesLei := 0
        priorTitleVIWithholdingPaidBeforeRegLei := 0
        priorTitleVIWithholdingPaymentVerified := none };
      p.status = .calculatedVatFixedEstAutoDesignatedArt37_5 ∧
      p.designatedPermanentEstablishmentId = some 2 ∧
      p.designatedByVatFixedEstRuleArt37_5 = some true ∧
      p.consolidatedAttributableRevenuesLei = some 500000 ∧
      p.consolidatedAttributableExpensesLei = some 330000 ∧
      p.consolidatedFiscalResultLei = some 200000 ∧
      p.netCitPayableLei = some 32000) ∧
    -- 6. Art. 38(1)-(2) Romanian real estate sale (HG pct. 38(2)) + Art. 41 quarterly + June 25 D101 due date
    (let s := art38Outcome {
        fiscalYear := 2025
        sourceCategory := .realEstateSaleArt38_1a
        grossProceedsOrRevenueLei := 1000000
        acquisitionOrImprovementCostLei := 700000
        accumulatedTaxDepreciationLei := 100000
        commissionsFeesOrRelatedExpensesLei := 50000
        rentalSubjectToTitleVIWithholding := none
        art23iExemptionConditionsMet := none
        treatyResidenceCertificateProvided := none
        romaniaHasTreatyWithResidenceState := none
        treatyGrantsRomaniaTaxingRight := none };
      s.status = .taxableCitDueMustDeclareArt41_42 ∧
      s.fiscalResultLei = some 350000 ∧
      s.citDue16Lei = some 56000 ∧
      s.mustDeclareAndPayCitArt38_2 = some true ∧
      s.quarterlyD100ObligationAppliesArt41 = some true) ∧
    -- 7. Art. 39(1)-(7): HG pct. 39(6) Country X PE credit cap (80k -> 12,800)
    (let cPe := art39Outcome {
        currentFiscalYear := 2025
        foreignTaxPaidYear := 2025
        taxpayerKind := .romanianLegalPersonOrArt35
        incomeChannel := .foreignPermanentEstablishmentProfit
        treatyMethod := some .creditMethodUnderTreaty
        foreignStateMayTaxUnderTreaty := some true
        sourceStateIsOtherEuOrEeaState := none
        incomeTaxedInBothRoAndSourceState := none
        roHasInfoExchangeWithNonEuEeaResidenceState := none
        proofDocumentKind := some .foreignCompetentAuthorityCertificate
        foreignAuthorityDoesNotIssueCert := none
        certificateReceivedAfterInitialD101Filing := false
        foreignPermanentEstablishmentProfitAlreadyExcludedUnderArt23n := none
        roRulesForeignTaxableBaseLei := 80000
        foreignTaxPaidLei := 30000
        totalRomanianCitBeforeCreditLei := 160000 };
      cPe.status = .creditGrantedArt39_2_6 ∧
      cPe.allowedForeignTaxCreditLei = some 12800 ∧
      cPe.unusedForeignTaxNonCarryforwardLei = some 17200) ∧
    -- 8. Art. 40 ring-fenced PE loss isolation (FY 2025: HG pct. 40 + Art. 31 70% cap -> 35k of 50k used, 2019 expired, domestic 200k untouched)
    (let l := art40LossOutcome {
        currentFiscalYear := 2025
        targetPermanentEstablishmentId := 1
        targetSourceCountryId := 840
        permanentEstablishmentStateIsEuMember := some false
        permanentEstablishmentStateIsEftaMember := some false
        romaniaHasTreatyWithPermanentEstablishmentState := some true
        targetPermanentEstablishmentSameSourceTaxableProfitLei := 50000
        otherPesAndDomesticRoProfitLei := 200000
        lossVintages := [
          ⟨1, 840, 2019, 30000⟩,
          ⟨1, 840, 2021, 70000⟩,
          ⟨2, 840, 2022, 40000⟩
        ] };
      l.status = .ringFencedRecoveredSamePermanentEstablishmentOnlyArt40 ∧
      l.samePermanentEstablishmentRecoveryCapAppliedPct = some 70 ∧
      l.offsetAgainstSamePermanentEstablishmentProfitLei = some 35000 ∧
      l.offsetAgainstOtherPermanentEstablishmentOrDomesticRoLei = some 0 ∧
      l.remainingOtherPermanentEstablishmentAndDomesticProfitLei = some 200000 ∧
      l.expiredVintagesDroppedLei = some 30000 ∧
      l.otherPermanentEstablishmentOrCountryVintagesExcludedLei = some 40000 ∧
      l.remainingCarryforwardSamePermanentEstablishmentLei = some 35000 ∧
      l.remainingTargetPermanentEstablishmentTaxableProfitLei = some 15000) := by
  constructor <;> decide +kernel

/-- Kernel-checked regressions for ALL 6 blocking findings (F1–F6) from neon-7 cross-validation audit `neon7_crossval_art33_40.md`. -/
theorem art33_40_7_crossval_checks :
    -- F1: zero-shares cash-boot bypass rejected; transferOfAssets ignores shareholder basis; dissolved non-neutral retains 0 loss; decisive disqualifier precedes missing fraud; SE move omits Art. 33(12)
    (let zeroShares := evalArt33CrossBorderReorganization {
        operationKind := .mergerAbsorptionOrNewCo
        involvesRomaniaAndOtherEuMemberState := some true
        allCompaniesMeetAnnex3ResidenceAndAnnex4Cit := some true
        dissolutionWithoutLiquidationSatisfied := some true
        proportionalShareIssuanceSatisfied := none
        transfersIndependentBranchOfActivity := none
        retainsAtLeastOneBranchInTransferor := none
        integratedIntoTransferorStatePermanentEstablishment := some true
        acquirerObtainsOrIncreasesMajorityControl := none
        cashBootLei := 0
        issuedSharesNominalOrAccountingValueLei := 0
        beneficiaryContinuesTransferorDepreciationRules := some true
        beneficiaryContinuesTransferorGainLossRules := some true
        transferredAssetsMarketValueLei := 500000
        transferredAssetsTaxValueLei := 300000
        priorDeductedReservesTotalLei := 0
        priorDeductedReservesFromForeignPesLei := 0
        reservesTakenOverUnderSameConditionsByRoPermanentEstablishment := none
        transferorRomanianFiscalLossLei := 100000
        transferredAssetRatioPct := 100
        beneficiaryHoldingInTransferorPct := 0
        shareholderPriorTaxBasisLei := 100000
        shareholderReceivedSharesTaxBasisLei := 100000
        shareholderRetainedCedentSharesTaxBasisLei := 0
        includesTransferredForeignEuPermanentEstablishment := false
        beneficiaryEuMemberStateId := none
        legallyEstablishedFraudOrTaxEvasion := none
        losesEmployeeBoardRepresentation := none
        equivalentEuEmployeeRepRulesApply := none };
      zeroShares.status = .ineligibleOperationConditionsOrCashBootArt33_2 ∧
      zeroShares.transferorRetainedFiscalLossLei = some 0) ∧
    (let assetTx := evalArt33CrossBorderReorganization {
        operationKind := .transferOfAssets
        involvesRomaniaAndOtherEuMemberState := some true
        allCompaniesMeetAnnex3ResidenceAndAnnex4Cit := some true
        dissolutionWithoutLiquidationSatisfied := none
        proportionalShareIssuanceSatisfied := none
        transfersIndependentBranchOfActivity := some true
        retainsAtLeastOneBranchInTransferor := none
        integratedIntoTransferorStatePermanentEstablishment := some true
        acquirerObtainsOrIncreasesMajorityControl := none
        cashBootLei := 0
        issuedSharesNominalOrAccountingValueLei := 100000
        beneficiaryContinuesTransferorDepreciationRules := some true
        beneficiaryContinuesTransferorGainLossRules := some true
        transferredAssetsMarketValueLei := 500000
        transferredAssetsTaxValueLei := 300000
        priorDeductedReservesTotalLei := 0
        priorDeductedReservesFromForeignPesLei := 0
        reservesTakenOverUnderSameConditionsByRoPermanentEstablishment := none
        transferorRomanianFiscalLossLei := 100000
        transferredAssetRatioPct := 40
        beneficiaryHoldingInTransferorPct := 0
        shareholderPriorTaxBasisLei := 0
        shareholderReceivedSharesTaxBasisLei := 999999
        shareholderRetainedCedentSharesTaxBasisLei := 0
        includesTransferredForeignEuPermanentEstablishment := false
        beneficiaryEuMemberStateId := none
        legallyEstablishedFraudOrTaxEvasion := some false
        losesEmployeeBoardRepresentation := some false
        equivalentEuEmployeeRepRulesApply := none };
      assetTx.status = .neutralQualified ∧
      assetTx.shareholderExchangeNeutralArt33_8 = none) ∧
    -- F2: Art. 34(3) Romanian SRL + German GmbH (allPartners=false, focus=true) allowed; simultaneous flows + distribution rejected as conflict
    (let roDe := evalArt34AssociationFiscalResult {
        associationKind := .foreignWithLegalPersonalityArt34_3
        allPartnersRomanianOrArt35LegalPersons := some false
        focusPartnerIsRomanianOrArt35LegalPerson := some true
        domesticPartnerSharesPct := []
        focusPartnerIndex := 0
        associationTotalRevenuesLei := 0
        associationTotalExpensesLei := 0
        transmittedViaAccountingSettlementStatement := none
        designatedAssociateHoldsSupportingDocs := none
        focusPartnerOwnFiscalResultBeforeAssocLei := 50000
        foreignInclusionBasisArt34_3 := some .attributedRevenuesAndExpenses
        foreignAttributedRevenuesLei := 120000
        foreignAttributedExpensesLei := 20000
        foreignProfitDistributionReceivedLei := 0
        foreignProfitTaxPaidAbroadLei := 15000 };
      let dbl := evalArt34AssociationFiscalResult {
        associationKind := .foreignWithLegalPersonalityArt34_3
        allPartnersRomanianOrArt35LegalPersons := some false
        focusPartnerIsRomanianOrArt35LegalPerson := some true
        domesticPartnerSharesPct := []
        focusPartnerIndex := 0
        associationTotalRevenuesLei := 0
        associationTotalExpensesLei := 0
        transmittedViaAccountingSettlementStatement := none
        designatedAssociateHoldsSupportingDocs := none
        focusPartnerOwnFiscalResultBeforeAssocLei := 50000
        foreignInclusionBasisArt34_3 := none
        foreignAttributedRevenuesLei := 120000
        foreignAttributedExpensesLei := 20000
        foreignProfitDistributionReceivedLei := 30000
        foreignProfitTaxPaidAbroadLei := 15000 };
      roDe.status = .foreignAssociationIncludedInFiscalResult ∧
      roDe.partnerNetAssociationEffectLei = some 100000 ∧
      dbl.status = .conflictForeignInclusionBasisArt34_3) ∧
    -- F3: Art. 36(4) sentence 2 credits verified Title VI WHT on single-year establishedOngoingPermanentEstablishment; invalid chosenDesignatedPermanentEstablishmentId=999 rejected even with VAT FE
    (let singleYr := evalArt36And37RomanianPermanentEstablishmentCit {
        activityStage := .establishedOngoingPermanentEstablishment
        foreignOwnerId := 10
        chosenDesignatedPermanentEstablishmentId := none
        permanentEstablishmentSites := [⟨1, 10, false, 300000, 0, 100000, 0, 0, 0, 0, 0⟩]
        priorYearCarryoverAttributableRevenuesLei := 0
        priorYearCarryoverAttributableExpensesLei := 0
        priorTitleVIWithholdingPaidBeforeRegLei := 15000
        priorTitleVIWithholdingPaymentVerified := some true };
      let badChoice := evalArt36And37RomanianPermanentEstablishmentCit {
        activityStage := .establishedOngoingPermanentEstablishment
        foreignOwnerId := 10
        chosenDesignatedPermanentEstablishmentId := some 999
        permanentEstablishmentSites := [⟨2, 10, true, 200000, 0, 100000, 0, 0, 0, 0, 0⟩]
        priorYearCarryoverAttributableRevenuesLei := 0
        priorYearCarryoverAttributableExpensesLei := 0
        priorTitleVIWithholdingPaidBeforeRegLei := 0
        priorTitleVIWithholdingPaymentVerified := none };
      singleYr.creditedPriorTitleVIWithholdingLei = some 15000 ∧
      singleYr.netCitPayableLei = some 17000 ∧
      badChoice.status = .invalidInputs) ∧
    -- F4: Art. 39(7) with noSupportingDocument does NOT reduce CIT; alreadyExcluded=true does NOT double-exempt; WHT exemption returns dedicated status
    (let noCert := art39Outcome {
        currentFiscalYear := 2025
        foreignTaxPaidYear := 2025
        taxpayerKind := .romanianLegalPersonOrArt35
        incomeChannel := .foreignPermanentEstablishmentProfit
        treatyMethod := some .exemptionMethodUnderTreaty
        foreignStateMayTaxUnderTreaty := some true
        sourceStateIsOtherEuOrEeaState := none
        incomeTaxedInBothRoAndSourceState := none
        roHasInfoExchangeWithNonEuEeaResidenceState := none
        proofDocumentKind := some .noSupportingDocument
        foreignAuthorityDoesNotIssueCert := none
        certificateReceivedAfterInitialD101Filing := true
        foreignPermanentEstablishmentProfitAlreadyExcludedUnderArt23n := some false
        roRulesForeignTaxableBaseLei := 80000
        foreignTaxPaidLei := 30000
        totalRomanianCitBeforeCreditLei := 160000 };
      let alreadyEx := art39Outcome {
        currentFiscalYear := 2025
        foreignTaxPaidYear := 2025
        taxpayerKind := .romanianLegalPersonOrArt35
        incomeChannel := .foreignPermanentEstablishmentProfit
        treatyMethod := some .exemptionMethodUnderTreaty
        foreignStateMayTaxUnderTreaty := some true
        sourceStateIsOtherEuOrEeaState := none
        incomeTaxedInBothRoAndSourceState := none
        roHasInfoExchangeWithNonEuEeaResidenceState := none
        proofDocumentKind := some .foreignCompetentAuthorityCertificate
        foreignAuthorityDoesNotIssueCert := none
        certificateReceivedAfterInitialD101Filing := false
        foreignPermanentEstablishmentProfitAlreadyExcludedUnderArt23n := some true
        roRulesForeignTaxableBaseLei := 80000
        foreignTaxPaidLei := 30000
        totalRomanianCitBeforeCreditLei := 147200 };
      let whtEx := art39Outcome {
        currentFiscalYear := 2025
        foreignTaxPaidYear := 2025
        taxpayerKind := .romanianLegalPersonOrArt35
        incomeChannel := .foreignWithholdingTaxIncome
        treatyMethod := some .exemptionMethodUnderTreaty
        foreignStateMayTaxUnderTreaty := some true
        sourceStateIsOtherEuOrEeaState := none
        incomeTaxedInBothRoAndSourceState := none
        roHasInfoExchangeWithNonEuEeaResidenceState := none
        proofDocumentKind := some .foreignCompetentAuthorityCertificate
        foreignAuthorityDoesNotIssueCert := none
        certificateReceivedAfterInitialD101Filing := false
        foreignPermanentEstablishmentProfitAlreadyExcludedUnderArt23n := none
        roRulesForeignTaxableBaseLei := 80000
        foreignTaxPaidLei := 8000
        totalRomanianCitBeforeCreditLei := 160000 };
      noCert.status = .exemptForeignPermanentEstablishmentPendingHgCertArt39_7 ∧
      noCert.exemptionEligibleArt39_7 = some false ∧
      noCert.netRomanianCitAfterReliefLei = some 160000 ∧
      noCert.requiresRectifyingD101HgPct39_4 = some false ∧
      alreadyEx.status = .exemptForeignPermanentEstablishmentProfitArt39_7 ∧
      alreadyEx.netRomanianCitAfterReliefLei = some 147200 ∧
      whtEx.status = .exemptionMethodNotApplicableToWithholdingChannelArt39_7) ∧
    -- F5: Art. 40 rejects future vintage (2030 in 2025); a fiscal year before 2025 is before coverage
    (let fut := art40LossOutcome {
        currentFiscalYear := 2025
        targetPermanentEstablishmentId := 1
        targetSourceCountryId := 840
        permanentEstablishmentStateIsEuMember := some false
        permanentEstablishmentStateIsEftaMember := some false
        romaniaHasTreatyWithPermanentEstablishmentState := some true
        targetPermanentEstablishmentSameSourceTaxableProfitLei := 50000
        otherPesAndDomesticRoProfitLei := 100000
        lossVintages := [⟨1, 840, 2030, 100000⟩] };
      let pre24 := evalArt40ForeignPermanentEstablishmentLossIsolation {
        currentFiscalYear := 2023
        targetPermanentEstablishmentId := 1
        targetSourceCountryId := 840
        permanentEstablishmentStateIsEuMember := some false
        permanentEstablishmentStateIsEftaMember := some false
        romaniaHasTreatyWithPermanentEstablishmentState := some true
        targetPermanentEstablishmentSameSourceTaxableProfitLei := 50000
        otherPesAndDomesticRoProfitLei := 100000
        lossVintages := [⟨1, 840, 2021, 70000⟩] };
      fut.status = .invalidInputsOrUnsortedVintages ∧
      pre24 = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    -- F6: Art. 38 pre-2021 uses March 25 & ignores depreciation on rental; Art. 35 short-circuits otherArticle & clears annex flags on POEM=false
    (let y2020 := art38Outcome {
        fiscalYear := 2020
        sourceCategory := .realEstateRentalOrUseArt38_1a
        grossProceedsOrRevenueLei := 100000
        acquisitionOrImprovementCostLei := 0
        accumulatedTaxDepreciationLei := 5000
        commissionsFeesOrRelatedExpensesLei := 20000
        rentalSubjectToTitleVIWithholding := some false
        art23iExemptionConditionsMet := none
        treatyResidenceCertificateProvided := none
        romaniaHasTreatyWithResidenceState := none
        treatyGrantsRomaniaTaxingRight := none };
      let a35Out := evalArt35EntityAssimilation {
        entityCategory := .foreignEntityResidentInRomaniaByPoem
        targetArticle := .otherArticleOutsideArt35List
        romaniasEffectiveManagementConfirmed := none
        hasTitleIIAnnex1Form := none
        hasTitleIIAnnex3Form := none };
      let a35No := evalArt35EntityAssimilation {
        entityCategory := .foreignEntityResidentInRomaniaByPoem
        targetArticle := .art24ParentSubsidiaryDividends
        romaniasEffectiveManagementConfirmed := some false
        hasTitleIIAnnex1Form := none
        hasTitleIIAnnex3Form := none };
      y2020.status = .taxableCitDueMustDeclareArt41_42 ∧
      y2020.annualD101NominalDueDay = some (ymd 2021 3 25) ∧
      y2020.annualD101AdjustedDueDay = none ∧
      a35Out.status = .notCoveredByArt35EntityOrArticle ∧
      a35No.status = .notCoveredByArt35EntityOrArticle ∧
      a35No.annex1FormRequired = some false) := by
  decide +kernel

/-- `Art. 38` and `Art. 39`: a fiscal year 2024 is before coverage, whatever the other facts say, and the same
    facts in 2025 give the computed tax and credit. -/
theorem art38_39_follow_coverage :
    let sale (y : Nat) : Art38ForeignDirectSourceFacts := {
        fiscalYear := y
        sourceCategory := .realEstateSaleArt38_1a
        grossProceedsOrRevenueLei := 1000000
        acquisitionOrImprovementCostLei := 700000
        accumulatedTaxDepreciationLei := 100000
        commissionsFeesOrRelatedExpensesLei := 50000
        rentalSubjectToTitleVIWithholding := none
        art23iExemptionConditionsMet := none
        treatyResidenceCertificateProvided := none
        romaniaHasTreatyWithResidenceState := none
        treatyGrantsRomaniaTaxingRight := none }
    let credit (y : Nat) : Art39DoubleTaxationFacts := {
        currentFiscalYear := y
        foreignTaxPaidYear := y
        taxpayerKind := .romanianLegalPersonOrArt35
        incomeChannel := .foreignPermanentEstablishmentProfit
        treatyMethod := some .creditMethodUnderTreaty
        foreignStateMayTaxUnderTreaty := some true
        sourceStateIsOtherEuOrEeaState := none
        incomeTaxedInBothRoAndSourceState := none
        roHasInfoExchangeWithNonEuEeaResidenceState := none
        proofDocumentKind := some .foreignCompetentAuthorityCertificate
        foreignAuthorityDoesNotIssueCert := none
        certificateReceivedAfterInitialD101Filing := false
        foreignPermanentEstablishmentProfitAlreadyExcludedUnderArt23n := none
        roRulesForeignTaxableBaseLei := 80000
        foreignTaxPaidLei := 30000
        totalRomanianCitBeforeCreditLei := 160000 }
    (evalArt38ForeignDirectSourceCit (sale 2024)).map (·.citDue16Lei) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt38ForeignDirectSourceCit (sale 2025)).map (·.citDue16Lei) = .value (some 56000) ∧
    (evalArt39DoubleTaxationRelief (credit 2024)).map (·.allowedForeignTaxCreditLei) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt39DoubleTaxationRelief (credit 2025)).map (·.allowedForeignTaxCreditLei) = .value (some 12800) := by
  decide +kernel

/-- The gates of `Art. 38` and `Art. 39` change nothing for a fiscal year that starts on or after
    `art38_39CoveredFrom`: there the public rules answer what `art38Outcome` and `art39Outcome` answer, so every
    theorem about those outcomes holds for the public rules over covered years. -/
theorem art38_39_covered_years_keep_their_outcome (inp : Art38ForeignDirectSourceFacts)
    (relief : Art39DoubleTaxationFacts) (h38 : art38_39CoveredFrom ≤ ymd inp.fiscalYear 1 1)
    (h39 : art38_39CoveredFrom ≤ ymd relief.currentFiscalYear 1 1) :
    evalArt38ForeignDirectSourceCit inp = .value (art38Outcome inp) ∧
    evalArt39DoubleTaxationRelief relief = .value (art39Outcome relief) := by
  simp [evalArt38ForeignDirectSourceCit, evalArt39DoubleTaxationRelief, Int.not_lt.mpr h38, Int.not_lt.mpr h39]

/-- Kernel-checked missing-fact reporting across all 8 Arts. 33–40 rules. -/
theorem art33_40_missing_facts_examples :
    (evalArt33CrossBorderReorganization {
        operationKind := .shareExchange
        involvesRomaniaAndOtherEuMemberState := some true
        allCompaniesMeetAnnex3ResidenceAndAnnex4Cit := some true
        dissolutionWithoutLiquidationSatisfied := none
        proportionalShareIssuanceSatisfied := none
        transfersIndependentBranchOfActivity := none
        retainsAtLeastOneBranchInTransferor := none
        integratedIntoTransferorStatePermanentEstablishment := none
        acquirerObtainsOrIncreasesMajorityControl := none
        cashBootLei := 0
        issuedSharesNominalOrAccountingValueLei := 100000
        beneficiaryContinuesTransferorDepreciationRules := none
        beneficiaryContinuesTransferorGainLossRules := none
        transferredAssetsMarketValueLei := 0
        transferredAssetsTaxValueLei := 0
        priorDeductedReservesTotalLei := 0
        priorDeductedReservesFromForeignPesLei := 0
        reservesTakenOverUnderSameConditionsByRoPermanentEstablishment := none
        transferorRomanianFiscalLossLei := 0
        transferredAssetRatioPct := 0
        beneficiaryHoldingInTransferorPct := 0
        shareholderPriorTaxBasisLei := 100000
        shareholderReceivedSharesTaxBasisLei := 100000
        shareholderRetainedCedentSharesTaxBasisLei := 0
        includesTransferredForeignEuPermanentEstablishment := false
        beneficiaryEuMemberStateId := none
        legallyEstablishedFraudOrTaxEvasion := some false
        losesEmployeeBoardRepresentation := some false
        equivalentEuEmployeeRepRulesApply := none }).missingFacts =
      [.inputFact "inp_acquirer_obtains_or_increases_majority_control" []] ∧
    (evalArt33SeSceOfficeTransfer {
        entityType := .societasEuropaeaReg2157_2001
        movesRegisteredOfficeFromRoToOtherEuState := some true
        withoutLiquidationOrNewCompanyCreation := some true
        roPermanentEstablishmentAssetsMarketValueLei := 400000
        roPermanentEstablishmentAssetsTaxValueLei := 250000
        nonPermanentEstablishmentTransferredAssetsMarketValueLei := 0
        nonPermanentEstablishmentTransferredAssetsTaxValueLei := 0
        roPermanentEstablishmentAssetsEffectivelyConnectedAndContributeToRoTaxBase := some true
        continuesDepreciationAndGainLossAsIfNoMove := none
        priorDeductedReservesTotalLei := 0
        priorDeductedReservesFromForeignPesLei := 0
        reservesKeptUnderSameConditionsInRoPermanentEstablishment := none
        seSceRomanianFiscalLossLei := 0 }).missingFacts =
      [.inputFact "inp_continues_depreciation_and_gain_loss_as_if_no_move" []] ∧
    (evalArt34AssociationFiscalResult {
        associationKind := .domesticWithoutLegalPersonalityArt34_1_2
        allPartnersRomanianOrArt35LegalPersons := some true
        focusPartnerIsRomanianOrArt35LegalPerson := some true
        domesticPartnerSharesPct := [60, 40]
        focusPartnerIndex := 0
        associationTotalRevenuesLei := 100000
        associationTotalExpensesLei := 50000
        transmittedViaAccountingSettlementStatement := none
        designatedAssociateHoldsSupportingDocs := some true
        focusPartnerOwnFiscalResultBeforeAssocLei := 0
        foreignInclusionBasisArt34_3 := none
        foreignAttributedRevenuesLei := 0
        foreignAttributedExpensesLei := 0
        foreignProfitDistributionReceivedLei := 0
        foreignProfitTaxPaidAbroadLei := 0 }).missingFacts =
      [.inputFact "inp_transmitted_via_accounting_settlement_statement" []] ∧
    (evalArt35EntityAssimilation {
        entityCategory := .foreignEntityResidentInRomaniaByPoem
        targetArticle := .art24ParentSubsidiaryDividends
        romaniasEffectiveManagementConfirmed := some true
        hasTitleIIAnnex1Form := none
        hasTitleIIAnnex3Form := none }).missingFacts =
      [.inputFact "inp_has_title_ii_annex1_form" []] ∧
    (evalArt36And37RomanianPermanentEstablishmentCit {
        activityStage := .establishedOngoingPermanentEstablishment
        foreignOwnerId := 10
        chosenDesignatedPermanentEstablishmentId := none
        permanentEstablishmentSites := [
          ⟨1, 10, false, 100000, 0, 50000, 0, 0, 0, 0, 0⟩,
          ⟨2, 10, false, 100000, 0, 50000, 0, 0, 0, 0, 0⟩
        ]
        priorYearCarryoverAttributableRevenuesLei := 0
        priorYearCarryoverAttributableExpensesLei := 0
        priorTitleVIWithholdingPaidBeforeRegLei := 0
        priorTitleVIWithholdingPaymentVerified := none }).missingFacts =
      [.inputFact "inp_chosen_designated_permanent_establishment_id" []] ∧
    (art38Outcome {
        fiscalYear := 2025
        sourceCategory := .realEstateRentalOrUseArt38_1a
        grossProceedsOrRevenueLei := 100000
        acquisitionOrImprovementCostLei := 0
        accumulatedTaxDepreciationLei := 0
        commissionsFeesOrRelatedExpensesLei := 20000
        rentalSubjectToTitleVIWithholding := none
        art23iExemptionConditionsMet := none
        treatyResidenceCertificateProvided := none
        romaniaHasTreatyWithResidenceState := none
        treatyGrantsRomaniaTaxingRight := none }).missingFacts =
      [.inputFact "inp_rental_subject_to_title_vi_withholding" []] ∧
    (art39Outcome {
        currentFiscalYear := 2025
        foreignTaxPaidYear := 2025
        taxpayerKind := .romanianLegalPersonOrArt35
        incomeChannel := .foreignPermanentEstablishmentProfit
        treatyMethod := some .creditMethodUnderTreaty
        foreignStateMayTaxUnderTreaty := some true
        sourceStateIsOtherEuOrEeaState := none
        incomeTaxedInBothRoAndSourceState := none
        roHasInfoExchangeWithNonEuEeaResidenceState := none
        proofDocumentKind := none
        foreignAuthorityDoesNotIssueCert := none
        certificateReceivedAfterInitialD101Filing := false
        foreignPermanentEstablishmentProfitAlreadyExcludedUnderArt23n := none
        roRulesForeignTaxableBaseLei := 80000
        foreignTaxPaidLei := 10000
        totalRomanianCitBeforeCreditLei := 100000 }).missingFacts =
      [.inputFact "inp_proof_document_kind" []] ∧
    (art40LossOutcome {
        currentFiscalYear := 2025
        targetPermanentEstablishmentId := 1
        targetSourceCountryId := 840
        permanentEstablishmentStateIsEuMember := none
        permanentEstablishmentStateIsEftaMember := some false
        romaniaHasTreatyWithPermanentEstablishmentState := some true
        targetPermanentEstablishmentSameSourceTaxableProfitLei := 50000
        otherPesAndDomesticRoProfitLei := 100000
        lossVintages := [] }).missingFacts =
      [.inputFact "inp_permanent_establishment_state_is_eu_member" []] := by
  decide +kernel

end RoFiscal.Articles.Art33_40
