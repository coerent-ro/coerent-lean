-- ABOUTME: Gold verified Lean 4 module for Fiscal Code Arts. 116, 119, 125, 130, and 131 (Title IV).
-- ABOUTME: Models other-source D212 & in-kind/instalment claims, annual net capital gains & 70% 5-year carryforward, unincorporated associations, foreign-source taxation, and Art. 131 foreign tax credit/exemption with BNR FX & triangulation.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Articles.Art84
import RoFiscal.Articles.Art94_97
import RoFiscal.Articles.Art133
import RoFiscal.Articles.Art168
import RoFiscal.Parameters.Companies
import RoFiscal.Parameters.Income
import RoFiscal.Parameters.Investment
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.PitSscResidual

inductive TreatyReliefMethod where
  | creditMethod
  | exemptionMethod
  | noTreatyInForce
deriving DecidableEq, Repr

end RoFiscal.Articles.PitSscResidual

namespace RoFiscal.Articles.CapitalGains

open RoFiscal.Core

/-- Statutory carryforward horizon (`Art. 119(2),(3)(a),(4)`): `5` consecutive fiscal years (from 2024+). -/
def art119CarryforwardYears : Nat := 5

/-- Statutory carryforward horizon by loss origin year (`7` years for `≤ 2023` per `Art. 133(27)`,
    `5` years for `≥ 2024` per `Art. 119(2),(4)`). -/
def carryforwardHorizonYears (lossYear : Nat) : Nat :=
  if lossYear ≤ 2023 then art133_27LegacyCarryforwardYears else art119CarryforwardYears

/-- Statutory annual offset cap (`Art. 119(2),(4)` & `Art. 133(27)`): `70%` of current-year annual net gain. -/
def art119OffsetCapRate : Rate := rate70Pct

/-! ### Crypto / Virtual Currency (`Art. 114(2) lit. m)` & `Art. 116(2^1)`) -/

/-- Single virtual-currency transaction (`Art. 116(2^1)`). Zero defaults! -/
structure VirtualCurrencySale where
  salePriceBani : Int
  acquisitionPriceBani : Int
  directFeesBani : Int
deriving DecidableEq, Repr

def evalGainOnVirtualCurrencySaleBani (tx : VirtualCurrencySale) : Int :=
  intMaxZero (tx.salePriceBani - tx.acquisitionPriceBani - tx.directFeesBani)

-- A representative for the annual calculation, not a claim about transaction prices.
def virtualCurrencySaleFromNetGain (gainBani : Int) : VirtualCurrencySale :=
  { salePriceBani := gainBani, acquisitionPriceBani := 0, directFeesBani := 0 }

theorem virtualCurrencySaleFromNetGain_equiv (tx : VirtualCurrencySale) :
    evalGainOnVirtualCurrencySaleBani (virtualCurrencySaleFromNetGain
      (tx.salePriceBani - tx.acquisitionPriceBani - tx.directFeesBani)) =
    evalGainOnVirtualCurrencySaleBani tx := by
  simp [evalGainOnVirtualCurrencySaleBani, virtualCurrencySaleFromNetGain]

/-- The rate in force on gains from transfers of virtual currency in an income year, read from the
    dated schedule `virtualCurrencyGainTaxRate` on 1 January of that year: `10%` for gains of 2025
    (`Art. 116(2) lit. c)` as in force during 2025) and `16%` for gains from 1 January 2026
    (`Legea 239/2025 Art. XII pct. 13-14`, `Art. XIII alin. (2) lit. d)`). A year before the schedule
    starts blocks with `.beforeCoverage`. -/
def evalVirtualCurrencyGainsTaxRate (incomeYear : Nat) : Verdict Rate :=
  RoFiscal.Parameters.Income.virtualCurrencyGainTaxRate.eval (ymd incomeYear 1 1)

def evalVirtualCurrencyDeMinimisTxLimitBani : Int := 20000
def virtualCurrencyDeMinimisAnnualCapBani : Int := 60000

def virtualCurrencyTotalGainsBani : List VirtualCurrencySale → Int
  | [] => 0
  | tx :: txs => evalGainOnVirtualCurrencySaleBani tx + virtualCurrencyTotalGainsBani txs

def virtualCurrencyTaxableUnderCapBani : List VirtualCurrencySale → Int
  | [] => 0
  | tx :: txs =>
      let g := evalGainOnVirtualCurrencySaleBani tx
      (if g < evalVirtualCurrencyDeMinimisTxLimitBani then 0 else g) + virtualCurrencyTaxableUnderCapBani txs

def virtualCurrencyAnnualTaxableGainsBani (txs : List VirtualCurrencySale) : Int :=
  let total := virtualCurrencyTotalGainsBani txs
  if total ≤ virtualCurrencyDeMinimisAnnualCapBani then virtualCurrencyTaxableUnderCapBani txs
  else total

structure VirtualCurrencyAnnualResult where
  totalPositiveGainsBani : Int
  taxableBaseBani : Int
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- The fact listing the virtual-currency transactions of the income year (`Art. 116(2^1)`). -/
def fkVirtualCurrencyTransactions : FactKey := .transitionalAct 11602101

/-- Annual virtual-currency (`Art. 116(2^1)`) D212 tax at a given rate, with the `< 200 / ≤ 600` cliff. -/
def virtualCurrencyAnnualAtRate (r : Rate) (txs : List VirtualCurrencySale) : VirtualCurrencyAnnualResult :=
  let total := virtualCurrencyTotalGainsBani txs
  let base := virtualCurrencyAnnualTaxableGainsBani txs
  let tax := if base ≤ 0 then 0 else r.exactBani base
  { totalPositiveGainsBani := total
    taxableBaseBani := base
    rateRat := r.toRat
    taxExactBani := tax
    taxArt66RoundedBani := roundArt66HalfDownRat tax
    channel := if base ≤ 0 then .exemptZero else .selfAssessmentD212 }

/-- Gold entrypoint: annual virtual-currency (`Art. 116(2^1)`) D212 tax with `< 200 / ≤ 600` cliff at
    the rate in force for the income year. A year before the rate schedule starts blocks with
    `.beforeCoverage`, before the transactions are asked. -/
def evalVirtualCurrencyAnnualInForce (incomeYear : Nat) (txs : Option (List VirtualCurrencySale)) : Verdict VirtualCurrencyAnnualResult :=
  (evalVirtualCurrencyGainsTaxRate incomeYear).bind fun r =>
  match txs with
  | none => .blocked (.missing [fkVirtualCurrencyTransactions])
  | some txs => .value (virtualCurrencyAnnualAtRate r txs)

/-- Gains of 2024 are before coverage, gains of 2025 are taxed at `10%`, and gains of 2026 and 2027 at
    `16%`. -/
theorem evalVirtualCurrencyGainsTaxRate_scheduled :
    evalVirtualCurrencyGainsTaxRate 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalVirtualCurrencyGainsTaxRate 2025).map Rate.toRat = .value rate10Pct.toRat ∧
    (evalVirtualCurrencyGainsTaxRate 2026).map Rate.toRat = .value rate16Pct.toRat ∧
    (evalVirtualCurrencyGainsTaxRate 2027).map Rate.toRat = .value rate16Pct.toRat := by
  decide +kernel

end RoFiscal.Articles.CapitalGains

namespace RoFiscal.Articles.Art116_131

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-! ## 1. Pinned 2026-12-10 Statutory Leaf Citations (`T05` SHA-256 Verified) -/

private def art116_131Citations : List Cite := [
  { art := 11600, para :=  100, textSha := 0x40935fe3747ac53bbf8a092c7e3434805fb10b80e8d6f3c6f5c41bf89b2eda17 }, -- Art. 116(1)
  { art := 11600, para :=  101, textSha := 0xdb35c818fb4b9f7f2a605f700bc894d46f83fde1850078f5be0abe2a4359554a }, -- Art. 116(1^1)
  { art := 11600, para :=  200, textSha := 0x4f119f5a5fdf7462d86b2d26c11fb7e420474cb499873f631d9218918191ab8f }, -- Art. 116(2)
  { art := 11600, para :=  201, textSha := 0x81d6220a564c34c38a35a7162e065abb69d90e09680fd0300eddba612d54af57 }, -- Art. 116(2^1)
  { art := 11600, para :=  300, textSha := 0x23c43d29f8885c8e62c8b7acb086101e3e321af137ade5fcd07d176ae971bf68 }, -- Art. 116(3)
  { art := 11600, para :=  301, textSha := 0x33f0ed62bb7dfc69359eacb47b2ab330f080d91f14413b8fbc271f755cc63c17 }, -- Art. 116(3^1)
  { art := 11600, para :=  302, textSha := 0x8ffd20be75431582316524512792fa50fa2f29dd26ac415d0ceadac6b7737a8d }, -- Art. 116(3^2)
  { art := 11600, para :=  500, textSha := 0xc7fcd655240e91359e3d838c5462d27aaee79e83464dc00f1de24831360a02aa }, -- Art. 116(5)
  { art := 11600, para :=  700, textSha := 0x483a79f6404c4ea4e985b7cf360833b2352123bd9b38a99b4091948a506f5b7f }, -- Art. 116(7)
  { art := 11900, para :=  100, textSha := 0x2bf3ea6937be34cd4073d702aed04b51eb7a5bf9f797bc5310e1b79c1861d73f }, -- Art. 119(1)
  { art := 11900, para :=  200, textSha := 0xae73c737138b6804d8c2008e03bb97a4f6eae013696986043e6011a824144a49 }, -- Art. 119(2)
  { art := 11900, para :=  300, textSha := 0x5082da2692bbe85eeb5eb08880081fb1ba2b526a8fb92eabcd571211787d15ea }, -- Art. 119(3)
  { art := 11900, para :=  400, textSha := 0xe12c7873315a96f0c19f0a5a9f6a98b45b47cde30a7a67b3e6c3f02d0b8c4f6b }, -- Art. 119(4)
  { art := 12500, para :=  100, textSha := 0x2d7f763496ecac4533ebfe946257cb50e6944edd2e956cd69ee68177ed36e026 }, -- Art. 125(1)
  { art := 12500, para :=  200, textSha := 0xb9c1243409eae83b7d407a1f2000c91d68fdd731246392d84737e8d35aa7a1e6 }, -- Art. 125(2)
  { art := 12500, para :=  300, textSha := 0xd2010d2d5c5f1a77f9573825b95be772de907a01e252a52219ce5905cf0a5c49 }, -- Art. 125(3)
  { art := 12500, para :=  400, textSha := 0xaac912bb2a8aa4df669a65be9e83bac3f4d92758b962f12ed68ab75664f27f8c }, -- Art. 125(4)
  { art := 12500, para :=  500, textSha := 0x9000e55b65c9f7f59684223c6172eab7da729f361891324b175bdabc3c1703bc }, -- Art. 125(5)
  { art := 12500, para :=  600, textSha := 0xe798b986530a04807e358c27bbb7851b0163ab9808724209d749848febf28e0a }, -- Art. 125(6)
  { art := 12500, para :=  700, textSha := 0xb1559a086b33fc2e8b981960e1a8e7b87aee1f965b2db8a23d2958ea0f8db33a }, -- Art. 125(7)
  { art := 12500, para :=  800, textSha := 0xc1c0a6b4ed605ed7ecd15bc048712fecce3e2da52f195b0025e91153e782946e }, -- Art. 125(8)
  { art := 12500, para :=  900, textSha := 0x1fc8b1b717273495f8bf2063919fb7092918c632225dbf15d7869e3f4eed1e5d }, -- Art. 125(9)
  { art := 12500, para := 1000, textSha := 0xf4e02410c3a8855d930898b9b5763975cd7365113f50fadd1dcebc4edd2e8f43 }, -- Art. 125(10)
  { art := 13000, para :=  100, textSha := 0x34db06a07e79754f85dd5037a9ccc7e0684953fc4f4dcce87916ffe0bb366412 }, -- Art. 130(1)
  { art := 13000, para :=  200, textSha := 0xdec77a87a499f67435b371176e8915ee308d7ab48c5d8ff8e177181477cb0d7d }, -- Art. 130(2)
  { art := 13000, para :=  201, textSha := 0xa8e867782bea0bdac9ec31e4c3553ee53dae195afc45343e65c334a8d855eae5 }, -- Art. 130(2^1)
  { art := 13000, para :=  202, textSha := 0x4a7e931e3f2dc6857066951d9644b97680ecd2047b18f2d6c0686511edb01ccc }, -- Art. 130(2^2)
  { art := 13000, para :=  300, textSha := 0x4dc20cad5874da11b8b4c730d3feae058d387c1e3f55f52b7ed6da50c35e2c4c }, -- Art. 130(3)
  { art := 13000, para :=  301, textSha := 0x0de7005d043fb96522fa9f382b0a8d2b1cc0a47d5a102ec57b73fc237745228c }, -- Art. 130(3^1)
  { art := 13000, para :=  400, textSha := 0xbdbe92a70ee7de68653b7ee22496a9c9a7313be27a064932d4ec0de0589c7241 }, -- Art. 130(4)
  { art := 13100, para :=  100, textSha := 0x48654ab3d73cc6b3bb29deabf4316f337aaf228d4be284948b86469dcba241e8 }, -- Art. 131(1)
  { art := 13100, para :=  200, textSha := 0xa3f7e15428ba5ec7b6f2d957e07652b5aa4ccb892840b80e443564744e9a26e5 }, -- Art. 131(2)
  { art := 13100, para :=  300, textSha := 0xf2c6d6310d73f3ffacfb8355c6604897bd49d263fa7d92322f6efc52ba1b66c8 }, -- Art. 131(3)
  { art := 13100, para :=  400, textSha := 0x7a7a92410f79c6b137411b9dfebb7efad7e21f4aed207907bc72cad39349a013 }, -- Art. 131(4)
  { art := 13100, para :=  600, textSha := 0xd85928b5e1ea51cd9dbd98771292b551d9ae14e06c9ac810ee7bd7ce15be97ef }  -- Art. 131(6)
]

theorem art116_131_cites_verified :
    art116_131Citations.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-! ## 2. Shared Blocker IDs and Helpers -/

/-- A rate of a parameter schedule as a whole number of percent, for the result field that shows it. -/
private def wholePercent (rate : Rate) : Nat := rate.num * 100 / rate.den

/-- Statutory dividend tax rate in percent for a distribution year and optional interim fiscal-year start
    (`Art. 97(7)`, `OUG 156/2024 Art. LXV(5)`, `Legea 141/2025 Art. VII(1)(c),(2)`). -/
private def foreignDividendRatePctFor (distributedYear : Nat) (interimStart : Option Nat) : Verdict Nat :=
  let byDistributionYear :=
    (RoFiscal.Parameters.Income.dividendTaxRate.eval (ymd distributedYear 1 1)).map wholePercent
  match interimStart with
  | some fyStart =>
      if distributedYear == fyStart + 1 then
        match RoFiscal.Parameters.Income.interimDividendTaxRate.eval (ymd fyStart 1 1) with
        | .value (some rate) => .value (wholePercent rate)
        | _ => byDistributionYear
      else byDistributionYear
  | none => byDistributionYear

def factKeyArt116K1DocNet : FactKey :=
  .inputFact "inp_kind_lit_k1_anrp_operations_art116_1s1_has_documented_net_base" []
def factKeyArt116LitLStaggeredTotalClaim (idx : Nat) : FactKey :=
  .inputFact "inp_kind_lit_l_claim_operations_art116_2b_operations_total_claim_entitlement_lei" [idx]
def factKeyArt116K1StaggeredTotalClaim (idx : Nat) : FactKey :=
  .inputFact "inp_kind_lit_k1_anrp_operations_art116_1s1_operations_total_claim_entitlement_lei" [idx]
def factKeyArt125RelativesProof : FactKey := .inputFact "inp_relatives_ownership_proof_provided" []
def factKeyArt125MicroRate : FactKey := .inputFact "inp_micro_tax_rate_pct2025" []
def factKeyArt130StandardPensionCass (idx : Nat) : FactKey :=
  .inputFact "inp_income_kind_standard_foreign_pension_art130_2s1_monthly_payments_subject_to_romanian_pension_cass_art153_2" [idx]
def factKeyArt130PrivatePensionCass (idx : Nat) : FactKey :=
  .inputFact "inp_income_kind_comparable_private_foreign_pension_art130_2s2_monthly_payments_subject_to_romanian_pension_cass_art153_2" [idx]
def factKeyArt131BnrQuotedFx (idx : Nat) : FactKey :=
  .inputFact "inp_items_fx_conversion_bnr_quoted_currency_bnr_annual_avg_rate4" [idx]
def factKeyArt131UnquotedFx (idx : Nat) : FactKey :=
  .inputFact "inp_items_fx_conversion_unquoted_currency_triangulated_bnr_intl_annual_avg_rate4" [idx]
def factKeyArt131ProofPeriodMatch (idx : Nat) : FactKey :=
  .inputFact "inp_items_proof_matches_same_income_and_period" [idx]

def scopeArt116ExcessAdvance : Nat := 1160302
def scopeArt131ZeroTaxExemptionTreatyOverride : Nat := 1310201
def scopeArt131CrossYearReconciliation : Nat := 1310401

def clauseIdArt116InvalidClaim : Nat := 1160301
def clauseIdArt116InconsistentAdvance : Nat := 1160302
def clauseIdArt119MalformedVintage : Nat := 1190201
def clauseIdArt125InvalidShares : Nat := 1250501
def clauseIdArt125InvalidPartnerComposition : Nat := 1250502
def clauseIdArt125InvalidRegistrationChronology : Nat := 1250201
def clauseIdArt125ContractPostdatesIncomeYear : Nat := 1250202
def clauseIdArt125InvalidMicroRate : Nat := 1250901
def clauseIdArt130InvalidPensionMonths : Nat := 1300201
def clauseIdArt130InvalidRealExpenses : Nat := 1300301
def clauseIdArt131InvalidTaxRate : Nat := 1310101
def clauseIdArt131InconsistentTaxPaidFlag : Nat := 1310301
def clauseIdArt131InvalidFxRate : Nat := 1310601
def clauseIdArt131DuplicateCountryKind : Nat := 1310401

private def hasDupList {α : Type} [BEq α] : List α → Bool
  | [] => false
  | x :: xs => xs.any (fun y => x == y) || hasDupList xs

private def adjustWorkingDayVerdict (d : Day) : Verdict Day :=
  evalNextWorkingDayVerdict d

private def febEndDueDateVerdict (incomeYear : Nat) : Verdict Day :=
  let nextYear : Int := ((incomeYear + 1 : Nat) : Int)
  let raw : Day := ymd nextYear 2 (daysInMonth nextYear 2)
  evalNextWorkingDayVerdict raw

/-! ## 3. Article 116 — Other-Source Income D212, Per-Operation Claims, In-Kind & Crypto -/

/-- Payment destination for annual other-source PIT (`Art. 116(5)`). -/
inductive Art116PaymentDestination where
  | stateBudget
  | refundOrCreditOffset
  | noneNoTaxDue
  | notApplicableArt115Withholding
deriving DecidableEq, Repr

/-- Single `Art. 114(2) lit. k^1)` or `lit. l)` claim/receivable operation (`Art. 116(2)(b),(3),(3^2)`). -/
structure Art116ClaimOperation where
  cashCollectedBani : Nat
  inKindLeiEquivalentBani : Nat
  priorYearDocumentedPaymentsBani : Nat
  currentYearDocumentedPaymentsBani : Nat
  isStaggeredInstalment : Bool
  totalClaimEntitlementBani : Option Nat
deriving DecidableEq, Repr

/-- Category of other-source income routed through `Art. 116(1)-(7)`. -/
inductive Art116IncomeKind where
  | art115FinalWithholdingExcluded
  | otherTaxableGrossArt116_2a (cashCollectedBani : Nat) (inKindLeiEquivalentBani : Nat)
  | litM1DirectGrossArt116_1 (cashCollectedBani : Nat) (inKindLeiEquivalentBani : Nat)
  | litLClaimOperationsArt116_2b (operations : List Art116ClaimOperation)
  | litK1AnrpOperationsArt116_1s1 (hasDocumentedNetBase : Option Bool) (actualAdvanceWithheldBani : Nat) (operations : List Art116ClaimOperation)
  | litMVirtualCurrencyArt116_2s1 (transactions : List RoFiscal.Articles.CapitalGains.VirtualCurrencySale)
deriving DecidableEq, Repr

structure Art116OtherSourceFacts where
  incomeYear : Nat
  kind : Art116IncomeKind
deriving DecidableEq, Repr

structure Art116OtherSourceResult where
  coveredByArt116_1 : Bool
  coveredByArt116_1Or1s1 : Bool
  d212FilingRequired : Bool
  exemptFromFiscalRegisterArt116_7 : Option Bool
  exemptFromAccountingRecordsArt116_7 : Option Bool
  totalGrossRevenuesExactBani : Rat
  totalDeductibleExpensesAllocatedExactBani : Rat
  totalTaxableBaseExactBani : Rat
  appliedTaxRatePct : Nat
  annualPitExactBani : Rat
  annualPitArt66Bani : Bani
  advanceWithheldExactBani : Rat
  netTaxPayableOrRefundArt66Bani : Bani
  netTaxPayableOrRefundExactBani : Rat
  paymentDestinationArt116_5 : Art116PaymentDestination
  d212FilingAndPaymentDueDay : Option Day
deriving DecidableEq, Repr

private def evalOneClaimOp (mkMissingKey : Nat → FactKey) (idx : Nat) (op : Art116ClaimOperation) :
    Verdict (Rat × Rat × Rat) :=
  let rev : Rat := ((op.cashCollectedBani + op.inKindLeiEquivalentBani : Nat) : Rat)
  let totalDocExp : Rat := ((op.priorYearDocumentedPaymentsBani + op.currentYearDocumentedPaymentsBani : Nat) : Rat)
  if !op.isStaggeredInstalment then
    if op.totalClaimEntitlementBani.isSome then
      .blocked (.conflict clauseIdArt116InvalidClaim clauseIdArt116InvalidClaim)
    else
      let base : Rat := RatUtil.clampNonneg (rev - totalDocExp)
      .value (rev, totalDocExp, base)
  else
    match op.totalClaimEntitlementBani with
    | none => .blocked (.missing [mkMissingKey idx])
    | some totClaim =>
        let totRat : Rat := (totClaim : Rat)
        if totClaim == 0 || totRat < rev then
          .blocked (.conflict clauseIdArt116InvalidClaim clauseIdArt116InvalidClaim)
        else
          let allocExp : Rat := totalDocExp * (rev / totRat)
          let base : Rat := RatUtil.clampNonneg (rev - allocExp)
          .value (rev, allocExp, base)

private def foldClaimOps (mkMissingKey : Nat → FactKey) (ops : List Art116ClaimOperation) :
    Verdict (Rat × Rat × Rat) :=
  let rec go (idx : Nat) : List Art116ClaimOperation → Verdict (Rat × Rat × Rat)
    | [] => .value (0, 0, 0)
    | op :: rest =>
        Core.Verdict.bind (evalOneClaimOp mkMissingKey idx op) fun (r1, e1, b1) =>
        Core.Verdict.bind (go (idx + 1) rest) fun (rR, eR, bR) =>
        .value (r1 + rR, e1 + eR, b1 + bR)
  match go 0 ops with
  | .blocked (.missing _) =>
      let allMissing :=
        ops.zipIdx.filterMap fun (op, idx) =>
          if op.isStaggeredInstalment && op.totalClaimEntitlementBani.isNone then
            some (mkMissingKey idx)
          else none
      .blocked (.missing allMissing)
  | other => other

/-- Sum of defensible per-operation `Art. 115(1^2)` 10% advance withholdings (each rounded under
    `Art. 66` half-down; zero-receipt rows contribute zero). -/
private def maxDefensibleAnrpAdvanceBani : List Art116ClaimOperation → Nat
  | [] => 0
  | op :: rest =>
      let rev : Nat := op.cashCollectedBani + op.inKindLeiEquivalentBani
      let taxR : Bani := roundArt66HalfDownRat ((rev : Rat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat)
      taxR.toNat + maxDefensibleAnrpAdvanceBani rest

/-- Public Gold catalog evaluator for `Fiscal Code Art. 116(1), (1^1), (2), (2^1), (3), (3^2), (5), (7)`.
    - Distinguishes `Art. 115(1)` excluded withholding income from D212 self-assessed `Art. 116(1)/(1^1)` categories.
    - Explicitly includes cash + in-kind lei equivalents and documented payments across prior & current years per operation (`Art. 116(3)`).
    - Applies exact proportional cost allocation (`Art. 116(3^2)`) to staggered instalments for BOTH `lit. k^1)` and `lit. l)`,
      clarifying omitted total claim entitlement rather than rejecting without a prompt.
    - Regularizes `lit. k^1)` against compatible actual advance tax withheld (`Art. 115(1^2),(2^1)` / `Art. 123(8)`),
      bounding claimed advances by the sum of defensible `Art. 115(1^2)` per-payment Art. 66-rounded amounts (zero receipts contribute 0).
    - Computes `lit. m)` crypto with `CapitalGains.virtualCurrencyAnnualAtRate` at the rate of the schedule `virtualCurrencyGainTaxRate`
      for the income year (`10%` for 2025, `16%` from 2026, `< 200 / ≤ 600` lei cliff).
    - Reports Art. 66 rounded net settlement (`netTaxPayableOrRefundArt66Bani`) separately from the exact intermediate,
      establishes state-budget payment by CPF Art. 75 adjusted May 25 (`Art. 116(5)`), and scopes `Art. 116(7)` register &
      accounting exemptions strictly to `Art. 116(1)` taxpayers (leaving `Art. 116(1^1)` bookkeeping basis outside `116(7)`). -/
def evalArt116OtherSourceD212 (inp : Art116OtherSourceFacts) : Verdict Art116OtherSourceResult :=
  if inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else
    match inp.kind with
    | .art115FinalWithholdingExcluded =>
        .value {
          coveredByArt116_1 := false
          coveredByArt116_1Or1s1 := false
          d212FilingRequired := false
          exemptFromFiscalRegisterArt116_7 := none
          exemptFromAccountingRecordsArt116_7 := none
          totalGrossRevenuesExactBani := 0
          totalDeductibleExpensesAllocatedExactBani := 0
          totalTaxableBaseExactBani := 0
          appliedTaxRatePct := 0
          annualPitExactBani := 0
          annualPitArt66Bani := 0
          advanceWithheldExactBani := 0
          netTaxPayableOrRefundArt66Bani := 0
          netTaxPayableOrRefundExactBani := 0
          paymentDestinationArt116_5 := .notApplicableArt115Withholding
          d212FilingAndPaymentDueDay := none
        }
    | .otherTaxableGrossArt116_2a cash inKind | .litM1DirectGrossArt116_1 cash inKind =>
        let rev : Rat := ((cash + inKind : Nat) : Rat)
        let dueV : Verdict (Option Day) :=
          if 0 < rev then Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) (fun d => .value (some d))
          else .value none
        Core.Verdict.bind dueV fun dueOpt =>
        let pit : Rat := rev * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
        let pit66 : Bani := roundArt66HalfDownRat pit
        let dest : Art116PaymentDestination := if 0 < pit66 then .stateBudget else .noneNoTaxDue
        .value {
          coveredByArt116_1 := true
          coveredByArt116_1Or1s1 := true
          d212FilingRequired := 0 < rev
          exemptFromFiscalRegisterArt116_7 := some true
          exemptFromAccountingRecordsArt116_7 := some true
          totalGrossRevenuesExactBani := rev
          totalDeductibleExpensesAllocatedExactBani := 0
          totalTaxableBaseExactBani := rev
          appliedTaxRatePct := 10
          annualPitExactBani := pit
          annualPitArt66Bani := pit66
          advanceWithheldExactBani := 0
          netTaxPayableOrRefundArt66Bani := pit66
          netTaxPayableOrRefundExactBani := pit
          paymentDestinationArt116_5 := dest
          d212FilingAndPaymentDueDay := dueOpt
        }
    | .litLClaimOperationsArt116_2b ops =>
        Core.Verdict.bind (foldClaimOps factKeyArt116LitLStaggeredTotalClaim ops) fun (rev, expAlloc, base) =>
        let dueV : Verdict (Option Day) :=
          if 0 < rev then Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) (fun d => .value (some d))
          else .value none
        Core.Verdict.bind dueV fun dueOpt =>
        let pit : Rat := base * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
        let pit66 : Bani := roundArt66HalfDownRat pit
        let dest : Art116PaymentDestination := if 0 < pit66 then .stateBudget else .noneNoTaxDue
        .value {
          coveredByArt116_1 := true
          coveredByArt116_1Or1s1 := true
          d212FilingRequired := 0 < rev
          exemptFromFiscalRegisterArt116_7 := some true
          exemptFromAccountingRecordsArt116_7 := some true
          totalGrossRevenuesExactBani := rev
          totalDeductibleExpensesAllocatedExactBani := expAlloc
          totalTaxableBaseExactBani := base
          appliedTaxRatePct := 10
          annualPitExactBani := pit
          annualPitArt66Bani := pit66
          advanceWithheldExactBani := 0
          netTaxPayableOrRefundArt66Bani := pit66
          netTaxPayableOrRefundExactBani := pit
          paymentDestinationArt116_5 := dest
          d212FilingAndPaymentDueDay := dueOpt
        }
    | .litK1AnrpOperationsArt116_1s1 docNetOpt actualAdvBani ops =>
        match docNetOpt with
        | none => .blocked (.missing [factKeyArt116K1DocNet])
        | some false =>
            -- Without documented net assessment under Art. 116(2)(b), Art. 115(2) final withholding applies
            .value {
              coveredByArt116_1 := false
              coveredByArt116_1Or1s1 := false
              d212FilingRequired := false
              exemptFromFiscalRegisterArt116_7 := none
              exemptFromAccountingRecordsArt116_7 := none
              totalGrossRevenuesExactBani := 0
              totalDeductibleExpensesAllocatedExactBani := 0
              totalTaxableBaseExactBani := 0
              appliedTaxRatePct := 0
              annualPitExactBani := 0
              annualPitArt66Bani := 0
              advanceWithheldExactBani := 0
              netTaxPayableOrRefundArt66Bani := 0
              netTaxPayableOrRefundExactBani := 0
              paymentDestinationArt116_5 := .notApplicableArt115Withholding
              d212FilingAndPaymentDueDay := none
            }
        | some true =>
            Core.Verdict.bind (foldClaimOps factKeyArt116K1StaggeredTotalClaim ops) fun (rev, expAlloc, base) =>
            -- F7: reject claimed advance withholding on empty/zero-receipt schedules or exceeding the sum of defensible Art. 115(1^2) per-payment amounts (zero rows contribute 0)
            if (ops.isEmpty || rev == 0) && 0 < actualAdvBani then
              .blocked (.conflict clauseIdArt116InconsistentAdvance clauseIdArt116InconsistentAdvance)
            else if actualAdvBani > maxDefensibleAnrpAdvanceBani ops then
              .blocked (.outOfScope scopeArt116ExcessAdvance)
            else
              let needsFiling : Bool := 0 < rev
              let dueV : Verdict (Option Day) :=
                if needsFiling then Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) (fun d => .value (some d))
                else .value none
              Core.Verdict.bind dueV fun dueOpt =>
              let pit : Rat := base * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
              let pit66 : Bani := roundArt66HalfDownRat pit
              let adv : Rat := (actualAdvBani : Rat)
              let advInt : Bani := (actualAdvBani : Int)
              let deltaExact : Rat := pit - adv
              let delta66 : Bani := pit66 - advInt
              let dest : Art116PaymentDestination :=
                if 0 < delta66 then .stateBudget
                else if delta66 < 0 then .refundOrCreditOffset
                else .noneNoTaxDue
              .value {
                coveredByArt116_1 := false
                coveredByArt116_1Or1s1 := true
                d212FilingRequired := needsFiling
                -- F6: Art. 116(7) designates only Art. 116(1) taxpayers, NOT Art. 116(1^1)
                exemptFromFiscalRegisterArt116_7 := none
                exemptFromAccountingRecordsArt116_7 := none
                totalGrossRevenuesExactBani := rev
                totalDeductibleExpensesAllocatedExactBani := expAlloc
                totalTaxableBaseExactBani := base
                appliedTaxRatePct := 10
                annualPitExactBani := pit
                annualPitArt66Bani := pit66
                advanceWithheldExactBani := adv
                netTaxPayableOrRefundArt66Bani := delta66
                netTaxPayableOrRefundExactBani := deltaExact
                paymentDestinationArt116_5 := dest
                d212FilingAndPaymentDueDay := dueOpt
              }
    | .litMVirtualCurrencyArt116_2s1 txs =>
        Core.Verdict.bind (RoFiscal.Parameters.Income.virtualCurrencyGainTaxRate.eval (ymd (inp.incomeYear : Int) 1 1)) fun rate =>
        let cr := RoFiscal.Articles.CapitalGains.virtualCurrencyAnnualAtRate rate txs
        let ratePct : Nat := wholePercent rate
        let hasTaxable : Bool := 0 < cr.taxableBaseBani
        let dueV : Verdict (Option Day) :=
          if hasTaxable then Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) (fun d => .value (some d))
          else .value none
        Core.Verdict.bind dueV fun dueOpt =>
        let dest : Art116PaymentDestination := if 0 < cr.taxArt66RoundedBani then .stateBudget else .noneNoTaxDue
        .value {
          coveredByArt116_1 := true
          coveredByArt116_1Or1s1 := true
          d212FilingRequired := hasTaxable
          exemptFromFiscalRegisterArt116_7 := some true
          exemptFromAccountingRecordsArt116_7 := some true
          totalGrossRevenuesExactBani := (cr.totalPositiveGainsBani : Rat)
          totalDeductibleExpensesAllocatedExactBani := 0
          totalTaxableBaseExactBani := (cr.taxableBaseBani : Rat)
          appliedTaxRatePct := ratePct
          annualPitExactBani := cr.taxExactBani
          annualPitArt66Bani := cr.taxArt66RoundedBani
          advanceWithheldExactBani := 0
          netTaxPayableOrRefundArt66Bani := cr.taxArt66RoundedBani
          netTaxPayableOrRefundExactBani := cr.taxExactBani
          paymentDestinationArt116_5 := dest
          d212FilingAndPaymentDueDay := dueOpt
        }

/-! ## 4. Article 119 — Annual Net Taxable Capital Gain & Loss Carryforward (`Art. 119(1)-(4)`) -/

/-- All four statutory instrument categories of `Art. 119(1)`. -/
inductive Art119InstrumentNature where
  | securitiesTransfer
  | derivatives
  | otherFinancialInstruments
  | investmentGold
deriving DecidableEq, Repr

/-- Prior-year annual net capital loss vintage (`Art. 119(2)-(4)`).
    - `countryId = 0` denotes Romania (pooled domestically per `Art. 96(1)`); `countryId > 0` denotes a foreign state.
    - `sourceId` isolates foreign income sources separately alongside `(countryId, nature)` per `Art. 119(4)`.
    - `establishedThroughD212` enforces `Art. 119(2)` D212 declaration requirement.
    - `isTaxpayerOwnLoss` enforces `Art. 119(3)(b)` personal non-transferability. -/
structure Art119PriorLossVintage where
  lossYear : Nat
  countryId : Nat
  nature : Art119InstrumentNature
  sourceId : Nat
  remainingLossBani : Nat
  establishedThroughD212 : Bool
  isTaxpayerOwnLoss : Bool
deriving DecidableEq, Repr

structure Art119AnnualNetGainFacts where
  incomeYear : Nat
  countryId : Nat
  nature : Art119InstrumentNature
  sourceId : Nat
  annualNetGainOrLossBani : Int
  priorLosses : List Art119PriorLossVintage
deriving DecidableEq, Repr

structure Art119AnnualNetGainResult where
  isForeignBucket : Bool
  carryforwardHorizonYears : Nat
  currentAnnualNetGainOrLossBani : Int
  offsetCap70ExactBani : Rat
  eligiblePriorLossAvailableExactBani : Rat
  lossOffsetAppliedExactBani : Rat
  excludedNonD212LossExactBani : Rat
  excludedTransferredLossExactBani : Rat
  definitiveExpiredLossExactBani : Rat
  remainingActiveCarryforwardExactBani : Rat
  taxableAnnualNetGainExactBani : Rat
  appliedTaxRatePct : Nat
  annualPitExactBani : Rat
  annualPitArt66Bani : Bani
  d212FilingDueDay : Day
deriving DecidableEq, Repr

private def art119HorizonForYear (lossYear : Nat) : Nat :=
  if lossYear ≤ 2023 then 7 else 5

private def art119SameBucket (c1 : Nat) (n1 : Art119InstrumentNature) (s1 : Nat)
    (c2 : Nat) (n2 : Art119InstrumentNature) (s2 : Nat) : Bool :=
  if c1 == 0 && c2 == 0 then true
  else c1 == c2 && n1 == n2 && s1 == s2

private def insertVintageByYear (v : Art119PriorLossVintage) :
    List Art119PriorLossVintage → List Art119PriorLossVintage
  | [] => [v]
  | x :: xs => if v.lossYear ≤ x.lossYear then v :: x :: xs else x :: insertVintageByYear v xs

private def sortArt119Vintages : List Art119PriorLossVintage → List Art119PriorLossVintage
  | [] => []
  | v :: vs => insertVintageByYear v (sortArt119Vintages vs)

private def absorbArt119Sorted (incomeYear : Nat) :
    Rat → List Art119PriorLossVintage → Rat × Rat × Rat × Bool
  | _, [] => (0, 0, 0, false)
  | remCap, v :: vs =>
      let amt : Rat := (v.remainingLossBani : Rat)
      let used : Rat := if remCap ≤ 0 then 0 else RatUtil.minRat remCap amt
      let leftover : Rat := amt - used
      let expiresAtYearEnd : Bool := decide (incomeYear == v.lossYear + art119HorizonForYear v.lossYear)
      let (usedR, survR, expEndR, survPreR) := absorbArt119Sorted incomeYear (remCap - used) vs
      if expiresAtYearEnd then
        (used + usedR, survR, leftover + expEndR, survPreR)
      else
        let thisSurvPre : Bool := decide (0 < leftover) && decide (v.lossYear ≤ 2023)
        (used + usedR, leftover + survR, expEndR, thisSurvPre || survPreR)

/-- Public Gold catalog evaluator for `Fiscal Code Art. 119(1)-(4)` + `Art. 133(27)`.
    - Explicitly covers securities, derivatives, other financial instruments, and investment gold (`Art. 119(1)`).
    - Enforces D212 declaration (`Art. 119(2)`), personal non-transferability (`Art. 119(3)(b)`), chronological oldest-first
      absorption (`Art. 119(3)(a)`), 5-year expiry to definitive loss at the end of year 5 (`Art. 119(3)(c)`, or year 7
      for pre-2024 transitional vintages under `Art. 133(27)`), 70% annual offset cap (`Art. 119(2),(4)`), and strict
      `(countryId, nature, sourceId)` isolation for foreign buckets (`Art. 119(4)`). -/
def evalArt119AnnualNetCapitalGain (inp : Art119AnnualNetGainFacts) : Verdict Art119AnnualNetGainResult :=
  Core.Verdict.bind (RoFiscal.Parameters.Income.annualCapitalGainTaxRate.eval (ymd (inp.incomeYear : Int) 1 1)) fun rate =>
  if inp.priorLosses.any (fun v => decide (inp.incomeYear ≤ v.lossYear)) then
    .blocked (.conflict clauseIdArt119MalformedVintage clauseIdArt119MalformedVintage)
  else
    Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) fun dueDay =>
    let matching := inp.priorLosses.filter (fun v =>
      art119SameBucket v.countryId v.nature v.sourceId inp.countryId inp.nature inp.sourceId)
    let exclNonD212 : Rat :=
      matching.foldl (fun acc v => if !v.establishedThroughD212 then acc + (v.remainingLossBani : Rat) else acc) 0
    let exclTransf : Rat :=
      matching.foldl (fun acc v =>
        if v.establishedThroughD212 && !v.isTaxpayerOwnLoss then acc + (v.remainingLossBani : Rat) else acc) 0
    let validPersonal := matching.filter (fun v => v.establishedThroughD212 && v.isTaxpayerOwnLoss)
    let expiredPrior : Rat :=
      validPersonal.foldl (fun acc v =>
        if inp.incomeYear > v.lossYear + art119HorizonForYear v.lossYear then
          acc + (v.remainingLossBani : Rat)
        else acc) 0
    let active := sortArt119Vintages (validPersonal.filter (fun v =>
      decide (inp.incomeYear ≤ v.lossYear + art119HorizonForYear v.lossYear)))
    let avail : Rat := active.foldl (fun acc v => acc + (v.remainingLossBani : Rat)) 0
    let ratePct : Nat := wholePercent rate
    if inp.annualNetGainOrLossBani ≤ 0 then
      let (_, survActive, expAtYearEnd, hasSurvPre2024) := absorbArt119Sorted inp.incomeYear 0 active
      let newLoss : Rat := if inp.annualNetGainOrLossBani < 0 then ((-inp.annualNetGainOrLossBani : Int) : Rat) else 0
      let survivingHorizon : Nat := if hasSurvPre2024 then 7 else art119HorizonForYear inp.incomeYear
      .value {
        isForeignBucket := inp.countryId != 0
        carryforwardHorizonYears := survivingHorizon
        currentAnnualNetGainOrLossBani := inp.annualNetGainOrLossBani
        offsetCap70ExactBani := 0
        eligiblePriorLossAvailableExactBani := avail
        lossOffsetAppliedExactBani := 0
        excludedNonD212LossExactBani := exclNonD212
        excludedTransferredLossExactBani := exclTransf
        definitiveExpiredLossExactBani := expiredPrior + expAtYearEnd
        remainingActiveCarryforwardExactBani := survActive + newLoss
        taxableAnnualNetGainExactBani := 0
        appliedTaxRatePct := ratePct
        annualPitExactBani := 0
        annualPitArt66Bani := 0
        d212FilingDueDay := dueDay
      }
    else
      let cap : Rat := RoFiscal.Articles.CapitalGains.art119OffsetCapRate.exactBani inp.annualNetGainOrLossBani
      let (used, surv, expAtYearEnd, hasSurvPre2024) := absorbArt119Sorted inp.incomeYear cap active
      let survivingHorizon : Nat := if hasSurvPre2024 then 7 else art119HorizonForYear inp.incomeYear
      let taxable : Rat := (inp.annualNetGainOrLossBani : Rat) - used
      let pit : Rat := taxable * rate.toRat
      .value {
        isForeignBucket := inp.countryId != 0
        carryforwardHorizonYears := survivingHorizon
        currentAnnualNetGainOrLossBani := inp.annualNetGainOrLossBani
        offsetCap70ExactBani := cap
        eligiblePriorLossAvailableExactBani := avail
        lossOffsetAppliedExactBani := used
        excludedNonD212LossExactBani := exclNonD212
        excludedTransferredLossExactBani := exclTransf
        definitiveExpiredLossExactBani := expiredPrior + expAtYearEnd
        remainingActiveCarryforwardExactBani := surv
        taxableAnnualNetGainExactBani := taxable
        appliedTaxRatePct := ratePct
        annualPitExactBani := pit
        annualPitArt66Bani := roundArt66HalfDownRat pit
        d212FilingDueDay := dueDay
      }

/-! ## 5. Article 125 — Associations Without Legal Personality (`Art. 125(1)-(10)`) -/

/-- Valid real-system Title IV category for ordinary individual associations (`Art. 125(6)`). -/
inductive Art125OrdinaryCategory where
  | independentActivityRealSystemArt68
  | intellectualPropertyRealSystemArt73
  | agricultureForestryPiscicultureRealSystemArt104
deriving DecidableEq, Repr

/-- Entity/scope classification under `Art. 125(1),(6)-(10)` & `Art. 107(5)` (OPANAF 470/2021, 138/2026). -/
inductive Art125AssocScope where
  | excludedPensionFundArt125_1a
  | excludedCollectiveInvestmentBodyArt125_1b
  | excludedArt69IncomeNormOnlyArt125_1c
  | ordinaryIndividualsRealSystemArt125_6 (category : Art125OrdinaryCategory)
  | withTitleIICitLegalPersonArt125_8
  | withTitleIIIMicroLegalPersonArt125_9
  | individualsAgricultureIncomeNormArt107_5
  | individualsFlatExpenseIpArt125_10
deriving DecidableEq, Repr

/-- Reported category or regime for `Art. 125` outputs. -/
inductive Art125IncomeCategory where
  | independentActivityRealSystemArt68
  | intellectualPropertyRealSystemArt73
  | agricultureForestryPiscicultureRealSystemArt104
  | agricultureIncomeNormArt107_5
  | flatExpenseIpExclusiveRegime
  | corporateWithholdingTitleIIOrIII
  | excludedFromArt125
deriving DecidableEq, Repr

/-- Registration-deadline evaluation status distinguishing verified calendar vs out-of-range history (`F4`). -/
inductive Art125RegistrationDeadlineStatus where
  | timelyVerified
  | lateVerified
  | filingDateNotSupplied
  | calendarOutOfRange2025_2032
  | notApplicableExcludedFromArt125
deriving DecidableEq, Repr

private def Art125OrdinaryCategory.toOutputCategory : Art125OrdinaryCategory → Art125IncomeCategory
  | .independentActivityRealSystemArt68 => .independentActivityRealSystemArt68
  | .intellectualPropertyRealSystemArt73 => .intellectualPropertyRealSystemArt73
  | .agricultureForestryPiscicultureRealSystemArt104 => .agricultureForestryPiscicultureRealSystemArt104

/-- Single partner entry in an association without legal personality (`Art. 125(5),(8)-(9)`). -/
structure Art125PartnerEntry where
  sharePct : Nat
  isIndividualPartner : Bool
deriving DecidableEq, Repr

/-- Written contract checklist under `Art. 125(2)(a)-(f)`. -/
structure Art125ContractElements where
  isWrittenAtActivityStart : Bool
  hasContractingParties : Bool
  hasActivityObjectAndHq : Bool
  hasPartnerContributions : Bool
  hasParticipationPercentages : Bool
  hasDesignatedPartner : Bool
  hasTerminationConditions : Bool
deriving DecidableEq, Repr

structure Art125AssociationFacts where
  incomeYear : Nat
  scope : Art125AssocScope
  contractSignedDay : Day
  registrationFiledDay : Option Day
  contractElements : Art125ContractElements
  hasRelativesUpTo4thDegree : Bool
  relativesOwnershipProofProvided : Option Bool
  hasRestrictedLegalCapacityMember : Bool
  associationAnnualResultBani : Int
  partners : List Art125PartnerEntry
  microTaxRatePct2025 : Option Nat
deriving DecidableEq, Repr

structure Art125AssociationResult where
  art125Applies : Bool
  taxAuthorityMayRefuseRegistrationArt125_2 : Bool
  partnerContributionsConsideredAssocIncome : Bool
  registrationDeadlineStatus : Art125RegistrationDeadlineStatus
  registration30DayDeadline : Option Day
  registrationTimely : Option Bool
  relativesOwnershipProofCompliantArt125_3 : Option Bool
  restrictedLegalCapacityMemberPermitted : Option Bool
  d204AnnualReturnDueDayArt125_4 : Option Day
  legalPersonRecordsRevenuesExpensesArt125_7 : Bool
  appliedCategoryOrRegime : Art125IncomeCategory
  incomeConsideredDistributedArt125_10 : Bool
  partnerAllocatedResultsExactBani : List Rat
  legalPersonFinalWithholdingTaxTotalExactBani : Rat
  legalPersonFinalWithholdingTaxArt66Bani : Bani
  taxWithheldByLegalPersonIsFinal : Bool
  individualHasTitleIVObligations : Bool
  lossesCanOffsetOrCarryforwardInTitleIV : Bool
deriving DecidableEq, Repr

/-- Public Gold catalog evaluator for `Fiscal Code Art. 125(1)-(10)` (and `HG 1/2016 Titlul IV pct. 41`,
    `Art. 107(5)`, `OPANAF 470/2021`, `OPANAF 138/2026`, `CPF Art. 75` + `CPC Art. 181(1) pct. 2`).
    - Enforces `Art. 125(1)(a)-(c)` exclusions (pension funds, OPCs, Art. 69 norm-only associations) while applying `(7)-(9)`
      when associated with a Title II CIT or Title III microenterprise legal person.
    - Checks all six `Art. 125(2)(a)-(f)` written contract items, excludes partner contributions from association income,
      computes the 30-day registration deadline under `CPC Art. 181(1) pct. 2` (`signing + 31`, rolled to next working day),
      rejects impossible pre-signing filing dates, and distinguishes unavailable pre-2025/post-2032 calendars from inapplicable.
    - Requires at least 2 partners with positive shares summing to 100%, enforces `Art. 125(3)` ownership proof for
      relatives through 4th degree, and permits members with restricted legal capacity.
    - Computes CPF Art. 75 adjusted February-end D204 deadline for BOTH `Art. 125(6)` real-system associations AND
      `Art. 107(5)` agricultural income-norm associations (2025 -> `2026-03-02`), while preserving D204 exemption for
      corporate-withheld (`Art. 125(8)-(9)`) and flat-expense IP (`Art. 125(10)`) associations. -/
def evalArt125AssociationRegime (inp : Art125AssociationFacts) : Verdict Art125AssociationResult :=
  if inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else
  match inp.scope with
  | .excludedPensionFundArt125_1a | .excludedCollectiveInvestmentBodyArt125_1b | .excludedArt69IncomeNormOnlyArt125_1c =>
      .value {
        art125Applies := false
        taxAuthorityMayRefuseRegistrationArt125_2 := false
        partnerContributionsConsideredAssocIncome := false
        registrationDeadlineStatus := .notApplicableExcludedFromArt125
        registration30DayDeadline := none
        registrationTimely := none
        relativesOwnershipProofCompliantArt125_3 := none
        restrictedLegalCapacityMemberPermitted := none
        d204AnnualReturnDueDayArt125_4 := none
        legalPersonRecordsRevenuesExpensesArt125_7 := false
        appliedCategoryOrRegime := .excludedFromArt125
        incomeConsideredDistributedArt125_10 := false
        partnerAllocatedResultsExactBani := []
        legalPersonFinalWithholdingTaxTotalExactBani := 0
        legalPersonFinalWithholdingTaxArt66Bani := 0
        taxWithheldByLegalPersonIsFinal := false
        individualHasTitleIVObligations := false
        lossesCanOffsetOrCarryforwardInTitleIV := false
      }
  | activeScope =>
      let sharesSum : Nat := inp.partners.foldl (fun a p => a + p.sharePct) 0
      let hasZeroShare : Bool := inp.partners.any (fun p => p.sharePct == 0)
      let compositionOk : Bool :=
        match activeScope with
        | .ordinaryIndividualsRealSystemArt125_6 _ | .individualsAgricultureIncomeNormArt107_5 | .individualsFlatExpenseIpArt125_10 =>
            inp.partners.all (·.isIndividualPartner)
        | .withTitleIICitLegalPersonArt125_8 | .withTitleIIIMicroLegalPersonArt125_9 =>
            inp.partners.any (·.isIndividualPartner) && inp.partners.any (!·.isIndividualPartner)
        | _ => false
      if inp.partners.isEmpty || sharesSum != 100 || hasZeroShare then
        .blocked (.conflict clauseIdArt125InvalidShares clauseIdArt125InvalidShares)
      else if inp.partners.length < 2 || !compositionOk then
        .blocked (.conflict clauseIdArt125InvalidPartnerComposition clauseIdArt125InvalidPartnerComposition)
      else
        -- F4: reject impossible registration chronology (filed before contract signed, or founding
        -- contract expressly concluded at activity start post-dating the declared income year)
        let badChronology : Bool :=
          match inp.registrationFiledDay with
          | some fd => decide (fd < inp.contractSignedDay)
          | none => false
        let foundingAfterIncomeYear : Bool :=
          inp.contractElements.isWrittenAtActivityStart &&
          decide (ymd (inp.incomeYear : Int) 12 31 < inp.contractSignedDay)
        if badChronology then
          .blocked (.conflict clauseIdArt125InvalidRegistrationChronology clauseIdArt125InvalidRegistrationChronology)
        else if foundingAfterIncomeYear then
          .blocked (.conflict clauseIdArt125ContractPostdatesIncomeYear clauseIdArt125ContractPostdatesIncomeYear)
        else
          let relProofV : Verdict (Option Bool) :=
            if !inp.hasRelativesUpTo4thDegree then .value none
            else match inp.relativesOwnershipProofProvided with
              | none => .blocked (.missing [factKeyArt125RelativesProof])
              | some b => .value (some b)
          Core.Verdict.bind relProofV fun relProofOpt =>
          let microRateV : Verdict Rat :=
            match activeScope with
            | .withTitleIIIMicroLegalPersonArt125_9 =>
                match RoFiscal.Parameters.Companies.microEnterpriseHigherTaxRate.on (ymd (inp.incomeYear : Int) 1 1) with
                | .beforeCoverage d => .blocked (.beforeCoverage d)
                | .pendingAct d => .blocked (.pendingAct "microEnterpriseHigherTaxRate" d)
                | .inForce none _ => .value ((1 : Rat) / 100)
                | .inForce (some hiRate) _ =>
                    match inp.microTaxRatePct2025 with
                    | none => .blocked (.missing [factKeyArt125MicroRate])
                    | some 1 => .value ((1 : Rat) / 100)
                    | some r =>
                        if (r : Rat) / 100 == hiRate.toRat then .value hiRate.toRat
                        else .blocked (.conflict clauseIdArt125InvalidMicroRate clauseIdArt125InvalidMicroRate)
            | _ => .value 0
          Core.Verdict.bind microRateV fun microRate =>
          -- F4: CPF Art. 75 + CPC Art. 181(1) pct. 2 excludes both endpoints -> signing + 31, rolled to next working day
          let rawRegDue : Day := inp.contractSignedDay + 31
          let (regStatus, regDueOpt, regTimely) : Art125RegistrationDeadlineStatus × Option Day × Option Bool :=
            match adjustWorkingDayVerdict rawRegDue with
            | .value regDue =>
                match inp.registrationFiledDay with
                | none => (.filingDateNotSupplied, some regDue, none)
                | some fd =>
                    let ok := decide (fd ≤ regDue)
                    (if ok then .timelyVerified else .lateVerified, some regDue, some ok)
            | _ =>
                match inp.registrationFiledDay with
                | some fd =>
                    if fd ≤ rawRegDue then (.timelyVerified, none, some true)
                    else (.calendarOutOfRange2025_2032, none, none)
                | none => (.calendarOutOfRange2025_2032, none, none)
          let c := inp.contractElements
          -- P2-1: Art. 125(2) allows registration refusal ONLY when mandatory elements (a)-(f) are missing;
          -- c.isWrittenAtActivityStart is reserved for founding-contract chronology (amendments per HG IV pct. 41(2)(d) are valid filings).
          let contractComplete : Bool :=
            c.hasContractingParties && c.hasActivityObjectAndHq &&
            c.hasPartnerContributions && c.hasParticipationPercentages &&
            c.hasDesignatedPartner && c.hasTerminationConditions
          let restrictedPermOpt : Option Bool :=
            if inp.hasRestrictedLegalCapacityMember then some true else none
          let resRat : Rat := (inp.associationAnnualResultBani : Rat)
          let allocs : List Rat :=
            match activeScope with
            | .individualsAgricultureIncomeNormArt107_5 | .individualsFlatExpenseIpArt125_10 =>
                inp.partners.map (fun _ => (0 : Rat))
            | _ => inp.partners.map (fun p => resRat * ((p.sharePct : Rat) / 100))
          let indivSharePct : Nat :=
            (inp.partners.filter (·.isIndividualPartner)).foldl (fun a p => a + p.sharePct) 0
          let indivPositiveShareBase : Rat :=
            RatUtil.clampNonneg resRat * ((indivSharePct : Rat) / 100)
          match activeScope with
          | .ordinaryIndividualsRealSystemArt125_6 ordCat =>
              Core.Verdict.bind (febEndDueDateVerdict inp.incomeYear) fun d204Due =>
              .value {
                art125Applies := true
                taxAuthorityMayRefuseRegistrationArt125_2 := !contractComplete
                partnerContributionsConsideredAssocIncome := false
                registrationDeadlineStatus := regStatus
                registration30DayDeadline := regDueOpt
                registrationTimely := regTimely
                relativesOwnershipProofCompliantArt125_3 := relProofOpt
                restrictedLegalCapacityMemberPermitted := restrictedPermOpt
                d204AnnualReturnDueDayArt125_4 := some d204Due
                legalPersonRecordsRevenuesExpensesArt125_7 := false
                appliedCategoryOrRegime := ordCat.toOutputCategory
                incomeConsideredDistributedArt125_10 := true
                partnerAllocatedResultsExactBani := allocs
                legalPersonFinalWithholdingTaxTotalExactBani := 0
                legalPersonFinalWithholdingTaxArt66Bani := 0
                taxWithheldByLegalPersonIsFinal := false
                individualHasTitleIVObligations := true
                lossesCanOffsetOrCarryforwardInTitleIV := true
              }
          | .withTitleIICitLegalPersonArt125_8 =>
              let citTotal : Rat := indivPositiveShareBase * ((16 : Rat) / 100)
              .value {
                art125Applies := true
                taxAuthorityMayRefuseRegistrationArt125_2 := !contractComplete
                partnerContributionsConsideredAssocIncome := false
                registrationDeadlineStatus := regStatus
                registration30DayDeadline := regDueOpt
                registrationTimely := regTimely
                relativesOwnershipProofCompliantArt125_3 := relProofOpt
                restrictedLegalCapacityMemberPermitted := restrictedPermOpt
                d204AnnualReturnDueDayArt125_4 := none
                legalPersonRecordsRevenuesExpensesArt125_7 := true
                appliedCategoryOrRegime := .corporateWithholdingTitleIIOrIII
                incomeConsideredDistributedArt125_10 := true
                partnerAllocatedResultsExactBani := allocs
                legalPersonFinalWithholdingTaxTotalExactBani := citTotal
                legalPersonFinalWithholdingTaxArt66Bani := roundArt66HalfDownRat citTotal
                taxWithheldByLegalPersonIsFinal := true
                individualHasTitleIVObligations := false
                lossesCanOffsetOrCarryforwardInTitleIV := false
              }
          | .withTitleIIIMicroLegalPersonArt125_9 =>
              let microTotal : Rat := indivPositiveShareBase * microRate
              .value {
                art125Applies := true
                taxAuthorityMayRefuseRegistrationArt125_2 := !contractComplete
                partnerContributionsConsideredAssocIncome := false
                registrationDeadlineStatus := regStatus
                registration30DayDeadline := regDueOpt
                registrationTimely := regTimely
                relativesOwnershipProofCompliantArt125_3 := relProofOpt
                restrictedLegalCapacityMemberPermitted := restrictedPermOpt
                d204AnnualReturnDueDayArt125_4 := none
                legalPersonRecordsRevenuesExpensesArt125_7 := true
                appliedCategoryOrRegime := .corporateWithholdingTitleIIOrIII
                incomeConsideredDistributedArt125_10 := true
                partnerAllocatedResultsExactBani := allocs
                legalPersonFinalWithholdingTaxTotalExactBani := microTotal
                legalPersonFinalWithholdingTaxArt66Bani := roundArt66HalfDownRat microTotal
                taxWithheldByLegalPersonIsFinal := true
                individualHasTitleIVObligations := false
                lossesCanOffsetOrCarryforwardInTitleIV := false
              }
          | .individualsAgricultureIncomeNormArt107_5 =>
              -- F4: agricultural income-norm associations file D204 by end of February (Art. 107(5), OPANAF 470/2021 & 138/2026)
              Core.Verdict.bind (febEndDueDateVerdict inp.incomeYear) fun d204Due =>
              .value {
                art125Applies := true
                taxAuthorityMayRefuseRegistrationArt125_2 := !contractComplete
                partnerContributionsConsideredAssocIncome := false
                registrationDeadlineStatus := regStatus
                registration30DayDeadline := regDueOpt
                registrationTimely := regTimely
                relativesOwnershipProofCompliantArt125_3 := relProofOpt
                restrictedLegalCapacityMemberPermitted := restrictedPermOpt
                d204AnnualReturnDueDayArt125_4 := some d204Due
                legalPersonRecordsRevenuesExpensesArt125_7 := false
                appliedCategoryOrRegime := .agricultureIncomeNormArt107_5
                incomeConsideredDistributedArt125_10 := false
                partnerAllocatedResultsExactBani := allocs
                legalPersonFinalWithholdingTaxTotalExactBani := 0
                legalPersonFinalWithholdingTaxArt66Bani := 0
                taxWithheldByLegalPersonIsFinal := false
                individualHasTitleIVObligations := true
                lossesCanOffsetOrCarryforwardInTitleIV := false
              }
          | .individualsFlatExpenseIpArt125_10 =>
              .value {
                art125Applies := true
                taxAuthorityMayRefuseRegistrationArt125_2 := !contractComplete
                partnerContributionsConsideredAssocIncome := false
                registrationDeadlineStatus := regStatus
                registration30DayDeadline := regDueOpt
                registrationTimely := regTimely
                relativesOwnershipProofCompliantArt125_3 := relProofOpt
                restrictedLegalCapacityMemberPermitted := restrictedPermOpt
                d204AnnualReturnDueDayArt125_4 := none
                legalPersonRecordsRevenuesExpensesArt125_7 := false
                appliedCategoryOrRegime := .flatExpenseIpExclusiveRegime
                incomeConsideredDistributedArt125_10 := false
                partnerAllocatedResultsExactBani := allocs
                legalPersonFinalWithholdingTaxTotalExactBani := 0
                legalPersonFinalWithholdingTaxArt66Bani := 0
                taxWithheldByLegalPersonIsFinal := false
                individualHasTitleIVObligations := true
                lossesCanOffsetOrCarryforwardInTitleIV := false
              }
          | .excludedPensionFundArt125_1a | .excludedCollectiveInvestmentBodyArt125_1b | .excludedArt69IncomeNormOnlyArt125_1c =>
              .blocked (.conflict clauseIdArt125InvalidShares clauseIdArt125InvalidShares)

/-! ## 6. Article 130 — Foreign-Source Income Taxation (`Art. 130(1)-(4)`) -/

/-- Residence basis for worldwide liability (`Art. 130(1)` & `Art. 59`). -/
inductive Art130ResidenceStatus where
  | romanianDomicileArt59_1a
  | foreignIndividualWorldwideResidentArt59_2_2s1
  | nonResidentNotWorldwideTaxable
deriving DecidableEq, Repr

/-- Single calendar month payment of a standard foreign pension (`Art. 130(2^1)`),
    carrying per-month Romanian CASS applicability (`Arts. 153(2), 155(1), 157^6`) for partial-year health cover. -/
structure Art130StandardPensionMonth where
  month : Nat
  grossPaymentRonBani : Nat
  subjectToRomanianPensionCassArt153_2 : Option Bool := none
deriving DecidableEq, Repr

/-- Single calendar month payment (or lump sum) of a comparable foreign private pension (`Art. 130(2^2)`),
    carrying per-month Romanian CASS applicability (`Arts. 153(2), 155(1), 157^6`). -/
structure Art130PrivatePensionMonth where
  month : Nat
  grossPaymentRonBani : Nat
  documentedNetContributionsRonBani : Nat
  subjectToRomanianPensionCassArt153_2 : Option Bool := none
deriving DecidableEq, Repr

/-- Category of foreign-source income (`Art. 130(2), (2^1), (2^2), (3), (3^1)`). -/
inductive Art130ForeignIncomeKind where
  | domesticParityNonTaxableOrExemptArt130_3 (annualGrossRonBani : Nat) (requiresD212FilingInRomania : Bool)
  | foreignEquivalentOfDomesticNormArt130_3s1 (grossRonBani : Nat) (useArt68RealSystem : Bool) (art68DeductibleExpensesRonBani : Nat)
  | standardForeignPensionArt130_2s1 (monthlyPayments : List Art130StandardPensionMonth)
  | comparablePrivateForeignPensionArt130_2s2 (hasNetContributionDocs : Bool) (isLumpSumSinglePayout : Bool) (monthlyPayments : List Art130PrivatePensionMonth)
  | independentActivityRealSystemArt68 (grossRonBani : Nat) (deductibleExpensesRonBani : Nat)
  | rentalGrossArt84 (grossRonBani : Nat)
  | intellectualPropertyStandardArt70 (grossRonBani : Nat)
  /-- Dividends from abroad, the year the paying company distributed them and, for a distribution
      made on interim financial statements, the year in which the company's fiscal year began.
      `Legea 141/2025 Art. VII alin. (1) lit. c)` applies the rate of `Art. 97(7)` by the date of
      distribution. For interim statements of "anului fiscal modificat care începe în anul 2025" the
      rate "este de 10%" (`Art. VII alin. (2)`), and of the one that begins in 2024 "este de 8%"
      (`OUG 156/2024 Art. LXV alin. (5)`), as for dividends paid in Romania. -/
  | foreignDividends (grossRonBani : Nat) (distributedYear : Nat) (interimFiscalYearStart : Option Nat)
  | foreignInterest (grossRonBani : Nat)
  | foreignDirectCapitalGain (netGainRonBani : Nat)
  | otherForeignTaxableGross10Pct (grossRonBani : Nat)
deriving DecidableEq, Repr

/-- Treaty double-taxation method applied under `Art. 130(4)` / `Art. 131`. -/
inductive Art130TreatyRelief where
  | noTreatyOrUnqualified
  | creditMethodQualified (foreignTaxPaidRonBani : Nat)
  | exemptionMethodQualified
deriving DecidableEq, Repr

structure Art130ForeignIncomeFacts where
  incomeYear : Nat
  residenceStatus : Art130ResidenceStatus
  incomeKind : Art130ForeignIncomeKind
  treatyRelief : Art130TreatyRelief
deriving DecidableEq, Repr

structure Art130ForeignIncomeResult where
  worldwideTaxableInRomania : Bool
  exemptByDomesticParityArt130_3 : Bool
  replacedDomesticNormWithRealOrGrossArt130_3s1 : Bool
  fellBackToGrossPensionArt130_2s2 : Bool
  grossIncomeRonExactBani : Rat
  deductionsAndAllowancesExactBani : Rat
  annualFiscalLossRonExactBani : Rat
  cassDeductedForPitExactBani : Rat
  taxableBaseRonExactBani : Rat
  appliedTaxRatePct : Nat
  roTaxBeforeReliefExactBani : Rat
  foreignTaxCreditOrExemptionExactBani : Rat
  netRoTaxPayableExactBani : Rat
  netRoTaxPayableArt66Bani : Bani
  d212FilingRequired : Bool
  d212FilingAndPaymentDueDay : Option Day
  paymentDestination : Art116PaymentDestination
deriving DecidableEq, Repr

/-- The CASS of `Art. 157^6` that a recipient subject to it would owe on a pension base of a month of `incomeYear`:
    `10%` above the deduction in force in the month (`Art168.pensionCassDeductionBani`), and `0` in a month without
    CASS on pensions. In a month whose CASS waits for an act it is the sum at stake (`evalDuePensionCassSettled`). -/
private def pensionCassIfSubjectExactBani (incomeYear month : Nat) (baseRonExactBani : Rat) : Rat :=
  let day := ymd incomeYear month 1
  if RoFiscal.Articles.Art168.evalPensionCassApplies day == .value false then 0
  else RatUtil.clampNonneg (baseRonExactBani - (RoFiscal.Articles.Art168.pensionCassDeductionBani day : Rat)) *
    RoFiscal.Articles.CapitalGains.rate10Pct.toRat

/-- The CASS that lowers the income tax of a pension is settled by a stored act in every month in which the recipient
    is subject to it (`Art168.evalPensionCassApplies`). `dueByMonth` pairs each month with that CASS. -/
private def evalDuePensionCassSettled (incomeYear : Nat) (dueByMonth : List (Nat × Rat)) : Verdict Unit :=
  dueByMonth.foldl (fun settled (month, cass) => Core.Verdict.bind settled fun _ =>
    (RoFiscal.Articles.Art168.evalPensionCassApplies (ymd incomeYear month 1) (cass == 0)).map fun _ => ())
    (.value ())

/-- Monthly `Art. 100(1)` non-taxable pension allowance in force in a month of `incomeYear`, read from the
    schedule `pensionNonTaxableMonthlyAmount`. `evalArt130ForeignIncomeTax` tests the income year for coverage
    first. -/
private def monthlyPensionAllowanceExactBani (incomeYear month : Nat) : Rat :=
  ((RoFiscal.Parameters.Investment.pensionNonTaxableMonthlyAmount.stepOn (ymd incomeYear month 1)).value : Rat)

/-- Exact schedule calculation for standard foreign pensions (`Art. 130(2^1)`, `HG 1/2016 IV pct. 45(3)`,
    `Art. 153(2)`, `Art. 155(1)`, `Art. 157^6`):
    - Counts monthly `Art. 100(1)` allowances ONLY for months with a positive pension payment (`0 < grossPaymentRonBani`),
      preventing zero-payment rows from lowering certified PIT.
    - Floors ordinary PIT annually (`max(0, sum gross - sum allowances - CASS)`).
    - Evaluates `Art. 157^6` CASS month by month (`pensionCassIfSubjectExactBani`) using per-month `subjectToRomanianPensionCassArt153_2`
      so partial-year foreign health cover is computed accurately, blocking only when an omitted affected month can change PIT.
    - A month from January 2029 whose CASS would lower the PIT waits for an act (`evalDuePensionCassSettled`). -/
private def evalForeignStandardPensionSchedule (incomeYear : Nat)
    (entries : List Art130StandardPensionMonth) : Verdict (Rat × Rat × Rat × Rat) :=
  let months := entries.map (·.month)
  if entries.any (fun e => e.month < 1 || 12 < e.month) || hasDupList months then
    .blocked (.conflict clauseIdArt130InvalidPensionMonths clauseIdArt130InvalidPensionMonths)
  else
    let (grossSum, allowSum, knownCassSum, unkCassSum) :=
      entries.foldl
        (fun (gAcc, aAcc, kAcc, uAcc) e =>
          let g : Rat := (e.grossPaymentRonBani : Rat)
          let al : Rat :=
            if 0 < e.grossPaymentRonBani then monthlyPensionAllowanceExactBani incomeYear e.month else 0
          let potCass : Rat := pensionCassIfSubjectExactBani incomeYear e.month g
          let addKnown : Rat := if e.subjectToRomanianPensionCassArt153_2 == some true then potCass else 0
          let addUnk : Rat := if e.subjectToRomanianPensionCassArt153_2.isNone then potCass else 0
          (gAcc + g, aAcc + al, kAcc + addKnown, uAcc + addUnk))
        ((0 : Rat), (0 : Rat), (0 : Rat), (0 : Rat))
    let preCassAnnual : Rat := RatUtil.clampNonneg (grossSum - allowSum)
    Core.Verdict.bind (evalDuePensionCassSettled incomeYear (entries.map fun e =>
      (e.month, if e.subjectToRomanianPensionCassArt153_2 == some true && 0 < preCassAnnual then
        pensionCassIfSubjectExactBani incomeYear e.month (e.grossPaymentRonBani : Rat) else 0))) fun _ =>
    if 0 < unkCassSum && knownCassSum < preCassAnnual then
      let missingRows :=
        entries.zipIdx.filterMap fun (e, idx) =>
          let potCass : Rat := pensionCassIfSubjectExactBani incomeYear e.month (e.grossPaymentRonBani : Rat)
          if e.subjectToRomanianPensionCassArt153_2.isNone && 0 < potCass then
            some (factKeyArt130StandardPensionCass idx)
          else none
      .blocked (.missing missingRows)
    else
      let cassDed : Rat := RatUtil.minRat knownCassSum preCassAnnual
      let taxableAnnual : Rat := preCassAnnual - cassDed
      .value (grossSum, allowSum, cassDed, taxableAnnual)

/-- Exact schedule calculation for comparable foreign private pensions (`Art. 130(2^2)`,
    `Art. 100(2)-(5)`, `Art. 153(2)`, `Art. 155(1)` & `Art. 157^6`):
    - Validates lump-sum chronology (`≤ 1` entry) BEFORE checking `hasNetContributionDocs`.
    - Counts monthly allowances ONLY on months with a positive pension payment (`0 < grossPaymentRonBani`).
    - When `hasDocs = false`, falls back to the `Art. 130(2^1)` gross-based annual ordinary PIT floor
      with per-month `Art. 157^6` CASS applicability.
    - When `hasDocs = true`, preserves monthly `Art. 100(3),(5)` instalment taxation (`base = max(0, gross - contrib)`)
      with per-month `Art. 157^6` CASS applicability. The contributions leave only the taxable income of `Art. 100(2)-(5)`
      ("sumele care depășesc contribuțiile nete"). `Art. 157^6` deducts nothing but its monthly amount "din venitul din
      pensie", and `Art. 99(2)` counts every right received from a fund as pension income, so CASS is computed on the
      gross payment, as for a domestic fund (`CapitalGains.evalPrivatePensionPayoutTax`). -/
private def evalForeignPrivatePensionSchedule (incomeYear : Nat)
    (hasDocs isLumpSum : Bool) (entries : List Art130PrivatePensionMonth) :
    Verdict (Bool × Rat × Rat × Rat × Rat) :=
  let months := entries.map (·.month)
  if entries.any (fun e => e.month < 1 || 12 < e.month) || hasDupList months ||
     (isLumpSum && 1 < entries.length) then
    .blocked (.conflict clauseIdArt130InvalidPensionMonths clauseIdArt130InvalidPensionMonths)
  else if !hasDocs && entries.any (fun e => 0 < e.documentedNetContributionsRonBani) then
    .blocked (.conflict clauseIdArt130InvalidRealExpenses clauseIdArt130InvalidRealExpenses)
  else if !hasDocs then
    let (grossSum, allowSum, knownCassSum, unkCassSum) :=
      entries.foldl
        (fun (gAcc, aAcc, kAcc, uAcc) e =>
          let g : Rat := (e.grossPaymentRonBani : Rat)
          let al : Rat :=
            if 0 < e.grossPaymentRonBani then monthlyPensionAllowanceExactBani incomeYear e.month else 0
          let potCass : Rat := pensionCassIfSubjectExactBani incomeYear e.month g
          let addKnown : Rat := if e.subjectToRomanianPensionCassArt153_2 == some true then potCass else 0
          let addUnk : Rat := if e.subjectToRomanianPensionCassArt153_2.isNone then potCass else 0
          (gAcc + g, aAcc + al, kAcc + addKnown, uAcc + addUnk))
        ((0 : Rat), (0 : Rat), (0 : Rat), (0 : Rat))
    let preCassAnnual : Rat := RatUtil.clampNonneg (grossSum - allowSum)
    Core.Verdict.bind (evalDuePensionCassSettled incomeYear (entries.map fun e =>
      (e.month, if e.subjectToRomanianPensionCassArt153_2 == some true && 0 < preCassAnnual then
        pensionCassIfSubjectExactBani incomeYear e.month (e.grossPaymentRonBani : Rat) else 0))) fun _ =>
    if 0 < unkCassSum && knownCassSum < preCassAnnual then
      let missingRows :=
        entries.zipIdx.filterMap fun (e, idx) =>
          let potCass : Rat := pensionCassIfSubjectExactBani incomeYear e.month (e.grossPaymentRonBani : Rat)
          if e.subjectToRomanianPensionCassArt153_2.isNone && 0 < potCass then
            some (factKeyArt130PrivatePensionCass idx)
          else none
      .blocked (.missing missingRows)
    else
      let cassDed : Rat := RatUtil.minRat knownCassSum preCassAnnual
      let taxableAnnual : Rat := preCassAnnual - cassDed
      .value (true, grossSum, allowSum, cassDed, taxableAnnual)
  else
    let (grossSum, dedSum, preCassSum, knownCassDedSum, unkCassDedSum) :=
      entries.foldl
        (fun (gAcc, dAcc, pAcc, kAcc, uAcc) e =>
          let g : Rat := (e.grossPaymentRonBani : Rat)
          let cDoc : Rat := (e.documentedNetContributionsRonBani : Rat)
          let base : Rat := RatUtil.clampNonneg (g - cDoc)
          let al : Rat :=
            if 0 < e.grossPaymentRonBani then monthlyPensionAllowanceExactBani incomeYear e.month else 0
          let preCass : Rat := RatUtil.clampNonneg (base - al)
          let potCass : Rat := pensionCassIfSubjectExactBani incomeYear e.month g
          let potCassDed : Rat := RatUtil.minRat potCass preCass
          let addKnown : Rat := if e.subjectToRomanianPensionCassArt153_2 == some true then potCassDed else 0
          let addUnk : Rat := if e.subjectToRomanianPensionCassArt153_2.isNone then potCassDed else 0
          (gAcc + g, dAcc + cDoc + al, pAcc + preCass, kAcc + addKnown, uAcc + addUnk))
        ((0 : Rat), (0 : Rat), (0 : Rat), (0 : Rat), (0 : Rat))
    Core.Verdict.bind (evalDuePensionCassSettled incomeYear (entries.map fun e =>
      let base : Rat := RatUtil.clampNonneg ((e.grossPaymentRonBani : Rat) - (e.documentedNetContributionsRonBani : Rat))
      let preCass : Rat := RatUtil.clampNonneg (base - monthlyPensionAllowanceExactBani incomeYear e.month)
      (e.month, if e.subjectToRomanianPensionCassArt153_2 == some true then
        RatUtil.minRat (pensionCassIfSubjectExactBani incomeYear e.month (e.grossPaymentRonBani : Rat)) preCass
        else 0))) fun _ =>
    if 0 < unkCassDedSum then
      let missingRows :=
        entries.zipIdx.filterMap fun (e, idx) =>
          let g : Rat := (e.grossPaymentRonBani : Rat)
          let cDoc : Rat := (e.documentedNetContributionsRonBani : Rat)
          let preCass : Rat := RatUtil.clampNonneg (g - cDoc - monthlyPensionAllowanceExactBani incomeYear e.month)
          let potCass : Rat := RatUtil.minRat (pensionCassIfSubjectExactBani incomeYear e.month g) preCass
          if e.subjectToRomanianPensionCassArt153_2.isNone && 0 < potCass then
            some (factKeyArt130PrivatePensionCass idx)
          else none
      .blocked (.missing missingRows)
    else
      .value (false, grossSum, dedSum, knownCassDedSum, preCassSum - knownCassDedSum)

/-- The year a foreign dividend was distributed, and none for other income. -/
private def distributedYearOf : Art130ForeignIncomeKind → Option Nat
  | .foreignDividends _ distributedYear _ => some distributedYear
  | _ => none

/-- Public Gold catalog evaluator for `Fiscal Code Art. 130(1), (2), (2^1), (2^2), (3), (3^1), (4)`.
    - Enforces `Art. 130(1)` worldwide liability for Romanian residents (`Art. 59(1)(a),(2),(2^1)`).
    - Extends domestic non-taxable/exempt parity (`Art. 130(3)`), distinguishing genuinely non-reportable
      income from domestic exemptions still declared via D212 (e.g., `Art. 122(5)` disability relief).
    - Replaces domestic income norms with `Art. 68` real system or gross foreign income (`Art. 130(3^1)`),
      and preserves reportable real-system fiscal losses (`Art. 118(7)`, `Art. 122(1),(4)`) on D212.
    - Computes exact per-month `Art. 100` allowances & `Art. 157^6` CASS, each at the amount in force in the month, for
      foreign standard (`Art. 130(2^1)`) and comparable private (`Art. 130(2^2)`) pensions without annual averaging.
      From January 2029 a pension whose CASS would lower the tax waits for an act (`Art168.evalPensionCassApplies`).
    - Applies category-specific Romanian rates (dividends at the rate of their year of distribution, read from
      the schedule `dividendTaxRate`, and post-`Art. 119` direct capital gains at the rate of
      the income year, read from the schedule `annualCapitalGainTaxRate`) and integrates
      treaty relief with the `Art. 122(3)` May 25 D212 deadline (`Art. 130(4)`).
    - An income year before 2025 is blocked with `beforeCoverage`, and so is a year before a schedule starts.
      A dividend distributed before the first day of `dividendTaxRate` is blocked with that day before the
      residence status is read (`OUG 156/2024 Art. LXV alin. (4)`). -/
def evalArt130ForeignIncomeTax (inp : Art130ForeignIncomeFacts) : Verdict Art130ForeignIncomeResult :=
  let firstDividendDay := RoFiscal.Parameters.Income.dividendTaxRate.earliest.first
  if inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if (distributedYearOf inp.incomeKind).any (fun year => decide (ymd year 1 1 < firstDividendDay)) then
    .blocked (.beforeCoverage firstDividendDay)
  else
  match inp.residenceStatus with
  | .nonResidentNotWorldwideTaxable =>
      .value {
        worldwideTaxableInRomania := false
        exemptByDomesticParityArt130_3 := false
        replacedDomesticNormWithRealOrGrossArt130_3s1 := false
        fellBackToGrossPensionArt130_2s2 := false
        grossIncomeRonExactBani := 0
        deductionsAndAllowancesExactBani := 0
        annualFiscalLossRonExactBani := 0
        cassDeductedForPitExactBani := 0
        taxableBaseRonExactBani := 0
        appliedTaxRatePct := 0
        roTaxBeforeReliefExactBani := 0
        foreignTaxCreditOrExemptionExactBani := 0
        netRoTaxPayableExactBani := 0
        netRoTaxPayableArt66Bani := 0
        d212FilingRequired := false
        d212FilingAndPaymentDueDay := none
        paymentDestination := .noneNoTaxDue
      }
  | .romanianDomicileArt59_1a | .foreignIndividualWorldwideResidentArt59_2_2s1 =>
      match inp.incomeKind with
      | .domesticParityNonTaxableOrExemptArt130_3 gross requiresD212 =>
          -- F8: Art. 130(3) always yields 0 Romanian tax, but only omits D212 when income is non-reportable in Romania
          let mustFile : Bool := requiresD212 && 0 < gross
          let dueV : Verdict (Option Day) :=
            if mustFile then
              Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) (fun d => .value (some d))
            else .value none
          Core.Verdict.bind dueV fun dueOpt =>
          .value {
            worldwideTaxableInRomania := true
            exemptByDomesticParityArt130_3 := true
            replacedDomesticNormWithRealOrGrossArt130_3s1 := false
            fellBackToGrossPensionArt130_2s2 := false
            grossIncomeRonExactBani := (gross : Rat)
            deductionsAndAllowancesExactBani := (gross : Rat)
            annualFiscalLossRonExactBani := 0
            cassDeductedForPitExactBani := 0
            taxableBaseRonExactBani := 0
            appliedTaxRatePct := 0
            roTaxBeforeReliefExactBani := 0
            foreignTaxCreditOrExemptionExactBani := 0
            netRoTaxPayableExactBani := 0
            netRoTaxPayableArt66Bani := 0
            d212FilingRequired := mustFile
            d212FilingAndPaymentDueDay := dueOpt
            paymentDestination := .noneNoTaxDue
          }
      | otherKind =>
            let baseV : Verdict (Bool × Bool × Rat × Rat × Rat × Rat × Rat × Nat) :=
              -- (replacedNorm, fellBackGrossPension, gross, deds, loss, cass, taxable, ratePct)
              match otherKind with
              | .foreignEquivalentOfDomesticNormArt130_3s1 gross useReal exp =>
                  if !useReal && 0 < exp then
                    .blocked (.conflict clauseIdArt130InvalidRealExpenses clauseIdArt130InvalidRealExpenses)
                  else
                    let d : Rat := if useReal then (exp : Rat) else 0
                    let tb : Rat := RatUtil.clampNonneg ((gross : Rat) - d)
                    let loss : Rat := if useReal then RatUtil.clampNonneg (d - (gross : Rat)) else 0
                    .value (true, false, (gross : Rat), d, loss, 0, tb, 10)
              | .standardForeignPensionArt130_2s1 entries =>
                  Core.Verdict.bind (evalForeignStandardPensionSchedule inp.incomeYear entries)
                    fun (g, al, ca, tb) =>
                  .value (false, false, g, al, 0, ca, tb, 10)
              | .comparablePrivateForeignPensionArt130_2s2 hasDocs isLumpSum entries =>
                  Core.Verdict.bind (evalForeignPrivatePensionSchedule inp.incomeYear hasDocs isLumpSum entries)
                    fun (fellBack, g, de, ca, tb) =>
                  .value (false, fellBack, g, de, 0, ca, tb, 10)
              | .independentActivityRealSystemArt68 gross exp =>
                  let tb : Rat := RatUtil.clampNonneg ((gross : Rat) - (exp : Rat))
                  let loss : Rat := RatUtil.clampNonneg ((exp : Rat) - (gross : Rat))
                  .value (false, false, (gross : Rat), (exp : Rat), loss, 0, tb, 10)
              | .rentalGrossArt84 gross =>
                  let ded : Rat := (gross : Rat) * ((20 : Rat) / 100)
                  .value (false, false, (gross : Rat), ded, 0, 0, (gross : Rat) - ded, 10)
              | .intellectualPropertyStandardArt70 gross =>
                  let ded : Rat := (gross : Rat) * ((40 : Rat) / 100)
                  .value (false, false, (gross : Rat), ded, 0, 0, (gross : Rat) - ded, 10)
              | .foreignDividends gross distributedYear interimStart =>
                  Core.Verdict.bind (foreignDividendRatePctFor distributedYear interimStart) fun ratePct =>
                  if inp.incomeYear < distributedYear then .blocked (.conflict 9707 9707)
                  else .value (false, false, (gross : Rat), 0, 0, 0, (gross : Rat), ratePct)
              | .foreignInterest gross =>
                  .value (false, false, (gross : Rat), 0, 0, 0, (gross : Rat), 10)
              | .foreignDirectCapitalGain netGain =>
                  Core.Verdict.bind (RoFiscal.Parameters.Income.annualCapitalGainTaxRate.eval (ymd (inp.incomeYear : Int) 1 1)) fun rate =>
                  .value (false, false, (netGain : Rat), 0, 0, 0, (netGain : Rat), wholePercent rate)
              | .otherForeignTaxableGross10Pct gross =>
                  .value (false, false, (gross : Rat), 0, 0, 0, (gross : Rat), 10)
              | .domesticParityNonTaxableOrExemptArt130_3 gross _ =>
                  .value (false, false, (gross : Rat), (gross : Rat), 0, 0, 0, 0)
            Core.Verdict.bind baseV fun (repNorm, fellBack, grossR, dedsR, lossR, cassR, tbR, rPct) =>
            -- F8: preserve D212 filing for reportable real-system losses (gross=0, expenses>0)
            let hasReportableIncomeOrLoss : Bool := 0 < grossR || 0 < lossR
            let dueV : Verdict (Option Day) :=
              if hasReportableIncomeOrLoss then
                Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) (fun d => .value (some d))
              else .value none
            Core.Verdict.bind dueV fun dueOpt =>
            let roTax : Rat := tbR * ((rPct : Rat) / 100)
            let (relief, netTax) : Rat × Rat :=
              match inp.treatyRelief with
              | .noTreatyOrUnqualified => (0, roTax)
              | .exemptionMethodQualified => (roTax, 0)
              | .creditMethodQualified paidRon =>
                  let cr := RatUtil.minRat (paidRon : Rat) roTax
                  (cr, roTax - cr)
            let netTax66 : Bani := roundArt66HalfDownRat netTax
            let dest : Art116PaymentDestination := if 0 < netTax66 then .stateBudget else .noneNoTaxDue
            .value {
              worldwideTaxableInRomania := true
              exemptByDomesticParityArt130_3 := false
              replacedDomesticNormWithRealOrGrossArt130_3s1 := repNorm
              fellBackToGrossPensionArt130_2s2 := fellBack
              grossIncomeRonExactBani := grossR
              deductionsAndAllowancesExactBani := dedsR
              annualFiscalLossRonExactBani := lossR
              cassDeductedForPitExactBani := cassR
              taxableBaseRonExactBani := tbR
              appliedTaxRatePct := rPct
              roTaxBeforeReliefExactBani := roTax
              foreignTaxCreditOrExemptionExactBani := relief
              netRoTaxPayableExactBani := netTax
              netRoTaxPayableArt66Bani := netTax66
              d212FilingRequired := hasReportableIncomeOrLoss
              d212FilingAndPaymentDueDay := dueOpt
              paymentDestination := dest
            }

/-! ## 7. Article 131 — Foreign Tax Credit / Exemption, Documentary Proof & BNR FX / Triangulation -/

/-- Currency conversion rule under `Art. 131(6)`. -/
inductive Art131FxConversion where
  | ronAlready
  | bnrQuotedCurrency (bnrAnnualAvgRate4 : Option Nat)
  | unquotedCurrencyTriangulated (sourceToIntlRate4 : Nat) (bnrIntlAnnualAvgRate4 : Option Nat)
deriving DecidableEq, Repr

/-- Documentary proof of foreign tax payment under `Art. 131(3)(b)`. -/
inductive Art131ProofDocument where
  | foreignCompetentAuthorityCertificate
  | payerOrWithholdingAgentCertificate (foreignAuthorityDoesNotIssue : Bool) (incomeWithheldAtSource : Bool)
  | foreignTaxReturnCopyPlusPaymentProof (foreignAuthorityDoesNotIssue : Bool) (incomeWithheldAtSource : Bool)
  | noneNoDocument
deriving DecidableEq, Repr

structure Art131ForeignItemFacts where
  countryId : Nat
  incomeKindId : Nat
  sourceId : Nat
  treatyMethod : RoFiscal.Articles.PitSscResidual.TreatyReliefMethod
  incomeInArt61Category : Bool
  foreignTaxActuallyPaid : Bool
  proofDocument : Art131ProofDocument
  proofMatchesSameIncomeAndPeriod : Option Bool
  foreignTaxPaymentYear : Nat
  roCategoryTaxRatePct : Nat
  fxConversion : Art131FxConversion
  foreignTaxableIncomeMinor : Nat
  foreignTaxPaidMinor : Nat
deriving DecidableEq, Repr

structure Art131PortfolioFacts where
  isRomanianTaxResidentArt131_1 : Bool
  incomeYear : Nat
  pitDeclarationYear : Nat
  items : List Art131ForeignItemFacts
deriving DecidableEq, Repr

structure Art131ItemResult where
  countryId : Nat
  incomeKindId : Nat
  sourceId : Nat
  documentaryProofValidArt131_3b : Bool
  paymentYearMatchesArt131_4 : Bool
  convertedIncomeRonExactBani : Rat
  convertedForeignTaxPaidRonExactBani : Rat
  roTaxBeforeReliefExactBani : Rat
  creditAllowedExactBani : Rat
  exemptedRoTaxExactBani : Rat
  netRoTaxPayableExactBani : Rat
  netRoTaxPayableArt66Bani : Bani
deriving DecidableEq, Repr

structure Art131PortfolioResult where
  art131AppliesToRomanianResident : Bool
  evaluatedItemsCount : Nat
  itemResults : List Art131ItemResult
  totalConvertedIncomeRonExactBani : Rat
  totalRoTaxBeforeReliefExactBani : Rat
  totalForeignTaxCreditAllowedExactBani : Rat
  totalExemptedRoTaxExactBani : Rat
  totalNetRoTaxPayableExactBani : Rat
  totalNetRoTaxPayableArt66Bani : Bani
  mustDeclareInD212 : Bool
  d212FilingAndPaymentDueDay : Option Day
  paymentDestination : Art116PaymentDestination
deriving DecidableEq, Repr

def isArt131ProofValid : Art131ProofDocument → Bool
  | .foreignCompetentAuthorityCertificate => true
  | .payerOrWithholdingAgentCertificate noAuth withheld => noAuth && withheld
  | .foreignTaxReturnCopyPlusPaymentProof noAuth withheld => noAuth && !withheld
  | .noneNoDocument => false

private def convertArt131Fx (idx : Nat) (fx : Art131FxConversion) (amountMinor : Nat) : Verdict Rat :=
  match fx with
  | .ronAlready => .value (amountMinor : Rat)
  | .bnrQuotedCurrency none => .blocked (.missing [factKeyArt131BnrQuotedFx idx])
  | .bnrQuotedCurrency (some r4) =>
      if r4 == 0 then .blocked (.conflict clauseIdArt131InvalidFxRate clauseIdArt131InvalidFxRate)
      else .value ((amountMinor : Rat) * ((r4 : Rat) / 10000))
  | .unquotedCurrencyTriangulated _ none => .blocked (.missing [factKeyArt131UnquotedFx idx])
  | .unquotedCurrencyTriangulated s4 (some b4) =>
      if s4 == 0 || b4 == 0 then
        .blocked (.conflict clauseIdArt131InvalidFxRate clauseIdArt131InvalidFxRate)
      else
        .value ((amountMinor : Rat) * ((s4 : Rat) / 10000) * ((b4 : Rat) / 10000))

private def evalOneArt131Item (incomeYear : Nat) (idx : Nat) (it : Art131ForeignItemFacts) :
    Verdict Art131ItemResult :=
  if 100 < it.roCategoryTaxRatePct then
    .blocked (.conflict clauseIdArt131InvalidTaxRate clauseIdArt131InvalidTaxRate)
  else if (it.foreignTaxActuallyPaid && it.foreignTaxPaidMinor == 0) ||
          (!it.foreignTaxActuallyPaid && 0 < it.foreignTaxPaidMinor) then
    .blocked (.conflict clauseIdArt131InconsistentTaxPaidFlag clauseIdArt131InconsistentTaxPaidFlag)
  else
    Core.Verdict.bind (convertArt131Fx idx it.fxConversion it.foreignTaxableIncomeMinor) fun incRon =>
    Core.Verdict.bind (convertArt131Fx idx it.fxConversion it.foreignTaxPaidMinor) fun paidRon =>
    let roTax : Rat := incRon * ((it.roCategoryTaxRatePct : Rat) / 100)
    let proofOk : Bool := it.foreignTaxActuallyPaid && isArt131ProofValid it.proofDocument
    let yearOk : Bool := it.foreignTaxPaymentYear == incomeYear
    match it.treatyMethod with
    | .noTreatyInForce =>
        .value {
          countryId := it.countryId
          incomeKindId := it.incomeKindId
          sourceId := it.sourceId
          documentaryProofValidArt131_3b := proofOk
          paymentYearMatchesArt131_4 := yearOk
          convertedIncomeRonExactBani := incRon
          convertedForeignTaxPaidRonExactBani := paidRon
          roTaxBeforeReliefExactBani := roTax
          creditAllowedExactBani := 0
          exemptedRoTaxExactBani := 0
          netRoTaxPayableExactBani := roTax
          netRoTaxPayableArt66Bani := roundArt66HalfDownRat roTax
        }
    | .exemptionMethod =>
        -- F1: Art. 131(3) & HG 1/2016 IV pct. 46(10) apply documentary proof gates to BOTH credit and exemption;
        -- zero-foreign-tax exemption claims require a specific treaty override under Art. 1(3) and are referred!
        if !it.incomeInArt61Category then
          .value {
            countryId := it.countryId
            incomeKindId := it.incomeKindId
            sourceId := it.sourceId
            documentaryProofValidArt131_3b := proofOk
            paymentYearMatchesArt131_4 := yearOk
            convertedIncomeRonExactBani := incRon
            convertedForeignTaxPaidRonExactBani := paidRon
            roTaxBeforeReliefExactBani := roTax
            creditAllowedExactBani := 0
            exemptedRoTaxExactBani := 0
            netRoTaxPayableExactBani := roTax
            netRoTaxPayableArt66Bani := roundArt66HalfDownRat roTax
          }
        else if !it.foreignTaxActuallyPaid then
          .blocked (.outOfScope scopeArt131ZeroTaxExemptionTreatyOverride)
        else if !proofOk then
          .value {
            countryId := it.countryId
            incomeKindId := it.incomeKindId
            sourceId := it.sourceId
            documentaryProofValidArt131_3b := false
            paymentYearMatchesArt131_4 := yearOk
            convertedIncomeRonExactBani := incRon
            convertedForeignTaxPaidRonExactBani := paidRon
            roTaxBeforeReliefExactBani := roTax
            creditAllowedExactBani := 0
            exemptedRoTaxExactBani := 0
            netRoTaxPayableExactBani := roTax
            netRoTaxPayableArt66Bani := roundArt66HalfDownRat roTax
          }
        else if !yearOk then
          .blocked (.outOfScope scopeArt131CrossYearReconciliation)
        else
          match it.proofMatchesSameIncomeAndPeriod with
          | none => .blocked (.missing [factKeyArt131ProofPeriodMatch idx])
          | some false =>
              .value {
                countryId := it.countryId
                incomeKindId := it.incomeKindId
                sourceId := it.sourceId
                documentaryProofValidArt131_3b := proofOk
                paymentYearMatchesArt131_4 := yearOk
                convertedIncomeRonExactBani := incRon
                convertedForeignTaxPaidRonExactBani := paidRon
                roTaxBeforeReliefExactBani := roTax
                creditAllowedExactBani := 0
                exemptedRoTaxExactBani := 0
                netRoTaxPayableExactBani := roTax
                netRoTaxPayableArt66Bani := roundArt66HalfDownRat roTax
              }
          | some true =>
              .value {
                countryId := it.countryId
                incomeKindId := it.incomeKindId
                sourceId := it.sourceId
                documentaryProofValidArt131_3b := proofOk
                paymentYearMatchesArt131_4 := yearOk
                convertedIncomeRonExactBani := incRon
                convertedForeignTaxPaidRonExactBani := paidRon
                roTaxBeforeReliefExactBani := roTax
                creditAllowedExactBani := 0
                exemptedRoTaxExactBani := roTax
                netRoTaxPayableExactBani := 0
                netRoTaxPayableArt66Bani := 0
              }
    | .creditMethod =>
        if !it.incomeInArt61Category || !proofOk then
          .value {
            countryId := it.countryId
            incomeKindId := it.incomeKindId
            sourceId := it.sourceId
            documentaryProofValidArt131_3b := proofOk
            paymentYearMatchesArt131_4 := yearOk
            convertedIncomeRonExactBani := incRon
            convertedForeignTaxPaidRonExactBani := paidRon
            roTaxBeforeReliefExactBani := roTax
            creditAllowedExactBani := 0
            exemptedRoTaxExactBani := 0
            netRoTaxPayableExactBani := roTax
            netRoTaxPayableArt66Bani := roundArt66HalfDownRat roTax
          }
        else if !yearOk then
          .blocked (.outOfScope scopeArt131CrossYearReconciliation)
        else
          match it.proofMatchesSameIncomeAndPeriod with
          | none => .blocked (.missing [factKeyArt131ProofPeriodMatch idx])
          | some false =>
              .value {
                countryId := it.countryId
                incomeKindId := it.incomeKindId
                sourceId := it.sourceId
                documentaryProofValidArt131_3b := proofOk
                paymentYearMatchesArt131_4 := yearOk
                convertedIncomeRonExactBani := incRon
                convertedForeignTaxPaidRonExactBani := paidRon
                roTaxBeforeReliefExactBani := roTax
                creditAllowedExactBani := 0
                exemptedRoTaxExactBani := 0
                netRoTaxPayableExactBani := roTax
                netRoTaxPayableArt66Bani := roundArt66HalfDownRat roTax
              }
          | some true =>
              let credit : Rat := RatUtil.minRat paidRon roTax
              let netPay : Rat := roTax - credit
              .value {
                countryId := it.countryId
                incomeKindId := it.incomeKindId
                sourceId := it.sourceId
                documentaryProofValidArt131_3b := proofOk
                paymentYearMatchesArt131_4 := yearOk
                convertedIncomeRonExactBani := incRon
                convertedForeignTaxPaidRonExactBani := paidRon
                roTaxBeforeReliefExactBani := roTax
                creditAllowedExactBani := credit
                exemptedRoTaxExactBani := 0
                netRoTaxPayableExactBani := netPay
                netRoTaxPayableArt66Bani := roundArt66HalfDownRat netPay
              }

private def missingArt131FxFacts (items : List Art131ForeignItemFacts) : List FactKey :=
  items.zipIdx.filterMap fun (it, idx) =>
    match it.fxConversion with
    | .bnrQuotedCurrency none => some (factKeyArt131BnrQuotedFx idx)
    | .unquotedCurrencyTriangulated _ none => some (factKeyArt131UnquotedFx idx)
    | _ => none

private def missingArt131ProofFacts (incomeYear : Nat) (items : List Art131ForeignItemFacts) : List FactKey :=
  items.zipIdx.filterMap fun (it, idx) =>
    let proofOk : Bool := it.foreignTaxActuallyPaid && isArt131ProofValid it.proofDocument
    let yearOk : Bool := it.foreignTaxPaymentYear == incomeYear
    let needsProof : Bool :=
      match it.treatyMethod with
      | .noTreatyInForce => false
      | .exemptionMethod | .creditMethod =>
          it.incomeInArt61Category && proofOk && yearOk && it.proofMatchesSameIncomeAndPeriod.isNone
    if needsProof then some (factKeyArt131ProofPeriodMatch idx) else none

private def mapArt131Items (incomeYear : Nat) (items : List Art131ForeignItemFacts) :
    Verdict (List Art131ItemResult) :=
  let rec go (idx : Nat) : List Art131ForeignItemFacts → Verdict (List Art131ItemResult)
    | [] => .value []
    | x :: xs =>
        Core.Verdict.bind (evalOneArt131Item incomeYear idx x) fun r =>
        Core.Verdict.bind (go (idx + 1) xs) fun rs =>
        .value (r :: rs)
  match go 0 items with
  | .blocked (.missing [fk]) =>
      match fk with
      | .inputFact "inp_items_fx_conversion_bnr_quoted_currency_bnr_annual_avg_rate4" _
      | .inputFact "inp_items_fx_conversion_unquoted_currency_triangulated_bnr_intl_annual_avg_rate4" _ =>
          .blocked (.missing (missingArt131FxFacts items))
      | .inputFact "inp_items_proof_matches_same_income_and_period" _ =>
          .blocked (.missing (missingArt131ProofFacts incomeYear items))
      | _ => .blocked (.missing [fk])
  | other => other

/-- Public Gold catalog evaluator for `Fiscal Code Art. 131(1)-(4), (6)` (and `HG 1/2016 Titlul IV pct. 46`).
    - Enforces `Art. 131(1)` Romanian tax residence gate and same-period binding (`pitDeclarationYear = incomeYear`
      and `foreignTaxPaymentYear = incomeYear`, referring cross-year reconciliation under `Art. 131(4)`).
    - Converts BNR-quoted foreign currencies using the income-year BNR annual average rate (`Art. 131(6)`), and triangulates
      unquoted currencies via an international currency (`source -> EUR/USD -> RON`, `Art. 131(6)(a)-(b)`).
    - Enforces all three cumulative documentary proof paths of `Art. 131(3)(b)` and `HG 1/2016 IV pct. 46(10)` for BOTH
      credit and exemption methods, referring zero-foreign-tax treaty-override claims under `Art. 1(3)` when unestablished.
    - Applies per-`(country, incomeKind, source)` isolation (`HG 1/2016 IV pct. 46(1),(3),(6)`) and per-item `Art. 66`
      1-leu rounding, credit cap at Romanian tax, mandatory D212 declaration (`Art. 131(2)`), and CPF Art. 75 adjusted May 25 deadline. -/
def evalArt131ForeignTaxReliefAndFx (inp : Art131PortfolioFacts) : Verdict Art131PortfolioResult :=
  if inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if !inp.isRomanianTaxResidentArt131_1 then
    .value {
      art131AppliesToRomanianResident := false
      evaluatedItemsCount := 0
      itemResults := []
      totalConvertedIncomeRonExactBani := 0
      totalRoTaxBeforeReliefExactBani := 0
      totalForeignTaxCreditAllowedExactBani := 0
      totalExemptedRoTaxExactBani := 0
      totalNetRoTaxPayableExactBani := 0
      totalNetRoTaxPayableArt66Bani := 0
      mustDeclareInD212 := false
      d212FilingAndPaymentDueDay := none
      paymentDestination := .noneNoTaxDue
    }
  else if inp.pitDeclarationYear != inp.incomeYear then
    .blocked (.outOfScope scopeArt131CrossYearReconciliation)
  else
    let keys := inp.items.map (fun it => (it.countryId, it.incomeKindId, it.sourceId))
    if hasDupList keys then
      .blocked (.conflict clauseIdArt131DuplicateCountryKind clauseIdArt131DuplicateCountryKind)
    else
      Core.Verdict.bind (mapArt131Items inp.incomeYear inp.items) fun results =>
      let dueV : Verdict (Option Day) :=
        if results.isEmpty then .value none
        else Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) (fun d => .value (some d))
      Core.Verdict.bind dueV fun dueOpt =>
      let totInc := results.foldl (fun a r => a + r.convertedIncomeRonExactBani) (0 : Rat)
      let totRo := results.foldl (fun a r => a + r.roTaxBeforeReliefExactBani) (0 : Rat)
      let totCr := results.foldl (fun a r => a + r.creditAllowedExactBani) (0 : Rat)
      let totEx := results.foldl (fun a r => a + r.exemptedRoTaxExactBani) (0 : Rat)
      let totNet := results.foldl (fun a r => a + r.netRoTaxPayableExactBani) (0 : Rat)
      let totNet66 : Bani := results.foldl (fun a r => a + r.netRoTaxPayableArt66Bani) 0
      let dest : Art116PaymentDestination := if 0 < totNet66 then .stateBudget else .noneNoTaxDue
      .value {
        art131AppliesToRomanianResident := true
        evaluatedItemsCount := results.length
        itemResults := results
        totalConvertedIncomeRonExactBani := totInc
        totalRoTaxBeforeReliefExactBani := totRo
        totalForeignTaxCreditAllowedExactBani := totCr
        totalExemptedRoTaxExactBani := totEx
        totalNetRoTaxPayableExactBani := totNet
        totalNetRoTaxPayableArt66Bani := totNet66
        mustDeclareInD212 := !results.isEmpty
        d212FilingAndPaymentDueDay := dueOpt
        paymentDestination := dest
      }

/-! ## 8. Universal Formal Proofs & Kernel Regressions -/

private theorem bindVerdict_eq_value {α β : Type} {v : Verdict α} {f : α → Verdict β} {r : β}
    (h : Core.Verdict.bind v f = .value r) : ∃ x, v = .value x ∧ f x = .value r := by
  cases v with
  | value x => exact ⟨x, rfl, h⟩
  | blocked b => cases h
  | ask q y n => cases h

/-- T1 (`Art. 116(7)`): Any D212 other-source taxpayer covered specifically by `Art. 116(1)`
    (NOT `Art. 116(1^1)`) is exempt from both the Fiscal Record Register and accounting records. -/
theorem art116_7_other_source_d212_exempt_from_register_and_accounting
    (inp : Art116OtherSourceFacts) (res : Art116OtherSourceResult)
    (h : evalArt116OtherSourceD212 inp = .value res)
    (hcov : res.coveredByArt116_1 = true) :
    res.exemptFromFiscalRegisterArt116_7 = some true ∧
    res.exemptFromAccountingRecordsArt116_7 = some true := by
  unfold evalArt116OtherSourceD212 at h
  split at h
  · cases h
  · cases hk : inp.kind with
    | art115FinalWithholdingExcluded =>
        rw [hk] at h; dsimp only at h; cases h; simp at hcov
    | otherTaxableGrossArt116_2a cash inKind =>
        rw [hk] at h; dsimp only at h
        rcases bindVerdict_eq_value h with ⟨_, _, h⟩
        cases h; simp
    | litM1DirectGrossArt116_1 cash inKind =>
        rw [hk] at h; dsimp only at h
        rcases bindVerdict_eq_value h with ⟨_, _, h⟩
        cases h; simp
    | litLClaimOperationsArt116_2b ops =>
        rw [hk] at h; dsimp only at h
        rcases bindVerdict_eq_value h with ⟨_, _, h⟩
        rcases bindVerdict_eq_value h with ⟨_, _, h⟩
        cases h; simp
    | litK1AnrpOperationsArt116_1s1 docOpt adv ops =>
        rw [hk] at h; dsimp only at h
        cases docOpt with
        | none => cases h
        | some b =>
            cases b with
            | false => cases h; simp at hcov
            | true =>
                rcases bindVerdict_eq_value h with ⟨⟨_, _, _⟩, _, h⟩
                dsimp only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                    cases h; simp at hcov
    | litMVirtualCurrencyArt116_2s1 txs =>
        rw [hk] at h; dsimp only at h
        rcases bindVerdict_eq_value h with ⟨_, _, h⟩
        rcases bindVerdict_eq_value h with ⟨_, _, h⟩
        cases h; simp

/-- T2 (`Art. 125(2)-(3)`): Partner contributions are never treated as association income, and
    whenever an active association has a member with restricted legal capacity, that member is
    explicitly permitted (`some true`). -/
theorem art125_2_partner_contributions_never_association_income
    (inp : Art125AssociationFacts) (res : Art125AssociationResult)
    (h : evalArt125AssociationRegime inp = .value res) :
    res.partnerContributionsConsideredAssocIncome = false ∧
    (res.art125Applies = true → inp.hasRestrictedLegalCapacityMember = true →
      res.restrictedLegalCapacityMemberPermitted = some true) := by
  unfold evalArt125AssociationRegime at h
  by_cases hcov : inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear
  · simp [hcov] at h
  simp only [hcov, ↓reduceIte] at h
  cases hs : inp.scope with
  | excludedPensionFundArt125_1a => rw [hs] at h; cases h; simp
  | excludedCollectiveInvestmentBodyArt125_1b => rw [hs] at h; cases h; simp
  | excludedArt69IncomeNormOnlyArt125_1c => rw [hs] at h; cases h; simp
  | ordinaryIndividualsRealSystemArt125_6 ordCat =>
      rw [hs] at h; dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases hChr : (match inp.registrationFiledDay with | some fd => decide (fd < inp.contractSignedDay) | none => false) with
          | true => rw [hChr] at h; simp at h
          | false =>
              rw [hChr] at h; simp only [Bool.false_eq_true, ite_false] at h
              split at h
              · cases h
              · rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                cases h; simp_all
  | withTitleIICitLegalPersonArt125_8 =>
      rw [hs] at h; dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases hChr : (match inp.registrationFiledDay with | some fd => decide (fd < inp.contractSignedDay) | none => false) with
          | true => rw [hChr] at h; simp at h
          | false =>
              rw [hChr] at h; simp only [Bool.false_eq_true, ite_false] at h
              split at h
              · cases h
              · rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                cases h; simp_all
  | withTitleIIIMicroLegalPersonArt125_9 =>
      rw [hs] at h; dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases hChr : (match inp.registrationFiledDay with | some fd => decide (fd < inp.contractSignedDay) | none => false) with
          | true => rw [hChr] at h; simp at h
          | false =>
              rw [hChr] at h; simp only [Bool.false_eq_true, ite_false] at h
              split at h
              · cases h
              · rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                cases h; simp_all
  | individualsAgricultureIncomeNormArt107_5 =>
      rw [hs] at h; dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases hChr : (match inp.registrationFiledDay with | some fd => decide (fd < inp.contractSignedDay) | none => false) with
          | true => rw [hChr] at h; simp at h
          | false =>
              rw [hChr] at h; simp only [Bool.false_eq_true, ite_false] at h
              split at h
              · cases h
              · rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                cases h; simp_all
  | individualsFlatExpenseIpArt125_10 =>
      rw [hs] at h; dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases hChr : (match inp.registrationFiledDay with | some fd => decide (fd < inp.contractSignedDay) | none => false) with
          | true => rw [hChr] at h; simp at h
          | false =>
              rw [hChr] at h; simp only [Bool.false_eq_true, ite_false] at h
              split at h
              · cases h
              · rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                rcases bindVerdict_eq_value h with ⟨_, _, h⟩
                cases h; simp_all

/-- T3 (`Art. 130(3)`): Non-reportable domestic-parity non-taxable/exempt foreign income yields
    zero Romanian tax and no D212 filing requirement for Romanian residents. -/
theorem art130_3_domestic_parity_exempt_yields_zero_tax
    (year gross : Nat) (relief : Art130TreatyRelief) (hyear : 2025 ≤ year) :
    evalArt130ForeignIncomeTax {
      incomeYear := year
      residenceStatus := .romanianDomicileArt59_1a
      incomeKind := .domesticParityNonTaxableOrExemptArt130_3 gross false
      treatyRelief := relief
    } = .value {
      worldwideTaxableInRomania := true
      exemptByDomesticParityArt130_3 := true
      replacedDomesticNormWithRealOrGrossArt130_3s1 := false
      fellBackToGrossPensionArt130_2s2 := false
      grossIncomeRonExactBani := (gross : Rat)
      deductionsAndAllowancesExactBani := (gross : Rat)
      annualFiscalLossRonExactBani := 0
      cassDeductedForPitExactBani := 0
      taxableBaseRonExactBani := 0
      appliedTaxRatePct := 0
      roTaxBeforeReliefExactBani := 0
      foreignTaxCreditOrExemptionExactBani := 0
      netRoTaxPayableExactBani := 0
      netRoTaxPayableArt66Bani := 0
      d212FilingRequired := false
      d212FilingAndPaymentDueDay := none
      paymentDestination := .noneNoTaxDue
    } := by
  have hcov : ¬ (year < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear) := by unfold RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear; omega
  unfold evalArt130ForeignIncomeTax
  dsimp only
  simp only [hcov, ↓reduceIte]
  rfl

/-- T4 (`Art. 131(1)-(4)`): Per-item foreign tax relief conservation (`credit + exempted + net = roTaxBeforeRelief`). -/
theorem art131_4_item_relief_conserves_ro_tax
    (incomeYear idx : Nat) (it : Art131ForeignItemFacts) (res : Art131ItemResult)
    (h : evalOneArt131Item incomeYear idx it = .value res) :
    res.creditAllowedExactBani + res.exemptedRoTaxExactBani + res.netRoTaxPayableExactBani =
      res.roTaxBeforeReliefExactBani := by
  unfold evalOneArt131Item at h
  split at h
  · cases h
  · split at h
    · cases h
    · rcases bindVerdict_eq_value h with ⟨inc, _, h⟩
      rcases bindVerdict_eq_value h with ⟨paid, _, h⟩
      cases hm : it.treatyMethod with
      | noTreatyInForce =>
          rw [hm] at h; dsimp only at h; cases h; dsimp only; rw [Rat.zero_add, Rat.zero_add]
      | exemptionMethod =>
          rw [hm] at h; dsimp only at h
          split at h
          · cases h; dsimp only; rw [Rat.zero_add, Rat.zero_add]
          · split at h
            · cases h
            · split at h
              · cases h; dsimp only; rw [Rat.zero_add, Rat.zero_add]
              · split at h
                · cases h
                · cases hp : it.proofMatchesSameIncomeAndPeriod with
                  | none => rw [hp] at h; cases h
                  | some b =>
                      rw [hp] at h
                      cases b with
                      | false => cases h; dsimp only; rw [Rat.zero_add, Rat.zero_add]
                      | true => cases h; dsimp only; rw [Rat.zero_add, Rat.add_zero]
      | creditMethod =>
          rw [hm] at h; dsimp only at h
          split at h
          · cases h; dsimp only; rw [Rat.zero_add, Rat.zero_add]
          · split at h
            · cases h
            · cases hp : it.proofMatchesSameIncomeAndPeriod with
              | none => rw [hp] at h; cases h
              | some b =>
                  rw [hp] at h
                  cases b with
                  | false => cases h; dsimp only; rw [Rat.zero_add, Rat.zero_add]
                  | true => cases h; dsimp only; rw [Rat.add_zero, Rat.add_comm, Rat.sub_add_cancel]

/-- Kernel regressions across all five evaluators (`Arts. 116, 119, 125, 130, 131`) & Astra F1-F8 counterexamples. -/
theorem art116_131_checks :
    -- 1. Art. 116(3)+(3^2)+(7): lit. l) claim with cash + in-kind + prior-year payment + 50% staggered instalment
    (match evalArt116OtherSourceD212 {
       incomeYear := 2026
       kind := .litLClaimOperationsArt116_2b [{
         cashCollectedBani := 400000
         inKindLeiEquivalentBani := 100000
         priorYearDocumentedPaymentsBani := 300000
         currentYearDocumentedPaymentsBani := 100000
         isStaggeredInstalment := true
         totalClaimEntitlementBani := some 1000000
       }]
     } with
     | .value r =>
         r.totalGrossRevenuesExactBani == 500000 &&
         r.totalDeductibleExpensesAllocatedExactBani == 200000 &&
         r.totalTaxableBaseExactBani == 300000 &&
         r.annualPitArt66Bani == 30000 &&
         r.netTaxPayableOrRefundArt66Bani == 30000 &&
         r.exemptFromFiscalRegisterArt116_7 == some true &&
         r.d212FilingAndPaymentDueDay == some (ymd 2027 5 25)
     | _ => false) = true ∧
    -- 2. Art. 119(3)(c): 2024 loss in year 5 (2029) moves uncompensated leftover to definitiveExpiredLossExactBani
    (match evalArt119AnnualNetCapitalGain {
       incomeYear := 2029
       countryId := 0
       nature := .securitiesTransfer
       sourceId := 0
       annualNetGainOrLossBani := 100000
       priorLosses := [
         { lossYear := 2024, countryId := 0, nature := .securitiesTransfer, sourceId := 0,
           remainingLossBani := 200000, establishedThroughD212 := true, isTaxpayerOwnLoss := true }
       ]
     } with
     | .value r =>
         r.lossOffsetAppliedExactBani == 70000 &&
         r.definitiveExpiredLossExactBani == 130000 &&
         r.remainingActiveCarryforwardExactBani == 0
     | _ => false) = true ∧
    -- 3. Art. 125 F4: Dec 2025 signing filed Jan 2026 passes (2025 D204 due 2026-03-02);
    --    post-year founding contract (2025 income, 2026-03-16 founding contract) blocks on 1250202!
    (match evalArt125AssociationRegime {
       incomeYear := 2025
       scope := .individualsAgricultureIncomeNormArt107_5
       contractSignedDay := ymd 2025 12 20
       registrationFiledDay := some (ymd 2026 1 15)
       contractElements := {
         isWrittenAtActivityStart := true, hasContractingParties := true, hasActivityObjectAndHq := true,
         hasPartnerContributions := true, hasParticipationPercentages := true,
         hasDesignatedPartner := true, hasTerminationConditions := true
       }
       hasRelativesUpTo4thDegree := false
       relativesOwnershipProofProvided := none
       hasRestrictedLegalCapacityMember := false
       associationAnnualResultBani := 0
       partners := [
         { sharePct := 50, isIndividualPartner := true },
         { sharePct := 50, isIndividualPartner := true }
       ]
       microTaxRatePct2025 := none
     } with
     | .value r =>
         r.registration30DayDeadline == some (ymd 2026 1 20) &&
         r.registrationTimely == some true &&
         r.registrationDeadlineStatus == .timelyVerified &&
         r.d204AnnualReturnDueDayArt125_4 == some (ymd 2026 3 2)
     | _ => false) = true ∧
    (match evalArt125AssociationRegime {
       incomeYear := 2025
       scope := .ordinaryIndividualsRealSystemArt125_6 .independentActivityRealSystemArt68
       contractSignedDay := ymd 2026 3 16
       registrationFiledDay := some (ymd 2026 3 18)
       contractElements := {
         isWrittenAtActivityStart := true, hasContractingParties := true, hasActivityObjectAndHq := true,
         hasPartnerContributions := true, hasParticipationPercentages := true,
         hasDesignatedPartner := true, hasTerminationConditions := true
       }
       hasRelativesUpTo4thDegree := false
       relativesOwnershipProofProvided := none
       hasRestrictedLegalCapacityMember := false
       associationAnnualResultBani := 1000000
       partners := [
         { sharePct := 50, isIndividualPartner := true },
         { sharePct := 50, isIndividualPartner := true }
       ]
       microTaxRatePct2025 := none
     } with
     | .blocked (.conflict c1 c2) => c1 == clauseIdArt125ContractPostdatesIncomeYear && c2 == clauseIdArt125ContractPostdatesIncomeYear
     | _ => false) = true ∧
    -- 4. Art. 130(2^1) F5 + Opus P1-1, P2-1, P2-2 & P3-2:
    --    uneven 2025 (7x4,000 + 5x6,400 -> CASS 1,700, PIT 2,230),
    --    pen2026 (Jan 1,000 + Feb 7,000 -> annual PIT base 1,600, PIT 160),
    --    a 2024 pension schedule is blocked before coverage,
    --    P1-1 zero-payment months invariance (8,000 Jan + 0 Feb -> STILL 450 on standard & undocumented private!),
    --    P2-2 partial-year foreign health cover (Jan-Jun false + Jul-Dec true on 12x5,000 -> CASS 1,200, PIT 2,280),
    --    full-year false (0 CASS, 2,400 PIT), omitted affected month blocks on 13002001,
    --    P2-1 valid 2026-03-16 amendment (isWrittenAtActivityStart=false, all 6 elements) -> refusal=false,
    --    P3-2 2025-12-31 founding contract passes + surviving 2022 loss reports horizon 7!
    (match evalArt130ForeignIncomeTax {
       incomeYear := 2025
       residenceStatus := .romanianDomicileArt59_1a
       incomeKind := .standardForeignPensionArt130_2s1 [
         { month := 1, grossPaymentRonBani := 400000 }, { month := 2, grossPaymentRonBani := 400000 },
         { month := 3, grossPaymentRonBani := 400000 }, { month := 4, grossPaymentRonBani := 400000 },
         { month := 5, grossPaymentRonBani := 400000 }, { month := 6, grossPaymentRonBani := 400000 },
         { month := 7, grossPaymentRonBani := 400000 },
         { month := 8, grossPaymentRonBani := 640000, subjectToRomanianPensionCassArt153_2 := some true },
         { month := 9, grossPaymentRonBani := 640000, subjectToRomanianPensionCassArt153_2 := some true },
         { month := 10, grossPaymentRonBani := 640000, subjectToRomanianPensionCassArt153_2 := some true },
         { month := 11, grossPaymentRonBani := 640000, subjectToRomanianPensionCassArt153_2 := some true },
         { month := 12, grossPaymentRonBani := 640000, subjectToRomanianPensionCassArt153_2 := some true }
       ]
       treatyRelief := .noTreatyOrUnqualified
     } with
     | .value r =>
         r.cassDeductedForPitExactBani == 170000 &&
         r.netRoTaxPayableArt66Bani == 223000
     | _ => false) = true ∧
    (match evalArt130ForeignIncomeTax {
       incomeYear := 2026
       residenceStatus := .romanianDomicileArt59_1a
       incomeKind := .standardForeignPensionArt130_2s1 [
         { month := 1, grossPaymentRonBani := 100000 },
         { month := 2, grossPaymentRonBani := 700000, subjectToRomanianPensionCassArt153_2 := some true }
       ]
       treatyRelief := .noTreatyOrUnqualified
     } with
     | .value r =>
         r.cassDeductedForPitExactBani == 40000 &&
         r.taxableBaseRonExactBani == 160000 &&
         r.netRoTaxPayableArt66Bani == 16000
     | _ => false) = true ∧
    evalArt130ForeignIncomeTax {
       incomeYear := 2024
       residenceStatus := .romanianDomicileArt59_1a
       incomeKind := .standardForeignPensionArt130_2s1 [
         { month := 9, grossPaymentRonBani := 100000 },
         { month := 10, grossPaymentRonBani := 500000 }
       ]
       treatyRelief := .noTreatyOrUnqualified
     } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- P1-1: adding zero-payment months does NOT lower PIT (8,000 Jan + 0 Feb = 450, same as 8,000 Jan alone)
    (match evalArt130ForeignIncomeTax {
       incomeYear := 2026
       residenceStatus := .romanianDomicileArt59_1a
       incomeKind := .standardForeignPensionArt130_2s1 [
         { month := 1, grossPaymentRonBani := 800000, subjectToRomanianPensionCassArt153_2 := some true },
         { month := 2, grossPaymentRonBani := 0 }
       ]
       treatyRelief := .noTreatyOrUnqualified
     } with
     | .value r =>
         r.deductionsAndAllowancesExactBani == 300000 &&
         r.cassDeductedForPitExactBani == 50000 &&
         r.netRoTaxPayableArt66Bani == 45000
     | _ => false) = true ∧
    -- P2-2: partial-year foreign health cover (Jan-Jun false, Jul-Dec true on 12x5,000 -> CASS 1,200, PIT 2,280)
    (match evalArt130ForeignIncomeTax {
       incomeYear := 2026
       residenceStatus := .romanianDomicileArt59_1a
       incomeKind := .standardForeignPensionArt130_2s1 [
         { month := 1, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some false },
         { month := 2, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some false },
         { month := 3, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some false },
         { month := 4, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some false },
         { month := 5, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some false },
         { month := 6, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some false },
         { month := 7, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some true },
         { month := 8, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some true },
         { month := 9, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some true },
         { month := 10, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some true },
         { month := 11, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some true },
         { month := 12, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some true }
       ]
       treatyRelief := .noTreatyOrUnqualified
     } with
     | .value r =>
         r.cassDeductedForPitExactBani == 120000 &&
         r.netRoTaxPayableArt66Bani == 228000
     | _ => false) = true ∧
    -- P2-2 / P3-2: omitted affected month blocks on row-indexed Art. 130 CASS applicability; full-year false gives 0 CASS / 2,400 PIT
    (evalArt130ForeignIncomeTax {
       incomeYear := 2026
       residenceStatus := .romanianDomicileArt59_1a
       incomeKind := .standardForeignPensionArt130_2s1 [
         { month := 1, grossPaymentRonBani := 100000 },
         { month := 2, grossPaymentRonBani := 700000 }
       ]
       treatyRelief := .noTreatyOrUnqualified
     } == .blocked (.missing [factKeyArt130StandardPensionCass 1])) = true ∧
    (match evalArt130ForeignIncomeTax {
       incomeYear := 2026
       residenceStatus := .romanianDomicileArt59_1a
       incomeKind := .standardForeignPensionArt130_2s1 [
         { month := 1, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some false },
         { month := 2, grossPaymentRonBani := 500000, subjectToRomanianPensionCassArt153_2 := some false }
       ]
       treatyRelief := .noTreatyOrUnqualified
     } with
     | .value r => r.cassDeductedForPitExactBani == 0 && r.netRoTaxPayableArt66Bani == 40000
     | _ => false) = true ∧
    -- P2-1 & P3-2: 2025-12-31 founding contract passes AND 2026-03-16 amendment (all 6 elements) does NOT trigger refusal
    (match evalArt125AssociationRegime {
       incomeYear := 2025
       scope := .ordinaryIndividualsRealSystemArt125_6 .independentActivityRealSystemArt68
       contractSignedDay := ymd 2025 12 31
       registrationFiledDay := some (ymd 2026 1 15)
       contractElements := {
         isWrittenAtActivityStart := true, hasContractingParties := true, hasActivityObjectAndHq := true,
         hasPartnerContributions := true, hasParticipationPercentages := true,
         hasDesignatedPartner := true, hasTerminationConditions := true
       }
       hasRelativesUpTo4thDegree := false, relativesOwnershipProofProvided := none, hasRestrictedLegalCapacityMember := false
       associationAnnualResultBani := 1000000
       partners := [{ sharePct := 50, isIndividualPartner := true }, { sharePct := 50, isIndividualPartner := true }]
       microTaxRatePct2025 := none
     } with
     | .value r => !r.taxAuthorityMayRefuseRegistrationArt125_2 && r.registrationTimely == some true
     | _ => false) = true ∧
    (match evalArt125AssociationRegime {
       incomeYear := 2025
       scope := .ordinaryIndividualsRealSystemArt125_6 .independentActivityRealSystemArt68
       contractSignedDay := ymd 2026 3 16
       registrationFiledDay := some (ymd 2026 3 18)
       contractElements := {
         isWrittenAtActivityStart := false, hasContractingParties := true, hasActivityObjectAndHq := true,
         hasPartnerContributions := true, hasParticipationPercentages := true,
         hasDesignatedPartner := true, hasTerminationConditions := true
       }
       hasRelativesUpTo4thDegree := false, relativesOwnershipProofProvided := none, hasRestrictedLegalCapacityMember := false
       associationAnnualResultBani := 1000000
       partners := [{ sharePct := 50, isIndividualPartner := true }, { sharePct := 50, isIndividualPartner := true }]
       microTaxRatePct2025 := none
     } with
     | .value r => !r.taxAuthorityMayRefuseRegistrationArt125_2 && r.registrationTimely == some true
     | _ => false) = true ∧
    -- P3-2: surviving 2022 loss into 2027 reports carryforwardHorizonYears = 7
    (match evalArt119AnnualNetCapitalGain {
       incomeYear := 2026
       countryId := 0
       nature := .securitiesTransfer
       sourceId := 0
       annualNetGainOrLossBani := 100000
       priorLosses := [
         { lossYear := 2022, countryId := 0, nature := .securitiesTransfer, sourceId := 0,
           remainingLossBani := 200000, establishedThroughD212 := true, isTaxpayerOwnLoss := true }
       ]
     } with
     | .value r => r.carryforwardHorizonYears == 7 && r.remainingActiveCarryforwardExactBani == 130000
     | _ => false) = true ∧
    -- 5. Art. 116 F7 (pad zero rows cannot manufacture refund) & Art. 119 F3 (expired 2022 loss keeps horizon 5 for 2029 loss)
    (match evalArt116OtherSourceD212 {
       incomeYear := 2026
       kind := .litK1AnrpOperationsArt116_1s1 (some true) 10100 [
         { cashCollectedBani := 100000, inKindLeiEquivalentBani := 0, priorYearDocumentedPaymentsBani := 0,
           currentYearDocumentedPaymentsBani := 0, isStaggeredInstalment := false, totalClaimEntitlementBani := none },
         { cashCollectedBani := 0, inKindLeiEquivalentBani := 0, priorYearDocumentedPaymentsBani := 0,
           currentYearDocumentedPaymentsBani := 0, isStaggeredInstalment := false, totalClaimEntitlementBani := none },
         { cashCollectedBani := 0, inKindLeiEquivalentBani := 0, priorYearDocumentedPaymentsBani := 0,
           currentYearDocumentedPaymentsBani := 0, isStaggeredInstalment := false, totalClaimEntitlementBani := none }
       ]
     } with
     | .blocked (.outOfScope s) => s == scopeArt116ExcessAdvance
     | _ => false) = true ∧
    (match evalArt119AnnualNetCapitalGain {
       incomeYear := 2029
       countryId := 0
       nature := .securitiesTransfer
       sourceId := 0
       annualNetGainOrLossBani := -20000
       priorLosses := [
         { lossYear := 2022, countryId := 0, nature := .securitiesTransfer, sourceId := 0,
           remainingLossBani := 50000, establishedThroughD212 := true, isTaxpayerOwnLoss := true }
       ]
     } with
     | .value r =>
         r.carryforwardHorizonYears == 5 &&
         r.definitiveExpiredLossExactBani == 50000 &&
         r.remainingActiveCarryforwardExactBani == 20000
     | _ => false) = true ∧
    -- 6. Art. 131 F1 & F2: two same-country same-kind sources capped separately (1,000 + 300 = 1,300, NOT 1,900!)
    --    and exemption with no proof document gives 0 exemption (1,000 RO tax)!
    (match evalArt131ForeignTaxReliefAndFx {
       isRomanianTaxResidentArt131_1 := true
       incomeYear := 2026
       pitDeclarationYear := 2026
       items := [
         {
           countryId := 276, incomeKindId := 1, sourceId := 1
           treatyMethod := .creditMethod, incomeInArt61Category := true
           foreignTaxActuallyPaid := true, proofDocument := .foreignCompetentAuthorityCertificate
           proofMatchesSameIncomeAndPeriod := some true, foreignTaxPaymentYear := 2026
           roCategoryTaxRatePct := 10, fxConversion := .ronAlready
           foreignTaxableIncomeMinor := 1000000, foreignTaxPaidMinor := 160000
         },
         {
           countryId := 276, incomeKindId := 1, sourceId := 2
           treatyMethod := .creditMethod, incomeInArt61Category := true
           foreignTaxActuallyPaid := true, proofDocument := .foreignCompetentAuthorityCertificate
           proofMatchesSameIncomeAndPeriod := some true, foreignTaxPaymentYear := 2026
           roCategoryTaxRatePct := 10, fxConversion := .ronAlready
           foreignTaxableIncomeMinor := 1000000, foreignTaxPaidMinor := 30000
         },
         {
           countryId := 250, incomeKindId := 2, sourceId := 1
           treatyMethod := .exemptionMethod, incomeInArt61Category := true
           foreignTaxActuallyPaid := true, proofDocument := .noneNoDocument
           proofMatchesSameIncomeAndPeriod := some true, foreignTaxPaymentYear := 2026
           roCategoryTaxRatePct := 10, fxConversion := .ronAlready
           foreignTaxableIncomeMinor := 1000000, foreignTaxPaidMinor := 80000
         }
       ]
     } with
     | .value r =>
         r.totalForeignTaxCreditAllowedExactBani == 130000 &&
         r.totalExemptedRoTaxExactBani == 0 &&
         r.totalNetRoTaxPayableArt66Bani == 170000
     | _ => false) = true := by
  decide +kernel

/-- Foreign dividends carry the rate of the schedule `dividendTaxRate` for the year the paying company
    distributed them (`Legea 141/2025 Art. VII alin. (1) lit. c)`: the 16% applies to dividends
    "distribuite începând cu data de 1 ianuarie 2026"). A dividend distributed in 2025 and received in
    2026 owes 10%, one distributed in 2026 owes 16%, one distributed in 2027 the last published rate.
    An income year or a distribution before 2025 is before coverage, and a distribution after the
    income year is a conflict. An interim distribution of 2026 from a fiscal year that began in 2025
    owes 10%, and one of 2025 from a fiscal year that began in 2024 owes 8%. A rule that reads the rate
    of the income year, or ignores the interim fiscal year, makes this false. -/
theorem foreign_dividends_read_the_rate_of_their_distribution :
    let dividends (year distributed : Nat) (interimStart : Option Nat) :
        Verdict Art130ForeignIncomeResult :=
      evalArt130ForeignIncomeTax {
        incomeYear := year
        residenceStatus := .romanianDomicileArt59_1a
        incomeKind := .foreignDividends 1000000 distributed interimStart
        treatyRelief := .noTreatyOrUnqualified
      }
    let rateAndTax (year distributed : Nat) (interimStart : Option Nat) : Option (Nat × Bani) :=
      match dividends year distributed interimStart with
      | .value r => some (r.appliedTaxRatePct, r.netRoTaxPayableArt66Bani)
      | _ => none
    dividends 2024 2024 none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    dividends 2026 2024 none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt130ForeignIncomeTax {
        incomeYear := 2026, residenceStatus := .nonResidentNotWorldwideTaxable
        incomeKind := .foreignDividends 1000000 2024 none, treatyRelief := .noTreatyOrUnqualified } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    dividends 2026 2027 none = .blocked (.conflict 9707 9707) ∧
    rateAndTax 2025 2025 none = some (10, 100000) ∧
    rateAndTax 2026 2025 none = some (10, 100000) ∧
    rateAndTax 2026 2026 none = some (16, 160000) ∧
    rateAndTax 2027 2027 none = some (16, 160000) ∧
    rateAndTax 2026 2026 (some 2025) = some (10, 100000) ∧
    rateAndTax 2025 2025 (some 2024) = some (8, 80000) := by
  decide +kernel

/-- One month of a foreign pension of `4,000 lei` around each date of `OUG nr. 54/2026 Art. 69(3)-(4)` (`Art. 130(2^1),
    (2^2)` with `Art. 100(1)` and `Art. 157^6`): a recipient under Romanian health cover owes `90 lei` for December 2027
    (`1,000 lei` above the allowance less `100 lei` CASS) and `45 lei` for January 2028 (`500 lei` less `50 lei`). From
    2029 that tax waits for an act, a recipient outside the cover owes `50 lei`, and an unknown cover is asked. A
    documented private pension with `500 lei` contributions pays CASS on the whole `4,000 lei`: `100 lei` in December 2027,
    so `40 lei` tax on `400 lei`, and no taxable income from 2028. With `1,000 lei` contributions in a payment of
    `5,000 lei`, January 2028 deducts `150 lei` CASS from `500 lei` and owes `35 lei`. -/
theorem foreign_pension_tax_by_month :
    let tax (year : Nat) (kind : Art130ForeignIncomeKind) :=
      Core.Verdict.map (fun r => (r.cassDeductedForPitExactBani, r.netRoTaxPayableExactBani))
        (evalArt130ForeignIncomeTax ⟨year, .romanianDomicileArt59_1a, kind, .noTreatyOrUnqualified⟩)
    let standard (month : Nat) (cover : Option Bool) :=
      Art130ForeignIncomeKind.standardForeignPensionArt130_2s1 [⟨month, 400000, cover⟩]
    let documented (month contributions : Nat) :=
      Art130ForeignIncomeKind.comparablePrivateForeignPensionArt130_2s2 true false
        [⟨month, 400000, contributions, some true⟩]
    let undocumented (month : Nat) :=
      Art130ForeignIncomeKind.comparablePrivateForeignPensionArt130_2s2 false false [⟨month, 400000, 0, some true⟩]
    let waits := Blocker.pendingAct "pensionCassDeduction" (ymd 2029 1 1)
    tax 2027 (standard 12 (some true)) = .value (10000, 9000) ∧
    tax 2028 (standard 1 (some true)) = .value (5000, 4500) ∧
    tax 2028 (undocumented 12) = .value (5000, 4500) ∧
    tax 2027 (documented 12 50000) = .value (10000, 4000) ∧
    tax 2028 (documented 1 50000) = .value (0, 0) ∧
    tax 2028 (.comparablePrivateForeignPensionArt130_2s2 true true [⟨1, 500000, 100000, some true⟩]) =
      .value (15000, 3500) ∧
    tax 2028 (.comparablePrivateForeignPensionArt130_2s2 true true [⟨1, 500000, 100000, none⟩]) =
      .blocked (.missing [factKeyArt130PrivatePensionCass 0]) ∧
    tax 2029 (standard 1 (some true)) = .blocked waits ∧
    tax 2029 (undocumented 1) = .blocked waits ∧
    tax 2029 (documented 1 0) = .blocked waits ∧
    tax 2029 (documented 1 50000) = .value (0, 0) ∧
    tax 2029 (standard 1 (some false)) = .value (0, 5000) ∧
    tax 2029 (standard 1 none) = .blocked (.missing [factKeyArt130StandardPensionCass 0]) := by
  decide +kernel

end RoFiscal.Articles.Art116_131
