-- ABOUTME: Gold-layer formalization of Fiscal Code Arts. 68^1, 68^3, 69, 72, and 73 (Title IV).
-- ABOUTME: Covers sports contracts withholding, accommodation services 30% flat-rate, income norms & 25,000 EUR threshold, IP 40%/OGC withholding, and IP real-system 2-year option with CPF Art. 75/155(2) deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Parameters.Income
import RoFiscal.Parameters.Payroll
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.PitSscResidual

open RoFiscal.Core

/-- The first day of the rules that `Legea 239/2025 Art. XII` brought and `Art. XIII alin. (2) lit. b)`
    applies "începând cu veniturile aferente anului 2026": accommodation services (`Art. 67(1^1)`,
    `Art. 68^3`) and the short-term letting of rooms (`Art. 83`, `Art. 85`, `Art. 123(2)`).
    `data/processed/fiscal_code_dated_articles.json` holds the Code on 1 January, 15 March and
    31 December 2025: `Art. 67` has no `(1^1)`, `Art. 68^3` is absent, and `Art. 83(2^1)-(5)` and
    `Art. 85` tax another category, "închirierea în scop turistic a camerelor", on an annual income norm
    set by ministerial order. A rule about accommodation services or `Art. 123(2)` blocks an earlier
    year with `beforeCoverage` and this day. `evalLeaseRegistration` and `evalArt85ShortTermRooms`
    answer 2025 from the 2025 wording. -/
def law239WordingFirstDay : Day := ymd 2026 1 1

/-- **Div 4 Resolution (`Art. 69^1(2)-(3)` & `Art. 73(2)-(3)`)**: A return to the prior system is valid
    ONLY for the first year of a new 2-year consecutive cycle (`optYear + 2 ≤ revertYear ∧ (revertYear - optYear) % 2 = 0`). -/
def art69s1RevertYearValid (optYear revertYear : Int) : Bool :=
  decide (optYear + 2 ≤ revertYear) && decide ((revertYear - optYear) % 2 = 0)

end RoFiscal.Articles.PitSscResidual

namespace RoFiscal.Articles.Art68s1_73

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-!
## 1. Pinned Statutory Citations (`T05` — Fiscal Code 2026-12-10 Snapshot)

All 40 active paragraphs across Arts. 68^1(1)-(6), 68^3(1)-(12), 69(1)-(11), 72(1)-(7),
and 73(1)-(4), verified directly against the pinned `RoFiscal.Resolve.fiscalCodeTree`.
-/

private def art68s1_73_t05_cites : List Cite := [
  -- Art. 68^1(1)-(6)
  { art := 6801, para :=  100, textSha := 0xb5e7982054062f2398d43e82aeff35de0557d451f7fb85c05be5cd04c23532fd },
  { art := 6801, para :=  200, textSha := 0x7f60d05f0521916746aeb59c850e6506ed4c832fa2877a2fee5db89cfddfccf9 },
  { art := 6801, para :=  300, textSha := 0x0a71abd99744ad5233e510fba2089a60fe5a6d2c6bf21323cdeaa7816e8c0f87 },
  { art := 6801, para :=  400, textSha := 0x2938f262de5b561ec6f393e903830c642a5ab4cb0052ece945009d1e35756f4c },
  { art := 6801, para :=  500, textSha := 0x9193f401abf5ab0c37283ca5291701c2a7094bec203d91184e3b221d8da779f5 },
  { art := 6801, para :=  600, textSha := 0xfa321eca9be90c209f253f01081199b4b7e236c87fd13c8c1b6b5938ed7140df },
  -- Art. 68^3(1)-(12)
  { art := 6803, para :=  100, textSha := 0xa239a2ef575cc284284a755b528a4f5547a96b257b3df663b7f0f24c7e082df6 },
  { art := 6803, para :=  200, textSha := 0xcafc3ad6cb584726bf754ca4542dd75ba685db86dd20db8ca1107275eba03132 },
  { art := 6803, para :=  300, textSha := 0x997dca44a2a3914dae04076314776e082d516414c0b92c578b92d7c18937969f },
  { art := 6803, para :=  400, textSha := 0x5b96b74fc047bf38da7fc70bd0741fd2907a8dac8d86317a98908be4c1c2fec4 },
  { art := 6803, para :=  500, textSha := 0xf3f30e3e8c978438bf38306c31fe3675e796f528d7a24062549893860683313e },
  { art := 6803, para :=  600, textSha := 0x96e0fedca01a1350498b852ef4b7e4080974cb52191a601a13b1c5f143ab9bbe },
  { art := 6803, para :=  700, textSha := 0xd6567264abf23a9f36bf70eb57bf70317774e8c3c117bd10371ccd6f2b84198a },
  { art := 6803, para :=  800, textSha := 0x4717703248ac80205a5b5222b95f165bf278cc7cae13f487c95c13dfe1c72709 },
  { art := 6803, para :=  900, textSha := 0xd3bff705b2c9bb1112ae4f0f1ca88019735ae700426c5151662cace71383836e },
  { art := 6803, para := 1000, textSha := 0xdfe18e88a69c4ceec0d5c73bac23dfe8494cb28ede782eaccf3e6233e602bb84 },
  { art := 6803, para := 1100, textSha := 0x7f3951d7cce02c85b893af3ae10a8d19d38b2c468201261d86cb17470680e1f0 },
  { art := 6803, para := 1200, textSha := 0xcdfd9122892f184c4596019f4133cfa8f8bec84ac174751e736beb31ef8ef002 },
  -- Art. 69(1)-(11)
  { art := 6900, para :=  100, textSha := 0x85224978b6d41f3a1385420e9b583d04b13b8d781ee055c79977f8ce7a9d81fc },
  { art := 6900, para :=  200, textSha := 0x649ff7c54e6a314382189f5aa16f518d7034e83774f59fb802a3fa9f47607ac7 },
  { art := 6900, para :=  300, textSha := 0xdd52b607f8918911c26843e4f2dc30cc2612865ba5542127a3e8572ea3f62101 },
  { art := 6900, para :=  400, textSha := 0x5bb8bdffad00ccbb6e4181109c04c594c72b558c4446619d6ed2463688d97e4d },
  { art := 6900, para :=  500, textSha := 0xd1ac4e9a544ab4f7685b337e458d1a70e30e50cb8f3652205765bc70c6a5680b },
  { art := 6900, para :=  600, textSha := 0xedd4703308ac99696353ea3d07b2a7e56c5f78a151220d5b7b202637a68ac8e5 },
  { art := 6900, para :=  700, textSha := 0xda3104589f266774013d2ab9bac724720aced53296d5f1b2f667fa72473b8b2e },
  { art := 6900, para :=  800, textSha := 0x51bf774bae1ab6fbb0b84874002fb2aa926eb240d681b3f4c7b814a2ee0554d8 },
  { art := 6900, para :=  900, textSha := 0xd8eb47574cee1cf6056bee82efe75f0e7446dd4ea6980816950c8d186087624e },
  { art := 6900, para := 1000, textSha := 0xf57cd28909d64c37336bc013d9c052efd13571b894aaaa81e070e82608ffd6bc },
  { art := 6900, para := 1100, textSha := 0x5eec4d496e6cda1c887ac962ea5454037a9a70df529c94fc413cdbd69b8e51e7 },
  -- Art. 72(1)-(7)
  { art := 7200, para :=  100, textSha := 0xd46c2b0a47d5fe8b62d41f8f7465c3fba39bf87ee8adff3be313c844aa65f472 },
  { art := 7200, para :=  200, textSha := 0xa5f4af2bf446edc8cdfeb2d749b06171453dde5d2b02319477f3dfa6d26a94dd },
  { art := 7200, para :=  300, textSha := 0x573c9c732ad3e024047793535aa855ffe7c0f900ee0f0801cbd05ad4125931cb },
  { art := 7200, para :=  400, textSha := 0x718073689d3d4737f98efbe88741ce018fcbea226c153e6addd8e7fee67e636e },
  { art := 7200, para :=  500, textSha := 0x2938f262de5b561ec6f393e903830c642a5ab4cb0052ece945009d1e35756f4c },
  { art := 7200, para :=  600, textSha := 0x9193f401abf5ab0c37283ca5291701c2a7094bec203d91184e3b221d8da779f5 },
  { art := 7200, para :=  700, textSha := 0xfa321eca9be90c209f253f01081199b4b7e236c87fd13c8c1b6b5938ed7140df },
  -- Art. 73(1)-(4)
  { art := 7300, para :=  100, textSha := 0x126e9041dfc1bc12826bb7871b906fb9094d1783551c6642cb08a21b22b6b829 },
  { art := 7300, para :=  200, textSha := 0xa099a68419c50cfd67d08f68ca7963741a1b920aabc1756f429961ba334797b4 },
  { art := 7300, para :=  300, textSha := 0xfff9e19ea4e8d314a721e4a5120081327af6034d9300af5c6986cbb11fef6b07 },
  { art := 7300, para :=  400, textSha := 0x784981cc568994c703b5861601edc17e98928f55dafc9ab55cc9e6f469a38ac1 }
]

theorem art68s1_73_cites_verified :
    art68s1_73_t05_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-!
## 2. Shared Identifiers & Helpers
-/

-- Missing-evidence FactKeys (catalog-derived public input paths)
def factKeyArt68s1CassApplicability  : FactKey := .inputFact "inp_cass_applicable_art153_2" []
def factKeyArt68s3PrevBankDayBnrRate (idx : Nat) : FactKey :=
  .inputFact "inp_receipts_foreign_currency_bnr_prev_bank_day_rate4" [idx]
def factKeyArt68s3BnrRateDay (idx : Nat) : FactKey :=
  .inputFact "inp_receipts_foreign_currency_bnr_rate_date" [idx]
def factKeyArt69PriorYearBnrAvgRate  : FactKey := .inputFact "inp_prior_year_bnr_annual_avg_rate4" []
def factKeyArt69NormsQ4Published     : FactKey := .inputFact "inp_norms_published_in_prior_q4_confirmed" []
def factKeyArt72AnnualSourceTotals   : FactKey := .inputFact "inp_annual_source_totals_art72s1_confirmed" []
def factKeyArt73PriorOptionValid     : FactKey := .inputFact "inp_pre2025_option_valid_art133_30" []
def factKeyArt73OptionFilingDay      : FactKey := .inputFact "inp_option_d212_filed_date" []
def factKeyArt73RevertFilingDay      : FactKey := .inputFact "inp_revert_d212_filed_date" []
def factKeyArt73RevertYear           : FactKey := .inputFact "inp_requested_revert_year" []

-- Out-of-scope IDs
def scopeIdArt68s1NotSportsContract      : Nat := 6801001
def scopeIdArt68s1ZeroMinimumWage            : Nat := 6801003
def scopeIdArt68s3InvalidBnrRate         : Nat := 6803002
def scopeIdArt69InvalidBnrRate           : Nat := 6900004
def scopeIdArt69ZeroMinimumWage              : Nat := 6900006
def scopeIdArt69NormsNotPublishedQ4      : Nat := 6900007
def scopeIdArt72PartialSourceIncome      : Nat := 7200003

-- Conflict IDs
def clauseIdArt68s3CommissionExceedsGross : Nat := 6803001
def clauseIdArt68s3ReceiptOutsideYear     : Nat := 6803003
def clauseIdArt68s3InvalidBnrRateDay      : Nat := 6803004
def clauseIdArt69EmptyActivities          : Nat := 6900005
def clauseIdArt69NormBelow12MinimumWage            : Nat := 6900001
def clauseIdArt69InvalidActiveDays        : Nat := 6900002
def clauseIdArt69ReductionAbove100Pct     : Nat := 6900003
def clauseIdArt72OgcFeesExceedGross       : Nat := 7200002
def clauseIdArt73InvalidRevertYear        : Nat := 7302001
def clauseIdArt73PrematureFiling          : Nat := 7303001
def clauseIdArt73PriorOptionDate          : Nat := 7303002

private def daysInFiscalYear (year : Nat) : Nat :=
  if isLeapYear (year : Int) then 366 else 365

private def maxNatList (xs : List Nat) : Nat :=
  xs.foldl max 0

/-- Monthly remittance deadline (25th of following month; November -> 21 Dec or prior working day
    under `CPF Art. 155(2)`), verified within the 2025-2032 holiday calendar. -/
private def monthlyRemittanceVerdict (paymentDay : Day) : Verdict (Option Day) :=
  let (y, m, _) := Core.dayToYmd paymentDay
  d100DueDateForRegimeVerdict .monthlyWithholding y m

inductive PaymentDestinationKind where
  | stateBudget
  | noneNoPayerWithholding
  | noneZeroTaxPayable
  | outsideAccommodationRegime
deriving DecidableEq, Repr

inductive WithholdingTimingStatus where
  | compliantWithheldAtPayment
  | nonCompliantNotWithheldAtPayment
  | unverifiedPaymentTiming
  | notApplicableNoWithholding
deriving DecidableEq, Repr

-- Arts. 68^1(4) and 72(5) count from the month of withholding. The payment
-- month establishes that month only where withholding at payment is confirmed.
private def withholdingSchedule (paymentDay : Day) (tax : Bani) (atPayment : Option Bool) :
    Verdict (WithholdingTimingStatus × Option Day) :=
  if tax == 0 then .value (.notApplicableNoWithholding, none)
  else
    match atPayment with
    | some true =>
        Core.Verdict.map (fun due => (.compliantWithheldAtPayment, due)) (monthlyRemittanceVerdict paymentDay)
    | some false => .value (.nonCompliantNotWithheldAtPayment, none)
    | none => .value (.unverifiedPaymentTiming, none)

/-!
## 3. Entrypoint 1 — `evalArt68s1SportsContract` (`Arts. 68^1(1)-(6)`, `Art. 153(2)`, `Art. 174(5)`, `CPF Arts. 75 & 155(2)`)
-/

inductive Art68s1PayeeKind where
  | individualSportsContractor
  | associationWithoutLegalPersonalityOwnAccounting
  | legalEntityOwnAccounting
deriving DecidableEq, Repr

structure Art68s1SportsContractFacts where
  paymentDay : Day
  hasValidSportsContractLaw69_2000 : Bool
  grossPaymentBani : Nat
  ytdSportsCassBaseBeforeBani : Nat
  jan1MinimumWageBani : Option Nat
  payerHasBookkeepingObligation : Bool
  payeeKind : Art68s1PayeeKind
  cassApplicableArt153_2 : Option Bool
  taxWithheldAtPaymentDay : Option Bool
deriving DecidableEq, Repr

structure Art68s1SportsContractResult where
  payerObligedToComputeWithholdAndPay : Bool
  payeeExemptUnderArt68_1_5 : Bool
  eachAssociateTaxesOwnIncomeArt68_1_5 : Bool
  individualSelfAssessmentD212Required : Bool
  taxIsFinalArt68_1_1_4 : Bool
  cassBaseThisPaymentBani : Option Rat
  cassWithheldBani : Option Rat
  pitBaseBani : Option Rat
  finalPitExactBani : Option Rat
  finalPitArt66Bani : Option Bani
  withholdingTimingStatus : WithholdingTimingStatus
  paymentDestination : PaymentDestinationKind
  remittanceDueDay : Option Day
  exemptFromFiscalRegisterArt68_1_6 : Bool
  exemptFromAccountingRecordsArt68_1_6 : Bool
deriving DecidableEq, Repr

/-- Public `Ask RoFiscal` entrypoint: complete `Art. 68^1(1)-(6)` sports-activity contract
    withholding calculator covering Law 69/2000 scope, `Art. 68^1(2)` payer obligations
    (routing individual contractors paid by non-bookkeeping payers to D212 self-assessment
    rather than claiming final withholding), `Art. 68^1(3)` 10% PIT after `Art. 174(5)` /
    `Art. 66`-rounded CASS withheld at payment date and capped at `ceilingInMinimumWages` wages of
    1 January (60 for a payment of 2025, 72 from 2026), `Art. 68^1(4)` final tax
    remitted to state budget by 25th of next month (`CPF Art. 75` & `Art. 155(2)`),
    `Art. 68^1(5)` association/legal-entity payee exclusion with per-associate taxation,
    and `Art. 68^1(6)` fiscal register & accounting exemption. -/
private def firstCoveredYear68 : Nat := 2025

def evalArt68s1SportsContractAtJanuaryWage (jan1MinimumWageBani ceilingInMinimumWages : Nat)
    (inp : Art68s1SportsContractFacts) : Verdict Art68s1SportsContractResult :=
  if !inp.hasValidSportsContractLaw69_2000 then
    .blocked (.outOfScope scopeIdArt68s1NotSportsContract)
  else
    let (payYear, _, _) := Core.dayToYmd inp.paymentDay
    if payYear < firstCoveredYear68 then
      .blocked (.beforeCoverage (ymd firstCoveredYear68 1 1))
    else
      let isIndividual : Bool := inp.payeeKind == .individualSportsContractor
      let isAssocOwnAcc : Bool := inp.payeeKind == .associationWithoutLegalPersonalityOwnAccounting
      let payeeEx : Bool := !isIndividual
      if payeeEx then
        .value {
          payerObligedToComputeWithholdAndPay := false
          payeeExemptUnderArt68_1_5 := true
          eachAssociateTaxesOwnIncomeArt68_1_5 := isAssocOwnAcc
          individualSelfAssessmentD212Required := false
          taxIsFinalArt68_1_1_4 := false
          cassBaseThisPaymentBani := none
          cassWithheldBani := none
          pitBaseBani := none
          finalPitExactBani := none
          finalPitArt66Bani := none
          withholdingTimingStatus := .notApplicableNoWithholding
          paymentDestination := .noneNoPayerWithholding
          remittanceDueDay := none
          exemptFromFiscalRegisterArt68_1_6 := false
          exemptFromAccountingRecordsArt68_1_6 := false
        }
      else if !inp.payerHasBookkeepingObligation then
        .value {
          payerObligedToComputeWithholdAndPay := false
          payeeExemptUnderArt68_1_5 := false
          eachAssociateTaxesOwnIncomeArt68_1_5 := false
          individualSelfAssessmentD212Required := decide (inp.grossPaymentBani > 0)
          taxIsFinalArt68_1_1_4 := false
          cassBaseThisPaymentBani := none
          cassWithheldBani := none
          pitBaseBani := none
          finalPitExactBani := none
          finalPitArt66Bani := none
          withholdingTimingStatus := .notApplicableNoWithholding
          paymentDestination := .noneNoPayerWithholding
          remittanceDueDay := none
          -- Paragraph (6) exempts the individual independently of the payer's accounting status.
          exemptFromFiscalRegisterArt68_1_6 := true
          exemptFromAccountingRecordsArt68_1_6 := true
        }
      else
        match inp.cassApplicableArt153_2 with
        | none => .blocked (.missing [factKeyArt68s1CassApplicability])
        | some cassApp =>
            if cassApp && jan1MinimumWageBani == 0 then
              .blocked (.outOfScope scopeIdArt68s1ZeroMinimumWage)
            else
              let cassBase : Rat :=
                if !cassApp then 0
                else
                  let annualCap : Rat := ((ceilingInMinimumWages * jan1MinimumWageBani : Nat) : Rat)
                  let remCap : Rat := RatUtil.clampNonneg (annualCap - (inp.ytdSportsCassBaseBeforeBani : Rat))
                  RatUtil.minRat (inp.grossPaymentBani : Rat) remCap
              -- Art. 68^1(3): deduct CASS owed and actually withheld at source (Art. 66 whole-leu rounded)
              let cassWithheldArt66 : Bani := roundArt66HalfDownRat (cassBase / 10)
              let cassWithheldRat : Rat := (cassWithheldArt66 : Rat)
              let pitBase : Rat := RatUtil.clampNonneg ((inp.grossPaymentBani : Rat) - cassWithheldRat)
              let pitExact : Rat := pitBase / 10
              let pitArt66 : Bani := roundArt66HalfDownRat pitExact
              Core.Verdict.bind (withholdingSchedule inp.paymentDay pitArt66 inp.taxWithheldAtPaymentDay)
                fun (timing, dueOpt) =>
              .value {
                payerObligedToComputeWithholdAndPay := true
                payeeExemptUnderArt68_1_5 := false
                eachAssociateTaxesOwnIncomeArt68_1_5 := false
                individualSelfAssessmentD212Required := false
                taxIsFinalArt68_1_1_4 := true
                cassBaseThisPaymentBani := some cassBase
                cassWithheldBani := some cassWithheldRat
                pitBaseBani := some pitBase
                finalPitExactBani := some pitExact
                finalPitArt66Bani := some pitArt66
                withholdingTimingStatus := timing
                paymentDestination := if pitArt66 > 0 then .stateBudget else .noneZeroTaxPayable
                remittanceDueDay := dueOpt
                exemptFromFiscalRegisterArt68_1_6 := true
                exemptFromAccountingRecordsArt68_1_6 := true
              }

/-- `Art. 68^1` sports contract withholding for a payment day, with the minimum wage in force on
    1 January of the payment year (`Art. 135^1(3)`), read from the wage schedule, and the cap of
    `Art. 174(5)` for that year, read from `cassCeilingInMinimumWages`. A wage the user
    gives counts only for a year whose wage is not published. A payment in a year before the schedules
    start is blocked with `beforeCoverage`. -/
def evalArt68s1SportsContract (inp : Art68s1SportsContractFacts) : Verdict Art68s1SportsContractResult :=
  let january := ymd (Core.dayToYmd inp.paymentDay).1 1 1
  Core.Verdict.bind (RoFiscal.Parameters.Payroll.minimumGrossWage.evalOr inp.jan1MinimumWageBani january) fun wage =>
    Core.Verdict.bind (RoFiscal.Parameters.Income.cassCeilingInMinimumWages.eval january)
      (evalArt68s1SportsContractAtJanuaryWage wage · inp)

/-!
## 4. Entrypoint 2 — `evalArt68s3Accommodation` (`Arts. 68^3(1)-(12)`, `Art. 83(4)`, `Art. 85(8)`, `Art. 122(3)`)
-/

inductive Art68s3ReceiptKind where
  | cashOrBankRon (grossBani : Nat) (intermediaryCommissionRetainedBani : Nat)
  | inKindRonEquivalent (marketValueBani : Nat) (intermediaryCommissionRetainedBani : Nat)
  | foreignCurrency
      (grossForeignMinor : Nat)
      (intermediaryCommissionForeignMinor : Nat)
      (receiptDay : Day)
      (bnrRateDay : Option Day)
      (bnrPrevBankDayRate4 : Option Nat)
  | excludedArt68_3Receipt (amountBani : Nat)
deriving DecidableEq, Repr

inductive Art68s3ConcurrentActivity where
  | none
  | otherRealSystemArt68
  | otherIncomeNormArt69
deriving DecidableEq, Repr

inductive Art68s3ConcurrentRegime where
  | none
  | separateRealSystemArt68
  | separateIncomeNormArt69
deriving DecidableEq, Repr

structure Art68s3AccommodationFacts where
  fiscalYear : Nat
  isTourismEconomicOperator : Bool
  providesOvernightSpaceForFixedDays : Bool
  exceededSevenRoomsArt83_4 : Bool
  realizedInYearFractionOrSplitPeriods : Bool
  receipts : List Art68s3ReceiptKind
  concurrentOtherIndependentActivity : Art68s3ConcurrentActivity
deriving DecidableEq, Repr

structure Art68s3AccommodationResult where
  art68_3RegimeApplies : Bool
  enteredViaArt83_4OverSevenRooms : Bool
  treatedAsAnnualIncomeArt68_3_5 : Bool
  excludedArt68_3ItemsCount : Nat
  excludedArt68_3AmountBani : Option Rat
  foreignCurrencyReceiptsConvertedCount : Nat
  statutoryGrossBani : Option Rat
  excludedIntermediaryCommissionsBani : Option Rat
  flatDeduction30Bani : Option Rat
  netAnnualIncomeBani : Option Rat
  finalAnnualPitExactBani : Option Rat
  finalAnnualPitArt66Bani : Option Bani
  taxIsFinalArt68_3_6 : Bool
  fiscalRegisterIncomeSectionOnlyArt68_3_7 : Bool
  exemptFromAccountingRecordsArt68_3_7 : Bool
  mustCompleteAndRetainOccupancySheetArt85_8 : Bool
  taxpayerSelfAssessesInD212Art68_3_9 : Bool
  paymentDestinationArt68_3_10 : PaymentDestinationKind
  d212FilingAndPaymentDueDay : Option Day
  concurrentOtherActivityRegimeArt68_3_11 : Art68s3ConcurrentRegime
deriving DecidableEq, Repr

private def evalArt68s3SingleReceipt (fiscalYear : Nat) (idx : Nat) (r : Art68s3ReceiptKind) :
    Verdict (Rat × Rat × Rat × Nat × Nat) :=
  -- Returns: (netStatutoryGrossBani, excludedCommissionBani, excludedArt68_3Bani, exclArt68_3Count, fxConvertedCount)
  match r with
  | .cashOrBankRon g comm =>
      if comm > g then
        .blocked (.conflict clauseIdArt68s3CommissionExceedsGross clauseIdArt68s3CommissionExceedsGross)
      else
        .value (((g - comm : Nat) : Rat), (comm : Rat), 0, 0, 0)
  | .inKindRonEquivalent mv comm =>
      if comm > mv then
        .blocked (.conflict clauseIdArt68s3CommissionExceedsGross clauseIdArt68s3CommissionExceedsGross)
      else
        .value (((mv - comm : Nat) : Rat), (comm : Rat), 0, 0, 0)
  | .foreignCurrency gCents commCents recDay rateDayOpt rateOpt =>
      if commCents > gCents then
        .blocked (.conflict clauseIdArt68s3CommissionExceedsGross clauseIdArt68s3CommissionExceedsGross)
      else
        let (recYear, _, _) := Core.dayToYmd recDay
        if recYear != (fiscalYear : Int) then
          .blocked (.conflict clauseIdArt68s3ReceiptOutsideYear clauseIdArt68s3ReceiptOutsideYear)
        else if gCents == 0 then
          .value (0, 0, 0, 0, 0)
        else
          Core.Verdict.bind (evalPrevWorkingDayVerdict (recDay - 1)) fun expectedBnrDay =>
          match rateDayOpt with
          | none => .blocked (.missing [factKeyArt68s3BnrRateDay idx])
          | some suppliedRateDay =>
              if suppliedRateDay != expectedBnrDay then
                .blocked (.conflict clauseIdArt68s3InvalidBnrRateDay clauseIdArt68s3InvalidBnrRateDay)
              else
                match rateOpt with
                | none => .blocked (.missing [factKeyArt68s3PrevBankDayBnrRate idx])
                | some rate4 =>
                    if rate4 == 0 then
                      .blocked (.outOfScope scopeIdArt68s3InvalidBnrRate)
                    else
                      -- 1 foreign cent * (rate4 / 10000) RON/FX = (cents * rate4) / 10000 bani
                      let grossExactBani : Rat := (((gCents - commCents) * rate4 : Nat) : Rat) / 10000
                      let commExactBani : Rat := ((commCents * rate4 : Nat) : Rat) / 10000
                      .value (grossExactBani, commExactBani, 0, 0, 1)
  | .excludedArt68_3Receipt amt =>
      .value (0, 0, (amt : Rat), 1, 0)

/-- Public `Ask RoFiscal` entrypoint: complete `Art. 68^3(1)-(12)` accommodation-services regime
    (starting 2026 under `Art. 133(34)`), covering direct tourism operators (`68^3(1)`) and
    `Art. 83(4)` over-7-room transfers (`68^3(12)`), cash + in-kind + `Art. 68(3)` exclusions
    (`68^3(2)`), retained intermediary commissions (`68^3(3)`), prior-banking-day BNR FX
    date check and supplied rate (`68^3(4)`), fractional-year annualization (`68^3(5)`), 30% flat
    deduction & 10% final PIT (`68^3(6)`), income-only fiscal register & accounting exemption
    (`68^3(7)`), `Art. 85(8)` occupancy sheet (`68^3(8)`), D212 self-assessment & May 25
    state-budget payment when taxable receipts exist (`68^3(9)-(10)`), and separation from
    concurrent `Art. 68`/`69` activities (`68^3(11)`). -/
def evalArt68s3Accommodation (inp : Art68s3AccommodationFacts) : Verdict Art68s3AccommodationResult :=
  let concurrentOut : Art68s3ConcurrentRegime :=
    match inp.concurrentOtherIndependentActivity with
    | .none => .none
    | .otherRealSystemArt68 => .separateRealSystemArt68
    | .otherIncomeNormArt69 => .separateIncomeNormArt69
  if inp.fiscalYear < firstCoveredYear68 then
    .blocked (.beforeCoverage (ymd firstCoveredYear68 1 1))
  -- `Legea 239/2025 Art. XII pct. 5` introduced `Art. 68^3` for income from 2026.
  else if inp.fiscalYear < 2026 then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 5, Art. XIII(2)(b) (Art. 68^3)
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.law239WordingFirstDay)
  else
    let directQual : Bool := inp.isTourismEconomicOperator && inp.providesOvernightSpaceForFixedDays
    let applies : Bool := directQual || inp.exceededSevenRoomsArt83_4
    if !applies then
      .value {
        art68_3RegimeApplies := false
        enteredViaArt83_4OverSevenRooms := false
        treatedAsAnnualIncomeArt68_3_5 := false
        excludedArt68_3ItemsCount := 0
        excludedArt68_3AmountBani := none
        foreignCurrencyReceiptsConvertedCount := 0
        statutoryGrossBani := none
        excludedIntermediaryCommissionsBani := none
        flatDeduction30Bani := none
        netAnnualIncomeBani := none
        finalAnnualPitExactBani := none
        finalAnnualPitArt66Bani := none
        taxIsFinalArt68_3_6 := false
        fiscalRegisterIncomeSectionOnlyArt68_3_7 := false
        exemptFromAccountingRecordsArt68_3_7 := false
        mustCompleteAndRetainOccupancySheetArt85_8 := false
        taxpayerSelfAssessesInD212Art68_3_9 := false
        paymentDestinationArt68_3_10 := .outsideAccommodationRegime
        d212FilingAndPaymentDueDay := none
        concurrentOtherActivityRegimeArt68_3_11 := .none
      }
    else
      let accV : Verdict (Rat × Rat × Rat × Nat × Nat) :=
        (inp.receipts.zipIdx.foldl
          (fun acc (r, idx) =>
            Core.Verdict.bind acc fun (gSum, cSum, exAmtSum, exCnt, fxCnt) =>
            Core.Verdict.bind (evalArt68s3SingleReceipt inp.fiscalYear idx r) fun (g, c, exAmt, ex, fx) =>
            .value (gSum + g, cSum + c, exAmtSum + exAmt, exCnt + ex, fxCnt + fx))
          (.value (0, 0, 0, 0, 0)))
      Core.Verdict.bind accV fun (gross, comm, exAmt, exCnt, fxCnt) =>
      let ded30 : Rat := (gross * 3) / 10
      let net : Rat := gross - ded30
      let pitExact : Rat := net / 10
      let pitArt66 : Bani := roundArt66HalfDownRat pitExact
      let hasTaxableReceipts : Bool := decide (gross > 0)
      let dueVerdict : Verdict (Option Day) :=
        if hasTaxableReceipts then
          Core.Verdict.map some (d212AnnualDueDateVerdict (inp.fiscalYear : Int))
        else
          .value none
      Core.Verdict.bind dueVerdict fun dueOpt =>
      .value {
        art68_3RegimeApplies := true
        enteredViaArt83_4OverSevenRooms := inp.exceededSevenRoomsArt83_4
        treatedAsAnnualIncomeArt68_3_5 := inp.realizedInYearFractionOrSplitPeriods && hasTaxableReceipts
        excludedArt68_3ItemsCount := exCnt
        excludedArt68_3AmountBani := some exAmt
        foreignCurrencyReceiptsConvertedCount := fxCnt
        statutoryGrossBani := some gross
        excludedIntermediaryCommissionsBani := some comm
        flatDeduction30Bani := some ded30
        netAnnualIncomeBani := some net
        finalAnnualPitExactBani := some pitExact
        finalAnnualPitArt66Bani := some pitArt66
        taxIsFinalArt68_3_6 := true
        fiscalRegisterIncomeSectionOnlyArt68_3_7 := true
        exemptFromAccountingRecordsArt68_3_7 := true
        mustCompleteAndRetainOccupancySheetArt85_8 := true
        taxpayerSelfAssessesInD212Art68_3_9 := hasTaxableReceipts
        paymentDestinationArt68_3_10 := if pitArt66 > 0 then .stateBudget else .noneZeroTaxPayable
        d212FilingAndPaymentDueDay := dueOpt
        concurrentOtherActivityRegimeArt68_3_11 := concurrentOut
      }

/-!
## 5. Entrypoint 3 — `evalArt69IncomeNorms` (`Arts. 69(1)-(11)`, `Art. 69^2`, `HG 1/2016 IV pct. 8`, `CPF Art. 75`)
-/

structure Art69NormActivityEntry where
  publishedAnnualNormBani : Nat
  activeDaysInYear : Nat
  increaseCoeffPcts : List Nat
  reductionCoeffPcts : List Nat
deriving DecidableEq, Repr

inductive Art69DeterminedRegime where
  | incomeNormArt69
  | mandatoryRealSystemLiberalOrUnlisted
  | mandatoryRealSystemMixedNonNormArt69_7
  | mandatoryRealSystemOver25kEurArt69_9
deriving DecidableEq, Repr

structure Art69IncomeNormsFacts where
  fiscalYear : Nat
  jan1MinimumWageBani : Option Nat
  inAssociationWithoutLegalPersonality : Bool
  isLiberalProfessionArt67_2 : Bool
  allActivitiesInMfpCaenNomenclator : Bool
  hasConcurrentNonNomenclatorActivityArt69_7 : Bool
  priorYearGrossBani : Nat
  priorYearBnrAnnualAvgRate4 : Option Nat
  normsPublishedInPriorQ4Confirmed : Option Bool
  activities : List Art69NormActivityEntry
deriving DecidableEq, Repr

structure Art69IncomeNormsResult where
  determinedRegime : Art69DeterminedRegime
  inAssociationPerMemberFloorApplied : Bool
  dgrfpQ4PublicationConfirmedArt69_2 : Option Bool
  twelveMinimumWageFloorBani : Nat
  priorYearThreshold25kEurRonBani : Option Rat
  summedPublishedNormsBani : Option Rat
  summedProratedNormsBani : Option Rat
  summedAdjustedNetIncomeBani : Option Rat
  annualPit10PctExactBani : Option Rat
  annualPitArt66Bani : Option Bani
  fiscalRegisterIncomeSectionOnlyArt69_8 : Bool
  exemptFromAccountingRecordsArt69_8 : Bool
  d212FilingDueDay : Option Day
deriving DecidableEq, Repr

/-- HG 1/2016 IV pct. 8(10) uses 365 as the divisor for partial years, including leap years.
    A full year keeps the published norm under Art. 69(5). -/
private def prorateArt69Norm (publishedBani activeDays yearDays : Nat) : Rat :=
  if activeDays == yearDays then (publishedBani : Rat)
  else ((publishedBani : Rat) * (activeDays : Rat)) / 365

/-- Exact single-activity `Art. 69(5),(10)-(11)` & `HG 1/2016 IV pct. 8(7),(10),(14)` norm calculation:
    proportional active-day reduction, single largest increase coefficient, then single largest
    reduction coefficient. -/
def adjustArt69ActivityNorm (publishedBani activeDays yearDays maxIncPct maxRedPct : Nat) : Rat :=
  let prorated := prorateArt69Norm publishedBani activeDays yearDays
  let afterInc : Rat := prorated * ((100 + maxIncPct : Nat) : Rat) / 100
  afterInc * ((100 - maxRedPct : Nat) : Rat) / 100

/-- Public `Ask RoFiscal` entrypoint: complete `Art. 69(1)-(11)` + `HG 1/2016 IV pct. 8` income-norm
    evaluator covering liberal-profession & CAEN nomenclator eligibility (`69(1)-(2)`), mixed
    non-norm real-system switch (`69(7)`), prior-year `> 25,000 EUR` annual-average BNR threshold
    switch (`69(9)`), per-activity/per-associate `12 * Jan 1 MW` statutory floor (`69(3)-(4)`),
    active-day proration (`69(5)`), multi-activity summation (`69(6)`), income-only fiscal register
    & accounting exemption (`69(8)`), and HG 1/2016 `pct. 8(7),(10),(14)` proration and max increase/reduction
    coefficient adjustment (`69(10)-(11)`).
    The floor uses the minimum wage in force on 1 January of the fiscal year (`Art. 135^1(3)`), read from the
    wage schedule. A wage the user gives counts only for a year whose wage is not published. A fiscal year
    before the schedule starts is blocked with `beforeCoverage`. -/
def evalArt69IncomeNorms (inp : Art69IncomeNormsFacts) : Verdict Art69IncomeNormsResult :=
  Core.Verdict.bind
    (RoFiscal.Parameters.Payroll.minimumGrossWage.evalOr inp.jan1MinimumWageBani (ymd (inp.fiscalYear : Int) 1 1))
    fun jan1MinWageBani =>
  let floor12 : Nat := 12 * jan1MinWageBani
  let yearDays : Nat := daysInFiscalYear inp.fiscalYear
  let regimeVerdict : Verdict (Art69DeterminedRegime × Option Rat) :=
    if inp.hasConcurrentNonNomenclatorActivityArt69_7 then
      .value (.mandatoryRealSystemMixedNonNormArt69_7, none)
    else if inp.isLiberalProfessionArt67_2 || !inp.allActivitiesInMfpCaenNomenclator then
      .value (.mandatoryRealSystemLiberalOrUnlisted, none)
    else if inp.priorYearGrossBani == 0 then
      .value (.incomeNormArt69, none)
    else
      match inp.priorYearBnrAnnualAvgRate4 with
      | none => .blocked (.missing [factKeyArt69PriorYearBnrAvgRate])
      | some rate4 =>
          if rate4 == 0 then
            .blocked (.outOfScope scopeIdArt69InvalidBnrRate)
          else
            -- 25,000 EUR in bani = 25,000 * 100 * (rate4 / 10000) = (25000 * rate4) / 100 bani
            let cap25kExactBani : Rat := ((25000 * rate4 : Nat) : Rat) / 100
            if cap25kExactBani < (inp.priorYearGrossBani : Rat) then
              .value (.mandatoryRealSystemOver25kEurArt69_9, some cap25kExactBani)
            else
              .value (.incomeNormArt69, some cap25kExactBani)
  Core.Verdict.bind regimeVerdict fun (regime, capOpt) =>
  Core.Verdict.bind (d212AnnualDueDateVerdict (inp.fiscalYear : Int)) fun dueDay =>
  if regime != .incomeNormArt69 then
    .value {
      determinedRegime := regime
      inAssociationPerMemberFloorApplied := false
      dgrfpQ4PublicationConfirmedArt69_2 := none
      twelveMinimumWageFloorBani := floor12
      priorYearThreshold25kEurRonBani := capOpt
      summedPublishedNormsBani := none
      summedProratedNormsBani := none
      summedAdjustedNetIncomeBani := none
      annualPit10PctExactBani := none
      annualPitArt66Bani := none
      fiscalRegisterIncomeSectionOnlyArt69_8 := false
      exemptFromAccountingRecordsArt69_8 := false
      d212FilingDueDay := some dueDay
    }
  else
    match inp.normsPublishedInPriorQ4Confirmed with
    | none => .blocked (.missing [factKeyArt69NormsQ4Published])
    | some false => .blocked (.outOfScope scopeIdArt69NormsNotPublishedQ4)
    | some true =>
      if jan1MinWageBani == 0 then
        .blocked (.outOfScope scopeIdArt69ZeroMinimumWage)
      else if inp.activities.isEmpty then
        .blocked (.conflict clauseIdArt69EmptyActivities clauseIdArt69EmptyActivities)
      else if !(inp.activities.all fun a => decide (floor12 ≤ a.publishedAnnualNormBani)) then
        .blocked (.conflict clauseIdArt69NormBelow12MinimumWage clauseIdArt69NormBelow12MinimumWage)
      else if !(inp.activities.all fun a => decide (1 ≤ a.activeDaysInYear ∧ a.activeDaysInYear ≤ yearDays)) then
        .blocked (.conflict clauseIdArt69InvalidActiveDays clauseIdArt69InvalidActiveDays)
      else if !(inp.activities.all fun a => a.reductionCoeffPcts.all fun r => decide (r ≤ 100)) then
        .blocked (.conflict clauseIdArt69ReductionAbove100Pct clauseIdArt69ReductionAbove100Pct)
      else
        let sumPub : Rat := RatUtil.sumRat (inp.activities.map fun a => (a.publishedAnnualNormBani : Rat))
        let sumPro : Rat := RatUtil.sumRat (inp.activities.map fun a =>
          prorateArt69Norm a.publishedAnnualNormBani a.activeDaysInYear yearDays)
        let sumAdj : Rat := RatUtil.sumRat (inp.activities.map fun a =>
          adjustArt69ActivityNorm a.publishedAnnualNormBani a.activeDaysInYear yearDays
            (maxNatList a.increaseCoeffPcts) (maxNatList a.reductionCoeffPcts))
        let pitExact : Rat := sumAdj / 10
        let pitArt66 : Bani := roundArt66HalfDownRat pitExact
        .value {
          determinedRegime := .incomeNormArt69
          inAssociationPerMemberFloorApplied := inp.inAssociationWithoutLegalPersonality
          dgrfpQ4PublicationConfirmedArt69_2 := some true
          twelveMinimumWageFloorBani := floor12
          priorYearThreshold25kEurRonBani := capOpt
          summedPublishedNormsBani := some sumPub
          summedProratedNormsBani := some sumPro
          summedAdjustedNetIncomeBani := some sumAdj
          annualPit10PctExactBani := some pitExact
          annualPitArt66Bani := some pitArt66
          fiscalRegisterIncomeSectionOnlyArt69_8 := true
          exemptFromAccountingRecordsArt69_8 := true
          d212FilingDueDay := some dueDay
        }

/-!
## 6. Entrypoint 4 — `evalArt72IpWithholding` (`Arts. 72(1)-(7)`, `Art. 66`, `HG 1/2016 IV pct. 11`, `CPF Arts. 75 & 155(2)`)
-/

inductive Art72IpWorkCategory where
  | standardCreatorOrMonumentalArt
  | heirsExploitationArt72_3
  | resaleRightArt72_3
  | privateCopyCompArt72_3
deriving DecidableEq, Repr

inductive Art72PayeeKind where
  | individualCreatorOrHeir
  | associationWithoutLegalPersonalityOwnAccounting
  | legalEntityOwnAccounting
deriving DecidableEq, Repr

inductive Art72TaxRoute where
  | finalWithholdingByPayerArt72
  | redirectedToRealSystemArt73
  | selfAssessedArt72s1NoBookkeepingPayer
  | exemptPayerAssociationOrEntityOwnAccountingArt72_6
deriving DecidableEq, Repr

structure Art72IpWithholdingFacts where
  paymentDay : Day
  cashGrossBani : Nat
  inKindMarketValueBani : Nat
  workCategory : Art72IpWorkCategory
  ogcOrCollectorFeesBani : Nat
  payerHasBookkeepingObligation : Bool
  payeeKind : Art72PayeeKind
  optedRealSystemArt73Active : Bool
  taxWithheldAtPaymentDay : Option Bool
  annualSourceTotalsArt72s1Confirmed : Option Bool
deriving DecidableEq, Repr

structure Art72IpWithholdingResult where
  taxRoute : Art72TaxRoute
  payerObligedToWithholdAndPay : Bool
  taxIsFinalArt72_1_5 : Bool
  eachAssociateTaxesOwnIncomeArt72_6 : Bool
  grossIncomeBani : Option Rat
  deductionAppliedBani : Option Rat
  netIncomeBani : Option Rat
  pitExactBani : Option Rat
  pitArt66Bani : Option Bani
  withholdingTimingStatus : WithholdingTimingStatus
  paymentDestination : PaymentDestinationKind
  remittanceDueDay : Option Day
  exemptFromFiscalRegisterArt72_7 : Bool
  exemptFromAccountingRecordsArt72_7 : Bool
  incomeSectionOnlyFiscalRegisterArt72s1_3 : Bool
deriving DecidableEq, Repr

/-- Public `Ask RoFiscal` entrypoint: complete `Art. 72(1)-(7)` intellectual-property withholding
    evaluator covering 40% lump-sum including monumental art and in-kind gross (`72(2)`),
    OGC/collector fee deduction for heirs, resale right, and private copying (`72(3)`), 10%
    at-payment withholding (`72(4)`), final state-budget remittance by 25th of next month under
    `CPF Art. 75` & `Art. 155(2)` (`72(5)`), association/entity own-accounting exclusion with
    per-associate taxation (`72(6)`), fiscal register & accounting exemption (`72(7)`), and clean
    redirection for `Art. 73` real-system opt-ins or non-bookkeeping payers (`Art. 72^1` with
    income-only fiscal register and D212 May 25 state-budget payment). -/
def evalArt72IpWithholding (inp : Art72IpWithholdingFacts) : Verdict Art72IpWithholdingResult :=
  let (payYear, _, _) := Core.dayToYmd inp.paymentDay
  if payYear < firstCoveredYear68 then
    .blocked (.beforeCoverage (ymd firstCoveredYear68 1 1))
  else if inp.payeeKind == .individualCreatorOrHeir && inp.optedRealSystemArt73Active then
    .value {
      taxRoute := .redirectedToRealSystemArt73
      payerObligedToWithholdAndPay := false
      taxIsFinalArt72_1_5 := false
      eachAssociateTaxesOwnIncomeArt72_6 := false
      grossIncomeBani := none
      deductionAppliedBani := none
      netIncomeBani := none
      pitExactBani := none
      pitArt66Bani := none
      withholdingTimingStatus := .notApplicableNoWithholding
      paymentDestination := .noneNoPayerWithholding
      remittanceDueDay := none
      exemptFromFiscalRegisterArt72_7 := false
      exemptFromAccountingRecordsArt72_7 := false
      incomeSectionOnlyFiscalRegisterArt72s1_3 := false
    }
  else
    let isIndividual : Bool := inp.payeeKind == .individualCreatorOrHeir
    let isAssocOwnAcc : Bool := inp.payeeKind == .associationWithoutLegalPersonalityOwnAccounting
    if !isIndividual then
      .value {
        taxRoute := .exemptPayerAssociationOrEntityOwnAccountingArt72_6
        payerObligedToWithholdAndPay := false
        taxIsFinalArt72_1_5 := false
        eachAssociateTaxesOwnIncomeArt72_6 := isAssocOwnAcc
        grossIncomeBani := none
        deductionAppliedBani := none
        netIncomeBani := none
        pitExactBani := none
        pitArt66Bani := none
        withholdingTimingStatus := .notApplicableNoWithholding
        paymentDestination := .noneNoPayerWithholding
        remittanceDueDay := none
        exemptFromFiscalRegisterArt72_7 := false
        exemptFromAccountingRecordsArt72_7 := false
        incomeSectionOnlyFiscalRegisterArt72s1_3 := false
      }
    else
      let grossNat : Nat := inp.cashGrossBani + inp.inKindMarketValueBani
      let isArt72_3 : Bool :=
        match inp.workCategory with
        | .standardCreatorOrMonumentalArt => false
        | .heirsExploitationArt72_3 | .resaleRightArt72_3 | .privateCopyCompArt72_3 => true
      if isArt72_3 && inp.ogcOrCollectorFeesBani > grossNat then
        .blocked (.conflict clauseIdArt72OgcFeesExceedGross clauseIdArt72OgcFeesExceedGross)
      else
        let gross : Rat := (grossNat : Rat)
        let (ded, net) : Rat × Rat :=
          if !isArt72_3 then
            let d : Rat := (gross * 2) / 5
            (d, gross - d)
          else
            let d : Rat := (inp.ogcOrCollectorFeesBani : Rat)
            (d, gross - d)
        let pitExact : Rat := net / 10
        let pitArt66 : Bani := roundArt66HalfDownRat pitExact
        if !inp.payerHasBookkeepingObligation then
          -- Arts. 72^1 and 123(2) use annual net income per source, so rounding
          -- a partial payment cannot establish the individual's D212 liability.
          let dueVerdict : Verdict (Option Day) :=
            match inp.annualSourceTotalsArt72s1Confirmed with
            | none => .blocked (.missing [factKeyArt72AnnualSourceTotals])
            | some false => .blocked (.outOfScope scopeIdArt72PartialSourceIncome)
            | some true =>
                if grossNat > 0 then Core.Verdict.map some (d212AnnualDueDateVerdict payYear)
                else .value none
          Core.Verdict.bind dueVerdict fun dueOpt =>
          .value {
            taxRoute := .selfAssessedArt72s1NoBookkeepingPayer
            payerObligedToWithholdAndPay := false
            taxIsFinalArt72_1_5 := false
            eachAssociateTaxesOwnIncomeArt72_6 := false
            grossIncomeBani := some gross
            deductionAppliedBani := some ded
            netIncomeBani := some net
            pitExactBani := some pitExact
            pitArt66Bani := some pitArt66
            withholdingTimingStatus := .notApplicableNoWithholding
            paymentDestination := if pitArt66 > 0 then .stateBudget else .noneZeroTaxPayable
            remittanceDueDay := dueOpt
            exemptFromFiscalRegisterArt72_7 := false
            exemptFromAccountingRecordsArt72_7 := false
            incomeSectionOnlyFiscalRegisterArt72s1_3 := true
          }
        else
          Core.Verdict.bind (withholdingSchedule inp.paymentDay pitArt66 inp.taxWithheldAtPaymentDay)
            fun (timing, dueOpt) =>
          .value {
            taxRoute := .finalWithholdingByPayerArt72
            payerObligedToWithholdAndPay := true
            taxIsFinalArt72_1_5 := true
            eachAssociateTaxesOwnIncomeArt72_6 := false
            grossIncomeBani := some gross
            deductionAppliedBani := some ded
            netIncomeBani := some net
            pitExactBani := some pitExact
            pitArt66Bani := some pitArt66
            withholdingTimingStatus := timing
            paymentDestination := if pitArt66 > 0 then .stateBudget else .noneZeroTaxPayable
            remittanceDueDay := dueOpt
            exemptFromFiscalRegisterArt72_7 := true
            exemptFromAccountingRecordsArt72_7 := true
            incomeSectionOnlyFiscalRegisterArt72s1_3 := false
          }

/-!
## 7. Entrypoint 5 — `evalArt73IpRealSystemOption` (`Arts. 73(1)-(4)`, `Art. 68`, `Art. 122(3)`, `CPF Art. 75`)
-/

inductive Art73OptionStatus where
  | realSystemActiveInitialTwoYearCycle
  | realSystemActiveAutoRenewedCycle
  | revertedToPriorFlatRateSystem
  | optionNotEffectiveLateOrPreStart
deriving DecidableEq, Repr

structure Art73IpRealSystemFacts where
  evalYear : Nat
  optionStartYear : Nat
  optionD212FiledDay : Option Day
  pre2025OptionValidArt133_30 : Option Bool
  requestedRevertYear : Option Nat
  revertD212FiledDay : Option Day
  art68RealSystemNetIncomeBani : Option Nat
deriving DecidableEq, Repr

structure Art73IpRealSystemResult where
  optionStatus : Art73OptionStatus
  realSystemAppliesInEvalYear : Bool
  optionD212DeadlineDay : Option Day
  optionFiledTimely : Option Bool
  revertD212DeadlineDay : Option Day
  revertFiledTimely : Option Bool
  -- Law 82/1991 Art. 1(5) sets single entry as the default unless double entry is elected.
  mustKeepSingleEntryAccountingArt68 : Bool
  mustCompleteFullFiscalRegisterArt68 : Bool
  independentActivityD212AndTaxRulesApplyArt73_4 : Bool
  evalYearD212DeadlineDay : Option Day
  indicativeAnnualPit10PctArt66Bani : Option Bani
deriving DecidableEq, Repr

/-- Art. 133(30) preserves the election period under the law then in force.
    Its validity and first fiscal year must be supplied for a historical election. -/
private def evalArt73OptionTimeliness (inp : Art73IpRealSystemFacts) : Verdict (Option Day × Bool) :=
  let start := (inp.optionStartYear : Int)
  if start < firstCoveredYear68 then
    if inp.optionD212FiledDay.any (fun d => decide (d < ymd start 1 1 ∨ d ≥ ymd 2025 1 1)) then
      .blocked (.conflict clauseIdArt73PriorOptionDate clauseIdArt73PriorOptionDate)
    else
      match inp.pre2025OptionValidArt133_30 with
      | none => .blocked (.missing [factKeyArt73PriorOptionValid])
      | some valid => .value (none, valid)
  else
    Core.Verdict.bind (d212AnnualDueDateVerdict start) fun due =>
    match inp.optionD212FiledDay with
    | none => .blocked (.missing [factKeyArt73OptionFilingDay])
    | some filed =>
        if filed < ymd (start + 1) 1 1 then
          .blocked (.conflict clauseIdArt73PrematureFiling clauseIdArt73PrematureFiling)
        else .value (some due, decide (filed ≤ due))

/-- Public `Ask RoFiscal` entrypoint: complete `Art. 73(1)-(4)` real-system option evaluator for
    intellectual property income, checking `Art. 73(3)` D212 filing timeliness against the
    `Art. 122(3)` May 25 deadline with prior options governed by `Art. 133(30)`,
    `Art. 73(2)` 2-year mandatory cycle parity, auto-renewal, and reversion D212 timeliness
    against `Art. 122(3)`, and `Art. 73(4)` application of `Art. 68` / `Art. 118` / `Art. 122` /
    `Art. 123(1)` independent-activity filing and annual taxation obligations (indicative 10% PIT
    is pre-`Art. 118(2^1)` carried losses and pre-`Art. 118(2^2)` proportional CAS). -/
def evalArt73IpRealSystemOption (inp : Art73IpRealSystemFacts) : Verdict Art73IpRealSystemResult :=
  if inp.evalYear < firstCoveredYear68 then
    .blocked (.beforeCoverage (ymd firstCoveredYear68 1 1))
  else if inp.evalYear < inp.optionStartYear then
    .value {
      optionStatus := .optionNotEffectiveLateOrPreStart
      realSystemAppliesInEvalYear := false
      optionD212DeadlineDay := none
      optionFiledTimely := none
      revertD212DeadlineDay := none
      revertFiledTimely := none
      mustKeepSingleEntryAccountingArt68 := false
      mustCompleteFullFiscalRegisterArt68 := false
      independentActivityD212AndTaxRulesApplyArt73_4 := false
      evalYearD212DeadlineDay := none
      indicativeAnnualPit10PctArt66Bani := none
    }
  else
    Core.Verdict.bind (evalArt73OptionTimeliness inp) fun (optDueOpt, optTimely) =>
    if !optTimely then
      .value {
        optionStatus := .optionNotEffectiveLateOrPreStart
        realSystemAppliesInEvalYear := false
        optionD212DeadlineDay := optDueOpt
        optionFiledTimely := optDueOpt.map fun _ => false
        revertD212DeadlineDay := none
        revertFiledTimely := none
        mustKeepSingleEntryAccountingArt68 := false
        mustCompleteFullFiscalRegisterArt68 := false
        independentActivityD212AndTaxRulesApplyArt73_4 := false
        evalYearD212DeadlineDay := none
        indicativeAnnualPit10PctArt66Bani := none
      }
    else
      let revertVerdict : Verdict (Bool × Option Day × Option Bool) :=
        match inp.requestedRevertYear with
        | none =>
            if inp.revertD212FiledDay.isSome then .blocked (.missing [factKeyArt73RevertYear])
            else .value (false, none, none)
        | some revYear =>
            if !RoFiscal.Articles.PitSscResidual.art69s1RevertYearValid (inp.optionStartYear : Int) (revYear : Int) then
              .blocked (.conflict clauseIdArt73InvalidRevertYear clauseIdArt73InvalidRevertYear)
            else if revYear < firstCoveredYear68 then
              .blocked (.beforeCoverage (ymd firstCoveredYear68 1 1))
            else if inp.revertD212FiledDay.any (fun d => decide (d < ymd ((revYear : Int) + 1) 1 1)) then
              .blocked (.conflict clauseIdArt73PrematureFiling clauseIdArt73PrematureFiling)
            else if inp.evalYear < revYear && inp.revertD212FiledDay.isNone &&
                ymd ((revYear : Int) + 1) 5 25 > holidayTableMaxDay then
              .value (false, none, none)
            else
              Core.Verdict.bind (d212AnnualDueDateVerdict (revYear : Int)) fun revDueDay =>
              if inp.evalYear < revYear then
                let revTimelyOpt : Option Bool :=
                  inp.revertD212FiledDay.map fun d => decide (d ≤ revDueDay)
                .value (false, some revDueDay, revTimelyOpt)
              else
                match inp.revertD212FiledDay with
                | none => .blocked (.missing [factKeyArt73RevertFilingDay])
                | some revFiledDay =>
                    let revTimely : Bool := decide (revFiledDay ≤ revDueDay)
                    .value (revTimely, some revDueDay, some revTimely)
      Core.Verdict.bind revertVerdict fun (reverted, revDueOpt, revTimelyOpt) =>
      if reverted then
        .value {
          optionStatus := .revertedToPriorFlatRateSystem
          realSystemAppliesInEvalYear := false
          optionD212DeadlineDay := optDueOpt
          optionFiledTimely := optDueOpt.map fun _ => true
          revertD212DeadlineDay := revDueOpt
          revertFiledTimely := revTimelyOpt
          mustKeepSingleEntryAccountingArt68 := false
          mustCompleteFullFiscalRegisterArt68 := false
          independentActivityD212AndTaxRulesApplyArt73_4 := false
          evalYearD212DeadlineDay := none
          indicativeAnnualPit10PctArt66Bani := none
        }
      else
        Core.Verdict.bind (d212AnnualDueDateVerdict (inp.evalYear : Int)) fun evalDueDay =>
        let status : Art73OptionStatus :=
          if inp.evalYear < inp.optionStartYear + 2 then
            .realSystemActiveInitialTwoYearCycle
          else
            .realSystemActiveAutoRenewedCycle
        let pitOpt : Option Bani :=
          inp.art68RealSystemNetIncomeBani.map fun n =>
            roundArt66HalfDownRat ((n : Rat) / 10)
        .value {
          optionStatus := status
          realSystemAppliesInEvalYear := true
          optionD212DeadlineDay := optDueOpt
          optionFiledTimely := optDueOpt.map fun _ => true
          revertD212DeadlineDay := revDueOpt
          revertFiledTimely := revTimelyOpt
          mustKeepSingleEntryAccountingArt68 := true
          mustCompleteFullFiscalRegisterArt68 := true
          independentActivityD212AndTaxRulesApplyArt73_4 := true
          evalYearD212DeadlineDay := some evalDueDay
          indicativeAnnualPit10PctArt66Bani := pitOpt
        }

/-!
## 8. Universal Algebraic & Statutory Invariants
-/

private theorem bindVerdict_eq_value {α β : Type} {v : Verdict α} {f : α → Verdict β} {y : β}
    (h : Core.Verdict.bind v f = .value y) : ∃ x, v = .value x ∧ f x = .value y := by
  cases v with
  | value x => exact ⟨x, rfl, h⟩
  | blocked _ => simp [Core.Verdict.bind] at h
  | ask _ => simp [Core.Verdict.bind] at h

/-- Universal `Art. 68^3(2),(6)` conservation law: 30% flat deduction + 70% net = gross,
    and 10% PIT on 70% net equals 7% of gross. -/
theorem art68s3_flat30_and_pit7pct (gross : Rat) :
    let ded := (gross * 3) / 10
    let net := gross - ded
    ded + net = gross ∧ net / 10 = (gross * 7) / 100 := by
  dsimp only
  constructor <;> grind

/-- Universal `Art. 72(2),(4)` conservation law: 40% flat deduction + 60% net = gross,
    and 10% PIT on 60% net equals 6% of gross. -/
theorem art72_flat40_and_pit6pct (gross : Rat) :
    let ded := (gross * 2) / 5
    let net := gross - ded
    ded + net = gross ∧ net / 10 = (gross * 6) / 100 := by
  dsimp only
  constructor <;> grind

/-- Art. 68^1(6) exempts individual sports contractors from both record duties
    regardless of the payer's bookkeeping obligation. -/
theorem art68s1_6_individual_exempt_from_register_and_accounting
    (mw ceiling : Nat) (inp : Art68s1SportsContractFacts) (out : Art68s1SportsContractResult)
    (hInd : inp.payeeKind = .individualSportsContractor)
    (h : evalArt68s1SportsContractAtJanuaryWage mw ceiling inp = .value out) :
    out.exemptFromFiscalRegisterArt68_1_6 = true ∧
    out.exemptFromAccountingRecordsArt68_1_6 = true := by
  unfold evalArt68s1SportsContractAtJanuaryWage at h
  simp only [hInd, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · injection h with hEq; rw [← hEq]; exact ⟨rfl, rfl⟩
      · cases hCass : inp.cassApplicableArt153_2 with
        | none => simp [hCass] at h
        | some b =>
            simp only [hCass] at h
            split at h
            · contradiction
            · obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
              injection h with hEq
              rw [← hEq]
              exact ⟨rfl, rfl⟩

/-- Universal `Art. 68^1(4)` soundness invariant: `taxIsFinalArt68_1_1_4 = true` implies
    payer withholding applies and a concrete `finalPitArt66Bani` was computed (never `none`). -/
theorem art68s1_tax_final_implies_payer_withholding
    (mw ceiling : Nat) (inp : Art68s1SportsContractFacts) (out : Art68s1SportsContractResult)
    (h : evalArt68s1SportsContractAtJanuaryWage mw ceiling inp = .value out)
    (hFin : out.taxIsFinalArt68_1_1_4 = true) :
    out.payerObligedToComputeWithholdAndPay = true ∧ out.finalPitArt66Bani.isSome = true := by
  unfold evalArt68s1SportsContractAtJanuaryWage at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · injection h with hEq; rw [← hEq] at hFin; simp at hFin
      · split at h
        · injection h with hEq; rw [← hEq] at hFin; simp at hFin
        · cases hCass : inp.cassApplicableArt153_2 with
          | none => simp [hCass] at h
          | some b =>
              simp only [hCass] at h
              split at h
              · contradiction
              · obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
                injection h with hEq
                rw [← hEq]
                exact ⟨rfl, rfl⟩

/-- Universal `Art. 72(7)` exemption invariant: whenever `evalArt72IpWithholding` succeeds for an
    individual IP taxpayer paid by a bookkeeping payer who has not opted into `Art. 73` real
    system, both register and accounting exemptions hold. -/
theorem art72_7_individual_non_real_exempt_from_register_and_accounting
    (inp : Art72IpWithholdingFacts) (out : Art72IpWithholdingResult)
    (hInd : inp.payeeKind = .individualCreatorOrHeir)
    (hBook : inp.payerHasBookkeepingObligation = true)
    (hNoOpt : inp.optedRealSystemArt73Active = false)
    (h : evalArt72IpWithholding inp = .value out) :
    out.exemptFromFiscalRegisterArt72_7 = true ∧
    out.exemptFromAccountingRecordsArt72_7 = true := by
  unfold evalArt72IpWithholding at h
  simp only [hInd, hBook, hNoOpt, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · contradiction
  · by_cases hOgc :
      ((match inp.workCategory with
        | .standardCreatorOrMonumentalArt => false
        | .heirsExploitationArt72_3 | .resaleRightArt72_3 | .privateCopyCompArt72_3 => true) &&
        decide (inp.ogcOrCollectorFeesBani > inp.cashGrossBani + inp.inKindMarketValueBani)) = true
    · simp only [hOgc, ite_true] at h; contradiction
    · simp only [hOgc] at h
      obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
      injection h with hEq
      rw [← hEq]
      exact ⟨rfl, rfl⟩

/-- Universal `Art. 73(4)` obligation invariant: whenever `evalArt73IpRealSystemOption` returns a
    value, `independentActivityD212AndTaxRulesApplyArt73_4 = realSystemAppliesInEvalYear` and
    `mustKeepSingleEntryAccountingArt68 = realSystemAppliesInEvalYear`. -/
theorem art73_4_obligations_iff_real_system_active
    (inp : Art73IpRealSystemFacts) (out : Art73IpRealSystemResult)
    (h : evalArt73IpRealSystemOption inp = .value out) :
    out.independentActivityD212AndTaxRulesApplyArt73_4 = out.realSystemAppliesInEvalYear ∧
    out.mustKeepSingleEntryAccountingArt68 = out.realSystemAppliesInEvalYear := by
  unfold evalArt73IpRealSystemOption at h
  split at h
  · contradiction
  · split at h
    · injection h with hEq; rw [← hEq]; exact ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, _, h⟩ := bindVerdict_eq_value h
      dsimp only at h
      split at h
      · injection h with hEq; rw [← hEq]; exact ⟨rfl, rfl⟩
      · obtain ⟨⟨_, _, _⟩, _, h⟩ := bindVerdict_eq_value h
        dsimp only at h
        split at h
        · injection h with hEq; rw [← hEq]; exact ⟨rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
          injection h with hEq; rw [← hEq]; exact ⟨rfl, rfl⟩

/-!
## 9. Kernel-Verified Concrete Statutory Boundary Regressions (`decide +kernel`)
-/

theorem art68s1_73_checks :
    -- 1. Art. 68^1(1)-(6): Nov 2026 sports payment (10,000 lei, CASS 1,000, PIT 900) -> CPF Art. 155(2) Dec 21, 2026!
    evalArt68s1SportsContract {
      paymentDay := ymd 2026 11 15
      hasValidSportsContractLaw69_2000 := true
      grossPaymentBani := 1000000
      ytdSportsCassBaseBeforeBani := 0
      jan1MinimumWageBani := none
      payerHasBookkeepingObligation := true
      payeeKind := .individualSportsContractor
      cassApplicableArt153_2 := some true
      taxWithheldAtPaymentDay := some true
    } = .value {
      payerObligedToComputeWithholdAndPay := true
      payeeExemptUnderArt68_1_5 := false
      eachAssociateTaxesOwnIncomeArt68_1_5 := false
      individualSelfAssessmentD212Required := false
      taxIsFinalArt68_1_1_4 := true
      cassBaseThisPaymentBani := some 1000000
      cassWithheldBani := some 100000
      pitBaseBani := some 900000
      finalPitExactBani := some 90000
      finalPitArt66Bani := some 90000
      withholdingTimingStatus := .compliantWithheldAtPayment
      paymentDestination := .stateBudget
      remittanceDueDay := some (ymd 2026 12 21)
      exemptFromFiscalRegisterArt68_1_6 := true
      exemptFromAccountingRecordsArt68_1_6 := true
    } ∧
    -- 2. F2 Counterexample A: 1,005.60 lei gross -> CASS 101.00 lei (Art. 66 rounded) -> PIT base 904.60 -> PIT 90.00 lei (NOT 91.00!)
    evalArt68s1SportsContract {
      paymentDay := ymd 2026 5 15
      hasValidSportsContractLaw69_2000 := true
      grossPaymentBani := 100560
      ytdSportsCassBaseBeforeBani := 0
      jan1MinimumWageBani := none
      payerHasBookkeepingObligation := true
      payeeKind := .individualSportsContractor
      cassApplicableArt153_2 := some true
      taxWithheldAtPaymentDay := some true
    } = .value {
      payerObligedToComputeWithholdAndPay := true
      payeeExemptUnderArt68_1_5 := false
      eachAssociateTaxesOwnIncomeArt68_1_5 := false
      individualSelfAssessmentD212Required := false
      taxIsFinalArt68_1_1_4 := true
      cassBaseThisPaymentBani := some 100560
      cassWithheldBani := some 10100
      pitBaseBani := some 90460
      finalPitExactBani := some 9046
      finalPitArt66Bani := some 9000
      withholdingTimingStatus := .compliantWithheldAtPayment
      paymentDestination := .stateBudget
      remittanceDueDay := some (ymd 2026 6 25)
      exemptFromFiscalRegisterArt68_1_6 := true
      exemptFromAccountingRecordsArt68_1_6 := true
    } ∧
    -- 3. Art. 68^3(1)-(12): 2026 FX booking (receipt 2026-06-02 -> prior banking day 2026-05-29 after Pentecost!) + excluded amount 500
    evalArt68s3Accommodation {
      fiscalYear := 2026
      isTourismEconomicOperator := false
      providesOvernightSpaceForFixedDays := false
      exceededSevenRoomsArt83_4 := true
      realizedInYearFractionOrSplitPeriods := true
      receipts := [
        .foreignCurrency 100000 10000 (ymd 2026 6 2) (some (ymd 2026 5 29)) (some 50000),
        .excludedArt68_3Receipt 50000
      ]
      concurrentOtherIndependentActivity := .otherIncomeNormArt69
    } = .value {
      art68_3RegimeApplies := true
      enteredViaArt83_4OverSevenRooms := true
      treatedAsAnnualIncomeArt68_3_5 := true
      excludedArt68_3ItemsCount := 1
      excludedArt68_3AmountBani := some 50000
      foreignCurrencyReceiptsConvertedCount := 1
      statutoryGrossBani := some 450000
      excludedIntermediaryCommissionsBani := some 50000
      flatDeduction30Bani := some 135000
      netAnnualIncomeBani := some 315000
      finalAnnualPitExactBani := some 31500
      finalAnnualPitArt66Bani := some 31500
      taxIsFinalArt68_3_6 := true
      fiscalRegisterIncomeSectionOnlyArt68_3_7 := true
      exemptFromAccountingRecordsArt68_3_7 := true
      mustCompleteAndRetainOccupancySheetArt85_8 := true
      taxpayerSelfAssessesInD212Art68_3_9 := true
      paymentDestinationArt68_3_10 := .stateBudget
      d212FilingAndPaymentDueDay := some (ymd 2027 5 25)
      concurrentOtherActivityRegimeArt68_3_11 := .separateIncomeNormArt69
    } ∧
    -- 4. HG 1/2016 Titlul IV pct. 8(14) official worked example: 23,000 + 25% = 28,750; max(60%,30%) = 60% -> 11,500; PIT = 1,150
    adjustArt69ActivityNorm 2300000 365 365 25 (maxNatList [60, 30]) = 1150000 ∧
    -- HG 1/2016 IV pct. 8(10): the 365-day divisor is only used for part-year activity.
    adjustArt69ActivityNorm 7300000 100 366 25 60 = 1000000 ∧
    adjustArt69ActivityNorm 7300000 366 366 0 0 = 7300000 ∧
    -- 5. Art. 72(1)-(7): Nov 2025 standard IP payment (10,000 lei -> 40% ded -> 6,000 net -> 600 PIT, CPF Art. 155(2) Dec 19, 2025)
    evalArt72IpWithholding {
      paymentDay := ymd 2025 11 10
      cashGrossBani := 1000000
      inKindMarketValueBani := 0
      workCategory := .standardCreatorOrMonumentalArt
      ogcOrCollectorFeesBani := 0
      payerHasBookkeepingObligation := true
      payeeKind := .individualCreatorOrHeir
      optedRealSystemArt73Active := false
      taxWithheldAtPaymentDay := some true
      annualSourceTotalsArt72s1Confirmed := none
    } = .value {
      taxRoute := .finalWithholdingByPayerArt72
      payerObligedToWithholdAndPay := true
      taxIsFinalArt72_1_5 := true
      eachAssociateTaxesOwnIncomeArt72_6 := false
      grossIncomeBani := some 1000000
      deductionAppliedBani := some 400000
      netIncomeBani := some 600000
      pitExactBani := some 60000
      pitArt66Bani := some 60000
      withholdingTimingStatus := .compliantWithheldAtPayment
      paymentDestination := .stateBudget
      remittanceDueDay := some (ymd 2025 12 19)
      exemptFromFiscalRegisterArt72_7 := true
      exemptFromAccountingRecordsArt72_7 := true
      incomeSectionOnlyFiscalRegisterArt72s1_3 := false
    } ∧
    -- 6. Art. 73(1)-(4): Timely option for 2025 (filed 2026-05-20 <= 2026-05-25) keeps 2026 in initial 2-year cycle
    evalArt73IpRealSystemOption {
      evalYear := 2026
      optionStartYear := 2025
      optionD212FiledDay := some (ymd 2026 5 20)
      pre2025OptionValidArt133_30 := none
      requestedRevertYear := none
      revertD212FiledDay := none
      art68RealSystemNetIncomeBani := some 5000000
    } = .value {
      optionStatus := .realSystemActiveInitialTwoYearCycle
      realSystemAppliesInEvalYear := true
      optionD212DeadlineDay := some (ymd 2026 5 25)
      optionFiledTimely := some true
      revertD212DeadlineDay := none
      revertFiledTimely := none
      mustKeepSingleEntryAccountingArt68 := true
      mustCompleteFullFiscalRegisterArt68 := true
      independentActivityD212AndTaxRulesApplyArt73_4 := true
      evalYearD212DeadlineDay := some (ymd 2027 5 25)
      indicativeAnnualPit10PctArt66Bani := some 500000
    } ∧
    -- 7. F6 Issue B: Pre-2024 auto-renewed option (2023 -> evaluated in 2025) succeeds without holiday-table block!
    evalArt73IpRealSystemOption {
      evalYear := 2025
      optionStartYear := 2023
      optionD212FiledDay := some (ymd 2023 5 20)
      pre2025OptionValidArt133_30 := some true
      requestedRevertYear := none
      revertD212FiledDay := none
      art68RealSystemNetIncomeBani := some 2000000
    } = .value {
      optionStatus := .realSystemActiveAutoRenewedCycle
      realSystemAppliesInEvalYear := true
      optionD212DeadlineDay := none
      optionFiledTimely := none
      revertD212DeadlineDay := none
      revertFiledTimely := none
      mustKeepSingleEntryAccountingArt68 := true
      mustCompleteFullFiscalRegisterArt68 := true
      independentActivityD212AndTaxRulesApplyArt73_4 := true
      evalYearD212DeadlineDay := some (ymd 2026 5 25)
      indicativeAnnualPit10PctArt66Bani := some 200000
    } := by
  decide +kernel

end RoFiscal.Articles.Art68s1_73
