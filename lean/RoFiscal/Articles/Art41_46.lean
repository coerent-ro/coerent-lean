-- ABOUTME: Implements Fiscal Code Title II Arts. 41, 42, 43, 44, and 46 (CIT declaration/payment systems, annual settlement, modified-FY stubs, reorganization advance bases, budget allocation, D101/D107/D177 redirection & Art. 40^3 exclusion, 16% domestic corporate dividend WHT, exempt-period net loss Art. 31 recovery, and bank IFRS transition balances).
-- ABOUTME: Pins all 35 active T02 leaves against RoFiscal.Generated.CF.T02.tree with CPF Art. 75/155(2) holiday-guarded deadlines, explicit pendingEvidence/notApplicable outcomes, universal Lean proofs, and zero regressions to protected fiscal_code:41(10^1) or legacy CitResidual paths.

import RoFiscal.Core.Time
import RoFiscal.Parameters.Companies
import RoFiscal.Parameters.Profit
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art41_46

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (nextWorkingDay prevWorkingDay roHolidaysFullSpan holidayTableMinDay holidayTableMaxDay)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T02.tree`)

All 35 active leaves across Fiscal Code Arts. 41, 42, 43, 44, and 46 (Legea 227/2015, 10 Dec 2026 snapshot)
pinned and kernel-verified against `RoFiscal.Generated.CF.T02.tree`.
-/

private def art41_46Cites : List Cite := [
  { art := 4100, para :=  100, textSha := 0x8cd1be456d41777839286234cca67a2f4babc01db7759dcd3955592647aa6401 }, -- 41(1)
  { art := 4100, para :=  200, textSha := 0xbda0e33e1d9f0677845c0313dcca9f0c05bc6b11a923073e4f1c7210cb2fdfcf }, -- 41(2)
  { art := 4100, para :=  300, textSha := 0x9e5b02221e52d522fa6a07e7f2f605030c5181e82f166f0124b9d934366ef545 }, -- 41(3)
  { art := 4100, para :=  400, textSha := 0x7e03cfb688b1df5c502e1a25c2ba439f242c928563ae35f8b0b73b64eec64fc1 }, -- 41(4)
  { art := 4100, para :=  500, textSha := 0x91e988431e35a005936be14967932989cacfa0b0a729a0813c973fe99b0055fa }, -- 41(5)
  { art := 4100, para :=  600, textSha := 0x0f9e903eb8cc997703159528e197c45676942be4390860b93b7ca70d64cf05ec }, -- 41(6)
  { art := 4100, para :=  700, textSha := 0x5e43f17a7e42eae45210fe511e27e58b913abcb719f2901414537e1d9a6c74c4 }, -- 41(7)
  { art := 4100, para :=  800, textSha := 0x416b2de678e9277d657b6c886c1b569671e7f159b02a6f0a57e8adfb89cd4feb }, -- 41(8)
  { art := 4100, para :=  900, textSha := 0xdc7a69e78b56b35cddb61116b971deb9511eec5668daf1b4f1bf8d9b61da2447 }, -- 41(9)
  { art := 4100, para := 1000, textSha := 0x807de0c1da0ee2a175c1b40ba88cb8d48d3b3d0ce3e00cd7d844bb2b7fcb9f1d }, -- 41(10)
  { art := 4100, para := 1001, textSha := 0x2bce9674428e8332cb62b59a163607c5f3c08805fda333dc7e6e35c38e31e753 }, -- 41(10^1) [protected]
  { art := 4100, para := 1100, textSha := 0x8c1b64fb3afd22573574562713d84b2a9248e6e47c76d4fc2191eea16b85f452 }, -- 41(11)
  { art := 4100, para := 1200, textSha := 0x6c2d282b20f8d79b9f87d7e2d63c70b21669c7db7910ddcef51d69dfc7d6951b }, -- 41(12)
  { art := 4100, para := 1300, textSha := 0x126505ddbcf05a9e9ea2814366b56adbdeb09eff8f1a3e002b7cde7df3502295 }, -- 41(13)
  { art := 4100, para := 1400, textSha := 0x4e1c477bcd189929ea224c962d8ec343623151df702e5a9ebafaa3f433d90c53 }, -- 41(14)
  { art := 4100, para := 1500, textSha := 0x9166d73ec6060d9e1fdd177b0c946b3183b613fb4ac12aad65212f2545484286 }, -- 41(15)
  { art := 4100, para := 1600, textSha := 0x2ba6305e717102b0ccb21893353274d2d8da283c873345c8b65d2c56fb7e8102 }, -- 41(16)
  { art := 4100, para := 1700, textSha := 0x6c4d75981adcc8fb9714d8be40e9a313b4967233db11aed6f552cd96eabd129c }, -- 41(17)
  { art := 4100, para := 1701, textSha := 0x520b82d6bcbcbd65fa10ab0c9bddccc6e65dbc9745f30f86e8c3a9fff94e9e86 }, -- 41(17^1)
  { art := 4100, para := 1800, textSha := 0x966c961714f8d75865da9e0778569fa29be4b08aa1da79d154f62194f8f75a31 }, -- 41(18)
  { art := 4100, para := 1900, textSha := 0xbd09503acc2685db5e08ef527f1bdf7b86964003347648072f042b855b8a73a5 }, -- 41(19)
  { art := 4100, para := 2000, textSha := 0xe067b898fef4d697c1acbe86dee739eb013e4b35b449b706ec0f8599f25a9948 }, -- 41(20)
  { art := 4200, para :=  100, textSha := 0xf9a3c3f801b8aab08803ca7180f47b340b62b3076b027f79151325bd7ec989d5 }, -- 42(1)
  { art := 4200, para :=  200, textSha := 0x385fa6369da1caa0e1a00c36ceb4ef9c53b8e2571138566bf3edfb915d2c24a0 }, -- 42(2)
  { art := 4200, para :=  300, textSha := 0xa84e6a38ddc396f471a73ed6fcd2a3048e7266d09ba09705beff916cb9057bf0 }, -- 42(3)
  { art := 4200, para :=  400, textSha := 0xe0927122b4728f2370b084e31c8e75f30a4a7eb95596f019fae4c31f7e9ed10e }, -- 42(4)
  { art := 4200, para :=  401, textSha := 0x6f5ce09ed9894ca169b1aa47c585189eeb4fb5c748669700a841d85554ff6cb2 }, -- 42(4^1)
  { art := 4200, para :=  500, textSha := 0x7fdc6b0065a24f27128017c128bd308ef31e906f850b122457307e5fc2b523b2 }, -- 42(5)
  { art := 4300, para :=  100, textSha := 0x4571e6e12e4d04227d6462c05cefc56d1ce17b905c1af7b5c914a863d95c347a }, -- 43(1)
  { art := 4300, para :=  200, textSha := 0xda563e1eb0de9403e1fef90f6a92f79e5b341916a32334ad0026761586b24af7 }, -- 43(2)
  { art := 4300, para :=  300, textSha := 0x8a040302538837a252b43731856a24c5161e53ab742005ab427f4fada32e4789 }, -- 43(3)
  { art := 4300, para :=  400, textSha := 0x1427a0ffe39ab21a82d1478f3d5f74a7fbf661c258654d57e4b7f296ee924147 }, -- 43(4)
  { art := 4300, para :=  500, textSha := 0xb9fe37f33fcebeef320737b3c01911f00da848ece396ac177551219d1d953247 }, -- 43(5)
  { art := 4400, para :=    0, textSha := 0x287c9580f377dfec49e460d5bb98136424ec93173396929a9b0a3887095ecd9e }, -- 44
  { art := 4600, para :=    0, textSha := 0xa22e57bb1b2357964257e5c15bcc559a1913d0800f2aab4083d619940ca712f2 }  -- 46
]

theorem art41_46_cites_count : art41_46Cites.length = 35 := by
  decide +kernel

theorem art41_46_cites_fresh :
    art41_46Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T02.tree) = true := by
  decide +kernel

theorem art41_46_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T02.tree
      { art := 4100, para := 100, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Shared Outcome Types & CPF Art. 75 / Art. 155(2) Date Helpers
-/

inductive Art41_46BoolStatus where
  | yes
  | no
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art41_46AmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art41_46DateStatus where
  | determined (day : Day)
  | referEventDateOnDec25Cpf155_2
  | outside2025_2032HolidayTable
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

/-- Adds `k` calendar months (signed) to `(y, m)` returning `(y', m')` with `1 ≤ m' ≤ 12`. -/
private def addMonthsYM (y : Int) (m : Nat) (k : Int) : Int × Nat :=
  let total : Int := (m : Int) - 1 + k
  let dy : Int := Int.fdiv total 12
  let m0 : Int := Int.fmod total 12
  (y + dy, (m0 + 1).toNat)

/-- Computes the 25th of `(y, m)` with CPF Art. 155(2) December 21 pullback (previous working day if non-working)
    and CPF Art. 75 next-working-day adjustment for all other months, strictly guarded to 2025–2032. -/
private def cpfTax25Deadline (y : Int) (m : Nat) : Art41_46DateStatus :=
  if m == 12 then
    let nom := ymd y 12 21
    if decide (holidayTableMinDay ≤ nom) && decide (nom ≤ holidayTableMaxDay) then
      let adj := prevWorkingDay nom roHolidaysFullSpan
      if decide (holidayTableMinDay ≤ adj) then .determined adj
      else .outside2025_2032HolidayTable
    else
      .outside2025_2032HolidayTable
  else
    let nom := ymd y m 25
    if decide (holidayTableMinDay ≤ nom) && decide (nom ≤ holidayTableMaxDay) then
      let adj := nextWorkingDay nom roHolidaysFullSpan
      if decide (adj ≤ holidayTableMaxDay) then .determined adj
      else .outside2025_2032HolidayTable
    else
      .outside2025_2032HolidayTable

/-- Shared D101 annual return deadline helper across Arts. 41 and 42 (incl. D107 and D177):
    - FYs starting `≥ 2026` (`Art. 45(21^4)`): 25th of 6th month after FY close (25 June for calendar years),
      applying CPF Art. 155(2) 21 Dec pullback and CPF Art. 75 rollover.
    - FYs starting `≤ 2025`: BNR/ASF-regulated credit institutions are excluded from OUG 153/2020 (`Art. I(3),(13)(a)`)
      and file on the 25th of the 3rd month (25 March for calendar years); other filers use 6th month when
      `usesOug153 == some true`, 3rd month when `some false`, or `pendingEvidence` when omitted. -/
private def sharedAnnualD101Deadline
    (fiscalYearStartYear : Int)
    (fiscalYearEndY : Int) (fiscalYearEndM : Nat)
    (isBnrOrAsfExcludedFromOug153 : Bool)
    (usesOug153 : Option Bool) : Art41_46DateStatus :=
  if fiscalYearStartYear ≥ 2026 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 12, Art. 10(2) (Art. 42(1)-(2))
    let (dy, dm) := addMonthsYM fiscalYearEndY fiscalYearEndM 6
    cpfTax25Deadline dy dm
  else if isBnrOrAsfExcludedFromOug153 then
    let (dy, dm) := addMonthsYM fiscalYearEndY fiscalYearEndM 3
    cpfTax25Deadline dy dm
  else match usesOug153 with
  | some true =>
      let (dy, dm) := addMonthsYM fiscalYearEndY fiscalYearEndM 6
      cpfTax25Deadline dy dm
  | some false =>
      let (dy, dm) := addMonthsYM fiscalYearEndY fiscalYearEndM 3
      cpfTax25Deadline dy dm
  | none => .pendingEvidence

private def cpfNextWorkingDate (nom : Day) : Art41_46DateStatus :=
  if decide (holidayTableMinDay ≤ nom) && decide (nom ≤ holidayTableMaxDay) then
    let adj := nextWorkingDay nom roHolidaysFullSpan
    if decide (adj ≤ holidayTableMaxDay) then .determined adj
    else .outside2025_2032HolidayTable
  else
    .outside2025_2032HolidayTable

/-- Adjusts an event-based dissolution deadline (`Art. 41(16)` FS filing / `Art. 41(17)` period end)
    under CPF Art. 75 (next working day within 2025–2032), while explicitly deferring when the
    event-based date falls on 25 December (where CPF Art. 155(2) Dec 21 pullback conflicts with
    event-based performance before period closure). -/
private def cpfEventDate (d : Day) : Art41_46DateStatus :=
  let (_, m, dom) := Core.dayToYmd d
  if m == 12 && dom == 25 then
    .referEventDateOnDec25Cpf155_2
  else
    cpfNextWorkingDate d

/-!
## 3. CIT Payment System, Settlement, Modified-FY Stub, Exit Tax & Budget Allocation (`Arts. 41(1)-(11), (15)-(19)`)
-/

inductive Art41CheckKind where
  | systemAndTriggersArt41_1To6
  | indexedAdvancesIfrsExemptAndStubArt41_8_9_11_15
  | annualSettlementAndDissolutionArt41_1To17
  | exitTaxQuarterlyAccountArt41_17_1
  | budgetRevenueDestinationArt41_18_19
deriving DecidableEq, Repr

inductive Art41TaxpayerCategory where
  | ordinaryCompany
  | creditInstitutionArt41_4
  | art15NonProfitEntityArt41_5_a
  | agriculturalProducerArt41_5_b
  | art13_1_dEntityArt41_5_c
deriving DecidableEq, Repr

inductive Art41AppliedSystem where
  | quarterlyActualArt41_1
  | annualWithQuarterlyAdvancesArt41_2_4
  | annualNoQuarterlyAdvancesArt41_5_ab
  | annualWithAccountingProfitAdvancesArt41_7_10
  | excludedDuringLiquidationArt41_1_7_8_15
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art41BudgetDestination where
  | stateBudgetArt41_18
  | localBudgetProjectExceptionArt41_19
  | distinctExitTaxAccountArt41_17_1
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art41SystemStatus where
  | determined
  | electionBlockedByArt41_6OrLockIn
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art41SystemSettlementFacts where
  checkKind : Art41CheckKind
  taxYear : Nat
  taxpayerCategory : Option Art41TaxpayerCategory
  electedAnnualSystem : Option Bool
  inSecondMandatoryAnnualYearArt41_3 : Option Bool
  inLiquidationExclusionWindow : Option Bool
  newlyFormedCurrentYearHg41_1 : Option Bool := none
  usesOug153June25Extension : Option Bool := none
  priorYearNewlyFormedNonReorganizationArt41_6_a : Option Bool
  priorYearLossOrZeroCitArt41_6_b : Option Bool
  priorYearExemptNowTaxableArt41_11 : Option Bool
  priorYearInactiveOrRegisteredNoActivityArt41_6_c : Option Bool
  priorYearMicroEnterpriseArt41_6_d : Option Bool
  agriculturalRevenuesLei : Option Rat
  totalRevenuesLei : Option Rat
  -- Advance computation (41(7),(8),(9),(10),(10^1),(11),(15))
  quarterNumber : Option Nat
  priorYearD101CitLei : Option Rat
  periodAccountingProfitLei : Option Rat := none
  ifrsArt21ImpactLeiArt41_9 : Option Rat
  expiredExemptCitLeiArt41_11 : Option Rat
  cpiIndexAdjustmentPct : Option Rat
  firstModifiedFiscalYearStartMonth : Option Nat
  isFirstModifiedFiscalYearPreStartStubArt41_15 : Option Bool := none
  -- Annual settlement & dissolution (41(1)-(10),(16),(17))
  annualCitDueLei : Option Rat
  quarterlyPaymentsMadeLei : Option Rat
  dissolutionWithLiquidationFsFilingDayArt41_16 : Option Day
  dissolutionWithoutLiquidationPeriodEndDayArt41_17 : Option Day
  -- Exit tax (41(17^1))
  quarterlyExitTaxItemsLei : List Rat
  -- Budget destination (41(18)-(19))
  isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 : Option Bool
  runsRatifiedEuOrIntlLoanProjectArt41_19 : Option Bool
  projectCompletionFiscalYearArt41_19 : Option Nat
deriving DecidableEq, Repr

structure Art41SystemSettlementResult where
  status : Art41SystemStatus
  appliedSystem : Art41AppliedSystem
  computedAmountLei : Art41_46AmountStatus
  applicableDeadline : Art41_46DateStatus
  budgetDestination : Art41BudgetDestination
  excludedFromAnnualD101Art42_5 : Art41_46BoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def sumRats : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRats xs

private def allNonnegRats : List Rat → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonnegRats xs

private def mkArt41Err (st : Art41SystemStatus) (missing : List FactKey := []) : Art41SystemSettlementResult :=
  { status := st
  , appliedSystem := if st == .invalidInput then .notApplicable else .pendingEvidence
  , computedAmountLei := if st == .invalidInput then .notApplicable else .pendingEvidence
  , applicableDeadline := if st == .invalidInput then .notApplicable else .pendingEvidence
  , budgetDestination := if st == .invalidInput then .notApplicable else .pendingEvidence
  , excludedFromAnnualD101Art42_5 := .notApplicable
  , missingFacts := missing }

/-- Evaluates Fiscal Code `Art. 41(1)-(11), (15)-(19)` covering system selection (including registered
    no-activity under `41(6)(c)` and majority agricultural income under `41(5)(b)`), liquidation exclusion,
    IFRS `41(9)` + expired exemption `41(11)` indexed quarterly advances with CPF Art. 155(2) Dec 21
    pullback, first modified-FY `1/12`/`2/12` stubs under `41(15)`, annual payment settlement (`41(16)/(17)`
    and ordinary), quarterly exit tax aggregation into a distinct account (`41(17^1)`), and state vs
    local budget revenue allocation (`41(18)-(19)`). -/
private def art41SettlementOutcome (f : Art41SystemSettlementFacts) : Art41SystemSettlementResult :=
  let badNeg : Bool :=
    (match f.agriculturalRevenuesLei with | some v => decide (v < 0) | none => false) ||
    (match f.totalRevenuesLei with | some v => decide (v < 0) | none => false) ||
    (match f.priorYearD101CitLei with | some v => decide (v < 0) | none => false) ||
    (match f.expiredExemptCitLeiArt41_11 with | some v => decide (v < 0) | none => false) ||
    (match f.cpiIndexAdjustmentPct with | some v => decide (v < -100) | none => false) ||
    (match f.annualCitDueLei with | some v => decide (v < 0) | none => false) ||
    (match f.quarterlyPaymentsMadeLei with | some v => decide (v < 0) | none => false) ||
    !allNonnegRats f.quarterlyExitTaxItemsLei
  let badQ : Bool := match f.quarterNumber with | some q => q < 1 || q > 4 | none => false
  let badModM : Bool := match f.firstModifiedFiscalYearStartMonth with | some m => m < 1 || m > 12 | none => false
  let badBankMod : Bool :=
    f.taxpayerCategory == some .creditInstitutionArt41_4 &&
    match f.firstModifiedFiscalYearStartMonth with | some m => m != 1 | none => false
  let badBornAndLock : Bool :=
    f.newlyFormedCurrentYearHg41_1 == some true &&
    f.inSecondMandatoryAnnualYearArt41_3 == some true
  let badStubAndQ : Bool :=
    f.isFirstModifiedFiscalYearPreStartStubArt41_15 == some true &&
    f.quarterNumber.isSome
  let badAgri : Bool :=
    match f.agriculturalRevenuesLei, f.totalRevenuesLei with
    | some ag, some tot => decide (tot < ag)
    | _, _ => false
  if f.taxYear < 2016 || badNeg || badQ || badModM || badBankMod || badBornAndLock || badStubAndQ || badAgri then
    mkArt41Err .invalidInput
  else
    let y : Int := (f.taxYear : Int)
    let startM : Nat := f.firstModifiedFiscalYearStartMonth.getD 1
    let (fyEndY, fyEndM) := addMonthsYM y startM 11
    let fyStartDay : Day := ymd y startM 1
    let fyEndDay : Day := ymd fyEndY fyEndM (daysInMonth fyEndY fyEndM)
    let isBank : Bool := f.taxpayerCategory == some .creditInstitutionArt41_4
    let annualD101Dl : Art41_46DateStatus :=
      sharedAnnualD101Deadline y fyEndY fyEndM isBank f.usesOug153June25Extension
    -- Actual fiscal quarter central deadline (works identically for calendar startM=1 and modified startM=2..12!)
    let fiscalQuarterDl (q : Nat) (isAdvance : Bool) (isExitTax : Bool) : Art41_46DateStatus :=
      match q with
      | 1 => let (dy, dm) := addMonthsYM y startM 3; cpfTax25Deadline dy dm
      | 2 => let (dy, dm) := addMonthsYM y startM 6; cpfTax25Deadline dy dm
      | 3 => let (dy, dm) := addMonthsYM y startM 9; cpfTax25Deadline dy dm
      | _ =>
          if isExitTax then
            let (dy, dm) := addMonthsYM y startM 12; cpfTax25Deadline dy dm
          else if isAdvance then
            cpfTax25Deadline fyEndY fyEndM
          else
            annualD101Dl
    -- Art. 41(2) annual election notice deadline: 31 Jan (calendar) or 30 days from modified FY start (CPC 181 = day 1 + 31, rolled via CPF 75)
    let electionNoticeDl : Art41_46DateStatus :=
      if startM == 1 then cpfNextWorkingDate (ymd y 1 31)
      else cpfNextWorkingDate (ymd y startM 1 + 31)
    -- Reusable Art. 41(18)-(19) budget destination: returns local/state when project facts are supplied, or .notApplicable outside its branch
    let budgetOutsideBranch : Art41BudgetDestination :=
      match f.isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 with
      | some false => .stateBudgetArt41_18
      | some true =>
          match f.runsRatifiedEuOrIntlLoanProjectArt41_19, f.projectCompletionFiscalYearArt41_19 with
          | some false, _ => .stateBudgetArt41_18
          | some true, some compYr =>
              if f.taxYear ≤ compYr then .localBudgetProjectExceptionArt41_19 else .stateBudgetArt41_18
          | _, _ => .notApplicable
      | none => .notApplicable
    -- Shared Art. 41(1)-(7), (10), HG II pct. 41(1) regime resolution gate (used by BOTH system check AND advances!)
    -- Requires explicit liquidation, lock-in, and current-year formation evidence (NEVER silently defaults unknown facts!)
    let resolveRegime : Art41SystemStatus × Art41AppliedSystem × Art41_46DateStatus × List FactKey :=
      match f.inLiquidationExclusionWindow with
      | some true => (.determined, .excludedDuringLiquidationArt41_1_7_8_15, .notApplicable, [])
      | none => (.needsEvidence, .pendingEvidence, .pendingEvidence, [.inputFact "f_in_liquidation_exclusion_window" []])
      | some false =>
          match f.taxpayerCategory with
          | none => (.needsEvidence, .pendingEvidence, .pendingEvidence, [.inputFact "f_taxpayer_category" []])
          | some .art15NonProfitEntityArt41_5_a =>
              match annualD101Dl with
              | .pendingEvidence =>
                  (.needsEvidence, .annualNoQuarterlyAdvancesArt41_5_ab, .pendingEvidence,
                    [.inputFact "f_uses_oug153_june25_extension" []])
              | _ => (.determined, .annualNoQuarterlyAdvancesArt41_5_ab, annualD101Dl, [])
          | some .art13_1_dEntityArt41_5_c =>
              (.determined, .quarterlyActualArt41_1, fiscalQuarterDl 1 false false, [])
          | some .agriculturalProducerArt41_5_b =>
              match f.agriculturalRevenuesLei, f.totalRevenuesLei with
              | some ag, some tot =>
                  if decide (0 < tot) && decide (tot < ag * 2) then
                    match annualD101Dl with
                    | .pendingEvidence =>
                        (.needsEvidence, .annualNoQuarterlyAdvancesArt41_5_ab, .pendingEvidence,
                          [.inputFact "f_uses_oug153_june25_extension" []])
                    | _ => (.determined, .annualNoQuarterlyAdvancesArt41_5_ab, annualD101Dl, [])
                  else
                    (.determined, .quarterlyActualArt41_1, fiscalQuarterDl 1 false false, [])
              | _, _ =>
                  let m : List FactKey :=
                    (if f.agriculturalRevenuesLei.isNone then [.inputFact "f_agricultural_revenues_lei" []] else []) ++
                    (if f.totalRevenuesLei.isNone then [.inputFact "f_total_revenues_lei" []] else [])
                  (.needsEvidence, .pendingEvidence, .pendingEvidence, m)
          | some .creditInstitutionArt41_4 =>
              let needsAccProfit : Option Bool :=
                if f.newlyFormedCurrentYearHg41_1 == some true ||
                   f.priorYearNewlyFormedNonReorganizationArt41_6_a == some true ||
                   f.priorYearLossOrZeroCitArt41_6_b == some true ||
                   f.priorYearMicroEnterpriseArt41_6_d == some true then
                  some true
                else if f.newlyFormedCurrentYearHg41_1 == some false &&
                        f.priorYearNewlyFormedNonReorganizationArt41_6_a == some false &&
                        f.priorYearLossOrZeroCitArt41_6_b == some false &&
                        f.priorYearMicroEnterpriseArt41_6_d == some false then
                  some false
                else
                  none
              match needsAccProfit with
              | none =>
                  let m : List FactKey :=
                    (if f.newlyFormedCurrentYearHg41_1.isNone then
                      [.inputFact "f_newly_formed_current_year_hg41_1" []] else []) ++
                    (if f.priorYearNewlyFormedNonReorganizationArt41_6_a.isNone then
                      [.inputFact "f_prior_year_newly_formed_non_reorganization_art41_6_a" []] else []) ++
                    (if f.priorYearLossOrZeroCitArt41_6_b.isNone then
                      [.inputFact "f_prior_year_loss_or_zero_cit_art41_6_b" []] else []) ++
                    (if f.priorYearMicroEnterpriseArt41_6_d.isNone then
                      [.inputFact "f_prior_year_micro_enterprise_art41_6_d" []] else [])
                  (.needsEvidence, .pendingEvidence, .pendingEvidence, m)
              | some true =>
                  (.determined, .annualWithAccountingProfitAdvancesArt41_7_10, annualD101Dl, [])
              | some false =>
                  (.determined, .annualWithQuarterlyAdvancesArt41_2_4, annualD101Dl, [])
          | some .ordinaryCompany =>
              match f.inSecondMandatoryAnnualYearArt41_3 with
              | some true =>
                  match f.priorYearLossOrZeroCitArt41_6_b with
                  | none =>
                      (.needsEvidence, .pendingEvidence, .pendingEvidence,
                        [.inputFact "f_prior_year_loss_or_zero_cit_art41_6_b" []])
                  | some true =>
                      match annualD101Dl with
                      | .pendingEvidence =>
                          (.needsEvidence, .annualWithAccountingProfitAdvancesArt41_7_10, .pendingEvidence,
                            [.inputFact "f_uses_oug153_june25_extension" []])
                      | _ => (.determined, .annualWithAccountingProfitAdvancesArt41_7_10, annualD101Dl, [])
                  | some false =>
                      match annualD101Dl with
                      | .pendingEvidence =>
                          (.needsEvidence, .annualWithQuarterlyAdvancesArt41_2_4, .pendingEvidence,
                            [.inputFact "f_uses_oug153_june25_extension" []])
                      | _ => (.determined, .annualWithQuarterlyAdvancesArt41_2_4, annualD101Dl, [])
              | none =>
                  (.needsEvidence, .pendingEvidence, .pendingEvidence,
                    [.inputFact "f_in_second_mandatory_annual_year_art41_3" []])
              | some false =>
                  match f.newlyFormedCurrentYearHg41_1 with
                  | none =>
                      (.needsEvidence, .pendingEvidence, .pendingEvidence,
                        [.inputFact "f_newly_formed_current_year_hg41_1" []])
                  | some true =>
                      -- HG II pct. 41(1): newly formed ordinary companies in their first year cannot elect annual system
                      let st := if f.electedAnnualSystem == some true then .electionBlockedByArt41_6OrLockIn else .determined
                      (st, .quarterlyActualArt41_1, fiscalQuarterDl 1 false false, [])
                  | some false =>
                      match f.electedAnnualSystem with
                      | none =>
                          (.needsEvidence, .pendingEvidence, .pendingEvidence,
                            [.inputFact "f_elected_annual_system" []])
                      | some false =>
                          (.determined, .quarterlyActualArt41_1, fiscalQuarterDl 1 false false, [])
                      | some true =>
                          let bTrigger : Option Bool :=
                            match f.priorYearLossOrZeroCitArt41_6_b, f.priorYearExemptNowTaxableArt41_11 with
                            | some false, _ => some false
                            | some true, some true => some false
                            | some true, some false => some true
                            | _, _ => none
                          let anyTriggerTrue : Bool :=
                            f.priorYearNewlyFormedNonReorganizationArt41_6_a == some true ||
                            bTrigger == some true ||
                            f.priorYearInactiveOrRegisteredNoActivityArt41_6_c == some true ||
                            f.priorYearMicroEnterpriseArt41_6_d == some true
                          let anyTriggerNone : Bool :=
                            f.priorYearNewlyFormedNonReorganizationArt41_6_a.isNone ||
                            bTrigger.isNone ||
                            f.priorYearInactiveOrRegisteredNoActivityArt41_6_c.isNone ||
                            f.priorYearMicroEnterpriseArt41_6_d.isNone
                          if anyTriggerTrue then
                            (.electionBlockedByArt41_6OrLockIn, .quarterlyActualArt41_1, fiscalQuarterDl 1 false false, [])
                          else if anyTriggerNone then
                            let m : List FactKey :=
                              (if f.priorYearNewlyFormedNonReorganizationArt41_6_a.isNone then
                                [.inputFact "f_prior_year_newly_formed_non_reorganization_art41_6_a" []] else []) ++
                              (if f.priorYearLossOrZeroCitArt41_6_b.isNone then
                                [.inputFact "f_prior_year_loss_or_zero_cit_art41_6_b" []] else []) ++
                              (if f.priorYearInactiveOrRegisteredNoActivityArt41_6_c.isNone then
                                [.inputFact "f_prior_year_inactive_or_registered_no_activity_art41_6_c" []] else []) ++
                              (if f.priorYearMicroEnterpriseArt41_6_d.isNone then
                                [.inputFact "f_prior_year_micro_enterprise_art41_6_d" []] else []) ++
                              (if f.priorYearLossOrZeroCitArt41_6_b == some true && f.priorYearExemptNowTaxableArt41_11.isNone then
                                [.inputFact "f_prior_year_exempt_now_taxable_art41_11" []] else [])
                            (.needsEvidence, .pendingEvidence, .pendingEvidence, m)
                          else
                            (.determined, .annualWithQuarterlyAdvancesArt41_2_4, electionNoticeDl, [])
    match f.checkKind with
    | .systemAndTriggersArt41_1To6 =>
        let (st, sys, dl, regMissing) := resolveRegime
        { status := st
        , appliedSystem := sys
        , computedAmountLei := .notApplicable
        , applicableDeadline := dl
        , budgetDestination := budgetOutsideBranch
        , excludedFromAnnualD101Art42_5 := if st == .needsEvidence then .notApplicable else .no
        , missingFacts := regMissing }
    | .indexedAdvancesIfrsExemptAndStubArt41_8_9_11_15 =>
        let (regSt, regSys, _, regMissing) := resolveRegime
        if regSt == .needsEvidence then
          { status := .needsEvidence
          , appliedSystem := regSys
          , computedAmountLei := .pendingEvidence
          , applicableDeadline := .pendingEvidence
          , budgetDestination := budgetOutsideBranch
          , excludedFromAnnualD101Art42_5 := .no
          , missingFacts := regMissing }
        else if regSys == .excludedDuringLiquidationArt41_1_7_8_15 then
          { status := .determined
          , appliedSystem := .excludedDuringLiquidationArt41_1_7_8_15
          , computedAmountLei := .determined 0
          , applicableDeadline := .notApplicable
          , budgetDestination := budgetOutsideBranch
          , excludedFromAnnualD101Art42_5 := .no }
        else if regSys == .annualNoQuarterlyAdvancesArt41_5_ab then
          -- F2 (AdvArt15): annual-only entities (Art. 41(5)(a)/(b)) pay ZERO quarterly advances!
          { status := .determined
          , appliedSystem := .annualNoQuarterlyAdvancesArt41_5_ab
          , computedAmountLei := .determined 0
          , applicableDeadline := annualD101Dl
          , budgetDestination := budgetOutsideBranch
          , excludedFromAnnualD101Art42_5 := .no }
        else
          -- Separate Art. 41(15)(a)/(b) pre-start stub from regular modified-FY / calendar-year quarters!
          -- F2/F3 (ChooseNone): NEVER silently pick stub when stubMonths != 0 and both flag & quarter are omitted!
          let stubMonths : Nat := (startM - 1) % 3
          if stubMonths != 0 && f.isFirstModifiedFiscalYearPreStartStubArt41_15 == none && f.quarterNumber == none then
            mkArt41Err .needsEvidence [.inputFact "f_is_first_modified_fiscal_year_pre_start_stub_art41_15" []]
          else if f.isFirstModifiedFiscalYearPreStartStubArt41_15 == some true then
            if stubMonths == 0 then
              mkArt41Err .invalidInput
            else
              let qIdx : Nat := (startM - 1) / 3
              let (dueY, dueM) : Int × Nat :=
                if qIdx == 3 then (y + 1, 1) else (y, (qIdx + 1) * 3 + 1)
              let stubDl := cpfTax25Deadline dueY dueM
              if regSys == .quarterlyActualArt41_1 then
                -- F3 (Art. 41(15)(a)): quarterly actuals pre-start stub (declared & paid on actual profit by stubDl)
                { status := regSt
                , appliedSystem := .quarterlyActualArt41_1
                , computedAmountLei := .notApplicable
                , applicableDeadline := stubDl
                , budgetDestination := budgetOutsideBranch
                , excludedFromAnnualD101Art42_5 := .no }
              else match f.priorYearD101CitLei with
              | none => mkArt41Err .needsEvidence [.inputFact "f_prior_year_d101_cit_lei" []]
              | some priorCit =>
                  let stubAmt : Rat := priorCit * (stubMonths : Rat) / 12
                  { status := .determined
                  , appliedSystem := regSys
                  , computedAmountLei := .determined stubAmt
                  , applicableDeadline := stubDl
                  , budgetDestination := budgetOutsideBranch
                  , excludedFromAnnualD101Art42_5 := .no }
          else if regSys == .quarterlyActualArt41_1 then
            -- F2 (AdvNo): quarterly-actual taxpayer (no annual election or blocked) NEVER gets indexed advances!
            let dl := match f.quarterNumber with | some q => fiscalQuarterDl q false false | none => fiscalQuarterDl 1 false false
            { status := regSt
            , appliedSystem := .quarterlyActualArt41_1
            , computedAmountLei := .notApplicable
            , applicableDeadline := dl
            , budgetDestination := budgetOutsideBranch
            , excludedFromAnnualD101Art42_5 := .no }
          else match f.quarterNumber with
          | none => mkArt41Err .needsEvidence [.inputFact "f_quarter_number" []]
          | some q =>
              if regSys == .annualWithAccountingProfitAdvancesArt41_7_10 then
                -- F2 (AdvBank4): Art. 41(7)/(10) accounting-profit advances apply to Q1-Q3 ONLY; Q4 = 0 finalized at D101!
                if q == 4 then
                  match annualD101Dl with
                  | .pendingEvidence => mkArt41Err .needsEvidence [.inputFact "f_uses_oug153_june25_extension" []]
                  | _ =>
                      { status := .determined
                      , appliedSystem := .annualWithAccountingProfitAdvancesArt41_7_10
                      , computedAmountLei := .determined 0
                      , applicableDeadline := annualD101Dl
                      , budgetDestination := budgetOutsideBranch
                      , excludedFromAnnualD101Art42_5 := .no }
                else
                  let qDl := fiscalQuarterDl q true false
                  match f.periodAccountingProfitLei with
                  | none =>
                      { status := .needsEvidence
                      , appliedSystem := .annualWithAccountingProfitAdvancesArt41_7_10
                      , computedAmountLei := .pendingEvidence
                      , applicableDeadline := qDl
                      , budgetDestination := budgetOutsideBranch
                      , excludedFromAnnualD101Art42_5 := .no
                      , missingFacts := [.inputFact "f_period_accounting_profit_lei" []] }
                  | some prof =>
                      let amt : Rat := RatUtil.clampNonneg prof * (16 : Rat) / 100
                      { status := .determined
                      , appliedSystem := .annualWithAccountingProfitAdvancesArt41_7_10
                      , computedAmountLei := .determined amt
                      , applicableDeadline := qDl
                      , budgetDestination := budgetOutsideBranch
                      , excludedFromAnnualD101Art42_5 := .no }
              else
                -- Validated .annualWithQuarterlyAdvancesArt41_2_4:
                let qDl := fiscalQuarterDl q true false
                let isQ1AccProfit : Bool :=
                  q == 1 &&
                  (decide (2026 ≤ f.taxYear) || -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 11, Art. 10(2) (Art. 41(10^1))
                   (!isBank && f.usesOug153June25Extension == some true && decide (2022 ≤ f.taxYear && f.taxYear ≤ 2026))) -- statutory-date: OUG nr. 153/2020 Art. I, Codul fiscal Art. 45(8)
                let needsOug153ForQ1 : Bool :=
                  q == 1 && !isBank && decide (2022 ≤ f.taxYear && f.taxYear ≤ 2025) && f.usesOug153June25Extension == none -- statutory-date: OUG nr. 153/2020 Art. I, Art. VI
                if isQ1AccProfit then
                  -- F2 (AdvanceNoneQ1 / Art. 41(10^1) & Art. 45(8)): Q1 uses 16% of Q1 accounting profit!
                  match f.periodAccountingProfitLei with
                  | none =>
                      { status := .needsEvidence
                      , appliedSystem := .annualWithQuarterlyAdvancesArt41_2_4
                      , computedAmountLei := .pendingEvidence
                      , applicableDeadline := qDl
                      , budgetDestination := budgetOutsideBranch
                      , excludedFromAnnualD101Art42_5 := .no
                      , missingFacts := [.inputFact "f_period_accounting_profit_lei" []] }
                  | some prof =>
                      let amt : Rat := RatUtil.clampNonneg prof * (16 : Rat) / 100
                      { status := .determined
                      , appliedSystem := .annualWithQuarterlyAdvancesArt41_2_4
                      , computedAmountLei := .determined amt
                      , applicableDeadline := qDl
                      , budgetDestination := budgetOutsideBranch
                      , excludedFromAnnualD101Art42_5 := .no }
                else if needsOug153ForQ1 then
                  mkArt41Err .needsEvidence [.inputFact "f_uses_oug153_june25_extension" []]
                else
                  -- F4 (ExpiredFalse / ExpiredMissing): Gate Art. 41(11) strictly on eligible Art. 41(2) electors!
                  let expOpt : Option Rat :=
                    if f.taxpayerCategory != some .ordinaryCompany then
                      some 0
                    else match f.priorYearExemptNowTaxableArt41_11 with
                    | some false => some 0
                    | some true => f.expiredExemptCitLeiArt41_11 -- none -> needsEvidence!
                    | none =>
                        match f.expiredExemptCitLeiArt41_11 with
                        | some v => if decide (0 < v) then none else some 0
                        | none => some 0
                  match f.priorYearD101CitLei, f.cpiIndexAdjustmentPct, expOpt with
                  | some priorCit, some cpiPct, some expAdj =>
                      let ifrsAdj := f.ifrsArt21ImpactLeiArt41_9.getD 0
                      let baseCit := RatUtil.clampNonneg (priorCit - ifrsAdj + expAdj)
                      let amt := baseCit * (1 + cpiPct / 100) / 4
                      { status := .determined
                      , appliedSystem := .annualWithQuarterlyAdvancesArt41_2_4
                      , computedAmountLei := .determined amt
                      , applicableDeadline := qDl
                      , budgetDestination := budgetOutsideBranch
                      , excludedFromAnnualD101Art42_5 := .no }
                  | _, _, _ =>
                      let m : List FactKey :=
                        (if f.priorYearD101CitLei.isNone then [.inputFact "f_prior_year_d101_cit_lei" []] else []) ++
                        (if f.cpiIndexAdjustmentPct.isNone then [.inputFact "f_cpi_index_adjustment_pct" []] else []) ++
                        (if f.taxpayerCategory == some .ordinaryCompany then
                          if f.priorYearExemptNowTaxableArt41_11 == some true && f.expiredExemptCitLeiArt41_11.isNone then
                            [.inputFact "f_expired_exempt_cit_lei_art41_11_lei" []]
                          else if f.priorYearExemptNowTaxableArt41_11.isNone && expOpt.isNone then
                            [.inputFact "f_prior_year_exempt_now_taxable_art41_11" []]
                          else []
                        else [])
                      mkArt41Err .needsEvidence m
    | .annualSettlementAndDissolutionArt41_1To17 =>
        -- F5 (SettleBoth / SettleLiq / ClosePrev / CloseXmas / Bank25 / SettleLocal):
        -- Reject incompatible dates & out-of-FY chronology, gate liquidation FS day, apply CPF 75/155(2) event date!
        let badDissBoth : Bool :=
          f.dissolutionWithLiquidationFsFilingDayArt41_16.isSome &&
          f.dissolutionWithoutLiquidationPeriodEndDayArt41_17.isSome
        let badLiqNoLiq : Bool :=
          f.inLiquidationExclusionWindow == some true &&
          f.dissolutionWithoutLiquidationPeriodEndDayArt41_17.isSome
        let badLiqChron : Bool :=
          match f.dissolutionWithLiquidationFsFilingDayArt41_16 with
          | some fsDay => decide (fsDay < fyStartDay)
          | none => false
        let badNoLiqChron : Bool :=
          match f.dissolutionWithoutLiquidationPeriodEndDayArt41_17 with
          | some endDay => decide (endDay < fyStartDay) || decide (fyEndDay < endDay)
          | none => false
        if badDissBoth || badLiqNoLiq || badLiqChron || badNoLiqChron then
          mkArt41Err .invalidInput
        else if f.inLiquidationExclusionWindow == some true && f.dissolutionWithLiquidationFsFilingDayArt41_16 == none then
          mkArt41Err .needsEvidence [.inputFact "f_dissolution_with_liquidation_fs_filing_day_art41_16_date" []]
        else match f.annualCitDueLei, f.quarterlyPaymentsMadeLei with
        | some annDue, some paid =>
            let settlement : Rat := annDue - paid
            let dl : Art41_46DateStatus :=
              match f.dissolutionWithLiquidationFsFilingDayArt41_16, f.dissolutionWithoutLiquidationPeriodEndDayArt41_17 with
              | some fsDay, _ => cpfEventDate fsDay
              | none, some endDay => cpfEventDate endDay
              | none, none => annualD101Dl
            match dl with
            | .pendingEvidence => mkArt41Err .needsEvidence [.inputFact "f_uses_oug153_june25_extension" []]
            | _ =>
                { status := .determined
                , appliedSystem := .notApplicable
                , computedAmountLei := .determined settlement
                , applicableDeadline := dl
                , budgetDestination := budgetOutsideBranch
                , excludedFromAnnualD101Art42_5 := .no }
        | _, _ =>
            let m : List FactKey :=
              (if f.annualCitDueLei.isNone then [.inputFact "f_annual_cit_due_lei" []] else []) ++
              (if f.quarterlyPaymentsMadeLei.isNone then [.inputFact "f_quarterly_payments_made_lei" []] else []) ++
              (if f.dissolutionWithLiquidationFsFilingDayArt41_16.isNone &&
                  f.dissolutionWithoutLiquidationPeriodEndDayArt41_17.isNone &&
                  annualD101Dl == .pendingEvidence then
                [.inputFact "f_uses_oug153_june25_extension" []] else [])
            mkArt41Err .needsEvidence m
    | .exitTaxQuarterlyAccountArt41_17_1 =>
        match f.quarterNumber with
        | none => mkArt41Err .needsEvidence [.inputFact "f_quarter_number" []]
        | some q =>
            let totalExit : Rat := sumRats f.quarterlyExitTaxItemsLei
            { status := .determined
            , appliedSystem := .quarterlyActualArt41_1
            , computedAmountLei := .determined totalExit
            , applicableDeadline := fiscalQuarterDl q false true
            , budgetDestination := .distinctExitTaxAccountArt41_17_1
            , excludedFromAnnualD101Art42_5 := .yes }
    | .budgetRevenueDestinationArt41_18_19 =>
        match f.isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 with
        | none => mkArt41Err .needsEvidence [.inputFact "f_is_local_council_regie_or_majority_owned_company_art41_19" []]
        | some false =>
            { status := .determined
            , appliedSystem := .notApplicable
            , computedAmountLei := .notApplicable
            , applicableDeadline := .notApplicable
            , budgetDestination := .stateBudgetArt41_18
            , excludedFromAnnualD101Art42_5 := .notApplicable }
        | some true =>
            match f.runsRatifiedEuOrIntlLoanProjectArt41_19 with
            | none => mkArt41Err .needsEvidence [.inputFact "f_runs_ratified_eu_or_intl_loan_project_art41_19" []]
            | some false =>
                { status := .determined
                , appliedSystem := .notApplicable
                , computedAmountLei := .notApplicable
                , applicableDeadline := .notApplicable
                , budgetDestination := .stateBudgetArt41_18
                , excludedFromAnnualD101Art42_5 := .notApplicable }
            | some true =>
                match f.projectCompletionFiscalYearArt41_19 with
                | none => mkArt41Err .needsEvidence [.inputFact "f_project_completion_fiscal_year_art41_19_year" []]
                | some compYr =>
                    let dest : Art41BudgetDestination :=
                      if f.taxYear ≤ compYr then .localBudgetProjectExceptionArt41_19
                      else .stateBudgetArt41_18
                    { status := .determined
                    , appliedSystem := .notApplicable
                    , computedAmountLei := .notApplicable
                    , applicableDeadline := .notApplicable
                    , budgetDestination := dest
                    , excludedFromAnnualD101Art42_5 := .notApplicable }

/-- The first day the stored profit tax law covers: the first stored profit tax rate. -/
def art41CoveredFrom : Day := Parameters.Profit.standardProfitTaxRate.earliest.first

/-- `Art. 41`: the advances, settlement, exit tax and budget share of a tax year that starts before
    `art41CoveredFrom` are before coverage, whatever the other facts say. Every other case is
    `art41SettlementOutcome`. -/
def evalArt41SystemSettlementBudgetAndModifiedStub (f : Art41SystemSettlementFacts) : Verdict Art41SystemSettlementResult :=
  if ymd f.taxYear 1 1 < art41CoveredFrom then .blocked (.beforeCoverage art41CoveredFrom)
  else .value (art41SettlementOutcome f)

/-!
## 4. Reorganization Advance-Payment Bases (`Arts. 41(12), (13), (14)`)
-/

inductive Art41ReorganizationKind where
  | domesticMergerAbsorptionArt41_12_a
  | domesticMergerNewcoArt41_12_b
  | domesticDivisionNewcoArt41_12_c
  | domesticDivisionRecipientArt41_12_d
  | domesticPartialSpinOffTransferorArt41_12_e
  | crossBorderPermanentEstablishmentAbsorptionArt41_13_a
  | crossBorderPermanentEstablishmentDivisionOrAssetTransferArt41_13_b
  | crossBorderRoAbsorbsForeignOnlyArt41_14_a
  | crossBorderRoAbsorbsRoAndForeignArt41_14_b
  | crossBorderNewcoFromRoAndForeignArt41_14_c
deriving DecidableEq, Repr

inductive Art41ReorganizationStatus where
  | advanceBaseDetermined
  | fallbackToAccountingProfitAdvancesArt41_7_10
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art41ReorganizationAdvanceFacts where
  reorganizationKind : Art41ReorganizationKind
  taxYear : Option Nat := none
  effectiveQuarter : Option Nat
  paymentQuarter : Option Nat := none
  recipientOrAbsorbingPriorYearCitLei : Option Rat
  romanianTransferorsPriorYearCitLei : Option Rat
  foreignTransferorsPriorYearCitLei : Option Rat
  allRelevantRoTransferorsHadPriorLoss : Option Bool
  transferredAssetLiabilitySharePct : Option Rat
  transferorContinuesToExistArt41_13_b : Option Bool
  cpiIndexAdjustmentPct : Option Rat
deriving DecidableEq, Repr

structure Art41ReorganizationAdvanceResult where
  status : Art41ReorganizationStatus
  effectiveFromQuarter : Option Nat
  adjustedPriorYearBaseLei : Art41_46AmountStatus
  survivingTransferorAdjustedBaseLei : Art41_46AmountStatus
  quarterlyAdvanceAmountLei : Art41_46AmountStatus
  foreignTransferorCitExcludedArt41_14 : Art41_46BoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkReorganizationErr (st : Art41ReorganizationStatus) (missing : List FactKey := []) : Art41ReorganizationAdvanceResult :=
  { status := st
  , effectiveFromQuarter := none
  , adjustedPriorYearBaseLei := if st == .invalidInput then .notApplicable else .pendingEvidence
  , survivingTransferorAdjustedBaseLei := if st == .invalidInput then .notApplicable else .notApplicable
  , quarterlyAdvanceAmountLei := if st == .invalidInput then .notApplicable else .pendingEvidence
  , foreignTransferorCitExcludedArt41_14 := .notApplicable
  , missingFacts := missing }

/-- Evaluates `Art. 41(12)`, `(13)`, and `(14)` advance-payment base aggregation, proportional
    allocation by transferred/retained assets & liabilities, Romanian-transferor-only rule for
    cross-border mergers (excluding foreign transferors), surviving transferor adjustment under
    `(13)(b)/(12)(e)`, and fallback to accounting-profit advances (`41(7)/(10)`) when all relevant
    Romanian transferors incurred a prior-year fiscal loss. -/
private def art41ReorganizationOutcome (f : Art41ReorganizationAdvanceFacts) : Art41ReorganizationAdvanceResult :=
  let badNeg : Bool :=
    (match f.recipientOrAbsorbingPriorYearCitLei with | some v => decide (v < 0) | none => false) ||
    (match f.romanianTransferorsPriorYearCitLei with | some v => decide (v < 0) | none => false) ||
    (match f.foreignTransferorsPriorYearCitLei with | some v => decide (v < 0) | none => false) ||
    (match f.cpiIndexAdjustmentPct with | some v => decide (v < -100) | none => false)
  let badShare : Bool :=
    match f.transferredAssetLiabilitySharePct with
    | some s => decide (s < 0) || decide (100 < s)
    | none => false
  let badQ : Bool :=
    (match f.effectiveQuarter with | some q => q < 1 || q > 4 | none => false) ||
    (match f.paymentQuarter with | some q => q < 1 || q > 4 | none => false) ||
    (match f.taxYear with | some y => y < 2016 | none => false)
  if badNeg || badShare || badQ then
    mkReorganizationErr .invalidInput
  else
    -- F2 (MergeQ1 + EarlyPay0..9):
    -- 1. Keep the adjusted post-reorg prior-year base (`adjustedPriorYearBaseLei`) strictly separate from quarterly advance amounts.
    -- 2. NEVER certify an indexed 1/4 advance for Q1 (Art. 41(10^1) / Art. 45(8) accounting profit).
    -- 3. Respect `effectiveQuarter`: when `paymentQuarter < effectiveQuarter`, reject impossible chronology for newly formed
    --    entities/PEs (`12_b/c`, `13_a/b`, `14_c`), and use the unchanged pre-event base for pre-existing entities (`12_a/d/e`, `14_a/b`)!
    let isPreEventPay : Bool :=
      match f.paymentQuarter, f.effectiveQuarter with
      | some pq, some eq => decide (pq < eq)
      | _, _ => false
    let applicablePayQ : Option Nat :=
      match f.paymentQuarter with
      | some pq => some pq
      | none => f.effectiveQuarter
    let mkOk (base : Rat) (preEventBase : Option Rat) (surv : Art41_46AmountStatus) (forExcl : Art41_46BoolStatus) : Art41ReorganizationAdvanceResult :=
      if isPreEventPay && preEventBase.isNone then
        mkReorganizationErr .invalidInput
      else
        let effectiveBaseForPay : Rat :=
          if isPreEventPay then preEventBase.getD base else base
        let qAdv : Art41_46AmountStatus :=
          match applicablePayQ with
          | some q =>
              if q == 1 then .notApplicable
              else match f.cpiIndexAdjustmentPct with
              | some cpi => .determined (effectiveBaseForPay * (1 + cpi / 100) / 4)
              | none => .pendingEvidence
          | none => .notApplicable
        { status := .advanceBaseDetermined
        , effectiveFromQuarter := f.effectiveQuarter
        , adjustedPriorYearBaseLei := .determined base
        , survivingTransferorAdjustedBaseLei := surv
        , quarterlyAdvanceAmountLei := qAdv
        , foreignTransferorCitExcludedArt41_14 := forExcl }
    let mkFallback (forExcl : Art41_46BoolStatus) : Art41ReorganizationAdvanceResult :=
      if isPreEventPay then
        mkReorganizationErr .invalidInput
      else
        { status := .fallbackToAccountingProfitAdvancesArt41_7_10
        , effectiveFromQuarter := f.effectiveQuarter
        , adjustedPriorYearBaseLei := .notApplicable
        , survivingTransferorAdjustedBaseLei := .notApplicable
        , quarterlyAdvanceAmountLei := .notApplicable
        , foreignTransferorCitExcludedArt41_14 := forExcl }
    match f.reorganizationKind with
    | .domesticMergerAbsorptionArt41_12_a =>
        match f.recipientOrAbsorbingPriorYearCitLei, f.romanianTransferorsPriorYearCitLei, f.effectiveQuarter with
        | some absCit, some trCit, some _ => mkOk (absCit + trCit) (some absCit) .notApplicable .notApplicable
        | _, _, _ =>
            let m : List FactKey :=
              (if f.recipientOrAbsorbingPriorYearCitLei.isNone then [.inputFact "f_recipient_or_absorbing_prior_year_cit_lei" []] else []) ++
              (if f.romanianTransferorsPriorYearCitLei.isNone then [.inputFact "f_romanian_transferors_prior_year_cit_lei" []] else []) ++
              (if f.effectiveQuarter.isNone then [.inputFact "f_effective_quarter" []] else [])
            mkReorganizationErr .needsEvidence m
    | .domesticMergerNewcoArt41_12_b =>
        if isPreEventPay then mkReorganizationErr .invalidInput
        else match f.allRelevantRoTransferorsHadPriorLoss with
        | some true => mkFallback .notApplicable
        | some false =>
            match f.romanianTransferorsPriorYearCitLei with
            | some trCit => mkOk trCit none .notApplicable .notApplicable
            | none => mkReorganizationErr .needsEvidence [.inputFact "f_romanian_transferors_prior_year_cit_lei" []]
        | none => mkReorganizationErr .needsEvidence [.inputFact "f_all_relevant_ro_transferors_had_prior_loss" []]
    | .domesticDivisionNewcoArt41_12_c =>
        if isPreEventPay then mkReorganizationErr .invalidInput
        else match f.allRelevantRoTransferorsHadPriorLoss with
        | some true => mkFallback .notApplicable
        | some false =>
            match f.romanianTransferorsPriorYearCitLei, f.transferredAssetLiabilitySharePct with
            | some trCit, some shPct => mkOk (trCit * shPct / 100) none .notApplicable .notApplicable
            | _, _ =>
                let m : List FactKey :=
                  (if f.romanianTransferorsPriorYearCitLei.isNone then [.inputFact "f_romanian_transferors_prior_year_cit_lei" []] else []) ++
                  (if f.transferredAssetLiabilitySharePct.isNone then [.inputFact "f_transferred_asset_liability_share_pct" []] else [])
                mkReorganizationErr .needsEvidence m
        | none => mkReorganizationErr .needsEvidence [.inputFact "f_all_relevant_ro_transferors_had_prior_loss" []]
    | .domesticDivisionRecipientArt41_12_d =>
        match f.recipientOrAbsorbingPriorYearCitLei, f.romanianTransferorsPriorYearCitLei, f.transferredAssetLiabilitySharePct, f.effectiveQuarter with
        | some recCit, some trCit, some shPct, some _ =>
            mkOk (recCit + trCit * shPct / 100) (some recCit) .notApplicable .notApplicable
        | _, _, _, _ =>
            let m : List FactKey :=
              (if f.recipientOrAbsorbingPriorYearCitLei.isNone then [.inputFact "f_recipient_or_absorbing_prior_year_cit_lei" []] else []) ++
              (if f.romanianTransferorsPriorYearCitLei.isNone then [.inputFact "f_romanian_transferors_prior_year_cit_lei" []] else []) ++
              (if f.transferredAssetLiabilitySharePct.isNone then [.inputFact "f_transferred_asset_liability_share_pct" []] else []) ++
              (if f.effectiveQuarter.isNone then [.inputFact "f_effective_quarter" []] else [])
            mkReorganizationErr .needsEvidence m
    | .domesticPartialSpinOffTransferorArt41_12_e =>
        match f.romanianTransferorsPriorYearCitLei, f.transferredAssetLiabilitySharePct, f.effectiveQuarter with
        | some trCit, some shPct, some _ =>
            let retained := trCit * (100 - shPct) / 100
            mkOk retained (some trCit) (.determined retained) .notApplicable
        | _, _, _ =>
            let m : List FactKey :=
              (if f.romanianTransferorsPriorYearCitLei.isNone then [.inputFact "f_romanian_transferors_prior_year_cit_lei" []] else []) ++
              (if f.transferredAssetLiabilitySharePct.isNone then [.inputFact "f_transferred_asset_liability_share_pct" []] else []) ++
              (if f.effectiveQuarter.isNone then [.inputFact "f_effective_quarter" []] else [])
            mkReorganizationErr .needsEvidence m
    | .crossBorderPermanentEstablishmentAbsorptionArt41_13_a =>
        if isPreEventPay then mkReorganizationErr .invalidInput
        else match f.romanianTransferorsPriorYearCitLei, f.effectiveQuarter with
        | some trCit, some _ => mkOk trCit none .notApplicable .notApplicable
        | _, _ =>
            let m : List FactKey :=
              (if f.romanianTransferorsPriorYearCitLei.isNone then [.inputFact "f_romanian_transferors_prior_year_cit_lei" []] else []) ++
              (if f.effectiveQuarter.isNone then [.inputFact "f_effective_quarter" []] else [])
            mkReorganizationErr .needsEvidence m
    | .crossBorderPermanentEstablishmentDivisionOrAssetTransferArt41_13_b =>
        if isPreEventPay then mkReorganizationErr .invalidInput
        else match f.romanianTransferorsPriorYearCitLei, f.transferredAssetLiabilitySharePct, f.transferorContinuesToExistArt41_13_b, f.effectiveQuarter with
        | some trCit, some shPct, some cont, some _ =>
            let peBase := trCit * shPct / 100
            let surv := if cont then .determined (trCit * (100 - shPct) / 100) else .notApplicable
            mkOk peBase none surv .notApplicable
        | _, _, _, _ =>
            let m : List FactKey :=
              (if f.romanianTransferorsPriorYearCitLei.isNone then [.inputFact "f_romanian_transferors_prior_year_cit_lei" []] else []) ++
              (if f.transferredAssetLiabilitySharePct.isNone then [.inputFact "f_transferred_asset_liability_share_pct" []] else []) ++
              (if f.transferorContinuesToExistArt41_13_b.isNone then [.inputFact "f_transferor_continues_to_exist_art41_13_b" []] else []) ++
              (if f.effectiveQuarter.isNone then [.inputFact "f_effective_quarter" []] else [])
            mkReorganizationErr .needsEvidence m
    | .crossBorderRoAbsorbsForeignOnlyArt41_14_a =>
        match f.recipientOrAbsorbingPriorYearCitLei, f.effectiveQuarter with
        | some absCit, some _ => mkOk absCit (some absCit) .notApplicable .yes
        | _, _ =>
            let m : List FactKey :=
              (if f.recipientOrAbsorbingPriorYearCitLei.isNone then [.inputFact "f_recipient_or_absorbing_prior_year_cit_lei" []] else []) ++
              (if f.effectiveQuarter.isNone then [.inputFact "f_effective_quarter" []] else [])
            mkReorganizationErr .needsEvidence m
    | .crossBorderRoAbsorbsRoAndForeignArt41_14_b =>
        match f.recipientOrAbsorbingPriorYearCitLei, f.romanianTransferorsPriorYearCitLei, f.effectiveQuarter with
        | some absCit, some roTrCit, some _ => mkOk (absCit + roTrCit) (some absCit) .notApplicable .yes
        | _, _, _ =>
            let m : List FactKey :=
              (if f.recipientOrAbsorbingPriorYearCitLei.isNone then [.inputFact "f_recipient_or_absorbing_prior_year_cit_lei" []] else []) ++
              (if f.romanianTransferorsPriorYearCitLei.isNone then [.inputFact "f_romanian_transferors_prior_year_cit_lei" []] else []) ++
              (if f.effectiveQuarter.isNone then [.inputFact "f_effective_quarter" []] else [])
            mkReorganizationErr .needsEvidence m
    | .crossBorderNewcoFromRoAndForeignArt41_14_c =>
        if isPreEventPay then mkReorganizationErr .invalidInput
        else match f.allRelevantRoTransferorsHadPriorLoss with
        | some true => mkFallback .yes
        | some false =>
            match f.romanianTransferorsPriorYearCitLei with
            | some roTrCit => mkOk roTrCit none .notApplicable .yes
            | none => mkReorganizationErr .needsEvidence [.inputFact "f_romanian_transferors_prior_year_cit_lei" []]
        | none => mkReorganizationErr .needsEvidence [.inputFact "f_all_relevant_ro_transferors_had_prior_loss" []]

/-- `Art. 41(12)-(14)`: the advance base after a reorganization in a tax year that starts before
    `art41CoveredFrom` is before coverage, whatever the other facts say. Every other case is `art41ReorganizationOutcome`. -/
def evalArt41ReorganizationAdvanceBases (f : Art41ReorganizationAdvanceFacts) : Verdict Art41ReorganizationAdvanceResult :=
  match f.taxYear with
  | some y => if ymd y 1 1 < art41CoveredFrom then .blocked (.beforeCoverage art41CoveredFrom)
              else .value (art41ReorganizationOutcome f)
  | none => .value (art41ReorganizationOutcome f)

/-!
## 5. Annual D101 Deadlines, D107 Beneficiary Return, D177 Redirection & Art. 40^3 Exclusion (`Arts. 42(1)-(5)`)
-/

inductive Art42CheckKind where
  | annualD101DeadlineAndPaymentArt42_1_2
  | beneficiaryInformativeReturnArt42_3
  | sponsorshipRedirectionArt42_4
  | downwardRectificationExcessArt42_4_1
  | exitTaxD101ExclusionArt42_5
deriving DecidableEq, Repr

inductive Art42TaxpayerPeriodKind where
  | calendarYearContinuingArt42_1
  | modifiedFiscalYearContinuingArt42_2
  | dissolutionWithLiquidationArt41_16
  | dissolutionWithoutLiquidationArt41_17
deriving DecidableEq, Repr

inductive Art42Status where
  | determinedOrCompliant
  | redirectionBlockedNotResponsibleOrUnregistered
  | excessRedirectionDueToStateBudget
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art42DeclarationRedirectionFacts where
  checkKind : Art42CheckKind
  periodKind : Art42TaxpayerPeriodKind
  fiscalYearEndDay : Option Day
  usesOug153June25Extension : Option Bool := none
  isBnrOrAsfExcludedFromOug153 : Option Bool := none
  liquidationFsFilingDayArt41_16 : Option Day
  dissolutionNoLiqPeriodEndDayArt41_17 : Option Day
  -- Art. 42(3)
  incurredArt25_4_tOrSponsorshipOrPatronage : Option Bool
  appliedArt25_4_iDeduction : Option Bool
  -- Art. 42(4)
  art25_4_iMaxAllowanceLei : Option Rat
  carriedForwardSponsorshipUsedLei : Option Rat
  alreadyDeductedSponsorshipLei : Option Rat
  priorD177RedirectedSameYearLei : Option Rat := none
  isMemberOfCitFiscalGroup : Option Bool
  isResponsibleEntityOfFiscalGroup : Option Bool
  beneficiaryIsNonProfitOrCultUnit : Option Bool
  beneficiaryInAnafRegistryAtPaymentDateArt25_4_1 : Option Bool
  -- Art. 42(4^1)
  originalCitDueLei : Option Rat
  rectifiedCitDueLei : Option Rat
  redirectedAmountLei : Option Rat
  postRectificationMaxAllowanceLei : Option Rat
  /-- The day the downward rectification of `Art. 42(4^1)` is filed: the difference is owed from it. -/
  rectificationFiledDay : Option Day := none
deriving DecidableEq, Repr

structure Art42DeclarationRedirectionResult where
  status : Art42Status
  filingAndPaymentDeadline : Art41_46DateStatus
  informativeReturnD107RequiredArt42_3 : Art41_46BoolStatus
  totalD177CeilingBeforePriorFormsLei : Art41_46AmountStatus
  maxRedirectableOrExcessDueLei : Art41_46AmountStatus
  redirectionPermittedArt42_4 : Art41_46BoolStatus
  exitTaxIncludedInAnnualD101Art42_5 : Art41_46BoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Shared D101 deadline resolution for `Art. 42(1)-(2)`, `D107` (`42(3)`), and `D177` (`42(4)`):
    - Enforces exclusivity across continuing vs dissolution dates (`D101Both`, `D177Both`, `D101FSBoth`).
    - Validates `fiscalYearEndDay` against `periodKind` (`FileBad`) and dissolution chronology against supplied `fiscalYearEndDay` (`D101CloseNext`).
    - Applies `cpfEventDate` to dissolution deadlines (deferring 25 Dec under CPF 155(2) vs CPF 75 rollover for `D101CloseXmas`).
    - Uses `sharedAnnualD101Deadline` to distinguish 2026+ (`Art. 45(21^4)`) from 2022–2025 (`OUG 153` vs BNR/ASF exclusion). -/
private def art42D101Deadline (f : Art42DeclarationRedirectionFacts) : Except Unit Art41_46DateStatus :=
  let isBnrExcl := f.isBnrOrAsfExcludedFromOug153 == some true
  let fyFirstFromEnd (fyEnd : Day) : Option Day :=
    let (yr, m, day) := Core.dayToYmd fyEnd
    if m == 12 && day == 31 && yr ≥ 2016 then some (ymd yr 1 1)
    else if 1 ≤ m && m ≤ 11 && day == daysInMonth yr m && yr ≥ 2017 then
      let (sy, sm) := addMonthsYM yr m (-11)
      some (ymd sy sm 1)
    else none
  match f.periodKind with
  | .calendarYearContinuingArt42_1 =>
      if f.liquidationFsFilingDayArt41_16.isSome || f.dissolutionNoLiqPeriodEndDayArt41_17.isSome then .error ()
      else match f.fiscalYearEndDay with
      | none => .ok .pendingEvidence
      | some d =>
          let (yr, m, day) := Core.dayToYmd d
          if yr < 2016 || m != 12 || day != 31 then .error ()
          else .ok (sharedAnnualD101Deadline yr yr 12 isBnrExcl f.usesOug153June25Extension)
  | .modifiedFiscalYearContinuingArt42_2 =>
      if f.liquidationFsFilingDayArt41_16.isSome || f.dissolutionNoLiqPeriodEndDayArt41_17.isSome then .error ()
      else match f.fiscalYearEndDay with
      | none => .ok .pendingEvidence
      | some d =>
          let (yr, m, day) := Core.dayToYmd d
          if yr < 2017 || m < 1 || m > 11 || day != daysInMonth yr m then .error ()
          else
            -- A 12-month modified FY ending in month m ∈ 1..11 of year `yr` started in year `yr - 1`
            .ok (sharedAnnualD101Deadline (yr - 1) yr m isBnrExcl f.usesOug153June25Extension)
  | .dissolutionWithLiquidationArt41_16 =>
      if f.dissolutionNoLiqPeriodEndDayArt41_17.isSome then .error ()
      else match f.liquidationFsFilingDayArt41_16 with
      | none => .ok .pendingEvidence
      | some d =>
          if d < ymd 2016 1 1 then .error ()
          else match f.fiscalYearEndDay with
          | none => .ok (cpfEventDate d)
          | some fyEnd =>
              match fyFirstFromEnd fyEnd with
              | none => .error ()
              | some fyFirst =>
                  if d < fyFirst then .error () else .ok (cpfEventDate d)
  | .dissolutionWithoutLiquidationArt41_17 =>
      if f.liquidationFsFilingDayArt41_16.isSome then .error ()
      else match f.dissolutionNoLiqPeriodEndDayArt41_17 with
      | none => .ok .pendingEvidence
      | some d =>
          if d < ymd 2016 1 1 then .error ()
          else match f.fiscalYearEndDay with
          | none => .ok (cpfEventDate d)
          | some fyEnd =>
              match fyFirstFromEnd fyEnd with
              | none => .error ()
              | some fyFirst =>
                  if d < fyFirst || fyEnd < d then .error () else .ok (cpfEventDate d)

private def mkArt42Err (st : Art42Status) (missing : List FactKey := []) : Art42DeclarationRedirectionResult :=
  { status := st
  , filingAndPaymentDeadline := if st == .invalidInput then .notApplicable else .pendingEvidence
  , informativeReturnD107RequiredArt42_3 := .notApplicable
  , totalD177CeilingBeforePriorFormsLei := if st == .invalidInput then .notApplicable else .pendingEvidence
  , maxRedirectableOrExcessDueLei := if st == .invalidInput then .notApplicable else .pendingEvidence
  , redirectionPermittedArt42_4 := .notApplicable
  , exitTaxIncludedInAnnualD101Art42_5 := .notApplicable
  , missingFacts := missing }

private def art42DeadlineMissing (f : Art42DeclarationRedirectionFacts) : List FactKey :=
  match f.periodKind with
  | .calendarYearContinuingArt42_1 | .modifiedFiscalYearContinuingArt42_2 =>
      if f.fiscalYearEndDay.isNone then [.inputFact "f_fiscal_year_end_date" []]
      else [.inputFact "f_uses_oug153_june25_extension" []]
  | .dissolutionWithLiquidationArt41_16 =>
      if f.liquidationFsFilingDayArt41_16.isNone then [.inputFact "f_liquidation_fs_filing_day_art41_16_date" []] else []
  | .dissolutionWithoutLiquidationArt41_17 =>
      if f.dissolutionNoLiqPeriodEndDayArt41_17.isNone then [.inputFact "f_dissolution_no_liq_period_end_day_art41_17_date" []] else []

private def art42RectificationMissing (f : Art42DeclarationRedirectionFacts) (needFiledDay : Bool) : List FactKey :=
  (if needFiledDay && f.rectificationFiledDay.isNone then [.inputFact "f_rectification_filed_date" []] else []) ++
  (if f.originalCitDueLei.isNone then [.inputFact "f_original_cit_due_lei" []] else []) ++
  (if f.rectifiedCitDueLei.isNone then [.inputFact "f_rectified_cit_due_lei" []] else []) ++
  (if f.redirectedAmountLei.isNone then [.inputFact "f_redirected_amount_lei" []] else []) ++
  (if f.postRectificationMaxAllowanceLei.isNone then [.inputFact "f_post_rectification_max_allowance_lei" []] else [])

private def art42Outcome (f : Art42DeclarationRedirectionFacts) : Art42DeclarationRedirectionResult :=
  let badNeg : Bool :=
    (match f.art25_4_iMaxAllowanceLei with | some v => decide (v < 0) | none => false) ||
    (match f.carriedForwardSponsorshipUsedLei with | some v => decide (v < 0) | none => false) ||
    (match f.alreadyDeductedSponsorshipLei with | some v => decide (v < 0) | none => false) ||
    (match f.priorD177RedirectedSameYearLei with | some v => decide (v < 0) | none => false) ||
    (match f.originalCitDueLei with | some v => decide (v < 0) | none => false) ||
    (match f.rectifiedCitDueLei with | some v => decide (v < 0) | none => false) ||
    (match f.redirectedAmountLei with | some v => decide (v < 0) | none => false) ||
    (match f.postRectificationMaxAllowanceLei with | some v => decide (v < 0) | none => false)
  if badNeg then
    mkArt42Err .invalidInput
  else match art42D101Deadline f with
  | .error () => mkArt42Err .invalidInput
  | .ok dl =>
      match f.checkKind with
      | .annualD101DeadlineAndPaymentArt42_1_2 =>
          match dl with
          | .pendingEvidence => mkArt42Err .needsEvidence (art42DeadlineMissing f)
          | _ =>
              { status := .determinedOrCompliant
              , filingAndPaymentDeadline := dl
              , informativeReturnD107RequiredArt42_3 := .notApplicable
              , totalD177CeilingBeforePriorFormsLei := .notApplicable
              , maxRedirectableOrExcessDueLei := .notApplicable
              , redirectionPermittedArt42_4 := .notApplicable
              , exitTaxIncludedInAnnualD101Art42_5 := .no }
      | .beneficiaryInformativeReturnArt42_3 =>
          match f.incurredArt25_4_tOrSponsorshipOrPatronage, f.appliedArt25_4_iDeduction with
          | some true, _ | _, some true =>
              match dl with
              | .pendingEvidence =>
                  { status := .needsEvidence
                  , filingAndPaymentDeadline := .pendingEvidence
                  , informativeReturnD107RequiredArt42_3 := .yes
                  , totalD177CeilingBeforePriorFormsLei := .notApplicable
                  , maxRedirectableOrExcessDueLei := .notApplicable
                  , redirectionPermittedArt42_4 := .notApplicable
                  , exitTaxIncludedInAnnualD101Art42_5 := .notApplicable
                  , missingFacts := art42DeadlineMissing f }
              | _ =>
                  { status := .determinedOrCompliant
                  , filingAndPaymentDeadline := dl
                  , informativeReturnD107RequiredArt42_3 := .yes
                  , totalD177CeilingBeforePriorFormsLei := .notApplicable
                  , maxRedirectableOrExcessDueLei := .notApplicable
                  , redirectionPermittedArt42_4 := .notApplicable
                  , exitTaxIncludedInAnnualD101Art42_5 := .notApplicable }
          | some false, some false =>
              { status := .determinedOrCompliant
              , filingAndPaymentDeadline := .notApplicable
              , informativeReturnD107RequiredArt42_3 := .no
              , totalD177CeilingBeforePriorFormsLei := .notApplicable
              , maxRedirectableOrExcessDueLei := .notApplicable
              , redirectionPermittedArt42_4 := .notApplicable
              , exitTaxIncludedInAnnualD101Art42_5 := .notApplicable }
          | _, _ =>
              let m : List FactKey :=
                (if f.incurredArt25_4_tOrSponsorshipOrPatronage.isNone then
                  [.inputFact "f_incurred_art25_4_t_or_sponsorship_or_patronage" []] else []) ++
                (if f.appliedArt25_4_iDeduction.isNone then
                  [.inputFact "f_applied_art25_4_i_deduction" []] else [])
              mkArt42Err .needsEvidence m
      | .sponsorshipRedirectionArt42_4 =>
          let grpBlocked : Option Bool :=
            match f.isMemberOfCitFiscalGroup, f.isResponsibleEntityOfFiscalGroup with
            | some false, _ => some false
            | some true, some true => some false
            | some true, some false => some true
            | _, _ => none
          let regBlocked : Option Bool :=
            match f.beneficiaryIsNonProfitOrCultUnit, f.beneficiaryInAnafRegistryAtPaymentDateArt25_4_1 with
            | some false, _ => some false
            | some true, some true => some false
            | some true, some false => some true
            | _, _ => none
          if grpBlocked == some true || regBlocked == some true then
            { status := .redirectionBlockedNotResponsibleOrUnregistered
            , filingAndPaymentDeadline := dl
            , informativeReturnD107RequiredArt42_3 := .notApplicable
            , totalD177CeilingBeforePriorFormsLei := .notApplicable
            , maxRedirectableOrExcessDueLei := .determined 0
            , redirectionPermittedArt42_4 := .no
            , exitTaxIncludedInAnnualD101Art42_5 := .notApplicable }
          else match grpBlocked, regBlocked, f.art25_4_iMaxAllowanceLei, f.carriedForwardSponsorshipUsedLei,
                     f.alreadyDeductedSponsorshipLei, f.priorD177RedirectedSameYearLei, dl with
          | some false, some false, some allow, some cfUsed, some curUsed, some priorD177, .determined _
          | some false, some false, some allow, some cfUsed, some curUsed, some priorD177, .referEventDateOnDec25Cpf155_2
          | some false, some false, some allow, some cfUsed, some curUsed, some priorD177, .outside2025_2032HolidayTable =>
              -- F6 (OPANAF 3562/2024): separate total unused ceiling from remaining capacity after prior D177 forms!
              let totalCeiling := RatUtil.clampNonneg (allow - cfUsed - curUsed)
              let remainingCap := RatUtil.clampNonneg (totalCeiling - priorD177)
              { status := .determinedOrCompliant
              , filingAndPaymentDeadline := dl
              , informativeReturnD107RequiredArt42_3 := .notApplicable
              , totalD177CeilingBeforePriorFormsLei := .determined totalCeiling
              , maxRedirectableOrExcessDueLei := .determined remainingCap
              , redirectionPermittedArt42_4 := if decide (0 < remainingCap) then .yes else .no
              , exitTaxIncludedInAnnualD101Art42_5 := .notApplicable }
          | _, _, _, _, _, _, _ =>
              let m : List FactKey :=
                (if f.isMemberOfCitFiscalGroup.isNone then [.inputFact "f_is_member_of_cit_fiscal_group" []] else []) ++
                (if f.beneficiaryIsNonProfitOrCultUnit.isNone then [.inputFact "f_beneficiary_is_non_profit_or_cult_unit" []] else []) ++
                (if f.art25_4_iMaxAllowanceLei.isNone then [.inputFact "f_art25_4_i_max_allowance_lei" []] else []) ++
                (if f.carriedForwardSponsorshipUsedLei.isNone then [.inputFact "f_carried_forward_sponsorship_used_lei" []] else []) ++
                (if f.alreadyDeductedSponsorshipLei.isNone then [.inputFact "f_already_deducted_sponsorship_lei" []] else []) ++
                (if f.priorD177RedirectedSameYearLei.isNone then [.inputFact "f_prior_d177_redirected_same_year_lei" []] else []) ++
                (if dl == .pendingEvidence then art42DeadlineMissing f else []) ++
                (if f.isMemberOfCitFiscalGroup == some true && f.isResponsibleEntityOfFiscalGroup.isNone then
                  [.inputFact "f_is_responsible_entity_of_fiscal_group" []] else []) ++
                (if f.beneficiaryIsNonProfitOrCultUnit == some true && f.beneficiaryInAnafRegistryAtPaymentDateArt25_4_1.isNone then
                  [.inputFact "f_beneficiary_in_anaf_registry_at_payment_date_art25_4_1" []] else [])
              mkArt42Err .needsEvidence m
      | .downwardRectificationExcessArt42_4_1 =>
          match f.originalCitDueLei, f.rectifiedCitDueLei, f.redirectedAmountLei, f.postRectificationMaxAllowanceLei with
          | some origCit, some rectCit, some redir, some postMax =>
              if decide (rectCit < origCit) && decide (postMax < redir) then
                { status := .excessRedirectionDueToStateBudget
                , filingAndPaymentDeadline := .notApplicable
                , informativeReturnD107RequiredArt42_3 := .notApplicable
                , totalD177CeilingBeforePriorFormsLei := .notApplicable
                , maxRedirectableOrExcessDueLei := .determined (redir - postMax)
                , redirectionPermittedArt42_4 := .notApplicable
                , exitTaxIncludedInAnnualD101Art42_5 := .notApplicable }
              else
                { status := .determinedOrCompliant
                , filingAndPaymentDeadline := .notApplicable
                , informativeReturnD107RequiredArt42_3 := .notApplicable
                , totalD177CeilingBeforePriorFormsLei := .notApplicable
                , maxRedirectableOrExcessDueLei := .determined 0
                , redirectionPermittedArt42_4 := .notApplicable
                , exitTaxIncludedInAnnualD101Art42_5 := .notApplicable }
          | _, _, _, _ => mkArt42Err .needsEvidence (art42RectificationMissing f false)
      | .exitTaxD101ExclusionArt42_5 =>
          { status := .determinedOrCompliant
          , filingAndPaymentDeadline := .notApplicable
          , informativeReturnD107RequiredArt42_3 := .notApplicable
          , totalD177CeilingBeforePriorFormsLei := .notApplicable
          , maxRedirectableOrExcessDueLei := .notApplicable
          , redirectionPermittedArt42_4 := .notApplicable
          , exitTaxIncludedInAnnualD101Art42_5 := .no }

/-- The day that dates an `Art. 42` question. A downward rectification is dated on its filing (`Art. 42(4^1)`: "ulterior
    depunerii formularului", the taxpayer "datorează bugetului de stat diferența"). A return in liquidation is due
    "până la data depunerii situațiilor financiare la organul fiscal competent" (`Art. 41(16)`), and one of a
    dissolution without liquidation "până la închiderea perioadei impozabile" (`Art. 41(17)`), both kept by
    `Art. 42(1)`. Any other return is dated on its latest D101 deadline, the 25th of the sixth month after the fiscal
    year ends (`Art. 42(1)-(2)`, `Art. 45(21^4)`). `none` while the fact that gives the day is missing. -/
private def art42OperativeDay (f : Art42DeclarationRedirectionFacts) : Option Day :=
  if f.checkKind == .downwardRectificationExcessArt42_4_1 then f.rectificationFiledDay
  else match f.periodKind with
  | .dissolutionWithLiquidationArt41_16 => f.liquidationFsFilingDayArt41_16
  | .dissolutionWithoutLiquidationArt41_17 => f.dissolutionNoLiqPeriodEndDayArt41_17
  | _ => f.fiscalYearEndDay.map fun fyEnd =>
      let (yr, m, _) := Core.dayToYmd fyEnd
      let (dy, dm) := addMonthsYM yr m 6
      ymd dy dm 25

/-- `Art. 42`: a question whose day (`art42OperativeDay`) falls before `art41CoveredFrom` is before coverage, whatever
    the other facts say. A return due in 2025 for a 2024 fiscal year is covered, and so is a rectification filed in
    2025 of an earlier year. A rectification without its filing day needs it, unless its fiscal year ends on or after
    `art41CoveredFrom`: it is filed after that end, so it is covered. Every other case is `art42Outcome`. -/
def evalArt42AnnualReturnSponsorshipAndRedirection (f : Art42DeclarationRedirectionFacts) : Verdict Art42DeclarationRedirectionResult :=
  match art42OperativeDay f with
  | some day => if day < art41CoveredFrom then .blocked (.beforeCoverage art41CoveredFrom) else .value (art42Outcome f)
  | none =>
      let coveredYearEnd := f.fiscalYearEndDay.any (art41CoveredFrom ≤ ·)
      if f.checkKind == .downwardRectificationExcessArt42_4_1 && !coveredYearEnd then
        .value (mkArt42Err .needsEvidence (art42RectificationMissing f true))
      else .value (art42Outcome f)

/-!
## 6. Domestic Corporate Dividend Withholding, Declaration & Exemption (`Arts. 43(1)-(5)`)
-/

inductive Art43RecipientKind where
  | romanianLegalPersonArt43_1
  | privateOrVoluntaryPensionFundArt43_5
deriving DecidableEq, Repr

inductive Art43PaymentEventKind where
  | paidDuringYearArt43_2
  | distributedUnpaidAtFiscalYearEndArt43_3
deriving DecidableEq, Repr

inductive Art43DividendStatus where
  | taxableWithholdingDeclarationAndPaymentDue
  | exemptUnderArt43_4OrDeferredUnderArt43_3
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

inductive Art43TransitionFiscalYearKind where
  | noneRegularUpTo12Months
  | firstModifiedFiscalYearArt16_5
  | modifiedFiscalYearReversionOrChangeArt16_5_1
deriving DecidableEq, Repr

structure Art43DividendFacts where
  recipientKind : Art43RecipientKind
  eventKind : Art43PaymentEventKind
  grossDividendLei : Rat
  referenceDay : Day
  approvalDay : Option Day := none
  approvalFiscalYearFirstDay : Option Day := none
  approvalFiscalYearLastDay : Option Day := none
  approvalFiscalYearTransitionKindArt16_5 : Option Art43TransitionFiscalYearKind := none
  interimReportingFiscalYearStartYear : Option Nat := none
  exemptAtApprovalFiscalYearCloseArt43_3 : Option Bool := none
  holdingPct : Option Rat
  oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i : Option Bool
  recipientQualifyingRoLegalFormArt43_4_a_ii : Option Bool
  recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii : Option Bool
  payerQualifyingRoLegalFormArt43_4_b_i : Option Bool
  payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii : Option Bool
deriving DecidableEq, Repr

structure Art43DividendResult where
  status : Art43DividendStatus
  applicableRatePct : Option Rat
  dividendTaxDueLei : Art41_46AmountStatus
  payerMustWithholdDeclareD100AndPay : Art41_46BoolStatus
  declarationAndPaymentDeadline : Art41_46DateStatus
  exemptionArt43_4Applies : Art41_46BoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Validates normal Art. 16(1)-(5) approval fiscal year geometry (`<= 12` consecutive calendar months,
    `fyLast - fyFirst < 366`): preserves calendar years (incl. leap years), regular 12-month modified FYs,
    newly formed periods, and short transition stubs. -/
private def validApprovalFiscalYearSpan (fiscalYearFirst fiscalYearLast : Day) : Bool :=
  let (sy, sm, _) := Core.dayToYmd fiscalYearFirst
  let (maxY, maxM) := addMonthsYM sy sm 11
  let maxLast := ymd maxY maxM (daysInMonth maxY maxM)
  decide (fiscalYearFirst ≤ fiscalYearLast) && decide (fiscalYearLast ≤ maxLast) && decide (fiscalYearLast - fiscalYearFirst < 366)

/-- Validates an extended `Art. 16(5)` first modified fiscal year (`13..23` months, strictly `< 24` months):
    must start on 1 January and end on the last day of a month other than December. -/
private def validArt16_5TransitionSpan (fiscalYearFirst fiscalYearLast : Day) : Bool :=
  let (sy, sm, sd) := Core.dayToYmd fiscalYearFirst
  let (ey, em, ed) := Core.dayToYmd fiscalYearLast
  let (max23Y, max23M) := addMonthsYM sy sm 22
  let max23Last := ymd max23Y max23M (daysInMonth max23Y max23M)
  decide (fiscalYearFirst ≤ fiscalYearLast) && decide (fiscalYearLast ≤ max23Last) &&
    sm == 1 && sd == 1 && em != 12 && ed == daysInMonth ey em

/-- Validates an extended `Art. 16(5^1)` modified-year reversion or change (`<= 23` months, strictly `< 24` months):
    must start on the 1st of a month and end on the last day of a month (e.g. `1 Jul 2025 - 31 Dec 2026`). -/
private def validArt16_5_1TransitionSpan (fiscalYearFirst fiscalYearLast : Day) : Bool :=
  let (sy, sm, sd) := Core.dayToYmd fiscalYearFirst
  let (ey, em, ed) := Core.dayToYmd fiscalYearLast
  let (max23Y, max23M) := addMonthsYM sy sm 22
  let max23Last := ymd max23Y max23M (daysInMonth max23Y max23M)
  decide (fiscalYearFirst ≤ fiscalYearLast) && decide (fiscalYearLast ≤ max23Last) &&
    sd == 1 && ed == daysInMonth ey em

/-- Checks approval FY span: `<= 12` months passes normally; `13..23` months requires explicit
    confirmation under `Art. 16(5)` or `Art. 16(5^1)` (returning `.error .needsEvidence` when omitted);
    `>= 24` months or invalid geometry returns `.error .invalidInput`. -/
private def checkApprovalFiscalYearSpan
    (fiscalYearFirst fiscalYearLast : Day) (transKind : Option Art43TransitionFiscalYearKind) : Except Art43DividendStatus Unit :=
  if validApprovalFiscalYearSpan fiscalYearFirst fiscalYearLast then
    match transKind with
    | none | some .noneRegularUpTo12Months | some .modifiedFiscalYearReversionOrChangeArt16_5_1 => .ok ()
    | some .firstModifiedFiscalYearArt16_5 =>
        if validArt16_5TransitionSpan fiscalYearFirst fiscalYearLast then .ok () else .error .invalidInput
  else
    let fits16_5 := validArt16_5TransitionSpan fiscalYearFirst fiscalYearLast
    let fits16_5_1 := validArt16_5_1TransitionSpan fiscalYearFirst fiscalYearLast
    if !fits16_5 && !fits16_5_1 then
      .error .invalidInput
    else match transKind with
    | none => .error .needsEvidence
    | some .noneRegularUpTo12Months => .error .invalidInput
    | some .firstModifiedFiscalYearArt16_5 => if fits16_5 then .ok () else .error .invalidInput
    | some .modifiedFiscalYearReversionOrChangeArt16_5_1 => if fits16_5_1 then .ok () else .error .invalidInput

/-- Art. 43(2) domestic dividend WHT rate in percent, as `CitResidual.evalDividendWithholdingRatePct`: the rate
    `companyDividendTaxRateByFiscalYear` on the first day of the approval fiscal year (`OUG nr. 156/2024 art. LXV
    alin. (2)`, `Legea nr. 141/2025 art. VII alin. (1) lit. a)`), `none` before the stored rates. An interim
    dividend regularized in the same or the next fiscal year keeps the rate of the year of its interim statements
    (`OUG nr. 156/2024 art. LXV alin. (5)`, `Legea nr. 141/2025 art. VII alin. (2)`). -/
private def dividendRateForApprovalFiscalYear (fiscalYearFirst : Day) (interimReportingFiscalYearStartYear : Option Nat) : Option Rat :=
  let lookup (day : Day) : Option Rat :=
    match Parameters.Profit.companyDividendTaxRateByFiscalYear.on day with
    | .inForce r _ => some ((r.num * 100 / r.den : Nat) : Rat)
    | _ => none
  let fyStartYear := (Core.dayToYmd fiscalYearFirst).1
  (lookup fiscalYearFirst).bind fun pct =>
  match interimReportingFiscalYearStartYear with
  | some iy =>
      if fyStartYear < (iy : Int) || (iy : Int) + 1 < fyStartYear then none
      else lookup (ymd iy 1 1)
  | none => some pct

/-- Evaluates `Art. 43(1)-(5)` aligned with `CitResidual.evalDividendWithholding`:
    - Dates the rate strictly from the **approval FY start year** (`approvalFiscalYearFirstDay`) or
      `interimReportingFiscalYearStartYear` (`Law 141/2025 Art. VII(1)(a),(2)`), NEVER from raw payment/close calendar year!
    - Enforces `eventKind`: year-end unpaid (`43(3)`) requires `referenceDay == approvalFiscalYearLastDay`;
      post-close payment (`paidDuringYearArt43_2` with `approvalFiscalYearLastDay < referenceDay`) checks
      `exemptAtApprovalFiscalYearCloseArt43_3` FIRST so non-exempt unpaid dividends lock in the approval-FY close
      liability (`closeDl` and approval-FY rate, NOT payment+1m / 2026 rate).
    - Strictly excludes private/voluntary pension funds (`43(5)`) from the `43(4)` corporate exemption.
    The payment day is covered; `evalArt43DomesticCorporateDividendWithholding` answers an earlier one. -/
private def art43Outcome (f : Art43DividendFacts) : Art43DividendResult :=
  let mkErr (st : Art43DividendStatus) (missing : List FactKey := []) : Art43DividendResult :=
    { status := st
    , applicableRatePct := none
    , dividendTaxDueLei := if st == .invalidInput then .notApplicable else .pendingEvidence
    , payerMustWithholdDeclareD100AndPay := if st == .invalidInput then .notApplicable else .pendingEvidence
    , declarationAndPaymentDeadline := if st == .invalidInput then .notApplicable else .pendingEvidence
    , exemptionArt43_4Applies := if st == .invalidInput then .notApplicable else .pendingEvidence
    , missingFacts := missing }
  let badPct : Bool := match f.holdingPct with | some p => decide (p < 0) || decide (100 < p) | none => false
  if f.grossDividendLei < 0 || badPct then
    mkErr .invalidInput
  else match f.approvalFiscalYearFirstDay, f.approvalFiscalYearLastDay with
  | none, _ | _, none =>
      let m : List FactKey :=
        (if f.approvalFiscalYearFirstDay.isNone then [.inputFact "f_approval_fiscal_year_first_date" []] else []) ++
        (if f.approvalFiscalYearLastDay.isNone then [.inputFact "f_approval_fiscal_year_last_date" []] else [])
      mkErr .needsEvidence m
  | some fyFirst, some fyLast =>
      let badApp : Bool :=
        match f.approvalDay with
        | some appD => decide (appD < fyFirst) || decide (fyLast < appD)
        | none => false
      let badRef : Bool :=
        match f.eventKind with
        | .distributedUnpaidAtFiscalYearEndArt43_3 => decide (f.referenceDay != fyLast)
        | .paidDuringYearArt43_2 =>
            decide (f.referenceDay < fyFirst) ||
            (match f.approvalDay with | some appD => decide (f.referenceDay < appD) | none => false)
      let rateOpt := dividendRateForApprovalFiscalYear fyFirst f.interimReportingFiscalYearStartYear
      if badApp || badRef || rateOpt.isNone then
        mkErr .invalidInput
      else match checkApprovalFiscalYearSpan fyFirst fyLast f.approvalFiscalYearTransitionKindArt16_5 with
      | .error errSt =>
          mkErr errSt (if errSt == .needsEvidence then [.inputFact "f_approval_fiscal_year_transition_kind_art16_5" []] else [])
      | .ok () =>
        let rate : Rat := rateOpt.getD 16
        let (closeY, closeM, _) := Core.dayToYmd fyLast
        let (closeDueY, closeDueM) := addMonthsYM closeY closeM 1
        let closeDl : Art41_46DateStatus := cpfTax25Deadline closeDueY closeDueM
        let (refY, refM, _) := Core.dayToYmd f.referenceDay
        let (payDueY, payDueM) := addMonthsYM refY refM 1
        let payDl : Art41_46DateStatus := cpfTax25Deadline payDueY payDueM
        let taxAmt : Rat := f.grossDividendLei * rate / 100
        let paidAfterClose : Bool :=
          f.eventKind == .paidDuringYearArt43_2 && decide (fyLast < f.referenceDay)
        let evalCorporateAt (dl : Art41_46DateStatus) : Art43DividendResult :=
          let hold10Ok : Option Bool := f.holdingPct.map (fun p => decide (10 ≤ p))
          let conds : List (Option Bool) :=
            [ hold10Ok
            , f.oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i
            , f.recipientQualifyingRoLegalFormArt43_4_a_ii
            , f.recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii
            , f.payerQualifyingRoLegalFormArt43_4_b_i
            , f.payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii ]
          if conds.any (· == some false) then
            { status := .taxableWithholdingDeclarationAndPaymentDue
            , applicableRatePct := some rate
            , dividendTaxDueLei := .determined taxAmt
            , payerMustWithholdDeclareD100AndPay := .yes
            , declarationAndPaymentDeadline := dl
            , exemptionArt43_4Applies := .no }
          else if conds.any (· == none) then
            let m : List FactKey :=
              (if f.holdingPct.isNone then [.inputFact "f_holding_pct" []] else []) ++
              (if f.oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i.isNone then
                [.inputFact "f_one_full_year_holding_completed_at_reference_day_art43_4_a_i" []] else []) ++
              (if f.recipientQualifyingRoLegalFormArt43_4_a_ii.isNone then
                [.inputFact "f_recipient_qualifying_ro_legal_form_art43_4_a_ii" []] else []) ++
              (if f.recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii.isNone then
                [.inputFact "f_recipient_pays_cit_without_option_or_exemption_art43_4_a_iii" []] else []) ++
              (if f.payerQualifyingRoLegalFormArt43_4_b_i.isNone then
                [.inputFact "f_payer_qualifying_ro_legal_form_art43_4_b_i" []] else []) ++
              (if f.payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii.isNone then
                [.inputFact "f_payer_pays_cit_without_option_or_exemption_art43_4_b_ii" []] else [])
            { status := .needsEvidence
            , applicableRatePct := some rate
            , dividendTaxDueLei := .pendingEvidence
            , payerMustWithholdDeclareD100AndPay := .pendingEvidence
            , declarationAndPaymentDeadline := dl
            , exemptionArt43_4Applies := .pendingEvidence
            , missingFacts := m }
          else
            { status := .exemptUnderArt43_4OrDeferredUnderArt43_3
            , applicableRatePct := some 0
            , dividendTaxDueLei := .determined 0
            , payerMustWithholdDeclareD100AndPay := .no
            , declarationAndPaymentDeadline := .notApplicable
            , exemptionArt43_4Applies := .yes }
        match f.recipientKind with
        | .privateOrVoluntaryPensionFundArt43_5 =>
            -- Art. 43(5): pension funds NEVER qualify for Art. 43(4); if unpaid at close (or paid after close), closeDl governs!
            let dl := if f.eventKind == .distributedUnpaidAtFiscalYearEndArt43_3 || paidAfterClose then closeDl else payDl
            { status := .taxableWithholdingDeclarationAndPaymentDue
            , applicableRatePct := some rate
            , dividendTaxDueLei := .determined taxAmt
            , payerMustWithholdDeclareD100AndPay := .yes
            , declarationAndPaymentDeadline := dl
            , exemptionArt43_4Applies := .no }
        | .romanianLegalPersonArt43_1 =>
            if f.eventKind == .distributedUnpaidAtFiscalYearEndArt43_3 then
              evalCorporateAt closeDl
            else if !paidAfterClose then
              evalCorporateAt payDl
            else
              -- Paid AFTER approval FY close: test unpaid year-end Art. 43(3) exemption at close FIRST!
              match f.exemptAtApprovalFiscalYearCloseArt43_3 with
              | none =>
                  { status := .needsEvidence
                  , applicableRatePct := some rate
                  , dividendTaxDueLei := .pendingEvidence
                  , payerMustWithholdDeclareD100AndPay := .pendingEvidence
                  , declarationAndPaymentDeadline := .pendingEvidence
                  , exemptionArt43_4Applies := .pendingEvidence
                  , missingFacts := [.inputFact "f_exempt_at_approval_fiscal_year_close_art43_3" []] }
              | some false =>
                  -- Unpaid year-end liability ALREADY matured at closeDl at approval-FY rate!
                  { status := .taxableWithholdingDeclarationAndPaymentDue
                  , applicableRatePct := some rate
                  , dividendTaxDueLei := .determined taxAmt
                  , payerMustWithholdDeclareD100AndPay := .yes
                  , declarationAndPaymentDeadline := closeDl
                  , exemptionArt43_4Applies := .no }
              | some true =>
                  -- Deferred at close under Art. 43(3) sentence 2 -> evaluate Art. 43(4) at payment date (payDl)!
                  evalCorporateAt payDl

/-!
## 7. Exempt-Period Net Losses (Art. 44 + Art. 31) & Credit Institution IFRS Transition (Art. 46)
-/

inductive Art44_46OperationKind where
  | exemptPeriodLossAndArt31RecoveryArt44
  | bankIfrsTransitionBalanceArt46
deriving DecidableEq, Repr

inductive Art44_46Status where
  | computed
  | lossWindowExpiredUnderArt31
  | creditBalanceReserveTaxedArt26_5
  | debitBalanceThreeYearExpenseTranches
  | zeroNetBalance
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art44_46Facts where
  operationKind : Art44_46OperationKind
  -- Art. 44
  exemptPeriodTotalLossesLei : Option Rat
  exemptPeriodTotalProfitsLei : Option Rat
  lossOriginYear : Option Nat
  recoveryYear : Option Nat
  futureTaxableProfitLei : Option Rat
  alreadyRecoveredFromThisExemptLossPriorYearsLei : Option Rat := none
  alreadyUsedOf70PctCapThisYearByEarlierVintagesLei : Option Rat := none
  -- Art. 46
  bnrReg3_2009SpecificProvisionsDec31_2011Lei : Option Rat
  ifrsImpairmentAdjustmentsJan1_2012Lei : Option Rat
deriving DecidableEq, Repr

structure Art44_46Result where
  status : Art44_46Status
  netLossOrTransitionBalanceLei : Art41_46AmountStatus
  recoverableThisYearOrAnnualTrancheLei : Art41_46AmountStatus
  remainingExemptLossAfterThisYearLei : Art41_46AmountStatus
  remainingArt31RecoveryYears : Option Nat
  treatedAsArt26_5ReserveArt46 : Art41_46BoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkArt44_46Err (st : Art44_46Status) (missing : List FactKey := []) : Art44_46Result :=
  { status := st
  , netLossOrTransitionBalanceLei := if st == .invalidInput then .notApplicable else .pendingEvidence
  , recoverableThisYearOrAnnualTrancheLei := if st == .invalidInput then .notApplicable else .pendingEvidence
  , remainingExemptLossAfterThisYearLei := if st == .invalidInput then .notApplicable else .pendingEvidence
  , remainingArt31RecoveryYears := none
  , treatedAsArt26_5ReserveArt46 := .notApplicable
  , missingFacts := missing }


/-- `Art. 43(1)-(5)`: a dividend whose tax falls due before the first stored rate of `companyDividendTaxRate` is
    before coverage, whatever the other facts say. The tax falls due on the payment day, or, for a dividend not paid
    by the end of the approval fiscal year and not exempt then, on that last day, whatever the later payment day
    (`Art. 43(3)`: "nu au fost plătite până la sfârșitul anului în care s-a aprobat distribuirea acestora"); a
    pension fund is never exempt (`Art. 43(5)`). A later payment from a fiscal year that began earlier is covered,
    as long as the rate of that fiscal year is stored: an approval fiscal year that starts before the first step of
    `companyDividendTaxRateByFiscalYear` is before coverage from that step. Every other case is `art43Outcome`. -/
def evalArt43DomesticCorporateDividendWithholding (f : Art43DividendFacts) : Verdict Art43DividendResult :=
  let coveredFrom := Parameters.Companies.companyDividendTaxRate.earliest.first
  let rateFrom := Parameters.Profit.companyDividendTaxRateByFiscalYear.earliest.first
  let dueAtYearEnd : Bool :=
    f.recipientKind == .privateOrVoluntaryPensionFundArt43_5 || f.exemptAtApprovalFiscalYearCloseArt43_3 == some false
  let taxDay : Day :=
    match f.eventKind, f.approvalFiscalYearLastDay with
    | .paidDuringYearArt43_2, some fyLast => if fyLast < f.referenceDay && dueAtYearEnd then fyLast else f.referenceDay
    | _, _ => f.referenceDay
  if taxDay < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else if f.approvalFiscalYearFirstDay.any (· < rateFrom) then .blocked (.beforeCoverage rateFrom)
  else .value (art43Outcome f)

/-- Evaluates `Art. 44` (net exempt-period fiscal loss + subsequent `Art. 31(1),(7),(8)` recovery tracking
    BOTH prior-year recovery of this exempt loss AND shared-cap consumption by earlier vintages in a covered
    recovery year, rejecting `lossOriginYear < 2016`) and `Art. 46`
    (credit institutions' 31 Dec 2011 BNR Reg. 3/2009 vs 1 Jan 2012 IFRS retained-earnings difference). -/
private def art44_46Outcome (f : Art44_46Facts) : Art44_46Result :=
  let badNeg : Bool :=
    (match f.exemptPeriodTotalLossesLei with | some v => decide (v < 0) | none => false) ||
    (match f.exemptPeriodTotalProfitsLei with | some v => decide (v < 0) | none => false) ||
    (match f.futureTaxableProfitLei with | some v => decide (v < 0) | none => false) ||
    (match f.alreadyRecoveredFromThisExemptLossPriorYearsLei with | some v => decide (v < 0) | none => false) ||
    (match f.alreadyUsedOf70PctCapThisYearByEarlierVintagesLei with | some v => decide (v < 0) | none => false) ||
    (match f.bnrReg3_2009SpecificProvisionsDec31_2011Lei with | some v => decide (v < 0) | none => false) ||
    (match f.ifrsImpairmentAdjustmentsJan1_2012Lei with | some v => decide (v < 0) | none => false)
  if badNeg then
    mkArt44_46Err .invalidInput
  else match f.operationKind with
  | .exemptPeriodLossAndArt31RecoveryArt44 =>
      -- F7 (First70 / FirstBan / ZeroBadOriginOnly / ZeroPriorOnly / NoCapHistorical):
      -- 1. Validate ALL supplied dates & balances BEFORE any zeroNetBalance shortcut or missing-evidence branch!
      let badOrig : Bool :=
        match f.lossOriginYear with | some origYr => origYr < 2016 | none => false
      let badRecOrder : Bool :=
        match f.lossOriginYear, f.recoveryYear with
        | some origYr, some recYr => recYr ≤ origYr
        | _, _ => false
      let badFirstYrPrior : Bool :=
        match f.lossOriginYear, f.recoveryYear, f.alreadyRecoveredFromThisExemptLossPriorYearsLei with
        | some origYr, some recYr, some priorRec => recYr == origYr + 1 && decide (0 < priorRec)
        | _, _, _ => false
      if badOrig || badRecOrder || badFirstYrPrior then
        mkArt44_46Err .invalidInput
      else match f.exemptPeriodTotalLossesLei, f.exemptPeriodTotalProfitsLei with
      | some totL, some totP =>
          let netLoss := RatUtil.clampNonneg (totL - totP)
          let badPriorOverNet : Bool :=
            match f.alreadyRecoveredFromThisExemptLossPriorYearsLei with
            | some priorRec => decide (netLoss < priorRec)
            | none => false
          if badPriorOverNet then
            mkArt44_46Err .invalidInput
          else if decide (netLoss == 0) then
            { status := .zeroNetBalance
            , netLossOrTransitionBalanceLei := .determined 0
            , recoverableThisYearOrAnnualTrancheLei := .determined 0
            , remainingExemptLossAfterThisYearLei := .determined 0
            , remainingArt31RecoveryYears := some 0
            , treatedAsArt26_5ReserveArt46 := .notApplicable }
          else
            match f.lossOriginYear, f.recoveryYear with
            | some origYr, some recYr =>
                -- Art. 31(1),(7): a loss past its horizon recovers nothing, whatever the profit or the cap use.
                let maxSpan : Nat := if origYr < 2024 then 7 else 5 -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 15 (Art. 31(1),(7))
                let elapsed : Nat := recYr - origYr
                if elapsed > maxSpan then
                  { status := .lossWindowExpiredUnderArt31
                  , netLossOrTransitionBalanceLei := .determined netLoss
                  , recoverableThisYearOrAnnualTrancheLei := .determined 0
                  , remainingExemptLossAfterThisYearLei := .determined 0
                  , remainingArt31RecoveryYears := some 0
                  , treatedAsArt26_5ReserveArt46 := .notApplicable }
                else
                match f.futureTaxableProfitLei,
                           f.alreadyRecoveredFromThisExemptLossPriorYearsLei,
                           f.alreadyUsedOf70PctCapThisYearByEarlierVintagesLei with
                | some futProf, some priorRec, some capUsed =>
                    let cap70 : Rat := futProf * (70 : Rat) / 100
                    if decide (cap70 < capUsed) then
                      mkArt44_46Err .invalidInput
                    else
                      let availLoss : Rat := RatUtil.clampNonneg (netLoss - priorRec)
                      let remCap : Rat := RatUtil.clampNonneg (cap70 - capUsed)
                      let recAmt : Rat := if availLoss ≤ remCap then availLoss else remCap
                      let remAfter : Rat := RatUtil.clampNonneg (availLoss - recAmt)
                      { status := .computed
                      , netLossOrTransitionBalanceLei := .determined netLoss
                      , recoverableThisYearOrAnnualTrancheLei := .determined recAmt
                      , remainingExemptLossAfterThisYearLei := .determined remAfter
                      , remainingArt31RecoveryYears := some (maxSpan - elapsed)
                      , treatedAsArt26_5ReserveArt46 := .notApplicable }
                | _, _, _ =>
                    let m : List FactKey :=
                      (if f.futureTaxableProfitLei.isNone then [.inputFact "f_future_taxable_profit_lei" []] else []) ++
                      (if f.alreadyRecoveredFromThisExemptLossPriorYearsLei.isNone then
                        [.inputFact "f_already_recovered_from_this_exempt_loss_prior_years_lei" []] else []) ++
                      (if f.alreadyUsedOf70PctCapThisYearByEarlierVintagesLei.isNone then
                        [.inputFact "f_already_used_of70_pct_cap_this_year_by_earlier_vintages_lei" []] else [])
                    { status := .needsEvidence
                    , netLossOrTransitionBalanceLei := .determined netLoss
                    , recoverableThisYearOrAnnualTrancheLei := .pendingEvidence
                    , remainingExemptLossAfterThisYearLei := .pendingEvidence
                    , remainingArt31RecoveryYears := none
                    , treatedAsArt26_5ReserveArt46 := .notApplicable
                    , missingFacts := m }
            | _, _ =>
                let m : List FactKey :=
                  (if f.lossOriginYear.isNone then [.inputFact "f_loss_origin_year" []] else []) ++
                  (if f.recoveryYear.isNone then [.inputFact "f_recovery_year" []] else [])
                { status := .needsEvidence
                , netLossOrTransitionBalanceLei := .determined netLoss
                , recoverableThisYearOrAnnualTrancheLei := .pendingEvidence
                , remainingExemptLossAfterThisYearLei := .pendingEvidence
                , remainingArt31RecoveryYears := none
                , treatedAsArt26_5ReserveArt46 := .notApplicable
                , missingFacts := m }
      | _, _ =>
          let m : List FactKey :=
            (if f.exemptPeriodTotalLossesLei.isNone then [.inputFact "f_exempt_period_total_losses_lei" []] else []) ++
            (if f.exemptPeriodTotalProfitsLei.isNone then [.inputFact "f_exempt_period_total_profits_lei" []] else [])
          mkArt44_46Err .needsEvidence m
  | .bankIfrsTransitionBalanceArt46 =>
      match f.bnrReg3_2009SpecificProvisionsDec31_2011Lei, f.ifrsImpairmentAdjustmentsJan1_2012Lei with
      | some bnrProv, some ifrsAdj =>
          if decide (ifrsAdj < bnrProv) then
            -- Credit balance (sold creditor): treated as reserves taxed under Art. 26(5)
            { status := .creditBalanceReserveTaxedArt26_5
            , netLossOrTransitionBalanceLei := .determined (bnrProv - ifrsAdj)
            , recoverableThisYearOrAnnualTrancheLei := .notApplicable
            , remainingExemptLossAfterThisYearLei := .notApplicable
            , remainingArt31RecoveryYears := none
            , treatedAsArt26_5ReserveArt46 := .yes }
          else if decide (bnrProv < ifrsAdj) then
            -- Debit balance (sold debitor): expense-like items in 3 equal annual tranches
            let deb := ifrsAdj - bnrProv
            { status := .debitBalanceThreeYearExpenseTranches
            , netLossOrTransitionBalanceLei := .determined deb
            , recoverableThisYearOrAnnualTrancheLei := .determined (deb / 3)
            , remainingExemptLossAfterThisYearLei := .notApplicable
            , remainingArt31RecoveryYears := some 3
            , treatedAsArt26_5ReserveArt46 := .no }
          else
            { status := .zeroNetBalance
            , netLossOrTransitionBalanceLei := .determined 0
            , recoverableThisYearOrAnnualTrancheLei := .determined 0
            , remainingExemptLossAfterThisYearLei := .notApplicable
            , remainingArt31RecoveryYears := none
            , treatedAsArt26_5ReserveArt46 := .no }
      | _, _ =>
          let m : List FactKey :=
            (if f.bnrReg3_2009SpecificProvisionsDec31_2011Lei.isNone then
              [.inputFact "f_bnr_reg3_2009_specific_provisions_dec31_2011_lei" []] else []) ++
            (if f.ifrsImpairmentAdjustmentsJan1_2012Lei.isNone then
              [.inputFact "f_ifrs_impairment_adjustments_jan1_2012_lei" []] else [])
          mkArt44_46Err .needsEvidence m

/-- First recovery year whose `Art. 31` wording the corpus holds. -/
def art44FirstCoveredRecoveryYear : Nat := 2025

/-- `Art. 44`: a recovery year before `art44FirstCoveredRecoveryYear` is before coverage, whatever the other
    facts say. Every other case, and every `Art. 46` case, is `art44_46Outcome`. -/
def evalArt44ExemptLossAndArt46BankIfrs (f : Art44_46Facts) : Verdict Art44_46Result :=
  match f.operationKind, f.recoveryYear with
  | .exemptPeriodLossAndArt31RecoveryArt44, some y =>
      if y < art44FirstCoveredRecoveryYear then
        .blocked (.beforeCoverage (ymd art44FirstCoveredRecoveryYear 1 1))
      else .value (art44_46Outcome f)
  | _, _ => .value (art44_46Outcome f)

/-!
## 8. Universal Kernel-Checked Proofs & Concrete Regressions
-/

/-- Art. 43(5): for a paid (`paidDuringYearArt43_2`), non-interim (`interimReportingFiscalYearStartYear = none`)
    dividend with no explicit `approvalDay` in a valid `<= 12`-month approval FY starting `≥ 2026`
    (and any valid holding percentage), private and voluntary pension funds NEVER qualify for the Art. 43(4)
    corporate dividend exemption and ALWAYS trigger withholding, declaration, and payment at 16%. -/
theorem art43_5_pension_funds_never_exempt
    (f : Art43DividendFacts) (fyFirst fyLast : Day)
    (hRec : f.recipientKind = .privateOrVoluntaryPensionFundArt43_5)
    (hGross : ¬ (f.grossDividendLei < 0))
    (hPctOk : match f.holdingPct with | some p => ¬ (p < 0) ∧ ¬ (100 < p) | none => True)
    (hFirst : f.approvalFiscalYearFirstDay = some fyFirst)
    (hLast : f.approvalFiscalYearLastDay = some fyLast)
    (hSpan : validApprovalFiscalYearSpan fyFirst fyLast = true)
    (hNoTrans : f.approvalFiscalYearTransitionKindArt16_5 = none)
    (hNoApp : f.approvalDay = none)
    (hNoInt : f.interimReportingFiscalYearStartYear = none)
    (hEv : f.eventKind = .paidDuringYearArt43_2)
    (hRefGe : ¬ (f.referenceDay < fyFirst))
    (hYr : ymd 2026 1 1 ≤ fyFirst) :
    let r := art43Outcome f
    r.exemptionArt43_4Applies = .no ∧
    r.payerMustWithholdDeclareD100AndPay = .yes ∧
    r.applicableRatePct = some 16 := by
  have hBadPct : (match f.holdingPct with | some p => decide (p < 0) || decide (100 < p) | none => false) = false := by
    cases hP : f.holdingPct with
    | none => rfl
    | some p =>
        rw [hP] at hPctOk
        simp [hPctOk.1, hPctOk.2]
  have hRate : dividendRateForApprovalFiscalYear fyFirst none = some 16 := by
    have h25 : ymd 2025 1 1 ≤ fyFirst := Int.le_trans (Int.le_of_lt (ymd_jan1_lt (by omega))) hYr
    have h23 : ¬ fyFirst < ymd 2023 1 1 :=
      Int.not_lt.mpr (Int.le_trans (Int.le_of_lt (ymd_jan1_lt (by omega))) h25)
    simp [dividendRateForApprovalFiscalYear, Schedule.on, Schedule.stepOn,
      Parameters.Profit.companyDividendTaxRateByFiscalYear, h23, h25, hYr]
  simp [art43Outcome, checkApprovalFiscalYearSpan, hRec, hGross, hBadPct,
    hFirst, hLast, hSpan, hNoTrans, hNoApp, hNoInt, hEv, hRefGe, hRate]

/-- Art. 42(5): Art. 40^3 exit tax is NEVER included in the annual D101 return (valid continuing calendar period). -/
theorem art42_5_exit_tax_never_in_annual_d101
    (f : Art42DeclarationRedirectionFacts)
    (hChk : f.checkKind = .exitTaxD101ExclusionArt42_5)
    (hPer : f.periodKind = .calendarYearContinuingArt42_1)
    (hNoEnd : f.fiscalYearEndDay = none)
    (hNoLiq : f.liquidationFsFilingDayArt41_16 = none)
    (hNoNoLiq : f.dissolutionNoLiqPeriodEndDayArt41_17 = none)
    (h1 : f.art25_4_iMaxAllowanceLei = none)
    (h2 : f.carriedForwardSponsorshipUsedLei = none)
    (h3 : f.alreadyDeductedSponsorshipLei = none)
    (h4 : f.priorD177RedirectedSameYearLei = none)
    (h5 : f.originalCitDueLei = none)
    (h6 : f.rectifiedCitDueLei = none)
    (h7 : f.redirectedAmountLei = none)
    (h8 : f.postRectificationMaxAllowanceLei = none) :
    (art42Outcome f).exitTaxIncludedInAnnualD101Art42_5 = .no := by
  simp [art42Outcome, art42D101Deadline, hChk, hPer, hNoEnd,
    hNoLiq, hNoNoLiq, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Art. 41(14)(a): when a Romanian company absorbs foreign companies only, its advance-payment base
    equals its own prior-year CIT regardless of any foreign transferor CIT (foreign transferors excluded). -/
theorem art41_14_a_foreign_transferor_cit_excluded
    (absCit forCit : Rat) (q : Nat)
    (hAbs : ¬ (absCit < 0)) (hFor : ¬ (forCit < 0))
    (hQ1 : ¬ (q < 1)) (hQ4 : ¬ (q > 4)) :
    let r := art41ReorganizationOutcome {
      reorganizationKind := .crossBorderRoAbsorbsForeignOnlyArt41_14_a
      effectiveQuarter := some q
      recipientOrAbsorbingPriorYearCitLei := some absCit
      romanianTransferorsPriorYearCitLei := none
      foreignTransferorsPriorYearCitLei := some forCit
      allRelevantRoTransferorsHadPriorLoss := none
      transferredAssetLiabilitySharePct := none
      transferorContinuesToExistArt41_13_b := none
      cpiIndexAdjustmentPct := none
    }
    r.adjustedPriorYearBaseLei = .determined absCit ∧
    r.foreignTransferorCitExcludedArt41_14 = .yes := by
  simp [art41ReorganizationOutcome, hAbs, hFor, hQ1, hQ4]

/-- Concrete kernel-checked regressions across all 5 evaluators + all 7 review findings. -/
theorem art41_46_concrete_checks :
    -- 1. Art. 41(8)+(9)+(11): eligible ordinary elector, 2026 Q4 advance (500k - 100k + 40k) * 1.05 / 4 = 115,500; Q4 due 2026-12-21
    let advQ4 := art41SettlementOutcome {
      checkKind := .indexedAdvancesIfrsExemptAndStubArt41_8_9_11_15
      taxYear := 2026
      taxpayerCategory := some .ordinaryCompany
      electedAnnualSystem := some true
      inSecondMandatoryAnnualYearArt41_3 := some false
      inLiquidationExclusionWindow := some false
      newlyFormedCurrentYearHg41_1 := some false
      priorYearNewlyFormedNonReorganizationArt41_6_a := some false
      priorYearLossOrZeroCitArt41_6_b := some false
      priorYearExemptNowTaxableArt41_11 := some true
      priorYearInactiveOrRegisteredNoActivityArt41_6_c := some false
      priorYearMicroEnterpriseArt41_6_d := some false
      agriculturalRevenuesLei := none, totalRevenuesLei := none
      quarterNumber := some 4
      priorYearD101CitLei := some 500000
      ifrsArt21ImpactLeiArt41_9 := some 100000
      expiredExemptCitLeiArt41_11 := some 40000
      cpiIndexAdjustmentPct := some 5
      firstModifiedFiscalYearStartMonth := none
      annualCitDueLei := none, quarterlyPaymentsMadeLei := none
      dissolutionWithLiquidationFsFilingDayArt41_16 := none
      dissolutionWithoutLiquidationPeriodEndDayArt41_17 := none
      quarterlyExitTaxItemsLei := []
      isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 := none
      runsRatifiedEuOrIntlLoanProjectArt41_19 := none
      projectCompletionFiscalYearArt41_19 := none
    }
    -- 2. Finding 1: Unpaid20260630 (Jul 2025-Jun 2026 FY) -> 10,000 due 2026-07-27; Paid20260220 (approved Dec 2025, not exempt at close) -> 10,000 due 2026-01-26!
    let unpaid20260630 := art43Outcome {
      recipientKind := .romanianLegalPersonArt43_1
      eventKind := .distributedUnpaidAtFiscalYearEndArt43_3
      grossDividendLei := 100000
      referenceDay := ymd 2026 6 30
      approvalDay := some (ymd 2026 2 15)
      approvalFiscalYearFirstDay := some (ymd 2025 7 1)
      approvalFiscalYearLastDay := some (ymd 2026 6 30)
      holdingPct := some 9
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none
      payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none
    }
    let paid20260220 := art43Outcome {
      recipientKind := .romanianLegalPersonArt43_1
      eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000
      referenceDay := ymd 2026 2 20
      approvalDay := some (ymd 2025 12 10)
      approvalFiscalYearFirstDay := some (ymd 2025 1 1)
      approvalFiscalYearLastDay := some (ymd 2025 12 31)
      exemptAtApprovalFiscalYearCloseArt43_3 := some false
      holdingPct := some 9
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none
      payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none
    }
    -- 3. Finding 2 & 3 & 4 & 5: Elect7 -> 2026-08-03; Advance7Q2 -> 2027-01-25; Advance7Q4 -> 2027-06-25;
    --    Q1 2026 profit 90,000 -> 14,400; AdvBank4 -> 0 due 2027-06-25; Bank25 -> 2026-03-25; MergeQ1 -> base 140k, qAdv notApplicable!
    let elect7 := art41SettlementOutcome {
      checkKind := .systemAndTriggersArt41_1To6, taxYear := 2026
      taxpayerCategory := some .ordinaryCompany, electedAnnualSystem := some true
      inSecondMandatoryAnnualYearArt41_3 := some false, inLiquidationExclusionWindow := some false
      newlyFormedCurrentYearHg41_1 := some false
      priorYearNewlyFormedNonReorganizationArt41_6_a := some false, priorYearLossOrZeroCitArt41_6_b := some false
      priorYearExemptNowTaxableArt41_11 := some false, priorYearInactiveOrRegisteredNoActivityArt41_6_c := some false
      priorYearMicroEnterpriseArt41_6_d := some false, agriculturalRevenuesLei := none, totalRevenuesLei := none
      quarterNumber := none, priorYearD101CitLei := none, ifrsArt21ImpactLeiArt41_9 := none
      expiredExemptCitLeiArt41_11 := none, cpiIndexAdjustmentPct := none
      firstModifiedFiscalYearStartMonth := some 7, annualCitDueLei := none, quarterlyPaymentsMadeLei := none
      dissolutionWithLiquidationFsFilingDayArt41_16 := none, dissolutionWithoutLiquidationPeriodEndDayArt41_17 := none
      quarterlyExitTaxItemsLei := [], isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 := none
      runsRatifiedEuOrIntlLoanProjectArt41_19 := none, projectCompletionFiscalYearArt41_19 := none
    }
    let adv7Q2 := art41SettlementOutcome {
      checkKind := .indexedAdvancesIfrsExemptAndStubArt41_8_9_11_15, taxYear := 2026
      taxpayerCategory := some .ordinaryCompany, electedAnnualSystem := some true
      inSecondMandatoryAnnualYearArt41_3 := some false, inLiquidationExclusionWindow := some false
      newlyFormedCurrentYearHg41_1 := some false
      priorYearNewlyFormedNonReorganizationArt41_6_a := some false, priorYearLossOrZeroCitArt41_6_b := some false
      priorYearExemptNowTaxableArt41_11 := some false, priorYearInactiveOrRegisteredNoActivityArt41_6_c := some false
      priorYearMicroEnterpriseArt41_6_d := some false, agriculturalRevenuesLei := none, totalRevenuesLei := none
      quarterNumber := some 2, priorYearD101CitLei := some 400000, ifrsArt21ImpactLeiArt41_9 := some (-100)
      expiredExemptCitLeiArt41_11 := some 40000, cpiIndexAdjustmentPct := some 5
      firstModifiedFiscalYearStartMonth := some 7, annualCitDueLei := none, quarterlyPaymentsMadeLei := none
      dissolutionWithLiquidationFsFilingDayArt41_16 := none, dissolutionWithoutLiquidationPeriodEndDayArt41_17 := none
      quarterlyExitTaxItemsLei := [], isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 := none
      runsRatifiedEuOrIntlLoanProjectArt41_19 := none, projectCompletionFiscalYearArt41_19 := none
    }
    let adv7Q4 := art41SettlementOutcome {
      checkKind := .indexedAdvancesIfrsExemptAndStubArt41_8_9_11_15, taxYear := 2026
      taxpayerCategory := some .ordinaryCompany, electedAnnualSystem := some true
      inSecondMandatoryAnnualYearArt41_3 := some false, inLiquidationExclusionWindow := some false
      newlyFormedCurrentYearHg41_1 := some false
      priorYearNewlyFormedNonReorganizationArt41_6_a := some false, priorYearLossOrZeroCitArt41_6_b := some false
      priorYearExemptNowTaxableArt41_11 := some false, priorYearInactiveOrRegisteredNoActivityArt41_6_c := some false
      priorYearMicroEnterpriseArt41_6_d := some false, agriculturalRevenuesLei := none, totalRevenuesLei := none
      quarterNumber := some 4, priorYearD101CitLei := some 400000, ifrsArt21ImpactLeiArt41_9 := none
      expiredExemptCitLeiArt41_11 := none, cpiIndexAdjustmentPct := some 5
      firstModifiedFiscalYearStartMonth := some 7, annualCitDueLei := none, quarterlyPaymentsMadeLei := none
      dissolutionWithLiquidationFsFilingDayArt41_16 := none, dissolutionWithoutLiquidationPeriodEndDayArt41_17 := none
      quarterlyExitTaxItemsLei := [], isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 := none
      runsRatifiedEuOrIntlLoanProjectArt41_19 := none, projectCompletionFiscalYearArt41_19 := none
    }
    let advQ1Profit := art41SettlementOutcome {
      checkKind := .indexedAdvancesIfrsExemptAndStubArt41_8_9_11_15, taxYear := 2026
      taxpayerCategory := some .ordinaryCompany, electedAnnualSystem := some true
      inSecondMandatoryAnnualYearArt41_3 := some false, inLiquidationExclusionWindow := some false
      newlyFormedCurrentYearHg41_1 := some false
      priorYearNewlyFormedNonReorganizationArt41_6_a := some false, priorYearLossOrZeroCitArt41_6_b := some false
      priorYearExemptNowTaxableArt41_11 := some false, priorYearInactiveOrRegisteredNoActivityArt41_6_c := some false
      priorYearMicroEnterpriseArt41_6_d := some false, agriculturalRevenuesLei := none, totalRevenuesLei := none
      quarterNumber := some 1, priorYearD101CitLei := some 400000, periodAccountingProfitLei := some 90000
      ifrsArt21ImpactLeiArt41_9 := none, expiredExemptCitLeiArt41_11 := none, cpiIndexAdjustmentPct := some 5
      firstModifiedFiscalYearStartMonth := none, annualCitDueLei := none, quarterlyPaymentsMadeLei := none
      dissolutionWithLiquidationFsFilingDayArt41_16 := none, dissolutionWithoutLiquidationPeriodEndDayArt41_17 := none
      quarterlyExitTaxItemsLei := [], isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 := none
      runsRatifiedEuOrIntlLoanProjectArt41_19 := none, projectCompletionFiscalYearArt41_19 := none
    }
    let advBank4 := art41SettlementOutcome {
      checkKind := .indexedAdvancesIfrsExemptAndStubArt41_8_9_11_15, taxYear := 2025
      taxpayerCategory := some .creditInstitutionArt41_4, electedAnnualSystem := none
      inSecondMandatoryAnnualYearArt41_3 := none, inLiquidationExclusionWindow := some false
      priorYearNewlyFormedNonReorganizationArt41_6_a := some false, priorYearLossOrZeroCitArt41_6_b := some true
      priorYearExemptNowTaxableArt41_11 := none, priorYearInactiveOrRegisteredNoActivityArt41_6_c := none
      priorYearMicroEnterpriseArt41_6_d := some false, agriculturalRevenuesLei := none, totalRevenuesLei := none
      quarterNumber := some 4, priorYearD101CitLei := some 0, ifrsArt21ImpactLeiArt41_9 := none
      expiredExemptCitLeiArt41_11 := none, cpiIndexAdjustmentPct := none, firstModifiedFiscalYearStartMonth := none
      annualCitDueLei := none, quarterlyPaymentsMadeLei := none
      dissolutionWithLiquidationFsFilingDayArt41_16 := none, dissolutionWithoutLiquidationPeriodEndDayArt41_17 := none
      quarterlyExitTaxItemsLei := [], isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 := none
      runsRatifiedEuOrIntlLoanProjectArt41_19 := none, projectCompletionFiscalYearArt41_19 := none
    }
    let mergeQ1 := art41ReorganizationOutcome {
      reorganizationKind := .domesticMergerAbsorptionArt41_12_a, effectiveQuarter := some 1
      recipientOrAbsorbingPriorYearCitLei := some 100000, romanianTransferorsPriorYearCitLei := some 40000
      foreignTransferorsPriorYearCitLei := none, allRelevantRoTransferorsHadPriorLoss := none
      transferredAssetLiabilitySharePct := none, transferorContinuesToExistArt41_13_b := none
      cpiIndexAdjustmentPct := some 5
    }
    -- 4. Finding 6: D177Prior (50k - 10k - 15k = 25k ceiling, 20k already redirected -> 5k remaining!)
    let d177Prior := art42Outcome {
      checkKind := .sponsorshipRedirectionArt42_4, periodKind := .calendarYearContinuingArt42_1
      fiscalYearEndDay := some (ymd 2026 12 31)
      liquidationFsFilingDayArt41_16 := none, dissolutionNoLiqPeriodEndDayArt41_17 := none
      incurredArt25_4_tOrSponsorshipOrPatronage := none, appliedArt25_4_iDeduction := none
      art25_4_iMaxAllowanceLei := some 50000, carriedForwardSponsorshipUsedLei := some 10000
      alreadyDeductedSponsorshipLei := some 15000, priorD177RedirectedSameYearLei := some 20000
      isMemberOfCitFiscalGroup := some false, isResponsibleEntityOfFiscalGroup := none
      beneficiaryIsNonProfitOrCultUnit := some true, beneficiaryInAnafRegistryAtPaymentDateArt25_4_1 := some true
      originalCitDueLei := none, rectifiedCitDueLei := none, redirectedAmountLei := none, postRectificationMaxAllowanceLei := none
    }
    -- 5. Finding 7: Year-2 loss reuse (100 net - 70 prior = 30 remaining); shared cap (70 - 60 = 10); Loss2022X2023 gated!
    let lossYr2 := art44_46Outcome {
      operationKind := .exemptPeriodLossAndArt31RecoveryArt44
      exemptPeriodTotalLossesLei := some 150, exemptPeriodTotalProfitsLei := some 50
      lossOriginYear := some 2024, recoveryYear := some 2026, futureTaxableProfitLei := some 100
      alreadyRecoveredFromThisExemptLossPriorYearsLei := some 70
      alreadyUsedOf70PctCapThisYearByEarlierVintagesLei := some 0
      bnrReg3_2009SpecificProvisionsDec31_2011Lei := none, ifrsImpairmentAdjustmentsJan1_2012Lei := none
    }
    let lossCapShare := art44_46Outcome {
      operationKind := .exemptPeriodLossAndArt31RecoveryArt44
      exemptPeriodTotalLossesLei := some 150, exemptPeriodTotalProfitsLei := some 50
      lossOriginYear := some 2024, recoveryYear := some 2026, futureTaxableProfitLei := some 100
      alreadyRecoveredFromThisExemptLossPriorYearsLei := some 0
      alreadyUsedOf70PctCapThisYearByEarlierVintagesLei := some 60
      bnrReg3_2009SpecificProvisionsDec31_2011Lei := none, ifrsImpairmentAdjustmentsJan1_2012Lei := none
    }
    let loss2023 := evalArt44ExemptLossAndArt46BankIfrs {
      operationKind := .exemptPeriodLossAndArt31RecoveryArt44
      exemptPeriodTotalLossesLei := some 150, exemptPeriodTotalProfitsLei := some 50
      lossOriginYear := some 2022, recoveryYear := some 2023, futureTaxableProfitLei := some 100
      alreadyRecoveredFromThisExemptLossPriorYearsLei := some 0
      alreadyUsedOf70PctCapThisYearByEarlierVintagesLei := some 0
      bnrReg3_2009SpecificProvisionsDec31_2011Lei := none, ifrsImpairmentAdjustmentsJan1_2012Lei := none
    }
    -- 6. Final 5 review-fix regressions (EarlyPay0/newco, BornNone/LiqNone/LockMissNone/ChooseNone/BankMod,
    --    D101Both/ClosePrev/D101CloseNext/CloseXmas, First70/FirstBan/ZeroBadOriginOnly/ZeroPriorOnly/NoCapHistorical, LongFy/Interim2016)
    let earlyPay0 := art41ReorganizationOutcome {
      reorganizationKind := .domesticMergerAbsorptionArt41_12_a, taxYear := some 2026
      effectiveQuarter := some 4, paymentQuarter := some 2
      recipientOrAbsorbingPriorYearCitLei := some 40000, romanianTransferorsPriorYearCitLei := some 100000
      foreignTransferorsPriorYearCitLei := none, allRelevantRoTransferorsHadPriorLoss := none
      transferredAssetLiabilitySharePct := none, transferorContinuesToExistArt41_13_b := none
      cpiIndexAdjustmentPct := some 5
    }
    let earlyNewco := art41ReorganizationOutcome {
      reorganizationKind := .domesticMergerNewcoArt41_12_b, taxYear := some 2026
      effectiveQuarter := some 4, paymentQuarter := some 2
      recipientOrAbsorbingPriorYearCitLei := none, romanianTransferorsPriorYearCitLei := some 100000
      foreignTransferorsPriorYearCitLei := none, allRelevantRoTransferorsHadPriorLoss := some false
      transferredAssetLiabilitySharePct := none, transferorContinuesToExistArt41_13_b := none
      cpiIndexAdjustmentPct := some 5
    }
    let firstBan := art44_46Outcome {
      operationKind := .exemptPeriodLossAndArt31RecoveryArt44
      exemptPeriodTotalLossesLei := some 100, exemptPeriodTotalProfitsLei := some 0
      lossOriginYear := some 2024, recoveryYear := some 2025, futureTaxableProfitLei := some 100
      alreadyRecoveredFromThisExemptLossPriorYearsLei := some ((1 : Rat) / 100)
      alreadyUsedOf70PctCapThisYearByEarlierVintagesLei := some 0
      bnrReg3_2009SpecificProvisionsDec31_2011Lei := none, ifrsImpairmentAdjustmentsJan1_2012Lei := none
    }
    let noCapHist := evalArt44ExemptLossAndArt46BankIfrs {
      operationKind := .exemptPeriodLossAndArt31RecoveryArt44
      exemptPeriodTotalLossesLei := some 100, exemptPeriodTotalProfitsLei := some 0
      lossOriginYear := some 2022, recoveryYear := some 2023, futureTaxableProfitLei := some 100
      alreadyRecoveredFromThisExemptLossPriorYearsLei := none
      alreadyUsedOf70PctCapThisYearByEarlierVintagesLei := none
      bnrReg3_2009SpecificProvisionsDec31_2011Lei := none, ifrsImpairmentAdjustmentsJan1_2012Lei := none
    }
    let longFy := art43Outcome {
      recipientKind := .romanianLegalPersonArt43_1, eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000, referenceDay := ymd 2026 3 15
      approvalDay := some (ymd 2026 2 15), approvalFiscalYearFirstDay := some (ymd 2022 1 1)
      approvalFiscalYearLastDay := some (ymd 2026 6 30), holdingPct := some 5
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none, payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none
    }
    let interim2016 := art43Outcome {
      recipientKind := .privateOrVoluntaryPensionFundArt43_5, eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000, referenceDay := ymd 2026 5 15
      approvalFiscalYearFirstDay := some (ymd 2026 1 1), approvalFiscalYearLastDay := some (ymd 2026 12 31)
      interimReportingFiscalYearStartYear := some 2016, holdingPct := none
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none, payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none
    }
    -- Opus P2 regressions: Art. 16(5) & 16(5^1) extended transition fiscal years (up to 23 months) & 24-month rejection
    let trans16_5Ask := art43Outcome {
      recipientKind := .romanianLegalPersonArt43_1, eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000, referenceDay := ymd 2026 2 20
      approvalDay := some (ymd 2026 2 10)
      approvalFiscalYearFirstDay := some (ymd 2025 1 1), approvalFiscalYearLastDay := some (ymd 2026 6 30)
      holdingPct := some 5
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none, payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none
    }
    let trans16_5Paid := art43Outcome {
      recipientKind := .romanianLegalPersonArt43_1, eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000, referenceDay := ymd 2026 2 20
      approvalDay := some (ymd 2026 2 10)
      approvalFiscalYearFirstDay := some (ymd 2025 1 1), approvalFiscalYearLastDay := some (ymd 2026 6 30)
      approvalFiscalYearTransitionKindArt16_5 := some .firstModifiedFiscalYearArt16_5
      holdingPct := some 5
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none, payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none
    }
    let trans16_5_1Revert := art43Outcome {
      recipientKind := .romanianLegalPersonArt43_1, eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000, referenceDay := ymd 2026 9 15
      approvalDay := some (ymd 2026 9 10)
      approvalFiscalYearFirstDay := some (ymd 2025 7 1), approvalFiscalYearLastDay := some (ymd 2026 12 31)
      approvalFiscalYearTransitionKindArt16_5 := some .modifiedFiscalYearReversionOrChangeArt16_5_1
      holdingPct := some 5
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none, payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none
    }
    let trans24Months := art43Outcome {
      recipientKind := .romanianLegalPersonArt43_1, eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000, referenceDay := ymd 2026 9 15
      approvalFiscalYearFirstDay := some (ymd 2025 1 1), approvalFiscalYearLastDay := some (ymd 2026 12 31)
      approvalFiscalYearTransitionKindArt16_5 := some .modifiedFiscalYearReversionOrChangeArt16_5_1
      holdingPct := some 5
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none, payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none
    }
    -- Opus P3 test guards: stub+quarter, newco+secondMandatoryYear, dissolution on continuing modified FY
    let stubPlusQ := art41SettlementOutcome {
      checkKind := .indexedAdvancesIfrsExemptAndStubArt41_8_9_11_15, taxYear := 2026
      taxpayerCategory := some .ordinaryCompany, electedAnnualSystem := some true
      inSecondMandatoryAnnualYearArt41_3 := some false, newlyFormedCurrentYearHg41_1 := some false
      inLiquidationExclusionWindow := some false, priorYearNewlyFormedNonReorganizationArt41_6_a := some false
      priorYearLossOrZeroCitArt41_6_b := some false, priorYearInactiveOrRegisteredNoActivityArt41_6_c := some false
      priorYearMicroEnterpriseArt41_6_d := some false, priorYearExemptNowTaxableArt41_11 := none
      agriculturalRevenuesLei := none, totalRevenuesLei := none
      quarterNumber := some 2, priorYearD101CitLei := some 120000, ifrsArt21ImpactLeiArt41_9 := none
      expiredExemptCitLeiArt41_11 := none, cpiIndexAdjustmentPct := some 5, periodAccountingProfitLei := none
      firstModifiedFiscalYearStartMonth := some 8, isFirstModifiedFiscalYearPreStartStubArt41_15 := some true
      annualCitDueLei := none, quarterlyPaymentsMadeLei := none
      dissolutionWithLiquidationFsFilingDayArt41_16 := none, dissolutionWithoutLiquidationPeriodEndDayArt41_17 := none
      quarterlyExitTaxItemsLei := [], isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 := none
      runsRatifiedEuOrIntlLoanProjectArt41_19 := none, projectCompletionFiscalYearArt41_19 := none
    }
    let newcoSecondYr := art41SettlementOutcome {
      checkKind := .systemAndTriggersArt41_1To6, taxYear := 2026
      taxpayerCategory := some .ordinaryCompany, electedAnnualSystem := some true
      inSecondMandatoryAnnualYearArt41_3 := some true, newlyFormedCurrentYearHg41_1 := some true
      inLiquidationExclusionWindow := some false, priorYearNewlyFormedNonReorganizationArt41_6_a := some false
      priorYearLossOrZeroCitArt41_6_b := some false, priorYearInactiveOrRegisteredNoActivityArt41_6_c := some false
      priorYearMicroEnterpriseArt41_6_d := some false, priorYearExemptNowTaxableArt41_11 := none
      agriculturalRevenuesLei := none, totalRevenuesLei := none
      quarterNumber := none, priorYearD101CitLei := none, ifrsArt21ImpactLeiArt41_9 := none
      expiredExemptCitLeiArt41_11 := none, cpiIndexAdjustmentPct := none, periodAccountingProfitLei := none
      firstModifiedFiscalYearStartMonth := none, isFirstModifiedFiscalYearPreStartStubArt41_15 := none
      annualCitDueLei := none, quarterlyPaymentsMadeLei := none
      dissolutionWithLiquidationFsFilingDayArt41_16 := none, dissolutionWithoutLiquidationPeriodEndDayArt41_17 := none
      quarterlyExitTaxItemsLei := [], isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 := none
      runsRatifiedEuOrIntlLoanProjectArt41_19 := none, projectCompletionFiscalYearArt41_19 := none
    }
    let modWithDiss := art42Outcome {
      checkKind := .annualD101DeadlineAndPaymentArt42_1_2
      periodKind := .modifiedFiscalYearContinuingArt42_2
      fiscalYearEndDay := some (ymd 2026 6 30)
      liquidationFsFilingDayArt41_16 := none
      dissolutionNoLiqPeriodEndDayArt41_17 := some (ymd 2026 5 15)
      usesOug153June25Extension := some true
      incurredArt25_4_tOrSponsorshipOrPatronage := none, appliedArt25_4_iDeduction := none
      art25_4_iMaxAllowanceLei := none, carriedForwardSponsorshipUsedLei := none
      alreadyDeductedSponsorshipLei := none, isMemberOfCitFiscalGroup := none
      isResponsibleEntityOfFiscalGroup := none, beneficiaryIsNonProfitOrCultUnit := none
      beneficiaryInAnafRegistryAtPaymentDateArt25_4_1 := none, originalCitDueLei := none
      rectifiedCitDueLei := none, redirectedAmountLei := none, postRectificationMaxAllowanceLei := none
    }
    advQ4.computedAmountLei = .determined 115500 ∧
    advQ4.applicableDeadline = .determined (ymd 2026 12 21) ∧
    unpaid20260630.dividendTaxDueLei = .determined 10000 ∧
    unpaid20260630.declarationAndPaymentDeadline = .determined (ymd 2026 7 27) ∧
    paid20260220.dividendTaxDueLei = .determined 10000 ∧
    paid20260220.declarationAndPaymentDeadline = .determined (ymd 2026 1 26) ∧
    elect7.applicableDeadline = .determined (ymd 2026 8 3) ∧
    adv7Q2.applicableDeadline = .determined (ymd 2027 1 25) ∧
    adv7Q2.computedAmountLei = .determined ((400100 : Rat) * 105 / 400) ∧
    adv7Q4.applicableDeadline = .determined (ymd 2027 6 25) ∧
    advQ1Profit.computedAmountLei = .determined 14400 ∧
    advBank4.computedAmountLei = .determined 0 ∧
    advBank4.applicableDeadline = .determined (ymd 2026 3 25) ∧
    mergeQ1.adjustedPriorYearBaseLei = .determined 140000 ∧
    mergeQ1.quarterlyAdvanceAmountLei = .notApplicable ∧
    d177Prior.totalD177CeilingBeforePriorFormsLei = .determined 25000 ∧
    d177Prior.maxRedirectableOrExcessDueLei = .determined 5000 ∧
    lossYr2.recoverableThisYearOrAnnualTrancheLei = .determined 30 ∧
    lossYr2.remainingExemptLossAfterThisYearLei = .determined 0 ∧
    lossCapShare.recoverableThisYearOrAnnualTrancheLei = .determined 10 ∧
    loss2023 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    earlyPay0.adjustedPriorYearBaseLei = .determined 140000 ∧
    earlyPay0.quarterlyAdvanceAmountLei = .determined 10500 ∧
    earlyNewco.status = .invalidInput ∧
    firstBan.status = .invalidInput ∧
    noCapHist = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    longFy.status = .invalidInput ∧
    interim2016.status = .invalidInput ∧
    trans16_5Ask.status = .needsEvidence ∧
    trans16_5Paid.applicableRatePct = some 10 ∧
    trans16_5Paid.dividendTaxDueLei = .determined 10000 ∧
    trans16_5Paid.declarationAndPaymentDeadline = .determined (ymd 2026 3 25) ∧
    trans16_5_1Revert.applicableRatePct = some 10 ∧
    trans16_5_1Revert.dividendTaxDueLei = .determined 10000 ∧
    trans16_5_1Revert.declarationAndPaymentDeadline = .determined (ymd 2026 10 26) ∧
    trans24Months.status = .invalidInput ∧
    stubPlusQ.status = .invalidInput ∧
    newcoSecondYr.status = .invalidInput ∧
    modWithDiss.status = .invalidInput := by
  decide +kernel

/-- `Art. 44` with `Art. 31(7)`: a 2016 exempt-period loss recovered in 2026 is past its seven years, so it
    recovers nothing, and the profit and cap facts it would otherwise need are not asked. -/
theorem expired_exempt_loss_needs_no_cap_facts :
    (evalArt44ExemptLossAndArt46BankIfrs {
      operationKind := .exemptPeriodLossAndArt31RecoveryArt44
      exemptPeriodTotalLossesLei := some 1000, exemptPeriodTotalProfitsLei := some 0
      lossOriginYear := some 2016, recoveryYear := some 2026, futureTaxableProfitLei := none
      bnrReg3_2009SpecificProvisionsDec31_2011Lei := none, ifrsImpairmentAdjustmentsJan1_2012Lei := none }).map
      (fun r => (r.status, r.recoverableThisYearOrAnnualTrancheLei)) =
      .value (.lossWindowExpiredUnderArt31, .determined 0) := by
  decide +kernel

/-- `Art. 43(2)`: a dividend paid in 2024 is before coverage, and one of a 2025 fiscal year pays the stored 10%.
    A dividend paid on 20 February 2025 in a modified fiscal year that began on 1 July 2024 is covered and pays
    8%, on 2024 interim statements (`OUG nr. 156/2024 art. LXV alin. (5)`) and otherwise (`art. LXV alin. (2)`):
    8,000 lei on 100,000 lei. Interim statements of 2025 regularized in a fiscal year of 2026 keep 10%. -/
theorem art43_dividend_rate_follows_the_stored_schedule :
    let f (first last paid : Day) (interim : Option Nat) : Art43DividendFacts := {
      recipientKind := .privateOrVoluntaryPensionFundArt43_5, eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000, referenceDay := paid
      approvalFiscalYearFirstDay := some first, approvalFiscalYearLastDay := some last
      interimReportingFiscalYearStartYear := interim, holdingPct := none
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none, payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none }
    let modified := fun interim => f (ymd 2024 7 1) (ymd 2025 6 30) (ymd 2025 2 20) interim
    (evalArt43DomesticCorporateDividendWithholding (f (ymd 2024 1 1) (ymd 2024 12 31) (ymd 2024 11 10) none)).map
      (·.status) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt43DomesticCorporateDividendWithholding (f (ymd 2025 1 1) (ymd 2025 12 31) (ymd 2025 11 10) none)).map
      (·.applicableRatePct) = .value (some 10) ∧
    (evalArt43DomesticCorporateDividendWithholding (modified (some 2024))).map
      (fun r => (r.applicableRatePct, r.dividendTaxDueLei)) = .value (some 8, .determined 8000) ∧
    (evalArt43DomesticCorporateDividendWithholding (modified none)).map (·.applicableRatePct) = .value (some 8) ∧
    (evalArt43DomesticCorporateDividendWithholding (f (ymd 2026 1 1) (ymd 2026 12 31) (ymd 2026 3 10) (some 2025))).map
      (·.applicableRatePct) = .value (some 10) := by
  decide +kernel

/-- `Art. 41`: a 2024 tax year is before coverage, whatever the other facts say. -/
theorem art41_tax_year_follows_coverage (f : Art41SystemSettlementFacts) (g : Art41ReorganizationAdvanceFacts)
    (hf : f.taxYear = 2024) (hg : g.taxYear = some 2024) :
    evalArt41SystemSettlementBudgetAndModifiedStub f = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt41ReorganizationAdvanceBases g = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  have hc : art41CoveredFrom = ymd 2025 1 1 := by decide +kernel
  simp only [evalArt41SystemSettlementBudgetAndModifiedStub, evalArt41ReorganizationAdvanceBases, hf, hg, hc]
  exact ⟨rfl, rfl⟩

/-- `Art. 42(1)`: the return of the calendar year 2023, due in 2024, is before coverage, and the return of 2024,
    due on 25 June 2025, is covered. A return in liquidation with the statements filed on 1 June 2024 is before
    coverage, whatever the fiscal year. A downward rectification of 2023 filed on 10 March 2025 owes the 4,000 lei
    redirected over the revised allowance (`Art. 42(4^1)`); without its filing day it needs that day. One of 2025
    without its filing day is covered and owes the same 4,000 lei. -/
theorem art42_return_follows_its_deadline :
    let f (fyEnd : Day) : Art42DeclarationRedirectionFacts := {
      checkKind := .annualD101DeadlineAndPaymentArt42_1_2
      periodKind := .calendarYearContinuingArt42_1
      fiscalYearEndDay := some fyEnd
      liquidationFsFilingDayArt41_16 := none
      dissolutionNoLiqPeriodEndDayArt41_17 := none
      incurredArt25_4_tOrSponsorshipOrPatronage := none
      appliedArt25_4_iDeduction := none
      art25_4_iMaxAllowanceLei := none
      carriedForwardSponsorshipUsedLei := none
      alreadyDeductedSponsorshipLei := none
      isMemberOfCitFiscalGroup := none
      isResponsibleEntityOfFiscalGroup := none
      beneficiaryIsNonProfitOrCultUnit := none
      beneficiaryInAnafRegistryAtPaymentDateArt25_4_1 := none
      originalCitDueLei := none
      rectifiedCitDueLei := none
      redirectedAmountLei := none
      postRectificationMaxAllowanceLei := none }
    (evalArt42AnnualReturnSponsorshipAndRedirection (f (ymd 2023 12 31))).map (·.status) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt42AnnualReturnSponsorshipAndRedirection (f (ymd 2024 12 31))).map (·.status) = .value .needsEvidence ∧
    (evalArt42AnnualReturnSponsorshipAndRedirection { f (ymd 2026 12 31) with
      periodKind := .dissolutionWithLiquidationArt41_16, fiscalYearEndDay := none
      liquidationFsFilingDayArt41_16 := some (ymd 2024 6 1) }).map (·.status) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt42AnnualReturnSponsorshipAndRedirection { f (ymd 2023 12 31) with
      checkKind := .downwardRectificationExcessArt42_4_1, rectificationFiledDay := some (ymd 2025 3 10)
      originalCitDueLei := some 100000, rectifiedCitDueLei := some 80000, redirectedAmountLei := some 20000
      postRectificationMaxAllowanceLei := some 16000 }).map (·.maxRedirectableOrExcessDueLei) =
      .value (.determined 4000) ∧
    (evalArt42AnnualReturnSponsorshipAndRedirection { f (ymd 2023 12 31) with
      checkKind := .downwardRectificationExcessArt42_4_1
      originalCitDueLei := some 100000, rectifiedCitDueLei := some 80000, redirectedAmountLei := some 20000
      postRectificationMaxAllowanceLei := some 16000 }).map (·.status) = .value .needsEvidence ∧
    (evalArt42AnnualReturnSponsorshipAndRedirection { f (ymd 2025 12 31) with
      checkKind := .downwardRectificationExcessArt42_4_1
      originalCitDueLei := some 100000, rectifiedCitDueLei := some 80000, redirectedAmountLei := some 20000
      postRectificationMaxAllowanceLei := some 16000 }).map (·.maxRedirectableOrExcessDueLei) =
      .value (.determined 4000) := by
  decide +kernel

/-- `Art. 43`: a dividend paid in 2026 from an approval fiscal year that began in 2022 is before coverage from the
    first stored fiscal-year rate, 1 January 2023. -/
theorem art43_fiscal_year_before_the_stored_rate :
    (evalArt43DomesticCorporateDividendWithholding {
      recipientKind := .romanianLegalPersonArt43_1, eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000, referenceDay := ymd 2026 3 15
      approvalDay := some (ymd 2026 2 15), approvalFiscalYearFirstDay := some (ymd 2022 1 1)
      approvalFiscalYearLastDay := some (ymd 2026 6 30), holdingPct := some 5
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none, payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none
    }).map (·.status) = .blocked (.beforeCoverage (ymd 2023 1 1)) := by
  decide +kernel

/-- `Art. 43(3)`: 100,000 lei approved in December 2023 and paid on 20 February 2025 fell due at the end of 2023 when
    it was not exempt then, so it is before coverage. Exempt at that end, its tax falls due on the payment day. -/
theorem art43_tax_due_at_the_year_end_follows_coverage :
    let f : Art43DividendFacts := {
      recipientKind := .romanianLegalPersonArt43_1, eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000, referenceDay := ymd 2025 2 20, approvalDay := some (ymd 2023 12 10)
      approvalFiscalYearFirstDay := some (ymd 2023 1 1), approvalFiscalYearLastDay := some (ymd 2023 12 31)
      exemptAtApprovalFiscalYearCloseArt43_3 := some false, holdingPct := some 5
      oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := some false
      recipientQualifyingRoLegalFormArt43_4_a_ii := some true
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := some true
      payerQualifyingRoLegalFormArt43_4_b_i := some true, payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := some true }
    (evalArt43DomesticCorporateDividendWithholding f).map (·.status) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt43DomesticCorporateDividendWithholding { f with
      recipientKind := .privateOrVoluntaryPensionFundArt43_5, exemptAtApprovalFiscalYearCloseArt43_3 := none }).map (·.status) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt43DomesticCorporateDividendWithholding { f with exemptAtApprovalFiscalYearCloseArt43_3 := some true }).map
      (·.dividendTaxDueLei) = .value (.determined 8000) := by
  decide +kernel

/-- The gates of `Art. 41` and `Art. 42` change nothing for a covered day: a tax year that starts on or after
    `art41CoveredFrom`, and an `Art. 42` question whose day is on or after it, get what `art41SettlementOutcome`,
    `art41ReorganizationOutcome` and `art42Outcome` answer, so every theorem about those outcomes holds for the public rules
    over covered days. -/
theorem art41_42_covered_days_keep_their_outcome (f : Art41SystemSettlementFacts) (g : Art41ReorganizationAdvanceFacts)
    (a : Art42DeclarationRedirectionFacts) (y : Nat) (d : Day)
    (hf : art41CoveredFrom ≤ ymd f.taxYear 1 1) (hg : g.taxYear = some y) (hy : art41CoveredFrom ≤ ymd y 1 1)
    (ha : art42OperativeDay a = some d) (hd : art41CoveredFrom ≤ d) :
    evalArt41SystemSettlementBudgetAndModifiedStub f = .value (art41SettlementOutcome f) ∧
    evalArt41ReorganizationAdvanceBases g = .value (art41ReorganizationOutcome g) ∧
    evalArt42AnnualReturnSponsorshipAndRedirection a = .value (art42Outcome a) := by
  simp [evalArt41SystemSettlementBudgetAndModifiedStub, evalArt41ReorganizationAdvanceBases,
    evalArt42AnnualReturnSponsorshipAndRedirection, hg, ha, Int.not_lt.mpr hf, Int.not_lt.mpr hy, Int.not_lt.mpr hd]

/-- Kernel-checked missing-fact reporting across all 5 Arts. 41–46 rules. -/
theorem art41_46_missing_facts_examples :
    (art41SettlementOutcome {
      checkKind := .budgetRevenueDestinationArt41_18_19, taxYear := 2026
      taxpayerCategory := none, electedAnnualSystem := none
      inSecondMandatoryAnnualYearArt41_3 := none, inLiquidationExclusionWindow := none
      priorYearNewlyFormedNonReorganizationArt41_6_a := none, priorYearLossOrZeroCitArt41_6_b := none
      priorYearExemptNowTaxableArt41_11 := none, priorYearInactiveOrRegisteredNoActivityArt41_6_c := none
      priorYearMicroEnterpriseArt41_6_d := none, agriculturalRevenuesLei := none, totalRevenuesLei := none
      quarterNumber := none, priorYearD101CitLei := none, ifrsArt21ImpactLeiArt41_9 := none
      expiredExemptCitLeiArt41_11 := none, cpiIndexAdjustmentPct := none
      firstModifiedFiscalYearStartMonth := none, annualCitDueLei := none, quarterlyPaymentsMadeLei := none
      dissolutionWithLiquidationFsFilingDayArt41_16 := none, dissolutionWithoutLiquidationPeriodEndDayArt41_17 := none
      quarterlyExitTaxItemsLei := []
      isLocalCouncilRegieOrMajorityOwnedCompanyArt41_19 := some true
      runsRatifiedEuOrIntlLoanProjectArt41_19 := some true
      projectCompletionFiscalYearArt41_19 := none }).missingFacts =
      [.inputFact "f_project_completion_fiscal_year_art41_19_year" []] ∧
    (art41ReorganizationOutcome {
      reorganizationKind := .domesticMergerNewcoArt41_12_b, effectiveQuarter := some 2
      recipientOrAbsorbingPriorYearCitLei := none, romanianTransferorsPriorYearCitLei := none
      foreignTransferorsPriorYearCitLei := none, allRelevantRoTransferorsHadPriorLoss := none
      transferredAssetLiabilitySharePct := none, transferorContinuesToExistArt41_13_b := none
      cpiIndexAdjustmentPct := none }).missingFacts =
      [.inputFact "f_all_relevant_ro_transferors_had_prior_loss" []] ∧
    (art42Outcome {
      checkKind := .annualD101DeadlineAndPaymentArt42_1_2, periodKind := .calendarYearContinuingArt42_1
      fiscalYearEndDay := some (ymd 2025 12 31)
      liquidationFsFilingDayArt41_16 := none, dissolutionNoLiqPeriodEndDayArt41_17 := none
      incurredArt25_4_tOrSponsorshipOrPatronage := none, appliedArt25_4_iDeduction := none
      art25_4_iMaxAllowanceLei := none, carriedForwardSponsorshipUsedLei := none
      alreadyDeductedSponsorshipLei := none, isMemberOfCitFiscalGroup := none
      isResponsibleEntityOfFiscalGroup := none, beneficiaryIsNonProfitOrCultUnit := none
      beneficiaryInAnafRegistryAtPaymentDateArt25_4_1 := none, originalCitDueLei := none
      rectifiedCitDueLei := none, redirectedAmountLei := none, postRectificationMaxAllowanceLei := none }).missingFacts =
      [.inputFact "f_uses_oug153_june25_extension" []] ∧
    (art43Outcome {
      recipientKind := .romanianLegalPersonArt43_1, eventKind := .paidDuringYearArt43_2
      grossDividendLei := 100000, referenceDay := ymd 2026 2 20, approvalDay := some (ymd 2026 2 10)
      approvalFiscalYearFirstDay := some (ymd 2025 1 1), approvalFiscalYearLastDay := some (ymd 2026 6 30)
      holdingPct := some 5, oneFullYearHoldingCompletedAtReferenceDayArt43_4_a_i := none
      recipientQualifyingRoLegalFormArt43_4_a_ii := none
      recipientPaysCitWithoutOptionOrExemptionArt43_4_a_iii := none
      payerQualifyingRoLegalFormArt43_4_b_i := none, payerPaysCitWithoutOptionOrExemptionArt43_4_b_ii := none }).missingFacts =
      [.inputFact "f_approval_fiscal_year_transition_kind_art16_5" []] ∧
    (art44_46Outcome {
      operationKind := .exemptPeriodLossAndArt31RecoveryArt44
      exemptPeriodTotalLossesLei := some 150, exemptPeriodTotalProfitsLei := some 50
      lossOriginYear := some 2024, recoveryYear := none, futureTaxableProfitLei := none
      bnrReg3_2009SpecificProvisionsDec31_2011Lei := none, ifrsImpairmentAdjustmentsJan1_2012Lei := none }).missingFacts =
      [.inputFact "f_recovery_year" []] := by
  decide +kernel

end RoFiscal.Articles.Art41_46
