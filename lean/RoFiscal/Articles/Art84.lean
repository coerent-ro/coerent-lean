-- ABOUTME: Formalizes Romanian Fiscal Code Art. 84(1)-(10) and Art. 84^1(1)-(9) for personal rental income and legal-entity withholding.
-- ABOUTME: Covers ordinary accrual/FX rent, agricultural lease valuation and revisions, corporate withholding/Art. 84^1(8)-(9) exceptions, records exemptions, and CPF deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.PitSscResidual

open RoFiscal.Core

/-- The first income year the stored law text covers. -/
def firstCoveredIncomeYear : Nat := 2025

/-- The first day the stored law text covers. An income year or a day before it is blocked with
    `beforeCoverage`. -/
def firstCoveredDay : Day := ymd firstCoveredIncomeYear 1 1

end RoFiscal.Articles.PitSscResidual

namespace RoFiscal.Articles.Art84

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-!
## 1. Pinned Statutory Citations (`T05.tree`, 2026-12-10 Snapshot)

Pins all 20 active paragraphs of `Art. 84(1)-(10)` (11 nodes) and `Art. 84^1(1)-(9)` (9 nodes).
-/

private def art84Cites : List Cite := [
  { art := 8400, para :=  100, textSha := 0x8c90143fd66170a8fb120520f09b6f84ec9f98f59ac171257cd115533d04df3f }, -- Art. 84(1)
  { art := 8400, para :=  200, textSha := 0x49fad4433dca93eb47750eeb084a020970c0b894e8fc49140edb594eaee70342 }, -- Art. 84(2)
  { art := 8400, para :=  300, textSha := 0x1fd74c8b1cc6dc83c7cc9f748c6808c24912642286282ff713f7ae08398b88c9 }, -- Art. 84(3)
  { art := 8400, para :=  301, textSha := 0xe815167571d21709919b666989fd5292ae7fa12849e552c57dedf351a6b5251a }, -- Art. 84(3^1)
  { art := 8400, para :=  400, textSha := 0xc5bfcf4267b042a17451d0feeb2dc51b9f0a9ac3d18df09d846c0f01c7397777 }, -- Art. 84(4)
  { art := 8400, para :=  500, textSha := 0xd4a1d09c5454464e203f6431293f34fa88dac2589f6dd84f801405852cb9cdfe }, -- Art. 84(5)
  { art := 8400, para :=  600, textSha := 0x9e0d05895a152ba1d4aacd6f7ce1ed93b7a4d9ddc2d3cc6bdb0401d6fa327e15 }, -- Art. 84(6)
  { art := 8400, para :=  700, textSha := 0x8efeed185aa3895bca546a94e70fec42fea26b58d5a8d5b11a83c9a10ffd0cc1 }, -- Art. 84(7)
  { art := 8400, para :=  800, textSha := 0x783fc2e56f89fe9e3d2b51d2992c2e10f38c11fb1b3e94742dc53669be895fc8 }, -- Art. 84(8)
  { art := 8400, para :=  900, textSha := 0x72686a9baed59ee9b8bac916955b9b281c217783f816cb62171e8ba247f2ed25 }, -- Art. 84(9)
  { art := 8400, para := 1000, textSha := 0xade6965bba6811d82107a9f4ed92b82f305afd05dfae3a31eeba744b504289ef }, -- Art. 84(10)
  { art := 8401, para :=  100, textSha := 0xbb19f9706d5fd4802144cc2e05cb2425021e8ec333318c3dd9eeb4b5c2761559 }, -- Art. 84^1(1)
  { art := 8401, para :=  200, textSha := 0x6394c9f7e49f3f3f17d00cbcceab6da35b77b80f33c757146ab8edca9dfbd781 }, -- Art. 84^1(2)
  { art := 8401, para :=  300, textSha := 0xec8878862786ed7f50e7178ef8ac9b4263a262d06907eba21f000a9668ff39b6 }, -- Art. 84^1(3)
  { art := 8401, para :=  400, textSha := 0xb37bf06c96ad24ea6fd8225e16a3369a4b217b0bf298edeb70cf70cdd970c259 }, -- Art. 84^1(4)
  { art := 8401, para :=  500, textSha := 0x1f835980faa04782a7a3cd494d3acdee77523e534a91411392b5cbe7f6b48ae0 }, -- Art. 84^1(5)
  { art := 8401, para :=  600, textSha := 0x2938f262de5b561ec6f393e903830c642a5ab4cb0052ece945009d1e35756f4c }, -- Art. 84^1(6)
  { art := 8401, para :=  700, textSha := 0xfa321eca9be90c209f253f01081199b4b7e236c87fd13c8c1b6b5938ed7140df }, -- Art. 84^1(7)
  { art := 8401, para :=  800, textSha := 0x204a7f418f5c0d0b53667e56c532e6cc940fdc4c8f19a700507944f08bb243ea }, -- Art. 84^1(8)
  { art := 8401, para :=  900, textSha := 0xcf27ea3d3d0d00281301adeaff84cc949e2342533cf6dec40745fc4a332c8556 }  -- Art. 84^1(9)
]

theorem art84_cites_fresh :
    art84Cites.length = 20 ∧
    art84Cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true ∧
    art84Cites.all (fun c =>
      !Corpus.citeFresh RoFiscal.Generated.CF.T05.tree { art := c.art, para := c.para, textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Typed Blocker & Scope Identifiers
-/

private def scopeIdArt84NotPersonalPatrimony : Nat := 8400101
private def scopeIdArt84PaidByAccountingEntity : Nat := 8400102
private def scopeIdArt84UseAgriculturalLease : Nat := 8400103
private def scopeIdArt84ShortTermRoomExclusion : Nat := 8400104
private def scopeIdArt84InvalidCoOwnershipShare : Nat := 8400105
private def scopeIdArt84InKindFlagConflict : Nat := 8400106
private def scopeIdArt84InvalidRepairOffset : Nat := 8400107
private def scopeIdArt84InvalidFxMonths : Nat := 8400311
private def scopeIdArt84InvalidCouncilChronology : Nat := 8400501
private def scopeIdArt84PriceBeforeDecision : Nat := 8400502
private def scopeIdArt84RevisedCommOutsideYear : Nat := 8400601
private def scopeIdArt84EventDayOutsideIncomeYear : Nat := 8401001
private def scopeIdArt84s1AgriculturalLeaseExcluded : Nat := 8410101
private def scopeIdArt84s1ShortTermExcluded : Nat := 8410102
private def scopeIdArt84s1NotAccountingEntity : Nat := 8410103
private def scopeIdArt84s1NotPersonalPatrimony : Nat := 8410104
private def scopeIdArt84s1InvalidRateDay : Nat := 8410201
private def scopeIdArt84s1InvalidMixedAmounts : Nat := 8410801
private def scopeIdArt84s1AnnualAmountOnWithholding : Nat := 8410802


/-!
## 3. Exact Arithmetic & Calendar Helpers
-/

/-- First calendar day of the month immediately following `d` (`Art. 84(6)`). -/
private def firstDayOfNextMonth (d : Day) : Day :=
  let (y, m, _) := Core.dayToYmd d
  if m == 12 then ymd (y + 1) 1 1 else ymd y (m + 1) 1

/-- Monthly state-budget remittance deadline (`Art. 84(9)` & `Art. 84^1(6)` + `CPF Art. 75` & `Art. 155(2)`):
    - Month 11 (November): December 21 or preceding working day (`CPF Art. 155(2)`).
    - Month 12 (December): January 25 next year, rolled to next working day (`CPF Art. 75`).
    - Months 1-10: 25th of the following month, rolled to next working day (`CPF Art. 75`). -/
private def monthly25DueDateVerdict (paymentDay : Day) : Verdict Day :=
  let (y, m, _) := Core.dayToYmd paymentDay
  if m == 11 then
    evalPrevWorkingDayVerdict (ymd y 12 21)
  else if m == 12 then
    evalNextWorkingDayVerdict (ymd (y + 1) 1 25)
  else
    evalNextWorkingDayVerdict (ymd y (m + 1) 25)

/-- Annual `Art. 132(2)` / `Art. 84^1(9)` Form 205 deadline: last day of February inclusive of
    `incomeYear + 1` (Feb 28 or Feb 29 in leap years), rolled forward under `CPF Art. 75`. -/
private def art132s2AnnualDueDateVerdict (incomeYear : Nat) : Verdict Day :=
  let filingYear : Int := ((incomeYear + 1 : Nat) : Int)
  let lastFebDay : Nat := if isLeapYear filingYear then 29 else 28
  evalNextWorkingDayVerdict (ymd filingYear 2 lastFebDay)

/-- Exact 20% lump-sum rental expense deduction (`Art. 84(3), (7)` & `Art. 84^1(3), (8)`). -/
def flatDeduction20 (gross : Rat) : Rat :=
  gross * ((20 : Rat) / 100)

/-- Exact net rental income after the 20% lump-sum deduction. -/
def netAfter20 (gross : Rat) : Rat :=
  gross - flatDeduction20 gross

/-- Exact 10% income tax on net rental income (`Art. 84(8)`, `Art. 84^1(5)`, `Art. 123`). -/
def pit10 (net : Rat) : Rat :=
  net * ((10 : Rat) / 100)

/-- Exact conversion from minor currency units (e.g. EUR cents) to RON bani using a 4-decimal BNR rate. -/
def fxCentsToBaniRat (fxCents : Nat) (rate : BnrRate) : Rat :=
  ((fxCents * rate.ron4 : Nat) : Rat) / 10000

private def flatDeduction20RateRat : Rat := (20 : Rat) / 100
private def pit10RateRat : Rat := (10 : Rat) / 100

/-!
## 4. Universal Algebraic Invariants
-/

theorem flatDeduction20_add_netAfter20 (g : Rat) :
    flatDeduction20 g + netAfter20 g = g := by
  unfold flatDeduction20 netAfter20
  rw [Rat.add_comm]
  exact Rat.sub_add_cancel

theorem netAfter20_eq_four_fifths (g : Rat) :
    netAfter20 g = g * ((4 : Rat) / 5) := by
  unfold netAfter20 flatDeduction20
  have h20 : ((20 : Rat) / 100) = ((1 : Rat) / 5) := by decide +kernel
  rw [h20]
  have h1 : g = g * 1 := (Rat.mul_one g).symm
  have hsub : (1 : Rat) + -((1 : Rat) / 5) = (4 : Rat) / 5 := by decide +kernel
  calc g - g * ((1 : Rat) / 5)
      = g * 1 + -(g * ((1 : Rat) / 5)) := by rw [← h1, Rat.sub_eq_add_neg]
    _ = g * 1 + g * -((1 : Rat) / 5) := by rw [Rat.mul_neg]
    _ = g * (1 + -((1 : Rat) / 5)) := (Rat.mul_add g 1 (-((1 : Rat) / 5))).symm
    _ = g * ((4 : Rat) / 5) := by rw [hsub]

theorem pit10_netAfter20_eq_eight_pct (g : Rat) :
    pit10 (netAfter20 g) = g * ((2 : Rat) / 25) := by
  rw [netAfter20_eq_four_fifths]
  unfold pit10
  rw [Rat.mul_assoc]
  have h : ((4 : Rat) / 5) * ((10 : Rat) / 100) = (2 : Rat) / 25 := by decide +kernel
  rw [h]

theorem netPayable_add_pit_eq_gross (g pit : Rat) :
    (g - pit) + pit = g :=
  Rat.sub_add_cancel

theorem coOwnership_shares_conserved (g : Rat) (n1 n2 d : Nat) (hd : d ≠ 0) (hsum : n1 + n2 = d) :
    g * ((n1 : Rat) / (d : Rat)) + g * ((n2 : Rat) / (d : Rat)) = g := by
  rw [← Rat.mul_add]
  have hdRat : (d : Rat) ≠ 0 := by
    intro h0
    apply hd
    exact Rat.natCast_inj.mp h0
  have hfrac : ((n1 : Rat) / (d : Rat)) + ((n2 : Rat) / (d : Rat)) = 1 := by
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, hsum, Rat.mul_inv_cancel (d : Rat) hdRat]
  rw [hfrac, Rat.mul_one]

theorem fxCentsToBaniRat_nonneg (fxCents : Nat) (rate : BnrRate) :
    (0 : Rat) ≤ fxCentsToBaniRat fxCents rate := by
  unfold fxCentsToBaniRat
  rw [Rat.div_def]
  apply Rat.mul_nonneg
  · exact Rat.natCast_nonneg
  · decide +kernel

/-!
## 5. Rule 1: `Art. 84(1), (2), (3), (3^1), (10)` — Ordinary Personal-Patrimony Annual Rental Income
-/

/-- Currency denomination of contractual rent for ordinary personal-patrimony rentals (`Art. 84(1)-(3^1)`). -/
inductive Art84OrdinaryRentDenomination where
  | leiContractual (contractualCashRentForYearBani : Nat)
  | fxMonthlyContractual
      (monthlyFxMinor : Nat)
      (fullMonthsInYear : Nat)
      (partialMonthFxMinor : Nat)
      (bnrAnnualAvgRate : Option BnrRate)
deriving Repr

/-- Typed status for `evalArt84OrdinaryRentalAnnual`. Missing evidence never produces false `0%` or `No`. -/
inductive Art84OrdinaryRentalStatus where
  | computed
  | needsPersonalPatrimonyEvidence
  | needsBnrAnnualAverageRate
  | needsInKindValuation
  | needsRepairOffset
deriving DecidableEq, Repr

/-- Input facts for `evalArt84OrdinaryRentalAnnual` (`Art. 84(1), (2), (3), (3^1), (10)`). -/
structure Art84OrdinaryRentalFacts where
  incomeYear : Nat
  fromPersonalPatrimony : Option Bool
  isPaidByAccountingEntity : Bool
  isAgriculturalLease : Bool
  isShortTermRoomRental : Bool
  isIndependentActivity : Bool
  rentDenomination : Art84OrdinaryRentDenomination
  /-- Informational cash actually collected in `incomeYear`; proves accrual independence under `Art. 84(1)-(2)`. -/
  actualCashCollectedInYearBani : Option Nat
  hasInKindRent : Bool
  inKindAgreedLeiValueBani : Option Nat
  landlordExpensesPaidByTenantBani : Nat
  /-- Qualifying repairs already credited against the stated rent (HG 1/2016 IV point 20(4)). -/
  repairOffsetIncludedInRentBani : Option Nat := none
  tenantImprovementsValueBani : Nat
  coOwnershipShareNum : Nat
  coOwnershipShareDen : Nat
deriving Repr

/-- Result of `evalArt84OrdinaryRentalAnnual`. All dependent values are `none` on missing-evidence states. -/
structure Art84OrdinaryRentalResult where
  status : Art84OrdinaryRentalStatus
  accrualBasisUsed : Option Bool
  contractGrossTotalBani : Option Rat
  taxpayerGrossShareBani : Option Rat
  flatDeductionRateRat : Option Rat
  flatDeduction20Bani : Option Rat
  taxpayerNetIncomeBani : Option Rat
  pitRateRat : Option Rat
  pitExactBani : Option Rat
  pitDueArt66Bani : Option Int
  requiresD212ByLandlord : Option Bool
  d212DeadlineDay : Option Day
  exemptFromFiscalRegister : Option Bool
  exemptFromAccountingRecords : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkOrdinaryNeedsEvidence (st : Art84OrdinaryRentalStatus)
    (missing : List FactKey := []) : Art84OrdinaryRentalResult :=
  { status := st
    accrualBasisUsed := none
    contractGrossTotalBani := none
    taxpayerGrossShareBani := none
    flatDeductionRateRat := none
    flatDeduction20Bani := none
    taxpayerNetIncomeBani := none
    pitRateRat := none
    pitExactBani := none
    pitDueArt66Bani := none
    requiresD212ByLandlord := none
    d212DeadlineDay := none
    exemptFromFiscalRegister := none
    exemptFromAccountingRecords := none
    missingFacts := missing }

/-- `Art. 84(1), (2), (3), (3^1), (10)` (+ `Art. 83(1)-(4)`, `Art. 122(3)`, `Art. 124`):
    Computes annual gross, 20% lump-sum deduction, net income, co-ownership share, 10% PIT, D212 deadline,
    and fiscal-register/accounting exemption for ordinary personal-patrimony rentals (excluding accounting-entity
    payers, agricultural leases, short-term room rentals, and independent activities). Uses accrual basis
    independent of collection dates and converts FX rent at the BNR annual average exchange rate (`Art. 84(3^1)`). -/
def evalArt84OrdinaryRentalAnnual (f : Art84OrdinaryRentalFacts) : Verdict Art84OrdinaryRentalResult :=
  if f.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if f.isAgriculturalLease then
    .blocked (.outOfScope scopeIdArt84UseAgriculturalLease)
  else if f.isShortTermRoomRental then
    if f.incomeYear < 2026 then .blocked (.missing [.historicalText 85 1]) -- statutory-date: Legea nr. 239/2025 Art. XII pct. 10, Art. XIII(2)(b)
    else .blocked (.outOfScope scopeIdArt84ShortTermRoomExclusion)
  else if f.isIndependentActivity || f.fromPersonalPatrimony == some false then
    .blocked (.outOfScope scopeIdArt84NotPersonalPatrimony)
  else if f.isPaidByAccountingEntity then
    .blocked (.outOfScope scopeIdArt84PaidByAccountingEntity)
  else if f.coOwnershipShareNum == 0 || f.coOwnershipShareDen == 0 ||
      f.coOwnershipShareDen < f.coOwnershipShareNum then
    .blocked (.conflict scopeIdArt84InvalidCoOwnershipShare 84)
  else if !f.hasInKindRent && match f.inKindAgreedLeiValueBani with | some v => v > 0 | none => false then
    .blocked (.conflict scopeIdArt84InKindFlagConflict 84)
  else if f.landlordExpensesPaidByTenantBani < f.repairOffsetIncludedInRentBani.getD 0 then
    .blocked (.conflict scopeIdArt84InvalidRepairOffset 84)
  else
    let badFxMonths :=
      match f.rentDenomination with
      | .leiContractual _ => false
      | .fxMonthlyContractual _ fullMonths partialCents _ =>
          fullMonths > 12 || (fullMonths == 12 && partialCents > 0)
    if badFxMonths then
      .blocked (.conflict scopeIdArt84InvalidFxMonths 84)
    else if f.fromPersonalPatrimony == none then
      .value (mkOrdinaryNeedsEvidence .needsPersonalPatrimonyEvidence
        [.inputFact "f_from_personal_patrimony" []])
    else
      let rent : Option Rat :=
        match f.rentDenomination with
        | .leiContractual cash => some (cash : Rat)
        | .fxMonthlyContractual monthly months partialCents rate =>
          let total := monthly * months + partialCents
          if total == 0 then some 0 else rate.map (fxCentsToBaniRat total)
      match rent with
      | none =>
          .value (mkOrdinaryNeedsEvidence .needsBnrAnnualAverageRate
            [.inputFact "f_rent_denomination_fx_monthly_contractual_bnr_annual_avg_rate" []])
      | some rentBani =>
        if f.hasInKindRent && f.inKindAgreedLeiValueBani == none then
          .value (mkOrdinaryNeedsEvidence .needsInKindValuation
            [.inputFact "f_in_kind_agreed_lei_value_lei" []])
        else if f.landlordExpensesPaidByTenantBani > 0 && f.repairOffsetIncludedInRentBani == none then
          .value (mkOrdinaryNeedsEvidence .needsRepairOffset
            [.inputFact "f_repair_offset_included_in_rent_lei" []])
        else
          let offset := f.repairOffsetIncludedInRentBani.getD 0
          let extraCosts := f.landlordExpensesPaidByTenantBani - offset
          let contractGross := rentBani + (f.inKindAgreedLeiValueBani.getD 0 : Rat) +
            (extraCosts : Rat) + (f.tenantImprovementsValueBani : Rat)
          -- Point 20(4) covers repairs within the allowance at the current Art. 84(3) rate.
          if rentBani < (offset : Rat) || flatDeduction20 contractGross < (offset : Rat) then
            .blocked (.conflict scopeIdArt84InvalidRepairOffset 84)
          else
            Core.Verdict.bind (d212AnnualDueDateVerdict (f.incomeYear : Int)) fun d212Due =>
              let share : Rat := (f.coOwnershipShareNum : Rat) / (f.coOwnershipShareDen : Rat)
              let grossShare := contractGross * share
              let ded20 := flatDeduction20 grossShare
              let net := netAfter20 grossShare
              let pit := pit10 net
              .value {
                status := .computed
                accrualBasisUsed := some true
                contractGrossTotalBani := some contractGross
                taxpayerGrossShareBani := some grossShare
                flatDeductionRateRat := some flatDeduction20RateRat
                flatDeduction20Bani := some ded20
                taxpayerNetIncomeBani := some net
                pitRateRat := some pit10RateRat
                pitExactBani := some pit
                pitDueArt66Bani := some (roundArt66HalfDownRat pit)
                requiresD212ByLandlord := some true
                d212DeadlineDay := some d212Due
                exemptFromFiscalRegister := some true
                exemptFromAccountingRecords := some true }

/-- Universal accrual theorem (`Art. 84(1)-(2)`): changing `actualCashCollectedInYearBani`
    never alters the ordinary rental verdict, gross income, net income, or tax. -/
theorem evalArt84OrdinaryRentalAnnual_accrual_independent_of_collection
    (f : Art84OrdinaryRentalFacts) (c1 c2 : Option Nat) :
    evalArt84OrdinaryRentalAnnual { f with actualCashCollectedInYearBani := c1 } =
    evalArt84OrdinaryRentalAnnual { f with actualCashCollectedInYearBani := c2 } := by
  rfl

/-!
## 6. Rule 2: `Art. 84(4), (5), (6), (7), (8), (9), (10)` — Agricultural Lease (`Arendă`) per Payment
-/

/-- One in-kind agricultural product received as `arendă`, with county council / CGMB average prices
    (`Art. 84(5)`) and optional mid-year revision communicated to DGRFP (`Art. 84(6)`). -/
structure Art84AgriculturalLeaseInKindItem where
  quantityUnits : Nat
  initialCouncilPriceBani : Option Nat
  initialDecisionIssuedDay : Option Day
  initialTransmittedToDgrfpDay : Option Day
  revisedCouncilPriceBani : Option Nat
  revisedCommunicatedToDgrfpDay : Option Day
deriving DecidableEq, Repr

/-- Which agricultural average price source governed in-kind valuation (`Art. 84(5)-(6)`). -/
inductive Art84AgriculturalLeasePriceSource where
  | notApplicableCashOnly
  | initialAnnualPrice
  | revisedMidYearPrice
  | mixedInitialAndRevised
  | undetermined
deriving DecidableEq, Repr

/-- Typed status for `evalArt84AgriculturalLease`. -/
inductive Art84AgriculturalLeaseStatus where
  | computed
  | needsPersonalPatrimonyEvidence
  | needsInitialCouncilPrice
  | needsRevisedPriceCommunicationDate
  | needsRevisedCouncilPrice
deriving DecidableEq, Repr

/-- Input facts for one dated agricultural lease (`arendă`) payment under `Art. 84(4)-(10)`. -/
structure Art84AgriculturalLeasePaymentFacts where
  paymentDay : Day
  fromPersonalPatrimony : Option Bool
  cashReceivedBani : Nat
  inKindItems : List Art84AgriculturalLeaseInKindItem
  /-- Additional owner costs and investments attributable to this payment under HG IV point 20(1)-(2). -/
  additionalCostsAndInvestmentsBani : Nat
deriving DecidableEq, Repr

/-- Result of `evalArt84AgriculturalLease`. -/
structure Art84AgriculturalLeasePaymentResult where
  status : Art84AgriculturalLeaseStatus
  inKindPriceSource : Art84AgriculturalLeasePriceSource
  cashGrossBani : Option Rat
  inKindGrossBani : Option Rat
  totalGrossBani : Option Rat
  flatDeductionRateRat : Option Rat
  flatDeduction20Bani : Option Rat
  netIncomeBani : Option Rat
  pitRateRat : Option Rat
  pitExactBani : Option Rat
  pitWithheldArt66Bani : Option Int
  withheldFinalByPayer : Option Bool
  requiresD212ForRentPit : Option Bool
  remittanceDueDay : Option Day
  revisedPriceEffectiveDay : Option Day
  initialCouncilDecisionTimely : Option Bool
  initialDgrfpTransmissionTimely : Option Bool
  exemptFromFiscalRegister : Option Bool
  exemptFromAccountingRecords : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkAgriculturalLeaseNeedsEvidence (st : Art84AgriculturalLeaseStatus)
    (missing : List FactKey := []) : Art84AgriculturalLeasePaymentResult :=
  { status := st
    inKindPriceSource := .undetermined
    cashGrossBani := none
    inKindGrossBani := none
    totalGrossBani := none
    flatDeductionRateRat := none
    flatDeduction20Bani := none
    netIncomeBani := none
    pitRateRat := none
    pitExactBani := none
    pitWithheldArt66Bani := none
    withheldFinalByPayer := none
    requiresD212ForRentPit := none
    remittanceDueDay := none
    revisedPriceEffectiveDay := none
    initialCouncilDecisionTimely := none
    initialDgrfpTransmissionTimely := none
    exemptFromFiscalRegister := none
    exemptFromAccountingRecords := none
    missingFacts := missing }

private def art84AgriculturalLeaseItemMissingFacts (st : Art84AgriculturalLeaseStatus)
    (idx : Nat) : List FactKey :=
  match st with
  | .needsInitialCouncilPrice =>
      [.inputFact "f_in_kind_items_initial_council_price_lei" [idx]]
  | .needsRevisedPriceCommunicationDate =>
      [.inputFact "f_in_kind_items_revised_communicated_to_dgrfp_date" [idx]]
  | .needsRevisedCouncilPrice =>
      [.inputFact "f_in_kind_items_revised_council_price_lei" [idx]]
  | _ => []

private inductive AgriculturalLeaseItemEval where
  | ok (valBani : Nat) (usedInitial usedRevised : Bool) (revEff : Option Day)
       (issuedTimely transTimely : Option Bool)
  | missing (st : Art84AgriculturalLeaseStatus) (idx : Nat)
  | conflict (scopeId : Nat)

private def evalOneAgriculturalLeaseItem (paymentDay : Day) (paymentYear : Int) (idx : Nat)
    (it : Art84AgriculturalLeaseInKindItem) : AgriculturalLeaseItemEval :=
  let yearStart := ymd paymentYear 1 1
  let yearEnd := ymd paymentYear 12 31
  let badChrono : Bool :=
    match it.initialDecisionIssuedDay, it.initialTransmittedToDgrfpDay with
    | some iDay, some tDay => decide (tDay < iDay)
    | _, _ => false
  if it.quantityUnits == 0 then
    .ok 0 false false none none none
  else if badChrono then
    .conflict scopeIdArt84InvalidCouncilChronology
  else if it.initialDecisionIssuedDay.any (fun d =>
      paymentDay < d || it.revisedCommunicatedToDgrfpDay.any (· < d)) then
    .conflict scopeIdArt84PriceBeforeDecision
  else
    let badRevComm : Bool :=
      match it.revisedCommunicatedToDgrfpDay with
      | some cDay => decide (cDay < yearStart || yearEnd < cDay)
      | none => false
    if badRevComm then
      .conflict scopeIdArt84RevisedCommOutsideYear
    else
      let issuedTimely := it.initialDecisionIssuedDay.map (fun d => decide (d < yearStart))
      let transTimely := it.initialTransmittedToDgrfpDay.map (fun d => decide (d < yearStart))
      let effective := it.revisedCommunicatedToDgrfpDay.map firstDayOfNextMonth
      if effective == none && it.revisedCouncilPriceBani.isSome then
        .missing .needsRevisedPriceCommunicationDate idx
      else if effective.any (· ≤ paymentDay) then
        match it.revisedCouncilPriceBani with
        | none => .missing .needsRevisedCouncilPrice idx
        | some price => .ok (it.quantityUnits * price) false true effective issuedTimely transTimely
      else
        match it.initialCouncilPriceBani with
        | none => .missing .needsInitialCouncilPrice idx
        | some price => .ok (it.quantityUnits * price) true false effective issuedTimely transTimely

private def combineTimely (a b : Option Bool) : Option Bool :=
  match a, b with
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | some true, none | none, some true => none
  | none, none => none

private def evalAgriculturalLeaseItems (paymentDay : Day) (paymentYear : Int) (idx : Nat := 0) :
    List Art84AgriculturalLeaseInKindItem → AgriculturalLeaseItemEval
  | [] => .ok 0 false false none none none
  | it :: rest =>
      match evalOneAgriculturalLeaseItem paymentDay paymentYear idx it with
      | .conflict sid => .conflict sid
      | .missing st missIdx =>
          -- Still check remaining items for hard conflicts first so impossible dates are never masked.
          match evalAgriculturalLeaseItems paymentDay paymentYear (idx + 1) rest with
          | .conflict sid => .conflict sid
          | _ => .missing st missIdx
      | .ok v1 uI1 uR1 eff1 iT1 tT1 =>
          match evalAgriculturalLeaseItems paymentDay paymentYear (idx + 1) rest with
          | .conflict sid => .conflict sid
          | .missing st missIdx => .missing st missIdx
          | .ok v2 uI2 uR2 eff2 iT2 tT2 =>
              let hasPos1 := uI1 || uR1
              let hasPos2 := uI2 || uR2
              let combinedIssued :=
                if !hasPos1 then iT2
                else if !hasPos2 then iT1
                else combineTimely iT1 iT2
              let combinedTrans :=
                if !hasPos1 then tT2
                else if !hasPos2 then tT1
                else combineTimely tT1 tT2
              let combinedEff :=
                match eff1, eff2 with
                | some d1, some d2 => some (if d1 ≤ d2 then d1 else d2)
                | some d1, none => some d1
                | none, some d2 => some d2
                | none, none => none
              .ok (v1 + v2) (uI1 || uI2) (uR1 || uR2) combinedEff combinedIssued combinedTrans

/-- `Art. 84(4), (5), (6), (7), (8), (9), (10)` (+ `CPF Art. 75` & `Art. 155(2)`):
    Computes agricultural lease gross income from cash, products valued at council or CGMB average prices
    and additional owner expenses and investments (HG IV point 20). Applies `Art. 84(6)` price revisions from
    the 1st of the month following DGRFP communication, checks `Art. 84(5)` pre-year-start adoption and transmission
    deadlines, deducts 20% at each payment, withholds 10% final tax (Art. 66 rounded), computes the state-budget
    remittance deadline (25th of next month, Dec 21/preceding working day for November), and confirms REF/accounting
    exemption. -/
def evalArt84AgriculturalLease (f : Art84AgriculturalLeasePaymentFacts) : Verdict Art84AgriculturalLeasePaymentResult :=
  if f.paymentDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if f.fromPersonalPatrimony == some false then
    .blocked (.outOfScope scopeIdArt84NotPersonalPatrimony)
  else
    let (paymentYear, _, _) := Core.dayToYmd f.paymentDay
    match evalAgriculturalLeaseItems f.paymentDay paymentYear 0 f.inKindItems with
    | .conflict sid => .blocked (.conflict sid 84)
    | .missing st missIdx =>
        if f.fromPersonalPatrimony == none then
          .value (mkAgriculturalLeaseNeedsEvidence .needsPersonalPatrimonyEvidence
            [.inputFact "f_from_personal_patrimony" []])
        else
          .value (mkAgriculturalLeaseNeedsEvidence st (art84AgriculturalLeaseItemMissingFacts st missIdx))
    | .ok inKindBani usedInitial usedRevised revEff issuedTimely transTimely =>
        if f.fromPersonalPatrimony == none then
          .value (mkAgriculturalLeaseNeedsEvidence .needsPersonalPatrimonyEvidence
            [.inputFact "f_from_personal_patrimony" []])
        else
          Core.Verdict.bind (monthly25DueDateVerdict f.paymentDay) fun remitDue =>
            let cashRat : Rat := (f.cashReceivedBani : Rat)
            let inKindRat : Rat := (inKindBani : Rat)
            let totalGross : Rat := cashRat + inKindRat + (f.additionalCostsAndInvestmentsBani : Rat)
            let ded20 := flatDeduction20 totalGross
            let net := netAfter20 totalGross
            let pit := pit10 net
            let pSrc : Art84AgriculturalLeasePriceSource :=
              match usedInitial, usedRevised with
              | false, false => .notApplicableCashOnly
              | true, false => .initialAnnualPrice
              | false, true => .revisedMidYearPrice
              | true, true => .mixedInitialAndRevised
            .value {
              status := .computed
              inKindPriceSource := pSrc
              cashGrossBani := some cashRat
              inKindGrossBani := some inKindRat
              totalGrossBani := some totalGross
              flatDeductionRateRat := some flatDeduction20RateRat
              flatDeduction20Bani := some ded20
              netIncomeBani := some net
              pitRateRat := some pit10RateRat
              pitExactBani := some pit
              pitWithheldArt66Bani := some (roundArt66HalfDownRat pit)
              withheldFinalByPayer := some true
              requiresD212ForRentPit := some false
              remittanceDueDay := some remitDue
              revisedPriceEffectiveDay := revEff
              initialCouncilDecisionTimely := issuedTimely
              initialDgrfpTransmissionTimely := transTimely
              exemptFromFiscalRegister := some true
              exemptFromAccountingRecords := some true }

/-!
## 7. Rule 3: `Art. 84^1(1)-(9)` — Legal-Entity & Accounting-Entity Rental Income
-/

/-- Payment mode determining whether standard withholding (`Art. 84^1(3)-(6)`) or the landlord D212
    exception (`Art. 84^1(8)` + payer `Art. 84^1(9)` Form 205) governs. -/
inductive Art84s1PaymentMode where
  | monetaryLei (cashRentBani : Nat)
  | monetaryFxInLei (fxRentMinor : Nat) (bnrPrevDayRate : Option BnrRate) (rateDay : Option Day)
  | mixedCashAndInKind (cashRentBani : Nat) (inKindValueBani : Option Nat)
  | exclusivelyInKind (inKindValueBani : Option Nat)
  | guaranteeAppliedLei (guaranteeAppliedBani : Nat)
  | guaranteeAppliedFxInLei (fxRentMinor : Nat) (bnrPrevDayRate : Option BnrRate) (rateDay : Option Day)
deriving Repr

/-- Typed status for `evalArt84s1LegalEntityRental`. -/
inductive Art84s1RentalStatus where
  | withholdingAppliedArt84s1
  | landlordSelfAssessmentArt84s1_8
  | needsPayerAccountingStatus
  | needsPersonalPatrimonyEvidence
  | needsBnrPrevDayRateOrDate
  | needsInKindValuation
  | needsOtherAnnualExceptionGross
deriving DecidableEq, Repr

/-- Input facts for one dated legal-entity / accounting-entity rental event under `Art. 84^1(1)-(9)`. -/
structure Art84s1RentalFacts where
  paymentOrEventDay : Day
  payerKeepsAccountingRecords : Option Bool
  fromPersonalPatrimony : Option Bool
  isAgriculturalLease : Bool
  isShortTermRoomRental : Bool
  paymentMode : Art84s1PaymentMode
  landlordExpensesPaidByTenantBani : Nat
  /-- All other Art. 84^1(8) gross amounts for this source and year, excluding withheld payments. -/
  otherAnnualExceptionGrossBani : Option Nat := none
deriving Repr

/-- Result of `evalArt84s1LegalEntityRental`. -/
structure Art84s1RentalResult where
  status : Art84s1RentalStatus
  grossIncomeBani : Option Rat
  flatDeductionRateRat : Option Rat
  flatDeduction20Bani : Option Rat
  netIncomeBani : Option Rat
  pitRateRat : Option Rat
  pitExactBani : Option Rat
  pitDueArt66Bani : Option Int
  netPayableAfterWithholdingBani : Option Rat
  withheldFinalByPayer : Option Bool
  requiresD212ForRentPit : Option Bool
  payerRemittanceDueDay : Option Day
  landlordD212DueDay : Option Day
  payerAnnualArt132s2DueDay : Option Day
  payerMustIssueCertificateOnRequest : Option Bool
  exemptFromFiscalRegister : Option Bool
  exemptFromAccountingRecords : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkArt84s1NeedsEvidence (st : Art84s1RentalStatus)
    (missing : List FactKey := []) : Art84s1RentalResult :=
  { status := st
    grossIncomeBani := none
    flatDeductionRateRat := none
    flatDeduction20Bani := none
    netIncomeBani := none
    pitRateRat := none
    pitExactBani := none
    pitDueArt66Bani := none
    netPayableAfterWithholdingBani := none
    withheldFinalByPayer := none
    requiresD212ForRentPit := none
    payerRemittanceDueDay := none
    landlordD212DueDay := none
    payerAnnualArt132s2DueDay := none
    payerMustIssueCertificateOnRequest := none
    exemptFromFiscalRegister := none
    exemptFromAccountingRecords := none
    missingFacts := missing }

private def isArt84s1ExceptionMode : Art84s1PaymentMode → Bool
  | .exclusivelyInKind _ | .guaranteeAppliedLei _ | .guaranteeAppliedFxInLei _ _ _ => true
  | .monetaryLei _ | .monetaryFxInLei _ _ _ | .mixedCashAndInKind _ _ => false

/-- `Art. 84^1(1)-(9)` (+ `Art. 122(3)`, `Art. 132(2)-(3)`, `CPF Art. 75` & `Art. 155(2)`):
    Evaluates personal-patrimony rental income paid by legal persons or other accounting entities
    (excluding agricultural leases and short-term room rentals). Validates `Art. 84^1(2)` preceding-day
    BNR FX dates within the supported holiday calendar, separates standard withholding (`(3)-(6)`, including
    mixed cash+in-kind payments) from the `Art. 84^1(8)` exception (exclusively in-kind rent
    or guarantee applied to rent), computes 20% lump-sum deduction, net income, 10% tax, monthly CPF Art. 155(2)
    remittance or annual D212 May 25 deadlines, annual `Art. 132(2)` Form 205 deadlines, certificate-on-request
    duties (`(4)`), and recipient REF/accounting exemptions (`(7)`). -/
def evalArt84s1LegalEntityRental (f : Art84s1RentalFacts) : Verdict Art84s1RentalResult :=
  if f.paymentOrEventDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if f.isAgriculturalLease then
    .blocked (.outOfScope scopeIdArt84s1AgriculturalLeaseExcluded)
  else if f.isShortTermRoomRental then
    if f.paymentOrEventDay < ymd 2026 1 1 then .blocked (.missing [.historicalText 85 1]) -- statutory-date: Legea nr. 239/2025 Art. XII pct. 10, Art. XIII(2)(b)
    else .blocked (.outOfScope scopeIdArt84s1ShortTermExcluded)
  else if f.payerKeepsAccountingRecords == some false then
    .blocked (.outOfScope scopeIdArt84s1NotAccountingEntity)
  else if f.fromPersonalPatrimony == some false then
    .blocked (.outOfScope scopeIdArt84s1NotPersonalPatrimony)
  else if !isArt84s1ExceptionMode f.paymentMode && f.otherAnnualExceptionGrossBani.getD 0 > 0 then
    .blocked (.conflict scopeIdArt84s1AnnualAmountOnWithholding 8401)
  else
    let badMixed :=
      match f.paymentMode with
      | .mixedCashAndInKind cash (some ik) => cash == 0 || ik == 0
      | .mixedCashAndInKind cash none => cash == 0
      | _ => false
    if badMixed then
      .blocked (.conflict scopeIdArt84s1InvalidMixedAmounts 8401)
    else
      let badRateDay :=
        match f.paymentMode with
        | .monetaryFxInLei _ _ (some rDay) => rDay != f.paymentOrEventDay - 1
        | .guaranteeAppliedFxInLei _ _ (some rDay) => rDay != f.paymentOrEventDay - 1
        | _ => false
      if badRateDay then
        .blocked (.conflict scopeIdArt84s1InvalidRateDay 8401)
      else if f.payerKeepsAccountingRecords == none then
        .value (mkArt84s1NeedsEvidence .needsPayerAccountingStatus
          [.inputFact "f_payer_keeps_accounting_records" []])
      else if f.fromPersonalPatrimony == none then
        .value (mkArt84s1NeedsEvidence .needsPersonalPatrimonyEvidence
          [.inputFact "f_from_personal_patrimony" []])
      else
        let (eventYearInt, _, _) := Core.dayToYmd f.paymentOrEventDay
        let incomeYear : Nat := eventYearInt.toNat
        let exception := isArt84s1ExceptionMode f.paymentMode
        let resolveRent : Rat ⊕ (Art84s1RentalStatus × List FactKey) :=
          match f.paymentMode with
          | .monetaryLei c | .guaranteeAppliedLei c => .inl (c : Rat)
          | .monetaryFxInLei fx rate day =>
            match rate, day with
            | some r, some _ => .inl (fxCentsToBaniRat fx r)
            | _, _ =>
                if fx == 0 then .inl 0
                else .inr (.needsBnrPrevDayRateOrDate,
                  (if rate.isNone then [.inputFact "f_payment_mode_monetary_fx_in_lei_bnr_prev_day_rate" []] else []) ++
                  (if day.isNone then [.inputFact "f_payment_mode_monetary_fx_in_lei_rate_date" []] else []))
          | .guaranteeAppliedFxInLei fx rate day =>
            match rate, day with
            | some r, some _ => .inl (fxCentsToBaniRat fx r)
            | _, _ =>
                if fx == 0 then .inl 0
                else .inr (.needsBnrPrevDayRateOrDate,
                  (if rate.isNone then [.inputFact "f_payment_mode_guarantee_applied_fx_in_lei_bnr_prev_day_rate" []] else []) ++
                  (if day.isNone then [.inputFact "f_payment_mode_guarantee_applied_fx_in_lei_rate_date" []] else []))
          | .mixedCashAndInKind c (some ik) => .inl ((c : Rat) + (ik : Rat))
          | .exclusivelyInKind (some ik) => .inl (ik : Rat)
          | .mixedCashAndInKind _ none =>
              .inr (.needsInKindValuation, [.inputFact "f_payment_mode_mixed_cash_and_in_kind_in_kind_value_lei" []])
          | .exclusivelyInKind none =>
              .inr (.needsInKindValuation, [.inputFact "f_payment_mode_exclusively_in_kind_in_kind_value_lei" []])
        match resolveRent with
        | .inr (missSt, missKeys) => .value (mkArt84s1NeedsEvidence missSt missKeys)
        | .inl rentGrossRat =>
            -- Withholding is per payment. The landlord assesses the entire source once per year.
            let gross := rentGrossRat + (f.landlordExpensesPaidByTenantBani : Rat) +
              (f.otherAnnualExceptionGrossBani.getD 0 : Rat)
            let ded20 := flatDeduction20 gross
            let net := netAfter20 gross
            let pit := pit10 net
            let pitRounded := roundArt66HalfDownRat pit
            if exception then
              Core.Verdict.bind (d212AnnualDueDateVerdict (incomeYear : Int)) fun d212Due =>
                Core.Verdict.bind (art132s2AnnualDueDateVerdict incomeYear) fun form205Due =>
                  let known := {
                    (mkArt84s1NeedsEvidence .needsOtherAnnualExceptionGross
                      [.inputFact "f_other_annual_exception_gross_lei" []]) with
                    withheldFinalByPayer := some false
                    requiresD212ForRentPit := some true
                    landlordD212DueDay := some d212Due
                    payerAnnualArt132s2DueDay := some form205Due
                    payerMustIssueCertificateOnRequest := some false
                    exemptFromFiscalRegister := some true
                    exemptFromAccountingRecords := some true }
                  if f.otherAnnualExceptionGrossBani.isNone then .value known
                  else .value { known with
                    status := .landlordSelfAssessmentArt84s1_8
                    grossIncomeBani := some gross
                    flatDeductionRateRat := some flatDeduction20RateRat
                    flatDeduction20Bani := some ded20
                    netIncomeBani := some net
                    pitRateRat := some pit10RateRat
                    pitExactBani := some pit
                    pitDueArt66Bani := some pitRounded
                    missingFacts := [] }
            else
              Core.Verdict.bind (monthly25DueDateVerdict f.paymentOrEventDay) fun remitDue =>
                Core.Verdict.bind (art132s2AnnualDueDateVerdict incomeYear) fun form205Due =>
                  -- The cash balance excludes tenant-paid costs and the value of in-kind rent.
                  let cash : Rat := match f.paymentMode with
                    | .mixedCashAndInKind c _ => (c : Rat)
                    | _ => rentGrossRat
                  let netPayable :=
                    if (pitRounded : Rat) ≤ cash then some (cash - (pitRounded : Rat)) else none
                  .value {
                    status := .withholdingAppliedArt84s1
                    grossIncomeBani := some gross
                    flatDeductionRateRat := some flatDeduction20RateRat
                    flatDeduction20Bani := some ded20
                    netIncomeBani := some net
                    pitRateRat := some pit10RateRat
                    pitExactBani := some pit
                    pitDueArt66Bani := some pitRounded
                    netPayableAfterWithholdingBani := netPayable
                    withheldFinalByPayer := some true
                    requiresD212ForRentPit := some false
                    payerRemittanceDueDay := some remitDue
                    landlordD212DueDay := none
                    payerAnnualArt132s2DueDay := some form205Due
                    payerMustIssueCertificateOnRequest := some true
                    exemptFromFiscalRegister := some true
                    exemptFromAccountingRecords := some true }

/-!
## 8. Rule 4: `Art. 84(10)` & `Art. 84^1(4), (7), (9)` — Rental Register, Accounting & Annual Filing Matrix
-/

/-- Rental or short-term accommodation category for register, accounting, and annual filing obligations. -/
inductive Art84ArrangementKind where
  | ordinaryIndividualTenant
  | agriculturalLease
  | legalEntityCashOrMixed
  | legalEntityExclusivelyInKind
  | legalEntityGuaranteeApplied
  | shortTermRooms1To7Art85
  | shortTermOver7OrTourismArt68s3
deriving DecidableEq, Repr

/-- Fiscal records register (`Registrul de evidență fiscală`) obligation across rental regimes. -/
inductive Art84FiscalRegisterObligation where
  | exemptArt84_10
  | exemptArt84s1_7
  | revenueSectionOnlyArt85_7
  | revenueSectionOnlyArt68s3_7
  | undetermined
deriving DecidableEq, Repr

/-- Annual/periodic payer declaration regime (`Art. 132(2)-(3)` & `Art. 84^1(9)`). -/
inductive Art84PayerAnnualFilingKind where
  | noneLandlordSelfAssessed
  | d112AgriculturalLeaseArt132_2
  | form205WithholdingArt132_2
  | form205InKindOrGuaranteeArt84s1_9
  | undetermined
deriving DecidableEq, Repr

/-- Status for `evalArt84RentalRecordsAndFiling`. -/
inductive Art84RecordsFilingStatus where
  | determined
deriving DecidableEq, Repr

/-- Input facts for `evalArt84RentalRecordsAndFiling`. -/
structure Art84RecordsFilingFacts where
  incomeYear : Nat
  arrangement : Art84ArrangementKind
  /-- Optional event date in `incomeYear`. -/
  eventDay : Option Day
deriving DecidableEq, Repr

/-- Result of `evalArt84RentalRecordsAndFiling`. -/
structure Art84RecordsFilingResult where
  status : Art84RecordsFilingStatus
  fiscalRegisterObligation : Art84FiscalRegisterObligation
  exemptFromFiscalRegister : Option Bool
  exemptFromAccountingRecords : Option Bool
  accommodationOccupancySheetRequired : Option Bool
  landlordMustFileD212ForPit : Option Bool
  landlordD212DueDay : Option Day
  payerAnnualFilingType : Art84PayerAnnualFilingKind
  payerAnnualArt132s2DueDay : Option Day
  payerMustIssueCertificateOnRequest : Option Bool
deriving DecidableEq, Repr

/-- `Art. 84(10)` & `Art. 84^1(4), (7), (9)` (+ `Art. 85(7)-(8)`, `Art. 68^3(7)-(8)`, `Art. 122(3)`, `Art. 132(2)-(3)`):
    Determines whether a rental income recipient is exempt from the Fiscal Records Register and accounting
    records (distinguishing the revenue-section-only register and occupancy sheet required for short-term rooms),
    whether the landlord files D212 for income tax, and whether the payer files D112 or annual Form 205 (`Art. 132(2)`)
    and must issue a withholding certificate on request (`Art. 84^1(4)`). -/
def evalArt84RentalRecordsAndFiling (f : Art84RecordsFilingFacts) : Verdict Art84RecordsFilingResult :=
  if f.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else
    let badEventDay :=
      match f.eventDay with
      | none => false
      | some d => d < ymd (f.incomeYear : Int) 1 1 || ymd (f.incomeYear : Int) 12 31 < d
    if badEventDay then
      .blocked (.conflict scopeIdArt84EventDayOutsideIncomeYear 84)
    else
      match f.arrangement with
      | .shortTermRooms1To7Art85 =>
          if f.incomeYear < 2026 then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 10, Art. XIII(2)(b) (Art. 85)
            .blocked (.missing [.historicalText 85 1])
          else
            Core.Verdict.bind (d212AnnualDueDateVerdict (f.incomeYear : Int)) fun d212Due =>
              .value {
                status := .determined
                fiscalRegisterObligation := .revenueSectionOnlyArt85_7
                exemptFromFiscalRegister := some false
                exemptFromAccountingRecords := some true
                accommodationOccupancySheetRequired := some true
                landlordMustFileD212ForPit := some true
                landlordD212DueDay := some d212Due
                payerAnnualFilingType := .noneLandlordSelfAssessed
                payerAnnualArt132s2DueDay := none
                payerMustIssueCertificateOnRequest := some false }
      | .shortTermOver7OrTourismArt68s3 =>
          if f.incomeYear < 2026 then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 5, Art. XIII(2)(b) (Art. 68^3)
            .blocked (.missing [.historicalText 85 1])
          else
            Core.Verdict.bind (d212AnnualDueDateVerdict (f.incomeYear : Int)) fun d212Due =>
              .value {
                status := .determined
                fiscalRegisterObligation := .revenueSectionOnlyArt68s3_7
                exemptFromFiscalRegister := some false
                exemptFromAccountingRecords := some true
                accommodationOccupancySheetRequired := some true
                landlordMustFileD212ForPit := some true
                landlordD212DueDay := some d212Due
                payerAnnualFilingType := .noneLandlordSelfAssessed
                payerAnnualArt132s2DueDay := none
                payerMustIssueCertificateOnRequest := some false }
      | .ordinaryIndividualTenant =>
          Core.Verdict.bind (d212AnnualDueDateVerdict (f.incomeYear : Int)) fun d212Due =>
            .value {
              status := .determined
              fiscalRegisterObligation := .exemptArt84_10
              exemptFromFiscalRegister := some true
              exemptFromAccountingRecords := some true
              accommodationOccupancySheetRequired := some false
              landlordMustFileD212ForPit := some true
              landlordD212DueDay := some d212Due
              payerAnnualFilingType := .noneLandlordSelfAssessed
              payerAnnualArt132s2DueDay := none
              payerMustIssueCertificateOnRequest := some false }
      | .agriculturalLease =>
          .value {
            status := .determined
            fiscalRegisterObligation := .exemptArt84_10
            exemptFromFiscalRegister := some true
            exemptFromAccountingRecords := some true
            accommodationOccupancySheetRequired := some false
            landlordMustFileD212ForPit := some false
            landlordD212DueDay := none
            payerAnnualFilingType := .d112AgriculturalLeaseArt132_2
            payerAnnualArt132s2DueDay := none
            payerMustIssueCertificateOnRequest := some false }
      | .legalEntityCashOrMixed =>
          Core.Verdict.bind (art132s2AnnualDueDateVerdict f.incomeYear) fun form205Due =>
            .value {
              status := .determined
              fiscalRegisterObligation := .exemptArt84s1_7
              exemptFromFiscalRegister := some true
              exemptFromAccountingRecords := some true
              accommodationOccupancySheetRequired := some false
              landlordMustFileD212ForPit := some false
              landlordD212DueDay := none
              payerAnnualFilingType := .form205WithholdingArt132_2
              payerAnnualArt132s2DueDay := some form205Due
              payerMustIssueCertificateOnRequest := some true }
      | .legalEntityExclusivelyInKind | .legalEntityGuaranteeApplied =>
          Core.Verdict.bind (d212AnnualDueDateVerdict (f.incomeYear : Int)) fun d212Due =>
            Core.Verdict.bind (art132s2AnnualDueDateVerdict f.incomeYear) fun form205Due =>
              .value {
                status := .determined
                fiscalRegisterObligation := .exemptArt84s1_7
                exemptFromFiscalRegister := some true
                exemptFromAccountingRecords := some true
                accommodationOccupancySheetRequired := some false
                landlordMustFileD212ForPit := some true
                landlordD212DueDay := some d212Due
                payerAnnualFilingType := .form205InKindOrGuaranteeArt84s1_9
                payerAnnualArt132s2DueDay := some form205Due
                payerMustIssueCertificateOnRequest := some false }

/-!
## 9. Kernel-Checked Boundary & Regression Theorems
-/

/-- Verifies `Art. 84(1)-(3^1)` ordinary rental: accrual with tenant-paid landlord expenses,
    FX monthly conversion at BNR annual average rate, co-ownership 1/3 split, category exclusions,
    and missing-evidence states returning `none` instead of `0%`/`No`. -/
theorem art84_ordinary_rental_checks :
    -- (1) FX monthly rent: 500 EUR/mo * 12 mo at 4.9746 RON/EUR = 29,847.60 lei + 1,000 lei tenant-paid landlord repair
    --     = 30,847.60 lei gross -> 20% ded = 6,169.52 lei -> net = 24,678.08 lei -> 10% PIT = 2,467.808 lei -> Art. 66 rounded = 2,468 lei.
    (match evalArt84OrdinaryRentalAnnual {
        incomeYear := 2025, fromPersonalPatrimony := some true,
        isPaidByAccountingEntity := false, isAgriculturalLease := false,
        isShortTermRoomRental := false, isIndependentActivity := false,
        rentDenomination := .fxMonthlyContractual 50000 12 0 (some ⟨49746, by decide⟩),
        actualCashCollectedInYearBani := some 1500000,
        hasInKindRent := false, inKindAgreedLeiValueBani := none,
        landlordExpensesPaidByTenantBani := 100000, repairOffsetIncludedInRentBani := some 0,
        tenantImprovementsValueBani := 0,
        coOwnershipShareNum := 1, coOwnershipShareDen := 1 } with
      | .value r =>
          r.status == .computed &&
          r.contractGrossTotalBani == some 3084760 &&
          r.flatDeduction20Bani == some 616952 &&
          r.taxpayerNetIncomeBani == some 2467808 &&
          r.pitDueArt66Bani == some 246800 &&
          r.d212DeadlineDay == some (ymd 2026 5 25) &&
          r.exemptFromFiscalRegister == some true &&
          r.exemptFromAccountingRecords == some true
      | _ => false) = true ∧
    -- (2) Co-ownership 1/3 share of 30,000 lei gross -> 10,000 lei gross share -> 8,000 lei net -> 800 lei PIT.
    (match evalArt84OrdinaryRentalAnnual {
        incomeYear := 2029, fromPersonalPatrimony := some true,
        isPaidByAccountingEntity := false, isAgriculturalLease := false,
        isShortTermRoomRental := false, isIndependentActivity := false,
        rentDenomination := .leiContractual 3000000,
        actualCashCollectedInYearBani := some 0,
        hasInKindRent := false, inKindAgreedLeiValueBani := none,
        landlordExpensesPaidByTenantBani := 0, tenantImprovementsValueBani := 0,
        coOwnershipShareNum := 1, coOwnershipShareDen := 3 } with
      | .value r =>
          r.taxpayerGrossShareBani == some 1000000 &&
          r.taxpayerNetIncomeBani == some 800000 &&
          r.pitDueArt66Bani == some 80000 &&
          r.d212DeadlineDay == some (ymd 2030 5 27)
      | _ => false) = true ∧
    -- (3) Missing BNR annual average rate returns needsBnrAnnualAverageRate with all rates/totals none.
    (match evalArt84OrdinaryRentalAnnual {
        incomeYear := 2025, fromPersonalPatrimony := some true,
        isPaidByAccountingEntity := false, isAgriculturalLease := false,
        isShortTermRoomRental := false, isIndependentActivity := false,
        rentDenomination := .fxMonthlyContractual 50000 12 0 none,
        actualCashCollectedInYearBani := none,
        hasInKindRent := false, inKindAgreedLeiValueBani := none,
        landlordExpensesPaidByTenantBani := 0, tenantImprovementsValueBani := 0,
        coOwnershipShareNum := 1, coOwnershipShareDen := 1 } with
      | .value r =>
          r.status == .needsBnrAnnualAverageRate &&
          r.flatDeductionRateRat == none &&
          r.pitRateRat == none &&
          r.requiresD212ByLandlord == none
      | _ => false) = true ∧
    -- (4) Short-term room rental and accounting-entity payer are explicitly excluded.
    evalArt84OrdinaryRentalAnnual {
        incomeYear := 2026, fromPersonalPatrimony := some true,
        isPaidByAccountingEntity := false, isAgriculturalLease := false,
        isShortTermRoomRental := true, isIndependentActivity := false,
        rentDenomination := .leiContractual 1000000,
        actualCashCollectedInYearBani := none,
        hasInKindRent := false, inKindAgreedLeiValueBani := none,
        landlordExpensesPaidByTenantBani := 0, tenantImprovementsValueBani := 0,
        coOwnershipShareNum := 1, coOwnershipShareDen := 1 } = .blocked (.outOfScope scopeIdArt84ShortTermRoomExclusion) ∧
    evalArt84OrdinaryRentalAnnual {
        incomeYear := 2026, fromPersonalPatrimony := some true,
        isPaidByAccountingEntity := true, isAgriculturalLease := false,
        isShortTermRoomRental := false, isIndependentActivity := false,
        rentDenomination := .leiContractual 1000000,
        actualCashCollectedInYearBani := none,
        hasInKindRent := false, inKindAgreedLeiValueBani := none,
        landlordExpensesPaidByTenantBani := 0, tenantImprovementsValueBani := 0,
        coOwnershipShareNum := 1, coOwnershipShareDen := 1 } = .blocked (.outOfScope scopeIdArt84PaidByAccountingEntity) := by
  decide +kernel

/-- Verifies `Art. 84(4)-(10)` agricultural lease (`arendă`): in-kind valuation via county council
    average prices, `Art. 84(6)` 1st-of-next-month revision switch (before vs on/after July 1),
    `Art. 84(5)` pre-year-start deadline check, and `CPF Art. 155(2)` Nov -> Dec 19 (2025) / Dec 21 (2026). -/
theorem art84_agricultural_lease_checks :
    let item : Art84AgriculturalLeaseInKindItem := {
      quantityUnits := 1000
      initialCouncilPriceBani := some 100
      initialDecisionIssuedDay := some (ymd 2025 12 10)
      initialTransmittedToDgrfpDay := some (ymd 2025 12 20)
      revisedCouncilPriceBani := some 120
      revisedCommunicatedToDgrfpDay := some (ymd 2026 6 15) }
    -- (1) Payment on 2026-06-30 (day BEFORE 2026-07-01 effective date) still uses initial price 100 bani/kg -> 1,000 lei in-kind + 500 lei cash = 1,500 lei gross -> 1,200 lei net -> 120 lei PIT; due 2026-07-27 (Jul 25 is Sat).
    (match evalArt84AgriculturalLease {
        paymentDay := ymd 2026 6 30, fromPersonalPatrimony := some true,
        additionalCostsAndInvestmentsBani := 0, cashReceivedBani := 50000, inKindItems := [item] } with
      | .value r =>
          r.status == .computed &&
          r.inKindPriceSource == .initialAnnualPrice &&
          r.inKindGrossBani == some 100000 &&
          r.totalGrossBani == some 150000 &&
          r.netIncomeBani == some 120000 &&
          r.pitWithheldArt66Bani == some 12000 &&
          r.revisedPriceEffectiveDay == some (ymd 2026 7 1) &&
          r.initialCouncilDecisionTimely == some true &&
          r.initialDgrfpTransmissionTimely == some true &&
          r.remittanceDueDay == some (ymd 2026 7 27)
      | _ => false) = true ∧
    -- (2) Payment on 2026-07-01 (ON effective date) uses revised price 120 bani/kg -> 1,200 lei in-kind + 500 lei cash = 1,700 lei gross -> 1,360 lei net -> 136 lei PIT; due 2026-08-25.
    (match evalArt84AgriculturalLease {
        paymentDay := ymd 2026 7 1, fromPersonalPatrimony := some true,
        additionalCostsAndInvestmentsBani := 0, cashReceivedBani := 50000, inKindItems := [item] } with
      | .value r =>
          r.status == .computed &&
          r.inKindPriceSource == .revisedMidYearPrice &&
          r.inKindGrossBani == some 120000 &&
          r.totalGrossBani == some 170000 &&
          r.netIncomeBani == some 136000 &&
          r.pitWithheldArt66Bani == some 13600 &&
          r.remittanceDueDay == some (ymd 2026 8 25)
      | _ => false) = true ∧
    -- (3) November 2025 cash arenda payment -> CPF Art. 155(2) Dec 21 is Sunday -> 2025-12-19 (Friday);
    --     November 2026 cash arenda payment -> 2026-12-21 (Monday).
    (match evalArt84AgriculturalLease {
        paymentDay := ymd 2025 11 20, fromPersonalPatrimony := some true,
        additionalCostsAndInvestmentsBani := 0, cashReceivedBani := 200000, inKindItems := [] } with
      | .value r => r.remittanceDueDay == some (ymd 2025 12 19) && r.inKindPriceSource == .notApplicableCashOnly
      | _ => false) = true ∧
    (match evalArt84AgriculturalLease {
        paymentDay := ymd 2026 11 20, fromPersonalPatrimony := some true,
        additionalCostsAndInvestmentsBani := 0, cashReceivedBani := 200000, inKindItems := [] } with
      | .value r => r.remittanceDueDay == some (ymd 2026 12 21)
      | _ => false) = true ∧
    -- (4) Missing initial council price returns needsInitialCouncilPrice with none totals/rates.
    (match evalArt84AgriculturalLease {
        paymentDay := ymd 2026 5 10, fromPersonalPatrimony := some true,
        additionalCostsAndInvestmentsBani := 0, cashReceivedBani := 0,
        inKindItems := [{ quantityUnits := 500, initialCouncilPriceBani := none,
                          initialDecisionIssuedDay := none, initialTransmittedToDgrfpDay := none,
                          revisedCouncilPriceBani := none, revisedCommunicatedToDgrfpDay := none }] } with
      | .value r => r.status == .needsInitialCouncilPrice && r.totalGrossBani == none && r.pitRateRat == none
      | _ => false) = true := by
  decide +kernel

/-- Verifies `Art. 84^1(1)-(9)` legal-entity rental: 2027 FX payment (beyond 2025-2026!), invalid FX rate day
    rejected, mixed cash+in-kind stays in withholding, exclusively in-kind & guarantee route to `(8)` D212 + `(9)`
    Form 205 (including leap-year 2028-02-29 & Saturday-rollover 2026-03-02), a payment of 2024 blocked before coverage,
    and November CPF Art. 155(2) Dec 19/21. -/
theorem art84s1_legal_entity_checks :
    -- (1) 2027 EUR-linked payment: 1,000 EUR at 5.0500 RON/EUR on 2027-11-10 (rateDay 2027-11-09)
    --     gross = 5,050 lei -> ded 1,010 -> net 4,040 -> PIT 404 -> net payable 4,646; remit 2027-12-21; Form 205 leap-year 2028-02-29!
    (match evalArt84s1LegalEntityRental {
        paymentOrEventDay := ymd 2027 11 10, payerKeepsAccountingRecords := some true,
        fromPersonalPatrimony := some true, isAgriculturalLease := false, isShortTermRoomRental := false,
        paymentMode := .monetaryFxInLei 100000 (some ⟨50500, by decide⟩) (some (ymd 2027 11 9)),
        landlordExpensesPaidByTenantBani := 0 } with
      | .value r =>
          r.status == .withholdingAppliedArt84s1 &&
          r.grossIncomeBani == some 505000 &&
          r.netIncomeBani == some 404000 &&
          r.pitDueArt66Bani == some 40400 &&
          r.netPayableAfterWithholdingBani == some 464600 &&
          r.payerRemittanceDueDay == some (ymd 2027 12 21) &&
          r.payerAnnualArt132s2DueDay == some (ymd 2028 2 29) &&
          r.payerMustIssueCertificateOnRequest == some true &&
          r.exemptFromFiscalRegister == some true
      | _ => false) = true ∧
    -- (2) Mixed cash + in-kind stays in Art. 84^1(3)-(6) withholding (NOT exclusively in-kind!).
    (match evalArt84s1LegalEntityRental {
        paymentOrEventDay := ymd 2025 11 15, payerKeepsAccountingRecords := some true,
        fromPersonalPatrimony := some true, isAgriculturalLease := false, isShortTermRoomRental := false,
        paymentMode := .mixedCashAndInKind 200000 (some 100000),
        landlordExpensesPaidByTenantBani := 0 } with
      | .value r =>
          r.status == .withholdingAppliedArt84s1 &&
          r.grossIncomeBani == some 300000 &&
          r.netIncomeBani == some 240000 &&
          r.pitDueArt66Bani == some 24000 &&
          r.withheldFinalByPayer == some true &&
          r.payerRemittanceDueDay == some (ymd 2025 12 19) &&
          r.payerAnnualArt132s2DueDay == some (ymd 2026 3 2)
      | _ => false) = true ∧
    -- (3) Guarantee applied to rent in 2025 -> Art. 84^1(8) landlord D212 (2026-05-25) + Art. 84^1(9) Form 205 (2026-03-02).
    (match evalArt84s1LegalEntityRental {
        paymentOrEventDay := ymd 2025 6 10, payerKeepsAccountingRecords := some true,
        fromPersonalPatrimony := some true, isAgriculturalLease := false, isShortTermRoomRental := false,
        paymentMode := .guaranteeAppliedLei 400000, otherAnnualExceptionGrossBani := some 0,
        landlordExpensesPaidByTenantBani := 0 } with
      | .value r =>
          r.status == .landlordSelfAssessmentArt84s1_8 &&
          r.netIncomeBani == some 320000 &&
          r.pitDueArt66Bani == some 32000 &&
          r.withheldFinalByPayer == some false &&
          r.requiresD212ForRentPit == some true &&
          r.payerRemittanceDueDay == none &&
          r.landlordD212DueDay == some (ymd 2026 5 25) &&
          r.payerAnnualArt132s2DueDay == some (ymd 2026 3 2) &&
          r.payerMustIssueCertificateOnRequest == some false
      | _ => false) = true ∧
    -- (4) A payment of 2024 is before coverage.
    evalArt84s1LegalEntityRental {
        paymentOrEventDay := ymd 2024 11 15, payerKeepsAccountingRecords := some true,
        fromPersonalPatrimony := some true, isAgriculturalLease := false, isShortTermRoomRental := false,
        paymentMode := .exclusivelyInKind (some 300000),
        landlordExpensesPaidByTenantBani := 0 } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- (5) Wrong FX rate date (same day as payment instead of day - 1) is rejected with conflict.
    evalArt84s1LegalEntityRental {
        paymentOrEventDay := ymd 2026 4 10, payerKeepsAccountingRecords := some true,
        fromPersonalPatrimony := some true, isAgriculturalLease := false, isShortTermRoomRental := false,
        paymentMode := .monetaryFxInLei 100000 (some ⟨50000, by decide⟩) (some (ymd 2026 4 10)),
        landlordExpensesPaidByTenantBani := 0 } = .blocked (.conflict scopeIdArt84s1InvalidRateDay 8401) := by
  decide +kernel

/-- Only cash can be remitted to the holder. An Art. 84^1(8) amount of 625 bani
    and another 625 bani for the same source produce one annual tax of 100 bani. -/
theorem art84s1_cash_and_annual_rounding :
    let payment : Art84s1RentalFacts := {
      paymentOrEventDay := ymd 2026 3 16, payerKeepsAccountingRecords := some true,
      fromPersonalPatrimony := some true, isAgriculturalLease := false, isShortTermRoomRental := false,
      paymentMode := .monetaryLei 100000, landlordExpensesPaidByTenantBani := 20000 }
    let deposit := { payment with
      paymentMode := .guaranteeAppliedLei 625
      landlordExpensesPaidByTenantBani := 0 }
    (match evalArt84s1LegalEntityRental payment with
      | .value r => r.grossIncomeBani == some 120000 && r.netPayableAfterWithholdingBani == some 90400
      | _ => false) = true ∧
    (match evalArt84s1LegalEntityRental deposit with
      | .value r => r.pitDueArt66Bani == none && r.requiresD212ForRentPit == some true
      | _ => false) = true ∧
    (match evalArt84s1LegalEntityRental { deposit with otherAnnualExceptionGrossBani := some 625 } with
      | .value r => r.pitDueArt66Bani == some 100 && r.withheldFinalByPayer == some false
      | _ => false) = true := by
  decide +kernel

/-- Verifies `Art. 84(10)` & `Art. 84^1(7)` REF/accounting exemptions vs `Art. 85(7)` / `Art. 68^3(7)`
    revenue-register requirements, the coverage start, and post-2032 holiday guard. -/
theorem art84_records_and_holiday_guard_checks :
    (match evalArt84RentalRecordsAndFiling {
        incomeYear := 2026, arrangement := .ordinaryIndividualTenant, eventDay := none } with
      | .value r =>
          r.fiscalRegisterObligation == .exemptArt84_10 &&
          r.exemptFromFiscalRegister == some true &&
          r.exemptFromAccountingRecords == some true &&
          r.landlordMustFileD212ForPit == some true &&
          r.landlordD212DueDay == some (ymd 2027 5 25)
      | _ => false) = true ∧
    (match evalArt84RentalRecordsAndFiling {
        incomeYear := 2026, arrangement := .shortTermRooms1To7Art85, eventDay := none } with
      | .value r =>
          r.fiscalRegisterObligation == .revenueSectionOnlyArt85_7 &&
          r.exemptFromFiscalRegister == some false &&
          r.exemptFromAccountingRecords == some true &&
          r.accommodationOccupancySheetRequired == some true
      | _ => false) = true ∧
    evalArt84RentalRecordsAndFiling {
        incomeYear := 2024, arrangement := .legalEntityGuaranteeApplied, eventDay := none } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt84RentalRecordsAndFiling {
        incomeYear := 2032, arrangement := .legalEntityCashOrMixed, eventDay := none } =
      .blocked (.missing [.historicalText 139 1]) := by
  decide +kernel

theorem art84_missing_facts_checks :
    (match evalArt84AgriculturalLease {
        paymentDay := ymd 2026 9 10, fromPersonalPatrimony := some true, cashReceivedBani := 0
        inKindItems := [
          { quantityUnits := 10, initialCouncilPriceBani := some 100, initialDecisionIssuedDay := none,
            initialTransmittedToDgrfpDay := none, revisedCouncilPriceBani := none,
            revisedCommunicatedToDgrfpDay := none },
          { quantityUnits := 5, initialCouncilPriceBani := none, initialDecisionIssuedDay := none,
            initialTransmittedToDgrfpDay := none, revisedCouncilPriceBani := none,
            revisedCommunicatedToDgrfpDay := none }
        ]
        additionalCostsAndInvestmentsBani := 0 } with
      | .value r =>
          r.status == .needsInitialCouncilPrice &&
          r.missingFacts == [.inputFact "f_in_kind_items_initial_council_price_lei" [1]]
      | _ => false) = true ∧
    (match evalArt84s1LegalEntityRental {
        paymentOrEventDay := ymd 2026 3 16, payerKeepsAccountingRecords := some true
        fromPersonalPatrimony := some true, isAgriculturalLease := false, isShortTermRoomRental := false
        paymentMode := .guaranteeAppliedLei 625, landlordExpensesPaidByTenantBani := 0 } with
      | .value r =>
          r.status == .needsOtherAnnualExceptionGross &&
          r.landlordD212DueDay == some (ymd 2027 5 25) &&
          r.missingFacts == [.inputFact "f_other_annual_exception_gross_lei" []]
      | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art84
