-- ABOUTME: Formalizes Fiscal Code Art. 151 (self-employed/IP/sports CAS assessment, source withholding, reconciliation, and D212 framework).
-- ABOUTME: Pins all 16 active Art. 151, 4 Art. 148, 2 Art. 150, and Art. 122(3) digests with universal theorems and CPF Art. 75/155(2) deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Corpus.CF.T06
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Articles.Art146

namespace RoFiscal.Articles.Art151

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.Art146

/-!
## 1. Pinned Statutory Corpus Citations (`Art. 122(3)` in `T05` & `Art. 148, 150, 151(1)-(16)` in `T06`)
-/

/-- Exact `normalize_v1` SHA-256 citation check against `RoFiscal.Generated.CF.T05.tree` (Title IV, Art. 122). -/
private def citeMatchesT05 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T05.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Pinned Title IV (`T05`) node for Art. 122(3) May 25 D212 statutory deadline. -/
def art151_art122_cites : List Cite := [
  { art := 12200, para := 300, textSha := 0x031b5a1e77d43b2c754a4213b80c97709400a0453d26cf233bdc46b57c96eaf3 } -- Art. 122(3)
]

/-- All 22 active Title V (`T06`) statutory nodes pinned for Arts. 148(1)-(4), 150(1)-(2), and 151(1)-(16). -/
def art151_cites : List Cite := [
  -- Art. 148(1)-(4)
  { art := 14800, para :=  100, textSha := 0x3ae2db3fd80b833396e5414a42913d79a87074352b55ce85f5438f1e5a59bb95 }, -- Art. 148(1)
  { art := 14800, para :=  200, textSha := 0x8cbf942f8f36837af0e689576763cb64e95d708594c990f837926853afda35ee }, -- Art. 148(2)
  { art := 14800, para :=  300, textSha := 0x7e4f2e880837307edde8b618e9fc960d759da8986be92fc08d40747524beccb3 }, -- Art. 148(3)
  { art := 14800, para :=  400, textSha := 0x5e30e03e1e5c4ea0663c4d713ea65e841e00e1bba549046746327b0f82b56cc7 }, -- Art. 148(4)
  -- Art. 150(1)-(2)
  { art := 15000, para :=  100, textSha := 0x95c8087ffc644ce70b9a11f190cf6e2449eb1dca77a3a715008bc0345aa69cc8 }, -- Art. 150(1)
  { art := 15000, para :=  200, textSha := 0x59fe03cb8b8cd4c5838622a7422211d5a23dbc27839a13cc2fe9e7a2eac8b16b }, -- Art. 150(2)
  -- Art. 151(1)-(16)
  { art := 15100, para :=  100, textSha := 0x88c7d7d8e71abbdfb17a13fb194b51b051c69720223bb7b4d59b32ec0ecf6e58 }, -- Art. 151(1)
  { art := 15100, para :=  200, textSha := 0x78c46a94438dbb33f577add2f3c5c439ab2e3a0151fd37a57dabefd57056dc46 }, -- Art. 151(2)
  { art := 15100, para :=  300, textSha := 0x40056159286662d8f63c4f7cfc9733c7d22dd59fe7bc2eaf7950e615dd7f6431 }, -- Art. 151(3)
  { art := 15100, para :=  400, textSha := 0x632df09b5d9003f29ae7b67a9edf8763a2c0d8b262c614f1ff25e603c1a5cbb2 }, -- Art. 151(4)
  { art := 15100, para :=  500, textSha := 0xc6f6642223bb3be84bb829029348efa8bc06086dfde24838f0cb3759a734fb45 }, -- Art. 151(5)
  { art := 15100, para :=  600, textSha := 0x1f15874582e652926dd4442d32f1a220672185d09ba1d645c01021fe1b238a6b }, -- Art. 151(6)
  { art := 15100, para :=  700, textSha := 0xd5b31585b54a2dbcb565f083ed4fe11207f261acd076241a43037e19c6e859f1 }, -- Art. 151(7)
  { art := 15100, para :=  800, textSha := 0xc045fa32c41ac4676e6dd9c8dea0213d3dbcfe53a3eafd803f5fbd69c2289578 }, -- Art. 151(8)
  { art := 15100, para :=  900, textSha := 0xf6cdc1c7b71dce3074b8946d400870e8c5689384f03bcff43cb6cd9744d5e1de }, -- Art. 151(9)
  { art := 15100, para := 1000, textSha := 0x312e7354ef6dd6831c7e3b953f25067a3cd5b0069344988fc1f7bbff1d704f12 }, -- Art. 151(10)
  { art := 15100, para := 1100, textSha := 0x0801ae39e9b69353dd3a806be2fe3176ab55d26ae0ded7ae4aab49d603152d0c }, -- Art. 151(11)
  { art := 15100, para := 1200, textSha := 0x9a6a5b8251e88e7534611a00987bedfec0601fe2ebf8532d420e8cb05ca5738f }, -- Art. 151(12)
  { art := 15100, para := 1300, textSha := 0xdcd640cfb92878368673d0792284e611f1391519424e520a19f700d849b38ad5 }, -- Art. 151(13)
  { art := 15100, para := 1400, textSha := 0x7e22b0824e3a87e33c05b4a4fc278be6daf2c01f217ab1670eae0c3628538e4f }, -- Art. 151(14)
  { art := 15100, para := 1500, textSha := 0x5a22c4229398c6103536f1bedd65d4a202d2f5e9fbf2e6cf1e1eb2a21317b7c6 }, -- Art. 151(15)
  { art := 15100, para := 1600, textSha := 0x23d19205e715451b519ee39a6d30e9bf313beaa4beebec9afbbdcff3187cae9e }  -- Art. 151(16)
]

theorem art151_cites_fresh :
    art151_art122_cites.length = 1 ∧
    art151_art122_cites.all citeMatchesT05 = true ∧
    art151_cites.length = 22 ∧
    art151_cites.all citeMatchesT06 = true := by
  decide +kernel

theorem art151_cites_mutation_detected :
    ({ art := 15100, para := 100, textSha := 0x0 } :: art151_cites).all citeMatchesT06 = false := by
  decide +kernel

/-!
## 2. Shared Dated Minimum Wage Schedule (OUG 128/2024: 1 January Reference) & Payer Aggregation
-/

/-- `Art. 135^1(3)`: the gross minimum wage in force on 1 January of the income year, in bani, read
    from its dated schedule. Returns `none` for a year before the schedule starts. -/
def jan1MinimumWageBaniForYear (year : Nat) : Option Nat :=
  match RoFiscal.Parameters.Payroll.minimumGrossWage.on (ymd year 1 1) with
  | .inForce wage _ => some wage
  | _ => none

/-- On 1 January of 2025 and of 2026 the wage is the 4,050 lei of `HG 1506/2024` (`405,000` bani),
    so `12 MW = 48,600 lei` and `24 MW = 97,200 lei`. -/
theorem jan1MinimumWageBaniForYear_eq (year : Nat) (hyear : year = 2025 ∨ year = 2026) :
    jan1MinimumWageBaniForYear year = some 405000 := by
  rcases hyear with rfl | rfl <;> decide +kernel

/-- On 1 January 2027 the wage is the 4,325 lei of `HG 146/2026`, and 2024 has no stored wage. -/
theorem jan1MinimumWageBaniForYear_bounds :
    jan1MinimumWageBaniForYear 2027 = some 432500 ∧ jan1MinimumWageBaniForYear 2024 = none := by
  decide +kernel

/-- Minimum annual CAS base (Art. 148(2)-(3)) implied by realized cumulative applicable income: 24 wages once
    income reaches them, otherwise 12. `total` covers every applicable source; when it is omitted, the known payer
    rows are only a lower bound, so they can prove the 24-wage base but never the 12-wage one (`none` = open). -/
def realizedMinAnnualBase (minimumWage12 minimumWage24 knownRowsSum : Nat) (total : Option Nat) : Option Nat :=
  match total with
  | some tot => some (if tot ≥ minimumWage24 then minimumWage24 else minimumWage12)
  | none => if knownRowsSum ≥ minimumWage24 then some minimumWage24 else none

/-- Standard 25% CAS rate under Art. 138 lit. a). -/
def art151CasRate : Rate := { num := 25, den := 100, den_pos := by omega }

/-- Nominal D212 due date (25 May of `incomeYear + 1`) and 2025-2032 working-day adjusted date. -/
def d212DueDatesForYear (incomeYear : Nat) : Day × Option Day :=
  let nom : Day := ymd ((incomeYear + 1 : Nat) : Int) 5 25
  let adj : Option Day :=
    match RoFiscal.Procedure.CpfBridge.d212AnnualDueDateVerdict (incomeYear : Int) with
    | .value d => some d
    | _ => none
  (nom, adj)

/-- Non-negative rational difference `max(0, a - b)`. -/
def ratSubNonneg (a b : Rat) : Rat :=
  RatUtil.subNonneg a b

/-- Return `some b` ONLY when `r` is already an exact whole-leu value (zero fractional bani),
    so a cap-constrained withholding instalment or 10% bonus never rounds upward above its statutory cap. -/
def exactWholeLeuOpt (r : Rat) : Option Bani :=
  let rd := roundHalfUpRat r
  if (rd : Rat) == r then some rd else none

/-- Exact 3x upper bound on realized gross payer payments funding Art. 151(6)/(7) CAS withholding:
    sports contracts are gross (`3 * sportsGrossBani`), while Art. 72(2) IP is net after the 40%
    flat deduction (`gross = net / 0.6`, so `3 * gross = 5 * ipNetBani`). -/
def maxWithholdableGrossTimes3 (sportsGrossBani ipNetBani : Nat) : Nat :=
  3 * sportsGrossBani + 5 * ipNetBani

/-- True iff `casWithheldBani` exceeds the exact maximum gross payment `sportsGross + ipNet / 0.6`. -/
def exceedsWithholdableGross (casWithheldBani sportsGrossBani ipNetBani : Nat) : Bool :=
  3 * casWithheldBani > maxWithholdableGrossTimes3 sportsGrossBani ipNetBani

/-- One income payer row (`Art. 151(6), (7), (10)`). Rows sharing `payerId` are merged first.
    Optional `realizedAnnualBani` distinguishes a genuinely empty row (`est = 0, realized = some 0`)
    from an active zero-estimate payer who may still realize ≥ 12 MW under Art. 151(7). -/
structure Art151PayerEstimate where
  payerId : Nat
  annualNetOrGrossBani : Nat
  realizedAnnualBani : Option Nat := none
deriving DecidableEq, Repr

/-- Merge optional per-payer realized amounts when rows share `payerId`.
    If ANY row for the payer omits `realizedAnnualBani`, the exact merged realized sum is unknown (`none`). -/
private def mergeOptNat (a b : Option Nat) : Option Nat :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

/-- Detailed per-payer aggregate preserving BOTH the known lower bound `knownRealizedSumBani` AND whether
    every merged row supplied an explicit realized amount (`allRealizedKnown`), so a partly known payer
    (e.g. 30,000 + omitted) keeps realization open while a known partial sum ≥ 12 MW still proves the threshold. -/
private structure Art151MergedPayer where
  payerId : Nat
  annualNetOrGrossBani : Nat
  knownRealizedSumBani : Nat
  allRealizedKnown : Bool
deriving DecidableEq, Repr

private def mergeDetailedPayerRow (acc : List Art151MergedPayer) (row : Art151PayerEstimate) : List Art151MergedPayer :=
  let (rVal, rKnown) := match row.realizedAnnualBani with
    | some v => (v, true)
    | none => (0, false)
  match acc with
  | [] => [{ payerId := row.payerId
             annualNetOrGrossBani := row.annualNetOrGrossBani
             knownRealizedSumBani := rVal
             allRealizedKnown := rKnown }]
  | h :: t =>
      if h.payerId == row.payerId then
        { h with
          annualNetOrGrossBani := h.annualNetOrGrossBani + row.annualNetOrGrossBani
          knownRealizedSumBani := h.knownRealizedSumBani + rVal
          allRealizedKnown := h.allRealizedKnown && rKnown } :: t
      else
        h :: mergeDetailedPayerRow t row

private def aggregatePayersDetailed (xs : List Art151PayerEstimate) : List Art151MergedPayer :=
  xs.foldl mergeDetailedPayerRow []

/-- Merge payer rows sharing `payerId` so splitting one payer never evades the 12 MW single-payer rule. -/
def mergePayerRow (acc : List Art151PayerEstimate) (row : Art151PayerEstimate) : List Art151PayerEstimate :=
  match acc with
  | [] => [row]
  | h :: t =>
      if h.payerId == row.payerId then
        { h with
          annualNetOrGrossBani := h.annualNetOrGrossBani + row.annualNetOrGrossBani
          realizedAnnualBani := mergeOptNat h.realizedAnnualBani row.realizedAnnualBani } :: t
      else
        h :: mergePayerRow t row

/-- Aggregate payer rows by `payerId`. -/
def aggregatePayersById (xs : List Art151PayerEstimate) : List Art151PayerEstimate :=
  xs.foldl mergePayerRow []

/-!
## 3. Art. 151(1), (2), (3), (4), (12), (13) — Annual Self-Employed & IP CAS Self-Assessment
-/

/-- Activity lifecycle during the fiscal year (`Art. 151(2)`). Under post-OUG 128/2024 Art. 151(2),
    starting, temporarily suspending, or ceasing activity applies Art. 151(1) & Art. 148 WITHOUT
    prorating the 12/24 minimum-wage ceilings (proration exists ONLY under Art. 151(3) exemption!). -/
inductive Art151ActivityLifecycle where
  | fullYearActive
  | startedMidYear
  | temporarilySuspendedMidYear
  | ceasedMidYear
deriving DecidableEq, Repr

/-- Ground for mid-year Art. 150 exemption (`Art. 151(3)`): distinguishes Art. 150(1) pension/own-system
    exemption (which covers all Art. 137(1)(b)/(b^1) sources) from Art. 150(2) becoming a salaried employee
    (which exempts intellectual property income ONLY, never independent activities or sports contracts!). -/
inductive Art151MidYearExemptionGround where
  | art150_1PensionOrOwnSystem
  | art150_2BecomesSalariedEmployee
deriving DecidableEq, Repr

/-- Outcome status for `evalArt151AnnualSelfAssessmentForCoveredYear`. -/
inductive Art151AnnualStatus where
  | calculated
  | calculatedNominalOnlyOutsideCalendarRange
  | settledByPayerWithholdingNoD212
  | referToPayerWithholdingReconciliation
  | belowThresholdNoCasDue
  | belowRecalculatedFloorNoCasDue
  | exemptFullYearArt150_1
  | needsArt150ExemptionCheck
  | needsEmployeeSalaryStatusArt150_2
  | needsMidYearArt150ExemptionCheck
  | needsMidYearExemptionMonth
  | needsMidYearExemptionGround
  | needsPreExemptionIncomeAmount
  | needsChosenAnnualBase
  | mixedMidYearSalaryExemptionRequiresSeparateReview
  | inconsistentPreExemptionIncomeExceedsAnnual
  | inconsistentOrUndercollectedSettlementRequiresCorrection
  | excessWithholdingCreditRequiresCorrection
  | invalidChosenBaseBelowFloor
  | invalidMidYearExemptionMonth
  | incompatibleExemptionInputs
  | outsideSupportedMinimumWageYear
deriving DecidableEq, Repr

/-- Inputs for `evalArt151AnnualSelfAssessmentForCoveredYear` (`Art. 151(1)-(4), (12)-(13)` & `Arts. 148, 150, 122(3)`).
    All supplied amounts must fall within Romanian CAS scope under Art. 137 and applicable EU/treaty coordination. -/
structure Art151AnnualFacts where
  incomeYear : Nat
  activityLifecycle : Art151ActivityLifecycle
  independentActivityNetOrNormBani : Nat
  sportsContractGrossBani : Nat
  ipIncomeNetBani : Nat
  fullYearExemptArt150_1 : Option Bool
  alsoEmployeeSalaryArt150_2 : Option Bool
  enteredMidYearArt150Exemption : Option Bool := none
  midYearArt150ExemptionMonth : Option Nat
  midYearExemptionGround : Option Art151MidYearExemptionGround := none
  preExemptionApplicableIncomeBani : Option Nat
  optsVoluntaryBelowFloorArt148_4 : Bool
  chosenAnnualBaseBani : Option Nat
  casWithheldByPayersBani : Nat
  settledUnderArt151_6_7Withholding : Option Bool := none
  advanceCasPaidBeforeDueDateBani : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt151AnnualSelfAssessmentForCoveredYear`.
    - `d212ConstitutesTaxClaimTitleArt151_12` is `some true` (statutory legal nature of the Art. 122 return
      under Law 207/2015, independent of whether this taxpayer has a filing duty);
    - `priorPaymentsNonRefundableArt151_4` is restricted strictly to advances below 12 MW, voluntary opt-ins,
      and Art. 150 exemptions (matching `evalArt151Cas`);
    - Known May 25 deadlines are preserved even when only `chosenAnnualBaseBani` is missing. -/
structure Art151AnnualResult where
  status : Art151AnnualStatus
  casRatePct : Option Nat
  jan1MinimumWageBani : Option Nat
  countedAnnualIncomeBani : Option Nat
  applicableFloorBani : Option Nat
  chosenBaseValidatedBani : Option Nat
  annualCasDueExactBani : Option Rat
  annualCasDueRoundedBani : Option Bani
  netD212PayableExactBani : Option Rat
  netD212PayableRoundedBani : Option Bani
  mustFileD212ForCas : Option Bool
  priorPaymentsNonRefundableArt151_4 : Option Bool
  d212ConstitutesTaxClaimTitleArt151_12 : Option Bool
  earlyPaymentAllowedArt151_13 : Option Bool
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art151AnnualMissingFacts (f : Art151AnnualFacts)
    (st : Art151AnnualStatus) : List FactKey :=
  match st with
  | .needsArt150ExemptionCheck =>
      if f.fullYearExemptArt150_1.isNone then [.inputFact "f_full_year_exempt_art150_1" []] else []
  | .needsEmployeeSalaryStatusArt150_2 =>
      if f.alsoEmployeeSalaryArt150_2.isNone then [.inputFact "f_also_employee_salary_art150_2" []] else []
  | .needsMidYearArt150ExemptionCheck =>
      if f.enteredMidYearArt150Exemption.isNone then [.inputFact "f_entered_mid_year_art150_exemption" []] else []
  | .needsMidYearExemptionMonth =>
      if f.midYearArt150ExemptionMonth.isNone then [.inputFact "f_mid_year_art150_exemption_month" []] else []
  | .needsMidYearExemptionGround =>
      if f.midYearExemptionGround.isNone then [.inputFact "f_mid_year_exemption_ground" []] else []
  | .needsPreExemptionIncomeAmount =>
      if f.preExemptionApplicableIncomeBani.isNone then [.inputFact "f_pre_exemption_applicable_income_lei" []] else []
  | .needsChosenAnnualBase =>
      if f.chosenAnnualBaseBani.isNone then [.inputFact "f_chosen_annual_base_lei" []] else []
  | .referToPayerWithholdingReconciliation =>
      if f.settledUnderArt151_6_7Withholding.isNone then [.inputFact "f_settled_under_art151_6_7_withholding" []] else []
  | _ => []

/-- Art. 151(1)-(4), (12)-(13) & Arts. 148, 150, 122(3): Compute annual CAS on independent activities/gross
    sports contracts and/or net IP income within Romanian CAS scope, enforcing source-specific Art. 150(1)/(2)
    exemptions, typed mid-year Art. 151(3) transitions with attribution bounds, D212 payer-settlement alignment
    (Instruction 45 / `mustFileD212`), narrow Art. 151(4) non-refundability, and May 25 D212 deadlines. -/
def evalArt151AnnualSelfAssessmentForCoveredYear (f : Art151AnnualFacts) : Art151AnnualResult :=
  let (nomDay, adjDay) := d212DueDatesForYear f.incomeYear
  let noRes (st : Art151AnnualStatus) (mwOpt incOpt floorOpt rateOpt : Option Nat := none)
      (showDue : Bool := false) : Art151AnnualResult := {
    status := st
    casRatePct := rateOpt
    jan1MinimumWageBani := mwOpt
    countedAnnualIncomeBani := incOpt
    applicableFloorBani := floorOpt
    chosenBaseValidatedBani := none
    annualCasDueExactBani := none
    annualCasDueRoundedBani := none
    netD212PayableExactBani := none
    netD212PayableRoundedBani := none
    mustFileD212ForCas := none
    priorPaymentsNonRefundableArt151_4 := none
    d212ConstitutesTaxClaimTitleArt151_12 := some true
    earlyPaymentAllowedArt151_13 := none
    nominalDueDay := if showDue then some nomDay else none
    adjustedDueDay := if showDue then adjDay else none
    missingFacts := art151AnnualMissingFacts f st
  }
  let zeroDue (st : Art151AnnualStatus) (mw inc floor : Nat) : Art151AnnualResult :=
    if f.settledUnderArt151_6_7Withholding == some true then
      noRes .inconsistentOrUndercollectedSettlementRequiresCorrection (some mw) (some inc) (some floor) none false
    else {
      status := st
      casRatePct := none
      jan1MinimumWageBani := some mw
      countedAnnualIncomeBani := some inc
      applicableFloorBani := some floor
      chosenBaseValidatedBani := some 0
      annualCasDueExactBani := some 0
      annualCasDueRoundedBani := some 0
      netD212PayableExactBani := some 0
      netD212PayableRoundedBani := some 0
      mustFileD212ForCas := some false
      priorPaymentsNonRefundableArt151_4 := some (f.advanceCasPaidBeforeDueDateBani > 0)
      d212ConstitutesTaxClaimTitleArt151_12 := some true
      earlyPaymentAllowedArt151_13 := some false
      nominalDueDay := none
      adjustedDueDay := none
      missingFacts := []
    }
  let calcDue (mw inc floor chosen maxGross3 minGross3 : Nat) (voluntaryOptIn midYearExempt : Bool) : Art151AnnualResult :=
    let hasWithholdingSource : Bool := maxGross3 > 0
    let exceedsGross : Bool := 3 * f.casWithheldByPayersBani > maxGross3
    let grossCannotFundFloor : Bool := 4 * maxGross3 < 3 * floor
    let withholdingCannotSettle : Bool :=
      !hasWithholdingSource || voluntaryOptIn || grossCannotFundFloor
    let ambiguousMixedPreEvent : Bool :=
      midYearExempt && f.casWithheldByPayersBani > 0 && 3 * f.casWithheldByPayersBani > minGross3
    let casExact : Rat := art151CasRate.exactBani (chosen : Bani)
    let whRat : Rat := (f.casWithheldByPayersBani : Rat)
    let minLawfulWh : Rat :=
      art151CasRate.exactBani ((if midYearExempt then floor else 12 * mw) : Bani)
    if whRat > casExact then
      -- Preserve independently known chosen base and annual CAS due; certify D212 duty ONLY when
      -- lawful payer withholding could not possibly settle the floor (voluntary opt-in, no withholding
      -- source, or available gross sports + IP/0.6 below 25% of floor), keeping open otherwise to agree
      -- with `evalArt151MultiSourceReconciliationForCoveredYear`!
      { (noRes .excessWithholdingCreditRequiresCorrection (some mw) (some inc) (some floor) (some 25)
          withholdingCannotSettle) with
        chosenBaseValidatedBani := some chosen
        annualCasDueExactBani := some casExact
        annualCasDueRoundedBani := some (roundHalfUpRat casExact)
        mustFileD212ForCas := if withholdingCannotSettle then some true else none }
    else if f.casWithheldByPayersBani > 0 && (!hasWithholdingSource || voluntaryOptIn || exceedsGross) then
      -- P1-1 / P2-2 / P2-3: Reject/refer claimed payer withholding when NO eligible IP/sports source exists,
      -- on voluntary below-12-MW opt-ins (NOT mid-year Art. 151(3) exemptions, where payers recalculate CAS
      -- under HG 1/2016 Title V norms on Art. 151 pt. 6!), OR when withheld CAS exceeds exact eligible gross
      -- `sportsGross + netIp / 0.6` (bounded by pre-exemption receipts on mid-year Art. 151(3) branches!).
      -- Certify D212 duty ONLY when withholding could not fund the floor!
      { (noRes .inconsistentOrUndercollectedSettlementRequiresCorrection (some mw) (some inc) (some floor) (some 25)
          withholdingCannotSettle) with
        chosenBaseValidatedBani := some chosen
        annualCasDueExactBani := some casExact
        annualCasDueRoundedBani := some (roundHalfUpRat casExact)
        mustFileD212ForCas := if withholdingCannotSettle then some true else none }
    else
      -- P1-2 / P2-3: Under Art. 151(9) & D212 Instructions 42.5-42.6 & 45, payer withholding can settle CAS
      -- without D212 when withheld == due and total < 24 MW (or base >= 24 MW), and on mid-year Art. 151(3)
      -- exemptions recalculated by the payer. Below 24 MW, contractual undercollection by the payer (e.g. one ban
      -- short of chosen base) does NOT establish an Art. 151(9)/(10) taxpayer D212 filing duty: preserve the
      -- known annual CAS amount and leave filing & deadline open. At or above 24 MW, Art. 151(9) depends on the
      -- payer's assessment base, which only the multi-source reconciliation receives.
      let fullPayerSettledCandidate : Bool :=
        hasWithholdingSource && !voluntaryOptIn &&
        f.casWithheldByPayersBani > 0 && whRat == casExact
      let unsupportedPartialWh : Bool :=
        f.casWithheldByPayersBani > 0 && whRat < minLawfulWh
      let contradictedFullSettle : Bool :=
        fullPayerSettledCandidate && f.settledUnderArt151_6_7Withholding == some false
      if (f.settledUnderArt151_6_7Withholding == some true && !fullPayerSettledCandidate) ||
         unsupportedPartialWh || contradictedFullSettle then
        { (noRes .inconsistentOrUndercollectedSettlementRequiresCorrection (some mw) (some inc) (some floor) (some 25) false) with
          chosenBaseValidatedBani := some chosen
          annualCasDueExactBani := some casExact
          annualCasDueRoundedBani := some (roundHalfUpRat casExact) }
      else if ambiguousMixedPreEvent then
        -- Mixed pre-exemption receipts cannot verify whether pre-event eligible IP/sports gross covers the
        -- claimed withholding -> defer settlement without certifying D212=false or D212=true!
        { (noRes .referToPayerWithholdingReconciliation (some mw) (some inc) (some floor) (some 25) false) with
          chosenBaseValidatedBani := some chosen
          annualCasDueExactBani := some casExact
          annualCasDueRoundedBani := some (roundHalfUpRat casExact)
          mustFileD212ForCas := none
          priorPaymentsNonRefundableArt151_4 := some true }
      else if f.casWithheldByPayersBani > 0 &&
          ((fullPayerSettledCandidate && f.settledUnderArt151_6_7Withholding.isNone) ||
           !fullPayerSettledCandidate) then
        -- Opus P3-2: Art. 151(9) & D212 Instruction 46.6 test the payer's contractual assessment base,
        -- NOT cash withheld alone. Without the payer assessment base, preserve annual CAS and refer to
        -- multi-source reconciliation with D212 duty and due dates open (`none`) rather than inferring filing from cash!
        { (noRes .referToPayerWithholdingReconciliation (some mw) (some inc) (some floor) (some 25) false) with
          chosenBaseValidatedBani := some chosen
          annualCasDueExactBani := some casExact
          annualCasDueRoundedBani := some (roundHalfUpRat casExact)
          mustFileD212ForCas := none
          priorPaymentsNonRefundableArt151_4 := some (voluntaryOptIn || midYearExempt) }
      else
        let credits : Rat := whRat + (f.advanceCasPaidBeforeDueDateBani : Rat)
        let netPay : Rat := ratSubNonneg casExact credits
        let settledNoD212 : Bool :=
          fullPayerSettledCandidate && f.settledUnderArt151_6_7Withholding == some true
        let st : Art151AnnualStatus :=
          if settledNoD212 then .settledByPayerWithholdingNoD212
          else
            match adjDay with
            | some _ => .calculated
            | none => .calculatedNominalOnlyOutsideCalendarRange
        {
          status := st
          casRatePct := some 25
          jan1MinimumWageBani := some mw
          countedAnnualIncomeBani := some inc
          applicableFloorBani := some floor
          chosenBaseValidatedBani := some chosen
          annualCasDueExactBani := some casExact
          annualCasDueRoundedBani := some (roundHalfUpRat casExact)
          netD212PayableExactBani := some netPay
          netD212PayableRoundedBani := some (roundHalfUpRat netPay)
          mustFileD212ForCas := some (!settledNoD212)
          -- F4: Non-refundability ground under Art. 151(4) applies to voluntary opt-ins / Art. 150 exemptions
          -- (and advances below 12 MW handled in `zeroDue`), NEVER ordinary >= 12 MW advances!
          priorPaymentsNonRefundableArt151_4 := some (voluntaryOptIn || midYearExempt)
          d212ConstitutesTaxClaimTitleArt151_12 := some true
          earlyPaymentAllowedArt151_13 := some (!settledNoD212)
          nominalDueDay := if settledNoD212 then none else some nomDay
          adjustedDueDay := if settledNoD212 then none else adjDay
          missingFacts := []
        }
  let evalFullYear (mw fullCounted countedIp : Nat) : Art151AnnualResult :=
    let mw12 : Nat := 12 * mw
    let mw24 : Nat := 24 * mw
    let hasWhSource : Bool := f.sportsContractGrossBani > 0 || countedIp > 0
    let impossibleZeroWh : Bool :=
      f.casWithheldByPayersBani > 0 &&
      (!hasWhSource || exceedsWithholdableGross f.casWithheldByPayersBani f.sportsContractGrossBani countedIp)
    if fullCounted < mw12 then
      if !f.optsVoluntaryBelowFloorArt148_4 then
        if impossibleZeroWh then
          { (zeroDue .inconsistentOrUndercollectedSettlementRequiresCorrection mw fullCounted mw12) with
            netD212PayableExactBani := none
            netD212PayableRoundedBani := none }
        else
          zeroDue .belowThresholdNoCasDue mw fullCounted mw12
      else
        match f.chosenAnnualBaseBani with
        | none => noRes .needsChosenAnnualBase (some mw) (some fullCounted) (some mw12) (some 25) true
        | some chosen =>
            if chosen < mw12 then
              noRes .invalidChosenBaseBelowFloor (some mw) (some fullCounted) (some mw12) (some 25) true
            else
              let fullGross3 : Nat := maxWithholdableGrossTimes3 f.sportsContractGrossBani countedIp
              calcDue mw fullCounted mw12 chosen fullGross3 fullGross3 true false
    else
      let floor : Nat := if fullCounted ≥ mw24 then mw24 else mw12
      match f.chosenAnnualBaseBani with
      | none => noRes .needsChosenAnnualBase (some mw) (some fullCounted) (some floor) (some 25) true
      | some chosen =>
          if chosen < floor then
            noRes .invalidChosenBaseBelowFloor (some mw) (some fullCounted) (some floor) (some 25) true
          else
            let fullGross3 : Nat := maxWithholdableGrossTimes3 f.sportsContractGrossBani countedIp
            calcDue mw fullCounted floor chosen fullGross3 fullGross3 false false
  match jan1MinimumWageBaniForYear f.incomeYear with
  | none => noRes .outsideSupportedMinimumWageYear
  | some mw =>
      match f.fullYearExemptArt150_1 with
      | none => noRes .needsArt150ExemptionCheck (some mw)
      | some true =>
          if f.enteredMidYearArt150Exemption == some true ||
             f.midYearArt150ExemptionMonth.isSome || f.midYearExemptionGround.isSome then
            noRes .incompatibleExemptionInputs (some mw)
          else
            zeroDue .exemptFullYearArt150_1 mw 0 0
      | some false =>
          if (f.enteredMidYearArt150Exemption == some false &&
              (f.midYearArt150ExemptionMonth.isSome || f.midYearExemptionGround.isSome)) ||
             (f.enteredMidYearArt150Exemption.isNone &&
              f.midYearArt150ExemptionMonth.isNone && f.midYearExemptionGround.isSome) then
            noRes .incompatibleExemptionInputs (some mw)
          else
            let ipStep : Option Nat :=
              if f.ipIncomeNetBani == 0 then some 0
              else
                match f.alsoEmployeeSalaryArt150_2 with
                | none => none
                | some true => some 0
                | some false => some f.ipIncomeNetBani
            match ipStep with
            | none => noRes .needsEmployeeSalaryStatusArt150_2 (some mw)
            | some countedIp =>
                let nonIpCounted : Nat := f.independentActivityNetOrNormBani + f.sportsContractGrossBani
                let fullCounted : Nat := nonIpCounted + countedIp
                match f.enteredMidYearArt150Exemption, f.midYearArt150ExemptionMonth with
                | some false, none => evalFullYear mw fullCounted countedIp
                | some true, none => noRes .needsMidYearExemptionMonth (some mw) (some fullCounted)
                | none, none =>
                    -- P1-3: Never silently assume no mid-year Art. 150 exemption when income or opt-in is active!
                    if fullCounted == 0 && !f.optsVoluntaryBelowFloorArt148_4 &&
                       f.casWithheldByPayersBani == 0 && f.settledUnderArt151_6_7Withholding != some true then
                      evalFullYear mw 0 countedIp
                    else
                      noRes .needsMidYearArt150ExemptionCheck (some mw) (some fullCounted)
                | _, some m =>
                    if m < 1 || m > 12 then
                      noRes .invalidMidYearExemptionMonth (some mw)
                    else
                      match f.midYearExemptionGround with
                      | none => noRes .needsMidYearExemptionGround (some mw)
                      | some .art150_2BecomesSalariedEmployee =>
                          -- Art. 150(2) salary exemption affects IP ONLY (NEVER independent or sports income!).
                          if f.alsoEmployeeSalaryArt150_2 == some true then
                            noRes .incompatibleExemptionInputs (some mw)
                          else if nonIpCounted > 0 && f.ipIncomeNetBani > 0 then
                            noRes .mixedMidYearSalaryExemptionRequiresSeparateReview (some mw) (some fullCounted)
                          else if nonIpCounted > 0 then
                            -- Reject impossible pre-event attribution (e.g. 80k pre-event vs 60k annual total)!
                            match f.preExemptionApplicableIncomeBani with
                            | some preInc =>
                                if preInc > nonIpCounted then
                                  noRes .inconsistentPreExemptionIncomeExceedsAnnual (some mw) (some nonIpCounted)
                                else
                                  evalFullYear mw nonIpCounted 0
                            | none =>
                                evalFullYear mw nonIpCounted 0
                          else if m == 1 then
                            match f.preExemptionApplicableIncomeBani with
                            | some x =>
                                if x > 0 then noRes .inconsistentPreExemptionIncomeExceedsAnnual (some mw) (some f.ipIncomeNetBani) (some 0)
                                else zeroDue .belowRecalculatedFloorNoCasDue mw 0 0
                            | none => zeroDue .belowRecalculatedFloorNoCasDue mw 0 0
                          else
                            let floorM : Nat := (m - 1) * mw
                            match f.preExemptionApplicableIncomeBani with
                            | none => noRes .needsPreExemptionIncomeAmount (some mw) (some f.ipIncomeNetBani) (some floorM)
                            | some preInc =>
                                if preInc > f.ipIncomeNetBani then
                                  noRes .inconsistentPreExemptionIncomeExceedsAnnual (some mw) (some f.ipIncomeNetBani) (some floorM)
                                else if preInc < floorM then
                                  zeroDue .belowRecalculatedFloorNoCasDue mw preInc floorM
                                else
                                  match f.chosenAnnualBaseBani with
                                  | none => noRes .needsChosenAnnualBase (some mw) (some preInc) (some floorM) (some 25) true
                                  | some chosen =>
                                      if chosen < floorM then
                                        noRes .invalidChosenBaseBelowFloor (some mw) (some preInc) (some floorM) (some 25) true
                                      else
                                        -- Mid-year Art. 150(2) salary transition (IP-only): bound withholding strictly by pre-exemption IP gross (`preInc / 0.6`)!
                                        let preIpGross3 : Nat := maxWithholdableGrossTimes3 0 preInc
                                        calcDue mw preInc floorM chosen preIpGross3 preIpGross3 false true
                      | some .art150_1PensionOrOwnSystem =>
                          if m == 1 then
                            match f.preExemptionApplicableIncomeBani with
                            | some x =>
                                if x > 0 then noRes .inconsistentPreExemptionIncomeExceedsAnnual (some mw) (some fullCounted) (some 0)
                                else zeroDue .belowRecalculatedFloorNoCasDue mw 0 0
                            | none => zeroDue .belowRecalculatedFloorNoCasDue mw 0 0
                          else
                            let floorM : Nat := (m - 1) * mw
                            match f.preExemptionApplicableIncomeBani with
                            | none => noRes .needsPreExemptionIncomeAmount (some mw) (some fullCounted) (some floorM)
                            | some preInc =>
                                if preInc > fullCounted then
                                  noRes .inconsistentPreExemptionIncomeExceedsAnnual (some mw) (some fullCounted) (some floorM)
                                else if preInc < floorM then
                                  zeroDue .belowRecalculatedFloorNoCasDue mw preInc floorM
                                else
                                  match f.chosenAnnualBaseBani with
                                  | none => noRes .needsChosenAnnualBase (some mw) (some preInc) (some floorM) (some 25) true
                                  | some chosen =>
                                      if chosen < floorM then
                                        noRes .invalidChosenBaseBelowFloor (some mw) (some preInc) (some floorM) (some 25) true
                                      else
                                        -- Mid-year Art. 150(1) pension/own-system transition: bound withholding strictly by
                                        -- mathematically feasible pre-exemption IP/sports gross (and defer mixed ambiguous totals)!
                                        let maxPreIp : Nat := Nat.min preInc countedIp
                                        let maxPreSp : Nat := Nat.min (preInc - maxPreIp) f.sportsContractGrossBani
                                        let maxPreGross3 : Nat := maxWithholdableGrossTimes3 maxPreSp maxPreIp
                                        let remAfterIndep : Nat := preInc - Nat.min preInc f.independentActivityNetOrNormBani
                                        let minPreSp : Nat := Nat.min remAfterIndep f.sportsContractGrossBani
                                        let minPreIp : Nat := Nat.min (remAfterIndep - minPreSp) countedIp
                                        let minPreGross3 : Nat := maxWithholdableGrossTimes3 minPreSp minPreIp
                                        calcDue mw preInc floorM chosen maxPreGross3 minPreGross3 false true

/-!
## 4. Art. 151(5), (6), (7), (8), (10) — IP & Sports Contract Source Withholding & D112 Remittance
-/

/-- Income category for Art. 151(5)-(8) source withholding. -/
inductive Art151WithholdingSourceKind where
  | intellectualPropertyArt72_2
  | sportsContractArt68_1_2
  | otherNotWithholdingSubject
deriving DecidableEq, Repr

/-- Outcome status for `evalArt151SourceWithholdingAndD112ForCoveredYear`. -/
inductive Art151WithholdingStatus where
  | payerWithholdsAndFilesD112
  | payerWithholdsNominalOnlyOutsideCalendarRange
  | prospectivePayerWithholdsSubjectTo12MinimumWageRealizationArt151_7
  | prospectivePayerWithholdsNominalOnlyArt151_7
  | noWithholdingInMonthCapReachedOrZeroInstalment
  | noPayerWithholdingNeedsRealizedTotalForArt151_10
  | noWithholdingFileD212Art151_10
  | below12MinimumWageThresholdNoWithholding
  | exemptNoWithholdingArt150
  | outsideArt151WithholdingScope
  | needsArt150ExemptionCheck
  | needsDesignatedPayerSelection
  | conflictingSolePayerDesignation
  | designatedPayerNotInPayerList
  | invalidDesignatedPayerBelow12MinimumWage
  | designatedPayerRealizedBelow12MinimumWageArt151_7
  | inconsistentRealizedTotalsArt151_7
  | inconsistentPayerRealizedEvidenceArt151_7
  | needsContractClauseConfirmation
  | missingContractualWithholdingClause
  | missingContractualClauseProspectiveArt151_7
  | needsContractChosenBase
  | invalidContractBaseBelowFloor
  | excessPriorWithholdingExceedsTarget
  | outsideSupportedMinimumWageYear
  | invalidWithholdingMonth
  | invalidPayerList
deriving DecidableEq, Repr

/-- Inputs for `evalArt151SourceWithholdingAndD112ForCoveredYear` (`Art. 151(5)-(8), (10)`). -/
structure Art151WithholdingFacts where
  incomeYear : Nat
  withholdingMonth : Nat
  sourceKind : Art151WithholdingSourceKind
  exemptUnderArt150 : Option Bool
  payers : List Art151PayerEstimate
  designatedPayerId : Option Nat
  designatedPayerRealizedMeets12MinimumWage : Option Bool := none
  realizedCumulativeApplicableBani : Option Nat := none
  contractSpecifiesWithholdingAndBase : Option Bool
  contractChosenBaseBani : Option Nat
  priorWithheldYtdBani : Nat
  agreedInstalmentWithholdingBani : Nat
deriving DecidableEq, Repr

/-- Statutory filing basis when `evalArt151SourceWithholdingAndD112ForCoveredYear` establishes a D212 duty,
    strictly reserving Art. 151(10) for the all-low-estimates case. -/
inductive Art151D212FilingBasis where
  | art151_10AllEstimatesBelow12MinimumWage
  | art151_1GeneralOrPayerLevelReview
deriving DecidableEq, Repr

/-- Result for `evalArt151SourceWithholdingAndD112ForCoveredYear`. -/
structure Art151WithholdingResult where
  status : Art151WithholdingStatus
  payerWithholdsAtSource : Option Bool
  taxpayerMustFileD212 : Option Bool
  d212FilingBasis : Option Art151D212FilingBasis
  distinctPayersCount : Nat
  selectedPayerId : Option Nat
  applicableMinFloorBani : Option Nat
  annualTargetCasBani : Option Rat
  instalmentCasToWithholdExactBani : Option Rat
  instalmentCasToWithholdRoundedBani : Option Bani
  remainingAnnualCapAfterPaymentBani : Option Rat
  d112NominalDueDay : Option Day
  d112AdjustedDueDay : Option Day
  d212NominalDueDay : Option Day
  d212AdjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art151WithholdingMissingFacts
    (exemptOpt : Option Bool) (realizedCumOpt : Option Nat) (desIdOpt : Option Nat)
    (clauseOpt : Option Bool) (chosenBaseOpt : Option Nat)
    (st : Art151WithholdingStatus) (floorOpt : Option Nat) : List FactKey :=
  if floorOpt.isNone &&
     (st == .noWithholdingFileD212Art151_10 || st == .designatedPayerRealizedBelow12MinimumWageArt151_7) then
    if realizedCumOpt.isNone then [.inputFact "f_realized_cumulative_applicable_lei" []] else []
  else
    match st with
    | .needsArt150ExemptionCheck =>
        if exemptOpt.isNone then [.inputFact "f_exempt_under_art150" []] else []
    | .noPayerWithholdingNeedsRealizedTotalForArt151_10 =>
        if realizedCumOpt.isNone then [.inputFact "f_realized_cumulative_applicable_lei" []] else []
    | .needsDesignatedPayerSelection =>
        if desIdOpt.isNone then [.inputFact "f_designated_payer_id" []] else []
    | .needsContractClauseConfirmation =>
        if clauseOpt.isNone then [.inputFact "f_contract_specifies_withholding_and_base" []] else []
    | .needsContractChosenBase =>
        if chosenBaseOpt.isNone then [.inputFact "f_contract_chosen_base_lei" []] else []
    | _ => []

/-- Art. 151(5), (6), (7), (8), (10): Merge payers by `payerId`, require BOTH halves of Art. 151(10)
    (each source estimate `< 12 MW` AND realized cumulative applicable income `≥ 12 MW`), separate the
    statutory D212 filing basis from the Boolean (reserving Art. 151(10) strictly for all-low-estimates),
    enforce known cumulative `< 12 MW` bounds before selecting a designee, preserve statutory payer duties
    on contractual noncompliance, qualify multi-payer Art. 151(7) prospectively unless designated-payer
    12 MW realization is confirmed, refer excess prior YTD withholding, and omit D112 dates when 0 is withheld. -/
def evalArt151SourceWithholdingAndD112ForCoveredYear (f : Art151WithholdingFacts) : Art151WithholdingResult :=
  let mergedRaw := aggregatePayersDetailed f.payers
  -- Finding 1 (P2-1): Drop ONLY genuinely empty rows where BOTH estimate and ALL merged realized rows are 0;
  -- keep active zero-estimate payers whose realized income is omitted (`!allRealizedKnown`) or positive!
  let merged := mergedRaw.filter (fun p =>
    p.annualNetOrGrossBani > 0 || !p.allRealizedKnown || p.knownRealizedSumBani > 0)
  let knownRowsRealizedSum : Nat :=
    merged.foldl (fun acc p => acc + p.knownRealizedSumBani) 0
  let noRes (st : Art151WithholdingStatus) (whOpt d212Opt : Option Bool := none)
      (selOpt floorOpt : Option Nat := none) (basisOpt : Option Art151D212FilingBasis := none) : Art151WithholdingResult := {
    status := st
    payerWithholdsAtSource := whOpt
    taxpayerMustFileD212 := d212Opt
    d212FilingBasis := basisOpt
    distinctPayersCount := merged.length
    selectedPayerId := selOpt
    applicableMinFloorBani := floorOpt
    annualTargetCasBani := none
    instalmentCasToWithholdExactBani := none
    instalmentCasToWithholdRoundedBani := none
    remainingAnnualCapAfterPaymentBani := none
    d112NominalDueDay := none
    d112AdjustedDueDay := none
    d212NominalDueDay := none
    d212AdjustedDueDay := none
    missingFacts := art151WithholdingMissingFacts
      f.exemptUnderArt150 f.realizedCumulativeApplicableBani f.designatedPayerId
      f.contractSpecifiesWithholdingAndBase f.contractChosenBaseBani st floorOpt
  }
  if f.sourceKind == .otherNotWithholdingSubject then
    noRes .outsideArt151WithholdingScope (some false) none
  else
    match jan1MinimumWageBaniForYear f.incomeYear with
    | none => noRes .outsideSupportedMinimumWageYear
    | some mw =>
        match nominalDue25 f.incomeYear f.withholdingMonth false with
        | none => noRes .invalidWithholdingMonth
        | some (d112Y, d112M, d112Nom) =>
            if mergedRaw.isEmpty then
              noRes .invalidPayerList
            else
              match f.exemptUnderArt150 with
              | none => noRes .needsArt150ExemptionCheck
              | some true => noRes .exemptNoWithholdingArt150 (some false) (some false)
              | some false =>
                  let mw12 : Nat := 12 * mw
                  let mw24 : Nat := 24 * mw
                  -- P3-3: Reject immediately when known per-payer realized rows already exceed supplied total!
                  let rowsExceedSuppliedTotal : Bool :=
                    match f.realizedCumulativeApplicableBani with
                    | some tot => knownRowsRealizedSum > tot
                    | none => false
                  if rowsExceedSuppliedTotal then
                    noRes .inconsistentPayerRealizedEvidenceArt151_7
                  else
                  let realizedBase : Option Nat :=
                    realizedMinAnnualBase mw12 mw24 knownRowsRealizedSum f.realizedCumulativeApplicableBani
                  let qualifyingPayers := merged.filter (fun p => p.annualNetOrGrossBani ≥ mw12)
                  if qualifyingPayers.isEmpty then
                    -- Every individual payer/source estimate < 12 MW -> NO payer withholds under (6)/(7)!
                    -- Art. 151(10) D212 duty requires ACTUAL realized cumulated total >= 12 MW (using known row
                    -- realizations as a lower bound when total is omitted, and withholding D212 dates when open!).
                    let (d212Nom, d212Adj) := d212DueDatesForYear f.incomeYear
                    match f.realizedCumulativeApplicableBani with
                    | none =>
                        if knownRowsRealizedSum ≥ mw12 then
                          { (noRes .noWithholdingFileD212Art151_10 (some false) (some true) none realizedBase
                              (some .art151_10AllEstimatesBelow12MinimumWage)) with
                            d212NominalDueDay := some d212Nom
                            d212AdjustedDueDay := d212Adj }
                        else
                          noRes .noPayerWithholdingNeedsRealizedTotalForArt151_10 (some false) none none realizedBase
                    | some realizedTot =>
                        if realizedTot ≥ mw12 then
                          { (noRes .noWithholdingFileD212Art151_10 (some false) (some true) none realizedBase
                              (some .art151_10AllEstimatesBelow12MinimumWage)) with
                            d212NominalDueDay := some d212Nom
                            d212AdjustedDueDay := d212Adj }
                        else
                          noRes .below12MinimumWageThresholdNoWithholding (some false) (some false) none (some mw12)
                  else
                    let isMulti : Bool := merged.length > 1
                    let knownAnnualBelow12Mw : Bool :=
                      match f.realizedCumulativeApplicableBani with
                      | some tot => tot < mw12
                      | none => false
                    -- F5: Check known annual total bound < 12 MW BEFORE requesting a designee when designation is omitted!
                    if isMulti && f.designatedPayerId.isNone && knownAnnualBelow12Mw then
                      if f.designatedPayerRealizedMeets12MinimumWage == some true then
                        noRes .inconsistentRealizedTotalsArt151_7 none (some false) none (some mw12)
                      else
                        noRes .designatedPayerRealizedBelow12MinimumWageArt151_7 (some false) (some false) none (some mw12)
                    else
                    -- Resolve qualifying payer: sole payer (Art. 151(6)) vs designated payer among multiple (Art. 151(7)).
                    let selectedStep : Except Art151WithholdingStatus Art151MergedPayer :=
                      if merged.length == 1 then
                        match merged with
                        | [onlyPayer] =>
                            match f.designatedPayerId with
                            | none => .ok onlyPayer
                            | some pid =>
                                if pid == onlyPayer.payerId then .ok onlyPayer
                                else .error .conflictingSolePayerDesignation
                        | _ => .error .invalidPayerList
                      else
                        -- F5: Trigger is >= 1 payer estimate >= 12 MW; designation lookup checks ALL payers in `merged`
                        -- (e.g., payer B with 30k estimate may be designated if B realizes >= 12 MW!).
                        match f.designatedPayerId with
                        | none => .error .needsDesignatedPayerSelection
                        | some pid =>
                            match merged.find? (fun p => p.payerId == pid) with
                            | some p => .ok p
                            | none => .error .designatedPayerNotInPayerList
                    match selectedStep with
                    | .error st => noRes st
                    | .ok payer =>
                        -- P2-2: Only treat a payer's merged realized amount as < 12 MW when EVERY row of that payer
                        -- supplied an explicit realized amount; a known partial sum >= 12 MW still proves `some true`!
                        let payerRealizedFromRows : Option Bool :=
                          if payer.knownRealizedSumBani ≥ mw12 then some true
                          else if payer.allRealizedKnown then some false
                          else none
                        let payerRealizedMeetsOpt : Option Bool :=
                          match payerRealizedFromRows with
                          | some b => some b
                          | none => f.designatedPayerRealizedMeets12MinimumWage
                        let payerRealizedContradicts : Bool :=
                          match payerRealizedFromRows, f.designatedPayerRealizedMeets12MinimumWage with
                          | some b, some flag => b != flag
                          | _, _ => false
                        let otherPayersKnownSum : Nat :=
                          knownRowsRealizedSum - payer.knownRealizedSumBani
                        let otherRowsPlus12MwExceedsTotal : Bool :=
                          match f.realizedCumulativeApplicableBani with
                          | some tot => otherPayersKnownSum + mw12 > tot
                          | none => false
                        -- P2-1: Per-payer mismatch leaves D212 OPEN (`none`) with dedicated status/message,
                        -- NEVER certifying `taxpayerMustFileD212 = some false` when total >= 12 MW!
                        if isMulti && payerRealizedContradicts then
                          noRes .inconsistentPayerRealizedEvidenceArt151_7 none none (some payer.payerId)
                        else if isMulti && payerRealizedMeetsOpt == some true && knownAnnualBelow12Mw then
                          noRes .inconsistentRealizedTotalsArt151_7 none (some false) (some payer.payerId) (some mw12)
                        else if isMulti && payerRealizedMeetsOpt == some true && otherRowsPlus12MwExceedsTotal then
                          noRes .inconsistentPayerRealizedEvidenceArt151_7 none none (some payer.payerId)
                        else if isMulti && (payerRealizedMeetsOpt == some false || knownAnnualBelow12Mw || otherRowsPlus12MwExceedsTotal) then
                          -- F5/F1/P2: Enforce any supplied annual total bound (both tot < 12 MW AND
                          -- `otherPayersKnownSum + 12 MW > tot`, which caps the designee strictly below 12 MW!)
                          -- even when the realization flag is omitted; use `knownRowsRealizedSum` as a lower bound
                          -- when `realizedCumulativeApplicableBani` is omitted!
                          let (d212Nom, d212Adj) := d212DueDatesForYear f.incomeYear
                          let d212IfBelow : Option Bool :=
                            match f.realizedCumulativeApplicableBani with
                            | some tot => some (tot ≥ mw12)
                            | none => if knownRowsRealizedSum ≥ mw12 then some true else none
                          let showD212Due : Bool := d212IfBelow == some true
                          let basisOpt : Option Art151D212FilingBasis :=
                            if showD212Due then some .art151_1GeneralOrPayerLevelReview else none
                          { (noRes .designatedPayerRealizedBelow12MinimumWageArt151_7 (some false) d212IfBelow (some payer.payerId) realizedBase basisOpt) with
                            d212NominalDueDay := if showD212Due then some d212Nom else none
                            d212AdjustedDueDay := if showD212Due then d212Adj else none }
                        else
                          -- Preserve prospective Art. 151(7) qualification across ALL early returns when realization is omitted!
                          let isProspective : Bool := isMulti && payerRealizedMeetsOpt.isNone
                          let earlyDutyFlag : Option Bool := if isProspective then none else some true
                          let minFloor : Nat := if payer.annualNetOrGrossBani ≥ mw24 then mw24 else mw12
                          match f.contractSpecifiesWithholdingAndBase with
                          | none => noRes .needsContractClauseConfirmation earlyDutyFlag none (some payer.payerId) (some minFloor)
                          | some false =>
                              -- F5: Missing contractual clause is noncompliance; definite statutory duty stays `some true`,
                              -- while prospective Art. 151(7) (unconfirmed realization) keeps `payerWithholdsAtSource = none`!
                              let missSt : Art151WithholdingStatus :=
                                if isProspective then .missingContractualClauseProspectiveArt151_7
                                else .missingContractualWithholdingClause
                              noRes missSt earlyDutyFlag none (some payer.payerId) (some minFloor)
                          | some true =>
                              match f.contractChosenBaseBani with
                              | none => noRes .needsContractChosenBase earlyDutyFlag none (some payer.payerId) (some minFloor)
                              | some chosen =>
                                  if chosen < minFloor then
                                    noRes .invalidContractBaseBelowFloor earlyDutyFlag none (some payer.payerId) (some minFloor)
                                  else
                                    let targetCas : Rat := art151CasRate.exactBani (chosen : Bani)
                                    let priorRat : Rat := (f.priorWithheldYtdBani : Rat)
                                    if priorRat > targetCas then
                                      -- F6: Prior YTD withholding already exceeds contractual target -> refer for correction!
                                      { (noRes .excessPriorWithholdingExceedsTarget earlyDutyFlag none (some payer.payerId) (some minFloor)) with
                                        annualTargetCasBani := some targetCas }
                                    else
                                      let remBefore : Rat := ratSubNonneg targetCas priorRat
                                      let agreedRat : Rat := (f.agreedInstalmentWithholdingBani : Rat)
                                      let instCas : Rat := if agreedRat ≤ remBefore then agreedRat else remBefore
                                      let remAfter : Rat := ratSubNonneg remBefore instCas
                                      if instCas == 0 then
                                        -- F6: Zero CAS withheld in this month -> NO fresh Art. 151(8) D112 due date!
                                        {
                                          status := .noWithholdingInMonthCapReachedOrZeroInstalment
                                          payerWithholdsAtSource := earlyDutyFlag
                                          taxpayerMustFileD212 := none
                                          d212FilingBasis := none
                                          distinctPayersCount := merged.length
                                          selectedPayerId := some payer.payerId
                                          applicableMinFloorBani := some minFloor
                                          annualTargetCasBani := some targetCas
                                          instalmentCasToWithholdExactBani := some 0
                                          instalmentCasToWithholdRoundedBani := some 0
                                          remainingAnnualCapAfterPaymentBani := some remAfter
                                          d112NominalDueDay := none
                                          d112AdjustedDueDay := none
                                          d212NominalDueDay := none
                                          d212AdjustedDueDay := none
                                          missingFacts := []
                                        }
                                      else
                                        let d112Adj := adjustedDue25 d112Y d112M
                                        let st : Art151WithholdingStatus :=
                                          match isProspective, d112Adj with
                                          | true, some _ => .prospectivePayerWithholdsSubjectTo12MinimumWageRealizationArt151_7
                                          | true, none => .prospectivePayerWithholdsNominalOnlyArt151_7
                                          | false, some _ => .payerWithholdsAndFilesD112
                                          | false, none => .payerWithholdsNominalOnlyOutsideCalendarRange
                                        {
                                          status := st
                                          payerWithholdsAtSource := some true
                                          taxpayerMustFileD212 := none
                                          d212FilingBasis := none
                                          distinctPayersCount := merged.length
                                          selectedPayerId := some payer.payerId
                                          applicableMinFloorBani := some minFloor
                                          annualTargetCasBani := some targetCas
                                          instalmentCasToWithholdExactBani := some instCas
                                          instalmentCasToWithholdRoundedBani := exactWholeLeuOpt instCas
                                          remainingAnnualCapAfterPaymentBani := some remAfter
                                          d112NominalDueDay := some d112Nom
                                          d112AdjustedDueDay := d112Adj
                                          d212NominalDueDay := none
                                          d212AdjustedDueDay := none
                                          missingFacts := []
                                        }

/-!
## 5. Art. 151(9), (10), (11) — Multi-Source Annual Reconciliation & Withholding Credit
-/

/-- One IP or sports contract source for multi-source reconciliation (`Art. 151(9)-(11)`),
    separating `sourceKind` (so Art. 150(2) exempts IP ONLY, never sports!), per-source `estimatedAnnualBani`
    (so Art. 151(10) proves BOTH halves!), and `realizedAnnualBani`. -/
structure Art151ReconciliationSource where
  payerId : Nat
  sourceKind : Art151WithholdingSourceKind
  estimatedAnnualBani : Option Nat
  realizedAnnualBani : Nat
deriving DecidableEq, Repr

/-- Outcome status for `evalArt151MultiSourceReconciliationForCoveredYear`. -/
inductive Art151ReconciliationStatus where
  | d212ReconciliationRequiredArt151_9
  | d212FilingRequiredArt151_10
  | art151_10FilingRequiredIrregularWithholdingRequiresCorrection
  | d212FilingRequiredGeneralArt151_1
  | withholdingSufficientNoAdditionalD212
  | below12MinimumWageNoAdditionalCasDue
  | exemptFullYearArt150_1
  | needsArt150ExemptionCheck
  | needsEmployeeSalaryStatusArt150_2
  | needsSourceEstimatesForArt151_10
  | needsWithheldBaseAmount
  | needsChosenReconciliationBase
  | needsIndependentArt122DutyForStatementArt151_11
  | payerWithholdingNoncomplianceRequiresReview
  | invalidOrUndercollectedPayerWithholdingRequiresCorrection
  | excessWithholdingCreditRequiresCorrection
  | inconsistentWithholdingInputs
  | invalidChosenBaseBelowFloor
  | invalidSourceKind
  | outsideSupportedMinimumWageYear
deriving DecidableEq, Repr

/-- Inputs for `evalArt151MultiSourceReconciliationForCoveredYear` (`Art. 151(9), (10), (11)`). -/
structure Art151ReconciliationFacts where
  incomeYear : Nat
  exemptFullYearArt150_1 : Option Bool
  alsoEmployeeSalaryArt150_2 : Option Bool := none
  realizedIndependentActivityBani : Nat
  realizedIpAndSportsSources : List Art151ReconciliationSource
  payerWithholdingApplied : Bool
  withheldBaseBani : Option Nat
  casWithheldByPayerBani : Nat
  chosenReconciliationBaseBani : Option Nat
  taxpayerRequestedWithholdingStatement : Bool
  hasIndependentArt122D212Obligation : Option Bool := none
deriving DecidableEq, Repr

/-- Result for `evalArt151MultiSourceReconciliationForCoveredYear`. -/
structure Art151ReconciliationResult where
  status : Art151ReconciliationStatus
  mustFileD212 : Option Bool
  payerMustIssueStatementArt151_11 : Option Bool
  totalRealizedCumulativeBani : Option Nat
  applicableAnnualFloorBani : Option Nat
  totalAnnualCasDueExactBani : Option Rat
  creditedWithheldCasBani : Option Nat
  additionalD212PayableExactBani : Option Rat
  additionalD212PayableRoundedBani : Option Bani
  d212NominalDueDay : Option Day
  d212AdjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art151ReconciliationSourceMissing (ipExempt : Bool) (idx : Nat) :
    List Art151ReconciliationSource → List FactKey
  | [] => []
  | s :: rest =>
      let here :=
        if ipExempt && s.sourceKind == .intellectualPropertyArt72_2 then []
        else if s.estimatedAnnualBani.isNone then
          [.inputFact "f_realized_ip_and_sports_sources_estimated_annual_lei" [idx]]
        else []
      here ++ art151ReconciliationSourceMissing ipExempt (idx + 1) rest

private def art151ReconciliationMissingFacts (f : Art151ReconciliationFacts)
    (st : Art151ReconciliationStatus) : List FactKey :=
  match st with
  | .needsSourceEstimatesForArt151_10 =>
      art151ReconciliationSourceMissing (f.alsoEmployeeSalaryArt150_2 == some true) 0 f.realizedIpAndSportsSources
  | .needsArt150ExemptionCheck =>
      if f.exemptFullYearArt150_1.isNone then [.inputFact "f_exempt_full_year_art150_1" []] else []
  | .needsEmployeeSalaryStatusArt150_2 =>
      if f.alsoEmployeeSalaryArt150_2.isNone then [.inputFact "f_also_employee_salary_art150_2" []] else []
  | .needsWithheldBaseAmount =>
      if f.withheldBaseBani.isNone then [.inputFact "f_withheld_base_lei" []] else []
  | .needsChosenReconciliationBase =>
      if f.chosenReconciliationBaseBani.isNone then [.inputFact "f_chosen_reconciliation_base_lei" []] else []
  | .needsIndependentArt122DutyForStatementArt151_11 =>
      if f.hasIndependentArt122D212Obligation.isNone then [.inputFact "f_has_independent_art122_d212_obligation" []] else []
  | _ => []

/-- Aggregate per-payer `(payerId, realizedTotalBani, maxGrossTimes3)` across reconciliation sources so
    Art. 151(7) multi-payer credits cannot pool gross across ineligible (< 12 MW) payers. -/
private def addPayerGrossRow (acc : List (Nat × Nat × Nat)) (s : Art151ReconciliationSource) : List (Nat × Nat × Nat) :=
  let g3 := match s.sourceKind with
    | .sportsContractArt68_1_2 => 3 * s.realizedAnnualBani
    | .intellectualPropertyArt72_2 => 5 * s.realizedAnnualBani
    | .otherNotWithholdingSubject => 0
  let rec go : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
    | [] => [(s.payerId, s.realizedAnnualBani, g3)]
    | (pid, realSum, g3Sum) :: rest =>
        if pid == s.payerId then (pid, realSum + s.realizedAnnualBani, g3Sum + g3) :: rest
        else (pid, realSum, g3Sum) :: go rest
  go acc

/-- Art. 151(9), (10), (11): Reconcile cumulative realized income across independent activities, gross
    sports contracts, and net IP (preserving source-specific Art. 150(2) employee exemption on IP ONLY!),
    prove BOTH halves of Art. 151(10) distinctly from Art. 151(1) and payer noncompliance, validate
    withholding base and credit consistency (referring under-collection or excess for correction while
    preserving lawful partial credit in Art. 151(9)), preserve known deadlines when only chosen base is
    missing, and trigger Art. 151(11) withholding statements on qualifying payer + request + ANY Art. 122 D212 duty. -/
def evalArt151MultiSourceReconciliationForCoveredYear (f : Art151ReconciliationFacts) : Art151ReconciliationResult :=
  let (nomDay, adjDay) := d212DueDatesForYear f.incomeYear
  -- P2-3: Art. 151(11) binds Art. 72(2) IP payers and Art. 68^1(2) sports payers with positive realized income
  -- whenever the taxpayer must file D212 under Art. 122 and requests the statement — with NO employee carve-out!
  let hasQualifyingPayer : Bool :=
    f.realizedIpAndSportsSources.any (fun s =>
      (s.sourceKind == .intellectualPropertyArt72_2 || s.sourceKind == .sportsContractArt68_1_2) &&
      s.realizedAnnualBani > 0)
  let stmtDuty (casD212Opt : Option Bool) : Option Bool :=
    if !hasQualifyingPayer || !f.taxpayerRequestedWithholdingStatement then some false
    else if casD212Opt == some true || f.hasIndependentArt122D212Obligation == some true then some true
    else if casD212Opt == some false && f.hasIndependentArt122D212Obligation == some false then some false
    else none
  let mkRes (st : Art151ReconciliationStatus) (d212Opt : Option Bool)
      (totOpt floorOpt : Option Nat := none) (showDue : Bool := false) : Art151ReconciliationResult := {
    status := st
    mustFileD212 := d212Opt
    payerMustIssueStatementArt151_11 := stmtDuty d212Opt
    totalRealizedCumulativeBani := totOpt
    applicableAnnualFloorBani := floorOpt
    totalAnnualCasDueExactBani := none
    creditedWithheldCasBani := none
    additionalD212PayableExactBani := none
    additionalD212PayableRoundedBani := none
    d212NominalDueDay := if showDue then some nomDay else none
    d212AdjustedDueDay := if showDue then adjDay else none
    missingFacts := art151ReconciliationMissingFacts f st
  }
  if f.realizedIpAndSportsSources.any (fun s => s.sourceKind == .otherNotWithholdingSubject) then
    mkRes .invalidSourceKind none
  else
    match jan1MinimumWageBaniForYear f.incomeYear with
    | none => mkRes .outsideSupportedMinimumWageYear none
    | some mw =>
        let mw12 : Nat := 12 * mw
        let mw24 : Nat := 24 * mw
        let needsIndepStmtDuty (casD212 : Bool) : Bool :=
          !casD212 && hasQualifyingPayer && f.taxpayerRequestedWithholdingStatement &&
          f.hasIndependentArt122D212Obligation.isNone
        match f.exemptFullYearArt150_1 with
        | none => mkRes .needsArt150ExemptionCheck none
        | some true =>
            -- F6: Never certify unsupported credits on exempt early returns! Preserve known zero liability separately.
            if (!f.payerWithholdingApplied && (f.casWithheldByPayerBani > 0 || f.withheldBaseBani.isSome)) ||
               (f.payerWithholdingApplied && !hasQualifyingPayer) then
              { (mkRes .inconsistentWithholdingInputs (some false) (some 0) (some 0)) with
                totalAnnualCasDueExactBani := some 0 }
            else if f.payerWithholdingApplied then
              -- Exempt taxpayer under Art. 150(1) should not have CAS withheld at source -> refer for correction!
              { (mkRes .invalidOrUndercollectedPayerWithholdingRequiresCorrection (some false) (some 0) (some 0)) with
                totalAnnualCasDueExactBani := some 0 }
            else if needsIndepStmtDuty false then
              { (mkRes .needsIndependentArt122DutyForStatementArt151_11 (some false) (some 0) (some 0)) with
                totalAnnualCasDueExactBani := some 0
                creditedWithheldCasBani := some 0
                additionalD212PayableExactBani := some 0
                additionalD212PayableRoundedBani := some 0 }
            else
              { (mkRes .exemptFullYearArt150_1 (some false) (some 0) (some 0)) with
                totalAnnualCasDueExactBani := some 0
                creditedWithheldCasBani := some 0
                additionalD212PayableExactBani := some 0
                additionalD212PayableRoundedBani := some 0 }
        | some false =>
            let hasIp : Bool :=
              f.realizedIpAndSportsSources.any (fun s =>
                s.sourceKind == .intellectualPropertyArt72_2 &&
                (s.realizedAnnualBani > 0 || (s.estimatedAnnualBani.getD 0) > 0))
            if hasIp && f.alsoEmployeeSalaryArt150_2.isNone then
              mkRes .needsEmployeeSalaryStatusArt150_2 none
            else
              let ipExempt : Bool := f.alsoEmployeeSalaryArt150_2 == some true
              let taxableWhSourcesRaw : List Art151ReconciliationSource :=
                f.realizedIpAndSportsSources.filter (fun s =>
                  !(ipExempt && s.sourceKind == .intellectualPropertyArt72_2))
              -- P2-1: Drop empty rows where BOTH estimate and realized are 0 before counting payers;
              -- always keep rows with an omitted estimate (`none`)!
              let isNonEmptyWhSource (s : Art151ReconciliationSource) : Bool :=
                s.realizedAnnualBani > 0 ||
                match s.estimatedAnnualBani with
                | none => true
                | some e => e > 0
              let taxableWhSources : List Art151ReconciliationSource :=
                taxableWhSourcesRaw.filter isNonEmptyWhSource
              let whRealizedTotal : Nat :=
                taxableWhSources.foldl (fun acc s => acc + s.realizedAnnualBani) 0
              let totalRealized : Nat := f.realizedIndependentActivityBani + whRealizedTotal
              let floorIfDue : Nat := if totalRealized ≥ mw24 then mw24 else mw12
              let allEstimatesPresent : Bool := taxableWhSources.all (fun s => s.estimatedAnnualBani.isSome)
              let estRows : List Art151PayerEstimate :=
                taxableWhSources.map (fun s => ⟨s.payerId, s.estimatedAnnualBani.getD 0, none⟩)
              let mergedEst := aggregatePayersById estRows
              let realRows : List Art151PayerEstimate :=
                taxableWhSources.map (fun s => ⟨s.payerId, s.realizedAnnualBani, none⟩)
              let mergedReal := aggregatePayersById realRows
              let isMultiPayer : Bool := mergedEst.length > 1
              let anySourceOrPayerReaches12Mw : Bool :=
                taxableWhSources.any (fun s => s.estimatedAnnualBani.getD 0 ≥ mw12) ||
                mergedEst.any (fun p => p.annualNetOrGrossBani ≥ mw12)
              let anyPayerRealizedReaches12Mw : Bool :=
                mergedReal.any (fun p => p.annualNetOrGrossBani ≥ mw12)
              -- P1-1 & Opus P3-1 residual: Enforce exact per-payer gross ceiling (`3 * wh <= 3 * sp + 5 * ip`)
              -- on an ELIGIBLE individual payer (in multi-payer Art. 151(7), only ONE payer with realized >= 12 MW
              -- may withhold — never pool gross across ineligible < 12 MW payers!).
              let payerGrossList : List (Nat × Nat × Nat) :=
                taxableWhSources.foldl addPayerGrossRow []
              let totalEligibleSportsGross : Nat :=
                (taxableWhSources.filter (fun s => s.sourceKind == .sportsContractArt68_1_2)).foldl
                  (fun acc s => acc + s.realizedAnnualBani) 0
              let totalEligibleIpNet : Nat :=
                (taxableWhSources.filter (fun s => s.sourceKind == .intellectualPropertyArt72_2)).foldl
                  (fun acc s => acc + s.realizedAnnualBani) 0
              let maxGross3 : Nat := maxWithholdableGrossTimes3 totalEligibleSportsGross totalEligibleIpNet
              let eligibleSinglePayerCanFund (whBani : Nat) : Bool :=
                payerGrossList.any (fun (_, realSum, g3Sum) =>
                  (!isMultiPayer || realSum ≥ mw12) &&
                  g3Sum > 0 &&
                  3 * whBani ≤ g3Sum)
              let eligibleSinglePayerCanFundFloor (fl : Nat) : Bool :=
                payerGrossList.any (fun (_, realSum, g3Sum) =>
                  (!isMultiPayer || realSum ≥ mw12) &&
                  g3Sum > 0 &&
                  4 * g3Sum ≥ 3 * fl)
              let unsupportedOverGrossWh : Bool :=
                f.payerWithholdingApplied &&
                ((f.casWithheldByPayerBani > 0 && !eligibleSinglePayerCanFund f.casWithheldByPayerBani) ||
                 (maxGross3 == 0 && (f.casWithheldByPayerBani > 0 || f.withheldBaseBani.isSome)))
              -- F1/F6: Validate withholding flag consistency while PRESERVING established Art. 151(10)/(1) filing duty
              -- and May 25 deadline (or zero liability when < 12 MW) instead of returning "Not applicable"!
              if (!f.payerWithholdingApplied &&
                  (f.casWithheldByPayerBani > 0 || f.withheldBaseBani.isSome)) ||
                 (f.payerWithholdingApplied && taxableWhSourcesRaw.isEmpty) then
                if totalRealized < mw12 then
                  { (mkRes .inconsistentWithholdingInputs (some false) (some totalRealized) (some mw12)) with
                    totalAnnualCasDueExactBani := some 0 }
                else
                  let establishedDuty : Bool :=
                    taxableWhSourcesRaw.isEmpty ||
                    (allEstimatesPresent && !anySourceOrPayerReaches12Mw) ||
                    (isMultiPayer && !anyPayerRealizedReaches12Mw)
                  mkRes .inconsistentWithholdingInputs
                    (if establishedDuty then some true else none)
                    (some totalRealized) (some floorIfDue) establishedDuty
              else if totalRealized < mw12 then
                -- F6 / P1-1: Check exact gross ceiling, Art. 151(6)/(7) estimate, and multi-payer realization BEFORE crediting!
                if f.payerWithholdingApplied then
                  if unsupportedOverGrossWh then
                    { (mkRes .invalidOrUndercollectedPayerWithholdingRequiresCorrection (some false) (some totalRealized) (some mw12)) with
                      totalAnnualCasDueExactBani := some 0 }
                  else if allEstimatesPresent && !anySourceOrPayerReaches12Mw then
                    -- Below-threshold estimate: no payer ever had Art. 151(6)/(7) withholding duty -> zero liability, NO credit!
                    { (mkRes .invalidOrUndercollectedPayerWithholdingRequiresCorrection (some false) (some totalRealized) (some mw12)) with
                      totalAnnualCasDueExactBani := some 0 }
                  else if !allEstimatesPresent && !anySourceOrPayerReaches12Mw then
                    -- Missing estimate is decisive for whether Art. 151(6)/(7) ever applied -> ask for estimate!
                    { (mkRes .needsSourceEstimatesForArt151_10 (some false) (some totalRealized) (some mw12)) with
                      totalAnnualCasDueExactBani := some 0 }
                  else if isMultiPayer then
                    -- Multi-payer Art. 151(7): total realized < 12 MW implies NO payer realized >= 12 MW -> NO credit!
                    { (mkRes .invalidOrUndercollectedPayerWithholdingRequiresCorrection (some false) (some totalRealized) (some mw12)) with
                      totalAnnualCasDueExactBani := some 0 }
                  else
                    match f.withheldBaseBani with
                    | none =>
                        { (mkRes .needsWithheldBaseAmount (some false) (some totalRealized) (some mw12)) with
                          totalAnnualCasDueExactBani := some 0 }
                    | some wb =>
                        if wb < mw12 then
                          { (mkRes .invalidOrUndercollectedPayerWithholdingRequiresCorrection (some false) (some totalRealized) (some mw12)) with
                            totalAnnualCasDueExactBani := some 0 }
                        else
                          let expectedWh : Rat := art151CasRate.exactBani (wb : Bani)
                          let creditRat : Rat := (f.casWithheldByPayerBani : Rat)
                          if creditRat > expectedWh then
                            { (mkRes .excessWithholdingCreditRequiresCorrection (some false) (some totalRealized) (some mw12)) with
                              totalAnnualCasDueExactBani := some 0 }
                          else if creditRat < expectedWh then
                            { (mkRes .invalidOrUndercollectedPayerWithholdingRequiresCorrection (some false) (some totalRealized) (some mw12)) with
                              totalAnnualCasDueExactBani := some 0 }
                          else if needsIndepStmtDuty false then
                            { (mkRes .needsIndependentArt122DutyForStatementArt151_11 (some false) (some totalRealized) (some mw12)) with
                              totalAnnualCasDueExactBani := some 0
                              creditedWithheldCasBani := some f.casWithheldByPayerBani
                              additionalD212PayableExactBani := some 0
                              additionalD212PayableRoundedBani := some 0 }
                          else
                            { (mkRes .below12MinimumWageNoAdditionalCasDue (some false) (some totalRealized) (some mw12)) with
                              totalAnnualCasDueExactBani := some 0
                              creditedWithheldCasBani := some f.casWithheldByPayerBani
                              additionalD212PayableExactBani := some 0
                              additionalD212PayableRoundedBani := some 0 }
                else if needsIndepStmtDuty false then
                  { (mkRes .needsIndependentArt122DutyForStatementArt151_11 (some false) (some totalRealized) (some mw12)) with
                    totalAnnualCasDueExactBani := some 0
                    creditedWithheldCasBani := some 0
                    additionalD212PayableExactBani := some 0
                    additionalD212PayableRoundedBani := some 0 }
                else
                  { (mkRes .below12MinimumWageNoAdditionalCasDue (some false) (some totalRealized) (some mw12)) with
                    totalAnnualCasDueExactBani := some 0
                    creditedWithheldCasBani := some 0
                    additionalD212PayableExactBani := some 0
                    additionalD212PayableRoundedBani := some 0 }
              else
                let reconcile (st : Art151ReconciliationStatus) (floor : Nat) : Art151ReconciliationResult :=
                  match f.chosenReconciliationBaseBani with
                  | none =>
                      mkRes .needsChosenReconciliationBase (some true) (some totalRealized) (some floor) true
                  | some chosen =>
                      if chosen < floor then
                        mkRes .invalidChosenBaseBelowFloor (some true) (some totalRealized) (some floor) true
                      else
                        let annualCas : Rat := art151CasRate.exactBani (chosen : Bani)
                        let addPay : Rat := ratSubNonneg annualCas (f.casWithheldByPayerBani : Rat)
                        {
                          status := st
                          mustFileD212 := some true
                          payerMustIssueStatementArt151_11 := stmtDuty (some true)
                          totalRealizedCumulativeBani := some totalRealized
                          applicableAnnualFloorBani := some floor
                          totalAnnualCasDueExactBani := some annualCas
                          creditedWithheldCasBani := some f.casWithheldByPayerBani
                          additionalD212PayableExactBani := some addPay
                          additionalD212PayableRoundedBani := some (roundHalfUpRat addPay)
                          d212NominalDueDay := some nomDay
                          d212AdjustedDueDay := adjDay
                          missingFacts := []
                        }
                let floor : Nat := floorIfDue
                if !f.payerWithholdingApplied then
                  -- F1/F5: Evaluate decisive facts FIRST! If any supplied estimate already reached 12 MW,
                  -- Art. 151(10) is ruled out regardless of other missing estimates (e.g. `knownHighBare`:
                  -- A est 60k, B est missing, 30k+30k realized -> general Art. 151(1) without asking for B!).
                  if taxableWhSources.isEmpty then
                    reconcile .d212FilingRequiredGeneralArt151_1 floor
                  else if anySourceOrPayerReaches12Mw then
                    if isMultiPayer && !anyPayerRealizedReaches12Mw then
                      reconcile .d212FilingRequiredGeneralArt151_1 floor
                    else
                      mkRes .payerWithholdingNoncomplianceRequiresReview none (some totalRealized) (some floor) false
                  else if !allEstimatesPresent then
                    let dutyKnown : Option Bool :=
                      if isMultiPayer && !anyPayerRealizedReaches12Mw then some true else none
                    mkRes .needsSourceEstimatesForArt151_10 dutyKnown (some totalRealized) (some floor) (dutyKnown == some true)
                  else
                    -- BOTH halves of Art. 151(10) proved: every source/payer estimate < 12 MW AND realized >= 12 MW!
                    reconcile .d212FilingRequiredArt151_10 floor
                else if unsupportedOverGrossWh then
                  -- P1-1 / P2-2 / P3-1: Reject/refer unsupported withholding exceeding what any eligible single payer
                  -- could fund (`sportsGross + ipNet / 0.6`). Certify D212 duty ONLY when NO eligible single payer
                  -- could fund the floor's 25% CAS, OR Art. 151(10) OR failed multi-payer designation is established!
                  let grossCannotFundFloor : Bool := !eligibleSinglePayerCanFundFloor floor
                  let dutyKnown : Bool :=
                    grossCannotFundFloor ||
                    (allEstimatesPresent && !anySourceOrPayerReaches12Mw) ||
                    (isMultiPayer && !anyPayerRealizedReaches12Mw)
                  mkRes .invalidOrUndercollectedPayerWithholdingRequiresCorrection
                    (if dutyKnown then some true else none) (some totalRealized) (some floor) dutyKnown
                else if allEstimatesPresent && !anySourceOrPayerReaches12Mw then
                  -- F1/F6: Art. 151(10) excludes Art. 151(6)/(7) withholding! Preserve established filing duty
                  -- and refer irregular withholding for correction before applying any credit!
                  mkRes .art151_10FilingRequiredIrregularWithholdingRequiresCorrection (some true) (some totalRealized) (some floor) true
                else if !allEstimatesPresent && !anySourceOrPayerReaches12Mw then
                  -- Missing estimates when no supplied estimate reaches 12 MW: ask for estimates before certifying withholding!
                  mkRes .needsSourceEstimatesForArt151_10 none (some totalRealized) (some floor) false
                else if isMultiPayer && !anyPayerRealizedReaches12Mw then
                  -- F5: Multi-payer Art. 151(7) requires at least one distinct payer to have aggregated realized income >= 12 MW!
                  -- Refer impossibility before certifying settlement or Art. 151(9) top-up!
                  mkRes .invalidOrUndercollectedPayerWithholdingRequiresCorrection (some true) (some totalRealized) (some floor) true
                else
                  match f.withheldBaseBani with
                  | none => mkRes .needsWithheldBaseAmount none (some totalRealized) (some floor)
                  | some wb =>
                      -- F6 / P3-2: Lawful Art. 151(6)/(7) withholding base must be >= 12 MW with positive withheld CAS;
                      -- credit cannot exceed 25% of wb!
                      if wb < mw12 || f.casWithheldByPayerBani == 0 then
                        mkRes .invalidOrUndercollectedPayerWithholdingRequiresCorrection none (some totalRealized) (some floor)
                      else
                        let expectedWh : Rat := art151CasRate.exactBani (wb : Bani)
                        let creditRat : Rat := (f.casWithheldByPayerBani : Rat)
                        if creditRat > expectedWh then
                          mkRes .excessWithholdingCreditRequiresCorrection none (some totalRealized) (some floor)
                        else if totalRealized ≥ mw24 && wb < mw24 then
                          -- Art. 151(9): withholding covered < 24 MW but realized >= 24 MW -> D212 top-up with lawful credit!
                          reconcile .d212ReconciliationRequiredArt151_9 mw24
                        else if creditRat < expectedWh then
                          -- F6: Under-collected payer withholding on a sufficient base -> refer for payer correction!
                          mkRes .invalidOrUndercollectedPayerWithholdingRequiresCorrection none (some totalRealized) (some floor)
                        else if needsIndepStmtDuty false then
                          { (mkRes .needsIndependentArt122DutyForStatementArt151_11 (some false) (some totalRealized) (some floor)) with
                            totalAnnualCasDueExactBani := some expectedWh
                            creditedWithheldCasBani := some f.casWithheldByPayerBani
                            additionalD212PayableExactBani := some 0
                            additionalD212PayableRoundedBani := some 0 }
                        else
                          { (mkRes .withholdingSufficientNoAdditionalD212 (some false) (some totalRealized) (some floor)) with
                            totalAnnualCasDueExactBani := some expectedWh
                            creditedWithheldCasBani := some f.casWithheldByPayerBani
                            additionalD212PayableExactBani := some 0
                            additionalD212PayableRoundedBani := some 0 }

/-!
## 6. Art. 151(11)-(16) — Tax Claim Title, Early Payment, Optional Budget-Law Bonus & CNPP Protocol
-/

/-- Outcome status for `evalArt151PaymentBonusAndCnppFrameworkForCoveredYear`. -/
inductive Art151FrameworkStatus where
  | determinedWithBonus
  | determinedNoBonusGranted
  | bonusConditionsNotMet
  | beforeOug128Post2025Regime
  | invalidPaymentDateBeforeIncomeYear
  | outsideCalendarRangePaymentTimelinessUnresolved
  | needsQualifyingPayerConfirmationArt151_11
  | needsArt148ScopeConfirmationArt151_13
  | needsBudgetLawBonusConfirmation
  | needsBonusRateOrAmount
  | invalidBonusRateExceeds10PctCap
deriving DecidableEq, Repr

/-- Inputs for `evalArt151PaymentBonusAndCnppFrameworkForCoveredYear` (`Art. 151(11)-(16)`).
    `budgetLawBonusRate` supports fractional percentages (e.g., `7.5%`) up to the statutory 10% ceiling. -/
structure Art151FrameworkFacts where
  taxpayerMustFileD212 : Bool
  incomeYear : Nat
  inArt148_1Or4Scope : Option Bool := none
  paymentDay : Option Day
  annualBudgetLawGrantsBonus : Option Bool
  budgetLawBonusRate : Option Rate
  casOwedAndPaidBani : Option Nat
  bonusConditionsMet : Option Bool
  taxpayerRequestedWithholdingStatement : Bool
  hasQualifyingIpOrSportsPayer : Option Bool := none
deriving DecidableEq

/-- Result for `evalArt151PaymentBonusAndCnppFrameworkForCoveredYear`.
    - `d212IsTaxClaimTitleArt151_12` is ALWAYS `true` (statutory property of the Art. 122 return itself under Law 207/2015);
    - `omfProcedureWindowDaysArt151_15` is `some 60` ONLY when an annual budget law grants a bonus (statutory duration
      from Part I Official Gazette publication, NOT an actual calendar deadline);
    - `bonusRoundedBani` is populated ONLY when `bonusExactBani` is an exact whole leu (never rounds above the 10% cap!). -/
structure Art151FrameworkResult where
  status : Art151FrameworkStatus
  d212IsTaxClaimTitleArt151_12 : Bool
  earlyPaymentPermittedArt151_13 : Option Bool
  payerMustIssueWithholdingStatementArt151_11 : Option Bool
  bonusRateApplied : Option Rate
  bonusExactBani : Option Rat
  bonusRoundedBani : Option Bani
  omfProcedureWindowDaysArt151_15 : Option Nat
  anafTransmitsToCnppUnderProtocolArt151_16 : Bool
  nominalD212DueDay : Option Day
  adjustedD212DueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq

private def art151FrameworkMissingFacts (f : Art151FrameworkFacts)
    (st : Art151FrameworkStatus) : List FactKey :=
  match st with
  | .needsQualifyingPayerConfirmationArt151_11 =>
      if f.hasQualifyingIpOrSportsPayer.isNone then [.inputFact "f_has_qualifying_ip_or_sports_payer" []] else []
  | .needsArt148ScopeConfirmationArt151_13 =>
      if f.inArt148_1Or4Scope.isNone then [.inputFact "f_in_art148_1_or4_scope" []] else []
  | .needsBudgetLawBonusConfirmation =>
      [.inputFact "f_annual_budget_law_grants_bonus" []]
  | .needsBonusRateOrAmount =>
      (if f.budgetLawBonusRate.isNone then [.inputFact "f_budget_law_bonus_rate_pct" []] else []) ++
      (if f.bonusConditionsMet.isNone then [.inputFact "f_bonus_conditions_met" []] else []) ++
      (if f.casOwedAndPaidBani.isNone then [.inputFact "f_cas_owed_and_paid_lei" []] else [])
  | _ => []

/-- Statutory 10% maximum CAS bonus rate (`Art. 151(14)`). -/
def art151MaxBonusRat : Rat := (10 : Rat) / (100 : Rat)

/-- Art. 151(11)-(16): Establish D212 tax-claim title (`(12)`, independent of filing obligation), qualifying
    payer withholding-statement duty upon request (`(11)`), early payment permission (`(13)`, gated by
    post-OUG 128/2024 income year `≥ 2025`, Art. 148(1)/(4) scope, payment attribution `≥ Jan 1`, and
    2025-2032 holiday coverage), optional budget-law bonus up to 10% supporting fractional rates with
    short-circuit denial on failed conditions and no cap-exceeding rounding (`(14)`), 60-day OMF statutory
    duration gated on a granting budget law (`(15)`), and general ANAF-to-CNPP transmission mandate (`(16)`). -/
def evalArt151PaymentBonusAndCnppFrameworkForCoveredYear (f : Art151FrameworkFacts) : Art151FrameworkResult :=
  let (nomDay, adjDay) := d212DueDatesForYear f.incomeYear
  let stmtOpt : Option Bool :=
    if !f.taxpayerMustFileD212 || !f.taxpayerRequestedWithholdingStatement then some false
    else f.hasQualifyingIpOrSportsPayer
  let omfDays : Option Nat :=
    if f.annualBudgetLawGrantsBonus == some true then some 60 else none
  let mk (st : Art151FrameworkStatus) (earlyOpt : Option Bool)
      (rateOpt : Option Rate) (bEx : Option Rat) (bRd : Option Bani) : Art151FrameworkResult := {
    status := st
    d212IsTaxClaimTitleArt151_12 := true
    earlyPaymentPermittedArt151_13 := earlyOpt
    payerMustIssueWithholdingStatementArt151_11 := stmtOpt
    bonusRateApplied := rateOpt
    bonusExactBani := bEx
    bonusRoundedBani := bRd
    omfProcedureWindowDaysArt151_15 := omfDays
    anafTransmitsToCnppUnderProtocolArt151_16 := true
    nominalD212DueDay := if f.incomeYear ≥ 2025 then some nomDay else none -- statutory-date: OUG nr. 128/2024 Art. I pct. 21, Art. II(2) (Art. 151)
    adjustedD212DueDay := if f.incomeYear ≥ 2025 then adjDay else none -- statutory-date: OUG nr. 128/2024 Art. I pct. 21, Art. II(2) (Art. 151)
    missingFacts := art151FrameworkMissingFacts f st
  }
  if f.incomeYear < 2025 then -- statutory-date: OUG nr. 128/2024 Art. I pct. 21, Art. II(2) (Art. 151)
    mk .beforeOug128Post2025Regime none none none none
  else if f.taxpayerMustFileD212 && f.taxpayerRequestedWithholdingStatement &&
          f.hasQualifyingIpOrSportsPayer.isNone then
    -- F3/F7: Never render "Not applicable" for omitted payer eligibility when D212 & request are established!
    mk .needsQualifyingPayerConfirmationArt151_11 none none none none
  else
    let jan1Inc : Day := ymd (f.incomeYear : Int) 1 1
    let payCheck : Except Art151FrameworkStatus (Option Bool) :=
      match f.inArt148_1Or4Scope with
      | some false => .ok (some false)
      | none =>
          match f.paymentDay with
          | some pd =>
              if pd < jan1Inc then .error .invalidPaymentDateBeforeIncomeYear
              else .error .needsArt148ScopeConfirmationArt151_13
          | none => .ok none
      | some true =>
          match f.paymentDay with
          | none => .ok none
          | some pd =>
              if pd < jan1Inc then
                .error .invalidPaymentDateBeforeIncomeYear
              else
                match adjDay with
                | some adj => .ok (some (pd ≤ adj))
                | none =>
                    -- Outside 2025-2032 holiday calendar: <= May 25 is unambiguously timely;
                    -- > May 25 (e.g. Mon 2036-05-26 after Sun 2036-05-25) cannot be marked late without holiday table!
                    if pd ≤ nomDay then .ok (some true)
                    else .error .outsideCalendarRangePaymentTimelinessUnresolved
    match payCheck with
    | .error errSt => mk errSt none none none none
    | .ok earlyOpt =>
        match f.annualBudgetLawGrantsBonus with
        | none => mk .needsBudgetLawBonusConfirmation earlyOpt none none none
        | some false => mk .determinedNoBonusGranted earlyOpt none none none
        | some true =>
            let rateExceedsCap : Bool :=
              match f.budgetLawBonusRate with
              | some r => r.toRat > art151MaxBonusRat
              | none => false
            if rateExceedsCap then
              mk .invalidBonusRateExceeds10PctCap earlyOpt none none none
            else if f.bonusConditionsMet == some false then
              -- F8: Short-circuit failed bonus conditions without requesting missing rate or amount!
              mk .bonusConditionsNotMet earlyOpt f.budgetLawBonusRate (some 0) (some 0)
            else
              match f.budgetLawBonusRate with
              | none => mk .needsBonusRateOrAmount earlyOpt none none none
              | some r =>
                  match f.bonusConditionsMet, f.casOwedAndPaidBani with
                  | none, _ => mk .needsBonusRateOrAmount earlyOpt (some r) none none
                  | some false, _ => mk .bonusConditionsNotMet earlyOpt (some r) (some 0) (some 0)
                  | some true, none => mk .needsBonusRateOrAmount earlyOpt (some r) none none
                  | some true, some paid =>
                      let bExact : Rat := r.exactBani (paid : Bani)
                      mk .determinedWithBonus earlyOpt (some r) (some bExact) (exactWholeLeuOpt bExact)

/-!
## 7. Universal Invariants & Kernel-Verified Concrete Examples
-/

/-- Universal Art. 150(1) exemption invariant: full-year Art. 150(1) exemption (without contradictory
    settlement or mid-year exemption flags) ALWAYS yields 0 CAS due, `casRatePct = none` (never emits
    a misleading `0%` rate), and `d212ConstitutesTaxClaimTitleArt151_12 = some true`. -/
theorem art151_full_year_art150_1_exempt_zero_cas (f : Art151AnnualFacts)
    (hy : f.incomeYear = 2025 ∨ f.incomeYear = 2026)
    (hex : f.fullYearExemptArt150_1 = some true)
    (hnoent : f.enteredMidYearArt150Exemption ≠ some true)
    (hnomid : f.midYearArt150ExemptionMonth = none)
    (hnoground : f.midYearExemptionGround = none)
    (hnoset : f.settledUnderArt151_6_7Withholding ≠ some true) :
    (evalArt151AnnualSelfAssessmentForCoveredYear f).status = .exemptFullYearArt150_1 ∧
    (evalArt151AnnualSelfAssessmentForCoveredYear f).annualCasDueExactBani = some 0 ∧
    (evalArt151AnnualSelfAssessmentForCoveredYear f).casRatePct = none ∧
    (evalArt151AnnualSelfAssessmentForCoveredYear f).d212ConstitutesTaxClaimTitleArt151_12 = some true := by
  have hent : (f.enteredMidYearArt150Exemption == some true) = false := by
    cases he : f.enteredMidYearArt150Exemption with
    | none => rfl
    | some b => cases b with
      | false => rfl
      | true => exact False.elim (hnoent he)
  have hbeq : (f.settledUnderArt151_6_7Withholding == some true) = false := by
    cases hs : f.settledUnderArt151_6_7Withholding with
    | none => rfl
    | some b => cases b with
      | false => rfl
      | true => exact False.elim (hnoset hs)
  have h2025 := jan1MinimumWageBaniForYear_eq 2025 (Or.inl rfl)
  have h2026 := jan1MinimumWageBaniForYear_eq 2026 (Or.inr rfl)
  rcases hy with h | h <;>
    simp [evalArt151AnnualSelfAssessmentForCoveredYear, h2025, h2026, h, hex, hent, hnomid, hnoground, hbeq]

/-- Universal Art. 151(6)/(7) payer-merge invariant: splitting one payer `(pid, a + b)` into two rows
    `[(pid, a), (pid, b)]` produces the EXACT same source-withholding result. -/
theorem art151_split_same_payer_equals_merged (y m : Nat) (sk : Art151WithholdingSourceKind)
    (ex : Option Bool) (pid a b : Nat) (des : Option Nat) (desReal : Option Bool)
    (realCum : Option Nat) (cl : Option Bool) (cb : Option Nat) (ytd agr : Nat) :
    evalArt151SourceWithholdingAndD112ForCoveredYear ⟨y, m, sk, ex, [⟨pid, a, none⟩, ⟨pid, b, none⟩], des, desReal, realCum, cl, cb, ytd, agr⟩ =
    evalArt151SourceWithholdingAndD112ForCoveredYear ⟨y, m, sk, ex, [⟨pid, a + b, none⟩], des, desReal, realCum, cl, cb, ytd, agr⟩ := by
  simp [evalArt151SourceWithholdingAndD112ForCoveredYear, aggregatePayersDetailed, mergeDetailedPayerRow]

/-- Universal Art. 151(9) reconciliation conservation: `max(0, due - withheld) + min(due, withheld) = due`. -/
theorem art151_reconciliation_conservation (due withheld : Rat) :
    ratSubNonneg due withheld + (if due ≤ withheld then due else withheld) = due := by
  rw [Rat.add_comm]
  exact RatUtil.minRat_add_subNonneg due withheld

/-- Universal Art. 151(12) tax-claim title invariant: `d212IsTaxClaimTitleArt151_12` is ALWAYS `true`,
    regardless of `taxpayerMustFileD212`. -/
theorem art151_12_tax_claim_independent_of_filing_duty (f : Art151FrameworkFacts) :
    (evalArt151PaymentBonusAndCnppFrameworkForCoveredYear f).d212IsTaxClaimTitleArt151_12 = true := by
  simp only [evalArt151PaymentBonusAndCnppFrameworkForCoveredYear]
  repeat (first | rfl | split)

/-- Universal Art. 151(14) statutory bonus cap invariant: for post-OUG 128/2024 years (`≥ 2025`) with
    `paymentDay = none` and no pending Art. 151(11) payer-eligibility prompt, any bonus rate > 10%
    (integer or fractional) is ALWAYS rejected with `bonusExactBani = none`. -/
theorem art151_14_bonus_exceeding_10pct_rejected (f : Art151FrameworkFacts)
    (hy : f.incomeYear ≥ 2025)
    (hnopay : f.paymentDay = none)
    (hnoStmtWait : !(f.taxpayerMustFileD212 && f.taxpayerRequestedWithholdingStatement && f.hasQualifyingIpOrSportsPayer.isNone))
    (hgrant : f.annualBudgetLawGrantsBonus = some true)
    (hrate : ∃ r, f.budgetLawBonusRate = some r ∧ r.toRat > art151MaxBonusRat) :
    (evalArt151PaymentBonusAndCnppFrameworkForCoveredYear f).status = .invalidBonusRateExceeds10PctCap ∧
    (evalArt151PaymentBonusAndCnppFrameworkForCoveredYear f).bonusExactBani = none := by
  have hy1 : ¬ (f.incomeYear < 2025) := by omega
  have hw : (f.taxpayerMustFileD212 && f.taxpayerRequestedWithholdingStatement && f.hasQualifyingIpOrSportsPayer.isNone) = false := by
    cases h : (f.taxpayerMustFileD212 && f.taxpayerRequestedWithholdingStatement && f.hasQualifyingIpOrSportsPayer.isNone) <;> simp_all
  rcases hrate with ⟨r, hr, hgt⟩
  cases hsc : f.inArt148_1Or4Scope with
  | none =>
      simp [evalArt151PaymentBonusAndCnppFrameworkForCoveredYear, hy1, hw, hsc, hnopay, hgrant, hr, hgt]
  | some b =>
      cases b <;>
        simp [evalArt151PaymentBonusAndCnppFrameworkForCoveredYear, hy1, hw, hsc, hnopay, hgrant, hr, hgt]

/-- Kernel-verified concrete regression suite covering all F1–F8 fixes across all four Art. 151 evaluators. -/
theorem art151_core_examples :
    let r5 : Rate := { num := 5, den := 100, den_pos := by omega }
    let r75 : Rate := { num := 75, den := 1000, den_pos := by omega }
    let r10 : Rate := { num := 10, den := 100, den_pos := by omega }
    -- F1: Both halves of Art. 151(10) required! Two 30k IP estimates without realized -> needsRealized;
    --     realized 40k -> below 12 MW (no D212); one 40k estimate with realized 48,600 -> Art. 151(10) D212!
    let eF1NeedReal := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2026, 6, .intellectualPropertyArt72_2, some false, [⟨1, 3000000, none⟩, ⟨2, 3000000, none⟩], none, none, none, none, none, 0, 0⟩
    let eF1Real40k := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2026, 6, .intellectualPropertyArt72_2, some false, [⟨1, 3000000, none⟩, ⟨2, 3000000, none⟩], none, none, some 4000000, none, none, 0, 0⟩
    let eF1Est40Real486 := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2026, 6, .intellectualPropertyArt72_2, some false, [⟨1, 4000000, none⟩], none, none, some 4860000, none, none, 0, 0⟩
    let eF1PureIndepRec := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2026, some false, none, 6000000, [], false, none, 0, some 4860000, true, some false⟩
    -- F2: Employee with 60k IP -> 0 on BOTH annual and reconciliation; employee with 60k sport -> 12,150;
    --     mid-year July salary with 10k IP + 60k independent -> mixed review (never 0!); 30k pre-exemption vs 0 annual -> rejected!
    let eF2EmpIpRec := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2026, some false, some true, 0, [⟨1, .intellectualPropertyArt72_2, some 3000000, 6000000⟩], false, none, 0, none, false, some false⟩
    let eF2EmpSportRec := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2026, some false, some true, 0, [⟨1, .sportsContractArt68_1_2, some 3000000, 6000000⟩], false, none, 0, some 4860000, false, some false⟩
    let eF2MixedSal := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2026, .fullYearActive, 6000000, 0, 1000000, some false, some false, some true, some 7, some .art150_2BecomesSalariedEmployee, some 1000000, false, none, 0, none, 0⟩
    let eF2PreGtAnn := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2026, .fullYearActive, 0, 0, 0, some false, none, some true, some 7, some .art150_1PensionOrOwnSystem, some 3000000, false, some 2430000, 0, none, 0⟩
    -- F3: Full payer-settled 60k IP (12,150 withheld) -> settledByPayerWithholdingNoD212 (mustFileD212=false);
    --     30k PFA + 10k IP + request + independent Art. 122 D212 -> statement = true!
    let eF3Settled := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2026, .fullYearActive, 0, 0, 6000000, some false, some false, some false, none, none, none, false, some 4860000, 1215000, some true, 0⟩
    let eF3Stmt := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2026, some false, some false, 3000000, [⟨1, .intellectualPropertyArt72_2, some 1000000, 1000000⟩], false, none, 0, none, true, some true⟩
    -- F4: 60k income, 48.6k chosen, 1,000 advance -> non-refundable = false (matches evalArt151Cas!); below-12-MW advance -> true!
    let eF4MandAdv := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2026, .fullYearActive, 6000000, 0, 0, some false, none, some false, none, none, none, false, some 4860000, 0, none, 100000⟩
    let eF4BelowAdv := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2026, .fullYearActive, 3000000, 0, 0, some false, none, some false, none, none, none, false, none, 0, none, 100000⟩
    -- F5: Missing clause preserves payerWithholdsAtSource = some true; conflicting sole-payer designation rejected!
    let eF5NoClause := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2026, 6, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩], none, none, none, some false, none, 0, 0⟩
    let eF5ConflictSole := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2026, 6, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩], some 2, none, none, some true, some 4860000, 0, 100000⟩
    -- F6: Unapplied 24.3k credit rejected; 100 withheld on 97.2k base rejected;
    --     prior 12,151 on 12,150 target rejected; lawful partial 6,000 credit in (9) preserved (leaves 18,300)!
    let eF6Unapplied := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2026, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 4000000, 10000000⟩], false, none, 2430000, some 9720000, false, some false⟩
    let eF6Under := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2026, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 9720000, 9720000⟩], true, some 9720000, 10000, none, false, some false⟩
    let eF6Partial9 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 5000000, [⟨1, .intellectualPropertyArt72_2, some 6000000, 6000000⟩], true, some 4860000, 600000, some 9720000, true, some true⟩
    let eF6PriorOver := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩], none, none, none, some true, some 4860000, 1215100, 10000⟩
    -- F7 & F8: 2018 rejected; 2000 payment for 2025 rejected; 2036-05-26 on 2035 unresolved; 7.5% works;
    --          10% of 12,156 = 1,215.60 omits rounded (no 1,216!); failed conditions short-circuit without rate;
    --          no bonus omits 60-day OMF window; d212IsTaxClaimTitleArt151_12 = true even when mustFile = false!
    let eF7Yr2018 := evalArt151PaymentBonusAndCnppFrameworkForCoveredYear
      ⟨false, 2018, some true, none, some false, none, none, none, false, some false⟩
    let eF7Pay2000 := evalArt151PaymentBonusAndCnppFrameworkForCoveredYear
      ⟨true, 2025, some true, some (ymd 2000 1 1), some false, none, none, none, false, some false⟩
    let eF7Yr2035 := evalArt151PaymentBonusAndCnppFrameworkForCoveredYear
      ⟨true, 2035, some true, some (ymd 2036 5 26), some false, none, none, none, false, some false⟩
    let eF8Frac75 := evalArt151PaymentBonusAndCnppFrameworkForCoveredYear
      ⟨true, 2025, some true, some (ymd 2026 4 15), some true, some r75, some 1000000, some true, false, some false⟩
    let eF8Cap10 := evalArt151PaymentBonusAndCnppFrameworkForCoveredYear
      ⟨true, 2025, some true, some (ymd 2026 4 15), some true, some r10, some 1215600, some true, false, some false⟩
    let eF8FailCond := evalArt151PaymentBonusAndCnppFrameworkForCoveredYear
      ⟨true, 2025, some true, none, some true, none, none, some false, false, some false⟩
    let eF8NoBonus := evalArt151PaymentBonusAndCnppFrameworkForCoveredYear
      ⟨false, 2025, some true, none, some false, none, none, none, false, some false⟩
    let eF8Bonus5 := evalArt151PaymentBonusAndCnppFrameworkForCoveredYear
      ⟨true, 2025, some true, some (ymd 2026 4 15), some true, some r5, some 1215000, some true, true, some true⟩
    eF1NeedReal.status = .noPayerWithholdingNeedsRealizedTotalForArt151_10 ∧
    eF1NeedReal.taxpayerMustFileD212 = none ∧
    eF1Real40k.status = .below12MinimumWageThresholdNoWithholding ∧
    eF1Real40k.taxpayerMustFileD212 = some false ∧
    eF1Est40Real486.status = .noWithholdingFileD212Art151_10 ∧
    eF1Est40Real486.taxpayerMustFileD212 = some true ∧
    eF1PureIndepRec.status = .d212FilingRequiredGeneralArt151_1 ∧
    eF1PureIndepRec.payerMustIssueStatementArt151_11 = some false ∧
    eF2EmpIpRec.status = .below12MinimumWageNoAdditionalCasDue ∧
    eF2EmpSportRec.additionalD212PayableExactBani = some (1215000 : Rat) ∧
    eF2MixedSal.status = .mixedMidYearSalaryExemptionRequiresSeparateReview ∧
    eF2PreGtAnn.status = .inconsistentPreExemptionIncomeExceedsAnnual ∧
    eF3Settled.status = .settledByPayerWithholdingNoD212 ∧
    eF3Settled.mustFileD212ForCas = some false ∧
    eF3Stmt.payerMustIssueStatementArt151_11 = some true ∧
    eF4MandAdv.priorPaymentsNonRefundableArt151_4 = some false ∧
    eF4BelowAdv.priorPaymentsNonRefundableArt151_4 = some true ∧
    eF5NoClause.status = .missingContractualWithholdingClause ∧
    eF5NoClause.payerWithholdsAtSource = some true ∧
    eF5ConflictSole.status = .conflictingSolePayerDesignation ∧
    eF6Unapplied.status = .inconsistentWithholdingInputs ∧
    eF6Under.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    eF6Partial9.additionalD212PayableExactBani = some (1830000 : Rat) ∧
    eF6PriorOver.status = .excessPriorWithholdingExceedsTarget ∧
    eF7Yr2018.status = .beforeOug128Post2025Regime ∧
    eF7Pay2000.status = .invalidPaymentDateBeforeIncomeYear ∧
    eF7Yr2035.status = .outsideCalendarRangePaymentTimelinessUnresolved ∧
    eF8Frac75.bonusExactBani = some (75000 : Rat) ∧
    eF8Cap10.bonusExactBani = some (121560 : Rat) ∧
    eF8Cap10.bonusRoundedBani = none ∧
    eF8FailCond.status = .bonusConditionsNotMet ∧
    eF8NoBonus.d212IsTaxClaimTitleArt151_12 = true ∧
    eF8NoBonus.omfProcedureWindowDaysArt151_15 = none ∧
    eF8Bonus5.omfProcedureWindowDaysArt151_15 = some 60 ∧
    eF8Bonus5.bonusExactBani = some (60750 : Rat) := by
  decide +kernel

/-- Kernel regressions for all 5 remaining review findings + narrow notes in `art_151_2e56fee1.md`. -/
theorem art151_final_review_checks :
    -- 1. Sports 60k fully settled -> settledByPayerWithholdingNoD212 (no D212); 100 withheld + settled=true -> rejected!
    let eSportSettled := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 0, 6000000, 0, some false, none, some false, none, none, none, false, some 4860000, 1215000, some true, 0⟩
    let eContraSettle := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 0, 6000000, 0, some false, none, some false, none, none, none, false, some 4860000, 10000, some true, 0⟩
    let ePre80v60 := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2026, .fullYearActive, 6000000, 0, 0, some false, some false, some true, some 7, some .art150_2BecomesSalariedEmployee, some 8000000, false, some 4860000, 0, none, 0⟩
    -- 2. Claimed withholding must NOT override Art. 151(10) (40k->60k, 48599.99->48600, 45k->97.2k)
    let eArt10Over1 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 4000000, 6000000⟩], true, some 4860000, 1215000, none, false, some false⟩
    let eArt10Over2 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 4859999, 4860000⟩], true, some 4860000, 1215000, none, false, some false⟩
    let eArt10Over3 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 4500000, 9720000⟩], true, some 4860000, 1215000, some 9720000, false, some false⟩
    -- 3. Early returns never certify unsupported credits (pensioner + 24.3k wh=false; 60k->40k + 30k credit; wb=100; wb=none)
    let ePenCredBad := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some true, none, 0, [], false, none, 2430000, none, false, some false⟩
    let eBelowOver30k := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 6000000, 4000000⟩], true, some 4860000, 3000000, none, false, some false⟩
    let eBelowBadBase := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 6000000, 4000000⟩], true, some 10000, 2500, none, false, some false⟩
    let eBelowNoBase := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 6000000, 4000000⟩], true, none, 1215000, none, false, some false⟩
    -- 4. Art. 151(7): A=60k, B=30k, B designated & realized >= 12 MW -> accepted!; A >= 12 MW vs total 40k -> impossible!;
    --    prospective missing clause -> missingContractualClauseProspectiveArt151_7 & payerWithholdsAtSource = none!
    let e151_7B := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩, ⟨2, 3000000, none⟩], some 2, some true, some 7000000, some true, some 4860000, 0, 1215000⟩
    let e151_7Imp := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩, ⟨2, 3000000, none⟩], some 1, some true, some 4000000, some true, some 4860000, 0, 1215000⟩
    let e151_7ProspMiss := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩, ⟨2, 3000000, none⟩], some 1, none, none, some false, none, 0, 0⟩
    -- 5. Missing evidence asks cleanly (never "Not applicable"): independent Art. 122 duty, payer eligibility, Art. 148 scope
    let eMissIndep122 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 3000000, [⟨1, .intellectualPropertyArt72_2, some 1000000, 1000000⟩], false, none, 0, none, true, none⟩
    let eMissQualPayer := evalArt151PaymentBonusAndCnppFrameworkForCoveredYear
      ⟨true, 2025, some true, none, some false, none, none, none, true, none⟩
    let eMissArt148 := evalArt151PaymentBonusAndCnppFrameworkForCoveredYear
      ⟨true, 2025, none, some (ymd 2026 4 15), some false, none, none, none, false, some false⟩
    eSportSettled.status = .settledByPayerWithholdingNoD212 ∧
    eSportSettled.mustFileD212ForCas = some false ∧
    eContraSettle.status = .inconsistentOrUndercollectedSettlementRequiresCorrection ∧
    eContraSettle.mustFileD212ForCas = none ∧
    ePre80v60.status = .inconsistentPreExemptionIncomeExceedsAnnual ∧
    eArt10Over1.status = .art151_10FilingRequiredIrregularWithholdingRequiresCorrection ∧
    eArt10Over1.mustFileD212 = some true ∧
    eArt10Over1.creditedWithheldCasBani = none ∧
    eArt10Over2.status = .art151_10FilingRequiredIrregularWithholdingRequiresCorrection ∧
    eArt10Over3.status = .art151_10FilingRequiredIrregularWithholdingRequiresCorrection ∧
    ePenCredBad.status = .inconsistentWithholdingInputs ∧
    ePenCredBad.totalAnnualCasDueExactBani = some 0 ∧
    ePenCredBad.creditedWithheldCasBani = none ∧
    eBelowOver30k.status = .excessWithholdingCreditRequiresCorrection ∧
    eBelowOver30k.totalAnnualCasDueExactBani = some 0 ∧
    eBelowOver30k.creditedWithheldCasBani = none ∧
    eBelowBadBase.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    eBelowNoBase.status = .needsWithheldBaseAmount ∧
    e151_7B.status = .payerWithholdsAndFilesD112 ∧
    e151_7B.selectedPayerId = some 2 ∧
    e151_7Imp.status = .inconsistentRealizedTotalsArt151_7 ∧
    e151_7Imp.d112AdjustedDueDay = none ∧
    e151_7ProspMiss.status = .missingContractualClauseProspectiveArt151_7 ∧
    e151_7ProspMiss.payerWithholdsAtSource = none ∧
    eMissIndep122.status = .needsIndependentArt122DutyForStatementArt151_11 ∧
    eMissQualPayer.status = .needsQualifyingPayerConfirmationArt151_11 ∧
    eMissArt148.status = .needsArt148ScopeConfirmationArt151_13 := by
  decide +kernel

/-- Kernel regressions for all 5 remaining approval-pass items in `art_151_b170bef1.md`. -/
theorem art151_approval_pass_checks :
    -- 1. Independent activity alone 60k + 12,150 claimed payer withholding + settled=false/none -> rejected (never 0 payable!)
    let ePfaNo := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 6000000, 0, 0, some false, none, some false, none, none, none, false, some 4860000, 1215000, some false, 0⟩
    let ePfaMiss := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 6000000, 0, 0, some false, none, some false, none, none, none, false, some 4860000, 1215000, none, 0⟩
    -- 1b. Only 60k sport + 100 withheld + settled=none/false -> referred (never 12,050 balance!)
    let eSportPartial := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 0, 6000000, 0, some false, none, some false, none, none, none, false, some 4860000, 10000, none, 0⟩
    -- 2. IP est 40k, real 60k, wh=false, 0 or 12,150 + leftover base 48,600 -> preserves D212 duty + 2026-05-25 deadline!
    let eNoCash := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 4000000, 6000000⟩], false, some 4860000, 0, none, false, some false⟩
    let eSmallFalse := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 4000000, 6000000⟩], false, some 4860000, 1215000, none, false, some false⟩
    -- 3. Sole IP est 40k & real 40k (or 0/0, or missing est) with applied=true, base 48,600 & 12,150 -> NO credit!
    let eLowInelig := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 4000000, 4000000⟩], true, some 4860000, 1215000, none, false, some false⟩
    let eLowZero := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 0, 0⟩], true, some 4860000, 1215000, none, false, some false⟩
    let eLowNoEst := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, none, 4000000⟩], true, some 4860000, 1215000, none, false, some false⟩
    -- 4. Multi-payer A(60k est, 30k real) + B(30k est, 30k real): neither reached 48,600 -> NO settlement, NO (9) top-up!
    let eMultiSplit := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0,
       [⟨1, .intellectualPropertyArt72_2, some 6000000, 3000000⟩, ⟨2, .intellectualPropertyArt72_2, some 3000000, 3000000⟩],
       true, some 4860000, 1215000, none, false, some false⟩
    let eMultiSplit24 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 3720000,
       [⟨1, .intellectualPropertyArt72_2, some 6000000, 3000000⟩, ⟨2, .intellectualPropertyArt72_2, some 3000000, 3000000⟩],
       true, some 4860000, 1215000, some 9720000, false, some false⟩
    let eMultiGood := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0,
       [⟨1, .intellectualPropertyArt72_2, some 6000000, 1000000⟩, ⟨2, .intellectualPropertyArt72_2, some 3000000, 5000000⟩],
       true, some 4860000, 1215000, none, false, some false⟩
    -- 4b. Prospective with known annual total 40,000 or 48,599.99 and omitted realization -> NO prospective withholding or D112!
    let eProspLow := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩, ⟨2, 3000000, none⟩], some 2, none, some 4859999, some true, some 4860000, 0, 50000⟩
    ePfaNo.status = .inconsistentOrUndercollectedSettlementRequiresCorrection ∧
    ePfaNo.netD212PayableExactBani = none ∧
    ePfaNo.mustFileD212ForCas = some true ∧
    ePfaMiss.status = .inconsistentOrUndercollectedSettlementRequiresCorrection ∧
    ePfaMiss.netD212PayableExactBani = none ∧
    eSportPartial.status = .inconsistentOrUndercollectedSettlementRequiresCorrection ∧
    eSportPartial.netD212PayableExactBani = none ∧
    eNoCash.status = .inconsistentWithholdingInputs ∧
    eNoCash.mustFileD212 = some true ∧
    eNoCash.d212AdjustedDueDay = some (ymd 2026 5 25) ∧
    eSmallFalse.status = .inconsistentWithholdingInputs ∧
    eSmallFalse.mustFileD212 = some true ∧
    eSmallFalse.d212AdjustedDueDay = some (ymd 2026 5 25) ∧
    eLowInelig.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    eLowInelig.totalAnnualCasDueExactBani = some 0 ∧
    eLowInelig.creditedWithheldCasBani = none ∧
    eLowZero.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    eLowZero.creditedWithheldCasBani = none ∧
    eLowNoEst.status = .needsSourceEstimatesForArt151_10 ∧
    eLowNoEst.totalAnnualCasDueExactBani = some 0 ∧
    eLowNoEst.creditedWithheldCasBani = none ∧
    eMultiSplit.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    eMultiSplit.mustFileD212 = some true ∧
    eMultiSplit.creditedWithheldCasBani = none ∧
    eMultiSplit24.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    eMultiSplit24.mustFileD212 = some true ∧
    eMultiSplit24.creditedWithheldCasBani = none ∧
    eMultiGood.status = .withholdingSufficientNoAdditionalD212 ∧
    eProspLow.status = .designatedPayerRealizedBelow12MinimumWageArt151_7 ∧
    eProspLow.payerWithholdsAtSource = some false ∧
    eProspLow.taxpayerMustFileD212 = some false ∧
    eProspLow.d112AdjustedDueDay = none := by
  decide +kernel

/-- Kernel regressions for the final 2 blockers in `art_151_3a55b7b3.md`:
    1) Token/zero sports payments cannot unlock 12,150 credit; ambiguous mixed/aggregate annual IP defers to reconciliation;
    2) Failed Art. 151(7) designation never reports Art. 151(10); decisive facts first on `knownHighBare` & `lownone`. -/
theorem art151_final_2item_approval_checks :
    let eTinyOmit := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 5999900, 100, 0, some false, none, some false, none, none, none, false, some 4860000, 1215000, none, 0⟩
    let eSmallest := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 6000000, 1, 0, some false, none, some false, none, none, none, false, some 4860000, 1215000, none, 0⟩
    let eMultiAnnualNo := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 3720000, 0, 6000000, some false, some false, some false, none, none, none, false, some 9720000, 1215000, some false, 0⟩
    let eValidSport := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 0, 6000000, 0, some false, none, some false, none, none, none, false, some 4860000, 1215000, some true, 0⟩
    let eBelowZeroSport := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 0, [⟨1, .sportsContractArt68_1_2, some 6000000, 0⟩], true, some 4860000, 1215000, none, false, some false⟩
    let eZeroSport := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 6000000, [⟨1, .sportsContractArt68_1_2, some 6000000, 0⟩], true, some 4860000, 1215000, none, false, some false⟩
    let eTinyR24 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 9719900, [⟨1, .sportsContractArt68_1_2, some 6000000, 100⟩], true, some 4860000, 1215000, some 9720000, false, some false⟩
    let eValidSportBelow12 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 0, [⟨1, .sportsContractArt68_1_2, some 6000000, 4000000⟩], true, some 4860000, 1215000, none, false, some false⟩
    let eHighLowBare := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩, ⟨2, 3000000, none⟩], some 1, some false, some 6000000, none, none, 0, 0⟩
    let eKnownHighBare := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0,
       [⟨1, .intellectualPropertyArt72_2, some 6000000, 3000000⟩, ⟨2, .intellectualPropertyArt72_2, none, 3000000⟩],
       false, none, 0, some 4860000, false, some false⟩
    let eLowNone := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩, ⟨2, 3000000, none⟩], none, none, some 4859999, none, none, 0, 50000⟩
    eTinyOmit.status = .inconsistentOrUndercollectedSettlementRequiresCorrection ∧
    eTinyOmit.netD212PayableExactBani = none ∧
    eTinyOmit.mustFileD212ForCas = some true ∧
    eSmallest.status = .inconsistentOrUndercollectedSettlementRequiresCorrection ∧
    eSmallest.netD212PayableExactBani = none ∧
    eMultiAnnualNo.status = .referToPayerWithholdingReconciliation ∧
    eMultiAnnualNo.annualCasDueExactBani = some (2430000 : Rat) ∧
    eMultiAnnualNo.netD212PayableExactBani = none ∧
    eMultiAnnualNo.mustFileD212ForCas = none ∧
    eMultiAnnualNo.adjustedDueDay = none ∧
    eValidSport.status = .settledByPayerWithholdingNoD212 ∧
    eValidSport.mustFileD212ForCas = some false ∧
    eBelowZeroSport.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    eBelowZeroSport.totalAnnualCasDueExactBani = some 0 ∧
    eBelowZeroSport.creditedWithheldCasBani = none ∧
    eZeroSport.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    eZeroSport.mustFileD212 = some true ∧
    eZeroSport.d212AdjustedDueDay = some (ymd 2026 5 25) ∧
    eZeroSport.creditedWithheldCasBani = none ∧
    eTinyR24.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    eTinyR24.mustFileD212 = some true ∧
    eTinyR24.creditedWithheldCasBani = none ∧
    eValidSportBelow12.status = .below12MinimumWageNoAdditionalCasDue ∧
    eValidSportBelow12.creditedWithheldCasBani = some 1215000 ∧
    eHighLowBare.status = .designatedPayerRealizedBelow12MinimumWageArt151_7 ∧
    eHighLowBare.taxpayerMustFileD212 = some true ∧
    eHighLowBare.d212FilingBasis = some .art151_1GeneralOrPayerLevelReview ∧
    eKnownHighBare.status = .d212FilingRequiredGeneralArt151_1 ∧
    eKnownHighBare.mustFileD212 = some true ∧
    eLowNone.status = .designatedPayerRealizedBelow12MinimumWageArt151_7 ∧
    eLowNone.payerWithholdsAtSource = some false ∧
    eLowNone.taxpayerMustFileD212 = some false ∧
    eLowNone.d212FilingBasis = none := by
  decide +kernel

/-- Kernel regressions for the final P1 item & excess-credit evidence preservation (`art_151_a56ac312.md`):
    1) Same-payer empty IP row (0/0) in either order NEVER disables the sports gross ceiling (`0/0`, `60k/0`, `97,199/1`);
    2) Zero-realization positive-estimate IP (`ipEst0`) rejects unsupported credit while preserving zero due / D212 duty;
    3) Positive realized net IP (`10,000` on `60,000` est) remains separate from the sports gross ceiling;
    4) Excess credit (`12,150.01`) on `tinyomit` preserves `annualCasDueExactBani = 12,150` and `mustFileD212ForCas = some true`. -/
theorem art151_empty_ip_and_excess_credit_checks :
    let sp0 := Art151ReconciliationSource.mk 1 .sportsContractArt68_1_2 (some 6000000) 0
    let sp1 := Art151ReconciliationSource.mk 1 .sportsContractArt68_1_2 (some 6000000) 100
    let ip0 := Art151ReconciliationSource.mk 1 .intellectualPropertyArt72_2 (some 0) 0
    let ipEst0Row := Art151ReconciliationSource.mk 1 .intellectualPropertyArt72_2 (some 6000000) 0
    let ipPosRow := Art151ReconciliationSource.mk 1 .intellectualPropertyArt72_2 (some 6000000) 1000000
    let rPair0 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 0, [sp0, ip0], true, some 4860000, 1215000, none, false, some false⟩
    let rPair60 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 6000000, [sp0, ip0], true, some 4860000, 1215000, none, false, some false⟩
    let rPair60Rev := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 6000000, [ip0, sp0], true, some 4860000, 1215000, none, false, some false⟩
    let rPair24 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 9719900, [sp1, ip0], true, some 4860000, 1215000, some 9720000, false, some false⟩
    let rIpEst0Zero := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [ipEst0Row], true, some 4860000, 1215000, none, false, some false⟩
    let rIpEst0Pfa := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 6000000, [ipEst0Row], true, some 4860000, 1215000, none, false, some false⟩
    let rIpPosControl := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [ipPosRow], true, some 4860000, 1215000, none, false, some false⟩
    let rTinyOver := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 5999900, 100, 0, some false, none, some false, none, none, none, false, some 4860000, 1215001, none, 0⟩
    rPair0.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rPair0.totalAnnualCasDueExactBani = some 0 ∧
    rPair0.creditedWithheldCasBani = none ∧
    rPair60.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rPair60.mustFileD212 = some true ∧
    rPair60.d212AdjustedDueDay = some (ymd 2026 5 25) ∧
    rPair60.creditedWithheldCasBani = none ∧
    rPair60Rev.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rPair60Rev.mustFileD212 = some true ∧
    rPair60Rev.creditedWithheldCasBani = none ∧
    rPair24.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rPair24.mustFileD212 = some true ∧
    rPair24.d212AdjustedDueDay = some (ymd 2026 5 25) ∧
    rPair24.creditedWithheldCasBani = none ∧
    rIpEst0Zero.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rIpEst0Zero.totalAnnualCasDueExactBani = some 0 ∧
    rIpEst0Zero.creditedWithheldCasBani = none ∧
    rIpEst0Pfa.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rIpEst0Pfa.mustFileD212 = some true ∧
    rIpEst0Pfa.d212AdjustedDueDay = some (ymd 2026 5 25) ∧
    rIpEst0Pfa.creditedWithheldCasBani = none ∧
    rIpPosControl.status = .below12MinimumWageNoAdditionalCasDue ∧
    rIpPosControl.creditedWithheldCasBani = some 1215000 ∧
    rTinyOver.status = .excessWithholdingCreditRequiresCorrection ∧
    rTinyOver.annualCasDueExactBani = some 1215000 ∧
    rTinyOver.annualCasDueRoundedBani = some 1215000 ∧
    rTinyOver.mustFileD212ForCas = some true ∧
    rTinyOver.adjustedDueDay = some (ymd 2026 5 25) ∧
    rTinyOver.netD212PayableExactBani = none := by
  decide +kernel

/-- Universal P1-1 ceiling theorem: whenever `3 * casWithheld > 3 * sportsGross + 5 * ipNet`,
    `exceedsWithholdableGross` is `true` (exact zero-truncation check for `sportsGross + ipNet / 0.6`). -/
theorem art151_gross_ceiling_exact_iff (wh sp ip : Nat) :
    exceedsWithholdableGross wh sp ip = true ↔ 3 * wh > 3 * sp + 5 * ip := by
  simp [exceedsWithholdableGross, maxWithholdableGrossTimes3]

/-- Universal P1-2 agreement theorem: for any 2025-2026 non-exempt taxpayer with total income in
    `[12 MW, 24 MW)` (`48,600 <= indep + ip < 97,200`) where a single qualifying IP payer validly
    withheld `12,150` on `48,600` (with `ip >= 7,290` net so `gross >= 12,150`), BOTH
    `evalArt151AnnualSelfAssessmentForCoveredYear` (with confirmed settlement) AND `evalArt151MultiSourceReconciliationForCoveredYear`
    agree on `mustFileD212 = some false`! -/
theorem art151_annual_reconciliation_agree_below_24MinimumWage (y indep ip est : Nat)
    (hy : y = 2025 ∨ y = 2026)
    (hLow : 4860000 ≤ indep + ip) (hHigh : indep + ip < 9720000)
    (hEst : 4860000 ≤ est) (hIpGross : 3645000 ≤ 5 * ip) :
    (evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨y, .fullYearActive, indep, 0, ip, some false, some false, some false, none, none, none,
       false, some 4860000, 1215000, some true, 0⟩).mustFileD212ForCas = some false ∧
    (evalArt151MultiSourceReconciliationForCoveredYear
      ⟨y, some false, some false, indep, [⟨1, .intellectualPropertyArt72_2, some est, ip⟩],
       true, some 4860000, 1215000, none, false, some false⟩).mustFileD212 = some false := by
  have hIpPos : ip ≠ 0 := by omega
  have hIpGt : 0 < ip := by omega
  have hEstGt : 0 < est := by omega
  have hNotLt12 : ¬ (indep + ip < 4860000) := by omega
  have hNotGe24 : ¬ (indep + ip ≥ 9720000) := by omega
  have hFiveIpNz : 5 * ip ≠ 0 := by omega
  have hFiveIpGt : 0 < 5 * ip := by omega
  have hNotOverGross5 : ¬ (3645000 > 5 * ip) := by omega
  have hLeGross5 : 3645000 ≤ 5 * ip := hIpGross
  have hCasEq : art151CasRate.exactBani (4860000 : Bani) = (1215000 : Rat) := by decide +kernel
  have hmw := jan1MinimumWageBaniForYear_eq y hy
  rcases hy with rfl | rfl <;>
    exact ⟨by simp [evalArt151AnnualSelfAssessmentForCoveredYear, hmw, maxWithholdableGrossTimes3,
                    hIpPos, hNotLt12, hNotGe24, hNotOverGross5, hFiveIpGt, hCasEq],
           by simp [evalArt151MultiSourceReconciliationForCoveredYear, hmw, aggregatePayersById,
                    mergePayerRow, addPayerGrossRow, addPayerGrossRow.go, maxWithholdableGrossTimes3,
                    hIpGt, hEstGt, hEst, hNotLt12, hNotGe24, hFiveIpNz, hFiveIpGt, hLeGross5, hCasEq]⟩

/-- Kernel regressions for ALL 3 P1 + 3 P2 + P3-2 findings in Opus 5.5 review `art_151_f2e96230.md`. -/
theorem art151_ip_credit_and_base_checks :
    -- P1-1: 0.01 lei (1 ban) realized IP MUST NOT unlock 12,150 credit (solo or with sports);
    --       48,600 net IP (81k gross) MUST NOT accept 100,000 withheld on 400,000 base in either evaluator;
    --       10,000 net IP (16,666.67 gross) with 12,150 withheld STILL passes!
    let rBanSolo := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 6000000, [⟨1, .intellectualPropertyArt72_2, some 6000000, 1⟩],
       true, some 4860000, 1215000, none, false, some false⟩
    let rBanPair := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 6000000,
       [⟨1, .sportsContractArt68_1_2, some 6000000, 0⟩, ⟨1, .intellectualPropertyArt72_2, some 0, 1⟩],
       true, some 4860000, 1215000, none, false, some false⟩
    let rBan24 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 9719900,
       [⟨1, .sportsContractArt68_1_2, some 6000000, 100⟩, ⟨1, .intellectualPropertyArt72_2, some 0, 1⟩],
       true, some 4860000, 1215000, some 9720000, false, some false⟩
    let rHugeRec := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 4860000, 4860000⟩],
       true, some 40000000, 10000000, none, false, some false⟩
    let rHugeAnn := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 0, 0, 4860000, some false, some false, some false, none, none, none,
       false, some 40000000, 10000000, some true, 0⟩
    let rCtrl10k := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 6000000, 1000000⟩],
       true, some 4860000, 1215000, none, false, some false⟩
    -- P1-2: 10k indep + 60k IP + 12,150 withheld on 48.6k -> annual & reconciliation AGREE (no D212 when settled,
    --       open when unconfirmed or on 12,150.01 excess)!
    let rAgreeRec := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 1000000, [⟨1, .intellectualPropertyArt72_2, some 6000000, 6000000⟩],
       true, some 4860000, 1215000, none, false, some false⟩
    let rAgreeAnnTrue := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 1000000, 0, 6000000, some false, some false, some false, none, none, none,
       false, some 4860000, 1215000, some true, 0⟩
    let rAgreeAnnNone := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 1000000, 0, 6000000, some false, some false, some false, none, none, none,
       false, some 4860000, 1215000, none, 0⟩
    let rAgreeAnnExc := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 1000000, 0, 6000000, some false, some false, some false, none, none, none,
       false, some 4860000, 1215001, none, 0⟩
    -- P1-3: Omitted mid-year exemption asks (`needsMidYearArt150ExemptionCheck`), entered=true without month asks!
    let rMidAsk := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 6000000, 0, 0, some false, none, none, none, none, none,
       false, some 4860000, 0, none, 0⟩
    let rMidMonthAsk := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 6000000, 0, 0, some false, none, some true, none, none, none,
       false, some 4860000, 0, none, 0⟩
    -- P2-1: Empty payer 2 (est 0, real 0) dropped before counting payers in BOTH reconciliation & withholding!
    let rDropRec := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 2000000,
       [⟨1, .intellectualPropertyArt72_2, some 6000000, 4000000⟩,
        ⟨2, .intellectualPropertyArt72_2, some 0, 0⟩],
       true, some 4860000, 1215000, none, false, some false⟩
    let rDropWh := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩, ⟨2, 0, some 0⟩],
       none, none, none, some true, some 4860000, 1000000, 500000⟩
    -- P2-2: Sports 100k, base 97.2k, wh 100,001 AND 50k indep + 30k sports, wh 30,001 -> D212 stays open (`none`)!
    let rTypo100k := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 0, [⟨1, .sportsContractArt68_1_2, some 10000000, 10000000⟩],
       true, some 9720000, 10000100, none, false, some false⟩
    let rTypo30k := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 5000000, [⟨1, .sportsContractArt68_1_2, some 6000000, 3000000⟩],
       true, some 4860000, 3000100, none, false, some false⟩
    -- P2-3: IP 60k, pension from July, 30k pre-July, chosen 24.3k, payer withheld 6,075 -> accepted when settled, open when none!
    let rMidWhSettled := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 0, 0, 6000000, some false, some false, some true, some 7,
       some .art150_1PensionOrOwnSystem, some 3000000, false, some 2430000, 607500, some true, 0⟩
    let rMidWhOpen := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 0, 0, 6000000, some false, some false, some true, some 7,
       some .art150_1PensionOrOwnSystem, some 3000000, false, some 2430000, 607500, none, 0⟩
    -- P3-2: Reconciliation with withholding applied=true and 0 withheld -> invalid/undercollected (never normal (9)!)
    let rZeroWh9 := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 5000000, [⟨1, .intellectualPropertyArt72_2, some 6000000, 6000000⟩],
       true, some 4860000, 0, some 9720000, false, some false⟩
    rBanSolo.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rBanSolo.creditedWithheldCasBani = none ∧ rBanSolo.mustFileD212 = some true ∧
    rBanPair.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rBanPair.creditedWithheldCasBani = none ∧ rBanPair.mustFileD212 = some true ∧
    rBan24.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rBan24.creditedWithheldCasBani = none ∧ rBan24.mustFileD212 = some true ∧
    rHugeRec.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rHugeRec.creditedWithheldCasBani = none ∧ rHugeRec.mustFileD212 = none ∧
    rHugeAnn.status = .inconsistentOrUndercollectedSettlementRequiresCorrection ∧
    rHugeAnn.mustFileD212ForCas = none ∧
    rCtrl10k.status = .below12MinimumWageNoAdditionalCasDue ∧ rCtrl10k.creditedWithheldCasBani = some 1215000 ∧
    rAgreeRec.status = .withholdingSufficientNoAdditionalD212 ∧ rAgreeRec.mustFileD212 = some false ∧
    rAgreeAnnTrue.status = .settledByPayerWithholdingNoD212 ∧ rAgreeAnnTrue.mustFileD212ForCas = some false ∧
    rAgreeAnnNone.status = .referToPayerWithholdingReconciliation ∧ rAgreeAnnNone.mustFileD212ForCas = none ∧
    rAgreeAnnExc.status = .excessWithholdingCreditRequiresCorrection ∧ rAgreeAnnExc.mustFileD212ForCas = none ∧
    rMidAsk.status = .needsMidYearArt150ExemptionCheck ∧ rMidAsk.annualCasDueExactBani = none ∧
    rMidMonthAsk.status = .needsMidYearExemptionMonth ∧
    rDropRec.status = .withholdingSufficientNoAdditionalD212 ∧ rDropRec.mustFileD212 = some false ∧
    rDropWh.status = .payerWithholdsAndFilesD112 ∧ rDropWh.distinctPayersCount = 1 ∧
    rTypo100k.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧ rTypo100k.mustFileD212 = none ∧
    rTypo30k.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧ rTypo30k.mustFileD212 = none ∧
    rMidWhSettled.status = .settledByPayerWithholdingNoD212 ∧ rMidWhSettled.mustFileD212ForCas = some false ∧
    rMidWhSettled.annualCasDueExactBani = some 607500 ∧
    rMidWhOpen.status = .referToPayerWithholdingReconciliation ∧ rMidWhOpen.mustFileD212ForCas = none ∧
    rZeroWh9.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rZeroWh9.creditedWithheldCasBani = none := by
  decide +kernel

/-- Kernel regressions for ALL 3 blocking findings + P3-1 pooling residual in Astra-3 review `art_151_e9332739.md`. -/
theorem art151_zero_estimate_payer_checks :
    -- Finding 1a (`Designate2x0` & `Designate1x0`): zero-estimate payer 2 without proven zero realization MUST NOT be dropped!
    let rDes2x0 := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩, ⟨2, 0, none⟩],
       some 2, some true, some 7000000, some true, some 4860000, 0, 50000⟩
    let rDes1x0 := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false, [⟨1, 6000000, none⟩, ⟨2, 0, none⟩],
       some 1, some false, some 7000000, some true, some 4860000, 0, 50000⟩
    -- Finding 1b (`AllZTrue` & `AllNTrue`): 0/0 or none/0 IP placeholder MUST NOT flip Art. 151(11) statement duty to true!
    let rAllZ := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 6000000, [⟨1, .intellectualPropertyArt72_2, some 0, 0⟩],
       false, none, 0, some 4860000, true, some true⟩
    let rAllN := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 6000000, [⟨1, .intellectualPropertyArt72_2, none, 0⟩],
       false, none, 0, some 4860000, true, some true⟩
    -- Finding 2 (`PensionBanOver`, `SalaryBanOver`, equality 50,000, mixed mid-year deferral):
    --   60k annual IP, 30k pre-July -> max pre-event gross = 50,000.00! 50,000.01 rejected; 50,000.00 allowed!
    let rPenOver := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 0, 0, 6000000, some false, some false, some true, some 7,
       some .art150_1PensionOrOwnSystem, some 3000000, false, some 20000004, 5000001, some true, 0⟩
    let rSalOver := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 0, 0, 6000000, some false, some false, some true, some 7,
       some .art150_2BecomesSalariedEmployee, some 3000000, false, some 20000004, 5000001, some true, 0⟩
    let rPenEq50k := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 0, 0, 6000000, some false, some false, some true, some 7,
       some .art150_1PensionOrOwnSystem, some 3000000, false, some 20000000, 5000000, some true, 0⟩
    let rMixedMid := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 4000000, 0, 6000000, some false, some false, some true, some 7,
       some .art150_1PensionOrOwnSystem, some 3000000, false, some 2430000, 607500, some true, 0⟩
    -- Finding 3 (`UnderBanAnnualNone`, `UnderBanAnnualFalse`, `UnderBanRec`, positive 24-MW control):
    --   10k indep + 60k IP (< 24 MW), chosen 60k (15k due), 14,999.99 withheld -> D212 & deadline stay open (`none`)!
    let rUnderNone := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 1000000, 0, 6000000, some false, some false, some false, none, none, none,
       false, some 6000000, 1499999, none, 0⟩
    let rUnderFalse := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 1000000, 0, 6000000, some false, some false, some false, none, none, none,
       false, some 6000000, 1499999, some false, 0⟩
    let rPos24 := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 3720000, 0, 6000000, some false, some false, some false, none, none, none,
       false, some 9720000, 1215000, none, 0⟩
    -- Residual Opus P3-1 (`Pool2x60000.01`, merged under A, solo A):
    --   Sports A 60k/60k + Sports B 10k/20k (< 48.6k): B cannot qualify and A cannot fund 60,000.01 -> rejected!
    let rPoolSplit := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 0,
       [⟨1, .sportsContractArt68_1_2, some 6000000, 6000000⟩, ⟨2, .sportsContractArt68_1_2, some 1000000, 2000000⟩],
       true, some 24000004, 6000001, none, false, some false⟩
    let rPoolMerged := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 0,
       [⟨1, .sportsContractArt68_1_2, some 6000000, 6000000⟩, ⟨1, .sportsContractArt68_1_2, some 1000000, 2000000⟩],
       true, some 24000004, 6000001, none, false, some false⟩
    rDes2x0.status = .payerWithholdsAndFilesD112 ∧ rDes2x0.selectedPayerId = some 2 ∧
    rDes2x0.d112AdjustedDueDay = some (ymd 2025 12 19) ∧
    rDes1x0.status = .designatedPayerRealizedBelow12MinimumWageArt151_7 ∧ rDes1x0.payerWithholdsAtSource = some false ∧
    rAllZ.payerMustIssueStatementArt151_11 = some false ∧
    rAllN.payerMustIssueStatementArt151_11 = some false ∧
    rPenOver.status = .inconsistentOrUndercollectedSettlementRequiresCorrection ∧
    rSalOver.status = .inconsistentOrUndercollectedSettlementRequiresCorrection ∧
    rPenEq50k.status = .settledByPayerWithholdingNoD212 ∧ rPenEq50k.mustFileD212ForCas = some false ∧
    rMixedMid.status = .referToPayerWithholdingReconciliation ∧ rMixedMid.mustFileD212ForCas = none ∧
    rUnderNone.status = .referToPayerWithholdingReconciliation ∧
    rUnderNone.annualCasDueExactBani = some 1500000 ∧
    rUnderNone.mustFileD212ForCas = none ∧ rUnderNone.adjustedDueDay = none ∧
    rUnderFalse.status = .referToPayerWithholdingReconciliation ∧
    rUnderFalse.mustFileD212ForCas = none ∧ rUnderFalse.adjustedDueDay = none ∧
    rPos24.annualCasDueExactBani = some (2430000 : Rat) ∧
    rPos24.mustFileD212ForCas = none ∧ rPos24.adjustedDueDay = none ∧
    rPoolSplit.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rPoolSplit.creditedWithheldCasBani = none ∧ rPoolSplit.mustFileD212 = none ∧
    rPoolMerged.status = .withholdingSufficientNoAdditionalD212 ∧
    rPoolMerged.creditedWithheldCasBani = some 6000001 := by
  decide +kernel

/-- Kernel regressions for ALL 3 Opus P2 findings + P3 notes + mutation guards in `art_151_0c6d33f1.md`. -/
theorem art151_final_p2_and_mutation_checks :
    -- P2-1: Per-payer mismatch (A est 60k, realized 10k; B est 0, realized 60k; total 70k; A designated, flag=true)
    -- MUST use dedicated status and leave D212 OPEN (`none`), NEVER `some false`!
    let rP2_1 := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 6000000, some 1000000⟩, ⟨2, 0, some 6000000⟩],
       some 1, some true, some 7000000, some true, some 4860000, 0, 50000⟩
    -- P2-2: Partly known payer B (two rows: 20k/30k and 20k/none) keeps realization open (NOT exact 30k!):
    --   flag=none -> prospective withholding 500, D212 open; flag=true -> definite withholding 500, D212 open;
    --   known partial >= 48.6k (50k + none) still proves 12 MW even with second row omitted!
    let rP2_2None := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 6000000, some 1000000⟩, ⟨2, 2000000, some 3000000⟩, ⟨2, 2000000, none⟩],
       some 2, none, some 7000000, some true, some 4860000, 0, 50000⟩
    let rP2_2True := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 6000000, some 1000000⟩, ⟨2, 2000000, some 3000000⟩, ⟨2, 2000000, none⟩],
       some 2, some true, some 7000000, some true, some 4860000, 0, 50000⟩
    let rP2_2Proved := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 6000000, some 1000000⟩, ⟨2, 2000000, some 5000000⟩, ⟨2, 2000000, none⟩],
       some 2, none, some 7000000, some true, some 4860000, 0, 50000⟩
    -- P2-3: Employees with positive realized IP keep Art. 151(11) withholding statement duty when D212 is due!
    let rP2_3EmpIndep := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some true, 6000000, [⟨1, .intellectualPropertyArt72_2, some 6000000, 6000000⟩],
       false, none, 0, some 4860000, true, some false⟩
    let rP2_3EmpOnly := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some true, 0, [⟨1, .intellectualPropertyArt72_2, some 6000000, 6000000⟩],
       false, none, 0, none, true, some true⟩
    let rP2_3EmpWrongWh := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some true, 0, [⟨1, .intellectualPropertyArt72_2, some 6000000, 6000000⟩],
       true, some 4860000, 1215000, none, true, some true⟩
    -- P3-1: Reconciliation omits D212 due date when mustFileD212 is unresolved (`none`)!
    let rP3_1Noncomp := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, some 6000000, 6000000⟩],
       false, none, 0, some 4860000, false, some false⟩
    let rP3_1NeedEst := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0, [⟨1, .intellectualPropertyArt72_2, none, 6000000⟩],
       true, some 4860000, 1215000, none, false, some false⟩
    -- P3-3: Per-payer realized sum > supplied cumulative total rejected with D212 open!
    let rP3_3RowsGt := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 6000000, some 1000000⟩, ⟨2, 0, some 6000000⟩],
       some 2, some true, some 5000000, some true, some 4860000, 0, 50000⟩
    let rP3_3NoDes := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 6000000, none⟩, ⟨2, 0, some 6000000⟩],
       none, none, some 4000000, some true, some 4860000, 0, 50000⟩
    -- Mutation guard 4: Strong mixed-source witness where ONLY ineligible IP B (48,599.99 < 48.6k) can fund 60,000
    -- while eligible Sports A (50k >= 48.6k) cannot; bumping B to 48,600 (single row OR 48,599.99 + 0.01) qualifies!
    let rMut12MwEq := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 0,
       [⟨1, .sportsContractArt68_1_2, some 6000000, 6000000⟩, ⟨2, .sportsContractArt68_1_2, some 1000000, 2000000⟩],
       true, some 24000000, 6000000, none, false, some false⟩
    let rMut12MwFail := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, none, 0,
       [⟨1, .sportsContractArt68_1_2, some 6000000, 3000000⟩, ⟨2, .sportsContractArt68_1_2, some 1000000, 3000000⟩],
       true, some 4860000, 1215000, none, false, some false⟩
    let rMut12MwMixedDeny := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0,
       [⟨1, .sportsContractArt68_1_2, some 6000000, 5000000⟩, ⟨2, .intellectualPropertyArt72_2, some 3000000, 4859999⟩],
       true, some 24000000, 6000000, none, false, some false⟩
    let rMut12MwMixedOk := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0,
       [⟨1, .sportsContractArt68_1_2, some 6000000, 5000000⟩, ⟨2, .intellectualPropertyArt72_2, some 3000000, 4860000⟩],
       true, some 24000000, 6000000, none, false, some false⟩
    let rMut12MwMixedSplitOk := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 0,
       [⟨1, .sportsContractArt68_1_2, some 6000000, 5000000⟩,
        ⟨2, .intellectualPropertyArt72_2, some 3000000, 4859999⟩,
        ⟨2, .intellectualPropertyArt72_2, some 0, 1⟩],
       true, some 24000000, 6000000, none, false, some false⟩
    rP2_1.status = .inconsistentPayerRealizedEvidenceArt151_7 ∧ rP2_1.taxpayerMustFileD212 = none ∧
    rP2_2None.status = .prospectivePayerWithholdsSubjectTo12MinimumWageRealizationArt151_7 ∧
    rP2_2None.instalmentCasToWithholdExactBani = some 50000 ∧ rP2_2None.taxpayerMustFileD212 = none ∧
    rP2_2True.status = .payerWithholdsAndFilesD112 ∧
    rP2_2True.instalmentCasToWithholdExactBani = some 50000 ∧ rP2_2True.taxpayerMustFileD212 = none ∧
    rP2_2Proved.status = .payerWithholdsAndFilesD112 ∧
    rP2_3EmpIndep.payerMustIssueStatementArt151_11 = some true ∧
    rP2_3EmpOnly.payerMustIssueStatementArt151_11 = some true ∧
    rP2_3EmpWrongWh.payerMustIssueStatementArt151_11 = some true ∧
    rP3_1Noncomp.status = .payerWithholdingNoncomplianceRequiresReview ∧
    rP3_1Noncomp.mustFileD212 = none ∧ rP3_1Noncomp.d212AdjustedDueDay = none ∧
    rP3_1NeedEst.status = .needsSourceEstimatesForArt151_10 ∧
    rP3_1NeedEst.mustFileD212 = none ∧ rP3_1NeedEst.d212AdjustedDueDay = none ∧
    rP3_3RowsGt.status = .inconsistentPayerRealizedEvidenceArt151_7 ∧ rP3_3RowsGt.taxpayerMustFileD212 = none ∧
    rP3_3NoDes.status = .inconsistentPayerRealizedEvidenceArt151_7 ∧ rP3_3NoDes.taxpayerMustFileD212 = none ∧
    rMut12MwEq.status = .withholdingSufficientNoAdditionalD212 ∧ rMut12MwEq.creditedWithheldCasBani = some 6000000 ∧
    rMut12MwFail.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rMut12MwFail.creditedWithheldCasBani = none ∧
    rMut12MwMixedDeny.status = .invalidOrUndercollectedPayerWithholdingRequiresCorrection ∧
    rMut12MwMixedDeny.creditedWithheldCasBani = none ∧
    rMut12MwMixedOk.status = .withholdingSufficientNoAdditionalD212 ∧
    rMut12MwMixedOk.creditedWithheldCasBani = some 6000000 ∧
    rMut12MwMixedSplitOk.status = .withholdingSufficientNoAdditionalD212 ∧
    rMut12MwMixedSplitOk.creditedWithheldCasBani = some 6000000 := by
  decide +kernel

/-- Kernel regressions for Astra-2 final 3-item fixes (`art_151_095b36fe.md`):
    1) Split-payer upper bound `otherRowsPlus12MwExceedsTotal` fails (7) without flag (`cap48599.99None`, `noRoom`),
       keeps `58,600` open, and uses known realized sum as lower bound (`lowEstNoTotal`, `highEstNoTotal`) while
       omitting D212 due date when filing is genuinely open (`missingReal`);
    2) Opus P3-2 annual rule preserves 24,300 CAS with D212 & date open on 24,299.99 withheld without payer base,
       while reconciliation confirms D212=true on verified 48,600 base / 12,150 credit. -/
theorem art151_final_3items_checks :
    let rCap48599None := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 6000000, some 1000000⟩, ⟨2, 2000000, some 3000000⟩, ⟨2, 2000000, none⟩],
       some 2, none, some 5859999, some true, some 4860000, 0, 50000⟩
    let rCap58600None := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 6000000, some 1000000⟩, ⟨2, 2000000, some 3000000⟩, ⟨2, 2000000, none⟩],
       some 2, none, some 5860000, some true, some 4860000, 0, 50000⟩
    let rNoRoom := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 6000000, some 4000000⟩, ⟨2, 2000000, some 3000000⟩, ⟨2, 2000000, none⟩],
       some 2, none, some 7000000, some true, some 4860000, 0, 50000⟩
    let rMissingReal := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 3000000, none⟩, ⟨2, 3000000, none⟩],
       none, none, none, none, none, 0, 0⟩
    let rLowEstNoTotal := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 3000000, some 3000000⟩, ⟨2, 3000000, some 3000000⟩],
       none, none, none, none, none, 0, 0⟩
    let rHighEstNoTotal := evalArt151SourceWithholdingAndD112ForCoveredYear
      ⟨2025, 11, .intellectualPropertyArt72_2, some false,
       [⟨1, 6000000, some 3000000⟩, ⟨2, 3000000, some 3000000⟩],
       some 1, none, none, none, none, 0, 0⟩
    let rAnn24299 := evalArt151AnnualSelfAssessmentForCoveredYear
      ⟨2025, .fullYearActive, 3720000, 0, 6000000, some false, some false, some false, none, none, none, false, some 9720000, 2429999, none, 0⟩
    let rRecon486Ctrl := evalArt151MultiSourceReconciliationForCoveredYear
      ⟨2025, some false, some false, 3720000, [⟨1, .intellectualPropertyArt72_2, some 6000000, 6000000⟩],
       true, some 4860000, 1215000, some 9720000, false, some false⟩
    rCap48599None.status = .designatedPayerRealizedBelow12MinimumWageArt151_7 ∧
    rCap48599None.payerWithholdsAtSource = some false ∧
    rCap48599None.taxpayerMustFileD212 = some true ∧
    rCap48599None.d212AdjustedDueDay = some (ymd 2026 5 25) ∧
    rCap58600None.status = .prospectivePayerWithholdsSubjectTo12MinimumWageRealizationArt151_7 ∧
    rNoRoom.status = .designatedPayerRealizedBelow12MinimumWageArt151_7 ∧
    rNoRoom.payerWithholdsAtSource = some false ∧
    rNoRoom.taxpayerMustFileD212 = some true ∧
    rMissingReal.status = .noPayerWithholdingNeedsRealizedTotalForArt151_10 ∧
    rMissingReal.taxpayerMustFileD212 = none ∧ rMissingReal.d212AdjustedDueDay = none ∧
    rLowEstNoTotal.status = .noWithholdingFileD212Art151_10 ∧
    rLowEstNoTotal.taxpayerMustFileD212 = some true ∧
    rLowEstNoTotal.d212AdjustedDueDay = some (ymd 2026 5 25) ∧
    rHighEstNoTotal.status = .designatedPayerRealizedBelow12MinimumWageArt151_7 ∧
    rHighEstNoTotal.taxpayerMustFileD212 = some true ∧
    rHighEstNoTotal.d212AdjustedDueDay = some (ymd 2026 5 25) ∧
    rAnn24299.status = .referToPayerWithholdingReconciliation ∧
    rAnn24299.annualCasDueExactBani = some (2430000 : Rat) ∧
    rAnn24299.mustFileD212ForCas = none ∧ rAnn24299.adjustedDueDay = none ∧
    rRecon486Ctrl.status = .d212ReconciliationRequiredArt151_9 ∧
    rRecon486Ctrl.mustFileD212 = some true ∧
    rRecon486Ctrl.creditedWithheldCasBani = some 1215000 ∧
    rRecon486Ctrl.additionalD212PayableExactBani = some (1215000 : Rat) := by
  decide +kernel

/-- Status, D212 duty and minimum annual base for November 2025 IP payer rows with a 48,600 lei contract base. -/
private def novemberIpMinimumBase (rows : List Art151PayerEstimate) (designated total : Option Nat)
    (flag : Option Bool := none) : Art151WithholdingStatus × Option Bool × Option Nat :=
  let r := evalArt151SourceWithholdingAndD112ForCoveredYear
    ⟨2025, 11, .intellectualPropertyArt72_2, some false, rows, designated, flag, total,
     some true, some 4860000, 0, 50000⟩
  (r.status, r.taxpayerMustFileD212, r.applicableMinFloorBani)

/-- Failed Art. 151(7) designation: the minimum annual base is 24 wages when the total or the known payer rows reach
    them, 12 wages only when a supplied total proves it, and open otherwise or on contradictory evidence. -/
theorem art151_failed_designation_minimum_base :
    let three : List Art151PayerEstimate :=
      [⟨1, 6000000, some 4000000⟩, ⟨2, 4000000, some 4000000⟩, ⟨3, 4000000, some 4000000⟩]
    let two : List Art151PayerEstimate := [⟨1, 6000000, some 1000000⟩, ⟨2, 4000000, some 4000000⟩]
    [novemberIpMinimumBase three (some 1) (some 12000000),
     novemberIpMinimumBase three (some 1) none,
     novemberIpMinimumBase two (some 1) (some 9719999),
     novemberIpMinimumBase two (some 1) (some 9720000),
     novemberIpMinimumBase two (some 1) none,
     novemberIpMinimumBase [⟨1, 6000000, some 1000000⟩, ⟨2, 3000000, none⟩] (some 1) none,
     novemberIpMinimumBase three (some 1) (some 12000000) (some true)] =
    [(.designatedPayerRealizedBelow12MinimumWageArt151_7, some true, some 9720000),
     (.designatedPayerRealizedBelow12MinimumWageArt151_7, some true, some 9720000),
     (.designatedPayerRealizedBelow12MinimumWageArt151_7, some true, some 4860000),
     (.designatedPayerRealizedBelow12MinimumWageArt151_7, some true, some 9720000),
     (.designatedPayerRealizedBelow12MinimumWageArt151_7, some true, none),
     (.designatedPayerRealizedBelow12MinimumWageArt151_7, none, none),
     (.inconsistentPayerRealizedEvidenceArt151_7, none, none)] := by
  decide +kernel

/-- All estimates below 12 wages (Art. 151(10)): known payer rows can prove the D212 duty while the minimum annual
    base stays open until a total is supplied or those rows alone reach 24 wages. -/
theorem art151_low_estimates_minimum_base :
    let gap : List Art151PayerEstimate := [⟨1, 2000000, some 6000000⟩, ⟨2, 3000000, none⟩]
    [novemberIpMinimumBase gap none none,
     novemberIpMinimumBase gap none (some 9719999),
     novemberIpMinimumBase gap none (some 11000000),
     novemberIpMinimumBase [⟨1, 2000000, some 6000000⟩, ⟨2, 3000000, some 3719999⟩] none none,
     novemberIpMinimumBase [⟨1, 2000000, some 6000000⟩, ⟨2, 3000000, some 3720000⟩] none none,
     novemberIpMinimumBase [⟨1, 3000000, none⟩, ⟨2, 3000000, none⟩] none none] =
    [(.noWithholdingFileD212Art151_10, some true, none),
     (.noWithholdingFileD212Art151_10, some true, some 4860000),
     (.noWithholdingFileD212Art151_10, some true, some 9720000),
     (.noWithholdingFileD212Art151_10, some true, none),
     (.noWithholdingFileD212Art151_10, some true, some 9720000),
     (.noPayerWithholdingNeedsRealizedTotalForArt151_10, none, none)] := by
  decide +kernel

/-!
## Public rules

Each rule answers an income year that the stored law text covers and blocks an earlier one with
`beforeCoverage`. The record of a covered year comes from the rule's `ForCoveredYear` definition.
-/

/-- Public rule of `evalArt151AnnualSelfAssessmentForCoveredYear`.
    An income year before the first stored minimum wage (`HG 1506/2024`, 1 January 2025) is
    blocked with `beforeCoverage`, and a year whose wage is not published with `pendingAct`. -/
def evalArt151AnnualSelfAssessment (f : Art151AnnualFacts) : Verdict Art151AnnualResult :=
  (RoFiscal.Parameters.Payroll.minimumGrossWage.eval (ymd f.incomeYear 1 1)).map fun _ =>
    evalArt151AnnualSelfAssessmentForCoveredYear f

/-- Public rule of `evalArt151SourceWithholdingAndD112ForCoveredYear`.
    An income year before the first stored minimum wage (`HG 1506/2024`, 1 January 2025) is
    blocked with `beforeCoverage`, and a year whose wage is not published with `pendingAct`. -/
def evalArt151SourceWithholdingAndD112 (f : Art151WithholdingFacts) : Verdict Art151WithholdingResult :=
  (RoFiscal.Parameters.Payroll.minimumGrossWage.eval (ymd f.incomeYear 1 1)).map fun _ =>
    evalArt151SourceWithholdingAndD112ForCoveredYear f

/-- Public rule of `evalArt151MultiSourceReconciliationForCoveredYear`.
    An income year before the first stored minimum wage (`HG 1506/2024`, 1 January 2025) is
    blocked with `beforeCoverage`, and a year whose wage is not published with `pendingAct`. -/
def evalArt151MultiSourceReconciliation (f : Art151ReconciliationFacts) : Verdict Art151ReconciliationResult :=
  (RoFiscal.Parameters.Payroll.minimumGrossWage.eval (ymd f.incomeYear 1 1)).map fun _ =>
    evalArt151MultiSourceReconciliationForCoveredYear f

/-- Public rule of `evalArt151PaymentBonusAndCnppFrameworkForCoveredYear`.
    An income year before 2025, the first year of the stored law text, is blocked with
    `beforeCoverage`. -/
private abbrev firstCoveredYear151 : Nat := 2025

def evalArt151PaymentBonusAndCnppFramework (f : Art151FrameworkFacts) : Verdict Art151FrameworkResult :=
  if f.incomeYear < firstCoveredYear151 then .blocked (.beforeCoverage (ymd firstCoveredYear151 1 1))
  else .value (evalArt151PaymentBonusAndCnppFrameworkForCoveredYear f)

/-- Income of 2024 is before the first stored minimum wage for the annual self-assessment, and an
    income year before 2025 is before coverage for the payment framework. -/
theorem art151_rules_block_income_before_coverage :
    (∀ f : Art151AnnualFacts, f.incomeYear = 2024 →
      evalArt151AnnualSelfAssessment f = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (∀ f : Art151FrameworkFacts, f.incomeYear < 2025 →
      evalArt151PaymentBonusAndCnppFramework f = .blocked (.beforeCoverage (ymd 2025 1 1))) := by
  have hwage : RoFiscal.Parameters.Payroll.minimumGrossWage.eval (ymd ((2024 : Nat) : Int) 1 1) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by decide +kernel
  refine ⟨?_, ?_⟩
  · intro f h
    unfold evalArt151AnnualSelfAssessment
    rw [h, hwage]
    rfl
  · intro f h
    unfold evalArt151PaymentBonusAndCnppFramework
    simp [h]

theorem art151_missing_facts_examples :
    (evalArt151AnnualSelfAssessment
      ⟨2026, .fullYearActive, 10000000, 0, 0, none, none, none, none, none, none, false, none, 0, none, 0⟩).map (·.missingFacts) =
      .value [.inputFact "f_full_year_exempt_art150_1" []] ∧
    (evalArt151MultiSourceReconciliation
      ⟨2026, some false, some true, 0,
        [⟨1, .intellectualPropertyArt72_2, none, 6000000⟩, ⟨2, .sportsContractArt68_1_2, none, 6000000⟩],
        false, none, 0, none, false, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_realized_ip_and_sports_sources_estimated_annual_lei" [1]] ∧
    (evalArt151PaymentBonusAndCnppFramework
      ⟨true, 2026, some true, none, some true, none, none, none, false, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_budget_law_bonus_rate_pct" [], .inputFact "f_bonus_conditions_met" [],
              .inputFact "f_cas_owed_and_paid_lei" []] := by
  decide +kernel

end RoFiscal.Articles.Art151
