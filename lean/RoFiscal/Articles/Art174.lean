-- ABOUTME: Formalizes Fiscal Code Arts. 174 and 174^1 (self-employed and non-salary CASS assessment, withholding, reconciliation, and D212 framework).
-- ABOUTME: Pins all 40 active Arts. 122(3), 154(1), 156, 170(1)-(4), 174(1)-(18), 174^1(1)-(12), 180(1)-(2), and 182 digests with universal theorems.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Corpus.CF.T06
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Articles.Art146
import RoFiscal.Parameters.Income

namespace RoFiscal.Articles.Art174

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.Art146

/-!
## 1. Pinned Statutory Corpus Citations (`Art. 122(3)` in `T05` & `Arts. 154, 156, 170, 174, 174^1, 180, 182` in `T06`)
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
           | some p => !p.repealed && p.textSha == c.textSha

/-- Exact `normalize_v1` SHA-256 citation check against `RoFiscal.Generated.CF.T06.tree` (Title V). -/
private def citeMatchesT06 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T06.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
           | none => false
           | some p => !p.repealed && p.textSha == c.textSha

/-- Pinned Art. 122(3) D212 annual filing deadline digest (`T05`). -/
def art174_art122_cites : List Cite := [
  { art := 12200, para := 300, textSha := 0x031b5a1e77d43b2c754a4213b80c97709400a0453d26cf233bdc46b57c96eaf3 }   -- Art. 122(3)
]

/-- Pinned Title V digests (`Art. 154(1), 156, 170(1)-(4), 174(1)-(18), 174^1(1)-(12), 180(1)-(2), 182` in `T06`). -/
def art174_cites : List Cite := [
  { art := 15400, para := 100,  textSha := 0x011ca1bab6135097e5bb1909cb978b21ea2867737313645280ca61d35042da94 }, -- Art. 154(1)
  { art := 15600, para := 0,    textSha := 0xbbd241c913805fa045e475ec3165630e96a1ab8ad7df796c886ec8296ad097ca }, -- Art. 156
  { art := 17000, para := 100,  textSha := 0xe3b770c1e730e0da164861bcdb4d5219fa628c8e88c34a6a635e88639a5b71ff }, -- Art. 170(1)
  { art := 17000, para := 200,  textSha := 0xde3b53c72f0d5ef532361a696e5d3511bbfd31ca04ea07fd697537fde531573b }, -- Art. 170(2)
  { art := 17000, para := 300,  textSha := 0x7c495d76e96e09f8373a0464535ac2b1665db9a37d2a060f2f323866fd0e6401 }, -- Art. 170(3)
  { art := 17000, para := 400,  textSha := 0x7311c48064ae1a68833fd2bed3da9d68eb7dc9a83e4a4c4a42da606f13e83ea2 }, -- Art. 170(4)
  { art := 17400, para := 100,  textSha := 0xe0f0a160f53bf6c9a8c56b57df7490f20a5fd0d10c9ed7185b6d4a669035be19 }, -- Art. 174(1)
  { art := 17400, para := 200,  textSha := 0x935462cf4a7a6c1cdf2baa3f241afcb9f5100df8fe0b3584f7310fe73033b4da }, -- Art. 174(2)
  { art := 17400, para := 300,  textSha := 0x0bb2ed0c88da14218f7c2407bb1440ff144ffa32d12b274ca85dce33e886b308 }, -- Art. 174(3)
  { art := 17400, para := 400,  textSha := 0x56826f24a055dc3c5c61a43ce17f66a9d2c90170dab4add7975d11bad64a3bcc }, -- Art. 174(4)
  { art := 17400, para := 500,  textSha := 0x1a837621786e29d80b913ec2c549c77c72d70021072d775520ab7472978ce7fd }, -- Art. 174(5)
  { art := 17400, para := 600,  textSha := 0x3d8d5a5ac5a16224d26a25f869533e465b108c82a8a53828e9dabad101ef6770 }, -- Art. 174(6)
  { art := 17400, para := 700,  textSha := 0xc75dec8489ad28b489f8caa4736d51416786b9c278888374b7065a256eca4625 }, -- Art. 174(7)
  { art := 17400, para := 800,  textSha := 0x263bb1cad307df3d334e3a0bd0deaf582e3748beef4dd581347ad1a8e00638d1 }, -- Art. 174(8)
  { art := 17400, para := 900,  textSha := 0x55c8ac040978f6974d3d894c1f4d8bd512a2b3d9bdc6cfad89634e8dddc4e9eb }, -- Art. 174(9)
  { art := 17400, para := 1000, textSha := 0x45f0fee7c2d04ce14a65f0cbc0be2df4d961a698bd3d775112ea24c2e135e728 }, -- Art. 174(10)
  { art := 17400, para := 1100, textSha := 0xbf864b3592f0ff2f8036e4a383cf7f3a89fb72dbedc84b39c02c4bec06c3c951 }, -- Art. 174(11)
  { art := 17400, para := 1200, textSha := 0x4211bcb565d17d419fd1a05caaa2818981d616606877b9c562d9f16cf228e95d }, -- Art. 174(12)
  { art := 17400, para := 1300, textSha := 0x00c6581aa2234b5a026c1a1cd614645ff6666ed1d90f9197ec5e900ed9aae27d }, -- Art. 174(13)
  { art := 17400, para := 1400, textSha := 0x9a6a5b8251e88e7534611a00987bedfec0601fe2ebf8532d420e8cb05ca5738f }, -- Art. 174(14)
  { art := 17400, para := 1500, textSha := 0xc811eac72fc934b81a7b9f37ce2e970409985978a064bab785550d2986b2a7a1 }, -- Art. 174(15)
  { art := 17400, para := 1600, textSha := 0x5236746a12e5b7d64de5feb571065ec551c077d30f23165bd713434525684943 }, -- Art. 174(16)
  { art := 17400, para := 1700, textSha := 0x3b3a9fdce7a55f94e604dfa288a79e63d8be1340ae4d07d48ef8fb9b2b5fe441 }, -- Art. 174(17)
  { art := 17400, para := 1800, textSha := 0x1b9db50b0f07678e3b81b75fb6cf30ac6cd30e9cad60cbfccac04301310763c9 }, -- Art. 174(18)
  { art := 17401, para := 100,  textSha := 0xc591409863badec77d35fc7b40e5fe63029037a5aed89787a93bbb2cffcec8df }, -- Art. 174^1(1)
  { art := 17401, para := 200,  textSha := 0x07841bdc0c8133880be41e160aa82d95e66a91eb13d2d03400cfa0bbe8ed9166 }, -- Art. 174^1(2)
  { art := 17401, para := 300,  textSha := 0x02a00216e415e4917e00b07f5583eebfa8e9058edc9c9131c98145d8435510c5 }, -- Art. 174^1(3)
  { art := 17401, para := 400,  textSha := 0x0864474523e9eb1ffe3afc799c974b2466b2ac3b4125ad5703bf6b744e286076 }, -- Art. 174^1(4)
  { art := 17401, para := 500,  textSha := 0xc2b267fa8f494d7abf3bde235c2aec2804c8a75f72225dfc0e7e82c09b1e17da }, -- Art. 174^1(5)
  { art := 17401, para := 600,  textSha := 0x8b48e60e96f44d64e54664bcdc9ca9f3a2d01072b5a0463eb287a4283f108b9a }, -- Art. 174^1(6)
  { art := 17401, para := 700,  textSha := 0xf6fb6c57cf8debfcb79b2729837939d5bb854dcaca691f20f9e91e42cf961191 }, -- Art. 174^1(7)
  { art := 17401, para := 800,  textSha := 0x4479245468ab4c1483d94b1fd87acaba120e873d2d103e2ba143a02800fef9fe }, -- Art. 174^1(8)
  { art := 17401, para := 900,  textSha := 0x4fb1b79d7c5111cd1fe4db7defc6111bd383b931ad39707a52340d095ffabc54 }, -- Art. 174^1(9)
  { art := 17401, para := 1000, textSha := 0x339804b50b4b1615e40d8482f52d5ba378943a3051fca98bc4721298bb858adc }, -- Art. 174^1(10)
  { art := 17401, para := 1100, textSha := 0x20f80b0098fd27f7e30a0977dc7a5dbb044baa43cc4880944e555088e34d749a }, -- Art. 174^1(11)
  { art := 17401, para := 1200, textSha := 0x8c2729c352b078d248b1b9f97538766931ac85c43d00ce85db4333edac943b20 }, -- Art. 174^1(12)
  { art := 18000, para := 100,  textSha := 0x97e7af120b7df029701f0efd52883a506336842dbb98292c99f0b4a01081eb72 }, -- Art. 180(1)
  { art := 18000, para := 200,  textSha := 0xa4a5616fb5dbb763022f6455b81aa87fbbbf4d90beb63c73a11bd44c88e4fdc0 }, -- Art. 180(2)
  { art := 18200, para := 0,    textSha := 0x2b6c0950416f678b1a8811b1d0c1786937c9f75a74fdb7b0b432c169714f2eb1 }  -- Art. 182
]

theorem art174_cites_fresh :
    art174_art122_cites.length = 1 ∧
    art174_art122_cites.all citeMatchesT05 = true ∧
    art174_cites.length = 39 ∧
    art174_cites.all citeMatchesT06 = true := by
  decide +kernel

theorem art174_cites_mutation_detected :
    ({ art := 17400, para := 100, textSha := 0x0 } :: art174_cites).all citeMatchesT06 = false := by
  decide +kernel

/-!
## 2. Shared CASS Rates, Dated Minimum-Wage Schedule, Band Selector, Deadlines & Payer Aggregation
-/

/-- Standard 10% CASS rate (`Art. 156`) and 10% PIT recapture/withholding rate (`Art. 68^1`, `Art. 174(11)`). -/
def art174CassRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- `Art. 135^1(3)`: the gross minimum wage in force on 1 January of the income year, in bani, read
    from its dated schedule, for `Art. 174` and `Art. 174^1`. Returns `none` for a year before the
    schedule starts. -/
def jan1MinimumWageBaniForYear (year : Nat) : Option Nat :=
  match RoFiscal.Parameters.Payroll.minimumGrossWage.on (ymd year 1 1) with
  | .inForce wage _ => some wage
  | _ => none

/-- `Art. 170(1)`: the cap of the annual CASS base of independent income for the income year, in
    minimum wages, read from its dated schedule: 60 for income of 2025 and 72 from 2026
    (`Legea 239/2025 Art. XII pct. 19`). Returns `none` for a year before the schedule starts. -/
def cassCeilingForYear (year : Nat) : Option Nat :=
  match RoFiscal.Parameters.Income.cassCeilingInMinimumWages.on (ymd year 1 1) with
  | .inForce ceiling _ => some ceiling
  | _ => none

/-- On 1 January of 2025 and of 2026 the wage is the 4,050 lei of `HG 1506/2024`, on 1 January 2027
    the 4,325 lei of `HG 146/2026`, and 2024 has no stored wage. -/
theorem jan1MinimumWageBaniForYear_eq :
    jan1MinimumWageBaniForYear 2024 = none ∧
    jan1MinimumWageBaniForYear 2025 = some 405000 ∧
    jan1MinimumWageBaniForYear 2026 = some 405000 ∧
    jan1MinimumWageBaniForYear 2027 = some 432500 := by
  decide +kernel

/-- Bucket B (`Art. 170(3)`) band multiplier: `0`, `6`, `12`, or `24` minimum wages. -/
def bucketBBandMultiplier (minimumWage totalRealizedBani : Nat) : Nat :=
  if 24 * minimumWage ≤ totalRealizedBani then 24
  else if 12 * minimumWage ≤ totalRealizedBani then 12
  else if 6 * minimumWage ≤ totalRealizedBani then 6
  else 0

/-- The rounded amount only when the exact amount is already whole lei, so a capped withholding instalment
    or bonus is never rounded above its statutory cap. -/
def wholeLeuOrNone (r : Rat) : Option Bani :=
  let rounded := roundHalfUpRat r
  if (rounded : Rat) == r then some rounded else none

/-- Nominal D212 due date (25 May of `incomeYear + 1`) and CPF Art. 75 adjusted date within 2025-2032. -/
def d212DueDatesForYear (incomeYear : Nat) : Day × Option Day :=
  let nom : Day := ymd ((incomeYear + 1 : Nat) : Int) 5 25
  let adj : Option Day :=
    match RoFiscal.Procedure.CpfBridge.d212AnnualDueDateVerdict (incomeYear : Int) with
    | .value d => some d
    | _ => none
  (nom, adj)

/-- Last day of February of `incomeYear + 1` (`Art. 174(13)` sports withholding statement deadline), with leap-year handling and CPF Art. 75 rollover. -/
def febStatementDueDatesForYear (incomeYear : Nat) : Day × Option Day :=
  let nextY : Int := ((incomeYear + 1 : Nat) : Int)
  let lastFeb : Nat := daysInMonth nextY 2
  let nom : Day := ymd nextY 2 lastFeb
  let adj : Option Day :=
    match RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict nom with
    | .value d => some d
    | _ => none
  (nom, adj)

/-- One income payer row (`Art. 174^1(3), (4), (6), (8), (9)`). Rows sharing `payerId` are merged first:
    `Art. 174^1(3)` tests the total of these incomes obtained from one payer. -/
structure Art174PayerIncome where
  payerId : Nat
  annualNetBani : Nat
deriving DecidableEq, Repr

/-- Merge payer rows sharing `payerId` so splitting one payer never evades the 6 MW single-payer threshold. -/
def mergeArt174PayerRow (acc : List Art174PayerIncome) (row : Art174PayerIncome) : List Art174PayerIncome :=
  match acc with
  | [] => [row]
  | h :: t =>
      if h.payerId == row.payerId then
        { h with annualNetBani := h.annualNetBani + row.annualNetBani } :: t
      else
        h :: mergeArt174PayerRow t row

/-- Aggregate payer rows by `payerId`. -/
def aggregateArt174PayersById (xs : List Art174PayerIncome) : List Art174PayerIncome :=
  xs.foldl mergeArt174PayerRow []

/-!
## 3. Art. 174(1)-(4), (6)-(12) — Independent Activities & Sports Annual CASS, Waivers, D212 Duty & Excess Recapture
-/

/-- Prior-year `Art. 154(1)` exemption category (`Art. 174(8)(a)` waives the 6-MW top-up ONLY for letters `a), b), e), f)`). -/
inductive Art174PriorYearExemption where
  | noneExemption
  | art154_1_aChildOrStudentUnder26
  | art154_1_bYouthChildProtectionUnder26
  | art154_1_eDisabilityLaw448
  | art154_1_fOncologyLaw293
  | otherArt154CategoryNonWaiving
deriving DecidableEq, Repr

/-- Exact statutory test for `Art. 174(8)(a)` qualifying prior-year exemption letters. -/
def isArt174_8_aWaivingExemption : Art174PriorYearExemption → Bool
  | .art154_1_aChildOrStudentUnder26 => true
  | .art154_1_bYouthChildProtectionUnder26 => true
  | .art154_1_eDisabilityLaw448 => true
  | .art154_1_fOncologyLaw293 => true
  | .noneExemption => false
  | .otherArt154CategoryNonWaiving => false

/-- Outcome status for `evalArt174IndependentCassAndReconciliationForCoveredYear`. -/
inductive Art174IndependentStatus where
  | calculatedD212Required
  | exclusiveSportsExemptFromD212Art174_4
  | exclusiveSportsExemptPayerWithholdingDiffersArt174_4
  | lossOrZeroIncomeNoMandatoryCassArt174_2
  | sportsExcessOver72MinimumWageRecalcAndPitDueArt174_11
  | needsSameYearArt180OptionStatus
  | needsArt174FloorWaiverCheck
  | needsSportsPayerDutyConfirmation
  | sportsWithholdingExceedsSportsGross
  | outsideSupportedMinimumWageYear
deriving DecidableEq, Repr

/-- Inputs for `evalArt174IndependentCassAndReconciliationForCoveredYear` (`Art. 174(1)-(4), (6)-(12)`). -/
structure Art174IndependentFacts where
  incomeYear : Nat
  nonSportsIndependentNetOrLossBani : Int
  sportsContractGrossBani : Nat
  allSportsPayersHadWithholdingDuty : Option Bool
  sportsCassWithheldByPayersBani : Nat
  optedArt180SameYear : Option Bool
  salaryIncomeBani : Nat
  bucketBCassBaseBani : Nat
  hasPensionIncomeArt174_7_c : Option Bool
  priorYearArt154Category : Option Art174PriorYearExemption
  priorYearOptedArt180 : Option Bool
  directCassPrepaymentsBani : Nat
  outstandingFiscalDebtsForOffsetArt167Bani : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt174IndependentCassAndReconciliationForCoveredYear`. Typed `Option` fields prevent false `0%` or `No` on exempt/unresolved branches. -/
structure Art174IndependentResult where
  status : Art174IndependentStatus
  cassRatePct : Option Nat
  jan1MinimumWageBani : Option Nat
  capMultiplierMinimumWage : Option Nat
  cappedAnnualBaseBani : Option Nat
  regularCass10ExactBani : Option Rat
  floorTopUpArt174_6ExactBani : Option Rat
  floorTopUpWaivedArt174_7_8 : Option Bool
  totalAnnualCassDueExactBani : Option Rat
  art180CreditAppliedBani : Option Rat
  sportsWithheldCreditBani : Option Nat
  netD212CassPayableExactBani : Option Rat
  netD212CassPayableRoundedBani : Option Bani
  cassWithheldAboveAnnualDueBani : Option Rat
  sportsExcessCassOver72MinimumWageBani : Option Rat
  sportsExcessPit10RecaptureBani : Option Rat
  offsetAppliedArt167Bani : Option Rat
  residualRefundableArt168Bani : Option Rat
  mustFileD212ForCass : Option Bool
  exemptFromD212Art174_4 : Option Bool
  eligibleForOptionalArt180Art174_2 : Option Bool
  nominalD212DueDay : Option Day
  adjustedD212DueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- `Art. 174(7)-(8)`: one established waiver is enough; the top-up is owed only once every waiver is denied. -/
def art174_7_8_waiver (f : Art174IndependentFacts) (minimumWage6 : Nat) : Option Bool :=
  let answers : List (Option Bool) :=
    [f.hasPensionIncomeArt174_7_c, f.priorYearArt154Category.map isArt174_8_aWaivingExemption, f.priorYearOptedArt180]
  if f.salaryIncomeBani ≥ minimumWage6 || f.bucketBCassBaseBani ≥ minimumWage6 || answers.contains (some true) then some true
  else if answers.contains none then none
  else some false

/-- `Art. 174(1)-(4), (6)-(12)` & `Art. 170(1), 156, 180`: Compute annual Bucket A (`Art. 155(1)(b)`) CASS
    with the cap of `Art. 170(1)` for the income year (60 minimum wages for 2025, 72 from 2026, read from
    `cassCeilingForYear`), Art. 174(2) loss/zero-income rule, Art. 174(4) exclusive-sports D212
    exemption (which turns on the payers' duty, not on the amount they withheld), Art. 174(6)-(8) 6-MW minimum
    top-up and statutory waivers, Art. 174(9) same-year Art. 180 contribution, Art. 174(10) sports withholding,
    Art. 174(11) over-72-MW recalculation and 10% PIT recapture, and Art. 174(12) CPF Art. 167/168 split.
    The Art. 180(2) contribution is owed separately under Art. 182, so the D212 amount excludes it.
    `Art. 174` as it stood on 31 December 2025 (`data/processed/fiscal_code_dated_articles.json`) differs
    from the text of 2026 only in the cap of `(4), (5), (11)`, "60 de salarii minime brute pe țară".
    `Art. 174(7)` and `(8) lit. a)` apply to income of 2025 in their stored wording
    (`Legea 141/2025 Art. II pct. 34-35, Art. VII alin. (1) lit. f)`). -/
def evalArt174IndependentCassAndReconciliationForCoveredYear (f : Art174IndependentFacts) : Art174IndependentResult :=
  let noRes (st : Art174IndependentStatus) (mwOpt rateOpt : Option Nat := none) (missing : List FactKey := []) : Art174IndependentResult := {
    status := st
    cassRatePct := rateOpt
    jan1MinimumWageBani := mwOpt
    capMultiplierMinimumWage := if mwOpt.isSome then cassCeilingForYear f.incomeYear else none
    cappedAnnualBaseBani := none
    regularCass10ExactBani := none
    floorTopUpArt174_6ExactBani := none
    floorTopUpWaivedArt174_7_8 := none
    totalAnnualCassDueExactBani := none
    art180CreditAppliedBani := none
    sportsWithheldCreditBani := none
    netD212CassPayableExactBani := none
    netD212CassPayableRoundedBani := none
    cassWithheldAboveAnnualDueBani := none
    sportsExcessCassOver72MinimumWageBani := none
    sportsExcessPit10RecaptureBani := none
    offsetAppliedArt167Bani := none
    residualRefundableArt168Bani := none
    mustFileD212ForCass := none
    exemptFromD212Art174_4 := none
    eligibleForOptionalArt180Art174_2 := none
    nominalD212DueDay := none
    adjustedD212DueDay := none
    missingFacts := missing
  }
  match jan1MinimumWageBaniForYear f.incomeYear, cassCeilingForYear f.incomeYear with
    | none, _ | _, none => noRes .outsideSupportedMinimumWageYear
    | some mw, some ceiling =>
        if f.sportsCassWithheldByPayersBani > f.sportsContractGrossBani then
          noRes .sportsWithholdingExceedsSportsGross (some mw)
        else
        match f.optedArt180SameYear with
        | none => noRes .needsSameYearArt180OptionStatus (some mw) none [.inputFact "f_opted_art180_same_year" []]
        | some opted180 =>
            let mw6 : Nat := 6 * mw
            let mwCeiling : Nat := ceiling * mw
            let floorCass : Rat := art174CassRate.exactBani (mw6 : Bani)
            let maxCapCass : Rat := art174CassRate.exactBani (mwCeiling : Bani)
            let withheld : Rat := (f.sportsCassWithheldByPayersBani : Rat)
            let art180Cass : Rat := if opted180 then floorCass else 0
            let totalPosBase : Nat := f.nonSportsIndependentNetOrLossBani.toNat + f.sportsContractGrossBani
            let (nomDay, adjDay) := d212DueDatesForYear f.incomeYear
            if totalPosBase == 0 then
              -- Art. 174(2): loss or zero net income owes nothing unless Art. 180 was opted for (Art. 174(9)(b))
              {
                status := if opted180 then .calculatedD212Required else .lossOrZeroIncomeNoMandatoryCassArt174_2
                cassRatePct := if opted180 then some 10 else none
                jan1MinimumWageBani := some mw
                capMultiplierMinimumWage := some ceiling
                cappedAnnualBaseBani := some 0
                regularCass10ExactBani := some 0
                floorTopUpArt174_6ExactBani := some 0
                floorTopUpWaivedArt174_7_8 := none
                totalAnnualCassDueExactBani := some art180Cass
                art180CreditAppliedBani := some art180Cass
                sportsWithheldCreditBani := some 0
                netD212CassPayableExactBani := some 0
                netD212CassPayableRoundedBani := some 0
                cassWithheldAboveAnnualDueBani := some 0
                sportsExcessCassOver72MinimumWageBani := some 0
                sportsExcessPit10RecaptureBani := some 0
                offsetAppliedArt167Bani := some 0
                residualRefundableArt168Bani := some 0
                mustFileD212ForCass := some opted180
                exemptFromD212Art174_4 := some false
                eligibleForOptionalArt180Art174_2 := some true
                nominalD212DueDay := if opted180 then some nomDay else none
                adjustedD212DueDay := if opted180 then adjDay else none
                missingFacts := []
              }
            else
              let cappedBase : Nat := if totalPosBase ≤ mwCeiling then totalPosBase else mwCeiling
              let regCass : Rat := art174CassRate.exactBani (cappedBase : Bani)
              let waiverStep : Option (Option Bool) :=
                if cappedBase ≥ mw6 || opted180 then some none
                else (art174_7_8_waiver f mw6).map some
              match waiverStep with
              | none =>
                  let waiverMissing : List FactKey :=
                    (if f.hasPensionIncomeArt174_7_c.isNone then [.inputFact "f_has_pension_income_art174_7_c" []] else []) ++
                    (if f.priorYearArt154Category.isNone then [.inputFact "f_prior_year_art154_category" []] else []) ++
                    (if f.priorYearOptedArt180.isNone then [.inputFact "f_prior_year_opted_art180" []] else [])
                  noRes .needsArt174FloorWaiverCheck (some mw) (some 10) waiverMissing
              | some waivedOpt =>
                  let topUp : Rat := if waivedOpt == some false then RatUtil.subNonneg floorCass regCass else 0
                  let totalAnnual : Rat :=
                    if opted180 && cappedBase ≤ mw6 then floorCass else regCass + topUp
                  let annualBesides180 : Rat := RatUtil.subNonneg totalAnnual art180Cass
                  let aboveDue : Rat := RatUtil.subNonneg withheld annualBesides180
                  -- Art. 174(11) is triggered only by withholding above the CASS on 72 minimum wages
                  let excess11 : Rat := if withheld ≤ maxCapCass then 0 else aboveDue
                  let offset167 : Rat := RatUtil.minRat excess11 (f.outstandingFiscalDebtsForOffsetArt167Bani : Rat)
                  let exemptIfPayersHadDuty : Bool :=
                    f.nonSportsIndependentNetOrLossBani == 0 && f.sportsContractGrossBani ≤ mwCeiling &&
                    topUp == 0 && !opted180 && excess11 == 0
                  if exemptIfPayersHadDuty && f.allSportsPayersHadWithholdingDuty.isNone then
                    noRes .needsSportsPayerDutyConfirmation (some mw) (some 10)
                      [.inputFact "f_all_sports_payers_had_withholding_duty" []]
                  else
                    let exempt4 : Bool := exemptIfPayersHadDuty && f.allSportsPayersHadWithholdingDuty == some true
                    let mustFile : Bool := !exempt4
                    let netPay : Option Rat :=
                      if mustFile then some (RatUtil.subNonneg annualBesides180 (withheld + (f.directCassPrepaymentsBani : Rat)))
                      else if withheld == totalAnnual then some 0
                      else none
                    {
                      status :=
                        if excess11 > 0 then .sportsExcessOver72MinimumWageRecalcAndPitDueArt174_11
                        else if mustFile then .calculatedD212Required
                        else if withheld == totalAnnual then .exclusiveSportsExemptFromD212Art174_4
                        else .exclusiveSportsExemptPayerWithholdingDiffersArt174_4
                      cassRatePct := some 10
                      jan1MinimumWageBani := some mw
                      capMultiplierMinimumWage := some ceiling
                      cappedAnnualBaseBani := some cappedBase
                      regularCass10ExactBani := some regCass
                      floorTopUpArt174_6ExactBani := some topUp
                      floorTopUpWaivedArt174_7_8 := waivedOpt
                      totalAnnualCassDueExactBani := some totalAnnual
                      art180CreditAppliedBani := some art180Cass
                      sportsWithheldCreditBani := some f.sportsCassWithheldByPayersBani
                      netD212CassPayableExactBani := netPay
                      netD212CassPayableRoundedBani := netPay.map roundHalfUpRat
                      cassWithheldAboveAnnualDueBani := if mustFile then some aboveDue else none
                      sportsExcessCassOver72MinimumWageBani := some excess11
                      sportsExcessPit10RecaptureBani := some (excess11 / (10 : Rat))
                      offsetAppliedArt167Bani := some offset167
                      residualRefundableArt168Bani := some (RatUtil.subNonneg excess11 offset167)
                      mustFileD212ForCass := some mustFile
                      exemptFromD212Art174_4 := some exempt4
                      eligibleForOptionalArt180Art174_2 := none
                      nominalD212DueDay := if mustFile then some nomDay else none
                      adjustedD212DueDay := if mustFile then adjDay else none
                      missingFacts := []
                    }

/-!
## 4. Art. 174(5) & (13) — Sports Contract Source Withholding, D112 Remittance & End-of-February Statement
-/

/-- Outcome status for `evalArt174SportsWithholdingD112AndFebStatementForCoveredYear`. -/
inductive Art174SportsWithholdingStatus where
  | payerWithholdsAndFilesD112
  | payerWithholdsNominalOnlyOutsideCalendarRange
  | cassExcludedForeignCoverageArt153_2
  | noPaymentInMonth
  | outsideArt68_1WithholdingScope
  | needsCassApplicabilityArt153_2
  | outsideSupportedMinimumWageYear
  | invalidWithholdingMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt174SportsWithholdingD112AndFebStatementForCoveredYear` (`Art. 174(5), (13)`). -/
structure Art174SportsWithholdingFacts where
  incomeYear : Nat
  withholdingMonth : Nat
  payerHasBookkeepingDutyArt68_1_2 : Bool
  payeeIsAssociationOrBookkeepingEntity : Bool
  cassApplicableArt153_2 : Option Bool
  priorYtdSportsCassBaseBani : Nat
  currentPaymentGrossBani : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt174SportsWithholdingD112AndFebStatementForCoveredYear`. -/
structure Art174SportsWithholdingResult where
  status : Art174SportsWithholdingStatus
  payerMustWithholdAndFileD112 : Option Bool
  cassRatePct : Option Nat
  cassBaseThisPaymentBani : Option Nat
  cassWithheldExactBani : Option Rat
  cassWithheldRoundedBani : Option Bani
  remainingAnnual72MinimumWageCapAfterPaymentBani : Option Nat
  pitBaseThisPaymentBani : Option Rat
  finalPit10WithheldExactBani : Option Rat
  d112NominalDueDay : Option Day
  d112AdjustedDueDay : Option Day
  payerMustIssueFebStatementArt174_13 : Option Bool
  febStatementNominalDay : Option Day
  febStatementAdjustedDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- `Art. 174(5), (13)` & `Art. 68^1(2), 147(1), 153(2)`: Compute sports-contract 10% CASS withholding
    capped at the minimum wages of `cassCeilingForYear` (60 for 2025, 72 from 2026),
    10% final PIT on `gross - cass`, D112 & payment deadline on the 25th of the
    following month (with CPF Art. 75 and Art. 155(2) Dec 21 rollback), and the Art. 174(13) prior-year
    withholding statement deadline on the last day of February of the following year (leap-year & CPF Art. 75 aware).
    The statement covers CASS withheld during the year, so it is owed whenever this payer withheld any. -/
def evalArt174SportsWithholdingD112AndFebStatementForCoveredYear
    (f : Art174SportsWithholdingFacts) : Art174SportsWithholdingResult :=
  let noRes (st : Art174SportsWithholdingStatus) (whOpt : Option Bool := none) : Art174SportsWithholdingResult := {
    status := st
    payerMustWithholdAndFileD112 := whOpt
    cassRatePct := none
    cassBaseThisPaymentBani := none
    cassWithheldExactBani := none
    cassWithheldRoundedBani := none
    remainingAnnual72MinimumWageCapAfterPaymentBani := none
    pitBaseThisPaymentBani := none
    finalPit10WithheldExactBani := none
    d112NominalDueDay := none
    d112AdjustedDueDay := none
    payerMustIssueFebStatementArt174_13 := whOpt
    febStatementNominalDay := none
    febStatementAdjustedDay := none
    missingFacts := match st with
      | .needsCassApplicabilityArt153_2 => [.inputFact "f_cass_applicable_art153_2" []]
      | _ => []
  }
  if !f.payerHasBookkeepingDutyArt68_1_2 || f.payeeIsAssociationOrBookkeepingEntity then
    noRes .outsideArt68_1WithholdingScope (some false)
  else
    match jan1MinimumWageBaniForYear f.incomeYear, cassCeilingForYear f.incomeYear with
    | none, _ | _, none => noRes .outsideSupportedMinimumWageYear
    | some mw, some ceiling =>
        match nominalDue25 f.incomeYear f.withholdingMonth false with
        | none => noRes .invalidWithholdingMonth
        | some (d112Y, d112M, d112Nom) =>
            let (febNom, febAdj) := febStatementDueDatesForYear f.incomeYear
            let withheldEarlier : Bool := f.priorYtdSportsCassBaseBani > 0
            -- A month without payment withholds nothing, whether or not CASS applies.
            if f.currentPaymentGrossBani == 0 then
              { (noRes .noPaymentInMonth (some false)) with
                payerMustIssueFebStatementArt174_13 := some withheldEarlier
                febStatementNominalDay := if withheldEarlier then some febNom else none
                febStatementAdjustedDay := if withheldEarlier then febAdj else none }
            else
            match f.cassApplicableArt153_2 with
            | none => noRes .needsCassApplicabilityArt153_2
            | some cassApp =>
                let d112Adj := adjustedDue25 d112Y d112M
                if !cassApp then
                  let grossRat : Rat := (f.currentPaymentGrossBani : Rat)
                  let pitEx : Rat := art174CassRate.exactBani (f.currentPaymentGrossBani : Bani)
                  {
                    status := .cassExcludedForeignCoverageArt153_2
                    payerMustWithholdAndFileD112 := some true
                    cassRatePct := none
                    cassBaseThisPaymentBani := some 0
                    cassWithheldExactBani := some 0
                    cassWithheldRoundedBani := some 0
                    remainingAnnual72MinimumWageCapAfterPaymentBani := none
                    pitBaseThisPaymentBani := some grossRat
                    finalPit10WithheldExactBani := some pitEx
                    d112NominalDueDay := some d112Nom
                    d112AdjustedDueDay := d112Adj
                    payerMustIssueFebStatementArt174_13 := some withheldEarlier
                    febStatementNominalDay := if withheldEarlier then some febNom else none
                    febStatementAdjustedDay := if withheldEarlier then febAdj else none
                    missingFacts := []
                  }
                else
                  let annualCap : Nat := ceiling * mw
                  let remBefore : Nat := annualCap - f.priorYtdSportsCassBaseBani
                  let cassBase : Nat := if f.currentPaymentGrossBani ≤ remBefore then f.currentPaymentGrossBani else remBefore
                  let remAfter : Nat := remBefore - cassBase
                  let cassEx : Rat := art174CassRate.exactBani (cassBase : Bani)
                  let pitBase : Rat := RatUtil.subNonneg (f.currentPaymentGrossBani : Rat) cassEx
                  let pitEx : Rat := pitBase / (10 : Rat)
                  let st : Art174SportsWithholdingStatus :=
                    match d112Adj with
                    | some _ => .payerWithholdsAndFilesD112
                    | none => .payerWithholdsNominalOnlyOutsideCalendarRange
                  {
                    status := st
                    payerMustWithholdAndFileD112 := some true
                    cassRatePct := some 10
                    cassBaseThisPaymentBani := some cassBase
                    cassWithheldExactBani := some cassEx
                    cassWithheldRoundedBani := some (roundHalfUpRat cassEx)
                    remainingAnnual72MinimumWageCapAfterPaymentBani := some remAfter
                    pitBaseThisPaymentBani := some pitBase
                    finalPit10WithheldExactBani := some pitEx
                    d112NominalDueDay := some d112Nom
                    d112AdjustedDueDay := d112Adj
                    payerMustIssueFebStatementArt174_13 := some true
                    febStatementNominalDay := some febNom
                    febStatementAdjustedDay := febAdj
                    missingFacts := []
                  }

/-!
## 5. Art. 174^1(3), (4), (5), (8) — Bucket B Source Withholding (IP, Agricultural Lease, Associations) & D112
-/

/-- Income source category for `Art. 174^1(3)-(5), (8)` source withholding. -/
inductive Art174_1WithholdingSourceKind where
  | intellectualPropertyArt72_2
  | agriculturalLease
  | legalEntityAssociationTitle2Or3
  | otherNonWithholdingBucketB
deriving DecidableEq, Repr

/-- Outcome status for `evalArt174_1SourceWithholdingAndD112ForCoveredYear`. -/
inductive Art174_1WithholdingStatus where
  | payerWithholdsAndFilesD112
  | payerWithholdsNominalOnlyOutsideCalendarRange
  | designatedPayerWithholdsIfIncomeRealizedArt174_1_4
  | noInstalmentToWithholdThisMonth
  | priorWithholdingExceedsAnnualCass
  | noWithholdingFileD212Art174_1_8
  | below6MinimumWageThresholdNoWithholding
  | exemptIpSalaryOrPensionArt154_1_h1
  | outsideArt174_1WithholdingScope
  | needsSalaryOrPensionStatusArt154_1_h1
  | needsDesignatedPayerSelection
  | invalidDesignatedPayerBelow6MinimumWage
  | needsContractClauseConfirmation
  | missingContractualWithholdingClause
  | outsideSupportedMinimumWageYear
  | invalidWithholdingMonth
  | invalidPayerList
deriving DecidableEq, Repr

/-- One estimated income row. Each row carries its own category because `Art. 174^1(4)` and `(8)` pool several
    categories, while `Art. 154(1)(h^1)` exempts only intellectual property income. -/
structure Art174_1EstimatedSource where
  payerId : Nat
  sourceKind : Art174_1WithholdingSourceKind
  estimatedNetBani : Nat
deriving DecidableEq, Repr

/-- Inputs for `evalArt174_1SourceWithholdingAndD112ForCoveredYear` (`Art. 174^1(3)-(5), (8)`). -/
structure Art174_1WithholdingFacts where
  incomeYear : Nat
  withholdingMonth : Nat
  hasSalaryOrPensionArt154_1_h1 : Option Bool
  sources : List Art174_1EstimatedSource
  designatedPayerId : Option Nat
  contractSpecifiesWithholdingClause : Option Bool
  priorWithheldYtdBani : Nat
  agreedInstalmentWithholdingBani : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt174_1SourceWithholdingAndD112ForCoveredYear`. -/
structure Art174_1WithholdingResult where
  status : Art174_1WithholdingStatus
  payerWithholdsAtSource : Option Bool
  taxpayerMustFileD212 : Option Bool
  distinctPayersCount : Nat
  selectedPayerId : Option Nat
  applicableBandMultiplierMinimumWage : Option Nat
  annualTargetCassBani : Option Rat
  instalmentCassToWithholdExactBani : Option Rat
  instalmentCassToWithholdRoundedBani : Option Bani
  remainingAnnualCapAfterPaymentBani : Option Rat
  d112NominalDueDay : Option Day
  d112AdjustedDueDay : Option Day
  d212NominalDueDay : Option Day
  d212AdjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art174_1WithholdingMissingFacts (st : Art174_1WithholdingStatus) : List FactKey :=
  match st with
  | .needsSalaryOrPensionStatusArt154_1_h1 => [.inputFact "f_has_salary_or_pension_art154_1_h1" []]
  | .needsDesignatedPayerSelection => [.inputFact "f_designated_payer_id" []]
  | .needsContractClauseConfirmation => [.inputFact "f_contract_specifies_withholding_clause" []]
  | _ => []

/-- `Art. 174^1(3), (4), (5), (8)` & `Art. 154(1)(h^1), 170(3)`: Drop categories without CASS withholding and
    salaried/pensioner IP income under `Art. 154(1)(h^1)`, aggregate the rest by `payerId`, determine single-payer
    (`(3)`) or designated multi-payer (`(4)`) CASS withholding vs `Art. 174^1(8)` D212 self-filing when every
    payer estimate is below 6 MW but the cumulative estimate reaches 6 MW, cap per-payment withholding at the
    `Art. 170(3)` band CASS (`6 / 12 / 24 MW`), and bind `Art. 174^1(5)` D112 & payment deadline to the 25th of
    the month after an actual withholding (with CPF Art. 75 and Art. 155(2) Dec 21 rollback).
    A missing contractual clause does not remove the sole payer's statutory duty. Estimates cannot rule out a
    D212 duty, because other `(c)-(h)` income and realized amounts decide it. -/
def evalArt174_1SourceWithholdingAndD112ForCoveredYear (f : Art174_1WithholdingFacts) : Art174_1WithholdingResult :=
  let inScope := f.sources.filter (fun s => s.sourceKind != .otherNonWithholdingBucketB)
  let isIp (s : Art174_1EstimatedSource) : Bool := s.sourceKind == .intellectualPropertyArt72_2
  let ipExempt : Option Bool :=
    if inScope.any isIp then f.hasSalaryOrPensionArt154_1_h1 else some false
  let counted := if ipExempt == some true then inScope.filter (fun s => !isIp s) else inScope
  let merged :=
    (aggregateArt174PayersById (counted.map (fun s => ⟨s.payerId, s.estimatedNetBani⟩))).filter
      (fun p => p.annualNetBani > 0)
  let noRes (st : Art174_1WithholdingStatus) (whOpt d212Opt : Option Bool := none)
      (selOpt bandOpt : Option Nat := none) : Art174_1WithholdingResult := {
    status := st
    payerWithholdsAtSource := whOpt
    taxpayerMustFileD212 := d212Opt
    distinctPayersCount := merged.length
    selectedPayerId := selOpt
    applicableBandMultiplierMinimumWage := bandOpt
    annualTargetCassBani := none
    instalmentCassToWithholdExactBani := none
    instalmentCassToWithholdRoundedBani := none
    remainingAnnualCapAfterPaymentBani := none
    d112NominalDueDay := none
    d112AdjustedDueDay := none
    d212NominalDueDay := none
    d212AdjustedDueDay := none
    missingFacts := art174_1WithholdingMissingFacts st
  }
  if f.sources.isEmpty then
    noRes .invalidPayerList
  else if inScope.isEmpty then
    noRes .outsideArt174_1WithholdingScope (some false)
  else
    match jan1MinimumWageBaniForYear f.incomeYear with
    | none => noRes .outsideSupportedMinimumWageYear
    | some mw =>
        match nominalDue25 f.incomeYear f.withholdingMonth false with
        | none => noRes .invalidWithholdingMonth
        | some (d112Y, d112M, d112Nom) =>
            if ipExempt.isNone then
              noRes .needsSalaryOrPensionStatusArt154_1_h1
            else if counted.isEmpty then
              noRes .exemptIpSalaryOrPensionArt154_1_h1 (some false)
            else
              let mw6 : Nat := 6 * mw
              let totalEst : Nat := merged.foldl (fun acc p => acc + p.annualNetBani) 0
              let qualifyingPayers := merged.filter (fun p => p.annualNetBani ≥ mw6)
              if qualifyingPayers.isEmpty then
                if totalEst ≥ mw6 then
                  let (d212Nom, d212Adj) := d212DueDatesForYear f.incomeYear
                  { (noRes .noWithholdingFileD212Art174_1_8 (some false) (some true) none
                      (some (bucketBBandMultiplier mw totalEst))) with
                    d212NominalDueDay := some d212Nom
                    d212AdjustedDueDay := d212Adj }
                else
                  noRes .below6MinimumWageThresholdNoWithholding (some false) none none (some 0)
              else
                let isMulti : Bool := merged.length > 1
                let selectedStep : Except Art174_1WithholdingStatus Art174PayerIncome :=
                  match f.designatedPayerId, qualifyingPayers with
                  | none, p :: _ => if isMulti then .error .needsDesignatedPayerSelection else .ok p
                  | some pid, _ =>
                      match qualifyingPayers.find? (fun p => p.payerId == pid) with
                      | some p => .ok p
                      | none => .error .invalidDesignatedPayerBelow6MinimumWage
                  | none, [] => .error .invalidPayerList
                match selectedStep with
                | .error st => noRes st
                | .ok payer =>
                    let band : Nat := bucketBBandMultiplier mw payer.annualNetBani
                    let duty : Option Bool := if isMulti then none else some true
                    match f.contractSpecifiesWithholdingClause with
                    | none => noRes .needsContractClauseConfirmation duty none (some payer.payerId) (some band)
                    | some false => noRes .missingContractualWithholdingClause duty none (some payer.payerId) (some band)
                    | some true =>
                        let targetCass : Rat := art174CassRate.exactBani ((band * mw : Nat) : Bani)
                        let prior : Rat := (f.priorWithheldYtdBani : Rat)
                        if prior > targetCass then
                          { (noRes .priorWithholdingExceedsAnnualCass duty none (some payer.payerId) (some band)) with
                            annualTargetCassBani := some targetCass }
                        else
                          let remBefore : Rat := targetCass - prior
                          let instCass : Rat := RatUtil.minRat (f.agreedInstalmentWithholdingBani : Rat) remBefore
                          let base : Art174_1WithholdingResult :=
                            { (noRes .noInstalmentToWithholdThisMonth duty none (some payer.payerId) (some band)) with
                              annualTargetCassBani := some targetCass
                              instalmentCassToWithholdExactBani := some instCass
                              instalmentCassToWithholdRoundedBani := wholeLeuOrNone instCass
                              remainingAnnualCapAfterPaymentBani := some (remBefore - instCass) }
                          if instCass == 0 then base
                          else
                            let d112Adj := adjustedDue25 d112Y d112M
                            { base with
                              status :=
                                if d112Adj.isNone then .payerWithholdsNominalOnlyOutsideCalendarRange
                                else if isMulti then .designatedPayerWithholdsIfIncomeRealizedArt174_1_4
                                else .payerWithholdsAndFilesD112
                              payerWithholdsAtSource := some true
                              d112NominalDueDay := some d112Nom
                              d112AdjustedDueDay := d112Adj }

/-!
## 6. Art. 174^1(1)-(2), (6)-(11) — Bucket B Annual Reconciliation, D212 Filing Exemption & Art. 180 Coordination
-/

/-- Outcome status for `evalArt174_1AnnualReconciliationAndFilingForCoveredYear`. -/
inductive Art174_1ReconciliationStatus where
  | d212FilingRequiredArt174_1_2
  | d212TopUpRequiredArt174_1_6
  | d212FilingRequiredArt174_1_8
  | d212RequiredAdditionalBucketBIncomeArt174_1_9
  | exemptFromD212SameBandExactWithholdingArt174_1_9
  | d212FilingRequiredArt180OptionArt174_1_10_11
  | d212ShortfallReconciliationRequired
  | settledByPayerWithholdingNoD212Art174_1_3_4
  | payerWithholdingIncompleteRequiresPayerCorrection
  | payerWithholdingExceedsRealizedCass
  | below6MinimumWageNoBucketBCassDue
  | below6MinimumWageArt180ContributionRemainsDue
  | needsSalaryOrPensionStatusArt154_1_h1
  | needsSameYearArt180OptionStatus
  | needsArt180BucketACreditCheck
  | needsWithheldBandConfirmation
  | needsSourceEstimateConfirmation
  | invalidWithheldBandMultiplier
  | withholdingEvidenceInconsistent
  | outsideSupportedMinimumWageYear
deriving DecidableEq, Repr

/-- Inputs for `evalArt174_1AnnualReconciliationAndFilingForCoveredYear` (`Art. 174^1(1)-(2), (6)-(11)`). -/
structure Art174_1ReconciliationFacts where
  incomeYear : Nat
  ipSources : List Art174PayerIncome
  hasSalaryOrPensionArt154_1_h1 : Option Bool
  agriculturalLeaseAndAssociationSources : List Art174PayerIncome
  otherBucketBCtoHNetBani : Nat
  payerWithholdingApplied : Bool
  anyPayerEstimatedAtLeast6MinimumWage : Option Bool
  withheldBandMultiplierMinimumWage : Option Nat
  cassWithheldByPayersBani : Nat
  optedArt180SameYear : Option Bool
  art180AlreadyCreditedUnderArt174_9 : Option Bool
  directCassPrepaymentsBani : Nat
  taxpayerRequestedWithholdingStatement : Bool
deriving DecidableEq, Repr

/-- Whether the taxpayer must file D212 for this CASS. The duty stays open while only a correction of the
    payer's own withholding can settle it. -/
inductive Art174_1D212Duty where
  | required
  | notRequired
  | openUntilPayerWithholdingCorrected
deriving DecidableEq, Repr

/-- Result for `evalArt174_1AnnualReconciliationAndFilingForCoveredYear`. -/
structure Art174_1ReconciliationResult where
  status : Art174_1ReconciliationStatus
  cassRatePct : Option Nat
  d212DutyForCass : Option Art174_1D212Duty
  exemptFromD212Art174_1_9 : Option Bool
  payerMustIssueNonStandardStatementArt174_1_7 : Option Bool
  totalCountedBucketBIncomeBani : Option Nat
  applicableBandMultiplierMinimumWage : Option Nat
  annualCassDueExactBani : Option Rat
  creditedWithheldCassBani : Option Nat
  art180CreditAppliedBani : Option Rat
  art180ContributionOwedSeparatelyBani : Option Rat
  additionalD212PayableExactBani : Option Rat
  additionalD212PayableRoundedBani : Option Bani
  cassWithheldAboveAnnualDueBani : Option Rat
  d212NominalDueDay : Option Day
  d212AdjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art174_1ReconciliationMissingFacts (st : Art174_1ReconciliationStatus) : List FactKey :=
  match st with
  | .needsSalaryOrPensionStatusArt154_1_h1 => [.inputFact "f_has_salary_or_pension_art154_1_h1" []]
  | .needsSameYearArt180OptionStatus => [.inputFact "f_opted_art180_same_year" []]
  | .needsArt180BucketACreditCheck => [.inputFact "f_art180_already_credited_under_art174_9" []]
  | .needsWithheldBandConfirmation => [.inputFact "f_withheld_band_multiplier_minimum_wage" []]
  | .needsSourceEstimateConfirmation => [.inputFact "f_any_payer_estimated_at_least6_minimum_wage" []]
  | _ => []

/-- `Art. 174^1(1)-(2), (6)-(11)` & `Art. 154(1)(h^1), 170(2)-(4), 180`: Pool Bucket B `(c)-(h)` realized
    income (excluding salaried/pensioner IP), apply `0 / 6 / 12 / 24 MW` bands, resolve `Art. 174^1(2)`
    self-filing, `(6)` band top-up, `(7)` non-standardized payer statement on request, `(8)` self-filing when
    every payer stayed below 6 MW, `(9)` same-band exact-withholding D212 exemption for earners of additional
    `(c)-(h)` income, and `(10)-(11)` same-year `Art. 180` contribution without double-crediting against
    `Art. 174(9)`.
    Withheld CASS counts only when the CASS-bearing payers could have withheld it: never above their gross
    payments (net income is at least 60% of gross under `Art. 72(2)`), nor above the CASS of the confirmed band.
    When a payer under-withheld and nothing else triggers D212, the correction belongs to the payer, so the
    taxpayer's D212 duty stays open. -/
def evalArt174_1AnnualReconciliationAndFilingForCoveredYear
    (f : Art174_1ReconciliationFacts) : Art174_1ReconciliationResult :=
  let noRes (st : Art174_1ReconciliationStatus) (incOpt bandOpt : Option Nat := none) :
      Art174_1ReconciliationResult := {
    status := st
    cassRatePct := none
    d212DutyForCass := none
    exemptFromD212Art174_1_9 := none
    payerMustIssueNonStandardStatementArt174_1_7 := none
    totalCountedBucketBIncomeBani := incOpt
    applicableBandMultiplierMinimumWage := bandOpt
    annualCassDueExactBani := none
    creditedWithheldCassBani := none
    art180CreditAppliedBani := none
    art180ContributionOwedSeparatelyBani := none
    additionalD212PayableExactBani := none
    additionalD212PayableRoundedBani := none
    cassWithheldAboveAnnualDueBani := none
    d212NominalDueDay := none
    d212AdjustedDueDay := none
    missingFacts := art174_1ReconciliationMissingFacts st
  }
  match jan1MinimumWageBaniForYear f.incomeYear with
  | none => noRes .outsideSupportedMinimumWageYear
  | some mw =>
      let ipTotal : Nat := f.ipSources.foldl (fun acc p => acc + p.annualNetBani) 0
      if ipTotal > 0 && f.hasSalaryOrPensionArt154_1_h1.isNone then
        noRes .needsSalaryOrPensionStatusArt154_1_h1
      else
        let countedIp := if f.hasSalaryOrPensionArt154_1_h1 == some true then [] else f.ipSources
        let payers := aggregateArt174PayersById (countedIp ++ f.agriculturalLeaseAndAssociationSources)
        let payerTotal : Nat := payers.foldl (fun acc p => acc + p.annualNetBani) 0
        let totalCounted : Nat := payerTotal + f.otherBucketBCtoHNetBani
        let band : Nat := bucketBBandMultiplier mw totalCounted
        let bandCass (multiplier : Nat) : Rat := art174CassRate.exactBani ((multiplier * mw : Nat) : Bani)
        let withheld : Nat := f.cassWithheldByPayersBani
        let bandInvalid : Bool :=
          match f.withheldBandMultiplierMinimumWage with
          | some wb => f.payerWithholdingApplied && wb != 6 && wb != 12 && wb != 24
          | none => false
        let ceiling : Rat := bandCass (f.withheldBandMultiplierMinimumWage.getD 24)
        let withholdingPossible : Bool :=
          if f.payerWithholdingApplied then
            withheld > 0 && 3 * withheld ≤ 5 * payerTotal && (withheld : Rat) ≤ ceiling
          else withheld == 0
        if bandInvalid then
          noRes .invalidWithheldBandMultiplier (some totalCounted) (some band)
        else if !withholdingPossible then
          noRes .withholdingEvidenceInconsistent (some totalCounted) (some band)
        else
          match f.optedArt180SameYear with
          | none => noRes .needsSameYearArt180OptionStatus (some totalCounted) (some band)
          | some opted180 =>
              let (nomDay, adjDay) := d212DueDatesForYear f.incomeYear
              let annualCass : Rat := bandCass band
              let hasOther : Bool := f.otherBucketBCtoHNetBani > 0
              let settle (st : Art174_1ReconciliationStatus) (duty : Art174_1D212Duty) (ex9 : Option Bool)
                  (art180Cr : Rat := 0) : Art174_1ReconciliationResult :=
                let owedBesides180 : Rat := RatUtil.subNonneg annualCass art180Cr
                let additional : Option Rat :=
                  match duty with
                  | .required =>
                      some (RatUtil.subNonneg owedBesides180 ((withheld : Rat) + (f.directCassPrepaymentsBani : Rat)))
                  | .notRequired => some 0
                  | .openUntilPayerWithholdingCorrected => none
                {
                  status := st
                  cassRatePct := if band == 0 then none else some 10
                  d212DutyForCass := some duty
                  exemptFromD212Art174_1_9 := ex9
                  payerMustIssueNonStandardStatementArt174_1_7 :=
                    if !f.payerWithholdingApplied || !f.taxpayerRequestedWithholdingStatement then some false
                    else if duty == .required then some true
                    else none
                  totalCountedBucketBIncomeBani := some totalCounted
                  applicableBandMultiplierMinimumWage := some band
                  annualCassDueExactBani := some annualCass
                  creditedWithheldCassBani := some withheld
                  art180CreditAppliedBani := some art180Cr
                  art180ContributionOwedSeparatelyBani := if opted180 then some (bandCass 6) else none
                  additionalD212PayableExactBani := additional
                  additionalD212PayableRoundedBani := additional.map roundHalfUpRat
                  cassWithheldAboveAnnualDueBani := some (RatUtil.subNonneg (withheld : Rat) owedBesides180)
                  d212NominalDueDay := if duty == .required then some nomDay else none
                  d212AdjustedDueDay := if duty == .required then adjDay else none
                  missingFacts := []
                }
              -- Art. 174^1(9): earners of other (c)-(h) income file unless band and amount both match
              let dutyFromOtherIncome : Art174_1D212Duty :=
                if hasOther then .required else .openUntilPayerWithholdingCorrected
              if band == 0 then
                if withheld > 0 then settle .payerWithholdingExceedsRealizedCass dutyFromOtherIncome (some false)
                else if opted180 then settle .below6MinimumWageArt180ContributionRemainsDue .notRequired (some false)
                else settle .below6MinimumWageNoBucketBCassDue .notRequired (some false)
              else if opted180 then
                match f.art180AlreadyCreditedUnderArt174_9 with
                | none => noRes .needsArt180BucketACreditCheck (some totalCounted) (some band)
                | some alreadyCredited =>
                    settle .d212FilingRequiredArt180OptionArt174_1_10_11 .required (some false)
                      (if alreadyCredited then 0 else bandCass 6)
              else if !f.payerWithholdingApplied then
                if hasOther then settle .d212FilingRequiredArt174_1_2 .required (some false)
                else if payers.all (fun p => p.annualNetBani < 6 * mw) then
                  settle .d212FilingRequiredArt174_1_8 .required (some false)
                else
                  -- Realized income from one payer reached 6 MW: only the estimate shows whether that payer had to withhold
                  match f.anyPayerEstimatedAtLeast6MinimumWage with
                  | none => noRes .needsSourceEstimateConfirmation (some totalCounted) (some band)
                  | some true => settle .payerWithholdingIncompleteRequiresPayerCorrection .openUntilPayerWithholdingCorrected (some false)
                  | some false => settle .d212FilingRequiredArt174_1_8 .required (some false)
              else
                match f.withheldBandMultiplierMinimumWage with
                | none => noRes .needsWithheldBandConfirmation (some totalCounted) (some band)
                | some wb =>
                    if band > wb then
                      settle (if hasOther then .d212RequiredAdditionalBucketBIncomeArt174_1_9
                              else .d212TopUpRequiredArt174_1_6) .required (some false)
                    else if (withheld : Rat) == annualCass then
                      if hasOther then settle .exemptFromD212SameBandExactWithholdingArt174_1_9 .notRequired (some true)
                      else settle .settledByPayerWithholdingNoD212Art174_1_3_4 .notRequired (some false)
                    else if (withheld : Rat) > annualCass then
                      settle .payerWithholdingExceedsRealizedCass dutyFromOtherIncome (some false)
                    else if hasOther then settle .d212ShortfallReconciliationRequired .required (some false)
                    else settle .payerWithholdingIncompleteRequiresPayerCorrection .openUntilPayerWithholdingCorrected (some false)

/-!
## 7. Art. 174(14)-(18) & Art. 174^1(12) — D212 Tax Claim Title, Early Payment & Budget-Law Bonus Framework
-/

/-- Statutory ceiling of the budget-law CASS bonus (`Art. 174(17)`). -/
def art174CassBonusCap : Rate := { num := 10, den := 100, den_pos := by omega }

/-- CASS regime selector (`Art. 174` independent activities vs `Art. 174^1(12)` non-salary Bucket B). -/
inductive Art174CassRegime where
  | independentActivitiesArt174
  | nonSalaryBucketBArt174_1
deriving DecidableEq, Repr

/-- Outcome status for `evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear`. -/
inductive Art174FrameworkStatus where
  | determinedWithBonus
  | determinedNoBonusGranted
  | needsBudgetLawBonusConfirmation
  | needsBonusRateOrAmount
  | invalidBonusRateExceeds10PctCap
  | bonusConditionsNotMet
  | paymentDateBeforeIncomeYear
  | outsideSupportedPaymentYear
deriving DecidableEq, Repr

/-- Inputs for `evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear` (`Art. 174(14)-(18)` & `Art. 174^1(12)`). -/
structure Art174FrameworkFacts where
  regime : Art174CassRegime
  incomeYear : Nat
  paymentDay : Option Day
  annualBudgetLawGrantsBonus : Option Bool
  budgetLawBonusRate : Option Rate
  cassOwedAndPaidBani : Option Nat
  bonusConditionsMet : Option Bool
deriving DecidableEq

/-- Result for `evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear`. -/
structure Art174FrameworkResult where
  status : Art174FrameworkStatus
  d212IsTaxClaimTitleArt174_14 : Option Bool
  earlyPaymentPermittedArt174_16 : Option Bool
  bonusRateApplied : Option Rate
  bonusExactBani : Option Rat
  bonusRoundedBani : Option Bani
  omfProcedureWindowDaysArt174_18 : Option Nat
  nominalD212DueDay : Option Day
  adjustedD212DueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq

private def art174FrameworkMissingFacts (f : Art174FrameworkFacts)
    (st : Art174FrameworkStatus) : List FactKey :=
  match st with
  | .needsBudgetLawBonusConfirmation => [.inputFact "f_annual_budget_law_grants_bonus" []]
  | .needsBonusRateOrAmount =>
      (if f.budgetLawBonusRate.isNone then [.inputFact "f_budget_law_bonus_rate_pct" []] else []) ++
      (if f.bonusConditionsMet.isNone then [.inputFact "f_bonus_conditions_met" []] else []) ++
      (if f.cassOwedAndPaidBani.isNone then [.inputFact "f_cass_owed_and_paid_lei" []] else [])
  | _ => []

/-- `Art. 174(14)-(18)` & `Art. 174^1(12)`: State the D212 tax-claim title (`(14)`, a property of the return
    itself), the May 25 payment deadline (`(15)`), payment at any time up to it (`(16)`), the optional annual
    budget-law CASS bonus capped at `10%` (`(17)`), and the 60-day Finance Ministry order period that exists only
    when a budget law grants a bonus (`(18)`). Income years before 2025 and deadlines outside the holiday
    calendar are not decided. -/
def evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear
    (f : Art174FrameworkFacts) : Art174FrameworkResult :=
  let noRes (st : Art174FrameworkStatus) : Art174FrameworkResult := {
    status := st
    d212IsTaxClaimTitleArt174_14 := none
    earlyPaymentPermittedArt174_16 := none
    bonusRateApplied := none
    bonusExactBani := none
    bonusRoundedBani := none
    omfProcedureWindowDaysArt174_18 := none
    nominalD212DueDay := none
    adjustedD212DueDay := none
    missingFacts := []
  }
  match d212DueDatesForYear f.incomeYear with
  | (_, none) => noRes .outsideSupportedPaymentYear
  | (nomDay, some dueDay) =>
      let incomeYearStart : Day := ymd (f.incomeYear : Int) 1 1
      if f.incomeYear < 2025 then -- statutory-date: OUG nr. 128/2024 Art. I pct. 23, Art. II(2) (Art. 174)
        noRes .outsideSupportedPaymentYear
      else if f.paymentDay.any (fun pd => pd < incomeYearStart) then
        noRes .paymentDateBeforeIncomeYear
      else
        let mk (st : Art174FrameworkStatus) (bonus : Option Rat := none) : Art174FrameworkResult := {
          status := st
          d212IsTaxClaimTitleArt174_14 := some true
          earlyPaymentPermittedArt174_16 := f.paymentDay.map (fun pd => pd ≤ dueDay)
          bonusRateApplied := if bonus.isSome then f.budgetLawBonusRate else none
          bonusExactBani := bonus
          bonusRoundedBani := bonus.bind wholeLeuOrNone
          omfProcedureWindowDaysArt174_18 := if f.annualBudgetLawGrantsBonus == some true then some 60 else none
          nominalD212DueDay := some nomDay
          adjustedD212DueDay := some dueDay
          missingFacts := art174FrameworkMissingFacts f st
        }
        match f.annualBudgetLawGrantsBonus with
        | none => mk .needsBudgetLawBonusConfirmation
        | some false => mk .determinedNoBonusGranted
        | some true =>
            if f.budgetLawBonusRate.any (fun r => r.toRat > art174CassBonusCap.toRat) then
              mk .invalidBonusRateExceeds10PctCap
            else if f.bonusConditionsMet == some false then
              mk .bonusConditionsNotMet (some 0)
            else
              match f.bonusConditionsMet, f.budgetLawBonusRate, f.cassOwedAndPaidBani with
              | some true, some rate, some paid => mk .determinedWithBonus (some (rate.exactBani (paid : Bani)))
              | _, _, _ => mk .needsBonusRateOrAmount

/-!
## 8. Universal Invariants & Kernel-Verified Concrete Examples
-/

/-- Universal `Art. 170(1)` & `Art. 174(11)` cap bound: any capped base never exceeds the cap of the
    year, `ceiling * mw` (60 minimum wages for income of 2025, 72 from 2026). -/
theorem art174_capped_base_le_cap (totalPosBase ceiling mw : Nat) :
    (if totalPosBase ≤ ceiling * mw then totalPosBase else ceiling * mw) ≤ ceiling * mw := by
  split
  · assumption
  · exact Nat.le_refl _

/-- Universal `Art. 174(12)` CPF Art. 167/168 offset + refund conservation: `min(excess, debts) + max(0, excess - debts) = excess`. -/
theorem art174_12_offset_refund_conservation (excess debts : Rat) :
    RatUtil.minRat excess debts + RatUtil.subNonneg excess (RatUtil.minRat excess debts) = excess := by
  rw [← RatUtil.subNonneg_eq_if_le]
  unfold RatUtil.minRat
  split
  · simp [Rat.add_zero]
  · simp [Rat.add_comm debts (excess - debts), Rat.sub_add_cancel]

/-- Universal `Art. 174^1(3)/(4)` payer-merge invariant: splitting one payer `(pid, a + b)` into two rows
    `[(pid, a), (pid, b)]` of the same category produces the EXACT same source-withholding result. -/
theorem art174_1_split_same_payer_equals_merged (y m : Nat) (sk : Art174_1WithholdingSourceKind)
    (hsp : Option Bool) (pid a b : Nat) (des : Option Nat) (cl : Option Bool) (ytd agr : Nat) :
    evalArt174_1SourceWithholdingAndD112ForCoveredYear ⟨y, m, hsp, [⟨pid, sk, a⟩, ⟨pid, sk, b⟩], des, cl, ytd, agr⟩ =
    evalArt174_1SourceWithholdingAndD112ForCoveredYear ⟨y, m, hsp, [⟨pid, sk, a + b⟩], des, cl, ytd, agr⟩ := by
  cases sk <;> cases hsp with
  | none => simp [evalArt174_1SourceWithholdingAndD112ForCoveredYear, aggregateArt174PayersById, mergeArt174PayerRow]
  | some v =>
      cases v <;> simp [evalArt174_1SourceWithholdingAndD112ForCoveredYear, aggregateArt174PayersById, mergeArt174PayerRow]

/-- `Art. 174^1(12)`: `Art. 174(14)-(18)` apply correspondingly, so the CASS regime never changes the outcome. -/
theorem art174_1_12_same_rules_for_both_regimes (f : Art174FrameworkFacts) (r : Art174CassRegime) :
    evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear { f with regime := r } =
    evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear f := rfl

/-- Universal `Art. 170(3)` Bucket B bracket invariant: band multiplier is ALWAYS in `{0, 6, 12, 24}` and `≤ 24`. -/
theorem art174_1_bucket_b_band_valid (mw inc : Nat) :
    (bucketBBandMultiplier mw inc = 0 ∨ bucketBBandMultiplier mw inc = 6 ∨
     bucketBBandMultiplier mw inc = 12 ∨ bucketBBandMultiplier mw inc = 24) ∧
    bucketBBandMultiplier mw inc ≤ 24 := by
  unfold bucketBBandMultiplier
  split
  · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩
  · split
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega⟩
    · split
      · exact ⟨Or.inr (Or.inl rfl), by omega⟩
      · exact ⟨Or.inl rfl, by omega⟩

/-- Universal `Art. 174(17)` / `Art. 174^1(12)` statutory bonus cap invariant: no rate above 10% ever yields a
    bonus amount. -/
theorem art174_17_bonus_exceeding_10pct_rejected (f : Art174FrameworkFacts) (rate : Rate)
    (hrate : f.budgetLawBonusRate = some rate) (hgt : rate.toRat > art174CassBonusCap.toRat) :
    (evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear f).bonusExactBani = none := by
  unfold evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear
  split
  · rfl
  · simp only [hrate, Option.any_some, hgt, decide_true, ite_true]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- Kernel-verified `Art. 174` examples: independent activities, sports contracts and the payer's withholding. -/
theorem art174_independent_and_sports_examples :
    let independent (nonSports : Int) (gross : Nat) (duty : Option Bool) (withheld : Nat) (opted : Bool)
        (pension : Option Bool) (category : Option Art174PriorYearExemption) (priorOption : Option Bool)
        (prepaid debts : Nat) :=
      evalArt174IndependentCassAndReconciliationForCoveredYear
        ⟨2026, nonSports, gross, duty, withheld, some opted, 0, 0, pension, category, priorOption, prepaid, debts⟩
    let sports (month prior payment : Nat) (applicable : Bool) :=
      evalArt174SportsWithholdingD112AndFebStatementForCoveredYear ⟨2026, month, true, false, some applicable, prior, payment⟩
    -- Art. 174(4): the exemption follows from the payers' duty, with exact, whole-leu-rounded or missing withholding
    let exact := independent 0 10000000 (some true) 1000000 false (some false) (some .noneExemption) (some false) 0 0
    let rounded := independent 0 10000500 (some true) 1000100 false none none none 0 0
    let notWithheld := independent 0 10000000 (some true) 0 false none none none 0 0
    let noPayerDuty := independent 0 10000000 (some false) 0 false none none none 0 0
    -- Art. 174(6)-(8): 10,000 lei owes a 1,430 top-up unless one waiver is established
    let topUp := independent 1000000 0 none 0 false (some false) (some .otherArt154CategoryNonWaiving) (some false) 0 0
    let priorOptionWaives := independent 1000000 0 none 0 false none (some .noneExemption) (some true) 0 0
    let waiverOpen := independent 1000000 0 none 0 false none (some .noneExemption) (some false) 0 0
    -- Art. 174(9): 60,000 lei owes 3,570 beyond the Art. 180 contribution; a base up to 6 wages owes nothing more
    let option12 := independent 6000000 0 none 0 true none none none 0 0
    let optionLoss := independent (-500000) 0 none 0 true none none none 0 0
    -- Art. 174(11)-(12): 35,000 withheld on 350,000 lei exceeds 29,160 by 5,840
    let excess := independent 0 35000000 none 3500000 false none none none 0 200000
    let impossible := independent 0 0 none 3500000 false none none none 0 0
    -- Art. 174(5), (13): the 72-wage cap leaves 31,600 of a 50,000 lei payment
    let november := sports 11 26000000 5000000 true
    let foreignCover := sports 11 0 5000000 false
    let noPayment := sports 11 26000000 0 true
    exact.status = .exclusiveSportsExemptFromD212Art174_4 ∧
    exact.mustFileD212ForCass = some false ∧
    exact.netD212CassPayableExactBani = some 0 ∧
    rounded.status = .exclusiveSportsExemptPayerWithholdingDiffersArt174_4 ∧
    rounded.mustFileD212ForCass = some false ∧
    notWithheld.mustFileD212ForCass = some false ∧
    notWithheld.netD212CassPayableExactBani = none ∧
    noPayerDuty.mustFileD212ForCass = some true ∧
    noPayerDuty.netD212CassPayableExactBani = some 1000000 ∧
    topUp.floorTopUpArt174_6ExactBani = some 143000 ∧
    topUp.totalAnnualCassDueExactBani = some 243000 ∧
    priorOptionWaives.totalAnnualCassDueExactBani = some 100000 ∧
    priorOptionWaives.missingFacts = [] ∧
    waiverOpen.status = .needsArt174FloorWaiverCheck ∧
    waiverOpen.missingFacts = [.inputFact "f_has_pension_income_art174_7_c" []] ∧
    (evalArt174IndependentCassAndReconciliationForCoveredYear
      ⟨2026, 1000000, 0, none, 0, none, 0, 0, none, none, none, 0, 0⟩).missingFacts =
      [.inputFact "f_opted_art180_same_year" []] ∧
    (evalArt174IndependentCassAndReconciliationForCoveredYear
      ⟨2026, 1000000, 0, none, 0, some false, 0, 0, none, none, none, 0, 0⟩).missingFacts =
      [.inputFact "f_has_pension_income_art174_7_c" [],
       .inputFact "f_prior_year_art154_category" [],
       .inputFact "f_prior_year_opted_art180" []] ∧
    (evalArt174IndependentCassAndReconciliationForCoveredYear
      ⟨2026, 0, 10000000, none, 1000000, some false, 0, 0, none, none, none, 0, 0⟩).missingFacts =
      [.inputFact "f_all_sports_payers_had_withholding_duty" []] ∧
    option12.netD212CassPayableExactBani = some 357000 ∧
    optionLoss.totalAnnualCassDueExactBani = some 243000 ∧
    optionLoss.netD212CassPayableExactBani = some 0 ∧
    excess.status = .sportsExcessOver72MinimumWageRecalcAndPitDueArt174_11 ∧
    excess.sportsExcessCassOver72MinimumWageBani = some 584000 ∧
    excess.sportsExcessPit10RecaptureBani = some 58400 ∧
    excess.offsetAppliedArt167Bani = some 200000 ∧
    excess.residualRefundableArt168Bani = some 384000 ∧
    impossible.status = .sportsWithholdingExceedsSportsGross ∧
    impossible.residualRefundableArt168Bani = none ∧
    november.cassWithheldExactBani = some 316000 ∧
    november.d112AdjustedDueDay = some (ymd 2026 12 21) ∧
    november.febStatementNominalDay = some (ymd 2027 2 28) ∧
    november.febStatementAdjustedDay = some (ymd 2027 3 1) ∧
    foreignCover.finalPit10WithheldExactBani = some 500000 ∧
    foreignCover.payerMustIssueFebStatementArt174_13 = some false ∧
    noPayment.status = .noPaymentInMonth ∧
    noPayment.d112NominalDueDay = none ∧
    noPayment.payerMustIssueFebStatementArt174_13 = some true := by
  decide +kernel

/-- Kernel-verified `Art. 174^1(3)-(5), (8)` examples: which payer withholds, how much, and when. -/
theorem art174_1_withholding_examples :
    let withhold (salaried : Option Bool) (sources : List Art174_1EstimatedSource) (designated : Option Nat)
        (clause : Option Bool) (prior agreed : Nat) :=
      evalArt174_1SourceWithholdingAndD112ForCoveredYear ⟨2025, 11, salaried, sources, designated, clause, prior, agreed⟩
    let ip (payer net : Nat) : Art174_1EstimatedSource := ⟨payer, .intellectualPropertyArt72_2, net⟩
    let lease (payer net : Nat) : Art174_1EstimatedSource := ⟨payer, .agriculturalLease, net⟩
    let capped := withhold (some false) [ip 1 3000000] none (some true) 200000 100000
    let emptyPayer := withhold (some false) [ip 1 3000000, ip 2 0] none (some true) 200000 100000
    let noClause := withhold (some false) [ip 1 3000000] none (some false) 0 100000
    let designated := withhold (some false) [ip 1 3000000, lease 2 3000000] (some 1) (some true) 0 100000
    let mixedBelow := withhold (some false) [ip 1 1500000, lease 2 1500000] none none 0 0
    let salariedMixed := withhold (some true) [ip 1 1500000, lease 2 1500000] none none 0 0
    let salariedIp := withhold (some true) [ip 1 6000000] none none 0 0
    let overWithheld := withhold (some false) [ip 1 3000000] none (some true) 999900 100000
    let reached := withhold (some false) [ip 1 3000000] none (some true) 243000 100000
    capped.status = .payerWithholdsAndFilesD112 ∧
    capped.instalmentCassToWithholdExactBani = some 43000 ∧
    capped.d112AdjustedDueDay = some (ymd 2025 12 19) ∧
    capped.taxpayerMustFileD212 = none ∧
    emptyPayer = capped ∧
    noClause.status = .missingContractualWithholdingClause ∧
    noClause.payerWithholdsAtSource = some true ∧
    designated.status = .designatedPayerWithholdsIfIncomeRealizedArt174_1_4 ∧
    mixedBelow.status = .noWithholdingFileD212Art174_1_8 ∧
    mixedBelow.taxpayerMustFileD212 = some true ∧
    salariedMixed.status = .below6MinimumWageThresholdNoWithholding ∧
    salariedMixed.taxpayerMustFileD212 = none ∧
    salariedIp.status = .exemptIpSalaryOrPensionArt154_1_h1 ∧
    overWithheld.status = .priorWithholdingExceedsAnnualCass ∧
    reached.status = .noInstalmentToWithholdThisMonth ∧
    reached.d112NominalDueDay = none := by
  decide +kernel

/-- Kernel-verified `Art. 174^1(1)-(2), (6)-(11)` reconciliation examples, including ANAF's published 2025 case. -/
theorem art174_1_reconciliation_examples :
    let reconcile (ip lease : List Art174PayerIncome) (other : Nat) (estimated : Option Bool)
        (band : Option Nat) (withheld : Nat) (option180 credited : Option Bool) :=
      evalArt174_1AnnualReconciliationAndFilingForCoveredYear
        ⟨2025, ip, some false, lease, other, withheld > 0, estimated, band, withheld, option180, credited, 0, true⟩
    -- ANAF D212 guide, example 3: IP 50,000 with 4,860 withheld plus dividends 48,000 leaves 4,860 to pay
    let anaf := reconcile [⟨1, 5000000⟩] [] 4800000 none (some 12) 486000 (some false) none
    let higherBand := reconcile [⟨1, 3000000⟩] [⟨2, 3000000⟩] 0 none (some 6) 243000 (some false) none
    let sameBand := reconcile [⟨1, 3000000⟩] [] 1000000 none (some 6) 243000 (some false) none
    let settled := reconcile [⟨1, 3000000⟩] [] 0 none (some 6) 243000 (some false) none
    let tooMuch := reconcile [⟨1, 3000000⟩] [] 0 none (some 12) 486000 (some false) none
    let tooLittle := reconcile [⟨1, 3000000⟩] [] 0 none (some 6) 100000 (some false) none
    let oneBan := reconcile [⟨1, 1⟩] [] 3000000 none (some 6) 243000 (some false) none
    let allBelow := reconcile [⟨1, 1500000⟩] [⟨2, 1500000⟩] 0 none none 0 (some false) none
    let estimateOpen := reconcile [⟨1, 6000000⟩] [] 0 none none 0 (some false) none
    let payerOmitted := reconcile [⟨1, 6000000⟩] [] 0 (some true) none 0 (some false) none
    let option12 := reconcile [] [] 6000000 none none 0 (some true) (some false)
    let optionUsed := reconcile [] [] 6000000 none none 0 (some true) (some true)
    let optionBelow := reconcile [] [] 1000000 none none 0 (some true) none
    anaf.status = .d212RequiredAdditionalBucketBIncomeArt174_1_9 ∧
    anaf.annualCassDueExactBani = some 972000 ∧
    anaf.additionalD212PayableExactBani = some 486000 ∧
    higherBand.status = .d212TopUpRequiredArt174_1_6 ∧
    higherBand.additionalD212PayableExactBani = some 243000 ∧
    higherBand.payerMustIssueNonStandardStatementArt174_1_7 = some true ∧
    sameBand.status = .exemptFromD212SameBandExactWithholdingArt174_1_9 ∧
    sameBand.d212DutyForCass = some .notRequired ∧
    settled.status = .settledByPayerWithholdingNoD212Art174_1_3_4 ∧
    settled.d212DutyForCass = some .notRequired ∧
    tooMuch.status = .payerWithholdingExceedsRealizedCass ∧
    tooMuch.cassWithheldAboveAnnualDueBani = some 243000 ∧
    tooMuch.d212DutyForCass = some .openUntilPayerWithholdingCorrected ∧
    tooLittle.status = .payerWithholdingIncompleteRequiresPayerCorrection ∧
    tooLittle.additionalD212PayableExactBani = none ∧
    oneBan.status = .withholdingEvidenceInconsistent ∧
    allBelow.status = .d212FilingRequiredArt174_1_8 ∧
    estimateOpen.status = .needsSourceEstimateConfirmation ∧
    payerOmitted.status = .payerWithholdingIncompleteRequiresPayerCorrection ∧
    option12.additionalD212PayableExactBani = some 243000 ∧
    optionUsed.additionalD212PayableExactBani = some 486000 ∧
    optionBelow.status = .below6MinimumWageArt180ContributionRemainsDue ∧
    optionBelow.art180ContributionOwedSeparatelyBani = some 243000 := by
  decide +kernel

/-- Kernel-verified `Art. 174(14)-(18)` / `Art. 174^1(12)` examples. -/
theorem art174_payment_framework_examples :
    let pay (year : Nat) (day : Option Day) (granted : Option Bool) (rate : Option Rate) (paid : Option Nat)
        (conditions : Option Bool) :=
      evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear
        ⟨.nonSalaryBucketBArt174_1, year, day, granted, rate, paid, conditions⟩
    let bonus := pay 2025 (some (ymd 2026 4 10)) (some true) (some ⟨75, 1000, by omega⟩) (some 486000) (some true)
    let atCap := pay 2025 none (some true) (some ⟨10, 100, by omega⟩) (some 1215600) (some true)
    let noBonusLaw := pay 2025 none (some false) none none none
    let failed := pay 2025 none (some true) none none (some false)
    let tooEarly := pay 2025 (some (ymd 2000 1 1)) (some false) none none none
    bonus.status = .determinedWithBonus ∧
    bonus.bonusExactBani = some 36450 ∧
    bonus.earlyPaymentPermittedArt174_16 = some true ∧
    bonus.omfProcedureWindowDaysArt174_18 = some 60 ∧
    atCap.bonusExactBani = some 121560 ∧
    atCap.bonusRoundedBani = none ∧
    noBonusLaw.d212IsTaxClaimTitleArt174_14 = some true ∧
    noBonusLaw.omfProcedureWindowDaysArt174_18 = none ∧
    failed.status = .bonusConditionsNotMet ∧
    tooEarly.status = .paymentDateBeforeIncomeYear ∧
    (pay 2018 none (some false) none none none).status = .outsideSupportedPaymentYear ∧
    (pay 2035 none (some false) none none none).status = .outsideSupportedPaymentYear := by
  decide +kernel

/-!
## Public rules

Each rule answers an income year that the stored law text covers and blocks an earlier one with
`beforeCoverage`. The record of a covered year comes from the rule's `ForCoveredYear` definition.
-/

/-- Public rule of `evalArt174IndependentCassAndReconciliationForCoveredYear`.
    An income year before the first stored minimum wage (`HG 1506/2024`, 1 January 2025) is
    blocked with `beforeCoverage`, and a year whose wage is not published with `pendingAct`. -/
def evalArt174IndependentCassAndReconciliation (f : Art174IndependentFacts) : Verdict Art174IndependentResult :=
  (RoFiscal.Parameters.Payroll.minimumGrossWage.eval (ymd f.incomeYear 1 1)).map fun _ =>
    evalArt174IndependentCassAndReconciliationForCoveredYear f

/-- Public rule of `evalArt174SportsWithholdingD112AndFebStatementForCoveredYear`.
    An income year before the first stored minimum wage (`HG 1506/2024`, 1 January 2025) is
    blocked with `beforeCoverage`, and a year whose wage is not published with `pendingAct`. -/
def evalArt174SportsWithholdingD112AndFebStatement (f : Art174SportsWithholdingFacts) : Verdict Art174SportsWithholdingResult :=
  (RoFiscal.Parameters.Payroll.minimumGrossWage.eval (ymd f.incomeYear 1 1)).map fun _ =>
    evalArt174SportsWithholdingD112AndFebStatementForCoveredYear f

/-- A month without a sports payment and without an earlier withheld base is answered without asking
    whether CASS applies (`Art. 174(5)`: withholding happens "la momentul plății venitului"). -/
theorem sports_month_without_payment_asks_nothing :
    Verdict.map (fun r => (r.status, r.payerMustIssueFebStatementArt174_13))
      (evalArt174SportsWithholdingD112AndFebStatement
        ⟨2026, 3, true, false, none, 0, 0⟩) = .value (.noPaymentInMonth, some false) := by
  decide +kernel

/-- Public rule of `evalArt174_1SourceWithholdingAndD112ForCoveredYear`.
    An income year before the first stored minimum wage (`HG 1506/2024`, 1 January 2025) is
    blocked with `beforeCoverage`, and a year whose wage is not published with `pendingAct`. -/
def evalArt174s1SourceWithholdingAndD112 (f : Art174_1WithholdingFacts) : Verdict Art174_1WithholdingResult :=
  (RoFiscal.Parameters.Payroll.minimumGrossWage.eval (ymd f.incomeYear 1 1)).map fun _ =>
    evalArt174_1SourceWithholdingAndD112ForCoveredYear f

/-- Public rule of `evalArt174_1AnnualReconciliationAndFilingForCoveredYear`.
    An income year before the first stored minimum wage (`HG 1506/2024`, 1 January 2025) is
    blocked with `beforeCoverage`, and a year whose wage is not published with `pendingAct`. -/
def evalArt174s1AnnualReconciliationAndFiling (f : Art174_1ReconciliationFacts) : Verdict Art174_1ReconciliationResult :=
  (RoFiscal.Parameters.Payroll.minimumGrossWage.eval (ymd f.incomeYear 1 1)).map fun _ =>
    evalArt174_1AnnualReconciliationAndFilingForCoveredYear f

/-- Public rule of `evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear`.
    An income year before 2025, the first year of the stored law text, is blocked with
    `beforeCoverage`. -/
private abbrev firstCoveredYear174 : Nat := 2025

def evalArt174And174_1PaymentTitleBonusFramework (f : Art174FrameworkFacts) : Verdict Art174FrameworkResult :=
  if f.incomeYear < firstCoveredYear174 then .blocked (.beforeCoverage (ymd firstCoveredYear174 1 1))
  else .value (evalArt174And174_1PaymentTitleBonusFrameworkForCoveredYear f)

/-- Income of 2024 is before the first stored minimum wage for the annual CASS of independent
    income, and an income year before 2025 is before coverage for the payment framework. -/
theorem art174_rules_block_income_before_coverage :
    (∀ f : Art174IndependentFacts, f.incomeYear = 2024 →
      evalArt174IndependentCassAndReconciliation f = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (∀ f : Art174FrameworkFacts, f.incomeYear < 2025 →
      evalArt174And174_1PaymentTitleBonusFramework f = .blocked (.beforeCoverage (ymd 2025 1 1))) := by
  have hwage : RoFiscal.Parameters.Payroll.minimumGrossWage.eval (ymd ((2024 : Nat) : Int) 1 1) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by decide +kernel
  refine ⟨?_, ?_⟩
  · intro f h
    unfold evalArt174IndependentCassAndReconciliation
    rw [h, hwage]
    rfl
  · intro f h
    unfold evalArt174And174_1PaymentTitleBonusFramework
    simp [h]

theorem art174_remaining_missing_facts_examples :
    (evalArt174SportsWithholdingD112AndFebStatement
      ⟨2026, 5, true, false, none, 0, 100000⟩).map (·.missingFacts) =
      .value [.inputFact "f_cass_applicable_art153_2" []] ∧
    (evalArt174s1SourceWithholdingAndD112
      ⟨2026, 5, none, [⟨1, .intellectualPropertyArt72_2, 3000000⟩], none, none, 0, 100000⟩).map (·.missingFacts) =
      .value [.inputFact "f_has_salary_or_pension_art154_1_h1" []] ∧
    (evalArt174And174_1PaymentTitleBonusFramework
      ⟨.independentActivitiesArt174, 2026, none, some true, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_budget_law_bonus_rate_pct" [], .inputFact "f_bonus_conditions_met" [],
              .inputFact "f_cass_owed_and_paid_lei" []] := by
  decide +kernel

end RoFiscal.Articles.Art174
