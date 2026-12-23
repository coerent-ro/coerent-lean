-- ABOUTME: Authoritative Gold engine (#29) comparing Romanian company payout routes (Micro-SRL, Profit-Tax SRL, Salary, PFA) from 2025, by the dated schedules.
-- ABOUTME: Implements forward budget comparison with CASS cliff & rounding sensitivity analysis and exact reverse target-net solver in core Lean 4.36.0.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Core.Dated
import RoFiscal.Parameters.Companies
import RoFiscal.Parameters.ExchangeRates
import RoFiscal.Parameters.Income
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Corpus.CF.T04
import RoFiscal.Corpus.CF.T05
import RoFiscal.Corpus.CF.T06
import RoFiscal.Corpus.BatchAProvenance
import RoFiscal.Corpus.BatchBProvenance
import RoFiscal.Calculations.AnnualReturn
import RoFiscal.Articles.Art153_183_Cass
import RoFiscal.Articles.TitleII_III
import RoFiscal.Calculations.Payslip
import RoFiscal.Articles.CitResidual

namespace RoFiscal.Calculations.CompanyPayout

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Corpus.BatchAProvenance
open RoFiscal.Corpus.BatchBProvenance

/-!
## 1. Cryptographic Statutory Provenance (`T02`, `T04`, `T05`, `T06`, `BatchA`, `BatchB`, `historical_2025_regimes`)

All **35** active Fiscal Code nodes governing company payout comparison (`4` in `T02`, `6` in `T04`,
`11` in `T05`, `14` in `T06`) are pinned below to their live `normalize_v1` 256-bit SHA-256 digests
and verified against `RoFiscal.Generated.CF.{T02,T04,T05,T06}.tree` inside Lean 4's kernel.
Companion Batch A & Batch B acts, 2025 historical regime pins, and the BNR 2025 closing EUR/RON XML feed
are checked in `CompanyPayout_CrossCheck`.
-/

/-- Verify a pinned `Cite` against an `ATree` (active article & paragraph, exact SHA-256 match). -/
def verifyPayoutCite (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Route a payout `Cite` to `T02`, `T04`, `T05`, or `T06` and verify freshness. -/
def verifyCompanyPayoutCite (c : Cite) : Bool :=
  if c.art < 4700 then verifyPayoutCite RoFiscal.Generated.CF.T02.tree c
  else if c.art < 6000 then verifyPayoutCite RoFiscal.Generated.CF.T04.tree c
  else if c.art < 13500 then verifyPayoutCite RoFiscal.Generated.CF.T05.tree c
  else verifyPayoutCite RoFiscal.Generated.CF.T06.tree c

/-- Pairwise uniqueness checker for `(art, para)` citation keys. -/
def uniquePayoutCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniquePayoutCiteKeys xs

/-- Title II (`T02`) pinned nodes (`4`: `Art. 17`, `Art. 19(1)`, `Art. 22(1)`, `Art. 25(4)`). -/
def companyPayout_cites_T02 : List Cite := [
  { art := 1700, para :=   0, textSha := 0x3b5bcc9aa6e464d3cb84c2c77c7f53031c5af0dd4d9d8f75d9287c0012effe2b }, -- Art. 17 (16% CIT)
  { art := 1900, para := 100, textSha := 0x7ab98f8d3d96ea9c681521a195bf4c365e93228d8c07215735cee88123c0911a }, -- Art. 19(1) (fiscal result)
  { art := 2200, para := 100, textSha := 0xf16cf565818e42c3dd5a9b2a6b1f2ff0d240864e590e6df1d6b45043a256fcbf }, -- Art. 22(1) (reinvested profit)
  { art := 2500, para := 400, textSha := 0x3d7422e7727ba9a0bb99e22ffd3bbbe1c320faac2dbf70fca265d64364f48ead }  -- Art. 25(4) (sponsorship credit)
]

/-- Title III (`T04`) pinned nodes (`6`: `Arts. 47(1),(1^1), 51(1),(4), 52(1), 53(1)`). -/
def companyPayout_cites_T04 : List Cite := [
  { art := 4700, para := 100, textSha := 0x857149ed27b06de64beee27ac58ff2c06ac1f89303b746f1e4c2d3707401293d }, -- Art. 47(1) (micro cap)
  { art := 4700, para := 101, textSha := 0x3a3a018924b05a705a1ee5b4e1042890e8bd230c382d1ff998bf3c34c1cab00f }, -- Art. 47(1^1) (linked enterprises)
  { art := 5100, para := 100, textSha := 0x32fb3b913a1e461915d8ecf211b12a7b540b5c77b3364ecc20d7ee5dba30ae26 }, -- Art. 51(1) (1% micro rate)
  { art := 5100, para := 400, textSha := 0x6934e14d9c3b608331613b80e41865cf306750559a8af1ee7edd5299c9258d82 }, -- Art. 51(4) (employee/mandate)
  { art := 5200, para := 100, textSha := 0x597fe0c5f5f88fbec4c9ff404fb85fb01d91fcb37dc8b439e6c0bd8c923328c9 }, -- Art. 52(1) (micro exit)
  { art := 5300, para := 100, textSha := 0x4e31e4eba9e54fea368ddf8812a015fee7d8410e0d77fe5a8a5bfc2788165521 }  -- Art. 53(1) (micro base)
]

/-- Title IV (`T05`) pinned nodes (`11`: `Arts. 64(1), 66, 68(1), 76(1),(4^1),(4^2), 77(1),(4), 78(2), 97(7), 118(2)`). -/
def companyPayout_cites_T05 : List Cite := [
  { art :=  6400, para := 100, textSha := 0xc608a857bd46fcf2688c272affcbb390ca997a4db1c384f1414ff89e023b9bde }, -- Art. 64(1) (10% PIT)
  { art :=  6600, para :=   0, textSha := 0xebc6590b0298d28a7b3da41d26d2c419c56987a5889ed14ebf17c02e39606aa8 }, -- Art. 66 (rounding)
  { art :=  6800, para := 100, textSha := 0x7dc12a92f9460237a78c5ad310c974c0e46b5ab84fb3f940976d2af27a59efb7 }, -- Art. 68(1) (PFA real net)
  { art :=  7600, para := 100, textSha := 0x51800aa689d501e50bb60b4c3934ee45e3bc6b330c0b6768e5ba67f6aa93bb4c }, -- Art. 76(1) (salary income)
  { art :=  7600, para := 401, textSha := 0x6e54ac1fdffd284d4bb123e232bfea6477639f9df39f9a179cf70a2cdc3b65fa }, -- Art. 76(4^1) (33% fringe benefits)
  { art :=  7600, para := 402, textSha := 0x7837b2502c285ebff6b37169b3e7d131c6547d065398fb314d883872eb31ec7d }, -- Art. 76(4^2) (fringe cap order)
  { art :=  7700, para := 100, textSha := 0x84ea173265f3ff2bda544e62c64aff7902dc3ee9529e2474ceed5711feba28ce }, -- Art. 77(1) (personal deduction)
  { art :=  7700, para := 400, textSha := 0x31961563a6f1ef7065daff40cf8501ce7961fd38edad7b785dadf3224509f091 }, -- Art. 77(4) (deduction table)
  { art :=  7800, para := 200, textSha := 0xdc42a7c5726782fd0566ebd6b9511c54e9e855064fe428603a9c5d4e2029141d }, -- Art. 78(2) (salary PIT)
  { art :=  9700, para := 700, textSha := 0x39745e96e3b33f60b454af738886309d1ae3b85c45793378b911959f69fede4e }, -- Art. 97(7) (16% dividend WHT)
  { art := 11800, para := 200, textSha := 0x837e799f76f7442a2863782e30b40f33f7541dc8afda2efab43770ee4c4b811c }  -- Art. 118(2) (PFA taxable base)
]

/-- Title V (`T06`) pinned nodes (`14`: `Arts. 135^1(3), 138, 148(1)-(2), 156, 170(1)-(4), 174(2),(6),(7), 174^1(1), 220^3(1)`). -/
def companyPayout_cites_T06 : List Cite := [
  { art := 13501, para := 300, textSha := 0xebd4f9fb0b2ad0f7537f293e9fbf33300490463bc651f8ca399110f5593f7ee2 }, -- Art. 135^1(3) (Jan 1 MW)
  { art := 13800, para :=   0, textSha := 0xc50ccfa322b72cc2c1405ebc2183a0d0576db99919b34907025ebb5e59e4bf4b }, -- Art. 138 (25% CAS)
  { art := 14800, para := 100, textSha := 0x3ae2db3fd80b833396e5414a42913d79a87074352b55ce85f5438f1e5a59bb95 }, -- Art. 148(1) (PFA CAS threshold)
  { art := 14800, para := 200, textSha := 0x8cbf942f8f36837af0e689576763cb64e95d708594c990f837926853afda35ee }, -- Art. 148(2) (12/24 MW CAS)
  { art := 15600, para :=   0, textSha := 0xbbd241c913805fa045e475ec3165630e96a1ab8ad7df796c886ec8296ad097ca }, -- Art. 156 (10% CASS)
  { art := 17000, para := 100, textSha := 0xe3b770c1e730e0da164861bcdb4d5219fa628c8e88c34a6a635e88639a5b71ff }, -- Art. 170(1) (PFA CASS cap)
  { art := 17000, para := 200, textSha := 0xde3b53c72f0d5ef532361a696e5d3511bbfd31ca04ea07fd697537fde531573b }, -- Art. 170(2) (Bucket B CASS)
  { art := 17000, para := 300, textSha := 0x7c495d76e96e09f8373a0464535ac2b1665db9a37d2a060f2f323866fd0e6401 }, -- Art. 170(3) (6/12/24 MW bands)
  { art := 17000, para := 400, textSha := 0x7311c48064ae1a68833fd2bed3da9d68eb7dc9a83e4a4c4a42da606f13e83ea2 }, -- Art. 170(4) (net dividends)
  { art := 17400, para := 200, textSha := 0x935462cf4a7a6c1cdf2baa3f241afcb9f5100df8fe0b3584f7310fe73033b4da }, -- Art. 174(2) (PFA loss 0 CASS)
  { art := 17400, para := 600, textSha := 0x3d8d5a5ac5a16224d26a25f869533e465b108c82a8a53828e9dabad101ef6770 }, -- Art. 174(6) (6 MW floor)
  { art := 17400, para := 700, textSha := 0xc75dec8489ad28b489f8caa4736d51416786b9c278888374b7065a256eca4625 }, -- Art. 174(7) (floor exemptions)
  { art := 17401, para := 100, textSha := 0xc591409863badec77d35fc7b40e5fe63029037a5aed89787a93bbb2cffcec8df }, -- Art. 174^1(1) (Bucket B due)
  { art := 22003, para := 100, textSha := 0x89d52f61133aba05877fa20a0947f2f9190847e7c9ee8ed8cd70e2118e704ade }  -- Art. 220^3(1) (2.25% CAM)
]

/-- Complete authoritative citation list for Engine #29 (`35` distinct active Fiscal Code nodes). -/
def companyPayout_cites : List Cite :=
  companyPayout_cites_T02 ++ companyPayout_cites_T04 ++
  companyPayout_cites_T05 ++ companyPayout_cites_T06

/-!
## 2. Core Types, Constants, Blocker Codes & Exact Rational Helpers (Zero Input Struct Defaults)
-/

/-- Typed out-of-scope blocker codes for Engine #29 (aligned with `CitResidual` for `70001`). -/
def scopeIdInvalidMinimumWage : Nat := 29001351
def scopeIdNonPositiveTargetNet : Nat := 29000001
def scopeIdInvalidWorkingDays : Nat := 29000165
def scopeIdBonus3PctUnsupportedYear : Nat := 70001

/-- Typed missing-fact keys and input-conflict clause IDs for Engine #29. -/
def factKeyMicroTransitionalActivityStatus : FactKey := .historicalText 5100 100
def factKeyMicroTransitionalQuarterlySplit : FactKey := .historicalText 5100 401
def factKeySponsorshipNgoRegistered : FactKey := .historicalText 2500 401
def factKeyAccountingTurnover : FactKey := .historicalText 2500 409
def factKeyPaymentYearOtherIncome : FactKey := .historicalText 17000 200
def clauseMicroTransitionalQuarterlySumMismatch : Nat := 510401
def clauseLegalReserveExceedsReinvested : Nat := 2205

/-- The fiscal year whose obligations earn the `3%` bonus of `OUG 8/2026 Art. 7-8`. -/
def oug8BonusFiscalYear : Nat := 2025

/-- The first fiscal year whose `Art. 47(1)(c)` ceiling is tested on the accounting turnover of `Art. 47(1^1)`
    (`OUG 8/2026 Art. 6 pct. 15-16`, which its `Art. 10 alin. (3), (5)` apply to the 2026 conditions). -/
def turnoverCeilingTestFirstYear : Nat := 2026

/-- Four legal Romanian founder payout routes compared by Engine #29. -/
inductive PayoutRouteId where
  | microSrl
  | profitSrl
  | salary
  | pfa
deriving DecidableEq, Repr

/-- Statutory ineligibility reason for a payout route. -/
inductive RouteIneligibilityReason where
  | microCapExceeded
  | insufficientSurplusForMandatoryMandate
  | insufficientSurplusForFullTimeMinimumWage
  | insufficientSurplusForCommitments
deriving DecidableEq, Repr

/-- Round a nonnegative `Rat` half-up to the nearest `Nat` (for basis points, lei rounding, and display). -/
def roundHalfUpNat (q : Rat) : Nat :=
  Core.roundHalfUpNat q

/-- Round a nonnegative `Rat` in bani half-up to whole lei (returned as exact bani, multiple of `100`). -/
def roundHalfUpToLeuExactBani (qExactBani : Rat) : Rat :=
  if qExactBani ≤ 0 then 0 else (Core.roundHalfUpRat qExactBani : Rat)

/-- Round a nonnegative `Rat` in bani half-down (`Art. 66`: `≤ 50` bani -> floor, `> 50` bani -> ceil)
    to whole lei (returned as exact bani, multiple of `100`), matching `RoFiscal.Core.roundArt66HalfDownRat`. -/
def roundHalfDownToLeuExactBani (qExactBani : Rat) : Rat :=
  if qExactBani ≤ 0 then 0 else (roundArt66HalfDownRat qExactBani : Rat)

/-- Effective tax rate in basis points (`0..10000+`, e.g., `2845` = `28.45%`), returning `0` when base `≤ 0`. -/
def effectiveRateBps (totalTax base : Rat) : Nat :=
  if base ≤ 0 || totalTax ≤ 0 then 0
  else roundHalfUpNat ((totalTax * 10000) / base)

/-- The day the values of a half-year are read on: 1 January, or 1 July for the second half. -/
def halfYearStartDay (year : Nat) (isH2 : Bool) : Day :=
  ymd year (if isH2 then 7 else 1) 1

/-- The fiscal years and the dividend years the comparison covers: the microenterprise revenue ceiling in euro
    of the fiscal year (`Art. 47(1)(c)`), or the `beforeCoverage` blocker when either year is earlier than the
    first stored law text. -/
def evalPayoutYearCoverage (taxYear dividendYear : Nat) : Verdict Nat :=
  Core.Verdict.bind (RoFiscal.Parameters.Income.dividendTaxRate.eval (ymd dividendYear 1 1)) fun _ =>
    RoFiscal.Parameters.Companies.microEnterpriseRevenueCeiling.eval (ymd taxYear 1 1)

/-- BNR reference rate of the euro on the last day of the year before the fiscal year, with four decimals.
    `Art. 47(1)(c)` converts the ceiling at the rate valid at the close of the financial year in which the
    revenue was recorded. Where the bank has not published that rate, the rate the user gives stands in
    (rejecting zero as conflict `52102`, matching `Art46s1_57_Micro.evalPreviousYearEndEurRate`), or
    the result is the `pendingAct` blocker. A given rate never replaces a published one. -/
def evalPreviousYearEndEurRon4 (taxYear : Nat) (givenRon4 : Option Nat) : Verdict Nat :=
  let published := RoFiscal.Parameters.ExchangeRates.bnrYearEndEurRate
  let yearEnd : Day := ymd ((taxYear : Int) - 1) 12 31
  match published.on yearEnd, givenRon4 with
  | .pendingAct _, some ron4 =>
      if ron4 == 0 then .blocked (.conflict 52102 52102) else .value ron4
  | _, _ => published.eval yearEnd

/-- An amount in euro as bani at a rate with four decimals. -/
def eurToBani (eur ron4 : Nat) : Nat :=
  eur * ron4 / 100

/-- The higher microenterprise rate of `Art. 51(1) lit. b)` and the revenue in bani up to which the `1%` rate of
    lit. a) applied, for a fiscal year that has the two rates (2025: `3%` above `60,000 EUR`). `none` from the
    fiscal year `OUG 89/2025 Art. I pct. 4` leaves the single `1%` rate. -/
def microHigherRateTier (year previousYearEndEurRon4 : Nat) : Option (Rat × Nat) :=
  match RoFiscal.Parameters.Companies.microEnterpriseHigherTaxRate.on (ymd year 1 1),
        RoFiscal.Parameters.Companies.microEnterpriseLowerRateRevenueLimit.on (ymd year 1 1) with
  | .inForce (some higherRate) _, .inForce (some limitEur) _ =>
      some (higherRate.toRat, eurToBani limitEur previousYearEndEurRon4)
  | _, _ => none

/-- True iff the fiscal year has a dated `Art. 51(1) lit. b)` higher microenterprise tax rate tier
    in `RoFiscal.Parameters.Companies.microEnterpriseHigherTaxRate`. -/
def hasMicroHigherRateTier (year : Nat) : Bool :=
  match RoFiscal.Parameters.Companies.microEnterpriseHigherTaxRate.on (ymd year 1 1) with
  | .inForce (some _) _ => true
  | _ => false

/-- Dividend withholding tax rate (`Art. 97(7)`) of the year whose rate applies to the distribution, read from
    its dated schedule. `dividendDistributionYear` is that year: the year of an ordinary distribution, or 2025
    for a 2026 interim distribution drawn from financial statements compiled during 2025 or a modified fiscal
    year starting in 2025 (`Legea 141/2025 Art. VII(2)`). `evalPayoutYearCoverage` blocks a year before the
    schedule starts, so the `0` of such a year is never used. -/
def dividendWithholdingRate (dividendYear : Nat) : Rat :=
  match RoFiscal.Parameters.Income.dividendTaxRate.on (ymd dividendYear 1 1) with
  | .inForce rate _ => rate.toRat
  | _ => 0

/-- Net dividend retention factor (`1 - dividendWithholdingRate`). -/
def dividendKeepFactor (dividendYear : Nat) : Rat :=
  1 - dividendWithholdingRate dividendYear

/-- Minimum wage in bani that sets the `Art. 170(2)-(4)` CASS thresholds of a dividend: the general wage in force
    on 1 January of the year the dividend is paid. `Art. 135^1(3)` takes the wage "în vigoare la data de 1 ianuarie
    a anului de realizare a venitului", and `Art. 170(4) lit. d)` counts "dividendele plătite", so a dividend is
    income of the year it is paid, whatever fiscal year earned the profit and whatever year's rate it keeps
    (`dividend_cass_follows_the_wage_of_the_payment_year`). -/
def evalDividendYearMinimumWageBani (paymentYear : Nat) : Verdict Nat :=
  RoFiscal.Calculations.Payslip.evalMinimumWage .general (ymd paymentYear 1 1)

/-- PFA Bucket A CASS annual ceiling in minimum wages (`Art. 170(1)`), read from its dated schedule. -/
def pfaCassCapMul (year : Nat) : Nat :=
  match RoFiscal.Parameters.Income.cassCeilingInMinimumWages.on (ymd year 1 1) with
  | .inForce minimumWages _ => minimumWages
  | _ => 0

/-- Monthly minimum wage in bani for half-year `(year, isH2)`: the January wage, and in a second half that
    starts with another general wage than the year did, the higher of the January wage and the wage in force
    on 1 July (`HG 1506/2024`, `HG 146/2026`). -/
def statutoryMonthMinimumWageBani (year : Nat) (isH2 : Bool) (minimumWageJan1Bani : Nat) : Nat :=
  let julyWage := RoFiscal.Calculations.Payslip.generalMinimumWageBani (halfYearStartDay year true)
  if isH2 && julyWage != RoFiscal.Calculations.Payslip.generalMinimumWageBani (halfYearStartDay year false) then
    max minimumWageJan1Bani (julyWage.getD minimumWageJan1Bani)
  else minimumWageJan1Bani

/-- Non-taxable minimum-wage amount in bani on the first day of the half-year (`OUG 156/2024 Art. LXVI`,
    `OUG 89/2025 Art. III`, `OUG 54/2026 Art. 60`), or `0` where the law holds none: from 2028
    (`OUG 54/2026 Art. 60(6)`). -/
def nonTaxableSliceAmtBani (year : Nat) (isH2 : Bool) : Nat :=
  match RoFiscal.Calculations.Payslip.sliceWindowParams (halfYearStartDay year isH2) with
  | some window => window.maxSliceBani
  | none => 0

/-- Gross salary limit of the non-taxable minimum-wage amount on the first day of the half-year, or `0` where
    the law holds no such amount. Meal vouchers & exempt Art. 76(4^1) benefits are excluded from this test. -/
def nonTaxableSliceCapBani (year : Nat) (isH2 : Bool) : Nat :=
  match RoFiscal.Calculations.Payslip.sliceWindowParams (halfYearStartDay year isH2) with
  | some window => window.grossCapBani
  | none => 0

/-- The months of a year as runs that share a half-year and a meal voucher ceiling: `(months, isH2, ceiling of
    one voucher in bani)`. A month takes the ceiling in force on its first day (`Legea 165/2018 Art. 14` and its
    indexation orders). -/
def mealVoucherMonthRuns (year : Nat) : List (Nat × Bool × Nat) :=
  let months : List (Bool × Nat) :=
    (List.range 12).map fun month =>
      (decide (6 ≤ month), (RoFiscal.Calculations.Payslip.mealVoucherMaxNominalBani (ymd year (month + 1) 1)).getD 0)
  months.foldr
    (fun month runs =>
      match runs with
      | (count, run) :: rest => if run == month then (count + 1, run) :: rest else (1, month) :: runs
      | [] => [(1, month)])
    []

/-- Monthly meal voucher ceiling in bani: the ceiling of one voucher times the working days of the month
    (`Legea 165/2018 Art. 14`). -/
def mealVoucherMonthlyCapBani (nominalDayCapBani workingDays : Nat) : Nat :=
  workingDays * nominalDayCapBani

/-!
## 3. Input & Output Data Structures (ZERO Struct Default Values)

Explicit modelling notes:
- `dividendDistributionYear` is the year whose withholding rate applies (`10%` for 2025, covering 2025
  distributions and `Legea 141/2025 Art. VII(2)` interim distributions from financial statements drawn up in
  2025 or a modified FY starting in 2025, and `16%` from 2026 for ordinary distributions).
- `dividendPaymentYear` is the year the dividend is paid, whose January wage sets its CASS thresholds. `none`
  means the rate year. A 2025 interim distribution paid in 2027 keeps the `10%` of 2025 and owes CASS on the
  wage of 2027.
- `otherBucketBIncomeBani` is the other `Art. 155(1)(c)-(h)` income of the fiscal year, which waives the PFA floor
  (`Art. 174(7)(b)`, "în anul fiscal pentru care se depune declarația"). `paymentYearOtherBucketBIncomeBani` is that
  income in the year the dividend is paid, which sets the dividend CASS (`Art. 170(2)`, "în anul de realizare a
  veniturilor"). `none` means the fiscal year's amount when the dividend is paid in the fiscal year, and is asked
  when it is paid in another year (`evalPaymentYearOtherIncomeBani`).
- `previousYearEndEurRon4` is the BNR euro rate of 31 December of the year before the fiscal year, with four
  decimals. It counts only for a fiscal year whose rate the bank has not published (`evalPreviousYearEndEurRon4`).
- `monthlyFringeBenefitsBani` represents pre-validated admissible `Art. 76(4^1)` non-meal benefits
  (excluding `Art. 76(4^1) lit. b)` meal allowance when `mealVouchersMonthlyBani > 0`, and already
  respecting per-item sub-caps such as lit. c/d/f/g/h/i/j).
- Microenterprise mandatory employment defaults to administrator mandate (`microUseEmploymentContractInsteadOfMandate = false`,
  matching the PFA-vs-Micro comparison mandate baseline), or uses full-time MW CIM when `microUseEmploymentContractInsteadOfMandate = true`.
- In reverse `target_net_payout` mode, microenterprise calculations assume zero deductible operating expenses
  and single-period / Q1 revenue recognition for 2025 non-listed revenue crossing `60,000 EUR` (conservative upper
  bound at `3%`; for multi-quarter 2025 timing or mixed quarterly listed CAEN activity, use `from_company_budget`).
- In `from_company_budget` mode, `reinvestedProfitBani` and `sponsorshipBani` represent fixed cash commitments
  (never silently truncated): `legalReserveAttributableBani > reinvestedProfitBani` blocks with conflict `2205`,
  and commitments exceeding available post-CIT surplus mark Profit-Tax SRL ineligible (`.insufficientSurplusForCommitments`).
- Full-year micro cap excess (`Art. 52(1)` quarter-of-breach transition and `Art. 47(1)(c)` prior-year test)
  marks the pure full-year Micro-SRL route ineligible.
- Exact rational payroll planning arithmetic is preserved alongside `straddlesArt77FractionalGap` and
  `straddlesCassThresholdUnderLeiRounding` disclosures.
-/

/-- Explicit fact-carrying input for `from_company_budget` mode (every field must be supplied explicitly). -/
structure CompanyPayoutBudgetFacts where
  taxYear : Nat
  dividendDistributionYear : Nat
  annualRevenueBani : Nat
  annualDeductibleExpensesBani : Nat
  minimumWageJan1Bani : Nat
  otherBucketBIncomeBani : Nat
  hasQualifyingSalaryAtLeast6MinimumWage : Bool
  isPensioner : Bool
  hasArt174_7OtherExemption : Bool
  linkedEnterpriseRevenueBani : Nat
  eligibleBonus3Pct : Bool
  eligiblePersonalBonus : Bool := false
  investmentCassExempt : Bool := false
  primaryJob : Bool := true
  micro2025HasListedCaen : Option Bool
  micro2025QuarterlyRevenuesBani : Option (Nat × Nat × Nat × Nat)
  micro2025QuarterlyListedCaen : Option (Bool × Bool × Bool × Bool)
  microUseEmploymentContractInsteadOfMandate : Bool
  salarySliceEligible : Bool
  workingDaysPerMonth : Nat
  monthlyFringeBenefitsBani : Nat
  mealVouchersMonthlyBani : Nat
  reinvestedProfitBani : Nat
  legalReserveAttributableBani : Nat
  sponsorshipBani : Nat
  accountingTurnoverBani : Option Nat
  microTaxBaseBani : Option Nat := none
  capAdditionsBani : Nat := 0
  sponsorshipNgoRegistered : Option Bool
  previousYearEndEurRon4 : Option Nat := none
  dividendPaymentYear : Option Nat := none
  paymentYearOtherBucketBIncomeBani : Option Nat := none
deriving DecidableEq, Repr

/-- Explicit fact-carrying input for `target_net_payout` reverse-solver mode (every field supplied explicitly). -/
structure TargetNetPayoutFacts where
  taxYear : Nat
  dividendDistributionYear : Nat
  targetNetBani : Nat
  annualDeductibleExpensesBani : Nat := 0
  minimumWageJan1Bani : Nat
  otherBucketBIncomeBani : Nat
  hasQualifyingSalaryAtLeast6MinimumWage : Bool
  isPensioner : Bool
  hasArt174_7OtherExemption : Bool
  linkedEnterpriseRevenueBani : Nat
  priorMicroRevenueBani : Nat
  eligibleBonus3Pct : Bool
  eligiblePersonalBonus : Bool := false
  investmentCassExempt : Bool := false
  primaryJob : Bool := true
  micro2025HasListedCaen : Option Bool
  microUseEmploymentContractInsteadOfMandate : Bool
  salarySliceEligible : Bool
  previousYearEndEurRon4 : Option Nat := none
  dividendPaymentYear : Option Nat := none
  paymentYearOtherBucketBIncomeBani : Option Nat := none
deriving DecidableEq, Repr

/-- Exact Dividend Bucket B CASS cliff analysis (detects the 6 / 12 / 24 MW dividend paradox
    and flags whole-leu WHT rounding sensitivity near CASS thresholds per `Art. 170(4)(d)`). -/
structure DividendCliffAnalysis where
  crossedCliffMinimumWageMultiple : Nat
  crossedCliffThresholdBani : Nat
  paradoxDetected : Bool
  straddlesCassThresholdUnderLeiRounding : Bool
  currentGrossDividendRat : Rat
  currentNetInPocketFromDivRat : Rat
  roundedWithholdingNetDividendRat : Rat
  roundedWithholdingIncCassRat : Rat
  optimalBelowCliffGrossBani : Nat
  optimalBelowCliffNetInPocketRat : Rat
  pocketGainBelowCliffRat : Rat
  retainedCompanyCashIfCappedRat : Rat
deriving DecidableEq, Repr

/-- Unified per-route exact tax and net-in-pocket breakdown (all monetary amounts in exact `Rat` bani).
    - `totalTaxRat`: upfront statutory tax due/paid (strict cash conservation:
      `netInPocketRat + totalTaxRat + retainedReserveRat + sponsorshipOutlayRat = companyBudgetRat`).
    - `bonusReceivableRat`: subsequent FY 2025 `OUG 8/2026` 3% fiscal offset receivable (never spent as upfront cash!).
    - `effectiveNetTaxAfterBonusRat`: `totalTaxRat - bonusReceivableRat`.
    - `art22SpecialReserveRat`: `Art. 22(5)` special reinvested-profit reserve (excluding `Art. 26(1)(a)` legal reserve share). -/
structure RoutePayoutBreakdown where
  route : PayoutRouteId
  eligible : Bool
  ineligibilityReason : Option RouteIneligibilityReason
  companyBudgetRat : Rat
  /-- Target mode only. Bill enough whole bani to cover the required surplus and operating costs. -/
  requiredRevenueBani : Option Nat := none
  corporateTaxRat : Rat
  dividendOrGrossRat : Rat
  withholdingOrPayrollTaxRat : Rat
  personalCasRat : Rat
  personalCassRat : Rat
  retainedReserveRat : Rat
  art22SpecialReserveRat : Rat
  sponsorshipOutlayRat : Rat
  sponsorshipCreditRat : Rat
  totalTaxRat : Rat
  bonusReceivableRat : Rat
  effectiveNetTaxAfterBonusRat : Rat
  netInPocketRat : Rat
  effectiveTaxRateBps : Nat
  deltaVsBestRat : Rat
  straddlesCassThresholdUnderLeiRounding : Bool
  straddlesArt77FractionalGap : Bool
deriving DecidableEq, Repr

/-- Result of `from_company_budget` mode comparing all 4 routes with ranking, exact savings, and CASS cliff analysis. -/
structure CompanyPayoutComparison where
  taxYear : Nat
  dividendDistributionYear : Nat
  minimumWageJan1Bani : Nat
  availableSurplusBani : Nat
  microCapBani : Nat
  cumulatedMicroRevenueBani : Nat
  microSrl : RoutePayoutBreakdown
  profitSrl : RoutePayoutBreakdown
  salary : RoutePayoutBreakdown
  pfa : RoutePayoutBreakdown
  bestRoute : PayoutRouteId
  bestNetRat : Rat
  savingsVsMicroSrlRat : Rat
  savingsVsProfitSrlRat : Rat
  savingsVsSalaryRat : Rat
  savingsVsPfaRat : Rat
  microCliffAnalysis : DividendCliffAnalysis
  profitSrlCliffAnalysis : DividendCliffAnalysis
  activeCliffAnalysis : DividendCliffAnalysis
deriving DecidableEq, Repr

/-- Result of `target_net_payout` reverse-solver mode for all 4 routes plus pure marginal Micro-SRL dividend cost. -/
structure TargetNetPayoutResult where
  taxYear : Nat
  dividendDistributionYear : Nat
  minimumWageJan1Bani : Nat
  targetNetBani : Nat
  microCapBani : Nat
  microSrl : RoutePayoutBreakdown
  profitSrl : RoutePayoutBreakdown
  salary : RoutePayoutBreakdown
  pfa : RoutePayoutBreakdown
  lowestCostRoute : PayoutRouteId
  lowestTotalTaxRat : Rat
  lowestCompanyBudgetRat : Rat
  marginalMicroGrossDivRat : Rat
  marginalMicroRequiredRevenueRat : Rat
  marginalMicroCorporateTaxRat : Rat
  marginalMicroDivWithholdingRat : Rat
  marginalMicroIncCassRat : Rat
  marginalMicroTotalTaxRat : Rat
  marginalMicroEffectiveRateBps : Nat
  marginalMicroExceedsCap : Bool
deriving DecidableEq, Repr

/-!
## 4. Bucket B CASS Step Function, Incremental CASS, Cliff Paradox & Exact Fixed-Point Inverse
-/

/-- Exact `Art. 170(2)-(3)` Bucket B annual CASS base in bani (`0 / 6 / 12 / 24 × mw`), delegating to
    `RoFiscal.Articles.Art153_183_Cass` (`AnnualReturn.computeBucketBCassBase`). -/
def bucketBCassBaseRat (minimumWage : Nat) (cumulExactBani : Rat) : Rat :=
  (RoFiscal.Calculations.AnnualReturn.computeBucketBCassBase minimumWage cumulExactBani : Rat)

/-- Exact `Art. 156` & `Art. 174^1(1)` Bucket B annual CASS charge (`10%` of band base, in exact `Rat` bani),
    delegating to `RoFiscal.Articles.Art153_183_Cass` (`AnnualReturn.d212CassRate`). -/
def bucketBCassExact (minimumWage : Nat) (cumulExactBani : Rat) : Rat :=
  bucketBCassBaseRat minimumWage cumulExactBani * RoFiscal.Calculations.AnnualReturn.d212CassRate.toRat

/-- Incremental Bucket B CASS triggered specifically by an additional net dividend `netDiv ≥ 0`
    on top of pre-existing `otherBucketB ≥ 0` Bucket B income. -/
def bucketBIncrementalCass (minimumWage : Nat) (otherBucketB netDiv : Rat) : Rat :=
  bucketBCassExact minimumWage (otherBucketB + RatUtil.clampNonneg netDiv) - bucketBCassExact minimumWage otherBucketB

/-- Net cash kept in personal pocket from a net dividend `netDiv ≥ 0` after incremental Bucket B CASS. -/
def dividendPocketAfterCass (minimumWage : Nat) (otherBucketB netDiv : Rat) : Rat :=
  netDiv - bucketBIncrementalCass minimumWage otherBucketB netDiv

/-- Exact 4-band fixed-point solver (`0 / 6 / 12 / 24 MW`): finds the UNIQUE GLOBAL MINIMUM net
    dividend `D* ≥ 0` such that `dividendPocketAfterCass mw otherBucketB D* = targetNet`!
    Handles all cliff jumps and band spillovers exactly in closed-form `Rat` arithmetic. -/
def solveNetDividendForTarget (minimumWage : Nat) (otherBucketB targetNet : Rat) : Rat :=
  let mwR : Rat := (minimumWage : Rat)
  let base0 : Rat := bucketBCassExact minimumWage otherBucketB
  let c0 : Rat := 0
  let c1 : Rat := 6 * mwR / 10
  let c2 : Rat := 12 * mwR / 10
  let c3 : Rat := 24 * mwR / 10
  let d0 : Rat := targetNet + (c0 - base0)
  let d1 : Rat := targetNet + (c1 - base0)
  let d2 : Rat := targetNet + (c2 - base0)
  let d3 : Rat := targetNet + (c3 - base0)
  if base0 ≤ c0 && otherBucketB + d0 < 6 * mwR then d0
  else if base0 ≤ c1 && otherBucketB + d1 < 12 * mwR then d1
  else if base0 ≤ c2 && otherBucketB + d2 < 24 * mwR then d2
  else d3

/-- Maximum integer-ban gross dividend whose exact after-WHT net stays strictly below `thr - otherBucketB`. -/
def maxGrossBaniStrictlyBelowThreshold (divYear : Nat) (otherBucketB : Rat) (thrBani : Nat) : Nat :=
  let thrR : Rat := (thrBani : Rat)
  if thrR ≤ otherBucketB then 0
  else
    let exactGross : Rat := (thrR - otherBucketB) / dividendKeepFactor divYear
    if exactGross ≤ 0 then 0
    else if exactGross.den == 1 then (exactGross.num - 1).toNat
    else exactGross.floor.toNat

/-- Returns `true` iff exact WHT, half-up whole-leu WHT, and `Art. 66` half-down whole-leu WHT
    produce different incremental Bucket B CASS amounts (matching `AnnualReturn.hasDividendRoundingStraddlingThreshold`). -/
def dividendStraddlesAll3Readings (divYear : Nat) (minimumWage : Nat)
    (otherBucketB grossDivRat : Rat) : Bool :=
  if grossDivRat ≤ 0 then false
  else
    let exactWht := grossDivRat * dividendWithholdingRate divYear
    let netExact := grossDivRat - exactWht
    let netUp := RatUtil.clampNonneg (grossDivRat - roundHalfUpToLeuExactBani exactWht)
    let netDown := RatUtil.clampNonneg (grossDivRat - roundHalfDownToLeuExactBani exactWht)
    let cExact := bucketBIncrementalCass minimumWage otherBucketB netExact
    let cUp := bucketBIncrementalCass minimumWage otherBucketB netUp
    let cDown := bucketBIncrementalCass minimumWage otherBucketB netDown
    (cExact != cUp) || (cExact != cDown) || (cUp != cDown)

/-- True iff all 3 WHT rounding readings (exact, half-up, `Art. 66` half-down) keep cumulative
    Bucket B income strictly below `thrBani` AND agree on incremental CASS without straddling any cliff. -/
def grossStaysBelowThresholdAll3Readings (divYear : Nat) (minimumWage : Nat)
    (otherBucketB : Rat) (thrBani gBani : Nat) : Bool :=
  let gR : Rat := (gBani : Rat)
  let thrR : Rat := (thrBani : Rat)
  let exactWht := gR * dividendWithholdingRate divYear
  let netExact := gR - exactWht
  let netUp := RatUtil.clampNonneg (gR - roundHalfUpToLeuExactBani exactWht)
  let netDown := RatUtil.clampNonneg (gR - roundHalfDownToLeuExactBani exactWht)
  decide (otherBucketB + netExact < thrR) &&
  decide (otherBucketB + netUp < thrR) &&
  decide (otherBucketB + netDown < thrR) &&
  !dividendStraddlesAll3Readings divYear minimumWage otherBucketB gR

/-- Largest whole-ban gross dividend `≤ maxGrossBaniStrictlyBelowThreshold` such that ALL 3 WHT rounding
    readings (exact, half-up, `Art. 66` half-down) stay strictly below `thrBani` without straddling any
    CASS threshold. Since whole-leu rounding shifts WHT by `≤ 50` bani and `keep ≥ 0.84`, stepping down
    at most `100` bani (`1` leu) is mathematically guaranteed to reach a stable point (or `0`). -/
def maxSafeBelowCliffGrossBani (divYear : Nat) (minimumWage : Nat)
    (otherBucketB : Rat) (thrBani : Nat) : Nat :=
  let startG := maxGrossBaniStrictlyBelowThreshold divYear otherBucketB thrBani
  let rec search (fuel g : Nat) : Nat :=
    if grossStaysBelowThresholdAll3Readings divYear minimumWage otherBucketB thrBani g then g
    else match fuel, g with
      | 0, _ => 0
      | _, 0 => 0
      | fuel' + 1, g' + 1 => search fuel' g'
  search 100 startG

/-- Analyze whether `grossDivRat` triggers a Bucket B 6 / 12 / 24 MW CASS cliff paradox where
    distributing strictly less gross dividend leaves strictly MORE cash in personal pocket.
    Compares ALL 3 WHT rounding readings (exact, half-up, and `Art. 66` half-down per `Art. 170(4)(d)`)
    on BOTH the current gross dividend and the proposed below-cliff gross dividend:
    - If current gross straddles under any reading (`straddlesCassThresholdUnderLeiRounding = true`),
      `paradoxDetected` is suppressed (`false`).
    - Any proposed below-cliff gross is computed via `maxSafeBelowCliffGrossBani` so ALL 3 readings
      remain strictly below the cliff threshold AND strictly improve pocket cash! -/
def analyzeDividendCassCliff (divYear : Nat) (minimumWage : Nat) (otherBucketB grossDivRat : Rat)
    (exempt : Bool := false) :
    DividendCliffAnalysis :=
  if grossDivRat ≤ 0 then
    { crossedCliffMinimumWageMultiple := 0
      crossedCliffThresholdBani := 0
      paradoxDetected := false
      straddlesCassThresholdUnderLeiRounding := false
      currentGrossDividendRat := 0
      currentNetInPocketFromDivRat := 0
      roundedWithholdingNetDividendRat := 0
      roundedWithholdingIncCassRat := 0
      optimalBelowCliffGrossBani := 0
      optimalBelowCliffNetInPocketRat := 0
      pocketGainBelowCliffRat := 0
      retainedCompanyCashIfCappedRat := 0 }
  else
    let keep := dividendKeepFactor divYear
    let exactWht := grossDivRat * dividendWithholdingRate divYear
    let netDiv := grossDivRat - exactWht
    let exactIncCass := if exempt then 0 else bucketBIncrementalCass minimumWage otherBucketB netDiv
    let roundedWht := roundHalfUpToLeuExactBani exactWht
    let roundedNetDiv := RatUtil.clampNonneg (grossDivRat - roundedWht)
    let roundedIncCass := if exempt then 0 else bucketBIncrementalCass minimumWage otherBucketB roundedNetDiv
    let halfDownWht := roundHalfDownToLeuExactBani exactWht
    let halfDownNetDiv := RatUtil.clampNonneg (grossDivRat - halfDownWht)
    let halfDownIncCass := if exempt then 0 else bucketBIncrementalCass minimumWage otherBucketB halfDownNetDiv
    let straddles : Bool := !exempt && dividendStraddlesAll3Readings divYear minimumWage otherBucketB grossDivRat
    let totalB := otherBucketB + netDiv
    let curPocket := netDiv - exactIncCass
    let curPocketUp := roundedNetDiv - roundedIncCass
    let curPocketDown := halfDownNetDiv - halfDownIncCass
    let cliffs : List (Nat × Nat) := [(6, 6 * minimumWage), (12, 12 * minimumWage), (24, 24 * minimumWage)]
    let crossed : List (Nat × Nat) :=
      if exempt then [] else cliffs.filter (fun (_, thr) => decide (otherBucketB < (thr : Rat)) && decide ((thr : Rat) ≤ totalB))
    match crossed.reverse with
    | [] =>
        { crossedCliffMinimumWageMultiple := 0
          crossedCliffThresholdBani := 0
          paradoxDetected := false
          straddlesCassThresholdUnderLeiRounding := straddles
          currentGrossDividendRat := grossDivRat
          currentNetInPocketFromDivRat := curPocket
          roundedWithholdingNetDividendRat := roundedNetDiv
          roundedWithholdingIncCassRat := roundedIncCass
          optimalBelowCliffGrossBani := 0
          optimalBelowCliffNetInPocketRat := 0
          pocketGainBelowCliffRat := 0
          retainedCompanyCashIfCappedRat := 0 }
    | (topMul, topThr) :: _ =>
        let evalCliff (mul thr : Nat) : Nat × Nat × Nat × Rat :=
          let gBelow := maxSafeBelowCliffGrossBani divYear minimumWage otherBucketB thr
          let pBelow := dividendPocketAfterCass minimumWage otherBucketB ((gBelow : Rat) * keep)
          (mul, thr, gBelow, pBelow)
        let bestCand :=
          crossed.foldl
            (fun (acc : Nat × Nat × Nat × Rat) (pair : Nat × Nat) =>
              let cand := evalCliff pair.1 pair.2
              if acc.2.2.2 < cand.2.2.2 then cand else acc)
            (evalCliff topMul topThr)
        let (bestMul, bestThr, bestGross, bestPocket) := bestCand
        let bestGrossR : Rat := (bestGross : Rat)
        let bestWht := bestGrossR * dividendWithholdingRate divYear
        let bestNetUp := RatUtil.clampNonneg (bestGrossR - roundHalfUpToLeuExactBani bestWht)
        let bestNetDown := RatUtil.clampNonneg (bestGrossR - roundHalfDownToLeuExactBani bestWht)
        let bestPocketUp := bestNetUp - bucketBIncrementalCass minimumWage otherBucketB bestNetUp
        let bestPocketDown := bestNetDown - bucketBIncrementalCass minimumWage otherBucketB bestNetDown
        let bestSafe : Bool := grossStaysBelowThresholdAll3Readings divYear minimumWage otherBucketB bestThr bestGross
        let beatsAll3 : Bool :=
          decide (curPocket < bestPocket) &&
          decide (curPocketUp < bestPocketUp) &&
          decide (curPocketDown < bestPocketDown)
        if !straddles && bestSafe && beatsAll3 then
          { crossedCliffMinimumWageMultiple := bestMul
            crossedCliffThresholdBani := bestThr
            paradoxDetected := true
            straddlesCassThresholdUnderLeiRounding := false
            currentGrossDividendRat := grossDivRat
            currentNetInPocketFromDivRat := curPocket
            roundedWithholdingNetDividendRat := roundedNetDiv
            roundedWithholdingIncCassRat := roundedIncCass
            optimalBelowCliffGrossBani := bestGross
            optimalBelowCliffNetInPocketRat := bestPocket
            pocketGainBelowCliffRat := bestPocket - curPocket
            retainedCompanyCashIfCappedRat := grossDivRat - bestGrossR }
        else
          { crossedCliffMinimumWageMultiple := topMul
            crossedCliffThresholdBani := topThr
            paradoxDetected := false
            straddlesCassThresholdUnderLeiRounding := straddles
            currentGrossDividendRat := grossDivRat
            currentNetInPocketFromDivRat := curPocket
            roundedWithholdingNetDividendRat := roundedNetDiv
            roundedWithholdingIncCassRat := roundedIncCass
            optimalBelowCliffGrossBani := 0
            optimalBelowCliffNetInPocketRat := 0
            pocketGainBelowCliffRat := 0
            retainedCompanyCashIfCappedRat := 0 }

/-!
## 5. Salary Math (`Art. 77(4)`, Lawful Minimum-Wage Floor, Slice Eligibility & 3-Schedule Annual Optimizer)
-/

/-- Exact `Art. 77(4)` basic personal deduction (0 dependants, exact `Rat` in bani), aligned with `Payslip`
    on every whole-leu salary (`MW`, `MW + 1..50`, ..., `MW + 1951..2000`). -/
def art77BasicDeductionRat (monthMinimumWageBani : Nat) (monthlyGrossRat : Rat) : Rat :=
  let mwR : Rat := (monthMinimumWageBani : Rat)
  if monthlyGrossRat ≤ 0 then 0
  else if monthlyGrossRat ≤ mwR then mwR * 20 / 100
  else if monthlyGrossRat > mwR + 200000 then 0
  else
    let excess : Rat := monthlyGrossRat - mwR
    let row : Nat := (excess / 5000).ceil.toNat
    if row ≤ 40 then
      let bps : Nat := 2000 - 50 * row
      mwR * (bps : Rat) / 10000
    else 0

/-- Detects whether `monthlyGrossRat` lies strictly inside an unprinted `Art. 77(4)` fractional-leu gap
    `(MW + 50k, MW + 50k + 1)` lei (`0 ≤ k ≤ 39`), matching `Payslip.art77DeductionBracket = .disputed 77040001`! -/
def inArt77FractionalGap (monthMinimumWageBani : Nat) (monthlyGrossRat : Rat) : Bool :=
  let mwR : Rat := (monthMinimumWageBani : Rat)
  if monthlyGrossRat ≤ mwR || monthlyGrossRat > mwR + 200000 then false
  else
    let excess : Rat := monthlyGrossRat - mwR
    let row : Nat := (excess / 5000).ceil.toNat
    if row == 0 || row > 40 then false
    else decide (excess < (((row - 1) * 5000 + 100 : Nat) : Rat))

/-- Exact minimum lawful full-time monthly employer payroll cost (`Labour Code Art. 164`, `HG 1506/2024`,
    `HG 146/2026`, `OUG 156/2024 Art. LXVI`, `OUG 89/2025 Art. III`, `OUG 54/2026 Art. 60`):
    - With slice (`salarySliceEligible = true`): `4,134.375` lei (MW `4,050`, 300 slice), `4,417.8125` lei (H2 2026 and
      H1 2027, MW `4,325`, 200 slice) or `4,420.0625` lei (H2 2027, 100 slice).
    - Without slice (`salarySliceEligible = false`, and every month from 2028): `4,141.125` lei (MW `4,050`) or
      `4,422.3125` lei (MW `4,325`). -/
def minLawfulMonthEmployerCost (year : Nat) (isH2 : Bool) (minimumWageJan1Bani : Nat)
    (salarySliceEligible : Bool) : Rat :=
  let monthMw := statutoryMonthMinimumWageBani year isH2 minimumWageJan1Bani
  let sliceAmt := nonTaxableSliceAmtBani year isH2
  let sliceCap := nonTaxableSliceCapBani year isH2
  let mwR : Rat := (monthMw : Rat)
  let sliceR : Rat :=
    if salarySliceEligible && monthMw ≤ sliceCap && sliceAmt ≤ monthMw then (sliceAmt : Rat) else 0
  mwR + (mwR - sliceR) * 225 / 10000

/-- Exact minimum lawful full-time annual employer payroll budget (`6 × H1 + 6 × H2`):
    `49,612.50` lei in 2025 and `51,313.125` lei in 2026 (when `salarySliceEligible = true`).
    The January wage is the stored one (`minimumGrossWage`). `mwJan1Bani` stands in only for a year whose
    January wage no published act sets, and never replaces a stored wage (`Schedule.evalOr`).
    A year before the first stored minimum wage is blocked with `beforeCoverage`. -/
def evalMinLawfulAnnualSalaryBudget (year : Nat) (minimumWageJan1Bani : Option Nat)
    (salarySliceEligible : Bool) : Verdict Rat :=
  Core.Verdict.bind
    (RoFiscal.Parameters.Payroll.minimumGrossWage.evalOr minimumWageJan1Bani (ymd year 1 1)) fun januaryWageBani =>
    .value
      (6 * minLawfulMonthEmployerCost year false januaryWageBani salarySliceEligible +
       6 * minLawfulMonthEmployerCost year true januaryWageBani salarySliceEligible)

/-- Single-month salary extraction breakdown for employer budget `monthlyBudgetRat ≥ 0`.
    Always preserves `netTotalRat + totalTaxRat + unspentReserveRat = monthlyBudgetRat` when `lawful = true`. -/
structure SalaryMonthBreakdown where
  lawful : Bool
  baseGrossRat : Rat
  fringeExemptRat : Rat
  mealVouchersRat : Rat
  camRat : Rat
  casRat : Rat
  cassRat : Rat
  pitRat : Rat
  unspentReserveRat : Rat
  netTotalRat : Rat
  totalTaxRat : Rat
  straddlesArt77FractionalGap : Bool
deriving DecidableEq, Repr

/-- Evaluate one lawful month at a fixed contracted base gross `baseGross ≥ monthMw` given total
    monthly budget `monthlyBudgetRat`, pre-validated `Art. 76(4^1)` non-meal fringe request, and
    meal voucher request capped at `voucherCapBani`. Checks `nonTaxableSliceCapBani` (`4,300`/`4,600`/`4,800`)
    and `salarySliceEligible` explicitly! -/
def evalSalaryMonthAtGross (year : Nat) (isH2 : Bool) (minimumWageJan1Bani voucherCapBani : Nat)
    (salarySliceEligible : Bool) (monthlyBudgetRat baseGross : Rat)
    (fringeReqBani mealVouchersReqBani : Nat) (primaryJob : Bool := true) : Option SalaryMonthBreakdown :=
  let monthMw := statutoryMonthMinimumWageBani year isH2 minimumWageJan1Bani
  let mwR : Rat := (monthMw : Rat)
  if baseGross < mwR then none
  else
    let sliceAmt := nonTaxableSliceAmtBani year isH2
    let sliceCap := nonTaxableSliceCapBani year isH2
    -- OUG 156/2024 Art. LXVI / OUG 89/2025 Art. III / OUG 54/2026 Art. 60: slice applies ONLY when eligible,
    -- contracted base == MW, and test gross (excl. meal vouchers & exempt Art. 76(4^1) benefits) <= 4,300 / 4,600 / 4,800 cap!
    let sliceUsed : Rat :=
      if salarySliceEligible && baseGross == mwR && decide (baseGross ≤ (sliceCap : Rat)) && sliceAmt ≤ monthMw
      then (sliceAmt : Rat)
      else 0
    let taxableCash : Rat := baseGross - sliceUsed
    let cam : Rat := taxableCash * 225 / 10000
    let baseCost : Rat := baseGross + cam
    if monthlyBudgetRat < baseCost then none
    else
      let rem1 : Rat := monthlyBudgetRat - baseCost
      let mvCap : Rat := (voucherCapBani : Rat)
      let mvUsed : Rat := RatUtil.minRat (mealVouchersReqBani : Rat) (RatUtil.minRat mvCap rem1)
      let rem2 : Rat := rem1 - mvUsed
      let fringeReqR : Rat := (fringeReqBani : Rat)
      let fringeUsed : Rat := RatUtil.minRat fringeReqR (RatUtil.minRat (baseGross * 33 / 100) rem2)
      let unspent : Rat := rem2 - fringeUsed
      let cas : Rat := taxableCash * 25 / 100
      let cass : Rat := (taxableCash + mvUsed) * 10 / 100
      let netBeforePit : Rat := RatUtil.clampNonneg (taxableCash + mvUsed - cas - cass)
      let personalDed : Rat := if primaryJob then art77BasicDeductionRat monthMw (baseGross + mvUsed) else 0
      let pitBase : Rat := RatUtil.clampNonneg (netBeforePit - personalDed)
      let pit : Rat := pitBase * 10 / 100
      let netTotal : Rat := (baseGross + mvUsed + fringeUsed) - (cas + cass + pit)
      let totTax : Rat := cam + cas + cass + pit
      let gapFlag : Bool := inArt77FractionalGap monthMw (baseGross + mvUsed)
      some {
        lawful := true
        baseGrossRat := baseGross
        fringeExemptRat := fringeUsed
        mealVouchersRat := mvUsed
        camRat := cam
        casRat := cas
        cassRat := cass
        pitRat := pit
        unspentReserveRat := unspent
        netTotalRat := netTotal
        totalTaxRat := totTax
        straddlesArt77FractionalGap := gapFlag
      }

/-- Evaluate one month of Route 3 (Lawful Full-Time Salary Extraction) from employer budget `monthlyBudgetRat`.
    - Enforces `baseGross ≥ statutoryMonthMinimumWageBani` (`Labour Code Art. 164` & `FC Arts. 146(5^6)/168(6^1)`).
    - Returns `lawful = false` when `monthlyBudgetRat < minLawfulMonthEmployerCost`.
    - Takes the higher net in pocket of two configurations (MW + slice + optional unspent reserve in the
      slice/Art. 77 notch vs full-budget above-MW salary), guaranteeing strict monotonicity in `monthlyBudgetRat`
      and exact conservation `netTotal + totalTax + unspentReserve = monthlyBudgetRat`!
    - All cash pay is contractual base salary. Bonuses on top of a minimum base salary keep the slice up to its gross
      limit (`OUG 54/2026 Art. 60(1)`: the base salary counts "fără a include sporuri și alte adaosuri"). They are no
      configuration here and can leave a higher net from the same budget. -/
def evalSalaryMonth (year : Nat) (isH2 : Bool) (minimumWageJan1Bani voucherCapBani : Nat)
    (salarySliceEligible : Bool) (monthlyBudgetRat : Rat)
    (fringeReqBani mealVouchersReqBani : Nat) (primaryJob : Bool := true) : SalaryMonthBreakdown :=
  let minCost := minLawfulMonthEmployerCost year isH2 minimumWageJan1Bani salarySliceEligible
  if monthlyBudgetRat < minCost then
    { lawful := false, baseGrossRat := 0, fringeExemptRat := 0, mealVouchersRat := 0
      camRat := 0, casRat := 0, cassRat := 0, pitRat := 0, unspentReserveRat := RatUtil.clampNonneg monthlyBudgetRat
      netTotalRat := 0, totalTaxRat := 0, straddlesArt77FractionalGap := false }
  else
    let monthMw := statutoryMonthMinimumWageBani year isH2 minimumWageJan1Bani
    let mwR : Rat := (monthMw : Rat)
    let pickBest (a : SalaryMonthBreakdown) (bOpt : Option SalaryMonthBreakdown) : SalaryMonthBreakdown :=
      match bOpt with
      | none => a
      | some b => if a.netTotalRat < b.netTotalRat then b else a
    -- Candidate 1: exact statutory MW (retains 300/200/100 slice when eligible, keeps any notch excess in unspentReserve)
    let candMwRaw : SalaryMonthBreakdown :=
      match evalSalaryMonthAtGross (primaryJob := primaryJob) year isH2 minimumWageJan1Bani voucherCapBani salarySliceEligible
              monthlyBudgetRat mwR fringeReqBani mealVouchersReqBani with
      | some s => s
      | none =>
          { lawful := false, baseGrossRat := 0, fringeExemptRat := 0, mealVouchersRat := 0
            camRat := 0, casRat := 0, cassRat := 0, pitRat := 0, unspentReserveRat := RatUtil.clampNonneg monthlyBudgetRat
            netTotalRat := 0, totalTaxRat := 0, straddlesArt77FractionalGap := false }
    -- Candidate 1b (V07 incomplete meal-voucher Art. 77 cliff guard at the wage floor):
    -- When `mw + mvUsed` crosses an Art. 77(4) 50-lei deduction step `MW + 50k`, capping funded vouchers at the
    -- previous reachable step `5000 * k` while holding fringe at `candMwRaw.fringeExemptRat` (retaining excess
    -- cash in `unspentReserveRat`) preserves strict monthly monotonicity under vouchers-first allocation even
    -- when the wage floor only funds part of the voucher request (and with any `fringeReqBani ≥ 0`).
    let candMw : SalaryMonthBreakdown :=
      if decide (0 < candMwRaw.mealVouchersRat) then
        let totMw : Rat := candMwRaw.baseGrossRat + candMwRaw.mealVouchersRat
        let kMwOpt : Option Nat :=
          if totMw ≤ mwR then none
          else if totMw ≤ mwR + 200000 then
            let row : Nat := ((totMw - mwR) / 5000).ceil.toNat
            if 1 ≤ row && row ≤ 40 then some (row - 1) else none
          else if totMw ≤ mwR + 205000 then
            some 40
          else none
        match kMwOpt with
        | none => candMwRaw
        | some k =>
            let mvPrevBani : Nat := k * 5000
            let fringeHoldBani : Nat := candMwRaw.fringeExemptRat.floor.toNat
            pickBest candMwRaw
              (evalSalaryMonthAtGross (primaryJob := primaryJob) year isH2 minimumWageJan1Bani voucherCapBani salarySliceEligible
                monthlyBudgetRat mwR fringeHoldBani mvPrevBani)
      else candMwRaw
    -- Candidate 2: full-budget above-MW gross (no slice, unspent = 0)
    let mvCap : Rat := (voucherCapBani : Rat)
    let mvMaxAboveMw : Rat := RatUtil.clampNonneg (monthlyBudgetRat - mwR * 409 / 400)
    let mvCand : Rat := RatUtil.minRat (mealVouchersReqBani : Rat) (RatUtil.minRat mvCap mvMaxAboveMw)
    let remBudget : Rat := monthlyBudgetRat - mvCand
    let fringeReqR : Rat := (fringeReqBani : Rat)
    let candUncapped : Rat := RatUtil.clampNonneg (remBudget - fringeReqR) * 400 / 409
    let gFull : Rat :=
      if fringeReqR ≤ candUncapped * 33 / 100 then candUncapped else remBudget * 400 / 541
    let bestAfterFull : SalaryMonthBreakdown :=
      if mwR < gFull then
        pickBest candMw
          (evalSalaryMonthAtGross (primaryJob := primaryJob) year isH2 minimumWageJan1Bani voucherCapBani salarySliceEligible
            monthlyBudgetRat gFull fringeReqBani mealVouchersReqBani)
      else candMw
    -- Candidate 3: Art. 77(4) 50-lei cliff guard (for BOTH pure salary and salary + meal vouchers / fringe benefits!)
    -- Since Art. 77(4) is evaluated at `baseGross + mvUsed`, whenever `gFull + mvCand` crosses an Art. 77 step
    -- `MW + 50k` (`0 ≤ k ≤ 40`), capping `baseGross` at `MW + 50k - mvCand` and retaining the tiny budget excess
    -- in `unspentReserveRat` preserves strict monthly monotonicity across all 40 deduction rows!
    if decide (mwR < gFull) then
      let totFull : Rat := gFull + mvCand
      let kOpt : Option Nat :=
        if totFull ≤ mwR then none
        else if totFull ≤ mwR + 200000 then
          let row : Nat := ((totFull - mwR) / 5000).ceil.toNat
          if 1 ≤ row && row ≤ 40 then some (row - 1) else none
        else if totFull ≤ mwR + 205000 then
          some 40
        else none
      match kOpt with
      | none => bestAfterFull
      | some k =>
          let gPrev : Rat := ((monthMw + k * 5000 : Nat) : Rat) - mvCand
          if mwR < gPrev && gPrev < gFull then
            pickBest bestAfterFull
              (evalSalaryMonthAtGross (primaryJob := primaryJob) year isH2 minimumWageJan1Bani voucherCapBani salarySliceEligible
                monthlyBudgetRat gPrev fringeReqBani mealVouchersReqBani)
          else bestAfterFull
    else bestAfterFull

/-- Aggregate an annual salary schedule `(bH1, bH2)` (exact per-month budgets for H1 & H2) over the runs of
    months that share a half-year and a meal voucher ceiling (`mealVoucherMonthRuns`): four runs in 2025
    (`40.04`, `40.18`, `40.18`, `45.00` lei), the two half-years from 2026 (`45.00` lei). -/
def evalSalaryAnnualSchedule (year : Nat) (minimumWageJan1Bani workingDays : Nat)
    (salarySliceEligible : Bool) (bH1 bH2 : Rat)
    (monthlyFringeBani monthlyMealVouchersBani : Nat) (primaryJob : Bool := true) : RoutePayoutBreakdown :=
  let totalBudget : Rat := 6 * bH1 + 6 * bH2
  let combine (segs : List (Nat × SalaryMonthBreakdown)) : RoutePayoutBreakdown :=
    let grossTotal : Rat := segs.foldl (fun (acc : Rat) (p : Nat × SalaryMonthBreakdown) => acc + (p.1 : Rat) * (p.2.baseGrossRat + p.2.fringeExemptRat + p.2.mealVouchersRat)) 0
    let camTotal : Rat := segs.foldl (fun (acc : Rat) (p : Nat × SalaryMonthBreakdown) => acc + (p.1 : Rat) * p.2.camRat) 0
    let casTotal : Rat := segs.foldl (fun (acc : Rat) (p : Nat × SalaryMonthBreakdown) => acc + (p.1 : Rat) * p.2.casRat) 0
    let cassTotal : Rat := segs.foldl (fun (acc : Rat) (p : Nat × SalaryMonthBreakdown) => acc + (p.1 : Rat) * p.2.cassRat) 0
    let pitTotal : Rat := segs.foldl (fun (acc : Rat) (p : Nat × SalaryMonthBreakdown) => acc + (p.1 : Rat) * p.2.pitRat) 0
    let unspentTotal : Rat := segs.foldl (fun (acc : Rat) (p : Nat × SalaryMonthBreakdown) => acc + (p.1 : Rat) * p.2.unspentReserveRat) 0
    let netTotal : Rat := segs.foldl (fun (acc : Rat) (p : Nat × SalaryMonthBreakdown) => acc + (p.1 : Rat) * p.2.netTotalRat) 0
    let totTax : Rat := segs.foldl (fun (acc : Rat) (p : Nat × SalaryMonthBreakdown) => acc + (p.1 : Rat) * p.2.totalTaxRat) 0
    let allLawful := segs.all (fun (_, s) => s.lawful)
    let anyGap := segs.any (fun (_, s) => s.straddlesArt77FractionalGap)
    { route := .salary
      eligible := allLawful
      ineligibilityReason := if allLawful then none else some .insufficientSurplusForFullTimeMinimumWage
      companyBudgetRat := totalBudget
      corporateTaxRat := 0
      dividendOrGrossRat := grossTotal
      withholdingOrPayrollTaxRat := pitTotal + camTotal
      personalCasRat := casTotal
      personalCassRat := cassTotal
      retainedReserveRat := unspentTotal
      art22SpecialReserveRat := 0
      sponsorshipOutlayRat := 0
      sponsorshipCreditRat := 0
      totalTaxRat := totTax
      bonusReceivableRat := 0
      effectiveNetTaxAfterBonusRat := totTax
      netInPocketRat := netTotal
      effectiveTaxRateBps := effectiveRateBps totTax totalBudget
      deltaVsBestRat := 0
      straddlesCassThresholdUnderLeiRounding := false
      straddlesArt77FractionalGap := anyGap }
  if monthlyMealVouchersBani == 0 then
    -- No voucher is granted, so the voucher ceiling plays no part and each half-year is one run.
    let h1 := evalSalaryMonth (primaryJob := primaryJob) year false minimumWageJan1Bani 0 salarySliceEligible bH1 monthlyFringeBani 0
    let h2 := evalSalaryMonth (primaryJob := primaryJob) year true  minimumWageJan1Bani 0 salarySliceEligible bH2 monthlyFringeBani 0
    combine [(6, h1), (6, h2)]
  else
    combine ((mealVoucherMonthRuns year).map fun (months, isH2, voucherCeilingBani) =>
      (months, evalSalaryMonth (primaryJob := primaryJob) year isH2 minimumWageJan1Bani
        (mealVoucherMonthlyCapBani voucherCeilingBani workingDays) salarySliceEligible
        (if isH2 then bH2 else bH1) monthlyFringeBani monthlyMealVouchersBani))

/-- Route 3 (Forward): Annual Salary Extraction, the best of 3 lawful schedule families of the contractual base salary
    (Schedule B: H1 at MW + H2 surplus; Schedule C: H2 at MW + H1 surplus; Schedule D: uniform `B/12`),
    marking `eligible = false` (`.insufficientSurplusForFullTimeMinimumWage`) whenever `surplus < evalMinLawfulAnnualSalaryBudget`.
    Guaranteed monotone non-decreasing in `surplusBani` and 100% consistent with `solveAnnualSalaryForTarget`! -/
def evalSalaryBudget (year : Nat) (minimumWageJan1Bani workingDays : Nat)
    (salarySliceEligible : Bool) (surplusBani monthlyFringeBani monthlyMealVouchersBani : Nat) (primaryJob : Bool := true) :
    RoutePayoutBreakdown :=
  let surplusR : Rat := (surplusBani : Rat)
  let minH1 := minLawfulMonthEmployerCost year false minimumWageJan1Bani salarySliceEligible
  let minH2 := minLawfulMonthEmployerCost year true minimumWageJan1Bani salarySliceEligible
  let minAnn := 6 * minH1 + 6 * minH2
  if surplusR < minAnn then
    { route := .salary
      eligible := false
      ineligibilityReason := some .insufficientSurplusForFullTimeMinimumWage
      companyBudgetRat := surplusR
      corporateTaxRat := 0
      dividendOrGrossRat := 0
      withholdingOrPayrollTaxRat := 0
      personalCasRat := 0
      personalCassRat := 0
      retainedReserveRat := surplusR
      art22SpecialReserveRat := 0
      sponsorshipOutlayRat := 0
      sponsorshipCreditRat := 0
      totalTaxRat := 0
      bonusReceivableRat := 0
      effectiveNetTaxAfterBonusRat := 0
      netInPocketRat := 0
      effectiveTaxRateBps := 0
      deltaVsBestRat := 0
      straddlesCassThresholdUnderLeiRounding := false
      straddlesArt77FractionalGap := false }
  else
    -- Schedule B: H1 at statutory MW (harvesting 300-lei slice + Art. 77), H2 takes remaining budget
    let b2B : Rat := (surplusR - 6 * minH1) / 6
    let candB := evalSalaryAnnualSchedule (primaryJob := primaryJob) year minimumWageJan1Bani workingDays salarySliceEligible minH1 b2B
      monthlyFringeBani monthlyMealVouchersBani
    -- Schedule C: H2 at statutory MW, H1 takes remaining budget
    let b1C : Rat := (surplusR - 6 * minH2) / 6
    let candC := evalSalaryAnnualSchedule (primaryJob := primaryJob) year minimumWageJan1Bani workingDays salarySliceEligible b1C minH2
      monthlyFringeBani monthlyMealVouchersBani
    let bestBC := if candB.netInPocketRat < candC.netInPocketRat then candC else candB
    -- Schedule D: uniform monthly budget B / 12 (feasible iff B/12 >= max(minH1, minH2))
    let bUnif : Rat := surplusR / 12
    if minH1 ≤ bUnif && minH2 ≤ bUnif then
      let candD := evalSalaryAnnualSchedule (primaryJob := primaryJob) year minimumWageJan1Bani workingDays salarySliceEligible bUnif bUnif
        monthlyFringeBani monthlyMealVouchersBani
      if bestBC.netInPocketRat ≤ candD.netInPocketRat then candD else bestBC
    else bestBC

/-!
## 6. Route Evaluators for `from_company_budget` Mode (Micro-SRL, Profit-Tax SRL, PFA)
-/

/-- Mandatory full-time employment annual figures (`Art. 51(4)(a)/(b)`, `HG 1506/2024`, `HG 146/2026`).
    - Administrator mandate (`microUseEmploymentContractInsteadOfMandate = false`): no slice, no Art. 77 deduction
      (`50,250` lei gross, `51,380.625` lei employer cost, `29,396.25` lei owner net in 2026).
    - Full-time MW CIM (`microUseEmploymentContractInsteadOfMandate = true`): includes `300/200/100` slice (when eligible)
      and `Art. 77(4)` 20% personal deduction (`51,313.125` lei cost, `31,646.25` lei net in 2026). -/
structure MandatoryMandateAnnual where
  grossBani : Nat
  casRat : Rat
  cassRat : Rat
  pitRat : Rat
  camRat : Rat
  ownerNetRat : Rat
  employerCostRat : Rat
deriving DecidableEq, Repr

def computeMandatoryMandateAnnual (year : Nat) (minimumWageJan1Bani : Nat) : MandatoryMandateAnnual :=
  let mwH1 : Nat := statutoryMonthMinimumWageBani year false minimumWageJan1Bani
  let mwH2 : Nat := statutoryMonthMinimumWageBani year true minimumWageJan1Bani
  let gross : Nat := 6 * mwH1 + 6 * mwH2
  let grossR : Rat := (gross : Rat)
  let cas : Rat := grossR * 25 / 100
  let cass : Rat := grossR * 10 / 100
  let pit : Rat := (grossR - cas - cass) * 10 / 100
  let cam : Rat := grossR * 225 / 10000
  let ownerNet : Rat := grossR - cas - cass - pit
  let empCost : Rat := grossR + cam
  { grossBani := gross
    casRat := cas
    cassRat := cass
    pitRat := pit
    camRat := cam
    ownerNetRat := ownerNet
    employerCostRat := empCost }

/-- Full-time MW CIM mandatory employment option (`Art. 51(4)(a)`): `6 × H1 MW + 6 × H2 MW` with
    `300/200/100` slice (when `salarySliceEligible = true`) and `Art. 77(4)` 20% personal deduction! -/
def computeMandatoryEmploymentContractAnnual (year : Nat) (minimumWageJan1Bani : Nat)
    (salarySliceEligible : Bool) (primaryJob : Bool := true) : MandatoryMandateAnnual :=
  let mwH1 : Nat := statutoryMonthMinimumWageBani year false minimumWageJan1Bani
  let mwH2 : Nat := statutoryMonthMinimumWageBani year true minimumWageJan1Bani
  let slH1 : Nat := if salarySliceEligible && mwH1 ≤ nonTaxableSliceCapBani year false && nonTaxableSliceAmtBani year false ≤ mwH1 then nonTaxableSliceAmtBani year false else 0
  let slH2 : Nat := if salarySliceEligible && mwH2 ≤ nonTaxableSliceCapBani year true && nonTaxableSliceAmtBani year true ≤ mwH2 then nonTaxableSliceAmtBani year true else 0
  let g1 : Rat := (mwH1 : Rat)
  let g2 : Rat := (mwH2 : Rat)
  let t1 : Rat := g1 - (slH1 : Rat)
  let t2 : Rat := g2 - (slH2 : Rat)
  let cas1 : Rat := t1 * 25 / 100
  let cas2 : Rat := t2 * 25 / 100
  let cass1 : Rat := t1 * 10 / 100
  let cass2 : Rat := t2 * 10 / 100
  let pit1 : Rat := RatUtil.clampNonneg (t1 - cas1 - cass1 - (if primaryJob then g1 * 20 / 100 else 0)) * 10 / 100
  let pit2 : Rat := RatUtil.clampNonneg (t2 - cas2 - cass2 - (if primaryJob then g2 * 20 / 100 else 0)) * 10 / 100
  let cam1 : Rat := t1 * 225 / 10000
  let cam2 : Rat := t2 * 225 / 10000
  let gross : Nat := 6 * mwH1 + 6 * mwH2
  let cas : Rat := 6 * cas1 + 6 * cas2
  let cass : Rat := 6 * cass1 + 6 * cass2
  let pit : Rat := 6 * pit1 + 6 * pit2
  let cam : Rat := 6 * cam1 + 6 * cam2
  let ownerNet : Rat := (gross : Rat) - cas - cass - pit
  let empCost : Rat := (gross : Rat) + cam
  { grossBani := gross
    casRat := cas
    cassRat := cass
    pitRat := pit
    camRat := cam
    ownerNetRat := ownerNet
    employerCostRat := empCost }

/-- Select mandatory employment package for Micro-SRL (`Art. 51(4)(b)` mandate vs `Art. 51(4)(a)` MW CIM). -/
def computeMicroMandatoryEmployment (year : Nat) (minimumWageJan1Bani : Nat)
    (useEmploymentContract salarySliceEligible : Bool) (primaryJob : Bool := true) : MandatoryMandateAnnual :=
  if useEmploymentContract then computeMandatoryEmploymentContractAnnual (primaryJob := primaryJob) year minimumWageJan1Bani salarySliceEligible
  else computeMandatoryMandateAnnual year minimumWageJan1Bani

/-- Exact FY 2025 quarterly microenterprise tax (`Art. 51(1) lit. a)-b)` & `Art. 51(4^1)-(4^3)` as in force in 2025):
    - Each quarter `k ∈ {1,2,3,4}` applies `3%` if `lk = true` (listed CAEN active in quarter `k`:
      IT 5821/5829/6201/6209/6210/6290, HoReCa 55xx/56xx, 6910, 8621/8622/8623/8690) OR cumulative revenue
      `q1 + .. + qk > 60,000 EUR × 4.9741 = 298,446.00 lei` (once crossed, remains `3%` for all remaining quarters
      per `Art. 51(4^1)`), and `1%` otherwise.
    - Handles both ANAF Brasov Example 2 (`65k/75k/80k/100k` non-listed -> `5,200` lei) and
      ANAF Brasov Example 3 (`60k/70k/85k/70k` with listed CAEN in Q2-Q3 only -> `5,950` lei)! -/
def microTransitionalQuarterlyTaxRat (higherRate : Rat) (cap : Nat) (l1 l2 l3 l4 : Bool) (q1 q2 q3 q4 : Nat) : Rat :=
  let step (acc : Nat × Rat) (ql : Nat × Bool) : Nat × Rat :=
    let cum := acc.1 + ql.1
    let rate : Rat := if ql.2 || decide (cap < cum) then higherRate else (1 : Rat) / 100
    (cum, acc.2 + (ql.1 : Rat) * rate)
  ([(q1, l1), (q2, l2), (q3, l3), (q4, l4)].foldl step (0, 0)).2

/-- Resolve exact upfront statutory microenterprise turnover tax (`Rat` bani) or block on missing/conflicting 2025 facts.
    `higherRateTier` is `microHigherRateTier` of the fiscal year: `none` taxes the revenue at the single `1%` rate. -/
def evalMicroTurnoverTax (higherRateTier : Option (Rat × Nat)) (revBani : Nat)
    (micro2025HasListedCaen : Option Bool)
    (micro2025QuarterlyRevenuesBani : Option (Nat × Nat × Nat × Nat))
    (micro2025QuarterlyListedCaen : Option (Bool × Bool × Bool × Bool)) : Verdict Rat :=
  match higherRateTier with
  | none => .value ((revBani : Rat) / 100)
  | some (higherRate, lowerRateCapBani) =>
      if revBani == 0 then
        match micro2025QuarterlyRevenuesBani with
        | some (q1, q2, q3, q4) =>
            if q1 + q2 + q3 + q4 != 0 then
              .blocked (.conflict clauseMicroTransitionalQuarterlySumMismatch clauseMicroTransitionalQuarterlySumMismatch)
            else .value 0
        | none => .value 0
      else
        match micro2025QuarterlyListedCaen with
        | some (l1, l2, l3, l4) =>
            match micro2025QuarterlyRevenuesBani with
            | some (q1, q2, q3, q4) =>
                if q1 + q2 + q3 + q4 != revBani then
                  .blocked (.conflict clauseMicroTransitionalQuarterlySumMismatch clauseMicroTransitionalQuarterlySumMismatch)
                else .value (microTransitionalQuarterlyTaxRat higherRate lowerRateCapBani l1 l2 l3 l4 q1 q2 q3 q4)
            | none =>
                if l1 && l2 && l3 && l4 then
                  .value ((revBani : Rat) * higherRate)
                else if !l1 && !l2 && !l3 && !l4 && decide (revBani ≤ lowerRateCapBani) then
                  .value ((revBani : Rat) / 100)
                else
                  .blocked (.missing [factKeyMicroTransitionalQuarterlySplit])
        | none =>
            match micro2025HasListedCaen with
            | none => .blocked (.missing [factKeyMicroTransitionalActivityStatus])
            | some true =>
                match micro2025QuarterlyRevenuesBani with
                | some (q1, q2, q3, q4) =>
                    if q1 + q2 + q3 + q4 != revBani then
                      .blocked (.conflict clauseMicroTransitionalQuarterlySumMismatch clauseMicroTransitionalQuarterlySumMismatch)
                    else .value ((revBani : Rat) * higherRate)
                | none => .value ((revBani : Rat) * higherRate)
            | some false =>
                match micro2025QuarterlyRevenuesBani with
                | some (q1, q2, q3, q4) =>
                    if q1 + q2 + q3 + q4 != revBani then
                      .blocked (.conflict clauseMicroTransitionalQuarterlySumMismatch clauseMicroTransitionalQuarterlySumMismatch)
                    else .value (microTransitionalQuarterlyTaxRat higherRate lowerRateCapBani false false false false q1 q2 q3 q4)
                | none =>
                    if revBani ≤ lowerRateCapBani then
                      .value ((revBani : Rat) / 100)
                    else
                      .blocked (.missing [factKeyMicroTransitionalQuarterlySplit])

/-- Route 1: Micro-SRL (`Art. 47`, `Art. 51(1),(4)`, `Art. 52(1)`, `Art. 97(7)`, `Art. 170(2)-(4)`).
    Upfront `microTaxExact` is paid in full before distributing dividends; in FY 2025 with
    `eligibleBonus3Pct = true`, the `OUG 8/2026 Art. 7` 3% compliance bonus is recorded as a
    subsequent `bonusReceivableRat` fiscal offset (never inflated into upfront dividend cash!).
    `mwJan1Bani` is the January wage of the fiscal year, for the mandatory employment. `dividendMwBani` is the
    January wage of the dividend year, for the dividend's CASS thresholds (`evalDividendYearMinimumWageBani`). -/
def evalMicroSrlBudget (year divYear : Nat) (minimumWageJan1Bani dividendMinimumWageBani capBani : Nat)
    (revBani expBani otherBucketBBani linkedRevBani : Nat)
    (microTaxExact : Rat) (eligibleBonus3Pct useEmploymentContract salarySliceEligible : Bool)
    (capBase : Nat := revBani) (exempt : Bool := false) (primaryJob : Bool := true) :
    RoutePayoutBreakdown × DividendCliffAnalysis :=
  let surplusBani : Nat := if revBani > expBani then revBani - expBani else 0
  let surplusR : Rat := (surplusBani : Rat)
  let cumRev : Nat := capBase + linkedRevBani
  let capOk : Bool := decide (cumRev ≤ capBani)
  let mandate := computeMicroMandatoryEmployment (primaryJob := primaryJob) year minimumWageJan1Bani useEmploymentContract salarySliceEligible
  let bonusRec : Rat := if year == oug8BonusFiscalYear && eligibleBonus3Pct then microTaxExact * 3 / 100 else 0
  let grossDivRaw : Rat := surplusR - mandate.employerCostRat - microTaxExact
  let solvent : Bool := decide (0 ≤ grossDivRaw)
  let elig : Bool := capOk && solvent
  let reason : Option RouteIneligibilityReason :=
    if !capOk then some .microCapExceeded
    else if !solvent then some .insufficientSurplusForMandatoryMandate
    else none
  let otherBR : Rat := (otherBucketBBani : Rat)
  if solvent then
    let divWht : Rat := grossDivRaw * dividendWithholdingRate divYear
    let divNet : Rat := grossDivRaw - divWht
    let incCass : Rat := if exempt then 0 else bucketBIncrementalCass dividendMinimumWageBani otherBR divNet
    let netPocket : Rat := mandate.ownerNetRat + divNet - incCass
    let whtAndPayroll : Rat := divWht + mandate.pitRat + mandate.camRat
    let persCas : Rat := mandate.casRat
    let persCass : Rat := mandate.cassRat + incCass
    let totTax : Rat := microTaxExact + whtAndPayroll + persCas + persCass
    let cliff := analyzeDividendCassCliff divYear dividendMinimumWageBani otherBR grossDivRaw exempt
    let route : RoutePayoutBreakdown := {
      route := .microSrl
      eligible := elig
      ineligibilityReason := reason
      companyBudgetRat := surplusR
      corporateTaxRat := microTaxExact
      dividendOrGrossRat := grossDivRaw
      withholdingOrPayrollTaxRat := whtAndPayroll
      personalCasRat := persCas
      personalCassRat := persCass
      retainedReserveRat := 0
      art22SpecialReserveRat := 0
      sponsorshipOutlayRat := 0
      sponsorshipCreditRat := 0
      totalTaxRat := totTax
      bonusReceivableRat := bonusRec
      effectiveNetTaxAfterBonusRat := totTax - bonusRec
      netInPocketRat := netPocket
      effectiveTaxRateBps := effectiveRateBps totTax surplusR
      deltaVsBestRat := 0
      straddlesCassThresholdUnderLeiRounding := cliff.straddlesCassThresholdUnderLeiRounding
      straddlesArt77FractionalGap := false
    }
    (route, cliff)
  else
    -- Deficit case: no dividend distributed (never credit a negative dividend-tax refund!).
    let netPocket : Rat := mandate.ownerNetRat + grossDivRaw
    let whtAndPayroll : Rat := mandate.pitRat + mandate.camRat
    let persCas : Rat := mandate.casRat
    let persCass : Rat := mandate.cassRat
    let totTax : Rat := microTaxExact + whtAndPayroll + persCas + persCass
    let cliff := analyzeDividendCassCliff divYear dividendMinimumWageBani otherBR 0
    let route : RoutePayoutBreakdown := {
      route := .microSrl
      eligible := false
      ineligibilityReason := reason
      companyBudgetRat := surplusR
      corporateTaxRat := microTaxExact
      dividendOrGrossRat := 0
      withholdingOrPayrollTaxRat := whtAndPayroll
      personalCasRat := persCas
      personalCassRat := persCass
      retainedReserveRat := 0
      art22SpecialReserveRat := 0
      sponsorshipOutlayRat := 0
      sponsorshipCreditRat := 0
      totalTaxRat := totTax
      bonusReceivableRat := bonusRec
      effectiveNetTaxAfterBonusRat := totTax - bonusRec
      netInPocketRat := netPocket
      effectiveTaxRateBps := effectiveRateBps totTax surplusR
      deltaVsBestRat := 0
      straddlesCassThresholdUnderLeiRounding := false
      straddlesArt77FractionalGap := false
    }
    (route, cliff)

/-- Route 2: Profit-Tax SRL (`Art. 17` 16% CIT, `Art. 22` reinvested profit & legal-reserve split,
    `Art. 25(4)(i)` sponsorship credit against accounting turnover for registered NGOs,
    FY 2025 `OUG 8/2026 Art. 7` 3% subsequent offset receivable, `Art. 97(7)` dividend WHT, `Art. 170(2)-(4)` CASS).
    Separates `Art. 22(2)` tax-exemption cap (`min(reinvested, surplus)`) from the fixed investment & sponsorship
    cash outlays (never silently truncated!): marks `eligible = false` (`.insufficientSurplusForCommitments`)
    whenever `reinvestedBani > surplusBani` or commitments exceed post-CIT distributable cash.
    `dividendMwBani` is the January wage of the dividend year (`evalDividendYearMinimumWageBani`). -/
def evalProfitSrlBudget (year divYear : Nat) (dividendMinimumWageBani : Nat)
    (revBani expBani otherBucketBBani reinvestedBani legalReserveAttrBani sponsorshipBani turnoverBani : Nat)
    (sponNgoRegistered eligibleBonus3Pct : Bool) (exempt : Bool := false) : RoutePayoutBreakdown × DividendCliffAnalysis :=
  let surplusBani : Nat := if revBani > expBani then revBani - expBani else 0
  let surplusR : Rat := (surplusBani : Rat)
  let reinvR : Rat := (reinvestedBani : Rat)
  let reinvExempt : Rat := RatUtil.minRat reinvR surplusR
  let legalAttrUsed : Rat := RatUtil.minRat reinvR (legalReserveAttrBani : Rat)
  let art22SpecialRes : Rat := reinvR - legalAttrUsed
  let taxableProfit : Rat := surplusR - reinvExempt
  let citBeforeCredits : Rat := taxableProfit * 16 / 100
  -- Art. 25(4)(i) & D101 rows 42.2.1/43: cap = min(0.75% * accounting turnover, 20% * CIT after Art. 22 relief)
  let sponCap : Rat := RatUtil.minRat ((turnoverBani : Rat) * 75 / 10000) (citBeforeCredits * 20 / 100)
  let sponCredit : Rat := if sponNgoRegistered then RatUtil.minRat (sponsorshipBani : Rat) sponCap else 0
  -- Full upfront CIT due after Art. 25(4)(i) credit; OUG 8/2026 Art. 7 3% bonus is a subsequent FY 2025 offset receivable!
  let citAfterCredit : Rat := citBeforeCredits - sponCredit
  let bonusRec : Rat := if year == oug8BonusFiscalYear && eligibleBonus3Pct then citAfterCredit * 3 / 100 else 0
  let sponOutlay : Rat := (sponsorshipBani : Rat)
  let grossDivRaw : Rat := surplusR - reinvR - citAfterCredit - sponOutlay
  let solvent : Bool := decide (reinvestedBani ≤ surplusBani) && decide (0 ≤ grossDivRaw)
  let otherBR : Rat := (otherBucketBBani : Rat)
  if solvent then
    let divWht : Rat := grossDivRaw * dividendWithholdingRate divYear
    let divNet : Rat := grossDivRaw - divWht
    let incCass : Rat := if exempt then 0 else bucketBIncrementalCass dividendMinimumWageBani otherBR divNet
    let netPocket : Rat := divNet - incCass
    let totTax : Rat := citAfterCredit + divWht + incCass
    let cliff := analyzeDividendCassCliff divYear dividendMinimumWageBani otherBR grossDivRaw exempt
    let route : RoutePayoutBreakdown := {
      route := .profitSrl
      eligible := true
      ineligibilityReason := none
      companyBudgetRat := surplusR
      corporateTaxRat := citAfterCredit
      dividendOrGrossRat := grossDivRaw
      withholdingOrPayrollTaxRat := divWht
      personalCasRat := 0
      personalCassRat := incCass
      retainedReserveRat := reinvR
      art22SpecialReserveRat := art22SpecialRes
      sponsorshipOutlayRat := sponOutlay
      sponsorshipCreditRat := sponCredit
      totalTaxRat := totTax
      bonusReceivableRat := bonusRec
      effectiveNetTaxAfterBonusRat := totTax - bonusRec
      netInPocketRat := netPocket
      effectiveTaxRateBps := effectiveRateBps totTax surplusR
      deltaVsBestRat := 0
      straddlesCassThresholdUnderLeiRounding := cliff.straddlesCassThresholdUnderLeiRounding
      straddlesArt77FractionalGap := false
    }
    (route, cliff)
  else
    -- Commitments exceed post-CIT cash: route ineligible, zero dividend, exact funding deficit recorded.
    let totTax : Rat := citAfterCredit
    let cliff := analyzeDividendCassCliff divYear dividendMinimumWageBani otherBR 0
    let route : RoutePayoutBreakdown := {
      route := .profitSrl
      eligible := false
      ineligibilityReason := some .insufficientSurplusForCommitments
      companyBudgetRat := surplusR
      corporateTaxRat := citAfterCredit
      dividendOrGrossRat := 0
      withholdingOrPayrollTaxRat := 0
      personalCasRat := 0
      personalCassRat := 0
      retainedReserveRat := reinvR
      art22SpecialReserveRat := art22SpecialRes
      sponsorshipOutlayRat := sponOutlay
      sponsorshipCreditRat := sponCredit
      totalTaxRat := totTax
      bonusReceivableRat := bonusRec
      effectiveNetTaxAfterBonusRat := totTax - bonusRec
      netInPocketRat := grossDivRaw
      effectiveTaxRateBps := effectiveRateBps totTax surplusR
      deltaVsBestRat := 0
      straddlesCassThresholdUnderLeiRounding := false
      straddlesArt77FractionalGap := false
    }
    (route, cliff)

/-- Exact rational PFA net cash breakdown (`Art. 64(1)`, `Art. 68`, `Art. 118(2)(b)`, `Art. 138(a)`,
    `Art. 148(2)`, `Art. 150(1)` pensioner CAS waiver, `Art. 156`, `Art. 170(1)`, `Art. 174(2),(6)-(7)`),
    aligned identically with `AnnualReturn`. -/
structure PfaExactBreakdown where
  casRat : Rat
  cassPaidRat : Rat
  deductibleCassRat : Rat
  pitRat : Rat
  totalTaxRat : Rat
  netInPocketRat : Rat
deriving DecidableEq, Repr

def evalPfaExactRat (year : Nat) (minimumWageJan1Bani : Nat)
    (floorExempt isPensioner eligibleBonus3Pct : Bool)
    (pfaNetRat : Rat) : PfaExactBreakdown :=
  if pfaNetRat ≤ 0 then
    { casRat := 0, cassPaidRat := 0, deductibleCassRat := 0, pitRat := 0, totalTaxRat := 0, netInPocketRat := 0 }
  else
    let mwR : Rat := (minimumWageJan1Bani : Rat)
    let capR : Rat := ((pfaCassCapMul year * minimumWageJan1Bani : Nat) : Rat)
    -- Art. 150(1): pensioners are exempt from PFA CAS; otherwise 12 / 24 MW step bases
    let cas : Rat :=
      if isPensioner then 0
      else if pfaNetRat < 12 * mwR then 0
      else if pfaNetRat < 24 * mwR then 3 * mwR
      else 6 * mwR
    let cassBaseArt170_1 : Rat := RatUtil.minRat pfaNetRat capR
    let cassBaseEff : Rat :=
      if !floorExempt && cassBaseArt170_1 < 6 * mwR then 6 * mwR else cassBaseArt170_1
    let cassPaid : Rat := cassBaseEff / 10
    -- Art. 118(2)(b): deductible CASS excludes the non-deductible Art. 174(6) 6-MW floor top-up!
    let dedCass : Rat := cassBaseArt170_1 / 10
    let taxable : Rat := RatUtil.clampNonneg (pfaNetRat - cas - dedCass)
    let pitBeforeBonus : Rat := taxable / 10
    -- OUG 8/2026 Art. 8(2)-(5): qualifying individual subtracts the 3% directly from FY 2025 PIT payable
    -- upon timely declaration and payment by 15 April 2026 (effective PIT rate 9.7% = 97/1000).
    let art8Reduction : Rat := if year == oug8BonusFiscalYear && eligibleBonus3Pct then pitBeforeBonus * 3 / 100 else 0
    let pit : Rat := pitBeforeBonus - art8Reduction
    let totTax : Rat := cas + cassPaid + pit
    let netPocket : Rat := pfaNetRat - totTax
    { casRat := cas
      cassPaidRat := cassPaid
      deductibleCassRat := dedCass
      pitRat := pit
      totalTaxRat := totTax
      netInPocketRat := netPocket }

/-- Exact `Art. 174(7)-(8)` PFA 6-MW CASS floor exemption predicate (aligned with `AnnualReturn.isFloorExempt`). -/
def isPfaFloorExempt (minimumWageJan1Bani otherBucketBBani : Nat)
    (hasQualifyingSalaryAtLeast6MinimumWage isPensioner hasArt174_7OtherExemption : Bool) : Bool :=
  hasQualifyingSalaryAtLeast6MinimumWage ||
  isPensioner ||
  hasArt174_7OtherExemption ||
  decide (6 * minimumWageJan1Bani ≤ otherBucketBBani)

/-- Route 4: PFA Real System (`AnnualReturn` + `OUG 8/2026 Art. 8(2)-(5)` FY 2025 3%
    payment-time PIT reduction aligned; `bonusReceivableRat = 0` because Art. 8 relief reduces PIT payable directly). -/
def evalPfaBudget (year : Nat) (minimumWageJan1Bani : Nat)
    (surplusBani otherBucketBBani : Nat)
    (hasQualifyingSalaryAtLeast6MinimumWage isPensioner hasArt174_7OtherExemption eligibleBonus3Pct : Bool) :
    RoutePayoutBreakdown :=
  let surplusR : Rat := (surplusBani : Rat)
  let floorExempt : Bool :=
    isPfaFloorExempt minimumWageJan1Bani otherBucketBBani hasQualifyingSalaryAtLeast6MinimumWage isPensioner hasArt174_7OtherExemption
  let p := evalPfaExactRat year minimumWageJan1Bani floorExempt isPensioner eligibleBonus3Pct surplusR
  { route := .pfa
    eligible := true
    ineligibilityReason := none
    companyBudgetRat := surplusR
    corporateTaxRat := 0
    dividendOrGrossRat := surplusR
    withholdingOrPayrollTaxRat := p.pitRat
    personalCasRat := p.casRat
    personalCassRat := p.cassPaidRat
    retainedReserveRat := 0
    art22SpecialReserveRat := 0
    sponsorshipOutlayRat := 0
    sponsorshipCreditRat := 0
    totalTaxRat := p.totalTaxRat
    bonusReceivableRat := 0
    effectiveNetTaxAfterBonusRat := p.totalTaxRat
    netInPocketRat := p.netInPocketRat
    effectiveTaxRateBps := effectiveRateBps p.totalTaxRat surplusR
    deltaVsBestRat := 0
    straddlesCassThresholdUnderLeiRounding := false
    straddlesArt77FractionalGap := false }

/-- Insert an eligible budget route descending by `netInPocketRat`, preserving tie order
    (`microSrl`, `profitSrl`, `pfa`, `salary`). -/
private def insertRouteDescNet (r : RoutePayoutBreakdown) : List RoutePayoutBreakdown → List RoutePayoutBreakdown
  | [] => [r]
  | x :: xs =>
      if x.netInPocketRat ≤ r.netInPocketRat then r :: x :: xs
      else x :: insertRouteDescNet r xs

/-- Rank eligible budget routes descending by `netInPocketRat` (tie-break order: `microSrl`, `profitSrl`, `pfa`, `salary`). -/
private def rankBudgetRoutes (m p s f : RoutePayoutBreakdown) : List RoutePayoutBreakdown :=
  ([m, p, f, s].filter (·.eligible)).foldr insertRouteDescNet []

/-- Select the highest-net eligible route directly from `rankBudgetRoutes`
    (tie-break order: `microSrl`, `profitSrl`, `pfa`, `salary`). -/
def selectBestBudgetRoute (m p s f : RoutePayoutBreakdown) : PayoutRouteId × Rat :=
  match rankBudgetRoutes m p s f with
  | [] => (.pfa, f.netInPocketRat)
  | best :: _ => (best.route, best.netInPocketRat)

/-- The other `Art. 155(1)(c)-(h)` income of the year the dividend is paid, which `Art. 170(2)` adds to the dividend
    "în anul de realizare a veniturilor". A dividend paid in the fiscal year uses the fiscal year's amount. One paid
    in another year asks for that year's amount, unless the dividend owes no CASS (`investmentCassExempt`). -/
private def evalPaymentYearOtherIncomeBani (taxYear paymentYear fiscalYearOtherBani : Nat)
    (paymentYearOtherBani : Option Nat) (cassExempt : Bool) : Verdict Nat :=
  match paymentYearOtherBani with
  | some bani =>
      if paymentYear == taxYear && bani != fiscalYearOtherBani then
        .blocked (.conflict 170021 174071)
      else .value bani
  | none =>
      if paymentYear == taxYear || cassExempt then .value fiscalYearOtherBani
      else .blocked (.missing [factKeyPaymentYearOtherIncome])

/-- Master Mode 1 entrypoint (`from_company_budget`): compares Micro-SRL, Profit-Tax SRL, Salary,
    and PFA Real System for a fiscal year from 2025 with exact savings, CASS cliff & rounding sensitivity
    analysis, statutory domain guards, and missing-fact blockers. A year before the stored law text is blocked
    with `beforeCoverage`. A fiscal year whose BNR year-end rate is not published is blocked with `pendingAct`
    unless `previousYearEndEurRon4` gives the rate. A dividend paid in another year than the fiscal year asks for
    the other income of that year (`evalPaymentYearOtherIncomeBani`). -/
def evalCompanyPayoutBudget (inp : CompanyPayoutBudgetFacts) : Verdict CompanyPayoutComparison :=
  Core.Verdict.bind (evalPayoutYearCoverage inp.taxYear inp.dividendDistributionYear) fun microCeilingEur =>
  Core.Verdict.bind (evalDividendYearMinimumWageBani (inp.dividendPaymentYear.getD inp.dividendDistributionYear))
    fun dividendMwBani =>
    let y := inp.taxYear
    if y != oug8BonusFiscalYear && (inp.eligibleBonus3Pct || inp.eligiblePersonalBonus) then
      .blocked (.outOfScope scopeIdBonus3PctUnsupportedYear)
    else if RoFiscal.Calculations.Payslip.evalJan1MinimumWageBani y != some inp.minimumWageJan1Bani then
      .blocked (.outOfScope scopeIdInvalidMinimumWage)
    else if inp.workingDaysPerMonth == 0 || 23 < inp.workingDaysPerMonth then
      .blocked (.outOfScope scopeIdInvalidWorkingDays)
    else if inp.reinvestedProfitBani < inp.legalReserveAttributableBani then
      .blocked (.conflict clauseLegalReserveExceedsReinvested clauseLegalReserveExceedsReinvested)
    else if 0 < inp.sponsorshipBani && inp.sponsorshipNgoRegistered.isNone then
      .blocked (.missing [factKeySponsorshipNgoRegistered])
    else if 0 < inp.sponsorshipBani && inp.accountingTurnoverBani.isNone then
      .blocked (.missing [factKeyAccountingTurnover])
    else
      Core.Verdict.bind (evalPreviousYearEndEurRon4 y inp.previousYearEndEurRon4) fun eurRon4 =>
        let microCapBani := eurToBani microCeilingEur eurRon4
        let taxBase := inp.microTaxBaseBani.getD inp.annualRevenueBani
        let capBase := if turnoverCeilingTestFirstYear ≤ y then
          inp.accountingTurnoverBani.getD inp.annualRevenueBani + inp.capAdditionsBani
          else taxBase
        Core.Verdict.bind
          (evalMicroTurnoverTax (microHigherRateTier y eurRon4) taxBase inp.micro2025HasListedCaen
            inp.micro2025QuarterlyRevenuesBani inp.micro2025QuarterlyListedCaen) fun microTaxExact =>
            let surplusBani : Nat :=
              if inp.annualRevenueBani > inp.annualDeductibleExpensesBani then
                inp.annualRevenueBani - inp.annualDeductibleExpensesBani
              else 0
            let turnoverBani : Nat := inp.accountingTurnoverBani.getD inp.annualRevenueBani
            let sponNgoReg : Bool := inp.sponsorshipNgoRegistered.getD false
            Core.Verdict.bind
              (evalPaymentYearOtherIncomeBani y (inp.dividendPaymentYear.getD inp.dividendDistributionYear)
                inp.otherBucketBIncomeBani inp.paymentYearOtherBucketBIncomeBani inp.investmentCassExempt)
              fun dividendYearOtherBani =>
            let (microRaw, microCliff) :=
              evalMicroSrlBudget y inp.dividendDistributionYear inp.minimumWageJan1Bani dividendMwBani microCapBani
                inp.annualRevenueBani inp.annualDeductibleExpensesBani
                dividendYearOtherBani inp.linkedEnterpriseRevenueBani
                microTaxExact inp.eligibleBonus3Pct inp.microUseEmploymentContractInsteadOfMandate inp.salarySliceEligible
                capBase inp.investmentCassExempt inp.primaryJob
            let (profitRaw, profitCliff) :=
              evalProfitSrlBudget y inp.dividendDistributionYear dividendMwBani
                inp.annualRevenueBani inp.annualDeductibleExpensesBani
                dividendYearOtherBani inp.reinvestedProfitBani inp.legalReserveAttributableBani
                inp.sponsorshipBani turnoverBani sponNgoReg inp.eligibleBonus3Pct inp.investmentCassExempt
            let salaryRaw :=
              evalSalaryBudget (primaryJob := inp.primaryJob) y inp.minimumWageJan1Bani inp.workingDaysPerMonth inp.salarySliceEligible
                surplusBani inp.monthlyFringeBenefitsBani inp.mealVouchersMonthlyBani
            let pfaRaw :=
              evalPfaBudget y inp.minimumWageJan1Bani surplusBani inp.otherBucketBIncomeBani
                inp.hasQualifyingSalaryAtLeast6MinimumWage inp.isPensioner inp.hasArt174_7OtherExemption
                inp.eligiblePersonalBonus
            let (bestId, bestNet) := selectBestBudgetRoute microRaw profitRaw salaryRaw pfaRaw
            let attachDelta (r : RoutePayoutBreakdown) : RoutePayoutBreakdown :=
              { r with deltaVsBestRat := r.netInPocketRat - bestNet }
            let activeCliff :=
              if bestId == .microSrl && microCliff.paradoxDetected then microCliff
              else if bestId == .profitSrl && profitCliff.paradoxDetected then profitCliff
              else if microRaw.eligible && microCliff.paradoxDetected then microCliff
              else if profitRaw.eligible && profitCliff.paradoxDetected then profitCliff
              else if bestId == .microSrl && microCliff.straddlesCassThresholdUnderLeiRounding then microCliff
              else if bestId == .profitSrl && profitCliff.straddlesCassThresholdUnderLeiRounding then profitCliff
              else if microRaw.eligible then microCliff
              else profitCliff
            .value {
              taxYear := y
              dividendDistributionYear := inp.dividendDistributionYear
              minimumWageJan1Bani := inp.minimumWageJan1Bani
              availableSurplusBani := surplusBani
              microCapBani := microCapBani
              cumulatedMicroRevenueBani := capBase + inp.linkedEnterpriseRevenueBani
              microSrl := attachDelta microRaw
              profitSrl := attachDelta profitRaw
              salary := attachDelta salaryRaw
              pfa := attachDelta pfaRaw
              bestRoute := bestId
              bestNetRat := bestNet
              savingsVsMicroSrlRat := bestNet - microRaw.netInPocketRat
              savingsVsProfitSrlRat := bestNet - profitRaw.netInPocketRat
              savingsVsSalaryRat := bestNet - salaryRaw.netInPocketRat
              savingsVsPfaRat := bestNet - pfaRaw.netInPocketRat
              microCliffAnalysis := microCliff
              profitSrlCliffAnalysis := profitCliff
              activeCliffAnalysis := activeCliff
            }

/-!
## 7. Exact Reverse Solvers for `target_net_payout` Mode
-/

/-- Helper: minimum of a nonempty list of valid candidate `Rat` budgets, seeded by a guaranteed fallback. -/
private def minFeasibleCand (pred : Rat → Bool) (fallback : Rat) (cands : List Rat) : Rat :=
  cands.foldl (fun best c => if decide (0 ≤ c) && decide (c < best) && pred c then c else best) fallback

/-- Exact single-month reverse salary solver: returns the minimum LAWFUL full-time employer budget
    `B ≥ minLawfulMonthEmployerCost` whose forward `evalSalaryMonth` produces `netTotalRat ≥ monthlyTargetNet`! -/
def solveSalaryMonthForTarget (year : Nat) (isH2 : Bool) (minimumWageJan1Bani : Nat)
    (salarySliceEligible : Bool) (monthlyTargetNet : Rat) (primaryJob : Bool := true) : Rat :=
  let minCost := minLawfulMonthEmployerCost year isH2 minimumWageJan1Bani salarySliceEligible
  if monthlyTargetNet ≤ 0 then minCost
  else
    let mMin := evalSalaryMonth (primaryJob := primaryJob) year isH2 minimumWageJan1Bani 0 salarySliceEligible minCost 0 0
    if monthlyTargetNet ≤ mMin.netTotalRat then minCost
    else
      let monthMw := statutoryMonthMinimumWageBani year isH2 minimumWageJan1Bani
      let mwR : Rat := (monthMw : Rat)
      let fallback : Rat := RatUtil.maxRat minCost (monthlyTargetNet * 409 / 234)
      -- Fast path: strictly above the highest possible Art. 77 net salary, pure 409/234 is globally exact!
      if monthlyTargetNet > (mwR + 200000) * 117 / 200 + mwR / 50 then
        fallback
      else
        let ok (b : Rat) : Bool :=
          decide (minCost ≤ b) &&
          decide (monthlyTargetNet ≤ (evalSalaryMonth (primaryJob := primaryJob) year isH2 minimumWageJan1Bani 0 salarySliceEligible b 0 0).netTotalRat)
        let rec bracketCands (k : Nat) (acc : List Rat) : List Rat :=
          match k with
          | 0 => acc
          | k' + 1 =>
              let bps : Nat := 2000 - 50 * k
              let ded : Rat := mwR * (bps : Rat) / 10000
              let gPosPit : Rat := RatUtil.clampNonneg (monthlyTargetNet - ded / 10) * 200 / 117
              let gLo : Rat := ((monthMw + k' * 5000 : Nat) : Rat)
              let gHi : Rat := ((monthMw + k * 5000 : Nat) : Rat)
              let acc' :=
                if gLo < gPosPit && gPosPit ≤ gHi then
                  (gPosPit * 409 / 400) :: (gHi * 409 / 400) :: acc
                else acc
              bracketCands k' acc'
        minFeasibleCand ok fallback (minCost :: bracketCands 40 [])

/-- Exact annual reverse salary solver over the EXACT SAME 3 lawful schedule families as `evalSalaryBudget`:
    - Family B: H1 at statutory MW (`minH1`), H2 solved for remaining net `(T - 6*netH1) / 6`
    - Family C: H2 at statutory MW (`minH2`), H1 solved for remaining net `(T - 6*netH2) / 6`
    - Family D: uniform monthly budget `b ≥ max(minH1, minH2)` solving `6*netH1(b) + 6*netH2(b) ≥ T`
    Returns `(bH1, bH2)` minimal within the 3 disclosed annual schedule families (note that an 11-month-MW +
    1-month-bonus contract and bonuses on top of a minimum base salary lie outside these 3 families).
    Guaranteed consistent with `evalSalaryBudget`: for EVERY `T > 0` and EVERY `B ≥ 6*bH1 + 6*bH2`
    (including `ceil(6*bH1 + 6*bH2)` in whole bani), `evalSalaryBudget(B).netInPocketRat ≥ T`! -/
def solveAnnualSalaryScheduleForTarget (year : Nat) (minimumWageJan1Bani : Nat)
    (salarySliceEligible : Bool) (targetNet : Rat) (primaryJob : Bool := true) : Rat × Rat :=
  let minH1 := minLawfulMonthEmployerCost year false minimumWageJan1Bani salarySliceEligible
  let minH2 := minLawfulMonthEmployerCost year true minimumWageJan1Bani salarySliceEligible
  let m1Min := evalSalaryMonth (primaryJob := primaryJob) year false minimumWageJan1Bani 0 salarySliceEligible minH1 0 0
  let m2Min := evalSalaryMonth (primaryJob := primaryJob) year true minimumWageJan1Bani 0 salarySliceEligible minH2 0 0
  let minAnnNet := 6 * m1Min.netTotalRat + 6 * m2Min.netTotalRat
  if targetNet ≤ minAnnNet then (minH1, minH2)
  else
    -- Family B: H1 at MW, H2 covers remainder
    let rem2 := RatUtil.clampNonneg (targetNet - 6 * m1Min.netTotalRat)
    let b2B := solveSalaryMonthForTarget (primaryJob := primaryJob) year true minimumWageJan1Bani salarySliceEligible (rem2 / 6)
    let costB := 6 * minH1 + 6 * b2B
    -- Family C: H2 at MW, H1 covers remainder
    let rem1 := RatUtil.clampNonneg (targetNet - 6 * m2Min.netTotalRat)
    let b1C := solveSalaryMonthForTarget (primaryJob := primaryJob) year false minimumWageJan1Bani salarySliceEligible (rem1 / 6)
    let costC := 6 * b1C + 6 * minH2
    let (bestB1, bestB2, bestCost) : Rat × Rat × Rat :=
      if costC < costB then (b1C, minH2, costC) else (minH1, b2B, costB)
    -- Family D: uniform monthly budget b >= max(minH1, minH2)
    let buMin := RatUtil.maxRat minH1 minH2
    let mw1 := statutoryMonthMinimumWageBani year false minimumWageJan1Bani
    let mw2 := statutoryMonthMinimumWageBani year true minimumWageJan1Bani
    let mw1R : Rat := (mw1 : Rat)
    let mw2R : Rat := (mw2 : Rat)
    let okUnif (bu : Rat) : Bool :=
      decide (buMin ≤ bu) &&
      decide (12 * bu < bestCost) &&
      decide (targetNet ≤
        6 * (evalSalaryMonth (primaryJob := primaryJob) year false minimumWageJan1Bani 0 salarySliceEligible bu 0 0).netTotalRat +
        6 * (evalSalaryMonth (primaryJob := primaryJob) year true minimumWageJan1Bani 0 salarySliceEligible bu 0 0).netTotalRat)
    let buHigh : Rat := RatUtil.maxRat buMin (targetNet * 409 / 234 / 12)
    -- Fast path above the Art. 77 deduction zone in both halves
    if targetNet > 12 * ((mw2R + 200000) * 117 / 200 + mw2R / 50) then
      if okUnif buHigh then (buHigh, buHigh) else (bestB1, bestB2)
    else
      let tPair : Rat := targetNet / 6
      let addLin (k1 k2 : Nat) (gLo2 gHi2 : Rat) (acc : List Rat) : List Rat :=
        let d1 : Rat := mw1R * ((2000 - 50 * k1 : Nat) : Rat) / 10000
        let d2 : Rat := mw2R * ((2000 - 50 * k2 : Nat) : Rat) / 10000
        let gLin : Rat := (tPair - (d1 + d2) / 10) * 100 / 117
        if gLo2 < gLin && gLin ≤ gHi2 then (gLin * 409 / 400) :: (gHi2 * 409 / 400) :: acc else acc
      let rec unifCands (k2 : Nat) (acc : List Rat) : List Rat :=
        match k2 with
        | 0 => acc
        | k2' + 1 =>
            let gLo2 : Rat := ((mw2 + k2' * 5000 : Nat) : Rat)
            let gHi2 : Rat := ((mw2 + k2 * 5000 : Nat) : Rat)
            let acc' :=
              if mw1 == mw2 then addLin k2 k2 gLo2 gHi2 acc
              else
                -- mw2 - mw1 = 275 lei = 5.5 brackets => k1 in {min 40 (k2 + 5), min 40 (k2 + 6)}
                let accA := addLin (min 40 (k2 + 5)) k2 gLo2 gHi2 acc
                addLin (min 40 (k2 + 6)) k2 gLo2 gHi2 accA
            unifCands k2' acc'
      let allUnif := buMin :: buHigh :: unifCands 40 []
      let bestBuOpt : Option Rat :=
        allUnif.foldl
          (fun acc bu =>
            if okUnif bu then
              match acc with
              | none => some bu
              | some cur => if bu < cur then some bu else acc
            else acc)
          none
      match bestBuOpt with
      | some bu => (bu, bu)
      | none => (bestB1, bestB2)

/-- Exact reverse PFA solver across all linear statutory segments (`0..6 MW`, `6..12 MW`, `12..24 MW`,
    `24..cap MW`, `cap MW..∞`) with full support for `Art. 150(1)` pensioner CAS exemption AND
    FY 2025 `OUG 8/2026 Art. 8(2)-(5)` 3% payment-time PIT reduction (`pitRate = 97/1000` vs `10/100`)!
    Returns the minimum PFA net profit `P ≥ 0` whose forward `evalPfaExactRat` delivers `netInPocketRat ≥ targetNet`! -/
def solvePfaProfitForTarget (year : Nat) (minimumWageJan1Bani : Nat)
    (floorExempt isPensioner eligibleBonus3Pct : Bool) (targetNet : Rat) : Rat :=
  if targetNet ≤ 0 then 0
  else
    let mwR : Rat := (minimumWageJan1Bani : Rat)
    let capMul : Nat := pfaCassCapMul year
    let capR : Rat := ((capMul * minimumWageJan1Bani : Nat) : Rat)
    let pitRate : Rat := if year == oug8BonusFiscalYear && eligibleBonus3Pct then (97 : Rat) / 1000 else (1 : Rat) / 10
    let keepPit : Rat := 1 - pitRate
    let keepCassAndPit : Rat := ((9 : Rat) / 10) * keepPit
    let keepFloorNoEx : Rat := 1 - ((9 : Rat) / 10) * pitRate
    let ok (p : Rat) : Bool :=
      decide (targetNet ≤ (evalPfaExactRat year minimumWageJan1Bani floorExempt isPensioner eligibleBonus3Pct p).netInPocketRat)
    if isPensioner then
      let pBelow : Rat := targetNet / keepCassAndPit
      let pAbove : Rat := targetNet / keepPit + capR / 10
      let fallback : Rat := RatUtil.maxRat pAbove capR
      minFeasibleCand ok fallback [pBelow, capR, pAbove]
    else
      let p5Raw : Rat := targetNet / keepPit + 6 * mwR + capR / 10
      let fallback : Rat := RatUtil.maxRat p5Raw capR
      let p1 : Rat :=
        if floorExempt then targetNet / keepCassAndPit
        else (targetNet + 6 * mwR / 10) / keepFloorNoEx
      let p2 : Rat := targetNet / keepCassAndPit
      let p3 : Rat := (targetNet + 3 * mwR * keepPit) / keepCassAndPit
      let p4 : Rat := (targetNet + 6 * mwR * keepPit) / keepCassAndPit
      let cands : List Rat := [p1, p2, 6 * mwR, p3, 12 * mwR, p4, 24 * mwR, p5Raw, capR]
      minFeasibleCand ok fallback cands

/-- Exact required upfront microenterprise revenue for a target pre-tax outflow `neededPostMicroTax ≥ 0`
    (upfront tax is paid in full before any FY 2025 `OUG 8/2026 Art. 7` 3% offset receivable):
    - `2026`: unified `1%`
    - `2025` listed CAEN: `3%`
    - `2025` non-listed: assumes single-period / Q1 revenue crossing — `1%` if `priorRevBani + rev1 ≤ 60,000 EUR`
      (`298,446` lei), else `3%` on the whole revenue (conservative upper bound when quarterly revenue timing is
      not supplied; for multi-quarter 2025 crossing or mixed quarterly listed CAEN activity, use `from_company_budget`). -/
def solveMicroRevenueForPreTaxNeed (higherRateTier : Option (Rat × Nat)) (hasListedCaen2025 : Bool)
    (priorRevBani : Nat) (neededPostMicroTax : Rat) : Rat × Rat :=
  let rev1 : Rat := neededPostMicroTax * 100 / 99
  match higherRateTier with
  | none => (rev1, rev1 / 100)
  | some (higherRate, lowerRateCapBani) =>
      if !hasListedCaen2025 && decide ((priorRevBani : Rat) + rev1 ≤ (lowerRateCapBani : Rat)) then
        (rev1, rev1 / 100)
      else
        let revHigher : Rat := neededPostMicroTax / (1 - higherRate)
        (revHigher, revHigher * higherRate)

/-- Insert an eligible target-net route ascending by `companyBudgetRat`, then `totalTaxRat`,
    preserving tie order (`microSrl`, `profitSrl`, `pfa`, `salary`). -/
private def insertRouteAscTargetCost (r : RoutePayoutBreakdown) : List RoutePayoutBreakdown → List RoutePayoutBreakdown
  | [] => [r]
  | x :: xs =>
      if r.companyBudgetRat < x.companyBudgetRat ||
          (r.companyBudgetRat == x.companyBudgetRat && r.totalTaxRat ≤ x.totalTaxRat) then
        r :: x :: xs
      else
        x :: insertRouteAscTargetCost r xs

/-- Rank eligible target-net routes ascending by `companyBudgetRat`, then `totalTaxRat`
    (tie-break order: `microSrl`, `profitSrl`, `pfa`, `salary`). -/
private def rankTargetRoutes (m p s f : RoutePayoutBreakdown) : List RoutePayoutBreakdown :=
  ([m, p, f, s].filter (·.eligible)).foldr insertRouteAscTargetCost []

/-- Select the lowest-cost eligible route for `target_net_payout` directly from `rankTargetRoutes`
    (tie-break: `microSrl`, `profitSrl`, `pfa`, `salary`). -/
def selectLowestCostTargetRoute (m p s f : RoutePayoutBreakdown) : PayoutRouteId × Rat × Rat :=
  match rankTargetRoutes m p s f with
  | [] => (.profitSrl, p.totalTaxRat, p.companyBudgetRat)
  | best :: _ => (best.route, best.totalTaxRat, best.companyBudgetRat)

/-- Master Mode 2 entrypoint (`target_net_payout`): reverse-solves the exact minimum upfront pre-tax
    company profit / revenue / lawful full-time payroll budget and total taxes needed to put `targetNetBani`
    into the founder's personal pocket across Micro-SRL, Profit-Tax SRL, Salary, and PFA. A dividend paid in another
    year than the fiscal year asks for the other income of that year (`evalPaymentYearOtherIncomeBani`). -/
def evalTargetNetPayout (inp : TargetNetPayoutFacts) : Verdict TargetNetPayoutResult :=
  Core.Verdict.bind (evalPayoutYearCoverage inp.taxYear inp.dividendDistributionYear) fun microCeilingEur =>
  Core.Verdict.bind (evalDividendYearMinimumWageBani (inp.dividendPaymentYear.getD inp.dividendDistributionYear))
    fun dividendMwBani =>
    let y := inp.taxYear
    if y != oug8BonusFiscalYear && (inp.eligibleBonus3Pct || inp.eligiblePersonalBonus) then
      .blocked (.outOfScope scopeIdBonus3PctUnsupportedYear)
    else if RoFiscal.Calculations.Payslip.evalJan1MinimumWageBani y != some inp.minimumWageJan1Bani then
      .blocked (.outOfScope scopeIdInvalidMinimumWage)
    else if inp.targetNetBani == 0 then
      .blocked (.outOfScope scopeIdNonPositiveTargetNet)
    else
      Core.Verdict.bind (evalPreviousYearEndEurRon4 y inp.previousYearEndEurRon4) fun eurRon4 =>
      let higherRateTier := microHigherRateTier y eurRon4
      if higherRateTier.isSome && inp.micro2025HasListedCaen.isNone then
        .blocked (.missing [factKeyMicroTransitionalActivityStatus])
      else
        Core.Verdict.bind
          (evalPaymentYearOtherIncomeBani y (inp.dividendPaymentYear.getD inp.dividendDistributionYear)
            inp.otherBucketBIncomeBani inp.paymentYearOtherBucketBIncomeBani inp.investmentCassExempt)
          fun dividendYearOtherBani =>
        let targetR : Rat := (inp.targetNetBani : Rat)
        let expenses : Rat := (inp.annualDeductibleExpensesBani : Rat)
        let otherBR : Rat := (dividendYearOtherBani : Rat)
        let divYear := inp.dividendDistributionYear
        let keep := dividendKeepFactor divYear
        let capBani := eurToBani microCeilingEur eurRon4
        let hasListed2025 : Bool := inp.micro2025HasListedCaen.getD false
        -- 1. Profit-Tax SRL (full upfront 16% CIT -> Dividend WHT -> Bucket B CASS; FY 2025 bonus recorded as receivable)
        let profNetDiv : Rat := if inp.investmentCassExempt then targetR else solveNetDividendForTarget dividendMwBani otherBR targetR
        let profIncCass : Rat := if inp.investmentCassExempt then 0 else bucketBIncrementalCass dividendMwBani otherBR profNetDiv
        let profGrossDiv : Rat := profNetDiv / keep
        let profDivWht : Rat := profGrossDiv - profNetDiv
        let profPreTax : Rat := profGrossDiv * 100 / 84
        let profCit : Rat := profPreTax - profGrossDiv
        let profTotTax : Rat := profCit + profDivWht + profIncCass
        let profBonusRec : Rat := if y == oug8BonusFiscalYear && inp.eligibleBonus3Pct then profCit * 3 / 100 else 0
        let profCliff := analyzeDividendCassCliff divYear dividendMwBani otherBR profGrossDiv inp.investmentCassExempt
        let profitRaw : RoutePayoutBreakdown := {
          route := .profitSrl
          eligible := true
          ineligibilityReason := none
          companyBudgetRat := profPreTax
          corporateTaxRat := profCit
          dividendOrGrossRat := profGrossDiv
          withholdingOrPayrollTaxRat := profDivWht
          personalCasRat := 0
          personalCassRat := profIncCass
          retainedReserveRat := 0
          art22SpecialReserveRat := 0
          sponsorshipOutlayRat := 0
          sponsorshipCreditRat := 0
          totalTaxRat := profTotTax
          bonusReceivableRat := profBonusRec
          effectiveNetTaxAfterBonusRat := profTotTax - profBonusRec
          netInPocketRat := profNetDiv - profIncCass
          effectiveTaxRateBps := effectiveRateBps profTotTax profPreTax
          deltaVsBestRat := 0
          straddlesCassThresholdUnderLeiRounding := profCliff.straddlesCassThresholdUnderLeiRounding
          straddlesArt77FractionalGap := false
        }
        -- 2. Micro-SRL: the tax and cap apply to revenue before operating costs.
        let mandate := computeMicroMandatoryEmployment (primaryJob := inp.primaryJob) y inp.minimumWageJan1Bani inp.microUseEmploymentContractInsteadOfMandate inp.salarySliceEligible
        let remNetForDiv : Rat := RatUtil.clampNonneg (targetR - mandate.ownerNetRat)
        let microNetDiv : Rat :=
          if remNetForDiv ≤ 0 then 0
          else if inp.investmentCassExempt then remNetForDiv else solveNetDividendForTarget dividendMwBani otherBR remNetForDiv
        let microIncCass : Rat := if inp.investmentCassExempt then 0 else bucketBIncrementalCass dividendMwBani otherBR microNetDiv
        let microGrossDiv : Rat := microNetDiv / keep
        let microDivWht : Rat := microGrossDiv - microNetDiv
        let (microReqRev, microCorpTax) :=
          solveMicroRevenueForPreTaxNeed higherRateTier hasListed2025 0 (expenses + mandate.employerCostRat + microGrossDiv)
        let microElig : Bool :=
          decide ((inp.linkedEnterpriseRevenueBani : Rat) + microReqRev ≤ (capBani : Rat))
        let microReason : Option RouteIneligibilityReason :=
          if microElig then none else some .microCapExceeded
        let microWhtAndPay : Rat := microDivWht + mandate.pitRat + mandate.camRat
        let microPersCas : Rat := mandate.casRat
        let microPersCass : Rat := mandate.cassRat + microIncCass
        let microTotTax : Rat := microCorpTax + microWhtAndPay + microPersCas + microPersCass
        let microBonusRec : Rat := if y == oug8BonusFiscalYear && inp.eligibleBonus3Pct then microCorpTax * 3 / 100 else 0
        let microNetDelivered : Rat := mandate.ownerNetRat + microNetDiv - microIncCass
        let microCliff := analyzeDividendCassCliff divYear dividendMwBani otherBR microGrossDiv inp.investmentCassExempt
        let microRaw : RoutePayoutBreakdown := {
          route := .microSrl
          eligible := microElig
          ineligibilityReason := microReason
          companyBudgetRat := microReqRev - expenses
          corporateTaxRat := microCorpTax
          dividendOrGrossRat := microGrossDiv
          withholdingOrPayrollTaxRat := microWhtAndPay
          personalCasRat := microPersCas
          personalCassRat := microPersCass
          retainedReserveRat := 0
          art22SpecialReserveRat := 0
          sponsorshipOutlayRat := 0
          sponsorshipCreditRat := 0
          totalTaxRat := microTotTax
          bonusReceivableRat := microBonusRec
          effectiveNetTaxAfterBonusRat := microTotTax - microBonusRec
          netInPocketRat := microNetDelivered
          effectiveTaxRateBps := effectiveRateBps microTotTax (microReqRev - expenses)
          deltaVsBestRat := 0
          straddlesCassThresholdUnderLeiRounding := microCliff.straddlesCassThresholdUnderLeiRounding
          straddlesArt77FractionalGap := false
        }
        -- 2b. Pure marginal Micro-SRL dividend extraction (assuming mandatory employment already funded by priorMicroRevenueBani)
        let (margMicroRev, margMicroCorp) :=
          solveMicroRevenueForPreTaxNeed higherRateTier hasListed2025 inp.priorMicroRevenueBani (expenses + profGrossDiv)
        let margMicroTotTax : Rat := margMicroCorp + profDivWht + profIncCass
        let margExceedsCap : Bool :=
          decide ((capBani : Rat) < (inp.priorMicroRevenueBani : Rat) + (inp.linkedEnterpriseRevenueBani : Rat) + margMicroRev)
        -- 3. Salary Extraction (exact minimal lawful full-time optimizer within the 3 disclosed annual schedule families!)
        let (bH1, bH2) := solveAnnualSalaryScheduleForTarget (primaryJob := inp.primaryJob) y inp.minimumWageJan1Bani inp.salarySliceEligible targetR
        let salaryRaw := evalSalaryAnnualSchedule (primaryJob := inp.primaryJob) y inp.minimumWageJan1Bani 20 inp.salarySliceEligible bH1 bH2 0 0
        -- 4. PFA Real System (Art. 150(1) pensioner CAS exemption & FY 2025 OUG 8/2026 Art. 8(2)-(5) payment-time 3% PIT relief)
        let floorExempt : Bool :=
          isPfaFloorExempt inp.minimumWageJan1Bani inp.otherBucketBIncomeBani
            inp.hasQualifyingSalaryAtLeast6MinimumWage inp.isPensioner inp.hasArt174_7OtherExemption
        let pfaReqProfit : Rat :=
          solvePfaProfitForTarget y inp.minimumWageJan1Bani floorExempt inp.isPensioner inp.eligiblePersonalBonus targetR
        let pfaBreak := evalPfaExactRat y inp.minimumWageJan1Bani floorExempt inp.isPensioner inp.eligiblePersonalBonus pfaReqProfit
        let pfaRaw : RoutePayoutBreakdown := {
          route := .pfa
          eligible := true
          ineligibilityReason := none
          companyBudgetRat := pfaReqProfit
          corporateTaxRat := 0
          dividendOrGrossRat := pfaReqProfit
          withholdingOrPayrollTaxRat := pfaBreak.pitRat
          personalCasRat := pfaBreak.casRat
          personalCassRat := pfaBreak.cassPaidRat
          retainedReserveRat := 0
          art22SpecialReserveRat := 0
          sponsorshipOutlayRat := 0
          sponsorshipCreditRat := 0
          totalTaxRat := pfaBreak.totalTaxRat
          bonusReceivableRat := 0
          effectiveNetTaxAfterBonusRat := pfaBreak.totalTaxRat
          netInPocketRat := pfaBreak.netInPocketRat
          effectiveTaxRateBps := effectiveRateBps pfaBreak.totalTaxRat pfaReqProfit
          deltaVsBestRat := 0
          straddlesCassThresholdUnderLeiRounding := false
          straddlesArt77FractionalGap := false
        }
        let (lowId, lowTax, lowBudget) := selectLowestCostTargetRoute microRaw profitRaw salaryRaw pfaRaw
        let attachDelta (r : RoutePayoutBreakdown) : RoutePayoutBreakdown :=
          { r with
            requiredRevenueBani := some (inp.annualDeductibleExpensesBani + r.companyBudgetRat.ceil.toNat)
            deltaVsBestRat := r.totalTaxRat - lowTax }
        .value {
          taxYear := y
          dividendDistributionYear := divYear
          minimumWageJan1Bani := inp.minimumWageJan1Bani
          targetNetBani := inp.targetNetBani
          microCapBani := capBani
          microSrl := attachDelta microRaw
          profitSrl := attachDelta profitRaw
          salary := attachDelta salaryRaw
          pfa := attachDelta pfaRaw
          lowestCostRoute := lowId
          lowestTotalTaxRat := lowTax
          lowestCompanyBudgetRat := lowBudget
          marginalMicroGrossDivRat := profGrossDiv
          marginalMicroRequiredRevenueRat := margMicroRev
          marginalMicroCorporateTaxRat := margMicroCorp
          marginalMicroDivWithholdingRat := profDivWht
          marginalMicroIncCassRat := profIncCass
          marginalMicroTotalTaxRat := margMicroTotTax
          marginalMicroEffectiveRateBps := effectiveRateBps margMicroTotTax (margMicroRev - expenses)
          marginalMicroExceedsCap := margExceedsCap
        }

/-!
## 8. Kernel-Verified Provenance, Universal Invariant, Cross-Consistency & Regression Theorems
-/

/-- Helper algebra lemmas on core Lean `Rat` (zero external dependencies). -/
private theorem rat_sub_add_cancel (a b : Rat) : (a - b) + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem rat_add_sub_cancel (a b : Rat) : (a + b) - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_sub_nonneg_of_le {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := Rat.add_le_add_right (c := -b) |>.mpr h
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
  exact h1

private theorem rat_not_lt_of_le {a b : Rat} (h : b ≤ a) : ¬(a < b) :=
  Rat.not_lt.mpr h

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_lt.mpr (Rat.le_trans hca h1) h2)

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_le_of_lt (Rat.le_of_lt h1) h2

private theorem rat_inv10_pos : (0 : Rat) < (10 : Rat)⁻¹ :=
  Rat.inv_pos.mpr (by decide +kernel)

private theorem rat_inv10_nonneg : (0 : Rat) ≤ (10 : Rat)⁻¹ :=
  Rat.le_of_lt rat_inv10_pos

private theorem rat_pos_of_nat_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  have h1 : ((0 : Nat) : Rat) < (n : Rat) := Rat.natCast_lt_natCast.mpr hn
  exact h1

/-- Theorem 1: Exact citation counts (`4 + 6 + 11 + 14 = 35`) and pairwise unique `(art, para)` keys. -/
theorem companyPayout_cites_counts_and_unique :
    companyPayout_cites_T02.length = 4 ∧
    companyPayout_cites_T04.length = 6 ∧
    companyPayout_cites_T05.length = 11 ∧
    companyPayout_cites_T06.length = 14 ∧
    companyPayout_cites.length = 35 ∧
    uniquePayoutCiteKeys (companyPayout_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Theorem 2 (Legislative CI): ALL 35 pinned Fiscal Code nodes across `T02`, `T04`, `T05`, `T06`
    are live and byte-identical (after `normalize_v1`) to the official corpus snapshot. -/
theorem companyPayout_cites_fresh :
    companyPayout_cites_T02.all (verifyPayoutCite RoFiscal.Generated.CF.T02.tree) = true ∧
    companyPayout_cites_T04.all (verifyPayoutCite RoFiscal.Generated.CF.T04.tree) = true ∧
    companyPayout_cites_T05.all (verifyPayoutCite RoFiscal.Generated.CF.T05.tree) = true ∧
    companyPayout_cites_T06.all (verifyPayoutCite RoFiscal.Generated.CF.T06.tree) = true ∧
    companyPayout_cites.all verifyCompanyPayoutCite = true := by
  decide +kernel

/-- Theorem 3 (Negative Control): flipping a single bit (LSB `xor 1`) of ANY of the 35 pinned
    SHA-256 digests immediately fails `verifyCompanyPayoutCite`. -/
theorem companyPayout_cites_catches_mutation :
    companyPayout_cites.all (fun c => !verifyCompanyPayoutCite { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-- The schedules give the values this module held for 2025 and 2026: the ceiling in euro and the year-end
    rates, the two-rate year, the dividend rate, the CASS ceiling, the half-year wages and exempt amounts, and
    the runs of months by meal voucher ceiling. -/
theorem payout_year_values_from_schedules :
    evalPayoutYearCoverage 2025 2025 = .value 250000 ∧
    evalPayoutYearCoverage 2026 2026 = .value 100000 ∧
    evalPreviousYearEndEurRon4 2025 none = .value 49741 ∧
    evalPreviousYearEndEurRon4 2026 none = .value bnrPriorYearEndEurRon4 ∧
    eurToBani 250000 49741 = 124352500 ∧
    eurToBani 100000 bnrPriorYearEndEurRon4 = 50985000 ∧
    microHigherRateTier 2025 49741 = some ((3 : Rat) / 100, 29844600) ∧
    microHigherRateTier 2026 bnrPriorYearEndEurRon4 = none ∧
    (dividendWithholdingRate 2025, dividendWithholdingRate 2026) = ((10 : Rat) / 100, (16 : Rat) / 100) ∧
    (dividendKeepFactor 2025, dividendKeepFactor 2026) = ((90 : Rat) / 100, (84 : Rat) / 100) ∧
    (pfaCassCapMul 2025, pfaCassCapMul 2026) = (60, 72) ∧
    RoFiscal.Calculations.Payslip.evalJan1MinimumWageBani 2025 = some (minimumWageHg1506_2024GrossLei * 100) ∧
    RoFiscal.Calculations.Payslip.evalJan1MinimumWageBani 2026 = some (minimumWageHg1506_2024GrossLei * 100) ∧
    ([false, true].map fun isH2 => statutoryMonthMinimumWageBani 2025 isH2 405000) = [405000, 405000] ∧
    ([false, true].map fun isH2 => statutoryMonthMinimumWageBani 2026 isH2 405000) = [405000, minimumWageH2GrossLei * 100] ∧
    ([false, true].map (nonTaxableSliceAmtBani 2025)) = [oug156_2024NonTaxableSliceBani, oug156_2024NonTaxableSliceBani] ∧
    ([false, true].map (nonTaxableSliceAmtBani 2026)) = [oug89_2025NonTaxableSliceH1Bani, oug89_2025NonTaxableSliceH2Bani] ∧
    ([false, true].map (nonTaxableSliceCapBani 2025)) = [oug156_2024GrossCapBani, oug156_2024GrossCapBani] ∧
    ([false, true].map (nonTaxableSliceCapBani 2026)) = [oug89_2025GrossCapH1Bani, oug89_2025GrossCapH2Bani] ∧
    mealVoucherMonthRuns 2025 =
      [(3, false, mealVoucherCapOmf4679Bani), (3, false, mealVoucherCapOmf484Bani),
       (4, true, mealVoucherCapOmf484Bani), (2, true, mealVoucherCapLaw201Bani)] ∧
    mealVoucherMonthRuns 2026 = [(6, false, mealVoucherCapLaw201Bani), (6, true, mealVoucherCapLaw201Bani)] := by
  decide +kernel

/-- The minimum annual salary budget keeps its 2025 and 2026 amounts and is blocked before coverage. For 2027
    it is the `53,067.75` lei of the `4,325` lei wage of `HG 146/2026`, also when the `4,050` lei wage is given,
    and `53,027.25` lei with the `200` and `100` lei of `OUG 54/2026 Art. 60(1)`. From 2028 no exempt amount
    changes it. A given `1,000` lei does not change the 2025 amount. -/
theorem minLawfulAnnualSalaryBudget_by_year :
    evalMinLawfulAnnualSalaryBudget 2025 none true = .value 4961250 ∧
    evalMinLawfulAnnualSalaryBudget 2026 none true = .value ((10262625 : Rat) / 2) ∧
    evalMinLawfulAnnualSalaryBudget 2024 none true = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMinLawfulAnnualSalaryBudget 2024 (some 405000) true = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMinLawfulAnnualSalaryBudget 2027 none false = .value 5306775 ∧
    evalMinLawfulAnnualSalaryBudget 2027 (some 405000) false = .value 5306775 ∧
    evalMinLawfulAnnualSalaryBudget 2027 none true = .value 5302725 ∧
    evalMinLawfulAnnualSalaryBudget 2028 none true = .value 5306775 ∧
    evalMinLawfulAnnualSalaryBudget 2025 (some 100000) false = evalMinLawfulAnnualSalaryBudget 2025 none false := by
  decide +kernel

/-- A wage the caller gives never replaces a stored one, for every year: the wage schedule holds no day whose
    value waits for an act, so the given wage is never read. -/
theorem minLawfulAnnualSalaryBudget_keeps_the_stored_wage (year : Nat) (givenWageBani : Option Nat)
    (salarySliceEligible : Bool) :
    evalMinLawfulAnnualSalaryBudget year givenWageBani salarySliceEligible =
      evalMinLawfulAnnualSalaryBudget year none salarySliceEligible := by
  have hnot : ∀ stop,
      RoFiscal.Parameters.Payroll.minimumGrossWage.on (ymd year 1 1) ≠ .pendingAct stop := by
    intro stop
    unfold Schedule.on
    simp only [RoFiscal.Parameters.Payroll.minimumGrossWage, Option.any_none, Bool.false_eq_true, ite_false]
    split <;> simp
  unfold evalMinLawfulAnnualSalaryBudget
  rw [evalOr_not_pending _ givenWageBani _ hnot, evalOr_not_pending _ none _ hnot]

/-- A year before 2025 is before coverage, for the fiscal year and for the dividend year. From 2027 the wage of
    `HG 146/2026` holds in both half-years, the exempt amount and its limit are those of `OUG 54/2026 Art. 60(1)`
    for each half of 2027 and there is none in 2028 (`Art. 60(6)`), the single `1%` rate and the `16%` dividend
    rate stay, and the year-end rate of 31 December 2026 is pending: the rate the user gives stands in, and a
    given rate never replaces the published rate of an earlier year. -/
theorem payout_year_values_outside_the_published_years :
    evalPayoutYearCoverage 2024 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalPayoutYearCoverage 2025 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalPayoutYearCoverage 2027 2027 = .value 100000 ∧
    evalPreviousYearEndEurRon4 2027 none = .blocked (.pendingAct "bnrYearEndEurRate" (ymd 2026 12 31)) ∧
    evalPreviousYearEndEurRon4 2027 (some 0) = .blocked (.conflict 52102 52102) ∧
    evalPreviousYearEndEurRon4 2027 (some 51000) = .value 51000 ∧
    evalPreviousYearEndEurRon4 2026 (some 51000) = .value bnrPriorYearEndEurRon4 ∧
    RoFiscal.Calculations.Payslip.evalJan1MinimumWageBani 2027 = some (minimumWageH2GrossLei * 100) ∧
    ([false, true].map fun isH2 => statutoryMonthMinimumWageBani 2027 isH2 432500) = [432500, 432500] ∧
    ([false, true].map (nonTaxableSliceAmtBani 2027)) = [20000, 10000] ∧
    ([false, true].map (nonTaxableSliceCapBani 2027)) = [460000, 480000] ∧
    ([false, true].map (nonTaxableSliceAmtBani 2028)) = [0, 0] ∧
    ([false, true].map (nonTaxableSliceCapBani 2028)) = [0, 0] ∧
    microHigherRateTier 2027 51000 = none ∧
    dividendWithholdingRate 2027 = (16 : Rat) / 100 ∧
    pfaCassCapMul 2027 = 72 ∧
    mealVoucherMonthRuns 2027 = [(6, false, mealVoucherCapOmf1254Bani), (6, true, mealVoucherCapOmf1254Bani)] := by
  decide +kernel

/-- Exact agreement of delegated `bucketBCassBaseRat` / `bucketBCassExact` with `Art153_183_Cass.bandBase`
    and `Art153_183_Cass.annualChargeExactBani` across 2025/2026 (`405000`) and 2027 (`432500`) minimum wages. -/
theorem bucketBCass_agrees_with_art153_183_bandBase :
    (([405000, 432500] : List Nat).all fun mw =>
      ([0, 6 * mw - 1, 6 * mw, 12 * mw - 1, 12 * mw, 24 * mw - 1, 24 * mw, 30 * mw] : List Nat).all fun x =>
        bucketBCassBaseRat mw (x : Rat) == (RoFiscal.Articles.Art153_183_Cass.bandBase (mw : Bani) (x : Bani) : Rat) &&
        bucketBCassExact mw (x : Rat) == RoFiscal.Articles.Art153_183_Cass.annualChargeExactBani (mw : Bani) (x : Bani)) = true := by
  decide +kernel

private theorem bucketBCassExact_eq_bands (mw : Nat) (x : Rat) :
    bucketBCassExact mw x =
      (if x < 6 * (mw : Rat) then 0
       else if x < 12 * (mw : Rat) then 6 * (mw : Rat)
       else if x < 24 * (mw : Rat) then 12 * (mw : Rat)
       else 24 * (mw : Rat)) / 10 := by
  unfold bucketBCassExact bucketBCassBaseRat RoFiscal.Calculations.AnnualReturn.computeBucketBCassBase RoFiscal.Calculations.AnnualReturn.d212CassRate Rate.toRat
  have h6 : ((6 * mw : Nat) : Rat) = 6 * (mw : Rat) := by simp [Rat.natCast_mul]
  have h12 : ((12 * mw : Nat) : Rat) = 12 * (mw : Rat) := by simp [Rat.natCast_mul]
  have h24 : ((24 * mw : Nat) : Rat) = 24 * (mw : Rat) := by simp [Rat.natCast_mul]
  have hRate : ((10 : Nat) : Rat) / ((100 : Nat) : Rat) = (10 : Rat)⁻¹ := by decide +kernel
  rw [h6, h12, h24, hRate, Rat.div_def]
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp

/-- Theorem 5 (Universal): Bucket B CASS is monotone in cumulative income, incremental CASS is always `≥ 0`,
    and incremental CASS is identically `0` once `otherBucketB ≥ 24 × mw`. -/
theorem bucketBIncrementalCass_nonneg_and_zero_at_cap (mw : Nat) (otherB netDiv : Rat)
    (hNet : 0 ≤ netDiv) :
    0 ≤ bucketBIncrementalCass mw otherB netDiv ∧
    (24 * (mw : Rat) ≤ otherB → bucketBIncrementalCass mw otherB netDiv = 0) := by
  have hMwNonNeg : (0 : Rat) ≤ (mw : Rat) := Rat.natCast_nonneg
  have hNonNegDiv : RatUtil.clampNonneg netDiv = netDiv := by
    simp [RatUtil.clampNonneg, hNet]
  have hLe : otherB ≤ otherB + netDiv := by
    have h1 := Rat.add_le_add_left (c := otherB) |>.mpr hNet
    rw [Rat.add_zero] at h1
    exact h1
  have h6 : (0 : Rat) ≤ 6 * (mw : Rat) := Rat.mul_nonneg (by decide +kernel) hMwNonNeg
  have h6_12 : 6 * (mw : Rat) ≤ 12 * (mw : Rat) :=
    Rat.mul_le_mul_of_nonneg_right (a := (6 : Rat)) (b := (12 : Rat)) (by decide +kernel) hMwNonNeg
  have h12_24 : 12 * (mw : Rat) ≤ 24 * (mw : Rat) :=
    Rat.mul_le_mul_of_nonneg_right (a := (12 : Rat)) (b := (24 : Rat)) (by decide +kernel) hMwNonNeg
  have h0_12 : (0 : Rat) ≤ 12 * (mw : Rat) := Rat.le_trans h6 h6_12
  have h0_24 : (0 : Rat) ≤ 24 * (mw : Rat) := Rat.le_trans h0_12 h12_24
  have h6_24 : 6 * (mw : Rat) ≤ 24 * (mw : Rat) := Rat.le_trans h6_12 h12_24
  constructor
  · unfold bucketBIncrementalCass
    rw [hNonNegDiv, bucketBCassExact_eq_bands, bucketBCassExact_eq_bands]
    have hBaseLe :
        (if otherB < 6 * (mw : Rat) then 0
         else if otherB < 12 * (mw : Rat) then 6 * (mw : Rat)
         else if otherB < 24 * (mw : Rat) then 12 * (mw : Rat)
         else 24 * (mw : Rat)) ≤
        (if otherB + netDiv < 6 * (mw : Rat) then 0
         else if otherB + netDiv < 12 * (mw : Rat) then 6 * (mw : Rat)
         else if otherB + netDiv < 24 * (mw : Rat) then 12 * (mw : Rat)
         else 24 * (mw : Rat)) := by
      by_cases h1 : otherB < 6 * (mw : Rat)
      · rw [ite_eq_left h1]
        by_cases k1 : otherB + netDiv < 6 * (mw : Rat)
        · rw [ite_eq_left k1]; exact Rat.le_refl
        · rw [ite_eq_right k1]
          by_cases k2 : otherB + netDiv < 12 * (mw : Rat)
          · rw [ite_eq_left k2]; exact h6
          · rw [ite_eq_right k2]
            by_cases k3 : otherB + netDiv < 24 * (mw : Rat)
            · rw [ite_eq_left k3]; exact h0_12
            · rw [ite_eq_right k3]; exact h0_24
      · rw [ite_eq_right h1]
        have nk1 : ¬(otherB + netDiv < 6 * (mw : Rat)) := fun hk => h1 (rat_lt_of_le_of_lt hLe hk)
        rw [ite_eq_right nk1]
        by_cases h2 : otherB < 12 * (mw : Rat)
        · rw [ite_eq_left h2]
          by_cases k2 : otherB + netDiv < 12 * (mw : Rat)
          · rw [ite_eq_left k2]; exact Rat.le_refl
          · rw [ite_eq_right k2]
            by_cases k3 : otherB + netDiv < 24 * (mw : Rat)
            · rw [ite_eq_left k3]; exact h6_12
            · rw [ite_eq_right k3]; exact h6_24
        · rw [ite_eq_right h2]
          have nk2 : ¬(otherB + netDiv < 12 * (mw : Rat)) := fun hk => h2 (rat_lt_of_le_of_lt hLe hk)
          rw [ite_eq_right nk2]
          by_cases h3 : otherB < 24 * (mw : Rat)
          · rw [ite_eq_left h3]
            by_cases k3 : otherB + netDiv < 24 * (mw : Rat)
            · rw [ite_eq_left k3]; exact Rat.le_refl
            · rw [ite_eq_right k3]; exact h12_24
          · rw [ite_eq_right h3]
            have nk3 : ¬(otherB + netDiv < 24 * (mw : Rat)) := fun hk => h3 (rat_lt_of_le_of_lt hLe hk)
            rw [ite_eq_right nk3]
            exact Rat.le_refl
    have hDivLe :
        (if otherB < 6 * (mw : Rat) then 0
         else if otherB < 12 * (mw : Rat) then 6 * (mw : Rat)
         else if otherB < 24 * (mw : Rat) then 12 * (mw : Rat)
         else 24 * (mw : Rat)) / 10 ≤
        (if otherB + netDiv < 6 * (mw : Rat) then 0
         else if otherB + netDiv < 12 * (mw : Rat) then 6 * (mw : Rat)
         else if otherB + netDiv < 24 * (mw : Rat) then 12 * (mw : Rat)
         else 24 * (mw : Rat)) / 10 := by
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right hBaseLe rat_inv10_nonneg
    exact rat_sub_nonneg_of_le hDivLe
  · intro hCap
    unfold bucketBIncrementalCass
    rw [hNonNegDiv, bucketBCassExact_eq_bands, bucketBCassExact_eq_bands]
    have hCapSum : 24 * (mw : Rat) ≤ otherB + netDiv := Rat.le_trans hCap hLe
    have hNot6 : ¬(otherB < 6 * (mw : Rat)) := rat_not_lt_of_le (Rat.le_trans h6_24 hCap)
    have hNot12 : ¬(otherB < 12 * (mw : Rat)) := rat_not_lt_of_le (Rat.le_trans h12_24 hCap)
    have hNot24 : ¬(otherB < 24 * (mw : Rat)) := rat_not_lt_of_le hCap
    have hNot6S : ¬(otherB + netDiv < 6 * (mw : Rat)) := rat_not_lt_of_le (Rat.le_trans h6_24 hCapSum)
    have hNot12S : ¬(otherB + netDiv < 12 * (mw : Rat)) := rat_not_lt_of_le (Rat.le_trans h12_24 hCapSum)
    have hNot24S : ¬(otherB + netDiv < 24 * (mw : Rat)) := rat_not_lt_of_le hCapSum
    simp [hNot6, hNot12, hNot24, hNot6S, hNot12S, hNot24S, Rat.sub_self]

private theorem bucketBCassExact_of_lt6 (mw : Nat) (x : Rat) (h : x < 6 * (mw : Rat)) :
    bucketBCassExact mw x = 0 := by
  rw [bucketBCassExact_eq_bands, ite_eq_left h]
  decide +kernel

private theorem bucketBCassExact_of_6_12 (mw : Nat) (x : Rat)
    (h1 : 6 * (mw : Rat) ≤ x) (h2 : x < 12 * (mw : Rat)) :
    bucketBCassExact mw x = 6 * (mw : Rat) / 10 := by
  rw [bucketBCassExact_eq_bands, ite_eq_right (rat_not_lt_of_le h1), ite_eq_left h2]

private theorem bucketBCassExact_of_12_24 (mw : Nat) (x : Rat)
    (h1 : 6 * (mw : Rat) ≤ x) (h2 : 12 * (mw : Rat) ≤ x) (h3 : x < 24 * (mw : Rat)) :
    bucketBCassExact mw x = 12 * (mw : Rat) / 10 := by
  rw [bucketBCassExact_eq_bands, ite_eq_right (rat_not_lt_of_le h1), ite_eq_right (rat_not_lt_of_le h2), ite_eq_left h3]

private theorem bucketBCassExact_of_ge24 (mw : Nat) (x : Rat)
    (h1 : 6 * (mw : Rat) ≤ x) (h2 : 12 * (mw : Rat) ≤ x) (h3 : 24 * (mw : Rat) ≤ x) :
    bucketBCassExact mw x = 24 * (mw : Rat) / 10 := by
  rw [bucketBCassExact_eq_bands, ite_eq_right (rat_not_lt_of_le h1), ite_eq_right (rat_not_lt_of_le h2), ite_eq_right (rat_not_lt_of_le h3)]

/-- Theorem 6 (Universal Exactness of `solveNetDividendForTarget`): for ALL `mw > 0`, `otherB`,
    and `T ≥ 0`, the closed-form 4-band fixed-point solver produces a nonnegative net dividend `D*`
    whose forward post-CASS pocket cash equals `T` **EXACTLY**! -/
theorem solveNetDividendForTarget_exact (mw : Nat) (hmw : 0 < mw) (otherB targetNet : Rat)
    (hT : 0 ≤ targetNet) :
    let dStar := solveNetDividendForTarget mw otherB targetNet
    0 ≤ dStar ∧ dividendPocketAfterCass mw otherB dStar = targetNet := by
  have hMwPos : (0 : Rat) < (mw : Rat) := rat_pos_of_nat_pos hmw
  have h0_6 : (0 : Rat) < 6 * (mw : Rat) := Rat.mul_pos (by decide +kernel) hMwPos
  have h6_12 : 6 * (mw : Rat) < 12 * (mw : Rat) :=
    Rat.mul_lt_mul_of_pos_right (a := (6 : Rat)) (b := (12 : Rat)) (by decide +kernel) hMwPos
  have h12_24 : 12 * (mw : Rat) < 24 * (mw : Rat) :=
    Rat.mul_lt_mul_of_pos_right (a := (12 : Rat)) (b := (24 : Rat)) (by decide +kernel) hMwPos
  have h0_12 : (0 : Rat) < 12 * (mw : Rat) := rat_lt_trans h0_6 h6_12
  have h0_24 : (0 : Rat) < 24 * (mw : Rat) := rat_lt_trans h0_12 h12_24
  have h6_24 : 6 * (mw : Rat) < 24 * (mw : Rat) := rat_lt_trans h6_12 h12_24
  have hBaseLe24 : bucketBCassExact mw otherB ≤ 24 * (mw : Rat) / 10 := by
    rw [bucketBCassExact_eq_bands]
    rw [Rat.div_def, Rat.div_def]
    apply Rat.mul_le_mul_of_nonneg_right _ rat_inv10_nonneg
    split
    · exact Rat.le_of_lt h0_24
    · split
      · exact Rat.le_of_lt h6_24
      · split
        · exact Rat.le_of_lt h12_24
        · exact Rat.le_refl
  have hC1_C2 : 6 * (mw : Rat) / 10 < 12 * (mw : Rat) / 10 := by
    rw [Rat.div_def, Rat.div_def]; exact Rat.mul_lt_mul_of_pos_right h6_12 rat_inv10_pos
  have hC2_C3 : 12 * (mw : Rat) / 10 < 24 * (mw : Rat) / 10 := by
    rw [Rat.div_def, Rat.div_def]; exact Rat.mul_lt_mul_of_pos_right h12_24 rat_inv10_pos
  have hNonNegOfAdd : ∀ c : Rat, bucketBCassExact mw otherB ≤ c → 0 ≤ targetNet + (c - bucketBCassExact mw otherB) := by
    intro c hc
    exact Rat.add_nonneg hT (rat_sub_nonneg_of_le hc)
  have hRnn : ∀ x : Rat, 0 ≤ x → RatUtil.clampNonneg x = x := by
    intro x hx
    simp [RatUtil.clampNonneg, hx]
  have hCancel : ∀ (c : Rat),
      (targetNet + (c - bucketBCassExact mw otherB)) - (c - bucketBCassExact mw otherB) = targetNet := by
    intro c
    exact rat_add_sub_cancel targetNet (c - bucketBCassExact mw otherB)
  dsimp only
  unfold solveNetDividendForTarget
  dsimp only
  by_cases hB0 : bucketBCassExact mw otherB ≤ 0 ∧ otherB + (targetNet + (0 - bucketBCassExact mw otherB)) < 6 * (mw : Rat)
  · have hCond0 : (decide (bucketBCassExact mw otherB ≤ 0) &&
        decide (otherB + (targetNet + (0 - bucketBCassExact mw otherB)) < 6 * (mw : Rat))) = true := by
      simp [hB0.1, hB0.2]
    rw [ite_eq_left hCond0]
    have hd0 : 0 ≤ targetNet + (0 - bucketBCassExact mw otherB) := hNonNegOfAdd 0 hB0.1
    refine ⟨hd0, ?_⟩
    unfold dividendPocketAfterCass bucketBIncrementalCass
    rw [hRnn _ hd0, bucketBCassExact_of_lt6 mw _ hB0.2]
    exact hCancel 0
  · have hCond0 : ¬((decide (bucketBCassExact mw otherB ≤ 0) &&
        decide (otherB + (targetNet + (0 - bucketBCassExact mw otherB)) < 6 * (mw : Rat))) = true) := by
      simp [hB0]
    rw [ite_eq_right hCond0]
    have hGe6_base : 6 * (mw : Rat) ≤ otherB + targetNet := by
      by_cases hO6 : otherB < 6 * (mw : Rat)
      · have hBaseZero : bucketBCassExact mw otherB = 0 := bucketBCassExact_of_lt6 mw otherB hO6
        have hNotLt : ¬(otherB + (targetNet + (0 - bucketBCassExact mw otherB)) < 6 * (mw : Rat)) := by
          intro hLt
          exact hB0 ⟨by rw [hBaseZero]; exact Rat.le_refl, hLt⟩
        rw [hBaseZero, Rat.sub_self, Rat.add_zero] at hNotLt
        exact Rat.not_lt.mp hNotLt
      · have hGe6O : 6 * (mw : Rat) ≤ otherB := Rat.not_lt.mp hO6
        have hOLe : otherB ≤ otherB + targetNet := by
          have := Rat.add_le_add_left (c := otherB) |>.mpr hT
          rw [Rat.add_zero] at this; exact this
        exact Rat.le_trans hGe6O hOLe
    by_cases hB1 : bucketBCassExact mw otherB ≤ 6 * (mw : Rat) / 10 ∧
        otherB + (targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 12 * (mw : Rat)
    · have hCond1 : (decide (bucketBCassExact mw otherB ≤ 6 * (mw : Rat) / 10) &&
          decide (otherB + (targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 12 * (mw : Rat))) = true := by
        simp [hB1.1, hB1.2]
      rw [ite_eq_left hCond1]
      have hd1 : 0 ≤ targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB) := hNonNegOfAdd _ hB1.1
      refine ⟨hd1, ?_⟩
      have hGe6 : 6 * (mw : Rat) ≤ otherB + (targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) := by
        have hDiff : 0 ≤ 6 * (mw : Rat) / 10 - bucketBCassExact mw otherB := rat_sub_nonneg_of_le hB1.1
        have hStep : otherB + targetNet ≤ otherB + (targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) := by
          rw [← Rat.add_assoc]
          have := Rat.add_le_add_left (c := otherB + targetNet) |>.mpr hDiff
          rw [Rat.add_zero] at this; exact this
        exact Rat.le_trans hGe6_base hStep
      unfold dividendPocketAfterCass bucketBIncrementalCass
      rw [hRnn _ hd1, bucketBCassExact_of_6_12 mw _ hGe6 hB1.2]
      exact hCancel (6 * (mw : Rat) / 10)
    · have hCond1 : ¬((decide (bucketBCassExact mw otherB ≤ 6 * (mw : Rat) / 10) &&
          decide (otherB + (targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 12 * (mw : Rat))) = true) := by
        simp [hB1]
      rw [ite_eq_right hCond1]
      have hGe12_base : 12 * (mw : Rat) ≤ otherB + (targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) ∨
          12 * (mw : Rat) ≤ otherB := by
        by_cases hO12 : otherB < 12 * (mw : Rat)
        · left
          have hBaseLe6 : bucketBCassExact mw otherB ≤ 6 * (mw : Rat) / 10 := by
            by_cases hO6 : otherB < 6 * (mw : Rat)
            · rw [bucketBCassExact_of_lt6 mw otherB hO6]
              rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.le_of_lt h0_6) rat_inv10_nonneg
            · rw [bucketBCassExact_of_6_12 mw otherB (Rat.not_lt.mp hO6) hO12]
              exact Rat.le_refl
          have hNotLt : ¬(otherB + (targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 12 * (mw : Rat)) := by
            intro hLt; exact hB1 ⟨hBaseLe6, hLt⟩
          exact Rat.not_lt.mp hNotLt
        · right; exact Rat.not_lt.mp hO12
      by_cases hB2 : bucketBCassExact mw otherB ≤ 12 * (mw : Rat) / 10 ∧
          otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 24 * (mw : Rat)
      · have hCond2 : (decide (bucketBCassExact mw otherB ≤ 12 * (mw : Rat) / 10) &&
            decide (otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 24 * (mw : Rat))) = true := by
          simp [hB2.1, hB2.2]
        rw [ite_eq_left hCond2]
        have hd2 : 0 ≤ targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB) := hNonNegOfAdd _ hB2.1
        refine ⟨hd2, ?_⟩
        have hGe12 : 12 * (mw : Rat) ≤ otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) := by
          cases hGe12_base with
          | inl hL =>
              have hStep : (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB) ≤
                  (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB) := by
                rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
                exact Rat.add_le_add_right.mpr (Rat.le_of_lt hC1_C2)
              have hStep2 : otherB + (targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) ≤
                  otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) :=
                Rat.add_le_add_left.mpr (Rat.add_le_add_left.mpr hStep)
              exact Rat.le_trans hL hStep2
          | inr hR =>
              have hStep : otherB ≤ otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) := by
                have := Rat.add_le_add_left (c := otherB) |>.mpr hd2
                rw [Rat.add_zero] at this; exact this
              exact Rat.le_trans hR hStep
        have hGe6 : 6 * (mw : Rat) ≤ otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) :=
          Rat.le_trans (Rat.le_of_lt h6_12) hGe12
        unfold dividendPocketAfterCass bucketBIncrementalCass
        rw [hRnn _ hd2, bucketBCassExact_of_12_24 mw _ hGe6 hGe12 hB2.2]
        exact hCancel (12 * (mw : Rat) / 10)
      · have hCond2 : ¬((decide (bucketBCassExact mw otherB ≤ 12 * (mw : Rat) / 10) &&
            decide (otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 24 * (mw : Rat))) = true) := by
          simp [hB2]
        rw [ite_eq_right hCond2]
        have hd3 : 0 ≤ targetNet + (24 * (mw : Rat) / 10 - bucketBCassExact mw otherB) := hNonNegOfAdd _ hBaseLe24
        refine ⟨hd3, ?_⟩
        have hGe24 : 24 * (mw : Rat) ≤ otherB + (targetNet + (24 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) := by
          by_cases hO24 : otherB < 24 * (mw : Rat)
          · have hBaseLe12 : bucketBCassExact mw otherB ≤ 12 * (mw : Rat) / 10 := by
              by_cases hO6 : otherB < 6 * (mw : Rat)
              · rw [bucketBCassExact_of_lt6 mw otherB hO6]
                rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.le_of_lt h0_12) rat_inv10_nonneg
              · by_cases hO12 : otherB < 12 * (mw : Rat)
                · rw [bucketBCassExact_of_6_12 mw otherB (Rat.not_lt.mp hO6) hO12]
                  exact Rat.le_of_lt hC1_C2
                · rw [bucketBCassExact_of_12_24 mw otherB (Rat.not_lt.mp hO6) (Rat.not_lt.mp hO12) hO24]
                  exact Rat.le_refl
            have hNotLt : ¬(otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 24 * (mw : Rat)) := by
              intro hLt; exact hB2 ⟨hBaseLe12, hLt⟩
            have hGe24_d2 : 24 * (mw : Rat) ≤ otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) :=
              Rat.not_lt.mp hNotLt
            have hStep : (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB) ≤
                (24 * (mw : Rat) / 10 - bucketBCassExact mw otherB) := by
              rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
              exact Rat.add_le_add_right.mpr (Rat.le_of_lt hC2_C3)
            have hStep2 : otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) ≤
                otherB + (targetNet + (24 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) :=
              Rat.add_le_add_left.mpr (Rat.add_le_add_left.mpr hStep)
            exact Rat.le_trans hGe24_d2 hStep2
          · have hGe24O : 24 * (mw : Rat) ≤ otherB := Rat.not_lt.mp hO24
            have hStep : otherB ≤ otherB + (targetNet + (24 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) := by
              have := Rat.add_le_add_left (c := otherB) |>.mpr hd3
              rw [Rat.add_zero] at this; exact this
            exact Rat.le_trans hGe24O hStep
        have hGe12 : 12 * (mw : Rat) ≤ otherB + (targetNet + (24 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) :=
          Rat.le_trans (Rat.le_of_lt h12_24) hGe24
        have hGe6 : 6 * (mw : Rat) ≤ otherB + (targetNet + (24 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) :=
          Rat.le_trans (Rat.le_of_lt h6_12) hGe12
        unfold dividendPocketAfterCass bucketBIncrementalCass
        rw [hRnn _ hd3, bucketBCassExact_of_ge24 mw _ hGe6 hGe12 hGe24]
        exact hCancel (24 * (mw : Rat) / 10)

/-- Theorem 7 (Universal Global Minimality of `solveNetDividendForTarget`): for ANY `mw > 0`,
    `otherB`, `T`, and ANY candidate net dividend `D ≥ 0` delivering `pocket(D) ≥ T`,
    we MUST have `solveNetDividendForTarget mw otherB T ≤ D`! -/
theorem solveNetDividendForTarget_minimal (mw : Nat) (hmw : 0 < mw) (otherB targetNet D : Rat)
    (hD : 0 ≤ D) (hAchieves : targetNet ≤ dividendPocketAfterCass mw otherB D) :
    solveNetDividendForTarget mw otherB targetNet ≤ D := by
  have hMwPos : (0 : Rat) < (mw : Rat) := rat_pos_of_nat_pos hmw
  have h0_6 : (0 : Rat) < 6 * (mw : Rat) := Rat.mul_pos (by decide +kernel) hMwPos
  have h6_12 : 6 * (mw : Rat) < 12 * (mw : Rat) :=
    Rat.mul_lt_mul_of_pos_right (a := (6 : Rat)) (b := (12 : Rat)) (by decide +kernel) hMwPos
  have h12_24 : 12 * (mw : Rat) < 24 * (mw : Rat) :=
    Rat.mul_lt_mul_of_pos_right (a := (12 : Rat)) (b := (24 : Rat)) (by decide +kernel) hMwPos
  have hC0_C1 : (0 : Rat) ≤ 6 * (mw : Rat) / 10 := by
    rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.le_of_lt h0_6) rat_inv10_nonneg
  have hC1_C2 : 6 * (mw : Rat) / 10 ≤ 12 * (mw : Rat) / 10 := by
    rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h6_12) rat_inv10_nonneg
  have hC2_C3 : 12 * (mw : Rat) / 10 ≤ 24 * (mw : Rat) / 10 := by
    rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h12_24) rat_inv10_nonneg
  have hC0_C2 : (0 : Rat) ≤ 12 * (mw : Rat) / 10 := Rat.le_trans hC0_C1 hC1_C2
  have hC0_C3 : (0 : Rat) ≤ 24 * (mw : Rat) / 10 := Rat.le_trans hC0_C2 hC2_C3
  have hC1_C3 : 6 * (mw : Rat) / 10 ≤ 24 * (mw : Rat) / 10 := Rat.le_trans hC1_C2 hC2_C3
  have hRnnD : RatUtil.clampNonneg D = D := by
    simp [RatUtil.clampNonneg, hD]
  have hFromPocket :
      targetNet + (bucketBCassExact mw (otherB + D) - bucketBCassExact mw otherB) ≤ D := by
    unfold dividendPocketAfterCass bucketBIncrementalCass at hAchieves
    rw [hRnnD] at hAchieves
    have h1 := Rat.add_le_add_right (c := bucketBCassExact mw (otherB + D) - bucketBCassExact mw otherB) |>.mpr hAchieves
    rw [rat_sub_add_cancel] at h1
    exact h1
  have hIncNonNeg : 0 ≤ bucketBCassExact mw (otherB + D) - bucketBCassExact mw otherB := by
    have h := (bucketBIncrementalCass_nonneg_and_zero_at_cap mw otherB D hD).1
    unfold bucketBIncrementalCass at h
    rw [hRnnD] at h
    exact h
  have hBaseLeD : bucketBCassExact mw otherB ≤ bucketBCassExact mw (otherB + D) := by
    have h1 := Rat.add_le_add_right (c := bucketBCassExact mw otherB) |>.mpr hIncNonNeg
    rw [Rat.zero_add, rat_sub_add_cancel] at h1
    exact h1
  have hMonoC : ∀ c1 c2 : Rat, c1 ≤ c2 →
      targetNet + (c1 - bucketBCassExact mw otherB) ≤ targetNet + (c2 - bucketBCassExact mw otherB) := by
    intro c1 c2 hc
    apply Rat.add_le_add_left.mpr
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    exact Rat.add_le_add_right.mpr hc
  unfold solveNetDividendForTarget
  dsimp only
  by_cases hD6 : otherB + D < 6 * (mw : Rat)
  · have hCassD : bucketBCassExact mw (otherB + D) = 0 := bucketBCassExact_of_lt6 mw _ hD6
    rw [hCassD] at hFromPocket hBaseLeD
    have hSumLt6 : otherB + (targetNet + (0 - bucketBCassExact mw otherB)) < 6 * (mw : Rat) :=
      rat_lt_of_le_of_lt (Rat.add_le_add_left.mpr hFromPocket) hD6
    have hCond0 : (decide (bucketBCassExact mw otherB ≤ 0) &&
        decide (otherB + (targetNet + (0 - bucketBCassExact mw otherB)) < 6 * (mw : Rat))) = true := by
      simp [hBaseLeD, hSumLt6]
    rw [ite_eq_left hCond0]
    exact hFromPocket
  · by_cases hD12 : otherB + D < 12 * (mw : Rat)
    · have hCassD : bucketBCassExact mw (otherB + D) = 6 * (mw : Rat) / 10 :=
        bucketBCassExact_of_6_12 mw _ (Rat.not_lt.mp hD6) hD12
      rw [hCassD] at hFromPocket hBaseLeD
      split
      · exact Rat.le_trans (hMonoC _ _ hC0_C1) hFromPocket
      · have hSumLt12 : otherB + (targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 12 * (mw : Rat) :=
          rat_lt_of_le_of_lt (Rat.add_le_add_left.mpr hFromPocket) hD12
        have hCond1 : (decide (bucketBCassExact mw otherB ≤ 6 * (mw : Rat) / 10) &&
            decide (otherB + (targetNet + (6 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 12 * (mw : Rat))) = true := by
          simp [hBaseLeD, hSumLt12]
        rw [ite_eq_left hCond1]
        exact hFromPocket
    · by_cases hD24 : otherB + D < 24 * (mw : Rat)
      · have hCassD : bucketBCassExact mw (otherB + D) = 12 * (mw : Rat) / 10 :=
          bucketBCassExact_of_12_24 mw _ (Rat.le_trans (Rat.le_of_lt h6_12) (Rat.not_lt.mp hD12)) (Rat.not_lt.mp hD12) hD24
        rw [hCassD] at hFromPocket hBaseLeD
        split
        · exact Rat.le_trans (hMonoC _ _ hC0_C2) hFromPocket
        · split
          · exact Rat.le_trans (hMonoC _ _ hC1_C2) hFromPocket
          · have hSumLt24 : otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 24 * (mw : Rat) :=
              rat_lt_of_le_of_lt (Rat.add_le_add_left.mpr hFromPocket) hD24
            have hCond2 : (decide (bucketBCassExact mw otherB ≤ 12 * (mw : Rat) / 10) &&
                decide (otherB + (targetNet + (12 * (mw : Rat) / 10 - bucketBCassExact mw otherB)) < 24 * (mw : Rat))) = true := by
              simp [hBaseLeD, hSumLt24]
            rw [ite_eq_left hCond2]
            exact hFromPocket
      · have hCassD : bucketBCassExact mw (otherB + D) = 24 * (mw : Rat) / 10 := by
          rw [bucketBCassExact_eq_bands, ite_eq_right hD6, ite_eq_right hD12, ite_eq_right hD24]
        rw [hCassD] at hFromPocket hBaseLeD
        split
        · exact Rat.le_trans (hMonoC _ _ hC0_C3) hFromPocket
        · split
          · exact Rat.le_trans (hMonoC _ _ hC1_C3) hFromPocket
          · split
            · exact Rat.le_trans (hMonoC _ _ hC2_C3) hFromPocket
            · exact hFromPocket

/-- Theorem 8 (Universal Conservation — Profit-Tax SRL): for EVERY input (both solvent and commitment-deficit),
    Profit-Tax SRL satisfies exact upfront tax decomposition, exact cash conservation
    `netInPocket + totalTax + retainedReserve + sponsorshipOutlay = companyBudget`,
    and exact bonus receivable accounting `effectiveNetTaxAfterBonus + bonusReceivable = totalTax`! -/
theorem universal_profitSrl_conservation (year divYear : Nat)
    (mw rev exp otherB reinv legalAttr spon turnover : Nat)
    (ngoReg bonus : Bool) :
    let r := (evalProfitSrlBudget year divYear mw rev exp otherB reinv legalAttr spon turnover ngoReg bonus).1
    r.corporateTaxRat + r.withholdingOrPayrollTaxRat + r.personalCasRat + r.personalCassRat = r.totalTaxRat ∧
    r.netInPocketRat + r.totalTaxRat + r.retainedReserveRat + r.sponsorshipOutlayRat = r.companyBudgetRat ∧
    r.effectiveNetTaxAfterBonusRat + r.bonusReceivableRat = r.totalTaxRat := by
  dsimp only
  unfold evalProfitSrlBudget
  dsimp only
  generalize (if rev > exp then rev - exp else 0 : Nat) = surp
  generalize (if ngoReg = true then
    RatUtil.minRat (spon : Rat) (RatUtil.minRat ((turnover : Rat) * 75 / 10000)
      (((surp : Rat) - RatUtil.minRat (reinv : Rat) (surp : Rat)) * 16 / 100 * 20 / 100))
    else 0 : Rat) = spCred
  split
  · refine ⟨by rw [Rat.add_zero], ?_, rat_sub_add_cancel _ _⟩
    have hAlg : ∀ (surplusR reinvR citNet sponOutlay divWht incCass : Rat),
        let grossDiv := surplusR - reinvR - citNet - sponOutlay
        let divNet := grossDiv - divWht
        (divNet - incCass) + (citNet + divWht + incCass) + reinvR + sponOutlay = surplusR := by
      intro s ru c sp w ic
      dsimp only
      calc
        ((s - ru - c - sp - w) - ic) + (c + w + ic) + ru + sp
            = (((s - ru - c - sp - w - ic) + ic) + w) + sp + c + ru := by
                simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
        _ = ((s - ru - c - sp - w) + w) + sp + c + ru := by rw [rat_sub_add_cancel]
        _ = ((s - ru - c - sp) + sp) + c + ru := by rw [rat_sub_add_cancel]
        _ = ((s - ru - c) + c) + ru := by rw [rat_sub_add_cancel]
        _ = (s - ru) + ru := by rw [rat_sub_add_cancel]
        _ = s := by rw [rat_sub_add_cancel]
    exact hAlg _ _ _ _ _ _
  · refine ⟨by simp only [Rat.add_zero], ?_, rat_sub_add_cancel _ _⟩
    have hDef : ∀ (s ru c sp : Rat), (s - ru - c - sp) + c + ru + sp = s := by
      intro s ru c sp
      calc
        (s - ru - c - sp) + c + ru + sp
            = (((s - ru - c - sp) + sp) + c) + ru := by
                simp only [Rat.add_comm, Rat.add_left_comm]
        _ = ((s - ru - c) + c) + ru := by rw [rat_sub_add_cancel]
        _ = (s - ru) + ru := by rw [rat_sub_add_cancel]
        _ = s := by rw [rat_sub_add_cancel]
    exact hDef _ _ _ _

/-- Theorem 9 (Universal Conservation — Micro-SRL): for EVERY input (both mandate & CIM, both solvent & deficit),
    Micro-SRL satisfies exact upfront tax decomposition, exact cash conservation `netInPocket + totalTax = companyBudget`,
    and exact bonus receivable accounting `effectiveNetTaxAfterBonus + bonusReceivable = totalTax`! -/
theorem universal_microSrl_conservation (year divYear : Nat)
    (mw dividendMw cap rev exp otherB linked : Nat) (microTax : Rat) (bonus useCim sliceElig : Bool) :
    let r := (evalMicroSrlBudget year divYear mw dividendMw cap rev exp otherB linked microTax bonus useCim sliceElig).1
    r.corporateTaxRat + r.withholdingOrPayrollTaxRat + r.personalCasRat + r.personalCassRat = r.totalTaxRat ∧
    r.netInPocketRat + r.totalTaxRat = r.companyBudgetRat ∧
    r.effectiveNetTaxAfterBonusRat + r.bonusReceivableRat = r.totalTaxRat := by
  dsimp only
  unfold evalMicroSrlBudget
  dsimp only
  generalize (if rev > exp then rev - exp else 0 : Nat) = surp
  have hEmpCons :
      let m := computeMicroMandatoryEmployment year mw useCim sliceElig
      m.ownerNetRat + (m.pitRat + m.camRat + m.casRat + m.cassRat) = m.employerCostRat := by
    have hM : ∀ (g cas cass pit cam : Rat),
        (g - cas - cass - pit) + (pit + cam + cas + cass) = g + cam := by
      intro g cas cass pit cam
      calc
        (g - cas - cass - pit) + (pit + cam + cas + cass)
            = ((((g - cas - cass - pit) + pit) + cass) + cas) + cam := by
                simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
        _ = (((g - cas - cass) + cass) + cas) + cam := by rw [rat_sub_add_cancel]
        _ = ((g - cas) + cas) + cam := by rw [rat_sub_add_cancel]
        _ = g + cam := by rw [rat_sub_add_cancel]
    unfold computeMicroMandatoryEmployment
    split
    · dsimp only [computeMandatoryEmploymentContractAnnual]; exact hM _ _ _ _ _
    · dsimp only [computeMandatoryMandateAnnual]; exact hM _ _ _ _ _
  split
  · refine ⟨rfl, ?_, rat_sub_add_cancel _ _⟩
    have hSolvAlg : ∀ (s empCost mTax oNet pit cam cas cass w ic : Rat),
        oNet + (pit + cam + cas + cass) = empCost →
        let gDiv := s - empCost - mTax
        let dNet := gDiv - w
        (oNet + dNet - ic) + (mTax + (w + pit + cam) + cas + (cass + ic)) = s := by
      intro s empCost mTax oNet pit cam cas cass w ic hMC
      dsimp only
      calc
        (oNet + (s - empCost - mTax - w) - ic) + (mTax + (w + pit + cam) + cas + (cass + ic))
            = (oNet + (pit + cam + cas + cass)) + ((((s - empCost - mTax - w) - ic) + ic) + w) + mTax := by
                simp only [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
        _ = empCost + ((s - empCost - mTax - w) + w) + mTax := by
                rw [hMC, rat_sub_add_cancel]
        _ = ((s - empCost - mTax) + mTax) + empCost := by
                rw [rat_sub_add_cancel]; simp only [Rat.add_comm, Rat.add_left_comm]
        _ = (s - empCost) + empCost := by rw [rat_sub_add_cancel]
        _ = s := by rw [rat_sub_add_cancel]
    exact hSolvAlg _ _ _ _ _ _ _ _ _ _ hEmpCons
  · refine ⟨rfl, ?_, rat_sub_add_cancel _ _⟩
    have hDefAlg : ∀ (s empCost mTax oNet pit cam cas cass : Rat),
        oNet + (pit + cam + cas + cass) = empCost →
        (oNet + (s - empCost - mTax)) + (mTax + (pit + cam) + cas + cass) = s := by
      intro s empCost mTax oNet pit cam cas cass hMC
      calc
        (oNet + (s - empCost - mTax)) + (mTax + (pit + cam) + cas + cass)
            = (oNet + (pit + cam + cas + cass)) + ((s - empCost - mTax) + mTax) := by
                simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
        _ = (s - empCost) + empCost := by
                rw [hMC, rat_sub_add_cancel, Rat.add_comm]
        _ = s := by rw [rat_sub_add_cancel]
    exact hDefAlg _ _ _ _ _ _ _ _ hEmpCons

/-- Theorem 10 (Universal Conservation — PFA Real System): for EVERY input (pensioner & non-pensioner,
    with or without FY 2025 Art. 8 3% bonus), PFA satisfies exact tax decomposition, exact cash conservation
    `netInPocket + totalTax = companyBudget`, and exact bonus receivable accounting! -/
theorem universal_pfa_conservation (year : Nat) (mw surplus otherB : Nat)
    (hasSal6 isPens otherEx bonus : Bool) :
    let r := evalPfaBudget year mw surplus otherB hasSal6 isPens otherEx bonus
    r.corporateTaxRat + r.withholdingOrPayrollTaxRat + r.personalCasRat + r.personalCassRat = r.totalTaxRat ∧
    r.netInPocketRat + r.totalTaxRat = r.companyBudgetRat ∧
    r.effectiveNetTaxAfterBonusRat + r.bonusReceivableRat = r.totalTaxRat := by
  dsimp only
  unfold evalPfaBudget evalPfaExactRat
  dsimp only
  split
  · next hLe =>
    have hZero : (surplus : Rat) = 0 := Rat.le_antisymm hLe Rat.natCast_nonneg
    rw [hZero]
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · refine ⟨?_, rat_sub_add_cancel _ _, Rat.add_zero _⟩
    simp only [Rat.zero_add, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]

/-- Helper: extract `.value` check into a decidable `Bool`. -/
private def checkBudgetValue (inp : CompanyPayoutBudgetFacts) (p : CompanyPayoutComparison → Bool) : Bool :=
  match evalCompanyPayoutBudget inp with
  | .value res => p res
  | _ => false

/-- Helper: extract `.value` check for target-net payout into a decidable `Bool`. -/
private def checkTargetValue (inp : TargetNetPayoutFacts) (p : TargetNetPayoutResult → Bool) : Bool :=
  match evalTargetNetPayout inp with
  | .value res => p res
  | _ => false

/-- Whether the answer asks only for the other income of the payment year. -/
private def asksPaymentYearOtherIncome {α : Type} (v : Verdict α) : Bool :=
  match v with
  | .blocked (.missing [key]) => key == factKeyPaymentYearOtherIncome
  | _ => false

/-- Helper: round a nonnegative `Rat` up to the smallest integer `Nat ≥ q`. -/
private def ceilRatNat (q : Rat) : Nat :=
  if q ≤ 0 then 0 else q.ceil.toNat

/-- Helper: construct a clean baseline 2026 forward input for theorems. -/
private def mkCleanBudget (rev exp : Nat) : CompanyPayoutBudgetFacts := {
  taxYear := 2026
  dividendDistributionYear := 2026
  annualRevenueBani := rev
  annualDeductibleExpensesBani := exp
  minimumWageJan1Bani := 405000
  otherBucketBIncomeBani := 0
  hasQualifyingSalaryAtLeast6MinimumWage := false
  isPensioner := false
  hasArt174_7OtherExemption := false
  linkedEnterpriseRevenueBani := 0
  eligibleBonus3Pct := false
  micro2025HasListedCaen := none
  micro2025QuarterlyRevenuesBani := none
  micro2025QuarterlyListedCaen := none
  microUseEmploymentContractInsteadOfMandate := false
  salarySliceEligible := true
  workingDaysPerMonth := 20
  monthlyFringeBenefitsBani := 0
  mealVouchersMonthlyBani := 0
  reinvestedProfitBani := 0
  legalReserveAttributableBani := 0
  sponsorshipBani := 0
  accountingTurnoverBani := none
  sponsorshipNgoRegistered := none
}

/-- Helper: construct a clean baseline 2026 target-net input for theorems. -/
private def mkCleanTarget (targetBani otherBBani : Nat) : TargetNetPayoutFacts := {
  taxYear := 2026
  dividendDistributionYear := 2026
  targetNetBani := targetBani
  minimumWageJan1Bani := 405000
  otherBucketBIncomeBani := otherBBani
  hasQualifyingSalaryAtLeast6MinimumWage := false
  isPensioner := false
  hasArt174_7OtherExemption := false
  linkedEnterpriseRevenueBani := 0
  priorMicroRevenueBani := 0
  eligibleBonus3Pct := false
  micro2025HasListedCaen := none
  microUseEmploymentContractInsteadOfMandate := false
  salarySliceEligible := true
}

/-- Theorem 12 (Flagship 2026 400k Revenue / 40k Expenses Scenario + All-4-Route Conservation):
    Verifies exact figures across all 4 routes, exact conservation for Salary (including optimal H1 MW + H2 surplus
    schedule netting `207,220.50` lei vs naive uniform `205,965.77` lei!), and proves PFA (`275,886` lei)
    beats Micro-SRL (`275,556.525` lei), Profit-Tax SRL (`244,296` lei), and Salary (`207,220.50` lei). -/
theorem flagship_2026_400k_comparison_and_conservation :
    checkBudgetValue (mkCleanBudget 40000000 4000000) (fun res =>
      (res.bestRoute == .pfa) &&
      (res.pfa.netInPocketRat == 27588600) &&
      (res.pfa.totalTaxRat == 8411400) &&
      (res.pfa.effectiveTaxRateBps == 2337) &&
      res.microSrl.eligible &&
      (res.microSrl.netInPocketRat == (55111305 : Rat) / 2) &&
      (res.microSrl.totalTaxRat == (16888695 : Rat) / 2) &&
      (res.microSrl.effectiveTaxRateBps == 2346) &&
      (res.profitSrl.netInPocketRat == 24429600) &&
      (res.profitSrl.totalTaxRat == 11570400) &&
      (res.profitSrl.effectiveTaxRateBps == 3214) &&
      res.salary.eligible &&
      (res.salary.netInPocketRat + res.salary.totalTaxRat + res.salary.retainedReserveRat == 36000000) &&
      (res.salary.netInPocketRat == (8475377400 : Rat) / 409) &&
      (res.savingsVsMicroSrlRat == (65895 : Rat) / 2) &&
      (res.savingsVsProfitSrlRat == 3159000)) = true := by
  decide +kernel

/-- Theorem 13 (Dividend CASS Cliff Paradox + B6 / V03 / V04 All-3-Readings WHT Rounding Sensitivity):
    - 2025 `28,000` lei & 2026 `30,000` lei: genuine 6-MW cliff paradox (`straddles = false`, `paradox = true`).
    - Exact 2026 below-cliff integer-ban caps match `Dividend.lean`: `28,928.57`, `57,857.14`, `115,714.28`.
    - B6 (`34,439` lei revenue -> `28,928.76` lei gross dividend in 2026): exact WHT gives `24,300.1584` net
      (`2,430` CASS) while whole-leu rounded WHT (`4,629` lei) gives `24,299.76` net (`0` CASS) ->
      `straddlesCassThresholdUnderLeiRounding = true` and `paradoxDetected = false`!
    - V04 (half-leu tie `10,005` lei gross in 2025, `1,000.50` WHT, `otherB ∈ {15295, 15295.01, 39595, 88195}`):
      exact (`24,299.50`) & half-up (`24,299`) stay below `24,300` while `Art. 66` half-down (`24,300`) crosses ->
      `straddlesCassThresholdUnderLeiRounding = true`!
    - V03 (proposed lower gross verified on ALL 3 readings):
      - `2025`, `otherB = 5` lei, `gross = 27,000` lei: proposes `26,993.99` (not straddling `26,994.44`!),
        staying strictly below `24,300` under exact, half-up, AND half-down WHT!
      - `2026`, `otherB = 7` lei, `gross = 28,940` lei: proposes `28,919.99` (not straddling `28,920.23`!),
        staying strictly below `24,300` under all 3 WHT readings! -/
theorem dividend_cliff_paradox_2025_28k_and_2026_30k :
    let c2025 := analyzeDividendCassCliff 2025 405000 0 2800000
    let c2026 := analyzeDividendCassCliff 2026 405000 0 3000000
    let cNoParadox := analyzeDividendCassCliff 2026 405000 0 3500000
    let cRoundingEdge := analyzeDividendCassCliff 2026 405000 0 2892876
    let cTie6 := analyzeDividendCassCliff 2025 405000 1529500 1000500
    let cTie6b := analyzeDividendCassCliff 2025 405000 1529501 1000500
    let cTie12 := analyzeDividendCassCliff 2025 405000 3959500 1000500
    let cTie24 := analyzeDividendCassCliff 2025 405000 8819500 1000500
    let cV03_25 := analyzeDividendCassCliff 2025 405000 500 2700000
    let cV03_26 := analyzeDividendCassCliff 2026 405000 700 2894000
    c2025.paradoxDetected = true ∧
    c2025.straddlesCassThresholdUnderLeiRounding = false ∧
    c2025.crossedCliffMinimumWageMultiple = 6 ∧
    c2025.optimalBelowCliffGrossBani = 2699999 ∧
    c2025.pocketGainBelowCliffRat = (1529991 : Rat) / 10 ∧
    c2026.paradoxDetected = true ∧
    c2026.straddlesCassThresholdUnderLeiRounding = false ∧
    c2026.crossedCliffMinimumWageMultiple = 6 ∧
    c2026.optimalBelowCliffGrossBani = 2892857 ∧
    c2026.pocketGainBelowCliffRat = (3824997 : Rat) / 25 ∧
    cNoParadox.paradoxDetected = false ∧
    cRoundingEdge.straddlesCassThresholdUnderLeiRounding = true ∧
    cRoundingEdge.paradoxDetected = false ∧
    cRoundingEdge.roundedWithholdingNetDividendRat = 2429976 ∧
    cRoundingEdge.roundedWithholdingIncCassRat = 0 ∧
    cTie6.straddlesCassThresholdUnderLeiRounding = true ∧
    cTie6b.straddlesCassThresholdUnderLeiRounding = true ∧
    cTie12.straddlesCassThresholdUnderLeiRounding = true ∧
    cTie24.straddlesCassThresholdUnderLeiRounding = true ∧
    cV03_25.paradoxDetected = true ∧
    cV03_25.optimalBelowCliffGrossBani = 2699399 ∧
    dividendStraddlesAll3Readings 2025 405000 500 (cV03_25.optimalBelowCliffGrossBani : Rat) = false ∧
    cV03_26.paradoxDetected = true ∧
    cV03_26.optimalBelowCliffGrossBani = 2891999 ∧
    dividendStraddlesAll3Readings 2026 405000 700 (cV03_26.optimalBelowCliffGrossBani : Rat) = false ∧
    maxGrossBaniStrictlyBelowThreshold 2026 0 2430000 = 2892857 ∧
    maxGrossBaniStrictlyBelowThreshold 2026 0 4860000 = 5785714 ∧
    maxGrossBaniStrictlyBelowThreshold 2026 0 9720000 = 11571428 := by
  decide +kernel

/-- Helper for kernel verification of forward-reverse salary consistency (`evalSalaryBudget(ceil(reverse(T))).net ≥ T`). -/
private def checkSalaryFwdRev (yr : Nat) (t : Nat) : Bool :=
  let (b1, b2) := solveAnnualSalaryScheduleForTarget yr 405000 true (t : Rat)
  let totBudget := 6 * b1 + 6 * b2
  let fwd := evalSalaryBudget yr 405000 20 true (ceilRatNat totBudget) 0 0
  fwd.eligible &&
  decide ((t : Rat) ≤ fwd.netInPocketRat) &&
  (fwd.netInPocketRat + fwd.totalTaxRat + fwd.retainedReserveRat == fwd.companyBudgetRat)

/-- Theorem 14 (Target-Net Reverse Solver Soundness + B5 / V01 Exact Reverse PFA & 3-Schedule Minimality):
    - Certifies 2026 `100,000` lei target net across all 4 routes with exact conservation.
    - Certifies exact minimality within the 3 disclosed annual schedule families at `T = 31,646.25` in 2026
      (`51,313.125` lei = `10262625/2` bani) and `T = 12,000` in both 2025 (`49,612.50` lei) and 2026 (`51,313.125` lei).
    - Proves V01 exact FY 2025 `OUG 8/2026 Art. 8(2)-(5)` reverse PFA targets (`100k` -> `121942900000/8127` bani,
      `200k` -> `24388580000/903` bani, `15,780` -> `18210000000/9127` bani)!
    - Proves across ALL critical audit counterexamples (`12k, 29.5k, 30k, 30.5k, 30896.99..30897.01,
      31.5k, 31646.25, 32k, 33k, 37.5k, 38.5k, 39.5k, 40.5k, 100k`) in BOTH 2025 and 2026 that
      `evalSalaryBudget(ceil(reverse(T))).netInPocketRat ≥ T` with ZERO shortfalls! -/
theorem target_net_payout_100k_2026_soundness :
    let criticalTargets : List Nat :=
      [1200000, 2950000, 3000000, 3050000, 3089699, 3089700, 3089701,
       3150000, 3164625, 3200000, 3300000, 3750000, 3850000, 3950000, 4050000, 10000000]
    let (b26Min1, b26Min2) := solveAnnualSalaryScheduleForTarget 2026 405000 true 3164625
    let (b26Low1, b26Low2) := solveAnnualSalaryScheduleForTarget 2026 405000 true 1200000
    let (b25Low1, b25Low2) := solveAnnualSalaryScheduleForTarget 2025 405000 true 1200000
    6 * b26Min1 + 6 * b26Min2 = (10262625 : Rat) / 2 ∧
    6 * b26Low1 + 6 * b26Low2 = (10262625 : Rat) / 2 ∧
    6 * b25Low1 + 6 * b25Low2 = 4961250 ∧
    solvePfaProfitForTarget 2025 405000 false false true 10000000 = (121942900000 : Rat) / 8127 ∧
    solvePfaProfitForTarget 2025 405000 false false true 20000000 = (24388580000 : Rat) / 903 ∧
    solvePfaProfitForTarget 2025 405000 false false true 1578000 = (18210000000 : Rat) / 9127 ∧
    criticalTargets.all (checkSalaryFwdRev 2026) = true ∧
    criticalTargets.all (checkSalaryFwdRev 2025) = true ∧
    checkTargetValue (mkCleanTarget 10000000 0) (fun res =>
      (res.profitSrl.netInPocketRat == 10000000) &&
      (res.microSrl.netInPocketRat == 10000000) &&
      (res.salary.netInPocketRat == 10000000) &&
      (res.pfa.netInPocketRat == 10000000) &&
      (res.profitSrl.netInPocketRat + res.profitSrl.totalTaxRat == res.profitSrl.companyBudgetRat) &&
      (res.microSrl.netInPocketRat + res.microSrl.totalTaxRat == res.microSrl.companyBudgetRat) &&
      (res.salary.netInPocketRat + res.salary.totalTaxRat + res.salary.retainedReserveRat == res.salary.companyBudgetRat) &&
      (res.pfa.netInPocketRat + res.pfa.totalTaxRat == res.pfa.companyBudgetRat) &&
      (dividendPocketAfterCass 405000 0 (res.profitSrl.dividendOrGrossRat * dividendKeepFactor 2026) == 10000000) &&
      ((evalPfaExactRat 2026 405000 false false false res.pfa.companyBudgetRat).netInPocketRat == 10000000) &&
      res.microSrl.eligible &&
      (res.lowestCostRoute == .microSrl) &&
      (res.profitSrl.personalCassRat == 972000) &&
      (res.microSrl.personalCassRat == 502500 + 486000)) = true := by
  decide +kernel

/-- Feed each route's required billing back into the forward budget at the same operating cost. -/
theorem target_with_operating_costs_covers_payout :
    checkTargetValue { mkCleanTarget 10000000 0 with annualDeductibleExpensesBani := 3000000 }
      (fun r =>
        let covers (route : CompanyPayoutComparison → RoutePayoutBreakdown) (reverse : RoutePayoutBreakdown) :=
          checkBudgetValue (mkCleanBudget (reverse.requiredRevenueBani.getD 0) 3000000)
            fun b => (route b).eligible && decide (10000000 ≤ (route b).netInPocketRat)
        covers (·.microSrl) r.microSrl && covers (·.profitSrl) r.profitSrl &&
        covers (·.salary) r.salary && covers (·.pfa) r.pfa) = true := by
  decide +kernel

/-- Theorem 20 (Kernel Sweep — 2026 Slice & Art. 77 Transition Zone, `20,000..44,500` lei in 500-lei steps):
    Zero shortfalls across all 50 grid points (`evalSalaryBudget(ceil(reverse(T))).net ≥ T`). -/
theorem salary_forward_reverse_sweep_2026_transition :
    ((List.range 25).map (fun i => (40 + i) * 50000)).all (checkSalaryFwdRev 2026) = true ∧
    ((List.range 25).map (fun i => (65 + i) * 50000)).all (checkSalaryFwdRev 2026) = true := by
  decide +kernel

/-- Theorem 21 (Kernel Sweep — 2026 Above-Deduction Zone, `45,000..100,000` lei in 500-lei steps):
    Zero shortfalls across all 111 grid points (`20,000..100,000` 161-point sweep complete for 2026!). -/
theorem salary_forward_reverse_sweep_2026_upper :
    ((List.range 56).map (fun i => (90 + i) * 50000)).all (checkSalaryFwdRev 2026) = true ∧
    ((List.range 55).map (fun i => (146 + i) * 50000)).all (checkSalaryFwdRev 2026) = true := by
  decide +kernel

/-- Theorem 22 (Kernel Sweep — 2025 Full `20,000..100,000` lei in 500-lei steps, 161 points):
    Zero shortfalls across all 161 grid points for FY 2025! -/
theorem salary_forward_reverse_sweep_2025_full :
    ((List.range 50).map (fun i => (40 + i) * 50000)).all (checkSalaryFwdRev 2025) = true ∧
    ((List.range 56).map (fun i => (90 + i) * 50000)).all (checkSalaryFwdRev 2025) = true ∧
    ((List.range 55).map (fun i => (146 + i) * 50000)).all (checkSalaryFwdRev 2025) = true := by
  decide +kernel

/-- Theorem 15 (Target-Net CASS Cliff Jump & Band Spillover Verification + Lawful Salary Floor):
    Verifies exact fixed-point band jumps at `24,299.99` (0 MW), `24,300.00` (6 MW jump!),
    `46,200.00` (spills from 6 MW over 48,600 into 12 MW!), `48,600.00` (12 MW), and `97,200.00` (24 MW),
    plus exact 0 incremental CASS when `otherBucketBIncomeBani = 97,200` lei, AND lawful full-time
    minimum-wage net floor (`31,646.25` lei) for targets below `31,646.25` lei! -/
theorem target_net_payout_cass_cliff_jumps_24300_48600_97200 :
    let run (t otherB : Nat) : Option (Rat × Rat × Rat) :=
      match evalTargetNetPayout (mkCleanTarget t otherB) with
      | .value r => some (r.profitSrl.personalCassRat, r.profitSrl.netInPocketRat, r.salary.netInPocketRat)
      | _ => none
    -- 24,299.99 lei -> 0 CASS; +1 ban to 24,300.00 lei -> jumps to 2,430 lei CASS; lawful MW salary nets 31,646.25!
    run 2429999 0 = some (0, 2429999, 3164625) ∧
    run 2430000 0 = some (243000, 2430000, 3164625) ∧
    -- 46,200.00 lei -> 46,200 + 2,430 = 48,630 >= 48,600 -> spills into 12 MW (4,860 lei CASS)!
    run 4620000 0 = some (486000, 4620000, 4620000) ∧
    run 4860000 0 = some (486000, 4860000, 4860000) ∧
    run 9720000 0 = some (972000, 9720000, 9720000) ∧
    -- Already at 24 MW from rents -> 0 incremental CASS on dividends!
    run 5000000 9720000 = some (0, 5000000, 5000000) := by
  decide +kernel

/-- Theorem 16 (Micro Caps 2026/2025, Linked Tipping, B3 / V02 Quarterly Art. 51(4^1)-(4^3) & Listed CAEN, & CIM vs Mandate):
    - 2026 EUR 100k = `509,850.00` lei & linked-enterprise 1-ban tipping point.
    - 2025 EUR 250k = `1,243,525.00` lei & EUR 60k = `298,446.00` lei exact boundaries.
    - B3 / V02:
      - ANAF Brasov Ex. 2 (`65k / 75k / 80k / 100k`) -> **`5,200`** lei!
      - ANAF Brasov Ex. 3 (`60k / 70k / 85k / 70k` with listed CAEN in Q2-Q3 only) -> **`5,950`** lei (`595,000` bani)!
      - Even `100k * 4` -> **`8,000`** lei; `[150k, 150k, 0, 0]` -> **`6,000`** lei; `[29844600, 0, 0, 1]` -> **`29844603/100`** bani!
      - Listed CAEN 5821 (`100k`) -> **`3,000`** lei (and reverse 100k target -> `12115315000/873` bani)!
      - Missing 2025 CAEN status -> `.blocked (.missing [factKeyMicroTransitionalActivityStatus])`.
      - Missing 2025 quarterly split above EUR 60k -> `.blocked (.missing [factKeyMicroTransitionalQuarterlySplit])`.
      - Quarterly sum mismatch -> `.blocked (.conflict clauseMicroTransitionalQuarterlySumMismatch ...)`.
    - Opus MINOR-3: switching Micro-SRL from mandate to MW CIM nets `+2,250` lei + `67.50` lei saved cost! -/
theorem micro_cap_2026_100k_eur_and_2025_250k_eur_and_linked :
    let mk25 (rev : Nat) (listed : Option Bool) (qs : Option (Nat × Nat × Nat × Nat)) : CompanyPayoutBudgetFacts :=
      { mkCleanBudget rev 0 with
        taxYear := 2025, dividendDistributionYear := 2025,
        micro2025HasListedCaen := listed, micro2025QuarterlyRevenuesBani := qs }
    let check26 (rev linked : Nat) (expElig : Bool) (expReason : Option RouteIneligibilityReason) (expTax : Rat) : Bool :=
      checkBudgetValue { mkCleanBudget rev 0 with linkedEnterpriseRevenueBani := linked } fun r =>
        (r.microSrl.eligible == expElig) && (r.microSrl.ineligibilityReason == expReason) && (r.microSrl.corporateTaxRat == expTax)
    let check25 (rev : Nat) (listed : Option Bool) (qs : Option (Nat × Nat × Nat × Nat))
        (expElig : Bool) (expReason : Option RouteIneligibilityReason) (expTax : Rat) : Bool :=
      checkBudgetValue (mk25 rev listed qs) fun r =>
        (r.microSrl.eligible == expElig) && (r.microSrl.ineligibilityReason == expReason) && (r.microSrl.corporateTaxRat == expTax)
    let inpBrasovEx3 : CompanyPayoutBudgetFacts := {
      mk25 28500000 none (some (6000000, 7000000, 8500000, 7000000)) with
      micro2025QuarterlyListedCaen := some (false, true, true, false)
    }
    let target25Listed := evalTargetNetPayout {
      mkCleanTarget 10000000 44 with
      taxYear := 2025, dividendDistributionYear := 2025, micro2025HasListedCaen := some true
    }
    check26 50985000 0 true none 509850 = true ∧
    check26 50985001 0 false (some .microCapExceeded) ((50985001 : Rat) / 100) = true ∧
    check26 25492500 25492500 true none 254925 = true ∧
    check26 25492500 25492501 false (some .microCapExceeded) 254925 = true ∧
    check25 29844600 (some false) none true none 298446 = true ∧
    check25 32000000 (some false) (some (6500000, 7500000, 8000000, 10000000)) true none 520000 = true ∧
    checkBudgetValue inpBrasovEx3 (fun r => r.microSrl.eligible && r.microSrl.corporateTaxRat == 595000) = true ∧
    check25 40000000 (some false) (some (10000000, 10000000, 10000000, 10000000)) true none 800000 = true ∧
    check25 30000000 (some false) (some (15000000, 15000000, 0, 0)) true none 600000 = true ∧
    check25 29844601 (some false) (some (29844600, 0, 0, 1)) true none ((29844603 : Rat) / 100) = true ∧
    check25 10000000 (some true) none true none 300000 = true ∧
    check25 124352500 (some true) none true none 3730575 = true ∧
    check25 124352501 (some true) none false (some .microCapExceeded) ((124352501 : Rat) * 3 / 100) = true ∧
    evalCompanyPayoutBudget (mk25 10000000 none none) = .blocked (.missing [factKeyMicroTransitionalActivityStatus]) ∧
    evalCompanyPayoutBudget (mk25 40000000 (some false) none) = .blocked (.missing [factKeyMicroTransitionalQuarterlySplit]) ∧
    evalCompanyPayoutBudget (mk25 40000000 (some false) (some (10000000, 10000000, 10000000, 0))) =
      .blocked (.conflict clauseMicroTransitionalQuarterlySumMismatch clauseMicroTransitionalQuarterlySumMismatch) ∧
    (match target25Listed with | .value r => r.microSrl.companyBudgetRat == (12115315000 : Rat) / 873 | _ => false) = true ∧
    checkBudgetValue { mkCleanBudget 40000000 4000000 with microUseEmploymentContractInsteadOfMandate := true } (fun r =>
      r.microSrl.eligible && decide ((55111305 : Rat) / 2 < r.microSrl.netInPocketRat)) = true := by
  decide +kernel

/-- Theorem 17 (B1, V01, V05, V06 — Profit-Tax SRL Art. 22/25(4)(i) & FY 2025 OUG 8/2026 Arts. 7 & 8):
    - FY 2025 `1,000,000` rev / `400,000` exp / `100,000` reinv / `20,000` registered sponsorship + 3% bonus:
      upfront CIT = **`72,500`** lei, gross dividend = **`407,500`** lei, `bonusReceivableRat = 2,175` lei
      (`OUG 8/2026 Art. 7` subsequent offset), while PFA applies `OUG 8/2026 Art. 8(2)-(5)` directly at payment
      time (`bonusReceivableRat = 0`, `pfa.netInPocketRat = 497,914.20` lei = Row 407!).
    - V01 Row 1845 (`FY2025`, `96,500` surplus, `otherBucketB = 24,300`, `eligibleBonus3Pct = true`):
      PFA PIT payable = `7,245.90` lei, PFA net = `67,454.10` lei > Micro `67,258.35` lei -> `bestRoute = .pfa`!
    - FY 2026 `eligibleBonus3Pct = true` returns `.blocked (.outOfScope 70001)` in BOTH budget & target modes!
    - V05: `sponsorshipBani > 0` with `accountingTurnoverBani = none` blocks with `.missing [factKeyAccountingTurnover]`!
    - V06: `reinvestedProfitBani > surplus` marks Profit-Tax SRL ineligible (`.insufficientSurplusForCommitments`)
      without truncating `retainedReserveRat`, and `legalReserveAttributableBani > reinvestedProfitBani` blocks
      with `.conflict 2205 2205`! -/
theorem profit_srl_art22_reinvested_sponsorship_and_3pct_bonus :
    let inp25Combined : CompanyPayoutBudgetFacts := {
      mkCleanBudget 100000000 40000000 with
      taxYear := 2025, dividendDistributionYear := 2025,
      eligibleBonus3Pct := true, eligiblePersonalBonus := true, micro2025HasListedCaen := some false,
      micro2025QuarterlyRevenuesBani := some (25000000, 25000000, 25000000, 25000000),
      reinvestedProfitBani := 10000000, sponsorshipBani := 2000000,
      accountingTurnoverBani := some 100000000, sponsorshipNgoRegistered := some true
    }
    let inpRow1845 : CompanyPayoutBudgetFacts := {
      mkCleanBudget 9650000 0 with
      taxYear := 2025, dividendDistributionYear := 2025,
      otherBucketBIncomeBani := 2430000,
      eligibleBonus3Pct := true, eligiblePersonalBonus := true, micro2025HasListedCaen := some false
    }
    let inpUnregNgo : CompanyPayoutBudgetFacts := {
      mkCleanBudget 10000000 9000000 with
      sponsorshipBani := 50000, accountingTurnoverBani := some 10000000, sponsorshipNgoRegistered := some false
    }
    let inpMissingNgo : CompanyPayoutBudgetFacts := {
      mkCleanBudget 10000000 9000000 with
      sponsorshipBani := 50000, sponsorshipNgoRegistered := none
    }
    let inpMissingTurnover : CompanyPayoutBudgetFacts := {
      mkCleanBudget 10000000 8000000 with
      sponsorshipBani := 50000, accountingTurnoverBani := none, sponsorshipNgoRegistered := some true
    }
    let inpTurnoverCap : CompanyPayoutBudgetFacts := {
      mkCleanBudget 10000000 8000000 with
      sponsorshipBani := 50000, accountingTurnoverBani := some 4000000, sponsorshipNgoRegistered := some true
    }
    let inpDeficitCommit : CompanyPayoutBudgetFacts := {
      mkCleanBudget 1000000 0 with
      reinvestedProfitBani := 900000, sponsorshipBani := 300000,
      accountingTurnoverBani := some 1000000, sponsorshipNgoRegistered := some true
    }
    let inpReinvExceedsSurplus : CompanyPayoutBudgetFacts := {
      mkCleanBudget 1000000 0 with
      reinvestedProfitBani := 1000001
    }
    let inpLegalExceedsReinv : CompanyPayoutBudgetFacts := {
      mkCleanBudget 1000000 0 with
      reinvestedProfitBani := 400000, legalReserveAttributableBani := 400001
    }
    let inpLegalSplit : CompanyPayoutBudgetFacts := {
      mkCleanBudget 10000000 0 with
      reinvestedProfitBani := 1000000, legalReserveAttributableBani := 50000
    }
    checkBudgetValue inp25Combined (fun res =>
      (res.profitSrl.retainedReserveRat == 10000000) &&
      (res.profitSrl.art22SpecialReserveRat == 10000000) &&
      (res.profitSrl.sponsorshipCreditRat == 750000) &&
      (res.profitSrl.sponsorshipOutlayRat == 2000000) &&
      (res.profitSrl.corporateTaxRat == 7250000) &&
      (res.profitSrl.dividendOrGrossRat == 40750000) &&
      (res.profitSrl.bonusReceivableRat == 217500) &&
      (res.profitSrl.netInPocketRat + res.profitSrl.totalTaxRat + res.profitSrl.retainedReserveRat + res.profitSrl.sponsorshipOutlayRat == 60000000) &&
      (res.pfa.bonusReceivableRat == 0) &&
      (res.pfa.netInPocketRat == 49791420)) = true ∧
    checkBudgetValue inpRow1845 (fun res =>
      (res.pfa.withholdingOrPayrollTaxRat == 724590) &&
      (res.pfa.netInPocketRat == 6745410) &&
      (res.pfa.bonusReceivableRat == 0) &&
      (res.microSrl.netInPocketRat == 6725835) &&
      (res.bestRoute == .pfa)) = true ∧
    evalCompanyPayoutBudget { mkCleanBudget 10000000 0 with eligibleBonus3Pct := true } =
      .blocked (.outOfScope 70001) ∧
    evalTargetNetPayout { mkCleanTarget 10000000 0 with eligibleBonus3Pct := true } =
      .blocked (.outOfScope 70001) ∧
    checkBudgetValue inpUnregNgo (fun r => r.profitSrl.sponsorshipCreditRat == 0 && r.profitSrl.corporateTaxRat == 160000) = true ∧
    evalCompanyPayoutBudget inpMissingNgo = .blocked (.missing [factKeySponsorshipNgoRegistered]) ∧
    evalCompanyPayoutBudget inpMissingTurnover = .blocked (.missing [factKeyAccountingTurnover]) ∧
    checkBudgetValue inpTurnoverCap (fun r => r.profitSrl.sponsorshipCreditRat == 30000 && r.profitSrl.corporateTaxRat == 290000) = true ∧
    checkBudgetValue inpDeficitCommit (fun r => !r.profitSrl.eligible && r.profitSrl.ineligibilityReason == some .insufficientSurplusForCommitments) = true ∧
    checkBudgetValue inpReinvExceedsSurplus (fun r =>
      !r.profitSrl.eligible &&
      r.profitSrl.ineligibilityReason == some .insufficientSurplusForCommitments &&
      r.profitSrl.retainedReserveRat == 1000001) = true ∧
    evalCompanyPayoutBudget inpLegalExceedsReinv =
      .blocked (.conflict clauseLegalReserveExceedsReinvested clauseLegalReserveExceedsReinvested) ∧
    checkBudgetValue inpLegalSplit (fun r => r.profitSrl.art22SpecialReserveRat == 950000 && r.profitSrl.retainedReserveRat == 1000000) = true := by
  decide +kernel

/-- Theorem 18 (Salary Art. 76(4^1) Fringe, U5 2025 3-Period Meal Vouchers, U4 Slice, B4 Floor, U10 Gap & V07 Monotonicity):
    - On `240,000` lei annual payroll budget, adding `Art. 76(4^1)` non-meal fringe + meal vouchers strictly
      increases net in pocket while conserving `netInPocket + totalTax + retainedReserve = 240,000` lei.
    - B4 / BUG-2: `49,080` lei annual surplus -> `salary.eligible = false` (`.insufficientSurplusForFullTimeMinimumWage`)!
    - U4: at `4,141.125` lei (`828225/2` bani), `salarySliceEligible = true` preserves the 300-lei slice
      (`cas = 93,750`), while `salarySliceEligible = false` charges full MW CAS (`cas = 101,250`)!
    - U5: 2025 meal voucher caps use exact 3 periods (`40.04` Jan–Mar, `40.18` Apr–Oct, `45.00` Nov–Dec) × `workingDays`!
    - U10: `405,001` bani flags `inArt77FractionalGap = true`, while whole-leu `405,000` & `405,100` flag `false`!
    - V07 (monthly monotonicity with meal vouchers): rows 1089, 1123, 1536 (`186005409/400` bani, `100` lei vouchers)
      deliver `274,500` bani net (never drops to `54859617/200`!), and row 1559 (`197252909/400` bani in H2 2026)
      delivers `291,000` bani net! -/
theorem salary_fringe_33pct_and_meal_vouchers_conservation :
    let base := evalSalaryBudget 2026 405000 20 true 24000000 0 0
    let opt := evalSalaryBudget 2026 405000 20 true 24000000 500000 90000
    let low2025 := evalSalaryBudget 2025 405000 20 true 4908000 0 0
    let low2026 := evalSalaryBudget 2026 405000 20 true 4908000 0 0
    let mSliceOk := evalSalaryMonth 2025 false 405000 0 true ((828225 : Rat) / 2) 0 0
    let mSliceNo := evalSalaryMonth 2025 false 405000 0 false ((828225 : Rat) / 2) 0 0
    let m25JanMar := evalSalaryMonth 2025 false 405000 (mealVoucherMonthlyCapBani mealVoucherCapOmf4679Bani 22) true 906088 0 99000
    let m25NovDec := evalSalaryMonth 2025 true  405000 (mealVoucherMonthlyCapBani mealVoucherCapLaw201Bani 22) true 917000 0 99000
    let m26Feb20 := evalSalaryMonth 2026 false 405000 (mealVoucherMonthlyCapBani mealVoucherCapLaw201Bani 20) true 908000 0 99000
    let mV07_1089 := evalSalaryMonth 2025 false 405000 76342 true ((186005409 : Rat) / 400) 0 10000
    let mV07_1123 := evalSalaryMonth 2025 true  405000 76342 true ((186005409 : Rat) / 400) 0 10000
    let mV07_1536 := evalSalaryMonth 2026 false 405000 76342 true ((186005409 : Rat) / 400) 0 10000
    let mV07_1559 := evalSalaryMonth 2026 true  405000 76342 true ((197252909 : Rat) / 400) 0 10000
    -- V07 limited-voucher monotonicity & annual ranking witness (Astra V3 rows 2483-2484 & 50,224.50 lei):
    let mV07_pLo := evalSalaryMonth 2025 false 405000 80080 true ((836875 : Rat) / 2) 0 70000
    let mV07_pHi := evalSalaryMonth 2025 false 405000 80080 true ((837075 : Rat) / 2) 0 70000
    let mV07_noSlice := evalSalaryMonth 2025 false 405000 80080 false ((838243 : Rat) / 2) 0 70000
    let inpV07Rank (b : Nat) : CompanyPayoutBudgetFacts := {
      mkCleanBudget b 0 with
      taxYear := 2025, dividendDistributionYear := 2025,
      micro2025HasListedCaen := some false,
      mealVouchersMonthlyBani := 70000, reinvestedProfitBani := 553200,
      accountingTurnoverBani := some b, sponsorshipNgoRegistered := some true
    }
    base.eligible = true ∧
    opt.eligible = true ∧
    base.netInPocketRat + base.totalTaxRat + base.retainedReserveRat = 24000000 ∧
    opt.netInPocketRat + opt.totalTaxRat + opt.retainedReserveRat = 24000000 ∧
    base.netInPocketRat < opt.netInPocketRat ∧
    opt.effectiveTaxRateBps < base.effectiveTaxRateBps ∧
    low2025.eligible = false ∧
    low2025.ineligibilityReason = some .insufficientSurplusForFullTimeMinimumWage ∧
    low2026.eligible = false ∧
    low2026.ineligibilityReason = some .insufficientSurplusForFullTimeMinimumWage ∧
    mSliceOk.casRat = 93750 ∧
    mSliceNo.casRat = 101250 ∧
    m25JanMar.mealVouchersRat = 88088 ∧
    m25NovDec.mealVouchersRat = 99000 ∧
    m26Feb20.mealVouchersRat = 90000 ∧
    mV07_1089.netTotalRat = 274500 ∧
    mV07_1123.netTotalRat = 274500 ∧
    mV07_1536.netTotalRat = 274500 ∧
    mV07_1559.netTotalRat = 291000 ∧
    mV07_pLo.netTotalRat = (522645 : Rat) / 2 ∧
    mV07_pHi.netTotalRat = (522645 : Rat) / 2 ∧
    mV07_pHi.unspentReserveRat = 100 ∧
    mV07_noSlice.netTotalRat = (497745 : Rat) / 2 ∧
    mV07_noSlice.straddlesArt77FractionalGap = false ∧
    checkBudgetValue (inpV07Rank 5021250) (fun r => r.salary.netInPocketRat == 3135870 && r.bestRoute == .salary) = true ∧
    checkBudgetValue (inpV07Rank 5022450) (fun r => r.salary.netInPocketRat == 3135870 && r.salary.retainedReserveRat == 1200 && r.bestRoute == .salary) = true ∧
    inArt77FractionalGap 405000 405001 = true ∧
    inArt77FractionalGap 405000 405000 = false ∧
    inArt77FractionalGap 405000 405100 = false := by
  decide +kernel

/-- Theorem 19 (Domain Guards, Blockers, Loss/Deficit, U3 PFA Pensioner/Exemptions, U7 Cross-Year Dividends & U8 Marginal Headroom):
    - Blocks a fiscal year before the stored law text (`2024`) with `beforeCoverage`, and fiscal year `2027`
      with `pendingAct` until the BNR rate of 31 December 2026 is published or given. With a given rate `2027`
      computes at the `100,000 EUR` ceiling. A given rate does not change the published `2026` ceiling.
    - Rejects a non-statutory Jan 1 MW (`0`, `432,500` in 2026 **U9**, `4,050` in 2027),
      `targetNetBani = 0`, and invalid `workingDaysPerMonth` (`0`, `24`).
    - Handles `expenses > revenue` cleanly (`Micro-SRL` & `Salary` ineligible; `Profit-SRL` & `PFA` `0`).
    - **U3**: pensioner (`isPensioner = true`) has `CAS = 0` (`Art. 150(1)`) AND waives the 6-MW CASS floor (`Art. 174(7)(c)`);
      `hasArt174_7OtherExemption = true` waives the 6-MW CASS floor on `10,000` lei PFA profit (`CASS = 1,000`).
    - **U7**: 2025 profit distributed in 2026 applies `16%` WHT (`13,440` on `84,000` gross); 2026 interim
      from modified FY 2025 applies `10%` WHT (`8,400` on `84,000` gross).
    - **U8**: `400,000` target net with `60,000` prior micro revenue flips `marginalMicroExceedsCap = true`! -/
theorem guard_and_block_theorems :
    let baseBudget := mkCleanBudget 10000000 0
    let baseTarget := mkCleanTarget 5000000 0
    evalCompanyPayoutBudget { baseBudget with taxYear := 2024 } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalCompanyPayoutBudget { baseBudget with taxYear := 2027 } = .blocked (.outOfScope scopeIdInvalidMinimumWage) ∧
    evalCompanyPayoutBudget { baseBudget with taxYear := 2027, dividendDistributionYear := 2027, minimumWageJan1Bani := 432500 } =
      .blocked (.pendingAct "bnrYearEndEurRate" (ymd 2026 12 31)) ∧
    checkBudgetValue { baseBudget with taxYear := 2027, dividendDistributionYear := 2027, minimumWageJan1Bani := 432500,
                                       previousYearEndEurRon4 := some 51000 } (fun res =>
      (res.taxYear == 2027) && (res.microCapBani == 51000000) && res.microSrl.eligible &&
      (res.microSrl.corporateTaxRat == 100000)) = true ∧
    checkBudgetValue { baseBudget with previousYearEndEurRon4 := some 51000 } (fun res =>
      res.microCapBani == 50985000) = true ∧
    evalTargetNetPayout { baseTarget with taxYear := 2027, dividendDistributionYear := 2027, minimumWageJan1Bani := 432500 } =
      .blocked (.pendingAct "bnrYearEndEurRate" (ymd 2026 12 31)) ∧
    checkTargetValue { baseTarget with taxYear := 2027, dividendDistributionYear := 2027, minimumWageJan1Bani := 432500,
                                       previousYearEndEurRon4 := some 51000 } (fun res =>
      res.microCapBani == 51000000) = true ∧
    evalCompanyPayoutBudget { baseBudget with minimumWageJan1Bani := 0 } = .blocked (.outOfScope scopeIdInvalidMinimumWage) ∧
    evalCompanyPayoutBudget { baseBudget with minimumWageJan1Bani := 432500 } = .blocked (.outOfScope scopeIdInvalidMinimumWage) ∧
    evalCompanyPayoutBudget { baseBudget with workingDaysPerMonth := 0 } = .blocked (.outOfScope scopeIdInvalidWorkingDays) ∧
    evalCompanyPayoutBudget { baseBudget with workingDaysPerMonth := 24 } = .blocked (.outOfScope scopeIdInvalidWorkingDays) ∧
    evalTargetNetPayout { baseTarget with taxYear := 2024 } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalTargetNetPayout { baseTarget with minimumWageJan1Bani := 0 } = .blocked (.outOfScope scopeIdInvalidMinimumWage) ∧
    evalTargetNetPayout { baseTarget with minimumWageJan1Bani := 432500 } = .blocked (.outOfScope scopeIdInvalidMinimumWage) ∧
    evalTargetNetPayout { baseTarget with targetNetBani := 0 } = .blocked (.outOfScope scopeIdNonPositiveTargetNet) ∧
    checkBudgetValue { baseBudget with annualDeductibleExpensesBani := 15000000 } (fun res =>
      (res.availableSurplusBani == 0) &&
      !res.microSrl.eligible &&
      (res.microSrl.ineligibilityReason == some .insufficientSurplusForMandatoryMandate) &&
      !res.salary.eligible &&
      (res.salary.ineligibilityReason == some .insufficientSurplusForFullTimeMinimumWage) &&
      (res.profitSrl.netInPocketRat == 0) &&
      (res.pfa.netInPocketRat == 0)) = true ∧
    -- U3: Pensioner CAS = 0 & floor exempt; Art. 174(7) other exemption on 10k profit -> 1,000 CASS
    checkBudgetValue { mkCleanBudget 20000000 0 with isPensioner := true } (fun res =>
      (res.pfa.personalCasRat == 0) && (res.pfa.personalCassRat == 2000000)) = true ∧
    checkBudgetValue { mkCleanBudget 1000000 0 with hasArt174_7OtherExemption := true } (fun res =>
      (res.pfa.personalCassRat == 100000)) = true ∧
    -- U7: Cross-year dividend distribution WHT (2025 profit distributed in 2026 -> 16%; 2026 interim FY2025 -> 10%)
    checkBudgetValue { mkCleanBudget 10000000 0 with
        taxYear := 2025, dividendDistributionYear := 2026, micro2025HasListedCaen := some false
        paymentYearOtherBucketBIncomeBani := some 0 } (fun res =>
      (res.profitSrl.withholdingOrPayrollTaxRat == 1344000)) = true ∧
    checkBudgetValue { mkCleanBudget 10000000 0 with dividendDistributionYear := 2025, paymentYearOtherBucketBIncomeBani := some 0 } (fun res =>
      (res.profitSrl.withholdingOrPayrollTaxRat == 840000)) = true ∧
    -- U8: Marginal micro headroom includes priorMicroRevenueBani (60k + 492.7k > 509.85k -> exceeds cap!)
    checkTargetValue { mkCleanTarget 40000000 0 with priorMicroRevenueBani := 6000000 } (fun res =>
      res.marginalMicroExceedsCap) = true := by
  decide +kernel

/-- The CASS thresholds of a dividend use the wage of 1 January of the year the dividend is paid
    (`Art. 135^1(3)`, `Art. 170(4) lit. d)`), not the wage of the fiscal year that earned the profit, and the
    withholding rate stays the one of the rate year (`Legea 141/2025 Art. VII(2)`).
    A 2025 profit on `250,000` lei of revenue leaves `210,000` lei of dividends after the `16%` profit tax.
    Distributed and paid in 2027 it is withheld at `16%`. As a 2025 interim distribution paid in 2027 it keeps
    `10%` (`21,000` lei) and passes the 24-wage threshold of the 2027 wage (`24 × 4,325 = 103,800` lei), so it
    owes `10,380` lei of CASS and nets `178,620` lei. Paid in 2025 it owes the `9,720` lei of the `4,050` lei
    wage and nets `179,280` lei. The reverse solver uses the same two years. -/
theorem dividend_cass_follows_the_wage_of_the_payment_year :
    let profit2025 : CompanyPayoutBudgetFacts :=
      { mkCleanBudget 25000000 0 with
          taxYear := 2025, micro2025HasListedCaen := some false, paymentYearOtherBucketBIncomeBani := some 0 }
    let target2025 : TargetNetPayoutFacts :=
      { mkCleanTarget 15000000 0 with
          taxYear := 2025, micro2025HasListedCaen := some false, paymentYearOtherBucketBIncomeBani := some 0 }
    evalDividendYearMinimumWageBani 2025 = .value 405000 ∧
    evalDividendYearMinimumWageBani 2026 = .value 405000 ∧
    evalDividendYearMinimumWageBani 2027 = .value 432500 ∧
    checkBudgetValue { profit2025 with dividendDistributionYear := 2025, dividendPaymentYear := some 2027 } (fun res =>
      (res.profitSrl.withholdingOrPayrollTaxRat == 2100000) &&
      (res.profitSrl.personalCassRat == 1038000) &&
      (res.profitSrl.netInPocketRat == 17862000) &&
      (res.profitSrlCliffAnalysis.crossedCliffThresholdBani == 10380000) &&
      (res.microCliffAnalysis.crossedCliffThresholdBani == 10380000)) = true ∧
    checkBudgetValue { profit2025 with dividendDistributionYear := 2025 } (fun res =>
      (res.profitSrl.withholdingOrPayrollTaxRat == 2100000) &&
      (res.profitSrl.personalCassRat == 972000) &&
      (res.profitSrl.netInPocketRat == 17928000)) = true ∧
    checkBudgetValue { profit2025 with dividendDistributionYear := 2027 } (fun res =>
      (res.profitSrl.withholdingOrPayrollTaxRat == 3360000) &&
      (res.profitSrl.personalCassRat == 1038000)) = true ∧
    checkTargetValue { target2025 with dividendDistributionYear := 2025, dividendPaymentYear := some 2027 } (fun res =>
      res.profitSrl.personalCassRat == 1038000) = true ∧
    checkTargetValue { target2025 with dividendDistributionYear := 2025 } (fun res =>
      res.profitSrl.personalCassRat == 972000) = true := by
  decide +kernel

/-- The other income of the year the dividend is paid sets the dividend CASS (`Art. 170(2)`), and the other income
    of the fiscal year decides the PFA floor (`Art. 174(7)(b)`). A 2025 profit of `10,000` lei paid as a 2025
    dividend in 2027, with no other income in 2025 and `25,000` lei in 2027, owes `2,595` lei of dividend CASS: the
    `7,560` lei of net dividend bring the 2027 total to `32,560` lei, above six 2027 wages (`25,950` lei). The PFA of
    2025 keeps its floor of `2,430` lei. The same `25,000` lei given for both years waive the floor, and the PFA owes
    `1,000` lei. A net target of `5,000` lei paid in 2027 on top of the same income owes `2,595` lei of CASS. The
    income of 2027 is asked while it is unknown, in both modes, since `25,000` lei of it would add `2,595` lei of
    CASS where none would be owed on no income. A dividend exempt from CASS (`investmentCassExempt`) does not ask it. -/
theorem other_income_of_each_year_sets_its_own_cass :
    let profit2025 : CompanyPayoutBudgetFacts :=
      { mkCleanBudget 1000000 0 with
          taxYear := 2025, dividendDistributionYear := 2025
          micro2025HasListedCaen := some false, dividendPaymentYear := some 2027 }
    let target2025 : TargetNetPayoutFacts :=
      { mkCleanTarget 500000 0 with
          taxYear := 2025, dividendDistributionYear := 2025
          micro2025HasListedCaen := some false, dividendPaymentYear := some 2027 }
    checkBudgetValue { profit2025 with paymentYearOtherBucketBIncomeBani := some 2500000 } (fun res =>
      (res.profitSrl.personalCassRat == 259500) && (res.pfa.personalCassRat == 243000)) = true ∧
    checkBudgetValue { profit2025 with
        otherBucketBIncomeBani := 2500000, paymentYearOtherBucketBIncomeBani := some 2500000 } (fun res =>
      (res.profitSrl.personalCassRat == 259500) && (res.pfa.personalCassRat == 100000)) = true ∧
    checkBudgetValue { profit2025 with paymentYearOtherBucketBIncomeBani := some 0 } (fun res =>
      (res.profitSrl.personalCassRat == 0) && (res.pfa.personalCassRat == 243000)) = true ∧
    asksPaymentYearOtherIncome (evalCompanyPayoutBudget profit2025) = true ∧
    asksPaymentYearOtherIncome (evalCompanyPayoutBudget { profit2025 with otherBucketBIncomeBani := 2500000 }) = true ∧
    checkBudgetValue { profit2025 with investmentCassExempt := true } (fun res =>
      res.profitSrl.personalCassRat == 0) = true ∧
    checkTargetValue { target2025 with paymentYearOtherBucketBIncomeBani := some 2500000 } (fun res =>
      res.profitSrl.personalCassRat == 259500) = true ∧
    asksPaymentYearOtherIncome (evalTargetNetPayout target2025) = true := by
  decide +kernel

/-!
## 11. Certified Payout Summaries with Exact Ranking, Ties & Pairwise Comparisons
-/

/-- Budget-mode payout comparison extended with certified eligible ranking (descending by exact
    `netInPocketRat`), ineligible routes, tied-best routes, and pairwise exact `beats` flags. -/
structure CompanyPayoutBudgetSummaryResult extends CompanyPayoutComparison where
  rankedEligibleRoutes : List PayoutRouteId
  ineligibleRoutes : List PayoutRouteId
  tiedBestRoutes : List PayoutRouteId
  microBeatsSalary : Option Bool
  salaryBeatsMicro : Option Bool
  pfaBeatsMicro : Option Bool
  microBeatsPfa : Option Bool
  pfaBeatsProfitSrl : Option Bool
  profitSrlBeatsPfa : Option Bool
  pfaBeatsSalary : Option Bool
  salaryBeatsPfa : Option Bool
  microBeatsProfitSrl : Option Bool
  profitSrlBeatsMicro : Option Bool
  profitSrlBeatsSalary : Option Bool
  salaryBeatsProfitSrl : Option Bool
deriving DecidableEq, Repr

/-- Target-net payout comparison extended with certified eligible ranking (ascending by exact
    `companyBudgetRat`), ineligible routes, tied-cheapest routes, and pairwise exact `cheaperThan` flags. -/
structure TargetNetPayoutSummaryResult extends TargetNetPayoutResult where
  rankedEligibleRoutes : List PayoutRouteId
  ineligibleRoutes : List PayoutRouteId
  tiedCheapestRoutes : List PayoutRouteId
  salaryCheaperThanMicro : Option Bool
  microCheaperThanSalary : Option Bool
  pfaCheaperThanMicro : Option Bool
  microCheaperThanPfa : Option Bool
  pfaCheaperThanSalary : Option Bool
  salaryCheaperThanPfa : Option Bool
  pfaCheaperThanProfitSrl : Option Bool
  profitSrlCheaperThanPfa : Option Bool
  microCheaperThanProfitSrl : Option Bool
  profitSrlCheaperThanMicro : Option Bool
  profitSrlCheaperThanSalary : Option Bool
  salaryCheaperThanProfitSrl : Option Bool
deriving DecidableEq, Repr

/-- Explicit default-free catalog input for `evalCompanyPayoutBudgetSummary`: every legal fact
    (including `eligiblePersonalBonus`, `investmentCassExempt`, `primaryJob`, and `capAdditionsBani`)
    must be supplied explicitly without fact-asserting defaults. -/
structure CompanyPayoutBudgetSummaryFacts where
  taxYear : Nat
  dividendDistributionYear : Nat
  annualRevenueBani : Nat
  annualDeductibleExpensesBani : Nat
  minimumWageJan1Bani : Nat
  otherBucketBIncomeBani : Nat
  hasQualifyingSalaryAtLeast6MinimumWage : Bool
  isPensioner : Bool
  hasArt174_7OtherExemption : Bool
  linkedEnterpriseRevenueBani : Nat
  eligibleBonus3Pct : Bool
  eligiblePersonalBonus : Bool
  investmentCassExempt : Bool
  primaryJob : Bool
  microTransitionalHasListedCaen : Option Bool := none
  microTransitionalQuarterlyRevenuesBani : Option (Nat × Nat × Nat × Nat) := none
  microTransitionalQuarterlyListedCaen : Option (Bool × Bool × Bool × Bool) := none
  microUseEmploymentContractInsteadOfMandate : Bool
  salarySliceEligible : Bool
  workingDaysPerMonth : Nat
  monthlyFringeBenefitsBani : Nat
  mealVouchersMonthlyBani : Nat
  reinvestedProfitBani : Nat
  legalReserveAttributableBani : Nat
  sponsorshipBani : Nat
  accountingTurnoverBani : Option Nat := none
  microTaxBaseBani : Option Nat := none
  capAdditionsBani : Nat
  sponsorshipNgoRegistered : Option Bool := none
  previousYearEndEurRon4 : Option Nat := none
  dividendPaymentYear : Option Nat := none
  paymentYearOtherBucketBIncomeBani : Option Nat := none
deriving DecidableEq, Repr

/-- Explicit default-free catalog input for `evalTargetNetPayoutSummary`: every legal fact
    (including `annualDeductibleExpensesBani`, `eligiblePersonalBonus`, `investmentCassExempt`,
    and `primaryJob`) must be supplied explicitly without fact-asserting defaults. -/
structure TargetNetPayoutSummaryFacts where
  taxYear : Nat
  dividendDistributionYear : Nat
  targetNetBani : Nat
  annualDeductibleExpensesBani : Nat
  minimumWageJan1Bani : Nat
  otherBucketBIncomeBani : Nat
  hasQualifyingSalaryAtLeast6MinimumWage : Bool
  isPensioner : Bool
  hasArt174_7OtherExemption : Bool
  linkedEnterpriseRevenueBani : Nat
  priorMicroRevenueBani : Nat
  eligibleBonus3Pct : Bool
  eligiblePersonalBonus : Bool
  investmentCassExempt : Bool
  primaryJob : Bool
  microTransitionalHasListedCaen : Option Bool := none
  microUseEmploymentContractInsteadOfMandate : Bool
  salarySliceEligible : Bool
  previousYearEndEurRon4 : Option Nat := none
  dividendPaymentYear : Option Nat := none
  paymentYearOtherBucketBIncomeBani : Option Nat := none
deriving DecidableEq, Repr

private def CompanyPayoutBudgetSummaryFacts.toBudgetFacts
    (facts : CompanyPayoutBudgetSummaryFacts) : CompanyPayoutBudgetFacts := {
  taxYear := facts.taxYear
  dividendDistributionYear := facts.dividendDistributionYear
  annualRevenueBani := facts.annualRevenueBani
  annualDeductibleExpensesBani := facts.annualDeductibleExpensesBani
  minimumWageJan1Bani := facts.minimumWageJan1Bani
  otherBucketBIncomeBani := facts.otherBucketBIncomeBani
  hasQualifyingSalaryAtLeast6MinimumWage := facts.hasQualifyingSalaryAtLeast6MinimumWage
  isPensioner := facts.isPensioner
  hasArt174_7OtherExemption := facts.hasArt174_7OtherExemption
  linkedEnterpriseRevenueBani := facts.linkedEnterpriseRevenueBani
  eligibleBonus3Pct := facts.eligibleBonus3Pct
  eligiblePersonalBonus := facts.eligiblePersonalBonus
  investmentCassExempt := facts.investmentCassExempt
  primaryJob := facts.primaryJob
  micro2025HasListedCaen := facts.microTransitionalHasListedCaen
  micro2025QuarterlyRevenuesBani := facts.microTransitionalQuarterlyRevenuesBani
  micro2025QuarterlyListedCaen := facts.microTransitionalQuarterlyListedCaen
  microUseEmploymentContractInsteadOfMandate := facts.microUseEmploymentContractInsteadOfMandate
  salarySliceEligible := facts.salarySliceEligible
  workingDaysPerMonth := facts.workingDaysPerMonth
  monthlyFringeBenefitsBani := facts.monthlyFringeBenefitsBani
  mealVouchersMonthlyBani := facts.mealVouchersMonthlyBani
  reinvestedProfitBani := facts.reinvestedProfitBani
  legalReserveAttributableBani := facts.legalReserveAttributableBani
  sponsorshipBani := facts.sponsorshipBani
  accountingTurnoverBani := facts.accountingTurnoverBani
  microTaxBaseBani := facts.microTaxBaseBani
  capAdditionsBani := facts.capAdditionsBani
  sponsorshipNgoRegistered := facts.sponsorshipNgoRegistered
  previousYearEndEurRon4 := facts.previousYearEndEurRon4
  dividendPaymentYear := facts.dividendPaymentYear
  paymentYearOtherBucketBIncomeBani := facts.paymentYearOtherBucketBIncomeBani
}

private def TargetNetPayoutSummaryFacts.toTargetFacts
    (facts : TargetNetPayoutSummaryFacts) : TargetNetPayoutFacts := {
  taxYear := facts.taxYear
  dividendDistributionYear := facts.dividendDistributionYear
  targetNetBani := facts.targetNetBani
  annualDeductibleExpensesBani := facts.annualDeductibleExpensesBani
  minimumWageJan1Bani := facts.minimumWageJan1Bani
  otherBucketBIncomeBani := facts.otherBucketBIncomeBani
  hasQualifyingSalaryAtLeast6MinimumWage := facts.hasQualifyingSalaryAtLeast6MinimumWage
  isPensioner := facts.isPensioner
  hasArt174_7OtherExemption := facts.hasArt174_7OtherExemption
  linkedEnterpriseRevenueBani := facts.linkedEnterpriseRevenueBani
  priorMicroRevenueBani := facts.priorMicroRevenueBani
  eligibleBonus3Pct := facts.eligibleBonus3Pct
  eligiblePersonalBonus := facts.eligiblePersonalBonus
  investmentCassExempt := facts.investmentCassExempt
  primaryJob := facts.primaryJob
  micro2025HasListedCaen := facts.microTransitionalHasListedCaen
  microUseEmploymentContractInsteadOfMandate := facts.microUseEmploymentContractInsteadOfMandate
  salarySliceEligible := facts.salarySliceEligible
  previousYearEndEurRon4 := facts.previousYearEndEurRon4
  dividendPaymentYear := facts.dividendPaymentYear
  paymentYearOtherBucketBIncomeBani := facts.paymentYearOtherBucketBIncomeBani
}

private def routeBeats (a b : RoutePayoutBreakdown) : Option Bool :=
  if a.eligible && b.eligible then some (decide (b.netInPocketRat < a.netInPocketRat)) else none

private def routeCheaperThan (a b : RoutePayoutBreakdown) : Option Bool :=
  if a.eligible && b.eligible then some (decide (a.companyBudgetRat < b.companyBudgetRat)) else none

private def remapBudgetSummaryBlocker
    (annualListedCaenSupplied quarterlyRevenuesSupplied quarterlyListedCaenSupplied : Bool) :
    Verdict α → Verdict α
  | .blocked (.missing keys) =>
      let expandKey (k : FactKey) : List FactKey :=
        if k == factKeyMicroTransitionalActivityStatus then
          [.inputFact "facts_micro_transitional_has_listed_caen" []]
        else if k == factKeyMicroTransitionalQuarterlySplit then
          let missingRev :=
            if quarterlyRevenuesSupplied then []
            else [
              .inputFact "facts_micro_transitional_quarterly_revenues_bani_first_lei" [],
              .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_first_lei" [],
              .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_first_lei" [],
              .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_second_lei" []
            ]
          let missingCaen :=
            if quarterlyListedCaenSupplied || annualListedCaenSupplied then []
            else [
              .inputFact "facts_micro_transitional_quarterly_listed_caen_first" [],
              .inputFact "facts_micro_transitional_quarterly_listed_caen_second_first" [],
              .inputFact "facts_micro_transitional_quarterly_listed_caen_second_second_first" [],
              .inputFact "facts_micro_transitional_quarterly_listed_caen_second_second_second" []
            ]
          missingRev ++ missingCaen
        else if k == factKeySponsorshipNgoRegistered then
          [.inputFact "facts_sponsorship_ngo_registered" []]
        else if k == factKeyAccountingTurnover then
          [.inputFact "facts_accounting_turnover_lei" []]
        else if k == factKeyPaymentYearOtherIncome then
          [.inputFact "facts_payment_year_other_bucket_b_income_lei" []]
        else [k]
      .blocked (.missing (keys.flatMap expandKey))
  | v => v

private def remapTargetSummaryBlocker : Verdict α → Verdict α
  | .blocked (.missing keys) =>
      let expandKey (k : FactKey) : List FactKey :=
        if k == factKeyMicroTransitionalActivityStatus then
          [.inputFact "facts_micro_transitional_has_listed_caen" []]
        else if k == factKeyPaymentYearOtherIncome then
          [.inputFact "facts_payment_year_other_bucket_b_income_lei" []]
        else [k]
      .blocked (.missing (keys.flatMap expandKey))
  | v => v

/-- Single-record catalog entrypoint for `from_company_budget` payout comparison: enforces dividend
    chronology, dated parameter-schedule dual-rate micro bounds (`hasMicroHigherRateTier`),
    `OUG 8/2026` cap-additions start year, primary-job salary slice consistency, and same-year
    Bucket B consistency, then delegates to `evalCompanyPayoutBudget` and certifies the stable
    deterministic eligible ranking, ties, and exact pairwise `beats` flags. -/
def evalCompanyPayoutBudgetSummary (facts : CompanyPayoutBudgetSummaryFacts) :
    Verdict CompanyPayoutBudgetSummaryResult :=
  Core.Verdict.bind (evalPayoutYearCoverage facts.taxYear facts.dividendDistributionYear) fun _ =>
    if facts.dividendDistributionYear < facts.taxYear then
      .blocked (.conflict 9707 4701)
    else if facts.dividendPaymentYear.any (· < facts.dividendDistributionYear) then
      .blocked (.conflict 9707 1704)
    else if !hasMicroHigherRateTier facts.taxYear &&
        (facts.microTransitionalHasListedCaen.isSome ||
         facts.microTransitionalQuarterlyRevenuesBani.isSome ||
         facts.microTransitionalQuarterlyListedCaen.isSome) then
      .blocked (.conflict 5101 5101)
    else if facts.taxYear < turnoverCeilingTestFirstYear && 0 < facts.capAdditionsBani then
      .blocked (.conflict 4701 8006)
    else if facts.microTransitionalHasListedCaen.isSome && facts.microTransitionalQuarterlyListedCaen.isSome then
      .blocked (.conflict 5101 5102)
    else if !facts.primaryJob && facts.salarySliceEligible then
      .blocked (.conflict 15666 7701)
    else
      (remapBudgetSummaryBlocker
        facts.microTransitionalHasListedCaen.isSome
        facts.microTransitionalQuarterlyRevenuesBani.isSome
        facts.microTransitionalQuarterlyListedCaen.isSome
        (evalCompanyPayoutBudget facts.toBudgetFacts)).map fun res =>
        let allRoutes : List RoutePayoutBreakdown := [res.microSrl, res.profitSrl, res.pfa, res.salary]
        let eligRoutes : List RoutePayoutBreakdown := rankBudgetRoutes res.microSrl res.profitSrl res.salary res.pfa
        let ineligIds : List PayoutRouteId := (allRoutes.filter (!·.eligible)).map (·.route)
        let tiedBest : List PayoutRouteId :=
          (eligRoutes.filter fun r => r.netInPocketRat == res.bestNetRat).map (·.route)
        { toCompanyPayoutComparison := res
          rankedEligibleRoutes := eligRoutes.map (·.route)
          ineligibleRoutes := ineligIds
          tiedBestRoutes := tiedBest
          microBeatsSalary := routeBeats res.microSrl res.salary
          salaryBeatsMicro := routeBeats res.salary res.microSrl
          pfaBeatsMicro := routeBeats res.pfa res.microSrl
          microBeatsPfa := routeBeats res.microSrl res.pfa
          pfaBeatsProfitSrl := routeBeats res.pfa res.profitSrl
          profitSrlBeatsPfa := routeBeats res.profitSrl res.pfa
          pfaBeatsSalary := routeBeats res.pfa res.salary
          salaryBeatsPfa := routeBeats res.salary res.pfa
          microBeatsProfitSrl := routeBeats res.microSrl res.profitSrl
          profitSrlBeatsMicro := routeBeats res.profitSrl res.microSrl
          profitSrlBeatsSalary := routeBeats res.profitSrl res.salary
          salaryBeatsProfitSrl := routeBeats res.salary res.profitSrl }

/-- Single-record catalog entrypoint for `target_net_payout` reverse comparison: enforces dividend
    chronology, dated parameter-schedule dual-rate micro bounds (`hasMicroHigherRateTier`),
    primary-job salary slice consistency, and same-year Bucket B consistency, then delegates to
    `evalTargetNetPayout` and certifies the stable deterministic eligible ranking (cheapest first),
    ties, and exact pairwise `cheaperThan` flags. -/
def evalTargetNetPayoutSummary (facts : TargetNetPayoutSummaryFacts) :
    Verdict TargetNetPayoutSummaryResult :=
  Core.Verdict.bind (evalPayoutYearCoverage facts.taxYear facts.dividendDistributionYear) fun _ =>
    if facts.dividendDistributionYear < facts.taxYear then
      .blocked (.conflict 9707 4701)
    else if facts.dividendPaymentYear.any (· < facts.dividendDistributionYear) then
      .blocked (.conflict 9707 1704)
    else if !hasMicroHigherRateTier facts.taxYear && facts.microTransitionalHasListedCaen.isSome then
      .blocked (.conflict 5101 5101)
    else if !facts.primaryJob && facts.salarySliceEligible then
      .blocked (.conflict 15666 7701)
    else
      (remapTargetSummaryBlocker
        (evalTargetNetPayout facts.toTargetFacts)).map fun res =>
        let allRoutes : List RoutePayoutBreakdown := [res.microSrl, res.profitSrl, res.pfa, res.salary]
        let eligRoutes : List RoutePayoutBreakdown := rankTargetRoutes res.microSrl res.profitSrl res.salary res.pfa
        let ineligIds : List PayoutRouteId := (allRoutes.filter (!·.eligible)).map (·.route)
        let minBudgetOpt : Option Rat := eligRoutes.head?.map (·.companyBudgetRat)
        let tiedCheapest : List PayoutRouteId :=
          match minBudgetOpt with
          | none => []
          | some minBudget => (eligRoutes.filter fun r => r.companyBudgetRat == minBudget).map (·.route)
        { toTargetNetPayoutResult := res
          rankedEligibleRoutes := eligRoutes.map (·.route)
          ineligibleRoutes := ineligIds
          tiedCheapestRoutes := tiedCheapest
          salaryCheaperThanMicro := routeCheaperThan res.salary res.microSrl
          microCheaperThanSalary := routeCheaperThan res.microSrl res.salary
          pfaCheaperThanMicro := routeCheaperThan res.pfa res.microSrl
          microCheaperThanPfa := routeCheaperThan res.microSrl res.pfa
          pfaCheaperThanSalary := routeCheaperThan res.pfa res.salary
          salaryCheaperThanPfa := routeCheaperThan res.salary res.pfa
          pfaCheaperThanProfitSrl := routeCheaperThan res.pfa res.profitSrl
          profitSrlCheaperThanPfa := routeCheaperThan res.profitSrl res.pfa
          microCheaperThanProfitSrl := routeCheaperThan res.microSrl res.profitSrl
          profitSrlCheaperThanMicro := routeCheaperThan res.profitSrl res.microSrl
          profitSrlCheaperThanSalary := routeCheaperThan res.profitSrl res.salary
          salaryCheaperThanProfitSrl := routeCheaperThan res.salary res.profitSrl }

/-- Sanity and regression properties for `evalCompanyPayoutBudgetSummary` and `evalTargetNetPayoutSummary`:
    top-ranked eligible route matches `bestRoute` / cheapest route, equal-ranked routes preserve
    deterministic tie order (`profitSrl` before `pfa` on a zero-budget tie, never reversed),
    conflicting same-year Bucket B income is rejected in both modes, dated micro rate schedule rejects
    dual-rate facts in single-rate years, and chronology / secondary-job slice / cap-addition guards block. -/
theorem payout_summary_ranking_and_guards :
    let mkBudgetSummary (rev exp : Nat) : CompanyPayoutBudgetSummaryFacts := {
      taxYear := 2026
      dividendDistributionYear := 2026
      annualRevenueBani := rev
      annualDeductibleExpensesBani := exp
      minimumWageJan1Bani := 405000
      otherBucketBIncomeBani := 0
      hasQualifyingSalaryAtLeast6MinimumWage := false
      isPensioner := false
      hasArt174_7OtherExemption := false
      linkedEnterpriseRevenueBani := 0
      eligibleBonus3Pct := false
      eligiblePersonalBonus := false
      investmentCassExempt := false
      primaryJob := true
      microUseEmploymentContractInsteadOfMandate := false
      salarySliceEligible := true
      workingDaysPerMonth := 20
      monthlyFringeBenefitsBani := 0
      mealVouchersMonthlyBani := 0
      reinvestedProfitBani := 0
      legalReserveAttributableBani := 0
      sponsorshipBani := 0
      capAdditionsBani := 0
    }
    let mkTargetSummary (targetBani otherBBani : Nat) : TargetNetPayoutSummaryFacts := {
      taxYear := 2026
      dividendDistributionYear := 2026
      targetNetBani := targetBani
      annualDeductibleExpensesBani := 0
      minimumWageJan1Bani := 405000
      otherBucketBIncomeBani := otherBBani
      hasQualifyingSalaryAtLeast6MinimumWage := false
      isPensioner := false
      hasArt174_7OtherExemption := false
      linkedEnterpriseRevenueBani := 0
      priorMicroRevenueBani := 0
      eligibleBonus3Pct := false
      eligiblePersonalBonus := false
      investmentCassExempt := false
      primaryJob := true
      microUseEmploymentContractInsteadOfMandate := false
      salarySliceEligible := true
    }
    (match evalCompanyPayoutBudgetSummary (mkBudgetSummary 30000000 0) with
     | .value r =>
         r.rankedEligibleRoutes.head? == some r.bestRoute &&
         r.tiedBestRoutes.contains r.bestRoute &&
         r.ineligibleRoutes.isEmpty &&
         (!(r.microBeatsSalary == some true) || r.salaryBeatsMicro == some false)
     | _ => false) = true ∧
    (match evalCompanyPayoutBudgetSummary (mkBudgetSummary 0 0) with
     | .value r =>
         r.bestRoute == .profitSrl &&
         r.rankedEligibleRoutes == [.profitSrl, .pfa] &&
         r.tiedBestRoutes == [.profitSrl, .pfa]
     | _ => false) = true ∧
    (match evalTargetNetPayoutSummary (mkTargetSummary 10000000 0) with
     | .value r =>
         r.rankedEligibleRoutes.head? == some r.lowestCostRoute &&
         r.rankedEligibleRoutes.length == 4 &&
         !r.tiedCheapestRoutes.isEmpty &&
         r.ineligibleRoutes.isEmpty
     | _ => false) = true ∧
    (let mkRoute (id : PayoutRouteId) (net budget tax : Rat) : RoutePayoutBreakdown := {
        route := id, eligible := true, ineligibilityReason := none,
        companyBudgetRat := budget, corporateTaxRat := 0, dividendOrGrossRat := budget,
        withholdingOrPayrollTaxRat := tax, personalCasRat := 0, personalCassRat := 0,
        retainedReserveRat := 0, art22SpecialReserveRat := 0, sponsorshipOutlayRat := 0,
        sponsorshipCreditRat := 0, totalTaxRat := tax, bonusReceivableRat := 0,
        effectiveNetTaxAfterBonusRat := tax, netInPocketRat := net, effectiveTaxRateBps := 0,
        deltaVsBestRat := 0, straddlesCassThresholdUnderLeiRounding := false,
        straddlesArt77FractionalGap := false }
      let m := mkRoute .microSrl 5000000 10000000 5000000
      let p := mkRoute .profitSrl 5100000 9900000 4800000
      let s := mkRoute .salary 5714550 9000000 3285450
      let f := mkRoute .pfa 5714550 9000000 3285450
      let rankedB := (rankBudgetRoutes m p s f).map (·.route)
      let rankedT := (rankTargetRoutes m p s f).map (·.route)
      rankedB == [.pfa, .salary, .profitSrl, .microSrl] &&
      (selectBestBudgetRoute m p s f).1 == .pfa &&
      rankedB.head? == some (selectBestBudgetRoute m p s f).1 &&
      rankedT == [.pfa, .salary, .profitSrl, .microSrl] &&
      (selectLowestCostTargetRoute m p s f).1 == .pfa &&
      rankedT.head? == some (selectLowestCostTargetRoute m p s f).1) = true ∧
    evalCompanyPayoutBudgetSummary { mkBudgetSummary 10000000 0 with
      paymentYearOtherBucketBIncomeBani := some 2500000 } =
      .blocked (.conflict 170021 174071) ∧
    evalTargetNetPayoutSummary { mkTargetSummary 4000000 0 with
      paymentYearOtherBucketBIncomeBani := some 2500000 } =
      .blocked (.conflict 170021 174071) ∧
    evalCompanyPayoutBudgetSummary { mkBudgetSummary 10000000 0 with microTransitionalHasListedCaen := some false } =
      .blocked (.conflict 5101 5101) ∧
    evalCompanyPayoutBudgetSummary { mkBudgetSummary 10000000 0 with dividendDistributionYear := 2025 } =
      .blocked (.conflict 9707 4701) ∧
    evalCompanyPayoutBudgetSummary { mkBudgetSummary 10000000 0 with dividendPaymentYear := some 2025 } =
      .blocked (.conflict 9707 1704) ∧
    evalCompanyPayoutBudgetSummary { mkBudgetSummary 10000000 0 with primaryJob := false, salarySliceEligible := true } =
      .blocked (.conflict 15666 7701) ∧
    evalCompanyPayoutBudgetSummary {
      mkBudgetSummary 10000000 0 with
        taxYear := 2025, dividendDistributionYear := 2025, microTransitionalHasListedCaen := some false,
        capAdditionsBani := 100000
    } = .blocked (.conflict 4701 8006) ∧
    evalTargetNetPayoutSummary { mkTargetSummary 5000000 0 with primaryJob := false, salarySliceEligible := true } =
      .blocked (.conflict 15666 7701) ∧
    evalCompanyPayoutBudgetSummary {
      mkBudgetSummary 40000000 0 with
        taxYear := 2025, dividendDistributionYear := 2025,
        microTransitionalHasListedCaen := some false
    } = .blocked (.missing [
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_second_lei" []
    ]) ∧
    evalCompanyPayoutBudgetSummary {
      mkBudgetSummary 10000000 0 with
        taxYear := 2025, dividendDistributionYear := 2025,
        microTransitionalQuarterlyListedCaen := some (true, false, false, false)
    } = .blocked (.missing [
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_first_lei" [],
      .inputFact "facts_micro_transitional_quarterly_revenues_bani_second_second_second_lei" []
    ]) := by
  decide +kernel

end RoFiscal.Calculations.CompanyPayout
