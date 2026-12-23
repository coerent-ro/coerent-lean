-- ABOUTME: Formalizes Fiscal Code Arts. 223, 224, 225, and 230 (non-residents source routing, WHT rates/gross-up/bank interest, EU/EEA net option, DTT/EU coordination, broker & residence duties).
-- ABOUTME: Pins all 27 active Arts. 223, 224, 225, and 230 SHA-256 digests in T07 with universal conservation/rate-selection theorems and CPF Art. 75/155(2) deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T07
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Articles.Art146
import RoFiscal.Articles.Art94_97
import RoFiscal.Parameters.Income
import RoFiscal.Parameters.Investment
import RoFiscal.Parameters.Nonresidents

namespace RoFiscal.Articles.TitleVI

open RoFiscal.Core

/-- Exact calendar `(year, month, day)` inverse of Howard Hinnant's `ymd` (used for `Art. 224(5)` unpaid-dividend FY-end deadlines). -/
def civilYmdOfDay (z : Day) : Int × Nat × Nat :=
  Core.dayToYmd z

/-- Exact statutory WHT rates (`Art. 224(4)`, `OUG 156/2024`, `Legea 141/2025`). -/
def rate0Pct  : Rat := 0
def rate10Pct : Rat := (10 : Rat) / 100
def rate16Pct : Rat := (16 : Rat) / 100
def rate50Pct : Rat := (50 : Rat) / 100

def fkDividendTransitionalRule : FactKey := .transitionalAct 1412025

/-- Dividend distribution timing (`Art. 224(4)(b)`, `OUG 156/2024 Art. LXV`, `Legea 141/2025 Art. VII(1)(h),(2)`). -/
structure DividendTiming where
  distributionDay : Day
  payerFiscalYear : FiscalYear := mkCalendarFiscalYear 2026
  isInterimDistribution : Bool := false
  interimFiscalYearStartYear : Option Nat := none
  firstDayOfModifiedFiscalYearStarting2026 : Option Day := none
deriving DecidableEq, Repr

/-- `Art. 224(4)(b)` rate read on `d` from the schedule `nonresidentDividendTaxRate`. -/
def nonresidentDividendRateOn (d : Day) : Verdict Rat :=
  (RoFiscal.Parameters.Nonresidents.nonresidentDividendTaxRate.eval d).map Rate.toRat

/-- The schedule gives `8%` from `2024-01-01` (`OUG 156/2024 Art. LXV(5)`), `10%` from `2025-01-01`
    (`OUG 156/2024 Art. LXV(4)`) and `16%` from `2026-01-01` (`Legea 141/2025 Art. VII(1)(h)`). -/
theorem nonresidentDividendRateOn_eq (d : Day) :
    nonresidentDividendRateOn d =
      if d < ymd 2024 1 1 then .blocked (.beforeCoverage (ymd 2024 1 1))
      else if d < ymd 2025 1 1 then .value ((8 : Rat) / 100)
      else if d < ymd 2026 1 1 then .value rate10Pct
      else .value rate16Pct := by
  unfold nonresidentDividendRateOn Schedule.eval Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Nonresidents.nonresidentDividendTaxRate, List.foldl,
    Option.any_none, Bool.false_eq_true, ite_false]
  by_cases h1 : d < ymd 2024 1 1
  · simp [h1, Verdict.map]
  · by_cases h2 : d < ymd 2025 1 1
    · have h3 : ¬ ymd 2025 1 1 ≤ d := Int.not_le.mpr h2
      have h4 : ¬ ymd 2026 1 1 ≤ d := fun h => h3 (Int.le_trans (by decide) h)
      simp [h1, h2, h3, h4, Verdict.map, Rate.toRat]
      decide +kernel
    · have h3 : ymd 2025 1 1 ≤ d := Int.not_lt.mp h2
      by_cases h5 : d < ymd 2026 1 1
      · have h4 : ¬ ymd 2026 1 1 ≤ d := Int.not_le.mpr h5
        simp [h1, h2, h3, h4, h5, Verdict.map, Rate.toRat, rate10Pct]
        decide +kernel
      · have h4 : ymd 2026 1 1 ≤ d := Int.not_lt.mp h5
        simp [h1, h2, h4, h5, Verdict.map, Rate.toRat, rate16Pct]
        decide +kernel

/-- Domestic non-resident dividend WHT rate (`Art. 224(4)(b)`, preserves D5), read from `nonresidentDividendRateOn`:
    - a distribution before `2025-01-01` answers `beforeCoverage 2025-01-01`: no dated text before then is stored
    - interim statements are read on 1 January of their year (`OUG 156/2024 Art. LXV(5)`: 2024;
      `Legea 141/2025 Art. VII(2)`: 2025); interim statements before 2024 are out of scope
    - other distributions are read on the distribution day, except that a modified fiscal year begun before 2026
      keeps the rate of 2025 until the first day of the modified fiscal year that begins in 2026 (`Art. VII(1)(h)`). -/
def dividendDomesticRate (dt : DividendTiming) : Verdict Rat :=
  if dt.distributionDay < ymd 2025 1 1 then
    .blocked (.beforeCoverage (ymd 2025 1 1))
  else if dt.isInterimDistribution then
    match dt.interimFiscalYearStartYear with
    | none => .blocked (.missing [fkDividendTransitionalRule])
    | some y =>
        match nonresidentDividendRateOn (ymd y 1 1) with
        | .blocked (.beforeCoverage _) => .blocked (.outOfScope 22401)
        | other => other
  else
    let d2026 := ymd 2026 1 1
    if !dt.payerFiscalYear.isModified then
      nonresidentDividendRateOn dt.distributionDay
    else
      if dt.payerFiscalYear.startYear ≥ 2026 then -- statutory-date: Legea nr. 141/2025 Art. VII(1)(h)
        nonresidentDividendRateOn (max dt.distributionDay d2026)
      else
        match dt.firstDayOfModifiedFiscalYearStarting2026 with
        | some cutoff =>
            if dt.distributionDay < cutoff then nonresidentDividendRateOn (min dt.distributionDay (d2026 - 1))
            else nonresidentDividendRateOn (max dt.distributionDay d2026)
        | none =>
            if dt.distributionDay < d2026 then nonresidentDividendRateOn dt.distributionDay
            else .blocked (.missing [fkDividendTransitionalRule])

/-- Every dividend rate `dividendDomesticRate` answers is one of the three steps of the schedule. -/
theorem dividendDomesticRate_value (dt : DividendTiming) (r : Rat) (h : dividendDomesticRate dt = .value r) :
    r = (8 : Rat) / 100 ∨ r = rate10Pct ∨ r = rate16Pct := by
  have step : ∀ d r, nonresidentDividendRateOn d = .value r → r = (8 : Rat) / 100 ∨ r = rate10Pct ∨ r = rate16Pct := by
    intro d r h
    rw [nonresidentDividendRateOn_eq] at h
    repeat' split at h
    all_goals (cases h <;> simp)
  unfold dividendDomesticRate at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact step _ _ h
    | (rename_i heq; exact step _ _ (heq.trans h))
    | cases h

/-- Validate internal consistency of `DividendTiming` (`Art. 16(1),(5)`, `Art. 224(5)`, `Legea 141/2025 Art. VII(1)(h),(2)` — `B3`):
    1. `dt.payerFiscalYear` must be well-formed (`startDay < endDayExcl`) with `startYear` matching `startDay`;
    2. When `!dt.payerFiscalYear.isModified`, `dt.payerFiscalYear` MUST be an exact calendar year
       (`startDay == ymd startYear 1 1`, `endDayExcl == ymd (startYear + 1) 1 1`, `endYear == startYear`);
    3. `dt.distributionDay` must lie inside `[dt.payerFiscalYear.startDay, dt.payerFiscalYear.endDayExcl)`;
    4. When `dt.isInterimDistribution`, any supplied `interimFiscalYearStartYear` cannot exceed `dt.payerFiscalYear.startYear`
       (rejects future interim periods not yet begun at `distributionDay`);
    5. Whenever `firstDayOfModifiedFiscalYearStarting2026 = some mStart`, `dt.payerFiscalYear` MUST be a modified FY
       (`dt.payerFiscalYear.isModified = true`) aligned with `mStart ∈ (2026-01-01, 2027-01-01)`
       (`dt.payerFiscalYear.startDay == mStart || dt.payerFiscalYear.endDayExcl == mStart`). -/
def validateDividendTiming (dt : DividendTiming) : Verdict Unit :=
  let calBad : Bool :=
    !dt.payerFiscalYear.isModified &&
    (dt.payerFiscalYear.startDay != ymd (dt.payerFiscalYear.startYear : Int) 1 1 ||
     dt.payerFiscalYear.endDayExcl != ymd ((dt.payerFiscalYear.startYear + 1 : Nat) : Int) 1 1 ||
     dt.payerFiscalYear.endYear != dt.payerFiscalYear.startYear)
  let interimBad : Bool :=
    dt.isInterimDistribution &&
    match dt.interimFiscalYearStartYear with
    | some iy => decide (dt.payerFiscalYear.startYear < iy)
    | none => false
  if !(dt.payerFiscalYear.startDay < dt.payerFiscalYear.endDayExcl) ||
     (civilYmdOfDay dt.payerFiscalYear.startDay).1 != (dt.payerFiscalYear.startYear : Int) ||
     calBad ||
     interimBad ||
     !(dt.payerFiscalYear.startDay ≤ dt.distributionDay && dt.distributionDay < dt.payerFiscalYear.endDayExcl) then
    .blocked (.conflict 2245 2245)
  else
    match dt.firstDayOfModifiedFiscalYearStarting2026 with
    | none => .value ()
    | some mStart =>
        if !dt.payerFiscalYear.isModified ||
           !(ymd 2026 1 1 < mStart && mStart < ymd 2027 1 1) ||
           !(dt.payerFiscalYear.startDay == mStart || dt.payerFiscalYear.endDayExcl == mStart) then
          .blocked (.conflict 2245 2245)
        else
          .value ()

/-- Validate `DividendTiming` against a payment day (`dt.distributionDay ≤ paymentDay`, `Art. 224(5)` — `B3`). -/
def validateDividendTimingForPayment (dt : DividendTiming) (paymentDay : Day) : Verdict Unit :=
  Core.Verdict.bind (validateDividendTiming dt) fun _ =>
    if paymentDay < dt.distributionDay then
      .blocked (.conflict 2245 2245)
    else
      .value ()

end RoFiscal.Articles.TitleVI

namespace RoFiscal.Articles.Art223_230

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.Art146

/-!
## 1. Pinned Statutory Corpus Citations (All 27 Active Paragraphs of Arts. 223, 224, 225, 230 in `T07`)
-/

/-- Exact `normalize_v1` SHA-256 citation check against `RoFiscal.Generated.CF.T07.tree` (Title VI). -/
private def citeMatchesT07 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T07.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
           | none => false
           | some p => !p.repealed && p.textSha == c.textSha

/-- Pinned SHA-256 digests for all 27 active paragraphs across Arts. 223(1)-(4), 224(1)-(9), 225(1)-(4), and 230(1)-(9). -/
def art223_230_cites : List Cite := [
  { art := 22300, para := 100, textSha := 0x7325b5a1cab7283082484d70c2d61f22b0baa6cd3c8226b9bc9c0ccf27ab1c84 }, -- Art. 223(1)
  { art := 22300, para := 200, textSha := 0x660e175809a8face1645d00538f027ed949ff947de1b7749640a29a2dc3e08bc }, -- Art. 223(2)
  { art := 22300, para := 300, textSha := 0x972e37acd92367f1741b08aeb92502e13caceb38b8ce67e5a94213be3304933b }, -- Art. 223(3)
  { art := 22300, para := 400, textSha := 0x331f344234d5f91b3a1492161855f619b7af308a99a94824628dc06b26ab1c4e }, -- Art. 223(4)
  { art := 22400, para := 100, textSha := 0xaeda626682507ed894e76d8dca197461f44bd8b2c5e0b81c9fe13def8c1f4ece }, -- Art. 224(1)
  { art := 22400, para := 200, textSha := 0x66959d1974dcc72a674b119d63f871fe906a23de172440a3d3f5fed2785a1267 }, -- Art. 224(2)
  { art := 22400, para := 300, textSha := 0xab5a2c39398ce16d99e632bf38d7b9bfb223bce270250ea477f541ae72ce6728 }, -- Art. 224(3)
  { art := 22400, para := 400, textSha := 0xfd70b24895532f752a0102bb071172ed5805c4ec8139bd3742992a6dfb5c208f }, -- Art. 224(4)
  { art := 22400, para := 500, textSha := 0xb5b37859dc75a65fe2ec48d18c1d6e5c8236af50daec536e98b09657ed1ca90a }, -- Art. 224(5)
  { art := 22400, para := 600, textSha := 0x91ae1086d2b97dcb08e48f0c7092ebb64f18ef9a422a1e59d4c8de80f532d533 }, -- Art. 224(6)
  { art := 22400, para := 700, textSha := 0xdc209bc922369d331bda898ed69e4f7f5f0adcc47f6c640d0aec98f271a72b7d }, -- Art. 224(7)
  { art := 22400, para := 800, textSha := 0x5c46817e94439c944c3e9d6331fea692a3d097f1c373461150bd3efa89b4eef3 }, -- Art. 224(8)
  { art := 22400, para := 900, textSha := 0x5a24ddadd419d72116e43c30b75d4a406499ab0d86c3ea794390d417c0950828 }, -- Art. 224(9)
  { art := 22500, para := 100, textSha := 0x25bab7912d6308c956ec29f86823598fe530d1dce5eb8f53121cbb258a916574 }, -- Art. 225(1)
  { art := 22500, para := 200, textSha := 0xbbeb5fc2517be8a39104920c6646bff1608b0850d86505e65e691cee476da7df }, -- Art. 225(2)
  { art := 22500, para := 300, textSha := 0x3f0c158ff51f771784e1892d8f581873e6228d8647bbd3a71001321266649ef3 }, -- Art. 225(3)
  { art := 22500, para := 400, textSha := 0x727a3d4143529cea23453841e92c59b88723cd37d3b109f58b5b7047678667b7 }, -- Art. 225(4)
  { art := 23000, para := 100, textSha := 0x9454031a7130a19d7b0b899fc0d338c83431aaa8203608fa71ce38cae4d5d2de }, -- Art. 230(1)
  { art := 23000, para := 200, textSha := 0x1a820750071a8f6778a908fd7aa049c3402a81ace6aaf941bfe0be95dc1233e7 }, -- Art. 230(2)
  { art := 23000, para := 201, textSha := 0x560de91c79dd70fc917c80db38280a49da66771b2b2f493d2599434c85fc8922 }, -- Art. 230(2^1)
  { art := 23000, para := 300, textSha := 0x163a75a876d2a4a03ccabad42b18b7aea666062ed58dae2087e149c0689dc87f }, -- Art. 230(3)
  { art := 23000, para := 400, textSha := 0x57bb77c320188583fb8c3141e6c5d41b884996216a02ffd8649a63af1be56980 }, -- Art. 230(4)
  { art := 23000, para := 500, textSha := 0x3c4e4e6ab024a1b26dcbb017dd32e365100df6cdb8ad41b001e440e8b124c2aa }, -- Art. 230(5)
  { art := 23000, para := 600, textSha := 0xf6530e507da8f8204c5515d69cbaf76882e41e9f837371d8823cfd5972b86d4a }, -- Art. 230(6)
  { art := 23000, para := 700, textSha := 0xe72dee3f3b71f8afc84f85f41dc1d67b021cb7492b9930eff5dec52845ccfdb6 }, -- Art. 230(7)
  { art := 23000, para := 800, textSha := 0x74672d3ef552a845c8096a80a23cc01a02697f9aad3df5367035fb079b71f269 }, -- Art. 230(8)
  { art := 23000, para := 900, textSha := 0x08072010df423744f9e3e9ebf8d25ec2ff4e139e87622b54444c58fd9e6220d6 }  -- Art. 230(9)
]

theorem art223_230_cites_fresh :
    art223_230_cites.length = 27 ∧
    art223_230_cites.all citeMatchesT07 = true := by
  decide +kernel

theorem art223_230_cites_mutation_detected :
    ({ art := 22400, para := 400, textSha := 0x0 } :: art223_230_cites).all citeMatchesT07 = false := by
  decide +kernel

/-!
## 2. Shared Non-Resident WHT Helpers: Exact Rates, Gross-Up, Most-Favorable Selection & Deadlines
-/

/-- Non-negative rational difference `max(0, a - b)`. -/
def ratSubNonneg (a b : Rat) : Rat :=
  RatUtil.subNonneg a b

/-- Exact gross-up formula when the payer bears the withholding tax (`r < 1`): `gross = net / (1 - r)`. -/
def grossUpAmount (net r : Rat) : Rat :=
  net / (1 - r)

/-- Kernel-reducible exact gross-up for an integer WHT percentage `pct < 100`: `net * 100 / (100 - pct)`. -/
private def grossUpByPct (net pct : Nat) : Rat :=
  Rat.divInt ((net * 100 : Nat) : Int) ((100 - pct : Nat) : Int)

/-- Select the most favorable (minimum) rate among domestic, optional DTT, and optional EU law (`Art. 230(1)`). -/
def mostFavorableRate (domestic : Rat) (treatyOpt euOpt : Option Rat) : Rat :=
  let r1 := match treatyOpt with | some d => RatUtil.minRat domestic d | none => domestic
  match euOpt with | some e => RatUtil.minRat r1 e | none => r1

/-- 1-based day of year (`1..366`) for the `Art. 230(2)` 60-calendar-day start-of-year certificate grace check. -/
def dayOfYearForDay (d : Day) : Nat :=
  let (y, _, _) := RoFiscal.Articles.TitleVI.civilYmdOfDay d
  let jan1 := ymd y 1 1
  if d < jan1 then 0
  else (d - jan1).toNat + 1

/-- Last day of February of `incomeYear + 1` (`Art. 230(5)(e)` broker statement deadline), leap-year & CPF Art. 75 aware. -/
def febStatementDueDatesForYear (incomeYear : Nat) : Day × Option Day :=
  let nextY : Int := ((incomeYear + 1 : Nat) : Int)
  let lastFeb : Nat := daysInMonth nextY 2
  let nom : Day := ymd nextY 2 lastFeb
  let adj : Option Day :=
    match RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict nom with
    | .value d => some d
    | _ => none
  (nom, adj)

/-- Nonresident beneficiary legal status. -/
inductive NonResidentBeneficiaryKind where
  | legalPerson
  | individual
deriving DecidableEq, Repr

/-- `Art. 223(1)` Chapter I taxable income categories (`a)` through `p)`). -/
inductive Art223Cap1Category where
  | dividendsLitA
  | interestLitBC
  | royaltiesLitDE
  | commissionsLitFG
  | sportsEntertainmentLitH
  | managementConsultancyLitI
  | foreignCorpDirectorLitJ
  | servicesInRomaniaLitK
  | independentProfessionLitL
  | contestPrizesLitM
  | liquidationOrCapReductionLitO
  | fiduciaryTransferLitP
deriving DecidableEq, Repr

/-- True iff `cat` is listed in `Art. 224(4)(c)` (`b)-g), i), k), l), o)`) for the 50% anti-abuse WHT rate. -/
def isArt224_4_cEligible50Pct : Art223Cap1Category → Bool
  | .interestLitBC | .royaltiesLitDE | .commissionsLitFG
  | .managementConsultancyLitI | .servicesInRomaniaLitK
  | .independentProfessionLitL | .liquidationOrCapReductionLitO => true
  | .dividendsLitA | .sportsEntertainmentLitH | .foreignCorpDirectorLitJ
  | .contestPrizesLitM | .fiduciaryTransferLitP => false

/-- True iff `cat` is listed in `Art. 224(4)(c^1)` (`b)-i), k)-p)`) for the 10% EU/DTT individual rate. -/
def isArt224_4_c1Eligible10Pct : Art223Cap1Category → Bool
  | .dividendsLitA | .foreignCorpDirectorLitJ => false
  | _ => true

/-- First calendar year whose withholding rates are encoded (2025 and the pinned 2026-12-10 text). -/
def firstSupportedWithholdingYear : Nat := 2025

/-- `Art. 223(1)(j)` covers only foreign legal persons. `Art. 223(2)(e)` sends individuals in the same role to Title IV. -/
def categoryAdmitsBeneficiary (cat : Art223Cap1Category) (ben : NonResidentBeneficiaryKind) : Bool :=
  cat != .foreignCorpDirectorLitJ || ben == .legalPerson

/-- Categories whose Romanian source is a resident (`Art. 223(1)(a), (j), (o)`), never an expense of a
    non-resident payer's Romanian permanent establishment. -/
def categoryRequiresResidentPayer : Art223Cap1Category → Bool
  | .dividendsLitA | .foreignCorpDirectorLitJ | .liquidationOrCapReductionLitO => true
  | _ => false

/-- Categories for which Title VI Chapter I offers net regularization: corporate interest (`Art. 225`),
    independent activities of individuals (`Art. 226`), and artists and athletes (`Art. 227`). -/
def categoryHasNetOption (cat : Art223Cap1Category) (ben : NonResidentBeneficiaryKind) : Bool :=
  match cat, ben with
  | .sportsEntertainmentLitH, _ => true
  | .interestLitBC, .legalPerson => true
  | .independentProfessionLitL, .individual | .servicesInRomaniaLitK, .individual
  | .managementConsultancyLitI, .individual | .commissionsLitFG, .individual => true
  | _, _ => false

/-- Financial statements on which the dividend distribution is based (`OUG 156/2024 Art. LXV(5)`,
    `Legea 141/2025 Art. VII(2)`). The year of interim statements is the year the (modified) fiscal year starts;
    `TitleVI.dividendDomesticRate` reads `nonresidentDividendTaxRate` on 1 January of that year. -/
inductive DividendStatementsBasis where
  | annualStatements
  | interimStatements (year : Nat)
deriving DecidableEq, Repr

def DividendStatementsBasis.interimYear : DividendStatementsBasis → Option Nat
  | .annualStatements => none
  | .interimStatements y => some y

/-- Distribution facts that fix the `Art. 224(4)(b)` rate. The payer's fiscal year starts on the first day
    of `payerFiscalYearStartMonth` (`1` = calendar year, otherwise a modified year under `Art. 16(5)`). -/
structure DividendDistribution where
  distributionDay : Day
  statementsBasis : DividendStatementsBasis
  payerFiscalYearStartMonth : Nat
deriving DecidableEq, Repr

/-- Dividend timing for the payer fiscal year that contains the distribution day. -/
def dividendTimingOf (d : DividendDistribution) : Option RoFiscal.Articles.TitleVI.DividendTiming :=
  let sm := d.payerFiscalYearStartMonth
  if sm < 1 || sm > 12 then none
  else
    let (y, m, _) := RoFiscal.Articles.TitleVI.civilYmdOfDay d.distributionDay
    let startYear : Nat := (if sm ≤ m then y else y - 1).toNat
    some {
      distributionDay := d.distributionDay
      payerFiscalYear := if sm == 1 then mkCalendarFiscalYear startYear else mkModifiedFiscalYear startYear sm 1 (startYear + 1) sm 1
      isInterimDistribution := d.statementsBasis.interimYear.isSome
      interimFiscalYearStartYear := d.statementsBasis.interimYear
      firstDayOfModifiedFiscalYearStarting2026 :=
        if sm != 1 && (startYear == 2025 || startYear == 2026) then some (ymd 2026 sm 1) else none -- statutory-date: Legea nr. 141/2025 Art. VII(1)(h)
    }

/-- How the distribution facts affect the domestic rate and the tax point. -/
inductive DividendTaxPoint where
  | taxedOnPayment (dividendRate : Option Rat)  -- `none` for every category other than dividends
  | taxedAtFiscalYearEnd (rate : Rat) (nextFiscalYearStart : Day)
  | needsDistributionFacts
  | invalidDistributionFacts
  | blocked (b : Blocker)  -- the dividend rate is before coverage or waits for an act
deriving DecidableEq, Repr

/-- `Art. 224(4)(b)`: the dividend rate follows the distribution date and statements, not the payment date.
    `Art. 224(5)`: a dividend still unpaid when the payer's fiscal year closes was already taxable then.
    A rate before coverage or waiting for an act keeps its blocker. -/
def dividendTaxPoint (cat : Art223Cap1Category) (dist : Option DividendDistribution)
    (paymentDay : Day) : DividendTaxPoint :=
  if cat != .dividendsLitA then .taxedOnPayment none
  else
    match dist with
    | none => .needsDistributionFacts
    | some d =>
        match dividendTimingOf d with
        | none => .invalidDistributionFacts
        | some timing =>
            match RoFiscal.Articles.TitleVI.dividendDomesticRate timing, RoFiscal.Articles.TitleVI.validateDividendTimingForPayment timing paymentDay with
            | .blocked (.beforeCoverage d), _ => .blocked (.beforeCoverage d)
            | .blocked (.pendingAct p d), _ => .blocked (.pendingAct p d)
            | .value r, .value _ =>
                if timing.payerFiscalYear.endDayExcl ≤ paymentDay then
                  .taxedAtFiscalYearEnd r timing.payerFiscalYear.endDayExcl
                else .taxedOnPayment (some r)
            | _, _ => .invalidDistributionFacts

/-- A percentage rate lies between 0 and 100. Treaties use fractional rates such as 2.5 or 12.5. -/
def validPct (p : Rat) : Bool := 0 ≤ p && p ≤ 100

/-- Domestic `Art. 224(4)` WHT rate as a rational (`50/100`, `16/100`, `10/100`, or the supplied dividend rate).
    Returns `none` if `50%`-eligible anti-abuse/EOI facts, `10%`-eligible individual residency, or the dividend rate is unknown. -/
def domesticArt224RateRat (cat : Art223Cap1Category) (ben : NonResidentBeneficiaryKind)
    (dividendRate : Option Rat)
    (individualResidentEuOrTreaty : Option Bool)
    (paidToNoEoiAccount artificialTxnArt11_3 : Option Bool) : Option Rat :=
  if isArt224_4_cEligible50Pct cat then
    match paidToNoEoiAccount, artificialTxnArt11_3 with
    | some true, some true => some (50 / 100 : Rat)
    | none, some true | some true, none | none, none => none
    | _, _ =>
        if ben == .individual && isArt224_4_c1Eligible10Pct cat then
          match individualResidentEuOrTreaty with
          | none => none
          | some true => some (10 / 100 : Rat)
          | some false => some (16 / 100 : Rat)
        else some (16 / 100 : Rat)
  else
    match cat with
    | .dividendsLitA => dividendRate
    | .foreignCorpDirectorLitJ => some (16 / 100 : Rat)
    | _ =>
        if ben == .individual && isArt224_4_c1Eligible10Pct cat then
          match individualResidentEuOrTreaty with
          | none => none
          | some true => some (10 / 100 : Rat)
          | some false => some (16 / 100 : Rat)
        else some (16 / 100 : Rat)

/-!
## 3. Art. 223(1)-(4) — Source Nexus, Title II/IV Routing, Liquidation Excess, Fiducie & Foreign-Payer Artists/Athletes
-/

/-- Comprehensive income transaction category for `Art. 223(1)-(4)` source routing. -/
inductive Art223IncomeScenario where
  | cap1DividendsLitA
  | cap1InterestRoyaltyCommissionLitBG
  | cap1SportsEntertainmentLitH
  | cap1ManagementConsultancyLitI
  | cap1ForeignCorpDirectorLitJ
  | cap1ServicesLitK
  | cap1IndependentProfessionLitL
  | cap1ContestPrizesLitM
  | cap1LiquidationOrCapReductionLitO
  | cap1FiduciaryTransferLitP
  | exclPermanentEstablishmentAttributableArt223_2_a
  | exclForeignLegalRealEstateOrSharesArt223_2_b
  | exclIndividualEmploymentRoArt223_2_d
  | exclIndividualDirectorRoArt223_2_e
  | exclPensionArt223_2_f
  | exclIndividualRealEstateOrSecuritiesArt223_2_g
  /-- Income a nonresident individual realizes from a CEI savings and investment account on `incomeDay`. -/
  | exclIndividualCeiAccountArt223_2_g (incomeDay : Day)
  | exclGamblingRoArt223_2_i
  | fiduciaryAdminIncomeArt223_3
deriving DecidableEq, Repr

/-- Underlying nature of fiduciary administration income (`Art. 223(3)`). -/
inductive Art223FiduciaryIncomeNature where
  | titleVIChapterINature
  | titleIICorporateNature
  | titleIVIndividualNature
deriving DecidableEq, Repr

/-- Resulting tax regime under `Art. 223(1)-(4)`. -/
inductive Art223TaxRegime where
  | titleVIChapterIWithholding
  | titleIICorporateTax
  | titleIVIndividualIncomeTax
  | outsideRomanianSource
  | nonTaxableBelowPensionThreshold
  | noTaxableIncome
  | unresolved
deriving DecidableEq, Repr

/-- Party responsible for tax calculation, declaration, and payment (`Art. 223(1)-(4)`). -/
inductive Art223ObligatedParty where
  | romanianPayerOrPermanentEstablishmentWithholding
  | fiduciaryForNonresidentSettlorArt223_3
  | nonresidentTaxpayerSelfAssessment
  | perTitleIVCollectionChannel
  | noneOutsideScope
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for `evalArt223SourceRoutingAndLiquidation`. -/
inductive Art223RoutingStatus where
  | routedTitleVIChapterI
  | routedTitleII
  | routedTitleIV
  | routedFiduciaryByNatureArt223_3
  | routedForeignPayerArtistOrAthleteArt223_4
  | outsideRomanianSourceNoTax
  | pensionWithinArt100ThresholdNoTax
  | returnOfContributionNotIncomeArt223_1_o
  | noTaxableLiquidationExcessArt223_1_o
  | needsSourceNexusFact
  | needsReturnOfContributionCheck
  | needsLiquidationAmounts
  | needsFiduciaryNature
  | needsPensionAmount
  | incompatibleBeneficiaryForScenario
  | ceiAccountsNotYetInForce
deriving DecidableEq, Repr

/-- Inputs for `evalArt223SourceRoutingAndLiquidation` (`Art. 223(1)-(4)`). -/
structure Art223RoutingFacts where
  scenario : Art223IncomeScenario
  beneficiary : NonResidentBeneficiaryKind
  payerIsRomanianResident : Option Bool
  expenseOfRomanianPermanentEstablishment : Option Bool
  activityOrServiceInRomania : Option Bool
  isInternationalTransportOrAncillary : Option Bool
  hasRomanianPermanentEstablishment : Option Bool
  daysInRomania12Months : Option Nat
  payerLocatedInForeignState : Option Bool
  fiduciaryUnderlyingNature : Option Art223FiduciaryIncomeNature
  distributionsTotalBani : Option Nat
  contributedCapitalBani : Option Nat
  securitiesFiscalValueBani : Option Nat
  isReturnOfCapitalContribution : Option Bool
  monthlyPensionBani : Option Nat
  /-- A day of the month the pension is for, whose non-taxable amount of `Art. 100(1)` applies. -/
  pensionMonthDay : Option Day := none
deriving DecidableEq, Repr

/-- Result for `evalArt223SourceRoutingAndLiquidation`. -/
structure Art223RoutingResult where
  status : Art223RoutingStatus
  taxRegime : Art223TaxRegime
  obligatedParty : Art223ObligatedParty
  isRomanianSourceTaxable : Option Bool
  liquidationGrossExcessBani : Option Nat
  liquidationTaxableExcessOverFiscalValueBani : Option Nat
  monthlyTaxablePensionExcessArt100Bani : Option Nat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art223RoutingMissingFacts (f : Art223RoutingFacts)
    (st : Art223RoutingStatus) : List FactKey :=
  match st with
  | .needsSourceNexusFact =>
      match f.scenario with
      | .cap1DividendsLitA | .cap1ForeignCorpDirectorLitJ | .cap1LiquidationOrCapReductionLitO
      | .exclIndividualEmploymentRoArt223_2_d | .exclIndividualDirectorRoArt223_2_e =>
          if f.payerIsRomanianResident.isNone then [.inputFact "f_payer_is_romanian_resident" []] else []
      | .cap1InterestRoyaltyCommissionLitBG | .cap1ManagementConsultancyLitI =>
          (if f.payerIsRomanianResident.isNone then [.inputFact "f_payer_is_romanian_resident" []] else []) ++
          (if f.expenseOfRomanianPermanentEstablishment.isNone
           then [.inputFact "f_expense_of_romanian_permanent_establishment" []] else [])
      | .cap1SportsEntertainmentLitH =>
          (if f.activityOrServiceInRomania.isNone then [.inputFact "f_activity_or_service_in_romania" []] else []) ++
          (if f.payerLocatedInForeignState.isNone then [.inputFact "f_payer_located_in_foreign_state" []] else [])
      | .cap1ServicesLitK =>
          (if f.activityOrServiceInRomania.isNone then [.inputFact "f_activity_or_service_in_romania" []] else []) ++
          (if f.isInternationalTransportOrAncillary.isNone
           then [.inputFact "f_is_international_transport_or_ancillary" []] else [])
      | .cap1IndependentProfessionLitL =>
          (if f.activityOrServiceInRomania.isNone then [.inputFact "f_activity_or_service_in_romania" []] else []) ++
          (if f.hasRomanianPermanentEstablishment.isNone
           then [.inputFact "f_has_romanian_permanent_establishment" []] else []) ++
          (if f.activityOrServiceInRomania == some true &&
              f.hasRomanianPermanentEstablishment == some false &&
              f.daysInRomania12Months.isNone
           then [.inputFact "f_days_in_romania12_months" []] else [])
      | .cap1ContestPrizesLitM =>
          if f.activityOrServiceInRomania.isNone then [.inputFact "f_activity_or_service_in_romania" []] else []
      | _ => []
  | .needsReturnOfContributionCheck =>
      if f.isReturnOfCapitalContribution.isNone
      then [.inputFact "f_is_return_of_capital_contribution" []] else []
  | .needsLiquidationAmounts =>
      (if f.distributionsTotalBani.isNone then [.inputFact "f_distributions_total_lei" []] else []) ++
      (if f.contributedCapitalBani.isNone then [.inputFact "f_contributed_capital_lei" []] else []) ++
      (if f.securitiesFiscalValueBani.isNone then [.inputFact "f_securities_fiscal_value_lei" []] else [])
  | .needsFiduciaryNature =>
      if f.fiduciaryUnderlyingNature.isNone then [.inputFact "f_fiduciary_underlying_nature" []] else []
  | .needsPensionAmount =>
      if f.monthlyPensionBani.isNone then [.inputFact "f_monthly_pension_lei" []] else []
  | _ => []

/-- `Art. 223(1)-(4)`: Route nonresident income across Title VI Chapter I, Title II, Title IV, or outside
    Romanian source; calculate both gross liquidation excess over capital contribution and taxable excess
    over securities' fiscal value (`223(1)(o)`); enforce `<= 183` days without PE for independent professions
    (`223(1)(l)`); exclude international transport & ancillary services (`223(1)(k)`); classify fiduciary
    administration income by nature assigning settlor duties to the fiduciary (`223(3)`); and route
    foreign-payer Romanian artist/athlete income to Title II/IV self-assessment (`223(4)`). -/
def evalArt223SourceRoutingAndLiquidation (f : Art223RoutingFacts) : Verdict Art223RoutingResult :=
  let mk (st : Art223RoutingStatus) (reg : Art223TaxRegime) (obl : Art223ObligatedParty)
      (roSrc : Option Bool := none) (liqG liqT penEx : Option Nat := none) : Verdict Art223RoutingResult := .value {
    status := st
    taxRegime := reg
    obligatedParty := obl
    isRomanianSourceTaxable := roSrc
    liquidationGrossExcessBani := liqG
    liquidationTaxableExcessOverFiscalValueBani := liqT
    monthlyTaxablePensionExcessArt100Bani := penEx
    missingFacts := art223RoutingMissingFacts f st
  }
  match f.scenario with
  | .cap1DividendsLitA | .cap1ForeignCorpDirectorLitJ =>
      if f.scenario == .cap1ForeignCorpDirectorLitJ && f.beneficiary != .legalPerson then
        mk .incompatibleBeneficiaryForScenario .unresolved .unresolved
      else
        match f.payerIsRomanianResident with
        | none => mk .needsSourceNexusFact .unresolved .unresolved
        | some true => mk .routedTitleVIChapterI .titleVIChapterIWithholding .romanianPayerOrPermanentEstablishmentWithholding (some true)
        | some false => mk .outsideRomanianSourceNoTax .outsideRomanianSource .noneOutsideScope (some false)
  | .cap1InterestRoyaltyCommissionLitBG | .cap1ManagementConsultancyLitI =>
      match f.payerIsRomanianResident, f.expenseOfRomanianPermanentEstablishment with
      | some true, _ => mk .routedTitleVIChapterI .titleVIChapterIWithholding .romanianPayerOrPermanentEstablishmentWithholding (some true)
      | _, some true => mk .routedTitleVIChapterI .titleVIChapterIWithholding .romanianPayerOrPermanentEstablishmentWithholding (some true)
      | some false, some false => mk .outsideRomanianSourceNoTax .outsideRomanianSource .noneOutsideScope (some false)
      | _, _ => mk .needsSourceNexusFact .unresolved .unresolved
  | .cap1SportsEntertainmentLitH =>
      match f.activityOrServiceInRomania with
      | none => mk .needsSourceNexusFact .unresolved .unresolved
      | some false => mk .outsideRomanianSourceNoTax .outsideRomanianSource .noneOutsideScope (some false)
      | some true =>
          match f.payerLocatedInForeignState with
          | none => mk .needsSourceNexusFact .unresolved .unresolved
          | some false => mk .routedTitleVIChapterI .titleVIChapterIWithholding .romanianPayerOrPermanentEstablishmentWithholding (some true)
          | some true =>
              -- Art. 223(4): foreign-state payer -> artist/athlete computes, declares, pays under Title II or IV!
              let reg : Art223TaxRegime :=
                if f.beneficiary == .legalPerson then .titleIICorporateTax else .titleIVIndividualIncomeTax
              mk .routedForeignPayerArtistOrAthleteArt223_4 reg .nonresidentTaxpayerSelfAssessment (some true)
  | .cap1ServicesLitK =>
      match f.activityOrServiceInRomania with
      | none => mk .needsSourceNexusFact .unresolved .unresolved
      | some false => mk .outsideRomanianSourceNoTax .outsideRomanianSource .noneOutsideScope (some false)
      | some true =>
          match f.isInternationalTransportOrAncillary with
          | none => mk .needsSourceNexusFact .unresolved .unresolved
          | some true => mk .outsideRomanianSourceNoTax .outsideRomanianSource .noneOutsideScope (some false)
          | some false => mk .routedTitleVIChapterI .titleVIChapterIWithholding .romanianPayerOrPermanentEstablishmentWithholding (some true)
  | .cap1IndependentProfessionLitL =>
      match f.activityOrServiceInRomania with
      | none => mk .needsSourceNexusFact .unresolved .unresolved
      | some false => mk .outsideRomanianSourceNoTax .outsideRomanianSource .noneOutsideScope (some false)
      | some true =>
          match f.hasRomanianPermanentEstablishment, f.daysInRomania12Months with
          | some true, _ =>
              let reg := if f.beneficiary == .legalPerson then .titleIICorporateTax else .titleIVIndividualIncomeTax
              mk (if f.beneficiary == .legalPerson then .routedTitleII else .routedTitleIV) reg .nonresidentTaxpayerSelfAssessment (some true)
          | some false, some days =>
              if days ≤ 183 then
                mk .routedTitleVIChapterI .titleVIChapterIWithholding .romanianPayerOrPermanentEstablishmentWithholding (some true)
              else
                let reg := if f.beneficiary == .legalPerson then .titleIICorporateTax else .titleIVIndividualIncomeTax
                mk (if f.beneficiary == .legalPerson then .routedTitleII else .routedTitleIV) reg .nonresidentTaxpayerSelfAssessment (some true)
          | _, _ => mk .needsSourceNexusFact .unresolved .unresolved
  | .cap1ContestPrizesLitM =>
      match f.activityOrServiceInRomania with
      | none => mk .needsSourceNexusFact .unresolved .unresolved
      | some true => mk .routedTitleVIChapterI .titleVIChapterIWithholding .romanianPayerOrPermanentEstablishmentWithholding (some true)
      | some false => mk .outsideRomanianSourceNoTax .outsideRomanianSource .noneOutsideScope (some false)
  | .cap1LiquidationOrCapReductionLitO =>
      match f.payerIsRomanianResident with
      | none => mk .needsSourceNexusFact .unresolved .unresolved
      | some false => mk .outsideRomanianSourceNoTax .outsideRomanianSource .noneOutsideScope (some false)
      | some true =>
          match f.isReturnOfCapitalContribution with
          | none => mk .needsReturnOfContributionCheck .unresolved .unresolved
          | some true => mk .returnOfContributionNotIncomeArt223_1_o .noTaxableIncome .noneOutsideScope (some false) (some 0) (some 0)
          | some false =>
              match f.distributionsTotalBani, f.contributedCapitalBani, f.securitiesFiscalValueBani with
              | some dist, some contrib, some fiscVal =>
                  let grossEx : Nat := dist - contrib
                  let taxEx : Nat := dist - fiscVal
                  if taxEx == 0 then
                    mk .noTaxableLiquidationExcessArt223_1_o .noTaxableIncome .noneOutsideScope (some false)
                      (some grossEx) (some 0)
                  else
                    mk .routedTitleVIChapterI .titleVIChapterIWithholding .romanianPayerOrPermanentEstablishmentWithholding (some true)
                      (some grossEx) (some taxEx)
              | _, _, _ => mk .needsLiquidationAmounts .unresolved .unresolved
  | .cap1FiduciaryTransferLitP =>
      mk .routedTitleVIChapterI .titleVIChapterIWithholding .romanianPayerOrPermanentEstablishmentWithholding (some true)
  | .exclPermanentEstablishmentAttributableArt223_2_a =>
      if f.beneficiary == .legalPerson then
        mk .routedTitleII .titleIICorporateTax .nonresidentTaxpayerSelfAssessment (some true)
      else
        mk .routedTitleIV .titleIVIndividualIncomeTax .nonresidentTaxpayerSelfAssessment (some true)
  | .exclForeignLegalRealEstateOrSharesArt223_2_b =>
      if f.beneficiary != .legalPerson then
        mk .incompatibleBeneficiaryForScenario .unresolved .unresolved
      else
        mk .routedTitleII .titleIICorporateTax .nonresidentTaxpayerSelfAssessment (some true)
  | .exclIndividualEmploymentRoArt223_2_d | .exclIndividualDirectorRoArt223_2_e =>
      if f.beneficiary != .individual then
        mk .incompatibleBeneficiaryForScenario .unresolved .unresolved
      else
        -- Art. 78(1): the payer withholds. Art. 82(1)-(2): income from abroad is declared by the taxpayer.
        match f.payerIsRomanianResident with
        | none => mk .needsSourceNexusFact .unresolved .unresolved
        | some true => mk .routedTitleIV .titleIVIndividualIncomeTax .romanianPayerOrPermanentEstablishmentWithholding (some true)
        | some false => mk .routedTitleIV .titleIVIndividualIncomeTax .nonresidentTaxpayerSelfAssessment (some true)
  | .exclIndividualRealEstateOrSecuritiesArt223_2_g =>
      if f.beneficiary != .individual then
        mk .incompatibleBeneficiaryForScenario .unresolved .unresolved
      else
        -- Art. 84^1(4) tenant, Art. 111 notary, Art. 97(8^1) broker or the taxpayer, according to the transaction.
        mk .routedTitleIV .titleIVIndividualIncomeTax .perTitleIVCollectionChannel (some true)
  | .exclIndividualCeiAccountArt223_2_g incomeDay =>
      -- Legea nr. 202/2026 art. 19 pct. 18 adds "din conturile de economii și de investiții CEI" to
      -- art. 223 alin. (2) lit. g); its art. 20 applies it to income realized from 1 January 2027.
      -- No dated text before 2025 is stored, so an earlier income day is before coverage for every beneficiary.
      if incomeDay < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
      else if f.beneficiary != .individual then
        mk .incompatibleBeneficiaryForScenario .unresolved .unresolved
      else if incomeDay < RoFiscal.Parameters.Income.ceiDWithdrawalTaxRate.earliest.first then
        mk .ceiAccountsNotYetInForce .unresolved .unresolved
      else
        mk .routedTitleIV .titleIVIndividualIncomeTax .perTitleIVCollectionChannel (some true)
  | .exclPensionArt223_2_f =>
      if f.beneficiary != .individual then
        mk .incompatibleBeneficiaryForScenario .unresolved .unresolved
      else
        match f.monthlyPensionBani with
        | none => mk .needsPensionAmount .unresolved .unresolved
        | some pen =>
            -- Art. 100(1): the non-taxable amount of the pension's month. A pension up to every amount in the
            -- schedule needs no month.
            let nonTaxable := RoFiscal.Parameters.Investment.pensionNonTaxableMonthlyAmount
            if f.pensionMonthDay.isNone &&
                nonTaxable.steps.any (fun step => step.value < pen) then
              .blocked (.missing [.inputFact "f_pension_month_date" []])
            else
              (nonTaxable.eval (f.pensionMonthDay.getD nonTaxable.earliest.first)).bind fun (allowanceBani : Nat) =>
              if pen ≤ allowanceBani then
                mk .pensionWithinArt100ThresholdNoTax .nonTaxableBelowPensionThreshold .noneOutsideScope (some false) none none (some 0)
              else
                mk .routedTitleIV .titleIVIndividualIncomeTax .romanianPayerOrPermanentEstablishmentWithholding (some true) none none (some (pen - allowanceBani))
  | .exclGamblingRoArt223_2_i =>
      if f.beneficiary != .individual then
        mk .incompatibleBeneficiaryForScenario .unresolved .unresolved
      else
        mk .routedTitleIV .titleIVIndividualIncomeTax .romanianPayerOrPermanentEstablishmentWithholding (some true)
  | .fiduciaryAdminIncomeArt223_3 =>
      -- Art. 223(3): tax treatment follows underlying nature; fiduciary fulfills nonresident settlor's obligations!
      match f.fiduciaryUnderlyingNature with
      | none => mk .needsFiduciaryNature .unresolved .unresolved
      | some .titleVIChapterINature =>
          mk .routedFiduciaryByNatureArt223_3 .titleVIChapterIWithholding .fiduciaryForNonresidentSettlorArt223_3 (some true)
      | some .titleIICorporateNature =>
          mk .routedFiduciaryByNatureArt223_3 .titleIICorporateTax .fiduciaryForNonresidentSettlorArt223_3 (some true)
      | some .titleIVIndividualNature =>
          mk .routedFiduciaryByNatureArt223_3 .titleIVIndividualIncomeTax .fiduciaryForNonresidentSettlorArt223_3 (some true)

/-- `Art. 223(2)(g)` as amended by `Legea nr. 202/2026` (art. 19 pct. 18, applied by art. 20 from 1 January 2027):
    income of a nonresident individual from a CEI account goes to Title IV; before that day no CEI account exists.
    An income day before 2025 is before coverage, whoever the beneficiary. -/
theorem art223_2_g_cei_account_income :
    let f : Art223RoutingFacts := ⟨.exclIndividualCeiAccountArt223_2_g (ymd 2027 1 1), .individual,
      none, none, none, none, none, none, none, none, none, none, none, none, none, none⟩
    Core.Verdict.map (·.status) (evalArt223SourceRoutingAndLiquidation f) = .value .routedTitleIV ∧
    Core.Verdict.map (·.taxRegime) (evalArt223SourceRoutingAndLiquidation f) = .value .titleIVIndividualIncomeTax ∧
    Core.Verdict.map (·.status) (evalArt223SourceRoutingAndLiquidation
      { f with scenario := .exclIndividualCeiAccountArt223_2_g (ymd 2026 12 31) }) =
      .value .ceiAccountsNotYetInForce ∧
    Core.Verdict.map (·.status) (evalArt223SourceRoutingAndLiquidation { f with beneficiary := .legalPerson }) =
      .value .incompatibleBeneficiaryForScenario ∧
    evalArt223SourceRoutingAndLiquidation
      { f with scenario := .exclIndividualCeiAccountArt223_2_g (ymd 2024 12 31) } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt223SourceRoutingAndLiquidation
      { f with scenario := .exclIndividualCeiAccountArt223_2_g (ymd 2024 12 31), beneficiary := .legalPerson } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- `Art. 223(2)(f)` with the monthly amount of `Art. 100(1)` (`OUG nr. 54/2026 Art. 10(1) pct. 3`): a nonresident's
    Romanian pension of `4,000 lei` is taxed under Title IV on `1,000 lei` for December 2027 and on `500 lei` from January
    2028, also after 2028, and one of `3,500 lei` leaves the tax from January 2028. A pension of `3,000 lei` is not
    taxed in any month, a larger one asks for its month, and a month before 2025 is before coverage. -/
theorem art223_2_f_pension_by_month :
    let pension (monthlyBani : Nat) (monthDay : Option Day) :=
      Core.Verdict.map (fun r => (r.status, r.monthlyTaxablePensionExcessArt100Bani))
        (evalArt223SourceRoutingAndLiquidation ⟨.exclPensionArt223_2_f, .individual, none, none, none, none, none, none,
          none, none, none, none, none, none, some monthlyBani, monthDay⟩)
    pension 400000 (some (ymd 2027 12 31)) = .value (.routedTitleIV, some 100000) ∧
    pension 400000 (some (ymd 2028 1 1)) = .value (.routedTitleIV, some 50000) ∧
    pension 400000 (some (ymd 2029 1 1)) = .value (.routedTitleIV, some 50000) ∧
    pension 350000 (some (ymd 2027 12 31)) = .value (.routedTitleIV, some 50000) ∧
    pension 350000 (some (ymd 2028 1 1)) = .value (.pensionWithinArt100ThresholdNoTax, some 0) ∧
    pension 300000 none = .value (.pensionWithinArt100ThresholdNoTax, some 0) ∧
    pension 300001 none = .blocked (.missing [.inputFact "f_pension_month_date" []]) ∧
    pension 400000 (some (ymd 2024 12 31)) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-!
## 4. Art. 224(1)-(4), (9) — Non-Resident WHT Rates, Gross-Up, Transparent Entities, Payment Definition & Finality
-/

/-- Payer structure under `Art. 224(1)-(2)`. -/
inductive Art224PayerArrangement where
  | standardRomanianPayerArt224_1
  | romanianPermanentEstablishmentOfNonresidentPayerHgPct7_2
  | transparentEntityInRomaniaArt224_2
deriving DecidableEq, Repr

/-- Payment event kind under `Art. 224(3)` and `HG 1/2016 Titlul VI pct. 8`. -/
inductive Art224PaymentEventKind where
  | fundsAvailableExtinguishingContract
  | negativeInterestHgPct8
  | noFundsAvailableYet
deriving DecidableEq, Repr

/-- Liable withholding agent under `Art. 224(1)-(2)`. -/
inductive Art224LiableAgent where
  | incomePayerArt224_1
  | romanianPermanentEstablishmentPayerHgPct7_2
  | designatedPersonTransparentEntityArt224_2
  | noneNoWithholding
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for `evalArt224WithholdingRatesGrossUpAndPayerDuty`. -/
inductive Art224WithholdingStatus where
  | calculated
  | calculatedNominalOnlyOutsideCalendarRange
  | noWithholdingNonresidentPermanentEstablishmentInTransparentEntityArt224_2
  | negativeInterestNotAPaymentHgPct8
  | noPaymentEventYetArt224_3
  | dividendTaxedAtFiscalYearEndArt224_5
  | needsDividendDistributionFacts
  | invalidDividendDistributionFacts
  | incompatibleCategoryFacts
  | needsTransparentPermanentEstablishmentConfirmation
  | needsAntiAbuseOrEoiCheck
  | needsIndividualEuOrTreatyResidency
  | invalidPaymentMonthOrExchangeRate
deriving DecidableEq, Repr

/-- Inputs for `evalArt224WithholdingRatesGrossUpAndPayerDuty` (`Art. 224(1)-(4), (9)`). -/
structure Art224WithholdingFacts where
  category : Art223Cap1Category
  beneficiary : NonResidentBeneficiaryKind
  payerArrangement : Art224PayerArrangement
  transparentActivityCreatesRoPermanentEstablishment : Option Bool
  paymentEvent : Art224PaymentEventKind
  paymentYear : Nat
  paymentMonth : Nat
  agreedAmountCurrencyMinor : Nat
  bnrExchangeRateFourDecimals : Nat  -- 10000 = 1.0000 RON (e.g. 50000 = 5.0000 RON/EUR)
  dividendDistribution : Option DividendDistribution
  payerBearsTaxGrossUp : Bool
  individualResidentEuOrTreaty : Option Bool
  paidToNoEoiAccount : Option Bool
  artificialTransactionArt11_3 : Option Bool
  eligibleForChapterINetRegularization : Bool
deriving DecidableEq, Repr

/-- Result for `evalArt224WithholdingRatesGrossUpAndPayerDuty`. -/
structure Art224WithholdingResult where
  status : Art224WithholdingStatus
  liableWithholdingAgent : Art224LiableAgent
  withholdingTriggered : Option Bool
  appliedDomesticRatePct : Option Rat
  grossBaseCurrencyExactMinor : Option Rat
  withholdingCurrencyExactMinor : Option Rat
  netToBeneficiaryCurrencyExactMinor : Option Rat
  withholdingRonExactBani : Option Rat
  withholdingRonRoundedBani : Option Bani
  isFinalTaxArt224_9 : Option Bool
  d100NominalDueDay : Option Day
  d100AdjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art224WithholdingMissingFacts (f : Art224WithholdingFacts)
    (st : Art224WithholdingStatus) : List FactKey :=
  match st with
  | .needsTransparentPermanentEstablishmentConfirmation =>
      if f.transparentActivityCreatesRoPermanentEstablishment.isNone
      then [.inputFact "f_transparent_activity_creates_ro_permanent_establishment" []] else []
  | .needsDividendDistributionFacts =>
      if f.dividendDistribution.isNone then
        [.inputFact "f_dividend_distribution_distribution_date" [],
         .inputFact "f_dividend_distribution_statements_basis" [],
         .inputFact "f_dividend_distribution_payer_fiscal_year_start_month" []]
      else []
  | .needsAntiAbuseOrEoiCheck =>
      (if f.paidToNoEoiAccount.isNone then [.inputFact "f_paid_to_no_eoi_account" []] else []) ++
      (if f.artificialTransactionArt11_3.isNone then [.inputFact "f_artificial_transaction_art11_3" []] else [])
  | .needsIndividualEuOrTreatyResidency =>
      if f.individualResidentEuOrTreaty.isNone
      then [.inputFact "f_individual_resident_eu_or_treaty" []] else []
  | _ => []

/-- `Art. 224(1)-(4), (9)` & `HG 1/2016 pct. 7-9`: Establish payer/PE/designated-person withholding duties,
    exclude PE-generating transparent-entity members (`(2)`), test payment events including HG pct. 8 negative
    interest (`(3)`), apply the domestic rates (`50%` anti-abuse, `16%` general, `10%` EU/DTT individuals,
    dividends by distribution date `(4)`), refer dividends unpaid at fiscal year-end to `(5)`, compute exact
    standard or grossed-up WHT converted to RON at payment-day BNR rate, classify final vs regularizable tax (`(9)`), and compute D100 deadlines (incl. Dec 21 rule). -/
def evalArt224WithholdingRatesGrossUpAndPayerDuty (f : Art224WithholdingFacts) : Verdict Art224WithholdingResult :=
  let empty (st : Art224WithholdingStatus) (ag : Art224LiableAgent := .unresolved) (tr : Option Bool := none) :
      Art224WithholdingResult := {
    status := st
    liableWithholdingAgent := ag
    withholdingTriggered := tr
    appliedDomesticRatePct := none
    grossBaseCurrencyExactMinor := none
    withholdingCurrencyExactMinor := none
    netToBeneficiaryCurrencyExactMinor := none
    withholdingRonExactBani := none
    withholdingRonRoundedBani := none
    isFinalTaxArt224_9 := none
    d100NominalDueDay := none
    d100AdjustedDueDay := none
    missingFacts := art224WithholdingMissingFacts f st
  }
  let noRes (st : Art224WithholdingStatus) (ag : Art224LiableAgent := .unresolved) (tr : Option Bool := none) :
      Verdict Art224WithholdingResult := .value (empty st ag tr)
  if f.paymentYear < firstSupportedWithholdingYear then .blocked (.beforeCoverage (ymd firstSupportedWithholdingYear 1 1)) else
  match nominalDue25 f.paymentYear f.paymentMonth false with
  | none => noRes .invalidPaymentMonthOrExchangeRate
  | some (dueY, dueM, nomDay) =>
      if f.bnrExchangeRateFourDecimals == 0 then
        noRes .invalidPaymentMonthOrExchangeRate
      else if !categoryAdmitsBeneficiary f.category f.beneficiary ||
              (f.payerArrangement == .romanianPermanentEstablishmentOfNonresidentPayerHgPct7_2 && categoryRequiresResidentPayer f.category) ||
              (f.paymentEvent == .negativeInterestHgPct8 && f.category != .interestLitBC) then
        noRes .incompatibleCategoryFacts
      else
        match f.paymentEvent with
        | .negativeInterestHgPct8 =>
            noRes .negativeInterestNotAPaymentHgPct8 .noneNoWithholding (some false)
        | .noFundsAvailableYet =>
            noRes .noPaymentEventYetArt224_3 .noneNoWithholding (some false)
        | .fundsAvailableExtinguishingContract =>
            let agentStep : Except Art224WithholdingStatus Art224LiableAgent :=
              match f.payerArrangement with
              | .standardRomanianPayerArt224_1 => .ok .incomePayerArt224_1
              | .romanianPermanentEstablishmentOfNonresidentPayerHgPct7_2 => .ok .romanianPermanentEstablishmentPayerHgPct7_2
              | .transparentEntityInRomaniaArt224_2 =>
                  match f.transparentActivityCreatesRoPermanentEstablishment with
                  | none => .error .needsTransparentPermanentEstablishmentConfirmation
                  | some true => .error .noWithholdingNonresidentPermanentEstablishmentInTransparentEntityArt224_2
                  | some false => .ok .designatedPersonTransparentEntityArt224_2
            match agentStep with
            | .error .noWithholdingNonresidentPermanentEstablishmentInTransparentEntityArt224_2 =>
                noRes .noWithholdingNonresidentPermanentEstablishmentInTransparentEntityArt224_2 .noneNoWithholding (some false)
            | .error st => noRes st
            | .ok agent =>
                -- Check missing anti-abuse/EOI facts on 50%-eligible categories before computing rate
                let antiAbuseUnknown : Bool :=
                  isArt224_4_cEligible50Pct f.category &&
                  match f.paidToNoEoiAccount, f.artificialTransactionArt11_3 with
                  | some false, _ | _, some false | some true, some true => false
                  | _, _ => true
                if antiAbuseUnknown then
                  noRes .needsAntiAbuseOrEoiCheck agent
                else
                let monthEnd : Day := ymd f.paymentYear f.paymentMonth (daysInMonth f.paymentYear f.paymentMonth)
                match dividendTaxPoint f.category f.dividendDistribution monthEnd with
                | .needsDistributionFacts => noRes .needsDividendDistributionFacts agent
                | .invalidDistributionFacts => noRes .invalidDividendDistributionFacts agent
                | .blocked b => .blocked b
                | .taxedAtFiscalYearEnd r nextFY =>
                    let (y, m, _) := RoFiscal.Articles.TitleVI.civilYmdOfDay nextFY
                    .value { empty .dividendTaxedAtFiscalYearEndArt224_5 agent with
                      appliedDomesticRatePct := some (r * (100 : Rat))
                      d100NominalDueDay := some (ymd y m 25)
                      d100AdjustedDueDay := adjustedDue25 y.toNat m }
                | .taxedOnPayment dividendRate =>
                  match domesticArt224RateRat f.category f.beneficiary dividendRate
                          f.individualResidentEuOrTreaty f.paidToNoEoiAccount f.artificialTransactionArt11_3 with
                  | none => noRes .needsIndividualEuOrTreatyResidency agent
                  | some r =>
                      let rPctNat : Nat := (r * (100 : Rat)).num.toNat  -- Every domestic rate is a whole percentage.
                      let agreed : Rat := (f.agreedAmountCurrencyMinor : Rat)
                      let gross : Rat :=
                        if f.payerBearsTaxGrossUp then grossUpByPct f.agreedAmountCurrencyMinor rPctNat
                        else agreed
                      let taxCur : Rat := gross * r
                      let netCur : Rat := gross - taxCur
                      let taxRon : Rat := taxCur * (f.bnrExchangeRateFourDecimals : Rat) / (10000 : Rat)
                      let adj := adjustedDue25 dueY dueM
                      let st : Art224WithholdingStatus :=
                        match adj with
                        | some _ => .calculated
                        | none => .calculatedNominalOnlyOutsideCalendarRange
                      .value {
                        status := st
                        liableWithholdingAgent := agent
                        withholdingTriggered := some true
                        appliedDomesticRatePct := some (r * (100 : Rat))
                        grossBaseCurrencyExactMinor := some gross
                        withholdingCurrencyExactMinor := some taxCur
                        netToBeneficiaryCurrencyExactMinor := some netCur
                        withholdingRonExactBani := some taxRon
                        withholdingRonRoundedBani := some (roundHalfUpRat taxRon)
                        isFinalTaxArt224_9 := some
                          (!(f.eligibleForChapterINetRegularization && categoryHasNetOption f.category f.beneficiary))
                        d100NominalDueDay := some nomDay
                        d100AdjustedDueDay := adj
                        missingFacts := []
                      }

/-!
## 5. Art. 224(6), (7), (8) — Bank Deposit, Savings Instrument Renewal & Capitalized Interest Withholding
-/

/-- Taxable trigger event for bank / credit-institution interest (`Art. 224(6)-(8)`). -/
inductive Art224BankInterestTrigger where
  | accountOrDepositCreditArt224_6
  | certificateOrInstrumentRedemptionArt224_6
  | depositOrInstrumentRenewalArt224_7
  | capitalizedInterestCreditOrRedemptionArt224_8
  | capitalizedInterestConvertedToLoanOrCapitalArt224_8
  | accruedNotYetCreditedOrConverted
deriving DecidableEq, Repr

/-- Outcome status for `evalArt224BankAndCapitalizedInterestWithholding`. -/
inductive Art224BankInterestStatus where
  | withholdingDueMonthlyD100
  | withholdingDueNominalOnlyOutsideCalendarRange
  | noWithholdingTriggerYet
  | needsAntiAbuseOrEoiCheck
  | needsIndividualEuOrTreatyResidency
  | invalidTriggerMonthOrTreatyRate
deriving DecidableEq, Repr

/-- Inputs for `evalArt224BankAndCapitalizedInterestWithholding` (`Art. 224(6)-(8)`). -/
structure Art224BankInterestFacts where
  trigger : Art224BankInterestTrigger
  beneficiary : NonResidentBeneficiaryKind
  eventYear : Nat
  eventMonth : Nat
  interestGrossBani : Nat
  individualResidentEuOrTreaty : Option Bool
  paidToNoEoiAccount : Option Bool
  artificialTransactionArt11_3 : Option Bool
  validTreatyRatePct : Option Rat  -- if valid tax residency certificate presented at trigger
deriving DecidableEq, Repr

/-- Result for `evalArt224BankAndCapitalizedInterestWithholding`. -/
structure Art224BankInterestResult where
  status : Art224BankInterestStatus
  withholdingTriggered : Option Bool
  renewalTreatedAsNewDepositArt224_7 : Bool
  appliedRatePct : Option Rat
  withholdingExactBani : Option Rat
  withholdingRoundedBani : Option Bani
  d100NominalDueDay : Option Day
  d100AdjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art224BankInterestMissingFacts (f : Art224BankInterestFacts)
    (st : Art224BankInterestStatus) : List FactKey :=
  match st with
  | .needsAntiAbuseOrEoiCheck =>
      (if f.paidToNoEoiAccount.isNone then [.inputFact "f_paid_to_no_eoi_account" []] else []) ++
      (if f.artificialTransactionArt11_3.isNone then [.inputFact "f_artificial_transaction_art11_3" []] else [])
  | .needsIndividualEuOrTreatyResidency =>
      if f.individualResidentEuOrTreaty.isNone
      then [.inputFact "f_individual_resident_eu_or_treaty" []] else []
  | _ => []

/-- `Art. 224(6), (7), (8)` & `HG 1/2016 pct. 9(2)`: Trigger bank/credit-institution interest WHT on
    account credit, savings instrument redemption, deposit/instrument renewal (`(7)` assimilated to a new
    deposit/instrument), or capitalized interest credit/redemption/conversion into a loan or capital (`(8)`),
    enforcing 50% anti-abuse precedence over DTT, and binding monthly D100 & payment to the 25th of the
    following month (incl. Dec 21 rule). -/
def evalArt224BankAndCapitalizedInterestWithholding (f : Art224BankInterestFacts) : Verdict Art224BankInterestResult :=
  let isRenew : Bool := f.trigger == .depositOrInstrumentRenewalArt224_7
  let noRes (st : Art224BankInterestStatus) (tr : Option Bool := none) : Art224BankInterestResult := {
    status := st
    withholdingTriggered := tr
    renewalTreatedAsNewDepositArt224_7 := isRenew
    appliedRatePct := none
    withholdingExactBani := none
    withholdingRoundedBani := none
    d100NominalDueDay := none
    d100AdjustedDueDay := none
    missingFacts := art224BankInterestMissingFacts f st
  }
  if f.eventYear < firstSupportedWithholdingYear then .blocked (.beforeCoverage (ymd firstSupportedWithholdingYear 1 1)) else
  .value <|
  match nominalDue25 f.eventYear f.eventMonth false with
  | none => noRes .invalidTriggerMonthOrTreatyRate
  | some (dueY, dueM, nomDay) =>
      if f.validTreatyRatePct.any (fun p => !validPct p) then
        noRes .invalidTriggerMonthOrTreatyRate
      else if f.trigger == .accruedNotYetCreditedOrConverted then
        noRes .noWithholdingTriggerYet (some false)
      else
        let antiAbuseUnknown : Bool :=
          match f.paidToNoEoiAccount, f.artificialTransactionArt11_3 with
          | some false, _ | _, some false | some true, some true => false
          | _, _ => true
        if antiAbuseUnknown then
          noRes .needsAntiAbuseOrEoiCheck
        else
          match domesticArt224RateRat .interestLitBC f.beneficiary none
                  f.individualResidentEuOrTreaty f.paidToNoEoiAccount f.artificialTransactionArt11_3 with
          | none => noRes .needsIndividualEuOrTreatyResidency
          | some domR =>
              let is50 : Bool := f.paidToNoEoiAccount == some true && f.artificialTransactionArt11_3 == some true
              let effR : Rat :=
                if is50 then domR
                else
                  let trOpt := f.validTreatyRatePct.map (fun p => p / (100 : Rat))
                  mostFavorableRate domR trOpt none
              let taxEx : Rat := (f.interestGrossBani : Rat) * effR
              let adj := adjustedDue25 dueY dueM
              let st : Art224BankInterestStatus :=
                match adj with
                | some _ => .withholdingDueMonthlyD100
                | none => .withholdingDueNominalOnlyOutsideCalendarRange
              {
                status := st
                withholdingTriggered := some true
                renewalTreatedAsNewDepositArt224_7 := isRenew
                appliedRatePct := some (effR * (100 : Rat))
                withholdingExactBani := some taxEx
                withholdingRoundedBani := some (roundHalfUpRat taxEx)
                d100NominalDueDay := some nomDay
                d100AdjustedDueDay := adj
                missingFacts := []
              }

/-!
## 6. Art. 225(1)-(4) — EU/EEA Corporate Interest Treatment & Title II Net-Basis Regularization Option
-/

/-- Outcome status for `evalArt225EuEeaCorporateInterestAndNetOption`. -/
inductive Art225Status where
  | treatyRateAppliedAtSourceArt225_1
  | netRegularizationSettledArt225_2
  | netRegularizationLateCertSettledArt225_3
  | netRegularizationNoTreatyWithEoiSettledArt225_4
  | domesticArt224RateNoNetOptionNoEoiArt225_4
  | domesticArt224RateTreatyStateWithoutTimelyCertificate
  | noResidencyCertificateForNetOptionArt225_2_3
  | excludedChapterVInterestDirective
  | outsideArt225NotEuEeaLegalPerson
  | outsidePrescriptionPeriodHgPct12
  | needsTwoResidencyCertificatesHgPct12
  | needsPrescriptionCheckHgPct12
  | needsTreatyInterestRateArt225_1
  | needsChapterVCheck
  | needsEoiInstrumentCheckArt225_4
  | invalidTreatyRate
deriving DecidableEq, Repr

/-- Inputs for `evalArt225EuEeaCorporateInterestAndNetOption` (`Art. 225(1)-(4)`). -/
structure Art225Facts where
  isEuOrEeaLegalPerson : Bool
  coveredByChapterVInterestDirective : Option Bool
  hasTreatyWithRomania : Bool
  hasEoiInstrumentWithRomania : Option Bool
  validCertPresentedAtPayment : Bool
  validCertPresentedAfterRealization : Bool
  treatyInterestRatePct : Option Rat
  grossInterestBani : Nat
  deductibleExpensesBani : Nat
  electsNetRegularizationTitleII : Bool
  withholdingAlreadyWithheldBani : Nat
  twoCertsIncomeAndElectionYearAttachedHgPct12 : Option Bool
  withinPrescriptionPeriodHgPct12 : Option Bool
deriving DecidableEq, Repr

/-- Result for `evalArt225EuEeaCorporateInterestAndNetOption`. -/
structure Art225Result where
  status : Art225Status
  eligibleForTitleIINetOption : Option Bool
  initialWithholdingRatePct : Option Rat
  taxableProfitTitleIIBani : Option Nat
  titleIICit16ExactBani : Option Rat
  withholdingCreditedAsAdvanceCitBani : Option Nat
  remainingCitPayableExactBani : Option Rat
  excessWithholdingRefundableExactBani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art225MissingFacts (f : Art225Facts) (st : Art225Status) : List FactKey :=
  match st with
  | .needsChapterVCheck =>
      if f.coveredByChapterVInterestDirective.isNone
      then [.inputFact "f_covered_by_chapter_v_interest_directive" []] else []
  | .needsEoiInstrumentCheckArt225_4 =>
      if f.hasEoiInstrumentWithRomania.isNone
      then [.inputFact "f_has_eoi_instrument_with_romania" []] else []
  | .needsTreatyInterestRateArt225_1 =>
      if f.treatyInterestRatePct.isNone
      then [.inputFact "f_treaty_interest_rate_pct" []] else []
  | .needsPrescriptionCheckHgPct12 =>
      if f.withinPrescriptionPeriodHgPct12.isNone
      then [.inputFact "f_within_prescription_period_hg_pct12" []] else []
  | .needsTwoResidencyCertificatesHgPct12 =>
      if f.twoCertsIncomeAndElectionYearAttachedHgPct12.isNone
      then [.inputFact "f_two_certs_income_and_election_year_attached_hg_pct12" []] else []
  | _ => []

/-- `Art. 225(1)-(4)` & `HG 1/2016 pct. 12`: Evaluate EU/EEA corporate interest withholding (excluding
    Chapter V associated-company interest), treaty rate application under `(1)`, Title II `16%` net-basis
    regularization under `(2)`, late-certificate Art. 224 WHT credit under `(3)`, and non-DTT EU/EEA EOI
    net-basis regularization under `(4)` with exact CIT/credit/payable/refund conservation. -/
def evalArt225EuEeaCorporateInterestAndNetOption (f : Art225Facts) : Art225Result :=
  let noRes (st : Art225Status) (elig : Option Bool := none) (initR : Option Rat := none) : Art225Result := {
    status := st
    eligibleForTitleIINetOption := elig
    initialWithholdingRatePct := initR
    taxableProfitTitleIIBani := none
    titleIICit16ExactBani := none
    withholdingCreditedAsAdvanceCitBani := none
    remainingCitPayableExactBani := none
    excessWithholdingRefundableExactBani := none
    missingFacts := art225MissingFacts f st
  }
  if !f.isEuOrEeaLegalPerson then
    noRes .outsideArt225NotEuEeaLegalPerson (some false)
  else if f.treatyInterestRatePct.any (fun p => !validPct p) then
    noRes .invalidTreatyRate
  else
    match f.coveredByChapterVInterestDirective with
    | none => noRes .needsChapterVCheck
    | some true => noRes .excludedChapterVInterestDirective (some false)
    | some false =>
      let dom16 : Rat := (16 : Rat)
      let treatyAtSource : Bool := f.hasTreatyWithRomania && f.validCertPresentedAtPayment
      if treatyAtSource && f.treatyInterestRatePct.isNone then
        noRes .needsTreatyInterestRateArt225_1
      else
        let initRate : Rat :=
          match treatyAtSource, f.treatyInterestRatePct with
          | true, some tp => RatUtil.minRat dom16 tp
          | _, _ => dom16
        let settleNet (st : Art225Status) : Art225Result :=
          match f.withinPrescriptionPeriodHgPct12 with
          | none => noRes .needsPrescriptionCheckHgPct12 (some true) (some initRate)
          | some false => noRes .outsidePrescriptionPeriodHgPct12 (some false) (some initRate)
          | some true =>
              match f.twoCertsIncomeAndElectionYearAttachedHgPct12 with
              | some false | none => noRes .needsTwoResidencyCertificatesHgPct12 (some true) (some initRate)
              | some true =>
                  let profit : Nat := f.grossInterestBani - f.deductibleExpensesBani
                  let cit : Rat := (profit : Rat) * (16 / 100 : Rat)
                  let cred : Rat := (f.withholdingAlreadyWithheldBani : Rat)
                  let remPay : Rat := ratSubNonneg cit cred
                  let refund : Rat := ratSubNonneg cred cit
                  {
                    status := st
                    eligibleForTitleIINetOption := some true
                    initialWithholdingRatePct := some initRate
                    taxableProfitTitleIIBani := some profit
                    titleIICit16ExactBani := some cit
                    withholdingCreditedAsAdvanceCitBani := some f.withholdingAlreadyWithheldBani
                    remainingCitPayableExactBani := some remPay
                    excessWithholdingRefundableExactBani := some refund
                    missingFacts := []
                  }
        if f.hasTreatyWithRomania then
          if !f.electsNetRegularizationTitleII then
            if f.validCertPresentedAtPayment then
              noRes .treatyRateAppliedAtSourceArt225_1 (some true) (some initRate)
            else
              noRes .domesticArt224RateTreatyStateWithoutTimelyCertificate (some f.validCertPresentedAfterRealization) (some dom16)
          else if f.validCertPresentedAtPayment then
            settleNet .netRegularizationSettledArt225_2
          else if f.validCertPresentedAfterRealization then
            settleNet .netRegularizationLateCertSettledArt225_3
          else
            noRes .noResidencyCertificateForNetOptionArt225_2_3 (some false) (some dom16)
        else
          -- Art. 225(4): EU/EEA without DTT -> net-basis option requires EOI legal instrument!
          match f.hasEoiInstrumentWithRomania with
          | none => noRes .needsEoiInstrumentCheckArt225_4 none (some dom16)
          | some false => noRes .domesticArt224RateNoNetOptionNoEoiArt225_4 (some false) (some dom16)
          | some true =>
              if !f.electsNetRegularizationTitleII then
                noRes .domesticArt224RateNoNetOptionNoEoiArt225_4 (some true) (some dom16)
              else
                settleNet .netRegularizationNoTreatyWithEoiSettledArt225_4

/-!
## 7. Art. 230(1), (2), (2^1), (4) — DTT/EU Most-Favorable Rate, Certificate 60-Day Grace, Electronic Copy Custodian & Refund
-/

/-- Legal framework context for `Art. 230(2^1)` electronic certified-copy custodian identification. -/
inductive Art230ElectronicFilingContext where
  | notElectronicallyFiledToAnaf
  | withholdingIncomeAtSource
  | capitalGainsSecuritiesTransfer
  | permanentEstablishmentIncome
  | secondedNonresidentIndividual
deriving DecidableEq, Repr

/-- Statutory custodian of the original or legalized residence certificate (`Art. 230(2^1)`). -/
inductive Art230OriginalCustodian where
  | incomePayer
  | romanianSecuritiesIssuerEntity
  | romanianPermanentEstablishment
  | romanianHostEntityForSecondee
  | notApplicableDirectToPayer
deriving DecidableEq, Repr

/-- Certificate presentation form under `Art. 230(2)` and `Art. 230(2^1)`. -/
inductive Art230CertificateForm where
  | originalOrLegalizedWithRoTranslation
  | foreignElectronicOnlineOriginal
  | anafElectronicCertifiedCopyWithRoTranslationAndCustodianNote
  | missingOrUnverified
deriving DecidableEq, Repr

/-- Outcome status for `evalArt230TreatyEuRateCertAndRefund`. -/
inductive Art230CoordinationStatus where
  | treatyOrEuRateAppliedAtPayment
  | priorYearCertValidWithin60DayGraceArt230_2
  | lateCertReassessmentAndRefundArt230_2_4
  | domesticFallbackMissingCertOrBeneficialOwnerDeclaration
  | domestic50PctAntiAbuseOverridesTreatyArt224_4_c
  | lateCertOutsidePrescriptionPeriod
  | invalidElectronicCopyCustodianOrTranslationArt230_2_1
  | needsAntiAbuseOrEoiCheck
  | needsIndividualEuOrTreatyResidency
  | needsTreatyRateArt230_1
  | needsEuRateOrBeneficialOwnerDeclaration
  | needsPrescriptionCheckArt230_2
  | dividendTaxedAtFiscalYearEndArt224_5
  | needsDividendDistributionFacts
  | invalidDividendDistributionFacts
  | incompatibleCategoryFacts
  | invalidRates
deriving DecidableEq, Repr

/-- Inputs for `evalArt230TreatyEuRateCertAndRefund` (`Art. 230(1), (2), (2^1), (4)`). -/
structure Art230CoordinationFacts where
  category : Art223Cap1Category
  beneficiary : NonResidentBeneficiaryKind
  grossAmountBani : Nat
  paymentDay : Day
  dividendDistribution : Option DividendDistribution
  individualResidentEuOrTreaty : Option Bool
  paidToNoEoiAccount : Option Bool
  artificialTransactionArt11_3 : Option Bool
  hasTreatyWithRomania : Bool
  treatyRatePct : Option Rat
  inEuOrEquivalentAgreementState : Bool
  euDirectiveRatePct : Option Rat
  euBeneficialOwnerDeclarationComplete : Option Bool
  certificateForm : Art230CertificateForm
  certCoversIncomePeriod : Bool
  priorYearCertPresentedAndResidenceUnchanged : Bool
  presentedLateAfterPayment : Bool
  withinLegalPrescriptionPeriod : Option Bool
  electronicFilingContext : Art230ElectronicFilingContext
  withholdingAlreadyWithheldBani : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt230TreatyEuRateCertAndRefund`. -/
structure Art230CoordinationResult where
  status : Art230CoordinationStatus
  effectiveRatePct : Option Rat
  domesticRatePct : Option Rat
  reassessedTaxExactBani : Option Rat
  excessWithholdingRefundableArt230_4ExactBani : Option Rat
  gracePeriod60DaysAppliedArt230_2 : Bool
  requiredOriginalCustodianArt230_2_1 : Art230OriginalCustodian
  cpfRefundProcedureAppliesArt230_4 : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art230CoordMissingFacts (f : Art230CoordinationFacts)
    (st : Art230CoordinationStatus) : List FactKey :=
  match st with
  | .needsDividendDistributionFacts =>
      if f.dividendDistribution.isNone then
        [.inputFact "f_dividend_distribution_distribution_date" [],
         .inputFact "f_dividend_distribution_statements_basis" [],
         .inputFact "f_dividend_distribution_payer_fiscal_year_start_month" []]
      else []
  | .needsAntiAbuseOrEoiCheck =>
      (if f.paidToNoEoiAccount.isNone then [.inputFact "f_paid_to_no_eoi_account" []] else []) ++
      (if f.artificialTransactionArt11_3.isNone then [.inputFact "f_artificial_transaction_art11_3" []] else [])
  | .needsIndividualEuOrTreatyResidency =>
      if f.individualResidentEuOrTreaty.isNone
      then [.inputFact "f_individual_resident_eu_or_treaty" []] else []
  | .needsPrescriptionCheckArt230_2 =>
      if f.withinLegalPrescriptionPeriod.isNone
      then [.inputFact "f_within_legal_prescription_period" []] else []
  | .needsTreatyRateArt230_1 =>
      if f.treatyRatePct.isNone
      then [.inputFact "f_treaty_rate_pct" []] else []
  | .needsEuRateOrBeneficialOwnerDeclaration =>
      (if f.euBeneficialOwnerDeclarationComplete.isNone
       then [.inputFact "f_eu_beneficial_owner_declaration_complete" []] else []) ++
      (if f.euDirectiveRatePct.isNone
       then [.inputFact "f_eu_directive_rate_pct" []] else [])
  | _ => []

/-- Map `Art. 230(2^1)` electronic filing context to its exact statutory custodian of the original certificate. -/
def custodianForElectronicContext : Art230ElectronicFilingContext → Art230OriginalCustodian
  | .notElectronicallyFiledToAnaf => .notApplicableDirectToPayer
  | .withholdingIncomeAtSource => .incomePayer
  | .capitalGainsSecuritiesTransfer => .romanianSecuritiesIssuerEntity
  | .permanentEstablishmentIncome => .romanianPermanentEstablishment
  | .secondedNonresidentIndividual => .romanianHostEntityForSecondee

/-- Whether the presented certificate form is acceptable for its filing context. A foreign electronic certificate
    is itself the original (`Art. 230(2)`), so it stands in any context. A certified copy is accepted only on
    electronic filing with ANAF, and such a filing cannot carry a paper original (`Art. 230(2^1)`). -/
def certificateFormFitsContext (form : Art230CertificateForm) (ctx : Art230ElectronicFilingContext) : Bool :=
  match form, ctx with
  | .missingOrUnverified, _ | .foreignElectronicOnlineOriginal, _ => true
  | .originalOrLegalizedWithRoTranslation, c => c == .notElectronicallyFiledToAnaf
  | .anafElectronicCertifiedCopyWithRoTranslationAndCustodianNote, c => c != .notElectronicallyFiledToAnaf

/-- Income categories for which EU directives set a source-state rate: dividends, interest and royalties of companies. -/
def euLawMaySetRate (cat : Art223Cap1Category) (ben : NonResidentBeneficiaryKind) : Bool :=
  ben == .legalPerson && (cat == .dividendsLitA || cat == .interestLitBC || cat == .royaltiesLitDE)

/-- `Art. 230(1), (2), (2^1), (4)`: Select the most favorable rate across domestic `Art. 224(4)`, DTT, and
    EU law (including EU equivalent-measures agreement states), while preserving `Art. 224(4)(c)` 50%
    anti-abuse precedence; validate certificate form, `Art. 230(2)` 60-calendar-day start-of-year grace
    period, EU beneficial-owner declaration, `Art. 230(2^1)` electronic certified-copy custodian, and
    `Art. 230(4)` excess WHT refund under CPF. -/
def evalArt230TreatyEuRateCertAndRefund (f : Art230CoordinationFacts) : Verdict Art230CoordinationResult :=
  let cust := custodianForElectronicContext f.electronicFilingContext
  let noRes (st : Art230CoordinationStatus) (domOpt : Option Rat := none) : Verdict Art230CoordinationResult := .value {
    status := st
    effectiveRatePct := none
    domesticRatePct := domOpt
    reassessedTaxExactBani := none
    excessWithholdingRefundableArt230_4ExactBani := none
    gracePeriod60DaysAppliedArt230_2 := false
    requiredOriginalCustodianArt230_2_1 := cust
    cpfRefundProcedureAppliesArt230_4 := none
    missingFacts := art230CoordMissingFacts f st
  }
  if f.paymentDay < ymd firstSupportedWithholdingYear 1 1 then .blocked (.beforeCoverage (ymd firstSupportedWithholdingYear 1 1))
  else if f.treatyRatePct.any (fun p => !validPct p) || f.euDirectiveRatePct.any (fun p => !validPct p) then
    noRes .invalidRates
  else if !categoryAdmitsBeneficiary f.category f.beneficiary then
    noRes .incompatibleCategoryFacts
  else
  match dividendTaxPoint f.category f.dividendDistribution f.paymentDay with
  | .needsDistributionFacts => noRes .needsDividendDistributionFacts
  | .invalidDistributionFacts => noRes .invalidDividendDistributionFacts
  | .blocked b => .blocked b
  | .taxedAtFiscalYearEnd r _ => noRes .dividendTaxedAtFiscalYearEndArt224_5 (some (r * (100 : Rat)))
  | .taxedOnPayment dividendRate =>
    let antiAbuseUnknown : Bool :=
      isArt224_4_cEligible50Pct f.category &&
      match f.paidToNoEoiAccount, f.artificialTransactionArt11_3 with
      | some false, _ | _, some false | some true, some true => false
      | _, _ => true
    if antiAbuseUnknown then
      noRes .needsAntiAbuseOrEoiCheck
    else
      match domesticArt224RateRat f.category f.beneficiary dividendRate
              f.individualResidentEuOrTreaty f.paidToNoEoiAccount f.artificialTransactionArt11_3 with
      | none => noRes .needsIndividualEuOrTreatyResidency
      | some domR =>
          let domPct : Rat := domR * (100 : Rat)
          let is50 : Bool :=
            isArt224_4_cEligible50Pct f.category &&
            f.paidToNoEoiAccount == some true &&
            f.artificialTransactionArt11_3 == some true
          if is50 then
            let tax50 : Rat := (f.grossAmountBani : Rat) * domR
            let refund : Rat := ratSubNonneg (f.withholdingAlreadyWithheldBani : Rat) tax50
            .value {
              status := .domestic50PctAntiAbuseOverridesTreatyArt224_4_c
              effectiveRatePct := some domPct
              domesticRatePct := some domPct
              reassessedTaxExactBani := some tax50
              excessWithholdingRefundableArt230_4ExactBani := some refund
              gracePeriod60DaysAppliedArt230_2 := false
              requiredOriginalCustodianArt230_2_1 := cust
              cpfRefundProcedureAppliesArt230_4 := some (refund > 0)
              missingFacts := []
            }
          else if !certificateFormFitsContext f.certificateForm f.electronicFilingContext then
            noRes .invalidElectronicCopyCustodianOrTranslationArt230_2_1 (some domPct)
          else
            let certFormOk : Bool := f.certificateForm != .missingOrUnverified
            let inGrace60 : Bool :=
              certFormOk && !f.presentedLateAfterPayment &&
              f.priorYearCertPresentedAndResidenceUnchanged &&
              dayOfYearForDay f.paymentDay ≥ 1 &&
              dayOfYearForDay f.paymentDay ≤ 60
            let certValidAtPayment : Bool := (certFormOk && f.certCoversIncomePeriod && !f.presentedLateAfterPayment) || inGrace60
            let certValidLate : Bool := certFormOk && f.certCoversIncomePeriod && f.presentedLateAfterPayment
            if certValidLate && f.withinLegalPrescriptionPeriod == some false then
              noRes .lateCertOutsidePrescriptionPeriod (some domPct)
            else if !certValidAtPayment && !certValidLate then
              let taxDom : Rat := (f.grossAmountBani : Rat) * domR
              let refund : Rat := ratSubNonneg (f.withholdingAlreadyWithheldBani : Rat) taxDom
              .value {
                status := .domesticFallbackMissingCertOrBeneficialOwnerDeclaration
                effectiveRatePct := some domPct
                domesticRatePct := some domPct
                reassessedTaxExactBani := some taxDom
                excessWithholdingRefundableArt230_4ExactBani := some refund
                gracePeriod60DaysAppliedArt230_2 := false
                requiredOriginalCustodianArt230_2_1 := cust
                cpfRefundProcedureAppliesArt230_4 := some (refund > 0)
                missingFacts := []
              }
            else if certValidLate && f.withinLegalPrescriptionPeriod.isNone then
              noRes .needsPrescriptionCheckArt230_2 (some domPct)
            else if f.hasTreatyWithRomania && f.treatyRatePct.isNone then
              noRes .needsTreatyRateArt230_1 (some domPct)
            else
              let dttRatOpt : Option Rat :=
                if f.hasTreatyWithRomania then f.treatyRatePct.map (fun p => p / (100 : Rat)) else none
              let withoutEu : Rat := mostFavorableRate domR dttRatOpt none
              -- An unanswered EU fact matters only when EU law could still lower the rate.
              let euCouldLower : Bool :=
                f.inEuOrEquivalentAgreementState &&
                match f.euDirectiveRatePct with
                | some p => p / (100 : Rat) < withoutEu
                | none => euLawMaySetRate f.category f.beneficiary && 0 < withoutEu
              if euCouldLower && (f.euBeneficialOwnerDeclarationComplete.isNone ||
                  (f.euBeneficialOwnerDeclarationComplete == some true && f.euDirectiveRatePct.isNone)) then
                noRes .needsEuRateOrBeneficialOwnerDeclaration (some domPct)
              else
              let euRatOpt : Option Rat :=
                if f.inEuOrEquivalentAgreementState && f.euBeneficialOwnerDeclarationComplete == some true then
                  f.euDirectiveRatePct.map (fun p => p / (100 : Rat))
                else none
              let effR : Rat := mostFavorableRate domR dttRatOpt euRatOpt
              let reassessed : Rat := (f.grossAmountBani : Rat) * effR
              let refund : Rat := ratSubNonneg (f.withholdingAlreadyWithheldBani : Rat) reassessed
              let st : Art230CoordinationStatus :=
                if certValidLate then .lateCertReassessmentAndRefundArt230_2_4
                else if inGrace60 then .priorYearCertValidWithin60DayGraceArt230_2
                else .treatyOrEuRateAppliedAtPayment
              .value {
                status := st
                effectiveRatePct := some (effR * (100 : Rat))
                domesticRatePct := some domPct
                reassessedTaxExactBani := some reassessed
                excessWithholdingRefundableArt230_4ExactBani := some refund
                gracePeriod60DaysAppliedArt230_2 := inGrace60
                requiredOriginalCustodianArt230_2_1 := cust
                cpfRefundProcedureAppliesArt230_4 := some (refund > 0)
                missingFacts := []
              }

/-!
## 8. Art. 230(3), (5), (6)-(9) — Broker Securities Duties (Art. 97(8^1)), 183-Day Arrival Questionnaire & Delegated Templates
-/

/-- Delegated secondary-legislation residence form / notification category (`Art. 230(6)-(9)`). -/
inductive Art230DelegatedFormKind where
  | noneDelegatedFormRequested
  | roResidenceCertificateAndForeignDocDeadlineArt230_6
  | individualArrivalDepartureQuestionnaireArt230_7
  | foreignLegalPersonPoemQuestionnaireArt230_8
  | residenceConditionNotificationsArt230_9
deriving DecidableEq, Repr

/-- Outcome status for `evalArt230BrokerResidenceAndTemplates`. -/
inductive Art230BrokerResidenceStatus where
  | brokerWithholdsArt97_8_1AndReports
  | brokerWithholdsNominalOnlyOutsideCalendarRange
  | noBrokerWithholdingTreatyResidenceProvedArt230_5_d
  | brokerDefinitiveLossNoWithholdingStillReports
  | needsTreatyResidenceProofStatus
  | invalidTransferMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt230BrokerResidenceAndTemplates` (`Art. 230(3), (5), (6)-(9)`). -/
structure Art230BrokerResidenceFacts where
  transferYear : Nat
  transferMonth : Nat
  nonresidentHasRomanianNif : Bool
  provesTreatyStateResidence : Option Bool
  saleProceedsBani : Nat
  weightedAvgFiscalValueBani : Nat
  holdingDays : Nat
  stayDaysInRomania12Months : Nat
  delegatedFormRequested : Art230DelegatedFormKind
deriving DecidableEq, Repr

/-- Result for `evalArt230BrokerResidenceAndTemplates`. -/
structure Art230BrokerResidenceResult where
  status : Art230BrokerResidenceStatus
  brokerMustRequestNifArt230_5_a : Bool
  brokerMustRetainCertAndRoTranslationArt230_5_b : Option Bool
  transactionGainOrLossBani : Int
  art97_8_1WithholdingRatePct : Option Nat
  withholdingDueExactBani : Option Rat
  withholdingDueRoundedBani : Option Bani
  withholdingD100NominalDueDay : Option Day
  withholdingD100AdjustedDueDay : Option Day
  brokerFebStatementNominalDayArt230_5_e : Option Day
  brokerFebStatementAdjustedDayArt230_5_e : Option Day
  brokerMustFileAnnualD205Art230_5_f : Option Bool
  arrivalQuestionnaireRequiredArt230_3 : Bool
  delegatedTemplateGovernedByNormsArt230_6_9 : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- `Art. 230(3), (5), (6)-(9)` & `Art. 97(8^1)-(8^5)`: Evaluate all six `Art. 96^1(1)` broker obligations
    for nonresident individuals (NIF request `(a)`, certificate retention `(b)`, weighted-average gain/loss `(c)`,
    `Art. 97(8^1)` WHT (`1%`/`3%` for 2025 transfers, `3%`/`6%` from 2026, split at 365 days) when no DTT residence proof `(d)` due 25th of next
    month, end-of-February annual statement `(e)` leap-year & CPF Art. 75 adjusted, mandatory annual D205 `(f)`),
    plus `Art. 230(3)` `> 183`-day arrival questionnaire trigger and `Art. 230(6)-(9)` delegated form routing. -/
def evalArt230BrokerResidenceAndTemplates
    (f : Art230BrokerResidenceFacts) : Verdict Art230BrokerResidenceResult :=
  let gainInt : Int := (f.saleProceedsBani : Int) - (f.weightedAvgFiscalValueBani : Int)
  let arrivalReq : Bool := f.stayDaysInRomania12Months > 183
  let delegatedNorm : Bool := f.delegatedFormRequested != .noneDelegatedFormRequested
  let (febNom, febAdj) := febStatementDueDatesForYear f.transferYear
  let noDeadline (st : Art230BrokerResidenceStatus) : Art230BrokerResidenceResult := {
      status := st
      brokerMustRequestNifArt230_5_a := !f.nonresidentHasRomanianNif
      brokerMustRetainCertAndRoTranslationArt230_5_b := none
      transactionGainOrLossBani := gainInt
      art97_8_1WithholdingRatePct := none
      withholdingDueExactBani := none
      withholdingDueRoundedBani := none
      withholdingD100NominalDueDay := none
      withholdingD100AdjustedDueDay := none
      brokerFebStatementNominalDayArt230_5_e := none
      brokerFebStatementAdjustedDayArt230_5_e := none
      brokerMustFileAnnualD205Art230_5_f := none
      arrivalQuestionnaireRequiredArt230_3 := arrivalReq
      delegatedTemplateGovernedByNormsArt230_6_9 := delegatedNorm
      missingFacts := []
    }
  if f.transferYear < firstSupportedWithholdingYear then .blocked (.beforeCoverage (ymd firstSupportedWithholdingYear 1 1)) else
  .value <|
  match nominalDue25 f.transferYear f.transferMonth false with
  | none => noDeadline .invalidTransferMonth
  | some (dueY, dueM, nomDay) =>
      match f.provesTreatyStateResidence with
      | none => {
          status := .needsTreatyResidenceProofStatus
          brokerMustRequestNifArt230_5_a := !f.nonresidentHasRomanianNif
          brokerMustRetainCertAndRoTranslationArt230_5_b := none
          transactionGainOrLossBani := gainInt
          art97_8_1WithholdingRatePct := none
          withholdingDueExactBani := none
          withholdingDueRoundedBani := none
          withholdingD100NominalDueDay := none
          withholdingD100AdjustedDueDay := none
          brokerFebStatementNominalDayArt230_5_e := some febNom
          brokerFebStatementAdjustedDayArt230_5_e := febAdj
          brokerMustFileAnnualD205Art230_5_f := some true
          arrivalQuestionnaireRequiredArt230_3 := arrivalReq
          delegatedTemplateGovernedByNormsArt230_6_9 := delegatedNorm
          missingFacts := [.inputFact "f_proves_treaty_state_residence" []]
        }
      | some true => {
          status := .noBrokerWithholdingTreatyResidenceProvedArt230_5_d
          brokerMustRequestNifArt230_5_a := !f.nonresidentHasRomanianNif
          brokerMustRetainCertAndRoTranslationArt230_5_b := some true
          transactionGainOrLossBani := gainInt
          art97_8_1WithholdingRatePct := none
          withholdingDueExactBani := some 0
          withholdingDueRoundedBani := some 0
          withholdingD100NominalDueDay := none
          withholdingD100AdjustedDueDay := none
          brokerFebStatementNominalDayArt230_5_e := some febNom
          brokerFebStatementAdjustedDayArt230_5_e := febAdj
          brokerMustFileAnnualD205Art230_5_f := some true
          arrivalQuestionnaireRequiredArt230_3 := arrivalReq
          delegatedTemplateGovernedByNormsArt230_6_9 := delegatedNorm
          missingFacts := []
        }
      | some false =>
          if gainInt ≤ 0 then {
            status := .brokerDefinitiveLossNoWithholdingStillReports
            brokerMustRequestNifArt230_5_a := !f.nonresidentHasRomanianNif
            brokerMustRetainCertAndRoTranslationArt230_5_b := some false
            transactionGainOrLossBani := gainInt
            art97_8_1WithholdingRatePct := none
            withholdingDueExactBani := some 0
            withholdingDueRoundedBani := some 0
            withholdingD100NominalDueDay := none
            withholdingD100AdjustedDueDay := none
            brokerFebStatementNominalDayArt230_5_e := some febNom
            brokerFebStatementAdjustedDayArt230_5_e := febAdj
            brokerMustFileAnnualD205Art230_5_f := some true
            arrivalQuestionnaireRequiredArt230_3 := arrivalReq
            delegatedTemplateGovernedByNormsArt230_6_9 := delegatedNorm
            missingFacts := []
          }
          else
            let ratePct : Nat :=
              (RoFiscal.Articles.CapitalGains.brokerWithholdingRate (ymd f.transferYear f.transferMonth 1) f.holdingDays).num
            let gainNat : Nat := gainInt.toNat
            let taxEx : Rat := ((gainNat * ratePct : Nat) : Rat) / (100 : Rat)
            let adj := adjustedDue25 dueY dueM
            {
              status :=
                if adj.isSome && febAdj.isSome then .brokerWithholdsArt97_8_1AndReports
                else .brokerWithholdsNominalOnlyOutsideCalendarRange
              brokerMustRequestNifArt230_5_a := !f.nonresidentHasRomanianNif
              brokerMustRetainCertAndRoTranslationArt230_5_b := some false
              transactionGainOrLossBani := gainInt
              art97_8_1WithholdingRatePct := some ratePct
              withholdingDueExactBani := some taxEx
              withholdingDueRoundedBani := some (roundHalfUpRat taxEx)
              withholdingD100NominalDueDay := some nomDay
              withholdingD100AdjustedDueDay := adj
              brokerFebStatementNominalDayArt230_5_e := some febNom
              brokerFebStatementAdjustedDayArt230_5_e := febAdj
              brokerMustFileAnnualD205Art230_5_f := some true
              arrivalQuestionnaireRequiredArt230_3 := arrivalReq
              delegatedTemplateGovernedByNormsArt230_6_9 := delegatedNorm
              missingFacts := []
            }

/-!
## 9. Universal Invariants & Kernel-Verified Concrete Examples
-/

/-- Universal `Art. 224` gross-up conservation: `grossUp(net, r) - grossUp(net, r) * r = net` whenever `1 - r ≠ 0`. -/
theorem art224_grossup_net_conservation (net r : Rat) (hr : 1 - r ≠ 0) :
    grossUpAmount net r - grossUpAmount net r * r = net := by
  unfold grossUpAmount
  have h1 : net / (1 - r) - net / (1 - r) * r = net / (1 - r) * (1 - r) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_one, Rat.mul_neg]
  rw [h1, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hr, Rat.mul_one]

/-- Universal `Art. 230(1)` most-favorable-rate bound: selected rate is NEVER higher than domestic rate. -/
theorem art230_1_most_favorable_le_domestic (dom : Rat) (dttOpt euOpt : Option Rat) :
    mostFavorableRate dom dttOpt euOpt ≤ dom := by
  have hmin : ∀ a b : Rat, RatUtil.minRat a b ≤ a := RatUtil.minRat_le_left
  unfold mostFavorableRate
  cases dttOpt <;> cases euOpt <;> dsimp
  · exact Rat.le_refl
  · exact hmin dom _
  · exact hmin dom _
  · exact Rat.le_trans (hmin _ _) (hmin dom _)

/-- Universal `Art. 224(4)(c)` 50% anti-abuse precedence: any `50%`-eligible category paid to a no-EOI
    account in an artificial transaction ALWAYS gets `50%`, even with a 0% DTT or EU rate. -/
theorem art224_4_c_50pct_antiabuse_precedence (f : RoFiscal.Articles.Art223_230.Art230CoordinationFacts)
    (helig : isArt224_4_cEligible50Pct f.category = true)
    (hnoeoi : f.paidToNoEoiAccount = some true)
    (hart : f.artificialTransactionArt11_3 = some true)
    (hday : ¬ f.paymentDay < ymd firstSupportedWithholdingYear 1 1)
    (hr1 : f.treatyRatePct.any (fun p => !validPct p) = false)
    (hr2 : f.euDirectiveRatePct.any (fun p => !validPct p) = false) :
    Core.Verdict.map (·.status) (evalArt230TreatyEuRateCertAndRefund f) =
      .value .domestic50PctAntiAbuseOverridesTreatyArt224_4_c ∧
    Core.Verdict.map (·.effectiveRatePct) (evalArt230TreatyEuRateCertAndRefund f) = .value (some (50 : Rat)) := by
  have hdiv : f.category ≠ .dividendsLitA := by intro h; simp [h, isArt224_4_cEligible50Pct] at helig
  have hdir : f.category ≠ .foreignCorpDirectorLitJ := by intro h; simp [h, isArt224_4_cEligible50Pct] at helig
  simp [evalArt230TreatyEuRateCertAndRefund, categoryAdmitsBeneficiary, dividendTaxPoint, domesticArt224RateRat,
    helig, hnoeoi, hart, hday, hr1, hr2, hdiv, hdir, Core.Verdict.map]
  decide +kernel

/-- Universal `Art. 230(4)` refund conservation: when `reassessed ≤ withheld`, `reassessed + refund = withheld`. -/
theorem art230_4_refund_conservation (reassessed withheld : Rat) (h : reassessed ≤ withheld) :
    reassessed + ratSubNonneg withheld reassessed = withheld := by
  rw [ratSubNonneg, RatUtil.subNonneg_of_ge h, Rat.add_comm, Rat.sub_add_cancel]

/-- Kernel-verified concrete regression suite across all six Arts. 223, 224, 225, and 230 evaluators. -/
theorem art223_230_core_examples :
    -- 1. Art. 223(1)(o): liquidation distributions 100k, contrib 20k, fiscal value 30k -> gross excess 80k, taxable excess 70k
    let eLiq := evalArt223SourceRoutingAndLiquidation
      ⟨.cap1LiquidationOrCapReductionLitO, .legalPerson, some true, none, none, none, none, none, none, none, some 10000000, some 2000000, some 3000000, some false, none, none⟩
    -- 2. Art. 223(3): fiduciary administration of Title IV income -> fiduciary fulfills nonresident settlor's duties
    let eFid := evalArt223SourceRoutingAndLiquidation
      ⟨.fiduciaryAdminIncomeArt223_3, .individual, none, none, none, none, none, none, none, some .titleIVIndividualNature, none, none, none, none, none, none⟩
    -- 3. Art. 223(4): foreign-payer artist performing in Romania -> Title IV self-assessment
    let eArt4 := evalArt223SourceRoutingAndLiquidation
      ⟨.cap1SportsEntertainmentLitH, .individual, some false, some false, some true, none, none, none, some true, none, none, none, none, none, none, none⟩
    -- 4. Art. 224(1),(4)(b),(9) gross-up: 9,000 EUR net dividend distributed and paid in Nov 2025 at 10% -> gross 10,000 EUR, tax 1,000 EUR, at BNR 5.0000 = 5,000 RON, D100 due 2025-12-19
    let eGrossUp := evalArt224WithholdingRatesGrossUpAndPayerDuty
      ⟨.dividendsLitA, .legalPerson, .standardRomanianPayerArt224_1, none, .fundsAvailableExtinguishingContract, 2025, 11, 900000, 50000,
        some ⟨ymd 2025 11 10, .annualStatements, 1⟩, true, none, none, none, false⟩
    -- 5. Art. 224(2): transparent entity member with RO PE -> NO withholding; without PE -> designated person withholds!
    let eTransPe := evalArt224WithholdingRatesGrossUpAndPayerDuty
      ⟨.servicesInRomaniaLitK, .legalPerson, .transparentEntityInRomaniaArt224_2, some true, .fundsAvailableExtinguishingContract, 2026, 6, 1000000, 10000, none, false, none, some false, some false, false⟩
    -- 6. Art. 224(7) & (8): bank deposit renewal in Nov 2025, 10,000 lei interest to EU individual (10%) -> 1,000 lei, renewal=true, D100 due 2025-12-19!
    let eBank := evalArt224BankAndCapitalizedInterestWithholding
      ⟨.depositOrInstrumentRenewalArt224_7, .individual, 2025, 11, 1000000, some true, some false, some false, none⟩
    -- 7. Art. 225(2): EU corp interest 100k, deductible expenses 60k -> profit 40k -> CIT 16% = 6,400; WHT 10,000 -> refund 3,600!
    let e225 := evalArt225EuEeaCorporateInterestAndNetOption
      ⟨true, some false, true, some true, true, false, some 10, 10000000, 6000000, true, 1000000, some true, some true⟩
    -- 8. Art. 230(1),(2),(4): payment on 2026-02-15 (day 46 <= 60!) using prior-year cert, EU equivalent state 0% vs DTT 5% vs domestic 16% -> 0% applied under 60-day grace!
    let e230Grace := evalArt230TreatyEuRateCertAndRefund
      ⟨.interestLitBC, .legalPerson, 10000000, ymd 2026 2 15, none, none, some false, some false, true, some 5, true, some 0, some true, .originalOrLegalizedWithRoTranslation, false, true, false, some true, .notElectronicallyFiledToAnaf, 0⟩
    -- 9. Art. 230(3) & (5): broker sale Nov 2026, gain 50,000 lei, held 200 days (< 365 -> 6% = 3,000 lei), no DTT cert, 184 days in RO -> arrival questionnaire=true, D100 2026-12-21, Feb stmt 2027-03-01!
    let e230Brk := evalArt230BrokerResidenceAndTemplates
      ⟨2026, 11, false, some false, 15000000, 10000000, 200, 184, .individualArrivalDepartureQuestionnaireArt230_7⟩
    Core.Verdict.map (·.liquidationGrossExcessBani) eLiq = .value (some 8000000) ∧
    Core.Verdict.map (·.liquidationTaxableExcessOverFiscalValueBani) eLiq = .value (some 7000000) ∧
    Core.Verdict.map (·.obligatedParty) eFid = .value .fiduciaryForNonresidentSettlorArt223_3 ∧
    Core.Verdict.map (·.status) eArt4 = .value .routedForeignPayerArtistOrAthleteArt223_4 ∧
    Core.Verdict.map (·.taxRegime) eArt4 = .value .titleIVIndividualIncomeTax ∧
    Core.Verdict.map (·.grossBaseCurrencyExactMinor) eGrossUp = .value (some (1000000 : Rat)) ∧
    Core.Verdict.map (·.withholdingRonExactBani) eGrossUp = .value (some (500000 : Rat)) ∧
    Core.Verdict.map (·.isFinalTaxArt224_9) eGrossUp = .value (some true) ∧
    Core.Verdict.map (·.d100AdjustedDueDay) eGrossUp = .value (some (ymd 2025 12 19)) ∧
    Core.Verdict.map (·.status) eTransPe = .value (.noWithholdingNonresidentPermanentEstablishmentInTransparentEntityArt224_2) ∧
    Core.Verdict.map (·.renewalTreatedAsNewDepositArt224_7) eBank = .value (true) ∧
    Core.Verdict.map (·.withholdingExactBani) eBank = .value (some (100000 : Rat)) ∧
    Core.Verdict.map (·.d100AdjustedDueDay) eBank = .value (some (ymd 2025 12 19)) ∧
    e225.status = .netRegularizationSettledArt225_2 ∧
    e225.titleIICit16ExactBani = some (640000 : Rat) ∧
    e225.excessWithholdingRefundableExactBani = some (360000 : Rat) ∧
    Core.Verdict.map (·.status) e230Grace = .value (.priorYearCertValidWithin60DayGraceArt230_2) ∧
    Core.Verdict.map (·.effectiveRatePct) e230Grace = .value (some 0) ∧
    Core.Verdict.map (·.gracePeriod60DaysAppliedArt230_2) e230Grace = .value (true) ∧
    Core.Verdict.map (·.art97_8_1WithholdingRatePct) e230Brk = .value (some 6) ∧
    Core.Verdict.map (·.withholdingDueExactBani) e230Brk = .value (some (300000 : Rat)) ∧
    Core.Verdict.map (·.arrivalQuestionnaireRequiredArt230_3) e230Brk = .value (true) ∧
    Core.Verdict.map (·.withholdingD100AdjustedDueDay) e230Brk = .value (some (ymd 2026 12 21)) ∧
    Core.Verdict.map (·.brokerFebStatementAdjustedDayArt230_5_e) e230Brk = .value (some (ymd 2027 3 1)) := by
  decide +kernel

/-- `Legea 141/2025 Art. VII(1)(h), (2)` and `OUG 156/2024 Art. LXV(5)`: the dividend rate follows the
    distribution and its statements, and a dividend unpaid at fiscal year-end is taxed under `Art. 224(5)`. -/
theorem dividend_rate_follows_distribution :
    let pay (y m : Nat) (d : DividendDistribution) := evalArt224WithholdingRatesGrossUpAndPayerDuty
      ⟨.dividendsLitA, .legalPerson, .standardRomanianPayerArt224_1, none, .fundsAvailableExtinguishingContract, y, m,
        1000000, 10000, some d, false, none, none, none, true⟩
    Core.Verdict.map (·.appliedDomesticRatePct) (pay 2025 11 ⟨ymd 2025 11 10, .annualStatements, 1⟩) = .value (some 10) ∧
    Core.Verdict.map (·.appliedDomesticRatePct) (pay 2026 11 ⟨ymd 2026 11 10, .annualStatements, 1⟩) = .value (some 16) ∧
    Core.Verdict.map (·.appliedDomesticRatePct) (pay 2026 3 ⟨ymd 2026 3 10, .interimStatements 2025, 1⟩) = .value (some 10) ∧
    Core.Verdict.map (·.appliedDomesticRatePct) (pay 2025 3 ⟨ymd 2025 3 10, .interimStatements 2024, 1⟩) = .value (some 8) ∧
    -- Modified fiscal year from 1 July: the 16% rate starts on 2026-07-01.
    Core.Verdict.map (·.appliedDomesticRatePct) (pay 2026 6 ⟨ymd 2026 6 30, .annualStatements, 7⟩) = .value (some 10) ∧
    Core.Verdict.map (·.appliedDomesticRatePct) (pay 2026 7 ⟨ymd 2026 7 1, .annualStatements, 7⟩) = .value (some 16) ∧
    -- Distributed in December 2025 and paid in March 2026: 10%, due 25 January 2026 (a Sunday), no amount settled here.
    Core.Verdict.map (·.status) (pay 2026 3 ⟨ymd 2025 12 20, .annualStatements, 1⟩) = .value (.dividendTaxedAtFiscalYearEndArt224_5) ∧
    Core.Verdict.map (·.appliedDomesticRatePct) (pay 2026 3 ⟨ymd 2025 12 20, .annualStatements, 1⟩) = .value (some 10) ∧
    Core.Verdict.map (·.withholdingRonExactBani) (pay 2026 3 ⟨ymd 2025 12 20, .annualStatements, 1⟩) = .value (none) ∧
    Core.Verdict.map (·.d100AdjustedDueDay) (pay 2026 3 ⟨ymd 2025 12 20, .annualStatements, 1⟩) = .value (some (ymd 2026 1 26)) ∧
    -- Payment before distribution, and interim statements of a later year, are contradictory.
    Core.Verdict.map (·.status) (pay 2026 3 ⟨ymd 2026 4 1, .annualStatements, 1⟩) = .value (.invalidDividendDistributionFacts) ∧
    Core.Verdict.map (·.status) (pay 2025 11 ⟨ymd 2025 11 10, .interimStatements 2026, 1⟩) = .value (.invalidDividendDistributionFacts) ∧
    -- Chapter I offers no net option for dividends, whatever eligibility is claimed.
    Core.Verdict.map (·.isFinalTaxArt224_9) (pay 2026 11 ⟨ymd 2026 11 10, .annualStatements, 1⟩) = .value (some true) := by
  decide +kernel

/-- `Legea 239/2025 Art. XII pct. 12`: broker rates are `1%`/`3%` for 2025 transfers and `3%`/`6%` from 2026. -/
theorem broker_rate_follows_transfer_year :
    let sale (y held : Nat) := evalArt230BrokerResidenceAndTemplates
      ⟨y, 6, true, some false, 15000000, 10000000, held, 100, .noneDelegatedFormRequested⟩
    Core.Verdict.map (·.art97_8_1WithholdingRatePct) (sale 2025 365) = .value (some 1) ∧
    Core.Verdict.map (·.art97_8_1WithholdingRatePct) (sale 2025 364) = .value (some 3) ∧
    Core.Verdict.map (·.art97_8_1WithholdingRatePct) (sale 2026 365) = .value (some 3) ∧
    Core.Verdict.map (·.art97_8_1WithholdingRatePct) (sale 2026 364) = .value (some 6) ∧
    sale 2024 364 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    Core.Verdict.map (·.status) (sale 2033 364) = .value (.brokerWithholdsNominalOnlyOutsideCalendarRange) := by
  decide +kernel

/-- Without a presented certificate no treaty or EU rate is granted (`Art. 230(2)`), in the 60-day window or outside it. -/
theorem art230_2_no_relief_without_certificate (f : Art230CoordinationFacts)
    (h : f.certificateForm = .missingOrUnverified) :
    ∀ r, evalArt230TreatyEuRateCertAndRefund f = .value r →
      r.effectiveRatePct = none ∨ r.effectiveRatePct = r.domesticRatePct := by
  intro r hr
  unfold evalArt230TreatyEuRateCertAndRefund at hr
  simp [h, certificateFormFitsContext] at hr
  repeat' split at hr
  all_goals (try simp at hr)
  all_goals subst hr; simp

/-- Unknown evidence is reported as missing, and contradictory facts are rejected, across the four articles. -/
theorem missing_evidence_is_never_resolved_by_default :
    let interest : Art230CoordinationFacts :=
      ⟨.interestLitBC, .legalPerson, 10000000, ymd 2026 6 10, none, none, some false, some false, true, some (5 / 2), false,
        none, none, .originalOrLegalizedWithRoTranslation, true, false, false, none, .notElectronicallyFiledToAnaf, 1600000⟩
    let inGrace := { interest with paymentDay := ymd 2026 2 15, certCoversIncomePeriod := false,
                                   priorYearCertPresentedAndResidenceUnchanged := true }
    let inEu := { interest with inEuOrEquivalentAgreementState := true }
    let corporate : Art225Facts :=
      ⟨true, some false, true, none, true, false, some (25 / 2), 10000000, 6000000, true, 1250000, some true, some true⟩
    let liquidation : Art223RoutingFacts :=
      ⟨.cap1LiquidationOrCapReductionLitO, .legalPerson, some true, none, none, none, none, none, none, none,
        some 10000000, some 2000000, some 50000000, some false, none, none⟩
    -- Art. 230(2), (4): fractional treaty rate, 60-day window, limitation period and EU facts.
    Core.Verdict.map (·.effectiveRatePct) (evalArt230TreatyEuRateCertAndRefund interest) = .value (some (5 / 2)) ∧
    Core.Verdict.map (·.status) (evalArt230TreatyEuRateCertAndRefund inGrace) = .value (.priorYearCertValidWithin60DayGraceArt230_2) ∧
    Core.Verdict.map (·.status) (evalArt230TreatyEuRateCertAndRefund { inGrace with paymentDay := ymd 2026 3 1 }) =
      .value (.priorYearCertValidWithin60DayGraceArt230_2) ∧
    Core.Verdict.map (·.effectiveRatePct) (evalArt230TreatyEuRateCertAndRefund { inGrace with paymentDay := ymd 2026 3 2 }) = .value (some 16) ∧
    Core.Verdict.map (·.effectiveRatePct) (evalArt230TreatyEuRateCertAndRefund { inGrace with certificateForm := .missingOrUnverified }) = .value (some 16) ∧
    Core.Verdict.map (·.status) (evalArt230TreatyEuRateCertAndRefund { interest with presentedLateAfterPayment := true }) =
      .value (.needsPrescriptionCheckArt230_2) ∧
    Core.Verdict.map (·.status) (evalArt230TreatyEuRateCertAndRefund { interest with treatyRatePct := none }) = .value (.needsTreatyRateArt230_1) ∧
    Core.Verdict.map (·.status) (evalArt230TreatyEuRateCertAndRefund inEu) = .value (.needsEuRateOrBeneficialOwnerDeclaration) ∧
    Core.Verdict.map (·.status) (evalArt230TreatyEuRateCertAndRefund { inEu with euDirectiveRatePct := some 0 }) =
      .value (.needsEuRateOrBeneficialOwnerDeclaration) ∧
    Core.Verdict.map (·.effectiveRatePct) (evalArt230TreatyEuRateCertAndRefund { inEu with euBeneficialOwnerDeclarationComplete := some false }) =
      .value (some (5 / 2)) ∧
    -- Art. 230(2^1): an electronic original stands, a certified copy needs the electronic filing.
    Core.Verdict.map (·.status) (evalArt230TreatyEuRateCertAndRefund { interest with
      certificateForm := .foreignElectronicOnlineOriginal, electronicFilingContext := .withholdingIncomeAtSource }) =
      .value (.treatyOrEuRateAppliedAtPayment) ∧
    Core.Verdict.map (·.status) (evalArt230TreatyEuRateCertAndRefund { interest with
      certificateForm := .anafElectronicCertifiedCopyWithRoTranslationAndCustodianNote }) =
      .value (.invalidElectronicCopyCustodianOrTranslationArt230_2_1) ∧
    Core.Verdict.map (·.status) (evalArt230TreatyEuRateCertAndRefund { interest with
      category := .foreignCorpDirectorLitJ, beneficiary := .individual }) = .value (.incompatibleCategoryFacts) ∧
    -- Art. 225 and HG 1/2016 pct. 12.
    (evalArt225EuEeaCorporateInterestAndNetOption corporate).excessWithholdingRefundableExactBani = some 610000 ∧
    (evalArt225EuEeaCorporateInterestAndNetOption { corporate with withinPrescriptionPeriodHgPct12 := none }).status =
      .needsPrescriptionCheckHgPct12 ∧
    (evalArt225EuEeaCorporateInterestAndNetOption { corporate with treatyInterestRatePct := none }).status =
      .needsTreatyInterestRateArt225_1 ∧
    (evalArt225EuEeaCorporateInterestAndNetOption { corporate with validCertPresentedAtPayment := false }).status =
      .noResidencyCertificateForNetOptionArt225_2_3 ∧
    (evalArt225EuEeaCorporateInterestAndNetOption { corporate with
      validCertPresentedAtPayment := false, electsNetRegularizationTitleII := false }).status =
      .domesticArt224RateTreatyStateWithoutTimelyCertificate ∧
    -- Art. 223(1)(o), (2)(d), (2)(e), (2)(i).
    Core.Verdict.map (·.isRomanianSourceTaxable) (evalArt223SourceRoutingAndLiquidation liquidation) =
      .value (some false) ∧
    Core.Verdict.map (·.status)
      (evalArt223SourceRoutingAndLiquidation { liquidation with isReturnOfCapitalContribution := none }) =
      .value .needsReturnOfContributionCheck ∧
    Core.Verdict.map (·.obligatedParty) (evalArt223SourceRoutingAndLiquidation { liquidation with
      scenario := .exclIndividualDirectorRoArt223_2_e, beneficiary := .individual }) =
      .value .romanianPayerOrPermanentEstablishmentWithholding ∧
    Core.Verdict.map (·.obligatedParty) (evalArt223SourceRoutingAndLiquidation { liquidation with
      scenario := .exclIndividualEmploymentRoArt223_2_d, beneficiary := .individual,
      payerIsRomanianResident := some false }) = .value .nonresidentTaxpayerSelfAssessment ∧
    Core.Verdict.map (·.status)
      (evalArt223SourceRoutingAndLiquidation { liquidation with scenario := .exclGamblingRoArt223_2_i }) =
      .value .incompatibleBeneficiaryForScenario := by
  decide +kernel

theorem art223_230_missing_facts_examples :
    (evalArt223SourceRoutingAndLiquidation
      ⟨.cap1IndependentProfessionLitL, .individual, none, none, some true, none, some false, none, none, none, none, none, none, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_days_in_romania12_months" []] ∧
    (evalArt225EuEeaCorporateInterestAndNetOption
      ⟨true, none, true, none, true, false, none, 100000, 0, false, 0, none, none⟩).missingFacts =
      [.inputFact "f_covered_by_chapter_v_interest_directive" []] ∧
    (evalArt230BrokerResidenceAndTemplates
      ⟨2026, 5, true, none, 200000, 100000, 100, 10, .noneDelegatedFormRequested⟩).map (·.missingFacts) =
      .value [.inputFact "f_proves_treaty_state_residence" []] := by
  decide +kernel

theorem art223_presence_days_only_for_independent_professions :
    (evalArt223SourceRoutingAndLiquidation
      ⟨.cap1DividendsLitA, .legalPerson, none, none, none, none, some false, none, none, none, none, none, none, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_payer_is_romanian_resident" []] ∧
    (evalArt223SourceRoutingAndLiquidation
      ⟨.cap1ServicesLitK, .legalPerson, none, none, some true, none, some false, none, none, none, none, none, none, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_is_international_transport_or_ancillary" []] ∧
    (evalArt223SourceRoutingAndLiquidation
      ⟨.cap1IndependentProfessionLitL, .individual, none, none, none, none, some false, none, none, none, none, none, none, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_activity_or_service_in_romania" []] ∧
    (evalArt223SourceRoutingAndLiquidation
      ⟨.cap1IndependentProfessionLitL, .individual, none, none, some true, none, some false, none, none, none, none, none, none, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_days_in_romania12_months" []] := by
  decide +kernel

end RoFiscal.Articles.Art223_230
