-- ABOUTME: Kernel-verified Gold evaluators for Legea 227/2015 Article 45 (Titlul II - Reguli specifice / CIT transitional provisions).
-- ABOUTME: Covers all 27 active paragraphs (1)-(23) including (21^1)-(21^4), OUG 153/2020, OUG 115/2023, ATAD caps, IMCA/ICAS, CPF 155(2), and Art. 45(5).

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Companies
import RoFiscal.Parameters.Profit
import RoFiscal.Articles.Art46s2

namespace RoFiscal.Articles.ProfitDeep

open RoFiscal.Core

/-- `Art. 45(21^3)` fiscal-year cutoff selector: calendar (`2025-12-31`) or modified FY ending in 2026. -/
inductive InventoryFiscalYear where
  | calendar2025
  | modifiedEnding2026 (lastDay : Day)
deriving DecidableEq, Repr

def InventoryFiscalYear.cutoffDay : InventoryFiscalYear → Option Day
  | .calendar2025 => some (ymd 2025 12 31)
  | .modifiedEnding2026 d =>
      if ymd 2026 1 1 ≤ d ∧ d ≤ ymd 2026 12 31 then some d else none

structure TransitionalRecovery where
  remainingFiscalValue : Rat
  remainingMonths : Nat
deriving DecidableEq, Repr

end RoFiscal.Articles.ProfitDeep

namespace RoFiscal.Articles.Art45

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.ProfitDeep (InventoryFiscalYear TransitionalRecovery)
open RoFiscal.Procedure.CpfBridge

/-! ## 1. Provenance Pinning for All 27 Active Paragraphs of Article 45 -/

private def art45_cites : List Cite := [
  { art := 4500, para :=  100, textSha := 0x3748d3462a2d35dfc45c3ab173cdd81250ff319da5373566ce6ba52864a26162 }, -- Art. 45(1)
  { art := 4500, para :=  200, textSha := 0xc708e0a285a2950554095df7dc4addfd452c4272fc92c0155635c25c06595b87 }, -- Art. 45(2)
  { art := 4500, para :=  300, textSha := 0x6fd0114a99d74cd735ac59f3a0442336dc9ffceb3a74d9b439b4b87004911386 }, -- Art. 45(3)
  { art := 4500, para :=  400, textSha := 0x9aa1e43111c11fcaa7d12ee5e5974d9b9355d02fe3a34c2a69019f2fe5450abd }, -- Art. 45(4)
  { art := 4500, para :=  500, textSha := 0xbb8c60569f778beabb160fdd696e81c50ccab2a317341c81fc73147e62f4adb5 }, -- Art. 45(5)
  { art := 4500, para :=  600, textSha := 0x44abd6c62c0e82dd1887d0ff84398a65f3b2eb812e47ab3fd0e950ed64513209 }, -- Art. 45(6)
  { art := 4500, para :=  700, textSha := 0xa13c039cfafe4cddbf5e383b37b1b1c36268b06580954ccf1afd83946d930e07 }, -- Art. 45(7)
  { art := 4500, para :=  800, textSha := 0xb8d647a0053c6b6be3e1ca73ba7bf088d467e5ed460fbde3340147f88d05d1f9 }, -- Art. 45(8)
  { art := 4500, para :=  900, textSha := 0x20e5fa0d22d13a620a8c103936ad90e722914fdc18b0d03a9ebcb12dd8e53c64 }, -- Art. 45(9)
  { art := 4500, para := 1000, textSha := 0x146fbfd9c3ee60ed47b418f22a13e8ef5c88dc80a81f91160e58b4244d0ec97e }, -- Art. 45(10)
  { art := 4500, para := 1100, textSha := 0xba0b8cb24e5c347a092f588aecb8febd1ed5da0694649ee83cd570b705610802 }, -- Art. 45(11)
  { art := 4500, para := 1200, textSha := 0xc4bdbc5df31ee5c3b1334398b96008dd556ed6dfc80e98997412bb1ea37dc4b3 }, -- Art. 45(12)
  { art := 4500, para := 1300, textSha := 0x0fc29b538d6cc334da97975a4987f99a391ad1e86ef53bb58df413e5e1aef07a }, -- Art. 45(13)
  { art := 4500, para := 1400, textSha := 0xbc2339149216950c69ab8beec8259995cbb738d056a57231bbe812ddf1b522d0 }, -- Art. 45(14)
  { art := 4500, para := 1500, textSha := 0x3e22a1229ab476365f3cb153b355c6dddb23594d2153ae1233787ced30c45bff }, -- Art. 45(15)
  { art := 4500, para := 1600, textSha := 0xd309885e15c41083fd31cd3a7364e4c6abd4428614d617f030aefecad0ca8d29 }, -- Art. 45(16)
  { art := 4500, para := 1700, textSha := 0xd756c5b30c4244f4bf4e4bc53d6f589e944ccff873f3c4cb4aa9e1fda8e3d4fb }, -- Art. 45(17)
  { art := 4500, para := 1800, textSha := 0x53a1ae350f766cd34eebf69277ef45d7d7a401b2385463b97458bd1fd3de0f24 }, -- Art. 45(18)
  { art := 4500, para := 1900, textSha := 0xd4210b353cf7dac047127116e954c17a1b930d7e9a560a4be343521994571794 }, -- Art. 45(19)
  { art := 4500, para := 2000, textSha := 0xdc3e0c6efb7c41930177c6e01b42649e21d6b361ce1c1efc893428d2b7bf2f1f }, -- Art. 45(20)
  { art := 4500, para := 2100, textSha := 0xb582e12b0400bf7262a4214b914e53ff6dddbd886687641c6103932ee62013e5 }, -- Art. 45(21)
  { art := 4500, para := 2101, textSha := 0x60147f466b220648e01d4949acd6d9abed4f6ca7f846a70280ef06fa1feb9d93 }, -- Art. 45(21^1)
  { art := 4500, para := 2102, textSha := 0xc0a3081979ddccf1e1c939febb800f0dcc11b52a8a65632575a0b1f3027c17c9 }, -- Art. 45(21^2)
  { art := 4500, para := 2103, textSha := 0x5f4b4f196d3e3a56d7c500700ecde5e29f121d7650178b2f57ebb63b98708a81 }, -- Art. 45(21^3)
  { art := 4500, para := 2104, textSha := 0xa791ffeff77a99fa4e15dd28cd01baa201a35b0183ff265d199e9055d8101f57 }, -- Art. 45(21^4)
  { art := 4500, para := 2200, textSha := 0x2685a1ec6abd104634e3575f1e05b4b66705d8eb481f12a53238aee148e2e2e9 }, -- Art. 45(22)
  { art := 4500, para := 2300, textSha := 0x70794ebe22ef6ecebb56acf8365ebf6fe347d3ae160a0987b22aed92b78a8590 }  -- Art. 45(23)
]

private def citeMatchesT02 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T02.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem art45_cites_fresh :
    art45_cites.all citeMatchesT02 = true := by
  decide +kernel

/-! ## Shared Calendar & Working-Day Helpers (`CPF Art. 75` & `CPF Art. 155(2)`) -/

private def credibleYear45 (y : Nat) : Bool :=
  decide (1990 ≤ y ∧ y ≤ 2100)

private def credibleDay45 (d : Day) : Bool :=
  decide (ymd 1990 1 1 ≤ d ∧ d ≤ ymd 2100 12 31)

/-- Guarded central-budget deadline adjustment (`CPF Art. 155(2)` + `CPF Art. 75`):
    when the statutory due date falls on 25 December, substitutes 21 December or the preceding
    working day (`2025-12-19`, `2026-12-21`, `2027-12-21`); otherwise rolls forward to the next
    working day on weekends and Romanian public holidays within `roHolidaysFullSpan`. -/
private def rollCentralBudget45 (raw : Day) : Option Day :=
  match centralBudgetEffectiveDeadline raw roHolidaysFullSpan with
  | .value d => some d
  | _ => none

private def addMonthsFirst (y : Int) (m delta : Nat) : Day :=
  let totalMonths := (m - 1) + delta
  let ny := y + (totalMonths / 12 : Nat)
  let nm := (totalMonths % 12) + 1
  ymd ny nm 1

/-- Adds a non-negative rational number of months to `startDay`, clamping the day of month to the
    target month's length and adding any fractional month proportionally. -/
private def addMonthsDay (startDay : Day) (months : Rat) : Day :=
  let (sy, sm, sd) := Core.dayToYmd startDay
  let wholeM : Nat := (months.num / (months.den : Int)).toNat
  let totalMonths := (sm - 1) + wholeM
  let ny := sy + (totalMonths / 12 : Nat)
  let nm := (totalMonths % 12) + 1
  let baseDay := ymd ny nm (min sd (daysInMonth ny nm))
  let fracNum := months.num % (months.den : Int)
  let extraDays : Int := (fracNum * (daysInMonth ny nm : Int)) / (months.den : Int)
  baseDay + extraDays

private def dayOf25thAfterMonths (closeDay : Day) (monthsAhead : Nat) : Day :=
  let (cy, cm, _) := Core.dayToYmd closeDay
  let totalMonths := (cm - 1) + monthsAhead
  let ny := cy + (totalMonths / 12 : Nat)
  let nm := (totalMonths % 12) + 1
  ymd ny nm 25

private def isMonthEndDay (d : Day) : Bool :=
  let (_, _, nd) := Core.dayToYmd (d + 1)
  nd == 1

/-- Discrete attainable percentage reductions under `OUG 153/2020 Art. I(1)-(2)`:
    - `(a)` 2% base (positive equity >= 50% share capital);
    - `(b)` 5%..10% annual growth bonus (requires `(a)`, giving 7%..12%);
    - `(c)` 3% multi-year growth vs 2020 bonus (from 2022, requires `(a)`, adding +3% to `(a)` -> 5% or to `(a)+(b)` -> 10%..15%). -/
private def isValidOug153MemberPct (fiscalYearY : Nat) (pct : Rat) : Bool :=
  pct == 0 || pct == 2 || pct == 7 || pct == 8 || pct == 9 || pct == 10 || pct == 11 || pct == 12 ||
  (2022 ≤ fiscalYearY && (pct == 5 || pct == 13 || pct == 14 || pct == 15))

/-- First day covered by the stored profit tax law (`2025-01-01`). -/
private def art45CoveredFrom : Day :=
  Parameters.Profit.standardProfitTaxRate.earliest.first

private def art45Gate {α : Type} (day : Option Day) (outcome : α) : Verdict α :=
  match day with
  | some d => if d < art45CoveredFrom then .blocked (.beforeCoverage art45CoveredFrom) else .value outcome
  | none => .value outcome

/-! ## 2. Pre-2020 Historical Transitions (`Art. 45(1)`, `(2)`, `(3)`, `(4)`, `(7)`) -/

inductive Art45Para4AssetLimb where
  | multiYearConsecutiveConstruction
  | acquiredOrProduced2014Jul1To2015Dec31
deriving DecidableEq, Repr

inductive Art45LegacyScenario where
  | para1_instalmentSaleUpTo2005Apr30
      (electionDay : Day)
      (contractTotalLei : Rat)
      (dueInstalmentRevenueLei : Rat)
      (totalContractExpenseLei : Rat)
  | para2_twentyPctDepreciationRetention
      (commissioningDay : Day)
      (normalUsefulLifeMonths : Nat)
      (heldMonths : Rat)
      (initial20PctDeductedLei : Rat)
  | para3_pre2013PermanentEstablishmentLossRecovery
      (lossOriginYear : Nat)
      (recoveryYear : Nat)
      (remainingUnrecoveredLossLei : Rat)
      (periodTaxableProfitLei : Rat)
      (earlierVintagesAppliedThisPeriodLei : Rat)
  | para4_reinvestedProfit2014To2016
      (assetLimb : Art45Para4AssetLimb)
      (commissioningDay : Day)
      (acquisitionOrProductionStartDay : Day)
      (costRecordedFrom2014Jul1Lei : Rat)
      (costRecordedBefore2014Jul1Lei : Rat)
  | para7_cashRegister2018_2019Addback
      (acquisitionAndCommissioningYear : Nat)
      (taxYearOfCostDeduction : Nat)
      (previouslyAppliedArt22Exemption : Option Bool)
      (exemptCitForCashRegistersLei : Rat)
deriving DecidableEq, Repr

inductive Art45LegacyStatus where
  | eligibleCalculated
  | retentionBreachedRecalculateCitWithAccessories
  | outsideStatutoryCutoffOrWindow
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art45LegacyResult where
  status : Art45LegacyStatus
  taxableRevenueOrAddbackLei : Option Rat
  deductibleOrEligibleAmountLei : Option Rat
  recalculationAndAccessoriesRequired : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 45(1)`, `(2)`, `(3)`, `(4)`, and `(7)`:
    - `(1)`: enforces `electionDay ≤ 2005-04-30` inclusive, taxing revenue at contractual instalment
      due dates and deducting `totalContractExpenseLei * (dueInstalmentRevenueLei / contractTotalLei)`.
    - `(2)`: enforces `commissioningDay ≤ 2005-04-30` inclusive, requires an actual non-zero 20%
      deduction (`initial20PctDeductedLei > 0`), and checks minimum retention `normalUsefulLifeMonths / 2`.
    - `(3)`: recovers one pre-screened same-owner `Art. 37` pre-2013 PE loss vintage remaining after
      earlier periods' recoveries within `recoveryYear ≤ lossOriginYear + 7`, deducting profit already
      absorbed in FIFO order by older vintages (`earlierVintagesAppliedThisPeriodLei`).
    - `(4)`: enforces `2016` commissioning AND strictly separates the two transitional limbs:
      multi-year consecutive construction started before `2016-01-01`, or acquisition/production
      strictly during `2014-07-01 .. 2015-12-31` (ordinary 2016 acquisitions fall under `Art. 22`,
      outside `Art. 45(4)`).
    - `(7)`: adds back `Art. 22` reinvested-profit CIT exempted on `2018`/`2019` cash registers whose
      acquisition cost reduces `2020` CIT under Law 153/2020. -/
private def art45LegacyOutcome (c : Art45LegacyScenario) : Art45LegacyResult :=
  match c with
  | .para1_instalmentSaleUpTo2005Apr30 elecDay totalVal dueInst totalExp =>
      if !credibleDay45 elecDay || totalVal ≤ 0 || dueInst < 0 || totalExp < 0 || totalVal < dueInst then
        ⟨.invalidInput, none, none, none, []⟩
      else if ymd 2005 4 30 < elecDay then
        ⟨.outsideStatutoryCutoffOrWindow, none, none, some false, []⟩
      else
        let propExp := totalExp * (dueInst / totalVal)
        ⟨.eligibleCalculated, some dueInst, some propExp, some false, []⟩
  | .para2_twentyPctDepreciationRetention commDay lifeMonths heldMonths ded20 =>
      if !credibleDay45 commDay || lifeMonths == 0 || heldMonths < 0 || ded20 < 0 then
        ⟨.invalidInput, none, none, none, []⟩
      else if ymd 2005 4 30 < commDay || ded20 == 0 then
        ⟨.outsideStatutoryCutoffOrWindow, none, some 0, some false, []⟩
      else
        let minRet : Rat := (lifeMonths : Rat) / 2
        if heldMonths < minRet then
          ⟨.retentionBreachedRecalculateCitWithAccessories, some ded20, none, some true, []⟩
        else
          ⟨.eligibleCalculated, none, some ded20, some false, []⟩
  | .para3_pre2013PermanentEstablishmentLossRecovery originY recY remLoss profit earlierApplied =>
      if !credibleYear45 originY || !credibleYear45 recY || recY < originY ||
         remLoss < 0 || earlierApplied < 0 || RatUtil.clampNonneg profit < earlierApplied then
        ⟨.invalidInput, none, none, none, []⟩
      else if 2013 ≤ originY || recY < 2013 || originY + 7 < recY then
        ⟨.outsideStatutoryCutoffOrWindow, none, some 0, some false, []⟩
      else
        let availProfit := RatUtil.clampNonneg (RatUtil.clampNonneg profit - earlierApplied)
        let recAmt := RatUtil.minRat remLoss availProfit
        ⟨.eligibleCalculated, none, some recAmt, some false, []⟩
  | .para4_reinvestedProfit2014To2016 limb commDay startDay costFromJul1 costBeforeJul1 =>
      if !credibleDay45 commDay || !credibleDay45 startDay || commDay < startDay ||
         costFromJul1 < 0 || costBeforeJul1 < 0 ||
         (ymd 2014 7 1 ≤ startDay && 0 < costBeforeJul1) ||
         (limb == .acquiredOrProduced2014Jul1To2015Dec31 && 0 < costBeforeJul1) then
        ⟨.invalidInput, none, none, none, []⟩
      else
        let commIn2016 : Bool :=
          decide (ymd 2016 1 1 ≤ commDay ∧ commDay ≤ ymd 2016 12 31)
        let limbWindowOk : Bool := match limb with
          | .multiYearConsecutiveConstruction =>
              decide (startDay < ymd 2016 1 1)
          | .acquiredOrProduced2014Jul1To2015Dec31 =>
              decide (ymd 2014 7 1 ≤ startDay ∧ startDay ≤ ymd 2015 12 31)
        if !commIn2016 || !limbWindowOk then
          ⟨.outsideStatutoryCutoffOrWindow, none, some 0, some false, []⟩
        else
          ⟨.eligibleCalculated, none, some costFromJul1, some false, []⟩
  | .para7_cashRegister2018_2019Addback acqY dedY appliedArt22 exemptCit =>
      if !credibleYear45 acqY || !credibleYear45 dedY || dedY < acqY || exemptCit < 0 then
        ⟨.invalidInput, none, none, none, []⟩
      else if (acqY != 2018 && acqY != 2019) || dedY != 2020 then
        ⟨.outsideStatutoryCutoffOrWindow, some 0, none, some false, []⟩
      else match appliedArt22 with
        | none =>
            ⟨.needsEvidence, none, none, none,
              [.inputFact "c_para7_cash_register2018_2019_addback_previously_applied_art22_exemption" []]⟩
        | some false => ⟨.eligibleCalculated, some 0, none, some false, []⟩
        | some true => ⟨.eligibleCalculated, some exemptCit, none, some false, []⟩

/-- `Art. 45(1)`, `(2)`, `(3)`, `(4)`, and `(7)` with coverage gate:
    - `(1)` carries only the historical qualifying date (`electionDay ≤ 2005-04-30`) for instalment
      contracts that can continue into covered years, so it is not blocked.
    - `(2)` preserves historical commissioning dates (`commissioningDay ≤ 2005-04-30`) for ongoing
      retention obligations while gating the holding/breach end date (`commissioningDay + heldMonths`):
      pre-2025 breaches or ended holdings return `.beforeCoverage`, while holdings extending into
      covered years (`≥ 2025-01-01`) evaluate normally.
    - `(3)`, `(4)`, and `(7)` are gated by their assessment period (`recoveryYear`, `commissioningDay`,
      `taxYearOfCostDeduction`): dates before `art45CoveredFrom` (`2025-01-01`) return `.beforeCoverage`. -/
def evalArt45LegacyPre2020Transitions (c : Art45LegacyScenario) : Verdict Art45LegacyResult :=
  let operativeDay : Option Day := match c with
    | .para1_instalmentSaleUpTo2005Apr30 .. => none
    | .para2_twentyPctDepreciationRetention commDay _ heldMonths _ =>
        if credibleDay45 commDay && 0 ≤ heldMonths then
          some (addMonthsDay commDay heldMonths)
        else
          none
    | .para3_pre2013PermanentEstablishmentLossRecovery _ recY _ _ _ => some (ymd recY 1 1)
    | .para4_reinvestedProfit2014To2016 _ commDay _ _ _ => some commDay
    | .para7_cashRegister2018_2019Addback _ dedY _ _ => some (ymd dedY 1 1)
  art45Gate operativeDay (art45LegacyOutcome c)

/-! ## 3. IFRS Leasing Contract Cutoff & Open Question (`Art. 45(5)` & `Legea 296/2020`) -/

inductive Art45IfrsLeasingStatus where
  | appliesArt29Para4And5IfrsLeasing
  | excludedPreLaw296Contract
  | disputedLaw296EffectiveDateWindow2020Dec24To31
  | outsideArt29Para4And5NotIfrs
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art45IfrsLeasingFacts where
  appliesIfrs : Option Bool
  contractConcludedDay : Day
  -- Optional verification of Law 296/2020 Art. VII effective date: ONLY the two evidenced readings
  -- (2020-12-24 or 2021-01-01) are admitted; arbitrary intervening dates are rejected as invalidInput.
  confirmedLaw296ArtVIIEffectiveDay : Option Day
deriving DecidableEq, Repr

structure Art45IfrsLeasingResult where
  status : Art45IfrsLeasingStatus
  art29Para4And5Applies : Option Bool
  appliesUnder2020Dec24Reading : Option Bool
  appliesUnder2021Jan1Reading : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 45(5)` & `Art. 29(4)-(5)` — Open Question Preserved Honestly:
    - Contracts concluded strictly BEFORE `2020-12-24` are unanimously excluded (`applies = false`).
    - Contracts concluded ON OR AFTER `2021-01-01` are unanimously covered (`applies = true`).
    - For `2020-12-24 .. 2020-12-31`, `Legea nr. 296/2020 Art. VII` is not pinned verbatim in the
      corpus; without confirming one of the two evidenced readings (`2020-12-24` or `2021-01-01`),
      BOTH this route AND `CitResidual.evalLeasing` preserve the dispute!
    - `contractConcludedDay` is the historical inception date of a lease still active in covered years,
      not a tax-period date, so no `beforeCoverage` gate is applied (matching `CitResidual.evalLeasing`). -/
def evalArt45IfrsLeasingCutoff (f : Art45IfrsLeasingFacts) : Art45IfrsLeasingResult :=
  let badEffDay := match f.confirmedLaw296ArtVIIEffectiveDay with
    | none => false
    | some d => !(d == ymd 2020 12 24 || d == ymd 2021 1 1)
  if !credibleDay45 f.contractConcludedDay || badEffDay then
    ⟨.invalidInput, none, none, none, []⟩
  else if f.appliesIfrs == some false then
    ⟨.outsideArt29Para4And5NotIfrs, some false, none, none, []⟩
  else if f.appliesIfrs == none then
    ⟨.needsEvidence, none, none, none, [.inputFact "f_applies_ifrs" []]⟩
  else if f.contractConcludedDay < ymd 2020 12 24 then
    ⟨.excludedPreLaw296Contract, some false, some false, some false, []⟩
  else if ymd 2021 1 1 ≤ f.contractConcludedDay then
    ⟨.appliesArt29Para4And5IfrsLeasing, some true, some true, some true, []⟩
  else
    -- 2020-12-24 .. 2020-12-31 transitional ambiguity window
    match f.confirmedLaw296ArtVIIEffectiveDay with
    | none =>
        ⟨.disputedLaw296EffectiveDateWindow2020Dec24To31, none, some true, some false, []⟩
    | some effD =>
        if effD ≤ f.contractConcludedDay then
          ⟨.appliesArt29Para4And5IfrsLeasing, some true, some true, some false, []⟩
        else
          ⟨.excludedPreLaw296Contract, some false, some true, some false, []⟩

theorem art45_5_post_2021_jan1_always_applies (f : Art45IfrsLeasingFacts)
    (hCred : credibleDay45 f.contractConcludedDay = true)
    (hEff : f.confirmedLaw296ArtVIIEffectiveDay = none)
    (hIfrs : f.appliesIfrs = some true)
    (hPost : ymd 2021 1 1 ≤ f.contractConcludedDay) :
    (evalArt45IfrsLeasingCutoff f).status = .appliesArt29Para4And5IfrsLeasing ∧
    (evalArt45IfrsLeasingCutoff f).art29Para4And5Applies = some true := by
  unfold evalArt45IfrsLeasingCutoff
  have hNotLt : ¬ f.contractConcludedDay < ymd 2020 12 24 :=
    Int.not_lt.mpr (Int.le_trans (by decide : ymd 2020 12 24 ≤ ymd 2021 1 1) hPost)
  simp [hCred, hEff, hIfrs, hNotLt, hPost]

/-! ## 4. Fiscal Group Commencement & OUG 153/2020 Deductions / Group Member Reduction (`Art. 45(6)`, `(9)`, `(10)`, `(18)`) -/

inductive Art45GroupAndOug153Scenario where
  | para6_fiscalGroupCommencement
      (isModifiedFiscalYear : Bool)
      (fiscalYearStartDay : Day)
      (requestSubmitted : Option Bool)
  | para9_and_18_oug153AnnualDeductions
      (fiscalYearStartYear : Nat)
      (qualifiesOug153 : Option Bool)
      (sponsorshipsLei : Rat)
      (privateScholarshipsLei : Rat)
      (cashRegisterCostLei : Rat)
      (otherStatutoryDeductionsLei : Rat)
  | para10_groupMemberIndividualOug153Reduction
      (fiscalYearStartYear : Nat)
      (memberNetAnnualCitBeforeOug153Lei : Rat)
      (memberOug153ReductionPct : Rat)
      (communicatedToResponsibleEntity : Option Bool)
deriving DecidableEq, Repr

inductive Art45GroupOug153Status where
  | eligibleOrCalculated
  | ineligibleBeforeCommencement
  | ineligibleOug153NotActiveOrNotQualifying
  | communicationToResponsibleEntityRequired
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art45GroupOug153Result where
  status : Art45GroupOug153Status
  eligibleFromRequestedPeriod : Option Bool
  admissibleDeductionsOrReducedCitLei : Option Rat
  excludedDeductionsFrom2024Lei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 45(6)`, `(9)`, `(10)`, and `(18)` (`OUG 153/2020 Art. I(1)-(2), (12)(a), Art. VI`):
    - `(6)`: fiscal consolidation starts FY `2022` (`fiscalYearStartDay ≥ 2022-01-01`) for calendar years,
      and strictly AFTER `2022-01-01` (`2022-01-01 < fiscalYearStartDay`) for modified fiscal years.
    - `(9)` & `(18)`: computes the limited `OUG 153/2020 Art. I(12)(a)` deductions subtotal (extending
      it with other statutory deductions under Art. 45(9), and from FY `2024` onward excluding private
      scholarships and cash-register costs under Art. 45(18); foreign tax credit, exempt/reduced tax,
      and patronage also fall under `Art. I(12)(a)` and remain outside this limited subtotal).
    - `(10)`: validates the member's discrete attainable `OUG 153/2020 Art. I(1)-(2)` percentage
      (`{0,2,5,7,8,9,10,11,12,13,14,15}%` for 2022–2025), applies it to the member's net annual CIT
      after lawful deductions before OUG 153 reduction, and enforces communication to the responsible
      legal entity. -/
private def art45GroupOug153Outcome (c : Art45GroupAndOug153Scenario) :
    Art45GroupOug153Result :=
  match c with
  | .para6_fiscalGroupCommencement isMod startDay reqSub =>
      if !credibleDay45 startDay then
        ⟨.invalidInput, none, none, none, []⟩
      else
        let periodOk : Bool :=
          if isMod then decide (ymd 2022 1 1 < startDay)
          else decide (ymd 2022 1 1 ≤ startDay)
        if !periodOk then
          ⟨.ineligibleBeforeCommencement, some false, none, none, []⟩
        else match reqSub with
          | none =>
              ⟨.needsEvidence, none, none, none,
                [.inputFact "c_para6_fiscal_group_commencement_request_submitted" []]⟩
          | some false => ⟨.ineligibleBeforeCommencement, some false, none, none, []⟩
          | some true => ⟨.eligibleOrCalculated, some true, none, none, []⟩
  | .para9_and_18_oug153AnnualDeductions fyY qual spon schol cashReg otherDed =>
      if !credibleYear45 fyY || spon < 0 || schol < 0 || cashReg < 0 || otherDed < 0 then
        ⟨.invalidInput, none, none, none, []⟩
      else if fyY < 2021 || 2025 < fyY then -- statutory-date: OUG nr. 153/2020 Art. VI, Codul fiscal Art. 45(9)
        -- OUG 153/2020 Art. VI: Art. I applies for 2021-2025.
        ⟨.ineligibleOug153NotActiveOrNotQualifying, some false, none, none, []⟩
      else match qual with
        | none =>
            ⟨.needsEvidence, none, none, none,
              [.inputFact "c_para9_and_18_oug153_annual_deductions_qualifies_oug153" []]⟩
        | some false => ⟨.ineligibleOug153NotActiveOrNotQualifying, some false, none, none, []⟩
        | some true =>
            if 2024 ≤ fyY then -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 27 (Art. 45(18))
              ⟨.eligibleOrCalculated, some true, some (spon + otherDed), some (schol + cashReg), []⟩
            else
              ⟨.eligibleOrCalculated, some true, some (spon + schol + cashReg + otherDed), some 0, []⟩
  | .para10_groupMemberIndividualOug153Reduction fyY indivCit redPct comm =>
      if !credibleYear45 fyY || indivCit < 0 || !isValidOug153MemberPct fyY redPct then
        ⟨.invalidInput, none, none, none, []⟩
      else if fyY < 2022 || 2025 < fyY then -- statutory-date: Codul fiscal Art. 45(6),(10), OUG nr. 153/2020 Art. VI
        -- Art. 45(6) fiscal groups begin 2022; OUG 153/2020 Art. VI runs through 2025.
        ⟨.ineligibleOug153NotActiveOrNotQualifying, some false, none, none, []⟩
      else
        let reduced := indivCit * (1 - redPct / 100)
        match comm with
        | none =>
            ⟨.needsEvidence, some true, some reduced, none,
              [.inputFact "c_para10_group_member_individual_oug153_reduction_communicated_to_responsible_entity" []]⟩
        | some false => ⟨.communicationToResponsibleEntityRequired, some true, some reduced, none, []⟩
        | some true => ⟨.eligibleOrCalculated, some true, some reduced, none, []⟩

/-- `Art. 45(6)`, `(9)`, `(10)`, and `(18)` with coverage gate: fiscal periods starting before
    `art45CoveredFrom` (`2025-01-01`) return `.beforeCoverage`. -/
def evalArt45FiscalGroupCommencementAndOug153 (c : Art45GroupAndOug153Scenario) :
    Verdict Art45GroupOug153Result :=
  let operativeDay : Day := match c with
    | .para6_fiscalGroupCommencement _ startDay _ => startDay
    | .para9_and_18_oug153AnnualDeductions fyY .. => ymd fyY 1 1
    | .para10_groupMemberIndividualOug153Reduction fyY .. => ymd fyY 1 1
  art45Gate (some operativeDay) (art45GroupOug153Outcome c)

/-! ## 5. Filing, Q1 Advance, Q4 Communication, Redirection & Payment Deadlines (`Art. 45(8)`, `(11)`, `(12)`, `(15)`, `(21^4)`) -/

inductive Art45YearEndingKind where
  | ordinaryContinuingYear
  | modifiedFiscalYearReversionToCalendarArt16s5s1a
  | modifiedFiscalYearPreMicroEntryArt16s5s2
  | liquidationOrDissolutionArt41s16Or17
  | unknown
deriving DecidableEq, Repr

inductive Art45DeadlineScenario where
  | para8_q1Advance2022To2026
      (fiscalYearStartYear : Nat)
      (fiscalYearStartDay : Day)
      (q1EndDay : Day)
      (isAnnualAdvancePayer : Option Bool)
      (qualifiesOug153 : Option Bool)
      (isShortInitialQuarter : Option Bool)
      (q1AccountingProfitLei : Rat)
  | para11_consolidatedOug153ReturnAndQ4Comm
      (fiscalYearStartYear : Nat)
      (fiscalYearCloseDay : Day)
      (atLeastOneMemberQualifiesOug153 : Option Bool)
      (isQuarterlySystemGroup : Option Bool)
  | para12_liquidationOrDissolutionNoOug153Extension
      (art41Para16Or17StatutoryDueDay : Day)
  | para15_redirection2023OrMod2024
      (isModifiedFiscalYear : Bool)
      (fiscalYearCloseDay : Day)
      (qualifiesOug153For2023 : Option Bool)
  | para21s4_sixMonthReturnFrom2026
      (fiscalYearStartYear : Nat)
      (fiscalYearCloseDay : Day)
      (yearEndingKind : Art45YearEndingKind)
      (isConsolidatedGroupReturn : Bool)
deriving DecidableEq, Repr

inductive Art45DeadlineStatus where
  | deadlineCalculated
  | outsideTransitionalWindow
  | shortInitialQuarterUsesGeneralRule
  | holidayTableOutOfRange
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art45DeadlineResult where
  status : Art45DeadlineStatus
  statutoryDeadlineDay : Option Day
  effectiveWorkingDayDeadline : Option Day
  q1AdvanceAmountLei : Option Rat
  includesTaxPaymentObligation : Option Bool
  internalQ4CommunicationStatutoryDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Whether a fiscal year of `Art. 45(21^4)` can close in `closeYear`: up to the second year after its start for a
    continuing year, which may include the months up to a new cycle (`Art. 16(5^1) lit. b)`), and up to the next one for a
    last modified year. A liquidation has no such limit, because its whole duration after the opening year "se consideră
    un singur an fiscal" (`Art. 16(6)`), and neither has a year whose ending is not known yet. -/
private def isClosingYearPossible21s4 (fiscalYearStartYear : Nat) (closeYear : Int) (ending : Art45YearEndingKind) : Bool :=
  decide ((fiscalYearStartYear : Int) ≤ closeYear) &&
  match ending with
  | .ordinaryContinuingYear => decide (closeYear ≤ (fiscalYearStartYear + 2 : Nat))
  | .modifiedFiscalYearReversionToCalendarArt16s5s1a | .modifiedFiscalYearPreMicroEntryArt16s5s2 =>
      decide (closeYear ≤ (fiscalYearStartYear + 1 : Nat))
  | .liquidationOrDissolutionArt41s16Or17 | .unknown => true

/-- `Art. 45(8)`, `(11)`, `(12)`, `(15)`, and `(21^4)` + `CPF Art. 155(2)` & `CPF Art. 75` (`2025–2032`):
    - `(8)`: 2022–2026 Q1 advance for annual advance payers (`Art. 41(2)`) at `16% * max(0, q1Profit)`
      (accepting signed accounting loss floored to 0), validating regular 3-month Q1 geometry against
      `fiscalYearStartDay` and applying `CPF Art. 155(2)` when Q1 closes `30 November`.
    - `(11)`: when at least one group member qualifies under `OUG 153/2020` (`2022–2025`), computes the
      central-budget consolidated return & payment deadline (with `CPF Art. 155(2)` Dec 21 pullback)
      separately from the unadjusted statutory internal Q4 member communication date.
    - `(12)`: denies the `OUG 153/2020` extension for `Art. 41(16)`/`(17)` liquidation/dissolution
      regardless of OUG 153 eligibility, enforcing filing and payment by the supplied statutory date
      adjusted via `CPF Art. 155(2)` / `CPF Art. 75`.
    - `(15)`: sets the FY `2023` / modified FY ending `2024` redirection form deadline under `Art. 42(4)`
      without asserting a tax payment or Q4 communication obligation (`includesTaxPaymentObligation = false`).
    - `(21^4)`: applies the 6-month (`25 June` / 25th of 6th month, with `CPF Art. 155(2)` pullback)
      deadline to ordinary continuing FYs starting `2026+`; routes `Art. 16(5^1)(a)` reversions and
      `Art. 16(5^2)` pre-micro final years to `25 March`, and excludes `Art. 41(16)/(17)` exits. A continuing year may
      close in the second calendar year after its start, because `Art. 16(5^1) lit. b)` joins the months up to a new
      cycle to the first year of that cycle (1 April 2026 to 31 January 2028). -/
private def art45DeadlineOutcome (c : Art45DeadlineScenario) : Art45DeadlineResult :=
  let finishDay (raw : Day) (amt : Option Rat) (inclPay : Option Bool) (q4Comm : Option Day) :
      Art45DeadlineResult :=
    match rollCentralBudget45 raw with
    | some eff => ⟨.deadlineCalculated, some raw, some eff, amt, inclPay, q4Comm, []⟩
    | none => ⟨.holidayTableOutOfRange, some raw, none, amt, inclPay, q4Comm, []⟩
  match c with
  | .para8_q1Advance2022To2026 fyY fyStart q1End isAnnual qual shortQ profit =>
      let (sy, sm, sd) := Core.dayToYmd fyStart
      let expectedRegularQ1End := addMonthsFirst sy sm 3 - 1
      let expected1MonthEnd := addMonthsFirst sy sm 1 - 1
      let expected2MonthEnd := addMonthsFirst sy sm 2 - 1
      let isCalendarQuarterStartMonth : Bool :=
        sm == 1 || sm == 4 || sm == 7 || sm == 10
      let isActual1Or2MonthShort : Bool :=
        sd == 1 && isCalendarQuarterStartMonth &&
        (q1End == expected1MonthEnd || q1End == expected2MonthEnd)
      let isActualRegularFullQ1 : Bool :=
        sd == 1 && q1End == expectedRegularQ1End
      let badDates : Bool :=
        !credibleYear45 fyY || !credibleDay45 fyStart || !credibleDay45 q1End ||
        sy != fyY || q1End < fyStart ||
        match shortQ with
        | some false => !isActualRegularFullQ1
        | some true => !isActual1Or2MonthShort
        | none => !(isActualRegularFullQ1 || isActual1Or2MonthShort)
      if badDates then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else if fyY < 2022 || 2026 < fyY then -- statutory-date: Codul fiscal Art. 45(8), OUG nr. 153/2020 Art. I
        ⟨.outsideTransitionalWindow, none, none, none, none, none, []⟩
      else match isAnnual, qual, shortQ with
        | some false, _, _ => ⟨.outsideTransitionalWindow, none, none, none, none, none, []⟩
        | _, some false, _ => ⟨.outsideTransitionalWindow, none, none, none, none, none, []⟩
        | _, _, some true => ⟨.shortInitialQuarterUsesGeneralRule, none, none, none, none, none, []⟩
        | some true, some true, some false =>
            let adv := (16 / 100 : Rat) * RatUtil.clampNonneg profit
            let raw := dayOf25thAfterMonths q1End 1
            finishDay raw (some adv) (some true) none
        | some true, some true, none =>
            if isActualRegularFullQ1 then
              let adv := (16 / 100 : Rat) * RatUtil.clampNonneg profit
              let raw := dayOf25thAfterMonths q1End 1
              finishDay raw (some adv) (some true) none
            else
              ⟨.needsEvidence, none, none, none, none, none,
                [.inputFact "c_para8_q1_advance2022_to2026_is_short_initial_quarter" []]⟩
        | _, _, _ =>
            let missing : List FactKey :=
              (if isAnnual.isNone then [.inputFact "c_para8_q1_advance2022_to2026_is_annual_advance_payer" []] else []) ++
              (if qual.isNone then [.inputFact "c_para8_q1_advance2022_to2026_qualifies_oug153" []] else [])
            ⟨.needsEvidence, none, none, none, none, none, missing⟩
  | .para11_consolidatedOug153ReturnAndQ4Comm fyY closeD anyMem isQtr =>
      let (cy, _, _) := Core.dayToYmd closeD
      if !credibleYear45 fyY || !credibleDay45 closeD || cy < fyY || fyY + 1 < cy || !isMonthEndDay closeD then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else if fyY < 2022 || 2025 < fyY then -- statutory-date: Codul fiscal Art. 45(6),(10), OUG nr. 153/2020 Art. VI
        -- Fiscal groups begin 2022 (Art. 45(6)); OUG 153/2020 runs 2021-2025 (Art. VI); 2026+ uses Art. 45(21^4).
        ⟨.outsideTransitionalWindow, none, none, none, none, none, []⟩
      else match anyMem, isQtr with
        | some false, _ => ⟨.outsideTransitionalWindow, none, none, none, none, none, []⟩
        | some true, some qtr =>
            let raw := dayOf25thAfterMonths closeD 6
            let q4Comm := if qtr then some raw else none
            finishDay raw none (some true) q4Comm
        | _, _ =>
            let missing : List FactKey :=
              (if anyMem.isNone then [.inputFact "c_para11_consolidated_oug153_return_and_q4_comm_at_least_one_member_qualifies_oug153" []] else []) ++
              (if isQtr.isNone then [.inputFact "c_para11_consolidated_oug153_return_and_q4_comm_is_quarterly_system_group" []] else [])
            ⟨.needsEvidence, none, none, none, none, none, missing⟩
  | .para12_liquidationOrDissolutionNoOug153Extension statDue =>
      if !credibleDay45 statDue then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else
        -- Art. 45(12): OUG 153 extension NEVER applies; filing & payment due by Art. 41(16)/(17) date.
        finishDay statDue none (some true) none
  | .para15_redirection2023OrMod2024 isMod closeD qual153 =>
      if !credibleDay45 closeD then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else
        let validClose : Bool :=
          if isMod then decide (ymd 2024 1 1 ≤ closeD ∧ closeD ≤ ymd 2024 12 31) && isMonthEndDay closeD
          else closeD == ymd 2023 12 31
        if !validClose then
          ⟨.outsideTransitionalWindow, none, none, none, none, none, []⟩
        else match qual153 with
          | none =>
              ⟨.needsEvidence, none, none, none, none, none,
                [.inputFact "c_para15_redirection2023_or_mod2024_qualifies_oug153_for2023" []]⟩
          | some true =>
              let raw := dayOf25thAfterMonths closeD 6
              finishDay raw none (some false) none
          | some false =>
              let raw := dayOf25thAfterMonths closeD 3
              finishDay raw none (some false) none
  | .para21s4_sixMonthReturnFrom2026 fyY closeD endKind _ =>
      let (cy, cm, cd) := Core.dayToYmd closeD
      if !credibleYear45 fyY || !credibleDay45 closeD || !isClosingYearPossible21s4 fyY cy endKind then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else if fyY < 2026 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 14 (Art. 45(21^4))
        ⟨.outsideTransitionalWindow, none, none, none, none, none, []⟩
      else match endKind with
        | .unknown =>
            ⟨.needsEvidence, none, none, none, none, none,
              [.inputFact "c_para21s4_six_month_return_from2026_year_ending_kind" []]⟩
        | .liquidationOrDissolutionArt41s16Or17 =>
            ⟨.outsideTransitionalWindow, none, none, none, none, none, []⟩
        | .modifiedFiscalYearReversionToCalendarArt16s5s1a | .modifiedFiscalYearPreMicroEntryArt16s5s2 =>
            if cm != 12 || cd != 31 then
              ⟨.invalidInput, none, none, none, none, none, []⟩
            else
              -- Art. 16(5^1)(a) & (5^2): final modified year ending Dec 31 files by 25 March!
              finishDay (ymd (cy + 1) 3 25) none (some true) none
        | .ordinaryContinuingYear =>
            if !isMonthEndDay closeD then
              ⟨.invalidInput, none, none, none, none, none, []⟩
            else
              let raw := dayOf25thAfterMonths closeD 6
              finishDay raw none (some true) none

/-- Operative day governing coverage for each `Art. 45(8),(11),(12),(15),(21^4)` scenario:
    - `(8)` calculates the Q1 advance and gates on fiscal-year start (`ymd fiscalYearStartYear 1 1`),
      consistent with `Art. 41` (`evalQuarterlyAdvance`) so pre-2025 fiscal years are blocked even
      when Q1 payment falls in January 2025.
    - Filing-only scenarios `(11)`, `(12)`, `(15)`, and `(21^4)` gate on their statutory due day
      (matching `Art. 42` and `Art. 42^9`, falling back to `ymd fiscalYearStartYear 1 1` when an impossible
      year close date is supplied so invalid dates in covered years still reach `invalidInput`). -/
private def art45DeadlineDueDay (c : Art45DeadlineScenario) : Day :=
  match c with
  | .para8_q1Advance2022To2026 fyY .. => ymd fyY 1 1
  | .para11_consolidatedOug153ReturnAndQ4Comm fyY closeD .. =>
      let (cy, _, _) := Core.dayToYmd closeD
      if fyY ≤ cy && cy ≤ fyY + 1 then dayOf25thAfterMonths closeD 6 else ymd fyY 1 1
  | .para12_liquidationOrDissolutionNoOug153Extension statDue => statDue
  | .para15_redirection2023OrMod2024 _ closeD qual153 =>
      dayOf25thAfterMonths closeD (if qual153 == some false then 3 else 6)
  | .para21s4_sixMonthReturnFrom2026 fyY closeD endKind _ =>
      let (cy, cm, cd) := Core.dayToYmd closeD
      if isClosingYearPossible21s4 fyY cy endKind then
        match endKind with
        | .modifiedFiscalYearReversionToCalendarArt16s5s1a | .modifiedFiscalYearPreMicroEntryArt16s5s2 =>
            if cm == 12 && cd == 31 then ymd (cy + 1) 3 25 else dayOf25thAfterMonths closeD 6
        | _ => dayOf25thAfterMonths closeD 6
      else ymd fyY 1 1

/-- `Art. 45(8)`, `(11)`, `(12)`, `(15)`, and `(21^4)` with coverage gate on the statutory due day. -/
def evalArt45FilingAndPaymentDeadlines (c : Art45DeadlineScenario) : Verdict Art45DeadlineResult :=
  art45Gate (some (art45DeadlineDueDay c)) (art45DeadlineOutcome c)

/-! ## 6. OUG 115/2023 Cutoffs: Scholarships, Art. 26(1)(f), Cash-Register Conversion & IMCA (`Art. 45(13)`, `(14)`, `(16)`, `(17)`, `(20)`) -/

inductive Art45Oug115Scenario where
  | para13_privateScholarshipCutoff
      (isModifiedFiscalYearEnding2024 : Bool)
      (scholarshipGrantedDay : Day)
      (modifiedFiscalYear2024EndDay : Option Day)
  | para14_art26s1fFor2023
      (taxYear : Nat)
  | para16_and_17_carryforwardAndCashRegisterConversion
      (isCashRegisterNotScholarship : Bool)
      (isModifiedFiscalYear : Bool)
      (fiscalYearEndYear : Nat)
      (fiscalYearStartYear : Nat)
      (postFinalOffsetResidualCreditLei : Rat)
      (bookedCashRegisterFiscalDepreciationLei : Rat)
      (depreciationRelatesToConvertedCredit : Option Bool)
  | para20_imcaArt18s1Para11s1For2024
      (fiscalYearStartYear : Nat)
deriving DecidableEq, Repr

inductive Art45Oug115Status where
  | eligibleUnderTransitionalRule
  | creditCarryforwardTerminatedAfterCutoff
  | convertedToExpenseEquivalentAndDepreciationDenied
  | convertedToExpenseEquivalentNoDepreciationDisallowed
  | postConversionYearNoRepeatConversion
  | outsideTransitionalCutoff
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art45Oug115Result where
  status : Art45Oug115Status
  ruleOrCreditStillApplies : Option Bool
  expenseEquivalentDeductionLei : Option Rat
  nonDeductibleCashRegisterDepreciationLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 45(13)`, `(14)`, `(16)`, `(17)`, and `(20)`:
    - `(13)`: strictly aligned with `Art25` — private scholarships under `Art. 25(12)` cover
      grants `≤ 2023-12-31` (calendar) or `≤ modifiedFy2024EndDay` (`2024-01-01 .. 2024-12-31` inclusive).
    - `(14)`: confirms `Art. 26(1)(f)` applies for determining FY `2023` fiscal result & CIT.
    - `(16)` & `(17)`: last credit year is FY `2023` (or modified FY ending `2024`). The post-final-offset
      residual cash-register credit converts ONCE in FY `2024` (or modified FY starting `2024`); zero
      residual does not trigger conversion, later years (`2025+`) never re-convert, and only depreciation
      linked to cash registers whose credit converted under `(17)` is denied here.
    - `(20)`: confirms `Art. 18^1(11^1)` applies for FY `2024` / modified FY starting `2024` IMCA. -/
private def art45Oug115Outcome (c : Art45Oug115Scenario) : Art45Oug115Result :=
  match c with
  | .para13_privateScholarshipCutoff isMod2024 grantDay modEndOpt =>
      if !credibleDay45 grantDay then
        ⟨.invalidInput, none, none, none, []⟩
      else if !isMod2024 then
        if grantDay ≤ ymd 2023 12 31 then
          ⟨.eligibleUnderTransitionalRule, some true, none, none, []⟩
        else
          ⟨.outsideTransitionalCutoff, some false, none, none, []⟩
      else match modEndOpt with
        | none =>
            ⟨.needsEvidence, none, none, none,
              [.inputFact "c_para13_private_scholarship_cutoff_modified_fiscal_year2024_end_date" []]⟩
        | some modEnd =>
            if modEnd < ymd 2024 1 1 || ymd 2024 12 31 < modEnd then
              ⟨.invalidInput, none, none, none, []⟩
            else if grantDay ≤ modEnd then
              ⟨.eligibleUnderTransitionalRule, some true, none, none, []⟩
            else
              ⟨.outsideTransitionalCutoff, some false, none, none, []⟩
  | .para14_art26s1fFor2023 ty =>
      if !credibleYear45 ty then ⟨.invalidInput, none, none, none, []⟩
      else if ty == 2023 then ⟨.eligibleUnderTransitionalRule, some true, none, none, []⟩
      else ⟨.outsideTransitionalCutoff, some false, none, none, []⟩
  | .para16_and_17_carryforwardAndCashRegisterConversion isCashReg isMod endY startY remCred depLei linkedDep =>
      if !credibleYear45 endY || !credibleYear45 startY || endY < startY ||
         (!isMod && startY != endY) || (isMod && startY + 1 < endY) ||
         remCred < 0 || depLei < 0 || (!isCashReg && 0 < depLei) then
        ⟨.invalidInput, none, none, none, []⟩
      else
        let inLastCreditYear : Bool :=
          if isMod then startY ≤ 2023 && endY ≤ 2024 else endY ≤ 2023 -- statutory-date: Codul fiscal Art. 45(16)-(17) (OUG nr. 115/2023)
        if inLastCreditYear then
          ⟨.eligibleUnderTransitionalRule, some true, some 0, if isCashReg then some 0 else none, []⟩
        else if !isCashReg then
          -- Art. 45(16): scholarship credit carryforward terminated after final credit year.
          ⟨.creditCarryforwardTerminatedAfterCutoff, some false, some 0, none, []⟩
        else if startY == 2024 then -- statutory-date: Codul fiscal Art. 45(17) (OUG nr. 115/2023)
          -- Art. 45(17): one-time conversion year (calendar 2024 or modified FY starting 2024).
          if remCred == 0 then
            if linkedDep == some true then
              ⟨.invalidInput, none, none, none, []⟩
            else
              ⟨.outsideTransitionalCutoff, some false, some 0, some 0, []⟩
          else if depLei == 0 then
            ⟨.convertedToExpenseEquivalentNoDepreciationDisallowed, some false, some remCred, some 0, []⟩
          else match linkedDep with
            | none =>
                ⟨.needsEvidence, none, none, none,
                  [.inputFact "c_para16_and_17_carryforward_and_cash_register_conversion_depreciation_relates_to_converted_credit" []]⟩
            | some true =>
                ⟨.convertedToExpenseEquivalentAndDepreciationDenied, some false, some remCred, some depLei, []⟩
            | some false =>
                ⟨.convertedToExpenseEquivalentNoDepreciationDisallowed, some false, some remCred, some 0, []⟩
        else
          -- Post-conversion year (2025+): never re-convert carried credit; deny only linked depreciation!
          if depLei == 0 then
            ⟨.postConversionYearNoRepeatConversion, some false, some 0, some 0, []⟩
          else match linkedDep with
            | none =>
                ⟨.needsEvidence, none, none, none,
                  [.inputFact "c_para16_and_17_carryforward_and_cash_register_conversion_depreciation_relates_to_converted_credit" []]⟩
            | some true =>
                ⟨.postConversionYearNoRepeatConversion, some false, some 0, some depLei, []⟩
            | some false =>
                ⟨.outsideTransitionalCutoff, some false, some 0, some 0, []⟩
  | .para20_imcaArt18s1Para11s1For2024 fyStartY =>
      if !credibleYear45 fyStartY then ⟨.invalidInput, none, none, none, []⟩
      else if fyStartY == 2024 then ⟨.eligibleUnderTransitionalRule, some true, none, none, []⟩ -- statutory-date: OUG nr. 115/2024 Art. I pct. 2 (Art. 45(20))
      else ⟨.outsideTransitionalCutoff, some false, none, none, []⟩

/-- `Art. 45(13)`, `(14)`, `(16)`, `(17)`, and `(20)` with coverage gate: grants/fiscal years ending
    before `art45CoveredFrom` (`2025-01-01`) return `.beforeCoverage`. A modified fiscal year starting
    in 2024 and ending in 2025 closes inside coverage and computes its one-time `(17)` conversion. -/
def evalArt45Oug115_2023CutoffsAndCashRegisters (c : Art45Oug115Scenario) :
    Verdict Art45Oug115Result :=
  let operativeDay : Day := match c with
    | .para13_privateScholarshipCutoff _ grantDay _ => grantDay
    | .para14_art26s1fFor2023 ty => ymd ty 1 1
    | .para16_and_17_carryforwardAndCashRegisterConversion _ _ endY startY .. =>
        ymd (if startY ≤ endY then endY else startY) 1 1
    | .para20_imcaArt18s1Para11s1For2024 fyStartY => ymd fyStartY 1 1
  art45Gate (some operativeDay) (art45Oug115Outcome c)

/-! ## 7. ATAD `Art. 40^2` EUR 1,000,000 Cap Allocation & 2025+ Cross-Reference (`Art. 45(19)`, `(21^2)`, `(23)`) -/

inductive Art45AtadAllocationStatus where
  | allocatedToEur1MCeiling
  | outsidePost2023TransitionalScope
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

inductive Art45AtadCrossRefTarget where
  | legacyArt18s3Para2And9
  | substitutedArt46s2Para2And7From2025
deriving DecidableEq, Repr

structure Art45BorrowingCostCapFacts where
  fiscalYearStartYear : Nat
  bnrEurRateLastDayOfFiscalYearLei : Rat                      -- BNR EUR/RON rate on last day of fiscal year (Art. 40^2(4))
  remainingCarried2023ExcessForThisYearLei : Rat      -- Art. 45(19): outstanding Dec 31 2023 balance after prior deductions
  outstandingEligibleImcaIcasFinancingForThisYearLei : Rat -- Art. 45(21^2): non-overlapping outstanding eligible cost
  imcaIcasAssetAcquiredWithinCutoff : Option Bool     -- <= 2026-12-31 / mod FY ending 2027
deriving DecidableEq, Repr

structure Art45BorrowingCostCapResult where
  status : Art45AtadAllocationStatus
  eur1MCeilingLei : Option Rat
  totalAllocatedToEur1MCeilingLei : Option Rat
  remainingEur1MCeilingHeadroomLei : Option Rat
  overflowAboveEur1MCeilingLei : Option Rat
  art40s2StatutoryReference : Option Art45AtadCrossRefTarget
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 45(19)`, `Art. 45(21^2)`, and `Art. 45(23)`:
    - Single-year ceiling test for the remaining non-overlapping `Art. 45(19)` carried 2023 balance
      (after deductions in earlier years) and outstanding non-overlapping `Art. 45(21^2)` eligible
      IMCA/ICAS financing costs against the EUR 1,000,000 `Art. 40^2(4)` ceiling converted at the BNR
      exchange rate communicated for the last day of the fiscal year.
    - Under `Art. 45(23)`, substitutes `Art. 46^2(2),(7)` for `Art. 18^3(2),(9)` inside `Art. 40^2`
      starting with fiscal years beginning in `2025`.
    - `Art. 45(21^2)` allocates only the costs of assets under `Art. 46^2(2)` `"în vigoare până la data de 31 decembrie
      2026 inclusiv/ultima zi a anului fiscal modificat care se încheie în anul 2027 inclusiv"`. `OUG nr. 54/2026`
      extends `Art. 46^2` and leaves this wording, so the costs of an asset outside that cutoff are not added. -/
private def art45BorrowingCapOutcome (f : Art45BorrowingCostCapFacts) :
    Art45BorrowingCostCapResult :=
  if !credibleYear45 f.fiscalYearStartYear || f.bnrEurRateLastDayOfFiscalYearLei ≤ 0 ||
     f.remainingCarried2023ExcessForThisYearLei < 0 ||
     f.outstandingEligibleImcaIcasFinancingForThisYearLei < 0 then
    ⟨.invalidInput, none, none, none, none, none, []⟩
  else if f.fiscalYearStartYear < 2024 then -- statutory-date: Codul fiscal Art. 45(21^2) (OUG nr. 89/2025)
    ⟨.outsidePost2023TransitionalScope, none, none, none, none, some .legacyArt18s3Para2And9, []⟩
  else if 0 < f.outstandingEligibleImcaIcasFinancingForThisYearLei &&
          f.imcaIcasAssetAcquiredWithinCutoff == none then
    ⟨.needsEvidence, none, none, none, none, none,
      [.inputFact "f_imca_icas_asset_acquired_within_cutoff" []]⟩
  else
    let capLei := (1000000 : Rat) * f.bnrEurRateLastDayOfFiscalYearLei
    let eligible21s2 :=
      if f.imcaIcasAssetAcquiredWithinCutoff == some true then
        f.outstandingEligibleImcaIcasFinancingForThisYearLei
      else 0
    let totalAlloc := f.remainingCarried2023ExcessForThisYearLei + eligible21s2
    let headroom := RatUtil.clampNonneg (capLei - totalAlloc)
    let overflow := RatUtil.clampNonneg (totalAlloc - capLei)
    let refTarget :=
      if 2025 ≤ f.fiscalYearStartYear then Art45AtadCrossRefTarget.substitutedArt46s2Para2And7From2025 -- statutory-date: OUG nr. 138/2024 Art. VI pct. 2 (Art. 45(23))
      else Art45AtadCrossRefTarget.legacyArt18s3Para2And9
    ⟨.allocatedToEur1MCeiling, some capLei, some totalAlloc, some headroom, some overflow, some refTarget, []⟩

/-- `Art. 45(19)`, `(21^2)`, and `(23)` with coverage gate on `fiscalYearStartYear`: years before
    `art45CoveredFrom` (`2025-01-01`) return `.beforeCoverage`. -/
def evalArt45BorrowingCostCapAllocation (f : Art45BorrowingCostCapFacts) :
    Verdict Art45BorrowingCostCapResult :=
  art45Gate (some (ymd f.fiscalYearStartYear 1 1)) (art45BorrowingCapOutcome f)

/-- Generalized `Art. 45(23)` invariant: for any valid FY starting `2025+` with non-negative
    amounts and resolved cutoff evidence, `art40s2StatutoryReference` always substitutes
    `Art. 46^2(2),(7)` regardless of whether `Art. 45(21^2)` financing costs are positive or zero. -/
theorem art45_23_from_2025_substitutes_art46s2 (f : Art45BorrowingCostCapFacts)
    (hCred : credibleYear45 f.fiscalYearStartYear = true)
    (hFx : 0 < f.bnrEurRateLastDayOfFiscalYearLei)
    (hC19 : 0 ≤ f.remainingCarried2023ExcessForThisYearLei)
    (hC21 : 0 ≤ f.outstandingEligibleImcaIcasFinancingForThisYearLei)
    (hCut : ∃ b, f.imcaIcasAssetAcquiredWithinCutoff = some b)
    (hY : 2025 ≤ f.fiscalYearStartYear) :
    (evalArt45BorrowingCostCapAllocation f).map (·.art40s2StatutoryReference) =
      .value (some .substitutedArt46s2Para2And7From2025) := by
  rcases hCut with ⟨b, hb⟩
  unfold evalArt45BorrowingCostCapAllocation art45Gate art45BorrowingCapOutcome
  have hCov : ¬ ymd f.fiscalYearStartYear 1 1 < art45CoveredFrom := by
    have hLe2100 : f.fiscalYearStartYear ≤ 2100 := by
      unfold credibleYear45 at hCred
      exact (decide_eq_true_eq.mp hCred).2
    have hTab : ∀ k : Fin 76, ymd 2025 1 1 ≤ ymd ((2025 + k.val : Nat) : Int) 1 1 := by
      decide +kernel
    have hGe : ymd 2025 1 1 ≤ ymd (f.fiscalYearStartYear : Int) 1 1 := by
      have hk := hTab ⟨f.fiscalYearStartYear - 2025, by omega⟩
      have heq : 2025 + (f.fiscalYearStartYear - 2025) = f.fiscalYearStartYear := by omega
      simpa [heq] using hk
    exact Int.not_lt.mpr hGe
  have h1 : ¬ f.bnrEurRateLastDayOfFiscalYearLei ≤ 0 := Rat.not_le.mpr hFx
  have h2 : ¬ f.remainingCarried2023ExcessForThisYearLei < 0 := Rat.not_lt.mpr hC19
  have h3 : ¬ f.outstandingEligibleImcaIcasFinancingForThisYearLei < 0 := Rat.not_lt.mpr hC21
  have hNotLt24 : ¬ f.fiscalYearStartYear < 2024 := by omega
  simp [hCov, hCred, h1, h2, h3, hNotLt24, hb, hY, Core.Verdict.map]

/-! ## 8. Title II^1 IMCA Exemption, Fiscal-Group Member Separation, Retention Clawback & 2,500–5,000 Lei Assets (`Art. 45(21)`, `(21^1)`, `(21^3)`, `(22)`) -/

inductive Art45RetentionRegime where
  | imcaArt18s1
  | icasArt46s2
deriving DecidableEq, Repr

inductive Art45RetentionException where
  | none
  | litA_reorganizationTransfer
  | litB_liquidationOrBankruptcy
  | litC_destroyedLostDefectiveReplaced (properlyDocumented : Bool)
  | litC_stolenReplaced (judicialAuthorityProof : Bool)
  | litD_statutoryLegalObligation
deriving DecidableEq, Repr

inductive Art45TitleIIs1Scenario where
  | para21_and_22_imcaExemptionAndGroupMember
      (isFiscalGroupMember : Bool)
      (thisMemberSubjectToArt46s1Or46s2 : Option Bool)
      (anotherGroupMemberSubjectToArt46s1Or46s2 : Option Bool)
  | para21s1_retentionClawback
      (regime : Art45RetentionRegime)
      (deductionFiscalYearStartYear : Option Nat)
      (deductedWithinCutoff2026OrMod2027 : Option Bool)
      (economicUsefulLifeMonths : Nat)
      (heldMonths : Rat)
      (deductedAssetValueLei : Rat)
      (exception : Art45RetentionException)
  | para21s3_lowValueAsset2500To5000
      (entryFiscalValueLei : Rat)
      (heldAtCutoff2025Dec31OrModFiscalYear2026 : Option Bool)
      (remainingUnamortizedValueLei : Rat)
      (remainingUsefulLifeMonths : Nat)
deriving DecidableEq, Repr

inductive Art45TitleIIs1Status where
  | exemptFromImcaUnderArt45s21
  | subjectToGeneralImcaRulesMemberEvaluatedIndividually
  | retentionCompliantOrSafeHarborNoClawback
  | retentionBreachedRecalculateAndFileRectifyingReturn
  | lowValueAssetMonthlyRecoveryCalculated
  | outsideTransitionalScope
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art45TitleIIs1Result where
  status : Art45TitleIIs1Status
  requiredRetentionMonths : Option Rat
  baseAddbackOrMonthlyRecoveryLei : Option Rat
  nominalRateTaxImpactLei : Option Rat
  rectifyingReturnAndAccessoriesApplicable : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 45(21^1)` retention period in months: half of the economic useful life, at most 5 years. -/
private def para21s1RequiredMonths (lifeM : Nat) : Rat :=
  RatUtil.minRat ((lifeM : Rat) / 2) 60

/-- `Art. 45(21^1)` breach: a deducted asset left the patrimony before the retention period ended and none of the
    exceptions `lit. a)-d)` holds. -/
private def para21s1RetentionBreached (lifeM : Nat) (heldM dedVal : Rat) (exc : Art45RetentionException) : Bool :=
  let safeHarbor : Bool :=
    match exc with
    | .litA_reorganizationTransfer | .litB_liquidationOrBankruptcy | .litD_statutoryLegalObligation => true
    | .litC_destroyedLostDefectiveReplaced true | .litC_stolenReplaced true => true
    | _ => false
  dedVal != 0 && !(safeHarbor || para21s1RequiredMonths lifeM ≤ heldM)

/-- `Art. 45(21)`, `(21^1)`, `(21^3)`, and `(22)`:
    - `(21)` & `(22)`: exempts taxpayers subject to `Art. 46^1`/`46^2` from IMCA while enforcing
      strict **member-level** application in fiscal groups.
    - `(21^1)`: checks the supplied deduction-cutoff confirmation, excludes zero-deducted assets
      (`deductedAssetValueLei == 0` never triggers rectification/accessories), checks exact retention
      `min(economicUsefulLifeMonths / 2, 60)` and exceptions `lit. a)-d)`, and on breach applies:
      - `Art. 18^1` IMCA: `1%` for FY `2025`, `0.5%` for FY starting `2026` (`Art. 18^1(16)`);
      - `Art. 46^2` ICAS: `0.5%`.
      Both regimes require `deductionFyStartYear` before calculating a positive clawback
      (requesting it via `.needsEvidence` when omitted, and blocking pre-2025 years via
      `.beforeCoverage`).
      Reports nominal rate impact separately from actual quarterly/annual tax recalculation and
      conditional ("dupa caz") CPF accessories.
      A breach on an `Art. 46^2` asset deducted outside the cutoff asks for the year of the deduction, because
      `Art. 46^2` still allows deductions after the cutoff (`Art. 46^2(10)`, `OUG nr. 54/2026`).
    - `(21^3)`: verifies `[2500, 5000]` lei entry value and holding at `2025-12-31` / modified FY
      ending `2026`, computing exact monthly recovery `remainingUnamortizedValueLei / remainingMonths`. -/
private def art45TitleIIs1Outcome (c : Art45TitleIIs1Scenario) :
    Art45TitleIIs1Result :=
  match c with
  | .para21_and_22_imcaExemptionAndGroupMember _ thisSubj _ =>
      -- Under Art. 45(22), Art. 46^1 and 46^2 apply strictly per individual member!
      match thisSubj with
      | none =>
          ⟨.needsEvidence, none, none, none, none,
            [.inputFact "c_para21_and_22_imca_exemption_and_group_member_this_member_subject_to_art46s1_or46s2" []]⟩
      | some true => ⟨.exemptFromImcaUnderArt45s21, none, none, none, some false, []⟩
      | some false => ⟨.subjectToGeneralImcaRulesMemberEvaluatedIndividually, none, none, none, some false, []⟩
  | .para21s1_retentionClawback reg dedFyOpt inCut lifeM heldM dedVal exc =>
      let badDedFy : Bool := match dedFyOpt with
        | none => false
        | some y => !credibleYear45 y
      if lifeM == 0 || heldM < 0 || dedVal < 0 || badDedFy then
        ⟨.invalidInput, none, none, none, none, []⟩
      else match inCut with
        | none =>
            ⟨.needsEvidence, none, none, none, none,
              [.inputFact "c_para21s1_retention_clawback_deducted_within_cutoff2026_or_mod2027" []]⟩
        | some false =>
            if reg == .icasArt46s2 && dedFyOpt.isNone && para21s1RetentionBreached lifeM heldM dedVal exc then
              ⟨.needsEvidence, none, none, none, none,
                [.inputFact "c_para21s1_retention_clawback_deduction_fiscal_year_start_year" []]⟩
            else
              ⟨.outsideTransitionalScope, none, some 0, some 0, some false, []⟩
        | some true =>
            let invalidCutFy : Bool := match dedFyOpt with
              | none => false
              | some y => y < 2024 || 2026 < y -- statutory-date: Codul fiscal Art. 18^1(17), Art. 45(21^1) (OUG nr. 89/2025)
            if invalidCutFy then
              ⟨.invalidInput, none, none, none, none, []⟩
            else
              let reqM := para21s1RequiredMonths lifeM
              if dedVal == 0 then
                ⟨.outsideTransitionalScope, some reqM, some 0, some 0, some false, []⟩
              else
                if !para21s1RetentionBreached lifeM heldM dedVal exc then
                  ⟨.retentionCompliantOrSafeHarborNoClawback, some reqM, some 0, some 0, some false, []⟩
                else match dedFyOpt with
                  | none =>
                      ⟨.needsEvidence, some reqM, none, none, none,
                        [.inputFact "c_para21s1_retention_clawback_deduction_fiscal_year_start_year" []]⟩
                  | some y =>
                      let rate : Rat := match reg with
                        | .icasArt46s2 => (5 / 1000 : Rat)
                        | .imcaArt18s1 =>
                            match (RoFiscal.Parameters.Companies.minimumTurnoverTaxRate.stepOn (ymd (y : Int) 1 1)).value with
                            | some r => r.toRat
                            | none => (1 / 100 : Rat)
                      ⟨.retentionBreachedRecalculateAndFileRectifyingReturn,
                        some reqM, some dedVal, some (rate * dedVal), some true, []⟩
  | .para21s3_lowValueAsset2500To5000 entryV heldOpt remV remM =>
      if entryV < 0 || remV < 0 || entryV < remV || remM == 0 then
        ⟨.invalidInput, none, none, none, none, []⟩
      else if entryV < 2500 || 5000 < entryV then
        ⟨.outsideTransitionalScope, none, some 0, none, some false, []⟩
      else match heldOpt with
        | none =>
            ⟨.needsEvidence, none, none, none, none,
              [.inputFact "c_para21s3_low_value_asset2500_to5000_held_at_cutoff2025_dec31_or_mod_fiscal_year2026" []]⟩
        | some false => ⟨.outsideTransitionalScope, none, some 0, none, some false, []⟩
        | some true =>
            ⟨.lowValueAssetMonthlyRecoveryCalculated, none, some (remV / (remM : Rat)), none, some false, []⟩

/-- `Art. 45(21^1)` names only the `Art. 46^2(2)` deductions made while that paragraph was in force `"până la data de
    31 decembrie 2026 inclusiv/ultima zi a anului fiscal modificat care se încheie în anul 2027 inclusiv"`.
    `OUG nr. 54/2026 Art. 10(1) pct. 2` extends `Art. 46^2` and leaves this wording. While `Art. 46^2` is in force, its
    paragraph (11) asks for the recalculation; no stored text says whether the retention duty of a later deduction
    goes on after `Art. 46^2` ends. True for a breach on an asset deducted after the cutoff, in a fiscal year that
    `Art. 46^2(10)` can still cover. -/
private def breachOnIcasDeductionAfterCutoff : Art45TitleIIs1Scenario → Bool
  | .para21s1_retentionClawback reg (some y) (some false) lifeM heldM dedVal exc =>
      reg == .icasArt46s2 &&
      2027 ≤ y && y ≤ Art46s2.art46s2LastModifiedCloseYear && -- statutory-date: Codul fiscal Art. 45(21^1) (OUG nr. 89/2025)
      0 ≤ heldM && 0 < dedVal && para21s1RetentionBreached lifeM heldM dedVal exc
  | _ => false

/-- `Art. 45(21)`, `(21^1)`, `(21^3)`, and `(22)` with coverage gate: when `(21^1)` specifies a
    `deductionFyStartYear` before `art45CoveredFrom` (`2025-01-01`), recalculating that pre-2025
    deduction returns `.beforeCoverage`. `(21)/(22)` and `(21^3)` carry no date input and evaluate
    directly. A breach on an `Art. 46^2` asset deducted after the cutoff of `(21^1)` is an open question
    (`breachOnIcasDeductionAfterCutoff`). -/
def evalArt45TitleIIs1ExemptionRetentionAndGroup (c : Art45TitleIIs1Scenario) :
    Verdict Art45TitleIIs1Result :=
  let operativeDay : Option Day := match c with
    | .para21_and_22_imcaExemptionAndGroupMember .. => none
    | .para21s1_retentionClawback _ dedFyOpt .. => dedFyOpt.map (fun y => ymd y 1 1)
    | .para21s3_lowValueAsset2500To5000 .. => none
  if breachOnIcasDeductionAfterCutoff c then .blocked (.disputed 45211)
  else art45Gate operativeDay (art45TitleIIs1Outcome c)

/-- Evaluator invariant on `Art. 45(21^1)`: zero deducted asset value never orders a rectifying
    return or accessories, and `requiredRetentionMonths` is bounded by 60 months. -/
theorem art45_21s1_zero_deducted_never_rectifies (reg : Art45RetentionRegime)
    (lifeM : Nat) (hLife : lifeM ≠ 0) (heldM : Rat) (hHeld : 0 ≤ heldM)
    (exc : Art45RetentionException) :
    let res := art45TitleIIs1Outcome
      (.para21s1_retentionClawback reg none (some true) lifeM heldM 0 exc)
    evalArt45TitleIIs1ExemptionRetentionAndGroup
      (.para21s1_retentionClawback reg none (some true) lifeM heldM 0 exc) = .value res ∧
    res.status = .outsideTransitionalScope ∧
    res.rectifyingReturnAndAccessoriesApplicable = some false ∧
    ∃ reqM, res.requiredRetentionMonths = some reqM ∧ reqM ≤ 60 := by
  refine ⟨rfl, ?_⟩
  unfold art45TitleIIs1Outcome
  have hNotLt : ¬ heldM < 0 := Rat.not_lt.mpr hHeld
  have hLifeB : (lifeM == 0) = false := beq_false_of_ne hLife
  simp [hLifeB, hNotLt]
  unfold para21s1RequiredMonths RatUtil.minRat
  split
  · assumption
  · exact Rat.le_refl

/-- `Art. 45(21^3)` transitional recovery: existing assets at `2025-12-31` (or last day of modified FY
    ending in 2026) with entry value in the verbatim closed interval `[2,500, 5,000]` continue recovering
    remaining unamortized value over remaining normal useful life. -/
def evalArt45Para21s3Transitional (fiscalYear : InventoryFiscalYear) (entryDay : Day)
    (disposalDay : Option Day) (entryValue : Rat) (rec : TransitionalRecovery) :
    Option TransitionalRecovery := do
  let cutoff ← fiscalYear.cutoffDay
  let retained := disposalDay.all (cutoff < ·)
  if entryDay ≤ cutoff ∧ retained ∧ 2500 ≤ entryValue ∧ entryValue ≤ 5000 ∧ 0 < rec.remainingMonths then
    some rec
  else none

/-! ## 9. Kernel-Verified Boundary & Worked-Example Suite -/

theorem art45_worked_examples :
    -- 1. Art. 45(1): up-to-2005-04-30 instalment taxes 200 due revenue & deducts 80 proportional expense;
    --    Art. 45(2): 2010 breach returns beforeCoverage, while an ongoing 2005 building breached in 2025 evaluates
    (evalArt45LegacyPre2020Transitions
      (.para1_instalmentSaleUpTo2005Apr30 (ymd 2005 4 30) 1000 200 400)) =
      .value ⟨.eligibleCalculated, some 200, some 80, some false, []⟩ ∧
    (evalArt45LegacyPre2020Transitions
      (.para2_twentyPctDepreciationRetention (ymd 2005 4 30) 120 59 20000)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45LegacyPre2020Transitions
      (.para2_twentyPctDepreciationRetention (ymd 2005 4 30) 600 240 20000)) =
      .value ⟨.retentionBreachedRecalculateCitWithAccessories, some 20000, none, some true, []⟩ ∧
    (evalArt45LegacyPre2020Transitions
      (.para2_twentyPctDepreciationRetention (ymd 2005 4 30) 600 300 20000)) =
      .value ⟨.eligibleCalculated, none, some 20000, some false, []⟩ ∧
    -- Pre-2025 assessment periods in Art. 45(3), (4), (7) return beforeCoverage 2025-01-01
    (evalArt45LegacyPre2020Transitions
      (.para3_pre2013PermanentEstablishmentLossRecovery 2012 2015 80 100 0)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45LegacyPre2020Transitions
      (.para4_reinvestedProfit2014To2016 .multiYearConsecutiveConstruction (ymd 2016 6 15) (ymd 2014 3 1) 75000 25000)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45LegacyPre2020Transitions
      (.para7_cashRegister2018_2019Addback 2019 2020 (some true) 1600)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 2. Art. 45(5): open-question window 2020-12-24..2020-12-31 surfaces dual readings & rejects arbitrary dates
    (evalArt45IfrsLeasingCutoff ⟨some true, ymd 2020 12 28, none⟩) =
      ⟨.disputedLaw296EffectiveDateWindow2020Dec24To31, none, some true, some false, []⟩ ∧
    (evalArt45IfrsLeasingCutoff ⟨some true, ymd 2020 12 28, some (ymd 2020 12 29)⟩).status =
      .invalidInput ∧
    -- 3. Art. 45(6), (9), (10), (18): pre-2025 returns beforeCoverage; 2025 OUG 153 excludes scholarships & cash registers; 14.99% rejected
    (evalArt45FiscalGroupCommencementAndOug153
      (.para6_fiscalGroupCommencement true (ymd 2022 1 1) (some true))) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45FiscalGroupCommencementAndOug153
      (.para6_fiscalGroupCommencement true (ymd 2025 7 1) (some true))).map (·.status) =
      .value .eligibleOrCalculated ∧
    (evalArt45FiscalGroupCommencementAndOug153
      (.para9_and_18_oug153AnnualDeductions 2024 (some true) 1000 500 800 300)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45FiscalGroupCommencementAndOug153
      (.para9_and_18_oug153AnnualDeductions 2025 (some true) 1000 500 800 300)) =
      .value ⟨.eligibleOrCalculated, some true, some 1300, some 1300, []⟩ ∧
    (evalArt45FiscalGroupCommencementAndOug153
      (.para10_groupMemberIndividualOug153Reduction 2025 1000 (1499 / 100) (some true))).map (·.status) =
      .value .invalidInput ∧
    -- 4. Art. 45(8), (11), (12), (15), (21^4) + CPF Art. 155(2): para8 gates on fiscalYearStartYear (Oct-Dec 2024 blocks even though due Jan 2025); filing-only scenarios gate on due day
    (evalArt45FilingAndPaymentDeadlines
      (.para8_q1Advance2022To2026 2024 (ymd 2024 10 1) (ymd 2024 12 31) (some true) (some true) (some false) 1000)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para21s4_sixMonthReturnFrom2026 2024 (ymd 2024 6 30) .ordinaryContinuingYear true)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para15_redirection2023OrMod2024 false (ymd 2023 12 31) (some true))) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para11_consolidatedOug153ReturnAndQ4Comm 2024 (ymd 2025 6 30) (some true) (some true))) =
      .value ⟨.deadlineCalculated, some (ymd 2025 12 25), some (ymd 2025 12 19), none, some true, some (ymd 2025 12 25), []⟩ ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para21s4_sixMonthReturnFrom2026 2026 (ymd 2026 6 30) .ordinaryContinuingYear true)) =
      .value ⟨.deadlineCalculated, some (ymd 2026 12 25), some (ymd 2026 12 21), none, some true, none, []⟩ ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para21s4_sixMonthReturnFrom2026 2026 (ymd 2026 12 31) .modifiedFiscalYearReversionToCalendarArt16s5s1a false)) =
      .value ⟨.deadlineCalculated, some (ymd 2027 3 25), some (ymd 2027 3 25), none, some true, none, []⟩ ∧
    -- 5. Art. 45(16)-(17): calendar 2024 returns beforeCoverage; modified FY 2024-2025 converts once; 2026 non-repeat
    (evalArt45Oug115_2023CutoffsAndCashRegisters
      (.para16_and_17_carryforwardAndCashRegisterConversion true false 2024 2024 2000 400 (some true))) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45Oug115_2023CutoffsAndCashRegisters
      (.para16_and_17_carryforwardAndCashRegisterConversion true true 2025 2024 2000 400 (some true))) =
      .value ⟨.convertedToExpenseEquivalentAndDepreciationDenied, some false, some 2000, some 400, []⟩ ∧
    (evalArt45Oug115_2023CutoffsAndCashRegisters
      (.para16_and_17_carryforwardAndCashRegisterConversion true false 2026 2026 2000 400 (some true))) =
      .value ⟨.postConversionYearNoRepeatConversion, some false, some 0, some 400, []⟩ ∧
    -- 6. Art. 45(19), (21^2), (23): 2024 returns beforeCoverage; 2025 allocates 3M + 2.5M = 5.5M against 5M EUR-1M cap -> 500k overflow
    (evalArt45BorrowingCostCapAllocation ⟨2024, 5, 3000000, 2500000, some true⟩) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45BorrowingCostCapAllocation ⟨2025, 5, 3000000, 2500000, some true⟩) =
      .value ⟨.allocatedToEur1MCeiling, some 5000000, some 5500000, some 0, some 500000, some .substitutedArt46s2Para2And7From2025, []⟩ ∧
    -- 7. Art. 45(21^1) + Art. 18^1(16): 2024 deductionFy returns beforeCoverage; omitted deductionFy requests evidence for BOTH IMCA and ICAS; 2026 IMCA uses 0.5%; 2025 IMCA uses 1%; 2025 ICAS uses 0.5%
    (evalArt45TitleIIs1ExemptionRetentionAndGroup
      (.para21s1_retentionClawback .imcaArt18s1 (some 2024) (some true) 100 49 100000 .none)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45TitleIIs1ExemptionRetentionAndGroup
      (.para21s1_retentionClawback .imcaArt18s1 (some 2026) (some true) 100 49 100000 .none)) =
      .value ⟨.retentionBreachedRecalculateAndFileRectifyingReturn, some 50, some 100000, some 500, some true, []⟩ ∧
    (evalArt45TitleIIs1ExemptionRetentionAndGroup
      (.para21s1_retentionClawback .imcaArt18s1 (some 2025) (some true) 100 49 100000 .none)) =
      .value ⟨.retentionBreachedRecalculateAndFileRectifyingReturn, some 50, some 100000, some 1000, some true, []⟩ ∧
    (evalArt45TitleIIs1ExemptionRetentionAndGroup
      (.para21s1_retentionClawback .icasArt46s2 none (some true) 100 49 100000 .none)) =
      .value ⟨.needsEvidence, some 50, none, none, none,
        [.inputFact "c_para21s1_retention_clawback_deduction_fiscal_year_start_year" []]⟩ ∧
    (evalArt45TitleIIs1ExemptionRetentionAndGroup
      (.para21s1_retentionClawback .icasArt46s2 (some 2024) (some true) 100 49 100000 .none)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt45TitleIIs1ExemptionRetentionAndGroup
      (.para21s1_retentionClawback .icasArt46s2 (some 2025) (some true) 100 49 100000 .none)) =
      .value ⟨.retentionBreachedRecalculateAndFileRectifyingReturn, some 50, some 100000, some 500, some true, []⟩ ∧
    -- 8. Regression suite on covered dates
    (evalArt45FilingAndPaymentDeadlines
      (.para8_q1Advance2022To2026 2026 (ymd 2026 1 1) (ymd 2026 3 31) (some true) (some true) (some true) 1000)).map (·.status) =
      .value .invalidInput ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para8_q1Advance2022To2026 2026 (ymd 2026 1 1) (ymd 2026 1 1) (some true) (some true) (some true) 1000)).map (·.status) =
      .value .invalidInput ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para8_q1Advance2022To2026 2026 (ymd 2026 1 1) (ymd 2026 1 31) (some true) (some true) (some true) 1000)) =
      .value ⟨.shortInitialQuarterUsesGeneralRule, none, none, none, none, none, []⟩ ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para8_q1Advance2022To2026 2026 (ymd 2026 2 1) (ymd 2026 2 28) (some true) (some true) (some true) 1000)).map (·.status) =
      .value .invalidInput ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para8_q1Advance2022To2026 2026 (ymd 2026 11 1) (ymd 2026 12 31) (some true) (some true) (some true) 1000)).map (·.status) =
      .value .invalidInput ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para8_q1Advance2022To2026 2026 (ymd 2026 2 1) (ymd 2026 2 28) (some true) (some true) none 1000)).map (·.status) =
      .value .invalidInput ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para8_q1Advance2022To2026 2026 (ymd 2026 10 1) (ymd 2026 11 30) (some true) (some true) (some true) 1000)) =
      .value ⟨.shortInitialQuarterUsesGeneralRule, none, none, none, none, none, []⟩ ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para8_q1Advance2022To2026 2026 (ymd 2026 11 1) (ymd 2027 1 31) (some true) (some true) (some false) 1000)) =
      .value ⟨.deadlineCalculated, some (ymd 2027 2 25), some (ymd 2027 2 25), some 160, some true, none, []⟩ ∧
    (evalArt45FilingAndPaymentDeadlines
      (.para21s4_sixMonthReturnFrom2026 2026 (ymd 2026 12 31) .liquidationOrDissolutionArt41s16Or17 false)) =
      .value ⟨.outsideTransitionalWindow, none, none, none, none, none, []⟩ ∧
    (evalArt45LegacyPre2020Transitions
      (.para3_pre2013PermanentEstablishmentLossRecovery 2012 2025 80 100 101)).map (·.status) = .value .invalidInput ∧
    (evalArt45LegacyPre2020Transitions
      (.para3_pre2013PermanentEstablishmentLossRecovery 2012 2025 80 (-10) 1)).map (·.status) = .value .invalidInput ∧
    (evalArt45Oug115_2023CutoffsAndCashRegisters
      (.para16_and_17_carryforwardAndCashRegisterConversion true true 2025 2024 30 100 (some false))) =
      .value ⟨.convertedToExpenseEquivalentNoDepreciationDisallowed, some false, some 30, some 0, []⟩ := by
  decide +kernel

/-- `Art. 45(21^1)` for `Art. 46^2` assets on both sides of its cutoff: a deduction of fiscal year 2026 inside the cutoff
    is recalculated at `0.5%`; a breach on a deduction of 2027 to 2029 is an open question; a kept asset, an exception,
    a deduction of 2030 and a minimum turnover tax deduction (`Art. 18^1(17)`) owe nothing under `(21^1)`; without the
    year of the deduction the year is asked for. -/
theorem art45_21s1_icas_deductions_after_cutoff :
    let icas := fun (year : Option Nat) (inCutoff : Bool) (held : Rat) (exc : Art45RetentionException) =>
      evalArt45TitleIIs1ExemptionRetentionAndGroup
        (.para21s1_retentionClawback .icasArt46s2 year (some inCutoff) 100 held 100000 exc)
    let owesNothing : Art45TitleIIs1Result := ⟨.outsideTransitionalScope, none, some 0, some 0, some false, []⟩
    icas (some 2026) true 49 .none =
      .value ⟨.retentionBreachedRecalculateAndFileRectifyingReturn, some 50, some 100000, some 500, some true, []⟩ ∧
    icas (some 2027) false 49 .none = .blocked (.disputed 45211) ∧
    icas (some 2028) false 49 .none = .blocked (.disputed 45211) ∧
    icas (some 2029) false 49 .none = .blocked (.disputed 45211) ∧
    icas (some 2030) false 49 .none = .value owesNothing ∧
    icas (some 2027) false 50 .none = .value owesNothing ∧
    icas (some 2027) false 49 .litA_reorganizationTransfer = .value owesNothing ∧
    icas none false 49 .none = .value ⟨.needsEvidence, none, none, none, none,
      [.inputFact "c_para21s1_retention_clawback_deduction_fiscal_year_start_year" []]⟩ ∧
    evalArt45TitleIIs1ExemptionRetentionAndGroup
      (.para21s1_retentionClawback .imcaArt18s1 (some 2027) (some false) 100 49 100000 .none) = .value owesNothing := by
  decide +kernel

/-- `Art. 16(5^1) lit. b)` and `Art. 45(21^4)`: a cycle that moves from April-March to February-January makes one fiscal
    year from 1 April 2026 to 31 January 2028, whose return and payment are due on 25 July 2028. A year cannot close in the
    third calendar year after its start, and a return to the calendar year closes at the latest in the next one. A
    liquidation opened in 2025 makes one year from 1 January 2026 to its closing day, in 2028 or later, and follows
    `Art. 41(16)` instead (`Art. 16(6)`). It cannot close before it starts. -/
theorem art45_21s4_extended_year_deadline :
    let due := fun (close : Day) (ending : Art45YearEndingKind) =>
      evalArt45FilingAndPaymentDeadlines (.para21s4_sixMonthReturnFrom2026 2026 close ending false)
    due (ymd 2028 1 31) .ordinaryContinuingYear =
      .value ⟨.deadlineCalculated, some (ymd 2028 7 25), some (ymd 2028 7 25), none, some true, none, []⟩ ∧
    (due (ymd 2028 1 31) .unknown).map (·.status) = .value .needsEvidence ∧
    (due (ymd 2029 1 31) .ordinaryContinuingYear).map (·.status) = .value .invalidInput ∧
    [ymd 2026 6 15, ymd 2027 12 31, ymd 2028 1 31, ymd 2030 5 20].all (fun close =>
      (due close .liquidationOrDissolutionArt41s16Or17).map (·.status) == .value .outsideTransitionalWindow) = true ∧
    (due (ymd 2025 12 31) .liquidationOrDissolutionArt41s16Or17).map (·.status) = .value .invalidInput ∧
    (due (ymd 2028 12 31) .modifiedFiscalYearReversionToCalendarArt16s5s1a).map (·.status) = .value .invalidInput ∧
    due (ymd 2027 12 31) .modifiedFiscalYearReversionToCalendarArt16s5s1a =
      .value ⟨.deadlineCalculated, some (ymd 2028 3 25), some (ymd 2028 3 27), none, some true, none, []⟩ := by
  decide +kernel

theorem art45_missing_facts_examples :
    (evalArt45FilingAndPaymentDeadlines
      (.para21s4_sixMonthReturnFrom2026 2026 (ymd 2026 12 31) .unknown false)).map (·.missingFacts) =
      .value [.inputFact "c_para21s4_six_month_return_from2026_year_ending_kind" []] ∧
    (evalArt45IfrsLeasingCutoff ⟨none, ymd 2025 1 15, none⟩).missingFacts =
      [.inputFact "f_applies_ifrs" []] ∧
    (evalArt45BorrowingCostCapAllocation ⟨2025, 5, 3000000, 2500000, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_imca_icas_asset_acquired_within_cutoff" []] := by
  decide +kernel

end RoFiscal.Articles.Art45
