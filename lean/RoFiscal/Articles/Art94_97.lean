-- ABOUTME: Formalizes Romanian Fiscal Code Arts. 94(1)-(10) and 97(1)-(8^5) for securities, investment gold, interest, dividends, liquidation, and broker withholding.
-- ABOUTME: Covers gain/loss formulas, Art. 94(10)(a)-(f) timing/responsibility, Art. 97(4) regularization, per-symbol WAC/FIFO isolation, derivative definitive losses, and CPF deadlines.

import RoFiscal.Core.Dated
import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Income

namespace RoFiscal.Articles.CapitalGains

open RoFiscal.Core

/-- Effective date of `Legea nr. 141/2025` Art. II pct. 6, 7, 8, 26–28: `2025-08-01`. -/
def dayLaw141Start : Day := ymd 2025 8 1

/-- Effective date of 2026 rate reforms (`Legea 141/2025`, `Legea 239/2025`, `OUG 89/2025`): `2026-01-01`. -/
def dayReformStart : Day := ymd 2026 1 1

/-- Exact statutory percentage rates (positive denominators proved in core Lean). -/
def rate0Pct  : Rate := { num :=  0, den := 100, den_pos := by omega }
def rate1Pct  : Rate := { num :=  1, den := 100, den_pos := by omega }
def rate3Pct  : Rate := { num :=  3, den := 100, den_pos := by omega }
def rate6Pct  : Rate := { num :=  6, den := 100, den_pos := by omega }
def rate8Pct  : Rate := { num :=  8, den := 100, den_pos := by omega }
def rate10Pct : Rate := { num := 10, den := 100, den_pos := by omega }
def rate16Pct : Rate := { num := 16, den := 100, den_pos := by omega }
def rate20Pct : Rate := { num := 20, den := 100, den_pos := by omega }
def rate40Pct : Rate := { num := 40, den := 100, den_pos := by omega }
def rate70Pct : Rate := { num := 70, den := 100, den_pos := by omega }
def rate80Pct : Rate := { num := 80, den := 100, den_pos := by omega }

/-- Nonnegative integer clamp `max(0, x)` on `Int`. -/
def intMaxZero (x : Int) : Int :=
  if x ≤ 0 then 0 else x

/-- Collection & payment channel for Title IV tax liabilities. -/
inductive CollectionChannel where
  | exemptZero
  | withholdingMonthly25          -- Art. 97(1)-(3),(7),(8^4), Art. 101(1), Art. 110(6), Art. 111(6),(6^4), Art. 115(3)
  | withholdingAtInterestPayment  -- Art. 97(2): civil-contract loan interest paid at the interest payment event
  | withholdingJan25NextYear      -- Art. 97(7): dividends distributed but unpaid by Dec 31
  | withholdingLiquidationOnrc    -- Art. 97(5): corporate liquidation by final financial statement filing
  | withholdingAdvanceD212        -- Art. 115(2^1) & Art. 116(1^1): ANRP lit. k^1) advance payment regularized in D212
  | selfAssessmentD212            -- Art. 97^1(2), Art. 107(1)-(2), Art. 116(1)-(2^1), Art. 123(1^2)
  | taxpayerSelfAssessmentRegistered -- Art. 115(1^1): payer withholding relieved (lit. g) affidavit); taxpayer self-assesses
  | anafAssessment60Days          -- Art. 111(6): judicial/foreclosure/other real-estate transfer, 60 days from ANAF decision
  | taxAuditDecision              -- Art. 117: ANAF assessment decision (decizie de impunere)
  | quarterly25thSuspensive       -- Art. 111(6^1)-(6^3): 25th of month following quarter of receipt (payer has no accounts)
deriving DecidableEq, Repr

/-- `Art. 93(1)(e)`, in force from `ceiDWithdrawalTaxRate.earliest.first` (`Legea nr. 202/2026 Art. 20`):
    the fact is asked only for income realized from that day. `some true` is income realized in a CEI account while it is held. -/
def realizedInCeiAccount (incomeDay : Day) (ceiIncomeDuringHolding : Option Bool) : Option Bool :=
  if incomeDay < RoFiscal.Parameters.Income.ceiDWithdrawalTaxRate.earliest.first then some false else ceiIncomeDuringHolding

/-- The fact whether income is realized in a CEI account while it is held (`Art. 93(1)(e)`). -/
def fkCeiIncomeDuringHolding : FactKey := .transitionalAct 93010501

/-- The fact whether the administrator of the CEI account is a Romanian tax resident or a non-resident with a
    permanent establishment in Romania (`Art. 92(c)`, `Art. 130(3^2)`). -/
def fkCeiAdministratorInRomania : FactKey := .transitionalAct 93010502

/-- Whether `Art. 93(1)(e)` exempts income realized on `incomeDay`, or the fact still needed to tell: income
    "realizate în conturile de economii și de investiții CEI, pe perioada deținerii acestora", from
    `law202_2026_effDay`. `Art. 130(3^2)` taxes that income under `Art. 130(2)` "în situația în care
    administratorul de conturi este nerezident fiscal român și nu are sediu permanent în România", so the
    exemption also needs an administrator resident in Romania or with a permanent establishment there. -/
def ceiHoldingAnswer (incomeDay : Day) (ceiIncomeDuringHolding ceiAdministratorInRomania : Option Bool) :
    Except FactKey Bool :=
  match realizedInCeiAccount incomeDay ceiIncomeDuringHolding with
  | none => .error fkCeiIncomeDuringHolding
  | some false => .ok false
  | some true =>
      match ceiAdministratorInRomania with
      | none => .error fkCeiAdministratorInRomania
      | some inRomania => .ok inRomania

/-- `ceiHoldingAnswer` as a verdict with caller-provided input-fact keys. -/
def ceiHoldingExemptWith (ceiKey adminKey : FactKey) (incomeDay : Day)
    (ceiIncomeDuringHolding ceiAdministratorInRomania : Option Bool) :
    Verdict Bool :=
  match ceiHoldingAnswer incomeDay ceiIncomeDuringHolding ceiAdministratorInRomania with
  | .ok exempt => .value exempt
  | .error key =>
      .blocked (.missing [if key == fkCeiAdministratorInRomania then adminKey else ceiKey])

/-- `ceiHoldingAnswer` as a verdict: a fact still needed blocks with `.missing`. -/
def ceiHoldingExempt (incomeDay : Day) (ceiIncomeDuringHolding ceiAdministratorInRomania : Option Bool) :
    Verdict Bool :=
  ceiHoldingExemptWith fkCeiIncomeDuringHolding fkCeiAdministratorInRomania incomeDay
    ceiIncomeDuringHolding ceiAdministratorInRomania

/-- Statutory holding-period threshold in days (`Art. 97(8^1)`: "mai mare de 365 de zile inclusiv"). -/
def brokerLongTermDays : Nat := 365

/-- Statutory `Art. 97(8^1)` withholding rate (`1%/3%` in 2025 -> `3%/6%` from `2026-01-01`). -/
def brokerWithholdingRate (txDay : Day) (heldDays : Nat) : Rate :=
  if txDay < dayReformStart then
    if brokerLongTermDays ≤ heldDays then rate1Pct else rate3Pct
  else
    if brokerLongTermDays ≤ heldDays then rate3Pct else rate6Pct

/-- The dated schedules `intermediaryLongHoldingGainTaxRate` and `intermediaryShortHoldingGainTaxRate`
    hold the rates of `brokerWithholdingRate` on every day from their first step, and block every
    earlier day. A changed schedule value makes this false, so the build stops until
    `brokerWithholdingRate` follows it. -/
theorem brokerWithholdingRate_scheduled (d : Day) :
    (RoFiscal.Parameters.Income.intermediaryLongHoldingGainTaxRate.eval d).map Rate.toRat =
      (if d < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
       else .value (brokerWithholdingRate d brokerLongTermDays).toRat) ∧
    (RoFiscal.Parameters.Income.intermediaryShortHoldingGainTaxRate.eval d).map Rate.toRat =
      (if d < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
       else .value (brokerWithholdingRate d 0).toRat) := by
  unfold Schedule.eval Schedule.on Schedule.stepOn brokerWithholdingRate
  simp only [RoFiscal.Parameters.Income.intermediaryLongHoldingGainTaxRate,
    RoFiscal.Parameters.Income.intermediaryShortHoldingGainTaxRate, List.foldl, Option.any_none,
    Bool.false_eq_true, ite_false, dayReformStart, brokerLongTermDays]
  by_cases h1 : d < ymd 2025 1 1
  · simp [h1, Verdict.map]
  · by_cases h2 : d < ymd 2026 1 1
    · have h3 : ¬ ymd 2026 1 1 ≤ d := Int.not_le.mpr h2
      simp only [h1, h2, h3, ↓reduceIte, Verdict.map]
      decide +kernel
    · have h3 : ymd 2026 1 1 ≤ d := Int.not_lt.mp h2
      simp only [h1, h2, h3, ↓reduceIte, Verdict.map]
      decide +kernel

/-- The `Art. 97(8^1)` rate on the day of the transfer, read from the two intermediary schedules: the
    rate for a holding of at least `365` days, or the rate for a shorter one. A transfer day before the
    schedules start blocks with `.beforeCoverage`. -/
def evalBrokerWithholdingRate (txDay : Day) (heldDays : Nat) : Verdict Rate :=
  if brokerLongTermDays ≤ heldDays then
    RoFiscal.Parameters.Income.intermediaryLongHoldingGainTaxRate.eval txDay
  else
    RoFiscal.Parameters.Income.intermediaryShortHoldingGainTaxRate.eval txDay

/-- Single-transaction resident-broker withholding tax (`Art. 97(8^1),(8^5)`) at the rate in force on
    the day of the transfer. The day is tested first: a transfer before the schedules start blocks
    with `.beforeCoverage`, also for a loss. A loss on a covered day bears no tax. From 1 January 2027 a gain
    realized in a CEI account while it is held bears no tax (`Art. 93(1)(e)`). The intermediary that withholds
    is resident in Romania or has a permanent establishment there (`Art. 96^1(1)`), so the administrator test
    of `ceiHoldingExempt` holds for it. -/
def evalBrokerGainWithholding (txDay : Day) (heldDays : Nat) (gainBani : Int)
    (ceiIncomeDuringHolding : Option Bool) : Verdict Rat :=
  (evalBrokerWithholdingRate txDay heldDays).bind fun rate =>
    if gainBani ≤ 0 then .value 0
    else
      match realizedInCeiAccount txDay ceiIncomeDuringHolding with
      | none => .blocked (.missing [.inputFact "cei_income_during_holding" []])
      | some true => .value 0
      | some false => .value (rate.exactBani gainBani)

/-- From 1 January 2025 both intermediary schedules of `Art. 97(8^1)` hold a rate. -/
theorem brokerRates_covered (d : Day) (hcov : ymd 2025 1 1 ≤ d) :
    ∃ rLong rShort,
      RoFiscal.Parameters.Income.intermediaryLongHoldingGainTaxRate.eval d = .value rLong ∧
      RoFiscal.Parameters.Income.intermediaryShortHoldingGainTaxRate.eval d = .value rShort := by
  refine ⟨_, _, eval_covered _ d hcov ?_, eval_covered _ d hcov ?_⟩ <;>
    (intro stop hstop; cases hstop)

/-- T3 (`Art. 97(8^1),(8^5)`): on every covered day the rate in force is `1%` or `3%` before
    `2026-01-01` and `3%` or `6%` from that day, by the 365-day holding period, and a loss bears no tax. -/
theorem broker_2026_scaling_and_loss_zero (d : Day) (hcov : ymd 2025 1 1 ≤ d) (heldDays : Nat) (g : Int)
    (cei : Option Bool) :
    (evalBrokerWithholdingRate d heldDays).map Rate.toRat =
      .value (if d < dayReformStart then
                (if brokerLongTermDays ≤ heldDays then rate1Pct.toRat else rate3Pct.toRat)
              else (if brokerLongTermDays ≤ heldDays then rate3Pct.toRat else rate6Pct.toRat)) ∧
    (g ≤ 0 → evalBrokerGainWithholding d heldDays g cei = .value 0) := by
  have hnot : ¬ d < ymd 2025 1 1 := Int.not_lt.mpr hcov
  obtain ⟨hlong, hshort⟩ := brokerWithholdingRate_scheduled d
  obtain ⟨rLong, rShort, hL, hS⟩ := brokerRates_covered d hcov
  constructor
  · unfold evalBrokerWithholdingRate
    by_cases hlt : brokerLongTermDays ≤ heldDays
    · simp only [hlt, ↓reduceIte, hlong, hnot, brokerWithholdingRate, Nat.le_refl]
      split <;> rfl
    · have h0 : ¬ brokerLongTermDays ≤ 0 := by decide
      simp only [hlt, ↓reduceIte, hshort, hnot, brokerWithholdingRate, h0]
      split <;> rfl
  · intro hg
    unfold evalBrokerGainWithholding evalBrokerWithholdingRate
    by_cases hlt : brokerLongTermDays ≤ heldDays
    · simp [hlt, hL, Verdict.bind, hg]
    · simp [hlt, hS, Verdict.bind, hg]

/-- One FIFO acquisition lot for a symbol (`Art. 97(8^1)` final sentence). Cost is pooled at symbol level! -/
structure BrokerLot where
  acquiredDay : Day
  qty : Nat
deriving DecidableEq, Repr

/-- Total share quantity across FIFO lots. -/
def sumBrokerLotQty : List BrokerLot → Nat
  | [] => 0
  | l :: ls => l.qty + sumBrokerLotQty ls

/-- Insert a `BrokerLot` into a lot list in ascending chronological `acquiredDay` order (`Art. 97(8^1)`). -/
def insertBrokerLotByDay (lot : BrokerLot) : List BrokerLot → List BrokerLot
  | [] => [lot]
  | x :: xs =>
      if lot.acquiredDay ≤ x.acquiredDay then lot :: x :: xs
      else x :: insertBrokerLotByDay lot xs

/-- Sort broker acquisition lots chronologically ascending by `acquiredDay` (`Art. 97(8^1)` FIFO). -/
def sortBrokerLotsByDay : List BrokerLot → List BrokerLot
  | [] => []
  | x :: xs => insertBrokerLotByDay x (sortBrokerLotsByDay xs)

/-- Consume `q` shares from FIFO lots oldest-first, returning `(takenLots, remainingLots)`. -/
def fifoTakeLots : List BrokerLot → Nat → List BrokerLot × List BrokerLot
  | [], _ => ([], [])
  | l :: ls, q =>
      if q == 0 then ([], l :: ls)
      else if l.qty ≤ q then
        let (t, r) := fifoTakeLots ls (q - l.qty)
        (l :: t, r)
      else
        ([{ acquiredDay := l.acquiredDay, qty := q }],
         { acquiredDay := l.acquiredDay, qty := l.qty - q } :: ls)

/-- Check that EVERY lot in the list was acquired on or before `saleDay` (`Art. 97(8^1)-(8^2)`). -/
def allLotsOnOrBefore (saleDay : Day) (lots : List BrokerLot) : Bool :=
  lots.all (fun l => decide (l.acquiredDay ≤ saleDay))

/-- Count units among FIFO-consumed lots held at least `365` days on `saleDay` (`Art. 97(8^1)`). -/
def countLongTermQty (saleDay : Day) : List BrokerLot → Nat
  | [] => 0
  | l :: ls =>
      let held := if l.acquiredDay ≤ saleDay then (saleDay - l.acquiredDay).toNat else 0
      (if brokerLongTermDays ≤ held then l.qty else 0) + countLongTermQty saleDay ls

/-- The rate of `Art. 123(1^2)` in force for the net gain of an income year, read from the dated
    schedule `annualCapitalGainTaxRate` on 1 January of that year: `10%` for income of 2025 (the Code
    as in force during 2025) and `16%` from income of 2026 (`Legea 239/2025 Art. XII pct. 16`,
    `Art. XIII alin. (2) lit. b)`). A year before the schedule starts blocks with `.beforeCoverage`. -/
def evalDirectCapitalGainTaxRate (incomeYear : Nat) : Verdict Rate :=
  RoFiscal.Parameters.Income.annualCapitalGainTaxRate.eval (ymd incomeYear 1 1)

/-- Income of 2024 is before coverage. The schedule holds `10%` for income of 2025 and `16%` for
    income of 2026 and 2027. -/
theorem evalDirectCapitalGainTaxRate_scheduled :
    evalDirectCapitalGainTaxRate 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalDirectCapitalGainTaxRate 2025).map Rate.toRat = .value rate10Pct.toRat ∧
    (evalDirectCapitalGainTaxRate 2026).map Rate.toRat = .value rate16Pct.toRat ∧
    (evalDirectCapitalGainTaxRate 2027).map Rate.toRat = .value rate16Pct.toRat := by
  decide +kernel

end RoFiscal.Articles.CapitalGains

namespace RoFiscal.Articles.Art94_97

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-!
## 1. Pinned Statutory Citations (`T05.tree`, 2026-12-10 Snapshot)

Pins all 24 active paragraphs of `Art. 94(1)-(11)` (11 nodes) and `Art. 97(1)-(8^5)` (13 nodes).
-/

private def art94_97Cites : List Cite := [
  { art := 9400, para :=  100, textSha := 0xdc637752f2cb88ae2c53caa54d10fa8a279ccfd92070816dad4d9316ea32b6ac }, -- Art. 94(1)
  { art := 9400, para :=  200, textSha := 0xeae8c8e1ff9df24e255640558251fb2f0b43750b51eca03035f03b5f9baff85d }, -- Art. 94(2)
  { art := 9400, para :=  300, textSha := 0x0f9b2d7a6b3b2b55d6cc26d2dc0acb719dc0b96ab66415c0b7ebbaa42045310e }, -- Art. 94(3)
  { art := 9400, para :=  400, textSha := 0x96503907d4920f1f334c5668199ecc3d156686c71fdfdc67df7f5f489796a75f }, -- Art. 94(4)
  { art := 9400, para :=  500, textSha := 0xbc63a2b8314df07261758521db114c3a2db8f3c455820e8bf56180d24f413ca2 }, -- Art. 94(5)
  { art := 9400, para :=  600, textSha := 0xdbc4b948f0e6e4ec988224973f89293e90b6bd01e70cd23f859c74b3a69cf1d7 }, -- Art. 94(6)
  { art := 9400, para :=  700, textSha := 0x5397564011b7e49c47b121867ddb9c878fa5bae34b4a5d8f2bba362225c14da6 }, -- Art. 94(7)
  { art := 9400, para :=  800, textSha := 0xd94c53a3d3ceb30454ee8ad6eae4d9ab7f3ec7632c6f8929ef888f6fe8bf64af }, -- Art. 94(8)
  { art := 9400, para :=  900, textSha := 0x5b5619b39a3a969f32cac1f81f910edfcc1eaf29d0ecb9e2e83e83be43dfbc00 }, -- Art. 94(9)
  { art := 9400, para := 1000, textSha := 0xe1731f726854bf31cfdbcda9d09d7315bd47b2482b3c371dfa6f8e4e6bf57769 }, -- Art. 94(10)
  { art := 9400, para := 1100, textSha := 0xc0c7e7e98237ad4d2fa5d01a37e0e484b0fbda7d24dd93abaf42cf5022ad6d90 }, -- Art. 94(11)
  { art := 9700, para :=  100, textSha := 0x758a0e6178750ed67b938955c2ea095f011136227bb4151d7673936321ce9595 }, -- Art. 97(1)
  { art := 9700, para :=  200, textSha := 0x6cfe07db4d21fd11bb9e427e1d1fd411512e5379706879f655fc58bc1421bb60 }, -- Art. 97(2)
  { art := 9700, para :=  300, textSha := 0x422f7e8caf9c5b334d6aab13a588e5c5b515606d1eaecbc1cb2a6f1d6e3d9789 }, -- Art. 97(3)
  { art := 9700, para :=  400, textSha := 0xeac97c6d63acc1967854225dc88d1614e61759a3f7a006d6d23591748ba72485 }, -- Art. 97(4)
  { art := 9700, para :=  500, textSha := 0x46f60068809da95761e417d8b6cb12bdfc430b24bf43b70a8308335b867dbd90 }, -- Art. 97(5)
  { art := 9700, para :=  600, textSha := 0x50c95baf08aef9d8aaca62cf2bf5d281229cd2c2bff49f0358a6611b4c8bd8a9 }, -- Art. 97(6)
  { art := 9700, para :=  700, textSha := 0x39745e96e3b33f60b454af738886309d1ae3b85c45793378b911959f69fede4e }, -- Art. 97(7)
  { art := 9700, para :=  800, textSha := 0x92979300fb317bde2eed12bc864ed943717e2d082f1328d3f0677f3ec23a4e8e }, -- Art. 97(8)
  { art := 9700, para :=  801, textSha := 0x2f822755455be9481c3a8fa27b2e927b6ed4a83201ad5b9cb2a57c0831de62aa }, -- Art. 97(8^1)
  { art := 9700, para :=  802, textSha := 0x58d382675f3ee6571b0ee24be3b6f6901e98834e543a4d4433866ec962da64f1 }, -- Art. 97(8^2)
  { art := 9700, para :=  803, textSha := 0xa109c4c00b655ac9ce8aaf5262281ca94a050143de19b526388381269e5301a1 }, -- Art. 97(8^3)
  { art := 9700, para :=  804, textSha := 0xe02133d3b319afd8ccf8d90a47a590cc3a18f1d4f84a27076a12eae64f2418fa }, -- Art. 97(8^4)
  { art := 9700, para :=  805, textSha := 0x8ddea8df9377f5b9769d7072171e1bbfd0107c81f2cbba6ae3fbc71f7e3bffa1 }  -- Art. 97(8^5)
]

theorem art94_97_cites_fresh :
    art94_97Cites.length = 24 ∧
    art94_97Cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true ∧
    art94_97Cites.all (fun c =>
      !Corpus.citeFresh RoFiscal.Generated.CF.T05.tree { art := c.art, para := c.para, textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Typed Blocker Identifiers & Exact Calendar / Arithmetic Helpers
-/

private def scopeIdArt94DerivativeExcluded : Nat := 9400101
private def scopeIdArt94InvalidSopFreePrice : Nat := 9400301
private def scopeIdArt94InvalidSopPaidPrice : Nat := 9400302
private def scopeIdArt94ExcessDebtAdjustment : Nat := 9400801
private def scopeIdArt97InvalidPublicDebt : Nat := 9700101
private def scopeIdArt97LendingOutsidePeriod : Nat := 9700301
private def scopeIdArt97LendingBadChrono : Nat := 9700302
private def scopeIdArt97LendingConflictingReturn : Nat := 9700303
private def scopeIdArt97RegNotPayerCalc : Nat := 9700401
private def scopeIdArt97RegPriorTaxMismatch : Nat := 9700402
private def scopeIdArt97DivDualInterim : Nat := 9700701
private def scopeIdArt97DivPaymentBeforeApproval : Nat := 9700702
private def scopeIdArt97DivPaidYearMismatch : Nat := 9700703
private def scopeIdArt97BrokerNonQualifyingIntermediary : Nat := 9708101
private def scopeIdArt97BrokerGoldExcluded : Nat := 9708102
private def scopeIdArt97BrokerInvalidQty : Nat := 9708103
private def scopeIdArt97BrokerFutureLot : Nat := 9708104
private def scopeIdArt97BrokerBadDerivativeChrono : Nat := 9708105

/-- Monthly state-budget remittance deadline (`Art. 97(1)-(3),(5),(7),(8),(8^4)` + `CPF Art. 75` & `Art. 155(2)`):
    - Month 11 (November): December 21 or preceding working day (`CPF Art. 155(2)`).
    - Month 12 (December): January 25 next year, rolled to next working day (`CPF Art. 75`).
    - Months 1-10: 25th of following month, rolled to next working day (`CPF Art. 75`). -/
private def monthly25DueDateVerdict (eventDay : Day) : Verdict Day :=
  let (y, m, _) := Core.dayToYmd eventDay
  if m == 11 then
    evalPrevWorkingDayVerdict (ymd y 12 21)
  else if m == 12 then
    evalNextWorkingDayVerdict (ymd (y + 1) 1 25)
  else
    evalNextWorkingDayVerdict (ymd y (m + 1) 25)

/-- Annual `Art. 96^1(1)(c)-(d)` / `Art. 132(2)` Form 205 deadline: last day of February inclusive of
    `incomeYear + 1` (Feb 28 or Feb 29 in leap years), rolled forward under `CPF Art. 75`. -/
private def art132s2AnnualDueDateVerdict (incomeYear : Nat) : Verdict Day :=
  let filingYear : Int := ((incomeYear + 1 : Nat) : Int)
  let lastFebDay : Nat := if isLeapYear filingYear then 29 else 28
  evalNextWorkingDayVerdict (ymd filingYear 2 lastFebDay)

/-- The `Art. 97(8^1)` rate on the day of the transfer, read from its schedule: the rate for a holding of at
    least `365` days, or the rate for a shorter one. A transfer before the first stored rate is before coverage. -/
def holdingRateForDay (txDay : Day) (heldDays : Nat) : Verdict Rate :=
  if RoFiscal.Articles.CapitalGains.brokerLongTermDays ≤ heldDays then
    RoFiscal.Parameters.Income.intermediaryLongHoldingGainTaxRate.eval txDay
  else
    RoFiscal.Parameters.Income.intermediaryShortHoldingGainTaxRate.eval txDay

/-- The first day the module answers: the first day of the stored dividend and intermediary rate schedules. -/
def firstCoveredDay : Day := ymd 2025 1 1

theorem firstCoveredDay_is_first_rate_day :
    firstCoveredDay = RoFiscal.Parameters.Income.dividendTaxRate.earliest.first ∧
    firstCoveredDay = RoFiscal.Parameters.Income.intermediaryLongHoldingGainTaxRate.earliest.first ∧
    firstCoveredDay = RoFiscal.Parameters.Income.intermediaryShortHoldingGainTaxRate.earliest.first := by
  decide

/-- Exact gain/loss subtraction on `Int` bani. -/
def signedGainBani (proceeds basis : Int) : Int :=
  proceeds - basis

/-!
## 3. Universal Algebraic & Holding-Period Invariants
-/

theorem gain_add_basis_eq_proceeds (proceeds basis : Int) :
    signedGainBani proceeds basis + basis = proceeds := by
  unfold signedGainBani
  omega

theorem withholding_net_add_tax_eq_gross (gross tax : Rat) :
    (gross - tax) + tax = gross :=
  Rat.sub_add_cancel

theorem wac_sold_cost_add_remaining_eq_pool (poolCost : Rat) (qtySold poolQty : Nat) :
    (poolCost * (qtySold : Rat) / (poolQty : Rat)) +
    (poolCost - poolCost * (qtySold : Rat) / (poolQty : Rat)) = poolCost := by
  rw [Rat.add_comm]
  exact Rat.sub_add_cancel

theorem holdingRateForDay_longTerm_ge_365 (txDay : Day) (heldDays : Nat) (h : 365 ≤ heldDays) :
    holdingRateForDay txDay heldDays = holdingRateForDay txDay 365 := by
  unfold holdingRateForDay RoFiscal.Articles.CapitalGains.brokerLongTermDays
  simp [h]

theorem holdingRateForDay_shortTerm_lt_365 (txDay : Day) (heldDays : Nat) (h : heldDays < 365) :
    holdingRateForDay txDay heldDays = holdingRateForDay txDay 0 := by
  unfold holdingRateForDay RoFiscal.Articles.CapitalGains.brokerLongTermDays
  have hnot : ¬(365 ≤ heldDays) := by omega
  simp [hnot]

/-- The rate of a transfer as a fraction, where the day has a stored rate. -/
private def holdingRateRat (txDay : Day) (heldDays : Nat) : Option Rat :=
  match holdingRateForDay txDay heldDays with
  | .value rate => some rate.toRat
  | _ => none

theorem holdingRateForDay_boundary_values :
    holdingRateForDay (ymd 2024 12 31) 364 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    holdingRateForDay (ymd 2024 12 31) 365 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    holdingRateRat (ymd 2025 1 1) 364 = some (3 / 100) ∧
    holdingRateRat (ymd 2025 1 1) 365 = some (1 / 100) ∧
    holdingRateRat (ymd 2025 12 31) 364 = some (3 / 100) ∧
    holdingRateRat (ymd 2025 12 31) 365 = some (1 / 100) ∧
    holdingRateRat (ymd 2026 1 1) 364 = some (6 / 100) ∧
    holdingRateRat (ymd 2026 1 1) 365 = some (3 / 100) ∧
    holdingRateRat (ymd 2027 12 31) 364 = some (6 / 100) ∧
    holdingRateRat (ymd 2027 12 31) 365 = some (3 / 100) := by
  decide +kernel

/-!
## 4. Rule 1: `Art. 94(1)-(8), (10)` — Securities & Investment Gold Gain/Loss, Basis & Determination Timing
-/

/-- Specific statutory operation covered by `Art. 94(1)-(8)`. -/
inductive Art94Operation where
  | generalSecurityTransfer
      (salePriceBani : Nat)
      (fiscalValueBani : Nat)
      (txCostsBani : Nat)
      (lendingTransferCostsBani : Nat)
      (costsDocumented : Option Bool)
  | massPrivatizationSale
      (salePriceBani : Nat)
      (nominalValueBani : Nat)
  | stockOptionsPlanSale
      (salePriceBani : Nat)
      (isFreeGrant : Bool)
      (preferentialPriceBani : Nat)
      (txCostsBani : Nat)
  | ordinarySecuritySale
      (salePriceBani : Nat)
      (purchasePriceBani : Nat)
      (sellAndTxCostsBani : Nat)
  | shortSaleClose
      (shortSaleProceedsBani : Nat)
      (closingPurchaseFiscalValueBani : Nat)
      (lendingCostsBani : Nat)
      (txCostsBani : Nat)
  | collateralEnforcementLender
      (collateralValueBani : Nat)
      (unreturnedSecuritiesFiscalValueBani : Nat)
  | securitiesLendingCommission
      (contractualLendingCommissionBani : Nat)
  | opcRedemption
      (redemptionValueBani : Nat)
      (purchaseOrSubscriptionPriceBani : Nat)
      (tradingOrSubscriptionCostsBani : Nat)
  | opcMarketTransfer
      (salePriceBani : Nat)
      (purchaseOrSubscriptionPriceBani : Nat)
      (tradingOrSubscriptionCostsBani : Nat)
  | investmentGoldTransfer
      (salePriceBani : Nat)
      (fiscalValueBani : Nat)
      (txCostsBani : Nat)
  | exchangeOrReorganizationDisposal
      (subsequentSalePriceBani : Nat)
      (art32Or33FiscalValueBani : Option Nat)
  | shareholderWithdrawalOrExclusion
      (grossEntitlementBani : Nat)
      (companyDebtsAdjustmentBani : Nat)
      (transferredSecuritiesFiscalValueBani : Nat)
deriving DecidableEq, Repr

/-- Statutory gain/loss determination trigger under `Art. 94(10)(a)-(f)` and `Art. 96^1(2)`. -/
inductive Art94DeterminationTrigger where
  | transactionConclusionDateArt94_10a
  | pricePaymentDateArt94_10b
  | shortSaleConclusionDateArt94_10c
  | lendingCommissionPaymentDateArt94_10d
  | opcRedemptionValuationDateArt94_10e
  | opcMarketTradeConclusionDateArt94_10f
  | investmentGoldTransferDateArt96s1_2
  | undetermined
deriving DecidableEq, Repr

/-- Party responsible for computing the gain/loss under `Art. 94(10)` & `Art. 96^1`. -/
inductive Art94ResponsibleParty where
  | art96s1IntermediaryEntity
  | incomeBeneficiaryTaxpayer
  | investmentGoldEntityOrTaxpayer
  | undetermined
deriving DecidableEq, Repr

/-- Typed status for `evalArt94GainLossAndTiming`. -/
inductive Art94GainStatus where
  | computed
  | needsDeterminationDate
  | needsCostDocumentation
  | needsArt32Or33FiscalBasis
  | needsArt96s1IntermediaryStatus
deriving DecidableEq, Repr

/-- Input facts for `evalArt94GainLossAndTiming`. -/
structure Art94GainFacts where
  isDerivativeInstrument : Bool
  operation : Art94Operation
  executedThroughArt96s1Entity : Option Bool
  transactionConclusionDay : Option Day
  pricePaymentDay : Option Day
  lendingCommissionPaymentDay : Option Day
  opcRedemptionValuationDay : Option Day
deriving DecidableEq, Repr

/-- Result of `evalArt94GainLossAndTiming`. All unresolved fields are `none` on missing-evidence states. -/
structure Art94GainResult where
  status : Art94GainStatus
  effectiveProceedsBani : Option Int
  effectiveFiscalValueAndCostsBani : Option Int
  realizedGainOrLossSignedBani : Option Int
  isPositiveGain : Option Bool
  determinationTrigger : Art94DeterminationTrigger
  responsibleParty : Art94ResponsibleParty
  determinationDay : Option Day
  excludedFromArt97_8s1Withholding : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkArt94NeedsEvidence (st : Art94GainStatus)
    (missing : List FactKey := []) : Art94GainResult :=
  { status := st
    effectiveProceedsBani := none
    effectiveFiscalValueAndCostsBani := none
    realizedGainOrLossSignedBani := none
    isPositiveGain := none
    determinationTrigger := .undetermined
    responsibleParty := .undetermined
    determinationDay := none
    excludedFromArt97_8s1Withholding := none
    missingFacts := missing }

private def art94DeterminationDateMissingFact : Art94DeterminationTrigger → List FactKey
  | .transactionConclusionDateArt94_10a
  | .shortSaleConclusionDateArt94_10c
  | .opcMarketTradeConclusionDateArt94_10f
  | .investmentGoldTransferDateArt96s1_2 => [.inputFact "f_transaction_conclusion_date" []]
  | .pricePaymentDateArt94_10b => [.inputFact "f_price_payment_date" []]
  | .lendingCommissionPaymentDateArt94_10d => [.inputFact "f_lending_commission_payment_date" []]
  | .opcRedemptionValuationDateArt94_10e => [.inputFact "f_opc_redemption_valuation_date" []]
  | .undetermined => []

private def art94StatusMissingFacts : Art94GainStatus → List FactKey
  | .needsCostDocumentation => [.inputFact "f_operation_general_security_transfer_costs_documented" []]
  | .needsArt32Or33FiscalBasis => [.inputFact "f_operation_exchange_or_reorganization_disposal_art32_or33_fiscal_value_lei" []]
  | .needsArt96s1IntermediaryStatus => [.inputFact "f_executed_through_art96s1_entity" []]
  | _ => []

private def art94IsGold : Art94Operation → Bool
  | .investmentGoldTransfer _ _ _ => true
  | _ => false

/-- The `Art. 94(10)` trigger, the responsible party and the day that determines the gain, for an operation
    executed through an `Art. 96^1` entity (`isThru`) or not. -/
private def art94Timing (f : Art94GainFacts) (isThru : Bool) :
    Art94DeterminationTrigger × Art94ResponsibleParty × Option Day :=
  match f.operation with
  | .investmentGoldTransfer _ _ _ =>
      (.investmentGoldTransferDateArt96s1_2, .investmentGoldEntityOrTaxpayer, f.transactionConclusionDay)
  | .shortSaleClose _ _ _ _ =>
      (.shortSaleConclusionDateArt94_10c,
       if isThru then .art96s1IntermediaryEntity else .incomeBeneficiaryTaxpayer,
       f.transactionConclusionDay)
  | .securitiesLendingCommission _ =>
      (.lendingCommissionPaymentDateArt94_10d,
       if isThru then .art96s1IntermediaryEntity else .incomeBeneficiaryTaxpayer,
       f.lendingCommissionPaymentDay)
  | .opcRedemption _ _ _ =>
      (.opcRedemptionValuationDateArt94_10e,
       if isThru then .art96s1IntermediaryEntity else .incomeBeneficiaryTaxpayer,
       f.opcRedemptionValuationDay)
  | .opcMarketTransfer _ _ _ =>
      (.opcMarketTradeConclusionDateArt94_10f,
       if isThru then .art96s1IntermediaryEntity else .incomeBeneficiaryTaxpayer,
       f.transactionConclusionDay)
  | _ =>
      if isThru then
        (.transactionConclusionDateArt94_10a, .art96s1IntermediaryEntity, f.transactionConclusionDay)
      else
        (.pricePaymentDateArt94_10b, .incomeBeneficiaryTaxpayer, f.pricePaymentDay)

/-- The gain is before coverage when the day that determines it is before `firstCoveredDay`, under both
    readings while it is not known whether an `Art. 96^1` entity executed the operation. -/
private def art94BeforeCoverage (f : Art94GainFacts) : Bool :=
  let before (isThru : Bool) : Bool := (art94Timing f isThru).2.2.any (· < firstCoveredDay)
  match f.executedThroughArt96s1Entity with
  | some isThru => before isThru
  | none => before true && before false

/-- `Art. 94(1)-(8)` & `Art. 94(10)(a)-(f)` (+ `Art. 96^1(2)`):
    Computes exact realized gain or loss across all non-derivative securities and investment-gold
    operations (general transfers with documented lending/transaction costs, mass privatization,
    free/preferential stock options plan, ordinary sale, short sale, collateral enforcement,
    lending commission, OPC redemption/market transfer, investment gold, Art. 32/33 exchange
    or reorganization disposal, and shareholder withdrawal/exclusion), and assigns the exact
    `Art. 94(10)` determination trigger, date, and responsible party. A gain whose determination day is
    before `firstCoveredDay` is blocked with `beforeCoverage` before any other test, and a gain whose day is not
    given asks for it, with its trigger and responsible party, and states no amount. -/
def evalArt94GainLossAndTiming (f : Art94GainFacts) : Verdict Art94GainResult :=
  if art94BeforeCoverage f then
    .blocked (.beforeCoverage firstCoveredDay)
  else if f.isDerivativeInstrument then
    .blocked (.outOfScope scopeIdArt94DerivativeExcluded)
  else
    let operationConflict : Option Nat :=
      match f.operation with
      | .stockOptionsPlanSale _ true pref _ =>
          if pref > 0 then some scopeIdArt94InvalidSopFreePrice else none
      | .stockOptionsPlanSale _ false pref _ =>
          if pref == 0 then some scopeIdArt94InvalidSopPaidPrice else none
      | .shareholderWithdrawalOrExclusion gross debts _ =>
          if debts > gross then some scopeIdArt94ExcessDebtAdjustment else none
      | _ => none
    match operationConflict with
    | some cid => .blocked (.conflict cid 94)
    | none =>
        let calcOpt : (Int × Int) ⊕ Art94GainStatus :=
          match f.operation with
          | .generalSecurityTransfer sale fv txC lendC docOpt =>
              if (txC > 0 || lendC > 0) && docOpt == none then
                .inr .needsCostDocumentation
              else
                let allowedCosts : Nat := if docOpt == some true then txC + lendC else 0
                .inl ((sale : Int), ((fv + allowedCosts : Nat) : Int))
          | .massPrivatizationSale sale nom =>
              .inl ((sale : Int), (nom : Int))
          | .stockOptionsPlanSale sale true _ _ =>
              -- Art. 94(3) final sentence: free SOP grant has strictly 0 fiscal value.
              .inl ((sale : Int), 0)
          | .stockOptionsPlanSale sale false pref txC =>
              .inl ((sale : Int), ((pref + txC : Nat) : Int))
          | .ordinarySecuritySale sale purch costs =>
              .inl ((sale : Int), ((purch + costs : Nat) : Int))
          | .shortSaleClose shortProc closeFv lendC txC =>
              .inl ((shortProc : Int), ((closeFv + lendC + txC : Nat) : Int))
          | .collateralEnforcementLender collVal unretFv =>
              .inl ((collVal : Int), (unretFv : Int))
          | .securitiesLendingCommission comm =>
              .inl ((comm : Int), 0)
          | .opcRedemption redVal purchOrSub costs =>
              .inl ((redVal : Int), ((purchOrSub + costs : Nat) : Int))
          | .opcMarketTransfer sale purchOrSub costs =>
              .inl ((sale : Int), ((purchOrSub + costs : Nat) : Int))
          | .investmentGoldTransfer sale fv costs =>
              .inl ((sale : Int), ((fv + costs : Nat) : Int))
          | .exchangeOrReorganizationDisposal sale (some art32Fv) =>
              .inl ((sale : Int), (art32Fv : Int))
          | .exchangeOrReorganizationDisposal _ none =>
              .inr .needsArt32Or33FiscalBasis
          | .shareholderWithdrawalOrExclusion grossEnt debts fv =>
              .inl ((grossEnt : Int) - debts, (fv : Int))
        match calcOpt with
        | .inr missSt => .value (mkArt94NeedsEvidence missSt (art94StatusMissingFacts missSt))
        | .inl (proceeds, basis) =>
            if !art94IsGold f.operation && f.executedThroughArt96s1Entity == none then
              .value (mkArt94NeedsEvidence .needsArt96s1IntermediaryStatus
                [.inputFact "f_executed_through_art96s1_entity" []])
            else
              let gain := signedGainBani proceeds basis
              let isThru := f.executedThroughArt96s1Entity == some true
              let (trigger, respParty, detDay) := art94Timing f isThru
              if detDay.isNone then
                .value { mkArt94NeedsEvidence .needsDeterminationDate (art94DeterminationDateMissingFact trigger) with
                  determinationTrigger := trigger, responsibleParty := respParty }
              else
              .value {
                status := .computed
                effectiveProceedsBani := some proceeds
                effectiveFiscalValueAndCostsBani := some basis
                realizedGainOrLossSignedBani := some gain
                isPositiveGain := some (decide (0 < gain))
                determinationTrigger := trigger
                responsibleParty := respParty
                determinationDay := detDay
                excludedFromArt97_8s1Withholding := some (art94IsGold f.operation || !isThru) }

/-- Universal `Art. 94(3)` free stock-options-plan theorem: free SOP grant always uses fiscal value 0
    and realizes exact gain equal to `salePriceBani` regardless of `txCostsBani`, on any covered day. -/
theorem sop_free_grant_zero_basis (salePrice txCosts : Nat) (isThru : Bool) (day : Day)
    (hd : firstCoveredDay ≤ day) :
    (match evalArt94GainLossAndTiming {
        isDerivativeInstrument := false
        operation := .stockOptionsPlanSale salePrice true 0 txCosts
        executedThroughArt96s1Entity := some isThru
        transactionConclusionDay := some day, pricePaymentDay := some day
        lendingCommissionPaymentDay := none, opcRedemptionValuationDay := none } with
      | .value r =>
          r.effectiveFiscalValueAndCostsBani == some 0 &&
          r.realizedGainOrLossSignedBani == some (salePrice : Int)
      | _ => false) = true := by
  unfold evalArt94GainLossAndTiming art94IsGold signedGainBani art94BeforeCoverage art94Timing
  cases isThru <;> simp_all [Int.not_lt.mpr]

/-!
## 5. Rule 2: `Art. 97(1), (2), (3), (4), (8)` — Interest Withholding, Borrowed-Securities Payouts & Discovery Regularization
-/

/-- Event category under `Art. 97(1)-(4)` and `Art. 97(8)`. -/
inductive Art97InterestEvent where
  | sightDepositOrHousingSavings
      (accountCreditDay : Day)
      (grossInterestBani : Nat)
  | termDeposit
      (accountCreditDay : Day)
      (grossInterestBani : Nat)
  | savingsInstrumentRedemption
      (redemptionDay : Day)
      (grossInterestBani : Nat)
  | civilContractLoanInterest
      (interestPaymentDay : Day)
      (grossInterestBani : Nat)
  | borrowedSecuritiesInterest
      (lendingStartDay : Day)
      (securitiesReturnDay : Option Day)
      (paidBeforeReturn : Option Bool)
      (paymentDay : Day)
      (grossInterestBani : Nat)
  | borrowedSecuritiesDividend
      (lendingStartDay : Day)
      (securitiesReturnDay : Option Day)
      (paidBeforeReturn : Option Bool)
      (distributionApprovalDay : Option Day)
      (paymentDay : Day)
      (grossDividendBani : Nat)
      (is2024InterimProtected : Bool)
      (is2025InterimProtected : Bool)
  | interestRegularizationDiscovery
      (discoveryDay : Day)
      (originalInterestBaseBani : Nat)
      (revisedInterestBaseBani : Nat)
      (taxAlreadyWithheldBani : Nat)
      (payerPerformedInitialCalc : Option Bool)
deriving DecidableEq, Repr

/-- Exact statutory withholding trigger under `Art. 97(1)-(4), (8)`. -/
inductive Art97InterestTrigger where
  | exemptCeiIncomeDuringHoldingArt93_1e
  | atAccountCreditMonthly25
  | atSavingsRedemptionMonthly25
  | atCivilLoanInterestPaymentImmediate
  | atBorrowedSecuritiesPaymentMonthly25
  | atDiscoveryMonthRegularizationArt97_4
  | exemptPublicDebtArt93_1a
  | undetermined
deriving DecidableEq, Repr

/-- Typed status for `evalArt97InterestAndRegularization`. -/
inductive Art97InterestStatus where
  | computed
  | exemptPublicDebt
  | exemptCeiIncomeDuringHolding
  | needsCeiIncomeDuringHoldingEvidence
  | needsCeiAdministratorEvidence
  | needsPaymentBeforeReturnEvidence
  | needsDistributionApprovalDay
  | needsPayerInitialCalcEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt97InterestAndRegularization`. -/
structure Art97InterestFacts where
  isExemptPublicDebtArt93_1a : Bool
  event : Art97InterestEvent
  /-- Income realized in a CEI account while it is held (`Art. 93(1)(e)`), asked for a savings instrument
      redeemed, and for interest or a dividend of securities lending paid, from 1 January 2027. -/
  ceiIncomeDuringHolding : Option Bool := none
  /-- The CEI account administrator is a Romanian tax resident or has a permanent establishment in Romania
      (`Art. 130(3^2)`), asked for income realized in a CEI account. -/
  ceiAdministratorInRomania : Option Bool := none
deriving DecidableEq, Repr

/-- Result of `evalArt97InterestAndRegularization`. -/
structure Art97InterestResult where
  status : Art97InterestStatus
  trigger : Art97InterestTrigger
  rateRat : Option Rat
  taxExactBani : Option Rat
  taxArt66RoundedBani : Option Int
  netPaidToBeneficiaryBani : Option Rat
  taxDifferenceSignedBani : Option Int
  regularizationStartYear : Option Nat
  regularizationStartMonth : Option Nat
  taxIsFinal : Option Bool
  remittanceDueDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def emptyInterestResult (st : Art97InterestStatus)
    (missing : List FactKey := []) : Art97InterestResult :=
  { status := st
    trigger := .undetermined
    rateRat := none
    taxExactBani := none
    taxArt66RoundedBani := none
    netPaidToBeneficiaryBani := none
    taxDifferenceSignedBani := none
    regularizationStartYear := none
    regularizationStartMonth := none
    taxIsFinal := none
    remittanceDueDay := none
    missingFacts := missing }

/-- The distribution determines the rate: the one in force on the distribution day, read from its dated
    schedule (OUG 156/2024 Art. LXIV pct. 9 and Art. LXV(4), Law 141/2025 Art. II pct. 5 and
    Art. VII(1)(c)). A distribution before the first stored rate is blocked with `beforeCoverage`. Interim
    dividends keep the rate of the year whose interim statements carry them: 8% for statements compiled
    during 2024 (OUG 156/2024 Art. LXV(5)) and 10% for statements compiled during 2025 (Law 141/2025
    Art. VII(2)). Payment determines the Art. 97(8) withholding date. -/
private def dividendRateVerdict (distDay : Day) (prot24 prot25 : Bool) : Verdict Rate :=
  Core.Verdict.bind (RoFiscal.Parameters.Income.dividendTaxRate.eval distDay) fun rateOnDay =>
    if prot24 && prot25 then
      .blocked (.conflict scopeIdArt97DivDualInterim 97)
    else
      .value (if prot24 then RoFiscal.Articles.CapitalGains.rate8Pct else if prot25 then RoFiscal.Articles.CapitalGains.rate10Pct else rateOnDay)

/-- The date alone cannot establish priority when payment and return occur on the
    same day. An outstanding loan can also be evidenced without a return date. -/
private def withLendingPeriod (startDay : Day) (ret : Option Day) (before : Option Bool)
    (payDay : Day) (beforeKey : FactKey) (payout : Unit → Verdict Art97InterestResult) : Verdict Art97InterestResult :=
  if ret.any (· < startDay) then
    .blocked (.conflict scopeIdArt97LendingBadChrono 97)
  else if payDay < startDay || ret.any (· < payDay) then
    .blocked (.outOfScope scopeIdArt97LendingOutsidePeriod)
  else if ret.any (payDay < ·) then
    if before == some false then .blocked (.conflict scopeIdArt97LendingConflictingReturn 97)
    else payout ()
  else
    match before with
    | none => .value (emptyInterestResult .needsPaymentBeforeReturnEvidence [beforeKey])
    | some false => .blocked (.outOfScope scopeIdArt97LendingOutsidePeriod)
    | some true => payout ()

private def interestPayout (trigger : Art97InterestTrigger) (gross : Nat)
    (rate : Rate) (day : Day) : Verdict Art97InterestResult :=
  let tax := rate.exactBani (gross : Int)
  let rounded := roundArt66HalfDownRat tax
  let due := if rounded == 0 || trigger == .atCivilLoanInterestPaymentImmediate then Verdict.value day
             else monthly25DueDateVerdict day
  Core.Verdict.bind due fun dueDay =>
    .value { (emptyInterestResult .computed) with
      trigger := trigger
      rateRat := some rate.toRat
      taxExactBani := some tax
      taxArt66RoundedBani := some rounded
      netPaidToBeneficiaryBani := some ((gross : Rat) - (rounded : Rat))
      taxIsFinal := some true
      remittanceDueDay := if rounded > 0 then some dueDay else none }

/-- The day the interest event names: the credit, redemption, payment or discovery day. -/
private def interestEventDay : Art97InterestEvent → Day
  | .sightDepositOrHousingSavings d _ | .termDeposit d _ | .savingsInstrumentRedemption d _
  | .civilContractLoanInterest d _ | .borrowedSecuritiesInterest _ _ _ d _
  | .borrowedSecuritiesDividend _ _ _ _ d _ _ _ | .interestRegularizationDiscovery d _ _ _ _ => d

/-- The distribution day of a borrowed dividend, which sets its rate. -/
private def interestDistributionDay : Art97InterestEvent → Option Day
  | .borrowedSecuritiesDividend _ _ _ distOpt _ _ _ _ => distOpt
  | _ => none

/-- `CapitalGains.ceiHoldingAnswer` on `day`, with the fact still needed given as the status that asks it. -/
private def ceiExemptOrAsk {σ : Type} (askIncome askAdministrator : σ) (day : Day)
    (ceiIncomeDuringHolding ceiAdministratorInRomania : Option Bool) : Except σ Bool :=
  (RoFiscal.Articles.CapitalGains.ceiHoldingAnswer day ceiIncomeDuringHolding ceiAdministratorInRomania).mapError fun key =>
    if key == RoFiscal.Articles.CapitalGains.fkCeiAdministratorInRomania then askAdministrator else askIncome

/-- Art. 93(1)(e) leaves the full interest of a CEI account with the holder. -/
private def exemptCeiInterest (gross : Nat) : Verdict Art97InterestResult :=
  .value { (emptyInterestResult .exemptCeiIncomeDuringHolding) with
    trigger := .exemptCeiIncomeDuringHoldingArt93_1e
    rateRat := some 0
    taxExactBani := some 0
    taxArt66RoundedBani := some 0
    netPaidToBeneficiaryBani := some (gross : Rat) }

/-- `Art. 93(1)(e)` with `Art. 130(3^2)`: income realized in a CEI account while it is held is exempt from 1 January
    2027 when its administrator is resident in Romania or has a permanent establishment there. Zero income owes zero
    tax and does not ask the CEI facts. -/
private def ceiInterestMissingFacts : Art97InterestStatus → List FactKey
  | .needsCeiIncomeDuringHoldingEvidence => [.inputFact "f_cei_income_during_holding" []]
  | .needsCeiAdministratorEvidence => [.inputFact "f_cei_administrator_in_romania" []]
  | _ => []

private def ceiExemptOrTaxed (day : Day) (gross : Nat) (cei administratorInRomania : Option Bool)
    (taxed : Unit → Verdict Art97InterestResult) : Verdict Art97InterestResult :=
  match (if gross == 0 then .ok false
         else ceiExemptOrAsk .needsCeiIncomeDuringHoldingEvidence .needsCeiAdministratorEvidence day cei
           administratorInRomania) with
  | .error st => .value (emptyInterestResult st (ceiInterestMissingFacts st))
  | .ok true => exemptCeiInterest gross
  | .ok false => taxed ()

/-- Art. 93(1)(a) leaves the full interest with the beneficiary. -/
private def exemptDebtInterest (gross : Nat) : Verdict Art97InterestResult :=
  .value { (emptyInterestResult .exemptPublicDebt) with
    trigger := .exemptPublicDebtArt93_1a
    rateRat := some 0
    taxExactBani := some 0
    taxArt66RoundedBani := some 0
    netPaidToBeneficiaryBani := some (gross : Rat) }

/-- Art. 97(1)-(4),(8): distinguish withholding at credit, redemption or payment
    from a payer's subsequent discovery and regularization of a change to the base. An event day, or the
    distribution day of a borrowed dividend, before `firstCoveredDay` is blocked with `beforeCoverage` before any
    other test. Zero interest owes zero tax and does not ask the CEI fact. From 1 January 2027 a savings
    instrument redeemed, and interest or a dividend paid on securities lent, in a CEI account while it is held is
    exempt (`Art. 93(1)(e)`) when the account's administrator is resident in Romania or has a permanent establishment
    there (`Art. 130(3^2)`), tested on the redemption or payment day. `Legea nr. 202/2026 Art. 6(1)` lets a CEI
    account hold the bonds and shares lent. A confirmed CEI status answers before the distribution day of a lent
    dividend is asked. The other events are a deposit or a civil loan, which a CEI account does not hold. -/
def evalArt97InterestAndRegularization (f : Art97InterestFacts) : Verdict Art97InterestResult :=
  if interestEventDay f.event < firstCoveredDay || (interestDistributionDay f.event).any (· < firstCoveredDay) then
    .blocked (.beforeCoverage firstCoveredDay)
  else if f.isExemptPublicDebtArt93_1a then
    match f.event with
    | .savingsInstrumentRedemption _ gross => exemptDebtInterest gross
    | .borrowedSecuritiesInterest startDay ret before payDay gross =>
        withLendingPeriod startDay ret before payDay
          (.inputFact "f_event_borrowed_securities_interest_paid_before_return" [])
          fun _ => exemptDebtInterest gross
    | _ => .blocked (.conflict scopeIdArt97InvalidPublicDebt 97)
  else
    match f.event with
    | .sightDepositOrHousingSavings creditDay gross | .termDeposit creditDay gross =>
        interestPayout .atAccountCreditMonthly25 gross RoFiscal.Articles.CapitalGains.rate10Pct creditDay
    | .savingsInstrumentRedemption redDay gross =>
        ceiExemptOrTaxed redDay gross f.ceiIncomeDuringHolding f.ceiAdministratorInRomania fun _ =>
          interestPayout .atSavingsRedemptionMonthly25 gross RoFiscal.Articles.CapitalGains.rate10Pct redDay
    | .civilContractLoanInterest payDay gross =>
        interestPayout .atCivilLoanInterestPaymentImmediate gross RoFiscal.Articles.CapitalGains.rate10Pct payDay
    | .borrowedSecuritiesInterest startDay ret before payDay gross =>
        withLendingPeriod startDay ret before payDay
          (.inputFact "f_event_borrowed_securities_interest_paid_before_return" []) fun _ =>
          ceiExemptOrTaxed payDay gross f.ceiIncomeDuringHolding f.ceiAdministratorInRomania fun _ =>
            interestPayout .atBorrowedSecuritiesPaymentMonthly25 gross RoFiscal.Articles.CapitalGains.rate10Pct payDay
    | .borrowedSecuritiesDividend startDay ret before distOpt payDay gross prot24 prot25 =>
        if prot24 && prot25 then
          .blocked (.conflict scopeIdArt97DivDualInterim 97)
        else
          withLendingPeriod startDay ret before payDay
            (.inputFact "f_event_borrowed_securities_dividend_paid_before_return" []) fun _ =>
            if distOpt.any (payDay < ·) then .blocked (.conflict scopeIdArt97DivPaymentBeforeApproval 97)
            else
              ceiExemptOrTaxed payDay gross f.ceiIncomeDuringHolding f.ceiAdministratorInRomania fun _ =>
                match distOpt with
                | none =>
                    .value (emptyInterestResult .needsDistributionApprovalDay
                      [.inputFact "f_event_borrowed_securities_dividend_distribution_approval_date" []])
                | some distDay =>
                    Core.Verdict.bind (dividendRateVerdict distDay prot24 prot25) fun rate =>
                      interestPayout .atBorrowedSecuritiesPaymentMonthly25 gross rate payDay
    | .interestRegularizationDiscovery discDay origBase revBase alreadyWithheld payerCalcOpt =>
        match payerCalcOpt with
        | some false => .blocked (.outOfScope scopeIdArt97RegNotPayerCalc)
        | none =>
            .value (emptyInterestResult .needsPayerInitialCalcEvidence
              [.inputFact "f_event_interest_regularization_discovery_payer_performed_initial_calc" []])
        | some true =>
            -- A discrepancy in the initial withholding itself is not a change of base.
            let priorTax := roundArt66HalfDownRat (RoFiscal.Articles.CapitalGains.rate10Pct.exactBani (origBase : Int))
            if priorTax != (alreadyWithheld : Int) then
              .blocked (.conflict scopeIdArt97RegPriorTaxMismatch 97)
            else
              let (discY, discM, _) := Core.dayToYmd discDay
              let revTaxExact := RoFiscal.Articles.CapitalGains.rate10Pct.exactBani (revBase : Int)
              let revTaxRounded := roundArt66HalfDownRat revTaxExact
              -- Art. 97(4) specifies the start month, without a separate due date.
              .value { (emptyInterestResult .computed) with
                trigger := .atDiscoveryMonthRegularizationArt97_4
                rateRat := some RoFiscal.Articles.CapitalGains.rate10Pct.toRat
                taxExactBani := some revTaxExact
                taxArt66RoundedBani := some revTaxRounded
                taxDifferenceSignedBani := some (revTaxRounded - priorTax)
                regularizationStartYear := some discY.toNat
                regularizationStartMonth := some discM
                taxIsFinal := some true }

/-!
## 6. Rule 3: `Art. 97(5), (7)` (+ `Art. 94(11)` & `HG IV pct. 25`) — Dated Dividend, Liquidation & Capital-Reduction Withholding
-/

/-- Operation category under `Art. 97(5)` and `Art. 97(7)`. -/
inductive Art97DistOrLiqEvent where
  | dividendOrOpcDistribution
      (distributionApprovalDay : Day)
      (grossDistributionBani : Nat)
      (is2024InterimProtected : Bool)
      (is2025InterimProtected : Bool)
      (paidByYearEnd : Option Bool)
      (actualPaymentDay : Option Day)
  | corporateLiquidation
      (distributionBani : Nat)
      (contributedCapitalBani : Option Nat)
      (finalFinancialStatementOnrcFilingDay : Option Day)
  | capitalReduction
      (distributionBani : Nat)
      (fiscalValueOrContributionBani : Option Nat)
      (isPureContributionReturn : Bool)
      (distributionDay : Option Day)
deriving DecidableEq, Repr

/-- Responsible payer identified by `Art. 97(5)`, `HG IV pct. 25`, or `Art. 97(7)`. -/
inductive Art97DistPayerRole where
  | legalPersonDistributorArt97_7
  | legalRepresentativeArt97_5
  | legalPersonCapitalReductionArt97_5
  | notApplicableExempt
  | undetermined
deriving DecidableEq, Repr

/-- Typed status for `evalArt97DividendAndLiquidation`. -/
inductive Art97DistOrLiqStatus where
  | computed
  | exemptNoTaxableExcess
  | exemptCeiIncomeDuringHolding
  | needsCeiIncomeDuringHoldingEvidence
  | needsCeiAdministratorEvidence
  | needsPaidByYearEndStatus
  | needsPaymentDate
  | needsContributedCapitalEvidence
  | needsOnrcFilingDate
  | needsDistributionDate
deriving DecidableEq, Repr

/-- Input facts for `evalArt97DividendAndLiquidation`. -/
structure Art97DistOrLiqFacts where
  event : Art97DistOrLiqEvent
  /-- Income realized in a CEI account while it is held (`Art. 93(1)(e)`), asked for a dividend or OPC
      distribution from 1 January 2027, and for a liquidation or a capital reduction from that day. -/
  ceiIncomeDuringHolding : Option Bool := none
  /-- The CEI account administrator is a Romanian tax resident or has a permanent establishment in Romania
      (`Art. 130(3^2)`), asked for income realized in a CEI account. -/
  ceiAdministratorInRomania : Option Bool := none
deriving DecidableEq, Repr

/-- Result of `evalArt97DividendAndLiquidation`. -/
structure Art97DistOrLiqResult where
  status : Art97DistOrLiqStatus
  responsiblePayer : Art97DistPayerRole
  taxableBaseBani : Option Int
  rateRat : Option Rat
  taxExactBani : Option Rat
  taxArt66RoundedBani : Option Int
  netDistributionBani : Option Rat
  taxIsFinal : Option Bool
  remittanceDueDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkDistNeedsEvidence (st : Art97DistOrLiqStatus) (payer : Art97DistPayerRole)
    (missing : List FactKey := []) : Art97DistOrLiqResult :=
  { status := st
    responsiblePayer := payer
    taxableBaseBani := none
    rateRat := none
    taxExactBani := none
    taxArt66RoundedBani := none
    netDistributionBani := none
    taxIsFinal := none
    remittanceDueDay := none
    missingFacts := missing }

private def ceiDistMissingFacts : Art97DistOrLiqStatus → List FactKey
  | .needsCeiIncomeDuringHoldingEvidence => [.inputFact "f_cei_income_during_holding" []]
  | .needsCeiAdministratorEvidence => [.inputFact "f_cei_administrator_in_romania" []]
  | _ => []

/-- A distribution that owes no tax: nothing is withheld and the whole amount reaches the holder. -/
private def untaxedDistribution (st : Art97DistOrLiqStatus) (amountBani : Nat) : Verdict Art97DistOrLiqResult :=
  .value {
    status := st
    responsiblePayer := .notApplicableExempt
    taxableBaseBani := some 0
    rateRat := some 0
    taxExactBani := some 0
    taxArt66RoundedBani := some 0
    netDistributionBani := some (amountBani : Rat)
    taxIsFinal := some true
    remittanceDueDay := none }

/-- `Art. 97(5)` & `Art. 97(7)` (+ `Art. 94(11)`, `HG IV pct. 25`, `CPF Art. 75` & `Art. 155(2)`):
    Computes exact final withholding tax and concrete remittance deadlines for:
    - Dividends and OPC distributions (`8%` 2024, `10%` 2025 / protected 2025 interim, `16%` 2026+):
      paid-by-year-end due 25th of month following payment (with CPF Art. 155(2) Dec 21/19 for November),
      unpaid-by-year-end due January 25 of the following year (rolled under CPF Art. 75).
    - Corporate liquidation (`10%` on excess over contributed capital): due by ONRC final financial statement
      filing date, with responsibility of the legal representative under `HG IV pct. 25`.
    - Capital reduction (`10%` on non-return excess over fiscal value): due 25th of month following distribution.
    The day the event names (the distribution day, the ONRC filing day of the final statements, the capital
    reduction distribution day) is tested against `firstCoveredDay` before any other test, and a liquidation or a
    capital reduction without its day asks for it before any amount or exemption. A distribution of zero owes zero.
    From 1 January 2027 income realized in a CEI account while it is held is exempt (`Art. 93(1)(e)`) when the
    account's administrator is resident in Romania or has a permanent establishment there (`Art. 130(3^2)`): a
    dividend by its distribution day, a liquidation by the ONRC filing day and a capital reduction by its
    distribution day. A dividend distributed before that day stays taxed although `Art. 97(7)` makes the tax of
    one unpaid at the year end payable by 25 January of the next year. Income known to be exempt there answers
    before the contributed capital or the fiscal value is asked, since neither changes that answer. -/
def evalArt97DividendAndLiquidation (f : Art97DistOrLiqFacts) : Verdict Art97DistOrLiqResult :=
  let eventDay : Option Day :=
    match f.event with
    | .dividendOrOpcDistribution distDay _ _ _ _ _ => some distDay
    | .corporateLiquidation _ _ onrcDayOpt => onrcDayOpt
    | .capitalReduction _ _ _ distDayOpt => distDayOpt
  if eventDay.any (· < firstCoveredDay) then
    .blocked (.beforeCoverage firstCoveredDay)
  else
  match f.event with
  | .dividendOrOpcDistribution distDay gross prot24 prot25 paidOpt payDayOpt =>
      Core.Verdict.bind (dividendRateVerdict distDay prot24 prot25) fun r =>
        let (distY, _, _) := Core.dayToYmd distDay
        let yearEnd := ymd distY 12 31
        let badBeforeApproval : Bool :=
          match payDayOpt with
          | some pDay => decide (pDay < distDay)
          | none => false
        if badBeforeApproval then
          .blocked (.conflict scopeIdArt97DivPaymentBeforeApproval 97)
        else
          let badPaidYear : Bool :=
            match paidOpt, payDayOpt with
            | some true, some pDay => decide (yearEnd < pDay)
            | some false, some pDay => decide (pDay ≤ yearEnd)
            | _, _ => false
          if badPaidYear then
            .blocked (.conflict scopeIdArt97DivPaidYearMismatch 97)
          else if gross == 0 then
            untaxedDistribution .exemptNoTaxableExcess 0
          else
          let paidByYearEnd := paidOpt.orElse (fun _ => payDayOpt.map (fun d => decide (d ≤ yearEnd)))
          match ceiExemptOrAsk .needsCeiIncomeDuringHoldingEvidence .needsCeiAdministratorEvidence distDay
              f.ceiIncomeDuringHolding f.ceiAdministratorInRomania with
          | .error st => .value (mkDistNeedsEvidence st .legalPersonDistributorArt97_7 (ceiDistMissingFacts st))
          | .ok true => untaxedDistribution .exemptCeiIncomeDuringHolding gross
          | .ok false =>
            let tax := r.exactBani (gross : Int)
            let rounded := roundArt66HalfDownRat tax
            match paidByYearEnd with
            | none =>
                .value (mkDistNeedsEvidence .needsPaidByYearEndStatus .legalPersonDistributorArt97_7
                  [.inputFact "f_event_dividend_or_opc_distribution_paid_by_year_end" []])
            | some false =>
                Core.Verdict.bind (evalNextWorkingDayVerdict (ymd (distY + 1) 1 25)) fun jan25Due =>
                  .value {
                    status := .computed
                    responsiblePayer := .legalPersonDistributorArt97_7
                    taxableBaseBani := some (gross : Int)
                    rateRat := some r.toRat
                    taxExactBani := some tax
                    taxArt66RoundedBani := some rounded
                    netDistributionBani := some ((gross : Rat) - (rounded : Rat))
                    taxIsFinal := some true
                    remittanceDueDay := if rounded > 0 then some jan25Due else none }
            | some true =>
                match payDayOpt with
                | none =>
                    .value (mkDistNeedsEvidence .needsPaymentDate .legalPersonDistributorArt97_7
                      [.inputFact "f_event_dividend_or_opc_distribution_actual_payment_date" []])
                | some pDay =>
                    Core.Verdict.bind (monthly25DueDateVerdict pDay) fun dueDay =>
                      .value {
                        status := .computed
                        responsiblePayer := .legalPersonDistributorArt97_7
                        taxableBaseBani := some (gross : Int)
                        rateRat := some r.toRat
                        taxExactBani := some tax
                        taxArt66RoundedBani := some rounded
                        netDistributionBani := some ((gross : Rat) - (rounded : Rat))
                        taxIsFinal := some true
                        remittanceDueDay := if rounded > 0 then some dueDay else none }
  | .corporateLiquidation distBani contribOpt onrcDayOpt =>
      match onrcDayOpt, contribOpt with
      | none, _ =>
          .value (mkDistNeedsEvidence .needsOnrcFilingDate .legalRepresentativeArt97_5
            [.inputFact "f_event_corporate_liquidation_final_financial_statement_onrc_filing_date" []])
      | some onrcDay, none =>
          if RoFiscal.Articles.CapitalGains.ceiHoldingAnswer onrcDay f.ceiIncomeDuringHolding f.ceiAdministratorInRomania matches .ok true then
            untaxedDistribution .exemptCeiIncomeDuringHolding distBani
          else
            .value (mkDistNeedsEvidence .needsContributedCapitalEvidence .legalRepresentativeArt97_5
              [.inputFact "f_event_corporate_liquidation_contributed_capital_lei" []])
      | some onrcDay, some contrib =>
          let base : Int := if contrib < distBani then ((distBani - contrib : Nat) : Int) else 0
          if base == 0 then
            untaxedDistribution .exemptNoTaxableExcess distBani
          else
            match ceiExemptOrAsk .needsCeiIncomeDuringHoldingEvidence .needsCeiAdministratorEvidence onrcDay
                f.ceiIncomeDuringHolding f.ceiAdministratorInRomania with
            | .error st => .value (mkDistNeedsEvidence st .legalRepresentativeArt97_5 (ceiDistMissingFacts st))
            | .ok true => untaxedDistribution .exemptCeiIncomeDuringHolding distBani
            | .ok false =>
                let tax := RoFiscal.Articles.CapitalGains.rate10Pct.exactBani base
                let rounded := roundArt66HalfDownRat tax
                .value {
                  status := .computed
                  responsiblePayer := .legalRepresentativeArt97_5
                  taxableBaseBani := some base
                  rateRat := some RoFiscal.Articles.CapitalGains.rate10Pct.toRat
                  taxExactBani := some tax
                  taxArt66RoundedBani := some rounded
                  netDistributionBani := some ((distBani : Rat) - (rounded : Rat))
                  taxIsFinal := some true
                  remittanceDueDay := if rounded > 0 then some onrcDay else none }
  | .capitalReduction distBani fvOpt isPureReturn distDayOpt =>
      match distDayOpt with
      | none =>
          .value (mkDistNeedsEvidence .needsDistributionDate .legalPersonCapitalReductionArt97_5
            [.inputFact "f_event_capital_reduction_distribution_date" []])
      | some dDay =>
          if isPureReturn then
            untaxedDistribution .exemptNoTaxableExcess distBani
          else
            match fvOpt with
            | none =>
                if RoFiscal.Articles.CapitalGains.ceiHoldingAnswer dDay f.ceiIncomeDuringHolding f.ceiAdministratorInRomania matches .ok true then
                  untaxedDistribution .exemptCeiIncomeDuringHolding distBani
                else
                  .value (mkDistNeedsEvidence .needsContributedCapitalEvidence .legalPersonCapitalReductionArt97_5
                    [.inputFact "f_event_capital_reduction_fiscal_value_or_contribution_lei" []])
            | some fv =>
                let base : Int := if fv < distBani then ((distBani - fv : Nat) : Int) else 0
                if base == 0 then
                  untaxedDistribution .exemptNoTaxableExcess distBani
                else
                  match ceiExemptOrAsk .needsCeiIncomeDuringHoldingEvidence .needsCeiAdministratorEvidence dDay
                      f.ceiIncomeDuringHolding f.ceiAdministratorInRomania with
                  | .error st => .value (mkDistNeedsEvidence st .legalPersonCapitalReductionArt97_5 (ceiDistMissingFacts st))
                  | .ok true => untaxedDistribution .exemptCeiIncomeDuringHolding distBani
                  | .ok false =>
                      Core.Verdict.bind (monthly25DueDateVerdict dDay) fun dueDay =>
                        let tax := RoFiscal.Articles.CapitalGains.rate10Pct.exactBani base
                        let rounded := roundArt66HalfDownRat tax
                        .value {
                          status := .computed
                          responsiblePayer := .legalPersonCapitalReductionArt97_5
                          taxableBaseBani := some base
                          rateRat := some RoFiscal.Articles.CapitalGains.rate10Pct.toRat
                          taxExactBani := some tax
                          taxArt66RoundedBani := some rounded
                          netDistributionBani := some ((distBani : Rat) - (rounded : Rat))
                          taxIsFinal := some true
                          remittanceDueDay := if rounded > 0 then some dueDay else none }

/-!
## 7. Rule 4: `Art. 97(8^1)-(8^5)` (+ `Art. 96^1(1)`) — Multi-Symbol Broker WAC/FIFO & Derivative Withholding
-/

/-- Statutory intermediary category tested against `Art. 96^1(1)`. -/
inductive Art97IntermediaryKind where
  | roResidentIntermediary
  | roResidentSaiOrSelfManagedInvestmentCo
  | roResidentAifm
  | nonResidentWithRoPermanentEstablishmentIntermediary
  | nonResidentWithoutRoPermanentEstablishment
  | directOffMarketNoIntermediary
  | unknownIntermediary
deriving DecidableEq, Repr

/-- One acquisition lot tagged with its exact `symbolId` for per-symbol WAC & FIFO isolation (`Art. 97(8^1)-(8^2)`). -/
structure Art97SymbolLot where
  symbolId : Nat
  acquiredDay : Day
  qty : Nat
  totalLotCostWithFeesBani : Nat
deriving DecidableEq, Repr

/-- Transaction executed through an `Art. 96^1(1)` intermediary (`Art. 97(8^1)(a)` securities vs `(b)` derivatives). -/
inductive Art97BrokerOperation where
  | securitiesSymbolDisposal
      (disposalSymbolId : Nat)
      (disposalDay : Day)
      (qtySold : Nat)
      (grossProceedsBani : Nat)
      (sellFeesBani : Nat)
      (isExemptPublicDebt : Bool)
      (portfolioLots : List Art97SymbolLot)
  | derivativeOperation
      (openedDay : Day)
      (closedOrSettledDay : Day)
      (grossClosedReceiptsExPrincipalBani : Nat)
      (closedExpensesAndFeesExPrincipalBani : Nat)
deriving DecidableEq, Repr

/-- Typed status for `evalArt97BrokerWithholding`. -/
inductive Art97BrokerStatus where
  | exemptCeiIncomeDuringHolding
  | needsCeiIncomeDuringHoldingEvidence
  | withheldGainArt97_8s1
  | definitiveLossArt97_8s5
  | breakEvenZeroTax
  | exemptPublicDebtArt93_1a
  | needsIntermediaryEligibilityEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt97BrokerWithholding`. -/
structure Art97BrokerFacts where
  intermediaryKind : Art97IntermediaryKind
  isInvestmentGold : Bool
  operation : Art97BrokerOperation
  /-- Income realized in a CEI account while it is held (`Art. 93(1)(e)`), asked for a securities disposal
      from 1 January 2027. `Legea nr. 202/2026 Art. 6(2)` keeps derivatives out of a CEI account. -/
  ceiIncomeDuringHolding : Option Bool := none
deriving DecidableEq, Repr

/-- Result of `evalArt97BrokerWithholding`. -/
structure Art97BrokerResult where
  status : Art97BrokerStatus
  symbolMatchedPoolQty : Option Nat
  symbolWacPoolCostBani : Option Rat
  soldFiscalCostExactBani : Option Rat
  realizedGainOrLossExactBani : Option Rat
  longTermQtyOrFlag : Option Nat
  shortTermQtyOrFlag : Option Nat
  longTermRateRat : Option Rat
  shortTermRateRat : Option Rat
  taxWithheldExactBani : Option Rat
  taxArt66RoundedBani : Option Int
  definitiveLossExactBani : Option Rat
  lossCanBeOffsetOrCarriedForward : Option Bool
  taxIsFinal : Option Bool
  remittanceDueDay : Option Day
  annualArt132s2StatementDueDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkBrokerNeedsEvidence (st : Art97BrokerStatus)
    (missing : List FactKey := []) : Art97BrokerResult :=
  { status := st
    symbolMatchedPoolQty := none
    symbolWacPoolCostBani := none
    soldFiscalCostExactBani := none
    realizedGainOrLossExactBani := none
    longTermQtyOrFlag := none
    shortTermQtyOrFlag := none
    longTermRateRat := none
    shortTermRateRat := none
    taxWithheldExactBani := none
    taxArt66RoundedBani := none
    definitiveLossExactBani := none
    lossCanBeOffsetOrCarriedForward := none
    taxIsFinal := none
    remittanceDueDay := none
    annualArt132s2StatementDueDay := none
    missingFacts := missing }

private def isQualifyingArt96s1 : Art97IntermediaryKind → Bool
  | .roResidentIntermediary
  | .roResidentSaiOrSelfManagedInvestmentCo
  | .roResidentAifm
  | .nonResidentWithRoPermanentEstablishmentIntermediary => true
  | _ => false

/-- `Art. 97(8^1)-(8^5)` (+ `Art. 96^1(1)`, `Art. 132(2)`, `CPF Art. 75` & `Art. 155(2)`):
    Verifies `Art. 96^1(1)` intermediary eligibility (excluding non-resident brokers without RO PE,
    off-market trades, and investment gold), builds exact per-symbol WAC fiscal cost pools and
    per-symbol chronological FIFO holding queues (`≥ 365` days inclusive vs `< 365` days), supports
    BOTH securities (`(8^1)(a)`) and financial derivatives (`(8^1)(b)`), reads the rates of the day of the
    transfer from their schedules (`1%/3%` in 2025; `3%/6%` from 2026-01-01; a transfer before the first stored
    rate is before coverage), enforces definitive non-carryforward loss status
    for both securities and derivatives (`(8^5)`), and computes monthly CPF Art. 155(2) remittance
    and annual `Art. 132(2)` Form 205 deadlines. The transfer day (the disposal day, or the day a derivative is
    closed or settled) is tested against `firstCoveredDay` before any other test. From 1 January 2027 a gain
    realized in a CEI account while it is held is exempt (`Art. 93(1)(e)`) and nothing is withheld. -/
def evalArt97BrokerWithholding (f : Art97BrokerFacts) : Verdict Art97BrokerResult :=
  let transferDay : Day :=
    match f.operation with
    | .securitiesSymbolDisposal _ dispDay _ _ _ _ _ => dispDay
    | .derivativeOperation _ closeDay _ _ => closeDay
  if transferDay < firstCoveredDay then
    .blocked (.beforeCoverage firstCoveredDay)
  else if f.isInvestmentGold then
    .blocked (.outOfScope scopeIdArt97BrokerGoldExcluded)
  else
    match f.intermediaryKind with
    | .nonResidentWithoutRoPermanentEstablishment | .directOffMarketNoIntermediary =>
        .blocked (.outOfScope scopeIdArt97BrokerNonQualifyingIntermediary)
    | .unknownIntermediary =>
        .value (mkBrokerNeedsEvidence .needsIntermediaryEligibilityEvidence
          [.inputFact "f_intermediary_kind" []])
    | _ =>
        match f.operation with
        | .securitiesSymbolDisposal symId dispDay qtySold grossProc sellFees isPubDebt allLots =>
            Core.Verdict.bind (holdingRateForDay dispDay 365) fun rLong =>
            Core.Verdict.bind (holdingRateForDay dispDay 0) fun rShort =>
              let symLots := allLots.filter (fun l => l.symbolId == symId)
              let poolQty : Nat := symLots.foldl (fun acc l => acc + l.qty) 0
              if qtySold == 0 || poolQty < qtySold || symLots.any (·.qty == 0) then
                .blocked (.conflict scopeIdArt97BrokerInvalidQty 97081)
              else if symLots.any (fun l => decide (dispDay < l.acquiredDay)) then
                .blocked (.conflict scopeIdArt97BrokerFutureLot 97081)
              else
                let (dispY, _, _) := Core.dayToYmd dispDay
                Core.Verdict.bind (art132s2AnnualDueDateVerdict dispY.toNat) fun form205Due =>
                  let poolCost : Rat := symLots.foldl (fun acc l => acc + (l.totalLotCostWithFeesBani : Rat)) 0
                  let soldCost : Rat := poolCost * (qtySold : Rat) / (poolQty : Rat)
                  let netProc : Rat := ((grossProc : Int) - (sellFees : Int) : Rat)
                  let gain : Rat := netProc - soldCost
                  let fifoLots := RoFiscal.Articles.CapitalGains.sortBrokerLotsByDay (symLots.map (fun l => { acquiredDay := l.acquiredDay, qty := l.qty }))
                  let (taken, _) := RoFiscal.Articles.CapitalGains.fifoTakeLots fifoLots qtySold
                  let qLong := RoFiscal.Articles.CapitalGains.countLongTermQty dispDay taken
                  let qShort := qtySold - qLong
                  let inCei := if isPubDebt then some false else RoFiscal.Articles.CapitalGains.realizedInCeiAccount dispDay f.ceiIncomeDuringHolding
                  if inCei == none then
                    .value (mkBrokerNeedsEvidence .needsCeiIncomeDuringHoldingEvidence
                      [.inputFact "f_cei_income_during_holding" []])
                  else if isPubDebt || inCei == some true then
                    .value {
                      status := if isPubDebt then .exemptPublicDebtArt93_1a else .exemptCeiIncomeDuringHolding
                      symbolMatchedPoolQty := some poolQty
                      symbolWacPoolCostBani := some poolCost
                      soldFiscalCostExactBani := some soldCost
                      realizedGainOrLossExactBani := some gain
                      longTermQtyOrFlag := some qLong
                      shortTermQtyOrFlag := some qShort
                      longTermRateRat := some 0
                      shortTermRateRat := some 0
                      taxWithheldExactBani := some 0
                      taxArt66RoundedBani := some 0
                      definitiveLossExactBani := some 0
                      lossCanBeOffsetOrCarriedForward := none
                      taxIsFinal := none
                      remittanceDueDay := none
                      annualArt132s2StatementDueDay := some form205Due }
                  else if gain < 0 then
                    .value {
                      status := .definitiveLossArt97_8s5
                      symbolMatchedPoolQty := some poolQty
                      symbolWacPoolCostBani := some poolCost
                      soldFiscalCostExactBani := some soldCost
                      realizedGainOrLossExactBani := some gain
                      longTermQtyOrFlag := some qLong
                      shortTermQtyOrFlag := some qShort
                      longTermRateRat := some rLong.toRat
                      shortTermRateRat := some rShort.toRat
                      taxWithheldExactBani := some 0
                      taxArt66RoundedBani := some 0
                      definitiveLossExactBani := some (-gain)
                      lossCanBeOffsetOrCarriedForward := some false
                      taxIsFinal := some true
                      remittanceDueDay := none
                      annualArt132s2StatementDueDay := some form205Due }
                  else if gain == 0 then
                    .value {
                      status := .breakEvenZeroTax
                      symbolMatchedPoolQty := some poolQty
                      symbolWacPoolCostBani := some poolCost
                      soldFiscalCostExactBani := some soldCost
                      realizedGainOrLossExactBani := some 0
                      longTermQtyOrFlag := some qLong
                      shortTermQtyOrFlag := some qShort
                      longTermRateRat := some rLong.toRat
                      shortTermRateRat := some rShort.toRat
                      taxWithheldExactBani := some 0
                      taxArt66RoundedBani := some 0
                      definitiveLossExactBani := some 0
                      lossCanBeOffsetOrCarriedForward := none
                      taxIsFinal := some true
                      remittanceDueDay := none
                      annualArt132s2StatementDueDay := some form205Due }
                  else
                    Core.Verdict.bind (monthly25DueDateVerdict dispDay) fun remitDue =>
                      let longGain := gain * (qLong : Rat) / (qtySold : Rat)
                      let shortGain := gain * (qShort : Rat) / (qtySold : Rat)
                      let tax := longGain * rLong.toRat + shortGain * rShort.toRat
                      let rounded := roundArt66HalfDownRat tax
                      .value {
                        status := .withheldGainArt97_8s1
                        symbolMatchedPoolQty := some poolQty
                        symbolWacPoolCostBani := some poolCost
                        soldFiscalCostExactBani := some soldCost
                        realizedGainOrLossExactBani := some gain
                        longTermQtyOrFlag := some qLong
                        shortTermQtyOrFlag := some qShort
                        longTermRateRat := some rLong.toRat
                        shortTermRateRat := some rShort.toRat
                        taxWithheldExactBani := some tax
                        taxArt66RoundedBani := some rounded
                        definitiveLossExactBani := some 0
                        lossCanBeOffsetOrCarriedForward := none
                        taxIsFinal := some true
                        remittanceDueDay := if rounded > 0 then some remitDue else none
                        annualArt132s2StatementDueDay := some form205Due }
        | .derivativeOperation openDay closeDay receipts expenses =>
            if closeDay < openDay then
              .blocked (.conflict scopeIdArt97BrokerBadDerivativeChrono 97081)
            else
              Core.Verdict.bind (holdingRateForDay closeDay 365) fun rLong =>
              Core.Verdict.bind (holdingRateForDay closeDay 0) fun rShort =>
              let (closeY, _, _) := Core.dayToYmd closeDay
              Core.Verdict.bind (art132s2AnnualDueDateVerdict closeY.toNat) fun form205Due =>
                let heldDays : Nat := (closeDay - openDay).toNat
                let isLong := decide (365 ≤ heldDays)
                let appliedRate := if isLong then rLong else rShort
                let gain : Rat := ((receipts : Int) - (expenses : Int) : Rat)
                if gain < 0 then
                  .value {
                    status := .definitiveLossArt97_8s5
                    symbolMatchedPoolQty := none
                    symbolWacPoolCostBani := none
                    soldFiscalCostExactBani := some (expenses : Rat)
                    realizedGainOrLossExactBani := some gain
                    longTermQtyOrFlag := some (if isLong then 1 else 0)
                    shortTermQtyOrFlag := some (if isLong then 0 else 1)
                    longTermRateRat := some rLong.toRat
                    shortTermRateRat := some rShort.toRat
                    taxWithheldExactBani := some 0
                    taxArt66RoundedBani := some 0
                    definitiveLossExactBani := some (-gain)
                    lossCanBeOffsetOrCarriedForward := some false
                    taxIsFinal := some true
                    remittanceDueDay := none
                    annualArt132s2StatementDueDay := some form205Due }
                else if gain == 0 then
                  .value {
                    status := .breakEvenZeroTax
                    symbolMatchedPoolQty := none
                    symbolWacPoolCostBani := none
                    soldFiscalCostExactBani := some (expenses : Rat)
                    realizedGainOrLossExactBani := some 0
                    longTermQtyOrFlag := some (if isLong then 1 else 0)
                    shortTermQtyOrFlag := some (if isLong then 0 else 1)
                    longTermRateRat := some rLong.toRat
                    shortTermRateRat := some rShort.toRat
                    taxWithheldExactBani := some 0
                    taxArt66RoundedBani := some 0
                    definitiveLossExactBani := some 0
                    lossCanBeOffsetOrCarriedForward := none
                    taxIsFinal := some true
                    remittanceDueDay := none
                    annualArt132s2StatementDueDay := some form205Due }
                else
                  Core.Verdict.bind (monthly25DueDateVerdict closeDay) fun remitDue =>
                    let tax := gain * appliedRate.toRat
                    let rounded := roundArt66HalfDownRat tax
                    .value {
                      status := .withheldGainArt97_8s1
                      symbolMatchedPoolQty := none
                      symbolWacPoolCostBani := none
                      soldFiscalCostExactBani := some (expenses : Rat)
                      realizedGainOrLossExactBani := some gain
                      longTermQtyOrFlag := some (if isLong then 1 else 0)
                      shortTermQtyOrFlag := some (if isLong then 0 else 1)
                      longTermRateRat := some rLong.toRat
                      shortTermRateRat := some rShort.toRat
                      taxWithheldExactBani := some tax
                      taxArt66RoundedBani := some rounded
                      definitiveLossExactBani := some 0
                      lossCanBeOffsetOrCarriedForward := none
                      taxIsFinal := some true
                      remittanceDueDay := if rounded > 0 then some remitDue else none
                      annualArt132s2StatementDueDay := some form205Due }

/-!
## 8. Kernel-Checked Boundary & Regression Theorems
-/

theorem borrowed_dividend_distribution_and_payment :
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .borrowedSecuritiesDividend (ymd 2025 11 10) (some (ymd 2026 4 15)) none
          (some (ymd 2025 12 29)) (ymd 2026 1 3) 1000000 false false } with
      | .value r =>
          r.rateRat == some (10 / 100) &&
          r.taxArt66RoundedBani == some 100000 &&
          r.remittanceDueDay == some (ymd 2026 2 25)
      | _ => false) = true := by
  decide +kernel

theorem art94_97_comprehensive_checks :
    -- 1. Art. 94(2) mass privatization: sale 15,000 - nominal 2,500 = +12,500 (through Art. 96^1 -> conclusion date)
    (match evalArt94GainLossAndTiming {
        isDerivativeInstrument := false
        operation := .massPrivatizationSale 1500000 250000
        executedThroughArt96s1Entity := some true
        transactionConclusionDay := some (ymd 2026 3 10), pricePaymentDay := none
        lendingCommissionPaymentDay := none, opcRedemptionValuationDay := none } with
      | .value r =>
          r.realizedGainOrLossSignedBani == some 1250000 &&
          r.determinationTrigger == .transactionConclusionDateArt94_10a &&
          r.responsibleParty == .art96s1IntermediaryEntity &&
          r.determinationDay == some (ymd 2026 3 10)
      | _ => false) = true ∧
    -- 2. Art. 94(4) short sale + Art. 94(10)(c): proceeds 20,000 - close 14,000 - lending 500 - tx 200 = +5,300
    (match evalArt94GainLossAndTiming {
        isDerivativeInstrument := false
        operation := .shortSaleClose 2000000 1400000 50000 20000
        executedThroughArt96s1Entity := some false
        transactionConclusionDay := some (ymd 2026 4 15), pricePaymentDay := some (ymd 2026 4 17)
        lendingCommissionPaymentDay := none, opcRedemptionValuationDay := none } with
      | .value r =>
          r.realizedGainOrLossSignedBani == some 530000 &&
          r.determinationTrigger == .shortSaleConclusionDateArt94_10c &&
          r.responsibleParty == .incomeBeneficiaryTaxpayer &&
          r.determinationDay == some (ymd 2026 4 15)
      | _ => false) = true ∧
    -- 3. Art. 94(6) investment gold excluded from Art. 97(8^1) withholding even if through entity
    (match evalArt94GainLossAndTiming {
        isDerivativeInstrument := false
        operation := .investmentGoldTransfer 5000000 4200000 100000
        executedThroughArt96s1Entity := some true
        transactionConclusionDay := some (ymd 2026 5 12), pricePaymentDay := none
        lendingCommissionPaymentDay := none, opcRedemptionValuationDay := none } with
      | .value r =>
          r.realizedGainOrLossSignedBani == some 700000 &&
          r.excludedFromArt97_8s1Withholding == some true &&
          r.determinationTrigger == .investmentGoldTransferDateArt96s1_2
      | _ => false) = true ∧
    -- 4. Art. 94(8) shareholder withdrawal with company debts: gross 100,000 - debts 30,000 = 70,000 - fv 20,000 = +50,000
    (match evalArt94GainLossAndTiming {
        isDerivativeInstrument := false
        operation := .shareholderWithdrawalOrExclusion 10000000 3000000 2000000
        executedThroughArt96s1Entity := some false
        transactionConclusionDay := none, pricePaymentDay := some (ymd 2026 6 20)
        lendingCommissionPaymentDay := none, opcRedemptionValuationDay := none } with
      | .value r =>
          r.effectiveProceedsBani == some 7000000 &&
          r.realizedGainOrLossSignedBani == some 5000000 &&
          r.determinationTrigger == .pricePaymentDateArt94_10b
      | _ => false) = true ∧
    -- 5. Art. 97(2) civil-contract loan interest -> due AT payment day (NOT next month 25th)
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .civilContractLoanInterest (ymd 2026 11 10) 1000000 } with
      | .value r =>
          r.trigger == .atCivilLoanInterestPaymentImmediate &&
          r.taxArt66RoundedBani == some 100000 &&
          r.remittanceDueDay == some (ymd 2026 11 10)
      | _ => false) = true ∧
    -- 6. Art. 97(4) discovery in Nov 2025 -> diff +500 lei, start 2025/11, no independent deadline.
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .interestRegularizationDiscovery (ymd 2025 11 18) 1000000 1500000 100000 (some true) } with
      | .value r =>
          r.taxDifferenceSignedBani == some 50000 &&
          r.regularizationStartYear == some 2025 &&
          r.regularizationStartMonth == some 11 &&
          r.remittanceDueDay == none
      | _ => false) = true ∧
    -- 7. Art. 97(7) 2026 16% dividend paid Nov 2026 -> due 2026-12-21; unpaid 2025 10% -> due 2026-01-26 (Mon)
    (match evalArt97DividendAndLiquidation {
        event := .dividendOrOpcDistribution (ymd 2026 11 5) 1000000 false false (some true) (some (ymd 2026 11 10)) } with
      | .value r => r.rateRat == some (16 / 100) && r.taxArt66RoundedBani == some 160000 && r.remittanceDueDay == some (ymd 2026 12 21)
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .dividendOrOpcDistribution (ymd 2025 10 5) 1000000 false false (some false) none } with
      | .value r => r.rateRat == some (10 / 100) && r.taxArt66RoundedBani == some 100000 && r.remittanceDueDay == some (ymd 2026 1 26)
      | _ => false) = true ∧
    -- 8. Art. 97(8^1)-(8^2) multi-symbol isolation: Symbol 2 (cost 999,999, 2020) does NOT pollute Symbol 1 WAC or FIFO!
    --    Symbol 1 has 10 shares from 2025-01-01 (cost 1,000 lei) + 10 shares from 2026-06-01 (cost 2,000 lei) -> pool 20 shares, 3,000 lei.
    --    Sell 15 shares on 2026-11-10 for 4,500 lei (0 fee): soldCost = 3,000 * 15 / 20 = 2,250 -> gain = 2,250.
    --    FIFO: 10 long-term (>=365d -> 3%) + 5 short-term (<365d -> 6%) -> tax = 1,500*3% + 750*6% = 45 + 45 = 90 lei! Due 2026-12-21!
    (match evalArt97BrokerWithholding {
        intermediaryKind := .roResidentIntermediary, isInvestmentGold := false
        operation := .securitiesSymbolDisposal 1 (ymd 2026 11 10) 15 450000 0 false [
          { symbolId := 2, acquiredDay := ymd 2020 1 1, qty := 100, totalLotCostWithFeesBani := 99999900 },
          { symbolId := 1, acquiredDay := ymd 2026 6 1, qty := 10, totalLotCostWithFeesBani := 200000 },
          { symbolId := 1, acquiredDay := ymd 2025 1 1, qty := 10, totalLotCostWithFeesBani := 100000 }
        ] } with
      | .value r =>
          r.status == .withheldGainArt97_8s1 &&
          r.symbolMatchedPoolQty == some 20 &&
          r.soldFiscalCostExactBani == some 225000 &&
          r.longTermQtyOrFlag == some 10 &&
          r.shortTermQtyOrFlag == some 5 &&
          r.taxArt66RoundedBani == some 9000 &&
          r.remittanceDueDay == some (ymd 2026 12 21) &&
          r.annualArt132s2StatementDueDay == some (ymd 2027 3 1)
      | _ => false) = true ∧
    -- 9. Art. 97(8^5) derivative definitive loss -> tax 0, lossCanBeOffsetOrCarriedForward = some false
    (match evalArt97BrokerWithholding {
        intermediaryKind := .nonResidentWithRoPermanentEstablishmentIntermediary, isInvestmentGold := false
        operation := .derivativeOperation (ymd 2026 1 10) (ymd 2026 8 10) 500000 800000 } with
      | .value r =>
          r.status == .definitiveLossArt97_8s5 &&
          r.definitiveLossExactBani == some 300000 &&
          r.lossCanBeOffsetOrCarriedForward == some false &&
          r.taxArt66RoundedBani == some 0
      | _ => false) = true := by
  decide +kernel

/-- `Art. 97(8^1)` by the day of the transfer: a sale or a derivative closed in 2024 is before the first stored
    rate, whatever the lots say. The same sale on 1 January 2025 is taxed at the stored 1% of a long holding:
    10 lei on a gain of 1,000 lei. -/
theorem intermediary_withholding_follows_the_stored_rates :
    (match evalArt97BrokerWithholding {
        intermediaryKind := .roResidentIntermediary, isInvestmentGold := false
        operation := .securitiesSymbolDisposal 1 (ymd 2024 12 31) 10 200000 0 false [
          { symbolId := 1, acquiredDay := ymd 2023 6 1, qty := 10, totalLotCostWithFeesBani := 100000 }] } with
      | .blocked (.beforeCoverage firstCoveredDay) => firstCoveredDay == ymd 2025 1 1
      | _ => false) = true ∧
    (match evalArt97BrokerWithholding {
        intermediaryKind := .roResidentIntermediary, isInvestmentGold := false
        operation := .derivativeOperation (ymd 2024 1 10) (ymd 2024 8 10) 800000 500000 } with
      | .blocked (.beforeCoverage firstCoveredDay) => firstCoveredDay == ymd 2025 1 1
      | _ => false) = true ∧
    (match evalArt97BrokerWithholding {
        intermediaryKind := .roResidentIntermediary, isInvestmentGold := false
        operation := .securitiesSymbolDisposal 1 (ymd 2025 1 1) 10 200000 0 false [
          { symbolId := 1, acquiredDay := ymd 2023 6 1, qty := 10, totalLotCostWithFeesBani := 100000 }] } with
      | .value r =>
          r.longTermRateRat == some (1 / 100) && r.shortTermRateRat == some (3 / 100) &&
          r.taxArt66RoundedBani == some 1000
      | _ => false) = true := by
  decide +kernel

/-- Every rule tests the day its provision names before any other test. A derivative, gold sold through an
    unqualified channel, contradictory interim flags or a derivative closed before it opened, on a day of 2024,
    is before coverage. Civil-loan interest paid on 31 December 2024 is before coverage, where it computed
    1,000 bani of tax on 10,000 bani. A sale concluded on 30 December 2024 and paid on 3 January 2025 stays
    open while the intermediary is unknown, since the payment day decides when no `Art. 96^1` entity is used. -/
theorem coverage_comes_before_every_answer :
    evalArt94GainLossAndTiming {
        isDerivativeInstrument := true
        operation := .ordinarySecuritySale 100000 50000 0
        executedThroughArt96s1Entity := some true
        transactionConclusionDay := some (ymd 2024 12 31), pricePaymentDay := none
        lendingCommissionPaymentDay := none, opcRedemptionValuationDay := none } =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt94GainLossAndTiming {
        isDerivativeInstrument := false
        operation := .ordinarySecuritySale 100000 50000 0
        executedThroughArt96s1Entity := none
        transactionConclusionDay := some (ymd 2024 12 30), pricePaymentDay := some (ymd 2024 12 31)
        lendingCommissionPaymentDay := none, opcRedemptionValuationDay := none } =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    (match evalArt94GainLossAndTiming {
        isDerivativeInstrument := false
        operation := .ordinarySecuritySale 100000 50000 0
        executedThroughArt96s1Entity := none
        transactionConclusionDay := some (ymd 2024 12 30), pricePaymentDay := some (ymd 2025 1 3)
        lendingCommissionPaymentDay := none, opcRedemptionValuationDay := none } with
      | .value r => r.status == .needsArt96s1IntermediaryStatus
      | _ => false) = true ∧
    evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .civilContractLoanInterest (ymd 2024 12 31) 10000 } =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := true
        event := .termDeposit (ymd 2024 12 31) 10000 } =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt97DividendAndLiquidation {
        event := .dividendOrOpcDistribution (ymd 2024 12 30) 1000000 true true (some true) (some (ymd 2024 12 31)) } =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt97DividendAndLiquidation {
        event := .corporateLiquidation 2000000 (some 1000000) (some (ymd 2024 12 20)) } =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt97DividendAndLiquidation {
        event := .capitalReduction 2000000 (some 1000000) false (some (ymd 2024 11 10)) } =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt97BrokerWithholding {
        intermediaryKind := .roResidentIntermediary, isInvestmentGold := true
        operation := .securitiesSymbolDisposal 1 (ymd 2024 12 31) 10 200000 0 false [] } =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt97BrokerWithholding {
        intermediaryKind := .roResidentIntermediary, isInvestmentGold := false
        operation := .derivativeOperation (ymd 2024 8 1) (ymd 2024 6 1) 800000 500000 } =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .borrowedSecuritiesDividend (ymd 2024 11 1) none none (some (ymd 2024 12 20)) (ymd 2025 1 10)
          1000000 true true } =
      .blocked (.beforeCoverage firstCoveredDay) := by
  decide +kernel

/-- A gain without the day that determines it asks the day and states no amount: a sale of 2,000 lei on a basis of
    1,000 lei paid on an unknown day. A savings instrument redeemed with no interest in 2027 owes nothing without
    the CEI question. -/
theorem no_amount_without_its_day :
    (match evalArt94GainLossAndTiming {
        isDerivativeInstrument := false
        operation := .ordinarySecuritySale 200000 100000 0
        executedThroughArt96s1Entity := some false
        transactionConclusionDay := none, pricePaymentDay := none
        lendingCommissionPaymentDay := none, opcRedemptionValuationDay := none } with
      | .value r =>
          r.status == .needsDeterminationDate && r.realizedGainOrLossSignedBani == none &&
          r.determinationTrigger == .pricePaymentDateArt94_10b
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .savingsInstrumentRedemption (ymd 2027 1 4) 0 } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 0
      | _ => false) = true := by
  decide +kernel

/-- `Art. 93(1)(e)` from 1 January 2027 (`Legea nr. 202/2026 Art. 19 and 20`): income realized in a CEI account
    while it is held is not taxed. A long-held gain of 1,000 lei sold on 4 January 2027 asks the fact, withholds
    nothing inside a CEI account and 30 lei outside one. On 31 December 2026 the fact is not asked. The same holds
    for a redeemed savings instrument, which inside a CEI account also asks the administrator (`Art. 130(3^2)`). A
    dividend distributed on 10 December 2026 and paid on 15 January 2027 is 2026 income: the fact is not asked and
    it owes 1,600 lei. -/
theorem cei_account_income_is_not_taxed_from_2027 :
    (match evalArt97BrokerWithholding {
        intermediaryKind := .roResidentIntermediary, isInvestmentGold := false
        operation := .securitiesSymbolDisposal 1 (ymd 2027 1 4) 10 200000 0 false [
          { symbolId := 1, acquiredDay := ymd 2025 6 1, qty := 10, totalLotCostWithFeesBani := 100000 }] } with
      | .value r => r.status == .needsCeiIncomeDuringHoldingEvidence && r.taxArt66RoundedBani == none
      | _ => false) = true ∧
    (match evalArt97BrokerWithholding {
        intermediaryKind := .roResidentIntermediary, isInvestmentGold := false
        operation := .securitiesSymbolDisposal 1 (ymd 2027 1 4) 10 200000 0 false [
          { symbolId := 1, acquiredDay := ymd 2025 6 1, qty := 10, totalLotCostWithFeesBani := 100000 }]
        ceiIncomeDuringHolding := some true } with
      | .value r => r.status == .exemptCeiIncomeDuringHolding && r.taxArt66RoundedBani == some 0
      | _ => false) = true ∧
    (match evalArt97BrokerWithholding {
        intermediaryKind := .roResidentIntermediary, isInvestmentGold := false
        operation := .securitiesSymbolDisposal 1 (ymd 2027 1 4) 10 200000 0 false [
          { symbolId := 1, acquiredDay := ymd 2025 6 1, qty := 10, totalLotCostWithFeesBani := 100000 }]
        ceiIncomeDuringHolding := some false } with
      | .value r => r.status == .withheldGainArt97_8s1 && r.taxArt66RoundedBani == some 3000
      | _ => false) = true ∧
    (match evalArt97BrokerWithholding {
        intermediaryKind := .roResidentIntermediary, isInvestmentGold := false
        operation := .securitiesSymbolDisposal 1 (ymd 2026 12 31) 10 200000 0 false [
          { symbolId := 1, acquiredDay := ymd 2025 6 1, qty := 10, totalLotCostWithFeesBani := 100000 }] } with
      | .value r => r.status == .withheldGainArt97_8s1 && r.taxArt66RoundedBani == some 3000
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .savingsInstrumentRedemption (ymd 2027 1 4) 1000000 } with
      | .value r => r.status == .needsCeiIncomeDuringHoldingEvidence
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .savingsInstrumentRedemption (ymd 2027 1 4) 1000000
        ceiIncomeDuringHolding := some true } with
      | .value r => r.status == .needsCeiAdministratorEvidence
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .savingsInstrumentRedemption (ymd 2027 1 4) 1000000
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true } with
      | .value r => r.status == .exemptCeiIncomeDuringHolding && r.taxArt66RoundedBani == some 0 &&
          r.netPaidToBeneficiaryBani == some 1000000
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .savingsInstrumentRedemption (ymd 2027 1 4) 1000000
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some false } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 100000
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .savingsInstrumentRedemption (ymd 2026 12 31) 1000000 } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 100000
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .dividendOrOpcDistribution (ymd 2026 12 10) 1000000 false false (some false) (some (ymd 2027 1 15)) } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 160000
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .dividendOrOpcDistribution (ymd 2026 12 10) 1000000 false false (some false) (some (ymd 2027 1 15))
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 160000
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .dividendOrOpcDistribution (ymd 2026 12 10) 1000000 false false (some true) (some (ymd 2026 12 15)) } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 160000
      | _ => false) = true := by
  decide +kernel

/-- `Art. 93(1)(e)` also reaches a liquidation and a capital reduction realized in a CEI account from 1 January 2027.
    A capital reduction of 20,000 lei against a fiscal value of 10,000 lei distributed on 15 March 2027 owes nothing
    inside the account and 1,000 lei outside it; distributed on 15 December 2026 it owes 1,000 lei and the fact is not
    asked. Inside the account it also asks the administrator, and with an administrator that is a non-resident
    without a permanent establishment in Romania it owes 1,000 lei (`Art. 130(3^2)`). A dividend of 10,000 lei
    distributed in December 2026 and unpaid at the year end owes 1,600 lei by 25 January 2027 whatever the CEI fact.
    A 2026 dividend whose payment status is unknown asks it, a dividend of zero answers zero without the CEI fact,
    and a liquidation or a capital reduction without its day asks the day first. -/
theorem cei_account_reaches_liquidation_and_capital_reduction :
    (match evalArt97DividendAndLiquidation {
        event := .capitalReduction 2000000 (some 1000000) false (some (ymd 2027 3 15))
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true } with
      | .value r => r.status == .exemptCeiIncomeDuringHolding && r.taxArt66RoundedBani == some 0 &&
          r.netDistributionBani == some 2000000
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .capitalReduction 2000000 (some 1000000) false (some (ymd 2027 3 15))
        ceiIncomeDuringHolding := some true } with
      | .value r => r.status == .needsCeiAdministratorEvidence
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .capitalReduction 2000000 (some 1000000) false (some (ymd 2027 3 15))
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some false } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 100000
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .capitalReduction 2000000 (some 1000000) false (some (ymd 2027 3 15)) } with
      | .value r => r.status == .needsCeiIncomeDuringHoldingEvidence
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .capitalReduction 2000000 (some 1000000) false (some (ymd 2027 3 15))
        ceiIncomeDuringHolding := some false } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 100000 &&
          r.netDistributionBani == some 1900000
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .capitalReduction 2000000 (some 1000000) false (some (ymd 2026 12 15)) } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 100000
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .corporateLiquidation 2000000 (some 1000000) (some (ymd 2027 2 10))
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true } with
      | .value r => r.status == .exemptCeiIncomeDuringHolding && r.netDistributionBani == some 2000000
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .dividendOrOpcDistribution (ymd 2026 12 10) 1000000 false false (some false) none
        ceiIncomeDuringHolding := some true } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 160000
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .dividendOrOpcDistribution (ymd 2026 12 10) 1000000 false false none none } with
      | .value r => r.status == .needsPaidByYearEndStatus
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .dividendOrOpcDistribution (ymd 2027 3 10) 0 false false none none } with
      | .value r => r.status == .exemptNoTaxableExcess && r.taxArt66RoundedBani == some 0
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .corporateLiquidation 2000000 (some 1000000) none } with
      | .value r => r.status == .needsOnrcFilingDate && r.taxArt66RoundedBani == none
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .capitalReduction 2000000 none true none } with
      | .value r => r.status == .needsDistributionDate && r.netDistributionBani == none
      | _ => false) = true := by
  decide +kernel

/-- A confirmed CEI status answers before the evidence it makes useless (`Art. 93(1)(e)`, `Art. 130(3^2)`). A
    liquidation of 20,000 lei filed on 10 February 2027 and a capital reduction of 20,000 lei distributed on 15 March
    2027, both inside a CEI account whose administrator is resident in Romania, are exempt without the contributed
    capital or the fiscal value. Outside the account the capital is asked. Interest of 1,000 lei on lent securities
    paid on 15 March 2027 owes nothing inside such an account and 100 lei outside it; the CEI fact is asked while
    unknown, and the administrator while unknown inside the account. Paid on 15 December 2026 it owes 100 lei and the
    fact is not asked. A dividend of 10,000 lei paid on lent securities on 20 April 2027 inside such an account is
    exempt before its distribution day is asked. -/
theorem cei_status_answers_first_and_reaches_securities_lending :
    (match evalArt97DividendAndLiquidation {
        event := .corporateLiquidation 2000000 none (some (ymd 2027 2 10))
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true } with
      | .value r => r.status == .exemptCeiIncomeDuringHolding && r.netDistributionBani == some 2000000
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .borrowedSecuritiesInterest (ymd 2027 1 5) none (some true) (ymd 2027 3 15) 100000
        ceiIncomeDuringHolding := some true } with
      | .value r => r.status == .needsCeiAdministratorEvidence && r.taxArt66RoundedBani == none
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .corporateLiquidation 2000000 none (some (ymd 2027 2 10))
        ceiIncomeDuringHolding := some false } with
      | .value r => r.status == .needsContributedCapitalEvidence
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .capitalReduction 2000000 none false (some (ymd 2027 3 15))
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true } with
      | .value r => r.status == .exemptCeiIncomeDuringHolding && r.netDistributionBani == some 2000000
      | _ => false) = true ∧
    (match evalArt97DividendAndLiquidation {
        event := .capitalReduction 2000000 none false (some (ymd 2027 3 15)) } with
      | .value r => r.status == .needsContributedCapitalEvidence
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .borrowedSecuritiesInterest (ymd 2027 1 5) none (some true) (ymd 2027 3 15) 100000
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true } with
      | .value r => r.status == .exemptCeiIncomeDuringHolding && r.netPaidToBeneficiaryBani == some 100000
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .borrowedSecuritiesInterest (ymd 2027 1 5) none (some true) (ymd 2027 3 15) 100000 } with
      | .value r => r.status == .needsCeiIncomeDuringHoldingEvidence && r.taxArt66RoundedBani == none
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .borrowedSecuritiesInterest (ymd 2027 1 5) none (some true) (ymd 2027 3 15) 100000
        ceiIncomeDuringHolding := some false } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 10000
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .borrowedSecuritiesInterest (ymd 2026 11 2) none (some true) (ymd 2026 12 15) 100000 } with
      | .value r => r.status == .computed && r.taxArt66RoundedBani == some 10000
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .borrowedSecuritiesDividend (ymd 2027 1 5) none (some true) none (ymd 2027 4 20) 1000000 false false
        ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true } with
      | .value r => r.status == .exemptCeiIncomeDuringHolding && r.netPaidToBeneficiaryBani == some 1000000
      | _ => false) = true ∧
    (match evalArt97InterestAndRegularization {
        isExemptPublicDebtArt93_1a := false
        event := .borrowedSecuritiesDividend (ymd 2027 1 5) none (some true) none (ymd 2027 4 20) 1000000 false false
        ceiIncomeDuringHolding := some false } with
      | .value r =>
          r.status == .needsDistributionApprovalDay &&
          r.missingFacts == [.inputFact "f_event_borrowed_securities_dividend_distribution_approval_date" []]
      | _ => false) = true ∧
    (match evalArt97BrokerWithholding {
        intermediaryKind := .unknownIntermediary, isInvestmentGold := false
        operation := .derivativeOperation (ymd 2026 1 5) (ymd 2026 6 5) 100000 50000 } with
      | .value r =>
          r.status == .needsIntermediaryEligibilityEvidence &&
          r.missingFacts == [.inputFact "f_intermediary_kind" []]
      | _ => false) = true := by
  decide +kernel

/-!
## 7. Art. 97(7) Dividend Withholding Helpers (Integer Floor and Dated Exact-Rat)
-/

/-- Dividend tax withheld in bani at the 16% rate (integer quotient; exact when gross is whole lei). -/
def taxWithheldBani (grossBani : Bani) : Bani :=
  grossBani * 16 / 100

/-- Paid net dividend entering the Art. 170 alin. (4) lit. d) CASS threshold calculation. -/
def netDividendBani (grossBani : Bani) : Bani :=
  grossBani - taxWithheldBani grossBani

/-- Exact-`Rat` net paid dividend in bani (`Art. 97(7)`, `Art. 170(4)(d)`).
    The rate is the one in force on 1 January of the distribution year, read from its dated schedule: 10% for
    2025 (`OUG 156/2024 Art. LXIV pct. 9`, `Art. LXV(4)`) and 16% from 2026 (`Legea 141/2025 Art. II pct. 5`,
    `Art. VII(1)(c)`). A distribution year before the first stored rate is blocked with `beforeCoverage`.
    The result is `0` if `grossBani ≤ 0`. -/
def dividendNetExactRat (distYear : Nat) (grossBani : Bani) : Verdict Rat :=
  Core.Verdict.bind (RoFiscal.Parameters.Income.dividendTaxRate.eval (ymd distYear 1 1)) fun rate =>
    if grossBani ≤ 0 then .value 0
    else .value ((grossBani : Rat) - rate.exactBani grossBani)

end RoFiscal.Articles.Art94_97
