-- ABOUTME: Blind Phase 2 specification of the annual D212 engine (Titlul IV/V) for PFA sistem real, CAS, CASS and c)-h) income.
-- ABOUTME: Written by Claude Opus 5.5 from the 2026 snapshot text and lean/RoFiscal/Core only, without reading any L2 file.

/-
Reading set: Art. 64, 66, 68, 97, 135^1, 138, 148, 151, 155, 156, 170, 174, 174^1 from
data/processed/fiscal_code_official.json, plus Art. 118, because Art. 68 holds no deduction of
the taxpayer's own CAS/CASS (68(5) lit. k) covers employer contributions, 68(5) lit. l) is repealed).
The deduction lives in Art. 118(2) lit. b), (2^2), (2^3), (2^4).

Parameters that are not statute text:
* the minimum wage (HG), used as 4.050 lei in the vectors;
* the 2025 Art. 170(1) cap of 60 minimum wages, supplied by the brief (the 2026 snapshot reads 72).

Readings, each pinned by a vector:
* R1 Art. 174(2) also removes the Art. 174(6) top-up for a loss or zero income (V8).
* R2 Art. 174(7) lit. c) attaches no level to pension income, so any pension removes the top-up (V2).
* R3 A loss adds nothing to the Art. 148(3) cumulation ("venituri nete").
* R4 Art. 118(2^3) share is 1 here: bucket b holds a single sistem real source.
* R5 Art. 66 is applied to the computed Titlul IV tax (Core.Question.roundingScopeArt66 stays open).
-/

import RoFiscal.Core.Money
import RoFiscal.Core.Time
import RoFiscal.Core.Verdict

namespace RoFiscal.CrossCheck.D212_SpecB

open RoFiscal.Core

/-- RON amounts in bani, branded through `Core.Cash` so they cannot mix with wage multiples or lei counts. -/
abbrev Ron := Cash .RON

def lei (n : Int) : Ron := ⟨n * 100⟩
def bani (n : Int) : Ron := ⟨n⟩

/-- Salariul minim brut pe tara in whole lei (Art. 135^1(1)). Set by HG, not by Legea 227/2015. -/
structure MinimumWage where
  lei : Nat
deriving DecidableEq, Repr

/-- `k` minimum wages, in bani. -/
def MinimumWage.times (minimumWage : MinimumWage) (k : Nat) : Int := (k : Int) * (minimumWage.lei : Int) * 100

structure MinimumWageStep where
  effective : Day
  value : MinimumWage
deriving DecidableEq, Repr

/-- Art. 135^1(3): the value in force on 1 January of the income year; later changes in that year are ignored. -/
def minimumWageForIncomeYear (schedule : List MinimumWageStep) (year : Int) : Option MinimumWage :=
  let jan1 := ymd year 1 1
  let pick (best : Option MinimumWageStep) (s : MinimumWageStep) : Option MinimumWageStep :=
    match best with
    | none => some s
    | some b => if b.effective ≤ s.effective then some s else some b
  ((schedule.filter (fun s => decide (s.effective ≤ jan1))).foldl pick none).map (·.value)

/-- Income years whose rules this spec knows. Any other year is refused at the boundary (`d212`). -/
inductive IncomeYear where
  | y2025
  | y2026
deriving DecidableEq, Repr

def IncomeYear.parse : Nat → Option IncomeYear
  | 2025 => some .y2025
  | 2026 => some .y2026
  | _ => none

/-- Art. 170(1) cap on the bucket-b CASS base, in minimum wages. -/
def IncomeYear.cassCapMultiple : IncomeYear → Nat
  | .y2025 => 60
  | .y2026 => 72

/-- Art. 155(1) lit. c)-h), each with its Art. 170(4) cumulation rule. -/
inductive ChKind where
  | intellectualProperty
  | association
  | rent
  | interest
  | dividend (distributedYear : Nat) (paid : Bool)
  | investmentGain
  | agriculture
  | otherSources
deriving DecidableEq, Repr

structure ChItem where
  kind : ChKind
  /-- Net income; for interest and dividends, the gross amount paid. -/
  amount : Ron
  /-- Tax withheld at source under Art. 97; read only for interest and dividends. -/
  withheld : Ron
  /-- Income made non-taxable by Art. 93 or 105, which Art. 170(5) keeps out of the cumulation. -/
  nonTaxable : Bool
deriving DecidableEq, Repr

/-- Art. 170(4), (5): what one item adds to the c)-h) cumulation, in bani. -/
def ChItem.countable (i : ChItem) : Int :=
  if i.nonTaxable then 0 else
  match i.kind with
  | .interest => i.amount.minor - i.withheld.minor
  | .dividend y paid => if paid && decide (2018 ≤ y) then i.amount.minor - i.withheld.minor else 0
  | _ => i.amount.minor

def chCumulated (items : List ChItem) : Int := (items.map ChItem.countable).foldl (· + ·) 0

/-- Intellectual-property net income counts towards CAS as well (Art. 148(3)). -/
def ipNet (items : List ChItem) : Int :=
  ((items.filter (fun i => i.kind == .intellectualProperty && !i.nonTaxable)).map (·.amount.minor)).foldl (· + ·) 0

structure D212Facts where
  /-- Art. 68(2) venit brut. -/
  pfaGross : Ron
  /-- Art. 68(4), (5) cheltuieli deductibile. -/
  pfaDeductible : Ron
  /-- Art. 118(2) lit. a): pierderi fiscale reportate still available. -/
  lossCarried : Ron
  /-- Art. 148(2), (4) venit ales; `none` takes the statutory minimum. -/
  casElected : Option Ron
  /-- Art. 174(7) lit. a). -/
  salary : Ron
  /-- Art. 174(7) lit. c). -/
  pension : Ron
  /-- Art. 174(8): previous year under Art. 154(1) lit. a), b), e), f) or an Art. 180(1) option. -/
  exemptPreviousYear : Bool
  chItems : List ChItem
deriving DecidableEq, Repr

/-- Art. 68(1). A negative value is a loss. -/
def D212Facts.pfaNet (i : D212Facts) : Int := i.pfaGross.minor - i.pfaDeductible.minor

/-- Art. 148(3) cumulation (reading R3). -/
def casIncome (i : D212Facts) : Int := max i.pfaNet 0 + ipNet i.chItems

/-- Art. 148(1), (2), (4): the CAS base is the elected income, never below the statutory floor. -/
def casBase (minimumWage : MinimumWage) (income : Int) (elected : Option Ron) : Int :=
  let floor := if minimumWage.times 24 ≤ income then minimumWage.times 24 else if minimumWage.times 12 ≤ income then minimumWage.times 12 else 0
  match elected with
  | none => floor
  | some e => max (max floor (minimumWage.times 12)) e.minor

/-- Art. 151(1) with Art. 138 lit. a): 25 %, exact in bani. -/
def casDue (base : Int) : Rat := (base : Rat) * 25 / 100

/-- Art. 156: 10 %, exact in bani. -/
def cassDue (base : Int) : Rat := (base : Rat) * 10 / 100

/-- Art. 170(1) and 174(2): bucket-b base, capped by the year's multiple, zero for a loss or zero income. -/
def cassBBase (y : IncomeYear) (minimumWage : MinimumWage) (net : Int) : Int :=
  if net ≤ 0 then 0 else min net (minimumWage.times y.cassCapMultiple)

/-- Art. 174(7), (8): who is spared the Art. 174(6) top-up. -/
def floorExempt (minimumWage : MinimumWage) (i : D212Facts) : Bool :=
  decide (minimumWage.times 6 ≤ i.salary.minor) ||
  decide (minimumWage.times 6 ≤ chCumulated i.chItems) ||
  decide (0 < i.pension.minor) ||
  i.exemptPreviousYear

/-- Art. 174(6): the difference up to a 6 minimum wage base (reading R1 for a loss or zero income). -/
def cassBTopUp (minimumWage : MinimumWage) (net base : Int) (exempt : Bool) : Rat :=
  if decide (net ≤ 0) || exempt then 0
  else if base < minimumWage.times 6 then cassDue (minimumWage.times 6 - base) else 0

/-- Art. 170(2), (3): step base on the Art. 170(4) cumulation. -/
def chBase (minimumWage : MinimumWage) (cum : Int) : Int :=
  if minimumWage.times 24 ≤ cum then minimumWage.times 24
  else if minimumWage.times 12 ≤ cum then minimumWage.times 12
  else if minimumWage.times 6 ≤ cum then minimumWage.times 6
  else 0

/-- Art. 118(4): the carried loss offsets at most 70 % of the year's net income from the same source. -/
def lossUsed (net : Int) (carried : Ron) : Rat :=
  if net ≤ 0 then 0 else min (carried.minor : Rat) ((net : Rat) * 70 / 100)

/-- Art. 118(2) lit. b), (2^2), (2^3), (2^4). `cass174_1` excludes the Art. 174(6) top-up. -/
def deductibleContributions (net casInc cassInc : Int) (cas cass174_1 recalc : Rat) : Rat :=
  let casShare : Rat := if casInc ≤ 0 then 0 else (net : Rat) / (casInc : Rat)
  let cassShare : Rat := if cassInc ≤ 0 then 0 else (net : Rat) / (cassInc : Rat)
  min (cas * casShare + cass174_1 * cassShare) recalc

/-- Art. 66: fractions up to and including 50 bani are dropped, larger ones raise to the next leu.
    Input and output in bani; the input is exact, so 50.1 bani is not 50 bani. -/
def art66 (q : Rat) : Int :=
  let l := (q / 100).floor
  if q - 100 * (l : Rat) ≤ 50 then 100 * l else 100 * (l + 1)

structure D212Result where
  casIncome : Int
  casBase : Int
  cas : Rat
  cassBBase : Int
  /-- Art. 174(1). -/
  cassB : Rat
  /-- Art. 174(6). -/
  cassBTopUp : Rat
  chIncome : Int
  chBase : Int
  /-- Art. 174^1(1). -/
  cassCH : Rat
  lossUsed : Rat
  deductible : Rat
  taxableBase : Rat
  /-- Art. 64(1) lit. a), exact. -/
  taxExact : Rat
  /-- Art. 66, in bani. -/
  tax : Int
deriving DecidableEq, Repr

def engine (y : IncomeYear) (minimumWage : MinimumWage) (i : D212Facts) : D212Result :=
  let net := i.pfaNet
  let casInc := casIncome i
  let cb := casBase minimumWage casInc i.casElected
  let bb := cassBBase y minimumWage net
  let chInc := chCumulated i.chItems
  let chb := chBase minimumWage chInc
  let used := lossUsed net i.lossCarried
  let recalc : Rat := if net ≤ 0 then 0 else (net : Rat) - used
  let ded := deductibleContributions net casInc (max net 0) (casDue cb) (cassDue bb) recalc
  let taxable := recalc - ded
  let taxExact := taxable * 10 / 100
  { casIncome := casInc
    casBase := cb
    cas := casDue cb
    cassBBase := bb
    cassB := cassDue bb
    cassBTopUp := cassBTopUp minimumWage net bb (floorExempt minimumWage i)
    chIncome := chInc
    chBase := chb
    cassCH := cassDue chb
    lossUsed := used
    deductible := ded
    taxableBase := taxable
    taxExact := taxExact
    tax := art66 taxExact }

/-- 2026 runs the snapshot text. 2025 runs the same text with the 60 MW cap only, so any other
    2025 wording difference is not modelled. Every other year is blocked. -/
def d212 (year : Nat) (minimumWage : MinimumWage) (i : D212Facts) : Verdict D212Result :=
  match IncomeYear.parse year with
  | some y => .value (engine y minimumWage i)
  | none => .blocked (.missing [.historicalText 170 1])

/-! ## Relational contracts

Each contract states what the statute permits, in a form other than the engine's, so that it can
judge SpecA's engine as well as this one. -/

/-- Art. 148(1)-(4), 151(1), 138 lit. a). The elected income makes this a relation, not a function. -/
def PermittedPfaCas (minimumWage : MinimumWage) (income : Int) (elected : Bool) (base : Int) (cas : Rat) : Prop :=
  cas * 4 = (base : Rat) ∧
  (minimumWage.times 24 ≤ income → minimumWage.times 24 ≤ base) ∧
  (minimumWage.times 12 ≤ income → minimumWage.times 12 ≤ base) ∧
  (income < minimumWage.times 12 → (elected = false ∧ base = 0) ∨ (elected = true ∧ minimumWage.times 12 ≤ base))

/-- Art. 170(1), 174(1), (2), (6), (7), (8) for bucket b. -/
def PermittedPfaCass (capMultiple : Nat) (minimumWage : MinimumWage) (net : Int) (exempt : Bool)
    (base : Int) (cass topUp : Rat) : Prop :=
  cass * 10 = (base : Rat) ∧
  (net ≤ 0 → base = 0 ∧ topUp = 0) ∧
  (0 < net → (base = net ∨ base = minimumWage.times capMultiple) ∧ base ≤ net ∧ base ≤ minimumWage.times capMultiple) ∧
  (0 < net → exempt = true → topUp = 0) ∧
  (0 < net → exempt = false → (cass + topUp) * 10 = ((max base (minimumWage.times 6) : Int) : Rat))

/-- Art. 170(2)-(5), 174^1(1) for lit. c)-h). `ChItem.countable` is the spec of Art. 170(4), (5). -/
def PermittedGroupCHCass (minimumWage : MinimumWage) (items : List ChItem) (base : Int) (cass : Rat) : Prop :=
  cass * 10 = (base : Rat) ∧
  ((chCumulated items < minimumWage.times 6 ∧ base = 0) ∨
   (minimumWage.times 6 ≤ chCumulated items ∧ chCumulated items < minimumWage.times 12 ∧ base = minimumWage.times 6) ∨
   (minimumWage.times 12 ≤ chCumulated items ∧ chCumulated items < minimumWage.times 24 ∧ base = minimumWage.times 12) ∨
   (minimumWage.times 24 ≤ chCumulated items ∧ base = minimumWage.times 24))

/-- Art. 118(2) lit. a), b), (2^2)-(2^4), (4) and Art. 64(1) lit. a), stated in max-form. -/
def PermittedPfaTaxableBase (net casInc : Int) (carried : Ron) (cas cass174_1 used taxable : Rat) : Prop :=
  (net ≤ 0 → used = 0 ∧ taxable = 0) ∧
  (0 < net →
    used ≤ (carried.minor : Rat) ∧ used * 10 ≤ (net : Rat) * 7 ∧
    (used = (carried.minor : Rat) ∨ used * 10 = (net : Rat) * 7) ∧
    taxable = max 0 ((net : Rat) - used - (cas * (net : Rat) / (casInc : Rat) + cass174_1)))

/-- What each D212 bucket may depend on. CASS bucket b reads c)-h) only through the 6 minimum wage test. -/
def PermittedD212BucketIsolation (minimumWage : MinimumWage) (E : D212Facts → D212Result) : Prop :=
  (∀ i j : D212Facts, i.pfaNet = j.pfaNet →
      (E i).cassBBase = (E j).cassBBase ∧ (E i).cassB = (E j).cassB) ∧
  (∀ i j : D212Facts, i.chItems = j.chItems →
      (E i).chBase = (E j).chBase ∧ (E i).cassCH = (E j).cassCH) ∧
  (∀ i j : D212Facts, i.pfaNet = j.pfaNet → ipNet i.chItems = ipNet j.chItems →
      i.casElected = j.casElected →
      (E i).casBase = (E j).casBase ∧ (E i).cas = (E j).cas) ∧
  (∀ i j : D212Facts, i.pfaNet = j.pfaNet → i.salary = j.salary → i.pension = j.pension →
      i.exemptPreviousYear = j.exemptPreviousYear →
      decide (minimumWage.times 6 ≤ chCumulated i.chItems) = decide (minimumWage.times 6 ≤ chCumulated j.chItems) →
      (E i).cassBTopUp = (E j).cassBTopUp)

/-! ## The engine meets the contracts, for every input -/

theorem engine_bucket_isolation (y : IncomeYear) (mw : MinimumWage) :
    PermittedD212BucketIsolation mw (engine y mw) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j h
    simp [engine, h]
  · intro i j h
    simp [engine, h]
  · intro i j h1 h2 h3
    simp [engine, casIncome, h1, h2, h3]
  · intro i j h1 h2 h3 h4 h5
    simp only [engine, floorExempt, h1, h2, h3, h4, h5]

theorem casBase_permitted (mw : MinimumWage) (income : Int) (e : Option Ron) :
    PermittedPfaCas mw income e.isSome (casBase mw income e) (casDue (casBase mw income e)) := by
  refine ⟨by simp only [casDue]; grind, ?_⟩
  cases e <;>
    by_cases h24 : mw.times 24 ≤ income <;> by_cases h12 : mw.times 12 ≤ income <;>
    simp only [casBase, h24, h12, ↓reduceIte, Option.isSome] <;>
    simp only [MinimumWage.times, false_implies, true_implies, true_and, false_and, Bool.false_eq_true,
      Bool.true_eq_false, or_false, false_or, and_self, implies_true] at * <;> omega

theorem engine_cas_permitted (y : IncomeYear) (mw : MinimumWage) (i : D212Facts) :
    PermittedPfaCas mw (casIncome i) i.casElected.isSome (engine y mw i).casBase (engine y mw i).cas :=
  casBase_permitted mw (casIncome i) i.casElected

theorem engine_ch_permitted (y : IncomeYear) (mw : MinimumWage) (i : D212Facts) :
    PermittedGroupCHCass mw i.chItems (engine y mw i).chBase (engine y mw i).cassCH := by
  simp only [engine, PermittedGroupCHCass, cassDue]
  refine ⟨by grind, ?_⟩
  simp only [chBase, MinimumWage.times]
  omega

/-! ## Universal boundary theorems -/

/-- Art. 148(1): one ban below 12 minimum wages owes no CAS; at 12 the base jumps to 12 minimum wages. -/
theorem cas_cliff_12 (mw : MinimumWage) :
    casBase mw (mw.times 12 - 1) none = 0 ∧ casBase mw (mw.times 12) none = mw.times 12 := by
  simp only [casBase, MinimumWage.times]
  omega

/-- Art. 148(2): one ban below 24 minimum wages keeps the 12 base; at 24 it doubles. -/
theorem cas_cliff_24 (mw : MinimumWage) (h : 0 < mw.lei) :
    casBase mw (mw.times 24 - 1) none = mw.times 12 ∧ casBase mw (mw.times 24) none = mw.times 24 := by
  simp only [casBase, MinimumWage.times]
  omega

/-- Art. 135^1(3): a minimum-wage change dated after 1 January never changes that year's value. -/
theorem minimumWage_ignores_later_steps (schedule : List MinimumWageStep) (s : MinimumWageStep) (year : Int)
    (h : ymd year 1 1 < s.effective) :
    minimumWageForIncomeYear (schedule ++ [s]) year = minimumWageForIncomeYear schedule year := by
  have hs : decide (s.effective ≤ ymd year 1 1) = false := decide_eq_false (Int.not_le.mpr h)
  simp [minimumWageForIncomeYear, List.filter_append, hs]

/-! ## Vectors (minimum wage 4.050 lei: 6 MW = 24.300, 12 MW = 48.600, 24 MW = 97.200 lei) -/

def minimumWage4050 : MinimumWage := ⟨4050⟩

def pfa (net : Ron) : D212Facts :=
  { pfaGross := net, pfaDeductible := lei 0, lossCarried := lei 0, casElected := none,
    salary := lei 0, pension := lei 0, exemptPreviousYear := false, chItems := [] }

def item (k : ChKind) (amount : Ron) (withheld : Ron := lei 0) (nonTaxable : Bool := false) : ChItem :=
  ⟨k, amount, withheld, nonTaxable⟩

def run (i : D212Facts) : D212Result := engine .y2026 minimumWage4050 i

/-- V1, Art. 118(2) lit. b), (2^2), (2^3). PFA net 60.000 lei and IP net 40.000 lei.
    CAS 24.300 is deductible only in the PFA share 60/100: 14.580. CASS 6.000 in full.
    Taxable 39.420 lei, tax 3.942 lei. The IP CASS (2.430) is not deductible. -/
def v1 : D212Facts :=
  { pfa (lei 100000) with pfaDeductible := lei 40000, chItems := [item .intellectualProperty (lei 40000)] }

theorem v1_art118_prorated_deduction :
    (run v1).casBase = 9720000 ∧ (run v1).cas = 2430000 ∧
    (run v1).cassB = 600000 ∧ (run v1).cassBTopUp = 0 ∧
    (run v1).chBase = 2430000 ∧ (run v1).cassCH = 243000 ∧
    (run v1).deductible = 2058000 ∧ (run v1).taxableBase = 3942000 ∧ (run v1).tax = 394200 := by
  decide +kernel

/-- Mutant: deducts the whole CAS, ignoring Art. 118(2^2). -/
def mutantFullCasDeduction (i : D212Facts) : Int :=
  art66 (((i.pfaNet : Rat) - (run i).cas - (run i).cassB) * 10 / 100)

/-- Mutant: deducts nothing, as Art. 68 alone would suggest. -/
def mutantNoDeduction (i : D212Facts) : Int := art66 ((i.pfaNet : Rat) * 10 / 100)

theorem v1_kills_mutants :
    mutantFullCasDeduction v1 = 297000 ∧ mutantNoDeduction v1 = 600000 ∧
    mutantFullCasDeduction v1 ≠ (run v1).tax ∧ mutantNoDeduction v1 ≠ (run v1).tax := by
  decide +kernel

/-- V2, Art. 174(6), (7), (8). PFA net 10.000 lei: 1.000 under 174(1) plus a 1.430 top-up to 6 MW.
    Only the 1.000 is deductible (118(2) lit. b)), so tax is 900 lei. Each exemption removes the top-up,
    and one ban below 6 MW of salary or c)-h) income does not. -/
def v2 : D212Facts := pfa (lei 10000)

theorem v2_floor_and_exemptions :
    (run v2).cassB = 100000 ∧ (run v2).cassBTopUp = 143000 ∧ (run v2).tax = 90000 ∧
    (run { v2 with salary := lei 24300 }).cassBTopUp = 0 ∧
    (run { v2 with salary := bani 2429999 }).cassBTopUp = 143000 ∧
    (run { v2 with chItems := [item .rent (lei 24300)] }).cassBTopUp = 0 ∧
    (run { v2 with chItems := [item .rent (bani 2429999)] }).cassBTopUp = 143000 ∧
    (run { v2 with pension := bani 1 }).cassBTopUp = 0 ∧
    (run { v2 with exemptPreviousYear := true }).cassBTopUp = 0 := by
  decide +kernel

/-- Mutant: deducts the Art. 174(6) top-up too. -/
def mutantTopUpDeductible (i : D212Facts) : Int :=
  art66 (((i.pfaNet : Rat) - (run i).cassB - (run i).cassBTopUp) * 10 / 100)

theorem v2_kills_mutant : mutantTopUpDeductible v2 = 75700 ∧ mutantTopUpDeductible v2 ≠ (run v2).tax := by
  decide +kernel

/-- V3, Art. 170(1) cap: 72 MW (291.600 lei) for 2026, 60 MW (243.000 lei) for 2025. Other years are blocked. -/
def v3 : D212Facts := pfa (lei 300000)

theorem v3_cap_by_year :
    (engine .y2026 minimumWage4050 v3).cassBBase = 29160000 ∧ (engine .y2026 minimumWage4050 v3).cassB = 2916000 ∧
    (engine .y2025 minimumWage4050 v3).cassBBase = 24300000 ∧ (engine .y2025 minimumWage4050 v3).cassB = 2430000 ∧
    (run (pfa (lei 291600))).cassBBase = 29160000 ∧
    (run (pfa (bani 29160001))).cassBBase = 29160000 ∧
    (run (pfa (bani 29159999))).cassBBase = 29159999 ∧
    d212 2024 minimumWage4050 v3 = .blocked (.missing [.historicalText 170 1]) := by
  decide +kernel

/-- V4, Art. 170(4) lit. d): dividends count paid, net of the 16 % withheld (Art. 97(7)), distributed from 2018.
    28.900 lei gross less 4.624 lei is 24.276 lei, under 6 MW: no CASS, although the gross is above. -/
def v4 : D212Facts := { pfa (lei 0) with chItems := [item (.dividend 2026 true) (lei 28900) (lei 4624)] }

theorem v4_dividends_net_paid :
    (run v4).chIncome = 2427600 ∧ (run v4).chBase = 0 ∧ (run v4).cassCH = 0 ∧
    (run { v4 with chItems := [item (.dividend 2026 true) (lei 28929) (bani 462864)] }).cassCH = 243000 ∧
    (run { v4 with chItems := [item (.dividend 2026 false) (lei 100000) (lei 16000)] }).chBase = 0 ∧
    (run { v4 with chItems := [item (.dividend 2017 true) (lei 100000) (lei 5000)] }).chBase = 0 := by
  decide +kernel

/-- Mutant: cumulates gross dividends. -/
def mutantGrossDividends (i : D212Facts) : Int :=
  chBase minimumWage4050 ((i.chItems.map (fun c => c.amount.minor)).foldl (· + ·) 0)

theorem v4_kills_mutant : mutantGrossDividends v4 = 2430000 ∧ mutantGrossDividends v4 ≠ (run v4).chBase := by
  decide +kernel

/-- V5, Art. 170(5): Art. 93 non-taxable income stays out of the cumulation. 18.000 lei of net taxable
    interest plus 10.000 lei non-taxable owes nothing. Also the 12 MW and 24 MW steps of Art. 170(3). -/
def v5 : D212Facts :=
  { pfa (lei 0) with chItems := [item .interest (lei 20000) (lei 2000), item .interest (lei 10000) (lei 0) true] }

theorem v5_exempt_income_excluded :
    (run v5).chIncome = 1800000 ∧ (run v5).chBase = 0 ∧
    (run { v5 with chItems := [item .rent (bani 4859999)] }).chBase = 2430000 ∧
    (run { v5 with chItems := [item .rent (lei 48600)] }).chBase = 4860000 ∧
    (run { v5 with chItems := [item .rent (bani 9719999)] }).chBase = 4860000 ∧
    (run { v5 with chItems := [item .rent (lei 97200)] }).chBase = 9720000 := by
  decide +kernel

/-- Mutant: counts non-taxable income. -/
def mutantCountsExempt (i : D212Facts) : Int :=
  chBase minimumWage4050 ((i.chItems.map (fun c => c.amount.minor - c.withheld.minor)).foldl (· + ·) 0)

theorem v5_kills_mutant : mutantCountsExempt v5 = 2430000 ∧ mutantCountsExempt v5 ≠ (run v5).chBase := by
  decide +kernel

/-- V6, Art. 66 on exact values. A fraction of exactly 50.0 bani is dropped; 50.1 bani raises.
    Through the whole engine: PFA net 13.350,00 lei gives an exact tax of 1.201,500 lei, and
    PFA net 13.338,90 lei gives 1.200,501 lei. Both are 1.201 lei. -/
theorem v6_art66_ties :
    art66 123450 = 123400 ∧ art66 ((1234501 : Rat) / 10) = 123500 ∧
    roundArt66HalfDownRat 123450 = 123400 ∧ roundArt66HalfDownRat ((1234501 : Rat) / 10) = 123500 ∧
    roundHalfUpRat 123450 = 123500 ∧
    (run (pfa (bani 1335000))).taxExact = 120150 ∧ (run (pfa (bani 1335000))).tax = 120100 ∧
    (run (pfa (bani 1333890))).taxExact = (1200501 : Rat) / 10 ∧ (run (pfa (bani 1333890))).tax = 120100 := by
  decide +kernel

/-- Mutant: truncates to whole bani before Art. 66, which loses the 0.1 ban. -/
def mutantTruncateThenRound (i : D212Facts) : Int := art66 (((run i).taxExact.floor : Int) : Rat)

/-- Mutant: rounds half-up. -/
def mutantHalfUp (i : D212Facts) : Int := roundHalfUpRat (run i).taxExact

theorem v6_kills_mutants :
    mutantTruncateThenRound (pfa (bani 1333890)) = 120000 ∧
    mutantTruncateThenRound (pfa (bani 1333890)) ≠ (run (pfa (bani 1333890))).tax ∧
    mutantHalfUp (pfa (bani 1335000)) = 120200 ∧
    mutantHalfUp (pfa (bani 1335000)) ≠ (run (pfa (bani 1335000))).tax := by
  decide +kernel

/-- V7, Art. 148: CAS cliffs at 12 MW and 24 MW, and the Art. 148(4) option below 12 MW. -/
theorem v7_cas_cliffs :
    (run (pfa (bani 4859999))).cas = 0 ∧
    (run (pfa (lei 48600))).cas = 1215000 ∧
    (run (pfa (bani 9719999))).casBase = 4860000 ∧
    (run (pfa (lei 97200))).casBase = 9720000 ∧
    (run { pfa (lei 10000) with casElected := some (lei 48600) }).cas = 1215000 ∧
    (run { pfa (lei 10000) with casElected := some (lei 30000) }).casBase = 4860000 ∧
    (run { pfa (lei 100000) with casElected := some (lei 150000) }).casBase = 15000000 := by
  decide +kernel

/-- V8, Art. 174(2): a loss or zero income owes no CASS and no top-up; one ban owes the full 6 MW CASS. -/
theorem v8_zero_income_cliff :
    (run (pfa (lei 0))).cassB = 0 ∧ (run (pfa (lei 0))).cassBTopUp = 0 ∧
    (run { pfa (lei 0) with pfaDeductible := lei 5000 }).cassBTopUp = 0 ∧
    (run { pfa (lei 0) with pfaDeductible := lei 5000 }).tax = 0 ∧
    (run (pfa (bani 1))).cassB + (run (pfa (bani 1))).cassBTopUp = 243000 := by
  decide +kernel

/-- V9, Art. 118(2^4) and (4), Art. 170(1). The deduction cannot exceed the recalculated net income;
    the carried loss offsets at most 70 %; CASS ignores the carried loss. -/
theorem v9_deduction_cap_and_loss :
    (run { pfa (lei 1000) with casElected := some (lei 48600) }).deductible = 100000 ∧
    (run { pfa (lei 1000) with casElected := some (lei 48600) }).taxableBase = 0 ∧
    (run { pfa (lei 60000) with lossCarried := lei 20000 }).lossUsed = 2000000 ∧
    (run { pfa (lei 60000) with lossCarried := lei 20000 }).cassBBase = 6000000 ∧
    (run { pfa (lei 60000) with lossCarried := lei 20000 }).taxableBase = 2185000 ∧
    (run { pfa (lei 60000) with lossCarried := lei 20000 }).tax = 218500 ∧
    (run { pfa (lei 60000) with lossCarried := lei 50000 }).lossUsed = 4200000 ∧
    (run { pfa (lei 60000) with lossCarried := lei 50000 }).taxableBase = 0 := by
  decide +kernel

/-- Mutant: no Art. 118(2^4) cap, so the taxable base goes negative. -/
def mutantNoDeductionCap (i : D212Facts) : Rat :=
  (i.pfaNet : Rat) - (run i).cas - (run i).cassB

theorem v9_kills_mutant :
    mutantNoDeductionCap { pfa (lei 1000) with casElected := some (lei 48600) } = -1125000 := by
  decide +kernel

/-- V10, Art. 135^1(3): the minimum wage in force on 1 January of the income year. The 4.325 lei step
    on 1 July 2026 is used only to exercise the selector. With it, 50.000 lei would fall under 12 MW. -/
def schedule : List MinimumWageStep :=
  [⟨ymd 2025 1 1, ⟨4050⟩⟩, ⟨ymd 2026 7 1, ⟨4325⟩⟩]

theorem v10_minimum_wage_on_january_1 :
    minimumWageForIncomeYear schedule 2026 = some ⟨4050⟩ ∧
    minimumWageForIncomeYear schedule 2027 = some ⟨4325⟩ ∧
    minimumWageForIncomeYear schedule 2024 = none ∧
    minimumWageForIncomeYear [⟨ymd 2025 1 1, ⟨4050⟩⟩, ⟨ymd 2026 1 1, ⟨4325⟩⟩] 2026 = some ⟨4325⟩ ∧
    (engine .y2026 ⟨4050⟩ (pfa (lei 50000))).cas = 1215000 ∧
    (engine .y2026 ⟨4325⟩ (pfa (lei 50000))).cas = 0 := by
  decide +kernel

/-! ## Contract instances on the vectors -/

theorem v1_meets_cas_contract :
    PermittedPfaCas minimumWage4050 (casIncome v1) false (run v1).casBase (run v1).cas := by
  unfold PermittedPfaCas
  decide +kernel

theorem v2_v8_meet_cass_contract :
    PermittedPfaCass 72 minimumWage4050 v2.pfaNet false (run v2).cassBBase (run v2).cassB (run v2).cassBTopUp ∧
    PermittedPfaCass 72 minimumWage4050 (pfa (bani 1)).pfaNet false
      (run (pfa (bani 1))).cassBBase (run (pfa (bani 1))).cassB (run (pfa (bani 1))).cassBTopUp := by
  unfold PermittedPfaCass
  decide +kernel

theorem v4_meets_ch_contract :
    PermittedGroupCHCass minimumWage4050 v4.chItems (run v4).chBase (run v4).cassCH := by
  unfold PermittedGroupCHCass
  decide +kernel

def v9b : D212Facts := { pfa (lei 60000) with lossCarried := lei 50000 }

theorem v1_v9_meet_taxable_contract :
    PermittedPfaTaxableBase v1.pfaNet (casIncome v1) v1.lossCarried
      (run v1).cas (run v1).cassB (run v1).lossUsed (run v1).taxableBase ∧
    PermittedPfaTaxableBase v9b.pfaNet (casIncome v9b) v9b.lossCarried
      (run v9b).cas (run v9b).cassB (run v9b).lossUsed (run v9b).taxableBase := by
  unfold PermittedPfaTaxableBase
  decide +kernel

/-- The contracts reject the mutants' outputs, not only the engine's tests. -/
theorem contracts_reject_mutants :
    ¬ PermittedPfaTaxableBase v1.pfaNet (casIncome v1) v1.lossCarried
        (run v1).cas (run v1).cassB 0 2970000 ∧
    ¬ PermittedGroupCHCass minimumWage4050 v4.chItems (mutantGrossDividends v4) (cassDue (mutantGrossDividends v4)) := by
  unfold PermittedPfaTaxableBase PermittedGroupCHCass
  decide +kernel

end RoFiscal.CrossCheck.D212_SpecB
