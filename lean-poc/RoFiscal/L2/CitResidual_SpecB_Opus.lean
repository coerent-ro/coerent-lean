-- ABOUTME: Blind SpecB of the Lane L corporate-tax residue: Fiscal Code Arts. 8-12, 13-46 (selected), 55-56.
-- ABOUTME: Adds the Legea 213/2026 agent test from 2027 and the 3% bonus of OUG 8/2026 Art. 7, with pinned digests.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T01
import RoFiscal.Generated.CF.T02
import RoFiscal.Generated.CF.T04
import RoFiscal.BatchA.Provenance
import RoFiscal.BatchC.Provenance

namespace RoFiscal.L2.CitResidual_SpecB_Opus

open RoFiscal.Core
open RoFiscal.Corpus

/-!
# Lane L: corporate-tax residue (blind SpecB)

Sources, and nothing else:
- `data/processed/fiscal_code_official.json` (Legea 227/2015, snapshot 2026-12-10);
- the raw acts pinned in `BatchC.Provenance` (Legea 213/2026, OMF 987/2026, OMF 540/2025, OMF 5/2026)
  and in `BatchA.Provenance` (OUG 8/2026; Art. 7 is the bonus);
- `RoFiscal/Generated/CF/T01.lean`, `T02.lean`, `T04.lean`: every digest in section 12 equals the corpus digest.
  Arts. 55 and 56 are in Titlul III, which is `T04` (`T03` is Titlul II^1).

Quotes are ASCII-folded and otherwise verbatim.

Conventions:
- Money is lei as exact `Rat`. None of these articles prescribes rounding, so nothing is rounded.
- Dates are `CDate` (year, month, day); comparisons go through `Core.ymd`.
- Superscripts are `n * 100 + k`: Art. 20^1 is 2001, alin. (10^1) is 1001.
- A fact the caller does not know is `none`. The rule then answers
  `.blocked (.missing [.historicalText art para])`, naming the paragraph whose condition needs it.
- A fact required by an act outside the Code blocks as `.missing [.transitionalAct code]`:
  82026 is OUG 8/2026 Art. 7(3), 1072024 is OUG 107/2024 Art. XVII (through OMF 540/2025),
  52026 is OMF 5/2026 pct. 8^1.
- `.blocked (.outOfScope code)`: the question concerns a period whose text is not in the corpus
  (the corpus holds only the consolidated text of 2026-12-10).
- `.blocked (.disputed code)`: the text is silent or allows two readings; the code names the place.
- `.blocked (.conflict art para)`: the inputs contradict each other or the paragraph's own terms.
- No structure field has a default value.

Readings taken from the text, recorded once here:
- Art. 8(3) "dureaza mai mult de 6 luni": the activity must still run on the day that is six calendar
  months after its first day (start 2026-01-01: a last day of 2026-06-30 is exactly six months, not more).
  A start day with no counterpart six months later (31 August) is `.disputed 80301`.
- Art. 8(8): days of directly linked contracts are added to the main contract's last day.
- Legea 213/2026 Art. II applies the new Art. 8(5)(a) "de la data de 1 ianuarie a anului urmator intrarii
  in vigoare"; the law was published in MO 945 of 2026-11-12, so the new text applies from 2027-01-01.
- "un an" holding periods (Arts. 23, 24, 43): met when the first anniversary of the acquisition is on or
  before the reference date. Any anniversary of 29 February (one year, ten years) is `.disputed 2301`.
- Art. 43(2) states 16%. The rates in force before 2026 are not in the corpus, so a distribution approved
  before 2026-01-01 is `.outOfScope 4302`.
- Art. 42: the 25 June / sixth-month deadline applies from the return for 2026 (Art. 45(21^4)); an
  earlier fiscal year is `.outOfScope 4521`.
- OUG 8/2026 Art. 7(6)(b) "suplimentare de obligatie fiscala mai mare de 3%": read as an increase above
  3% of the tax on which the bonus was first granted. An increase of 3% or less has no prescribed effect,
  so the bonus stays as granted.
-/

/-! ## 0. Calendar and verdict helpers -/

/-- A civil date. -/
structure CDate where
  y : Nat
  m : Nat
  d : Nat
deriving DecidableEq, Repr

namespace CDate

/-- The date exists in the proleptic Gregorian calendar. -/
def valid (c : CDate) : Bool := validDate (c.y : Int) c.m c.d

/-- Day number since 1970-01-01. -/
def day (c : CDate) : Day := ymd (c.y : Int) c.m c.d

/-- Year and month `k` months after `(y, m)`. -/
def shiftMonth (y m k : Nat) : Nat × Nat :=
  let idx := y * 12 + (m - 1) + k
  (idx / 12, idx % 12 + 1)

/-- The same day `k` months later, or `none` when that month has no such day. -/
def addMonths (c : CDate) (k : Nat) : Option CDate :=
  let ym := shiftMonth c.y c.m k
  if c.d ≤ daysInMonth (ym.1 : Int) ym.2 then some ⟨ym.1, ym.2, c.d⟩ else none

/-- The same day `k` years later, or `none` for 29 February into a common year. -/
def addYears (c : CDate) (k : Nat) : Option CDate :=
  if c.d ≤ daysInMonth ((c.y + k : Nat) : Int) c.m then some ⟨c.y + k, c.m, c.d⟩ else none

/-- Day `dd` of the month `k` months after `(y, m)`. -/
def dayOfMonthAfter (y m k dd : Nat) : CDate :=
  let ym := shiftMonth y m k
  ⟨ym.1, ym.2, dd⟩

end CDate

/-- Chain two verdicts; questions and blockers propagate unchanged. -/
def vbind {α β : Type} : Verdict α → (α → Verdict β) → Verdict β
  | .value x, f => f x
  | .ask q y n, f => .ask q (vbind y f) (vbind n f)
  | .blocked b, _ => .blocked b

instance : Monad Verdict where
  pure := .value
  bind := vbind

/-- A required fact: `none` blocks on the paragraph that needs it. -/
def need {α : Type} (art para : Nat) : Option α → Verdict α
  | some x => .value x
  | none => .blocked (.missing [.historicalText art para])

/-- Disjunction that answers `true` as soon as one side is a known `true`. -/
def vOr (a b : Verdict Bool) : Verdict Bool :=
  match a with
  | .value true => .value true
  | .value false => b
  | _ => if b == .value true then .value true else a

/-- Every verdict in the list is `true`; stops at the first known `false`. -/
def vAll : List (Verdict Bool) → Verdict Bool
  | [] => .value true
  | v :: vs => vbind v fun b => if b then vAll vs else .value false

/-- A required fact from an act outside the Code. -/
def needAct {α : Type} (code : Nat) : Option α → Verdict α
  | some x => .value x
  | none => .blocked (.missing [.transitionalAct code])

/-- Non-negative part. -/
def pos (x : Rat) : Rat := if 0 ≤ x then x else 0

/-- Smaller of two rationals, written with `if` so proofs can split on it. -/
def rmin (a b : Rat) : Rat := if a ≤ b then a else b

/-- Holding period of one year: the first anniversary is on or before `ref`. -/
def heldOneYear (acquired ref : CDate) : Verdict Bool :=
  match acquired.addYears 1 with
  | some anniv => .value (decide (anniv.day ≤ ref.day))
  | none => .blocked (.disputed 2301)

/-- Art. 17: "Cota de impozit pe profit care se aplica asupra profitului impozabil este de 16%." -/
def citRate : Rat := 16 / 100

/-! ## 1. Title I: Arts. 8, 8^1, 9, 10, 12 -/

/-- Legea 213/2026 Art. II: the new Art. 8(5)(a) applies from 2027-01-01. -/
def legea213From : CDate := ⟨2027, 1, 1⟩

/-- Art. 8(4) lit. a)-f): uses of a fixed place that do not make it a permanent establishment. -/
inductive ExcludedUse where
  | storageOrDisplayFacility                  -- lit. a)
  | stockForStorageOrDisplay                  -- lit. b)
  | stockForProcessingByOther                 -- lit. c)
  | fairSale (fairEnd sale : CDate)           -- lit. d)
  | purchasingOrInformation                   -- lit. e)
  | preparatoryOrAuxiliary                    -- lit. f)
deriving DecidableEq, Repr

/-- Art. 8(4) lit. d): "daca produsele ori bunurile sunt vandute nu mai tarziu de o luna dupa
    incheierea targului sau a expozitiei". The other letters need no further condition. -/
def ExcludedUse.applies : ExcludedUse → Verdict Bool
  | .fairSale fairEnd sale =>
      match fairEnd.addMonths 1 with
      | some limit => .value (decide (sale.day ≤ limit.day))
      | none => .blocked (.disputed 80401)
  | _ => .value true

/-- How a non-resident uses a fixed place in Romania (Art. 8(1),(2),(4)). -/
inductive FixedPlace where
  | noFixedPlace
  | business                                                  -- Art. 8(2)
  | onlyExcluded (use : ExcludedUse)                          -- Art. 8(4) lit. a)-f)
  | combination (uses : List ExcludedUse) (wholePreparatoryOrAuxiliary : Option Bool) -- lit. g)
deriving DecidableEq, Repr

/-- Art. 8(1),(2),(4): a fixed place is a permanent establishment unless an exclusion applies. -/
def fixedPlacePE : FixedPlace → Verdict Bool
  | .noFixedPlace => .value false
  | .business => .value true
  | .onlyExcluded use => vbind use.applies fun ok => .value (!ok)
  | .combination uses whole =>
      vbind (vAll (uses.map ExcludedUse.applies)) fun ok =>
        if !ok then .value true
        else vbind (need 800 400 whole) fun w => .value (!w)

/-- An activity period, first and last day included. -/
structure Span where
  first : CDate
  last : CDate
deriving DecidableEq, Repr

/-- Number of days in a span. -/
def Span.days (s : Span) : Int := s.last.day - s.first.day + 1

/-- The span names real dates in order. -/
def Span.ok (s : Span) : Bool := s.first.valid && s.last.valid && decide (s.first.day ≤ s.last.day)

/-- Art. 8(3) and (8): a construction site, project, assembly or supervision. -/
structure ConstructionFacts where
  main : Span
  linked : List Span
deriving DecidableEq, Repr

/-- Art. 8(3): "numai daca santierul, proiectul sau activitatile dureaza mai mult de 6 luni";
    Art. 8(8): periods of directly linked contracts "se adauga la perioada" of the main contract. -/
def constructionPE (c : ConstructionFacts) : Verdict Bool :=
  if !c.main.ok || c.linked.any (fun s => !s.ok) then .blocked (.conflict 800 300)
  else
    match c.main.first.addMonths 6 with
    | none => .blocked (.disputed 80301)
    | some mark =>
        let extra := (c.linked.map Span.days).foldl (· + ·) 0
        .value (decide (mark.day ≤ c.main.last.day + extra))

/-- Art. 8(5) and (6): a person acting in Romania for the non-resident. -/
structure AgentFacts where
  actsInRomaniaForNonresident : Bool
  hasIndependentStatus : Option Bool            -- 8(6) broker, general commission agent, independent agent
  whollyOrAlmostWhollyForNonresident : Option Bool -- 8(6) second sentence
  nonArmsLengthConditions : Option Bool         -- 8(6) second sentence
  concludesContracts : Bool                     -- 8(5)(a): authorised and exercises authority to conclude
  contractsInNonresidentName : Bool             -- 8(5)(a), and (a)(i) from 2027
  contractsTransferPropertyOrUse : Bool         -- 8(5)(a)(ii) from 2027
  contractsForNonresidentServices : Bool        -- 8(5)(a)(iii) from 2027
  principalRoleInConclusion : Bool              -- 8(5)(a) from 2027: "rolul principal in procesul de incheiere"
  limitedToExcludedUses : Bool                  -- 8(5)(a) exception: 8(4) lit. a)-f)
  stockDeliveriesForNonresident : Bool          -- 8(5)(b)
deriving DecidableEq, Repr

/-- Art. 8(6): an agent of independent status stops being one when it acts wholly or almost wholly
    for the non-resident under conditions that differ from those between independent persons. -/
def agentIndependent (a : AgentFacts) : Verdict Bool :=
  vbind (need 800 600 a.hasIndependentStatus) fun ind =>
    if !ind then .value false
    else vbind (need 800 600 a.whollyOrAlmostWhollyForNonresident) fun wholly =>
      if !wholly then .value true
      else vbind (need 800 600 a.nonArmsLengthConditions) fun nal => .value (!nal)

/-- Art. 8(5)(a): the consolidated text until 2026-12-31, the Legea 213/2026 text from 2027-01-01. -/
def agentLitA (evalDate : CDate) (a : AgentFacts) : Bool :=
  if legea213From.day ≤ evalDate.day then
    (a.concludesContracts || a.principalRoleInConclusion) &&
      (a.contractsInNonresidentName || a.contractsTransferPropertyOrUse ||
        a.contractsForNonresidentServices) &&
      !a.limitedToExcludedUses
  else a.concludesContracts && a.contractsInNonresidentName && !a.limitedToExcludedUses

/-- Art. 8(5),(6): dependent-agent permanent establishment. -/
def agentPE (evalDate : CDate) (a : AgentFacts) : Verdict Bool :=
  if !a.actsInRomaniaForNonresident then .value false
  else if !(agentLitA evalDate a || a.stockDeliveriesForNonresident) then .value false
  else vbind (agentIndependent a) fun ind => .value (!ind)

/-- Facts for the permanent-establishment test of Art. 8. -/
structure PEFacts where
  evalDate : CDate
  fixedPlace : FixedPlace
  construction : Option ConstructionFacts
  agent : Option AgentFacts
  controlRelationWithResident : Bool   -- Art. 8(7): not by itself a permanent establishment
deriving DecidableEq, Repr

/-- Art. 8: the non-resident has a permanent establishment in Romania. -/
def evalPE (f : PEFacts) : Verdict Bool :=
  vOr (fixedPlacePE f.fixedPlace)
    (vOr (match f.construction with | some c => constructionPE c | none => .value false)
      (match f.agent with | some a => agentPE f.evalDate a | none => .value false))

/-- Art. 8^1(4)(a): register within 30 days of the notice of Romanian residence. -/
def poemRegistrationDue (notified : CDate) : Day := notified.day + 30

/-- Art. 8^1(2)(c): later changes are reported within 45 calendar days. -/
def poemChangeReportDue (changed : CDate) : Day := changed.day + 45

/-- Art. 8^1(1),(3): residence of a foreign legal person managed from Romania. A dual resident under a
    treaty is settled by the treaty, which this lane does not model. -/
def poemResident (treatyDualResident : Bool) (notifiedResident : Option Bool) : Verdict Bool :=
  if treatyDualResident then .blocked (.outOfScope 80101) else need 801 300 notifiedResident

/-- Art. 9(3): which exchange rate converts a foreign-currency amount. -/
inductive ConversionCase where
  | foreignActivityBooks      -- lit. a): average rate for the period
  | other                     -- lit. b): BNR rate of the payment or receipt date, Art. 9(4)
deriving DecidableEq, Repr

/-- Art. 9(1)-(4): convert to lei with the rate the case requires. -/
def toLei (case : ConversionCase) (amount : Rat) (rate : Option Rat) : Verdict Rat :=
  let para := match case with | .foreignActivityBooks => 300 | .other => 400
  vbind (need 900 para rate) fun r =>
    if r ≤ 0 then .blocked (.conflict 900 400) else .value (amount * r)

/-- Art. 10(2): "pe baza cantitatii si a pretului de piata". -/
def inKindValue (quantity : Rat) (marketPrice : Option Rat) : Verdict Rat :=
  vbind (need 1000 200 marketPrice) fun p =>
    if quantity < 0 || p < 0 then .blocked (.conflict 1000 200) else .value (quantity * p)

/-- Art. 12: income items of a non-resident. -/
inductive NonresidentIncome where
  | attributableToRomanianPE                                   -- a)
  | dependentActivityInRomania                                 -- b)
  | dividendFromResident                                       -- c)
  | interest (payerResident romanianPEExpense : Bool)          -- d), e)
  | royalty (payerResident romanianPEExpense : Bool)           -- f), g)
  | romanianImmovableOrNaturalResources                        -- h), i)
  | sharesInResident                                           -- h), i)
  | securitiesOfResidentsByIndividual                          -- i)
  | pension                                                    -- j)
  | servicesInRomania (internationalTransportOrAncillary : Bool) -- k)
  | managementOrConsulting (fromResident romanianPEExpense : Bool) -- l)
  | boardRemuneration (ofResident : Bool)                     -- m)
  | commission (payerResident romanianPEExpense : Bool)        -- n), o)
  | sportOrEntertainmentInRomania                              -- p)
  | prizeAtRomanianContest                                     -- q)
  | gamblingInRomania                                          -- r)
  | liquidationOfResident                                      -- s)
  | fiduciaryTransferToNonresident                             -- s-comma)
  | notListed
deriving DecidableEq, Repr

/-- Art. 12: "in special urmatoarele venituri". The list is not closed: a listed item answers `true`;
    anything else is `.disputed 1201`. -/
def romanianSource : NonresidentIncome → Verdict Bool
  | .interest r pe | .royalty r pe | .commission r pe =>
      if r || pe then .value true else .blocked (.disputed 1201)
  | .servicesInRomania transport => if transport then .blocked (.disputed 1201) else .value true
  | .managementOrConsulting r pe => if r || pe then .value true else .blocked (.disputed 1201)
  | .boardRemuneration r => if r then .value true else .blocked (.disputed 1201)
  | .notListed => .blocked (.disputed 1201)
  | _ => .value true

/-! ## 2. Arts. 13 and 15: who pays, and the non-profit cap -/

/-- Art. 13(1)-(2): kinds of person for the profit tax. -/
inductive EntityKind where
  | romanianLegalPerson                                        -- 13(1)(a)
  | foreignWithRomanianPE                                      -- (b)
  | foreignResidentByManagement                                -- (c)
  | foreignWithArt12hIncome                                    -- (d)
  | europeanEntityRomanianSeat                                 -- (e)
  | thirdStateHybridPE                                         -- (f), hybrid situations only
  | reverseHybridTransparent                                   -- (g), Art. 40^7 situations only
  | stateTreasury                                              -- 13(2)(a)
  | publicInstitution (economicActivity : Bool)                -- (b)
  | romanianAcademyOrItsFoundation (economicActivity : Bool)   -- (c)
  | nationalBank                                               -- (d)
  | guaranteeOrCompensationFund                                -- (e), (f), (g), (g^1)
  | microenterprisePayer                                       -- (h)
  | foundationFromLegacy                                       -- (i)
  | transparentEntityNotReverseHybrid                          -- (j)
  | homeownersAssociation (commonPropertyIncome : Bool)        -- (k)
  | localCultUnit (incomeUsedForListedPurposes : Option Bool)  -- (l)
deriving DecidableEq, Repr

/-- Art. 13: the person pays profit tax on the income in question. -/
def citTaxpayer : EntityKind → Verdict Bool
  | .romanianLegalPerson | .foreignWithRomanianPE | .foreignResidentByManagement
  | .foreignWithArt12hIncome | .europeanEntityRomanianSeat | .thirdStateHybridPE
  | .reverseHybridTransparent => .value true
  | .stateTreasury | .nationalBank | .guaranteeOrCompensationFund | .microenterprisePayer
  | .foundationFromLegacy | .transparentEntityNotReverseHybrid => .value false
  | .publicInstitution econ | .romanianAcademyOrItsFoundation econ => .value econ
  | .homeownersAssociation common => .value common
  | .localCultUnit used => vbind (need 1300 200 used) fun u => .value (!u)

/-- Art. 15(2)-(3): one year of a non-profit, union or employers' organisation, in lei. -/
structure NonprofitYear where
  listedExemptIncome : Rat        -- 15(2) lit. a)-p)
  otherIncome : Rat               -- all other income
  leiPerEur : Option Rat          -- for "echivalentul in lei a 15.000 euro"
deriving DecidableEq, Repr

/-- Art. 15(3): the other income that is also exempt is capped at the lei equivalent of EUR 15,000
    "dar nu mai mult de 10% din veniturile totale neimpozabile prevazute la alin. (2)". -/
def nonprofitCap (n : NonprofitYear) : Verdict Rat :=
  vbind (need 1500 300 n.leiPerEur) fun r =>
    if r ≤ 0 || n.listedExemptIncome < 0 || n.otherIncome < 0 then .blocked (.conflict 1500 300)
    else .value (rmin (15000 * r) (n.listedExemptIncome / 10))

/-- Split other income against the cap: `(exempt, taxable)`. -/
def splitAgainstCap (other cap : Rat) : Rat × Rat := (rmin other cap, other - rmin other cap)

/-- Exempt and taxable parts of the other income: `(exempt, taxable)`. -/
def nonprofitSplit (n : NonprofitYear) : Verdict (Rat × Rat) :=
  vbind (nonprofitCap n) fun cap => .value (splitAgainstCap n.otherIncome cap)

/-- Art. 15(3) last sentence: tax at the Art. 17 rate on "partea din profitul impozabil care corespunde
    veniturilor" that are taxable. The Code does not say how profit is attributed, so the caller supplies it. -/
def nonprofitTax (attributableProfit : Option Rat) : Verdict Rat :=
  vbind (need 1500 300 attributableProfit) fun p => .value (citRate * pos p)

/-- Art. 15(1): cults, private schools, homeowners' associations, the Red Cross. Listed income is
    non-taxable when it is used for the purposes the letter names. -/
def specialBodyIncomeExempt (usedForListedPurposes : Option Bool) : Verdict Bool :=
  need 1500 100 usedForListedPurposes

/-! ## 3. Art. 16: fiscal year and its deadlines -/

/-- Art. 16(5): the modified fiscal year option is communicated "in termen de 15 zile de la data
    inceperii anului fiscal modificat sau de la data inregistrarii". -/
def modifiedFYOptionDue (startOrRegistration : CDate) : Day := startOrRegistration.day + 15

/-- Art. 16(5^1)(a): return to the calendar year. The return for the last modified year is due on
    25 March of the following year. -/
def backToCalendarReturnDue (lastModifiedYearEndYear : Nat) : CDate := ⟨lastModifiedYearEndYear + 1, 3, 25⟩

/-- Art. 16(5^1) second part, lit. a): the change is reported "pana la data de 25 a celei de-a treia luni
    inclusiv, de la data la care s-ar fi inchis anul fiscal modificat". -/
def backToCalendarNoticeDue (wouldHaveClosed : CDate) : CDate :=
  CDate.dayOfMonthAfter wouldHaveClosed.y wouldHaveClosed.m 3 25

/-- Art. 16(5^1) second part, lit. b): a new modified period is reported within 15 days of its start. -/
def newModifiedPeriodNoticeDue (newStart : CDate) : Day := newStart.day + 15

/-- Art. 16(5^2): the return for the period from the modified-year start to 31 December, before the
    micro regime, is due on 25 March of the next year. -/
def preMicroReturnDue (calendarYear : Nat) : CDate := ⟨calendarYear + 1, 3, 25⟩

/-- Art. 16(7): for a modified fiscal year the 5-year limitation starts "cu data de intai a lunii
    urmatoare celei in care se implinesc 6 luni de la incheierea anului fiscal". The six months complete in
    the sixth month after the closing month. Returns the half-open window `[start, start + 5 years)`. -/
def modifiedFYLimitationWindow (fyLastDay : CDate) : Verdict (CDate × CDate) :=
  let start := CDate.dayOfMonthAfter fyLastDay.y fyLastDay.m 7 1
  match start.addYears 5 with
  | some stop => .value (start, stop)
  | none => .blocked (.disputed 160701)

/-- Art. 16(4)(b): on liquidation the taxable period ends when liquidation closes, "dar nu mai tarziu
    de data depunerii situatiilor financiare". -/
def liquidationPeriodEnd (closed filed : CDate) : CDate := if closed.day ≤ filed.day then closed else filed

/-! ## 4. Arts. 19, 20, 20^1: fiscal result and research incentives -/

/-- Art. 19(1): the parts of the fiscal result, in lei. -/
structure FiscalResultParts where
  revenues : Rat
  expenses : Rat
  nonTaxableIncome : Rat
  fiscalDeductions : Rat
  nonDeductibleExpenses : Rat
  similarToIncome : Rat
  similarToExpenses : Rat
  lossesRecovered : Rat
deriving DecidableEq, Repr

/-- Art. 19(1): "diferenta intre veniturile si cheltuielile ... din care se scad veniturile neimpozabile
    si deducerile fiscale si la care se adauga cheltuielile nedeductibile", with similar items and Art. 31
    losses. -/
def fiscalResult (p : FiscalResultParts) : Rat :=
  p.revenues - p.expenses - p.nonTaxableIncome - p.fiscalDeductions + p.nonDeductibleExpenses +
    p.similarToIncome - p.similarToExpenses - p.lossesRecovered

/-- Art. 19(1) last sentence: positive is taxable profit, negative is fiscal loss. -/
inductive FiscalOutcome where
  | taxableProfit (amount : Rat)
  | fiscalLoss (amount : Rat)
  | nil
deriving DecidableEq, Repr

/-- Classify the fiscal result. -/
def fiscalOutcome (p : FiscalResultParts) : FiscalOutcome :=
  let r := fiscalResult p
  if 0 < r then .taxableProfit r else if r < 0 then .fiscalLoss (-r) else .nil

/-- Art. 19(3): the year whose result an accounting error correction changes. Corrections through
    retained earnings change the year of the error (with a corrective return); corrections through
    profit and loss count in the year of the correction. -/
def errorCorrectionYear (throughRetainedEarnings : Bool) (errorYear correctionYear : Nat) : Nat :=
  if throughRetainedEarnings then errorYear else correctionYear

/-- Art. 20(3): research categories. -/
inductive RdCategory where
  | fundamental
  | applied
  | experimentalDevelopment
deriving DecidableEq, Repr

/-- One research project (Art. 20(4): incentives are granted per project). -/
structure RdProject where
  category : RdCategory
  inRomaniaEuOrEea : Bool        -- Art. 20(2)
  eligibleExpenses : Rat
  objectivesAchieved : Bool      -- Art. 20(6): not recalculated if objectives fail
deriving DecidableEq, Repr

/-- Art. 20(2),(3): the project qualifies. -/
def RdProject.qualifies (p : RdProject) : Bool :=
  p.inRomaniaEuOrEea && (p.category == .applied || p.category == .experimentalDevelopment)

/-- Eligible expenses of the qualifying projects. -/
def rdEligible (ps : List RdProject) : Rat :=
  ((ps.filter RdProject.qualifies).map (fun p => pos p.eligibleExpenses)).foldl (· + ·) 0

/-- Art. 20(1)(a): extra deduction "in proportie de 50%". -/
def rdExtraDeduction (ps : List RdProject) : Rat := rdEligible ps / 2

/-- Art. 20^1(2): credit of "10% la valoarea cheltuielilor eligibile". -/
def rdCredit (ps : List RdProject) : Rat := rdEligible ps / 10

/-- Art. 20^1(1): the taxpayer takes the extra deduction or the credit, not both. -/
inductive RdIncentive where
  | extraDeduction
  | taxCredit
deriving DecidableEq, Repr

/-- Art. 20^1(4)(a): amounts taken off the annual profit tax before the credit, in this order. -/
structure TaxReductions where
  annualTax : Rat
  foreignCredit : Rat
  reinvestedProfitExempt : Rat     -- Art. 22
  law566Exempt : Rat               -- Legea 566/2004
  sponsorship : Rat
  otherSpecialLaws : Rat
deriving DecidableEq, Repr

/-- Subtract each reduction in order, never below zero. -/
def subtractInOrder (start : Rat) (xs : List Rat) : Rat :=
  xs.foldl (fun acc x => pos (acc - pos x)) (pos start)

/-- Art. 20^1(4)(a): annual tax after the ordered reductions. -/
def taxBeforeRdCredit (t : TaxReductions) : Rat :=
  subtractInOrder t.annualTax [t.foreignCredit, t.reinvestedProfitExempt, t.law566Exempt, t.sponsorship,
    t.otherSpecialLaws]

/-- Art. 20^1(3)-(5): `(used against tax, difference to offset or refund)`. -/
def rdCreditSplit (credit taxAfter : Rat) : Rat × Rat :=
  let used := rmin (pos credit) (pos taxAfter)
  (used, pos credit - used)

/-- Art. 20^1(5)-(7): the difference is usable in the next 4 fiscal years; the special 4-year limitation
    runs from the first day of the following fiscal year. Returns `[start, start + 4 years)`. -/
def rdCreditWindow (nextFyFirstDay : CDate) : Verdict (CDate × CDate) :=
  match nextFyFirstDay.addYears 4 with
  | some stop => .value (nextFyFirstDay, stop)
  | none => .blocked (.disputed 200107)

/-! ## 5. Arts. 21, 22^1, 23, 24: IFRS items, innovation exemption, exempt income, dividends -/

/-- Art. 21: amounts in retained earnings of an IFRS taxpayer. -/
inductive IfrsRetainedItem where
  | inflationFixedAssetsKept                   -- a) 1.
  | inflationFixedAssetsNotKeptPreviouslyDeducted -- a) 2.(i)
  | inflationFixedAssetsNotKeptLaterDeducted   -- a) 2.(ii)
  | inflationOtherAssets                       -- a) 3.
  | inflationLiabilities                       -- a) 4.
  | reversalOfDeductedExpense                  -- b) 1.
  | incomeNature (exemptUnderArt23Or24 : Bool) -- b) 2.
  | expenseNature (deductibleUnder25Or26 : Option Bool) -- b) 3.
  | reversalOfNonDeductedExpense               -- b) 4.
  | reversalOfNonTaxableIncome                 -- b) 5.
  | reversalOfTaxableIncome                    -- b) 6.
  | reversalOfNonDeductibleProvision           -- c)
  | provisionSetUp                             -- c)
deriving DecidableEq, Repr

/-- Art. 21: fiscal treatment. -/
inductive IfrsTreatment where
  | reserveTaxedOnUse            -- treated as reserve, taxed under Art. 26(5)
  | taxedWithDeduction           -- taxed as the amounts are deducted (depreciation, disposal)
  | similarToIncome
  | similarToExpenses
  | neither
deriving DecidableEq, Repr

/-- Art. 21 lit. a)-c). -/
def ifrsTreatment : IfrsRetainedItem → Verdict IfrsTreatment
  | .inflationFixedAssetsKept => .value .reserveTaxedOnUse
  | .inflationFixedAssetsNotKeptPreviouslyDeducted => .value .reserveTaxedOnUse
  | .inflationFixedAssetsNotKeptLaterDeducted => .value .taxedWithDeduction
  | .inflationOtherAssets | .inflationLiabilities => .value .neither
  | .reversalOfDeductedExpense => .value .similarToIncome
  | .incomeNature exempt => .value (if exempt then .neither else .similarToIncome)
  | .expenseNature ded => vbind (need 2100 0 ded) fun d => .value (if d then .similarToExpenses else .neither)
  | .reversalOfNonDeductedExpense | .reversalOfNonTaxableIncome => .value .neither
  | .reversalOfTaxableIncome => .value .similarToExpenses
  | .reversalOfNonDeductibleProvision | .provisionSetUp => .value .neither

/-- Art. 22^1: exempt "in primii 10 ani de activitate" when the activity is exclusively innovation or
    research and development and state-aid rules are met. A fiscal year that straddles the tenth
    anniversary is `.disputed 2201`: the Code does not say how to split it. -/
def innovationExempt (activityStart fyFirst fyLast : CDate) (exclusive stateAidOk : Option Bool) :
    Verdict Bool :=
  vbind (need 2201 0 exclusive) fun ex =>
    if !ex then .value false
    else vbind (need 2201 0 stateAidOk) fun ok =>
      if !ok then .value false
      else match activityStart.addYears 10 with
        | none => .blocked (.disputed 2301)
        | some tenth =>
            if fyLast.day < tenth.day then .value true
            else if tenth.day ≤ fyFirst.day then .value false
            else .blocked (.disputed 2201)

/-- A participation held without interruption since `acquired`. -/
structure Holding where
  pct : Rat
  acquired : CDate
deriving DecidableEq, Repr

/-- Art. 23: the 10% for one uninterrupted year test at `ref`. -/
def holdingTest (h : Holding) (ref : CDate) : Verdict Bool :=
  if h.pct < 10 then .value false else heldOneYear h.acquired ref

/-- Art. 23: income items claimed as non-taxable. -/
inductive Art23Item where
  | dividendFromRomanian                                            -- a)
  | dividendFromThirdState (payerPaysProfitTax treaty : Bool) (h : Holding) (registered : CDate) -- b)
  | bonusShares                                                     -- c)
  | reversalOfNonDeducted                                           -- d)
  | deferredTaxIncomeIfrs                                           -- e)
  | fairValueInvestmentProperty                                     -- f)
  | revaluationOffsettingDecrease                                   -- g)
  | treatyExemptIncome                                              -- h)
  | shareDisposal (issuerRomanianOrTreaty : Bool) (h : Holding) (eventDate : CDate)
      (romanianSharesOfNonTreatyResident : Bool)                    -- i)
  | liquidationProceeds (issuerRomanianOrTreaty : Bool) (h : Holding) (liquidationStart : CDate) -- j)
  | wasteManagementFunding                                          -- k)
  | compensationTitles                                              -- l)
  | echrCompensation                                                -- m)
  | foreignPEIncome (treatyExemptionMethod : Bool)                  -- n)
  | capitalReduction                                                -- o)
  | developmentBankReversal                                         -- p)
  | rdCreditDifference                                              -- r)
  | taxAuthorityBonus                                               -- s)
deriving DecidableEq, Repr

/-- Art. 23: the item is non-taxable. -/
def art23NonTaxable : Art23Item → Verdict Bool
  | .dividendFromThirdState paysTax treaty h reg =>
      if !paysTax || !treaty then .value false else holdingTest h reg
  | .shareDisposal issuerOk h ev nonTreatySeller =>
      if !issuerOk || nonTreatySeller then .value false else holdingTest h ev
  | .liquidationProceeds issuerOk h start => if !issuerOk then .value false else holdingTest h start
  | .foreignPEIncome exemption => .value exemption
  | _ => .value true

/-- Art. 24(1),(3)-(6): parent-subsidiary facts. -/
structure ParentSubsidiary where
  recipientQualifies : Option Bool       -- 24(1)(a) pts. 1-2 or (b) pts. 1-3
  subsidiaryQualifies : Option Bool      -- 24(5)(b): annex 1 form, EU resident, annex 2 tax
  holding : Holding
  registered : CDate                     -- date the dividend income is recorded
  liquidationDistribution : Bool         -- 24(3)
  deductibleAtSubsidiary : Bool          -- 24(4)
  nonGenuineArrangement : Option Bool    -- 24(6)
deriving DecidableEq, Repr

/-- Art. 24 outcome. -/
inductive DividendRelief where
  | exempt
  | taxedThenExemptInYear (year : Nat)   -- 24(2): taxed now, recomputed in the year the year is met
  | taxable
deriving DecidableEq, Repr

/-- Art. 24(1)-(6). -/
def parentSubsidiaryRelief (f : ParentSubsidiary) : Verdict DividendRelief :=
  if f.liquidationDistribution || f.deductibleAtSubsidiary then .value .taxable
  else
    vbind (need 2400 100 f.recipientQualifies) fun r =>
    vbind (need 2400 500 f.subsidiaryQualifies) fun s =>
    vbind (need 2400 600 f.nonGenuineArrangement) fun bad =>
      if !r || !s || bad || f.holding.pct < 10 then .value .taxable
      else match f.holding.acquired.addYears 1 with
        | none => .blocked (.disputed 2301)
        | some anniv =>
            if anniv.day ≤ f.registered.day then .value .exempt
            else .value (.taxedThenExemptInYear anniv.y)

/-! ## 6. Arts. 29, 30, 31, 34, 40, 44: leasing, fiducie, losses, associations -/

/-- Art. 29(1): leasing type. -/
inductive LeaseKind where
  | financial
  | operational
deriving DecidableEq, Repr

/-- Art. 29(1)-(3): who is owner for tax and depreciates; `true` means the user. -/
def lesseeIsTaxOwner : LeaseKind → Bool
  | .financial => true
  | .operational => false

/-- Art. 29(4): period over which an IFRS lessee deducts right-of-use depreciation. -/
inductive RouPeriod where
  | assetUsefulLife   -- duration under Art. 28
  | leaseTerm
deriving DecidableEq, Repr

/-- Art. 29(4)(a),(b). `art28_4NotC` is an underlying asset of Art. 28(4) other than lit. c). -/
def rouDeductionPeriod (transfersOwnershipOrPurchaseOption amortizedOverLeaseTerm art28_4NotC : Bool) :
    RouPeriod :=
  if transfersOwnershipOrPurchaseOption then .assetUsefulLife
  else if art28_4NotC then .leaseTerm
  else if amortizedOverLeaseTerm then .leaseTerm
  else .assetUsefulLife

/-- Art. 30: treatment of a fiducie transfer. -/
inductive FiducieTreatment where
  | notTaxableCarryOverValues        -- 30(1): settlor is also beneficiary
  | transferExpensesNonDeductible    -- 30(2): beneficiary is the fiduciary or a third person
deriving DecidableEq, Repr

/-- Art. 30(1),(2). -/
def fiducieTreatment (settlorIsBeneficiary : Bool) : FiducieTreatment :=
  if settlorIsBeneficiary then .notTaxableCarryOverValues else .transferExpensesNonDeductible

/-- One year's unrecovered fiscal loss. -/
structure LossVintage where
  year : Nat
  amount : Rat
deriving DecidableEq, Repr

/-- Art. 31(1),(7): a loss of year `v.year` may be recovered in year `y`. From 2024 losses: the next 5
    consecutive years. Earlier losses: from 2024, within the 7 consecutive years after the loss. -/
def lossUsable (v : LossVintage) (y : Nat) : Bool :=
  if 2024 ≤ v.year then decide (v.year < y ∧ y ≤ v.year + 5)
  else decide (2024 ≤ y ∧ v.year < y ∧ y ≤ v.year + 7)

/-- Art. 31(1): recovery "in ordinea inregistrarii acestora" out of `room`. -/
def recoverFifo (y : Nat) : Rat → List LossVintage → Rat × List LossVintage
  | _, [] => (0, [])
  | room, v :: vs =>
      if lossUsable v y then
        let take := rmin room (pos v.amount)
        let rest := recoverFifo y (room - take) vs
        (take + rest.1, ⟨v.year, v.amount - take⟩ :: rest.2)
      else
        let rest := recoverFifo y room vs
        (rest.1, v :: rest.2)

/-- Vintages are listed oldest first. -/
def yearsAscending : List LossVintage → Bool
  | a :: b :: rest => decide (a.year ≤ b.year) && yearsAscending (b :: rest)
  | _ => true

/-- Art. 31(1),(7),(8): "in limita a 70%" of the taxable profit, the two regimes added together. -/
def lossRecovery (y : Nat) (taxableProfit : Rat) (vs : List LossVintage) : Verdict (Rat × List LossVintage) :=
  if !yearsAscending vs then .blocked (.conflict 3100 100)
  else .value (recoverFifo y (7 / 10 * pos taxableProfit) vs)

/-- Art. 34(1),(2): income or expense of an association split by the contract shares. -/
def associationAllocation (total : Rat) (shares : List Rat) : List Rat := shares.map (· * total)

/-- Art. 40: where the foreign permanent establishment is. -/
structure PEState where
  euMember : Bool
  eftaMember : Bool
  treaty : Bool
deriving DecidableEq, Repr

/-- Art. 40: losses are ring-fenced for a state outside the EU and EFTA, or without a treaty. -/
def lossRingFenced (s : PEState) : Bool := !(s.euMember || s.eftaMember) || !s.treaty

/-- Art. 40: the ring-fenced loss is deducted only from that establishment's income, per source,
    within the next 5 fiscal years. Returns `(deducted, left)`. -/
def ringFencedRecovery (y : Nat) (sourceIncome : Rat) (vs : List LossVintage) : Rat × List LossVintage :=
  recoverFifo y (pos sourceIncome) (vs.filter (fun v => decide (v.year < y ∧ y ≤ v.year + 5)))

/-- Art. 44: net loss of an exemption period = total losses minus total profit of that period. -/
def exemptPeriodNetLoss (losses profits : List Rat) : Rat :=
  pos (losses.foldl (· + ·) 0 - profits.foldl (· + ·) 0)

/-! ## 7. Arts. 40^6, 40^7, 40^8: hybrid mismatches -/

/-- Art. 40^6(1)(a)-(c): deduction refused for a double deduction. `secondary` is lit. b) (the
    Romanian hybrid or establishment loses it when the investor's jurisdiction deducts). Any
    deduction may first be set against dual-inclusion income (lit. c). -/
def doubleDeductionDenied (duplicated otherJurisdictionDeducts : Bool) (amount dualInclusion : Rat) : Rat :=
  if duplicated && otherJurisdictionDeducts then pos (amount - pos dualInclusion) else 0

/-- Art. 40^6(2),(4),(5): deduction without inclusion. -/
inductive DniRole where
  | payer
  | payee (originDeducted : Bool)
deriving DecidableEq, Repr

/-- Art. 40^6(2)-(5): amount refused (payer) or included (payee). `excludedPayeeType`: one of the
    Art. 40^1 pct. 11 lit. a) (ii), (iii), (iv), (vi) mismatches, outside lit. b) by alin. (4)(a).
    `bankLossAbsorbing`: alin. (4)(b), which applies only until 2022-12-31 (alin. (5)). -/
def dniAdjustment (role : DniRole) (amount : Rat) (excludedPayeeType bankLossAbsorbing : Bool)
    (paymentDate : CDate) : Rat :=
  let bankExcluded := bankLossAbsorbing && decide (paymentDate.day ≤ ymd 2022 12 31)
  if bankExcluded then 0
  else match role with
    | .payer => pos amount
    | .payee originDeducted => if originDeducted && !excludedPayeeType then pos amount else 0

/-- Art. 40^6(7): a withholding relief of a hybrid transfer is limited "proportional cu veniturile nete
    impozabile legate de o astfel de plata". -/
def hybridTransferRelief (relief netTaxable payment : Rat) : Verdict Rat :=
  if payment ≤ 0 then .blocked (.conflict 4006 700)
  else .value (pos relief * rmin 1 (pos netTaxable / payment))

/-- Art. 40^7(1),(2): a Romanian hybrid entity becomes resident and taxable. -/
def reverseHybridTaxable (associatedNonresidentPct : Rat) (theirJurisdictionTreatsAsTaxpayer
    incomeTaxedElsewhere collectiveInvestmentVehicle : Bool) : Bool :=
  !collectiveInvestmentVehicle && decide (50 ≤ associatedNonresidentPct) &&
    theirJurisdictionTreatsAsTaxpayer && !incomeTaxedElsewhere

/-- Art. 40^8: a dual-resident taxpayer loses the deduction. -/
def dualResidentDeductionDenied (deductibleInBoth otherOffsetsNonDualIncome otherIsMemberTreatyNotRomanian :
    Bool) : Bool :=
  otherIsMemberTreatyNotRomanian || (deductibleInBoth && otherOffsetsNonDualIncome)

/-! ## 8. Arts. 41, 42: declaring and paying profit tax -/

/-- Art. 41(4),(5): payer classes with their own system. -/
inductive CitPayerClass where
  | ordinary
  | creditInstitution          -- 41(4)
  | art15Body                  -- 41(5)(a)
  | agricultureMajority        -- 41(5)(b)
  | art13_1d                   -- 41(5)(c)
deriving DecidableEq, Repr

/-- Art. 41(6),(11): facts about the previous year. -/
structure PriorYear where
  newlyIncorporated : Bool        -- (6)(a), not through a reorganisation
  lossOrNoAnnualTax : Bool        -- (6)(b)
  noTaxBecauseExempt : Bool       -- (11): the exemption case excepted from (6)(b)
  inactive : Bool                 -- (6)(c)
  microPayer : Bool               -- (6)(d)
deriving DecidableEq, Repr

/-- Art. 41(2),(3): the annual option. -/
structure AnnualOption where
  opted : Bool
  secondMandatoryYear : Bool      -- (3): the option binds for 2 consecutive years
deriving DecidableEq, Repr

/-- Art. 41: declaration and payment system. -/
inductive CitSystem where
  | quarterly            -- (1)
  | annualPrepayments    -- (2), (4)
  | annualNoPrepayments  -- (5)(a),(b)
deriving DecidableEq, Repr

/-- Art. 41(1)-(6),(10). -/
def citSystem (cls : CitPayerClass) (opt : AnnualOption) (p : PriorYear) : CitSystem :=
  match cls with
  | .creditInstitution => .annualPrepayments
  | .art15Body | .agricultureMajority => .annualNoPrepayments
  | .art13_1d => .quarterly
  | .ordinary =>
      if !opt.opted then .quarterly
      else if opt.secondMandatoryYear && p.lossOrNoAnnualTax then .annualPrepayments
      else if p.newlyIncorporated || (p.lossOrNoAnnualTax && !p.noTaxBecauseExempt) || p.inactive ||
          p.microPayer then .quarterly
      else .annualPrepayments

/-- Art. 41(3): the option or exit is reported by 31 January (calendar year) or within 30 days of the
    start of a modified fiscal year. -/
def systemChangeNoticeDue (fyFirst : CDate) (modified : Bool) : Day :=
  if modified then fyFirst.day + 30 else ymd (fyFirst.y : Int) 1 31

/-- Facts for one quarterly prepayment. -/
structure PrepaymentFacts where
  cls : CitPayerClass
  option : AnnualOption
  prior : PriorYear
  quarter : Nat                       -- 1..4 of the fiscal year
  priorYearTax : Option Rat           -- (8),(9),(11): annual tax of last year, incl. exempt tax
  cpiIndex : Option Rat               -- (8),(20): factor, e.g. 1.054
  periodAccountingProfit : Option Rat -- (7),(10),(10^1)
deriving DecidableEq, Repr

/-- Art. 41(7),(8),(10),(10^1): the prepayment for one quarter. -/
def prepayment (f : PrepaymentFacts) : Verdict Rat :=
  if citSystem f.cls f.option f.prior != .annualPrepayments then .blocked (.outOfScope 4102)
  else if f.quarter == 0 || 4 < f.quarter then .blocked (.conflict 4100 800)
  else
    let profitBased :=
      (f.cls == .creditInstitution &&
        (f.prior.newlyIncorporated || f.prior.lossOrNoAnnualTax || f.prior.microPayer)) ||
      (f.cls == .ordinary && f.option.secondMandatoryYear && f.prior.lossOrNoAnnualTax)
    if f.quarter == 1 then
      vbind (need 4100 1001 f.periodAccountingProfit) fun p => .value (citRate * pos p)
    else if profitBased then
      if f.quarter == 4 then .value 0
      else vbind (need 4100 (if f.cls == .creditInstitution then 700 else 1000) f.periodAccountingProfit)
        fun p => .value (citRate * pos p)
    else
      vbind (need 4100 800 f.priorYearTax) fun t =>
      vbind (need 4100 2000 f.cpiIndex) fun c =>
        if c ≤ 0 then .blocked (.conflict 4100 2000) else .value (pos t / 4 * c)

/-- Art. 41(1),(7),(8): due date of the payment for quarter `q` of a fiscal year that starts on
    `fyFirst`: the 25th of the month after the quarter; the fourth prepayment on the 25th of the last
    month. In the quarterly system the fourth quarter has no separate date: it is settled with the
    annual return (Art. 41(1), Art. 42), so the answer is `none`. -/
def quarterDue (fyFirst : CDate) (q : Nat) (prepaymentSystem : Bool) : Option CDate :=
  if q == 0 || 4 < q then none
  else if q == 4 then
    if prepaymentSystem then some (CDate.dayOfMonthAfter fyFirst.y fyFirst.m 11 25) else none
  else some (CDate.dayOfMonthAfter fyFirst.y fyFirst.m (3 * q) 25)

/-- Art. 41(16),(17): how the taxpayer's year ends. -/
inductive YearEnding where
  | continuing
  | liquidation (financialStatementsFiled : CDate)    -- 41(16)
  | dissolutionWithoutLiquidation (periodEnd : CDate) -- 41(17)
deriving DecidableEq, Repr

/-- Art. 42(1),(2) with Art. 45(21^4): the annual return is due on 25 June of the next year, or on the
    25th of the sixth month after a modified year closes; the same formula covers both. -/
def annualReturnDue (fyFirst fyLast : CDate) (ending : YearEnding) : Verdict CDate :=
  match ending with
  | .liquidation filed => .value filed
  | .dissolutionWithoutLiquidation stop => .value stop
  | .continuing =>
      if fyFirst.y < 2026 then .blocked (.outOfScope 4521)
      else .value (CDate.dayOfMonthAfter fyLast.y fyLast.m 6 25)

/-- Art. 42(4^1): tax redirected above what the rectified tax allows is owed back. -/
def redirectedExcess (redirected allowedAfterRectification : Rat) : Rat :=
  pos (redirected - pos allowedAfterRectification)

/-! ## 9. Art. 43: tax on dividends paid to Romanian legal persons -/

/-- Art. 43(4): the legal forms listed in lit. a)(ii) and b)(i). -/
structure DividendParty where
  listedForm : Bool
  paysProfitTaxNoOption : Bool
deriving DecidableEq, Repr

/-- Facts of one dividend distribution. -/
structure DividendDistribution where
  gross : Rat
  approved : CDate
  paid : Option CDate                  -- `none`: not paid by the end of the approval year
  approvalFyLastDay : CDate            -- last day of the fiscal year of approval
  modifiedFY : Bool
  recipient : DividendParty
  payer : DividendParty
  recipientHolding : Holding
  recipientIsPensionFund : Bool        -- 43(5)
deriving DecidableEq, Repr

/-- Art. 43 result. -/
inductive DividendWht where
  | exempt
  | due (tax : Rat) (deadline : CDate)
deriving DecidableEq, Repr

/-- Art. 43(4): exemption test at `ref`. A pension fund is not a legal person paying profit tax. -/
def dividendExemptAt (f : DividendDistribution) (ref : CDate) : Verdict Bool :=
  if f.recipientIsPensionFund then .value false
  else if !(f.recipient.listedForm && f.recipient.paysProfitTaxNoOption && f.payer.listedForm &&
      f.payer.paysProfitTaxNoOption) then .value false
  else holdingTest f.recipientHolding ref

/-- Art. 43(2),(3),(4),(5). Paid dividends: tax by the 25th of the next month unless exempt at the
    payment date. Unpaid at the end of the approval year: tax by 25 January (or the 25th of the first month of
    the next modified year); when the exemption holds on that last day, alin. (3) does not apply and the answer
    waits for the payment date. -/
def dividendWht (f : DividendDistribution) : Verdict DividendWht :=
  if f.approved.day < ymd 2026 1 1 then .blocked (.outOfScope 4302)
  else if f.gross < 0 then .blocked (.conflict 4300 200)
  else
    let tax := citRate * f.gross
    match f.paid with
    | some p =>
        if p.day < f.approved.day then .blocked (.conflict 4300 200)
        else vbind (dividendExemptAt f p) fun ex =>
          if ex then .value .exempt else .value (.due tax (CDate.dayOfMonthAfter p.y p.m 1 25))
    | none =>
        vbind (dividendExemptAt f f.approvalFyLastDay) fun ex =>
          if ex then .blocked (.missing [.historicalText 4300 200])
          else
            let deadline := CDate.dayOfMonthAfter f.approvalFyLastDay.y f.approvalFyLastDay.m 1 25
            .value (.due tax deadline)

/-! ## 10. Arts. 45, 46, 55, 56: transitional rules and the micro regime's deadlines -/

/-- Art. 45(1): an instalment contract elected by 2005-04-30; expense follows each instalment
    "proportional cu valoarea ratei inregistrate in valoarea totala a contractului". -/
def instalmentExpense (totalExpense instalment contractTotal : Rat) : Verdict Rat :=
  if contractTotal ≤ 0 then .blocked (.conflict 4500 100)
  else .value (totalExpense * instalment / contractTotal)

/-- Art. 45(8): the first-quarter rule for OUG 153/2020 taxpayers runs for the fiscal years starting
    in 2022 through 2026. -/
def oug153FirstQuarterRule (fyStartYear : Nat) : Bool := decide (2022 ≤ fyStartYear ∧ fyStartYear ≤ 2026)

/-- Art. 45(21^1): retention period of assets deducted from the minimum turnover tax, in months:
    half the economic life, "dar nu mai mult de 5 ani". -/
def imcaRetentionMonths (economicLifeMonths : Nat) : Rat := rmin ((economicLifeMonths : Rat) / 2) 60

/-- Art. 45(21^3): fixed assets with entry value "cuprinsa intre 2.500 lei si 5.000 lei" held at
    2025-12-31: remaining value is recovered over the remaining normal life. Returns the monthly amount. -/
def lowValueAssetMonthly (entryValue remaining : Rat) (remainingMonths : Nat) : Verdict Rat :=
  if entryValue < 2500 || 5000 < entryValue then .blocked (.outOfScope 452103)
  else if remainingMonths == 0 then .blocked (.conflict 4500 2103)
  else .value (pos remaining / remainingMonths)

/-- Art. 46: the debit balance from the 2012 move to IFRS becomes similar expenses "in transe egale,
    pe o perioada de 3 ani". -/
def creditInstitutionTranches (debitBalance : Rat) : List Rat :=
  let t := pos debitBalance / 3
  [t, t, t]

/-- Art. 55(2): the micro regime is communicated by 31 March of the year it applies. -/
def microEntryNoticeDue (year : Nat) : CDate := ⟨year, 3, 31⟩

/-- Art. 55(3),(5): exit is communicated by 31 March of the following fiscal year. -/
def microExitNoticeDue (exitYear : Nat) : CDate := ⟨exitYear + 1, 3, 31⟩

/-- Art. 56(1),(2): micro tax for quarter `q` of `year` is paid and declared by the 25th of the next
    month; Art. 56(3),(4) override it on liquidation or dissolution. -/
def microTaxDue (year q : Nat) (ending : YearEnding) : CDate :=
  match ending with
  | .liquidation filed => filed
  | .dissolutionWithoutLiquidation stop => stop
  | .continuing => CDate.dayOfMonthAfter year 1 (3 * q) 25

/-! ## 11. The 3% compliance bonus (OUG 8/2026 Art. 7; OMF 987/2026; OMF 540/2025; OMF 5/2026) -/

/-- Which annual taxes the bonus is computed on (OUG 8/2026 Art. 7(1),(4)). -/
inductive BonusPayer where
  | profitTax (annualTax redirected : Rat)                         -- 7(1), 7(4)(a), 7(9)
  | micro (quarterly : List Rat)                                   -- 7(4)(b)
  | microThenProfitTax (quarterly : List Rat) (annualTax redirected : Rat) -- 7(4)(c)
deriving DecidableEq, Repr

/-- OUG 8/2026 Art. 7(4): the base. Redirected amounts "nu sunt luate in calcul". -/
def bonusBase : BonusPayer → Rat
  | .profitTax t r => pos (t - pos r)
  | .micro qs => pos (qs.foldl (· + ·) 0)
  | .microThenProfitTax qs t r => pos (qs.foldl (· + ·) 0) + pos (t - pos r)

/-- Conditions of OUG 8/2026 Art. 7(3). -/
structure BonusConditions where
  allReturnsFiled : Option Bool        -- lit. a)
  paidInFullOnTime : Option Bool       -- lit. b)
  noOtherArrearsAtDeadline : Option Bool -- lit. c)
deriving DecidableEq, Repr

/-- The bonus for a fiscal year that starts in `fyStartYear`.
    - 2025: OUG 8/2026 Art. 7, 3% when all three conditions hold;
    - 2024: OMF 540/2025 sets 3% under OUG 107/2024 Art. XVII, whose conditions are not in the corpus, so
      the caller states whether they hold;
    - other years: no bonus act is in the corpus. -/
def bonus (fyStartYear : Nat) (payer : BonusPayer) (c : BonusConditions)
    (fy2024ConditionsMet : Option Bool) : Verdict Rat :=
  if fyStartYear == 2025 then
    vbind (needAct 82026 c.allReturnsFiled) fun a =>
    vbind (needAct 82026 c.paidInFullOnTime) fun b =>
    vbind (needAct 82026 c.noOtherArrearsAtDeadline) fun d =>
      .value (if a && b && d then 3 / 100 * bonusBase payer else 0)
  else if fyStartYear == 2024 then
    vbind (needAct 1072024 fy2024ConditionsMet) fun ok =>
      .value (if ok then 3 / 100 * bonusBase payer else 0)
  else .blocked (.outOfScope 70001)

/-- OUG 8/2026 Art. 7(6): the bonus after a corrective return or tax decision for 2025.
    Lower tax: the bonus is recomputed on it. No tax at all, or an increase above 3%: annulled. -/
def revisedBonus2025 (initialBase revisedBase grantedBonus : Rat) : Rat :=
  if revisedBase ≤ 0 then 0
  else if revisedBase < initialBase then 3 / 100 * revisedBase
  else if initialBase * (103 / 100) < revisedBase then 0
  else grantedBonus

/-- OMF 5/2026 (pct. 8^1 of the OMF 540/2025 procedure) for 2024: a decision lowering the tax recomputes
    the bonus; a decision raising it annuls the bonus when the conditions are no longer met. -/
def revisedBonus2024 (initialBase revisedBase grantedBonus : Rat) (conditionsStillMet : Option Bool) :
    Verdict Rat :=
  if revisedBase < initialBase then .value (3 / 100 * pos revisedBase)
  else if revisedBase == initialBase then .value grantedBonus
  else vbind (needAct 52026 conditionsStillMet) fun ok => .value (if ok then grantedBonus else 0)

/-- OUG 8/2026 Art. 7(7),(8): the bonus is not refunded but offset under CPF Art. 167; only an amount
    whose refund right would otherwise lapse under CPF Art. 219 is refunded under Art. 168. -/
inductive BonusSettlement where
  | offsetAgainstLiabilities
  | refund
deriving DecidableEq, Repr

/-- OUG 8/2026 Art. 7(7),(8). -/
def bonusSettlement (refundRightLapsingUnoffset : Bool) : BonusSettlement :=
  if refundRightLapsingUnoffset then .refund else .offsetAgainstLiabilities

/-! ## 12. Pinned citations -/

/-- Pinned digests of the Titlul I nodes (`T01.tree`). -/
def t01Cites : List Cite := [
  ⟨800, 100, 0x483469b6b742ff9abf8a5e5bf0a930bca0913e064e3e43c8af03ab15a5e98201⟩, -- Art. 8(1)
  ⟨800, 200, 0xede271c06fedb1cee635c209e9aceff55fd412bc4523d70e5914634642fbf0f9⟩, -- Art. 8(2)
  ⟨800, 300, 0x5ea554361a86ab9804702e7f40da7c4993203f4def13f23c84ad52509513fa3f⟩, -- Art. 8(3)
  ⟨800, 400, 0xa0d6a8c92760dac7d45276a23156ee996b29bd8e19eb84af31f7f0d0a1306cca⟩, -- Art. 8(4)
  ⟨800, 500, 0x16efb80bbbab73563eee150665a6ff5a3387a35d70d89291685599c2d1d66a55⟩, -- Art. 8(5)
  ⟨800, 600, 0xc1322fbc0ee7a578d443223b7485b018ba3529daa24b8b2823330ad959b9ac3a⟩, -- Art. 8(6)
  ⟨800, 700, 0x0e262d4065e88a75d3a54e8e909a4d631de68e3088d5acabf533d87bd5e8ad18⟩, -- Art. 8(7)
  ⟨800, 800, 0xa641c8d2dc3f528beb9a4c627155115c326c0d2e237ebd7bddb5404850f2ca35⟩, -- Art. 8(8)
  ⟨800, 900, 0xacd50c9b8ade21f444d5456458d7b48b706be830cba2618ea342acfb301d98f3⟩, -- Art. 8(9)
  ⟨801, 100, 0xc3fe275aa802c2bce6481ae284a3819dd91f989054fe79dd28eb3953daa00e0e⟩, -- Art. 8^1(1)
  ⟨801, 200, 0x2cf475626d1792df35af87ddd51a15951d7e3353a3d3c42b3d47d7a3b73bb3c1⟩, -- Art. 8^1(2)
  ⟨801, 300, 0x66ac5228ebc2ecfe3f09b88112635ac1f7e69b417d0c0d5078d3e63fd3e41245⟩, -- Art. 8^1(3)
  ⟨801, 400, 0x2ec07a6d88f0f846438b51ca859bfafecd65b0c44706bdff286c18c0de7ef993⟩, -- Art. 8^1(4)
  ⟨801, 500, 0xf5f563e030597b14fc9b97ab446b377de5cb1f562025140277e2b87d332b383a⟩, -- Art. 8^1(5)
  ⟨801, 600, 0x5e6098b3c14ceedd271c47c8c93caf9d6950fe0023aecbebbe7a798b087466e7⟩, -- Art. 8^1(6)
  ⟨801, 700, 0x7c331402fbc4cde512bd1ae29d8fed63bfaf1b76d570cfa7e53b5f3970e9b278⟩, -- Art. 8^1(7)
  ⟨900, 100, 0x1d3e444733655192e685890c2c2624225075f96dba161df663fa6eb263932d79⟩, -- Art. 9(1)
  ⟨900, 200, 0x845f91eb76e1da5d700262d7edfca5c79679250d4440f59e3f4784f248da3fbd⟩, -- Art. 9(2)
  ⟨900, 300, 0x59f71bff25d19992ce6d8c09541d0f529921cee76a544dd1fe16aba6966e776d⟩, -- Art. 9(3)
  ⟨900, 400, 0xa2505d0eddd5f9bf8f8d69b1779e10d0e1b5d84ed6b303a4273025895cc2d53a⟩, -- Art. 9(4)
  ⟨1000, 100, 0xbbbc81b7e7f0908c9131f9167e2176783964c4cf3156f82fe2f14c3b30526f55⟩, -- Art. 10(1)
  ⟨1000, 200, 0x42ff05607c0c5626c311d191ebd673f5d8dc13e6956609eabd0bddc0d5a04333⟩, -- Art. 10(2)
  ⟨1200, 0, 0xe69c3416e9805e1aa0b171c3a8a7dc2ca2f5ee484f306df3df2d6bb8fc19b41d⟩ -- Art. 12
]

/-- Pinned digests of the Titlul II nodes (`T02.tree`), Art. 45(24) excluded: it is "Eliminat" and absent
    from the corpus. -/
def t02Cites : List Cite := [
  ⟨1300, 100, 0xc6ebddd618395e931f11b7dfe807630576fbb98ee6f11098a50be30a1b4d2475⟩, -- Art. 13(1)
  ⟨1300, 200, 0x7433f308c2424ebe0290debb5e4e483dea11866069432d58401f973967abeb63⟩, -- Art. 13(2)
  ⟨1500, 100, 0x21f1e0dd238efd626e821a981345f161960d9c3d534d23979828b2b75bc6267e⟩, -- Art. 15(1)
  ⟨1500, 200, 0x169cd67b2292d532632e45e0334d02b6024b67c3a913c126736aa4fefb6bfd14⟩, -- Art. 15(2)
  ⟨1500, 300, 0x8b31e2bbadbb471bdbf4d533038ee3f39a37a0299f3e1e48bef56d62a8f1abee⟩, -- Art. 15(3)
  ⟨1500, 400, 0x133f230b0cdf96c2361a4cd7d61ad8eb2f733964d56314fd377cd09525325788⟩, -- Art. 15(4)
  ⟨1500, 500, 0x32b066e091e29847a4e24eb12eb3e67b2e30e1b7b20f590fbae13a66e76a3917⟩, -- Art. 15(5)
  ⟨1600, 100, 0xc935edb40d003e920a36eb45d5116ce5b698ad2347adb1624c528daec2157bed⟩, -- Art. 16(1)
  ⟨1600, 200, 0x3feb9b0db86b11fc8ebc5ff92c283e546c0f769ca0d7fb3797237282a530b241⟩, -- Art. 16(2)
  ⟨1600, 300, 0x324cc2432de62add43d2fe1cfbbfe1051b332bbbef787d02e4f5c0f76ede6f91⟩, -- Art. 16(3)
  ⟨1600, 400, 0x96af8a3d91e88677c6285430dbd6787fb97a46ac0aa7342eca5b9a82acf58e30⟩, -- Art. 16(4)
  ⟨1600, 500, 0xde0a9b0f2677036cc4b20e7f5590dfd82a7afa90f468d63dca2566e120ddb6e2⟩, -- Art. 16(5)
  ⟨1600, 501, 0x0951951374b90d4da1bdcc1e8ab7a4c2cddc06e0f7650aeb16e8433419df8885⟩, -- Art. 16(5^1)
  ⟨1600, 502, 0x929908b3000005ea9792b3bf4699e89d683f2d6458f61b887f89104fa5a900ea⟩, -- Art. 16(5^2)
  ⟨1600, 600, 0x2e8f0caf3886f80fe0d122c339f94300c4eb5708e9f7c4e2f622353593a5e121⟩, -- Art. 16(6)
  ⟨1600, 700, 0x2f1bf1999aa0ee38bccc351db198f718235f553a071e89a27ea716c4f6eb7600⟩, -- Art. 16(7)
  ⟨1700, 0, 0x3b5bcc9aa6e464d3cb84c2c77c7f53031c5af0dd4d9d8f75d9287c0012effe2b⟩, -- Art. 17
  ⟨1900, 100, 0x7ab98f8d3d96ea9c681521a195bf4c365e93228d8c07215735cee88123c0911a⟩, -- Art. 19(1)
  ⟨1900, 200, 0xc03e225a1ce6cdf36b1084bf373cca095b15312859ccaa300ccdcfc62772534a⟩, -- Art. 19(2)
  ⟨1900, 300, 0x960fc8c229ea0211c596c57ee6abc19f38c522fb7bb773814f8b8bcefec05640⟩, -- Art. 19(3)
  ⟨1900, 400, 0x9fef0605d1bf7182f959d587ddcd86a6d0d53cb7ab32e7f2243f3b72d1aeaf08⟩, -- Art. 19(4)
  ⟨1900, 500, 0x9996b7f1f3654fec866d5b0aae7c888dee38bfc2328d389fb1dfb755f7d1bff8⟩, -- Art. 19(5)
  ⟨1900, 600, 0xb72dafcae8025f2c8554369385dfa0de6fe4a730c78545a9cb11ed34a5905f71⟩, -- Art. 19(6)
  ⟨1900, 700, 0x7399f9482187c6593ea87f7fe5f910cace8d9da1c1206dc3016749ea52bb661a⟩, -- Art. 19(7)
  ⟨1900, 800, 0x40fd61738ea1ffc891e350b11b2fd6399a71fb8acb8c356c63e90b0a58dfe6af⟩, -- Art. 19(8)
  ⟨2000, 100, 0x803967c695b10a32ab048a18b9c7a8f9c1ecd8898a461c8c9ec8a7db366d03c2⟩, -- Art. 20(1)
  ⟨2000, 200, 0xa845f6f6e250392247ac21c4a0b67d0d3085195502879acc0c4b15e5934cabcf⟩, -- Art. 20(2)
  ⟨2000, 300, 0x028c43506e5d8e87a799d7cc92b49a037b880dfd05867c97a896eea8c38e9d90⟩, -- Art. 20(3)
  ⟨2000, 400, 0x0cc0151cc6647ff50676e46655f65d395aa24b5436269763d609264926c4c8c7⟩, -- Art. 20(4)
  ⟨2000, 500, 0x9fe87222c402b8e0ff40fc68aec66a0f6bc0372a48631724776ed4cca775bebd⟩, -- Art. 20(5)
  ⟨2000, 600, 0xcbdde308178457bad5da2345bc8845eead72b44d930a75508afba66719aba74f⟩, -- Art. 20(6)
  ⟨2001, 100, 0x8224b3bf9dcdb97fc7b26fc942dc8900b9fa220b73ccc20434c1e35bfce512c9⟩, -- Art. 20^1(1)
  ⟨2001, 200, 0x197488e8ab6f99c609b5e79bab20fb53f0d8dfa1d11cf42c80e6c56763795fe5⟩, -- Art. 20^1(2)
  ⟨2001, 300, 0x4022af505468e5a1b17f2801d0b330eb30e2fb2619c4998e844ce63d5f8b5d16⟩, -- Art. 20^1(3)
  ⟨2001, 400, 0x2392e456accebec23b292795090949bc45b0153fdaab1e5af84436595bb5b44b⟩, -- Art. 20^1(4)
  ⟨2001, 500, 0x70ffa9acd332e208fc719f1357e40345325080783fe9820c88f5ad68a7e43538⟩, -- Art. 20^1(5)
  ⟨2001, 600, 0x9e812007a52564fa29b1334fde42a0a6dfe38f391013ebcd6a235cba4caecb18⟩, -- Art. 20^1(6)
  ⟨2001, 700, 0xdadfcd4a4388790f36fdea8d8ec08c45136d343771c74009e08ef49a729d16c6⟩, -- Art. 20^1(7)
  ⟨2001, 800, 0xc56d2238e5a44508a0a256389d1aeee7ebdd99a946ab18c6e24dad27f0cea447⟩, -- Art. 20^1(8)
  ⟨2001, 900, 0x9c19ffe2be37d43c7ebe5019b2707028d83e284b8b8e3b0bef9330e5641ad96a⟩, -- Art. 20^1(9)
  ⟨2001, 1000, 0xac151b671b7d8878d3fbe29b811c7049e3794ebfe1f113714798a76207c2e5c1⟩, -- Art. 20^1(10)
  ⟨2001, 1100, 0x83a55bf1888e1731757e1d8cc3de37a7ab452e89794b59de94b4bbbdd83d468b⟩, -- Art. 20^1(11)
  ⟨2100, 0, 0xf3822b0142de76f3ec043bd8d38f3d61c03d27f1c63c51fc31773d61766cba53⟩, -- Art. 21
  ⟨2201, 0, 0x5a6ae965027308d0c26823613d3b68455438072e8a2c7e67c83f9a234edae309⟩, -- Art. 22^1
  ⟨2300, 0, 0x1257cd8ccc33693b2ec29e8dd0a6ebfaf5eb1ac75432b09383eee243bd9b7eae⟩, -- Art. 23
  ⟨2400, 100, 0x0ebfc7fe399c52449278c5ac5213020f14ae5f4d4d65fd042cb3d6949ca95e3b⟩, -- Art. 24(1)
  ⟨2400, 200, 0xcedbac37d3cb03553df7cf27fcd3b075dc9c826312887e99dc913f064d17a53a⟩, -- Art. 24(2)
  ⟨2400, 300, 0x8e68d85fdcc02715190f5f65c48487e87fd8c37644361c04c80bb14f71989f59⟩, -- Art. 24(3)
  ⟨2400, 400, 0x8caa297506217d83431bee8f38f6817611eb3874ccc8f409640af19f2faf9a63⟩, -- Art. 24(4)
  ⟨2400, 500, 0xf118cb9ace8e7894da15d795bea551df1e4b6978ad7ca16ac4b8d2c69cee74f4⟩, -- Art. 24(5)
  ⟨2400, 600, 0xa332edcc63fdec9c200a7a900917f03bb9bff05087f15b4595cb94fc0fd3e8c8⟩, -- Art. 24(6)
  ⟨2400, 700, 0x6d49356d4def1892a57b9c1e47b0c6044ea9b0d86ee41260294486b6dedc9e71⟩, -- Art. 24(7)
  ⟨2900, 100, 0xd733e64686ff19bc9fabfa77ca4dc1ed6b3a626c450d1f311f9fb05f78afe441⟩, -- Art. 29(1)
  ⟨2900, 200, 0xa12bc3b472dc087d2f7df1ec545cc5d0346618d1f6854c0bda6c0d79d845f590⟩, -- Art. 29(2)
  ⟨2900, 300, 0x3c1a9339601b1457ce82280ba9f28fb67f0c0fa0ab63f3dc59ae4ffd68971333⟩, -- Art. 29(3)
  ⟨2900, 400, 0xcf27964e8b03200c09ad4651b27cae98f0240f51f7bae14613444512b02e24e0⟩, -- Art. 29(4)
  ⟨2900, 500, 0xc6458a392f2f5aea55fe26ad004fef598a3b26689ac994cdea7d189d582cc577⟩, -- Art. 29(5)
  ⟨3000, 100, 0x3a09b11c79b9e4881e569e40e0950424054a83d175f50dabefb4d9315862e312⟩, -- Art. 30(1)
  ⟨3000, 200, 0x1c285739b848c81a08c8c2d1d3ef79fce93c8710ddc434fa8431a71983af4f3a⟩, -- Art. 30(2)
  ⟨3100, 100, 0x611b5208db716edceac3488f1e78485890d1027fddb991782cb5ff5a2236a902⟩, -- Art. 31(1)
  ⟨3100, 200, 0xe51a8453d751c0246293c71295db0ca766b0cf573c8beb87e2f7c171384643ea⟩, -- Art. 31(2)
  ⟨3100, 300, 0xc950bdbbeab6a422a5cc4bbe7549556d4b834699d36cbab9fd37363bc448ca74⟩, -- Art. 31(3)
  ⟨3100, 400, 0x41ff3fcac3598117d3af22da4a8678f829a88d7e3016550494b54b38ad585334⟩, -- Art. 31(4)
  ⟨3100, 500, 0xad016f892d55231a1820c6d3a1b55d9e356cfeaef125b1c161a8af93bbfb4f5b⟩, -- Art. 31(5)
  ⟨3100, 600, 0x817e9776ad6c0fceed9b6a517c0d67040d968b5a7b058c3b0a8782a820800826⟩, -- Art. 31(6)
  ⟨3100, 700, 0x45b547a9f88b454c78f75feab8fcf289a47a9baf622498a2ea30b6f5ff955e53⟩, -- Art. 31(7)
  ⟨3100, 800, 0x83760b106b85ac7bf8c5132d58b54a6c3ef20c23f584e73b426963411852dd89⟩, -- Art. 31(8)
  ⟨3400, 100, 0x66a85b12a094745ef65abd5aa228501ab67078f517ad9fa3106b335dd96e0a84⟩, -- Art. 34(1)
  ⟨3400, 200, 0x7cea77861ab14169c4d8c478ab399ee8a60583e469be29fcc5f11f1044813b8d⟩, -- Art. 34(2)
  ⟨3400, 300, 0x2063a1b1b8e1622e90a828b044da97eb88210930bc7677203a64c426f6a71d00⟩, -- Art. 34(3)
  ⟨4000, 0, 0xaaead05828e3095c7cc1825c672806156ebb3ce396d44512a942b1a1ff0aa8be⟩, -- Art. 40
  ⟨4006, 100, 0xbc79d86de85c9f3dd7785515f6bd6496f0df235d31206211719c659e2def8727⟩, -- Art. 40^6(1)
  ⟨4006, 200, 0xf793ba30429f70fa9e7f33909543d1ee2c37caf001072fc01db4430d7cc0ff48⟩, -- Art. 40^6(2)
  ⟨4006, 300, 0x1aaa2136ae868693d14974a2c6ffc9f8fa2fc5c1be6eb07f8d786dd3fa211baf⟩, -- Art. 40^6(3)
  ⟨4006, 400, 0x21e1d5bac0972a94168a78a25f5074039bf8990024ef7fab77f6f145c28e9ade⟩, -- Art. 40^6(4)
  ⟨4006, 500, 0xa2cfd0dbf720abd5bf19529595e8f3650c34b0e9095219227e557eccedbe8e24⟩, -- Art. 40^6(5)
  ⟨4006, 600, 0x8ad3ae5af9a6510f8a6aae34afcfaa8247d506c062ad9ef286914d29104fc57e⟩, -- Art. 40^6(6)
  ⟨4006, 700, 0x328805504189d52c0c38adbc954d53b23e88e6243a4a830fc43284dd32e78d03⟩, -- Art. 40^6(7)
  ⟨4007, 100, 0xc3781157b7b4916ce9e18a418ef6e3359a8a4c60ea25df32eb08be26b320deb9⟩, -- Art. 40^7(1)
  ⟨4007, 200, 0xa2b795179c98d9a53f69e6e07476b0a52e195455634313c5618159f2ab24291e⟩, -- Art. 40^7(2)
  ⟨4008, 0, 0xeebde60c557454f9b9d84faf16c4e1c8e0f39ce098350683283162115a7f0a1a⟩, -- Art. 40^8
  ⟨4100, 100, 0x8cd1be456d41777839286234cca67a2f4babc01db7759dcd3955592647aa6401⟩, -- Art. 41(1)
  ⟨4100, 200, 0xbda0e33e1d9f0677845c0313dcca9f0c05bc6b11a923073e4f1c7210cb2fdfcf⟩, -- Art. 41(2)
  ⟨4100, 300, 0x9e5b02221e52d522fa6a07e7f2f605030c5181e82f166f0124b9d934366ef545⟩, -- Art. 41(3)
  ⟨4100, 400, 0x7e03cfb688b1df5c502e1a25c2ba439f242c928563ae35f8b0b73b64eec64fc1⟩, -- Art. 41(4)
  ⟨4100, 500, 0x91e988431e35a005936be14967932989cacfa0b0a729a0813c973fe99b0055fa⟩, -- Art. 41(5)
  ⟨4100, 600, 0x0f9e903eb8cc997703159528e197c45676942be4390860b93b7ca70d64cf05ec⟩, -- Art. 41(6)
  ⟨4100, 700, 0x5e43f17a7e42eae45210fe511e27e58b913abcb719f2901414537e1d9a6c74c4⟩, -- Art. 41(7)
  ⟨4100, 800, 0x416b2de678e9277d657b6c886c1b569671e7f159b02a6f0a57e8adfb89cd4feb⟩, -- Art. 41(8)
  ⟨4100, 900, 0xdc7a69e78b56b35cddb61116b971deb9511eec5668daf1b4f1bf8d9b61da2447⟩, -- Art. 41(9)
  ⟨4100, 1000, 0x807de0c1da0ee2a175c1b40ba88cb8d48d3b3d0ce3e00cd7d844bb2b7fcb9f1d⟩, -- Art. 41(10)
  ⟨4100, 1001, 0x2bce9674428e8332cb62b59a163607c5f3c08805fda333dc7e6e35c38e31e753⟩, -- Art. 41(10^1)
  ⟨4100, 1100, 0x8c1b64fb3afd22573574562713d84b2a9248e6e47c76d4fc2191eea16b85f452⟩, -- Art. 41(11)
  ⟨4100, 1200, 0x6c2d282b20f8d79b9f87d7e2d63c70b21669c7db7910ddcef51d69dfc7d6951b⟩, -- Art. 41(12)
  ⟨4100, 1300, 0x126505ddbcf05a9e9ea2814366b56adbdeb09eff8f1a3e002b7cde7df3502295⟩, -- Art. 41(13)
  ⟨4100, 1400, 0x4e1c477bcd189929ea224c962d8ec343623151df702e5a9ebafaa3f433d90c53⟩, -- Art. 41(14)
  ⟨4100, 1500, 0x9166d73ec6060d9e1fdd177b0c946b3183b613fb4ac12aad65212f2545484286⟩, -- Art. 41(15)
  ⟨4100, 1600, 0x2ba6305e717102b0ccb21893353274d2d8da283c873345c8b65d2c56fb7e8102⟩, -- Art. 41(16)
  ⟨4100, 1700, 0x6c4d75981adcc8fb9714d8be40e9a313b4967233db11aed6f552cd96eabd129c⟩, -- Art. 41(17)
  ⟨4100, 1701, 0x520b82d6bcbcbd65fa10ab0c9bddccc6e65dbc9745f30f86e8c3a9fff94e9e86⟩, -- Art. 41(17^1)
  ⟨4100, 1800, 0x966c961714f8d75865da9e0778569fa29be4b08aa1da79d154f62194f8f75a31⟩, -- Art. 41(18)
  ⟨4100, 1900, 0xbd09503acc2685db5e08ef527f1bdf7b86964003347648072f042b855b8a73a5⟩, -- Art. 41(19)
  ⟨4100, 2000, 0xe067b898fef4d697c1acbe86dee739eb013e4b35b449b706ec0f8599f25a9948⟩, -- Art. 41(20)
  ⟨4200, 100, 0xf9a3c3f801b8aab08803ca7180f47b340b62b3076b027f79151325bd7ec989d5⟩, -- Art. 42(1)
  ⟨4200, 200, 0x385fa6369da1caa0e1a00c36ceb4ef9c53b8e2571138566bf3edfb915d2c24a0⟩, -- Art. 42(2)
  ⟨4200, 300, 0xa84e6a38ddc396f471a73ed6fcd2a3048e7266d09ba09705beff916cb9057bf0⟩, -- Art. 42(3)
  ⟨4200, 400, 0xe0927122b4728f2370b084e31c8e75f30a4a7eb95596f019fae4c31f7e9ed10e⟩, -- Art. 42(4)
  ⟨4200, 401, 0x6f5ce09ed9894ca169b1aa47c585189eeb4fb5c748669700a841d85554ff6cb2⟩, -- Art. 42(4^1)
  ⟨4200, 500, 0x7fdc6b0065a24f27128017c128bd308ef31e906f850b122457307e5fc2b523b2⟩, -- Art. 42(5)
  ⟨4300, 100, 0x4571e6e12e4d04227d6462c05cefc56d1ce17b905c1af7b5c914a863d95c347a⟩, -- Art. 43(1)
  ⟨4300, 200, 0xda563e1eb0de9403e1fef90f6a92f79e5b341916a32334ad0026761586b24af7⟩, -- Art. 43(2)
  ⟨4300, 300, 0x8a040302538837a252b43731856a24c5161e53ab742005ab427f4fada32e4789⟩, -- Art. 43(3)
  ⟨4300, 400, 0x1427a0ffe39ab21a82d1478f3d5f74a7fbf661c258654d57e4b7f296ee924147⟩, -- Art. 43(4)
  ⟨4300, 500, 0xb9fe37f33fcebeef320737b3c01911f00da848ece396ac177551219d1d953247⟩, -- Art. 43(5)
  ⟨4400, 0, 0x287c9580f377dfec49e460d5bb98136424ec93173396929a9b0a3887095ecd9e⟩, -- Art. 44
  ⟨4500, 100, 0x3748d3462a2d35dfc45c3ab173cdd81250ff319da5373566ce6ba52864a26162⟩, -- Art. 45(1)
  ⟨4500, 200, 0xc708e0a285a2950554095df7dc4addfd452c4272fc92c0155635c25c06595b87⟩, -- Art. 45(2)
  ⟨4500, 300, 0x6fd0114a99d74cd735ac59f3a0442336dc9ffceb3a74d9b439b4b87004911386⟩, -- Art. 45(3)
  ⟨4500, 400, 0x9aa1e43111c11fcaa7d12ee5e5974d9b9355d02fe3a34c2a69019f2fe5450abd⟩, -- Art. 45(4)
  ⟨4500, 500, 0xbb8c60569f778beabb160fdd696e81c50ccab2a317341c81fc73147e62f4adb5⟩, -- Art. 45(5)
  ⟨4500, 600, 0x44abd6c62c0e82dd1887d0ff84398a65f3b2eb812e47ab3fd0e950ed64513209⟩, -- Art. 45(6)
  ⟨4500, 700, 0xa13c039cfafe4cddbf5e383b37b1b1c36268b06580954ccf1afd83946d930e07⟩, -- Art. 45(7)
  ⟨4500, 800, 0xb8d647a0053c6b6be3e1ca73ba7bf088d467e5ed460fbde3340147f88d05d1f9⟩, -- Art. 45(8)
  ⟨4500, 900, 0x20e5fa0d22d13a620a8c103936ad90e722914fdc18b0d03a9ebcb12dd8e53c64⟩, -- Art. 45(9)
  ⟨4500, 1000, 0x146fbfd9c3ee60ed47b418f22a13e8ef5c88dc80a81f91160e58b4244d0ec97e⟩, -- Art. 45(10)
  ⟨4500, 1100, 0xba0b8cb24e5c347a092f588aecb8febd1ed5da0694649ee83cd570b705610802⟩, -- Art. 45(11)
  ⟨4500, 1200, 0xc4bdbc5df31ee5c3b1334398b96008dd556ed6dfc80e98997412bb1ea37dc4b3⟩, -- Art. 45(12)
  ⟨4500, 1300, 0x0fc29b538d6cc334da97975a4987f99a391ad1e86ef53bb58df413e5e1aef07a⟩, -- Art. 45(13)
  ⟨4500, 1400, 0xbc2339149216950c69ab8beec8259995cbb738d056a57231bbe812ddf1b522d0⟩, -- Art. 45(14)
  ⟨4500, 1500, 0x3e22a1229ab476365f3cb153b355c6dddb23594d2153ae1233787ced30c45bff⟩, -- Art. 45(15)
  ⟨4500, 1600, 0xd309885e15c41083fd31cd3a7364e4c6abd4428614d617f030aefecad0ca8d29⟩, -- Art. 45(16)
  ⟨4500, 1700, 0xd756c5b30c4244f4bf4e4bc53d6f589e944ccff873f3c4cb4aa9e1fda8e3d4fb⟩, -- Art. 45(17)
  ⟨4500, 1800, 0x53a1ae350f766cd34eebf69277ef45d7d7a401b2385463b97458bd1fd3de0f24⟩, -- Art. 45(18)
  ⟨4500, 1900, 0xd4210b353cf7dac047127116e954c17a1b930d7e9a560a4be343521994571794⟩, -- Art. 45(19)
  ⟨4500, 2000, 0xdc3e0c6efb7c41930177c6e01b42649e21d6b361ce1c1efc893428d2b7bf2f1f⟩, -- Art. 45(20)
  ⟨4500, 2100, 0xb582e12b0400bf7262a4214b914e53ff6dddbd886687641c6103932ee62013e5⟩, -- Art. 45(21)
  ⟨4500, 2101, 0x60147f466b220648e01d4949acd6d9abed4f6ca7f846a70280ef06fa1feb9d93⟩, -- Art. 45(21^1)
  ⟨4500, 2102, 0xc0a3081979ddccf1e1c939febb800f0dcc11b52a8a65632575a0b1f3027c17c9⟩, -- Art. 45(21^2)
  ⟨4500, 2103, 0x5f4b4f196d3e3a56d7c500700ecde5e29f121d7650178b2f57ebb63b98708a81⟩, -- Art. 45(21^3)
  ⟨4500, 2104, 0xa791ffeff77a99fa4e15dd28cd01baa201a35b0183ff265d199e9055d8101f57⟩, -- Art. 45(21^4)
  ⟨4500, 2200, 0x2685a1ec6abd104634e3575f1e05b4b66705d8eb481f12a53238aee148e2e2e9⟩, -- Art. 45(22)
  ⟨4500, 2300, 0x70794ebe22ef6ecebb56acf8365ebf6fe347d3ae160a0987b22aed92b78a8590⟩, -- Art. 45(23)
  ⟨4600, 0, 0xa22e57bb1b2357964257e5c15bcc559a1913d0800f2aab4083d619940ca712f2⟩ -- Art. 46
]

/-- Pinned digests of the Titlul III nodes (`T04.tree`). -/
def t04Cites : List Cite := [
  ⟨5500, 100, 0xa03af4a1858e4c120bcef5b0851efad739069ef0ed1c44680ebc8d9bc7514e02⟩, -- Art. 55(1)
  ⟨5500, 200, 0xb39bec637481bd04975920f963cd9cb205c055c6ccbe57761610ecd90b3e19db⟩, -- Art. 55(2)
  ⟨5500, 300, 0xc8ec5446773bc95257f0669b58d39d683bba4e3909484b88d98fc00874e1f2b3⟩, -- Art. 55(3)
  ⟨5500, 400, 0xf275917dc350a7e5b9bd4e6a0eea80eec0e4d718959968399b546663a66f51b7⟩, -- Art. 55(4)
  ⟨5500, 500, 0x42bacefb202616a36f2092bca2eb5d35dcf07373ea0957a6bc5b9a144f0c5bea⟩, -- Art. 55(5)
  ⟨5600, 100, 0xd6d57e91d7d9cbd2cd02383bff472932c4c851cd42ba40571ce18c4a9f0de44b⟩, -- Art. 56(1)
  ⟨5600, 103, 0x0882991afdc33877d7ab482584ee1e2c32318cd0adc96fe65d3190e20d3622c5⟩, -- Art. 56(1^3)
  ⟨5600, 200, 0x9a0fd5112f2cbe77b4769b73e7903aa1f9862d189d3d2d0740128d8872df7c70⟩, -- Art. 56(2)
  ⟨5600, 203, 0x71c8b5c04c54a5f5625898a4442184af163e90f56c2c1ff18c83b4689ace8165⟩, -- Art. 56(2^3)
  ⟨5600, 204, 0x5459ce333b0b82aa9876683f66734543d1a2f13015fcb0dbf4d6591e34635cd9⟩, -- Art. 56(2^4)
  ⟨5600, 205, 0x362d0fe102aca85bc7d6734a9b1b004f9cb71d56da2a3246c138693a24187dfa⟩, -- Art. 56(2^5)
  ⟨5600, 300, 0x6b6a9ef1f98ad346d25f9773d97e4f8a95172ce293c4875071844e987fff230a⟩, -- Art. 56(3)
  ⟨5600, 400, 0x16c77b02ec565489dbd16a703e5a833420b33a771d4f6285f6e47706bf5996a6⟩, -- Art. 56(4)
  ⟨5600, 500, 0x966c961714f8d75865da9e0778569fa29be4b08aa1da79d154f62194f8f75a31⟩ -- Art. 56(5)
]

/-- The cite names a live article or paragraph whose digest equals the corpus digest. -/
def citeFresh (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      !a.repealed &&
        (if c.para == 0 then a.textSha == c.textSha
         else match a.paras.find c.para with
           | none => false
           | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha)

theorem t01Cites_fresh : t01Cites.all (citeFresh RoFiscal.Generated.CF.T01.tree) = true := by decide +kernel
theorem t02Cites_fresh : t02Cites.all (citeFresh RoFiscal.Generated.CF.T02.tree) = true := by decide +kernel
theorem t04Cites_fresh : t04Cites.all (citeFresh RoFiscal.Generated.CF.T04.tree) = true := by decide +kernel

theorem cites_counts : t01Cites.length = 23 ∧ t02Cites.length = 143 ∧ t04Cites.length = 14 := by
  decide +kernel

theorem cites_keys_distinct :
    ((t01Cites ++ t02Cites ++ t04Cites).map (fun c => (c.art, c.para))).Nodup := by decide +kernel

/-- Flipping the lowest bit of any pinned digest makes the cite stale. -/
theorem cites_single_bit_mutation_caught :
    (t01Cites.all fun c => !citeFresh RoFiscal.Generated.CF.T01.tree { c with textSha := c.textSha ^^^ 1 }) ∧
    (t02Cites.all fun c => !citeFresh RoFiscal.Generated.CF.T02.tree { c with textSha := c.textSha ^^^ 1 }) ∧
    (t04Cites.all fun c => !citeFresh RoFiscal.Generated.CF.T04.tree { c with textSha := c.textSha ^^^ 1 }) := by
  decide +kernel

/-- The acts outside the Code are pinned with these raw-file digests. -/
theorem act_pins :
    (RoFiscal.BatchC.Provenance.batchCSuppActPins.find? (·.actId == "legea_213_2026")).map (·.rawSha256) =
      some 0x5b88a37c04613afb8726f021fd2c893443e3a75c9b278f7922b4a91cd870239f ∧
    (RoFiscal.BatchC.Provenance.batchCSuppActPins.find? (·.actId == "omf_987_2026")).map (·.rawSha256) =
      some 0x93fe9a76847740b57dd7b02cde682d6a777daf6211006a7d95c6f0fd3f9fdf93 ∧
    (RoFiscal.BatchC.Provenance.batchCSuppActPins.find? (·.actId == "omf_540_2025")).map (·.rawSha256) =
      some 0xbef67e7e418114d7e8ca30e0f50736487fbe79456d924a9efda4318b99dc82f2 ∧
    (RoFiscal.BatchC.Provenance.batchCSuppActPins.find? (·.actId == "omf_5_2026")).map (·.rawSha256) =
      some 0xccbe521e259b6c3a809a640e77f58a00dd8525f9d00d63ed509c082328d3ec82 ∧
    (RoFiscal.BatchA.Provenance.batchAActPins.find? (·.actId == "oug_8_2026")).map (·.rawSha256) =
      some 0x0bc0a3da81524f9edb91e645108b24ac475b46b4ac1a3b0ddedf7576a09d223e := by
  decide +kernel

/-! ## 13. Universal theorems -/

/-- Art. 8(7): a control relation with a resident changes nothing by itself. -/
theorem evalPE_control_irrelevant (f : PEFacts) (b : Bool) :
    evalPE { f with controlRelationWithResident := b } = evalPE f := rfl

/-- Legea 213/2026 does not act before 2027: the new limbs of Art. 8(5)(a) are ignored. -/
theorem agentLitA_before_2027 (e : CDate) (a : AgentFacts) (h : e.day < legea213From.day)
    (b1 b2 b3 : Bool) :
    agentLitA e { a with principalRoleInConclusion := b1, contractsTransferPropertyOrUse := b2, contractsForNonresidentServices := b3 } =
      agentLitA e a := by
  have h' : ¬ legea213From.day ≤ e.day := Int.not_le.mpr h
  simp [agentLitA, h']

/-- Art. 15(3): exempt and taxable parts add up to the other income; the exempt part is within the cap. -/
theorem splitAgainstCap_sound (other cap : Rat) :
    (splitAgainstCap other cap).1 + (splitAgainstCap other cap).2 = other ∧
    (splitAgainstCap other cap).1 ≤ cap ∧ (splitAgainstCap other cap).1 ≤ other := by
  simp only [splitAgainstCap, rmin]
  split <;> grind

/-- Art. 20^1(3)-(5): the credit splits into a used part and a difference without loss or gain. -/
theorem rdCreditSplit_sound (credit taxAfter : Rat) :
    (rdCreditSplit credit taxAfter).1 + (rdCreditSplit credit taxAfter).2 = pos credit ∧
    (rdCreditSplit credit taxAfter).1 ≤ pos taxAfter ∧ 0 ≤ (rdCreditSplit credit taxAfter).2 := by
  simp only [rdCreditSplit, rmin]
  have hc : 0 ≤ pos credit := by unfold pos; split <;> grind
  have ht : 0 ≤ pos taxAfter := by unfold pos; split <;> grind
  split <;> grind

/-- Art. 31(1): FIFO recovery never takes more than the room, and never a negative amount. -/
theorem recoverFifo_bounded (y : Nat) (vs : List LossVintage) :
    ∀ room : Rat, 0 ≤ room → 0 ≤ (recoverFifo y room vs).1 ∧ (recoverFifo y room vs).1 ≤ room := by
  induction vs with
  | nil => intro room h; simp [recoverFifo]; exact h
  | cons v vs ih =>
      intro room h
      simp only [recoverFifo]
      split
      · have hp : 0 ≤ pos v.amount := by unfold pos; split <;> grind
        have ht : 0 ≤ rmin room (pos v.amount) ∧ rmin room (pos v.amount) ≤ room := by
          unfold rmin; split <;> grind
        have := ih (room - rmin room (pos v.amount)) (by grind)
        constructor <;> grind
      · exact ih room h

/-- Art. 31(1),(7),(8): recovered losses stay within 70% of the taxable profit. -/
theorem lossRecovery_within_70pct (y : Nat) (p : Rat) (vs : List LossVintage) (r : Rat × List LossVintage)
    (h : lossRecovery y p vs = .value r) : r.1 ≤ 7 / 10 * pos p := by
  simp only [lossRecovery] at h
  split at h
  · simp at h
  · simp only [Verdict.value.injEq] at h
    subst h
    have hp : 0 ≤ pos p := by unfold pos; split <;> grind
    exact (recoverFifo_bounded y vs (7 / 10 * pos p) (by grind)).2

/-- Art. 46: the three tranches add up to the debit balance. -/
theorem creditInstitutionTranches_sum (x : Rat) :
    (creditInstitutionTranches x).foldl (· + ·) 0 = pos x := by
  simp [creditInstitutionTranches]
  grind

/-- Art. 44: the net loss of an exemption period is never negative. -/
theorem exemptPeriodNetLoss_nonneg (ls ps : List Rat) : 0 ≤ exemptPeriodNetLoss ls ps := by
  unfold exemptPeriodNetLoss pos; split <;> grind

/-- OUG 8/2026 Art. 7(6): a revision never raises the bonus above 3% of the revised base or above
    what was granted. -/
theorem revisedBonus2025_bounded (i r g : Rat) (hg : g = 3 / 100 * i) (hi : 0 ≤ i) :
    revisedBonus2025 i r g ≤ g ∧ revisedBonus2025 i r g ≤ 3 / 100 * pos r := by
  unfold revisedBonus2025 pos
  split <;> split <;> (try split) <;> (try split) <;> grind

/-- Art. 34: shares adding up to 1 allocate exactly the total. -/
theorem associationAllocation_total (total : Rat) (shares : List Rat) :
    (associationAllocation total shares).foldl (· + ·) 0 = shares.foldl (· + ·) 0 * total := by
  unfold associationAllocation
  suffices ∀ acc : Rat, (shares.map (· * total)).foldl (· + ·) (acc * total) =
      shares.foldl (· + ·) acc * total by
    simpa using this 0
  induction shares with
  | nil => intro acc; simp
  | cons s ss ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      have := ih (acc + s)
      rw [show acc * total + s * total = (acc + s) * total by grind]
      exact this

/-! ## 14. Concrete cases (kernel-checked) -/

-- Art. 8(3): exactly six months is not more than six months; one more day is.
theorem pe_site_six_months_exact :
    constructionPE ⟨⟨⟨2026, 1, 1⟩, ⟨2026, 6, 30⟩⟩, []⟩ = .value false := by decide +kernel
theorem pe_site_six_months_and_a_day :
    constructionPE ⟨⟨⟨2026, 1, 1⟩, ⟨2026, 7, 1⟩⟩, []⟩ = .value true := by decide +kernel
-- Art. 8(8): a linked 10-day contract pushes a five-and-a-half-month site over the line.
theorem pe_site_linked_contract :
    constructionPE ⟨⟨⟨2026, 1, 1⟩, ⟨2026, 6, 25⟩⟩, [⟨⟨2026, 8, 1⟩, ⟨2026, 8, 10⟩⟩]⟩ = .value true := by
  decide +kernel
theorem pe_site_31_august_disputed :
    constructionPE ⟨⟨⟨2026, 8, 31⟩, ⟨2027, 6, 1⟩⟩, []⟩ = .blocked (.disputed 80301) := by decide +kernel

/-- A dependent agent with the principal role in concluding contracts it does not sign. -/
def principalRoleAgent : AgentFacts :=
  ⟨true, some false, none, none, false, true, false, false, true, false, false⟩

-- Legea 213/2026: no permanent establishment on 2026-12-31, one on 2027-01-01.
theorem pe_agent_legea213_gate :
    agentPE ⟨2026, 12, 31⟩ principalRoleAgent = .value false ∧
    agentPE ⟨2027, 1, 1⟩ principalRoleAgent = .value true := by decide +kernel

-- Art. 8(6): an independent agent acting almost wholly for the principal at arm's length stays independent;
-- unknown arm's-length conditions block.
/-- An agent of independent status that signs in the principal's name and works almost only for it. -/
def closeAgent (armsLength : Option Bool) : AgentFacts :=
  ⟨true, some true, some true, armsLength.map (!·), true, true, false, false, false, false, false⟩

theorem pe_agent_independent_cases :
    agentPE ⟨2026, 6, 1⟩ (closeAgent (some true)) = .value false ∧
    agentPE ⟨2026, 6, 1⟩ (closeAgent (some false)) = .value true ∧
    agentPE ⟨2026, 6, 1⟩ (closeAgent none) = .blocked (.missing [.historicalText 800 600]) := by decide +kernel

-- Art. 8(4) lit. d), g).
theorem pe_fixed_place_cases :
    fixedPlacePE (.onlyExcluded (.fairSale ⟨2026, 3, 10⟩ ⟨2026, 4, 10⟩)) = .value false ∧
    fixedPlacePE (.onlyExcluded (.fairSale ⟨2026, 3, 10⟩ ⟨2026, 4, 11⟩)) = .value true ∧
    fixedPlacePE (.combination [.purchasingOrInformation, .storageOrDisplayFacility] none) =
      .blocked (.missing [.historicalText 800 400]) ∧
    fixedPlacePE (.combination [.purchasingOrInformation] (some true)) = .value false := by decide +kernel

-- Art. 8^1: deadlines.
theorem poem_deadlines :
    poemRegistrationDue ⟨2026, 3, 2⟩ = ymd 2026 4 1 ∧ poemChangeReportDue ⟨2026, 3, 2⟩ = ymd 2026 4 16 := by
  decide +kernel

-- Art. 9, 10, 12.
theorem conversion_cases :
    toLei .other 1000 (some (50912 / 10000)) = .value 5091.2 ∧
    toLei .foreignActivityBooks 1000 none = .blocked (.missing [.historicalText 900 300]) ∧
    inKindValue 3 (some 12.5) = .value 37.5 ∧
    romanianSource (.interest false true) = .value true ∧
    romanianSource (.servicesInRomania true) = .blocked (.disputed 1201) := by decide +kernel

-- Art. 13.
theorem taxpayer_cases :
    citTaxpayer (.publicInstitution false) = .value false ∧
    citTaxpayer (.publicInstitution true) = .value true ∧
    citTaxpayer (.localCultUnit none) = .blocked (.missing [.historicalText 1300 200]) ∧
    citTaxpayer .microenterprisePayer = .value false := by decide +kernel

-- Art. 15(3): 10% of 1,000,000 lei is 100,000 and EUR 15,000 at 5.09 is 76,350, so the EUR cap binds;
-- with 200,000 lei of listed income the 10% cap (20,000) binds.
theorem nonprofit_cap_cases :
    nonprofitSplit ⟨1000000, 90000, some 5.09⟩ = .value (76350, 13650) ∧
    nonprofitSplit ⟨200000, 90000, some 5.09⟩ = .value (20000, 70000) ∧
    nonprofitSplit ⟨200000, 10000, some 5.09⟩ = .value (10000, 0) := by decide +kernel

-- Art. 16.
theorem fiscal_year_deadlines :
    backToCalendarNoticeDue ⟨2026, 9, 30⟩ = ⟨2026, 12, 25⟩ ∧
    modifiedFYLimitationWindow ⟨2027, 3, 31⟩ = .value (⟨2027, 10, 1⟩, ⟨2032, 10, 1⟩) ∧
    liquidationPeriodEnd ⟨2026, 11, 30⟩ ⟨2026, 10, 15⟩ = ⟨2026, 10, 15⟩ := by decide +kernel

-- Art. 19, 20, 20^1.
theorem fiscal_result_and_rd :
    fiscalOutcome ⟨1000, 700, 50, 20, 30, 0, 0, 60⟩ = .taxableProfit 200 ∧
    rdExtraDeduction [⟨.applied, true, 400, false⟩, ⟨.fundamental, true, 999, true⟩] = 200 ∧
    rdCredit [⟨.experimentalDevelopment, true, 500, true⟩] = 50 ∧
    rdCreditSplit 50 30 = (30, 20) ∧
    taxBeforeRdCredit ⟨100, 10, 20, 0, 80, 5⟩ = 0 := by decide +kernel

-- Art. 22^1: the tenth anniversary splits the fiscal year.
theorem innovation_cases :
    innovationExempt ⟨2016, 1, 1⟩ ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ (some true) (some true) = .value true ∧
    innovationExempt ⟨2016, 1, 1⟩ ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ (some true) (some true) = .value false ∧
    innovationExempt ⟨2016, 7, 1⟩ ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ (some true) (some true) =
      .blocked (.disputed 2201) := by decide +kernel

-- Art. 23 lit. b), i): one uninterrupted year of at least 10%.
theorem art23_cases :
    art23NonTaxable (.dividendFromThirdState true true ⟨10, ⟨2025, 3, 10⟩⟩ ⟨2026, 3, 10⟩) = .value true ∧
    art23NonTaxable (.dividendFromThirdState true true ⟨10, ⟨2025, 3, 10⟩⟩ ⟨2026, 3, 9⟩) = .value false ∧
    art23NonTaxable (.shareDisposal true ⟨9.99, ⟨2020, 1, 1⟩⟩ ⟨2026, 1, 1⟩ false) = .value false ∧
    art23NonTaxable (.shareDisposal true ⟨25, ⟨2024, 2, 29⟩⟩ ⟨2026, 1, 1⟩ false) = .blocked (.disputed 2301) := by
  decide +kernel

-- Art. 24(2): taxed now, exempt in the year the holding year completes.
theorem art24_cases :
    parentSubsidiaryRelief ⟨some true, some true, ⟨15, ⟨2025, 9, 1⟩⟩, ⟨2026, 5, 1⟩, false, false, some false⟩ =
      .value (.taxedThenExemptInYear 2026) ∧
    parentSubsidiaryRelief ⟨some true, some true, ⟨15, ⟨2025, 9, 1⟩⟩, ⟨2026, 9, 1⟩, false, false, some false⟩ =
      .value .exempt ∧
    parentSubsidiaryRelief ⟨some true, some true, ⟨15, ⟨2020, 9, 1⟩⟩, ⟨2026, 9, 1⟩, false, true, some false⟩ =
      .value .taxable := by decide +kernel

-- Art. 31: 2018 losses expire after 2025; 2024 losses run to 2029; 70% cap.
theorem loss_cases :
    lossUsable ⟨2018, 100⟩ 2025 = true ∧ lossUsable ⟨2018, 100⟩ 2026 = false ∧
    lossUsable ⟨2024, 100⟩ 2029 = true ∧ lossUsable ⟨2024, 100⟩ 2030 = false ∧
    lossRecovery 2026 1000 [⟨2020, 500⟩, ⟨2024, 400⟩, ⟨2025, 100⟩] =
      .value (700, [⟨2020, 0⟩, ⟨2024, 200⟩, ⟨2025, 100⟩]) ∧
    lossRecovery 2026 1000 [⟨2024, 400⟩, ⟨2020, 500⟩] = .blocked (.conflict 3100 100) := by decide +kernel

-- Art. 40: a PE in an EU state without a treaty is ring-fenced; in the EU with a treaty it is not.
theorem ring_fence_cases :
    lossRingFenced ⟨true, false, false⟩ = true ∧ lossRingFenced ⟨true, false, true⟩ = false ∧
    lossRingFenced ⟨false, true, true⟩ = false ∧ lossRingFenced ⟨false, false, true⟩ = true ∧
    ringFencedRecovery 2026 300 [⟨2020, 500⟩, ⟨2023, 500⟩] = (300, [⟨2023, 200⟩]) := by decide +kernel

-- Arts. 40^6-40^8.
theorem hybrid_cases :
    doubleDeductionDenied true true 1000 300 = 700 ∧
    dniAdjustment (.payee true) 500 false true ⟨2022, 12, 31⟩ = 0 ∧
    dniAdjustment (.payee true) 500 false true ⟨2023, 1, 1⟩ = 500 ∧
    hybridTransferRelief 100 400 1000 = .value 40 ∧
    reverseHybridTaxable 50 true false false = true ∧ reverseHybridTaxable 49.99 true false false = false ∧
    dualResidentDeductionDenied false false true = true := by decide +kernel

-- Art. 41: system and prepayments for a calendar 2026 taxpayer that opted for the annual system.
def opted2026 : PrepaymentFacts :=
  ⟨.ordinary, ⟨true, false⟩, ⟨false, false, false, false, false⟩, 2, some 400000, some 1.05, some 90000⟩

theorem prepayment_cases :
    prepayment opted2026 = .value 105000 ∧
    prepayment { opted2026 with quarter := 1 } = .value 14400 ∧
    prepayment { opted2026 with cpiIndex := none } = .blocked (.missing [.historicalText 4100 2000]) ∧
    prepayment { opted2026 with prior := ⟨false, true, false, false, false⟩ } = .blocked (.outOfScope 4102) ∧
    prepayment { opted2026 with prior := ⟨false, true, true, false, false⟩ } = .value 105000 ∧
    prepayment { opted2026 with cls := .creditInstitution, quarter := 4, prior := ⟨true, false, false, false, false⟩ } =
      .value 0 := by decide +kernel

theorem cit_deadlines :
    quarterDue ⟨2026, 1, 1⟩ 1 false = some ⟨2026, 4, 25⟩ ∧
    quarterDue ⟨2026, 1, 1⟩ 3 false = some ⟨2026, 10, 25⟩ ∧
    quarterDue ⟨2026, 1, 1⟩ 4 false = none ∧
    quarterDue ⟨2026, 1, 1⟩ 4 true = some ⟨2026, 12, 25⟩ ∧
    quarterDue ⟨2026, 4, 1⟩ 4 true = some ⟨2027, 3, 25⟩ ∧
    systemChangeNoticeDue ⟨2026, 1, 1⟩ false = ymd 2026 1 31 ∧
    annualReturnDue ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ .continuing = .value ⟨2027, 6, 25⟩ ∧
    annualReturnDue ⟨2026, 4, 1⟩ ⟨2027, 3, 31⟩ .continuing = .value ⟨2027, 9, 25⟩ ∧
    annualReturnDue ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ .continuing = .blocked (.outOfScope 4521) ∧
    annualReturnDue ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ (.liquidation ⟨2026, 8, 3⟩) = .value ⟨2026, 8, 3⟩ := by
  decide +kernel

-- Art. 43.
def divBase : DividendDistribution :=
  ⟨1000, ⟨2026, 4, 20⟩, some ⟨2026, 5, 15⟩, ⟨2026, 12, 31⟩, false, ⟨true, true⟩, ⟨true, true⟩,
    ⟨5, ⟨2020, 1, 1⟩⟩, false⟩

theorem dividend_cases :
    dividendWht divBase = .value (.due 160 ⟨2026, 6, 25⟩) ∧
    dividendWht { divBase with recipientHolding := ⟨10, ⟨2025, 5, 15⟩⟩ } = .value .exempt ∧
    dividendWht { divBase with recipientHolding := ⟨10, ⟨2025, 5, 16⟩⟩ } = .value (.due 160 ⟨2026, 6, 25⟩) ∧
    dividendWht { divBase with paid := none } = .value (.due 160 ⟨2027, 1, 25⟩) ∧
    dividendWht { divBase with approved := ⟨2025, 12, 20⟩ } = .blocked (.outOfScope 4302) ∧
    dividendWht { divBase with recipientIsPensionFund := true, recipientHolding := ⟨50, ⟨2010, 1, 1⟩⟩ } = .value (.due 160 ⟨2026, 6, 25⟩) := by
  decide +kernel

-- Arts. 45, 46, 55, 56.
theorem transitional_and_micro :
    instalmentExpense 600 250 1000 = .value 150 ∧
    oug153FirstQuarterRule 2026 = true ∧ oug153FirstQuarterRule 2027 = false ∧
    imcaRetentionMonths 84 = 42 ∧ imcaRetentionMonths 180 = 60 ∧
    lowValueAssetMonthly 4000 1200 24 = .value 50 ∧
    lowValueAssetMonthly 5000.01 1200 24 = .blocked (.outOfScope 452103) ∧
    creditInstitutionTranches 900 = [300, 300, 300] ∧
    microEntryNoticeDue 2026 = ⟨2026, 3, 31⟩ ∧ microExitNoticeDue 2026 = ⟨2027, 3, 31⟩ ∧
    microTaxDue 2026 4 .continuing = ⟨2027, 1, 25⟩ := by decide +kernel

-- The bonus.
theorem bonus_cases :
    bonus 2025 (.profitTax 100000 20000) ⟨some true, some true, some true⟩ none = .value 2400 ∧
    bonus 2025 (.profitTax 100000 20000) ⟨some true, some false, some true⟩ none = .value 0 ∧
    bonus 2025 (.micro [1000, 1000, 1000, 1000]) ⟨some true, some true, none⟩ none =
      .blocked (.missing [.transitionalAct 82026]) ∧
    bonus 2025 (.microThenProfitTax [1000, 1000] 10000 0) ⟨some true, some true, some true⟩ none = .value 360 ∧
    bonus 2024 (.profitTax 50000 0) ⟨none, none, none⟩ (some true) = .value 1500 ∧
    bonus 2026 (.profitTax 50000 0) ⟨some true, some true, some true⟩ none = .blocked (.outOfScope 70001) ∧
    revisedBonus2025 80000 60000 2400 = 1800 ∧
    revisedBonus2025 80000 82400 2400 = 2400 ∧
    revisedBonus2025 80000 82401 2400 = 0 ∧
    revisedBonus2025 80000 0 2400 = 0 := by decide +kernel

end RoFiscal.L2.CitResidual_SpecB_Opus
