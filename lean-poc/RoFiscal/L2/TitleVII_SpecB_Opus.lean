-- ABOUTME: Blind Lean 4 formalization of selected rules of Romanian Fiscal Code Title VII (VAT, Arts. 265-334).
-- ABOUTME: Every constant is quoted from the 2026-12-10 official snapshot or the 2025 historical Art. 291 regimes.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.L3.VATDirectiveBridge

namespace RoFiscal.BlindTitleVIIOpus

open RoFiscal.Core

/-!
# Title VII (VAT): a blind formalization

Sources, and nothing else:
- `data/processed/fiscal_code_official.json`: consolidated text, snapshot 2026-12-10.
- `data/processed/historical_2025_regimes.json`: Art. 291 as observed on 2025-01-01 and 2025-08-01.
- `RoFiscal.Core` (days, money, `Verdict`) and `RoFiscal.L3.VATDirectiveBridge` (cross-checks in section 14).

Quotes are ASCII-folded (no diacritics) and verbatim otherwise, including the source's spacing
before punctuation. ` ... ` marks an elision. `Art. N alin. (P): "..."` quotes the official snapshot;
`Hist. 291 (DATE): "..."` quotes the historical version observed on DATE.

Conventions:
- Money is `Int` bani (`Nat` where the statute compares a non-negative turnover); rates and
  percentages are exact `Rat`. No floating point.
- A paragraph's wording is only applied on days the corpus establishes it (`Para.since`). Earlier days
  return `.blocked (.missing [.historicalText art para])`.
- `.missing [.historicalText art para]` names the statutory evidence that is absent: either the
  wording in force on that day, or a fact that Art. `art` alin. (`para`) tests and the input leaves `none`.
  Core's closed `FactKey` catalog has no separate key for operation facts, so both use this key.
- `.unresolvedRef`, `.disputed` and `.outOfScope` carry the identifiers registered in `BlockId`.
- Superscripts `n^k` are encoded as `n * 100 + k` (Art. 310^2 is 31002, alin. (3^1) is 301). An
  article without numbered paragraphs (Art. 287) uses paragraph 0.
-/

/-! ## 1. Validity of the wording, blockers, dates, cumulative conditions -/

/-- Art. 501: "Prezentul cod intra in vigoare la data de 1 ianuarie 2016" -/
def codeInForceDay : Day := ymd 2016 1 1

/-- A Title VII paragraph and the first day from which the 2026-12-10 snapshot establishes its
    current wording. -/
structure Para where
  art : Nat
  para : Nat
  since : Day
deriving DecidableEq, Repr

def Para.key (p : Para) : FactKey := .historicalText p.art p.para

def Para.missing (p : Para) : Blocker := .missing [p.key]

/-- Remove repeated keys, keeping the first occurrence. -/
def dedupKeysFrom (seen : List FactKey) : List FactKey → List FactKey
  | [] => []
  | k :: ks => if seen.contains k then dedupKeysFrom seen ks else k :: dedupKeysFrom (k :: seen) ks

def dedupKeys (ks : List FactKey) : List FactKey := dedupKeysFrom [] ks

/-- Apply `v` only on a day on which every listed paragraph's wording is established. -/
def gate {α : Type} (ps : List Para) (d : Day) (v : Verdict α) : Verdict α :=
  let unknown := ps.filter (fun p => decide (d < p.since))
  if unknown.isEmpty then v else .blocked (.missing (dedupKeys (unknown.map Para.key)))

/-- Cumulative conditions. A condition known to fail decides `false` even when others are unknown;
    all known to hold decide `true`; otherwise the result names each paragraph with a missing fact. -/
def allOf (cs : List (Option Bool × Para)) : Verdict Bool :=
  if cs.any (fun c => c.1 == some false) then .value false
  else
    let unknown := cs.filter (fun c => c.1 == none)
    if unknown.isEmpty then .value true
    else .blocked (.missing (dedupKeys (unknown.map (fun c => c.2.key))))

/-- Either of two facts suffices: `some true` on either side decides, two `some false` refute. -/
def orFact : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def vmap {α β : Type} (f : α → β) : Verdict α → Verdict β
  | .value x => .value (f x)
  | .ask q y n => .ask q (vmap f y) (vmap f n)
  | .blocked b => .blocked b

def vbind {α β : Type} : Verdict α → (α → Verdict β) → Verdict β
  | .value x, f => f x
  | .ask q y n, f => .ask q (vbind y f) (vbind n f)
  | .blocked b, _ => .blocked b

/-- Every value a verdict tree can end in satisfies `P`. -/
def EveryValue {α : Type} (P : α → Prop) : Verdict α → Prop
  | .value x => P x
  | .ask _ y n => EveryValue P y ∧ EveryValue P n
  | .blocked _ => True

theorem gate_eq_value {α : Type} (ps : List Para) (d : Day) (v : Verdict α) (r : α)
    (h : gate ps d v = .value r) : v = .value r := by
  unfold gate at h
  dsimp only at h
  split at h
  · exact h
  · cases h

theorem gate_every {α : Type} (P : α → Prop) (ps : List Para) (d : Day) (v : Verdict α)
    (h : EveryValue P v) : EveryValue P (gate ps d v) := by
  unfold gate
  dsimp only
  split
  · exact h
  · trivial

/-- A calendar date, for rules that count calendar years or months. -/
structure CivilDate where
  y : Int
  m : Nat
  d : Nat
deriving DecidableEq, Repr

def CivilDate.day (c : CivilDate) : Day := ymd c.y c.m c.d

def CivilDate.valid (c : CivilDate) : Bool := validDate c.y c.m c.d

/-! Identifiers carried by `Blocker.unresolvedRef`, `Blocker.disputed` and `Blocker.outOfScope`. -/
namespace BlockId
/-- A `CivilDate` that is not a calendar date. -/
def invalidDate : Nat := 1
/-- Art. 278 alin. (4)-(7) exceptions other than alin. (4) lit. a), c) and alin. (5) lit. h). -/
def placeOfSupplyOther : Nat := 27801
/-- Art. 282 alin. (3^1) lit. a): "plafonul ... prevazut pentru anul respectiv" read as the threshold of
    the preceding year or of the year of application. -/
def cashThresholdYearReading : Nat := 28201
/-- Art. 287 lit. f): a 12-month term starting on a day that the target month lacks (29 February). -/
def termWithoutCorrespondingDay : Nat := 28701
/-- Art. 291 alin. (3) is "Abrogat." from 2025-08-01; a supply classed under it must be reclassified. -/
def repealed291_3 : Nat := 29103
/-- Transactions of Art. 310 alin. (6) not given in chronological order. -/
def unorderedTransactions : Nat := 31001
/-- Art. 322 alin. (2): the lei equivalent of EUR 100,000 "se calculeaza conform normelor metodologice". -/
def norms322 : Nat := 32201
/-- Art. 322 alin. (3): months remaining outside 1..12. -/
def monthsRemaining322 : Nat := 32203
end BlockId

/-! Registry of the paragraphs used below, generated from the snapshot by `gen_paras.py`: the
    paragraph's last amendment note; else the insertion date of an inserted (superscript) article;
    else the Code's entry into force (`codeInForceDay`). -/
namespace Para

/-- Art. 268 alin. (1): no amendment note, 2016-01-01. -/
def a268_1 : Para := ⟨268, 1, ymd 2016 1 1⟩
/-- Art. 278 alin. (2): no amendment note, 2016-01-01. -/
def a278_2 : Para := ⟨278, 2, ymd 2016 1 1⟩
/-- Art. 278 alin. (3): no amendment note, 2016-01-01. -/
def a278_3 : Para := ⟨278, 3, ymd 2016 1 1⟩
/-- Art. 278 alin. (4): no amendment note, 2016-01-01. -/
def a278_4 : Para := ⟨278, 4, ymd 2016 1 1⟩
/-- Art. 278 alin. (5): last amendment note, 2025-09-01. -/
def a278_5 : Para := ⟨278, 5, ymd 2025 9 1⟩
/-- Art. 278^1 alin. (1): inserted article, 2021-07-01. -/
def a278s1_1 : Para := ⟨27801, 1, ymd 2021 7 1⟩
/-- Art. 278^1 alin. (2): inserted article, 2021-07-01. -/
def a278s1_2 : Para := ⟨27801, 2, ymd 2021 7 1⟩
/-- Art. 278^1 alin. (3): inserted article, 2021-07-01. -/
def a278s1_3 : Para := ⟨27801, 3, ymd 2021 7 1⟩
/-- Art. 278^1 alin. (5): inserted article, 2021-07-01. -/
def a278s1_5 : Para := ⟨27801, 5, ymd 2021 7 1⟩
/-- Art. 282 alin. (1): no amendment note, 2016-01-01. -/
def a282_1 : Para := ⟨282, 1, ymd 2016 1 1⟩
/-- Art. 282 alin. (2): no amendment note, 2016-01-01. -/
def a282_2 : Para := ⟨282, 2, ymd 2016 1 1⟩
/-- Art. 282 alin. (3): last amendment note, 2026-03-01. -/
def a282_3 : Para := ⟨282, 3, ymd 2026 3 1⟩
/-- Art. 282 alin. (3^1): last amendment note, 2026-03-01. -/
def a282_3s1 : Para := ⟨282, 301, ymd 2026 3 1⟩
/-- Art. 282 alin. (4): last amendment note, 2026-03-01. -/
def a282_4 : Para := ⟨282, 4, ymd 2026 3 1⟩
/-- Art. 282 alin. (6): no amendment note, 2016-01-01. -/
def a282_6 : Para := ⟨282, 6, ymd 2016 1 1⟩
/-- Art. 286 alin. (1): last amendment note, 2021-03-29. -/
def a286_1 : Para := ⟨286, 1, ymd 2021 3 29⟩
/-- Art. 286 alin. (3): no amendment note, 2016-01-01. -/
def a286_3 : Para := ⟨286, 3, ymd 2016 1 1⟩
/-- Art. 286 alin. (4): no amendment note, 2016-01-01. -/
def a286_4 : Para := ⟨286, 4, ymd 2016 1 1⟩
/-- Art. 287: unnumbered article: last amendment, 2024-03-08. -/
def a287 : Para := ⟨287, 0, ymd 2024 3 8⟩
/-- Art. 294 alin. (1): last amendment note, 2022-07-01. -/
def a294_1 : Para := ⟨294, 1, ymd 2022 7 1⟩
/-- Art. 294 alin. (2): last amendment note, 2020-02-03. -/
def a294_2 : Para := ⟨294, 2, ymd 2020 2 3⟩
/-- Art. 294 alin. (2^1): last amendment note, 2020-02-03. -/
def a294_2s1 : Para := ⟨294, 201, ymd 2020 2 3⟩
/-- Art. 294 alin. (3): no amendment note, 2016-01-01. -/
def a294_3 : Para := ⟨294, 3, ymd 2016 1 1⟩
/-- Art. 297 alin. (1): no amendment note, 2016-01-01. -/
def a297_1 : Para := ⟨297, 1, ymd 2016 1 1⟩
/-- Art. 297 alin. (2): no amendment note, 2016-01-01. -/
def a297_2 : Para := ⟨297, 2, ymd 2016 1 1⟩
/-- Art. 297 alin. (4): last amendment note, 2025-09-01. -/
def a297_4 : Para := ⟨297, 4, ymd 2025 9 1⟩
/-- Art. 298 alin. (1): no amendment note, 2016-01-01. -/
def a298_1 : Para := ⟨298, 1, ymd 2016 1 1⟩
/-- Art. 298 alin. (2): no amendment note, 2016-01-01. -/
def a298_2 : Para := ⟨298, 2, ymd 2016 1 1⟩
/-- Art. 298 alin. (3): no amendment note, 2016-01-01. -/
def a298_3 : Para := ⟨298, 3, ymd 2016 1 1⟩
/-- Art. 298 alin. (4): no amendment note, 2016-01-01. -/
def a298_4 : Para := ⟨298, 4, ymd 2016 1 1⟩
/-- Art. 299 alin. (1): no amendment note, 2016-01-01. -/
def a299_1 : Para := ⟨299, 1, ymd 2016 1 1⟩
/-- Art. 300 alin. (3): no amendment note, 2016-01-01. -/
def a300_3 : Para := ⟨300, 3, ymd 2016 1 1⟩
/-- Art. 300 alin. (4): no amendment note, 2016-01-01. -/
def a300_4 : Para := ⟨300, 4, ymd 2016 1 1⟩
/-- Art. 300 alin. (5): no amendment note, 2016-01-01. -/
def a300_5 : Para := ⟨300, 5, ymd 2016 1 1⟩
/-- Art. 300 alin. (6): no amendment note, 2016-01-01. -/
def a300_6 : Para := ⟨300, 6, ymd 2016 1 1⟩
/-- Art. 300 alin. (8): no amendment note, 2016-01-01. -/
def a300_8 : Para := ⟨300, 8, ymd 2016 1 1⟩
/-- Art. 305 alin. (1): no amendment note, 2016-01-01. -/
def a305_1 : Para := ⟨305, 1, ymd 2016 1 1⟩
/-- Art. 305 alin. (2): no amendment note, 2016-01-01. -/
def a305_2 : Para := ⟨305, 2, ymd 2016 1 1⟩
/-- Art. 305 alin. (3): no amendment note, 2016-01-01. -/
def a305_3 : Para := ⟨305, 3, ymd 2016 1 1⟩
/-- Art. 305 alin. (5): last amendment note, 2017-01-01. -/
def a305_5 : Para := ⟨305, 5, ymd 2017 1 1⟩
/-- Art. 307 alin. (1): no amendment note, 2016-01-01. -/
def a307_1 : Para := ⟨307, 1, ymd 2016 1 1⟩
/-- Art. 307 alin. (2): last amendment note, 2025-09-01. -/
def a307_2 : Para := ⟨307, 2, ymd 2025 9 1⟩
/-- Art. 310 alin. (1): last amendment note, 2025-09-01. -/
def a310_1 : Para := ⟨310, 1, ymd 2025 9 1⟩
/-- Art. 310 alin. (2): last amendment note, 2025-09-01. -/
def a310_2 : Para := ⟨310, 2, ymd 2025 9 1⟩
/-- Art. 310 alin. (6): last amendment note, 2025-09-01. -/
def a310_6 : Para := ⟨310, 6, ymd 2025 9 1⟩
/-- Art. 310^2 alin. (1): inserted article, 2025-09-01. -/
def a310s2_1 : Para := ⟨31002, 1, ymd 2025 9 1⟩
/-- Art. 310^2 alin. (2): inserted article, 2025-09-01. -/
def a310s2_2 : Para := ⟨31002, 2, ymd 2025 9 1⟩
/-- Art. 316 alin. (1): last amendment note, 2025-09-01. -/
def a316_1 : Para := ⟨316, 1, ymd 2025 9 1⟩
/-- Art. 316 alin. (1^1): last amendment note, 2025-09-01. -/
def a316_1s1 : Para := ⟨316, 101, ymd 2025 9 1⟩
/-- Art. 316 alin. (4): last amendment note, 2025-09-01. -/
def a316_4 : Para := ⟨316, 4, ymd 2025 9 1⟩
/-- Art. 322 alin. (1): no amendment note, 2016-01-01. -/
def a322_1 : Para := ⟨322, 1, ymd 2016 1 1⟩
/-- Art. 322 alin. (2): no amendment note, 2016-01-01. -/
def a322_2 : Para := ⟨322, 2, ymd 2016 1 1⟩
/-- Art. 322 alin. (3): no amendment note, 2016-01-01. -/
def a322_3 : Para := ⟨322, 3, ymd 2016 1 1⟩
/-- Art. 331 alin. (1): no amendment note, 2016-01-01. -/
def a331_1 : Para := ⟨331, 1, ymd 2016 1 1⟩
/-- Art. 331 alin. (2): last amendment note, 2023-01-01. -/
def a331_2 : Para := ⟨331, 2, ymd 2023 1 1⟩
/-- Art. 331 alin. (5): no amendment note, 2016-01-01. -/
def a331_5 : Para := ⟨331, 5, ymd 2016 1 1⟩
/-- Art. 331(6) category coverage begins under the archived 2022 version.
    OUG 52/2026 Art. I point 1 extends that continuous window on 11 December 2026. -/
def a331_6 : Para := ⟨331, 6, ymd 2022 7 1⟩
/-- Art. 331 alin. (7): last amendment note, 2016-01-03. -/
def a331_7 : Para := ⟨331, 7, ymd 2016 1 3⟩

end Para

/-! ## 2. Art. 268: taxable operations -/

/-- The four cumulative conditions of Art. 268 alin. (1); `none` means the input does not establish it.

Art. 268 alin. (1): "Din punctul de vedere al taxei sunt operatiuni impozabile in Romania cele care
indeplinesc cumulativ urmatoarele conditii: a) operatiunile care, in sensul art. 270-272 , constituie
sau sunt asimilate cu o livrare de bunuri sau o prestare de servicii, in sfera taxei, efectuate cu plata;
b) locul de livrare a bunurilor sau de prestare a serviciilor este considerat a fi in Romania, in
conformitate cu prevederile art. 275 si 278 ; c) livrarea bunurilor sau prestarea serviciilor este
realizata de o persoana impozabila, astfel cum este definita la art. 269 alin. (1) , actionand ca atare;
d) livrarea bunurilor sau prestarea serviciilor sa rezulte din una dintre activitatile economice
prevazute la art. 269 alin. (2) ." -/
structure Art268Facts where
  supplyForConsideration : Option Bool
  placeInRomania : Option Bool
  taxablePersonActingAsSuch : Option Bool
  fromEconomicActivity : Option Bool
deriving DecidableEq, Repr

/-- Art. 268 alin. (1) as a classifier for the supply of goods or services on day `d`. Imports and
    intra-Community acquisitions (alin. (2)-(4)) are separate taxable operations, not modelled here. -/
def isTaxableOperation268 (d : Day) (f : Art268Facts) : Verdict Bool :=
  gate [Para.a268_1] d <|
    allOf [(f.supplyForConsideration, Para.a268_1), (f.placeInRomania, Para.a268_1),
           (f.taxablePersonActingAsSuch, Para.a268_1), (f.fromEconomicActivity, Para.a268_1)]

def allKnown268 : Art268Facts := ⟨some true, some true, some true, some true⟩

theorem t268_all_conditions_taxable :
    isTaxableOperation268 (ymd 2026 6 1) allKnown268 = .value true := by decide +kernel

theorem t268_place_abroad_not_taxable_even_if_rest_unknown :
    isTaxableOperation268 (ymd 2026 6 1) ⟨none, some false, none, none⟩ = .value false := by
  decide +kernel

theorem t268_unknown_condition_blocks :
    isTaxableOperation268 (ymd 2026 6 1) ⟨some true, some true, none, some true⟩ =
      .blocked (.missing [.historicalText 268 1]) := by decide +kernel

theorem t268_before_code_blocks :
    isTaxableOperation268 (ymd 2015 12 31) allKnown268 =
      .blocked (.missing [.historicalText 268 1]) := by decide +kernel

/-- Cumulative conditions: once any condition is known to fail, no other fact changes the outcome. -/
theorem t268_known_failure_decides (d : Day) (b c e : Option Bool) (hd : codeInForceDay ≤ d) :
    isTaxableOperation268 d ⟨some false, b, c, e⟩ = .value false ∧
    isTaxableOperation268 d ⟨b, some false, c, e⟩ = .value false ∧
    isTaxableOperation268 d ⟨b, c, some false, e⟩ = .value false ∧
    isTaxableOperation268 d ⟨b, c, e, some false⟩ = .value false := by
  have h : ¬ d < codeInForceDay := Int.not_lt.mpr hd
  simp [isTaxableOperation268, gate, allOf, Para.a268_1, codeInForceDay] at h ⊢
  simp [h]

/-! ## 3. Art. 278 and Art. 278^1: place of supply of services -/

/-- A place for place-of-supply purposes. -/
inductive Loc where
  | romania
  | memberState (code : Nat)
  | thirdCountry (code : Nat)
deriving DecidableEq, Repr

/-- The customer as Art. 278 sees it. `taxable` carries where the customer has the seat of its
    economic activity, or the fixed establishment receiving the service. `nonTaxable` carries where
    the customer is established or has its permanent address or usual residence. -/
inductive Customer where
  | taxable (establishedAt : Loc)
  | nonTaxable (residesAt : Loc)
deriving DecidableEq, Repr

/-- A cross-border B2C total for Art. 278^1 alin. (1) lit. c), in euro-cents or in bani. -/
inductive CrossBorderTotal where
  | eurCents (n : Nat)
  | leiBani (n : Nat)
deriving DecidableEq, Repr

/-- Art. 278^1 alin. (1): "Prevederile art. 275 alin. (2) si art. 278 alin. (5) lit. h) nu se aplica daca
sunt indeplinite cumulativ urmatoarele conditii: a) furnizorul sau prestatorul este stabilit sau, daca
nu este stabilit, isi are domiciliul stabil sau resedinta obisnuita intr-un singur stat membru; b) sunt
prestate servicii catre persoane neimpozabile care sunt stabilite, isi au domiciliul stabil sau resedinta
obisnuita in orice stat membru, altul decat statul membru prevazut la lit. a) ... c) valoarea totala, fara
TVA, a operatiunilor prevazute la lit. b) nu depaseste, in anul calendaristic curent, 10.000 euro sau
echivalentul acestei sume in moneda nationala si nici nu a depasit aceasta suma in cursul anului
calendaristic precedent."

Art. 278^1 alin. (5): "Pentru Romania, valoarea echivalenta in moneda nationala este de 46.337 lei."
-/
def crossBorderWithinThreshold : CrossBorderTotal → Bool
  | .eurCents n => decide (n ≤ 1000000)
  | .leiBani n => decide (n ≤ 4633700)

/-- Facts for Art. 278^1. Per alin. (2), the current-year total includes the supply being placed:
    Art. 278^1 alin. (2): "Atunci cand, in cursul unui an calendaristic, pragul prevazut la alin. (1)
    lit. c) este depasit, prevederile art. 275 alin. (2) si art. 278 alin. (5) lit. h) se aplica de la
    momentul depasirii pragului."
    Art. 278^1 alin. (3): "Persoanele impozabile prevazute la alin. (1) care sunt stabilite sau, daca nu
    sunt stabilite, isi au domiciliul stabil sau resedinta obisnuita in Romania au dreptul de a opta ca
    locul livrarii sau prestarii sa fie stabilit in conformitate cu prevederile art. 275 alin. (2) si
    art. 278 alin. (5) lit. h) ." -/
structure Art278s1Facts where
  supplierInSingleMemberState : Option Bool
  currentYearTotal : Option CrossBorderTotal
  priorYearTotal : Option CrossBorderTotal
  optedForCustomerPlace : Option Bool
deriving DecidableEq, Repr

/-- The kind of service, by the exception of Art. 278 that governs it. `general` is the caller's
    assertion that none of alin. (4)-(7) applies. -/
inductive ServiceKind where
  | general
  | immovableProperty (site : Loc)
  | restaurantCatering (site : Loc)
  | telecomBroadcastElectronic (facts : Art278s1Facts)
  | otherListedException
deriving DecidableEq, Repr

/-- Art. 278 alin. (2): "Locul de prestare a serviciilor catre o persoana impozabila care actioneaza ca
atare este locul unde respectiva persoana care primeste serviciile isi are stabilit sediul activitatii
sale economice."

Art. 278 alin. (3): "Locul de prestare a serviciilor catre o persoana neimpozabila este locul unde
prestatorul isi are stabilit sediul activitatii sale economice."

Art. 278 alin. (4): "Prin exceptie de la prevederile alin. (2) si (3) , pentru urmatoarele prestari de
servicii, locul prestarii este considerat a fi: a) locul unde sunt situate bunurile imobile, pentru
prestarile de servicii efectuate in legatura cu bunurile imobile ... c) locul prestarii efective, pentru
serviciile de restaurant si catering, cu exceptia celor prestate efectiv la bordul navelor"

Art. 278 alin. (5): "h) locul unde beneficiarul este stabilit, isi are domiciliul stabil sau resedinta
obisnuita, in cazul urmatoarelor servicii prestate catre o persoana neimpozabila: 1. serviciile de
telecomunicatii; 2. serviciile de radiodifuziune si televiziune; 3. serviciile furnizate pe cale
electronica."

`supplierAt` is the supplier's seat, or the fixed establishment from which it supplies (alin. (3)). -/
def placeOfSupply278 (d : Day) (kind : ServiceKind) (customer : Option Customer) (supplierAt : Loc) :
    Verdict Loc :=
  match kind with
  | .immovableProperty site => gate [Para.a278_4] d (.value site)
  | .restaurantCatering site => gate [Para.a278_4] d (.value site)
  | .otherListedException => .blocked (.outOfScope BlockId.placeOfSupplyOther)
  | .general =>
    match customer with
    | none => .blocked (.missing [Para.a278_2.key, Para.a278_3.key])
    | some (.taxable loc) => gate [Para.a278_2] d (.value loc)
    | some (.nonTaxable _) => gate [Para.a278_3] d (.value supplierAt)
  | .telecomBroadcastElectronic f =>
    match customer with
    | none => .blocked (.missing [Para.a278_2.key, Para.a278_5.key])
    | some (.taxable loc) => gate [Para.a278_2] d (.value loc)
    | some (.nonTaxable res) =>
      gate [Para.a278_5, Para.a278s1_1, Para.a278s1_2, Para.a278s1_3, Para.a278s1_5] d <|
        let otherMemberState : Bool :=
          match res with
          | .thirdCountry _ => false
          | r => r != supplierAt
        let threshold278s1 : Verdict Bool :=
          allOf [(f.supplierInSingleMemberState, Para.a278s1_1), (some otherMemberState, Para.a278s1_1),
                 (f.currentYearTotal.map crossBorderWithinThreshold, Para.a278s1_1),
                 (f.priorYearTotal.map crossBorderWithinThreshold, Para.a278s1_1)]
        vbind threshold278s1 fun stays =>
          if !stays then .value res
          else if supplierAt != .romania then .value supplierAt
          else
            match f.optedForCustomerPlace with
            | none => .blocked Para.a278s1_3.missing
            | some true => .value res
            | some false => .value supplierAt

def euConsumerFacts (cur prior : Nat) : Art278s1Facts :=
  ⟨some true, some (.leiBani cur), some (.leiBani prior), some false⟩

theorem t278_b2b_general_customer_place :
    placeOfSupply278 (ymd 2026 6 1) .general (some (.taxable (.memberState 7))) .romania =
      .value (.memberState 7) := by decide +kernel

theorem t278_b2c_general_supplier_place :
    placeOfSupply278 (ymd 2026 6 1) .general (some (.nonTaxable (.memberState 7))) .romania =
      .value .romania := by decide +kernel

theorem t278_immovable_property_site :
    placeOfSupply278 (ymd 2026 6 1) (.immovableProperty .romania)
      (some (.taxable (.thirdCountry 1))) (.memberState 3) = .value .romania := by decide +kernel

theorem t278_restaurant_where_performed :
    placeOfSupply278 (ymd 2026 6 1) (.restaurantCatering (.memberState 4)) none .romania =
      .value (.memberState 4) := by decide +kernel

theorem t278_unknown_customer_blocks :
    placeOfSupply278 (ymd 2026 6 1) .general none .romania =
      .blocked (.missing [.historicalText 278 2, .historicalText 278 3]) := by decide +kernel

/-- Romanian e-service supplier, EU consumer: at exactly 46,337 lei the supplier's place applies;
    one ban more in the current year moves the place to the consumer's member state. -/
theorem t278s1_threshold_46337_lei :
    placeOfSupply278 (ymd 2026 6 1) (.telecomBroadcastElectronic (euConsumerFacts 4633700 0))
      (some (.nonTaxable (.memberState 7))) .romania = .value .romania ∧
    placeOfSupply278 (ymd 2026 6 1) (.telecomBroadcastElectronic (euConsumerFacts 4633701 0))
      (some (.nonTaxable (.memberState 7))) .romania = .value (.memberState 7) := by decide +kernel

theorem t278s1_option_and_third_country :
    placeOfSupply278 (ymd 2026 6 1)
      (.telecomBroadcastElectronic ⟨some true, some (.leiBani 0), some (.leiBani 0), some true⟩)
      (some (.nonTaxable (.memberState 7))) .romania = .value (.memberState 7) ∧
    placeOfSupply278 (ymd 2026 6 1) (.telecomBroadcastElectronic (euConsumerFacts 0 0))
      (some (.nonTaxable (.thirdCountry 2))) .romania = .value (.thirdCountry 2) ∧
    placeOfSupply278 (ymd 2026 6 1)
      (.telecomBroadcastElectronic ⟨some true, some (.leiBani 0), some (.leiBani 0), none⟩)
      (some (.nonTaxable (.memberState 7))) .romania =
        .blocked (.missing [.historicalText 27801 3]) := by decide +kernel

/-! ## 4. Arts. 280-282: chargeable event, exigibility, cash accounting -/

/-- Art. 281 alin. (1): "Faptul generator intervine la data livrarii bunurilor sau la data prestarii
serviciilor, in conformitate cu regulile stabilite de prezentul articol."

Art. 282 alin. (1): "Exigibilitatea taxei intervine la data la care are loc faptul generator."

Art. 282 alin. (2): "Prin exceptie de la prevederile alin. (1) , exigibilitatea taxei intervine: a) la
data emiterii unei facturi, inainte de data la care intervine faptul generator; b) la data la care se
incaseaza avansul, pentru platile in avans efectuate inainte de data la care intervine faptul generator."

`earlyDocuments` lists the days of invoices issued or advances collected for this portion of the price;
the empty list means there were none. Exigibility is the earliest of these and the chargeable event. -/
def exigibilityGeneral (chargeableEvent : Day) (earlyDocuments : List Day) : Day :=
  earlyDocuments.foldl min chargeableEvent

def exigibilityGeneralV (chargeableEvent : Day) (earlyDocuments : List Day) : Verdict Day :=
  let e := exigibilityGeneral chargeableEvent earlyDocuments
  gate [Para.a282_1, Para.a282_2] e (.value e)

/-- Whether a portion of the price has been collected. -/
inductive Collection where
  | collectedOn (d : Day)
  | notCollected
deriving DecidableEq, Repr

/-- Art. 282 alin. (3): "Prin exceptie de la prevederile alin. (1) si alin. (2) lit. a) , exigibilitatea
taxei intervine la data incasarii contravalorii integrale sau partiale a livrarii de bunuri ori a
prestarii de servicii, in cazul persoanelor impozabile care opteaza in acest sens, denumite in continuare
persoane care aplica sistemul TVA la incasare."

Art. 282 alin. (6): "Persoanele impozabile care opteaza pentru aplicarea sistemului TVA la incasare aplica
sistemul respectiv numai pentru operatiuni pentru care locul livrarii, conform prevederilor art. 275 , sau
locul prestarii, conform prevederilor art. 278 , se considera a fi in Romania, dar nu aplica sistemul
respectiv pentru urmatoarele operatiuni care intra sub incidenta regulilor generale privind
exigibilitatea TVA"

The result is `some day` when the tax is exigible and `none` while it is not yet exigible. The
2026-12-10 text sets no long-stop date: an uncollected portion stays non-exigible. `excludedBy282_6` is
the caller's determination that the place is outside Romania or one of alin. (6) lit. a)-d) applies. -/
def exigibility282 (supplierAppliesCash : Bool) (excludedBy282_6 : Option Bool) (chargeableEvent : Day)
    (earlyDocuments : List Day) (collection : Option Collection) : Verdict (Option Day) :=
  let general := vmap some (exigibilityGeneralV chargeableEvent earlyDocuments)
  if !supplierAppliesCash then general
  else
    match excludedBy282_6 with
    | none => .blocked Para.a282_6.missing
    | some true => general
    | some false =>
      match collection with
      | none => .blocked Para.a282_3.missing
      | some .notCollected => .value none
      | some (.collectedOn c) => gate [Para.a282_3, Para.a282_6] c (.value (some c))

theorem t282_advance_before_delivery :
    exigibilityGeneralV (ymd 2026 8 10) [ymd 2026 7 15] = .value (ymd 2026 7 15) ∧
    exigibilityGeneralV (ymd 2026 8 10) [ymd 2026 8 20] = .value (ymd 2026 8 10) ∧
    exigibilityGeneralV (ymd 2026 8 10) [] = .value (ymd 2026 8 10) := by decide +kernel

theorem t282_cash_accounting_exigible_on_collection :
    exigibility282 true (some false) (ymd 2026 4 10) [ymd 2026 4 1]
      (some (.collectedOn (ymd 2026 9 30))) = .value (some (ymd 2026 9 30)) ∧
    exigibility282 true (some false) (ymd 2026 4 10) [] (some .notCollected) = .value none ∧
    exigibility282 true (some true) (ymd 2026 4 10) [ymd 2026 4 1] none =
      .value (some (ymd 2026 4 1)) ∧
    exigibility282 true (some false) (ymd 2026 4 10) [] none =
      .blocked (.missing [.historicalText 282 3]) := by decide +kernel

/-- No long-stop: for any collection on or after 2026-03-01, however late, cash-accounting exigibility
    is exactly the collection day. -/
theorem t282_cash_exigibility_is_collection_day (event c : Day) (docs : List Day)
    (hc : ymd 2026 3 1 ≤ c) :
    exigibility282 true (some false) event docs (some (.collectedOn c)) = .value (some c) := by
  have h1 : ¬ c < ymd 2026 3 1 := Int.not_lt.mpr hc
  have h2 : ¬ c < ymd 2016 1 1 := by
    have h0 : ymd 2016 1 1 ≤ ymd 2026 3 1 := by decide +kernel
    exact Int.not_lt.mpr (Int.le_trans h0 hc)
  simp [exigibility282, gate, Para.a282_3, Para.a282_6, h1, h2]

/-- Art. 282 alin. (8): "Pentru determinarea taxei aferente incasarii contravalorii integrale sau partiale
a livrarii de bunuri ori a prestarii de servicii, care devine exigibila potrivit prevederilor alin. (3) ,
fiecare incasare totala sau partiala se considera ca include si taxa aferenta." -/
def vatInCollection282_8 (collectedBani : Int) (rate : Rat) : Rat :=
  (collectedBani : Rat) * rate / (1 + rate)

theorem t282_8_vat_included_in_collection :
    vatInCollection282_8 12100 (21 / 100) = 2100 ∧ vatInCollection282_8 11100 (11 / 100) = 1100 := by
  decide +kernel

/-- Art. 282 alin. (3): "Plafonul pentru aplicarea sistemului TVA la incasare este de: a) 5.000.000 lei,
in perioada 1 martie-31 decembrie 2026; b) 5.500.000 lei, incepand cu data de 1 ianuarie 2027."

Threshold of a calendar year, in bani. 2026 takes the only figure the text gives for 2026 (lit. a)).
Years before 2026 are not in the corpus: the brief's 4,500,000 lei does not appear in either source. -/
def cashThresholdForYear (y : Int) : Verdict Nat :=
  if y < 2026 then .blocked Para.a282_3.missing
  else if y = 2026 then .value 500000000
  else .value 550000000

/-- Facts for cash-accounting eligibility.

Art. 282 alin. (3^1): "Sunt eligibile pentru aplicarea sistemului TVA la incasare: a) persoanele
impozabile inregistrate in scopuri de TVA conform art. 316 , care au sediul activitatii economice in
Romania conform art. 266 alin. (2) lit. a) , a caror cifra de afaceri in anul calendaristic precedent nu
a depasit plafonul pentru aplicarea sistemului TVA la incasare prevazut pentru anul respectiv."

Art. 282 alin. (4): "Nu sunt eligibile pentru aplicarea sistemului TVA la incasare: a) persoanele
impozabile care fac parte dintr-un grup fiscal unic conform prevederilor art. 269 alin. (9) ; b)
persoanele impozabile care nu sunt stabilite in Romania conform art. 266 alin. (2) lit. a) ; c)
persoanele impozabile care in anul precedent au depasit plafonul pentru aplicarea sistemului TVA la
incasare prevazut pentru anul respectiv" -/
structure CashEligibilityFacts where
  registered316 : Option Bool
  seatInRomania : Option Bool
  inSingleFiscalGroup : Option Bool
  priorYearTurnoverBani : Option Nat
deriving DecidableEq, Repr

/-- Eligibility to apply cash accounting from `start`. "anul respectiv" has two readings: the
    preceding year (its nearest antecedent) or the year of application. Both are computed; when they
    differ the result is `.disputed`. -/
def cashEligible282 (start : CivilDate) (f : CashEligibilityFacts) : Verdict Bool :=
  if !start.valid then .blocked (.outOfScope BlockId.invalidDate) else
  gate [Para.a282_3, Para.a282_3s1, Para.a282_4] start.day <|
    let underThreshold (thr : Verdict Nat) : Verdict Bool :=
      match f.priorYearTurnoverBani with
      | none => .blocked Para.a282_3s1.missing
      | some t => vmap (fun th => decide (t ≤ th)) thr
    let fixedConditions :=
      allOf [(f.registered316, Para.a282_3s1), (f.seatInRomania, Para.a282_4),
             (f.inSingleFiscalGroup.map (!·), Para.a282_4)]
    vbind fixedConditions fun ok =>
      if !ok then .value false
      else
        let byPriorYear := underThreshold (cashThresholdForYear (start.y - 1))
        let byApplicationYear := underThreshold (cashThresholdForYear start.y)
        match byPriorYear, byApplicationYear with
        | .value a, .value b => if a == b then .value a else .blocked (.disputed BlockId.cashThresholdYearReading)
        | .value _, w => w
        | v, _ => v

def cashFacts (t : Nat) : CashEligibilityFacts := ⟨some true, some true, some false, some t⟩

theorem t282_cash_thresholds :
    cashThresholdForYear 2026 = .value 500000000 ∧ cashThresholdForYear 2027 = .value 550000000 ∧
    cashThresholdForYear 2025 = .blocked (.missing [.historicalText 282 3]) := by decide +kernel

theorem t282_cash_eligibility_2027_and_2028 :
    cashEligible282 ⟨2027, 1, 1⟩ (cashFacts 400000000) = .value true ∧
    cashEligible282 ⟨2027, 1, 1⟩ (cashFacts 500000000) = .value true ∧
    cashEligible282 ⟨2027, 1, 1⟩ (cashFacts 500000001) =
      .blocked (.disputed BlockId.cashThresholdYearReading) ∧
    cashEligible282 ⟨2027, 1, 1⟩ (cashFacts 520000000) =
      .blocked (.disputed BlockId.cashThresholdYearReading) ∧
    cashEligible282 ⟨2027, 1, 1⟩ (cashFacts 560000000) = .value false ∧
    cashEligible282 ⟨2028, 1, 1⟩ (cashFacts 550000000) = .value true ∧
    cashEligible282 ⟨2028, 1, 1⟩ (cashFacts 550000001) = .value false := by decide +kernel

theorem t282_cash_eligibility_blocks_and_disqualifies :
    cashEligible282 ⟨2026, 3, 1⟩ (cashFacts 100000000) =
      .blocked (.missing [.historicalText 282 3]) ∧
    cashEligible282 ⟨2026, 2, 1⟩ (cashFacts 100000000) =
      .blocked (.missing [.historicalText 282 3, .historicalText 282 301, .historicalText 282 4]) ∧
    cashEligible282 ⟨2027, 1, 1⟩ ⟨some true, some true, some true, none⟩ = .value false ∧
    cashEligible282 ⟨2027, 1, 1⟩ ⟨some true, none, some false, some 0⟩ =
      .blocked (.missing [.historicalText 282 4]) := by decide +kernel


/-! ## 5. Art. 291: rates by date, and the treatments of Art. 268 alin. (9) -/

/-- The paragraph of Art. 291 under which the caller classifies the supply on its date. The goods lists
    moved between paragraphs on 2025-08-01 and again on 2026-10-18, so the class is date-dependent
    input; this module fixes only the rate each paragraph carries. -/
inductive RateClass where
  | standard
  | reduced
  | reduced5
deriving DecidableEq, Repr

def RateClass.para : RateClass → Nat
  | .standard => 1
  | .reduced => 2
  | .reduced5 => 3

/-- First day of the Art. 291 text observed in `historical_2025_regimes.json` (Legea nr. 254/2024).
    That file warns that observation dates are mirror commit dates, so nothing earlier is assumed: its
    own clause "20% ... 2016" is not used, and days before this one block. -/
def rates2025Start : Day := ymd 2025 1 1

/-- Art. 291 alin. (1) and (3) carry amendment notes dated 2025-08-01 in the official snapshot. -/
def rateChangeDay : Day := ymd 2025 8 1

/-- Rate carried by a paragraph of Art. 291 on day `d`.

Hist. 291 (2025-01-01): "(1) Cota standard se aplica asupra bazei de impozitare pentru operatiunile
impozabile care nu sunt scutite de taxa sau care nu sunt supuse cotelor reduse, iar nivelul acesteia
este: a) 20% incepand cu data de 1 ianuarie 2016 si pana la data de 31 decembrie 2016; b) 19% incepand cu
data de 1 ianuarie 2017. (2) Cota redusa de 9% se aplica asupra bazei de impozitare"

Hist. 291 (2025-01-01): "(3) Cota redusa de 5% se aplica asupra bazei de impozitare pentru urmatoarele
livrari de bunuri si prestari de servicii:"

Art. 291 alin. (1): "Cota standard se aplica asupra bazei de impozitare pentru operatiunile impozabile
care nu sunt scutite de taxa sau care nu sunt supuse cotei reduse, iar nivelul acesteia este 21%."

Art. 291 alin. (2): "Cota redusa de 11% se aplica asupra bazei de impozitare pentru urmatoarele prestari
de servicii si/sau livrari de bunuri:"

Art. 291 alin. (3): "Abrogat."

Hist. 291 (2025-08-01): "(1) Cota standard ... iar nivelul acesteia este 21%. (2) Cota redusa de 11% se
aplica"

The Legea nr. 141/2025 Art. III housing transition lives outside the Fiscal Code and is not modelled. -/
def rateOn291 (cls : RateClass) (d : Day) : Verdict Rat :=
  if d < rates2025Start then .blocked (.missing [.historicalText 291 cls.para])
  else if d < rateChangeDay then
    match cls with
    | .standard => .value (19 / 100)
    | .reduced => .value (9 / 100)
    | .reduced5 => .value (5 / 100)
  else
    match cls with
    | .standard => .value (21 / 100)
    | .reduced => .value (11 / 100)
    | .reduced5 => .blocked (.unresolvedRef BlockId.repealed291_3)

theorem t291_rates_around_2025_08_01 :
    rateOn291 .standard (ymd 2025 7 31) = .value (19 / 100) ∧
    rateOn291 .standard (ymd 2025 8 1) = .value (21 / 100) ∧
    rateOn291 .reduced (ymd 2025 7 31) = .value (9 / 100) ∧
    rateOn291 .reduced (ymd 2025 8 1) = .value (11 / 100) ∧
    rateOn291 .reduced5 (ymd 2025 7 31) = .value (5 / 100) ∧
    rateOn291 .reduced5 (ymd 2025 8 1) = .blocked (.unresolvedRef BlockId.repealed291_3) := by
  decide +kernel

theorem t291_before_corpus_blocks :
    rateOn291 .standard (ymd 2024 12 31) = .blocked (.missing [.historicalText 291 1]) ∧
    rateOn291 .reduced (ymd 2016 6 1) = .blocked (.missing [.historicalText 291 2]) := by
  decide +kernel

/-- The lookup is total on the post-transition window: every day from 2025-08-01 has a rate for the two
    paragraphs still in force. -/
theorem t291_total_after_transition (d : Day) (h : rateChangeDay ≤ d) :
    rateOn291 .standard d = .value (21 / 100) ∧ rateOn291 .reduced d = .value (11 / 100) := by
  have h0 : rates2025Start ≤ rateChangeDay := by decide +kernel
  have h1 : ¬ d < rates2025Start := Int.not_lt.mpr (Int.le_trans h0 h)
  have h2 : ¬ d < rateChangeDay := Int.not_lt.mpr h
  simp [rateOn291, h1, h2]

/-- Art. 280 alin. (7): "Prin exceptie de la prevederile alin. (4)-(6) , in cazul modificarilor de cote se
aplica prevederile art. 291 alin. (4) si (6)"

Art. 291 alin. (4): "Cota aplicabila este cea in vigoare la data la care intervine faptul generator,
cu exceptia cazurilor prevazute la art. 282 alin. (2) , pentru care se aplica cota in vigoare la data
exigibilitatii taxei." -/
def initialRate291 (cls : RateClass) (chargeableEvent : Day) (earlyDocuments : List Day) : Verdict Rat :=
  rateOn291 cls (exigibilityGeneral chargeableEvent earlyDocuments)

/-- Art. 291 alin. (6): "In cazul schimbarii cotei se va proceda la regularizare pentru a se aplica cota
in vigoare la data livrarii de bunuri sau prestarii de servicii, pentru cazurile prevazute la art. 282
alin. (2) , precum si in situatia prevazuta la alin. (5) ."

Regularization owed at the supply date on `baseBani` charged early at the initial rate. -/
def regularization291_6 (cls : RateClass) (chargeableEvent : Day) (earlyDocuments : List Day)
    (baseBani : Int) : Verdict Rat :=
  vbind (initialRate291 cls chargeableEvent earlyDocuments) fun r0 =>
    vmap (fun r1 => (baseBani : Rat) * (r1 - r0)) (rateOn291 cls chargeableEvent)

/-- An advance of 1,000 lei collected on 2025-07-15 for a delivery on 2025-08-10 is charged at 19% (9%),
    and regularized by +20 lei at delivery; without an early document nothing is regularized. -/
theorem t291_regularization_across_transition :
    initialRate291 .standard (ymd 2025 8 10) [ymd 2025 7 15] = .value (19 / 100) ∧
    regularization291_6 .standard (ymd 2025 8 10) [ymd 2025 7 15] 100000 = .value 2000 ∧
    regularization291_6 .reduced (ymd 2025 8 10) [ymd 2025 7 15] 100000 = .value 2000 ∧
    regularization291_6 .standard (ymd 2025 8 10) [] 100000 = .value 0 := by
  decide +kernel

/-- Art. 268 alin. (9): "Operatiunile impozabile pot fi: a) operatiuni taxabile, pentru care se aplica
cotele prevazute la art. 291; b) operatiuni scutite de taxa cu drept de deducere, pentru care nu se
datoreaza taxa, dar este permisa deducerea taxei datorate sau achitate pentru achizitii. In prezentul
titlu aceste operatiuni sunt prevazute la art. 292^1 si art. 294-296 ; c) operatiuni scutite de taxa fara
drept de deducere, pentru care nu se datoreaza taxa si nu este permisa deducerea taxei datorate sau
achitate pentru achizitii."

Art. 291 has no 0% rate: what is commonly called zero-rating is lit. b). -/
inductive Treatment where
  | taxable (cls : RateClass)
  | exemptWithDeduction
  | exemptWithoutDeduction
deriving DecidableEq, Repr

/-- VAT due on `baseBani`. An exempt operation owes nothing; the article granting the exemption decides
    whether it applies. -/
def vatDue (t : Treatment) (d : Day) (baseBani : Int) : Verdict Rat :=
  match t with
  | .taxable cls => vmap (fun r => (baseBani : Rat) * r) (rateOn291 cls d)
  | .exemptWithDeduction => .value 0
  | .exemptWithoutDeduction => .value 0

theorem t291_vat_due_on_10000_lei :
    vatDue (.taxable .standard) (ymd 2026 6 1) 1000000 = .value 210000 ∧
    vatDue (.taxable .standard) (ymd 2025 6 1) 1000000 = .value 190000 ∧
    vatDue (.taxable .reduced) (ymd 2026 6 1) 1000000 = .value 110000 ∧
    vatDue .exemptWithDeduction (ymd 2026 6 1) 1000000 = .value 0 := by
  decide +kernel

/-! ## 6. Arts. 286-287: taxable base and its reduction -/

/-- One component of what the supplier charges, classified by Art. 286.

Art. 286 alin. (1): "Baza de impozitare a taxei pe valoarea adaugata este constituita din: a) pentru
livrari de bunuri si prestari de servicii, altele decat cele prevazute la lit. b) si c) , din tot ceea ce
constituie contrapartida obtinuta sau care urmeaza a fi obtinuta de furnizor ori prestator din partea
cumparatorului, beneficiarului sau a unui tert, inclusiv subventiile direct legate de pretul acestor
operatiuni;"

Art. 286 alin. (3): "Baza de impozitare cuprinde urmatoarele: a) impozitele si taxele, daca prin lege nu
se prevede altfel, cu exceptia taxei pe valoarea adaugata; b) cheltuielile accesorii, cum sunt:
comisioanele, cheltuielile de ambalare, transport si asigurare, solicitate de catre furnizor/prestator
cumparatorului sau beneficiarului."

Art. 286 alin. (4): "Baza de impozitare nu cuprinde urmatoarele: a) rabaturile, remizele, risturnele,
sconturile si alte reduceri de pret, acordate de furnizori direct clientilor la data exigibilitatii
taxei; b) sumele reprezentand daune-interese ... c) dobanzile, percepute dupa data livrarii sau
prestarii, pentru plati cu intarziere; d) valoarea ambalajelor care circula intre furnizorii de marfa si
clienti, prin schimb, fara facturare; e) sumele achitate de o persoana impozabila in numele si in contul
altei persoane si care apoi se deconteaza acesteia"

`consideration` is the agreed price before reductions granted at exigibility; such a reduction is
listed separately as `discountAtExigibility`. -/
inductive BaseItem where
  | consideration (bani : Int)
  | priceSubsidy (bani : Int)
  | taxOrDuty (bani : Int)
  | incidentalCost (bani : Int)
  | discountAtExigibility (bani : Int)
  | damagesOrPenalty (bani : Int)
  | latePaymentInterest (bani : Int)
  | returnablePackagingNoInvoice (bani : Int)
  | paidOnBehalfOfCustomer (bani : Int)
deriving DecidableEq, Repr

def BaseItem.contribution : BaseItem → Int
  | .consideration b | .priceSubsidy b | .taxOrDuty b | .incidentalCost b => b
  | .discountAtExigibility b => -b
  | .damagesOrPenalty _ | .latePaymentInterest _ | .returnablePackagingNoInvoice _
  | .paidOnBehalfOfCustomer _ => 0

/-- Taxable base of a domestic supply whose tax becomes exigible on `exigibility`. -/
def taxableBase286 (exigibility : Day) (items : List BaseItem) : Verdict Int :=
  gate [Para.a286_1, Para.a286_3, Para.a286_4] exigibility (.value (items.map BaseItem.contribution).sum)

theorem t286_base_of_an_invoice :
    taxableBase286 (ymd 2026 6 1)
      [.consideration 1000000, .incidentalCost 50000, .discountAtExigibility 100000,
       .latePaymentInterest 20000, .damagesOrPenalty 30000] = .value 950000 := by decide +kernel

/-- The items of Art. 286 alin. (4) lit. b)-e) never change the base, whatever their amount. -/
theorem t286_excluded_items_never_change_base (e : Day) (items : List BaseItem) (x : Int) :
    taxableBase286 e (items ++ [.damagesOrPenalty x, .latePaymentInterest x,
      .returnablePackagingNoInvoice x, .paidOnBehalfOfCustomer x]) = taxableBase286 e items := by
  simp [taxableBase286, BaseItem.contribution, List.sum_append]

inductive InsolvencyKind where
  | reorganizationPlanConfirmed
  | bankruptcyOpened
deriving DecidableEq, Repr

/-- Art. 287: "d) in cazul in care contravaloarea bunurilor livrate sau a serviciilor prestate nu se poate
incasa ca urmare a intrarii in faliment a beneficiarului sau ca urmare a punerii in aplicare a unui plan
de reorganizare admis si confirmat printr-o sentinta judecatoreasca, prin care creanta creditorului este
modificata sau eliminata. Ajustarea este permisa incepand cu data pronuntarii hotararii judecatoresti de
confirmare a planului de reorganizare, iar, in cazul falimentului beneficiarului, incepand cu data
sentintei sau, dupa caz, a incheierii, prin care s-a decis intrarea in faliment, conform legislatiei
privind insolventa. Ajustarea se efectueaza in termen de 5 ani de la data de 1 ianuarie a anului urmator
celui in care s-a pronuntat hotararea judecatoreasca de confirmare a planului de reorganizare, respectiv
a celui in care s-a decis, prin sentinta sau, dupa caz, prin incheiere, intrarea in faliment. In cazul in
care intrarea in faliment a avut loc anterior datei de 1 ianuarie 2019 si nu a fost pronuntata hotararea
judecatoreasca definitiva/definitiva si irevocabila de inchidere a procedurii prevazute de legislatia
insolventei pana la aceasta data, ajustarea se efectueaza in termen de 5 ani de la data de 1 ianuarie
2019."

`closedBefore2019` is consulted only when it can change the outcome. -/
structure InsolvencyFacts where
  kind : InsolvencyKind
  judgment : CivilDate
  closedBefore2019 : Option Bool
deriving DecidableEq, Repr

/-- The start of the Art. 287 lit. f) 12-month term: the agreed payment term, or else the invoice date. -/
inductive TermStart where
  | agreedPaymentTerm (d : CivilDate)
  | invoiceIssued (d : CivilDate)
deriving DecidableEq, Repr

def TermStart.date : TermStart → CivilDate
  | .agreedPaymentTerm d | .invoiceIssued d => d

/-- Art. 287: "f) in cazul in care contravaloarea totala sau partiala a bunurilor livrate sau a
serviciilor prestate nu a fost incasata de la beneficiarii persoane fizice in termen de 12 luni de la
termenul de plata stabilit de parti, ori in lipsa acestuia, de la data emiterii facturii, cu exceptia
situatiei in care furnizorul/prestatorul si beneficiarul sunt parti afiliate in sensul art. 7 pct. 26 .
Ajustarea se efectueaza in termen de 5 ani de la data de 1 ianuarie a anului urmator celui in care a
intervenit termenul de plata stabilit de parti, ori in lipsa acestuia, a anului urmator celui in care s-a
emis factura. Ajustarea este permisa numai in cazul in care se face dovada ca s-au luat masuri comerciale
pentru recuperarea creantelor de pana la 1.000 lei, inclusiv, respectiv ca au fost intreprinse proceduri
judiciare pentru recuperarea creantelor mai mari de 1.000 lei." -/
structure UnpaidIndividualFacts where
  termStart : TermStart
  affiliated : Option Bool
  claimBani : Nat
  commercialMeasures : Option Bool
  judicialProceedings : Option Bool
deriving DecidableEq, Repr

/-- Art. 287: "Baza de impozitare se reduce in urmatoarele situatii: a) in cazul desfiintarii totale sau
partiale a contractului pentru livrarea de bunuri sau prestarea de servicii, inainte de efectuarea
acestora, dar pentru care au fost emise facturi in avans; b) in cazul refuzurilor totale sau partiale
privind cantitatea, calitatea ori preturile bunurilor livrate sau ale serviciilor prestate ... c) in cazul
in care se acorda reduceri de pret dupa livrarea bunurilor sau prestarea serviciilor;" and "e) in cazul in
care cumparatorii returneaza ambalajele in care s-a expediat marfa, pentru ambalajele care circula prin
facturare." -/
inductive ReductionEvent where
  | cancelledAfterAdvanceInvoice
  | refusalOrCancellation
  | priceReductionAfterSupply
  | customerInsolvency (f : InsolvencyFacts)
  | packagingReturned
  | unpaidByIndividual (f : UnpaidIndividualFacts)
deriving DecidableEq, Repr

/-- End (exclusive) of a "5 ani de la data de 1 ianuarie a anului urmator" window opened in year `y`:
    1 January of year `y + 6`. The adjustment must fall before it. -/
def fiveYearWindowEnd (y : Int) : Day := ymd (y + 6) 1 1

/-- Whether the base may be reduced by an adjustment made on `adjustment`. -/
def baseReductionAllowed287 (adjustment : CivilDate) (ev : ReductionEvent) : Verdict Bool :=
  if !adjustment.valid then .blocked (.outOfScope BlockId.invalidDate) else
  gate [Para.a287] adjustment.day <|
    let a := adjustment.day
    match ev with
    | .cancelledAfterAdvanceInvoice | .refusalOrCancellation | .priceReductionAfterSupply
    | .packagingReturned => .value true
    | .customerInsolvency f =>
      if !f.judgment.valid then .blocked (.outOfScope BlockId.invalidDate) else
      let opened := decide (f.judgment.day ≤ a)
      let inNormal := decide (a < fiveYearWindowEnd f.judgment.y)
      let inSpecial := decide (a < ymd 2024 1 1)
      if f.kind == .bankruptcyOpened && decide (f.judgment.day < ymd 2019 1 1) then
        if inNormal == inSpecial then .value (opened && inNormal)
        else
          match f.closedBefore2019 with
          | none => .blocked Para.a287.missing
          | some true => .value (opened && inNormal)
          | some false => .value (opened && inSpecial)
      else .value (opened && inNormal)
    | .unpaidByIndividual f =>
      let s := f.termStart.date
      let anniversary : CivilDate := ⟨s.y + 1, s.m, s.d⟩
      if !s.valid then .blocked (.outOfScope BlockId.invalidDate)
      else if !anniversary.valid then .blocked (.outOfScope BlockId.termWithoutCorrespondingDay)
      else
        let evidence := if f.claimBani ≤ 100000 then f.commercialMeasures else f.judicialProceedings
        allOf [(some (decide (anniversary.day < a)), Para.a287), (some (decide (a < fiveYearWindowEnd s.y)), Para.a287),
               (f.affiliated.map (!·), Para.a287), (evidence, Para.a287)]

def unpaid (start : CivilDate) (claim : Nat) (commercial judicial : Option Bool) : ReductionEvent :=
  .unpaidByIndividual ⟨.agreedPaymentTerm start, some false, claim, commercial, judicial⟩

/-- Payment term 15 March 2025: the 12 months run to 15 March 2026, the window closes on 1 January 2031.
    A 1,000 lei claim needs commercial measures; 1,000.01 lei needs judicial proceedings. -/
theorem t287_f_unpaid_individual :
    baseReductionAllowed287 ⟨2026, 3, 15⟩ (unpaid ⟨2025, 3, 15⟩ 100000 (some true) none) = .value false ∧
    baseReductionAllowed287 ⟨2026, 3, 16⟩ (unpaid ⟨2025, 3, 15⟩ 100000 (some true) none) = .value true ∧
    baseReductionAllowed287 ⟨2030, 12, 31⟩ (unpaid ⟨2025, 3, 15⟩ 100000 (some true) none) = .value true ∧
    baseReductionAllowed287 ⟨2031, 1, 1⟩ (unpaid ⟨2025, 3, 15⟩ 100000 (some true) none) = .value false ∧
    baseReductionAllowed287 ⟨2026, 6, 1⟩ (unpaid ⟨2025, 3, 15⟩ 100001 (some true) none) =
      .blocked (.missing [.historicalText 287 0]) ∧
    baseReductionAllowed287 ⟨2026, 6, 1⟩ (unpaid ⟨2025, 3, 15⟩ 100001 none (some true)) = .value true ∧
    baseReductionAllowed287 ⟨2026, 6, 1⟩ (unpaid ⟨2024, 2, 29⟩ 100 (some true) none) =
      .blocked (.outOfScope BlockId.termWithoutCorrespondingDay) := by decide +kernel

theorem t287_d_insolvency_windows :
    baseReductionAllowed287 ⟨2026, 6, 1⟩
      (.customerInsolvency ⟨.reorganizationPlanConfirmed, ⟨2024, 11, 5⟩, none⟩) = .value true ∧
    baseReductionAllowed287 ⟨2029, 12, 31⟩
      (.customerInsolvency ⟨.reorganizationPlanConfirmed, ⟨2024, 11, 5⟩, none⟩) = .value true ∧
    baseReductionAllowed287 ⟨2030, 1, 1⟩
      (.customerInsolvency ⟨.reorganizationPlanConfirmed, ⟨2024, 11, 5⟩, none⟩) = .value false ∧
    baseReductionAllowed287 ⟨2032, 1, 1⟩
      (.customerInsolvency ⟨.bankruptcyOpened, ⟨2025, 11, 5⟩, none⟩) = .value false ∧
    baseReductionAllowed287 ⟨2026, 6, 1⟩
      (.customerInsolvency ⟨.bankruptcyOpened, ⟨2026, 7, 1⟩, none⟩) = .value false ∧
    baseReductionAllowed287 ⟨2024, 6, 1⟩
      (.customerInsolvency ⟨.bankruptcyOpened, ⟨2018, 5, 2⟩, none⟩) = .value false ∧
    baseReductionAllowed287 ⟨2023, 6, 1⟩ .priceReductionAfterSupply =
      .blocked (.missing [.historicalText 287 0]) := by decide +kernel

/-- Art. 282 alin. (9): "In cazul evenimentelor mentionate la art. 287 , taxa este exigibila la data la
care intervine oricare dintre evenimente, iar regimul de impozitare, cotele aplicabile si cursul de schimb
valutar sunt aceleasi ca si ale operatiunii de baza care a generat aceste evenimente." -/
def vatReduction287 (reductionBani : Int) (originalRate : Rat) : Rat :=
  (reductionBani : Rat) * originalRate

/-- A 1,000 lei price reduction granted in 2026 on a supply made on 2025-07-10 reverses 190 lei: the
    19% of the original operation, not the 21% in force when the reduction is granted. -/
theorem t287_reduction_keeps_original_rate :
    vmap (vatReduction287 100000) (rateOn291 .standard (ymd 2025 7 10)) = .value 19000 ∧
    vmap (vatReduction287 100000) (rateOn291 .standard (ymd 2026 3 1)) = .value 21000 := by
  decide +kernel

/-! ## 7. Art. 294: exports and intra-Community supplies, exempt with deduction -/

/-- Art. 294 alin. (1): "Sunt scutite de taxa: a) livrarile de bunuri expediate sau transportate in afara
Uniunii Europene de catre furnizor sau de alta persoana in contul sau;"

Art. 294 alin. (3): "Prin ordin al ministrului finantelor publice se stabilesc, acolo unde este cazul,
documentele necesare pentru a justifica scutirea de taxa pentru operatiunile prevazute la alin. (1) si (2)
si, dupa caz, procedura si conditiile care trebuie indeplinite pentru aplicarea scutirii de taxa."

The documents themselves are fixed by ministerial order, outside the corpus; `justifyingDocuments` is the
caller's finding that they are held. -/
structure ExportFacts where
  dispatchedOutsideEUBySupplier : Option Bool
  justifyingDocuments : Option Bool
deriving DecidableEq, Repr

def exportExempt294 (d : Day) (f : ExportFacts) : Verdict Bool :=
  gate [Para.a294_1, Para.a294_3] d <|
    allOf [(f.dispatchedOutsideEUBySupplier, Para.a294_1), (f.justifyingDocuments, Para.a294_3)]

/-- Art. 294 alin. (2): "Sunt, de asemenea, scutite de taxa urmatoarele: a) livrarile intracomunitare de
bunuri catre o persoana impozabila sau catre o persoana juridica neimpozabila care actioneaza ca atare in
alt stat membru decat cel in care incepe expedierea sau transportul bunurilor, care ii comunica
furnizorului un cod valabil de inregistrare in scopuri de TVA, atribuit de autoritatile fiscale din alt
stat membru, cu exceptia: 1. livrarilor intracomunitare efectuate de o intreprindere mica, altele decat
livrarile intracomunitare de mijloace de transport noi; 2. livrarilor intracomunitare care au fost supuse
regimului special pentru bunurile second-hand, opere de arta, obiecte de colectie si antichitati, conform
prevederilor art. 312 ;"

Art. 294 alin. (2^1): "Scutirea prevazuta la alin. (2) lit. a) nu se aplica in cazul in care furnizorul nu
a respectat obligatia prevazuta la art. 325 alin. (1) de a depune o declaratie recapitulativa sau
declaratia recapitulativa depusa de acesta nu contine informatiile corecte referitoare la aceasta livrare,
astfel cum se solicita in temeiul art. 325 alin. (3) , cu exceptia cazului in care furnizorul poate
justifica in mod corespunzator deficienta intr-un mod considerat satisfacator de autoritatile fiscale
competente." -/
structure IntraCommunitySupplyFacts where
  customerTaxableInOtherMemberState : Option Bool
  dispatchedToOtherMemberState : Option Bool
  validVatIdCommunicated : Option Bool
  supplierIsSmallEnterprise : Option Bool
  marginSchemeArt312 : Option Bool
  recapitulativeStatementCorrect : Option Bool
  deficiencyJustified : Option Bool
  justifyingDocuments : Option Bool
deriving DecidableEq, Repr

def icsExempt294 (d : Day) (f : IntraCommunitySupplyFacts) : Verdict Bool :=
  gate [Para.a294_2, Para.a294_2s1, Para.a294_3] d <|
    allOf [(f.customerTaxableInOtherMemberState, Para.a294_2), (f.dispatchedToOtherMemberState, Para.a294_2),
           (f.validVatIdCommunicated, Para.a294_2), (f.supplierIsSmallEnterprise.map (!·), Para.a294_2),
           (f.marginSchemeArt312.map (!·), Para.a294_2),
           (orFact f.recapitulativeStatementCorrect f.deficiencyJustified, Para.a294_2s1),
           (f.justifyingDocuments, Para.a294_3)]

/-- The treatment that an Art. 294 exemption confers; `otherwise` is how the supply is taxed without it. -/
def treatmentUnder294 (exempt : Verdict Bool) (otherwise : Treatment) : Verdict Treatment :=
  vmap (fun e => if e then .exemptWithDeduction else otherwise) exempt

def goodIcs : IntraCommunitySupplyFacts :=
  ⟨some true, some true, some true, some false, some false, some true, none, some true⟩

theorem t294_export_and_ics :
    exportExempt294 (ymd 2026 6 1) ⟨some true, some true⟩ = .value true ∧
    exportExempt294 (ymd 2026 6 1) ⟨some true, none⟩ = .blocked (.missing [.historicalText 294 3]) ∧
    icsExempt294 (ymd 2026 6 1) goodIcs = .value true ∧
    icsExempt294 (ymd 2026 6 1) { goodIcs with recapitulativeStatementCorrect := some false } =
      .blocked (.missing [.historicalText 294 201]) ∧
    icsExempt294 (ymd 2026 6 1)
      { goodIcs with recapitulativeStatementCorrect := some false, deficiencyJustified := some true } =
        .value true ∧
    icsExempt294 (ymd 2026 6 1)
      { goodIcs with recapitulativeStatementCorrect := some false, deficiencyJustified := some false } =
        .value false := by decide +kernel

theorem t294_ics_disqualifiers_and_gaps :
    icsExempt294 (ymd 2026 6 1)
      ⟨none, none, none, some true, none, none, none, none⟩ = .value false ∧
    icsExempt294 (ymd 2026 6 1) { goodIcs with validVatIdCommunicated := none } =
      .blocked (.missing [.historicalText 294 2]) ∧
    icsExempt294 (ymd 2020 1 1) goodIcs =
      .blocked (.missing [.historicalText 294 2, .historicalText 294 201]) ∧
    treatmentUnder294 (icsExempt294 (ymd 2026 6 1) goodIcs) (.taxable .standard) =
      .value .exemptWithDeduction := by decide +kernel


/-! ## 8. Arts. 297-300: right of deduction, road vehicles, pro rata -/

/-- What an acquisition is destined for.

Art. 297 alin. (4): "Orice persoana impozabila are dreptul sa deduca taxa aferenta achizitiilor, daca
acestea sunt destinate utilizarii in folosul urmatoarelor operatiuni: a) operatiuni taxabile; b) operatiuni
rezultate din activitati economice pentru care locul livrarii/prestarii se considera ca fiind in
strainatate, altele decat cele pentru care se aplica regimul special pentru intreprinderile mici, daca
taxa ar fi deductibila, in cazul in care aceste operatiuni ar fi fost realizate in Romania; c) operatiuni
scutite de taxa, conform art. 292^1 , 294 , 295 si 296 ;"

Art. 300 alin. (3): "Taxa aferenta achizitiilor destinate exclusiv realizarii de operatiuni care permit
exercitarea dreptului de deducere, inclusiv de investitii destinate realizarii de astfel de operatiuni,
se deduce integral."

Art. 300 alin. (4): "Taxa aferenta achizitiilor destinate exclusiv realizarii de operatiuni care nu dau
drept de deducere, precum si de investitii care sunt destinate realizarii de astfel de operatiuni nu se
deduce."

Art. 300 alin. (5): "Taxa aferenta achizitiilor pentru care nu se cunoaste destinatia, respectiv daca vor
fi utilizate pentru realizarea de operatiuni care dau drept de deducere sau pentru operatiuni care nu dau
drept de deducere, ori pentru care nu se poate determina proportia in care sunt sau vor fi utilizate
pentru operatiuni care dau drept de deducere si operatiuni care nu dau drept de deducere se deduce pe baza
de pro rata." -/
inductive Destination where
  | deductibleOperations
  | nonDeductibleOperations
  | mixedOrUnknown
deriving DecidableEq, Repr

/-- The destination of an acquisition used only for operations of one treatment. -/
def Destination.ofTreatment : Treatment → Destination
  | .taxable _ | .exemptWithDeduction => .deductibleOperations
  | .exemptWithoutDeduction => .nonDeductibleOperations

theorem prorata_lt_101 (n m : Nat) (h : 0 < n + m) : (100 * n + (n + m) - 1) / (n + m) < 101 := by
  rw [Nat.div_lt_iff_lt_mul h]
  omega

/-- Definitive pro rata in whole percent, `Fin 101` so that it cannot leave 0..100.

Art. 300 alin. (6): "Pro rata prevazuta la alin. (5) se determina ca raport intre: a) suma totala, fara
taxa, dar cuprinzand subventiile legate direct de pret, a operatiunilor constand in livrari de bunuri si
prestari de servicii care permit exercitarea dreptului de deducere, la numarator; si b) suma totala, fara
taxa, a operatiunilor prevazute la lit. a) si a operatiunilor constand in livrari de bunuri si prestari de
servicii care nu permit exercitarea dreptului de deducere, la numitor."

Art. 300 alin. (8): "Pro rata definitiva se determina procentual si se rotunjeste pana la cifra unitatilor
imediat urmatoare."

"rotunjeste pana la cifra unitatilor imediat urmatoare" is read as rounding up (ceiling); a whole
percentage stays as it is. A year without operations has no ratio and blocks. -/
def prorata300 (d : Day) (deductibleOps nonDeductibleOps : Nat) : Verdict (Fin 101) :=
  gate [Para.a300_6, Para.a300_8] d <|
    if h : 0 < deductibleOps + nonDeductibleOps then
      .value ⟨(100 * deductibleOps + (deductibleOps + nonDeductibleOps) - 1) /
          (deductibleOps + nonDeductibleOps), prorata_lt_101 _ _ h⟩
    else .blocked Para.a300_6.missing

theorem t300_prorata_rounds_up :
    prorata300 (ymd 2026 12 31) 750 250 = .value 75 ∧
    prorata300 (ymd 2026 12 31) 7501 2499 = .value 76 ∧
    prorata300 (ymd 2026 12 31) 1 999999 = .value 1 ∧
    prorata300 (ymd 2026 12 31) 0 100 = .value 0 ∧
    prorata300 (ymd 2026 12 31) 100 0 = .value 100 ∧
    prorata300 (ymd 2026 12 31) 0 0 = .blocked (.missing [.historicalText 300 6]) := by
  decide +kernel

/-- `p` percent of `x`, exact. -/
def pctOf (x : Rat) (p : Fin 101) : Rat := x * ((p.val : Rat) / 100)

theorem pctOf_bounds (x : Rat) (p : Fin 101) (hx : 0 ≤ x) : 0 ≤ pctOf x p ∧ pctOf x p ≤ x := by
  unfold pctOf
  have hp : p.val ≤ 100 := Nat.lt_succ_iff.mp p.isLt
  have hp' : (p.val : Rat) ≤ 100 := by exact_mod_cast hp
  have hp0 : (0 : Rat) ≤ (p.val : Rat) := by exact_mod_cast Nat.zero_le _
  have h1 : (p.val : Rat) / 100 ≤ 1 := by grind
  have h0 : 0 ≤ (p.val : Rat) / 100 := by grind
  constructor
  · exact Rat.mul_nonneg hx h0
  · have := Rat.mul_le_mul_of_nonneg_left h1 hx
    simpa using this

/-- Deductible VAT of one acquisition, on the day the right is exercised.

Art. 299 alin. (1): "Pentru exercitarea dreptului de deducere a taxei, persoana impozabila trebuie sa
indeplineasca urmatoarele conditii: a) pentru taxa datorata sau achitata, aferenta bunurilor care i-au fost
ori urmeaza sa ii fie livrate ori serviciilor care i-au fost ori urmeaza sa ii fie prestate in beneficiul
sau de catre o persoana impozabila, sa detina o factura emisa in conformitate cu prevederile art. 319"

`documentHeld` is the caller's finding that the document Art. 299 alin. (1) lit. a)-f) requires for this
kind of acquisition is held; without it the deduction cannot be exercised. `prorata` is consulted only for
a mixed or unknown destination. -/
def deductible297_300 (d : Day) (inputVat : Rat) (dest : Option Destination) (documentHeld : Option Bool)
    (prorata : Verdict (Fin 101)) : Verdict Rat :=
  gate [Para.a297_4, Para.a299_1, Para.a300_3, Para.a300_4, Para.a300_5] d <|
    match documentHeld, dest with
    | none, _ => .blocked Para.a299_1.missing
    | some false, _ => .value 0
    | some true, none => .blocked Para.a297_4.missing
    | some true, some .deductibleOperations => .value inputVat
    | some true, some .nonDeductibleOperations => .value 0
    | some true, some .mixedOrUnknown => vmap (pctOf inputVat) prorata

theorem vmap_eq_value {α β : Type} (f : α → β) (v : Verdict α) (r : β) (h : vmap f v = .value r) :
    ∃ x, v = .value x ∧ r = f x := by
  cases v with
  | value x => exact ⟨x, rfl, by simp [vmap] at h; exact h.symm⟩
  | ask q y n => simp [vmap] at h
  | blocked b => simp [vmap] at h

/-- Whatever the destination, documents and pro rata, the deduction stays within 0..input VAT. -/
theorem t300_deduction_within_input_vat (d : Day) (x : Rat) (dest : Option Destination)
    (doc : Option Bool) (pr : Verdict (Fin 101)) (r : Rat) (hx : 0 ≤ x)
    (h : deductible297_300 d x dest doc pr = .value r) : 0 ≤ r ∧ r ≤ x := by
  have h' := gate_eq_value _ _ _ _ h
  split at h'
  · cases h'
  · cases h'; exact ⟨Rat.le_refl, hx⟩
  · cases h'
  · cases h'; exact ⟨hx, Rat.le_refl⟩
  · cases h'; exact ⟨Rat.le_refl, hx⟩
  · obtain ⟨p, _, rfl⟩ := vmap_eq_value _ _ _ h'
    exact pctOf_bounds x p hx

theorem t300_deduction_by_destination :
    deductible297_300 (ymd 2026 6 1) 21000 (some .deductibleOperations) (some true) (.value 0) =
      .value 21000 ∧
    deductible297_300 (ymd 2026 6 1) 21000 (some .nonDeductibleOperations) (some true) (.value 100) =
      .value 0 ∧
    deductible297_300 (ymd 2026 6 1) 21000 (some .mixedOrUnknown) (some true)
      (prorata300 (ymd 2026 12 31) 7501 2499) = .value 15960 ∧
    deductible297_300 (ymd 2026 6 1) 21000 (some .deductibleOperations) (some false) (.value 0) =
      .value 0 ∧
    deductible297_300 (ymd 2026 6 1) 21000 none (some true) (.value 0) =
      .blocked (.missing [.historicalText 297 4]) := by decide +kernel

/-- An intra-Community supply exempt under Art. 294 confers full deduction on the acquisitions used for it. -/
theorem t294_ics_gives_full_deduction :
    vbind (treatmentUnder294 (icsExempt294 (ymd 2026 6 1) goodIcs) (.taxable .standard)) (fun t =>
      deductible297_300 (ymd 2026 6 1) 21000 (some (Destination.ofTreatment t)) (some true) (.value 0)) =
      .value 21000 := by decide +kernel

/-- Facts for Art. 298; `vehicleId` names the vehicle in the exclusive-business-use question.

Art. 298 alin. (1): "Prin exceptie de la prevederile art. 297 se limiteaza la 50% dreptul de deducere a
taxei aferente cumpararii, achizitiei intracomunitare, importului, inchirierii sau leasingului de vehicule
rutiere motorizate si a taxei aferente cheltuielilor legate de vehiculele aflate in proprietatea sau in
folosinta persoanei impozabile, in cazul in care vehiculele nu sunt utilizate exclusiv in scopul
activitatii economice."

Art. 298 alin. (2): "Restrictia prevazuta la alin. (1) nu se aplica vehiculelor rutiere motorizate avand o
masa totala maxima autorizata care depaseste 3.500 kg sau mai mult de 9 scaune, inclusiv scaunul
soferului."

Art. 298 alin. (3): "Prevederile alin. (1) nu se aplica urmatoarelor categorii de vehicule rutiere
motorizate: a) vehiculele utilizate exclusiv pentru servicii de urgenta, servicii de paza si protectie si
servicii de curierat; b) vehiculele utilizate de agentii de vanzari si de achizitii; c) vehiculele
utilizate pentru transportul de persoane cu plata, inclusiv pentru serviciile de taximetrie; d) vehiculele
utilizate pentru prestarea de servicii cu plata, inclusiv pentru instruire de catre scolile de soferi; e)
vehiculele utilizate pentru inchiriere sau a caror folosinta este transmisa in cadrul unui contract de
leasing financiar ori operational; f) vehiculele utilizate ca marfuri in scop comercial."

Art. 298 alin. (4): "In cazul vehiculelor care nu fac obiectul limitarii dreptului de deducere conform
alin. (1) , fiind utilizate exclusiv in scopul activitatii economice, precum si a celor exceptate de la
limitarea deducerii potrivit alin. (3) , se vor aplica regulile generale de deducere stabilite la art. 297
si art. 299-301 ." -/
structure VehicleFacts where
  vehicleId : Nat
  over3500kgOrMoreThan9Seats : Option Bool
  exceptedUse298_3 : Option Bool
deriving DecidableEq, Repr

/-- The part of a road vehicle's input VAT that enters the general deduction rules. Exclusive business
    use is the open-textured `Question.exclusiveBusinessUse`: yes keeps 100%, no keeps 50%. -/
def vehicleDeductibleVat298 (d : Day) (inputVat : Rat) (v : VehicleFacts) : Verdict Rat :=
  gate [Para.a298_1, Para.a298_2, Para.a298_3, Para.a298_4] d <|
    match v.over3500kgOrMoreThan9Seats, v.exceptedUse298_3 with
    | some true, _ => .value inputVat
    | _, some true => .value inputVat
    | some false, some false =>
      .ask (.exclusiveBusinessUse v.vehicleId) (.value inputVat) (.value (inputVat / 2))
    | a, b =>
      .blocked (.missing ((if a.isNone then [Para.a298_2.key] else []) ++
        (if b.isNone then [Para.a298_3.key] else [])))

theorem t298_vehicle_limitation :
    vehicleDeductibleVat298 (ymd 2026 6 1) 21000 ⟨7, some false, some false⟩ =
      .ask (.exclusiveBusinessUse 7) (.value 21000) (.value 10500) ∧
    vehicleDeductibleVat298 (ymd 2026 6 1) 21000 ⟨7, some true, none⟩ = .value 21000 ∧
    vehicleDeductibleVat298 (ymd 2026 6 1) 21000 ⟨7, none, some true⟩ = .value 21000 ∧
    vehicleDeductibleVat298 (ymd 2026 6 1) 21000 ⟨7, none, none⟩ =
      .blocked (.missing [.historicalText 298 2, .historicalText 298 3]) := by decide +kernel

/-- A mixed-use passenger car feeds both answers of the question into the deduction rules. -/
theorem t298_vehicle_then_destination :
    vbind (vehicleDeductibleVat298 (ymd 2026 6 1) 21000 ⟨7, some false, some false⟩) (fun base =>
      deductible297_300 (ymd 2026 6 1) base (some .deductibleOperations) (some true) (.value 0)) =
      .ask (.exclusiveBusinessUse 7) (.value 21000) (.value 10500) := by decide +kernel

/-- Every answer Art. 298 can give stays within 0..input VAT. -/
theorem t298_every_answer_within_input_vat (d : Day) (x : Rat) (v : VehicleFacts) (hx : 0 ≤ x) :
    EveryValue (fun r => 0 ≤ r ∧ r ≤ x) (vehicleDeductibleVat298 d x v) := by
  have hhalf : 0 ≤ x / 2 ∧ x / 2 ≤ x := by constructor <;> grind
  unfold vehicleDeductibleVat298
  apply gate_every
  split <;> simp [EveryValue, hx, hhalf]

/-- Whether a payment has been made. -/
inductive Payment where
  | paidOn (d : Day)
  | unpaid
deriving DecidableEq, Repr

/-- Art. 297 alin. (1): "Dreptul de deducere ia nastere la momentul exigibilitatii taxei."

Art. 297 alin. (2): "Dreptul de deducere a TVA aferente achizitiilor efectuate de o persoana impozabila de
la o persoana impozabila care aplica sistemul TVA la incasare conform prevederilor art. 282 alin. (3)-(8)
este amanat pana la data la care taxa aferenta bunurilor si serviciilor care i-au fost livrate/prestate a
fost platita furnizorului/prestatorului sau."

`cashAccountingInvolved` is the caller's finding that alin. (2) or (3) defers this acquisition (alin. (3)
excludes intra-Community acquisitions, imports and reverse charge). The result is the day the right
arises, or `none` while it is deferred. -/
def deductionRightArises297 (exigibility : Day) (cashAccountingInvolved : Option Bool)
    (payment : Option Payment) : Verdict (Option Day) :=
  match cashAccountingInvolved with
  | none => .blocked Para.a297_2.missing
  | some false => gate [Para.a297_1] exigibility (.value (some exigibility))
  | some true =>
    match payment with
    | none => .blocked Para.a297_2.missing
    | some .unpaid => .value none
    | some (.paidOn p) => gate [Para.a297_1, Para.a297_2] p (.value (some p))

theorem t297_deduction_timing :
    deductionRightArises297 (ymd 2026 5 10) (some false) none = .value (some (ymd 2026 5 10)) ∧
    deductionRightArises297 (ymd 2026 5 10) (some true) (some (.paidOn (ymd 2026 9 2))) =
      .value (some (ymd 2026 9 2)) ∧
    deductionRightArises297 (ymd 2026 5 10) (some true) (some .unpaid) = .value none ∧
    deductionRightArises297 (ymd 2026 5 10) (some true) none =
      .blocked (.missing [.historicalText 297 2]) := by decide +kernel

/-- Art. 300 alin. (14): "La sfarsitul anului, persoanele impozabile cu regim mixt trebuie sa ajusteze taxa
dedusa provizoriu, cu exceptia prevazuta la alin. (13) , astfel: a) din taxa de dedus determinata
definitiv, conform alin. (12) , se scade taxa dedusa intr-un an, determinata pe baza de pro rata
provizorie;" -/
def yearEndAdjustment300 (totalDeductibleVat : Rat) (definitive : Fin 101) (deductedProvisionally : Rat) :
    Rat :=
  pctOf totalDeductibleVat definitive - deductedProvisionally

/-- 100,000 lei of VAT on mixed acquisitions, 70% deducted provisionally, definitive pro rata 76%
    (75.01% rounded up): 6,000 lei more is deducted at year end. -/
theorem t300_year_end_adjustment :
    vmap (fun p => yearEndAdjustment300 10000000 p 7000000) (prorata300 (ymd 2026 12 31) 7501 2499) =
      .value 600000 := by decide +kernel

/-! ## 9. Art. 305: adjustment of deducted VAT on capital goods -/

/-- Art. 305 alin. (2): "Taxa deductibila aferenta bunurilor de capital, in conditiile in care nu se aplica
regulile privind livrarea catre sine sau prestarea catre sine, se ajusteaza, in situatiile prevazute la
alin. (4) lit. a)-d) : a) pe o perioada de 5 ani, pentru bunurile de capital achizitionate sau fabricate,
altele decat cele prevazute la lit. b) ; b) pe o perioada de 20 de ani, pentru constructia sau achizitia
unui bun imobil, precum si pentru transformarea sau modernizarea unui bun imobil, daca valoarea fiecarei
transformari sau modernizari este de cel putin 20% din valoarea totala a bunului imobil/partii de bun
imobil dupa transformare sau modernizare." -/
inductive AdjustmentPeriod where
  | fiveYears
  | twentyYears
deriving DecidableEq, Repr

def AdjustmentPeriod.years : AdjustmentPeriod → Nat
  | .fiveYears => 5
  | .twentyYears => 20

/-- A capital good with the year that opens its adjustment period.

Art. 305 alin. (3): "Perioada de ajustare incepe: a) de la data de 1 ianuarie a anului in care bunurile au
fost achizitionate sau fabricate, pentru bunurile de capital mentionate la alin. (2) lit. a) , daca acestea
au fost achizitionate sau fabricate dupa data aderarii; b) de la data de 1 ianuarie a anului in care
bunurile sunt receptionate, pentru bunurile de capital prevazute la alin. (2) lit. b) , care sunt
construite"

and "c) de la data de 1 ianuarie a anului in care bunurile au fost achizitionate, pentru bunurile de
capital prevazute la alin. (2) lit. b)" and "d) de la data de 1 ianuarie a anului in care bunurile sunt
folosite pentru prima data dupa transformare sau modernizare" (Art. 305 alin. (3)). -/
inductive CapitalGood where
  | acquiredOrManufactured (year : Int)
  | immovableConstructed (receptionYear : Int)
  | immovableAcquired (acquisitionYear : Int)
  | immovableTransformation (firstUseYear : Int) (worksBani valueAfterBani : Nat)
deriving DecidableEq, Repr

/-- `none` when the item is not a capital good: Art. 305 alin. (1): "operatiunile de transformare sau
    modernizare a bunurilor imobile/partilor de bunuri imobile, exclusiv reparatiile ori lucrarile de
    intretinere a acestora ... cu conditia ca valoarea fiecarei transformari sau modernizari sa fie de cel
    putin 20% din valoarea bunului imobil/partii de bun imobil dupa transformare/modernizare." -/
def CapitalGood.period : CapitalGood → Option AdjustmentPeriod
  | .acquiredOrManufactured _ => some .fiveYears
  | .immovableConstructed _ | .immovableAcquired _ => some .twentyYears
  | .immovableTransformation _ works after => if after ≤ 5 * works then some .twentyYears else none

def CapitalGood.startYear : CapitalGood → Int
  | .acquiredOrManufactured y | .immovableConstructed y | .immovableAcquired y
  | .immovableTransformation y _ _ => y

/-- The event that triggers the adjustment.

Art. 305 alin. (5): "a) pentru cazurile prevazute la alin. (4) lit. a) , ajustarea se efectueaza in
cadrul perioadei de ajustare prevazute la alin. (2) , pentru o cincime sau, dupa caz, o douazecime din taxa
dedusa initial, pentru fiecare an in care apare o modificare a destinatiei de utilizare." and "Prin
exceptie, in cazul trecerii persoanei impozabile de la regimul normal de taxare la regimul de scutire
pentru intreprinderile mici prevazut la art. 310 , precum si in cazul livrarii bunului de capital in regim
de scutire conform art. 292 , ajustarea deducerii se face o singura data pentru intreaga perioada de
ajustare ramasa, incluzand anul in care apare modificarea destinatiei de utilizare;" and "d) pentru
cazurile prevazute la alin. (4) lit. d) , ajustarea se efectueaza in perioada fiscala in care intervine
evenimentul care genereaza ajustarea si se realizeaza pentru toata taxa aferenta perioadei ramase din
perioada de ajustare, incluzand anul in care apare obligatia ajustarii;" (Art. 305 alin. (5)). -/
inductive Adjustment305Event where
  | useChange
  | switchToSmeOrExemptSupply
  | ceasesToExist
deriving DecidableEq, Repr

/-- Amount of deducted VAT adjusted for the event in the year of `eventDate`. Outside the adjustment
    period, and for items that are not capital goods, nothing is adjusted under Art. 305. -/
def adjustment305 (g : CapitalGood) (initialDeducted : Rat) (ev : Adjustment305Event)
    (eventDate : CivilDate) : Verdict Rat :=
  if !eventDate.valid then .blocked (.outOfScope BlockId.invalidDate) else
  gate [Para.a305_1, Para.a305_2, Para.a305_3, Para.a305_5] eventDate.day <|
    match g.period with
    | none => .value 0
    | some p =>
      let s := g.startYear
      let n : Int := p.years
      if eventDate.y < s ∨ s + n ≤ eventDate.y then .value 0
      else
        match ev with
        | .useChange => .value (initialDeducted / (p.years : Rat))
        | .switchToSmeOrExemptSupply | .ceasesToExist =>
          .value (initialDeducted * ((s + n - eventDate.y : Int) : Rat) / (p.years : Rat))

/-- A laptop bought in 2024 with 10,000 lei deducted (period 2024-2028); a building acquired in 2020 with
    400,000 lei deducted (period 2020-2039). -/
theorem t305_fifths_and_twentieths :
    adjustment305 (.acquiredOrManufactured 2024) 1000000 .useChange ⟨2026, 9, 1⟩ = .value 200000 ∧
    adjustment305 (.acquiredOrManufactured 2024) 1000000 .ceasesToExist ⟨2026, 9, 1⟩ = .value 600000 ∧
    adjustment305 (.acquiredOrManufactured 2024) 1000000 .useChange ⟨2029, 1, 1⟩ = .value 0 ∧
    adjustment305 (.immovableAcquired 2020) 40000000 .useChange ⟨2026, 9, 1⟩ = .value 2000000 ∧
    adjustment305 (.immovableAcquired 2020) 40000000 .switchToSmeOrExemptSupply ⟨2026, 9, 1⟩ =
      .value 28000000 ∧
    adjustment305 (.immovableAcquired 2020) 40000000 .useChange ⟨2039, 12, 31⟩ = .value 2000000 ∧
    adjustment305 (.immovableAcquired 2020) 40000000 .useChange ⟨2040, 1, 1⟩ = .value 0 := by
  decide +kernel

theorem t305_transformation_twenty_percent :
    (CapitalGood.immovableTransformation 2026 200000 1000000).period = some .twentyYears ∧
    (CapitalGood.immovableTransformation 2026 199999 1000000).period = none ∧
    adjustment305 (.immovableTransformation 2026 199999 1000000) 100 .useChange ⟨2027, 1, 1⟩ =
      .value 0 ∧
    adjustment305 (.acquiredOrManufactured 2014) 100 .useChange ⟨2016, 6, 1⟩ =
      .blocked (.missing [.historicalText 305 5]) := by decide +kernel

/-- In the first year of the period the one-off adjustment takes back the whole initial deduction. -/
theorem t305_one_off_in_first_year_is_everything (g : CapitalGood) (p : AdjustmentPeriod) (x : Rat)
    (e : CivilDate) (hp : g.period = some p) (hv : e.valid = true) (hy : e.y = g.startYear)
    (hd : ymd 2017 1 1 ≤ e.day) :
    adjustment305 g x .ceasesToExist e = .value x := by
  have hs1 : ¬ e.day < ymd 2016 1 1 := by
    have h0 : ymd 2016 1 1 ≤ ymd 2017 1 1 := by decide +kernel
    exact Int.not_lt.mpr (Int.le_trans h0 hd)
  have hs2 : ¬ e.day < ymd 2017 1 1 := Int.not_lt.mpr hd
  have hpos : (0 : Int) < (p.years : Int) := by cases p <;> decide
  have hne : (p.years : Rat) ≠ 0 := by cases p <;> decide
  simp only [adjustment305, gate, hv, hp, Para.a305_1, Para.a305_2, Para.a305_3, Para.a305_5]
  simp [hs1, hs2, hy]
  have hnot : ¬ (g.startYear + (p.years : Int) ≤ g.startYear) := by omega
  simp only [hnot, ↓reduceIte]
  congr 1
  cases p <;> simp [AdjustmentPeriod.years] <;> grind

/-- Art. 300 alin. (15): "In cazul bunurilor de capital, definite conform art. 305 alin. (1) , pentru care
taxa s-a dedus pe baza de pro rata definitiva, ajustarile din anii ulteriori iau in considerare o cincime,
pentru bunurile mobile, sau o douazecime, pentru bunurile imobile, dupa cum urmeaza: 1. taxa deductibila
initiala se imparte la 5 sau la 20; 2. rezultatul calculului efectuat conform pct. 1 se inmulteste cu pro
rata definitiva prevazuta la alin. (8) , aferenta fiecaruia dintre urmatorii 4 sau 19 ani; 3. taxa dedusa
initial, conform pro ratei definitive, se imparte la 5 sau la 20; 4. rezultatele calculelor efectuate
conform pct. 2 si 3 se compara, iar diferenta in plus sau in minus reprezinta ajustarea de efectuat" -/
def prorataCapitalAdjustment300 (p : AdjustmentPeriod) (initialDeductibleVat initialDeducted : Rat)
    (yearProrata : Fin 101) : Rat :=
  pctOf (initialDeductibleVat / (p.years : Rat)) yearProrata - initialDeducted / (p.years : Rat)

/-- A building with 200,000 lei VAT, 60% deducted at the start; a later year at 80% pro rata gives
    +2,000 lei, a year at 50% gives -1,000 lei. -/
theorem t300_15_capital_good_prorata :
    prorataCapitalAdjustment300 .twentyYears 20000000 12000000 80 = 200000 ∧
    prorataCapitalAdjustment300 .twentyYears 20000000 12000000 50 = -100000 := by decide +kernel


/-! ## 10. Art. 307 and Art. 331: who pays, domestic reverse charge -/

/-- Facts for Art. 307 alin. (2).

Art. 307 alin. (2): "Taxa este datorata de orice persoana impozabila, inclusiv de catre persoana juridica
neimpozabila inregistrata in scopuri de TVA conform art. 316 sau 317 , care este beneficiar al serviciilor
care au locul prestarii in Romania conform art. 278 alin. (2) si care sunt furnizate de catre o persoana
impozabila care nu este stabilita pe teritoriul Romaniei sau nu este considerata a fi stabilita pentru
respectivele prestari de servicii pe teritoriul Romaniei conform prevederilor art. 266 alin. (2) si care
nu aplica regimul pentru micile intreprinderi in Romania prevazut la art. 310^2 , chiar daca este
inregistrata in Romania conform art. 316 alin. (4) sau (6) ." -/
structure Art307s2Facts where
  placeInRomaniaUnder278_2 : Option Bool
  supplierEstablishedInRomania : Option Bool
  supplierApplies310s2 : Option Bool
  customerTaxableOrRegisteredLegalPerson : Option Bool
deriving DecidableEq, Repr

def customerLiable307_2 (d : Day) (f : Art307s2Facts) : Verdict Bool :=
  gate [Para.a307_2] d <|
    allOf [(f.placeInRomaniaUnder278_2, Para.a307_2), (f.supplierEstablishedInRomania.map (!·), Para.a307_2),
           (f.supplierApplies310s2.map (!·), Para.a307_2),
           (f.customerTaxableOrRegisteredLegalPerson, Para.a307_2)]

/-- The goods and services of Art. 331 alin. (2), one constructor per letter.

Art. 331 alin. (2): "Operatiunile pentru care se aplica taxarea inversa sunt: a) livrarea urmatoarelor
categorii de bunuri: 1. deseuri feroase si neferoase" and "b) livrarea de masa lemnoasa si materiale
lemnoase" and "c) livrarea de cereale si plante tehnice" and "d) transferul de certificate de emisii de
gaze cu efect de sera" and "e) livrarea de energie electrica catre un comerciant persoana impozabila" and
"f) transferul de certificate verzi" and "g) constructiile, astfel cum sunt definite la art. 292 alin. (2)
lit. f) pct. 2 , partile de constructie si terenurile de orice fel, pentru a caror livrare se aplica
regimul de taxare prin efectul legii sau prin optiune; h) livrarile de aur de investitii" and "i)
furnizarile de telefoane mobile" and "j) furnizarile de dispozitive cu circuite integrate" and "k)
furnizarile de console de jocuri, tablete PC si laptopuri." and "l) livrarea de gaze naturale catre un
comerciant persoana impozabila" (Art. 331 alin. (2)). -/
inductive Art331Item where
  | wasteAndScrap
  | timber
  | cerealsAndTechnicalPlants
  | greenhouseGasCertificates
  | electricityToTrader
  | greenCertificates
  | buildingsAndLandTaxed
  | investmentGold
  | mobilePhones
  | integratedCircuitDevices
  | consolesTabletsLaptops
  | naturalGasToTrader
deriving DecidableEq, Repr

/-- Art. 331 alin. (6): "Prevederile alin. (2) lit. c)-f) si i)-l) se aplica pana la data de 31 decembrie
2030 inclusiv." -/
def Art331Item.hasArt331Sunset : Art331Item → Bool
  | .cerealsAndTechnicalPlants | .greenhouseGasCertificates | .electricityToTrader | .greenCertificates
  | .mobilePhones | .integratedCircuitDevices | .consolesTabletsLaptops | .naturalGasToTrader => true
  | .wasteAndScrap | .timber | .buildingsAndLandTaxed | .investmentGold => false

/-- Art. 331 alin. (7): "Pentru livrarea bunurilor prevazute la alin. (2) lit. i)-k) se aplica taxarea
inversa numai daca valoarea bunurilor livrate, exclusiv TVA, inscrise intr-o factura, este mai mare sau
egala cu 22.500 lei." -/
def Art331Item.needsInvoiceThreshold : Art331Item → Bool
  | .mobilePhones | .integratedCircuitDevices | .consolesTabletsLaptops => true
  | _ => false

/-- Facts for Art. 331.

Art. 331 alin. (1): "Prin exceptie de la prevederile art. 307 alin. (1) , in cazul operatiunilor
taxabile, persoana obligata la plata taxei este beneficiarul pentru operatiunile prevazute la alin. (2) .
Conditia obligatorie pentru aplicarea taxarii inverse este ca atat furnizorul, cat si beneficiarul sa fie
inregistrati in scopuri de TVA conform art. 316 ."

Art. 331 alin. (5): "Prevederile prezentului articol se aplica numai pentru livrarile de bunuri/prestarile
de servicii in interiorul tarii." -/
structure Art331Facts where
  item : Art331Item
  domesticSupply : Option Bool
  supplierRegistered316 : Option Bool
  customerRegistered316 : Option Bool
  invoiceValueExclVatBani : Option Nat
deriving DecidableEq, Repr

def reverseCharge331 (d : Day) (f : Art331Facts) : Verdict Bool :=
  gate [Para.a331_1, Para.a331_2, Para.a331_5, Para.a331_6, Para.a331_7] d <|
    if f.item.hasArt331Sunset && decide (ymd 2031 1 1 ≤ d) then .value false
    else
      let invoiceCondition : Option Bool :=
        if f.item.needsInvoiceThreshold then f.invoiceValueExclVatBani.map (fun v => decide (2250000 ≤ v))
        else some true
      allOf [(f.domesticSupply, Para.a331_5), (f.supplierRegistered316, Para.a331_1),
             (f.customerRegistered316, Para.a331_1), (invoiceCondition, Para.a331_7)]

inductive Payer where
  | supplier
  | customer
deriving DecidableEq, Repr

/-- Art. 307 alin. (1): "Persoana obligata la plata taxei pe valoarea adaugata, daca aceasta este datorata
in conformitate cu prevederile prezentului titlu, este persoana impozabila care efectueaza livrari de
bunuri sau prestari de servicii, cu exceptia cazurilor pentru care beneficiarul este obligat la plata
taxei conform alin. (2)-(6) si art. 331 ."

`otherCustomerLiability` is the caller's finding under alin. (3)-(6), which are not modelled. Any
customer liability that is established decides; otherwise all must be known to be absent. -/
def payer307 (d : Day) (alin2 art331 : Verdict Bool) (otherCustomerLiability : Option Bool) :
    Verdict Payer :=
  gate [Para.a307_1] d <|
    let other : Verdict Bool :=
      match otherCustomerLiability with
      | none => .blocked Para.a307_1.missing
      | some b => .value b
    match alin2, art331, other with
    | .value true, _, _ | _, .value true, _ | _, _, .value true => .value .customer
    | .value false, .value false, .value false => .value .supplier
    | .value false, .value false, w => vmap (fun _ => Payer.supplier) w
    | .value false, w, _ => vmap (fun _ => Payer.supplier) w
    | w, _, _ => vmap (fun _ => Payer.supplier) w

def laptops (v : Nat) : Art331Facts := ⟨.consolesTabletsLaptops, some true, some true, some true, some v⟩

theorem t331_reverse_charge_lists_and_limits :
    reverseCharge331 (ymd 2026 6 1) (laptops 2250000) = .value true ∧
    reverseCharge331 (ymd 2026 6 1) (laptops 2249999) = .value false ∧
    reverseCharge331 (ymd 2026 12 31) (laptops 3000000) = .value true ∧
    reverseCharge331 (ymd 2027 1 1) (laptops 3000000) = .value true ∧
    reverseCharge331 (ymd 2030 12 31) (laptops 3000000) = .value true ∧
    reverseCharge331 (ymd 2031 1 1) (laptops 3000000) = .value false ∧
    reverseCharge331 (ymd 2031 1 1) ⟨.wasteAndScrap, some true, some true, some true, none⟩ = .value true ∧
    reverseCharge331 (ymd 2026 6 1) ⟨.timber, some true, some true, some false, none⟩ = .value false ∧
    reverseCharge331 (ymd 2026 6 1) ⟨.mobilePhones, some true, some true, some true, none⟩ =
      .blocked (.missing [.historicalText 331 7]) ∧
    reverseCharge331 (ymd 2022 12 31) ⟨.timber, some true, some true, some true, none⟩ =
      .blocked (.missing [.historicalText 331 2]) := by decide +kernel

theorem t307_who_pays :
    payer307 (ymd 2026 6 1) (.value false) (reverseCharge331 (ymd 2026 6 1) (laptops 2250000)) none =
      .value .customer ∧
    payer307 (ymd 2026 6 1)
      (customerLiable307_2 (ymd 2026 6 1) ⟨some true, some false, some false, some true⟩)
      (.value false) (some false) = .value .customer ∧
    payer307 (ymd 2026 6 1) (.value false) (.value false) (some false) = .value .supplier ∧
    payer307 (ymd 2026 6 1) (.value false) (.value false) none =
      .blocked (.missing [.historicalText 307 1]) ∧
    customerLiable307_2 (ymd 2026 6 1) ⟨some true, some false, some true, none⟩ = .value false := by
  decide +kernel

/-! ## 11. Art. 310 and Art. 310^2: special exemption for small enterprises -/

/-- Art. 310 alin. (1): "Persoana impozabila stabilita in Romania conform art. 266 alin. (2) lit. a) , a
carei cifra de afaceri anuala, declarata sau realizata, nu depaseste plafonul de 395.000 lei, poate aplica
scutirea de taxa, denumita in continuare regim special de scutire, pentru operatiunile prevazute la
art. 268 alin. (1) , cu exceptia livrarilor intracomunitare de mijloace de transport noi, scutite conform
art. 294 alin. (2) lit. b) ."

The paragraph's amendment note is dated 2025-09-01; earlier days block. -/
def smeThresholdBani : Nat := 39500000

def smeThreshold310 (d : Day) : Verdict Nat := gate [Para.a310_1] d (.value smeThresholdBani)

/-- How a transaction counts toward the Art. 310 alin. (2) turnover.

Art. 310 alin. (2): "Prin exceptie, nu se cuprind in cifra de afaceri prevazuta la alin. (1) livrarile de
active fixe corporale, astfel cum sunt definite la art. 266 alin. (1) pct. 3 , si cesiunea/transferul de
active necorporale, efectuate de persoana impozabila." -/
inductive TurnoverKind where
  | qualifying
  | tangibleFixedAssetDisposal
  | intangibleAssetTransfer
deriving DecidableEq, Repr

structure SmeTxn where
  day : Day
  bani : Nat
  kind : TurnoverKind
deriving DecidableEq, Repr

def SmeTxn.counted (t : SmeTxn) : Nat :=
  match t.kind with
  | .qualifying => t.bani
  | .tangibleFixedAssetDisposal | .intangibleAssetTransfer => 0

/-- Index and day of the first transaction after which the running turnover `acc` exceeds `threshold`. -/
def firstExceedingFrom (threshold acc i : Nat) : List SmeTxn → Option (Nat × Day)
  | [] => none
  | t :: ts =>
    if threshold < acc + t.counted then some (i, t.day)
    else firstExceedingFrom threshold (acc + t.counted) (i + 1) ts

def chronological : List SmeTxn → Bool
  | t :: u :: rest => decide (t.day ≤ u.day) && chronological (u :: rest)
  | _ => true

/-- Consequences of exceeding the threshold.

Art. 310 alin. (6): "Persoana impozabila care aplica regimul special de scutire si a carei cifra de
afaceri, prevazuta la alin. (2) , depaseste plafonul de scutire prevazut la alin. (1) trebuie sa solicite
inregistrarea in scopuri de TVA, conform art. 316 , cel tarziu la data depasirii plafonului. Regimul normal
de taxare se aplica din data depasirii plafonului prevazut la alin. (1) , incepand cu tranzactia care
conduce la depasirea plafonului." -/
structure SmeExceeding where
  firstTaxedTxnIndex : Nat
  registrationRequestDeadline : Day
deriving DecidableEq, Repr

/-- The calendar year's transactions, in chronological order. `none` means the threshold is not exceeded. -/
def smeExceeding310 (yearTxns : List SmeTxn) : Verdict (Option SmeExceeding) :=
  if !chronological yearTxns then .blocked (.outOfScope BlockId.unorderedTransactions)
  else
    match yearTxns with
    | [] => .value none
    | first :: _ =>
      gate [Para.a310_1, Para.a310_2, Para.a310_6] first.day <|
        .value ((firstExceedingFrom smeThresholdBani 0 0 yearTxns).map fun (i, d) => ⟨i, d⟩)

def smeYear : List SmeTxn :=
  [⟨ymd 2026 2 10, 30000000, .qualifying⟩, ⟨ymd 2026 5 14, 20000000, .tangibleFixedAssetDisposal⟩,
   ⟨ymd 2026 6 20, 9500000, .qualifying⟩, ⟨ymd 2026 7 1, 100, .qualifying⟩]

/-- 300,000 + 95,000 lei of qualifying turnover equals the threshold and does not exceed it (the 200,000
    lei fixed-asset sale does not count); the 1 leu sale on 2026-07-01 exceeds it. -/
theorem t310_exceeding_transaction :
    smeThreshold310 (ymd 2026 1 1) = .value 39500000 ∧
    smeThreshold310 (ymd 2025 8 31) = .blocked (.missing [.historicalText 310 1]) ∧
    smeExceeding310 smeYear = .value (some ⟨3, ymd 2026 7 1⟩) ∧
    smeExceeding310 (smeYear.take 3) = .value none ∧
    smeExceeding310 smeYear.reverse = .blocked (.outOfScope BlockId.unorderedTransactions) ∧
    smeExceeding310 [⟨ymd 2025 8 29, 100, .qualifying⟩, ⟨ymd 2025 9 2, 39500000, .qualifying⟩] =
      .blocked (.missing [.historicalText 310 1, .historicalText 310 2, .historicalText 310 6]) := by
  decide +kernel

/-- Soundness: a detected exceeding means the counted turnover really exceeds the threshold. -/
theorem t310_exceeding_sound (thr acc i j : Nat) (dd : Day) (ts : List SmeTxn)
    (h : firstExceedingFrom thr acc i ts = some (j, dd)) : thr < acc + (ts.map SmeTxn.counted).sum := by
  induction ts generalizing acc i with
  | nil => simp [firstExceedingFrom] at h
  | cons t ts ih =>
    simp only [firstExceedingFrom] at h
    split at h
    · simp only [List.map_cons, List.sum_cons]
      omega
    · have := ih (acc + t.counted) (i + 1) h
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Completeness: starting within the threshold, whenever the counted turnover exceeds it, the exceeding
    is detected. -/
theorem t310_exceeding_complete (thr acc i : Nat) (ts : List SmeTxn) (hacc : acc ≤ thr)
    (h : thr < acc + (ts.map SmeTxn.counted).sum) : (firstExceedingFrom thr acc i ts).isSome := by
  induction ts generalizing acc i with
  | nil => simp at h; omega
  | cons t ts ih =>
    simp only [firstExceedingFrom]
    split
    · rfl
    · apply ih
      · omega
      · simp only [List.map_cons, List.sum_cons] at h
        omega

/-- Facts for Art. 310^2, turnovers in euro-cents (Union) and bani (Romania).

Art. 310^2 alin. (1): "O persoana impozabila care are sediul activitatii economice intr-un alt stat membru
poate aplica regimul special de scutire pentru mici intreprinderi in Romania pentru livrarile de bunuri si
prestarile de servicii efectuate in Romania, daca sunt indeplinite urmatoarele conditii: a) cifra de
afaceri anuala la nivelul Uniunii Europene nu depaseste 100.000 euro, in anul in care solicita acordarea
scutirii si in anul calendaristic precedent; b) valoarea livrarilor de bunuri si a prestarilor de servicii
efectuate in Romania nu depaseste plafonul de scutire de TVA prevazut la art. 310 alin. (1) , in anul in
care solicita acordarea scutirii si in anul calendaristic precedent."

Art. 310^2 alin. (2): "Persoana impozabila prevazuta la alin. (1) aplica regimul special de scutire pentru
intreprinderi mici in Romania daca a notificat statul membru de stabilire ca intentioneaza sa aplice
scutirea in Romania, dupa cum urmeaza: a) de la data la care statul membru de stabilire i-a comunicat
codul individual de identificare mentionat la art. 284 alin. (3) lit. b) din Directiva 112, in cazul
notificarii prealabile;" -/
structure Art310s2Facts where
  unionTurnoverCurrentYearEurCents : Option Nat
  unionTurnoverPriorYearEurCents : Option Nat
  romaniaSuppliesCurrentYearBani : Option Nat
  romaniaSuppliesPriorYearBani : Option Nat
  identifierCommunicatedOrConfirmed : Option Bool
deriving DecidableEq, Repr

def crossBorderSme310s2 (d : Day) (f : Art310s2Facts) : Verdict Bool :=
  gate [Para.a310s2_1, Para.a310s2_2, Para.a310_1] d <|
    let eu (x : Option Nat) : Option Bool := x.map (fun c => decide (c ≤ 10000000))
    let ro (x : Option Nat) : Option Bool := x.map (fun b => decide (b ≤ smeThresholdBani))
    allOf [(eu f.unionTurnoverCurrentYearEurCents, Para.a310s2_1),
           (eu f.unionTurnoverPriorYearEurCents, Para.a310s2_1),
           (ro f.romaniaSuppliesCurrentYearBani, Para.a310s2_1),
           (ro f.romaniaSuppliesPriorYearBani, Para.a310s2_1),
           (f.identifierCommunicatedOrConfirmed, Para.a310s2_2)]

theorem t310s2_union_threshold :
    crossBorderSme310s2 (ymd 2026 6 1) ⟨some 10000000, some 10000000, some 39500000, some 0, some true⟩ =
      .value true ∧
    crossBorderSme310s2 (ymd 2026 6 1) ⟨some 10000001, none, none, none, none⟩ = .value false ∧
    crossBorderSme310s2 (ymd 2026 6 1) ⟨some 0, some 0, some 39500001, some 0, some true⟩ = .value false ∧
    crossBorderSme310s2 (ymd 2026 6 1) ⟨some 0, some 0, some 0, some 0, none⟩ =
      .blocked (.missing [.historicalText 31002 2]) ∧
    crossBorderSme310s2 (ymd 2025 6 1) ⟨some 0, some 0, some 0, some 0, some true⟩ =
      .blocked (.missing [.historicalText 31002 1, .historicalText 31002 2, .historicalText 310 1]) := by
  decide +kernel

/-! ## 12. Art. 316: registration for VAT purposes -/

/-- The situation that triggers registration.

Art. 316 alin. (1): "Persoana impozabila care are sediul activitatii economice in Romania si realizeaza
sau intentioneaza sa realizeze o activitate economica ce implica operatiuni taxabile, scutite de taxa pe
valoarea adaugata cu drept de deducere, cu locul in Romania, trebuie sa solicite inregistrarea in scopuri
de TVA la organul fiscal competent, dupa cum urmeaza: a) inainte de realizarea unor astfel de operatiuni,
in urmatoarele cazuri: 1. daca declara ca urmeaza sa realizeze o cifra de afaceri care depaseste plafonul
de scutire prevazut la art. 310 alin. (1) , cu privire la regimul special de scutire pentru intreprinderile
mici; 2. daca declara ca urmeaza sa realizeze o cifra de afaceri inferioara plafonului de scutire prevazut
la art. 310 alin. (1) , dar opteaza pentru aplicarea regimului normal de taxa; b) daca in cursul unui an
calendaristic depaseste plafonul de scutire prevazut la art. 310 alin. (1) , cel tarziu la data depasirii
plafonului; c) daca cifra de afaceri realizata in cursul unui an calendaristic este inferioara plafonului
de scutire prevazut la art. 310 alin. (1) , dar opteaza pentru aplicarea regimului normal de taxa;"

Art. 316 alin. (4): "O persoana impozabila care nu este stabilita in Romania conform art. 266 alin. (2) si
nici inregistrata in scopuri de TVA in Romania conform prezentului articol va solicita inregistrarea in
scopuri de TVA la organele fiscale competente pentru operatiuni realizate pe teritoriul Romaniei care dau
drept de deducere a taxei" and "inainte de efectuarea respectivelor operatiuni, cu exceptia situatiilor in
care persoana obligata la plata taxei este beneficiarul, conform art. 307 alin. (2)-(6) si a situatiei in
care persoana impozabila aplica regimul special de scutire prevazut la art. 310^2 ." (Art. 316 alin. (4)). -/
inductive RegistrationCase where
  | declaresTurnoverAboveThreshold (firstOperation : Day)
  | exceedsThreshold (exceedDay : Day)
  | optsForNormalRegime (requestDay : Day)
  | notEstablished (firstOperation requestDay : Day) (applies310s2 : Option Bool)
deriving DecidableEq, Repr

inductive RequestDeadline where
  | strictlyBefore (d : Day)
  | noLaterThan (d : Day)
  | atOwnOption
deriving DecidableEq, Repr

/-- Art. 316 alin. (1^1): "In cazul in care o persoana este obligata sa solicite inregistrarea in conditiile
alin. (1) , (2) , (4) sau (6) ori opteaza pentru inregistrare conform alin. (4) , inregistrarea respectivei
persoane se va considera valabila incepand cu: a) data inregistrarii fiscale, in cazul prevazut la alin.
(1) lit. a) ." and "b) data depasirii plafonului de scutire prevazut la art. 310 alin. (1) , in cazurile
prevazute la alin. (1) lit. b)" and "c) data solicitarii, in cazurile prevazute la alin. (1) lit. c) si d)
; d) a 5-a zi urmatoare celei in care persoana impozabila solicita inregistrarea in scopuri de TVA potrivit
alin. (2) , (4) si (6) , daca nu aplica regimul special de scutire prevazut la art. 310^2 ;"
(Art. 316 alin. (1^1)). -/
inductive ValidFrom where
  | day (d : Day)
  | fiscalRegistrationDate
deriving DecidableEq, Repr

structure Registration where
  deadline : RequestDeadline
  validFrom : ValidFrom
deriving DecidableEq, Repr

/-- `none` when there is no obligation to register (a non-established person under Art. 310^2). -/
def registration316 (c : RegistrationCase) : Verdict (Option Registration) :=
  match c with
  | .declaresTurnoverAboveThreshold op =>
    gate [Para.a316_1, Para.a316_1s1] op (.value (some ⟨.strictlyBefore op, .fiscalRegistrationDate⟩))
  | .exceedsThreshold e => gate [Para.a316_1, Para.a316_1s1] e (.value (some ⟨.noLaterThan e, .day e⟩))
  | .optsForNormalRegime r => gate [Para.a316_1, Para.a316_1s1] r (.value (some ⟨.atOwnOption, .day r⟩))
  | .notEstablished op r a =>
    gate [Para.a316_1s1, Para.a316_4] r <|
      match a with
      | none => .blocked (.missing [Para.a316_4.key])
      | some true => .value none
      | some false => .value (some ⟨.strictlyBefore op, .day (r + 5)⟩)

theorem t316_registration_deadlines :
    registration316 (.exceedsThreshold (ymd 2026 7 1)) =
      .value (some ⟨.noLaterThan (ymd 2026 7 1), .day (ymd 2026 7 1)⟩) ∧
    registration316 (.notEstablished (ymd 2026 4 1) (ymd 2026 3 2) (some false)) =
      .value (some ⟨.strictlyBefore (ymd 2026 4 1), .day (ymd 2026 3 7)⟩) ∧
    registration316 (.notEstablished (ymd 2026 4 1) (ymd 2026 3 2) (some true)) = .value none ∧
    registration316 (.declaresTurnoverAboveThreshold (ymd 2026 4 1)) =
      .value (some ⟨.strictlyBefore (ymd 2026 4 1), .fiscalRegistrationDate⟩) ∧
    registration316 (.exceedsThreshold (ymd 2025 8 20)) =
      .blocked (.missing [.historicalText 316 1, .historicalText 316 101]) := by decide +kernel

/-- Art. 310 alin. (6) and Art. 316 alin. (1) lit. b) agree: exceeding the SME threshold on 2026-07-01
    means requesting registration no later than that day, valid from that day. -/
theorem t310_316_exceeding_to_registration :
    vbind (smeExceeding310 smeYear) (fun o =>
      match o with
      | none => .value none
      | some e => registration316 (.exceedsThreshold e.registrationRequestDeadline)) =
      .value (some ⟨.noLaterThan (ymd 2026 7 1), .day (ymd 2026 7 1)⟩) := by decide +kernel

/-! ## 13. Art. 322: tax period -/

inductive TaxPeriod where
  | month
  | quarter
deriving DecidableEq, Repr

/-- Art. 322 alin. (1): "Perioada fiscala este luna calendaristica."

Art. 322 alin. (2): "Prin exceptie de la prevederile alin. (1) , perioada fiscala este trimestrul
calendaristic pentru persoana impozabila care in cursul anului calendaristic precedent a realizat o cifra
de afaceri din operatiuni taxabile si/sau scutite cu drept de deducere si/sau neimpozabile in Romania
conform art. 275 si 278 , dar care dau drept de deducere conform art. 297 alin. (4) lit. b) , care nu a
depasit plafonul de 100.000 euro al carui echivalent in lei se calculeaza conform normelor metodologice, cu
exceptia situatiei in care persoana impozabila a efectuat in cursul anului calendaristic precedent una sau
mai multe achizitii intracomunitare de bunuri."

The Code does not say which exchange rate converts EUR 100,000: the methodological norms do, and they are
outside the corpus. `normsRate` is that rate; without it the comparison is an unresolved reference. -/
def threshold322 (normsRate : Option BnrRate) : Verdict Nat :=
  match normsRate with
  | none => .blocked (.unresolvedRef BlockId.norms322)
  | some r => .value (eur100kInBani r)

def taxPeriod322 (d : Day) (priorYearTurnoverBani : Option Nat) (priorYearIntraCommunityAcquisition : Option Bool)
    (normsRate : Option BnrRate) : Verdict TaxPeriod :=
  gate [Para.a322_1, Para.a322_2] d <|
    let withinThreshold : Verdict Bool :=
      match priorYearTurnoverBani with
      | none => .blocked Para.a322_2.missing
      | some t => vmap (fun thr => decide (t ≤ thr)) (threshold322 normsRate)
    match priorYearIntraCommunityAcquisition, withinThreshold with
    | some true, _ => .value .month
    | _, .value false => .value .month
    | some false, .value true => .value .quarter
    | none, .value true => .blocked Para.a322_2.missing
    | _, w => vmap (fun _ => TaxPeriod.month) w

/-- Art. 322 alin. (3): "Persoana impozabila care se inregistreaza in cursul anului trebuie sa declare, cu
ocazia inregistrarii conform art. 316 , cifra de afaceri pe care preconizeaza sa o realizeze in perioada
ramasa pana la sfarsitul anului calendaristic. Daca cifra de afaceri estimata nu depaseste plafonul
prevazut la alin. (2) , recalculat corespunzator numarului de luni ramase pana la sfarsitul anului
calendaristic, persoana impozabila va depune deconturi trimestriale in anul inregistrarii."

The text does not say whether the month of registration counts as remaining; `monthsRemaining` is the
caller's count. The comparison `estimate <= threshold * months / 12` is done exactly. -/
def taxPeriodNewRegistrant322 (d : Day) (estimatedRemainingTurnoverBani : Option Nat) (monthsRemaining : Nat)
    (normsRate : Option BnrRate) : Verdict TaxPeriod :=
  gate [Para.a322_1, Para.a322_2, Para.a322_3] d <|
    if monthsRemaining = 0 ∨ 12 < monthsRemaining then .blocked (.outOfScope BlockId.monthsRemaining322)
    else
      match estimatedRemainingTurnoverBani with
      | none => .blocked Para.a322_3.missing
      | some est =>
        vmap (fun thr => if est * 12 ≤ thr * monthsRemaining then TaxPeriod.quarter else .month)
          (threshold322 normsRate)

def rate49748 : BnrRate := ⟨49748, by decide⟩

theorem t322_tax_period :
    threshold322 (some rate49748) = .value 49748000 ∧
    taxPeriod322 (ymd 2026 1 1) (some 40000000) (some false) (some rate49748) = .value .quarter ∧
    taxPeriod322 (ymd 2026 1 1) (some 49748000) (some false) (some rate49748) = .value .quarter ∧
    taxPeriod322 (ymd 2026 1 1) (some 49748001) (some false) (some rate49748) = .value .month ∧
    taxPeriod322 (ymd 2026 1 1) (some 40000000) (some false) none =
      .blocked (.unresolvedRef BlockId.norms322) ∧
    taxPeriod322 (ymd 2026 1 1) (some 40000000) none (some rate49748) =
      .blocked (.missing [.historicalText 322 2]) := by decide +kernel

/-- An intra-Community acquisition in the preceding year forces the month, whatever else is unknown. -/
theorem t322_intra_community_acquisition_forces_month (d : Day) (t : Option Nat) (r : Option BnrRate)
    (hd : codeInForceDay ≤ d) : taxPeriod322 d t (some true) r = .value .month := by
  have h : ¬ d < ymd 2016 1 1 := Int.not_lt.mpr hd
  simp [taxPeriod322, gate, Para.a322_1, Para.a322_2, h]

theorem t322_new_registrant_prorated :
    taxPeriodNewRegistrant322 (ymd 2026 7 1) (some 24874000) 6 (some rate49748) = .value .quarter ∧
    taxPeriodNewRegistrant322 (ymd 2026 7 1) (some 24874001) 6 (some rate49748) = .value .month ∧
    taxPeriodNewRegistrant322 (ymd 2026 7 1) (some 1) 0 (some rate49748) =
      .blocked (.outOfScope BlockId.monthsRemaining322) := by decide +kernel

/-! ## 14. Cross-checks against `RoFiscal.L3.VATDirectiveBridge` -/

/-- The standard rate agrees with the L3 bridge on every day, blocked days included. -/
theorem t291_standard_agrees_with_L3 (d : Day) :
    vmap Rate.toRat (RoFiscal.L3.VATDirectiveBridge.vatRateOnVerdict .standard d) = rateOn291 .standard d := by
  have e19 : Rate.toRat (RoFiscal.L3.VATDirectiveBridge.pctRate 19) = 19 / 100 := by decide +kernel
  have e21 : Rate.toRat (RoFiscal.L3.VATDirectiveBridge.pctRate 21) = 21 / 100 := by decide +kernel
  simp only [RoFiscal.L3.VATDirectiveBridge.vatRateOnVerdict, RoFiscal.L3.VATDirectiveBridge.vatRateOn,
    RoFiscal.L3.VATDirectiveBridge.vatRateMinValidDay, RoFiscal.L3.VATDirectiveBridge.vatTransitionDay,
    rateOn291, rates2025Start, rateChangeDay, RateClass.para]
  by_cases h1 : d < ymd 2025 1 1
  · simp [h1, vmap]
  · by_cases h2 : d < ymd 2025 8 1
    · simp [h1, h2, vmap, e19]
    · simp [h1, h2, vmap, e21]

/-- From 2025-01-01 the reduced rate agrees with the L3 `reduced9to11` track. Before that both block,
    L3 on alin. (1) and this module on alin. (2), the paragraph that carries the reduced rate. -/
theorem t291_reduced_agrees_with_L3 (d : Day) (hd : ymd 2025 1 1 ≤ d) :
    vmap Rate.toRat (RoFiscal.L3.VATDirectiveBridge.vatRateOnVerdict .reduced9to11 d) = rateOn291 .reduced d := by
  have e9 : Rate.toRat (RoFiscal.L3.VATDirectiveBridge.pctRate 9) = 9 / 100 := by decide +kernel
  have e11 : Rate.toRat (RoFiscal.L3.VATDirectiveBridge.pctRate 11) = 11 / 100 := by decide +kernel
  have h1 : ¬ d < ymd 2025 1 1 := Int.not_lt.mpr hd
  simp only [RoFiscal.L3.VATDirectiveBridge.vatRateOnVerdict, RoFiscal.L3.VATDirectiveBridge.vatRateOn,
    RoFiscal.L3.VATDirectiveBridge.vatRateMinValidDay, RoFiscal.L3.VATDirectiveBridge.vatTransitionDay,
    rateOn291, rates2025Start, rateChangeDay]
  by_cases h2 : d < ymd 2025 8 1
  · simp [h1, h2, vmap, e9]
  · simp [h1, h2, vmap, e11]

/-- The SME threshold and its first day agree with the L3 bridge. -/
theorem t310_threshold_agrees_with_L3 :
    smeThresholdBani = RoFiscal.L3.VATDirectiveBridge.roSmeThresholdBani ∧
    Para.a310_1.since = RoFiscal.L3.VATDirectiveBridge.roSme395kEffectiveDay := by decide +kernel

/-- With every fact known, Art. 310^2 eligibility agrees with the L3 bridge's Boolean predicate. -/
theorem t310s2_agrees_with_L3 (d : Day) (hd : ymd 2025 9 1 ≤ d) (cur prior roCur roPrior : Nat) (ex : Bool) :
    crossBorderSme310s2 d ⟨some cur, some prior, some roCur, some roPrior, some ex⟩ =
      .value (RoFiscal.L3.VATDirectiveBridge.roCrossBorderSmeEligible prior cur roPrior roCur ex) := by
  have h : ¬ d < ymd 2025 9 1 := Int.not_lt.mpr hd
  simp only [crossBorderSme310s2, gate, Para.a310s2_1, Para.a310s2_2, Para.a310_1, allOf,
    RoFiscal.L3.VATDirectiveBridge.roCrossBorderSmeEligible, RoFiscal.L3.VATDirectiveBridge.euSmeUnionCapEurCents,
    RoFiscal.L3.VATDirectiveBridge.roSmeThresholdBani, smeThresholdBani]
  cases ex <;> by_cases h1 : cur ≤ 10000000 <;> by_cases h2 : prior ≤ 10000000 <;>
    by_cases h3 : roCur ≤ 39500000 <;> by_cases h4 : roPrior ≤ 39500000 <;> simp [h, h1, h2, h3, h4]

end RoFiscal.BlindTitleVIIOpus
