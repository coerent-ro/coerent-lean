-- ABOUTME: Implements Fiscal Code Title IX Arts. 455, 456, 458, 459, 463, 464, and 465 (building & land general rules, fee proration, exemptions incl. the greenhouse 50% reduction, individual non-res/mixed building rules, and land governance/corporate exception).
-- ABOUTME: Pins all 51 active statutory leaves against RoFiscal.Generated.CF.T10.tree with explicit pendingEvidence/notApplicable outcomes, universal Lean proofs, and zero regressions to protected Title IX rows.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Resolve.Resolve
import RoFiscal.Articles.Art489_495s2
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.LocalTaxes
import RoFiscal.Parameters.LocalTypes

namespace RoFiscal.Articles.TitleIX_X

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Parameters.LocalTaxes

/-!
## Shared Title IX Coverage, Rounding, Rate-Validation & Building-Relief Primitives

Owned by `Art455_465`, kept in `namespace RoFiscal.Articles.TitleIX_X` to preserve exact wire
and catalog fully-qualified names.
-/

/-- Require an optional factual input, blocking with `.missing [key]` if omitted. -/
def requireInputFact (key : FactKey) : Option α → Verdict α
  | none   => .blocked (.missing [key])
  | some a => .value a

/-- Require an optional `Rat` value within `[lo, hi]`, blocking `.missing [key]` if omitted or `.conflict` if out of range. -/
def requireInBandFact (code : Nat) (key : FactKey) (lo hi : Rat) (opt : Option Rat) : Verdict Rat :=
  match opt with
  | none => .blocked (.missing [key])
  | some v => if v < lo || hi < v then .blocked (.conflict code code) else .value v

/-- Require an optional factual input, blocking with `.disputed code` if omitted. -/
def requireDisputedFact (code : Nat) : Option α → Verdict α
  | none   => .blocked (.disputed code)
  | some a => .value a

/-- Require an optional `Rat` value within `[lo, hi]`, blocking `.disputed` if missing or `.conflict` if out of range. -/
def requireInBand (code : Nat) (lo hi : Rat) (opt : Option Rat) : Verdict Rat :=
  match opt with
  | none => .blocked (.disputed code)
  | some v => if v < lo || hi < v then .blocked (.conflict code code) else .value v

/-- The first fiscal year whose amounts the stored Title IX text sets. `Legea nr. 239/2025 art. XII` and
    `OUG nr. 78/2025 art. I` rewrote the tables of `Arts. 457, 465, 470` from 1 January 2026, and the corpus
    holds no earlier wording of them. -/
def firstCoveredTaxYear : Nat := 2026

/-- 1 January of `firstCoveredTaxYear`. -/
def firstCoveredDay : Day := ymd firstCoveredTaxYear 1 1

/-- The dated values of a local tax start on the first covered day. -/
theorem dated_values_start_on_first_covered_day :
    councilSupplementaryRate.earliest.first = firstCoveredDay ∧
    buildingRateFloorYear.earliest.first = firstCoveredDay ∧
    greenhouseBuildingTaxReduction.earliest.first = firstCoveredDay := by
  decide +kernel

/-- Whether the lei amounts of the Code apply unchanged in a fiscal year. `Art. 491(1)` excepts the tables of
    `Arts. 457, 465(4), (7), 470(2), (3^1)` from the 2026 indexation, and `OUG nr. 52/2026 art. II alin. (1)`
    stops the indexation of `Arts. 457, 465, 470(2), (3^1)` for 2027. From 2028 `Art. 491(1^1)` indexes them
    by an inflation rate that is not published, so the year is blocked as a pending act. -/
def evalCodeAmountsYear (taxYear : Nat) : Verdict Unit :=
  if taxYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else match localTaxInflationRate.on (ymd taxYear 1 1) with
    | .pendingAct day => .blocked (.pendingAct localTaxInflationRate.name day)
    | _ => .value ()

/-- The first fiscal year with a supplementary rate: `OUG nr. 52/2026 art. II alin. (2)` creates it
    "pentru anul fiscal 2027". -/
private def councilSupplementFirstYear : Nat := 2027

/-- The supplementary rate of a fiscal year over a tax of `Arts. 457, 465, 470(2), (3^1)`
    (`OUG nr. 52/2026 art. II alin. (2)`). A year before `councilSupplementFirstYear` has none and reads no
    parameter. For 2027 no council decision is stored, so the rate the taxpayer gives stands in: zero, or the
    inflation rate of that year. Any other rate is blocked as `.conflict 522026 2`. -/
def evalCouncilSupplement (taxYear : Nat) (givenRate : Option Rate := none) : Verdict Rat :=
  Core.Verdict.bind (evalCodeAmountsYear taxYear) fun _ =>
    if taxYear < councilSupplementFirstYear then .value 0 else
    let day := ymd taxYear 1 1
    Core.Verdict.bind (councilSupplementaryRate.evalOr givenRate day) fun rate =>
      match localTaxInflationRate.on day with
      | .inForce inflation _ =>
          if rate.toRat == 0 || rate.toRat == inflation.toRat then .value rate.toRat
          else .blocked (.conflict 522026 2)
      | _ => .value rate.toRat

/-- A tax of `Arts. 457, 465, 470` with the supplementary rate of the council. The tax before the rate is an
    intermediate calculation, so it keeps its first two decimals (`HG 1/2016 Titlul IX pct. 11 lit. n)
    (ii)–(iv)`), and the rounding to whole lei comes after the rate, as after a majoration of `Art. 489`. -/
def applyCouncilSupplement (tax supplement : Rat) : Rat :=
  if supplement == 0 then tax else RoFiscal.Articles.TitleIX_Rem.trunc2Decimals tax * (1 + supplement)

/-- `Art. 460(10)` in the wording of `OUG nr. 52/2026 art. I`, in force from 11 December 2026
    (`art. XV alin. (1)`): from then the rate of a company's building has a floor too. -/
def companyRateFloorFirstDay : Day := ymd 2026 12 11

/-- The first covered year keeps the amounts of the Code. -/
theorem first_covered_year_keeps_code_amounts : evalCodeAmountsYear 2026 = .value () := by
  decide +kernel

/-- Distinguishes unknown delivery/filing status from established non-delivery and dated delivery. -/
inductive Delivery where
  | unknown
  | never
  | onDay (day : Day)
deriving DecidableEq, Repr

/-- Evaluate whether a statutory notice or filing was delivered on or before `cutoff`. -/
def evalTimely (code : Nat) (cutoff : Day) : Delivery → Verdict Bool
  | .unknown => .blocked (.disputed code)
  | .never   => .value false
  | .onDay d => .value (decide (d ≤ cutoff))

/-- Statutory building rate band endpoints for Title IX (`Arts. 457(1), 458(1), 460(1)–(2)`). -/
def rateResMin              : Rat := 8 / 10000     -- 0.08% (Arts. 457(1), 460(1))
def rateResMax              : Rat := 20 / 10000    -- 0.20% (Arts. 457(1), 460(1))
def rateNonResMin           : Rat := 2 / 1000      -- 0.20% (Arts. 458(1), 460(2))
def rateNonResMax           : Rat := 13 / 1000     -- 1.30% (Arts. 458(1), 460(2))

/-- Validate a local building tax rate against its statutory `[lo, hi]` band and the rate floor of
    `Art. 457(1^1)` / `Art. 458(2)` (`D01` fix) and, from `companyRateFloorFirstDay`, of `Art. 460(10)`.
    A rate under the floor is blocked as `.conflict code floorYear`. -/
def validateBuildingRate (residential individual : Bool) (c : CouncilRate)
    (taxYear : Nat := firstCoveredTaxYear) : Verdict Rat :=
  let code := if individual then (if residential then 4571 else 4581) else 46010
  let lo := if residential then rateResMin else rateNonResMin
  let hi := if residential then rateResMax else rateNonResMax
  Core.Verdict.bind (requireInBand code lo hi c.currentRate) fun r =>
    if individual || companyRateFloorFirstDay ≤ ymd taxYear 1 1 then
      Core.Verdict.bind (buildingRateFloorYear.eval (ymd taxYear 1 1)) fun floorYear =>
        Core.Verdict.bind (requireDisputedFact code c.prior2025Rate) fun old =>
          if old < 0 || r < old then .blocked (.conflict code floorYear)
          else .value r
    else
      .value r

/-- Validate a local building tax rate against its statutory `[lo, hi]` band and rate floor, emitting exact
    `FactKey.inputFact` paths when either rate is missing. -/
def validateBuildingRateFacts (residential individual : Bool) (c : CouncilRate)
    (curKey priorKey : FactKey) (taxYear : Nat := firstCoveredTaxYear) : Verdict Rat :=
  let code := if individual then (if residential then 4571 else 4581) else 46010
  let lo := if residential then rateResMin else rateNonResMin
  let hi := if residential then rateResMax else rateNonResMax
  Core.Verdict.bind (requireInBandFact code curKey lo hi c.currentRate) fun r =>
    if individual || companyRateFloorFirstDay ≤ ymd taxYear 1 1 then
      Core.Verdict.bind (buildingRateFloorYear.eval (ymd taxYear 1 1)) fun floorYear =>
        Core.Verdict.bind (requireInputFact priorKey c.prior2025Rate) fun old =>
          if old < 0 || r < old then .blocked (.conflict code floorYear)
          else .value r
    else
      .value r

/-- Exact whole-leu half-up rounding (`HG 1/2016 pct. 11 lit. n)` & `pct. 114`, `B1` fix):
    fractions `< 50 bani` round down, fractions `≥ 50 bani` round up (magnitude-symmetric on negatives). -/
def roundHalfUpLei (q : Rat) : Int :=
  Core.roundHalfUpUnit q

/-- Helper: `roundHalfUpLei q ≥ 0` whenever `q ≥ 0`. -/
theorem roundHalfUpLei_nonneg (q : Rat) (hq : 0 ≤ q) : 0 ≤ roundHalfUpLei q :=
  Core.roundHalfUpUnit_nonneg hq

/-- The first fiscal year of the declaration and payment terms. `Arts. 462, 467, 472` were last amended on
    24 December 2020, and the corpus and its working-day calendar hold nothing before 1 January 2025. -/
def instalmentsFirstCoveredYear : Int := 2025

/-- The first fiscal year of `Arts. 456(1^1), 464(1^1), 469(1^1)`: "se aplică, începând cu data de 1 ianuarie a
    anului fiscal". The wording of `OUG nr. 52/2026 art. I pct. 2, 8, 10`, in force from 11 December 2026, was
    replaced from 19 December 2026 by `OUG nr. 54/2026 art. 10 alin. (1) pct. 14-16`, so no fiscal year started
    under it. -/
def exemptionDocumentsFirstYear : Nat := 2027

/-- The first fiscal year of `Art. 464(2)(m)` in the wording of `OUG nr. 52/2026 art. I pct. 9`, in force from
    11 December 2026: the land under the monuments "prevăzute la art. 456 alin. (2) lit. s)". -/
def art464MonumentReferenceFirstYear : Nat := 2027

/-- Whether a mandatory exemption of `Arts. 456(1), 464(1), 469(1)` needs documents filed for the fiscal year
    (`Arts. 456(1^1), 464(1^1), 469(1^1)`, second sentence, `OUG nr. 54/2026 art. 10 alin. (1) pct. 14-16`):
    - `.coveredByEarlierExemption`: the person was exempt before on documents filed with the local tax office, "se
      mențin condițiile care au stat la baza acordării scutirii, iar documentele justificative sunt în continuare
      valabile";
    - `.notRequiredByLaw`: "potrivit legii, scutirea se aplică fără a fi necesară depunerea de documente
      justificative";
    - `.fileForTheYear`: every other person;
    - `.noValidDocumentsFiled`: such a person who lodged no documents valid for the year by the first payment term. -/
inductive ExemptionDocumentFilingKind where
  | fileForTheYear
  | coveredByEarlierExemption
  | notRequiredByLaw
  | noValidDocumentsFiled
deriving DecidableEq, Repr

/-- The days on which the supporting documents of a mandatory exemption of `Arts. 456(1), 464(1), 469(1)` were
    issued and lodged, and whether the law asks for them. `none` is a fact nobody stated. -/
structure ExemptionDocuments where
  issued : Option Day := none
  lodged : Option Day := none
  filing : Option ExemptionDocumentFilingKind := none
deriving DecidableEq, Repr

/-- The facts of `documents` that nobody stated. -/
def ExemptionDocuments.missingFacts (documents : ExemptionDocuments) (filingFact issuedFact lodgedFact : FactKey) :
    List FactKey :=
  (if documents.filing.isNone then [filingFact] else []) ++
  (if documents.issued.isNone then [issuedFact] else []) ++
  (if documents.lodged.isNone then [lodgedFact] else [])

/-- The first payment term of a fiscal year, moved to the next working day (`CPF Art. 75`, `CPC Art. 181(2)`): 31 March
    (`Arts. 462(1), (4^1), 467(1), (4^1), 472(1)`), and for the building or land charge of public property under a
    contract of at most one year "data de 25 inclusiv a lunii următoare fiecărei luni din perioada de valabilitate a
    contractului" (`Arts. 462(5), (6), 467(5), (6)`), counted from the first month of the contract in the year. A
    contract of at most one year that starts after the year, or on 1 January of the year before or earlier, covers no
    day of the year and is `.conflict 4625 45611`. -/
def evalFirstPaymentTerm (taxYear : Nat) (publicPropertyContractStart : Option Day := none) : Verdict Day :=
  match publicPropertyContractStart with
  | none => RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd taxYear 3 31)
  | some start =>
      if ymd taxYear 12 31 < start || start ≤ ymd ((taxYear : Int) - 1) 1 1 then .blocked (.conflict 4625 45611)
      else
        let (year, month, _) := Core.dayToYmd (if start < ymd taxYear 1 1 then ymd taxYear 1 1 else start)
        RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict
          (if month == 12 then ymd (year + 1) 1 25 else ymd year (month + 1) 25)

/-- Whether the documents keep a mandatory exemption in a fiscal year from `exemptionDocumentsFirstYear`. It applies from
    1 January to "persoanelor care dețin documente justificative emise până la data de 31 decembrie
    a anului fiscal anterior și care sunt depuse ... până la primul termen de plată" (`Art. 456(1^1)`, and in the
    same words `464(1^1)`, `469(1^1)`), unless the person need not file for the year (`ExemptionDocumentFilingKind`).
    The term is `evalFirstPaymentTerm`. Documents in time are enough without `filing`. One late day decides on its own,
    but only for a person who must file, so it is blocked by `whenUnstated` until `filing` is stated.
    A person who must file and has no such documents by that term is not one of the persons to whom the exemption
    applies. The paragraphs give a late filing no effect from a later month, as `Arts. 456(2^8), 464(2^8), 469(2^3)` do
    for the disability reductions ("în funcție de luna în care acestea au fost depuse"). A filing before the issue is `.outOfScope 45611`. -/
private def evalDocumentsKeepExemption (whenUnstated : Blocker) (taxYear : Nat) (documents : ExemptionDocuments)
    (publicPropertyContractStart : Option Day) : Verdict Bool :=
  match documents.filing with
  | some .coveredByEarlierExemption | some .notRequiredByLaw => .value true
  | some .noValidDocumentsFiled => .value false
  | filing =>
      if documents.issued.isNone && documents.lodged.isNone then .blocked whenUnstated
      else Core.Verdict.bind (evalFirstPaymentTerm taxYear publicPropertyContractStart) fun firstTerm =>
        if documents.lodged.any (fun lodged => documents.issued.any (lodged < ·)) then .blocked (.outOfScope 45611)
        else if documents.issued.any (ymd ((taxYear : Int) - 1) 12 31 < ·) || documents.lodged.any (firstTerm < ·) then
          if filing.isNone then .blocked whenUnstated else .value false
        else if documents.issued.isSome && documents.lodged.isSome then .value true
        else .blocked whenUnstated

/-- `result`, the taxable multiplier of a mandatory exemption, with its documents (`evalDocumentsKeepExemption`). A
    multiplier of 1 grants nothing, so it needs no documents. An exemption lost for want of documents leaves the full tax
    (multiplier 1), also while a fact of its ground is missing. -/
private def exemptionWithDocuments (whenUnstated : Blocker) (taxYear : Nat) (documents : ExemptionDocuments)
    (result : Verdict Rat) (publicPropertyContractStart : Option Day := none) : Verdict Rat :=
  if taxYear < exemptionDocumentsFirstYear then result
  else
    let kept := evalDocumentsKeepExemption whenUnstated taxYear documents publicPropertyContractStart
    match result with
    | .value mult =>
        if mult == 1 then .value 1 else Core.Verdict.bind kept fun isKept => .value (if isKept then mult else 1)
    | .blocked (.missing facts) => if kept == .value false then .value 1 else .blocked (.missing facts)
    | other => other

/-- `exemptionWithDocuments` where an unstated fact is `.disputed 45611`. -/
def withExemptionDocuments (taxYear : Nat) (documents : ExemptionDocuments) (result : Verdict Rat) :
    Verdict Rat :=
  exemptionWithDocuments (.disputed 45611) taxYear documents result

/-- Same as `withExemptionDocuments`, emitting the exact missing `filing`/`issued`/`lodged` input facts when omitted. -/
def withExemptionDocumentsFacts (filingFact issuedFact lodgedFact : FactKey)
    (taxYear : Nat) (documents : ExemptionDocuments) (result : Verdict Rat)
    (publicPropertyContractStart : Option Day := none) : Verdict Rat :=
  exemptionWithDocuments (.missing (documents.missingFacts filingFact issuedFact lodgedFact)) taxYear documents result
    publicPropertyContractStart

/-- `Art. 456(1), (2^4)–(2^6), (3)` building tax reliefs active in 2026 (`D16`, `BL-03`, `BL-04`). -/
inductive BuildingRelief456 where
  | none
  | exemptArt456_1
  | apuseniOrDanubeDeltaDomicile    -- Art. 456(2^4): 50% reduction on domicile building (HG 323/1996 & HG 395/1996)
  | domicileSevereDisability        -- Art. 456(2^5): 50% reduction on domicile building
  | domicileAccentuatedDisability   -- Art. 456(2^6): 25% reduction on domicile building
  | greenhouseSilo (fiscalYear : Int)       -- Art. 456(3), (3^1): the reduction of `greenhouseBuildingTaxReduction`
deriving DecidableEq, Repr

/-- Supporting-document timing for 2026 disability tax reductions (`Arts. 456(2^5)–(2^8)`,
    `464(2^5)–(2^8)`, `469(2^1)–(2^3)`, `OUG 9/2026 Art. VII pts. 2, 4, 5 & Art. XIII` as amended by
    `OUG 17/2026 Art. XVII`, `B6` & `I3` closure):
    - `.fullYearPriorDec31`: disability certificate/documents already valid on Dec 31 of the prior year ->
      full annual reduction (`50%` severe / `25%` accentuated, taxable fraction `1/2` / `3/4`).
    - `.filedInYear filingMonth validEndMonth`: first claimed in `filingMonth ∈ 1..12`, valid through
      `validEndMonth ∈ 1..12` -> relief starts on the 1st of the month following filing (`filingMonth + 1`),
      giving `max(0, validEndMonth - filingMonth)` eligible months out of `12`
      (`taxableFraction = 1 - reduction * (eligibleMonths / 12)`).
    - `.unfiled`: no qualifying documents filed -> `0` eligible months (`taxableFraction = 1`). -/
inductive DisabilityTiming where
  | fullYearPriorDec31
  | filedInYear (filingMonth validEndMonth : Nat)
  | unfiled
deriving DecidableEq, Repr

/-- Exact annual taxable multiplier `1 - baseReduction * (eligibleMonths / 12)` for `OUG 9/2026 Art. XIII`
    + `OUG 17/2026 Art. XVII` disability relief (`B6` & `I3` closure):
    - Omitting `timingOpt` (`none`) blocks cleanly with `.missing [.transitionalAct 45628]`.
    - Invalid months outside `1..12` block cleanly with `.conflict 45628 45628`. -/
def evalDisabilityTaxableMultiplier (baseReduction : Rat) (timingOpt : Option DisabilityTiming) : Verdict Rat :=
  match timingOpt with
  | none => .blocked (.missing [.transitionalAct 45628])
  | some .fullYearPriorDec31 => .value (1 - baseReduction)
  | some .unfiled => .value 1
  | some (.filedInYear filingMonth validEndMonth) =>
      if filingMonth == 0 || filingMonth > 12 || validEndMonth == 0 || validEndMonth > 12 then
        .blocked (.conflict 45628 45628)
      else if validEndMonth ≤ filingMonth then
        .value 1
      else
        let eligibleMonths : Nat := validEndMonth - filingMonth
        .value (1 - baseReduction * ((eligibleMonths : Rat) / 12))

/-- Full-year baseline `Art. 456(1), (2^4)–(2^6), (3)` multiplier (for disability reliefs with mid-year
    `OUG 9/2026` + `OUG 17/2026 Art. XVII` timing, use `evalBuildingReliefMult456`). A greenhouse relief
    keeps the blocker of its schedule for a fiscal year the schedule does not cover. -/
def evalArt456ReliefMultiplier : BuildingRelief456 → Verdict Rat
  | .none                          => .value 1
  | .exemptArt456_1                => .value 0
  | .apuseniOrDanubeDeltaDomicile  => .value (1 / 2)
  | .domicileSevereDisability      => .value (1 / 2)
  | .domicileAccentuatedDisability => .value (3 / 4)
  | .greenhouseSilo fy             =>
      (greenhouseBuildingTaxReduction.eval (ymd fy 1 1)).map fun reduction => 1 - reduction.toRat

/-- A greenhouse relief claimed for 2025 is before coverage instead of a multiplier of 1, and the 2027
    greenhouse is fully exempt. -/
theorem reliefMultiplier456_keeps_greenhouse_coverage :
    evalArt456ReliefMultiplier (.greenhouseSilo 2025) = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalArt456ReliefMultiplier (.greenhouseSilo 2027) = .value 0 := by
  decide +kernel

/-- Timing-aware `Art. 456(1), (2^4)–(2^8), (3)` taxable multiplier (`B6` closure):
    requires explicit `disabilityTiming` whenever `relief` is `.domicileSevereDisability` or
    `.domicileAccentuatedDisability` (blocking cleanly if omitted!). A greenhouse relief claimed for another
    fiscal year than `taxYear` is blocked as `.conflict 456 456`: `Art. 456(3^1)` sets the reduction per year.
    An exemption of `Art. 456(1)` reads its `documents` (`withExemptionDocuments`). -/
def evalBuildingReliefMult456 (taxYear : Nat) (relief : BuildingRelief456)
    (disabilityTiming : Option DisabilityTiming := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  match relief with
  | .none                          => .value 1
  | .exemptArt456_1                => withExemptionDocuments taxYear documents (.value 0)
  | .apuseniOrDanubeDeltaDomicile  => .value (1 / 2)
  | .domicileSevereDisability      => evalDisabilityTaxableMultiplier (1 / 2) disabilityTiming
  | .domicileAccentuatedDisability => evalDisabilityTaxableMultiplier (1 / 4) disabilityTiming
  | .greenhouseSilo fy             =>
      if fy != (taxYear : Int) then .blocked (.conflict 456 456)
      else (greenhouseBuildingTaxReduction.eval (ymd fy 1 1)).map fun reduction => 1 - reduction.toRat

/-- True iff `year` lies strictly in the 5 preceding years (`refYear - 5 ≤ year ≤ refYear - 1`). -/
def inPriorFiveYears (refYear year : Nat) : Bool :=
  decide (refYear - 5 ≤ year ∧ year < refYear)

end RoFiscal.Articles.TitleIX_X

namespace RoFiscal.Articles.Art455_465

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict)
open RoFiscal.Parameters.LocalTaxes (greenhouseBuildingTaxReduction)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T10.tree`)

All 51 active leaves across Fiscal Code Arts. 455, 456, 458, 459, 463, 464, and 465
(Legea 227/2015, 10 Dec 2026 snapshot) pinned and kernel-verified against `RoFiscal.Generated.CF.T10.tree`.
-/

private def art455_465Cites : List Cite := [
  { art := 45500, para :=  100, textSha := 0x200961dc78db21450cc6ef3a430661758d0176b4077d548766ee40d4dde0b131 }, -- 455(1)
  { art := 45500, para :=  200, textSha := 0x916aab11813c0cafbe3725861d6c3890cb1331119c1574d4b86c0c20a45fdab4 }, -- 455(2)
  { art := 45500, para :=  300, textSha := 0x3e7c0de82a1f3717bfc54652bc1382fb3cf9e715ec62a4cebdeca8f57a9596c5 }, -- 455(3)
  { art := 45500, para :=  400, textSha := 0x30102197c7a0939f0319401e93a24a2eb629370fb3f5cc222e65b07cde199f9d }, -- 455(4)
  { art := 45500, para :=  401, textSha := 0xae716512005be10697fe0a966ab9fd0c7857c8c784f8d3d8c4a150266d46d6a3 }, -- 455(4^1)
  { art := 45500, para :=  500, textSha := 0x98cf4bc8e8c9c784c1f41bd990a0b8a6a24e6a3784809c027ceb6f59ad89fc59 }, -- 455(5)
  { art := 45500, para :=  501, textSha := 0x6cb3d12528d9111f80225615c799a5dd5685ed91d25a4d9f8a5645950766a693 }, -- 455(5^1)
  { art := 45500, para :=  600, textSha := 0xb84ba6686ad852d7d4ce0e90f84e0fffed3b3ab42e2b3490906d75c32ff06ab0 }, -- 455(6)
  { art := 45600, para :=  100, textSha := 0x2b5201a3ae53bec00feda680293540e226a27a6036ba11f2bd30a0b8be861a45 }, -- 456(1)
  { art := 45600, para :=  200, textSha := 0x712478191f7a0c4286afe23c1ac965b461814f731874853e278bdafd88bec4a3 }, -- 456(2)
  { art := 45600, para :=  204, textSha := 0x0f4074e2f32c2a886ef66d0bfde53220ba6daa52ea550972592d2d61e7521a96 }, -- 456(2^4)
  { art := 45600, para :=  205, textSha := 0x50dafbfd04601823c68798bd5be225fef4994dcf93f902259d8d7d250a0a09e0 }, -- 456(2^5)
  { art := 45600, para :=  206, textSha := 0x2872669d8b09a096a4edf165e833250ec3872daf418369606c4acfe18d651d49 }, -- 456(2^6)
  { art := 45600, para :=  207, textSha := 0x78b906da1865acf577810f3e7f147ac096a14b1ba787c64ae1e03213e861233b }, -- 456(2^7)
  { art := 45600, para :=  208, textSha := 0xe232915b3b3a7bc202397388d1ad4ca6e5ec6a0502511f27f4eb640c7ad99b22 }, -- 456(2^8)
  { art := 45600, para :=  300, textSha := 0x6b1aa61a5a31f07cb3c557e407a868c453df0b1ac323373446b65617e2a6c79e }, -- 456(3)
  { art := 45600, para :=  400, textSha := 0x8de3955db1babbc842e0e8180f7ff9791f27ac976a99d45870db88b048a9ffc8 }, -- 456(4)
  { art := 45600, para :=  500, textSha := 0x0deb3bb259644267eb19e56b1d58a1c0704472ded48bb433a77f73e4bb91b758 }, -- 456(5)
  { art := 45800, para :=  100, textSha := 0x43149713a6342c85c0260f503e973fd1d1e06c01f623eb89ae0254a9071a3da7 }, -- 458(1)
  { art := 45800, para :=  200, textSha := 0x434e7e23f9ea82c6f5628a6a6e55819e91ed5ffd20d249a659d01a7779859936 }, -- 458(2)
  { art := 45800, para :=  400, textSha := 0xe9b40b032273b98487da8ed66fe1dbef9d3f56ea96e9f03863003e97b9abedf2 }, -- 458(4)
  { art := 45900, para :=  100, textSha := 0x3c2eef227ae9f645f62ce010b90b5b69555affa0853cbbaa7423e6a76c07cece }, -- 459(1)
  { art := 45900, para :=  200, textSha := 0xc9cecb7d4e915267ee490d1de12558d2bb67d9d06d2f04367f957188aa361d8e }, -- 459(2)
  { art := 45900, para :=  300, textSha := 0x8e7f1bc09397a6d3a7935c0e27116eae9c69b6e1f953d015672704f067164c87 }, -- 459(3)
  { art := 46300, para :=  100, textSha := 0xfca12b3a48585683688c7d80cd803fa29b7dd1d7cd310bbe0fca37e8cf3bd9d0 }, -- 463(1)
  { art := 46300, para :=  200, textSha := 0x77d82bab116fa46e882f99511da107c1c93b4f9331af4fe110156c31c2e6743e }, -- 463(2)
  { art := 46300, para :=  300, textSha := 0xc3b4bfa147892dcd263ba0a3ae0e62a3ada26622ee540c4ddcd6344c0bbe3862 }, -- 463(3)
  { art := 46300, para :=  400, textSha := 0x77ff7be06aa1eb1b28b612f6213c2759bf73ff2f7887d693620a72ef4664bd2f }, -- 463(4)
  { art := 46300, para :=  401, textSha := 0x0134126b17b4567a758ead7f96805da3c5457eae3e0ec25724983452117e668c }, -- 463(4^1)
  { art := 46300, para :=  500, textSha := 0x2b8737df2c5bf2186efd393ca5f8f316931d2032d1b9d8657232f20bde10588b }, -- 463(5)
  { art := 46300, para :=  501, textSha := 0x394174012511d7931f6ba454d988d992fd7387b320d63150f9c25be5a3aa0f78 }, -- 463(5^1)
  { art := 46300, para :=  600, textSha := 0x1055228b28a8bc9c4e258af609333cf31de0b3e612e5ccac905c83c398f26f76 }, -- 463(6)
  { art := 46400, para :=  100, textSha := 0xeefbcade40567f2cbf38c1eacef8fabb9a0747cdbcf51f20aa2a4f77e52cb8a8 }, -- 464(1)
  { art := 46400, para :=  200, textSha := 0xb07440b179d25113be380baf98bacb9e37f2953719bbf5a77d127c35e2f10591 }, -- 464(2)
  { art := 46400, para :=  204, textSha := 0xac9335d2594ffe597284ad18a7abb2faa395be9a860e94aca3a4e78a2013e9b5 }, -- 464(2^4)
  { art := 46400, para :=  205, textSha := 0x2e2231c8841bd977de4aaee963169fed97e546de7b0fd384f7e3872770124c18 }, -- 464(2^5)
  { art := 46400, para :=  206, textSha := 0x8a9ece87f15e616b4b992e2f86490e525335081d2dd2659a357cb807c0d57659 }, -- 464(2^6)
  { art := 46400, para :=  207, textSha := 0x8268bbfb104a646f516af60974a05ff03484a8c6bdc458116bf1c2c139902e28 }, -- 464(2^7)
  { art := 46400, para :=  208, textSha := 0x1307893b640971b680d5eac64568a04d5547783b04c16284096da1a304b97946 }, -- 464(2^8)
  { art := 46400, para :=  300, textSha := 0xcc888fc49a336e83053b1bb14f64f8ba254539dfb137be988155933ea56a84f9 }, -- 464(3)
  { art := 46400, para :=  500, textSha := 0xc4eab1c433e679634048f5151ecb1aef1b85db431625c5e9d18531fd51f8c96c }, -- 464(5)
  { art := 46500, para :=  100, textSha := 0x271db1ca7aff0fab8399c14d82b77f52bbc566de446d284976efafc073474e10 }, -- 465(1)
  { art := 46500, para :=  200, textSha := 0x0bb3e58c7743622f17431b7286869d43a3cac57942f334aef810284583318cd8 }, -- 465(2)
  { art := 46500, para :=  300, textSha := 0xa4072f2be82b1e64abd7af9f6abf24bb07a2e4652e1a9c8ba68b68ce4c374a84 }, -- 465(3)
  { art := 46500, para :=  400, textSha := 0xaff27548519e27b9f90967df34fe8422810c92881c2d907e37c522e1a37122f9 }, -- 465(4)
  { art := 46500, para :=  500, textSha := 0xd541292351581cf63a0bbe24f3e3a1ef95daa2737a6a1276c94620496320eafa }, -- 465(5)
  { art := 46500, para :=  600, textSha := 0x1a3d1d2d8419787aea60d4ff4194e016dbf461307dd34afd072d37a1b78cb11d }, -- 465(6)
  { art := 46500, para :=  700, textSha := 0x4840f17c46d71b3a697e58eb401c4d5f26f5b07abc77e8e83abca6e9c07768af }, -- 465(7)
  { art := 46500, para :=  701, textSha := 0x11c7bff2626cc866fbd5f482f1c11504b3169a3bb4c3882203c316d4cabf348f }, -- 465(7^1)
  { art := 46500, para :=  800, textSha := 0x15fe79b6d2d79de2b6acabffde53c2e3cbb3aedb487a20ecdcb526b6c65427c5 }, -- 465(8)
  { art := 46500, para :=  900, textSha := 0xd5fb7236526242dcfb464e1c312123ecc5bc23ba964fa57f887839cfcfb1c7f3 }  -- 465(9)
]

theorem art455_465_cites_count : art455_465Cites.length = 51 := by
  decide +kernel

theorem art455_465_cites_fresh :
    art455_465Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

theorem art455_465_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 45500, para := 100, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Shared Typed Outcomes & Calendar Helpers
-/

inductive Art455BoolStatus where
  | yes
  | no
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art455AmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art455RatioStatus where
  | determined (ratio : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art455YearStatus where
  | determined (year : Nat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

private def optFact {α : Type} (v : Option α) (key : FactKey) : List FactKey :=
  if v.isNone then [key] else []

/-!
## 3. Building & Land General Rules: Tax vs Fee, Budget, Mutual Exclusivity, Switch Refund & Co-Ownership
(`Arts. 455(1)-(3), (5), (5^1), (6)` & `Arts. 463(1)-(3), (5), (5^1), (6)`)
-/

inductive Art455PropertyKind where
  | buildingArt455
  | landArt463
deriving DecidableEq, Repr

inductive Art455OwnershipRegime where
  | privateOwnership
  | stateOrUatDomainConcededOrLeasedToNonPublicEntity
  | stateOrUatDomainUsedByPublicLawEntityOnly
deriving DecidableEq, Repr

inductive Art455FinalUse where
  | neitherEconomicNorRecreational
  | economicOrRecreationalOnlyWithPublicLawEntities
  | otherEconomicOrRecreational
deriving DecidableEq, Repr

inductive Art455LocationKind where
  | communeTownOrMunicipalityOutsideBucharest
  | bucharestSector
deriving DecidableEq, Repr

inductive Art455ObligationKind where
  | annualPropertyTax
  | propertyFee
  | noTaxOrFeePublicUseOnly
  | exemptPublicDomainFinalUse
  | outsideRomanianSitus
  | invalidInput
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art455DebtorBasis where
  | propertyOwner
  | directContractCounterpartyOfPublicEntity
  | concessionaireLesseeAdministratorOrUser
  | noneOrExemptPublicLaw
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art455BudgetDestination where
  | localBudgetCommuneTownOrMunicipality
  | localBudgetBucharestSector
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

structure Art455_463GeneralFacts where
  propertyKind : Art455PropertyKind
  situatedInRomania : Option Bool
  ownershipRegime : Art455OwnershipRegime
  subsequentSubTransferToThirdParty : Option Bool
  publicDomainFinalUse : Option Art455FinalUse
  locationKind : Art455LocationKind
  taxYear : Nat
  annualTaxBaseLei : Option Rat
  coOwnerCount : Option Nat
  individualSharesDeterminable : Option Bool
  individualOwnerShareFraction : Option Rat
  intraYearSwitchFromTaxToFeeOccurred : Option Bool
  feePeriodFractionOfYear : Option Rat
deriving DecidableEq, Repr

structure Art455_463GeneralResult where
  obligationKind : Art455ObligationKind
  debtorBasis : Art455DebtorBasis
  budgetDestination : Art455BudgetDestination
  taxExcludedDuringFeePeriod : Art455BoolStatus
  ownerTaxShareLei : Art455AmountStatus
  intraYearSwitchCompensationOrRefundLei : Art455AmountStatus
  compensationOrRefundYear : Art455YearStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art455_463MissingFacts (f : Art455_463GeneralFacts) (ob : Art455ObligationKind)
    (shareOut compLei : Art455AmountStatus) : List FactKey :=
  if ob == .pendingEvidence then
    if f.situatedInRomania.isNone then [FactKey.inputFact "f_situated_in_romania" []]
    else optFact f.publicDomainFinalUse (FactKey.inputFact "f_public_domain_final_use" [])
  else if shareOut == .pendingEvidence then
    optFact f.annualTaxBaseLei (FactKey.inputFact "f_annual_tax_base_lei" []) ++
    optFact f.coOwnerCount (FactKey.inputFact "f_co_owner_count" []) ++
    (if f.coOwnerCount.any (· > 1) then
      optFact f.individualSharesDeterminable (FactKey.inputFact "f_individual_shares_determinable" []) ++
      (if f.individualSharesDeterminable == some true then
        optFact f.individualOwnerShareFraction (FactKey.inputFact "f_individual_owner_share_fraction" [])
      else [])
    else [])
  else if compLei == .pendingEvidence then
    optFact f.intraYearSwitchFromTaxToFeeOccurred (FactKey.inputFact "f_intra_year_switch_from_tax_to_fee_occurred" []) ++
    (if f.intraYearSwitchFromTaxToFeeOccurred == some true then
      optFact f.annualTaxBaseLei (FactKey.inputFact "f_annual_tax_base_lei" []) ++
      optFact f.feePeriodFractionOfYear (FactKey.inputFact "f_fee_period_fraction_of_year" [])
    else [])
  else []

/-- Art. 464(1)(a) lacks the public-law counterparty exception in Art. 456(1)(a).
    HG 19(A) looks through a sublease to the actual use of the assessed rooms. -/
private def exemptFinalUse (kind : Art455PropertyKind) : Art455FinalUse → Bool
  | .neitherEconomicNorRecreational => true
  | .economicOrRecreationalOnlyWithPublicLawEntities => kind == .buildingArt455
  | .otherEconomicOrRecreational => false

/-- Evaluates `Arts. 455(1)-(3),(5),(5^1),(6)` (buildings) and `Arts. 463(1)-(3),(5),(5^1),(6)` (land):
    - Enforces Romanian situs `(1)`.
    - Distinguishes `impozit` vs `taxa` on state/UAT domain `(2)`, retaining liability on the direct
      contract counterparty to the public-law entity even after subsequent sub-transfers.
    - Routes both `impozit` and `taxa` to the local budget of the commune/town/municipality or the
      specific Bucharest sector `(3)`.
    - Enforces mutual exclusivity of `impozit` during any `taxa` period `(5)`.
    - Computes next-year compensation/refund (`taxYear + 1`) on intra-year tax-to-fee switch `(5^1)`.
    - Applies established co-owner fraction or equal `1 / coOwnerCount` split when individual shares
      cannot be established `(6)`.
    - Coverage is tested first. `Legea nr. 239/2025 art. XII` rewrote `(2)` and `(5^1)` of both articles from
      1 January 2026 (`amendment_events.jsonl`, `id_parA1000508498`, `id_parA1000508500`, `id_parA1000508631`,
      `id_parA1000508633`), so property of the state or of a UAT in Romania is before coverage before
      `firstCoveredTaxYear`. Private property and property outside Romania read `(1)`, `(3)` and `(6)`, which the
      corpus holds from `TitleIX_Rem.storedTextFirstYear`. -/
def evalArt455To463PropertyTaxVsFeeAndBudget (f : Art455_463GeneralFacts) : Verdict Art455_463GeneralResult :=
  if f.taxYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else if f.taxYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear && f.ownershipRegime != .privateOwnership &&
      f.situatedInRomania != some false then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear 1 1))
  else
  .value <|
  let badTax : Bool := match f.annualTaxBaseLei with | some v => decide (v < 0) | none => false
  let badShare : Bool :=
    match f.individualOwnerShareFraction with
    | some s => s ≤ 0 || 1 < s || f.individualSharesDeterminable == some false ||
        (f.coOwnerCount == some 1 && s != 1) || (f.coOwnerCount.any (· > 1) && s == 1)
    | none => false
  let badFeeFrac : Bool :=
    match f.feePeriodFractionOfYear with
    | some r => decide (r ≤ 0) || decide (1 < r)
    | none => false
  let badCoCount : Bool := match f.coOwnerCount with | some n => decide (n == 0) | none => false
  let publicDomain := f.ownershipRegime != .privateOwnership
  if badTax || badShare || badFeeFrac || badCoCount then
    { obligationKind := .invalidInput
    , debtorBasis := .notApplicable
    , budgetDestination := .notApplicable
    , taxExcludedDuringFeePeriod := .notApplicable
    , ownerTaxShareLei := .notApplicable
    , intraYearSwitchCompensationOrRefundLei := .notApplicable
    , compensationOrRefundYear := .notApplicable
    , missingFacts := [] }
  else match f.situatedInRomania, publicDomain && f.publicDomainFinalUse.isNone with
  | some false, _ =>
      { obligationKind := .outsideRomanianSitus
      , debtorBasis := .notApplicable
      , budgetDestination := .notApplicable
      , taxExcludedDuringFeePeriod := .notApplicable
      , ownerTaxShareLei := .notApplicable
      , intraYearSwitchCompensationOrRefundLei := .notApplicable
      , compensationOrRefundYear := .notApplicable
      , missingFacts := [] }
  | none, _ | some true, true =>
      { obligationKind := .pendingEvidence
      , debtorBasis := .pendingEvidence
      , budgetDestination := .pendingEvidence
      , taxExcludedDuringFeePeriod := .pendingEvidence
      , ownerTaxShareLei := .pendingEvidence
      , intraYearSwitchCompensationOrRefundLei := .pendingEvidence
      , compensationOrRefundYear := .pendingEvidence
      , missingFacts := art455_463MissingFacts f .pendingEvidence .pendingEvidence .pendingEvidence }
  | some true, false =>
      let budget : Art455BudgetDestination :=
        match f.locationKind with
        | .communeTownOrMunicipalityOutsideBucharest => .localBudgetCommuneTownOrMunicipality
        | .bucharestSector => .localBudgetBucharestSector
      if publicDomain && f.publicDomainFinalUse.any (exemptFinalUse f.propertyKind) then
          { obligationKind := if f.ownershipRegime == .stateOrUatDomainUsedByPublicLawEntityOnly then
                .noTaxOrFeePublicUseOnly else .exemptPublicDomainFinalUse
          , debtorBasis := .noneOrExemptPublicLaw
          , budgetDestination := .notApplicable
          , taxExcludedDuringFeePeriod := .notApplicable
          , ownerTaxShareLei := .determined 0
          , intraYearSwitchCompensationOrRefundLei := .notApplicable
          , compensationOrRefundYear := .notApplicable
          , missingFacts := [] }
      else if f.ownershipRegime == .stateOrUatDomainConcededOrLeasedToNonPublicEntity then
          let (compLei, compYr) : Art455AmountStatus × Art455YearStatus :=
            match f.intraYearSwitchFromTaxToFeeOccurred with
            | some false => (.notApplicable, .notApplicable)
            | none => (.pendingEvidence, .pendingEvidence)
            | some true =>
                match f.annualTaxBaseLei, f.feePeriodFractionOfYear with
                | some base, some frac => (.determined (base * frac), .determined (f.taxYear + 1))
                | _, _ => (.pendingEvidence, .determined (f.taxYear + 1))
          { obligationKind := .propertyFee
          , debtorBasis := if f.subsequentSubTransferToThirdParty == some false then
                .concessionaireLesseeAdministratorOrUser else .directContractCounterpartyOfPublicEntity
          , budgetDestination := budget
          , taxExcludedDuringFeePeriod := .yes
          , ownerTaxShareLei := .notApplicable
          , intraYearSwitchCompensationOrRefundLei := compLei
          , compensationOrRefundYear := compYr
          , missingFacts := art455_463MissingFacts f .propertyFee .notApplicable compLei }
      else
          let shareOut : Art455AmountStatus :=
            match f.annualTaxBaseLei with
            | none => .pendingEvidence
            | some base =>
                match f.coOwnerCount with
                | none => .pendingEvidence
                | some 1 => .determined base
                | some n =>
                    match f.individualSharesDeterminable with
                    | some true =>
                        match f.individualOwnerShareFraction with
                        | some s => .determined (base * s)
                        | none => .pendingEvidence
                    | some false => .determined (base / (n : Rat))
                    | none => .pendingEvidence
          { obligationKind := .annualPropertyTax
          , debtorBasis := .propertyOwner
          , budgetDestination := budget
          , taxExcludedDuringFeePeriod := .notApplicable
          , ownerTaxShareLei := shareOut
          , intraYearSwitchCompensationOrRefundLei := .notApplicable
          , compensationOrRefundYear := .notApplicable
          , missingFacts := art455_463MissingFacts f .annualPropertyTax shareOut .notApplicable }

/-!
## 4. Building & Land Fee Proration (`Arts. 455(4), (4^1)` & `Arts. 463(4), (4^1)`)
-/

inductive Art455FeeDurationKind where
  | overOneMonthByMonthsAndPartialDays
  | underOneMonthByDays
  | underOneMonthByHours
deriving DecidableEq, Repr

inductive Art455ProrationStatus where
  | computed
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art455_463FeeProrationFacts where
  propertyKind : Art455PropertyKind
  taxYear : Nat
  annualEquivalentFeeLei : Rat
  durationKind : Art455FeeDurationKind
  fullMonths : Option Nat
  partialMonthDays : Option Nat
  daysInPartialMonth : Option Nat
  contractDaysUnderOneMonth : Option Nat
  contractHoursUnderOneMonth : Option Nat
deriving DecidableEq, Repr

inductive Art455FeeBasis where
  | buildingMonthsArt455_4
  | buildingDaysOrHoursArt455_4_1
  | landMonthsArt463_4
  | landDaysOrHoursArt463_4_1
  | notApplicable
deriving DecidableEq, Repr

structure Art455_463FeeProrationResult where
  status : Art455ProrationStatus
  basis : Art455FeeBasis
  proratedFeeLei : Art455AmountStatus
  prorationFractionOfYear : Art455RatioStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art455_463ProrationMissingFacts (f : Art455_463FeeProrationFacts) : List FactKey :=
  match f.durationKind with
  | .overOneMonthByMonthsAndPartialDays =>
      optFact f.fullMonths (FactKey.inputFact "f_full_months" []) ++
      optFact f.partialMonthDays (FactKey.inputFact "f_partial_month_days" []) ++
      (if f.partialMonthDays.any (· > 0) then
        optFact f.daysInPartialMonth (FactKey.inputFact "f_days_in_partial_month" [])
      else [])
  | .underOneMonthByDays =>
      if f.contractDaysUnderOneMonth.isNone then [FactKey.inputFact "f_contract_days_under_one_month" []]
      else optFact f.daysInPartialMonth (FactKey.inputFact "f_days_in_partial_month" [])
  | .underOneMonthByHours =>
      if f.contractHoursUnderOneMonth.isNone then [FactKey.inputFact "f_contract_hours_under_one_month" []]
      else optFact f.daysInPartialMonth (FactKey.inputFact "f_days_in_partial_month" [])

/-- Exact fee before final rounding. Arts. 455/463(4) use the actual month for a partial
    month of a longer contract. The annual-day illustrations in HG 19(B) and 85(B) differ.
    Paragraphs (4) and (4^1) both exclude a contract of exactly one month. They keep their wording through
    2025, so a year before `TitleIX_Rem.storedTextFirstYear` is before coverage, tested first. -/
def evalArt455To463PropertyFeeProration (f : Art455_463FeeProrationFacts) :
    Verdict Art455_463FeeProrationResult :=
  if f.taxYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1)) else
  .value <|
  let invalid : Art455_463FeeProrationResult := ⟨.invalidInput, .notApplicable, .notApplicable, .notApplicable, []⟩
  let missing : Art455_463FeeProrationResult :=
    ⟨.needsEvidence, .notApplicable, .pendingEvidence, .pendingEvidence, art455_463ProrationMissingFacts f⟩
  let computed := fun (frac : Rat) =>
    let basis : Art455FeeBasis := match f.propertyKind, f.durationKind with
      | .buildingArt455, .overOneMonthByMonthsAndPartialDays => .buildingMonthsArt455_4
      | .landArt463, .overOneMonthByMonthsAndPartialDays => .landMonthsArt463_4
      | .buildingArt455, _ => .buildingDaysOrHoursArt455_4_1
      | .landArt463, _ => .landDaysOrHoursArt463_4_1
    Art455_463FeeProrationResult.mk .computed basis (.determined (f.annualEquivalentFeeLei * frac)) (.determined frac) []
  let feb := daysInMonth f.taxYear 2
  let daysYr : Nat := if isLeapYear f.taxYear then 366 else 365
  let short := fun (unitsPerDay : Nat) (duration : Option Nat) =>
    match duration with
    | none => missing
    | some n =>
        if n == 0 || n ≥ 31 * unitsPerDay || f.daysInPartialMonth.any (fun days => n ≥ days * unitsPerDay) then invalid
        else if n ≥ feb * unitsPerDay && f.daysInPartialMonth.isNone then missing
        else computed ((n : Rat) / ((daysYr * unitsPerDay : Nat) : Rat))
  if f.annualEquivalentFeeLei < 0 ||
      f.daysInPartialMonth.any (fun d => d != feb && d != 30 && d != 31) then invalid
  else match f.durationKind with
  | .overOneMonthByMonthsAndPartialDays =>
      match f.fullMonths, f.partialMonthDays with
      | some fm, some pd =>
          if fm == 0 || fm > 12 || (fm == 1 && pd == 0) || (fm == 12 && pd > 0) || pd ≥ 31 then invalid
          else if pd == 0 then computed ((fm : Rat) / 12)
          else match f.daysInPartialMonth with
          | none => missing
          | some dim =>
              if pd ≥ dim then invalid
              else computed (((fm : Rat) + (pd : Rat) / (dim : Rat)) / 12)
      | _, _ => missing
  | .underOneMonthByDays => short 1 f.contractDaysUnderOneMonth
  | .underOneMonthByHours => short 24 f.contractHoursUnderOneMonth

/-!
## 5. Building Exemptions: Art. 456(3) 2026 vs 2027 Agricultural Greenhouse/Silo Fix, Art. 456(2)/(4) Local Council Grounds & Art. 456(5) Letter (o)/(p) Domicile Share
-/

inductive Art456ExemptionRoute where
  | greenhouseSiloArt456_3
  | optionalLocalCouncilArt456_2
  | persecutedOrVeteranDomicileArt456_1_op_5
deriving DecidableEq, Repr

inductive Art456OptionalGround where
  | museumOrMemorialHouse_a
  | nonprofitExclusiveActivity_c
  | restitutedPublicInterest_def
  | residentialNaturalCalamity2Yr_g
  | residentialEnergyOrPv_h
  | intercomDevelopmentAssoc_j
  | sportsActivityOwner_k
  | cadastreRegistration2Yr_l
  | testamentaryCulturalFoundation_m
  | privateHealthcare_n
  | law168_2020MilitaryDomicile_o
  | historicMonumentUnderRenovationOr2Yr_r
  | historicMonumentRenovated2Yr_s
  | protectedZoneRenovated2Yr_sComma
deriving DecidableEq, Repr

inductive Art456ExemptionStatus where
  | fullExemptionOnQualifyingShare
  | reductionAppliedOnQualifyingShare
  | reliefNotApplicableOrDenied
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art456BuildingExemptionFacts where
  route : Art456ExemptionRoute
  taxYear : Nat
  qualifyingAreaOrOwnershipFraction : Option Rat
  optionalGround : Option Art456OptionalGround
  councilResolutionAdopted : Option Bool
  councilResolutionYear : Option Nat
  councilReductionRatePct : Option Rat
  supportingDocsFiledTimely : Option Bool
  priorYearTaxPaidTimely : Option Bool
  stateAidCompliantIfRequired : Option Bool
  eventOrReceptionYear : Option Nat
  renovationAssessmentDay : Option Day
  renovationPermitDay : Option Day
  finalReceptionDay : Option Day
  finalReceptionPending : Option Bool
  beneficiaryPlusSpouseShareFraction : Option Rat
  beneficiaryOwnsPositiveShare : Option Bool
  /-- From 2027, the days the documents of a domicile exemption of `Art. 456(1)(o),(p)` were issued and lodged,
      and whether they must be filed for the year (`Art. 456(1^1)`). -/
  exemptionDocuments : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := {}
deriving DecidableEq, Repr

structure Art456BuildingExemptionResult where
  status : Art456ExemptionStatus
  taxableMultiplier : Art455RatioStatus
  effectiveFromYear : Art455YearStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def groundNeedsStateAid456 : Art456OptionalGround → Bool
  | .sportsActivityOwner_k | .privateHealthcare_n | .historicMonumentUnderRenovationOr2Yr_r => true
  | _ => false

private def groundHas2YrWindow456 : Art456OptionalGround → Bool
  | .residentialNaturalCalamity2Yr_g | .cadastreRegistration2Yr_l
  | .historicMonumentRenovated2Yr_s | .protectedZoneRenovated2Yr_sComma => true
  | _ => false

/-- The permit-to-reception interval is assessed on a specific day. The two
    subsequent fiscal years run from 1 January after completion, independently of that interval. -/
private def monumentWindow456 (f : Art456BuildingExemptionFacts) (firstYear : Nat) :
    Option (Bool × Nat) := do
  if let some completion := f.eventOrReceptionYear then
    if completion < f.taxYear then
      return (decide (f.taxYear ≤ completion + 2), max firstYear (completion + 1))
  else if f.finalReceptionDay.any (· < ymd f.taxYear 1 1) then
    none
  let permit ← f.renovationPermitDay
  let day ← f.renovationAssessmentDay
  if day < permit then return (false, firstYear)
  let start := if permit ≥ ymd f.taxYear 1 1 then f.taxYear else firstYear
  if let some reception := f.finalReceptionDay then
    return (decide (day ≤ reception), start)
  if f.finalReceptionPending == some true then return (true, start)
  none

private def badRenovationDates (f : Art456BuildingExemptionFacts) : Bool :=
  let year := (f.taxYear : Int)
  f.renovationAssessmentDay.any (fun d => d < ymd year 1 1 || ymd (year + 1) 1 1 ≤ d) ||
  f.finalReceptionDay.any (fun d => f.finalReceptionPending == some true ||
    f.renovationPermitDay.any (· > d) ||
    f.eventOrReceptionYear.any (fun y => d < ymd y 1 1)) ||
  f.eventOrReceptionYear.any (fun y =>
    f.renovationPermitDay.any (· ≥ ymd ((y : Int) + 1) 1 1))

/-- The first tax year of the 50% reduction for greenhouses and silos. `Art. 456(3)` exempts them in 2026
    and `Art. 456(3^1)` (`OUG nr. 52/2026 art. I`) in 2027, "iar începând cu anul 2028 pentru acestea
    impozitul pe clădiri se reduce cu 50%". -/
def greenhouseHalfReductionFirstYear : Nat := 2028

/-- `greenhouseHalfReductionFirstYear` is the year in which the stored reduction falls from 100% to 50%. -/
theorem greenhouse_half_reduction_starts_with_the_stored_step :
    (greenhouseBuildingTaxReduction.eval (ymd ((greenhouseHalfReductionFirstYear : Nat) : Int) 1 1)).map (·.toRat)
      = .value (1 / 2) ∧
    (greenhouseBuildingTaxReduction.eval (ymd ((greenhouseHalfReductionFirstYear - 1 : Nat) : Int) 1 1)).map (·.toRat)
      = .value 1 ∧
    (greenhouseBuildingTaxReduction.eval (ymd ((RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear : Nat) : Int) 1 1)).map (·.toRat)
      = .value 1 := by
  decide +kernel

/-- Evaluates `Art. 456(2), (3), (3^1), (4), (5)`:
    - **`Art. 456(3), (3^1)`**: qualifying greenhouses/solariums/silos/mushroom farms (excluding rooms for
      other economic activities) are **100% exempt in 2026 and 2027** (`taxableMultiplier = 1 - qualFrac`) and
      receive a **50% reduction from `greenhouseHalfReductionFirstYear`** (`taxableMultiplier = 1 - qualFrac / 2`).
    - **`Art. 456(2) + (4)`**: groups the optional local council grounds, enforcing council
      resolution, `taxYear ≥ councilResolutionYear + 1`, timely documents, timely prior-year payment,
      state-aid compliance where required, and 2-year statutory windows (`eventYear + 1 .. eventYear + 2`).
    - **`Art. 456(5)`**: covers BOTH `Art. 456(1)(o)` (DL 118/1990, OG 105/1999) and `(p)` (veterans/widows)
      domicile exemption on beneficiary + spouse share while excluding third-party shares.
    - A year before `firstCoveredTaxYear` is before coverage: `Legea nr. 239/2025 art. XII` and
      `OUG nr. 89/2025 art. VI` rewrote `Art. 456(1)-(5)` from 1 January 2026 ("În anul 2026, clădirile care sunt
      utilizate ca sere"), and their earlier wording is not stored.
    - From 2027 a domicile exemption of `Art. 456(1)(o),(p)` that lowers the tax asks for the days its documents
      were issued and lodged, unless they need not be filed for the year (`Art. 456(1^1)`,
      `withExemptionDocuments`). Without documents in time the domicile is taxed in full. -/
private def art456MissingFacts (f : Art456BuildingExemptionFacts) : List FactKey :=
  match f.route with
  | .greenhouseSiloArt456_3 =>
      optFact f.qualifyingAreaOrOwnershipFraction (FactKey.inputFact "f_qualifying_area_or_ownership_fraction" [])
  | .persecutedOrVeteranDomicileArt456_1_op_5 =>
      optFact f.beneficiaryOwnsPositiveShare (FactKey.inputFact "f_beneficiary_owns_positive_share" []) ++
      optFact f.beneficiaryPlusSpouseShareFraction (FactKey.inputFact "f_beneficiary_plus_spouse_share_fraction" [])
  | .optionalLocalCouncilArt456_2 =>
      if f.optionalGround.isNone || f.councilResolutionAdopted.isNone then
        optFact f.optionalGround (FactKey.inputFact "f_optional_ground" []) ++
        optFact f.councilResolutionAdopted (FactKey.inputFact "f_council_resolution_adopted" [])
      else
        optFact f.councilResolutionYear (FactKey.inputFact "f_council_resolution_year" []) ++
        optFact f.supportingDocsFiledTimely (FactKey.inputFact "f_supporting_docs_filed_timely" []) ++
        optFact f.priorYearTaxPaidTimely (FactKey.inputFact "f_prior_year_tax_paid_timely" []) ++
        optFact f.councilReductionRatePct (FactKey.inputFact "f_council_reduction_rate_pct" []) ++
        optFact f.qualifyingAreaOrOwnershipFraction (FactKey.inputFact "f_qualifying_area_or_ownership_fraction" []) ++
        (if f.optionalGround.any groundNeedsStateAid456 then
          optFact f.stateAidCompliantIfRequired (FactKey.inputFact "f_state_aid_compliant_if_required" [])
        else []) ++
        (if f.optionalGround.any groundHas2YrWindow456 then
          optFact f.eventOrReceptionYear (FactKey.inputFact "f_event_or_reception_year" [])
        else []) ++
        (if f.optionalGround == some .historicMonumentUnderRenovationOr2Yr_r then
          if f.eventOrReceptionYear.isNone && f.finalReceptionDay.isNone && f.finalReceptionPending.isNone then
            [FactKey.inputFact "f_final_reception_pending" []]
          else if f.eventOrReceptionYear.isNone &&
              ((f.finalReceptionPending == some false && f.finalReceptionDay.isNone) ||
               f.finalReceptionDay.any (· < ymd f.taxYear 1 1)) then
            [FactKey.inputFact "f_event_or_reception_year" []]
          else if f.eventOrReceptionYear.isNone || f.eventOrReceptionYear.any (f.taxYear ≤ ·) then
            optFact f.renovationPermitDay (FactKey.inputFact "f_renovation_permit_date" []) ++
            optFact f.renovationAssessmentDay (FactKey.inputFact "f_renovation_assessment_date" []) ++
            (if f.finalReceptionPending != some true then
              optFact f.finalReceptionDay (FactKey.inputFact "f_final_reception_date" [])
            else [])
          else []
        else [])

def evalArt456BuildingExemptionsAndGreenhouse (f : Art456BuildingExemptionFacts) :
    Verdict Art456BuildingExemptionResult :=
  if f.taxYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear 1 1)) else
  let result : Art456BuildingExemptionResult :=
    let badQual : Bool :=
      match f.qualifyingAreaOrOwnershipFraction with
      | some q => decide (q ≤ 0) || decide (1 < q)
      | none => false
    let badSpouse : Bool :=
      match f.beneficiaryPlusSpouseShareFraction with
      | some s => decide (s ≤ 0) || decide (1 < s)
      | none => false
    let badRed : Bool :=
      match f.councilReductionRatePct with
      | some r => decide (r ≤ 0) || decide (100 < r)
      | none => false
    if badQual || badSpouse || badRed ||
        (f.optionalGround == some .historicMonumentUnderRenovationOr2Yr_r && badRenovationDates f) then
      { status := .invalidInput, taxableMultiplier := .notApplicable, effectiveFromYear := .notApplicable, missingFacts := [] }
    else match f.route with
    | .greenhouseSiloArt456_3 =>
        match f.qualifyingAreaOrOwnershipFraction with
        | none =>
            { status := .needsEvidence, taxableMultiplier := .pendingEvidence
            , effectiveFromYear := .determined
                (if f.taxYear < greenhouseHalfReductionFirstYear then RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear else greenhouseHalfReductionFirstYear)
            , missingFacts := art456MissingFacts f }
        | some qualFrac =>
            if f.taxYear < greenhouseHalfReductionFirstYear then
              { status := if qualFrac == 1 then .fullExemptionOnQualifyingShare else .reductionAppliedOnQualifyingShare
              , taxableMultiplier := .determined (1 - qualFrac)
              , effectiveFromYear := .determined RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear
              , missingFacts := [] }
            else
              { status := .reductionAppliedOnQualifyingShare
              , taxableMultiplier := .determined (1 - qualFrac / 2)
              , effectiveFromYear := .determined greenhouseHalfReductionFirstYear
              , missingFacts := [] }
    | .persecutedOrVeteranDomicileArt456_1_op_5 =>
        match f.beneficiaryOwnsPositiveShare, f.beneficiaryPlusSpouseShareFraction with
        | some false, _ =>
            { status := .reliefNotApplicableOrDenied, taxableMultiplier := .determined 1, effectiveFromYear := .notApplicable, missingFacts := [] }
        | some true, some share =>
            { status := if share == 1 then .fullExemptionOnQualifyingShare else .reductionAppliedOnQualifyingShare
            , taxableMultiplier := .determined (1 - share)
            , effectiveFromYear := .determined f.taxYear
            , missingFacts := [] }
        | _, _ =>
            { status := .needsEvidence, taxableMultiplier := .pendingEvidence, effectiveFromYear := .pendingEvidence,
              missingFacts := art456MissingFacts f }
    | .optionalLocalCouncilArt456_2 =>
        match f.optionalGround, f.councilResolutionAdopted with
        | _, some false =>
            { status := .reliefNotApplicableOrDenied, taxableMultiplier := .determined 1, effectiveFromYear := .notApplicable, missingFacts := [] }
        | some gr, some true =>
            match f.councilResolutionYear, f.supportingDocsFiledTimely, f.priorYearTaxPaidTimely, f.councilReductionRatePct, f.qualifyingAreaOrOwnershipFraction with
            | some resYr, some docsOk, some paidOk, some redPct, some qualFrac =>
                let first := resYr + 1
                let denied : Art456BuildingExemptionResult := ⟨.reliefNotApplicableOrDenied, .determined 1, .notApplicable, []⟩
                let missing : Art456BuildingExemptionResult := ⟨.needsEvidence, .pendingEvidence, .pendingEvidence, art456MissingFacts f⟩
                let window :=
                  if gr == .historicMonumentUnderRenovationOr2Yr_r then monumentWindow456 f first
                  else if groundHas2YrWindow456 gr then
                    f.eventOrReceptionYear.map fun ev =>
                      (decide (ev + 1 ≤ f.taxYear ∧ f.taxYear ≤ ev + 2), max first (ev + 1))
                  else some (true, first)
                -- A council grant can last at most two fiscal years (Art. 489^1(1)).
                if !docsOk || !paidOk || f.taxYear < first || f.taxYear > first + 1 ||
                    (groundNeedsStateAid456 gr && f.stateAidCompliantIfRequired == some false) then denied
                else match window with
                | none => missing
                | some (false, _) => denied
                | some (true, effYr) =>
                    if groundNeedsStateAid456 gr && f.stateAidCompliantIfRequired.isNone then missing
                    else
                      let mult : Rat := 1 - qualFrac * (redPct / 100)
                      { status := if mult == 0 then .fullExemptionOnQualifyingShare else .reductionAppliedOnQualifyingShare
                      , taxableMultiplier := .determined mult
                      , effectiveFromYear := .determined effYr
                      , missingFacts := [] }
            | _, _, _, _, _ =>
                { status := .needsEvidence, taxableMultiplier := .pendingEvidence, effectiveFromYear := .pendingEvidence,
                  missingFacts := art456MissingFacts f }
        | _, _ =>
            { status := .needsEvidence, taxableMultiplier := .pendingEvidence, effectiveFromYear := .pendingEvidence,
              missingFacts := art456MissingFacts f }
  if f.route == .persecutedOrVeteranDomicileArt456_1_op_5 then
    match result.taxableMultiplier with
    | .determined m =>
        (RoFiscal.Articles.TitleIX_X.withExemptionDocumentsFacts
          (FactKey.inputFact "f_exemption_documents_filing" [])
          (FactKey.inputFact "f_exemption_documents_issued_date" [])
          (FactKey.inputFact "f_exemption_documents_lodged_date" [])
          f.taxYear f.exemptionDocuments (.value m)).map fun multiplier =>
            if multiplier == m then result
            else ⟨.reliefNotApplicableOrDenied, .determined 1, .notApplicable, []⟩
    | .pendingEvidence =>
        -- Lost documents decide without the share of the beneficiary.
        if RoFiscal.Articles.TitleIX_X.withExemptionDocuments f.taxYear f.exemptionDocuments
            (.blocked (.missing result.missingFacts)) == .value 1 then
          .value ⟨.reliefNotApplicableOrDenied, .determined 1, .notApplicable, []⟩
        else .value result
    | .notApplicable => .value result
  else .value result

/-- `Art. 456(1^1)` from 2027: a veteran's domicile owned with the spouse is exempt with documents issued by
    31 December 2026 and lodged by the first payment term, or without filing them again when the person was exempt
    before on documents that are still valid. Without these facts the rule asks for them, and a beneficiary without
    a share needs no documents. In 2026 no documents are asked. -/
theorem art456_domicile_exemption_asks_for_its_documents_from_2027 :
    let domicile (year : Nat) (owns : Bool) (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments) :
        Art456BuildingExemptionFacts :=
      { route := .persecutedOrVeteranDomicileArt456_1_op_5, taxYear := year, qualifyingAreaOrOwnershipFraction := none,
        optionalGround := none, councilResolutionAdopted := none, councilResolutionYear := none,
        councilReductionRatePct := none, supportingDocsFiledTimely := none, priorYearTaxPaidTimely := none,
        stateAidCompliantIfRequired := none, eventOrReceptionYear := none, renovationAssessmentDay := none,
        renovationPermitDay := none, finalReceptionDay := none, finalReceptionPending := none,
        beneficiaryPlusSpouseShareFraction := some 1, beneficiaryOwnsPositiveShare := some owns,
        exemptionDocuments := documents }
    (evalArt456BuildingExemptionsAndGreenhouse (domicile 2027 true {})).map (·.taxableMultiplier) =
      .blocked (.missing [FactKey.inputFact "f_exemption_documents_filing" [],
                          FactKey.inputFact "f_exemption_documents_issued_date" [],
                          FactKey.inputFact "f_exemption_documents_lodged_date" []]) ∧
    (evalArt456BuildingExemptionsAndGreenhouse
        (domicile 2027 true ⟨some (ymd 2026 12 31), some (ymd 2027 3 31), none⟩)).map (·.taxableMultiplier) =
      .value (.determined 0) ∧
    (evalArt456BuildingExemptionsAndGreenhouse
        (domicile 2027 true { filing := some .coveredByEarlierExemption })).map (·.taxableMultiplier) =
      .value (.determined 0) ∧
    [{ filing := some .noValidDocumentsFiled },
     ⟨some (ymd 2026 12 31), some (ymd 2027 4 1), some .fileForTheYear⟩].all (fun documents =>
      evalArt456BuildingExemptionsAndGreenhouse (domicile 2027 true documents) ==
        .value ⟨.reliefNotApplicableOrDenied, .determined 1, .notApplicable, []⟩) = true ∧
    (evalArt456BuildingExemptionsAndGreenhouse (domicile 2027 false {})).map (·.taxableMultiplier) =
      .value (.determined 1) ∧
    -- Without the share of the beneficiary: asked with documents in time or none stated, not asked when they are lost.
    (let withoutShare (year : Nat) (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments) :=
      (evalArt456BuildingExemptionsAndGreenhouse
        { domicile year true documents with beneficiaryPlusSpouseShareFraction := none }).map
          fun r => (r.taxableMultiplier, r.missingFacts)
     let share := [FactKey.inputFact "f_beneficiary_plus_spouse_share_fraction" []]
     withoutShare 2027 { filing := some .noValidDocumentsFiled } = .value (.determined 1, []) ∧
     withoutShare 2027 {} = .value (.pendingEvidence, share) ∧
     withoutShare 2027 { filing := some .coveredByEarlierExemption } = .value (.pendingEvidence, share) ∧
     withoutShare 2026 { filing := some .noValidDocumentsFiled } = .value (.pendingEvidence, share)) ∧
    (evalArt456BuildingExemptionsAndGreenhouse (domicile 2026 true {})).map (·.taxableMultiplier) =
      .value (.determined 0) := by
  decide +kernel

/-- `Arts. 456(1^1), 464(1^1), 469(1^1)`, second sentence: in every year, a person who was exempt before on documents
    that are still valid, or whom the law exempts without documents, keeps the exemption whatever the days. -/
theorem exemption_kept_without_filing_for_the_year (taxYear : Nat) (issued lodged : Option Day) (mult : Rat) :
    RoFiscal.Articles.TitleIX_X.withExemptionDocuments taxYear
      ⟨issued, lodged, some .coveredByEarlierExemption⟩ (.value mult) = .value mult ∧
    RoFiscal.Articles.TitleIX_X.withExemptionDocuments taxYear
      ⟨issued, lodged, some .notRequiredByLaw⟩ (.value mult) = .value mult := by
  constructor <;>
    simp only [RoFiscal.Articles.TitleIX_X.withExemptionDocuments,
      RoFiscal.Articles.TitleIX_X.exemptionWithDocuments,
      RoFiscal.Articles.TitleIX_X.evalDocumentsKeepExemption, Core.Verdict.bind] <;>
    split <;> try rfl
  all_goals (split <;> simp_all)

/-- `Arts. 456(1^1), 464(1^1), 469(1^1)`, first sentence: from 2027, a person who lodged no valid documents for the year
    is taxed in full, whatever the days and the multiplier the exemption would leave, and also while a fact of the
    exemption itself is missing. -/
theorem exemption_lost_without_valid_documents (taxYear : Nat) (issued lodged : Option Day) (mult : Rat)
    (facts : List FactKey)
    (hyear : RoFiscal.Articles.TitleIX_X.exemptionDocumentsFirstYear ≤ taxYear) :
    RoFiscal.Articles.TitleIX_X.withExemptionDocuments taxYear
      ⟨issued, lodged, some .noValidDocumentsFiled⟩ (.value mult) = .value 1 ∧
    RoFiscal.Articles.TitleIX_X.withExemptionDocuments taxYear
      ⟨issued, lodged, some .noValidDocumentsFiled⟩ (.blocked (.missing facts)) = .value 1 := by
  have hcovered : ¬ taxYear < RoFiscal.Articles.TitleIX_X.exemptionDocumentsFirstYear := Nat.not_lt.mpr hyear
  simp [RoFiscal.Articles.TitleIX_X.withExemptionDocuments,
    RoFiscal.Articles.TitleIX_X.exemptionWithDocuments,
    RoFiscal.Articles.TitleIX_X.evalDocumentsKeepExemption, Core.Verdict.bind, hcovered]

/-- Late documents for 2027 (issued on 5 January 2027, or lodged on 1 April): the rule asks whether the person must
    file for the year, and a person who must is taxed in full. A filing before the issue is refused. -/
theorem late_exemption_documents_ask_for_the_filing_duty :
    let exemption (filing : Option RoFiscal.Articles.TitleIX_X.ExemptionDocumentFilingKind) (issued lodged : Day) :=
      RoFiscal.Articles.TitleIX_X.withExemptionDocuments 2027 ⟨some issued, some lodged, filing⟩ (.value 0)
    [(ymd 2027 1 5, ymd 2027 3 31), (ymd 2026 12 31, ymd 2027 4 1)].all (fun (issued, lodged) =>
      exemption none issued lodged == .blocked (.disputed 45611) &&
      exemption (some .fileForTheYear) issued lodged == .value 1 &&
      exemption (some .coveredByEarlierExemption) issued lodged == .value 0) = true ∧
    exemption none (ymd 2026 12 31) (ymd 2027 3 31) = .value 0 ∧
    exemption (some .fileForTheYear) (ymd 2026 12 31) (ymd 2027 3 31) = .value 0 ∧
    exemption (some .fileForTheYear) (ymd 2026 12 31) (ymd 2026 12 30) = .blocked (.outOfScope 45611) := by
  decide +kernel

/-- One late day decides the year 2027 for a person who must file, without the other day. A day in time, or a late day
    while the filing duty is open, still asks. -/
theorem one_late_day_loses_the_exemption :
    let exemption (filing : Option RoFiscal.Articles.TitleIX_X.ExemptionDocumentFilingKind) (issued lodged : Option Day) :=
      RoFiscal.Articles.TitleIX_X.withExemptionDocuments 2027 ⟨issued, lodged, filing⟩ (.value 0)
    let mustFile := some RoFiscal.Articles.TitleIX_X.ExemptionDocumentFilingKind.fileForTheYear
    exemption mustFile none (some (ymd 2027 4 1)) = .value 1 ∧
    exemption mustFile (some (ymd 2027 1 1)) none = .value 1 ∧
    exemption mustFile none (some (ymd 2027 3 31)) = .blocked (.disputed 45611) ∧
    exemption mustFile (some (ymd 2026 12 31)) none = .blocked (.disputed 45611) ∧
    exemption none none (some (ymd 2027 4 1)) = .blocked (.disputed 45611) ∧
    exemption none (some (ymd 2027 1 1)) none = .blocked (.disputed 45611) ∧
    exemption mustFile none none = .blocked (.disputed 45611) := by
  decide +kernel

/-- The first payment term of 2027: 31 March, and 25 February for the charge of public property under a contract of at
    most one year that covers January, whether it started in 2026 or on 1 January. A contract from 1 December has its
    first term on 25 January 2028. -/
theorem first_payment_term_follows_the_contract :
    let term (start : Option Day) := RoFiscal.Articles.TitleIX_X.evalFirstPaymentTerm 2027 start
    term none = .value (ymd 2027 3 31) ∧
    [ymd 2026 7 1, ymd 2027 1 1, ymd 2027 1 31].all (fun start => term (some start) == .value (ymd 2027 2 25)) = true ∧
    term (some (ymd 2027 12 1)) = .value (ymd 2028 1 25) ∧
    term (some (ymd 2026 1 2)) = .value (ymd 2027 2 25) ∧
    [ymd 2026 1 1, ymd 2028 1 1].all (fun start => term (some start) == .blocked (.conflict 4625 45611)) = true := by
  decide +kernel

/-!
## 6. Individual Non-Residential & Mixed-Use Buildings (`Arts. 458(1), (4)` & `Art. 459(1)`)
-/

inductive Art458ValuationMode where
  | anevarAppraisalReport5Yr_a
  | newConstructionValue5Yr_b
  | acquisitionDeedValue5Yr_c
  | noTimelyValuationFallbackArt458_4
  | mixedUseDeclaredSplitArt459_1
deriving DecidableEq, Repr

inductive Art458NoticeChannel where
  | spvElectronicPlatform
  | postalMail
  | notNotified
deriving DecidableEq, Repr

inductive Art458_459Status where
  | taxComputedCurrentYear
  | outsideHolidayCalendar
  | appraisalLateEffectiveNextYearArt458_1_a
  | fallback2PctAppliedArt458_4
  | fallbackDeniedOrdinaryRateAppliedArt458_4
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art458_459IndividualBuildingFacts where
  valuationMode : Art458ValuationMode
  taxYear : Nat
  councilNonResRatePct : Rat
  councilResRatePct : Option Rat
  prior2025NonResRatePct : Option Rat
  prior2025ResRatePct : Option Rat
  taxableValueBaseLei : Rat
  valuationOrEventYear : Option Nat
  appraisalFiledDay : Option Day
  authorizedAppraiserVerified : Option Bool
  deedStatesValue : Option Bool
  lastFiscalDatabaseValueLei : Option Rat
  taxpayerEnrolledInSpv : Option Bool
  noticeChannelUsed : Option Art458NoticeChannel
  noticeCommunicatedDay : Option Day
  nonResidentialAreaFractionArt459_1 : Option Rat
  residentialReliefMultiplier : Option Rat
  /-- The supplementary rate in percent that the council adopted for the year (`OUG nr. 52/2026 art. II
      alin. (2)`), when the taxpayer states it. -/
  councilSupplementaryRatePct : Option Rat
  /-- Whether the building is used for agriculture. `Art. 458(3)` taxed such a building at
      `agriculturalBuildingRatePct` until `Legea nr. 239/2025 art. XII` repealed it from 1 January 2026, so the
      question is asked for 2025 only. -/
  agriculturalUseArt458_3 : Option Bool := none
deriving DecidableEq, Repr

structure Art458_459IndividualBuildingResult where
  status : Art458_459Status
  appliedRatePct : Art455RatioStatus
  taxDueLei : Art455AmountStatus
  appraisalEffectiveYear : Art455YearStatus
  noticeChannelAndDeadlineValidArt458_4 : Art455BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art458_459MissingFacts (f : Art458_459IndividualBuildingFacts) (noticePending : Bool) : List FactKey :=
  let base : List FactKey :=
    match f.valuationMode with
    | .anevarAppraisalReport5Yr_a =>
        optFact f.valuationOrEventYear (FactKey.inputFact "f_valuation_or_event_year" []) ++
        optFact f.appraisalFiledDay (FactKey.inputFact "f_appraisal_filed_date" []) ++
        optFact f.authorizedAppraiserVerified (FactKey.inputFact "f_authorized_appraiser_verified" [])
    | .newConstructionValue5Yr_b =>
        optFact f.valuationOrEventYear (FactKey.inputFact "f_valuation_or_event_year" [])
    | .acquisitionDeedValue5Yr_c =>
        optFact f.valuationOrEventYear (FactKey.inputFact "f_valuation_or_event_year" []) ++
        optFact f.deedStatesValue (FactKey.inputFact "f_deed_states_value" []) ++
        (if f.deedStatesValue == some false then
          optFact f.lastFiscalDatabaseValueLei (FactKey.inputFact "f_last_fiscal_database_value_lei" [])
        else [])
    | .noTimelyValuationFallbackArt458_4 =>
        if noticePending then
          optFact f.noticeChannelUsed (FactKey.inputFact "f_notice_channel_used" []) ++
          (if f.noticeChannelUsed.isSome then
            optFact f.taxpayerEnrolledInSpv (FactKey.inputFact "f_taxpayer_enrolled_in_spv" []) ++
            optFact f.noticeCommunicatedDay (FactKey.inputFact "f_notice_communicated_date" [])
          else [])
        else []
    | .mixedUseDeclaredSplitArt459_1 =>
        optFact f.councilResRatePct (FactKey.inputFact "f_council_res_rate_pct" []) ++
        optFact f.nonResidentialAreaFractionArt459_1 (FactKey.inputFact "f_non_residential_area_fraction_art459_1" []) ++
        optFact f.residentialReliefMultiplier (FactKey.inputFact "f_residential_relief_multiplier" [])
  let withAgri :=
    if f.taxYear < TitleIX_X.firstCoveredTaxYear then
      optFact f.agriculturalUseArt458_3 (FactKey.inputFact "f_agricultural_use_art458_3" []) ++ base
    else base
  if f.taxYear ≥ TitleIX_X.firstCoveredTaxYear && withAgri.isEmpty then
    optFact f.prior2025NonResRatePct (FactKey.inputFact "f_prior2025_non_res_rate_pct" []) ++
    (if f.valuationMode == .mixedUseDeclaredSplitArt459_1 then
      optFact f.prior2025ResRatePct (FactKey.inputFact "f_prior2025_res_rate_pct" [])
    else [])
  else withAgri

private def invalid458 : Art458_459IndividualBuildingResult :=
  ⟨.invalidInput, .notApplicable, .notApplicable, .notApplicable, .notApplicable, []⟩

private def outsideCalendar458 : Art458_459IndividualBuildingResult :=
  ⟨.outsideHolidayCalendar, .notApplicable, .notApplicable, .notApplicable, .notApplicable, []⟩

private def missing458 (f : Art458_459IndividualBuildingFacts)
    (noticeStatus : Art455BoolStatus := if f.valuationMode == .noTimelyValuationFallbackArt458_4 then .pendingEvidence else .notApplicable) :
    Art458_459IndividualBuildingResult :=
  ⟨.needsEvidence, if f.valuationMode == .mixedUseDeclaredSplitArt459_1 then .notApplicable else .pendingEvidence,
   .pendingEvidence, if f.valuationMode == .anevarAppraisalReport5Yr_a then .pendingEvidence else .notApplicable,
   noticeStatus, art458_459MissingFacts f (noticeStatus == .pendingEvidence)⟩

/-- The rate floor of `Arts. 457(1^1), 458(2)` applies from `firstCoveredTaxYear`, only when using the ordinary
    council rates. The comparator is the 2025 rate for 2026 and, in the wording of `OUG nr. 52/2026 art. I`, the
    2026 rate for each later year. A late filing date or the statutory 2% fallback can be decided without a
    comparator. -/
private def checkRateFloors458 (f : Art458_459IndividualBuildingFacts)
    (answer : Art458_459IndividualBuildingResult) : Art458_459IndividualBuildingResult :=
  if f.taxYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then answer
  else if f.prior2025NonResRatePct.any (fun r => r < 0 || f.councilNonResRatePct < r) ||
      (f.valuationMode == .mixedUseDeclaredSplitArt459_1 &&
       f.prior2025ResRatePct.any (fun r => r < 0 || f.councilResRatePct.any (· < r))) then invalid458
  else if f.prior2025NonResRatePct.isNone ||
      (f.valuationMode == .mixedUseDeclaredSplitArt459_1 && f.prior2025ResRatePct.isNone) then
    { missing458 f answer.noticeChannelAndDeadlineValidArt458_4 with
      appraisalEffectiveYear := answer.appraisalEffectiveYear }
  else answer

/-- Art. 458(4) measures notice in the year before assessment. CPF Art. 75 and CPC
    Art. 181(2) move 31 October to the next working day, just like the March filing date. -/
private def notice458 (f : Art458_459IndividualBuildingFacts) : Art458_459IndividualBuildingResult :=
  let ordinary := checkRateFloors458 f
    ⟨.fallbackDeniedOrdinaryRateAppliedArt458_4, .determined f.councilNonResRatePct,
      .determined (RoFiscal.Articles.TitleIX_X.roundHalfUpLei (f.taxableValueBaseLei * f.councilNonResRatePct / 100)), .notApplicable, .no, []⟩
  let prev := (f.taxYear : Int) - 1
  if f.noticeCommunicatedDay.any (fun d => d < ymd prev 1 1 || ymd (prev + 2) 1 1 ≤ d) then invalid458
  else match f.noticeChannelUsed, f.taxpayerEnrolledInSpv with
  | some .notNotified, _ => if f.noticeCommunicatedDay.isSome then invalid458 else ordinary
  | some .postalMail, some true | some .spvElectronicPlatform, some false => ordinary
  | some _, some _ =>
      match evalNextWorkingDayVerdict (ymd prev 10 31), f.noticeCommunicatedDay with
      | .value deadline, some day =>
          if day > deadline then ordinary
          else ⟨.fallback2PctAppliedArt458_4, .determined 2,
                .determined (RoFiscal.Articles.TitleIX_X.roundHalfUpLei (f.taxableValueBaseLei * 2 / 100)), .notApplicable, .yes, []⟩
      | .value _, none => missing458 f
      | _, _ => outsideCalendar458
  | _, _ => missing458 f

/-- Art. 458(1) accepts reports, works and acquisitions in the preceding five years.
    A late report takes effect on the following 1 January. Art. 459(1) uses the declared
    area split and the Art. 457 value, rounding only the sum under HG points 11 and 46.
    `supplement` is the supplementary rate of the council over the residential share. -/
private def assess458_459 (f : Art458_459IndividualBuildingFacts) (supplement : Rat) :
    Art458_459IndividualBuildingResult :=
  let rate := f.councilNonResRatePct
  let missing := missing458 f
  let assessed := fun (base : Rat) (effective : Art455YearStatus) =>
    checkRateFloors458 f ⟨.taxComputedCurrentYear, .determined rate,
      .determined (RoFiscal.Articles.TitleIX_X.roundHalfUpLei (base * rate / 100)), effective, .notApplicable, []⟩
  if f.taxableValueBaseLei < 0 || rate < 2 / 10 || 13 / 10 < rate then invalid458
  else match f.valuationMode with
  | .noTimelyValuationFallbackArt458_4 => notice458 f
  | .mixedUseDeclaredSplitArt459_1 =>
      match f.councilResRatePct, f.nonResidentialAreaFractionArt459_1, f.residentialReliefMultiplier with
      | some resRate, some fraction, some relief =>
          if resRate < 8 / 100 || 2 / 10 < resRate || fraction ≤ 0 || 1 ≤ fraction ||
              relief < 0 || 1 < relief then invalid458
          else
            let resTax := RoFiscal.Articles.TitleIX_X.applyCouncilSupplement
              (f.taxableValueBaseLei * (1 - fraction) * resRate * relief / 100) supplement
            let nonResTax := f.taxableValueBaseLei * fraction * rate / 100
            checkRateFloors458 f ⟨.taxComputedCurrentYear, .notApplicable,
              .determined (RoFiscal.Articles.TitleIX_X.roundHalfUpLei (resTax + nonResTax)), .notApplicable, .notApplicable, []⟩
      | _, _, _ => missing
  | mode =>
      match f.valuationOrEventYear with
      | none => missing
      | some evYr =>
          if evYr ≥ f.taxYear || f.taxYear - evYr > 5 then invalid458
          else if mode == .newConstructionValue5Yr_b then assessed f.taxableValueBaseLei .notApplicable
          else if mode == .acquisitionDeedValue5Yr_c then
            match f.deedStatesValue, f.lastFiscalDatabaseValueLei with
            | some true, _ => assessed f.taxableValueBaseLei .notApplicable
            | some false, some db => if db < 0 then invalid458 else assessed db .notApplicable
            | _, _ => missing
          else
            match evalNextWorkingDayVerdict (ymd f.taxYear 3 31) with
            | .value deadline =>
                match f.appraisalFiledDay, f.authorizedAppraiserVerified with
                | _, some false => invalid458
                | some day, some true =>
                    if day < ymd evYr 1 1 || ymd ((f.taxYear : Int) + 1) 1 1 ≤ day then invalid458
                    else if day ≤ deadline then assessed f.taxableValueBaseLei (.determined f.taxYear)
                    else ⟨.appraisalLateEffectiveNextYearArt458_1_a, .notApplicable, .notApplicable,
                          .determined (f.taxYear + 1), .notApplicable, []⟩
                | _, _ => missing
            | _ => outsideCalendar458

/-- The rate in percent of `Art. 458(3)` in its wording of 2025 (`fiscal_code_dated_articles.json`, snapshot
    2025-01-01): "Pentru clădirile nerezidențiale aflate în proprietatea persoanelor fizice, utilizate pentru
    activități din domeniul agricol, impozitul pe clădiri se calculează prin aplicarea unei cote de 0,4% asupra
    valorii impozabile a clădirii." -/
def agriculturalBuildingRatePct : Rat := 4 / 10

/-- The tax of a non-residential or mixed-use building of an individual (`Arts. 458, 459`). The residential
    share of a mixed-use building is a tax "conform art. 457" (`Art. 459(1)(a)`), so from
    `firstCoveredTaxYear` it takes the supplementary rate of the council (`OUG nr. 52/2026 art. II`): for 2027
    a pending act until the taxpayer states the rate, and from 2028 the pending inflation rate. A residential
    share fully relieved owes no Art. 457 tax, so it needs no supplementary rate.
    2025 computes from the wording of the consolidations of 2025 (`fiscal_code_dated_articles.json`): the same
    bands and modes, no rate floor (`Art. 458(2)`: "Cota impozitului pe clădiri se stabilește prin hotărâre a
    consiliului local"), and `Art. 459(1)` unchanged since 2021. A building used for agriculture takes
    `agriculturalBuildingRatePct` of `Art. 458(3)` in 2025 in place of the council rate, also on the share of
    `Art. 459(1)(b)` taxed "potrivit art. 458". An earlier year is before coverage. -/
def evalArt458And459IndividualNonResAndMixedBuilding
    (f : Art458_459IndividualBuildingFacts) : Verdict Art458_459IndividualBuildingResult :=
  if f.taxYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else if f.taxYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then
    match f.agriculturalUseArt458_3 with
    | none => .value (missing458 f)
    | some true => .value (assess458_459 { f with councilNonResRatePct := agriculturalBuildingRatePct } 0)
    | some false => .value (assess458_459 f 0)
  else if f.valuationMode != .mixedUseDeclaredSplitArt459_1 || f.residentialReliefMultiplier == some 0 then
    .value (assess458_459 f 0)
  else match f.councilSupplementaryRatePct with
    | some pct =>
        if pct < 0 then .value invalid458
        else (RoFiscal.Articles.TitleIX_X.evalCouncilSupplement f.taxYear
            (some ⟨pct.num.toNat, pct.den * 100, Nat.mul_pos pct.den_pos (by decide)⟩)).map (assess458_459 f)
    | none => (RoFiscal.Articles.TitleIX_X.evalCouncilSupplement f.taxYear).map (assess458_459 f)

/-!
## 7. Land Optional Council Exemptions (`Art. 464(2), (3)`)
-/

inductive Art464OptionalGround where
  | restitutedPublicInterest_abc
  | nonprofitExclusiveActivity_e
  | naturalCalamity2Yr_f
  | economicOperatorStateAidScheme_g
  | cadastreRegistration2Yr_i
  | testamentaryCulturalFoundation_j
  | law168_2020MilitaryDomicile_k
  | historicMonumentBuiltLand_m
deriving DecidableEq, Repr

structure Art464LandOptionalExemptionFacts where
  taxYear : Nat
  optionalGround : Art464OptionalGround
  councilResolutionAdopted : Option Bool
  councilResolutionYear : Option Nat
  councilReductionRatePct : Option Rat
  qualifyingAreaFraction : Option Rat
  supportingDocsFiledTimely : Option Bool
  priorYearTaxPaidTimely : Option Bool
  eventOrRegistrationYear : Option Nat
  stateAidSchemeCompliant : Option Bool
  /-- Ground `(m)` from `art464MonumentReferenceFirstYear`: whether the street or main façade of the monument was
      renovated or rehabilitated under `Legea nr. 422/2001` (`Art. 456(2)(s)`). The year the works were finished
      goes in `eventOrRegistrationYear`. -/
  facadeRenovatedArt456_2_s : Option Bool := none
deriving DecidableEq, Repr

structure Art464LandOptionalExemptionResult where
  status : Art456ExemptionStatus
  taxableMultiplier : Art455RatioStatus
  effectiveFromYear : Art455YearStatus
  art464_2_mStatutoryCrossRefAnomalyNoted : Art455BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art464MissingFacts (f : Art464LandOptionalExemptionFacts) : List FactKey :=
  if f.councilResolutionAdopted.isNone then
    [FactKey.inputFact "f_council_resolution_adopted" []]
  else
    let facade : Bool :=
      f.optionalGround == .historicMonumentBuiltLand_m &&
      RoFiscal.Articles.TitleIX_X.art464MonumentReferenceFirstYear ≤ f.taxYear
    (if facade then optFact f.facadeRenovatedArt456_2_s (FactKey.inputFact "f_facade_renovated_art456_2_s" []) else []) ++
    optFact f.councilResolutionYear (FactKey.inputFact "f_council_resolution_year" []) ++
    optFact f.supportingDocsFiledTimely (FactKey.inputFact "f_supporting_docs_filed_timely" []) ++
    optFact f.priorYearTaxPaidTimely (FactKey.inputFact "f_prior_year_tax_paid_timely" []) ++
    optFact f.councilReductionRatePct (FactKey.inputFact "f_council_reduction_rate_pct" []) ++
    optFact f.qualifyingAreaFraction (FactKey.inputFact "f_qualifying_area_fraction" []) ++
    (if f.optionalGround == .economicOperatorStateAidScheme_g then
      optFact f.stateAidSchemeCompliant (FactKey.inputFact "f_state_aid_scheme_compliant" [])
    else []) ++
    (if f.optionalGround == .naturalCalamity2Yr_f || f.optionalGround == .cadastreRegistration2Yr_i || facade then
      optFact f.eventOrRegistrationYear (FactKey.inputFact "f_event_or_registration_year" [])
    else [])

/-- Evaluates `Art. 464(2)` and `Art. 464(3)` across the optional land exemption
    groups, including 2-year windows (`(f)` calamities, `(i)` cadastre registration), state-aid scheme
    gate (`(g)`), and explicitly noting the `Art. 464(2)(m)` statutory cross-reference anomaly to `Art. 456(2)(t)`
    before `art464MonumentReferenceFirstYear`. From that year `(m)` refers to `Art. 456(2)(s)`: a monument whose
    "fațada stradală și/sau principală" was "renovată sau reabilitată", "pe o perioadă de 2 ani, începând cu data
    de 1 ianuarie a anului următor celui în care au fost finalizate lucrările". A year before
    `firstCoveredTaxYear` is before coverage, tested first: `Legea nr. 239/2025 art. XII` rewrote `(2)` from
    1 January 2026. -/
def evalArt464LandOptionalExemptionsAndProcedure
    (f : Art464LandOptionalExemptionFacts) : Verdict Art464LandOptionalExemptionResult :=
  if f.taxYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear 1 1)) else
  .value <|
  let monumentFacade : Bool :=
    f.optionalGround == .historicMonumentBuiltLand_m && RoFiscal.Articles.TitleIX_X.art464MonumentReferenceFirstYear ≤ f.taxYear
  let badQual : Bool :=
    match f.qualifyingAreaFraction with
    | some q => decide (q ≤ 0) || decide (1 < q)
    | none => false
  let badRed : Bool :=
    match f.councilReductionRatePct with
    | some r => decide (r ≤ 0) || decide (100 < r)
    | none => false
  let anomM : Art455BoolStatus :=
    if f.optionalGround == .historicMonumentBuiltLand_m && !monumentFacade then .yes else .notApplicable
  if badQual || badRed then
    { status := .invalidInput
    , taxableMultiplier := .notApplicable
    , effectiveFromYear := .notApplicable
    , art464_2_mStatutoryCrossRefAnomalyNoted := anomM
    , missingFacts := [] }
  else match f.councilResolutionAdopted with
  | some false =>
      { status := .reliefNotApplicableOrDenied
      , taxableMultiplier := .determined 1
      , effectiveFromYear := .notApplicable
      , art464_2_mStatutoryCrossRefAnomalyNoted := anomM
      , missingFacts := [] }
  | none =>
      { status := .needsEvidence
      , taxableMultiplier := .pendingEvidence
      , effectiveFromYear := .pendingEvidence
      , art464_2_mStatutoryCrossRefAnomalyNoted := anomM
      , missingFacts := art464MissingFacts f }
  | some true =>
      if monumentFacade && f.facadeRenovatedArt456_2_s == some false then
        ⟨.reliefNotApplicableOrDenied, .determined 1, .notApplicable, anomM, []⟩
      else if monumentFacade && f.facadeRenovatedArt456_2_s == none then
        ⟨.needsEvidence, .pendingEvidence, .pendingEvidence, anomM, art464MissingFacts f⟩
      else
      match f.councilResolutionYear, f.supportingDocsFiledTimely, f.priorYearTaxPaidTimely, f.councilReductionRatePct, f.qualifyingAreaFraction with
      | some resYr, some docsOk, some paidOk, some redPct, some qualFrac =>
          let effYr := resYr + 1
          let has2Yr : Bool :=
            f.optionalGround == .naturalCalamity2Yr_f || f.optionalGround == .cadastreRegistration2Yr_i ||
              monumentFacade
          let window :=
            if has2Yr then
              f.eventOrRegistrationYear.map fun ev =>
                (decide (ev + 1 ≤ f.taxYear ∧ f.taxYear ≤ ev + 2), max effYr (ev + 1))
            else some (true, effYr)
          let aidMissing : Bool :=
            f.optionalGround == .economicOperatorStateAidScheme_g && f.stateAidSchemeCompliant == none
          let aidBad : Bool :=
            f.optionalGround == .economicOperatorStateAidScheme_g && f.stateAidSchemeCompliant == some false
          if !docsOk || !paidOk || f.taxYear < effYr || f.taxYear > effYr + 1 || aidBad then
            ⟨.reliefNotApplicableOrDenied, .determined 1, .notApplicable, anomM, []⟩
          else match window, aidMissing with
          | some (false, _), _ => ⟨.reliefNotApplicableOrDenied, .determined 1, .notApplicable, anomM, []⟩
          | none, _ | _, true => ⟨.needsEvidence, .pendingEvidence, .pendingEvidence, anomM, art464MissingFacts f⟩
          | some (true, start), false =>
            let mult : Rat := 1 - qualFrac * (redPct / 100)
            { status := if mult == 0 then .fullExemptionOnQualifyingShare else .reductionAppliedOnQualifyingShare
            , taxableMultiplier := .determined mult
            , effectiveFromYear := .determined start
            , art464_2_mStatutoryCrossRefAnomalyNoted := anomM
            , missingFacts := [] }
      | _, _, _, _, _ =>
          { status := .needsEvidence
          , taxableMultiplier := .pendingEvidence
          , effectiveFromYear := .pendingEvidence
          , art464_2_mStatutoryCrossRefAnomalyNoted := anomM
          , missingFacts := art464MissingFacts f }

/-!
## 8. Land Governance, Corporate Agricultural Exception, Religious Land, Register & Council Competence
(`Arts. 465(2), (6), (7^1), (8), (9)`)
-/

inductive Art465CheckKind where
  | builtUpAreaConstructiiTariffBandArt465_2
  | corporateAgriculturalExceptionArt465_6
  | recognizedReligiousCultLandArt465_7_1
  | agriculturalRegisterEntryArt465_8
  | councilRateSettingCompetenceArt465_9
deriving DecidableEq, Repr

inductive Art465LocalityRank where
  | rank0
  | rankI
  | rankII
  | rankIII
  | rankIV
  | rankV
deriving DecidableEq, Repr

inductive Art465Zone where
  | zoneA
  | zoneB
  | zoneC
  | zoneD
deriving DecidableEq, Repr

inductive Art465GovernanceStatus where
  | compliantOrDetermined
  | outsideBuiltUpAreaArt465_7AppliesUnderArt465_6
  | builtUpAreaArt465_3To5Applies
  | ordinaryLandRulesApplyArt465_7_1
  | assimilatedUnproductiveZeroTaxArt465_7_1
  | nonCompliantOrInvalidAuthority
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

inductive Art465RateAuthority where
  | localCouncil
  | bucharestGeneralCouncilCgmb
  | bucharestSectorCouncil
  | otherAuthority
deriving DecidableEq, Repr

structure Art465GovernanceFacts where
  checkKind : Art465CheckKind
  localityRank : Option Art465LocalityRank
  zone : Option Art465Zone
  areaHectares : Option Rat
  adoptedTariffLeiPerHa : Option Rat
  isLegalPersonTaxpayer : Option Bool
  charterIncludesAgricultureArt465_6_a : Option Bool
  accountingHasAgriculturalRevenuesAndExpensesArt465_6_b : Option Bool
  revenuesAreOnlyLeaseOrUseTransferHg83 : Option Bool
  officiallyRecognizedReligiousCult : Option Bool
  usedForEconomicActivities : Option Bool
  supportingDocumentsAttachedArt465_8 : Option Bool
  signedByHeadOrAdultHouseholdMemberArt465_8 : Option Bool
  locationKindArt465_9 : Option Art455LocationKind
  adoptingAuthorityArt465_9 : Option Art465RateAuthority
deriving DecidableEq, Repr

structure Art465GovernanceResult where
  status : Art465GovernanceStatus
  statutoryMinLeiPerHa : Art455AmountStatus
  statutoryMaxLeiPerHa : Art455AmountStatus
  computedLandTaxLei : Art455AmountStatus
  competentAuthorityVerifiedArt465_9 : Art455BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art465MissingFacts (f : Art465GovernanceFacts) : List FactKey :=
  match f.checkKind with
  | .builtUpAreaConstructiiTariffBandArt465_2 =>
      optFact f.localityRank (FactKey.inputFact "f_locality_rank" []) ++
      optFact f.zone (FactKey.inputFact "f_zone" []) ++
      optFact f.areaHectares (FactKey.inputFact "f_area_hectares" []) ++
      optFact f.adoptedTariffLeiPerHa (FactKey.inputFact "f_adopted_tariff_lei_per_ha" [])
  | .corporateAgriculturalExceptionArt465_6 =>
      if f.isLegalPersonTaxpayer.isNone then
        [FactKey.inputFact "f_is_legal_person_taxpayer" []]
      else
        optFact f.charterIncludesAgricultureArt465_6_a (FactKey.inputFact "f_charter_includes_agriculture_art465_6_a" []) ++
        optFact f.accountingHasAgriculturalRevenuesAndExpensesArt465_6_b (FactKey.inputFact "f_accounting_has_agricultural_revenues_and_expenses_art465_6_b" []) ++
        optFact f.revenuesAreOnlyLeaseOrUseTransferHg83 (FactKey.inputFact "f_revenues_are_only_lease_or_use_transfer_hg83" [])
  | .recognizedReligiousCultLandArt465_7_1 =>
      optFact f.officiallyRecognizedReligiousCult (FactKey.inputFact "f_officially_recognized_religious_cult" []) ++
      optFact f.usedForEconomicActivities (FactKey.inputFact "f_used_for_economic_activities" [])
  | .agriculturalRegisterEntryArt465_8 =>
      optFact f.supportingDocumentsAttachedArt465_8 (FactKey.inputFact "f_supporting_documents_attached_art465_8" []) ++
      optFact f.signedByHeadOrAdultHouseholdMemberArt465_8 (FactKey.inputFact "f_signed_by_head_or_adult_household_member_art465_8" [])
  | .councilRateSettingCompetenceArt465_9 =>
      optFact f.locationKindArt465_9 (FactKey.inputFact "f_location_kind_art465_9" []) ++
      optFact f.adoptingAuthorityArt465_9 (FactKey.inputFact "f_adopting_authority_art465_9" [])

private def art465_2StatutoryBand : Art465LocalityRank → Art465Zone → Rat × Rat
  | .rank0,   .zoneA => (8282, 20706)
  | .rank0,   .zoneB => (6878, 17194)
  | .rank0,   .zoneC => (5199, 12998)
  | .rank0,   .zoneD => (3558,  8894)
  | .rankI,   .zoneA => (6878, 17194)
  | .rankI,   .zoneB => (5199, 12998)
  | .rankI,   .zoneC => (3558,  8894)
  | .rankI,   .zoneD => (1690,  4226)
  | .rankII,  .zoneA => (6042, 15106)
  | .rankII,  .zoneB => (4215, 10538)
  | .rankII,  .zoneC => (2668,  6670)
  | .rankII,  .zoneD => (1410,  3526)
  | .rankIII, .zoneA => (5236, 13090)
  | .rankIII, .zoneB => (3558,  8894)
  | .rankIII, .zoneC => (1690,  4226)
  | .rankIII, .zoneD => ( 984,  2439)
  | .rankIV,  .zoneA => ( 711,  1788)
  | .rankIV,  .zoneB => ( 569,  1422)
  | .rankIV,  .zoneC => ( 427,  1068)
  | .rankIV,  .zoneD => ( 278,   696)
  | .rankV,   .zoneA => ( 569,  1422)
  | .rankV,   .zoneB => ( 427,  1068)
  | .rankV,   .zoneC => ( 284,   710)
  | .rankV,   .zoneD => ( 142,   356)

/-- Evaluates `Art. 465(2), (6), (7^1), (8), (9)`:
    - `(2)`: validates statutory rank × zone `terenuri cu constructii` lei/ha table and multiplies hectares × tariff.
    - `(6)` + `HG pct. 83`: checks legal-person status (never assumed!), agricultural charter object,
      and accounting agricultural revenues/expenses (excluding pure lease/arenda revenues under `HG pct. 83`).
    - `(7^1)`: recognized religious cults/associations land without economic activity assimilated to unproductive (`0 lei`).
    - `(8)`: agricultural register entry/change documentary and signed household declaration gate.
    - `(9)`: verifies competent rate-setting authority (Local Council outside Bucharest; `CGMB` in Bucharest). -/
def evalArt465LandGovernanceCorporateExceptionAndRegister
    (f : Art465GovernanceFacts) : Art465GovernanceResult :=
  let badArea : Bool := match f.areaHectares with | some a => decide (a ≤ 0) | none => false
  let badTariff : Bool := match f.adoptedTariffLeiPerHa with | some t => decide (t < 0) | none => false
  if badArea || badTariff then
    { status := .invalidInput
    , statutoryMinLeiPerHa := .notApplicable
    , statutoryMaxLeiPerHa := .notApplicable
    , computedLandTaxLei := .notApplicable
    , competentAuthorityVerifiedArt465_9 := .notApplicable
    , missingFacts := [] }
  else match f.checkKind with
  | .builtUpAreaConstructiiTariffBandArt465_2 =>
      match f.localityRank, f.zone with
      | some rk, some zn =>
          let (lo, hi) := art465_2StatutoryBand rk zn
          match f.areaHectares, f.adoptedTariffLeiPerHa with
          | some ha, some tariff =>
              if tariff < lo || tariff > hi then
                { status := .nonCompliantOrInvalidAuthority
                , statutoryMinLeiPerHa := .determined lo
                , statutoryMaxLeiPerHa := .determined hi
                , computedLandTaxLei := .notApplicable
                , competentAuthorityVerifiedArt465_9 := .notApplicable
                , missingFacts := [] }
              else
                { status := .compliantOrDetermined
                , statutoryMinLeiPerHa := .determined lo
                , statutoryMaxLeiPerHa := .determined hi
                , computedLandTaxLei := .determined (ha * tariff)
                , competentAuthorityVerifiedArt465_9 := .notApplicable
                , missingFacts := [] }
          | _, _ =>
              { status := .needsEvidence
              , statutoryMinLeiPerHa := .determined lo
              , statutoryMaxLeiPerHa := .determined hi
              , computedLandTaxLei := .pendingEvidence
              , competentAuthorityVerifiedArt465_9 := .notApplicable
              , missingFacts := art465MissingFacts f }
      | _, _ =>
          { status := .needsEvidence
          , statutoryMinLeiPerHa := .pendingEvidence
          , statutoryMaxLeiPerHa := .pendingEvidence
          , computedLandTaxLei := .pendingEvidence
          , competentAuthorityVerifiedArt465_9 := .notApplicable
          , missingFacts := art465MissingFacts f }
  | .corporateAgriculturalExceptionArt465_6 =>
      match f.isLegalPersonTaxpayer with
      | some false =>
          { status := .builtUpAreaArt465_3To5Applies
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .notApplicable
          , competentAuthorityVerifiedArt465_9 := .notApplicable
          , missingFacts := [] }
      | none =>
          { status := .needsEvidence
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .notApplicable
          , competentAuthorityVerifiedArt465_9 := .notApplicable
          , missingFacts := art465MissingFacts f }
      | some true =>
          match f.charterIncludesAgricultureArt465_6_a, f.accountingHasAgriculturalRevenuesAndExpensesArt465_6_b, f.revenuesAreOnlyLeaseOrUseTransferHg83 with
          | some false, _, _ | _, some false, _ | _, _, some true =>
              { status := .builtUpAreaArt465_3To5Applies
              , statutoryMinLeiPerHa := .notApplicable
              , statutoryMaxLeiPerHa := .notApplicable
              , computedLandTaxLei := .notApplicable
              , competentAuthorityVerifiedArt465_9 := .notApplicable
              , missingFacts := [] }
          | some true, some true, some false =>
              { status := .outsideBuiltUpAreaArt465_7AppliesUnderArt465_6
              , statutoryMinLeiPerHa := .notApplicable
              , statutoryMaxLeiPerHa := .notApplicable
              , computedLandTaxLei := .notApplicable
              , competentAuthorityVerifiedArt465_9 := .notApplicable
              , missingFacts := [] }
          | _, _, _ =>
              { status := .needsEvidence
              , statutoryMinLeiPerHa := .notApplicable
              , statutoryMaxLeiPerHa := .notApplicable
              , computedLandTaxLei := .notApplicable
              , competentAuthorityVerifiedArt465_9 := .notApplicable
              , missingFacts := art465MissingFacts f }
  | .recognizedReligiousCultLandArt465_7_1 =>
      match f.officiallyRecognizedReligiousCult, f.usedForEconomicActivities with
      | some true, some false =>
          { status := .assimilatedUnproductiveZeroTaxArt465_7_1
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .determined 0
          , competentAuthorityVerifiedArt465_9 := .notApplicable
          , missingFacts := [] }
      | some false, _ | _, some true =>
          { status := .ordinaryLandRulesApplyArt465_7_1
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .notApplicable
          , competentAuthorityVerifiedArt465_9 := .notApplicable
          , missingFacts := [] }
      | _, _ =>
          { status := .needsEvidence
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .pendingEvidence
          , competentAuthorityVerifiedArt465_9 := .notApplicable
          , missingFacts := art465MissingFacts f }
  | .agriculturalRegisterEntryArt465_8 =>
      match f.supportingDocumentsAttachedArt465_8, f.signedByHeadOrAdultHouseholdMemberArt465_8 with
      | some true, some true =>
          { status := .compliantOrDetermined
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .notApplicable
          , competentAuthorityVerifiedArt465_9 := .notApplicable
          , missingFacts := [] }
      | some false, _ | _, some false =>
          { status := .nonCompliantOrInvalidAuthority
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .notApplicable
          , competentAuthorityVerifiedArt465_9 := .notApplicable
          , missingFacts := [] }
      | _, _ =>
          { status := .needsEvidence
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .notApplicable
          , competentAuthorityVerifiedArt465_9 := .notApplicable
          , missingFacts := art465MissingFacts f }
  | .councilRateSettingCompetenceArt465_9 =>
      match f.locationKindArt465_9, f.adoptingAuthorityArt465_9 with
      | some .communeTownOrMunicipalityOutsideBucharest, some .localCouncil
      | some .bucharestSector, some .bucharestGeneralCouncilCgmb =>
          { status := .compliantOrDetermined
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .notApplicable
          , competentAuthorityVerifiedArt465_9 := .yes
          , missingFacts := [] }
      | some _, some _ =>
          { status := .nonCompliantOrInvalidAuthority
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .notApplicable
          , competentAuthorityVerifiedArt465_9 := .no
          , missingFacts := [] }
      | _, _ =>
          { status := .needsEvidence
          , statutoryMinLeiPerHa := .notApplicable
          , statutoryMaxLeiPerHa := .notApplicable
          , computedLandTaxLei := .notApplicable
          , competentAuthorityVerifiedArt465_9 := .pendingEvidence
          , missingFacts := art465MissingFacts f }

/-!
## 9. Universal Kernel-Checked Proofs & Concrete Regressions
-/

/-- Arts. 455(1) & 463(1): property situated outside Romania never triggers Romanian building/land tax or fee. -/
theorem art455_463_outside_romania_never_liable
    (f : Art455_463GeneralFacts)
    (hYr : ¬ (f.taxYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear))
    (hOut : f.situatedInRomania = some false)
    (hTax : f.annualTaxBaseLei = none)
    (hShare : f.individualOwnerShareFraction = none)
    (hFee : f.feePeriodFractionOfYear = none)
    (hCo : f.coOwnerCount = none) :
    (evalArt455To463PropertyTaxVsFeeAndBudget f).map (·.obligationKind) = .value (.outsideRomanianSitus) := by
  simp [evalArt455To463PropertyTaxVsFeeAndBudget, hYr, hOut, hTax, hShare, hFee, hCo, Core.Verdict.map]

/-- Art. 456(3^1): from `greenhouseHalfReductionFirstYear` (unlike the full exemption of 2026 and 2027), a
    100% qualifying greenhouse/silo building ALWAYS receives a 50% reduction (`taxableMultiplier = 1/2`),
    NEVER 0. -/
theorem art456_greenhouse_half_reduction_from_its_first_year
    (yr : Nat)
    (hYr : greenhouseHalfReductionFirstYear ≤ yr) :
    (evalArt456BuildingExemptionsAndGreenhouse {
      route := .greenhouseSiloArt456_3
      taxYear := yr
      qualifyingAreaOrOwnershipFraction := some 1
      optionalGround := none
      councilResolutionAdopted := none
      councilResolutionYear := none
      councilReductionRatePct := none
      supportingDocsFiledTimely := none
      priorYearTaxPaidTimely := none
      stateAidCompliantIfRequired := none
      eventOrReceptionYear := none
      renovationAssessmentDay := none
      renovationPermitDay := none
      finalReceptionDay := none
      finalReceptionPending := none
      beneficiaryPlusSpouseShareFraction := none
      beneficiaryOwnsPositiveShare := none
    }).map (·.taxableMultiplier) = .value (.determined ((1 : Rat) / 2)) := by
  have hFirst : greenhouseHalfReductionFirstYear = 2028 := rfl
  have h2 : ¬ (yr < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear) := by simp [RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear]; omega
  have h3 : ¬ (yr < greenhouseHalfReductionFirstYear) := by omega
  have h4 : ¬ ((1 : Rat) ≤ 0) := by decide
  have h5 : (1 : Rat) - ((1 : Rat) / 2) = (1 : Rat) / 2 := by decide +kernel
  simp [evalArt456BuildingExemptionsAndGreenhouse, h2, h3, h4, h5, Core.Verdict.map]

/-- Art. 465(6): natural persons NEVER qualify for the corporate intravilan-to-extravilan agricultural exception. -/
theorem art465_6_natural_person_stays_built_up_area
    (f : Art465GovernanceFacts)
    (hKind : f.checkKind = .corporateAgriculturalExceptionArt465_6)
    (hNat : f.isLegalPersonTaxpayer = some false)
    (hArea : f.areaHectares = none)
    (hTariff : f.adoptedTariffLeiPerHa = none) :
    (evalArt465LandGovernanceCorporateExceptionAndRegister f).status = .builtUpAreaArt465_3To5Applies := by
  simp [evalArt465LandGovernanceCorporateExceptionAndRegister, hKind, hNat, hArea, hTariff]

/-- Concrete kernel-checked regressions across all 6 evaluators. -/
theorem art455_465_concrete_checks :
    -- 1. Art. 455(2),(3),(5),(5^1): Bucharest state-domain building leased to private entity + intra-year switch
    let bFee := evalArt455To463PropertyTaxVsFeeAndBudget {
      propertyKind := .buildingArt455
      situatedInRomania := some true
      ownershipRegime := .stateOrUatDomainConcededOrLeasedToNonPublicEntity
      subsequentSubTransferToThirdParty := some true
      publicDomainFinalUse := some .otherEconomicOrRecreational
      locationKind := .bucharestSector
      taxYear := 2026
      annualTaxBaseLei := some 12000
      coOwnerCount := none
      individualSharesDeterminable := none
      individualOwnerShareFraction := none
      intraYearSwitchFromTaxToFeeOccurred := some true
      feePeriodFractionOfYear := some ((1 : Rat) / 4)
    }
    -- 2. Art. 463(4) land fee > 1 month: 3 full months + 15/30 days = 3.5/12 of 12,000 = 3,500 lei
    let lPro := evalArt455To463PropertyFeeProration {
      propertyKind := .landArt463
      taxYear := 2026
      annualEquivalentFeeLei := 12000
      durationKind := .overOneMonthByMonthsAndPartialDays
      fullMonths := some 3
      partialMonthDays := some 15
      daysInPartialMonth := some 30
      contractDaysUnderOneMonth := none
      contractHoursUnderOneMonth := none
    }
    -- 3. Art. 456(3), (3^1) greenhouse: 2026 and 2027 -> 0 (exempt); 2028 -> 1/2 (50% reduction)
    let greenhouse : Art456BuildingExemptionFacts := {
      route := .greenhouseSiloArt456_3
      taxYear := 2026
      qualifyingAreaOrOwnershipFraction := some 1
      optionalGround := none
      councilResolutionAdopted := none
      councilResolutionYear := none
      councilReductionRatePct := none
      supportingDocsFiledTimely := none
      priorYearTaxPaidTimely := none
      stateAidCompliantIfRequired := none
      eventOrReceptionYear := none
      renovationAssessmentDay := none
      renovationPermitDay := none
      finalReceptionDay := none
      finalReceptionPending := none
      beneficiaryPlusSpouseShareFraction := none
      beneficiaryOwnsPositiveShare := none
    }
    let gh2026 := evalArt456BuildingExemptionsAndGreenhouse greenhouse
    -- 4. Art. 458(1)(a) late appraisal (filed 2026-04-01 after 31 March) -> effective 2027
    let lateApp := evalArt458And459IndividualNonResAndMixedBuilding {
      valuationMode := .anevarAppraisalReport5Yr_a
      taxYear := 2026
      councilNonResRatePct := 1
      councilResRatePct := none
      prior2025NonResRatePct := none
      prior2025ResRatePct := none
      taxableValueBaseLei := 500000
      valuationOrEventYear := some 2025
      appraisalFiledDay := some (ymd 2026 4 1)
      authorizedAppraiserVerified := some true
      deedStatesValue := none
      lastFiscalDatabaseValueLei := none
      taxpayerEnrolledInSpv := none
      noticeChannelUsed := none
      noticeCommunicatedDay := none
      nonResidentialAreaFractionArt459_1 := none
      residentialReliefMultiplier := none
      councilSupplementaryRatePct := none
    }
    -- 6. Art. 459(1): a mixed-use building of 100,000 lei, half residential at 0.1%, half business at 1%
    let mixed : Art458_459IndividualBuildingFacts := {
      valuationMode := .mixedUseDeclaredSplitArt459_1
      taxYear := 2026
      councilNonResRatePct := 1
      councilResRatePct := some (1 / 10)
      prior2025NonResRatePct := some 1
      prior2025ResRatePct := some (1 / 10)
      taxableValueBaseLei := 100000
      valuationOrEventYear := none
      appraisalFiledDay := none
      authorizedAppraiserVerified := none
      deedStatesValue := none
      lastFiscalDatabaseValueLei := none
      taxpayerEnrolledInSpv := none
      noticeChannelUsed := none
      noticeCommunicatedDay := none
      nonResidentialAreaFractionArt459_1 := some (1 / 2)
      residentialReliefMultiplier := some 1
      councilSupplementaryRatePct := none
    }
    -- 5. Art. 465(9): Bucharest sector council is NOT competent to set Art. 465(2)/(7) rates (must be CGMB!)
    let badAuth := evalArt465LandGovernanceCorporateExceptionAndRegister {
      checkKind := .councilRateSettingCompetenceArt465_9
      localityRank := none
      zone := none
      areaHectares := none
      adoptedTariffLeiPerHa := none
      isLegalPersonTaxpayer := none
      charterIncludesAgricultureArt465_6_a := none
      accountingHasAgriculturalRevenuesAndExpensesArt465_6_b := none
      revenuesAreOnlyLeaseOrUseTransferHg83 := none
      officiallyRecognizedReligiousCult := none
      usedForEconomicActivities := none
      supportingDocumentsAttachedArt465_8 := none
      signedByHeadOrAdultHouseholdMemberArt465_8 := none
      locationKindArt465_9 := some .bucharestSector
      adoptingAuthorityArt465_9 := some .bucharestSectorCouncil
    }
    bFee.map (·.obligationKind) = .value (.propertyFee) ∧
    bFee.map (·.debtorBasis) = .value (.directContractCounterpartyOfPublicEntity) ∧
    bFee.map (·.budgetDestination) = .value (.localBudgetBucharestSector) ∧
    bFee.map (·.intraYearSwitchCompensationOrRefundLei) = .value (.determined 3000) ∧
    bFee.map (·.compensationOrRefundYear) = .value (.determined 2027) ∧
    -- Art. 455(1), (6) of 2025: a sole private owner bears the whole 1,000 lei; state property waits for 2026
    (evalArt455To463PropertyTaxVsFeeAndBudget
      { propertyKind := .buildingArt455, situatedInRomania := some true, ownershipRegime := .privateOwnership,
        subsequentSubTransferToThirdParty := none, publicDomainFinalUse := none,
        locationKind := .communeTownOrMunicipalityOutsideBucharest, taxYear := 2025, annualTaxBaseLei := some 1000,
        coOwnerCount := some 1, individualSharesDeterminable := none, individualOwnerShareFraction := none,
        intraYearSwitchFromTaxToFeeOccurred := none, feePeriodFractionOfYear := none }).map (·.ownerTaxShareLei) =
      .value (.determined 1000) ∧
    evalArt455To463PropertyTaxVsFeeAndBudget
      { propertyKind := .buildingArt455, situatedInRomania := some true,
        ownershipRegime := .stateOrUatDomainConcededOrLeasedToNonPublicEntity,
        subsequentSubTransferToThirdParty := some true, publicDomainFinalUse := some .otherEconomicOrRecreational,
        locationKind := .bucharestSector, taxYear := 2025, annualTaxBaseLei := some 12000, coOwnerCount := none,
        individualSharesDeterminable := none, individualOwnerShareFraction := none,
        intraYearSwitchFromTaxToFeeOccurred := some true, feePeriodFractionOfYear := some ((1 : Rat) / 4) } =
      .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    lPro.map (·.proratedFeeLei) = .value (.determined 3500) ∧
    gh2026.map (·.taxableMultiplier) = .value (.determined 0) ∧
    (evalArt456BuildingExemptionsAndGreenhouse { greenhouse with taxYear := 2027 }).map (·.taxableMultiplier) =
      .value (.determined 0) ∧
    (evalArt456BuildingExemptionsAndGreenhouse { greenhouse with taxYear := 2028 }).map (·.taxableMultiplier) =
      .value (.determined (1 / 2)) ∧
    evalArt456BuildingExemptionsAndGreenhouse { greenhouse with taxYear := 2025 } =
      .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    lateApp.map (·.status) = .value .appraisalLateEffectiveNextYearArt458_1_a ∧
    lateApp.map (·.appraisalEffectiveYear) = .value (.determined 2027) ∧
    -- 6. Art. 459(1)(a): the residential share of 2027 takes the supplementary rate, 550 lei become 554
    (evalArt458And459IndividualNonResAndMixedBuilding mixed).map (·.taxDueLei) = .value (.determined 550) ∧
    evalArt458And459IndividualNonResAndMixedBuilding { mixed with taxYear := 2027 } =
      .blocked (.pendingAct "councilSupplementaryRate" (ymd 2027 1 1)) ∧
    (evalArt458And459IndividualNonResAndMixedBuilding
      { mixed with taxYear := 2027, councilSupplementaryRatePct := some (73 / 10) }).map (·.taxDueLei) =
      .value (.determined 554) ∧
    (evalArt458And459IndividualNonResAndMixedBuilding
      { mixed with taxYear := 2027, councilSupplementaryRatePct := some 0 }).map (·.taxDueLei) =
      .value (.determined 550) ∧
    evalArt458And459IndividualNonResAndMixedBuilding { mixed with taxYear := 2028 } =
      .blocked (.pendingAct "localTaxInflationRate" (ymd 2028 1 1)) ∧
    -- A fully relieved residential share needs no supplementary rate: 50% of 100,000 lei at 1% is 500 lei
    (evalArt458And459IndividualNonResAndMixedBuilding
      { mixed with taxYear := 2027, residentialReliefMultiplier := some 0 }).map (·.taxDueLei) =
      .value (.determined 500) ∧
    -- 2025 has no floor and no supplement; agricultural use is asked first, and 2024 is before coverage
    (evalArt458And459IndividualNonResAndMixedBuilding
      { mixed with
        taxYear := 2025
        prior2025NonResRatePct := none
        prior2025ResRatePct := none
        agriculturalUseArt458_3 := some false }).map (·.taxDueLei) = .value (.determined 550) ∧
    (evalArt458And459IndividualNonResAndMixedBuilding { mixed with taxYear := 2025 }).map (·.status) =
      .value .needsEvidence ∧
    -- Art. 458(3) of 2025: 0.4% on a building used for agriculture, 400 lei on 100,000 lei, and on the share of
    -- Art. 459(1)(b) 50 lei + 200 lei
    (evalArt458And459IndividualNonResAndMixedBuilding
      { mixed with
        taxYear := 2025
        valuationMode := .newConstructionValue5Yr_b
        valuationOrEventYear := some 2022
        agriculturalUseArt458_3 := some true }).map (·.taxDueLei) = .value (.determined 400) ∧
    (evalArt458And459IndividualNonResAndMixedBuilding
      { mixed with taxYear := 2025, agriculturalUseArt458_3 := some true }).map (·.taxDueLei) =
      .value (.determined 250) ∧
    evalArt458And459IndividualNonResAndMixedBuilding { mixed with taxYear := 2024 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    badAuth.competentAuthorityVerifiedArt465_9 = .no := by
  decide +kernel

theorem art455_465_missing_facts_checks :
    (evalArt455To463PropertyTaxVsFeeAndBudget
      { propertyKind := .buildingArt455, situatedInRomania := none, ownershipRegime := .privateOwnership,
        subsequentSubTransferToThirdParty := none, publicDomainFinalUse := none,
        locationKind := .communeTownOrMunicipalityOutsideBucharest, taxYear := 2026, annualTaxBaseLei := none,
        coOwnerCount := none, individualSharesDeterminable := none, individualOwnerShareFraction := none,
        intraYearSwitchFromTaxToFeeOccurred := none, feePeriodFractionOfYear := none }).map (·.missingFacts) =
      .value [FactKey.inputFact "f_situated_in_romania" []] ∧
    (evalArt455To463PropertyFeeProration
      { propertyKind := .landArt463, taxYear := 2026, annualEquivalentFeeLei := 12000,
        durationKind := .overOneMonthByMonthsAndPartialDays, fullMonths := some 3, partialMonthDays := some 15,
        daysInPartialMonth := none, contractDaysUnderOneMonth := none, contractHoursUnderOneMonth := none }).map (·.missingFacts) =
      .value [FactKey.inputFact "f_days_in_partial_month" []] ∧
    (evalArt456BuildingExemptionsAndGreenhouse
      { route := .greenhouseSiloArt456_3, taxYear := 2026, qualifyingAreaOrOwnershipFraction := none,
        optionalGround := none, councilResolutionAdopted := none, councilResolutionYear := none,
        councilReductionRatePct := none, supportingDocsFiledTimely := none, priorYearTaxPaidTimely := none,
        stateAidCompliantIfRequired := none, eventOrReceptionYear := none, renovationAssessmentDay := none,
        renovationPermitDay := none, finalReceptionDay := none, finalReceptionPending := none,
        beneficiaryPlusSpouseShareFraction := none, beneficiaryOwnsPositiveShare := none }).map (·.missingFacts) =
      .value [FactKey.inputFact "f_qualifying_area_or_ownership_fraction" []] ∧
    (evalArt458And459IndividualNonResAndMixedBuilding
      { valuationMode := .newConstructionValue5Yr_b, taxYear := 2025, councilNonResRatePct := 1,
        councilResRatePct := none, prior2025NonResRatePct := none, prior2025ResRatePct := none,
        taxableValueBaseLei := 100000, valuationOrEventYear := some 2022, appraisalFiledDay := none,
        authorizedAppraiserVerified := none, deedStatesValue := none, lastFiscalDatabaseValueLei := none,
        taxpayerEnrolledInSpv := none, noticeChannelUsed := none, noticeCommunicatedDay := none,
        nonResidentialAreaFractionArt459_1 := none, residentialReliefMultiplier := none,
        councilSupplementaryRatePct := none, agriculturalUseArt458_3 := none }).map (·.missingFacts) =
      .value [FactKey.inputFact "f_agricultural_use_art458_3" []] ∧
    (evalArt464LandOptionalExemptionsAndProcedure
      { taxYear := 2027, optionalGround := .historicMonumentBuiltLand_m, councilResolutionAdopted := some true,
        councilResolutionYear := some 2026, councilReductionRatePct := some 100, qualifyingAreaFraction := some 1,
        supportingDocsFiledTimely := some true, priorYearTaxPaidTimely := some true,
        eventOrRegistrationYear := some 2026, stateAidSchemeCompliant := none,
        facadeRenovatedArt456_2_s := none }).map (·.missingFacts) =
      .value [FactKey.inputFact "f_facade_renovated_art456_2_s" []] ∧
    (evalArt465LandGovernanceCorporateExceptionAndRegister
      { checkKind := .corporateAgriculturalExceptionArt465_6, localityRank := none, zone := none,
        areaHectares := none, adoptedTariffLeiPerHa := none, isLegalPersonTaxpayer := none,
        charterIncludesAgricultureArt465_6_a := none, accountingHasAgriculturalRevenuesAndExpensesArt465_6_b := none,
        revenuesAreOnlyLeaseOrUseTransferHg83 := none, officiallyRecognizedReligiousCult := none,
        usedForEconomicActivities := none, supportingDocumentsAttachedArt465_8 := none,
        signedByHeadOrAdultHouseholdMemberArt465_8 := none, locationKindArt465_9 := none,
        adoptingAuthorityArt465_9 := none }).missingFacts =
      [FactKey.inputFact "f_is_legal_person_taxpayer" []] := by
  decide +kernel

end RoFiscal.Articles.Art455_465
