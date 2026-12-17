-- ABOUTME: Independent 2026 statutory assessment core for Romanian local property, land and vehicle taxes.
-- ABOUTME: Computes exact lei, separates local evidence from national tables, and models Title X fiscal-year liabilities.
import RoFiscal.Core.Money
import RoFiscal.Core.Time
import RoFiscal.Core.Verdict

namespace RoFiscal.BlindTitleIXXAstra
open RoFiscal.Core

/- Source: fiscal_code_official.json, 2026-12-10, raw SHA-256
d61055e7bd9d2efb8bfb8fe77b584ea10e47e576bc6d8fbb8ac2548b8a630a23.
Title IX computes the listed national base regimes for tax year 2026 as assessed under
the consolidated law. Art. 489 surcharges and individual reductions/exemptions require
separate municipal/taxpayer evidence. Amounts throughout are exact lei before collection
rounding. The snapshot predates OUG 52/2026, Arts. III and XV(2). From 1 January
2027, L. 239/2025 Art. XII point 33 is repealed and point 32 is deferred until
1 January 2028. OUG 78/2025 Art. I replaces the emissions table.
OUG 9/2026 Art. VII restores the 50- and 100-year age reductions in the 2026 assessment.
Dates are nominal statutory deadlines before general procedural adjustments.
A disputed code identifies the paragraph whose factual input or interpretation is missing. -/

private def bindV (v : Verdict α) (next : α → Verdict β) : Verdict β :=
  match v with
  | .blocked b => .blocked b
  | .value a => next a
  | .ask q y n => .ask q (bindV y next) (bindV n next)

local instance : Monad Verdict where
  pure := .value
  bind := bindV

private def requireFact (art : Nat) : Option α → Verdict α
  | none => .blocked (.disputed art)
  | some a => .value a

private def inBand (art : Nat) (lo hi : Rat) (input : Option Rat) : Verdict Rat := do
  let v ← requireFact art input
  if v < lo || hi < v then .blocked (.conflict art art) else pure v

/-- Distinguishes unknown from established non-delivery. -/
inductive Delivery where | unknown | never | onDay (day : Day)
deriving Repr, DecidableEq

private def timely (code : Nat) (cutoff : Day) : Delivery → Verdict Bool
  | .unknown => .blocked (.disputed code)
  | .never => .value false
  | .onDay d => .value (decide (d ≤ cutoff))

inductive Zone where | a | b | c | d deriving DecidableEq, Repr
abbrev Rank := Fin 6
private def byZone (z : Zone) (a b c d : α) : α :=
  match z with | .a => a | .b => b | .c => c | .d => d

/-- Art. 457(6), also incorporated by Art. 465(7). -/
def locationFactor (r : Rank) (z : Zone) : Rat :=
  let v : Vector Nat 6 := byZone z
    #v[260,250,240,230,110,105] #v[250,240,230,220,105,100]
    #v[240,230,220,210,100,95] #v[230,220,210,200,95,90]
  (v[r] : Rat) / 100

inductive Fabric where | treated | untreated | annexTreated | annexUntreated deriving Repr
inductive Level where | ordinary | lowerOrAtticHousing | lowerOrAtticOther deriving Repr
inductive FloorArea where | built (m2 : Rat) | usefulOnly (m2 : Rat) deriving Repr

private def unitValue (f : Fabric) (allUtilities : Bool) : Nat :=
  match f with
  | .treated => if allUtilities then 2677 else 1606
  | .untreated => if allUtilities then 803 else 535
  | .annexTreated => if allUtilities then 535 else 469
  | .annexUntreated => if allUtilities then 335 else 201

/-- Art. 457(2)–(6²). Apply to homogeneous areas and sum. Effective completion year
includes a qualifying major structural renovation only if value grew at least 50%. -/
def completionYear (built renovation : Nat) (major : Bool) (before after : Rat) : Verdict Nat :=
  if before < 0 || after < 0 || renovation < built then .blocked (.conflict 45762 45762)
  else if major && before == 0 then .blocked (.disputed 45762)
  else .value (if major && before * 3 ≤ after * 2 then renovation else built)

def residentialBase (f : Fabric) (allUtilities : Bool) (level : Level)
    (floorArea : FloorArea) (r : Rank) (z : Zone) (effectiveYear : Nat) : Verdict Rat :=
  let m := match floorArea with | .built x => x | .usefulOnly x => x * 14 / 10
  let floorShare : Rat := match level with
    | .ordinary => 1 | .lowerOrAtticHousing => 3/4 | .lowerOrAtticOther => 1/2
  let age := 2026 - effectiveYear
  let ageShare : Rat := if age > 100 then 3/4 else if age ≥ 50 then 85/100 else 1
  if m < 0 || effectiveYear == 0 || effectiveYear > 2026 then .blocked (.conflict 457 457)
  else .value (m * (unitValue f allUtilities : Rat) * locationFactor r z * floorShare * ageShare)

/-- Rates are exact basis points; Art. 457(1¹)/458(2) constrain the chosen 2026 rate.
The official Art. 457(1¹) omits its year after “pentru anul”; this specification uses the
2026 annual assessment context. Art. 460 has its own rules for legal persons in 2026. -/
structure CouncilRate where
  currentBps : Option Rat
  prior2025Bps : Option Rat

private def buildingRate (residential individual : Bool) (c : CouncilRate) : Verdict Rat := do
  let article := if individual then (if residential then 4571 else 4581) else 46010
  let r ← inBand article (if residential then 8 else 20) (if residential then 20 else 130) c.currentBps
  if individual then
    let old ← requireFact article c.prior2025Bps
    if old < 0 || r < old then return ← .blocked (.conflict article 2025)
  return r / 10000

def residentialIndividual (base : Rat) (c : CouncilRate) : Verdict Rat := do
  if base < 0 then return ← .blocked (.conflict 457 457)
  return base * (← buildingRate true true c)

/-- Art. 458(1)(a)–(c). The alternatives are legal bases, not cumulative sums.
Use noQualifyingBasis only after checking all three. A transfer with no price uses the
last local tax-roll value. An unknown roll value is a missing amount. -/
inductive IndividualBasis where
  | unknown | noQualifyingBasis
  | appraisal (drawnYear : Nat) (filed : Delivery) (lei : Rat)
  | newBuild (completedYear : Nat) (finalWorksLei : Rat)
  | acquisition (acquiredYear : Nat) (deedLei rollLei : Option Rat)

private def inPriorFive (year : Nat) := decide (2021 ≤ year ∧ year ≤ 2025)

private def chooseBasis : IndividualBasis → Verdict (Option Rat)
  | .unknown => .blocked (.disputed 4581)
  | .noQualifyingBasis => .value none
  | .appraisal y filing amount => do
    if !inPriorFive y then return none
    if ← timely 4581 (ymd 2026 3 31) filing then return some amount else return none
  | .newBuild y v => .value (if inPriorFive y then some v else none)
  | .acquisition y deed roll => do
    if !inPriorFive y then return none
    return some (← requireFact 4581 (deed.orElse (fun _ => roll)))

/-- When only a stale/late report is supplied, the caller has ruled out qualifying
construction and acquisition evidence. Notice must be communicated by the previous Oct 31. -/
def nonresIndividual (e : IndividualBasis) (residentialFallback : Rat) (notice : Delivery)
    (c : CouncilRate) : Verdict Rat := do
  match ← chooseBasis e with
  | some v =>
    if v < 0 then return ← .blocked (.conflict 4581 4581)
    return v * (← buildingRate false true c)
  | none =>
    if residentialFallback < 0 then return ← .blocked (.conflict 457 4584)
    if ← timely 4584 (ymd 2025 10 31) notice then return residentialFallback / 50
    return residentialFallback * (← buildingRate false true c)

inductive MixedPF where
  | fiscalDomicileNoEconomicActivity | nonresAreaUndeclared
  | declared (nonresBase457 : Rat) | unknown

def mixedIndividual (totalBase457 : Rat) (useCase : MixedPF)
    (homeRate businessRate : CouncilRate) : Verdict Rat := do
  if totalBase457 < 0 then return ← .blocked (.conflict 459 457)
  match useCase with
  | .unknown => .blocked (.disputed 459)
  | .fiscalDomicileNoEconomicActivity => residentialIndividual totalBase457 homeRate
  | .nonresAreaUndeclared => pure (totalBase457 * 3 / 1000)
  | .declared n =>
    if n < 0 || totalBase457 < n then return ← .blocked (.conflict 459 457)
    let home ← if totalBase457 == n then pure 0 else residentialIndividual (totalBase457 - n) homeRate
    if n == 0 then return home
    return home + n * (← buildingRate false true businessRate)

/-- Allocated taxable values at the prior Dec 31 under Art. 460(5). Ordinary and
agricultural nonresidential components are disjoint. -/
structure CorporateBase where
  home : Rat
  nonres : Rat
  agricultural : Rat

inductive UpdateStatus where
  | unknown | current | stale | finalBankruptcy | exempt456_1

/-- Art. 460(6): a late appraisal is effective next year. effectiveYear denotes the
previously effective update. valuationReferenceYear is the year of the valuation date;
a new qualifying report must be filed by the first deadline. -/
def revaluationStatus (effectiveYear : Option Nat) (valuationReferenceYear : Nat) (filed : Delivery) :
    Verdict UpdateStatus := do
  if let some old := effectiveYear then
    if old > 2025 then return ← .blocked (.conflict 4606 4606)
    if inPriorFive old then return .current
  if inPriorFive valuationReferenceYear then
    if ← timely 4606 (ymd 2026 3 31) filed then return .current
  let _ ← requireFact 4606 effectiveYear
  return .stale

def corporateBuilding (b : CorporateBase) (status : UpdateStatus) (notice : Delivery)
    (homeRate businessRate : CouncilRate) : Verdict Rat := do
  if b.home < 0 || b.nonres < 0 || b.agricultural < 0 then return ← .blocked (.conflict 460 460)
  let mut agriOrdinary := true
  match status with
  | .exempt456_1 => return 0
  | .unknown => return ← .blocked (.disputed 4606)
  | .stale =>
    if ← timely 4608 (ymd 2025 10 31) notice then return (b.home+b.nonres+b.agricultural)/20
    -- Last sentence of (8) refers expressly to (1) or (2), omitting (3).
    agriOrdinary := false
  | .current | .finalBankruptcy => pure ()
  let h ← if b.home == 0 then pure 0 else pure (b.home * (← buildingRate true false homeRate))
  let business := b.nonres + (if agriOrdinary then 0 else b.agricultural)
  let n ← if business == 0 then pure 0 else pure (business * (← buildingRate false false businessRate))
  return h+n+(if agriOrdinary then b.agricultural / 250 else 0)

/-- Arts. 461(1) and 466(1), for ordinary ownership. Window.stop is the first day
no longer owned. Use the legally established acquisition date, including deemed dates. -/
def ownerLiable2026 (owned : Option Window) : Verdict Bool := do
  let w ← requireFact 4611 owned
  if !w.wellFormed then .blocked (.conflict 4611 4612) else pure (w.contains (ymd 2025 12 31))

/-- Final ordinary owner's assessment. The share and any exemption or partial relief
must be established separately under Arts. 455–456 or 463–464. Exempt and non-owning
taxpayers do not need council-rate evidence to establish zero. A supplementary local
levy under Art. 489 needs its own assessment and is outside this base schedule. -/
def ownerAnnual (owned : Option Window) (liableFraction : Option Rat) (baseTax : Verdict Rat) :
    Verdict Rat := do
  if !(← ownerLiable2026 owned) then return 0
  let f ← inBand 4556 0 1 liableFraction
  if f == 0 then return 0
  return (← baseTax) * f

structure Due where
  day : Day
  lei : Rat
deriving DecidableEq, Repr

/-- Arts. 462, 467, 472: input is the annual aggregate for one taxpayer, asset class
and local budget. An advance is a full-year settlement, never a partial transfer. -/
def localInstalments (annual : Rat) (fullAdvance : Option Day) (rebateBps : Option Rat) :
    Verdict (List Due) := do
  if annual < 0 then return ← .blocked (.conflict 462 467)
  let first := ymd 2026 3 31
  if let some paid := fullAdvance then
    if paid < ymd 2026 1 1 then return ← .blocked (.outOfScope 2026)
    if paid ≤ first then
      let r ← inBand 4622 0 1000 rebateBps
      return [⟨first,annual*(1-r/10000)⟩]
  if annual ≤ 50 then return [⟨first,annual⟩]
  return [⟨first,annual/2⟩,⟨ymd 2026 9 30,annual/2⟩]

inductive LandUse where
  | built | arable | pasture | hay | vine | orchard | forest | water | roads | barren | commercialBeach
deriving DecidableEq, Repr

abbrev Band := Nat × Nat

def urbanBuiltBand (r : Rank) (z : Zone) : Band :=
  let v : Vector Band 6 := byZone z
    #v[(8282,20706),(6878,17194),(6042,15106),(5236,13090),(711,1788),(569,1422)]
    #v[(6878,17194),(5199,12998),(4215,10538),(3558,8894),(569,1422),(427,1068)]
    #v[(5199,12998),(3558,8894),(2668,6670),(1690,4226),(427,1068),(284,710)]
    #v[(3558,8894),(1690,4226),(1410,3526),(984,2439),(278,696),(142,356)]
  v[r]

private def urbanOther (z : Zone) : LandUse → Option Nat
  | .built => none
  | .arable | .forest => some (byZone z 75 56 51 41)
  | .pasture | .hay => some (byZone z 56 51 41 36)
  | .vine => some (byZone z 122 94 75 51)
  | .orchard => some (byZone z 143 122 94 75)
  | .water | .commercialBeach => some (byZone z 41 36 22 0)
  | .roads | .barren => some 0

def extraBand : LandUse → Band
  | .built => (60,83) | .arable => (112,134) | .pasture | .hay => (54,75)
  | .vine => (129,148) | .orchard => (129,150) | .forest => (22,43)
  | .water | .commercialBeach => (3,15) | .roads | .barren => (0,0)

/-- Evidence for one 465(2) table cell. The 2026 indexed endpoints come from the
competent authority with its published rounding. They cannot be inferred from the
unindexed Code. Without a 2025 indexation decision Art. 491(1) selects the indexed maximum. -/
structure IndexedCell where
  rank : Rank
  zone : Zone
  statutoryBand : Band
  indexedLow : Nat
  indexedHigh : Nat
  /-- Confirmed absence of a 2025 indexing resolution selects the statutory fallback. -/
  indexedIn2025 : Bool
  chosen : Option Rat

inductive LandLocation where
  | intraBuilt (cell : Option IndexedCell)
  | intraOther (companyAgricultureInCharter : Bool) (hasFarmRevenuesAndExpenses : Option Bool)
  | extra

def landTax (hectares : Rat) (r : Rank) (z : Zone) (useClass : LandUse)
    (location : LandLocation) (extraCouncilLeiHa : Option Rat)
    (religiousNonEconomic : Option Bool) : Verdict Rat := do
  if hectares < 0 then return ← .blocked (.conflict 4651 4651)
  if useClass == .roads || useClass == .barren then return 0
  if ← requireFact 46571 religiousNonEconomic then return 0
  match location with
  | .intraBuilt cell =>
    if useClass != .built then return ← .blocked (.conflict 4652 4653)
    let c ← requireFact 4911 cell
    if c.rank != r || c.zone != z || c.statutoryBand != urbanBuiltBand r z ||
        c.indexedHigh < c.indexedLow || c.indexedLow == 0 then
      return ← .blocked (.conflict 4652 4911)
    let rate ← if c.indexedIn2025 then inBand 4652 c.indexedLow c.indexedHigh c.chosen
               else pure (c.indexedHigh : Rat)
    return hectares * rate
  | .intraOther agri books =>
    if useClass == .built then return ← .blocked (.conflict 4653 4652)
    if !(← if agri then requireFact 4656 books else pure false) then
      let rankWeight : Vector Nat 6 := #v[800,500,400,300,110,100]
      let unit ← requireFact 4654 (urbanOther z useClass)
      return hectares * (unit : Rat) * (rankWeight[r] : Rat) / 100
  | .extra => pure ()
  let (lo,hi) := extraBand useClass
  let rate ← inBand 4657 lo hi extraCouncilLeiHa
  return hectares * rate * locationFactor r z

inductive EngineClass where | car | motorcycleTricycleQuad | bus | otherAtMost12t deriving Repr
inductive EuroClass where | e0to3 | e4 | e5 | e6 deriving Repr
inductive Propulsion where
  | electric | combustion (pollution : Option EuroClass)
  | hybrid (gramsCO2Km : Option Rat) (discountBps : Option Rat)

private def per200Row (kind : EngineClass) (cc : Nat) : Verdict (Vector Nat 5) :=
  match kind with
  | .bus => .value #v[312,300,281,264,259]
  | .otherAtMost12t => .value #v[390,375,351,330,324]
  | .motorcycleTricycleQuad =>
    .value (if cc ≤ 1600 then #v[195,188,176,165,162] else #v[221,213,199,187,184])
  | .car =>
    if cc ≤ 1600 then .value #v[195,188,176,165,162]
    else if cc ≤ 2000 then .value #v[297,285,267,251,246]
    else if cc ≤ 2600 then .value #v[922,886,828,778,763]
    else if cc ≤ 3000 then .value #v[1829,1728,1541,1512,1498]
    -- Actual row 6 says “peste 3.001 cmc”; row 5 ends at 3,000.
    else if cc == 3001 then .blocked (.disputed 470206)
    else .value #v[3190,2973,2944,2900,2755]

def groups200 (cc : Nat) : Nat := (cc + 199) / 200

/-- Art. 470(2),(3),(3¹); registered motor vehicles in the specified rows only.
All electric vehicles in scope have the fixed national 40 lei amount. An evidenced
Art. 469 exemption is a distinct classification. For hybrid emissions ≤50 use the
same hybrid column, then the elected council discount capped at 30%. -/
def vehicleTax (kind : EngineClass) (cc : Option Nat) (prop : Propulsion)
    (exempt469 : Option Bool) : Verdict Rat := do
  if ← requireFact 469 exempt469 then return 0
  match prop with
  | .electric => return 40
  | _ => pure ()
  let n ← requireFact 4709 cc
  if n == 0 then return ← .blocked (.conflict 4702 4709)
  let row ← per200Row kind n
  let groups : Rat := groups200 n
  match prop with
  | .electric => pure 40
  | .combustion standard =>
    let e ← requireFact 4702 standard
    let idx : Fin 5 := match e with | .e0to3 => 0 | .e4 => 1 | .e5 => 2 | .e6 => 3
    return groups * (row[idx] : Rat) / 10
  | .hybrid grams discount =>
    let g ← requireFact 4703 grams
    if g < 0 then return ← .blocked (.conflict 4703 4703)
    let base := groups * (row[4] : Rat) / 10
    if g > 50 then return base
    let r ← inBand 4703 0 3000 discount
    return base * (1-r/10000)

/-- Art. 470(4). The caller supplies the tax assessed on the corresponding motorcycle. -/
def sidecarTax (motorcycle : Verdict Rat) : Verdict Rat := do
  let tax ← motorcycle
  if tax < 0 then return ← .blocked (.conflict 4704 4704)
  return tax / 2

/-- Art. 470(2²). Rates here are the statutory table before Art. 491 indexation.
The separate registration regime uses strict signs on both sides of 4,800 cm³. -/
inductive RegistrationTariff where
  | registeredTractor | recordedCapacity (cc : Nat) | noRecordedCapacity
deriving Repr

def registrationBand : RegistrationTariff → Verdict Band
  | .registeredTractor => .value (18,18)
  | .noRecordedCapacity => .value (50,150)
  | .recordedCapacity cc =>
    if cc == 0 then .blocked (.conflict 47022 4709)
    else if cc < 4800 then .value (2,4)
    else if 4800 < cc then .value (4,6)
    else .blocked (.disputed 47022)

/-- Art. 471(1¹) after OUG 7/2026. A confirmed same-year acquisition, registration
and sale has its own single due date; no annual schedule is inferred for it. -/
def sameYearVehicleSale2026 (acquired registered sold : Day) (annual : Rat) : Verdict Due :=
  if annual < 0 || registered < acquired || sold < registered then .blocked (.conflict 4711 471101)
  else if acquired < ymd 2026 1 1 || sold < ymd 2026 2 25 || ymd 2027 1 1 ≤ sold then
    .blocked (.outOfScope 471101)
  else .value ⟨sold,annual⟩

/- Title X. OUG 156/2024 Art. LXIV restored the tax. OUG 21/2025 Arts. I–II replaced
the initial 1% regime for FYs beginning in 2025. OUG 89/2025 Art. I point 52 repeals
Title X from FYs beginning in 2027. Art. 500 is repealed in the source snapshot. -/

inductive PersonX where
  | romanianCompany | publicInstitution | nationalResearchInstitute | nonProfit
  | foreignEntity (romanianPE : Bool) | euLawCompany (seatedInRomania : Bool) | other
deriving Repr

def inScope496 : PersonX → Bool
  | .romanianCompany => true | .foreignEntity pe => pe | .euLawCompany ro => ro | _ => false

inductive Party where | ordinary | financialLessor | financialUser | operatingLessor | operatingUser
deriving Repr

def liableParty : Party → Bool
  | .financialLessor | .operatingUser => false | _ => true

inductive LocalBuildingStatus where | outsideBuildingTax | buildingTaxDue | buildingExempt deriving Repr
inductive Site where | romanianLandOrInland | territorialSea | outsideRomania deriving Repr
inductive XValue where
  | own (debit accumulatedDep : Option Rat)
  /-- 498(1)(b), administrative right, concession, free use or lease of state/UAT
  public OR private domain. Only the statutory right-holder has this base. Includes the Art. XII OUG 21/2025 owner-communicated value for older acts. -/
  | publicRight (contractValue : Option Rat)
structure AssetX where
  assetId : Nat
  party : Party
  isGroup1 : Bool
  site : Site
  localStatus : Option LocalBuildingStatus
  basis : XValue

/-- One asset at the observation date. Works on someone else's construction count
only where they have themselves materialised into a group-1 construction (498(1³)). -/
def constructionAsset (a : AssetX) : Verdict Rat := do
  match a.site with | .territorialSea | .outsideRomania => return 0 | _ => pure ()
  if !a.isGroup1 || !liableParty a.party then return 0
  match ← requireFact 49814 a.localStatus with
  | .buildingTaxDue | .buildingExempt => return 0
  | .outsideBuildingTax =>
    match a.basis with
    | .own debit amort =>
      let gross ← requireFact 49812 debit
      let dep ← requireFact 49812 amort
      if dep < 0 || gross < dep then return ← .blocked (.conflict 4981 49812)
      return (gross-dep) / 200
    | .publicRight contract =>
      let v ← requireFact 4981 contract
      if v < 0 then return ← .blocked (.conflict 4981 4981)
      return v / 400

/-- A twelve-month calendar or modified FY beginning on the first day of a month.
Irregular periods are not inferred. -/
structure TaxPeriod where
  startYear : Nat
  startMonth : Fin 12 -- zero based, so 0 = January

def monthDay (p : TaxPeriod) (offset : Nat) (day : Option Nat) : Day :=
  let m := p.startMonth.val + offset
  let year : Int := (p.startYear + m/12 : Nat)
  let month := m%12+1
  ymd year month (day.getD (daysInMonth year month))

inductive Life where | ongoing | newEntity (registered : Day) | ceasing (lastDay : Day)
deriving Repr

structure Inventory where
  observedOn : Day
  assets : List AssetX -- one row per distinct construction at the observation date

structure ConstructionBill where
  assessed : Rat
  discount : Rat
  declareBy : Day
  payments : List Due
  rectifies : Bool
deriving Repr, DecidableEq

structure EarlySettlement where
  declarationDay : Day
  /-- Date of full settlement of the annual advance, accounting for the statutory discount. -/
  paidInFull : Day

private def sumAssets : List AssetX → Verdict Rat
  | [] => .value 0
  | a :: rest => do return (← constructionAsset a) + (← sumAssets rest)

/-- Zero annual liability outside 496 or after repeal has no declaration in this model.
For a newly formed entity, day 30 is registration + 29 (registration counts as day 1).
Art. 498(2¹–²) uses a fixed divisor of 365. A death/cessation after prepayment recalculates
both annual principal and discount; listed dues are liabilities before crediting cash already paid. -/
def constructionBill (p : TaxPeriod) (person : PersonX) (life : Life)
    (inventory : Option Inventory) (advance : Option EarlySettlement) :
    Verdict (Option ConstructionBill) := do
  if p.startYear < 2025 then return ← .blocked (.outOfScope 4984)
  if p.startYear ≥ 2027 || !inScope496 person then return none
  let start := monthDay p 0 (some 1)
  let stop := monthDay p 12 (some 1)
  let filing := monthDay p 4 (some 25)
  let mut observation := start-1
  let mut fraction : Rat := 1
  let mut deadline := filing
  let mut rectifies := false
  let mut special := false
  match life with
  | .ongoing => pure ()
  | .ceasing d =>
    if d < start || stop ≤ d then return ← .blocked (.conflict 49821 4993)
    fraction := ((d-start+1 : Int) : Rat)/365
    deadline := d
    rectifies := decide (filing < d)
    special := true
  | .newEntity d =>
    if d < start || stop ≤ d then return ← .blocked (.conflict 49822 4994)
    observation := d+29
    if stop ≤ observation then return none
    fraction := ((stop-d : Int) : Rat)/365
    deadline := monthDay p 12 (some 25)
    special := true
  let inv ← requireFact 4981 inventory
  if inv.observedOn != observation then return ← .blocked (.conflict 4981 4982)
  if !(inv.assets.map (·.assetId)).Nodup then return ← .blocked (.conflict 4981 4981)
  let tax := (← sumAssets inv.assets) * fraction
  let mut prepaid := false
  if let some a := advance then
    let (earliest, latest) := match life with
      | .newEntity _ => (observation, filing)
      | .ceasing d => (start, min d filing)
      | .ongoing => (start, filing)
    if a.declarationDay < earliest || a.paidInFull < earliest then
      return ← .blocked (.conflict 49941 4981)
    prepaid := decide (a.declarationDay ≤ latest ∧ a.paidInFull ≤ latest)
  let discount := if prepaid then tax/10 else 0
  let dues := if special then [Due.mk deadline (tax-discount)]
              else if prepaid then [Due.mk filing (tax-discount)]
              else [Due.mk (monthDay p 5 none) (tax/2), Due.mk (monthDay p 9 none) (tax/2)]
  return some ⟨tax,discount,deadline,dues,rectifies⟩

section Witnesses

private def rate (n : Rat) : CouncilRate := ⟨some n,some n⟩
private def noRate : CouncilRate := ⟨none,none⟩
private def oct31 := Delivery.onDay (ymd 2025 10 31)
private def nov1 := Delivery.onDay (ymd 2025 11 1)
private def march31 := Delivery.onDay (ymd 2026 3 31)

theorem residential_rate_bounds_and_2025_floor :
    residentialIndividual 100000 (rate 8) = .value 80 ∧
    residentialIndividual 100000 (rate 20) = .value 200 ∧
    residentialIndividual 100000 (rate (17/2)) = .value 85 ∧
    residentialIndividual 100000 ⟨some 8,some 9⟩ = .blocked (.conflict 4571 2025) ∧
    residentialIndividual 100000 noRate = .blocked (.disputed 4571) := by decide +kernel

theorem housing_material_zone_age_and_major_renovation :
    residentialBase .treated true .ordinary (.built 100) 0 .a 2000 = .value 696020 ∧
    residentialBase .treated true .ordinary (.built 100) 0 .a 1976 = .value 591617 ∧
    residentialBase .treated true .ordinary (.built 100) 0 .a 1926 = .value 591617 ∧
    residentialBase .treated true .ordinary (.built 100) 0 .a 1925 = .value 522015 ∧
    residentialBase .annexUntreated false .lowerOrAtticOther (.usefulOnly 10) 5 .b 2000 =
      .value 1407 ∧
    completionYear 1900 2025 true 200 300 = .value 2025 ∧
    completionYear 1900 2025 true 200 299 = .value 1900 := by decide +kernel

theorem appraisal_notice_and_five_preceding_years :
    nonresIndividual (.appraisal 2021 march31 200000) 100000 oct31 (rate 50) = .value 1000 ∧
    nonresIndividual (.appraisal 2020 march31 200000) 100000 oct31 noRate = .value 2000 ∧
    nonresIndividual (.appraisal 2025 (.onDay (ymd 2026 4 1)) 200000) 100000 nov1 (rate 50) =
      .value 500 ∧
    nonresIndividual (.acquisition 2023 none (some 90000)) 100000 .unknown (rate 50) = .value 450 ∧
    nonresIndividual (.newBuild 2025 90000) 100000 .unknown (rate 20) = .value 180 ∧
    nonresIndividual .noQualifyingBasis 100000 .unknown (rate 50) = .blocked (.disputed 4584) := by
  decide +kernel

theorem mixed_use_is_an_allocated_base_or_fixed_fallback :
    mixedIndividual 100000 (.declared 40000) (rate 10) (rate 100) = .value 460 ∧
    mixedIndividual 100000 .nonresAreaUndeclared noRate noRate = .value 300 ∧
    mixedIndividual 100000 .fiscalDomicileNoEconomicActivity (rate 10) noRate = .value 100 ∧
    mixedIndividual 100000 .unknown noRate noRate = .blocked (.disputed 459) := by decide +kernel

theorem corporate_valuation_and_agriculture :
    corporateBuilding ⟨10000,5000,10000⟩ .current .unknown (rate 10) (rate 100) = .value 100 ∧
    corporateBuilding ⟨0,100000,0⟩ .stale oct31 noRate noRate = .value 5000 ∧
    corporateBuilding ⟨0,100000,0⟩ .stale nov1 noRate (rate 130) = .value 1300 ∧
    corporateBuilding ⟨0,0,100000⟩ .finalBankruptcy oct31 noRate noRate = .value 400 ∧
    corporateBuilding ⟨100000,0,0⟩ .exempt456_1 oct31 noRate noRate = .value 0 := by decide +kernel

theorem ownership_cutoff_and_prepaid_local_aggregate :
    ownerAnnual (some ⟨ymd 2025 12 31,some (ymd 2026 1 1)⟩) (some (1/2)) (.value 100) = .value 50 ∧
    ownerAnnual (some ⟨ymd 2026 1 1,none⟩) none (.blocked (.disputed 4571)) = .value 0 ∧
    localInstalments 50 none none = .value [⟨ymd 2026 3 31,50⟩] ∧
    localInstalments (5001/100) none none =
      .value [⟨ymd 2026 3 31,5001/200⟩,⟨ymd 2026 9 30,5001/200⟩] ∧
    localInstalments 100 (some (ymd 2026 3 31)) (some 1000) = .value [⟨ymd 2026 3 31,90⟩] ∧
    localInstalments 100 (some (ymd 2026 4 1)) none =
      .value [⟨ymd 2026 3 31,50⟩,⟨ymd 2026 9 30,50⟩] := by decide +kernel

theorem two_different_land_coefficients_and_agricultural_exception :
    landTax (1/2) 1 .b .orchard (.intraOther false none) none (some false) = .value 305 ∧
    landTax (1/2) 1 .b .orchard .extra (some 150) (some false) = .value 180 ∧
    landTax (1/2) 1 .b .orchard (.intraOther true (some true)) (some 150) (some false) = .value 180 ∧
    landTax (1/2) 1 .b .orchard (.intraOther true none) (some 150) (some false) =
      .blocked (.disputed 4656) ∧
    landTax 1 1 .b .orchard .extra (some 151) (some false) = .blocked (.conflict 4657 4657) ∧
    landTax 1 1 .b .orchard .extra none (some true) = .value 0 := by decide +kernel

theorem land_indexed_choice_and_mandatory_indexed_maximum :
    let cell : IndexedCell := ⟨5,.d,(142,356),160,400,true,some 300⟩
    urbanBuiltBand 3 .a = (5236,13090) ∧
    landTax (1/2) 5 .d .built (.intraBuilt (some cell)) none (some false) = .value 150 ∧
    landTax (1/2) 5 .d .built (.intraBuilt (some {cell with indexedIn2025 := false, chosen := none}))
      none (some false) = .value 200 ∧
    landTax 1 5 .a .built (.intraBuilt (some cell)) none (some false) =
      .blocked (.conflict 4652 4911) := by decide +kernel

theorem engine_boundaries_price_the_whole_capacity :
    vehicleTax .car (some 1600) (.combustion (some .e6)) (some false) = .value 132 ∧
    vehicleTax .car (some 1601) (.combustion (some .e6)) (some false) = .value (2259/10) ∧
    vehicleTax .car (some 2001) (.combustion (some .e6)) (some false) = .value (8558/10) ∧
    vehicleTax .car (some 3000) (.combustion (some .e6)) (some false) = .value 2268 ∧
    vehicleTax .car (some 3001) (.combustion (some .e6)) (some false) = .blocked (.disputed 470206) ∧
    vehicleTax .car (some 3002) (.combustion (some .e6)) (some false) = .value 4640 := by decide +kernel

theorem motorcycle_and_separate_registration_table :
    sidecarTax (vehicleTax .motorcycleTricycleQuad (some 1601) (.combustion (some .e6)) (some false))
      = .value (1683/20) ∧
    registrationBand (.recordedCapacity 4799) = .value (2,4) ∧
    registrationBand (.recordedCapacity 4800) = .blocked (.disputed 47022) ∧
    registrationBand (.recordedCapacity 4801) = .value (4,6) := by decide +kernel

theorem hybrid_emissions_electric_charge_and_vehicle_sale :
    vehicleTax .car (some 1600) (.hybrid (some 50) (some 3000)) (some false) = .value (2268/25) ∧
    vehicleTax .car (some 1600) (.hybrid (some (5001/100)) none) (some false) = .value (648/5) ∧
    vehicleTax .car (some 1600) (.hybrid (some 50) none) (some false) = .blocked (.disputed 4703) ∧
    vehicleTax .car (some 1600) (.hybrid (some 50) (some 3001)) (some false) =
      .blocked (.conflict 4703 4703) ∧
    vehicleTax .car none .electric (some false) = .value 40 ∧
    vehicleTax .car none .electric (some true) = .value 0 ∧
    sameYearVehicleSale2026 (ymd 2026 2 1) (ymd 2026 2 10) (ymd 2026 5 1) 40 =
      .value ⟨ymd 2026 5 1,40⟩ := by decide +kernel

private def plant : AssetX :=
  ⟨1,.ordinary,true,.romanianLandOrInland,some .outsideBuildingTax,.own (some 1000000) (some 200000)⟩
private def concession : AssetX := {plant with assetId := 2, basis := .publicRight (some 800000)}
private def cal : TaxPeriod := ⟨2026,0⟩
private def fyJuly : TaxPeriod := ⟨2026,6⟩
private def inventory (d : Day) : Option Inventory := some ⟨d,[plant,concession]⟩

theorem private_net_public_contract_exempt_and_sea :
    constructionAsset plant = .value 4000 ∧ constructionAsset concession = .value 2000 ∧
    constructionAsset {plant with localStatus := some .buildingTaxDue} = .value 0 ∧
    constructionAsset {concession with localStatus := some .buildingExempt} = .value 0 ∧
    constructionAsset {plant with site := .territorialSea, localStatus := none} = .value 0 ∧
    constructionAsset {plant with party := .financialLessor} = .value 0 ∧
    constructionAsset {plant with party := .operatingLessor} = .value 4000 ∧
    constructionAsset {concession with basis := .publicRight none} = .blocked (.disputed 4981) := by
  decide +kernel

theorem construction_deadlines_and_rebate_require_both_acts :
    let inv := inventory (ymd 2025 12 31)
    let may := ymd 2026 5 25
    let ordinary := some (ConstructionBill.mk 6000 0 may
      [⟨ymd 2026 6 30,3000⟩,⟨ymd 2026 10 31,3000⟩] false)
    constructionBill cal .romanianCompany .ongoing inv none = .value ordinary ∧
    constructionBill cal .romanianCompany .ongoing inv (some ⟨may,may⟩) =
      .value (some ⟨6000,600,may,[⟨may,5400⟩],false⟩) ∧
    constructionBill cal .romanianCompany .ongoing inv (some ⟨may+1,may⟩) = .value ordinary ∧
    constructionBill cal .romanianCompany .ongoing inv (some ⟨may,may+1⟩) = .value ordinary := by
  decide +kernel

theorem modified_year_crosses_sunset_and_snapshot_is_fixed :
    constructionBill fyJuly (.foreignEntity true) .ongoing (inventory (ymd 2026 6 30)) none =
      .value (some ⟨6000,0,ymd 2026 11 25,[⟨ymd 2026 12 31,3000⟩,⟨ymd 2027 4 30,3000⟩],false⟩) ∧
    constructionBill ⟨2027,6⟩ .romanianCompany .ongoing none none = .value none ∧
    constructionBill cal .nonProfit .ongoing none none = .value none ∧
    constructionBill cal .romanianCompany .ongoing (inventory (ymd 2026 1 1)) none =
      .blocked (.conflict 4981 4982) ∧
    constructionBill cal .romanianCompany .ongoing (some ⟨ymd 2025 12 31,[plant,plant]⟩) none =
      .blocked (.conflict 4981 4981) := by decide +kernel

theorem incorporation_and_cessation_prorate_once :
    let last := ymd 2026 6 30
    let may := ymd 2026 5 25
    let prorated : Rat := 6000 * 181 / 365
    constructionBill cal .romanianCompany (.ceasing last) (inventory (ymd 2025 12 31)) (some ⟨may,may⟩) =
      .value (some ⟨prorated,prorated/10,last,[⟨last,prorated-prorated/10⟩],true⟩) ∧
    constructionBill cal .romanianCompany (.newEntity (ymd 2026 12 2)) (inventory (ymd 2026 12 31)) none =
      .value (some ⟨6000*30/365,0,ymd 2027 1 25,[⟨ymd 2027 1 25,6000*30/365⟩],false⟩) ∧
    constructionBill cal .romanianCompany (.newEntity (ymd 2026 12 3)) none none = .value none := by
  decide +kernel

theorem every_vehicle_group_ceiling (cc : Nat) :
    cc ≤ groups200 cc * 200 ∧ groups200 cc * 200 < cc + 200 := by
  unfold groups200
  omega

end Witnesses
end RoFiscal.BlindTitleIXXAstra
