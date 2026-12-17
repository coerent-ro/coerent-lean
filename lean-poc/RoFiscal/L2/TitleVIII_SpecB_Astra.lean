-- ABOUTME: Independent Romanian Title VIII excise assessment for 2026 releases, statutory quantities and dated rates.
-- ABOUTME: Separates chargeability, evidence of relief, gross duty, payment controls and refund entitlements.
import RoFiscal.L3.CPFBridge

namespace RoFiscal.BlindTitleVIIIAstra
open RoFiscal.Core
open RoFiscal.L3.CPFBridge (nextWorkingDayVerdict prevWorkingDayVerdict)

/- Source: fiscal_code_official.json, snapshot 2026-12-10, Title VIII, Arts. 335–452.
The annex tables are outside the article records, in the same archived official HTML
(SHA256 d61055e7bd9d2efb8bfb8fe77b584ea10e47e576bc6d8fbb8ac2548b8a630a23).
Annex 1/2, L.141/2025 Art. II and V, Art. 343(5) note to OMF 377/2026, OUG 89/2025
as subsequently postponed/amended. L.239/2025 is not a second excise tariff.
Amounts are exact RON. Facts about classification and official evidence are inputs.
A disputed code names the article/paragraph needing evidence. All ordinary price
calculations below are for non-exempt quantities; assess supplies the release and relief gates. -/

private def bindV (v : Verdict α) (next : α → Verdict β) : Verdict β :=
  match v with
  | .value x => next x | .blocked b => .blocked b
  | .ask q y n => .ask q (bindV y next) (bindV n next)

local instance : Monad Verdict where
  pure := .value
  bind := bindV

private def fact (code : Nat) : Option α → Verdict α
  | none => .blocked (.disputed code) | some x => .value x

structure Date26 where
  month : Nat
  day : Nat
  valid : validDate 2026 month day = true
deriving DecidableEq, Repr

def Date26.serial (d : Date26) := ymd 2026 d.month d.day

private def qty (a : Nat) (x : Rat) : Verdict Rat :=
  if x < 0 then .blocked (.conflict a a) else .value x

/-- Art. 338 is the taxable event. Art. 339 selects the release state's law on the
release date. Ro/evidence facts refer to the place of release, not to the producer. -/
inductive Release where
  | suspensionMovement | exitSuspension | receiptRegistered | directDeliveryReceipt | distanceSaleReceipt | coalDelivery
  | productionOutsideSuspension | holdingOutside (dutyPerceived : Option Bool)
  | importGoods (immediateSuspension : Option Bool) | irregularEntry (debtExtinguished124 : Option Bool)
  | warehouseUse (asRawMaterial : Bool) | commercialHoldingAfterEURelease (roDutyPaid : Option Bool)
  | misuseOfRelief | firstEnergyFuelSaleOrUse
  | revokedOrAnnulledWarehouse (marketable : Bool)
  | rejectedTrialProduction (marketable : Bool)
  | expiredWarehouse (extensionOrRenewal : Option Bool)
  | destroyedUnderSuspension (acceptedProofOfIrretrievableLossAndCause : Option Bool)
  | utilitySupply (toFinalConsumer : Bool) | utilitySelfUse (withinRegulatedNetworkUse : Option Bool)
  | smallStillWineSale (toWarehouseMovedFromProduction : Bool)
deriving Repr

def chargeable (ro : Option Bool) (e : Release) : Verdict Bool := do
  if !(← fact 3391 ro) then return false
  match e with
  | .suspensionMovement => pure false
  | .exitSuspension | .productionOutsideSuspension | .receiptRegistered | .directDeliveryReceipt
  | .misuseOfRelief | .firstEnergyFuelSaleOrUse | .distanceSaleReceipt | .coalDelivery => pure true
  | .holdingOutside paid | .commercialHoldingAfterEURelease paid => return !(← fact 340 paid)
  | .importGoods suspended => return !(← fact 3401 suspended)
  | .irregularEntry extinguished => return !(← fact 3401 extinguished)
  | .warehouseUse raw => pure (!raw)
  | .revokedOrAnnulledWarehouse marketable | .rejectedTrialProduction marketable => pure marketable
  | .expiredWarehouse continued => return !(← fact 3407 continued)
  | .destroyedUnderSuspension proven => return !(← fact 34011 proven)
  | .utilitySupply finalUser => pure finalUser
  | .utilitySelfUse withinLimit => return !(← fact 3564 withinLimit)
  | .smallStillWineSale toWarehouse => pure (!toWarehouse)

/-- Art. 340(11¹–²). For established natural partial loss under suspension, compute
the quantity exposed, independently of the unit rate. Suspected irregularity requires
a finding, not automatic assessment on the whole shipment. -/
def taxableNaturalLoss (loss allowance : Rat) (suspicion : Option Bool) : Verdict Rat := do
  let _ ← qty 34011 loss
  let _ ← qty 34011 allowance
  if ← fact 34011 suspicion then return ← .blocked (.disputed 34011)
  return max 0 (loss - allowance)

inductive ReducedCategory where | beer | sparklingWine | fermented | spirits deriving DecidableEq, Repr
def limit : ReducedCategory → Rat
  | .beer => 200000 | .sparklingWine => 1000 | .fermented => 15000 | .spirits => 10

inductive ProductionHistory where
  /-- Last twelve months relevant to the release. Includes cooperating producers;
  for distilleries, excludes qualifying household service production under 353(2). -/
  | measured (own qualifyingCooperators : Rat)
  | newDeclaration (expected : Rat)
  /-- Already qualified entering this month; first excess was during THIS month.
  Art. 342(1⁴)/353(5) terminates relief starting the next month. -/
  | firstExcess (year month : Nat)
deriving Repr

/-- For sparkling wine, the opening sentence of 342(1¹) and 350(2)–(7) include
producers of sparkling wine; 342(1¹)(b) omits wine from its repeated list. This
core applies the express wine provisions subject to single-category production. -/
structure SmallFacts where
  independent : Bool
  /-- Art. 336(16¹) distinct premises for non-distillery small producers. -/
  separatePremises : Bool
  noProductLicence : Bool
  soleAlcoholCategory : Bool
  documentsSatisfied : Option Bool -- includes origin-state evidence under 342(17–18) and the applicable wine-year certification under HG 1/2016
  priorYearOverLimit : Bool
  production : ProductionHistory

inductive Producer where | standard | claimed (f : SmallFacts) | unknown

private def discounted (cat : ReducedCategory) (d : Date26) : Producer → Verdict Bool
  | .unknown => .blocked (.disputed 342101)
  | .standard => .value false
  | .claimed f => do
    if !f.independent || !f.noProductLicence || !f.soleAlcoholCategory || f.priorYearOverLimit ||
        (cat != .spirits && !f.separatePremises) then return false
    let qualifies ← match f.production with
      | .measured own partners => do
        let _ ← qty 342103 own
        let _ ← qty 342103 partners
        if cat == .spirits && partners != 0 then return ← .blocked (.conflict 3532 342103)
        pure (decide (own + partners ≤ limit cat))
      | .newDeclaration v => do pure (decide ((← qty 3492 v) < limit cat))
      | .firstExcess y m =>
        if !validDate y m 1 || ymd y m 1 > d.serial then .blocked (.conflict 342104 3535)
        else pure (y == 2026 && m == d.month)
    if !qualifies then return false
    return ← fact 34217 f.documentsSatisfied

inductive Beverage where
  | beer (beerBaseHl plato : Rat)
  | stillWine (hl : Rat) | sparklingWine (hl : Rat)
  /-- Classification includes the NC code and recipe in 351. Low-duty subrows
  3.1.1–3.1.3 and 3.2.1 also require ABV strictly below 8.5%. -/
  | fermented (hl abv : Rat) (sparkling qualifyingRecipe : Bool)
  | intermediate (hl : Rat) | spirit (hl abv : Rat)
deriving Repr

def alcoholDuty (d : Date26) (p : Producer) : Beverage → Verdict Rat
  | .beer hl plato => do
    let h ← qty 349 hl
    let c ← qty 349 plato
    let small ← discounted .beer d p
    return h*c*(if small then 3.21 else 5.83)
  | .stillWine hl => do return (← qty 350 hl) * 11
  | .sparklingWine hl => do
    let h ← qty 350 hl
    return h * 83.81 / (if ← discounted .sparklingWine d p then 2 else 1)
  | .fermented hl abv sparkling special => do
    let h ← qty 351 hl
    if abv ≤ 1.2 || abv > 15 then return ← .blocked (.conflict 351 352)
    let r : Rat := if special && abv < 8.5 then 11 else if sparkling then 83.81 else 701.83
    return h*r / (if ← discounted .fermented d p then 2 else 1)
  | .intermediate hl => do return (← qty 352 hl) * 701.83
  | .spirit hl abv => do
    let h ← qty 353 hl
    if abv ≤ 0 || abv > 100 then return ← .blocked (.conflict 353 353)
    let small ← discounted .spirits d p
    return h * abv / 100 * (if small then 2924.23 else 5848.49)

/-- Year-end excess liability, assessed Dec 31 and payable by Jan 15. For beer
the supplied Plato applies to the excess lot. Distinct from choosing next month's rate. -/
def excessDuty (c : ReducedCategory) (annualVolume excessPlato : Rat) (fermentedRate : Option Rat := none) :
    Verdict Rat := do
  let v ← qty 3494 annualVolume
  let over := max 0 (v - limit c)
  if over == 0 then return 0
  match c with
  | .beer => return over * (← qty 3494 excessPlato) * 5.83
  | .sparklingWine => return over * 83.81
  | .spirits => return over * 5848.49
  | .fermented =>
    let r ← fact 3519 fermentedRate
    if !([11,83.81,701.83] : List Rat).contains r then return ← .blocked (.conflict 3519 342)
    return over * r

/-- Art. 354(7): length of tobacco roll excludes mouthpiece/filter, in mm. -/
def equivalentsPerRoll (mm : Rat) : Verdict Nat :=
  if mm ≤ 0 then .blocked (.conflict 3547 3547)
  else .value (1 + (max 0 ((mm-80)/30)).ceil.toNat)

structure Pack where
  packs : Nat
  rollsPerPack : Nat
  lengthMm : Rat
  declaredRetailLeiPerPack : Option Rat

structure CigaretteTax where
  specific : Rat
  adValorem : Rat
  minimum : Rat
  due : Rat
deriving Repr, DecidableEq

/-- 343(2),(4)(d),(5),(6). WAP is used upstream in setting the ministerial
specific rate. The actual retail value uses physical packs; length equivalents affect
only the count-based specific duty and minimum. -/
def cigarettes (d : Date26) (p : Pack) : Verdict CigaretteTax := do
  if p.rollsPerPack == 0 then return ← .blocked (.conflict 343 354)
  let eqv ← equivalentsPerRoll p.lengthMm
  let price ← fact 3438 p.declaredRetailLeiPerPack
  if price ≤ 0 then return ← .blocked (.conflict 3438 3439)
  let k := (p.packs * p.rollsPerPack * eqv : Nat)
  let thousands := (k : Rat)/1000
  let specific := thousands * (if d.month < 4 then 576.360 else 584.025)
  let adValorem := p.packs * price / 10
  let minimum := thousands * (if d.month < 4 then 703.47 else 718.97)
  return ⟨specific,adValorem,minimum,max minimum (specific+adValorem)⟩

inductive OtherTobacco where | cigars (pieces : Nat) | fineCut (kg : Rat) | otherSmoking (kg : Rat)
def otherTobaccoDuty (d : Date26) (t : OtherTobacco) : Verdict Rat := do
  let units ← match t with | .cigars pieces => pure ((pieces : Rat)/1000)
                           | .fineCut kg | .otherSmoking kg => qty 354 kg
  return units * (if d.month < 4 then 620 else 634)

inductive Energy where
  | leaded | unleaded | diesel | heavyOil | lpgMotor | lpgHeat | lpgHouseholdCylinder
  | naturalGasMotor | naturalGasBusinessHeat | naturalGasOtherHeat
  | keroseneMotor | keroseneHeat | coalBusiness | coalOther | powerBusiness | powerOther
deriving Repr, DecidableEq

inductive Unit where | tonne | thousandLitres15C | gj | mwh deriving Repr, DecidableEq

/-- Raw Annex 1 column 5 (RON per indicated unit). Measurement is type-checked.
Heavy oil is ordinary heating/navigation classification; motor use outside navigation
takes the diesel rate under 355(5). LPG household cylinders must be at most 12.5 kg.
Tariff classes are assigned upstream, before use relief or calculating any charge. -/
def annexEnergy : Energy → Unit → Option Rat
  | .leaded, .tonne => some 4674 | .leaded, .thousandLitres15C => some 3598.98
  | .unleaded, .tonne => some 3973.79 | .unleaded, .thousandLitres15C => some 3059.80
  | .diesel, .tonne => some 3318.74 | .diesel, .thousandLitres15C => some 2804.29
  | .heavyOil, .tonne => some 71.07 | .lpgMotor, .tonne => some 607.70
  | .lpgHeat, .tonne => some 537.76 | .lpgHouseholdCylinder, .tonne => some 0
  | .naturalGasMotor, .gj => some 12.32 | .naturalGasBusinessHeat, .gj => some 0.81
  | .naturalGasOtherHeat, .gj => some 1.52
  | .keroseneMotor, .tonne => some 2640.92 | .keroseneMotor, .thousandLitres15C => some 2112.73
  | .keroseneHeat, .tonne => some 2226.35 | .keroseneHeat, .thousandLitres15C => some 1781.07
  | .coalBusiness, .gj => some 0.71 | .coalOther, .gj => some 1.42
  | .powerBusiness, .mwh => some 2.37 | .powerOther, .mwh => some 4.74
  | _, _ => none

/-- Rounds the positive *unit rate* to cents. No rounding of the measured quantity or line duty. -/
def halfUpCents (x : Rat) : Rat := ((100*x + 1/2).floor : Rat)/100

structure CpiEvidence where
  comparisonSeptemberYear : Nat
  /-- Ratio of the 12-month price level to Oct 2014–Sep 2015, e.g. 1.5 for +50%. -/
  factor : Rat

/-- INS IPC Total, common October 1990 base, http://statistici.insse.ro/shop/?page=ipc1.
The sums cover Oct 2024–Sep 2025 and Oct 2014–Sep 2015 (twelve monthly levels each).
Equal window lengths cancel. Express the comparative index as percent to two decimals;
the rounded factor is 1.6202. The unit rate itself is separately rounded under 342(4). -/
def ins2026 : CpiEvidence :=
  let current : Rat := 636026.35+638638.07+640469.18+646337.05+652033.19+653813.48+
                       654245.42+657255.65+660181.02+677892.49+692122.71+694603.01
  let reference : Rat := 407799.42+407014.56+406618.98+408360.50+409708.23+411373.97+
                         411905.66+413850.65+401660.39+400981.50+398918.06+399973.43
  ⟨2025, halfUpCents (100*current/reference)/100⟩

def indexedUnitRate (base : Rat) (e : Option CpiEvidence) : Verdict Rat := do
  let _ ← qty 3424 base
  if base == 0 then return 0
  let c ← fact 3421 e
  if c.comparisonSeptemberYear != 2025 || c.factor ≤ 0 then return ← .blocked (.conflict 3421 3423)
  if c.factor < 1 then return base
  return halfUpCents (base*c.factor)

/-- Evidence of an officially applicable override for a dated domestic standard-diesel
release, including an explicit determination that the ordinary rate applies. Later
L.162/2026 reductions require a publication for the specific half-month (Arts. 5–8).
The published reduction is subtracted at the relevant unit; a half-ban tie
is rounded on the reduction, not on the remaining tax. -/
structure DieselPublication where
  window : Window
  unit : Unit
  reductionPct : Nat
  publishedReductionLei : Rat
deriving Repr

inductive DieselMarket where
  | otherDiesel | domesticStandard (official : Option DieselPublication) | unknown
deriving Repr

private def dieselRate (d : Date26) (u : Unit) (base : Rat) (market : DieselMarket) : Verdict Rat := do
  if d.serial < ymd 2026 4 7 || (ymd 2026 7 1 ≤ d.serial && d.serial < ymd 2026 8 16) then return base
  match market with
  | .otherDiesel => pure base
  | .unknown => .blocked (.disputed 3429)
  | .domesticStandard pub =>
    -- OUG 19/2026 Art. 1 + OUG 24/2026 Art. 1, Apr 7 through Jun 30.
    if d.serial < ymd 2026 7 1 then return if u == .tonne then 2963.70 else 2504.29
    let p ← fact 1622026 pub
    let first := ymd 2026 d.month (if d.day ≤ 15 then 1 else 16)
    let stop := if d.day ≤ 15 then ymd 2026 d.month 16
                else ymd 2026 d.month 1 + (daysInMonth 2026 d.month : Int)
    if p.unit != u || p.window.first != first || p.window.stop != some stop ||
        ![0,5,10,15,20,25].contains p.reductionPct ||
        halfUpCents (base*p.reductionPct/100) != p.publishedReductionLei then
      return ← .blocked (.conflict 16206 16207)
    return base-p.publishedReductionLei

def energyDuty (d : Date26) (product : Energy) (u : Unit) (units : Rat)
    (ipc : Option CpiEvidence := some ins2026) (market : DieselMarket := .unknown) : Verdict Rat := do
  let q ← qty 3431 units
  let some base := annexEnergy product u | .blocked (.conflict 3427 355)
  let r ← match product with
    | .leaded | .unleaded => pure base
    | .diesel => dieselRate d u base market
    | _ => indexedUnitRate base ipc
  return q*r

/-- Physical end use determines the classification before consulting the annex. -/
def householdLpg (bottleCapacityKg : Rat) (householdUse : Bool) : Verdict Energy := do
  if bottleCapacityKg ≤ 0 then return ← .blocked (.conflict 342 355)
  return if householdUse && bottleCapacityKg ≤ 12.5 then .lpgHouseholdCylinder else .lpgHeat

def heavyOilDuty (d : Date26) (tonnes : Rat) (motorUse navigation : Bool)
    (ipc : Option CpiEvidence := some ins2026) : Verdict Rat :=
  if motorUse && !navigation then energyDuty d .diesel .tonne tonnes none .otherDiesel
  else energyDuty d .heavyOil .tonne tonnes ipc

inductive NonHarm where
  | heatedTobacco (kg : Rat) | substitute (kg : Rat) | eLiquid (ml : Rat)
  | oralPouches (substrateKg : Rat) | chewingOrSnuff (kg : Rat)
  | softDrink (hl totalSugarGPer100ml : Rat) (addedSugar : Option Bool)
deriving Repr

/-- Annex 2, Art. 442(1),(4)–(6). For Art. 439(2)(f) only the nicotine-containing
solid substrate is weighed. Stamp cost is deducted only from (a),(g), and only once.
The caller supplies the amount actually used; unusable excess is referred for settlement. -/
def nonHarmDuty (d : Date26) (p : NonHarm) (usedStampLei : Rat := 0) : Verdict Rat := do
  let april := d.month ≥ 4
  let _ ← qty 4425 usedStampLei
  let gross ← match p with
    | .heatedTobacco kg | .chewingOrSnuff kg | .substitute kg => do
      pure ((← qty 439 kg) * (if april then 1198.28 else 1172.45))
    | .eLiquid ml => do pure ((← qty 439 ml) * (if april then 1.31 else 1.09))
    | .oralPouches kg => do pure ((← qty 439 kg) * (if april then 126 else 120.5))
    | .softDrink hl concentration added => do
      let h ← qty 439 hl
      let s ← qty 439 concentration
      if s < 5 || added == some false then pure 0
      else if ← fact 4394 added then
        pure (h * (if s ≤ 8 then (if april then 48.4 else 44) else (if april then 72.6 else 66)))
      else pure 0
  match p with
  | .heatedTobacco _ | .chewingOrSnuff _ =>
    if usedStampLei > gross then return ← .blocked (.disputed 4425)
  | _ => if usedStampLei != 0 then return ← .blocked (.conflict 4425 439)
  return gross - usedStampLei

inductive Family where | alcohol | tobacco | fuel | electricity deriving Repr, DecidableEq
inductive Relief where
  | none
  | general395 (qualifiedBeneficiaryAndUse : Bool) (documentation : Option Bool)
  | traveller396 (authorisedSupply personalBaggageOrOnboard airOrSea thirdCountryFinalTicket : Bool)
  | alcohol397 (qualifiedUse : Bool) (proceduralProof : Option Bool)
  | alcoholInFood (chocolate : Bool) (litresPurePer100kg : Rat) (proceduralProof : Option Bool)
  | tobaccoExclusiveTesting (exclusive : Bool) (proof : Option Bool)
  | nonFuelOrDualUse394 (provedUse : Option Bool)
  | electricityCostShare (powerCost productCost : Rat) (proof : Option Bool)
  | energy399 (eligibleProductAndEndUse : Bool) (proceduralProof : Option Bool)
deriving Repr

/-- Art. 394 exclusions and 395–399 reliefs. For 399, predicates include commercial
aviation/navigation v private pleasure, eligible household fuels, renewables, and
generation/CHP as applicable. Paragraph 397 applies only to alcohol. -/
def relieved (f : Family) (r : Relief) : Verdict Bool := do
  match r with
  | .none => pure false
  | .general395 q e => if q then fact 395 e else pure false
  | .traveller396 a b c t => pure (a && b && c && t)
  | .alcohol397 q e => if f == .alcohol && q then fact 397 e else pure false
  | .alcoholInFood chocolate litres e =>
    let v ← qty 3971 litres
    if f != .alcohol || v > (if chocolate then 8.5 else 5) then return false
    fact 397 e
  | .tobaccoExclusiveTesting q e => if f == .tobacco && q then fact 398 e else pure false
  | .nonFuelOrDualUse394 e => if f == .fuel then fact 394 e else pure false
  | .electricityCostShare power total e =>
    if power < 0 || total ≤ 0 || power > total then return ← .blocked (.conflict 3941 3941)
    if f != .electricity || 2*power ≤ total then return false
    fact 394 e
  | .energy399 q e => if q && (f == .electricity || f == .fuel) then fact 399 e else pure false

inductive Goods where
  | alcohol (p : Producer) (lot : Beverage)
  | cigarettes (lot : Pack) | tobacco (lot : OtherTobacco)
  | energy (p : Energy) (u : Unit) (amount : Rat) (ipc : Option CpiEvidence) (market : DieselMarket)

private def family : Goods → Family
  | .alcohol .. => .alcohol | .cigarettes .. | .tobacco .. => .tobacco
  | .energy .powerBusiness .. | .energy .powerOther .. => .electricity
  | .energy .. => .fuel

private def utilityGoods : Goods → Bool
  | .energy .powerBusiness .. | .energy .powerOther .. | .energy .naturalGasMotor ..
  | .energy .naturalGasBusinessHeat .. | .energy .naturalGasOtherHeat .. => true
  | _ => false

private def consistentEvent (e : Release) (g : Goods) : Bool :=
  match e with
  | .coalDelivery => match g with | .energy .coalBusiness .. | .energy .coalOther .. => true | _ => false
  | .utilitySupply _ | .utilitySelfUse _ => utilityGoods g
  | .firstEnergyFuelSaleOrUse => family g == .fuel
  | .smallStillWineSale _ => match g with | .alcohol _ (.stillWine _) => true | _ => false
  | _ => true

inductive Liability where | noRomanianRelease | relieved | duty (lei : Rat) deriving Repr, DecidableEq

/-- One homogeneous lot, one release. An outstanding exemption cannot erase an
established diversion under 340(4). Evidence of suspension avoids all tariff questions. -/
def assess (d : Date26) (inRomania : Option Bool) (event : Release) (goods : Goods)
    (claim : Relief := .none) : Verdict Liability := do
  if !consistentEvent event goods then return ← .blocked (.conflict 340 355)
  if !(← chargeable inRomania event) then return .noRomanianRelease
  let misused := match event with | .misuseOfRelief => true | _ => false
  if !misused then
    if ← relieved (family goods) claim then return .relieved
  let tax ← match goods with
    | .alcohol p lot => alcoholDuty d p lot
    | .cigarettes p => do pure (← cigarettes d p).due
    | .tobacco lot => otherTobaccoDuty d lot
    | .energy p u q i m => energyDuty d p u q i m
  return .duty tax

/-- 342(1⁵,1⁶,1¹⁰): annual limits use litres of finished beverage irrespective
of ABV. Return the taxable excess in litres, rather than exempting the entire lot. -/
inductive Household where | privateBeerWineFermented | qualifyingOwnFruitSpirit | registeredTraditional
def householdTaxableLitres (d : Date26) (route : Household) (litres used : Rat)
    (allConditionsIncludingNoSale : Option Bool) : Verdict Rat := do
  let q ← qty 342106 litres
  let previously ← qty 342106 used
  if let .registeredTraditional := route then
    if d.serial < ymd 2026 10 25 then return q
  if !(← fact 342106 allConditionsIncludingNoSale) then return q
  match route with
  | .privateBeerWineFermented => pure 0
  | .qualifyingOwnFruitSpirit => pure (max 0 (q - max 0 (50-previously)))
  | .registeredTraditional => pure (max 0 (q - max 0 (200-previously)))

/-- The Code's deadline and the corresponding trigger. For a five-day term this retains
the statutory period as such, for procedural computation from the established trigger. -/
inductive PaymentTerm where | byDay (d : Day) | withinFiveDaysFrom (d : Day) deriving DecidableEq, Repr

structure TaxMonth where
  year : Nat
  month : Nat
  valid : validDate year month 1 = true
deriving Repr, DecidableEq

private def following25Month (year month : Nat) : Verdict Day :=
  if month == 11 then prevWorkingDayVerdict (ymd year 12 21)
  else if month == 12 then nextWorkingDayVerdict (ymd (year+1 : Nat) 1 25)
  else nextWorkingDayVerdict (ymd year (month+1) 25)

private def following25 (d : Date26) := following25Month 2026 d.month

/-- Under CPF 75 and CPC 181(1)(2), five clear calendar days intervene between
the trigger and terminal day. Roll the terminal day under CPC 181(2). -/
def resolveTerm : PaymentTerm → Verdict Day
  | .byDay d => .value d
  | .withinFiveDaysFrom start => nextWorkingDayVerdict (start+6)

inductive Clock345 where
  | ordinary | finalUtilityInvoice (invoice : Option TaxMonth) | selfConsumption
  | importCustomsEntry | fiveDay340 | possessionOrProduction (declaration : Option Day) | distanceReceipt

/-- 345(1),(2), 417 and CPF 155(2). 'date' is the chargeability/receipt date;
for an unsuspended import it is the instant/date of registration of the customs declaration.
Monthly dates are rolled with the shared CPF calendar. Customs entry has no weekend roll. -/
def paymentTerm (date : Date26) (clock : Clock345) : Verdict PaymentTerm := do
  match clock with
  | .ordinary | .selfConsumption => return .byDay (← following25 date)
  | .finalUtilityInvoice invoice =>
    let i ← fact 3452 invoice
    return .byDay (← following25Month i.year i.month)
  | .importCustomsEntry => pure (.byDay date.serial)
  | .fiveDay340 => pure (.withinFiveDaysFrom date.serial)
  | .possessionOrProduction filing =>
    let day ← fact 3452 filing
    if day < date.serial then return ← .blocked (.conflict 3452 346)
    return .byDay (← nextWorkingDayVerdict (day+1))
  | .distanceReceipt => return .byDay (← nextWorkingDayVerdict (date.serial+1))

/-- Derive the Art. 345 collection route from the *same* release that established
liability. Goods sent to a different state or covered by relief have no payable
instalment here. The underlying declaration obligation is a separate matter. -/
def clockForRelease (e : Release) (invoice : Option TaxMonth) (filing : Option Day) : Clock345 :=
  match e with
  | .importGoods _ => .importCustomsEntry
  | .holdingOutside _ | .productionOutsideSuspension => .possessionOrProduction filing
  | .revokedOrAnnulledWarehouse _ | .rejectedTrialProduction _ | .expiredWarehouse _
  | .firstEnergyFuelSaleOrUse | .misuseOfRelief => .fiveDay340
  | .utilitySupply _ => .finalUtilityInvoice invoice
  | .utilitySelfUse _ => .selfConsumption
  | .distanceSaleReceipt => .distanceReceipt
  | _ => .ordinary

inductive NonHarmEvent where
  | domesticSale | euReceipt | customsClearance | producedButUnsold | paidAlready
  | sugarRestaurantService
  /-- 448¹ requires the harmonized release/payment rules for domestic warehouse (a),(g). -/
  | romanianWarehouse (release : Release) (filing : Option Day)

structure AmountDue where
  lei : Rat
  term : PaymentTerm
deriving DecidableEq, Repr

def assessmentDue (d : Date26) (ro : Option Bool) (e : Release) (g : Goods) (r : Relief)
    (invoice : Option TaxMonth := none) (filing : Option Day := none) : Verdict (Option AmountDue) := do
  match ← assess d ro e g r with
  | .duty x => return some ⟨x, ← paymentTerm d (clockForRelease e invoice filing)⟩
  | .noRomanianRelease | .relieved => return none

def chapterII (date : Date26) (p : NonHarm) (e : NonHarmEvent) (stamps : Rat := 0) :
    Verdict (Option AmountDue) := do
  let mut clock := Clock345.ordinary
  match e with
  | .domesticSale | .euReceipt => pure ()
  | .customsClearance => clock := .importCustomsEntry
  | .producedButUnsold | .paidAlready => return none
  | .sugarRestaurantService =>
    match p with | .softDrink .. => return none | _ => return ← .blocked (.conflict 440 439)
  | .romanianWarehouse release filing =>
    match p with
    | .heatedTobacco _ | .chewingOrSnuff _ =>
      if !(← chargeable (some true) release) then return none
      clock := clockForRelease release none filing
    | _ => return ← .blocked (.conflict 44801 439)
  return some ⟨← nonHarmDuty date p stamps, ← paymentTerm date clock⟩

/-- Ordinary classified rows listed in 345(3); the low-duty cider/mead/berry
subrows are excluded. Outside the trade in 355(3)(a–e) the advance is not automatic. -/
def listedForAdvance (g : Goods) : Bool :=
  match g with
  | .alcohol _ (.sparklingWine _) | .alcohol _ (.intermediate _) | .alcohol _ (.spirit ..) => true
  | .alcohol _ (.fermented _ abv _ recipe) => !(recipe && decide (abv < 8.5))
  | .energy p .. => [.leaded,.unleaded,.diesel,.keroseneMotor,.keroseneHeat,
                      .lpgMotor,.lpgHeat,.lpgHouseholdCylinder].contains p
  | _ => false

inductive DispatchFrom where
  | registeredConsignee
  | warehouse (firstAuthorised currentAuthorisation : Day)
  | other

/-- 345(3–3⁵): relevant deliveries AND relevant movements to another storage site.
The young-warehouse rule also brings tobacco within the advance requirement. -/
def requiresAdvance (d : Date26) (g : Goods) (site : DispatchFrom) : Verdict Bool := do
  let tobacco := family g == .tobacco
  match site with
  | .registeredConsignee => pure (listedForAdvance g || tobacco)
  | .warehouse first current =>
    if current < first || d.serial < current then return ← .blocked (.conflict 34535 365)
    -- Original OUG 123/2024: validity of the authorisation. OUG 13/2026:
    -- first authorisation from March 31. Every 2024+ cohort still lies within
    -- its first 36 months at the supported 2026 release dates.
    let origin := if d.serial < ymd 2026 3 31 then current else first
    return listedForAdvance g || (tobacco && decide (ymd 2024 1 1 ≤ origin))
  | .other => pure false

structure PaymentProof where
  transferred : Rat
  creditedToSupplierTreasuryAccount : Bool
  availableBeforeDispatch : Bool

def mayDispatch (d : Date26) (g : Goods) (site : DispatchFrom) (dutyOnPlannedQuantity : Rat)
    (proof : Option PaymentProof) : Verdict Bool := do
  let required ← qty 3453 dutyOnPlannedQuantity
  if !(← requiresAdvance d g site) then return true
  let evidence ← fact 3453 proof
  return evidence.creditedToSupplierTreasuryAccount && evidence.availableBeforeDispatch &&
    decide (required ≤ evidence.transferred)

/-- Signed monthly regularisation under 345(3),(3²),(10), before other credits. -/
def reconcileAdvance (actual prepaid : Rat) : Verdict Rat := do
  return (← qty 34510 actual) - (← qty 34510 prepaid)

inductive RefundGround where
  | recycledEnergy | withdrawnAlcoholOrTobacco | exportedOrDeliveredEU | returnedToWarehouse
  | directPurchaserChapterIIReexportOrReturn | withdrawnChapterII | producer448_2
deriving DecidableEq, Repr
inductive ReliefMode where | refund | remission deriving DecidableEq, Repr
structure RefundRequest where
  ground : RefundGround
  /-- Includes actual disposition, product class, commercial capacity and documents under the norms. -/
  eligible : Option Bool
  inLimitation : Option Bool
  requested : Rat
  previouslyRefunded : Rat
  paidInRomania : Rat
  outstanding : Rat

/-- Payable refund ceiling or remittable unpaid duty, not automatic cash payment.
400(7) permits remission only for (2) and (4). 443 and 448² concern duty actually paid. -/
def reliefCeiling (r : RefundRequest) (mode : ReliefMode) : Verdict Rat := do
  if r.requested < 0 || r.previouslyRefunded < 0 || r.paidInRomania < r.previouslyRefunded ||
      r.outstanding < 0 then return ← .blocked (.conflict 4005 4005)
  if mode == .remission && r.ground != .withdrawnAlcoholOrTobacco && r.ground != .returnedToWarehouse then
    return 0
  if r.eligible == some false || r.inLimitation == some false then return 0
  let _ ← fact 4001 r.eligible
  let _ ← fact 4006 r.inLimitation
  return min r.requested (if mode == .refund then r.paidInRomania-r.previouslyRefunded else r.outstanding)

inductive WarehouseException where
  | none | qualifyingHousehold | smallStillWine (registered : Option Bool)
  | utilitiesOrSolidFuels | customsSuspension
def warehouseRequired : WarehouseException → Verdict Bool
  | .none => .value true
  | .qualifyingHousehold | .utilitiesOrSolidFuels | .customsSuspension => .value false
  | .smallStillWine (some true) => .value false
  | .smallStillWine (some false) => .blocked (.conflict 3622 3623)
  | .smallStillWine none => .blocked (.disputed 3623)

inductive Permit where
  | initialPending (completeFileDay : Day) | refused | revoked
  /-- Authorised location and product scope are established separately. Expiry is the
  last valid day printed on the five-year permit. A successor permit is a new record. -/
  | issued (first last : Day) (renewalFiled : Option Day) (stillPending : Option Bool)
deriving Repr

/-- Arts. 363–366: complete filing opens a 60-day decision term, no tacit initial approval.
A timely written renewal at least 60 days before expiry extends validity pending decision. -/
def permitUsable (today : Day) (p : Permit) (matchesSiteAndProduct : Bool) : Verdict Bool := do
  if !matchesSiteAndProduct then return false
  match p with
  | .initialPending _ | .refused | .revoked => pure false
  | .issued first last renewal pending =>
    if last < first then return ← .blocked (.conflict 3652 3657)
    if today < first then return false
    if today ≤ last then return true
    let some filed := renewal | return false
    if filed < first || filed+60 > last then return false
    fact 3658 pending

inductive Role where | warehouse | registeredConsignee | registeredConsignor | authorisedImporter
deriving Repr, DecidableEq

/-- Arts. 348, 367. Ordinary amount is set under the norms. An established high-risk
consignee posts 120% of intended receipts; a high-risk warehouse posts 120% of intended
dispatches from 31 March (effective portal amendment). Additional assessed damage, when
applicable, requires replenishment to the higher amount. This is security, not duty. -/
def guarantee (d : Date26) (role : Role) (highRisk : Option Bool)
    (normAmount intendedDuty assessedDamage : Option Rat) : Verdict Rat := do
  let specialCapable := role == .registeredConsignee || (role == .warehouse && decide (d.serial ≥ ymd 2026 3 31))
  if specialCapable then
    if ← fact 3481 highRisk then
      let plan ← fact 34814 intendedDuty
      let damage ← fact 34814 assessedDamage
      return max ((← qty 34814 plan)*6/5) (← qty 34814 damage)
  qty 3481 (← fact 3481 normAmount)

/-- Art. 367(2): authorised exclusive emergency-stock facilities and the state
and mobilisation reserves are exempt from the obligation in 367(1)(a). A site must
be classified before applying the ordinary warehouse security schedule. -/
def siteGuarantee (d : Date26) (qualifiedReserveOnly : Option Bool) (highRisk : Option Bool)
    (normAmount intendedDuty assessedDamage : Option Rat) : Verdict Rat := do
  if ← fact 3672 qualifiedReserveOnly then
    -- The carve-out names 367(1)(a), not the separate high-risk obligations.
    if d.serial < ymd 2026 3 31 then return 0
    if !(← fact 34814 highRisk) then return 0
  guarantee d .warehouse highRisk normAmount intendedDuty assessedDamage

/-- 348(1³,1⁶,2). Given positive ANAF arrears, returns whether the guarantee
extends to them. 'High risk' has its statutory meaning for this role on this date. -/
def extendsToArrears (d : Date26) (role : Role) (highRisk : Bool) (daysOverdue : Nat) : Bool :=
  let special := highRisk &&
    (role == .registeredConsignee || (role == .warehouse && decide (d.serial ≥ ymd 2026 3 31)))
  decide ((if special then 5 else 30) < daysOverdue)

/-- Art. 367(1²) read with 348(1⁴): notify at least three calendar days before
declared dispatch quantity is exhausted, for an established high-risk warehouse. -/
def replenishmentNoticeTimely (notice exhaustion : Day) : Bool := decide (notice+3 ≤ exhaustion)

structure Candidate364 where
  completeDossier : Option Bool
  securePlace : Option Bool
  exciseSuspensionUse : Option Bool
  permittedRetailPolicy : Option Bool
  taxAndIntegrityChecks : Option Bool
  /-- Storage-only applicants must exceed the applicable norm threshold, subject
  to the statutory reserve exceptions and any other category-specific conditions. -/
  volumeAndOtherNormConditions : Option Bool

/-- Passing all dossier checks makes the applicant eligible for a decision.
Only an issued site-specific permit authorises operation. -/
def eligibleForAuthorisation (f : Candidate364) : Verdict Bool :=
  let checks := [f.completeDossier, f.securePlace, f.exciseSuspensionUse, f.permittedRetailPolicy,
                 f.taxAndIntegrityChecks, f.volumeAndOtherNormConditions]
  if checks.contains (some false) then .value false
  else if checks.contains none then .blocked (.disputed 3641) else .value true

/-- Product/consumption predicates for named Art. 399 exemptions. The permission,
end-use evidence and documentary conditions remain independent of national tariff. -/
inductive EnergyUse where
  | privatePleasure | commercialAviationOrNavigation | householdOrCharity
  | renewableElectricity | electricityGeneration | cogeneration | other
def exemptEnergyUse (p : Energy) (useCase : EnergyUse) (normProof : Option Bool) : Verdict Bool :=
  let power := p == .powerOther || p == .powerBusiness
  let allowed : Bool := match useCase with
    | .privatePleasure | .other => false
    | .commercialAviationOrNavigation => !power
    | .householdOrCharity => [.naturalGasBusinessHeat,.naturalGasOtherHeat,.coalBusiness,.coalOther].contains p
    | .renewableElectricity => power
    | .electricityGeneration | .cogeneration => true
  if allowed then fact 3992 normProof else .value false

/-- Duty on each classified component of a mixed vaping refill, not an arbitrary
single product rate for the entire refill (HG 1/2016 as amended by HG 39/2026). -/
def mixedRefill (date : Date26) (liquidMl heatedTobaccoKg substituteKg stampsOnTobacco : Rat) : Verdict Rat := do
  let liquid ← nonHarmDuty date (.eLiquid liquidMl)
  let tobacco ← nonHarmDuty date (.heatedTobacco heatedTobaccoKg) stampsOnTobacco
  let substitute ← nonHarmDuty date (.substitute substituteKg)
  return liquid+tobacco+substitute

/- Scope: national 2026 gross duty on the listed, already NC-classified lots.
Other substitute fuels under 355(4), agricultural/road-haulage reimbursements under
342(8–10), procedural prescription computation, individual certificates, and postings
to EMCS/ANAF are separate determinations. The public half-month diesel window must
be populated from the Ministry publication. An absent quote cannot select a reduction.
The portal's identical duplicate 342(1³) groups cooperating output only once. -/

section Checks

private def jan : Date26 := ⟨1,1,by decide⟩
private def mar : Date26 := ⟨3,31,by decide⟩
private def apr : Date26 := ⟨4,1,by decide⟩
private def small (h : ProductionHistory) : SmallFacts := ⟨true,true,true,true,some true,false,h⟩
private def pack (price : Option Rat) : Pack := ⟨50,20,80,price⟩
private def noIndexGas := Goods.energy .naturalGasBusinessHeat .gj 10 none .unknown

theorem production_is_distinct_from_release :
    chargeable (some true) .suspensionMovement = .value false ∧
    chargeable (some true) (.importGoods (some true)) = .value false ∧
    chargeable (some true) (.irregularEntry (some true)) = .value false ∧
    chargeable (some true) (.warehouseUse true) = .value false ∧
    chargeable (some true) (.warehouseUse false) = .value true ∧
    chargeable (some true) (.destroyedUnderSuspension none) = .blocked (.disputed 34011) ∧
    taxableNaturalLoss 8 5 (some false) = .value 3 ∧
    taxableNaturalLoss 5 5 (some false) = .value 0 := by decide +kernel

theorem assessed_release_and_relief_short_circuit :
    assess mar (some true) .suspensionMovement noIndexGas = .value .noRomanianRelease ∧
    assess mar (some true) (.utilitySupply true) noIndexGas (.energy399 true (some true)) =
      .value .relieved ∧
    assess mar (some true) .misuseOfRelief noIndexGas (.energy399 true none) = .blocked (.disputed 3421) ∧
    assess mar (some true) (.utilitySupply true) (.cigarettes (pack (some 30))) =
      .blocked (.conflict 340 355) ∧
    assess mar (some false) .exitSuspension (.cigarettes (pack none)) = .value .noRomanianRelease := by
  decide +kernel

theorem brewery_cooperation_and_startup_boundary :
    alcoholDuty jan .standard (.beer 2 12) = .value 139.92 ∧
    alcoholDuty jan (.claimed (small (.measured 150000 50000))) (.beer 2 12) = .value 77.04 ∧
    alcoholDuty jan (.claimed (small (.measured 150000 50001))) (.beer 2 12) = .value 139.92 ∧
    alcoholDuty jan (.claimed (small (.newDeclaration 200000))) (.beer 2 12) = .value 139.92 ∧
    alcoholDuty jan (.claimed {small (.newDeclaration 199999) with documentsSatisfied := none}) (.beer 2 12) =
      .blocked (.disputed 34217) ∧
    alcoholDuty apr (.claimed (small (.firstExcess 2026 3))) (.beer 2 12) = .value 139.92 ∧
    alcoholDuty mar (.claimed (small (.firstExcess 2026 3))) (.beer 2 12) = .value 77.04 ∧
    excessDuty .beer 200001 12 = .value 69.96 := by decide +kernel

theorem wine_fermented_and_distillery_units :
    alcoholDuty mar .unknown (.stillWine 2) = .value 22 ∧
    alcoholDuty mar (.claimed (small (.measured 1000 0))) (.sparklingWine 1) = .value 41.905 ∧
    alcoholDuty apr .standard (.fermented 1 8.49 false true) = .value 11 ∧
    alcoholDuty apr .standard (.fermented 1 8.5 false true) = .value 701.83 ∧
    alcoholDuty apr .unknown (.intermediate 1) = .value 701.83 ∧
    alcoholDuty apr (.claimed (small (.measured 10 0))) (.spirit 2 50) = .value 2924.23 ∧
    alcoholDuty apr (.claimed (small (.newDeclaration 10))) (.spirit 2 50) = .value 5848.49 ∧
    alcoholDuty apr (.claimed {small (.measured 8 0) with noProductLicence := false}) (.spirit 2 50) =
      .value 5848.49 := by decide +kernel

theorem cigarette_floor_retail_specific_and_april_switch :
    cigarettes mar (pack (some 10)) = .value ⟨576.36,50,703.47,703.47⟩ ∧
    cigarettes apr (pack (some 10)) = .value ⟨584.025,50,718.97,718.97⟩ ∧
    cigarettes apr (pack (some 30)) = .value ⟨584.025,150,718.97,734.025⟩ ∧
    cigarettes apr {pack (some 30) with lengthMm := 81} = .value ⟨1168.05,150,1437.94,1437.94⟩ ∧
    cigarettes apr (pack none) = .blocked (.disputed 3438) ∧
    otherTobaccoDuty mar (.cigars 10) = .value 6.2 ∧
    otherTobaccoDuty apr (.fineCut 1) = .value 634 := by decide +kernel

theorem cpi_rounding_and_frozen_fuel_rows :
    ins2026.factor = 1.6202 ∧ indexedUnitRate 2.37 (some ⟨2025,0.98⟩) = .value 2.37 ∧
    indexedUnitRate 1 (some ⟨2025,1.005⟩) = .value 1.01 ∧
    energyDuty apr .powerBusiness .mwh 1 = .value 3.84 ∧
    energyDuty apr .powerOther .mwh 1 = .value 7.68 ∧
    energyDuty apr .naturalGasBusinessHeat .gj 1 = .value 1.31 ∧
    energyDuty apr .naturalGasOtherHeat .gj 1 = .value 2.46 ∧
    energyDuty apr .naturalGasMotor .gj 1 = .value 19.96 ∧
    energyDuty apr .lpgMotor .tonne 1 = .value 984.60 ∧
    energyDuty apr .lpgHeat .tonne 1 = .value 871.28 ∧
    energyDuty apr .lpgHouseholdCylinder .tonne 1 none = .value 0 ∧
    energyDuty apr .unleaded .thousandLitres15C 1 none = .value 3059.80 ∧
    energyDuty apr .leaded .tonne 1 none = .value 4674 ∧
    energyDuty apr .diesel .tonne 1 none = .value 3318.74 ∧
    energyDuty apr .powerOther .gj 1 = .blocked (.conflict 3427 355) := by decide +kernel

theorem diesel_crisis_boundary_and_quote_binding :
    let a : Date26 := ⟨4,7,by decide⟩
    let j : Date26 := ⟨7,1,by decide⟩
    let s : Date26 := ⟨9,1,by decide⟩
    let quote : DieselPublication := ⟨⟨s.serial,some (ymd 2026 9 16)⟩,.tonne,25,829.69⟩
    energyDuty a .diesel .thousandLitres15C 1 none (.domesticStandard none) = .value 2504.29 ∧
    energyDuty a .diesel .tonne 1 none (.domesticStandard none) = .value 2963.70 ∧
    energyDuty a .diesel .tonne 1 none .otherDiesel = .value 3318.74 ∧
    energyDuty j .diesel .thousandLitres15C 1 none = .value 2804.29 ∧
    energyDuty s .diesel .tonne 1 none (.domesticStandard none) = .blocked (.disputed 1622026) ∧
    energyDuty s .diesel .tonne 1 none (.domesticStandard (some quote)) = .value 2489.05 ∧
    energyDuty s .diesel .thousandLitres15C 1 none (.domesticStandard (some quote)) =
      .blocked (.conflict 16206 16207) := by decide +kernel

theorem sugar_exact_edges_and_changeover :
    nonHarmDuty mar (.softDrink 1 5 (some true)) = .value 44 ∧
    nonHarmDuty mar (.softDrink 1 8.01 (some true)) = .value 66 ∧
    nonHarmDuty apr (.softDrink 1 4.999 none) = .value 0 ∧
    nonHarmDuty apr (.softDrink 1 5 (some true)) = .value 48.4 ∧
    nonHarmDuty apr (.softDrink 1 8 (some true)) = .value 48.4 ∧
    nonHarmDuty apr (.softDrink 1 8.001 (some true)) = .value 72.6 ∧
    nonHarmDuty apr (.softDrink 1 11 (some false)) = .value 0 ∧
    nonHarmDuty apr (.softDrink 1 8 none) = .blocked (.disputed 4394) := by decide +kernel

theorem nonharm_units_stamps_and_import_date :
    nonHarmDuty mar (.eLiquid 10) = .value 10.9 ∧
    nonHarmDuty apr (.eLiquid 10) = .value 13.1 ∧
    nonHarmDuty apr (.chewingOrSnuff 1) 3 = .value 1195.28 ∧
    nonHarmDuty apr (.oralPouches 0.1) = .value 12.6 ∧
    nonHarmDuty apr (.substitute 1) 1 = .blocked (.conflict 4425 439) ∧
    mixedRefill apr 10 1 1 3 = .value 2406.66 ∧
    chapterII apr (.softDrink 1 9 (some true)) .producedButUnsold = .value none ∧
    chapterII apr (.eLiquid 10) .customsClearance = .value (some ⟨13.1,.byDay apr.serial⟩) := by
  decide +kernel

theorem household_use_and_non_retroactive_traditional_relief :
    householdTaxableLitres apr .qualifyingOwnFruitSpirit 10 48 (some true) = .value 8 ∧
    householdTaxableLitres apr .privateBeerWineFermented 1000 0 (some false) = .value 1000 ∧
    householdTaxableLitres ⟨10,24,by decide⟩ .registeredTraditional 10 198 (some true) = .value 10 ∧
    householdTaxableLitres ⟨10,25,by decide⟩ .registeredTraditional 10 198 (some true) = .value 8 := by
  decide +kernel

theorem exemptions_remission_and_refund_cap :
    relieved .electricity (.electricityCostShare 50 100 (some true)) = .value false ∧
    relieved .electricity (.electricityCostShare 50.01 100 (some true)) = .value true ∧
    relieved .alcohol (.alcoholInFood true 8.5 (some true)) = .value true ∧
    relieved .alcohol (.alcoholInFood false 5.01 (some true)) = .value false ∧
    relieved .fuel (.alcohol397 true (some true)) = .value false ∧
    exemptEnergyUse .naturalGasOtherHeat .householdOrCharity (some true) = .value true ∧
    reliefCeiling ⟨.exportedOrDeliveredEU,some true,some true,100,30,100,50⟩ .refund = .value 70 ∧
    reliefCeiling ⟨.exportedOrDeliveredEU,some true,some true,100,30,100,50⟩ .remission = .value 0 ∧
    reliefCeiling ⟨.returnedToWarehouse,some true,some true,100,0,0,50⟩ .remission = .value 50 := by
  decide +kernel

theorem november_december_and_pre_dispatch_payment :
    paymentTerm ⟨11,1,by decide⟩ .ordinary = .value (.byDay (ymd 2026 12 21)) ∧
    paymentTerm ⟨12,1,by decide⟩ .ordinary = .value (.byDay (ymd 2027 1 25)) ∧
    paymentTerm mar (.finalUtilityInvoice (some ⟨2026,4,by decide⟩)) = .value (.byDay (ymd 2026 5 25)) ∧
    paymentTerm apr .fiveDay340 = .value (.withinFiveDaysFrom apr.serial) ∧
    mayDispatch apr (.alcohol .standard (.beer 1 12)) .registeredConsignee 69.96 none = .value true ∧
    mayDispatch apr (.cigarettes (pack (some 30))) .registeredConsignee 734.025
      (some ⟨734,true,true⟩) = .value false ∧
    mayDispatch apr (.cigarettes (pack (some 30))) (.warehouse (ymd 2024 1 1) (ymd 2024 1 1)) 734.025
      (some ⟨734.025,true,true⟩) = .value true ∧
    reconcileAdvance 101.2 102 = .value (-0.8) := by decide +kernel

theorem renewal_changes_prepayment_cohort_on_march_31 :
    let site := DispatchFrom.warehouse (ymd 2021 3 15) (ymd 2026 3 15)
    let tobacco := Goods.cigarettes (pack (some 30))
    requiresAdvance ⟨3,30,by decide⟩ tobacco site = .value true ∧
    requiresAdvance mar tobacco site = .value false := by decide +kernel

theorem permit_renewal_and_risk_guarantee_edges :
    let last := ymd 2026 6 30
    permitUsable (last+1) (.initialPending (last-90)) true = .value false ∧
    permitUsable (last+1) (.issued (ymd 2021 7 1) last (some (last-60)) (some true)) true = .value true ∧
    permitUsable (last+1) (.issued (ymd 2021 7 1) last (some (last-59)) (some true)) true = .value false ∧
    guarantee ⟨3,30,by decide⟩ .warehouse (some true) (some 80) (some 100) (some 0) = .value 80 ∧
    guarantee mar .warehouse (some true) none (some 100) (some 0) = .value 120 ∧
    guarantee jan .registeredConsignee (some true) none (some 100) (some 130) = .value 130 ∧
    guarantee mar .warehouse (some false) none none none = .blocked (.disputed 3481) ∧
    extendsToArrears mar .warehouse true 5 = false ∧ extendsToArrears mar .warehouse true 6 = true ∧
    extendsToArrears mar .warehouse false 30 = false ∧ extendsToArrears mar .warehouse false 31 = true := by
  decide +kernel

theorem utility_invoicing_and_derived_collection_clock :
    let dec : Date26 := ⟨12,31,by decide⟩
    let gas := Goods.energy .naturalGasBusinessHeat .gj 10 (some ins2026) .unknown
    assessmentDue dec (some true) (.utilitySupply true) gas .none (some ⟨2027,1,by decide⟩) =
      .value (some ⟨13.1,.byDay (ymd 2027 2 25)⟩) ∧
    assessmentDue apr (some true) (.utilitySupply true) gas .none none = .blocked (.disputed 3452) ∧
    resolveTerm (.withinFiveDaysFrom (ymd 2026 3 4)) = .value (ymd 2026 3 10) ∧
    chapterII apr (.heatedTobacco 1) (.romanianWarehouse .suspensionMovement none) = .value none ∧
    chapterII apr (.heatedTobacco 1) (.romanianWarehouse (.holdingOutside (some false)) none) =
      .blocked (.disputed 3452) := by decide +kernel

theorem energy_use_reclassification_and_warehouse_scope :
    householdLpg 12.5 true = .value .lpgHouseholdCylinder ∧
    householdLpg 12.501 true = .value .lpgHeat ∧
    heavyOilDuty apr 1 true false = .value 3318.74 ∧
    chargeable (some true) (.expiredWarehouse (some true)) = .value false ∧
    chargeable (some true) (.rejectedTrialProduction false) = .value false ∧
    siteGuarantee apr (some true) (some false) none none none = .value 0 := by decide +kernel

/-- The approved Art. 400 cash ceiling never allows a second refund of the same lei. -/
theorem refund_never_exceeds_available (g : RefundGround) (requested paid prior outstanding : Rat)
    (hr : 0 ≤ requested) (hp : 0 ≤ prior) (hprior : prior ≤ paid) (ho : 0 ≤ outstanding) :
    reliefCeiling ⟨g,some true,some true,requested,prior,paid,outstanding⟩ .refund =
      .value (min requested (paid-prior)) ∧ min requested (paid-prior) + prior ≤ paid := by
  constructor
  · simp [reliefCeiling, bindV, fact, bind, pure]
    grind
  · grind

end Checks
end RoFiscal.BlindTitleVIIIAstra
