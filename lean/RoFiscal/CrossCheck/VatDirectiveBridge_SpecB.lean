-- ABOUTME: Blind SpecB of the EU VAT Directive bridge: Arts. 96-98(1) rate floors, Art. 284 SME caps and RO Arts. 291, 310, 310^2.
-- ABOUTME: Covers Legea 141/2025 Art. III housing 9%, OG 22/2025 cap change and Legea 161/2026 Art. I extension and Art. II refund.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict

namespace RoFiscal.CrossCheck.VatDirectiveBridge_SpecB

open RoFiscal.Core

/-! ## Source pins

Each pin is the SHA-256 (as `Nat`) of the text stored in `data/processed`; every value below was
recomputed from the stored text and matched the stored `text_sha256` field. -/

/-- Directive 2006/112/EC (CELEX 02006L0112-20250414) Art. 96, `verbatim_text`. -/
def pinDirectiveArt96 : Nat := 0x60a89edf50c6c9dd5d27e6ce121fa6115cbe7ec02c18d810943aedc4623dc272
/-- Directive Art. 97, `verbatim_text`. -/
def pinDirectiveArt97 : Nat := 0x976df517f5b283aaf0a79e515ad4a2a617cc32e79c25c121d41d258d2694cb86
/-- Directive Art. 98, `verbatim_text`. -/
def pinDirectiveArt98 : Nat := 0xa1e437d93eab8d0d1e2a61db761871b00f1a6946fd09a644b1b835beeef046a0
/-- Directive Art. 284, `verbatim_text`. -/
def pinDirectiveArt284 : Nat := 0x9026c916ee5a0e61bbec0e2bb4042684c606f58b4b1dcf518a99cb76c8f5365a
/-- Directive Art. 288, `verbatim_text`. -/
def pinDirectiveArt288 : Nat := 0xf4bcecd0746b98c62f5aa2a584d44ab639ca15a47a7d70899559e81d73cdb775
/-- Fiscal Code Art. 291 (`id_artA5318`), official 2026-12-10 snapshot, last amended 2026-10-18. -/
def pinCodArt291Live : Nat := 0x8ee990e9c845878a37b55625dc5263dab1c0ac57c6640afad517ff034f21e6bd
/-- Fiscal Code Art. 291 as of 2025-01-01 (Legea 254/2024), mirror blob `normalize_v1_sha256`. -/
def pinCodArt291Prior : Nat := 0x2a7c857eb0e0ca7a6e470c7cbcdf3189656758e0c3c4391c117e9cd5394316cd
/-- Fiscal Code Art. 291 as of 2025-08-01 (Legea 141/2025), mirror blob `normalize_v1_sha256`. -/
def pinCodArt291FromLaw141 : Nat := 0xd5d2e32aaf4842fe027b784cf690b1f497afeff2f7cfaf9f9fe86013a67a8ba1
/-- Fiscal Code Art. 310 (`id_artA5865`), official 2026-12-10 snapshot, last amended 2025-09-01. -/
def pinCodArt310 : Nat := 0x8905c9fa540a653afe2346bd84128eda73b0a7a0151d68a9f3a8fa3f0d372f2e
/-- Fiscal Code Art. 310^2 (`id_artA1000506923`), official 2026-12-10 snapshot. -/
def pinCodArt310p2 : Nat := 0x4e0aca02f4c3e2d5842903ae485eafc70c95cdca68f2dba33b9bcb5265d89c7d
/-- Legea 141/2025 Art. III key extract (`batch_a_acts.json`). -/
def pinLaw141ArtIII : Nat := 0x17ec69743f545b06753764d448844c25c2c92633ab7141dd73866242ad3f7c3f
/-- Legea 161/2026 Art. I key extract (`batch_a_acts.json`). -/
def pinLaw161ArtI : Nat := 0x8ec5e953580efa96e895d8f81c9ce4838546559e9d38c8a9788259db93fb9e0a
/-- Legea 161/2026 Art. II key extract (`batch_a_acts.json`). -/
def pinLaw161ArtII : Nat := 0xaf5fbd796ffdd2f2fe78fc1ad56efac9d5985e766d0fc838a3596ac055b95da0
/-- OG 22/2025 raw portal HTML `data/raw/batch_c/og_22_2025_301801.html` (listed in `batch_c_acts.json`). -/
def pinOg22Raw : Nat := 0x804abb8e70179613c1ce268c4224993f6485686b67aa3f34e6b5df9814e02431

/-! ## Key dates -/

/-- First day this module covers: Art. 291 as amended by Legea 254/2024, and Directive (EU) 2020/285,
    which inserted the cross-border SME rules of Art. 284(2) into the Directive. -/
def scopeStart : Day := ymd 2025 1 1
/-- Legea 141/2025 Art. VII(1): Art. II (rates 21% / 11%) and Art. III in force from 1 August 2025. -/
def law141InForce : Day := ymd 2025 8 1
/-- OG 22/2025 Art. II: Art. I (Art. 310 cap 395,000 lei, new Arts. 310^1 and 310^2) in force from 1 September 2025. -/
def og22InForce : Day := ymd 2025 9 1
/-- Legea 141/2025 Art. III(1): "în perioada 1 august 2025 - 31 iulie 2026 inclusiv"; Art. III(4): "Până la data de
    1 august 2026". Exclusive end of the 9% transitional window. -/
def law141HousingEnd : Day := ymd 2026 8 1
/-- Legea 161/2026, MO nr. 642 of 4 August 2026. -/
def law161Published : Day := ymd 2026 8 4
/-- Legea 161/2026 has no own commencement article. Under Art. 78 of the Constitution a law enters into force
    3 days after publication; `batch_a_acts.json` records 2026-08-07. This date is derived, not quoted. -/
def law161InForce : Day := law161Published + 3
/-- Legea 161/2026 Art. I(1): "30 septembrie 2026 inclusiv"; Art. I(4): "Până la data de 1 octombrie 2026".
    Exclusive end of the extended 9% window. -/
def law161HousingEnd : Day := ymd 2026 10 1
/-- Legea 161/2026 Art. II(5): refunds may be requested "începând cu data de 1 octombrie 2026". -/
def law161RefundClaimsFrom : Day := ymd 2026 10 1

theorem legea161_in_force_is_aug_7 : law161InForce = ymd 2026 8 7 := by decide +kernel

/-! ## Evidence, disputed points and the result type

Core `FactKey` has no VAT evidence keys, so this module names its own and returns `Gate`. A gate
reports a definite answer, the evidence it still needs, a disputed reading, or a day before `scopeStart`. -/

/-- Facts a decision in this module may need and not have. -/
inductive Evidence where
  | ecbRate20180118
  | unionTurnoverPriorYear
  | unionTurnoverCurrentYear
  | roSuppliesPriorYear
  | roSuppliesCurrentYear
  | exIdentifier
  | usableArea
  | valueExclVat
  | habitableAtDelivery
  | reducedRateRegister
  | advanceContract
  | advancePaidBy20250731
  | rateCharged
  | firstQualifyingInGap
deriving DecidableEq, Repr

/-- Readings the texts leave open. -/
inductive Disputed where
  /-- Legea 141/2025 Art. III(1)(d) and (4), Legea 161/2026 Art. I(1)(d), II(1)(d) and II(4): an advance contract concluded
      "până la data de 1 august 2025". The same acts write "inclusiv" when a day is included, which favours the
      exclusive reading, but the text does not say it. A contract concluded on 1 August 2025 itself stays open. -/
  | advanceContractOn20250801
deriving DecidableEq, Repr

inductive Gate (α : Type) where
  | value (x : α)
  | missing (facts : List Evidence)
  | disputed (point : Disputed)
  | outOfScope (firstCoveredDay : Day)
deriving DecidableEq, Repr

/-- One condition of a rule: met, failed with a reason, unknown, or open to dispute. -/
inductive Check (β : Type) where
  | pass
  | fail (bar : β)
  | missing (fact : Evidence)
  | disputed (point : Disputed)
deriving DecidableEq, Repr

def Check.mapBar (f : β → γ) : Check β → Check γ
  | .pass => .pass
  | .fail b => .fail (f b)
  | .missing e => .missing e
  | .disputed p => .disputed p

structure Tally (β : Type) where
  bars : List β
  missing : List Evidence
  disputed : List Disputed

def tally : List (Check β) → Tally β
  | [] => ⟨[], [], []⟩
  | c :: cs =>
    let t := tally cs
    match c with
    | .pass => t
    | .fail b => { t with bars := b :: t.bars }
    | .missing e => { t with missing := e :: t.missing }
    | .disputed p => { t with disputed := p :: t.disputed }

/-- A known failed condition decides the case even while other facts are missing. Otherwise missing
    evidence blocks, then a disputed reading blocks, and only then do all conditions hold. -/
def decideChecks (cs : List (Check β)) (onPass : α) (onFail : List β → α) : Gate α :=
  let t := tally cs
  match t.bars, t.missing.eraseDups, t.disputed with
  | b :: bs, _, _ => .value (onFail (b :: bs))
  | [], m :: ms, _ => .missing (m :: ms)
  | [], [], p :: _ => .disputed p
  | [], [], [] => .value onPass

/-- `some x ≤ cap` passes, `some x > cap` fails with `bar`, `none` asks for `fact`. -/
def checkAtMost (v : Option Nat) (cap : Nat) (fact : Evidence) (bar : β) : Check β :=
  match v with
  | none => .missing fact
  | some x => if x ≤ cap then .pass else .fail bar

/-! ## 1. Directive Arts. 96-98(1): ordinary rate floors -/

/-- A VAT rate in basis points (1% = 100). Every rate in these texts is a whole percentage. -/
abbrev Bp := Nat

def pct (n : Nat) : Bp := n * 100

/-- Art. 97: "The standard rate shall not be lower than 15 %." -/
def directiveStandardFloor : Bp := pct 15
/-- Art. 98(1): reduced rates "shall not be less than 5 %". -/
def directiveReducedFloor : Bp := pct 5
/-- Art. 98(1): "Member States may apply a maximum of two reduced rates." -/
def directiveMaxReducedRates : Nat := 2

/-- The ordinary rates a Member State applies on a day: one standard rate (Art. 96) and its reduced rates
    under Art. 98(1). Rates under Art. 98(2) (below 5% for at most seven Annex III points) are not modelled. -/
structure RateSchedule where
  standard : Bp
  reduced : List Bp
deriving DecidableEq, Repr

inductive RateBreach where
  | standardBelow15 (standard : Bp)
  | moreThanTwoReducedRates (distinct : Nat)
  | reducedBelow5 (rate : Bp)
deriving DecidableEq, Repr

/-- Breaches of Arts. 97 and 98(1). Reduced rates are counted once each, however many supplies use them. -/
def RateSchedule.breaches (s : RateSchedule) : List RateBreach :=
  let distinct := s.reduced.eraseDups
  (if s.standard < directiveStandardFloor then [.standardBelow15 s.standard] else []) ++
  (if directiveMaxReducedRates < distinct.length then [.moreThanTwoReducedRates distinct.length] else []) ++
  (distinct.filter (· < directiveReducedFloor)).map .reducedBelow5

def RateSchedule.complies (s : RateSchedule) : Bool := s.breaches.isEmpty

/-- Art. 291 as of 2025-01-01: 19% standard, 9% under alin. (2), 5% under alin. (3). -/
def roSchedulePrior : RateSchedule := ⟨pct 19, [pct 9, pct 5]⟩
/-- Art. 291 text from 2025-08-01: 21% standard, one reduced rate of 11%. -/
def roScheduleCodeFromLaw141 : RateSchedule := ⟨pct 21, [pct 11]⟩
/-- Rates in force while a 9% housing transition runs (Legea 141/2025 Art. III, Legea 161/2026 Art. I): 21%, 11% and 9%. -/
def roScheduleWithHousingTransition : RateSchedule := ⟨pct 21, [pct 11, pct 9]⟩

/-- Romania's ordinary rates on day `d`, counting the 9% housing rates that sit outside the Code.
    From 1 to 6 August 2026 no 9% rate was in force: Legea 141/2025 had ended and Legea 161/2026 was not yet in force. -/
def roScheduleOn (d : Day) : Gate RateSchedule :=
  if d < scopeStart then .outOfScope scopeStart
  else if d < law141InForce then .value roSchedulePrior
  else if d < law141HousingEnd then .value roScheduleWithHousingTransition
  else if d < law161InForce then .value roScheduleCodeFromLaw141
  else if d < law161HousingEnd then .value roScheduleWithHousingTransition
  else .value roScheduleCodeFromLaw141

/-- Standard rate under Art. 291(1) on day `d` (from 2025-01-01). -/
def roStandardRateOn (d : Day) : Bp := if d < law141InForce then pct 19 else pct 21

/-! ## 2. Directive Art. 284(1) and (6), RO Art. 310(1): domestic SME cap -/

/-- An ECB reference rate in RON per EUR with 4 decimals (4.6480 = 46480). Art. 284(6) fixes the rate
    "published by the European Central Bank on 18 January 2018". -/
structure EcbRate where
  ron4 : Nat
  pos : 0 < ron4
deriving Repr

/-- The 18 January 2018 figure stored in `eu_vat_directive_2006_112.json` under `verified_invariants`.
    The Directive text names the date, not the number, so callers pass this or another sourced value. -/
def ecbRon20180118Recorded : EcbRate := ⟨46480, by decide⟩

/-- Art. 284(1): EUR 85,000 in bani. `85000 * ron4 / 10000` lei is `850 * ron4` bani, with no rounding. -/
def directiveDomesticCapBani (r : EcbRate) : Nat := 850 * r.ron4

/-- Art. 284(2)(a): EUR 100,000 in bani, `1000 * ron4`. -/
def directiveUnionCapBani (r : EcbRate) : Nat := 1000 * r.ron4

/-- Art. 310(1): 300,000 lei before OG 22/2025 and 395,000 lei from 2025-09-01 (OG 22/2025 Art. I pct. 11 and Art. II). -/
def roDomesticCapBani (d : Day) : Nat := if d < og22InForce then 30000000 else 39500000

structure CapCompliance where
  roCapBani : Nat
  directiveCapBani : Nat
  complies : Bool
  /-- Directive cap minus Romanian cap, in bani; negative when Romania's cap is too high. -/
  headroomBani : Int
deriving DecidableEq, Repr

/-- Compares the Romanian cap in force on `d` with EUR 85,000 converted under Art. 284(6). -/
def domesticCapCompliance (d : Day) (ecb : Option EcbRate) : Gate CapCompliance :=
  if d < scopeStart then .outOfScope scopeStart
  else match ecb with
    | none => .missing [.ecbRate20180118]
    | some r =>
      let ro := roDomesticCapBani d
      let eu := directiveDomesticCapBani r
      .value ⟨ro, eu, decide (ro ≤ eu), (eu : Int) - (ro : Int)⟩

/-! ## 3. RO Art. 310^2 (Directive Art. 284(2), (3), (5)): SMEs established in another Member State -/

inductive Establishment where
  | romania
  | otherMemberState
  | outsideUnion
deriving DecidableEq, Repr

/-- State of the identification number with suffix "EX" issued by the Member State of establishment
    (Directive Art. 284(3)(b)). -/
inductive ExStatus where
  | communicated (on : Day)
  | notCommunicated
  | unknown
deriving DecidableEq, Repr

inductive Year where
  | prior
  | current
deriving DecidableEq, Repr

/-- Facts for one taxable person on one day. Turnover is in euro cents (Art. 310^2(1)(a), Art. 284(2)(a));
    supplies in Romania are in bani (Art. 310^2(1)(b)). `none` means the fact is not known. -/
structure CrossBorderSmallEnterpriseClaim where
  evaluationDay : Day
  establishment : Establishment
  unionTurnoverPriorYearEurCents : Option Nat
  unionTurnoverCurrentYearEurCents : Option Nat
  roSuppliesPriorYearBani : Option Nat
  roSuppliesCurrentYearBani : Option Nat
  exIdentifier : ExStatus
deriving DecidableEq, Repr

inductive CrossBorderBar where
  | beforeScheme
  | notEstablishedInOtherMemberState (e : Establishment)
  | unionTurnoverOver100k (y : Year)
  | roSuppliesOverCap (y : Year) (capBani : Nat)
  | exNotCommunicated
  | exCommunicatedLater (on : Day)
deriving DecidableEq, Repr

inductive CrossBorderStatus where
  | eligible
  | ineligible (bars : List CrossBorderBar)
deriving DecidableEq, Repr

/-- EUR 100,000 in euro cents. -/
def unionCapEurCents : Nat := 10000000

/-- Art. 310^2(1)-(2). The scheme is read as available from 2025-01-01, the date Directive (EU) 2020/285 applies;
    OG 22/2025 Art. III(6) lets persons whose EX number was communicated before 2025-09-01 apply it from that
    communication. The Romanian cap in both years is the Art. 310(1) cap in force on the evaluation day, since
    Art. 310^2(1)(b) refers to "plafonul de scutire de TVA prevăzut la art. 310 alin. (1)". -/
def crossBorderSmallEnterprise (c : CrossBorderSmallEnterpriseClaim) : Gate CrossBorderStatus :=
  let cap := roDomesticCapBani c.evaluationDay
  let exCheck : Check CrossBorderBar :=
    match c.exIdentifier with
    | .unknown => .missing .exIdentifier
    | .notCommunicated => .fail .exNotCommunicated
    | .communicated on => if on ≤ c.evaluationDay then .pass else .fail (.exCommunicatedLater on)
  let checks : List (Check CrossBorderBar) :=
    [ if c.evaluationDay < scopeStart then .fail .beforeScheme else .pass,
      if c.establishment = .otherMemberState then .pass
      else .fail (.notEstablishedInOtherMemberState c.establishment),
      checkAtMost c.unionTurnoverPriorYearEurCents unionCapEurCents .unionTurnoverPriorYear
        (.unionTurnoverOver100k .prior),
      checkAtMost c.unionTurnoverCurrentYearEurCents unionCapEurCents .unionTurnoverCurrentYear
        (.unionTurnoverOver100k .current),
      checkAtMost c.roSuppliesPriorYearBani cap .roSuppliesPriorYear (.roSuppliesOverCap .prior cap),
      checkAtMost c.roSuppliesCurrentYearBani cap .roSuppliesCurrentYear (.roSuppliesOverCap .current cap),
      exCheck ]
  decideChecks checks .eligible .ineligible

/-! ## 4a. Art. 291 rate classes across 1 August 2025 and the date whose rate applies -/

/-- How a supply's rate moved on 2025-08-01 (Art. 291 of 2025-01-01 against Art. 291 of 2025-08-01). -/
inductive RateClass where
  /-- Art. 291(1): 19% to 21%. -/
  | standard
  /-- Items in the 9% list that stayed reduced, such as food, human medicines, water, hotels and restaurants: 9% to 11%. -/
  | reducedNineKept
  /-- Items in the 5% list of Art. 291(3), all moved into the 11% list (books, museums, firewood, heating): 5% to 11%. -/
  | reducedFiveRaised
  /-- Items in the 9% list not carried over, such as Art. 291(2)(n)-(s) of the 2025-01-01 text (solar panels and heat pumps,
      event and sports admissions) and veterinary medicines: 9% to 21%. -/
  | reducedNineDropped
deriving DecidableEq, Repr

def classRateOn (k : RateClass) (d : Day) : Gate Bp :=
  if d < scopeStart then .outOfScope scopeStart
  else
    let before := d < law141InForce
    match k with
    | .standard => .value (if before then pct 19 else pct 21)
    | .reducedNineKept => .value (if before then pct 9 else pct 11)
    | .reducedFiveRaised => .value (if before then pct 5 else pct 11)
    | .reducedNineDropped => .value (if before then pct 9 else pct 21)

/-- When tax becomes chargeable (Art. 291(4)-(5) with Art. 282(2)-(3)). -/
inductive ChargeTrack where
  /-- Art. 291(4): the rate in force on the chargeable event, the delivery. -/
  | ordinary
  /-- Art. 282(2)(a): an invoice issued before delivery. -/
  | invoiceBeforeDelivery (invoiceDay : Day)
  /-- Art. 282(2)(b): an advance received before delivery. -/
  | advanceBeforeDelivery (advanceDay : Day)
  /-- Art. 291(5), cash accounting: the delivery, or the earlier invoice or advance day. -/
  | cashAccounting (earlierDocumentDay : Option Day)
deriving DecidableEq, Repr

/-- The day whose rate is first charged, and the day whose rate stands after the Art. 291(6) regularisation
    ("se va proceda la regularizare pentru a se aplica cota în vigoare la data livrării"). -/
structure RateDays where
  provisional : Day
  final : Day
deriving DecidableEq, Repr

def earlier (a b : Day) : Day := if a < b then a else b

def rateDays (deliveryDay : Day) : ChargeTrack → RateDays
  | .ordinary => ⟨deliveryDay, deliveryDay⟩
  | .invoiceBeforeDelivery i => ⟨earlier i deliveryDay, deliveryDay⟩
  | .advanceBeforeDelivery a => ⟨earlier a deliveryDay, deliveryDay⟩
  | .cashAccounting none => ⟨deliveryDay, deliveryDay⟩
  | .cashAccounting (some e) => ⟨earlier e deliveryDay, deliveryDay⟩

structure ChargedRates where
  provisional : Bp
  final : Bp
deriving DecidableEq, Repr

def chargedRates (k : RateClass) (deliveryDay : Day) (t : ChargeTrack) : Gate ChargedRates :=
  let days := rateDays deliveryDay t
  match classRateOn k days.provisional, classRateOn k days.final with
  | .value p, .value f => .value ⟨p, f⟩
  | .outOfScope s, _ => .outOfScope s
  | _, .outOfScope s => .outOfScope s
  | .missing m, _ => .missing m
  | _, .missing m => .missing m
  | .disputed p, _ => .disputed p
  | _, .disputed p => .disputed p

/-! ## 4b. Residential housing rate -/

inductive Buyer where
  /-- One or more individuals buying together ("persoana fizică, în mod individual sau în comun"). -/
  | individual
  /-- A municipality buying buildings to let at subsidised rent (Art. 291(2)(m) pct. 4 of 2025-01-01,
      Legea 141/2025 Art. III(4), Legea 161/2026 Art. I(4) and II(4)). -/
  | municipalitySubsidisedRent
  /-- Any other buyer, such as a company. -/
  | otherEntity
deriving DecidableEq, Repr

/-- A dwelling delivery. `deliveryDay` is the chargeable event (Art. 281(6): transfer of the right to dispose as owner),
    whose rate stands after the Art. 291(6) regularisation. `none` means the fact is not known.
    - `usableAreaCentiSqm`: usable area in 0.01 m² under Legea 114/1996, outbuildings excluded.
    - `valueExclVatBani`: value including the land, excluding VAT.
    - `reducedRateDwellingDays`: days of this buyer's other reduced-rate dwelling acquisitions recorded in the
      "Registrul achizițiilor de locuințe cu cota redusă de TVA"; `none` when the register has not been consulted.
    - `advanceContractDay`: `some none` when no advance-payment contract exists.
    - `advancePaidBy20250731Bani`: advance paid in full by 31 July 2025; needed only for contracts of 3 to 31 July 2025. -/
structure DwellingSale where
  buyer : Buyer
  deliveryDay : Day
  usableAreaCentiSqm : Option Nat
  valueExclVatBani : Option Nat
  habitableAtDelivery : Option Bool
  reducedRateDwellingDays : Option (List Day)
  advanceContractDay : Option (Option Day)
  advancePaidBy20250731Bani : Option Nat
deriving DecidableEq, Repr

inductive HousingBar where
  | areaOver120Sqm
  | valueOver600kLei
  | notHabitable
  | priorReducedRateDwelling (on : Day)
  | noAdvanceContract
  | advanceContractAfter20250801 (on : Day)
  | advanceUnder20Pct
  | buyerNotCovered
  /-- 1 to 6 August 2026: Legea 141/2025 had ended and Legea 161/2026 was not yet in force. -/
  | gapBeforeLaw161
  | transitionEnded
deriving DecidableEq, Repr

inductive HousingBasis where
  | art291_2_m_pt3_2025
  | art291_2_m_pt4_2025
  | law141_artIII_1
  | law141_artIII_4
  | law161_artI_1
  | law161_artI_4
  | standardRate
deriving DecidableEq, Repr

structure HousingRate where
  rate : Bp
  basis : HousingBasis
  /-- Why the 9% rate does not apply; empty when it does. -/
  bars : List HousingBar
deriving DecidableEq, Repr

/-- 120 m² in 0.01 m². -/
def maxUsableAreaCentiSqm : Nat := 12000
/-- 600,000 lei in bani. -/
def maxValueBani : Nat := 60000000

def habitableCheck : Option Bool → Check HousingBar
  | none => .missing .habitableAtDelivery
  | some true => .pass
  | some false => .fail .notHabitable

/-- Fails on the first register entry on or after `since`. -/
def registerCheck (days : Option (List Day)) (since : Day) : Check HousingBar :=
  match days with
  | none => .missing .reducedRateRegister
  | some ds =>
    match ds.find? (fun d => decide (since ≤ d)) with
    | none => .pass
    | some d => .fail (.priorReducedRateDwelling d)

/-- An advance-payment contract concluded "până la data de 1 august 2025". -/
def advanceContractCheck : Option (Option Day) → Check HousingBar
  | none => .missing .advanceContract
  | some none => .fail .noAdvanceContract
  | some (some d) =>
    if d < law141InForce then .pass
    else if d = law141InForce then .disputed .advanceContractOn20250801
    else .fail (.advanceContractAfter20250801 d)

/-- Legea 141/2025 Art. III(2), Legea 161/2026 Art. I(2) and II(2): for a contract concluded from 3 to 31 July 2025, an advance of
    20% of the value excluding VAT, paid in full by 31 July 2025. -/
def advanceShareCheck (s : DwellingSale) : Check HousingBar :=
  match s.advanceContractDay with
  | some (some d) =>
    if ymd 2025 7 3 ≤ d ∧ d ≤ ymd 2025 7 31 then
      match s.advancePaidBy20250731Bani, s.valueExclVatBani with
      | some paid, some v => if v ≤ 5 * paid then .pass else .fail .advanceUnder20Pct
      | none, _ => .missing .advancePaidBy20250731
      | _, none => .missing .valueExclVat
    else .pass
  | _ => .pass

def dwellingChecks (s : DwellingSale) : List (Check HousingBar) :=
  [ checkAtMost s.usableAreaCentiSqm maxUsableAreaCentiSqm .usableArea .areaOver120Sqm,
    checkAtMost s.valueExclVatBani maxValueBani .valueExclVat .valueOver600kLei,
    habitableCheck s.habitableAtDelivery ]

/-- Art. 291(2)(m) pct. 3 of 2025-01-01: one 9% dwelling per individual "începând cu data de 1 ianuarie 2024". -/
def h1IndividualChecks (s : DwellingSale) : List (Check HousingBar) :=
  dwellingChecks s ++ [registerCheck s.reducedRateDwellingDays (ymd 2024 1 1)]

/-- Legea 141/2025 Art. III(1)-(2) and Legea 161/2026 Art. I(1)-(2) and II(1)-(2), whose conditions are worded alike:
    no other reduced-rate dwelling "începând cu 1 ianuarie 2023", and an advance contract by 1 August 2025. -/
def transitionalIndividualChecks (s : DwellingSale) : List (Check HousingBar) :=
  dwellingChecks s ++
    [registerCheck s.reducedRateDwellingDays (ymd 2023 1 1), advanceContractCheck s.advanceContractDay,
      advanceShareCheck s]

/-- Legea 141/2025 Art. III(4), Legea 161/2026 Art. I(4) and II(4): only the advance contract by 1 August 2025. -/
def transitionalMunicipalityChecks (s : DwellingSale) : List (Check HousingBar) :=
  [advanceContractCheck s.advanceContractDay]

/-- The rate for a dwelling delivered on `s.deliveryDay`:
    - 2025-01-01 to 2025-07-31: 9% under Art. 291(2)(m) pct. 3 (individuals) or pct. 4 (municipalities), else 19%.
    - 2025-08-01 to 2026-07-31: 9% under Legea 141/2025 Art. III(1)-(2) or (4), else 21%.
    - 2026-08-01 to 2026-08-06: 21% for every buyer; Legea 161/2026 Art. II refunds the difference afterwards.
    - 2026-08-07 to 2026-09-30: 9% under Legea 161/2026 Art. I(1)-(2) or (4), else 21%.
    - from 2026-10-01: 21%.
    Social-policy buildings of Art. 291(2)(l) (homes for the elderly and for children) are outside this function. -/
def housingRate (s : DwellingSale) : Gate HousingRate :=
  let d := s.deliveryDay
  let std := roStandardRateOn d
  let reducedOr (basis : HousingBasis) (checks : List (Check HousingBar)) : Gate HousingRate :=
    decideChecks checks ⟨pct 9, basis, []⟩ (fun bars => ⟨std, .standardRate, bars⟩)
  if d < scopeStart then .outOfScope scopeStart
  else if d < law141InForce then
    match s.buyer with
    | .individual => reducedOr .art291_2_m_pt3_2025 (h1IndividualChecks s)
    | .municipalitySubsidisedRent => .value ⟨pct 9, .art291_2_m_pt4_2025, []⟩
    | .otherEntity => .value ⟨std, .standardRate, [.buyerNotCovered]⟩
  else if d < law141HousingEnd then
    match s.buyer with
    | .individual => reducedOr .law141_artIII_1 (transitionalIndividualChecks s)
    | .municipalitySubsidisedRent => reducedOr .law141_artIII_4 (transitionalMunicipalityChecks s)
    | .otherEntity => .value ⟨std, .standardRate, [.buyerNotCovered]⟩
  else if d < law161InForce then .value ⟨std, .standardRate, [.gapBeforeLaw161]⟩
  else if d < law161HousingEnd then
    match s.buyer with
    | .individual => reducedOr .law161_artI_1 (transitionalIndividualChecks s)
    | .municipalitySubsidisedRent => reducedOr .law161_artI_4 (transitionalMunicipalityChecks s)
    | .otherEntity => .value ⟨std, .standardRate, [.buyerNotCovered]⟩
  else .value ⟨std, .standardRate, [.transitionEnded]⟩

/-! ## 4c. Legea 161/2026 Art. II: refund for dwellings charged at 21% from 1 August 2026 to entry into force -/

/-- A refund request. `rateChargedBp` is the rate on the delivery invoice. `firstQualifyingInGap` is Art. II(3): among
    several qualifying dwellings bought in the window, only the one whose chargeable event came first is refunded. -/
structure GapRefundClaim where
  sale : DwellingSale
  rateChargedBp : Option Bp
  firstQualifyingInGap : Option Bool
  claimDay : Day
deriving DecidableEq, Repr

inductive RefundBar where
  | outsideGapWindow (deliveryDay : Day)
  | rateNotStandard (charged : Bp)
  | notFirstQualifyingDwelling
  | buyerExcluded
  | claimBefore20261001 (claimDay : Day)
  | housing (bar : HousingBar)
deriving DecidableEq, Repr

inductive RefundStatus where
  /-- Standard rate minus 9% of the value excluding VAT, in exact bani. -/
  | refundable (amountExactBani : Rat)
  | barred (bars : List RefundBar)
deriving DecidableEq, Repr

/-- Days the chargeable event may fall on: from 2026-08-01 up to, not including, the entry into force of Legea 161/2026.
    From that day Art. I charges 9% directly. -/
def gapWindow : Window := ⟨ymd 2026 8 1, some law161InForce⟩

/-- 21% minus 9%. -/
def refundRate : Rate := ⟨pct 21 - pct 9, 10000, by decide⟩

def gapRefund (c : GapRefundClaim) : Gate RefundStatus :=
  let s := c.sale
  let common : List (Check RefundBar) :=
    [ if gapWindow.contains s.deliveryDay then .pass else .fail (.outsideGapWindow s.deliveryDay),
      match c.rateChargedBp with
      | none => .missing .rateCharged
      | some r => if r = pct 21 then .pass else .fail (.rateNotStandard r),
      if law161RefundClaimsFrom ≤ c.claimDay then .pass else .fail (.claimBefore20261001 c.claimDay),
      match s.valueExclVatBani with
      | none => .missing .valueExclVat
      | some _ => .pass ]
  let byBuyer : List (Check RefundBar) :=
    match s.buyer with
    | .individual =>
      (transitionalIndividualChecks s).map (Check.mapBar .housing) ++
        [ match c.firstQualifyingInGap with
          | none => .missing .firstQualifyingInGap
          | some true => .pass
          | some false => .fail .notFirstQualifyingDwelling ]
    | .municipalitySubsidisedRent => (transitionalMunicipalityChecks s).map (Check.mapBar .housing)
    | .otherEntity => [.fail .buyerExcluded]
  decideChecks (common ++ byBuyer) (.refundable (refundRate.exactBani (s.valueExclVatBani.getD 0))) .barred

/-! ## 5. Kernel-checked sanity theorems -/

/-! ### Rate floors -/

theorem ro_2025_h1_complies : roSchedulePrior.complies = true := by decide +kernel
theorem ro_code_from_aug_2025_complies : roScheduleCodeFromLaw141.complies = true := by decide +kernel
/-- 21% with 11% and the transitional 9% still uses only two reduced rates. -/
theorem ro_with_housing_transition_complies : roScheduleWithHousingTransition.complies = true := by decide +kernel
/-- Keeping 5% next to 11% and the 9% housing rate would have been a third reduced rate. -/
theorem three_reduced_rates_breach :
    (RateSchedule.mk (pct 21) [pct 11, pct 9, pct 5]).breaches = [.moreThanTwoReducedRates 3] := by decide +kernel
/-- The same reduced rate used for many supplies counts once. -/
theorem repeated_reduced_rate_counts_once : (RateSchedule.mk (pct 21) [pct 11, pct 11, pct 9]).complies = true := by
  decide +kernel
theorem standard_floor_boundary :
    (RateSchedule.mk (pct 15) []).complies = true ∧
    (RateSchedule.mk 1499 []).breaches = [.standardBelow15 1499] := by decide +kernel
theorem reduced_floor_boundary :
    (RateSchedule.mk (pct 19) [pct 5]).complies = true ∧
    (RateSchedule.mk (pct 19) [499]).breaches = [.reducedBelow5 499] := by decide +kernel

/-- Every Romanian schedule from 2025-01-01 meets Arts. 97 and 98(1). -/
theorem ro_schedule_always_complies (d : Day) :
    ∀ s, roScheduleOn d = .value s → s.complies = true := by
  intro s h
  unfold roScheduleOn at h
  split at h
  · cases h
  · split at h
    · cases h; decide +kernel
    · split at h
      · cases h; decide +kernel
      · split at h
        · cases h; decide +kernel
        · split at h
          · cases h; decide +kernel
          · cases h; decide +kernel

theorem schedule_boundaries :
    roScheduleOn (ymd 2024 12 31) = .outOfScope scopeStart ∧
    roScheduleOn (ymd 2025 7 31) = .value roSchedulePrior ∧
    roScheduleOn (ymd 2025 8 1) = .value roScheduleWithHousingTransition ∧
    roScheduleOn (ymd 2026 7 31) = .value roScheduleWithHousingTransition ∧
    roScheduleOn (ymd 2026 8 1) = .value roScheduleCodeFromLaw141 ∧
    roScheduleOn (ymd 2026 8 6) = .value roScheduleCodeFromLaw141 ∧
    roScheduleOn (ymd 2026 8 7) = .value roScheduleWithHousingTransition ∧
    roScheduleOn (ymd 2026 9 30) = .value roScheduleWithHousingTransition ∧
    roScheduleOn (ymd 2026 10 1) = .value roScheduleCodeFromLaw141 := by decide +kernel

/-! ### Domestic SME cap -/

/-- EUR 85,000 at 4.6480 is 395,080 lei. -/
theorem directive_cap_at_recorded_ecb_rate : directiveDomesticCapBani ecbRon20180118Recorded = 39508000 := by
  decide +kernel

/-- From 2025-09-01: 395,000 lei is within the cap, with 80 lei headroom. -/
theorem cap_395k_complies_with_80_lei_headroom :
    domesticCapCompliance (ymd 2025 9 1) (some ecbRon20180118Recorded) =
      .value ⟨39500000, 39508000, true, 8000⟩ := by decide +kernel

/-- On 2025-08-31: 300,000 lei, with 95,080 lei headroom. -/
theorem cap_300k_on_aug_31 :
    domesticCapCompliance (ymd 2025 8 31) (some ecbRon20180118Recorded) =
      .value ⟨30000000, 39508000, true, 9508000⟩ := by decide +kernel

/-- A cap 1 leu above the converted amount would breach Art. 284(1). -/
theorem cap_one_leu_over_breaches : decide (39508100 ≤ directiveDomesticCapBani ecbRon20180118Recorded) = false := by
  decide +kernel

/-- At a rate of 4.6470, 395,000 lei would exceed EUR 85,000 by 5 lei: the verdict depends on the ECB figure. -/
theorem cap_compliance_turns_on_ecb_figure :
    domesticCapCompliance (ymd 2026 1 1) (some ⟨46470, by decide⟩) = .value ⟨39500000, 39499500, false, -500⟩ := by
  decide +kernel

theorem cap_without_ecb_rate_is_missing :
    domesticCapCompliance (ymd 2026 1 1) none = .missing [.ecbRate20180118] := by decide +kernel

theorem cap_day_boundary : roDomesticCapBani (ymd 2025 8 31) = 30000000 ∧ roDomesticCapBani (ymd 2025 9 1) = 39500000 := by
  decide +kernel

/-! ### Cross-border SME (Art. 310^2) -/

def sampleCrossBorder (day : Day) (ex : ExStatus) : CrossBorderSmallEnterpriseClaim :=
  { evaluationDay := day
    establishment := .otherMemberState
    unionTurnoverPriorYearEurCents := some 8000000
    unionTurnoverCurrentYearEurCents := some 9000000
    roSuppliesPriorYearBani := some 25000000
    roSuppliesCurrentYearBani := some 39500000
    exIdentifier := ex }

theorem cross_border_eligible_on_sep_1 :
    crossBorderSmallEnterprise (sampleCrossBorder (ymd 2025 9 1) (.communicated (ymd 2025 8 20))) = .value .eligible := by
  decide +kernel

/-- 395,000 lei of supplies in Romania exceeds the 300,000 lei cap in force on 2025-08-31. -/
theorem cross_border_ro_cap_before_og22 :
    crossBorderSmallEnterprise (sampleCrossBorder (ymd 2025 8 31) (.communicated (ymd 2025 8 20))) =
      .value (.ineligible [.roSuppliesOverCap .current 30000000]) := by decide +kernel

theorem cross_border_unknown_ex_is_missing :
    crossBorderSmallEnterprise (sampleCrossBorder (ymd 2026 3 1) .unknown) = .missing [.exIdentifier] := by decide +kernel

theorem cross_border_ex_not_communicated :
    crossBorderSmallEnterprise (sampleCrossBorder (ymd 2026 3 1) .notCommunicated) = .value (.ineligible [.exNotCommunicated]) := by
  decide +kernel

/-- Art. 310^2(2)(a): the scheme applies from the day the EX number is communicated, not before. -/
theorem cross_border_ex_communicated_later :
    crossBorderSmallEnterprise (sampleCrossBorder (ymd 2026 3 1) (.communicated (ymd 2026 3 2))) =
      .value (.ineligible [.exCommunicatedLater (ymd 2026 3 2)]) := by decide +kernel

/-- Exactly EUR 100,000 does not exceed the cap; one cent more does, and that decides the case even with the EX number unknown. -/
theorem cross_border_union_cap_boundary :
    crossBorderSmallEnterprise { sampleCrossBorder (ymd 2026 3 1) (.communicated (ymd 2026 1 5)) with
      unionTurnoverPriorYearEurCents := some 10000000 } = .value .eligible ∧
    crossBorderSmallEnterprise { sampleCrossBorder (ymd 2026 3 1) .unknown with
      unionTurnoverPriorYearEurCents := some 10000001 } =
      .value (.ineligible [.unionTurnoverOver100k .prior]) := by decide +kernel

/-- Before 2025 every bar is reported: the scheme had not started, and the 300,000 lei cap was exceeded. -/
theorem cross_border_before_2025 :
    crossBorderSmallEnterprise (sampleCrossBorder (ymd 2024 12 31) (.communicated (ymd 2024 12 1))) =
      .value (.ineligible [.beforeScheme, .roSuppliesOverCap .current 30000000]) := by decide +kernel

theorem cross_border_needs_other_member_state :
    crossBorderSmallEnterprise { sampleCrossBorder (ymd 2026 3 1) (.communicated (ymd 2026 1 5)) with establishment := .romania } =
      .value (.ineligible [.notEstablishedInOtherMemberState .romania]) := by decide +kernel

/-! ### Rate classes and chargeability across 1 August 2025 -/

theorem class_rates_across_aug_1_2025 :
    classRateOn .standard (ymd 2025 7 31) = .value (pct 19) ∧ classRateOn .standard (ymd 2025 8 1) = .value (pct 21) ∧
    classRateOn .reducedNineKept (ymd 2025 7 31) = .value (pct 9) ∧
    classRateOn .reducedNineKept (ymd 2025 8 1) = .value (pct 11) ∧
    classRateOn .reducedFiveRaised (ymd 2025 7 31) = .value (pct 5) ∧
    classRateOn .reducedFiveRaised (ymd 2025 8 1) = .value (pct 11) ∧
    classRateOn .reducedNineDropped (ymd 2025 7 31) = .value (pct 9) ∧
    classRateOn .reducedNineDropped (ymd 2025 8 1) = .value (pct 21) := by decide +kernel

/-- Invoice on 2025-07-20, delivery on 2025-08-05: 19% charged on the invoice, 21% after regularisation. -/
theorem invoice_before_rate_change_regularised :
    chargedRates .standard (ymd 2025 8 5) (.invoiceBeforeDelivery (ymd 2025 7 20)) = .value ⟨pct 19, pct 21⟩ := by
  decide +kernel

/-- Advance on 2025-07-10 for books delivered 2025-08-02: 5% on the advance, 11% after regularisation. -/
theorem advance_before_rate_change_regularised :
    chargedRates .reducedFiveRaised (ymd 2025 8 2) (.advanceBeforeDelivery (ymd 2025 7 10)) = .value ⟨pct 5, pct 11⟩ := by
  decide +kernel

/-- An invoice issued after delivery changes nothing: the delivery day governs both rates. -/
theorem invoice_after_delivery_is_ordinary :
    chargedRates .standard (ymd 2025 7 31) (.invoiceBeforeDelivery (ymd 2025 8 3)) = .value ⟨pct 19, pct 19⟩ := by
  decide +kernel

theorem cash_accounting_tracks :
    chargedRates .reducedNineKept (ymd 2025 8 1) (.cashAccounting none) = .value ⟨pct 11, pct 11⟩ ∧
    chargedRates .reducedNineKept (ymd 2025 8 1) (.cashAccounting (some (ymd 2025 7 31))) = .value ⟨pct 9, pct 11⟩ := by
  decide +kernel

/-! ### Housing rate -/

/-- An individual buyer who meets every condition, with an advance contract on `advance`. -/
def qualifyingDwelling (delivery : Day) (advance : Option Day) : DwellingSale :=
  { buyer := .individual
    deliveryDay := delivery
    usableAreaCentiSqm := some 9500
    valueExclVatBani := some 50000000
    habitableAtDelivery := some true
    reducedRateDwellingDays := some []
    advanceContractDay := some advance
    advancePaidBy20250731Bani := none }

theorem housing_2025_h1 :
    housingRate (qualifyingDwelling (ymd 2025 7 31) none) = .value ⟨pct 9, .art291_2_m_pt3_2025, []⟩ ∧
    housingRate { qualifyingDwelling (ymd 2025 7 31) none with usableAreaCentiSqm := some 12001 } =
      .value ⟨pct 19, .standardRate, [.areaOver120Sqm]⟩ ∧
    housingRate { qualifyingDwelling (ymd 2025 7 31) none with usableAreaCentiSqm := some 12000 } =
      .value ⟨pct 9, .art291_2_m_pt3_2025, []⟩ := by decide +kernel

theorem housing_aug_1_2025 :
    housingRate (qualifyingDwelling (ymd 2025 8 1) (some (ymd 2025 6 1))) = .value ⟨pct 9, .law141_artIII_1, []⟩ ∧
    housingRate (qualifyingDwelling (ymd 2025 8 1) none) = .value ⟨pct 21, .standardRate, [.noAdvanceContract]⟩ := by
  decide +kernel

theorem housing_advance_contract_day_boundaries :
    housingRate (qualifyingDwelling (ymd 2025 9 1) (some (ymd 2025 8 1))) = .disputed .advanceContractOn20250801 ∧
    housingRate (qualifyingDwelling (ymd 2025 9 1) (some (ymd 2025 8 2))) =
      .value ⟨pct 21, .standardRate, [.advanceContractAfter20250801 (ymd 2025 8 2)]⟩ := by decide +kernel

/-- A contract of 15 July 2025 needs 20% paid by 31 July 2025: 100,000 lei on 500,000 lei passes, 99,999 lei fails. -/
theorem housing_july_contract_needs_20_pct :
    housingRate { qualifyingDwelling (ymd 2025 10 1) (some (ymd 2025 7 15)) with
      advancePaidBy20250731Bani := some 10000000 } = .value ⟨pct 9, .law141_artIII_1, []⟩ ∧
    housingRate { qualifyingDwelling (ymd 2025 10 1) (some (ymd 2025 7 15)) with
      advancePaidBy20250731Bani := some 9999900 } = .value ⟨pct 21, .standardRate, [.advanceUnder20Pct]⟩ ∧
    housingRate (qualifyingDwelling (ymd 2025 10 1) (some (ymd 2025 7 15))) = .missing [.advancePaidBy20250731] ∧
    housingRate (qualifyingDwelling (ymd 2025 10 1) (some (ymd 2025 7 2))) = .value ⟨pct 9, .law141_artIII_1, []⟩ := by
  decide +kernel

/-- A 5% dwelling bought on 2023-06-01 does not block the 2025 9% rate, whose register look-back starts in 2024,
    but blocks Legea 141/2025 Art. III, whose look-back starts on 1 January 2023. -/
theorem housing_register_lookback_differs :
    housingRate { qualifyingDwelling (ymd 2025 7 1) none with reducedRateDwellingDays := some [ymd 2023 6 1] } =
      .value ⟨pct 9, .art291_2_m_pt3_2025, []⟩ ∧
    housingRate { qualifyingDwelling (ymd 2025 8 1) (some (ymd 2025 6 1)) with
      reducedRateDwellingDays := some [ymd 2023 6 1] } =
      .value ⟨pct 21, .standardRate, [.priorReducedRateDwelling (ymd 2023 6 1)]⟩ := by decide +kernel

theorem housing_unknown_facts_block :
    housingRate { qualifyingDwelling (ymd 2025 8 1) (some (ymd 2025 6 1)) with
      reducedRateDwellingDays := none, habitableAtDelivery := none } =
      .missing [.habitableAtDelivery, .reducedRateRegister] := by decide +kernel

theorem housing_2026_windows :
    housingRate (qualifyingDwelling (ymd 2026 7 31) (some (ymd 2025 6 1))) = .value ⟨pct 9, .law141_artIII_1, []⟩ ∧
    housingRate (qualifyingDwelling (ymd 2026 8 1) (some (ymd 2025 6 1))) =
      .value ⟨pct 21, .standardRate, [.gapBeforeLaw161]⟩ ∧
    housingRate (qualifyingDwelling (ymd 2026 8 6) (some (ymd 2025 6 1))) =
      .value ⟨pct 21, .standardRate, [.gapBeforeLaw161]⟩ ∧
    housingRate (qualifyingDwelling (ymd 2026 8 7) (some (ymd 2025 6 1))) = .value ⟨pct 9, .law161_artI_1, []⟩ ∧
    housingRate (qualifyingDwelling (ymd 2026 9 30) (some (ymd 2025 6 1))) = .value ⟨pct 9, .law161_artI_1, []⟩ ∧
    housingRate (qualifyingDwelling (ymd 2026 10 1) (some (ymd 2025 6 1))) =
      .value ⟨pct 21, .standardRate, [.transitionEnded]⟩ := by decide +kernel

theorem housing_other_buyers :
    housingRate { qualifyingDwelling (ymd 2025 3 1) none with buyer := .municipalitySubsidisedRent } =
      .value ⟨pct 9, .art291_2_m_pt4_2025, []⟩ ∧
    housingRate { qualifyingDwelling (ymd 2025 9 1) none with buyer := .municipalitySubsidisedRent } =
      .value ⟨pct 21, .standardRate, [.noAdvanceContract]⟩ ∧
    housingRate { qualifyingDwelling (ymd 2026 9 1) (some (ymd 2025 5 1)) with buyer := .municipalitySubsidisedRent } =
      .value ⟨pct 9, .law161_artI_4, []⟩ ∧
    housingRate { qualifyingDwelling (ymd 2025 3 1) none with buyer := .otherEntity } =
      .value ⟨pct 19, .standardRate, [.buyerNotCovered]⟩ := by decide +kernel

/-! ### Legea 161/2026 Art. II refund -/

def sampleRefund (delivery claim : Day) : GapRefundClaim :=
  { sale := qualifyingDwelling delivery (some (ymd 2025 6 1))
    rateChargedBp := some (pct 21)
    firstQualifyingInGap := some true
    claimDay := claim }

/-- 12% of 500,000 lei is 60,000 lei. -/
theorem refund_amount_on_500k :
    gapRefund (sampleRefund (ymd 2026 8 3) (ymd 2026 10 1)) = .value (.refundable 6000000) := by decide +kernel

theorem refund_window_boundaries :
    gapRefund (sampleRefund (ymd 2026 8 1) (ymd 2026 10 1)) = .value (.refundable 6000000) ∧
    gapRefund (sampleRefund (ymd 2026 8 6) (ymd 2026 10 1)) = .value (.refundable 6000000) ∧
    gapRefund (sampleRefund (ymd 2026 7 31) (ymd 2026 10 1)) =
      .value (.barred [.outsideGapWindow (ymd 2026 7 31)]) ∧
    gapRefund (sampleRefund (ymd 2026 8 7) (ymd 2026 10 1)) =
      .value (.barred [.outsideGapWindow (ymd 2026 8 7)]) := by decide +kernel

theorem refund_claim_day :
    gapRefund (sampleRefund (ymd 2026 8 3) (ymd 2026 9 30)) =
      .value (.barred [.claimBefore20261001 (ymd 2026 9 30)]) := by decide +kernel

theorem refund_requires_standard_rate_and_first_dwelling :
    gapRefund { sampleRefund (ymd 2026 8 3) (ymd 2026 10 1) with rateChargedBp := some (pct 9) } =
      .value (.barred [.rateNotStandard (pct 9)]) ∧
    gapRefund { sampleRefund (ymd 2026 8 3) (ymd 2026 10 1) with rateChargedBp := none } = .missing [.rateCharged] ∧
    gapRefund { sampleRefund (ymd 2026 8 3) (ymd 2026 10 1) with firstQualifyingInGap := some false } =
      .value (.barred [.notFirstQualifyingDwelling]) ∧
    gapRefund { sampleRefund (ymd 2026 8 3) (ymd 2026 10 1) with firstQualifyingInGap := none } =
      .missing [.firstQualifyingInGap] := by decide +kernel

theorem refund_dwelling_evidence_gates :
    gapRefund { sampleRefund (ymd 2026 8 3) (ymd 2026 10 1) with
      sale := { qualifyingDwelling (ymd 2026 8 3) (some (ymd 2025 6 1)) with reducedRateDwellingDays := none } } =
      .missing [.reducedRateRegister] ∧
    gapRefund { sampleRefund (ymd 2026 8 3) (ymd 2026 10 1) with
      sale := { qualifyingDwelling (ymd 2026 8 3) (some (ymd 2025 6 1)) with valueExclVatBani := some 60000100 } } =
      .value (.barred [.housing .valueOver600kLei]) ∧
    gapRefund { sampleRefund (ymd 2026 8 3) (ymd 2026 10 1) with
      sale := qualifyingDwelling (ymd 2026 8 3) (some (ymd 2025 8 1)) } = .disputed .advanceContractOn20250801 := by
  decide +kernel

/-- Companies are excluded. Municipalities have their own path under Art. II(4), which needs only the advance contract
    and has no one-dwelling limit. -/
theorem refund_buyer_kinds :
    gapRefund { sampleRefund (ymd 2026 8 3) (ymd 2026 10 1) with
      sale := { qualifyingDwelling (ymd 2026 8 3) (some (ymd 2025 6 1)) with buyer := .otherEntity } } =
      .value (.barred [.buyerExcluded]) ∧
    gapRefund { sampleRefund (ymd 2026 8 3) (ymd 2026 10 1) with
      sale := { qualifyingDwelling (ymd 2026 8 3) (some (ymd 2025 6 1)) with
        buyer := .municipalitySubsidisedRent, valueExclVatBani := some 200000000, usableAreaCentiSqm := some 90000 },
      firstQualifyingInGap := some false } = .value (.refundable 24000000) ∧
    gapRefund { sampleRefund (ymd 2026 8 3) (ymd 2026 10 1) with
      sale := { qualifyingDwelling (ymd 2026 8 3) none with buyer := .municipalitySubsidisedRent } } =
      .value (.barred [.housing .noAdvanceContract]) := by decide +kernel

end RoFiscal.CrossCheck.VatDirectiveBridge_SpecB
