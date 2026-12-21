-- ABOUTME: Verified formalization of Fiscal Code Title VII Arts. 310, 310^1 and 310^2 (domestic SME VAT exemption 395,000 lei, outbound EU SME scheme 100,000 EUR EX code, and inbound EU SME exemption in Romania).
-- ABOUTME: Pins all 41 active T08 corpus leaves from the 10 Dec 2026 snapshot, integrates 2025-2032 working-day and CPF Arts. 75/155(2) deadlines, and proves statutory invariants in Lean 4's kernel.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T08
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Vat

namespace RoFiscal.Articles.Art310_310s2_SmallEnterprise

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (isNonWorkingDay evalNextWorkingDayVerdict evalPrevWorkingDayVerdict roHolidaysFullSpan)

/-! ## 1. Corpus Source Pins (10 Dec 2026 Snapshot — All 41 Active Leaves of Arts. 310, 310^1, 310^2) -/

private def art310_310s2SourcePins : List Cite := [
  { art := 31000, para := 100,  textSha := 0xea0f452de862220278f3a1d8a66116c6a52ce0b6c6322e8dcf87ad4d9929268d }, -- 310(1)
  { art := 31000, para := 200,  textSha := 0x50b90728ceb0f54a0ef19420ffd17f7c823746654db3765ae91535ac085e4040 }, -- 310(2)
  { art := 31000, para := 300,  textSha := 0x66293f7e7dce3c2c88f500cc9a73d083d04ceab25b14198428120851f6f374a8 }, -- 310(3)
  { art := 31000, para := 400,  textSha := 0x8fc07a63778f622b483d94f5f399bb7a230ea6bad9fec537cf4c622d6d583271 }, -- 310(4)
  { art := 31000, para := 500,  textSha := 0x2eeb5b29ae1b6a5846739a88f9867ea8aea71f2ea7a07535124a05dc02522d3f }, -- 310(5)
  { art := 31000, para := 600,  textSha := 0x3655f47270f4786d25d63c60740b9f684aee89f11a2ca3ede7ae41e7bd851df9 }, -- 310(6)
  { art := 31000, para := 601,  textSha := 0x197972377d4bf3c8de5fa36b22776e0b384cbe0b5ae577a778232747a55dceee }, -- 310(6^1)
  { art := 31000, para := 602,  textSha := 0xe75d3cd7c49c0a8b59b21a8cdd438dab971de47ce7bdd555e02afa5440d2ea6f }, -- 310(6^2)
  { art := 31000, para := 603,  textSha := 0x253b1cd0e203bac32c1f6f3d086ca610c70f8e931267067886b3cfe41134d45b }, -- 310(6^3)
  { art := 31000, para := 700,  textSha := 0x79954e10e707e3efaeefebe425c330794f516961d5aca027a887e2510ddb123c }, -- 310(7)
  { art := 31000, para := 800,  textSha := 0x225816f1b91679050cd576ef10960c2669342687187f02e7e400183664a93a41 }, -- 310(8)
  { art := 31000, para := 900,  textSha := 0x0f096e4ae01be0357468edbe743852f66757c79705d8e04f5af51dffda2501ad }, -- 310(9)
  { art := 31000, para := 1000, textSha := 0xb0b463131955cf0887bfe46faa837a20f55c2d5324382e6ab545f6872ec52d34 }, -- 310(10)
  { art := 31000, para := 1100, textSha := 0x9d2c16072bc1416c33d358dd2251bdf96c9b474fcf4434900d0b9c53176aaac7 }, -- 310(11)
  { art := 31001, para := 100,  textSha := 0xa53849828e4720c4bcd322f46119482def5bc7ef7e8ab29793a76de19431bdc7 }, -- 310^1(1)
  { art := 31001, para := 200,  textSha := 0xe18f3df47c1c818d3770f683eb4fc659cefea4b13f990af36e8ecf8308f8d586 }, -- 310^1(2)
  { art := 31001, para := 300,  textSha := 0x7c94f31b665ece872d2e26440f1e7edf3a5bfb60ca5d2a906bd5ccae0cc5c255 }, -- 310^1(3)
  { art := 31001, para := 400,  textSha := 0x72bfd1e8cc1aaafb182dfb0620e40efde0f95aad1b4d35455591354d87bee96c }, -- 310^1(4)
  { art := 31001, para := 500,  textSha := 0x6eb5c75bb9aff37402a5e101886a5a37572e2209bad5efadbe932263768cd2f8 }, -- 310^1(5)
  { art := 31001, para := 600,  textSha := 0x33a1562364cb93dbd3728e0858f448a7490b73f866d9cced9c4ca9f77606db28 }, -- 310^1(6)
  { art := 31001, para := 700,  textSha := 0xf2b28bac2c1d362a17fe252e6ddc9365783e9142a1d4c9dc817ada4196d0e552 }, -- 310^1(7)
  { art := 31001, para := 800,  textSha := 0x344381fcade1838320d2fd05344561a59026c2863434538d26e9543ee2f7044f }, -- 310^1(8)
  { art := 31001, para := 900,  textSha := 0x5160a4e20156e196a5296f951e65a3b33d6527f1975ce023535984024a7e4f92 }, -- 310^1(9)
  { art := 31001, para := 1000, textSha := 0x8078669cb67ff7cb75c3b9340b95216f5fe47444ac18459ed9f7b5f6090720e9 }, -- 310^1(10)
  { art := 31001, para := 1100, textSha := 0x9b4ab7e098728d2648866525ff07f0c4e9f42f83d35e4fb16502eb43f7693115 }, -- 310^1(11)
  { art := 31001, para := 1200, textSha := 0xb490b7f2ff8e1a197e2f03408706d62fa1de2ec894c9d71e68a755238b0f6f2f }, -- 310^1(12)
  { art := 31001, para := 1300, textSha := 0x2339b8a0abb437024d9d56c1613877efef2ddb113ac4f792f66692bd3312baad }, -- 310^1(13)
  { art := 31001, para := 1400, textSha := 0x0b40ae6423bc23f862a67180dac4e0f3360c3310421e998e9f0213408a7a2621 }, -- 310^1(14)
  { art := 31001, para := 1500, textSha := 0x04bff06cb06e69ecf7a11219106f988b243ec49f5b5b533463e0a9933163f497 }, -- 310^1(15)
  { art := 31001, para := 1600, textSha := 0xda4a007a9047d6695db6a76a19e49ac192338e9d259a4644b9ea3d83663904cf }, -- 310^1(16)
  { art := 31001, para := 1700, textSha := 0xee91cd0b41274186f9265f9c208bfb238db9f29e08d49b10e2cb36c191cc15f7 }, -- 310^1(17)
  { art := 31001, para := 1800, textSha := 0xb1132df2bbd234505a0f93d122d53925c7d482ca97347420f5b0166ddaabfad0 }, -- 310^1(18)
  { art := 31001, para := 1900, textSha := 0xccf09ab5688caaaea0506f3cf1ba42205794b07c44b79c566a066dd55838c042 }, -- 310^1(19)
  { art := 31002, para := 100,  textSha := 0x3b258b5dd5030876445a14a203080fc2308b877338f08bd994bc4bd885ff34bd }, -- 310^2(1)
  { art := 31002, para := 200,  textSha := 0xee94045b4640440493bba943565bd4ffd33631fac8f15d131f09f892312af76a }, -- 310^2(2)
  { art := 31002, para := 300,  textSha := 0xedbc16de16f79f51177ace3ff48a1b5813974e8a1f52e2b48946ca5e450a4bcb }, -- 310^2(3)
  { art := 31002, para := 400,  textSha := 0x90c6568aa06149d465521fb7e6d85b969d3172b4bf02c357fd4faa6171691a77 }, -- 310^2(4)
  { art := 31002, para := 500,  textSha := 0xe059237e24abf98f2bb572788d2e459d86d6c2cd03f448bd6d6a1944c1e018eb }, -- 310^2(5)
  { art := 31002, para := 600,  textSha := 0x85401d3d3dd22e86e84bfa58c49d320b8dd47aa3dcd3b1c7e088cadfb22712df }, -- 310^2(6)
  { art := 31002, para := 700,  textSha := 0x28902311220e73924d2361fedc2cf6c326f000667f256b27bbe40e58346755a1 }, -- 310^2(7)
  { art := 31002, para := 800,  textSha := 0xccf09ab5688caaaea0506f3cf1ba42205794b07c44b79c566a066dd55838c042 }  -- 310^2(8)
]

private def pinMatchesT08 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T08.tree.find c.art with
  | none => false
  | some a =>
      match a.paras.find c.para with
      | none => false
      | some p => p.textSha == c.textSha

theorem art310_310s2_source_pins_verified :
    art310_310s2SourcePins.all pinMatchesT08 = true := by
  decide +kernel

/-! ## 2. Statutory Constants & Calendar / Working-Day Helpers -/

/-- Domestic SME VAT exemption annual turnover ceiling: `395,000 lei` (`39,500,000 bani`, `Art. 310(1)`). -/
def domesticSmallEnterpriseCeilingArt310Bani : Int := 39500000

/-- EU cross-border SME annual Union-wide turnover ceiling: `100,000 EUR` (`Art. 310^1(1)(a)`, `Art. 310^2(1)(a)`). -/
def euSmallEnterpriseCeilingArt310s1Eur : Rat := 100000

/-- Effective date of EU SME Directive (EU) 2020/285 (`2025-01-01`), earliest date another Member State
    could communicate a Romanian-valid EX code covered by `OG 22/2025 Art. III(6)`. -/
def euSmallEnterpriseDirectiveEffectiveDay : Day := ymd 2025 1 1

/-- Start of August 2025 (`2025-08-01`), start of the `OG 22/2025 Art. III(1)` transitional window
    for dual-threshold (`300,000` / `395,000 lei`) crossings due by `10 September 2025`. -/
def og22_2025StartDay : Day := ymd 2025 8 1

/-- Transitional registration date (`2025-09-10`) under `OG 22/2025 Art. III(1)` for businesses exceeding
    both `300,000 lei` and `395,000 lei` during August 2025. -/
def og22AugustDualCrossingRegDay : Day := ymd 2025 9 10

/-- Pre-OG 22/2025 domestic SME ceiling (`300,000 lei` = `30,000,000 bani`), relevant to 2024 turnover
    under `OG 22/2025 Art. III(2)`. -/
def legacySmallEnterpriseCeiling300kBani : Int := 30000000

/-- Effective date of OG 22/2025 (`2025-09-01`), introducing the `395,000 lei` ceiling, crossing-day effective
    registration (`Art. 310(6)–(6^2)`), and EU cross-border SME schemes (`Arts. 310^1` and `310^2`). -/
def og22EffectiveDay : Day := ymd 2025 9 1

/-- First day the stored text of `Art. 310` governs. An earlier day is before coverage. -/
def firstCoveredDay : Day := RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.earliest.first

/-- Why a day before `OG nr. 22/2025` took effect has no answer in this module: before coverage when the
    corpus holds no text for the day, and otherwise the text in force until then with the transitional
    rules of `OG nr. 22/2025` art. III, which this module does not model. -/
def beforeOg22Blocker (d : Day) : Blocker :=
  if d < firstCoveredDay then .beforeCoverage firstCoveredDay
  else .missing [.historicalText 310 1, .transitionalAct 222025]

/-- The ceilings this module names are the scheduled ceilings on every day from `2025-09-01`:
    `395,000 lei` of `Art. 310(1)` and `100,000 euro` of `Art. 310^1(1)(a)`. -/
theorem small_enterprise_ceilings_are_the_scheduled_ceilings (d : Day) (hInForce : og22EffectiveDay ≤ d) :
    (RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.eval d).map (fun (bani : Nat) => (bani : Int)) =
      .value domesticSmallEnterpriseCeilingArt310Bani ∧
    (RoFiscal.Parameters.Vat.euSmallEnterpriseTurnoverCeiling.eval d).map (fun (eur : Nat) => (eur : Rat)) =
      .value euSmallEnterpriseCeilingArt310s1Eur := by
  have h1 : ymd 2025 9 1 ≤ d := hInForce
  have h2 : ¬ d < ymd 2025 9 1 := Int.not_lt.mpr h1
  have h3 : ¬ d < ymd 2025 1 1 := Int.not_lt.mpr (Int.le_trans (by decide +kernel) h1)
  unfold Schedule.eval Schedule.on Schedule.stepOn
  simp [RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling,
    RoFiscal.Parameters.Vat.euSmallEnterpriseTurnoverCeiling, domesticSmallEnterpriseCeilingArt310Bani,
    euSmallEnterpriseCeilingArt310s1Eur, Verdict.map, h1, h2, h3]

/-- The ceiling of the text in force before `OG nr. 22/2025` is the scheduled ceiling on every covered day
    before `2025-09-01`: `300,000 lei`. -/
theorem legacy_small_enterprise_ceiling_is_the_scheduled_ceiling (d : Day)
    (hCovered : firstCoveredDay ≤ d) (hBefore : d < og22EffectiveDay) :
    (RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.eval d).map (fun (bani : Nat) => (bani : Int)) =
      .value legacySmallEnterpriseCeiling300kBani := by
  have h1 : ¬ d < ymd 2025 1 1 := Int.not_lt.mpr hCovered
  have h2 : d < ymd 2025 9 1 := hBefore
  have h3 : ¬ ymd 2025 9 1 ≤ d := Int.not_le.mpr h2
  unfold Schedule.eval Schedule.on Schedule.stepOn
  simp [RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling, legacySmallEnterpriseCeiling300kBani, Verdict.map,
    h1, h3]

private def nextMonthYM (y : Int) (m : Nat) : Int × Nat :=
  if m == 12 then (y + 1, 1) else (y, m + 1)

private def lastDayOfMonth (y : Int) (m : Nat) : Day :=
  ymd y m (daysInMonth y m)

private def quarterOfMonth (m : Nat) : Nat :=
  if m ≤ 3 then 1 else if m ≤ 6 then 2 else if m ≤ 9 then 3 else 4

private def isLastMonthOfQuarter (m : Nat) : Bool :=
  m == 3 || m == 6 || m == 9 || m == 12

private def quarterBoundsDay (y : Int) (q : Nat) : Day × Day :=
  match q with
  | 1 => (ymd y 1 1, ymd y 3 31)
  | 2 => (ymd y 4 1, ymd y 6 30)
  | 3 => (ymd y 7 1, ymd y 9 30)
  | _ => (ymd y 10 1, ymd y 12 31)

/-- Voluntary cessation effective date under BOTH `Art. 310^1(8)` and `Art. 310^2(3)(c)`:
    - 1st day of the next calendar quarter if notice received in months 1 or 2 of a quarter;
    - 1st day of the 2nd month of the next calendar quarter if received in the last month (Mar/Jun/Sep/Dec). -/
def crossBorderSmallEnterpriseVoluntaryCessationDay (noticeYear : Int) (noticeMonth : Nat) : Day :=
  let q := quarterOfMonth noticeMonth
  let (nextQYear, nextQFirstMonth) : Int × Nat :=
    if q == 4 then (noticeYear + 1, 1) else (noticeYear, q * 3 + 1)
  if isLastMonthOfQuarter noticeMonth then
    ymd nextQYear (nextQFirstMonth + 1) 1
  else
    ymd nextQYear nextQFirstMonth 1

/-- Quarterly report strict calendar due date (`Art. 310^1(13)`): last calendar day of the month
    following the reporting quarter, EVEN IF it is a non-working day! -/
def quarterlyReportStrictDueDay (year : Int) (quarter : Nat) : Day :=
  match quarter with
  | 1 => ymd year 4 30
  | 2 => ymd year 7 31
  | 3 => ymd year 10 31
  | _ => ymd (year + 1) 1 31

/-- Advances `startDay` by exactly `n` Romanian working days strictly within `roHolidaysFullSpan`
    (`2025-01-01` .. `2032-12-31`). Blocks cleanly outside calendar bounds. -/
private def addWorkingDaysLoop (cur : Day) (remaining : Nat) (fuel : Nat) : Verdict Day :=
  let calStart := ymd 2025 1 1
  let calEnd := ymd 2032 12 31
  if cur < calStart || calEnd < cur then
    .blocked (.outOfScope 310199)
  else match remaining with
  | 0 => .value cur
  | r + 1 =>
      match fuel with
      | 0 => .blocked (.outOfScope 310199)
      | f + 1 =>
          let nxt := cur + 1
          if nxt < calStart || calEnd < nxt then
            .blocked (.outOfScope 310199)
          else if isNonWorkingDay nxt roHolidaysFullSpan then
            addWorkingDaysLoop nxt (r + 1) f
          else
            addWorkingDaysLoop nxt r f

def addWorkingDaysVerdict (startDay : Day) (workingDays : Nat) : Verdict Day :=
  addWorkingDaysLoop startDay workingDays (workingDays * 4 + 30)

private def dec25ToDec21? (d : Day) : Option Day :=
  if d == ymd 2025 12 25 then some (ymd 2025 12 21)
  else if d == ymd 2026 12 25 then some (ymd 2026 12 21)
  else if d == ymd 2027 12 25 then some (ymd 2027 12 21)
  else if d == ymd 2028 12 25 then some (ymd 2028 12 21)
  else if d == ymd 2029 12 25 then some (ymd 2029 12 21)
  else if d == ymd 2030 12 25 then some (ymd 2030 12 21)
  else if d == ymd 2031 12 25 then some (ymd 2031 12 21)
  else if d == ymd 2032 12 25 then some (ymd 2032 12 21)
  else none

private def centralDueDay (stat : Day) : Verdict Day :=
  match dec25ToDec21? stat with
  | some dec21 => evalPrevWorkingDayVerdict dec21
  | none => evalNextWorkingDayVerdict stat

private def intMax0 (x : Int) : Int :=
  if x < 0 then 0 else x

/-! ## 3. Rule 1 — Domestic SME Exemption Eligibility, Reference Turnover & Art. 310(10) Restrictions
    (`Art. 310(1), (2), (3)-(5), (10)`, `HG pct. 83`) -/

structure Art310DomesticTurnoverResult where
  taxpayerEligibleForDomesticSmallEnterpriseArt310_1 : Bool
  queriedTransactionExemptUnderSmallEnterprise : Bool
  newVehicleIcCarveOutAppliesArt310_1 : Bool
  referenceTurnoverArt310_2Bani : Int
  excludedFixedAndIntangibleBani : Int
  excludedAncillaryArt292Bani : Int
  excludedForeignPlaceBani : Int
  exceeds395kCeiling : Bool
  startupEstimateFailsStrictArt310_4Below395k : Option Bool
  remainingHeadroomBani : Int
  inputVatDeductionPermittedArt310_10a : Option Bool
  showingVatOnInvoicesPermittedArt310_10b : Option Bool
deriving DecidableEq, Repr

/-- **Rule 1 (`Art. 310(1), (2), (3)-(5), (10)`, `HG pct. 83`, post-OG 22/2025 regime from `2025-09-01`)**:
    Computes domestic SME reference turnover strictly from Romanian-place operations (excluding fixed
    tangible assets, intangible transfers, foreign-place supplies, and ancillary `Art. 292(2)(a),(b),(e),(f)`
    exempt operations; `HG pct. 83(3)` pre-invoices and advances must already be included in the supplied
    turnover components). Separates the `Art. 310(4)` opening commencement estimate (`< 395,000 lei` strictly)
    from actual realized turnover (`≤ 395,000 lei` inclusive under `Art. 310(1), (5), (6)`), separates general
    taxpayer SME eligibility from the transaction-level carve-out for exempt IC supplies of new means of
    transport (`Art. 294(2)(b)`), blocks contradictory exclusive-`Art. 292` inputs alongside positive
    taxable/deductible-exempt turnover, and limits `Art. 310(10)` strictly to the prohibitions it establishes
    (`some false` when domestic SME applies; `none` whenever domestic SME does not apply, never granting
    unsupported affirmative deduction or VAT-display rights). -/
private def art310NegStartup (estOpt : Option Int) : Bool :=
  match estOpt with
  | some e => decide (e < 0)
  | none => false

private def art310StartupEstCheck
    (isNew estRo opts actualExceeds : Bool)
    (estOpt : Option Int) : Verdict (Option Bool) :=
  if !isNew then .value none
  else match estOpt with
  | some est => .value (some (decide (est ≥ domesticSmallEnterpriseCeilingArt310Bani)))
  | none =>
      if estRo && !opts && !actualExceeds then
        .blocked (.missing [.inputFact "declared_startup_estimate_art310_4_lei" []])
      else .value none

def evalArt310DomesticSmallEnterpriseExemptionAndTurnover
    (establishedInRomania : Bool)
    (isNewlyEstablishedInYear : Bool)
    (declaredStartupEstimateArt310_4Bani : Option Int := none)
    (optsForNormalRegimeArt310_3 : Bool)
    (exclusivelyExemptArt292WithoutDeduction : Bool)
    (queriedTxnIsNewVehicleIcSupplyArt294_2b : Bool)
    (roTaxableOrWouldBeTaxableNetBani : Int)
    (roExemptWithDeductionNetBani : Int)
    (roExemptArt292_2abefNonAncillaryBani : Int)
    (roExemptArt292_2abefAncillaryBani : Int)
    (tangibleFixedAssetDisposalsBani : Int)
    (intangibleAssetTransfersBani : Int)
    (foreignPlaceSuppliesBani : Int) : Verdict Art310DomesticTurnoverResult :=
  if art310NegStartup declaredStartupEstimateArt310_4Bani ||
     roTaxableOrWouldBeTaxableNetBani < 0 || roExemptWithDeductionNetBani < 0 ||
     roExemptArt292_2abefNonAncillaryBani < 0 || roExemptArt292_2abefAncillaryBani < 0 ||
     tangibleFixedAssetDisposalsBani < 0 || intangibleAssetTransfersBani < 0 ||
     foreignPlaceSuppliesBani < 0 then
    .blocked (.conflict 310101 310101)
  else if exclusivelyExemptArt292WithoutDeduction &&
          (roTaxableOrWouldBeTaxableNetBani > 0 || roExemptWithDeductionNetBani > 0) then
    .blocked (.conflict 310105 310105)
  else
    let refTurnover : Int :=
      roTaxableOrWouldBeTaxableNetBani +
      roExemptWithDeductionNetBani +
      roExemptArt292_2abefNonAncillaryBani
    let exclFixedIntang : Int := tangibleFixedAssetDisposalsBani + intangibleAssetTransfersBani
    -- Art. 310(1), (5), (6): actual realized turnover crosses ONLY when strictly above 395,000 lei.
    let actualExceeds : Bool :=
      if exclusivelyExemptArt292WithoutDeduction then false
      else decide (refTurnover > domesticSmallEnterpriseCeilingArt310Bani)
    -- Art. 310(4): newly established business must declare opening estimate STRICTLY below 395,000 lei
    -- (applies even when exclusively Art. 292 exempt so long as opening estimate can change SME eligibility).
    Core.Verdict.bind (art310StartupEstCheck isNewlyEstablishedInYear establishedInRomania optsForNormalRegimeArt310_3
             actualExceeds declaredStartupEstimateArt310_4Bani) fun startupFailsOpt =>
      let startupDisqual : Bool := startupFailsOpt == some true
      let taxpayerElig : Bool :=
        establishedInRomania && !optsForNormalRegimeArt310_3 && !actualExceeds && !startupDisqual
      -- Art. 310(1): IC supply of new means of transport (Art. 294(2)(b)) is excluded at the transaction level
      -- WITHOUT disqualifying the taxpayer from SME exemption on other Art. 268(1) domestic operations!
      let newVehCarveOut : Bool := taxpayerElig && queriedTxnIsNewVehicleIcSupplyArt294_2b
      let txnExempt : Bool := taxpayerElig && !queriedTxnIsNewVehicleIcSupplyArt294_2b
      let headroom : Int := intMax0 (domesticSmallEnterpriseCeilingArt310Bani - refTurnover)
      -- Art. 310(10)(a)-(b): strictly establishes prohibitions when domestic SME applies (`some false`);
      -- outside domestic SME, affirmative deduction/invoicing rights require independent Arts. 297-301 / 294 / 316 evidence (`none`).
      let art310_10Permitted : Option Bool :=
        if taxpayerElig then some false else none
      .value {
        taxpayerEligibleForDomesticSmallEnterpriseArt310_1 := taxpayerElig
        queriedTransactionExemptUnderSmallEnterprise := txnExempt
        newVehicleIcCarveOutAppliesArt310_1 := newVehCarveOut
        referenceTurnoverArt310_2Bani := refTurnover
        excludedFixedAndIntangibleBani := exclFixedIntang
        excludedAncillaryArt292Bani := roExemptArt292_2abefAncillaryBani
        excludedForeignPlaceBani := foreignPlaceSuppliesBani
        exceeds395kCeiling := actualExceeds
        startupEstimateFailsStrictArt310_4Below395k := startupFailsOpt
        remainingHeadroomBani := headroom
        inputVatDeductionPermittedArt310_10a := art310_10Permitted
        showingVatOnInvoicesPermittedArt310_10b := art310_10Permitted
      }

/-! ## 4. Rule 2 — Domestic SME Late Registration, Deregistration to SME, Simultaneous Art. 317 & Re-entry
    (`Art. 310(6^1), (6^2), (6^3), (7), (8), (9)`) -/

inductive Art310FiscalPeriod where
  | monthly
  | quarterly
  | semiAnnual
  | annual
deriving DecidableEq, Repr

/-- Incorporation & prior VAT registration cohort for Sep–Dec 2025 deregistrations under `OG 22/2025 Art. III(2)–(3)`. -/
inductive Art310Og22TransitionalCohort where
  | incorporatedBefore2025RegBySep1For300kArtIII_2
  | incorporatedIn2025RegBySep1For300kArtIII_3
  | otherRegistrationNotArtIII_2_3
deriving DecidableEq, Repr

inductive Art310LifecycleScenario where
  | lateRegistrationRegularizationArt310_6s1_to_6s3
      (detectedByTaxAuthorityArt310_6s1 : Bool)
      (alreadyRegisteredLateUnderArt316 : Bool)
      (crossingDay : Day)
      (outputVatShouldHaveCollectedBani : Int)
      (deductibleVatAllowedBani : Int)
      (crossedLegacy300kCeilingInAugust2025NotBeforeArtIII_1 : Option Bool := none)
  | deregistrationToSmallEnterpriseArt310_7_and_9
      (priorYearTurnoverExclVatBani : Int)
      (currentYearTurnoverToRequestBani : Int)
      (fiscalPeriod : Art310FiscalPeriod)
      (requestYear : Int)
      (requestMonth : Nat)
      (requestDay : Nat)
      (anafDecisionCommunicationYear : Option Int)
      (anafDecisionCommunicationMonth : Option Nat)
      (anafDecisionCommunicationDay : Option Nat)
      (obligatedOrOptingForArt317 : Option Bool)
      (og22Transitional2025Cohort : Option Art310Og22TransitionalCohort := none)
  | reentryAfterSmallEnterpriseDeregistrationArt310_8
      (reCrossingDay : Day)
      (turnoverInYearBani : Int)
      (crossedLegacy300kCeilingInAugust2025NotBeforeArtIII_1 : Option Bool := none)
deriving DecidableEq, Repr

inductive Art310LifecycleAction where
  | exOfficioRegistrationFromCrossingDayArt310_6s1a
  | exOfficioDateAmendmentToCrossingDayArt310_6s1a
  | taxpayerMustRequestRegFromCrossingDayArt310_6s2a
  | taxpayerMustRequestDateAmendmentArt310_6s2a
  | exOfficioRegistrationOg22ArtIII_1Sep10
  | exOfficioDateAmendmentOg22ArtIII_1Sep10
  | taxpayerMustRequestRegOg22ArtIII_1Sep10
  | taxpayerMustRequestDateAmendmentOg22ArtIII_1Sep10
  | deregistrationRequestEligibleArt310_7
  | deregistrationIneligibleCeilingExceeded
  | deregistrationRejectedOutsideFilingWindow1To10
  | reentryRegistrationAndPositiveAdjustmentsArt310_8
  | reentryRegistrationOg22ArtIII_1Sep10
  | reentryNotTriggeredWithinCeiling
deriving DecidableEq, Repr

inductive Art310ReturnReportingPlacement where
  | taxAuthorityAssessmentDecisionArt310_6s1
  | firstReturnAfterRegOrAmendmentOrSubsequentArt310_6s3
  | finalVatReturnD300WithAllAdjustmentsArt310_7
  | firstReturnAfterReregistrationOrSubsequentArt310_8
  | notApplicable
deriving DecidableEq, Repr

structure Art310LifecycleResult where
  action : Art310LifecycleAction
  effectiveRegistrationOrCancellationDay : Option Day
  anafDecisionStatutoryDeadlineDay : Option Day
  anafDecisionEffectiveDeadlineDay : Option Day
  finalD300StatutoryDeadlineDay : Option Day
  finalD300EffectiveDeadlineDay : Option Day
  vatPayableRegularizationBani : Option Int
  negativeVatRegularizationBani : Option Int
  returnReportingPlacement : Art310ReturnReportingPlacement
  retainsFullArt316RightsUntilCommunication : Option Bool
  simultaneousArt317ApplicationRequired : Option Bool
  art317EffectiveDay : Option Day
deriving DecidableEq, Repr

private def isMonthFollowingFiscalPeriod (month : Nat) (period : Art310FiscalPeriod) : Bool :=
  match period with
  | .monthly => 1 ≤ month && month ≤ 12
  | .quarterly => month == 1 || month == 4 || month == 7 || month == 10
  | .semiAnnual => month == 1 || month == 7
  | .annual => month == 1

/-- **Rule 2 (`Art. 310(6^1), (6^2), (6^3), (7), (8), (9)`, post-OG 22/2025 from `2025-09-01`)**:
    Evaluates authority-detected vs self-detected late SME registration & retro-date amendment (`6^1`/`6^2`)
    with `6^3` return placement, deregistration to SME (`7`) with 1–10 filing window (rolled forward under
    `CPF Art. 75` when the 10th is non-working) across all `Art. 322` fiscal periods, ANAF month-end decision
    deadline, cancellation on communication date, interim Art. 316 rights/obligations, final D300 due 25th of
    month following communication (with `CPF Arts. 75 & 155(2)`), simultaneous `Art. 317` registration (`9`),
    and post-deregistration ceiling re-crossing & adjustment reporting (`8`). -/
def evalArt310LateRegistrationDeregistrationAndReentry (sc : Art310LifecycleScenario) :
    Verdict Art310LifecycleResult :=
  match sc with
  | .lateRegistrationRegularizationArt310_6s1_to_6s3 byAuth alreadyReg crossDay outVat dedVat augDualOpt =>
      if crossDay < og22_2025StartDay then .blocked (beforeOg22Blocker crossDay)
      else if outVat < 0 || dedVat < 0 then .blocked (.conflict 310102 310102)
      else
        -- OG 22/2025 Art. III(1) & (5): August 2025 395k crossings take effect on 10 September 2025 ONLY if
        -- the legacy 300k threshold was ALSO crossed in August 2025 (not on or before 31 July 2025, which falls
        -- under pre-OG 22/2025 law per Art. III(5)). From 1 September 2025 ordinary crossing-day registration applies.
        let regWindowV : Verdict (Bool × Day) :=
          if crossDay < og22EffectiveDay then
            match augDualOpt with
            | none => .blocked (.missing [.inputFact "sc_late_registration_regularization_art310_6s1_to_6s3_crossed_legacy300k_ceiling_in_august2025_not_before_art_iii_1" []])
            | some false => .blocked (beforeOg22Blocker crossDay)
            | some true => .value (true, og22AugustDualCrossingRegDay)
          else
            .value (false, crossDay)
        Core.Verdict.bind regWindowV fun (isAugArtIII1, effRegDay) =>
          let payable : Int := intMax0 (outVat - dedVat)
          let negative : Int := intMax0 (dedVat - outVat)
          let act : Art310LifecycleAction :=
            if isAugArtIII1 then
              if byAuth then
                if alreadyReg then .exOfficioDateAmendmentOg22ArtIII_1Sep10
                else .exOfficioRegistrationOg22ArtIII_1Sep10
              else
                if alreadyReg then .taxpayerMustRequestDateAmendmentOg22ArtIII_1Sep10
                else .taxpayerMustRequestRegOg22ArtIII_1Sep10
            else
              if byAuth then
                if alreadyReg then .exOfficioDateAmendmentToCrossingDayArt310_6s1a
                else .exOfficioRegistrationFromCrossingDayArt310_6s1a
              else
                if alreadyReg then .taxpayerMustRequestDateAmendmentArt310_6s2a
                else .taxpayerMustRequestRegFromCrossingDayArt310_6s2a
          let placement : Art310ReturnReportingPlacement :=
            if byAuth then .taxAuthorityAssessmentDecisionArt310_6s1
            else .firstReturnAfterRegOrAmendmentOrSubsequentArt310_6s3
          .value {
            action := act
            effectiveRegistrationOrCancellationDay := some effRegDay
            anafDecisionStatutoryDeadlineDay := none
            anafDecisionEffectiveDeadlineDay := none
            finalD300StatutoryDeadlineDay := none
            finalD300EffectiveDeadlineDay := none
            vatPayableRegularizationBani := some payable
            negativeVatRegularizationBani := some negative
            returnReportingPlacement := placement
            retainsFullArt316RightsUntilCommunication := none
            simultaneousArt317ApplicationRequired := none
            art317EffectiveDay := none
          }
  | .deregistrationToSmallEnterpriseArt310_7_and_9 priorBani curBani period reqY reqM reqD commYOpt commMOpt commDOpt art317Opt cohortOpt =>
      if !validDate reqY reqM reqD then
        .blocked (.conflict 310103 310103)
      else
        let reqDay := ymd reqY reqM reqD
        if reqDay < og22EffectiveDay then
          .blocked (beforeOg22Blocker reqDay)
        else if priorBani < 0 || curBani < 0 then
          .blocked (.conflict 310103 310103)
        else if reqY == 2025 && cohortOpt == some .incorporatedIn2025RegBySep1For300kArtIII_3 && priorBani > 0 then -- statutory-date: OG nr. 22/2025 Art. III(3)
          -- A business incorporated in 2025 cannot have positive 2024 turnover.
          .blocked (.conflict 310103 310103)
        else
          -- OG 22/2025 Art. III(2): for Sep-Dec 2025 requests where 2024 turnover is in (300,000, 395,000],
          -- incorporation cohort & prior registration reason are decisive (Art. III(2) requires 2024 <= 300,000).
          let ceilCheckV : Verdict Bool :=
            if priorBani > domesticSmallEnterpriseCeilingArt310Bani || curBani > domesticSmallEnterpriseCeilingArt310Bani then
              .value true
            else if reqY == 2025 && priorBani > legacySmallEnterpriseCeiling300kBani then -- statutory-date: OG nr. 22/2025 Art. III(2)
              match cohortOpt with
              | none => .blocked (.missing [.inputFact "sc_deregistration_to_small_enterprise_art310_7_and_9_og22_transitional2025_cohort" []])
              | some .incorporatedBefore2025RegBySep1For300kArtIII_2 => .value true
              | some .incorporatedIn2025RegBySep1For300kArtIII_3 => .blocked (.conflict 310103 310103)
              | some .otherRegistrationNotArtIII_2_3 => .value false
            else
              .value false
          Core.Verdict.bind ceilCheckV fun ceilExceeded =>
            if ceilExceeded then
              .value {
                action := .deregistrationIneligibleCeilingExceeded
                effectiveRegistrationOrCancellationDay := none
                anafDecisionStatutoryDeadlineDay := none
                anafDecisionEffectiveDeadlineDay := none
                finalD300StatutoryDeadlineDay := none
                finalD300EffectiveDeadlineDay := none
                vatPayableRegularizationBani := none
                negativeVatRegularizationBani := none
                returnReportingPlacement := .notApplicable
                retainsFullArt316RightsUntilCommunication := some true
                simultaneousArt317ApplicationRequired := none
                art317EffectiveDay := none
              }
            else
              -- CPF Art. 75: roll the 10th of the month forward when it falls on a weekend or Romanian public holiday!
              Core.Verdict.bind (evalNextWorkingDayVerdict (ymd reqY reqM 10)) fun windowCloseEff =>
                if !(isMonthFollowingFiscalPeriod reqM period && ymd reqY reqM 1 ≤ reqDay && reqDay ≤ windowCloseEff) then
                  .value {
                    action := .deregistrationRejectedOutsideFilingWindow1To10
                    effectiveRegistrationOrCancellationDay := none
                    anafDecisionStatutoryDeadlineDay := none
                    anafDecisionEffectiveDeadlineDay := none
                    finalD300StatutoryDeadlineDay := none
                    finalD300EffectiveDeadlineDay := none
                    vatPayableRegularizationBani := none
                    negativeVatRegularizationBani := none
                    returnReportingPlacement := .notApplicable
                    retainsFullArt316RightsUntilCommunication := some true
                    simultaneousArt317ApplicationRequired := none
                    art317EffectiveDay := none
                  }
                else
                  match art317Opt with
                  | none => .blocked (.missing [.inputFact "sc_deregistration_to_small_enterprise_art310_7_and_9_obligated_or_opting_for_art317" []])
                  | some needs317 =>
                      let decStat := lastDayOfMonth reqY reqM
                      Core.Verdict.bind (evalNextWorkingDayVerdict decStat) fun decEff =>
                        match commYOpt, commMOpt, commDOpt with
                        | none, none, none =>
                            .value {
                              action := .deregistrationRequestEligibleArt310_7
                              effectiveRegistrationOrCancellationDay := none
                              anafDecisionStatutoryDeadlineDay := some decStat
                              anafDecisionEffectiveDeadlineDay := some decEff
                              finalD300StatutoryDeadlineDay := none
                              finalD300EffectiveDeadlineDay := none
                              vatPayableRegularizationBani := none
                              negativeVatRegularizationBani := none
                              returnReportingPlacement := .finalVatReturnD300WithAllAdjustmentsArt310_7
                              retainsFullArt316RightsUntilCommunication := some true
                              simultaneousArt317ApplicationRequired := some needs317
                              art317EffectiveDay := none
                            }
                        | some cy, some cm, some cd =>
                            if !validDate cy cm cd then .blocked (.conflict 310103 310103)
                            else
                              let commDay := ymd cy cm cd
                              if commDay < reqDay then .blocked (.conflict 310103 310103)
                              else
                                let (fy, fm) := nextMonthYM cy cm
                                let d300Stat := ymd fy fm 25
                                Core.Verdict.bind (centralDueDay d300Stat) fun d300Eff =>
                                  .value {
                                    action := .deregistrationRequestEligibleArt310_7
                                    effectiveRegistrationOrCancellationDay := some commDay
                                    anafDecisionStatutoryDeadlineDay := some decStat
                                    anafDecisionEffectiveDeadlineDay := some decEff
                                    finalD300StatutoryDeadlineDay := some d300Stat
                                    finalD300EffectiveDeadlineDay := some d300Eff
                                    vatPayableRegularizationBani := none
                                    negativeVatRegularizationBani := none
                                    returnReportingPlacement := .finalVatReturnD300WithAllAdjustmentsArt310_7
                                    retainsFullArt316RightsUntilCommunication := some true
                                    simultaneousArt317ApplicationRequired := some needs317
                                    art317EffectiveDay := if needs317 then some commDay else none
                                  }
                        | _, _, _ => .blocked (.conflict 310103 310103)
  | .reentryAfterSmallEnterpriseDeregistrationArt310_8 crossDay turnBani augDualOpt =>
      if crossDay < og22_2025StartDay then .blocked (beforeOg22Blocker crossDay)
      else if turnBani < 0 then .blocked (.conflict 310104 310104)
      else
        let isAug2025 : Bool := decide (crossDay < og22EffectiveDay)
        if isAug2025 && augDualOpt == some false then
          -- Crossed 300,000 lei on or before 31 July 2025: governed by pre-OG 22/2025 law (Art. III(5)).
          .blocked (beforeOg22Blocker crossDay)
        else if turnBani ≤ domesticSmallEnterpriseCeilingArt310Bani then
          if isAug2025 && turnBani > legacySmallEnterpriseCeiling300kBani && augDualOpt.isNone then
            .blocked (.missing [.inputFact "sc_reentry_after_small_enterprise_deregistration_art310_8_crossed_legacy300k_ceiling_in_august2025_not_before_art_iii_1" []])
          else
            .value {
              action := .reentryNotTriggeredWithinCeiling
              effectiveRegistrationOrCancellationDay := none
              anafDecisionStatutoryDeadlineDay := none
              anafDecisionEffectiveDeadlineDay := none
              finalD300StatutoryDeadlineDay := none
              finalD300EffectiveDeadlineDay := none
              vatPayableRegularizationBani := none
              negativeVatRegularizationBani := none
              returnReportingPlacement := .notApplicable
              retainsFullArt316RightsUntilCommunication := none
              simultaneousArt317ApplicationRequired := none
              art317EffectiveDay := none
            }
        else if isAug2025 && augDualOpt.isNone then
          .blocked (.missing [.inputFact "sc_reentry_after_small_enterprise_deregistration_art310_8_crossed_legacy300k_ceiling_in_august2025_not_before_art_iii_1" []])
        else
          let (act, effRegDay) : Art310LifecycleAction × Day :=
            if isAug2025 then (.reentryRegistrationOg22ArtIII_1Sep10, og22AugustDualCrossingRegDay)
            else (.reentryRegistrationAndPositiveAdjustmentsArt310_8, crossDay)
          .value {
            action := act
            effectiveRegistrationOrCancellationDay := some effRegDay
            anafDecisionStatutoryDeadlineDay := none
            anafDecisionEffectiveDeadlineDay := none
            finalD300StatutoryDeadlineDay := none
            finalD300EffectiveDeadlineDay := none
            vatPayableRegularizationBani := none
            negativeVatRegularizationBani := none
            returnReportingPlacement := .firstReturnAfterReregistrationOrSubsequentArt310_8
            retainsFullArt316RightsUntilCommunication := none
            simultaneousArt317ApplicationRequired := none
            art317EffectiveDay := none
          }

/-! ## 5. Rule 3 — Outbound EU Cross-Border SME Scheme (`Art. 310^1(2), (3), (5)-(13), (15)-(17)`) -/

inductive Art310_1ExCodeBaseKind where
  | existingRomanianVatCodePlusEx
  | romanianFiscalIdCodePlusEx
deriving DecidableEq, Repr

inductive Art310_1DeactivationTrigger where
  | eu100kTurnoverExceededArt310_1_17a
  | destinationMsIneligibleOrCeasedArt310_1_17b
  | voluntaryWithdrawalByTaxpayerArt310_1_17c
  | activityCessationArt310_1_17d
deriving DecidableEq, Repr

inductive Art310_1NotificationKind where
  | initialPriorNotificationArt310_1_10a
  | updateForAdditionalMsArt310_1_10b
deriving DecidableEq, Repr

inductive Art310_1Scenario where
  | euTurnoverAndPriorNotificationArt310_1_2_to_7_9_15
      (establishedInRomania : Bool)
      (hasExistingRoArt316VatCode : Bool)
      (roDomesticTurnoverLei : Rat)
      (otherMsTaxableAndExempt5abcdEur : Rat)
      (otherMsRealEstateFinInsNonAncillaryEur : Rat)
      (otherMsRealEstateFinInsAncillaryEur : Rat)
      (fixedAndIntangibleDisposalsEur : Rat)
      (ecbJan1OrNextPubRonPerEur : Option Rat)
      (priorYearEuTurnoverEur : Rat)
      (withinDestinationMsNationalCeilingsArt310_1_1b : Option Bool)
      (destinationMsRequiresTwoPriorYearsArt288a : Option Bool)
      (twoYearsPriorTurnoverDisclosed : Option Bool)
      (destinationMsUsesSectoralCeilingsArt310_1_7 : Option Bool)
      (sectoralBreakdownDisclosed : Option Bool)
      (isUpdateAddingNewMsArt310_1_9 : Bool)
      (priorQuarterlyReportsCoverHistoricalData : Bool)
      (exCodeIncludedInUpdate : Option Bool)
      (mandatoryIdentificationFieldsComplete : Option Bool)
      (perMemberStatePriorAndPreNotifTurnoverDisclosedArt310_1_3cd : Option Bool := none)
      (uncoveredCurrentPeriodPerMsTurnoverToUpdateDisclosedOpanaf2509Pt22 : Option Bool := none)
  | exCodeCommencementAndExtensionArt310_1_10_to_12
      (isUpdateForAdditionalMsArt310_1_10b : Bool)
      (notificationReceiptDay : Day)
      (destinationMsRequestedFraudCheckExtension : Bool)
      (exCodeCommunicatedOrConfirmedDay : Option Day)
  | quarterlyReportArt310_1_13_15
      (reportingYear : Int)
      (reportingQuarter : Nat)
      (roQuarterTurnoverLei : Rat)
      (otherMsQuarterTurnoverEur : Rat)
      (ecbJan1OrNextPubRonPerEur : Option Rat)
      (hasSectoralCeilingsInReportedMs : Bool)
      (sectoralBreakdownIncluded : Option Bool)
      (exCodeIncludedOnReport : Option Bool)
      (perMemberStateWithZerosDisclosedArt310_1_13 : Option Bool := none)
      (eu100kBreachCrossingDayIfExceededArt310_1_16 : Option Day := none)
  | updateCessationBreachAndDeactivationArt310_1_8_16_17
      (trigger : Art310_1DeactivationTrigger)
      (eventOrNoticeYear : Int)
      (eventOrNoticeMonth : Nat)
      (eventOrNoticeDay : Nat)
      (continuesExemptInOtherMemberStates : Bool)
      (quarterToBreachTurnoverIncluded : Option Bool)
deriving DecidableEq, Repr

inductive Art310_1Status where
  | priorNotificationValidAssignExCode
  | priorNotificationUpdateValidConfirmExistingExCode
  | notificationIncompleteMissingRequiredDisclosures
  | ineligibleNotEstablishedOrEu100kExceeded
  | ineligibleDestinationMsNationalCeilingExceededArt310_1_1b
  | exCodeCommencementConfirmed
  | exCodePendingStandard35WorkingDays
  | exCodeDeadlineExtendedForFraudChecksArt310_1_12
  | quarterlyReportValidStrictCalendarDeadline
  | quarterlyReportIncompleteMissingDisclosures
  | quarterlyReportSignalsEu100kBreachFinalReportArt310_1_16
  | immediateDeactivationRemoveExSuffixArt310_1_17
  | voluntaryWithdrawalRemoveExImmediatelyQuarterlyCessationArt310_1_8_17c
  | retainExCodeAndAdaptMsInfoArt310_1_17
  | euBreachRequires15WorkingDayNoticeAndQuarterReport
  | euBreachNoticeIncompleteMissingQuarterToBreachReportArt310_1_16
  | reportedAnnualEu100kBreachArt310_1_16
deriving DecidableEq, Repr

structure Art310_1Result where
  decision : Art310_1Status
  annualEuTurnoverCurrentYearEur : Option Rat
  excludedEuTurnoverEur : Option Rat
  quarterTotalEuTurnoverEur : Option Rat
  exCodeFormat : Option Art310_1ExCodeBaseKind
  commencementBasisArt310_1_10 : Option Art310_1NotificationKind
  waivesDuplicateHistoricalDisclosureArt310_1_9 : Bool
  zeroValueReportingRequiredWhenNoSupplies : Bool
  exemptionCommencementDay : Option Day
  standard35WorkingDayDeadline : Option Day
  deadlineExtendedForFraudChecksArt310_1_12 : Bool
  quarterlyReportStrictDueDay : Option Day
  voluntaryCessationEffectiveDay : Option Day
  euBreach15WorkingDayDeadline : Option Day
  removesExSuffixImmediately : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- **Rule 3 (`Art. 310^1(1)-(3), (5)-(13), (15)-(17)`, post-OG 22/2025 from `2025-09-01`)**:
    Covers outbound EU SME annual Union-wide turnover (`310^1(2),(5)`) with auditable excluded amounts,
    cumulative `Art. 310^1(1)(b)` destination-MS national ceiling gate, ECB 1 Jan / next-publication-day
    EUR conversion (`(15)`), prior notification & 2-year / sectoral-ceiling / update-waiver checks
    (`(3),(6),(7),(9)`), EX code commencement (`(10)(a)` initial vs `(10)(b)` update confirmation) &
    anti-fraud extension beyond 35 working days (`(10)-(12)`), strict calendar quarterly reporting with
    zero reporting (`(13)`), voluntary cessation with last-month-of-quarter shift (`(8)`, removing the EX
    suffix immediately upon all-state withdrawal per `OPANAF 2509/2025 pt. 29` while retaining EX when
    remaining in other Member States), 15-working-day EU 100k breach notice + quarter-to-date
    turnover completeness (`(16)`), and immediate EX suffix removal vs MS-list adaptation (`(17)`). -/
def evalArt310s1OutboundEuSmallEnterpriseScheme (sc : Art310_1Scenario) : Verdict Art310_1Result :=
  match sc with
  | .euTurnoverAndPriorNotificationArt310_1_2_to_7_9_15 estRo hasArt316Vat roLei other5abcd otherNonAnc otherAnc fixedIntang ecbOpt priorEu withinDestCeilOpt twoYrReqOpt twoYrDiscOpt sectReqOpt sectDiscOpt isUpdate priorQOk exIncOpt idCompOpt perMsDiscOpt uncoveredCurOpt =>
      let badEcb : Bool :=
        match ecbOpt with
        | some r => decide (r ≤ 0)
        | none => false
      if roLei < 0 || other5abcd < 0 || otherNonAnc < 0 || otherAnc < 0 || fixedIntang < 0 || priorEu < 0 then
        .blocked (.conflict 310110 310110)
      else if badEcb then
        .blocked (.conflict 310111 310111)
      else
        let exclEuEur : Rat := otherAnc + fixedIntang
        let otherEuEur : Rat := other5abcd + otherNonAnc
        let curEuOpt : Option Rat :=
          if roLei == 0 then some otherEuEur
          else ecbOpt.map (fun rate => roLei / rate + otherEuEur)
        -- F4/F7 (Annual101): any positive FX rate makes `roLei / rate > 0`, so `otherEuEur >= 100k && roLei > 0`
        -- already guarantees exceeding 100,000 EUR before demanding ECB FX rate!
        let guaranteedCurOver100k : Bool :=
          otherEuEur > euSmallEnterpriseCeilingArt310s1Eur ||
          (otherEuEur == euSmallEnterpriseCeilingArt310s1Eur && roLei > 0)
        if !estRo || priorEu > euSmallEnterpriseCeilingArt310s1Eur || guaranteedCurOver100k then
          .value {
            decision := .ineligibleNotEstablishedOrEu100kExceeded
            annualEuTurnoverCurrentYearEur := curEuOpt
            excludedEuTurnoverEur := some exclEuEur
            quarterTotalEuTurnoverEur := none
            exCodeFormat := none
            commencementBasisArt310_1_10 := none
            waivesDuplicateHistoricalDisclosureArt310_1_9 := false
            zeroValueReportingRequiredWhenNoSupplies := false
            exemptionCommencementDay := none
            standard35WorkingDayDeadline := none
            deadlineExtendedForFraudChecksArt310_1_12 := false
            quarterlyReportStrictDueDay := none
            voluntaryCessationEffectiveDay := none
            euBreach15WorkingDayDeadline := none
            removesExSuffixImmediately := false
            missingFacts := []
          }
        else if withinDestCeilOpt == some false then
          .value {
            decision := .ineligibleDestinationMsNationalCeilingExceededArt310_1_1b
            annualEuTurnoverCurrentYearEur := curEuOpt
            excludedEuTurnoverEur := some exclEuEur
            quarterTotalEuTurnoverEur := none
            exCodeFormat := none
            commencementBasisArt310_1_10 := none
            waivesDuplicateHistoricalDisclosureArt310_1_9 := false
            zeroValueReportingRequiredWhenNoSupplies := false
            exemptionCommencementDay := none
            standard35WorkingDayDeadline := none
            deadlineExtendedForFraudChecksArt310_1_12 := false
            quarterlyReportStrictDueDay := none
            voluntaryCessationEffectiveDay := none
            euBreach15WorkingDayDeadline := none
            removesExSuffixImmediately := false
            missingFacts := []
          }
        else match curEuOpt with
        | none => .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_ecb_jan1_or_next_pub_ron_per_eur" []])
        | some curEuEur =>
            if curEuEur > euSmallEnterpriseCeilingArt310s1Eur then
              .value {
                decision := .ineligibleNotEstablishedOrEu100kExceeded
                annualEuTurnoverCurrentYearEur := some curEuEur
                excludedEuTurnoverEur := some exclEuEur
                quarterTotalEuTurnoverEur := none
                exCodeFormat := none
                commencementBasisArt310_1_10 := none
                waivesDuplicateHistoricalDisclosureArt310_1_9 := false
                zeroValueReportingRequiredWhenNoSupplies := false
                exemptionCommencementDay := none
                standard35WorkingDayDeadline := none
                deadlineExtendedForFraudChecksArt310_1_12 := false
                quarterlyReportStrictDueDay := none
                voluntaryCessationEffectiveDay := none
                euBreach15WorkingDayDeadline := none
                removesExSuffixImmediately := false
                missingFacts := []
              }
            else match withinDestCeilOpt with
            | none => .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_within_destination_ms_national_ceilings_art310_1_1b" []])
            | some false =>
                .value {
                  decision := .ineligibleDestinationMsNationalCeilingExceededArt310_1_1b
                  annualEuTurnoverCurrentYearEur := some curEuEur
                  excludedEuTurnoverEur := some exclEuEur
                  quarterTotalEuTurnoverEur := none
                  exCodeFormat := none
                  commencementBasisArt310_1_10 := none
                  waivesDuplicateHistoricalDisclosureArt310_1_9 := false
                  zeroValueReportingRequiredWhenNoSupplies := false
                  exemptionCommencementDay := none
                  standard35WorkingDayDeadline := none
                  deadlineExtendedForFraudChecksArt310_1_12 := false
                  quarterlyReportStrictDueDay := none
                  voluntaryCessationEffectiveDay := none
                  euBreach15WorkingDayDeadline := none
                  removesExSuffixImmediately := false
                  missingFacts := []
                }
            | some true =>
                -- F5: OPANAF 2509/2025 pt. 12(1)-(2): Art. 316 VAT code + EX ONLY for Art. 316; otherwise CIF/CUI + EX.
                let exFmt : Art310_1ExCodeBaseKind :=
                  if hasArt316Vat then .existingRomanianVatCodePlusEx else .romanianFiscalIdCodePlusEx
                let notifKind : Art310_1NotificationKind :=
                  if isUpdate then .updateForAdditionalMsArt310_1_10b else .initialPriorNotificationArt310_1_10a
                let waivesDup : Bool := isUpdate && priorQOk
                -- F4 (UpdYear2 / UpdYear0, OPANAF 2509/2025 pt. 22):
                -- When `waivesDup = true` (update with prior quarterly reports covering historical (3)(c)/(d) data),
                -- omitting already-filed history is lawful — check ONLY any uncovered per-MS amounts through update date!
                -- When `!waivesDup`, require full (3)(c)-(d) per-MS disclosure (`perMsDiscOpt`).
                let perMsMissingKnown : Bool :=
                  if waivesDup then uncoveredCurOpt == some false
                  else perMsDiscOpt == some false
                let perMsNeedsUncoveredAsk : Bool :=
                  waivesDup && uncoveredCurOpt.isNone && perMsDiscOpt != some true
                let perMsNeedsFullAsk : Bool :=
                  !waivesDup && perMsDiscOpt.isNone
                -- Check known missing-disclosure failures BEFORE asking for other optional disclosures.
                let knownIncomplete : Bool :=
                  idCompOpt == some false ||
                  (isUpdate && exIncOpt == some false) ||
                  perMsMissingKnown ||
                  (twoYrReqOpt == some true && !waivesDup && twoYrDiscOpt == some false) ||
                  (sectReqOpt == some true && sectDiscOpt == some false)
                if knownIncomplete then
                  .value {
                    decision := .notificationIncompleteMissingRequiredDisclosures
                    annualEuTurnoverCurrentYearEur := some curEuEur
                    excludedEuTurnoverEur := some exclEuEur
                    quarterTotalEuTurnoverEur := none
                    exCodeFormat := some exFmt
                    commencementBasisArt310_1_10 := some notifKind
                    waivesDuplicateHistoricalDisclosureArt310_1_9 := waivesDup
                    zeroValueReportingRequiredWhenNoSupplies := false
                    exemptionCommencementDay := none
                    standard35WorkingDayDeadline := none
                    deadlineExtendedForFraudChecksArt310_1_12 := false
                    quarterlyReportStrictDueDay := none
                    voluntaryCessationEffectiveDay := none
                    euBreach15WorkingDayDeadline := none
                    removesExSuffixImmediately := false
                    missingFacts := []
                  }
                else if idCompOpt.isNone then
                  .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_mandatory_identification_fields_complete" []])
                else if isUpdate && exIncOpt.isNone then
                  .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_ex_code_included_in_update" []])
                else if perMsNeedsUncoveredAsk then
                  .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_uncovered_current_period_per_ms_turnover_to_update_disclosed_opanaf2509_pt22" []])
                else if perMsNeedsFullAsk then
                  .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_per_member_state_prior_and_pre_notif_turnover_disclosed_art310_1_3cd" []])
                else if !waivesDup && twoYrReqOpt.isNone then
                  .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_destination_ms_requires_two_prior_years_art288a" []])
                else if twoYrReqOpt == some true && !waivesDup && twoYrDiscOpt.isNone then
                  .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_two_years_prior_turnover_disclosed" []])
                else if sectReqOpt.isNone then
                  .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_destination_ms_uses_sectoral_ceilings_art310_1_7" []])
                else if sectReqOpt == some true && sectDiscOpt.isNone then
                  .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_sectoral_breakdown_disclosed" []])
                else
                  -- F4 (UpdOptOut): when `isUpdate && priorQOk`, lawful omission of already-filed 2-year history
                  -- under Art. 310^1(9) is valid (`waivesDup = true`); absence from both records fails above!
                  -- F5 (OneDest/UpdHist): updates confirm existing EX code use rather than assigning a new EX code.
                  let dec : Art310_1Status :=
                    if isUpdate then .priorNotificationUpdateValidConfirmExistingExCode
                    else .priorNotificationValidAssignExCode
                  .value {
                    decision := dec
                    annualEuTurnoverCurrentYearEur := some curEuEur
                    excludedEuTurnoverEur := some exclEuEur
                    quarterTotalEuTurnoverEur := none
                    exCodeFormat := some exFmt
                    commencementBasisArt310_1_10 := some notifKind
                    waivesDuplicateHistoricalDisclosureArt310_1_9 := waivesDup
                    zeroValueReportingRequiredWhenNoSupplies := false
                    exemptionCommencementDay := none
                    standard35WorkingDayDeadline := none
                    deadlineExtendedForFraudChecksArt310_1_12 := false
                    quarterlyReportStrictDueDay := none
                    voluntaryCessationEffectiveDay := none
                    euBreach15WorkingDayDeadline := none
                    removesExSuffixImmediately := false
                    missingFacts := []
                  }
  | .exCodeCommencementAndExtensionArt310_1_10_to_12 isUpd recDay fraudExt commDayOpt =>
      if recDay < og22EffectiveDay then .blocked (beforeOg22Blocker recDay)
      else
        let basisKind : Art310_1NotificationKind :=
          if isUpd then .updateForAdditionalMsArt310_1_10b else .initialPriorNotificationArt310_1_10a
        Core.Verdict.bind (addWorkingDaysVerdict recDay 35) fun due35 =>
          match commDayOpt with
          | some cd =>
              if cd < recDay then .blocked (.conflict 310112 310112)
              else
                .value {
                  decision := .exCodeCommencementConfirmed
                  annualEuTurnoverCurrentYearEur := none
                  excludedEuTurnoverEur := none
                  quarterTotalEuTurnoverEur := none
                  exCodeFormat := none
                  commencementBasisArt310_1_10 := some basisKind
                  waivesDuplicateHistoricalDisclosureArt310_1_9 := false
                  zeroValueReportingRequiredWhenNoSupplies := false
                  exemptionCommencementDay := some cd
                  standard35WorkingDayDeadline := some due35
                  deadlineExtendedForFraudChecksArt310_1_12 := fraudExt
                  quarterlyReportStrictDueDay := none
                  voluntaryCessationEffectiveDay := none
                  euBreach15WorkingDayDeadline := none
                  removesExSuffixImmediately := false
                  missingFacts := []
                }
          | none =>
              .value {
                decision :=
                  if fraudExt then .exCodeDeadlineExtendedForFraudChecksArt310_1_12
                  else .exCodePendingStandard35WorkingDays
                annualEuTurnoverCurrentYearEur := none
                excludedEuTurnoverEur := none
                quarterTotalEuTurnoverEur := none
                exCodeFormat := none
                commencementBasisArt310_1_10 := some basisKind
                waivesDuplicateHistoricalDisclosureArt310_1_9 := false
                zeroValueReportingRequiredWhenNoSupplies := false
                exemptionCommencementDay := none
                standard35WorkingDayDeadline := some due35
                deadlineExtendedForFraudChecksArt310_1_12 := fraudExt
                quarterlyReportStrictDueDay := none
                voluntaryCessationEffectiveDay := none
                euBreach15WorkingDayDeadline := none
                removesExSuffixImmediately := false
                missingFacts := []
              }
  | .quarterlyReportArt310_1_13_15 rYear rQ roQLei otherQEur ecbOpt hasSect sectIncOpt exIncOpt perMsZerosOpt breachCrossOpt =>
      let badEcb : Bool :=
        match ecbOpt with
        | some r => decide (r ≤ 0)
        | none => false
      let (qStart, qEnd) := quarterBoundsDay rYear rQ
      let badCrossDay : Bool :=
        match breachCrossOpt with
        | some bd => decide (bd < qStart || qEnd < bd)
        | none => false
      if rQ < 1 || 4 < rQ || roQLei < 0 || otherQEur < 0 || badCrossDay then
        .blocked (.conflict 310113 310113)
      else if badEcb then
        .blocked (.conflict 310111 310111)
      else if qEnd < og22EffectiveDay || breachCrossOpt.any (· < og22EffectiveDay) then
        .blocked (beforeOg22Blocker (min qEnd (breachCrossOpt.getD qEnd)))
      else
        let strictDue := quarterlyReportStrictDueDay rYear rQ
        let totalQOpt : Option Rat :=
          if roQLei == 0 then some otherQEur
          else ecbOpt.map (fun rate => roQLei / rate + otherQEur)
        -- With FX missing, Romanian turnover is positive and any positive rate adds to otherQEur.
        let quarterProvesBreach : Bool :=
          match totalQOpt with
          | some total => decide (total > euSmallEnterpriseCeilingArt310s1Eur)
          | none => decide (otherQEur ≥ euSmallEnterpriseCeilingArt310s1Eur)
        let makeBreach (basis : Art310_1Status) : Verdict Art310_1Result :=
          let br15V : Verdict (Option Day) :=
            match breachCrossOpt with
            | some bd => Core.Verdict.bind (addWorkingDaysVerdict bd 15) (fun d15 => .value (some d15))
            | none => .value none
          Core.Verdict.bind br15V fun br15Opt =>
            let miss : List FactKey :=
              if basis == .quarterlyReportSignalsEu100kBreachFinalReportArt310_1_16 && breachCrossOpt.isNone then
                [.inputFact "sc_quarterly_report_art310_1_13_15_eu100k_breach_crossing_day_if_exceeded_art310_1_16_date" []]
              else []
            .value {
              decision := basis
              annualEuTurnoverCurrentYearEur := none
              excludedEuTurnoverEur := none
              quarterTotalEuTurnoverEur := totalQOpt
              exCodeFormat := none
              commencementBasisArt310_1_10 := none
              waivesDuplicateHistoricalDisclosureArt310_1_9 := false
              zeroValueReportingRequiredWhenNoSupplies := true
              exemptionCommencementDay := none
              standard35WorkingDayDeadline := none
              deadlineExtendedForFraudChecksArt310_1_12 := false
              quarterlyReportStrictDueDay := none
              voluntaryCessationEffectiveDay := none
              euBreach15WorkingDayDeadline := br15Opt
              removesExSuffixImmediately := true
              missingFacts := miss
            }
        -- Art. 310^1(16), OPANAF 2509/2025 pt. 31(2): in Q1, turnover through
        -- the crossing date is also the entire calendar year's turnover to date.
        if quarterProvesBreach then
          makeBreach .quarterlyReportSignalsEu100kBreachFinalReportArt310_1_16
        else if breachCrossOpt.isSome && rQ > 1 then
          makeBreach .reportedAnnualEu100kBreachArt310_1_16
        else match totalQOpt with
        | none => .blocked (.missing [.inputFact "sc_quarterly_report_art310_1_13_15_ecb_jan1_or_next_pub_ron_per_eur" []])
        | some totalQ =>
            if breachCrossOpt.isSome then
              .blocked (.conflict 310124 310124)
            else if exIncOpt == some false || (hasSect && sectIncOpt == some false) || perMsZerosOpt == some false then
              .value {
                decision := .quarterlyReportIncompleteMissingDisclosures
                annualEuTurnoverCurrentYearEur := none
                excludedEuTurnoverEur := none
                quarterTotalEuTurnoverEur := some totalQ
                exCodeFormat := none
                commencementBasisArt310_1_10 := none
                waivesDuplicateHistoricalDisclosureArt310_1_9 := false
                zeroValueReportingRequiredWhenNoSupplies := true
                exemptionCommencementDay := none
                standard35WorkingDayDeadline := none
                deadlineExtendedForFraudChecksArt310_1_12 := false
                quarterlyReportStrictDueDay := some strictDue
                voluntaryCessationEffectiveDay := none
                euBreach15WorkingDayDeadline := none
                removesExSuffixImmediately := false
                missingFacts := []
              }
            else if exIncOpt.isNone then
              .blocked (.missing [.inputFact "sc_quarterly_report_art310_1_13_15_ex_code_included_on_report" []])
            else if hasSect && sectIncOpt.isNone then
              .blocked (.missing [.inputFact "sc_quarterly_report_art310_1_13_15_sectoral_breakdown_included" []])
            else if perMsZerosOpt.isNone then
              .blocked (.missing [.inputFact "sc_quarterly_report_art310_1_13_15_per_member_state_with_zeros_disclosed_art310_1_13" []])
            else
              -- F4 (Q3, SplitZero): OPANAF 2509/2025 B.1-B.2 always requires per-state reporting including explicit '0'
              -- for every EU Member State with no supplies in the quarter!
              .value {
                decision := .quarterlyReportValidStrictCalendarDeadline
                annualEuTurnoverCurrentYearEur := none
                excludedEuTurnoverEur := none
                quarterTotalEuTurnoverEur := some totalQ
                exCodeFormat := none
                commencementBasisArt310_1_10 := none
                waivesDuplicateHistoricalDisclosureArt310_1_9 := false
                zeroValueReportingRequiredWhenNoSupplies := true
                exemptionCommencementDay := none
                standard35WorkingDayDeadline := none
                deadlineExtendedForFraudChecksArt310_1_12 := false
                quarterlyReportStrictDueDay := some strictDue
                voluntaryCessationEffectiveDay := none
                euBreach15WorkingDayDeadline := none
                removesExSuffixImmediately := false
                missingFacts := []
              }
  | .updateCessationBreachAndDeactivationArt310_1_8_16_17 trig ey em ed contOtherMs qToBreachOpt =>
      if !validDate ey em ed then .blocked (.conflict 310114 310114)
      else
        let evDay := ymd ey em ed
        if evDay < og22EffectiveDay then .blocked (beforeOg22Blocker evDay)
        else match trig with
        | .eu100kTurnoverExceededArt310_1_17a =>
            -- Art. 310^1(16) & (17)(a), OPANAF 2509/2025 pts. 31-33:
            -- 15 working days from taxpayer's breach date + quarter-to-breach report; ANAF removes EX suffix immediately upon receipt/detection.
            match qToBreachOpt with
            | none => .blocked (.missing [.inputFact "sc_update_cessation_breach_and_deactivation_art310_1_8_16_17_quarter_to_breach_turnover_included" []])
            | some qIncluded =>
                Core.Verdict.bind (addWorkingDaysVerdict evDay 15) fun due15 =>
                  let dec :=
                    if qIncluded then Art310_1Status.euBreachRequires15WorkingDayNoticeAndQuarterReport
                    else Art310_1Status.euBreachNoticeIncompleteMissingQuarterToBreachReportArt310_1_16
                  .value {
                    decision := dec
                    annualEuTurnoverCurrentYearEur := none
                    excludedEuTurnoverEur := none
                    quarterTotalEuTurnoverEur := none
                    exCodeFormat := none
                    commencementBasisArt310_1_10 := none
                    waivesDuplicateHistoricalDisclosureArt310_1_9 := false
                    zeroValueReportingRequiredWhenNoSupplies := false
                    exemptionCommencementDay := none
                    standard35WorkingDayDeadline := none
                    deadlineExtendedForFraudChecksArt310_1_12 := false
                    quarterlyReportStrictDueDay := none
                    voluntaryCessationEffectiveDay := none
                    euBreach15WorkingDayDeadline := some due15
                    removesExSuffixImmediately := true
                    missingFacts := []
                  }
        | .voluntaryWithdrawalByTaxpayerArt310_1_17c =>
            -- F3 (OPANAF 2509/2025 Annex 1 pt. 29(1)-(5)):
            -- Exemption ceases on the Art. 310^1(8) quarterly effective date (1st of next quarter, or 2nd month if Mar/Jun/Sep/Dec);
            -- when exiting ALL other Member States, ANAF removes the EX suffix IMMEDIATELY under Art. 310^1(17)(c) while keeping the later exemption end date;
            -- when continuing in at least one other Member State, ANAF retains the EX code and adapts Member State records.
            let cessDay := crossBorderSmallEnterpriseVoluntaryCessationDay ey em
            let dec :=
              if contOtherMs then Art310_1Status.retainExCodeAndAdaptMsInfoArt310_1_17
              else Art310_1Status.voluntaryWithdrawalRemoveExImmediatelyQuarterlyCessationArt310_1_8_17c
            .value {
              decision := dec
              annualEuTurnoverCurrentYearEur := none
              excludedEuTurnoverEur := none
              quarterTotalEuTurnoverEur := none
              exCodeFormat := none
              commencementBasisArt310_1_10 := none
              waivesDuplicateHistoricalDisclosureArt310_1_9 := false
              zeroValueReportingRequiredWhenNoSupplies := false
              exemptionCommencementDay := none
              standard35WorkingDayDeadline := none
              deadlineExtendedForFraudChecksArt310_1_12 := false
              quarterlyReportStrictDueDay := none
              voluntaryCessationEffectiveDay := some cessDay
              euBreach15WorkingDayDeadline := none
              removesExSuffixImmediately := !contOtherMs
              missingFacts := []
            }
        | .destinationMsIneligibleOrCeasedArt310_1_17b | .activityCessationArt310_1_17d =>
            let forceDeact := trig == .activityCessationArt310_1_17d || !contOtherMs
            let dec :=
              if forceDeact then Art310_1Status.immediateDeactivationRemoveExSuffixArt310_1_17
              else Art310_1Status.retainExCodeAndAdaptMsInfoArt310_1_17
            .value {
              decision := dec
              annualEuTurnoverCurrentYearEur := none
              excludedEuTurnoverEur := none
              quarterTotalEuTurnoverEur := none
              exCodeFormat := none
              commencementBasisArt310_1_10 := none
              waivesDuplicateHistoricalDisclosureArt310_1_9 := false
              zeroValueReportingRequiredWhenNoSupplies := false
              exemptionCommencementDay := none
              standard35WorkingDayDeadline := none
              deadlineExtendedForFraudChecksArt310_1_12 := false
              quarterlyReportStrictDueDay := none
              voluntaryCessationEffectiveDay := none
              euBreach15WorkingDayDeadline := none
              removesExSuffixImmediately := forceDeact
              missingFacts := []
            }

/-! ## 6. Rule 4 — Inbound EU SME Exemption in Romania (`Art. 310^2(1)–(6)`) -/

inductive Art310_2CessationEvent where
  | noneActive
  | eu100kCeilingExceededArt310_2_3a (breachDay : Day)
  | ro395kCeilingExceededArt310_2_3b (breachDay : Day)
  | bothCeilingsExceededArt310_2_3ab (euBreachDay : Day) (roBreachDay : Day)
  | voluntaryNoticeToEstablishmentMsArt310_2_3c (noticeYear : Int) (noticeMonth : Nat) (noticeDay : Nat)
deriving DecidableEq, Repr

inductive Art310_2Status where
  | exemptInRomaniaActiveArt310_2
  | notNotifiedEstablishmentMsArt310_2_2
  | pendingExCodeCommunicationOrConfirmationArt310_2_2
  | ceasedOnCeilingBreachDayArt310_2_3ab
  | ceasingOnVoluntaryQuarterlyDateArt310_2_3c
  | ineligiblePriorOrCurrentCeilingOrEstablishment
deriving DecidableEq, Repr

structure Art310_2Result where
  status : Art310_2Status
  exemptionCommencementDay : Option Day
  cessationEffectiveDay : Option Day
  waivesArt316Registration : Bool
  waivesArt317Registration : Bool
  waivesArt323VatReturnD300 : Bool
  inputVatDeductionPermittedArt310_2_6a : Option Bool
  showingVatOnInvoicesPermittedArt310_2_6b : Option Bool
deriving DecidableEq, Repr

private def art310_2CessationDateCheck (cessationEvent : Art310_2CessationEvent) : Verdict (Option Day) :=
  match cessationEvent with
  | .noneActive => .value none
  | .eu100kCeilingExceededArt310_2_3a bDay =>
      if bDay < og22EffectiveDay then .blocked (beforeOg22Blocker bDay) else .value (some bDay)
  | .ro395kCeilingExceededArt310_2_3b bDay =>
      if bDay < og22EffectiveDay then .blocked (beforeOg22Blocker bDay) else .value (some bDay)
  | .bothCeilingsExceededArt310_2_3ab euDay roDay =>
      if euDay < og22EffectiveDay || roDay < og22EffectiveDay then .blocked (beforeOg22Blocker (min euDay roDay))
      else if yearOfDay euDay != yearOfDay roDay then
        -- F6 (EarlyBoth): both ceiling breaches under this current-year constructor must occur in the SAME calendar year;
        -- a prior-year breach contradicts the supplied prior-year turnover totals and triggers Art. 310^2(4) exclusion.
        .blocked (.conflict 310207 310207)
      else .value (some (if euDay ≤ roDay then euDay else roDay))
  | .voluntaryNoticeToEstablishmentMsArt310_2_3c ny nm nd =>
      if !validDate ny nm nd then .blocked (.conflict 310202 310202)
      else
        let nday := ymd ny nm nd
        if nday < og22EffectiveDay then .blocked (beforeOg22Blocker nday) else .value (some nday)

private def isPreDirective2020_285Opt (dOpt : Option Day) : Bool :=
  match dOpt with
  | some d => decide (d < euSmallEnterpriseDirectiveEffectiveDay)
  | none => false

private def art310_2TurnoverContradiction (cess : Art310_2CessationEvent) (curEuExceeded curRoExceeded : Bool) : Bool :=
  match cess with
  | .eu100kCeilingExceededArt310_2_3a _ => !curEuExceeded
  | .ro395kCeilingExceededArt310_2_3b _ => !curRoExceeded
  | .bothCeilingsExceededArt310_2_3ab _ _ => !curEuExceeded || !curRoExceeded
  | .voluntaryNoticeToEstablishmentMsArt310_2_3c _ _ _ => curEuExceeded || curRoExceeded
  | .noneActive => false

private def art310_2NeedsBothBreachDates (cess : Art310_2CessationEvent) (curEuExceeded curRoExceeded : Bool) : Bool :=
  curEuExceeded && curRoExceeded &&
    match cess with
    | .eu100kCeilingExceededArt310_2_3a _ | .ro395kCeilingExceededArt310_2_3b _ => true
    | _ => false

private def art310_2ChronoContradiction (commOpt : Option Day) (cess : Art310_2CessationEvent) (cessOpt : Option Day) : Bool :=
  match commOpt with
  | none => false
  | some cd =>
      match cess with
      | .bothCeilingsExceededArt310_2_3ab euDay roDay => decide (euDay < cd) || decide (roDay < cd)
      | _ =>
          match cessOpt with
          | some evd => decide (evd < cd)
          | none => false

/-- **Rule 4 (`Art. 310^2(1)–(6)`, `OG 22/2025 Art. III(6)`)**:
    Determines inbound EU SME exemption eligibility in Romania (other-MS establishment, `≤ 100,000 EUR`
    EU turnover and `≤ 395,000 lei` RO turnover in prior and current year), rejects impossible zero-EU
    with positive-RO turnover (`CurrentZero`/`PriorZero`), accepts early 2025 EX communications under
    `OG 22/2025 Art. III(6)` (`2025-01-01`..`2025-08-31`, e.g. `PostBreach`), requires BOTH breach dates
    (and takes the earlier) when both ceilings are exceeded (`InBothEu`/`InBothRo`), asks for missing
    breach date (`InNoBre`) or omitted EX communication date (`CommOnly`) rather than misclassifying as
    conflict/ineligible, separates non-notified status from pending EX communication, limits waivers of
    `Art. 316`/`317`/`323` to covered supplies (`310^2(5)`), and enforces `Art. 310^2(6)` prohibitions. -/
def evalArt310s2InboundEuSmallEnterpriseInRomania
    (establishedInOtherEuMs : Bool)
    (priorYearEuTurnoverEur : Rat)
    (currentYearEuTurnoverEur : Rat)
    (priorYearRoTurnoverBani : Int)
    (currentYearRoTurnoverBani : Int)
    (notifiedEstablishmentMs : Option Bool)
    (exCodeCommunicatedOrConfirmedDay : Option Day)
    (cessationEvent : Art310_2CessationEvent) : Verdict Art310_2Result :=
  if priorYearEuTurnoverEur < 0 || currentYearEuTurnoverEur < 0 ||
     priorYearRoTurnoverBani < 0 || currentYearRoTurnoverBani < 0 then
    .blocked (.conflict 310201 310201)
  else if (priorYearEuTurnoverEur == 0 && priorYearRoTurnoverBani > 0) ||
          (currentYearEuTurnoverEur == 0 && currentYearRoTurnoverBani > 0) then
    -- F6 (CurrentZero / PriorZero): Union-wide turnover includes Romanian turnover, so zero EU with positive RO is impossible!
    .blocked (.conflict 310206 310206)
  else
    Core.Verdict.bind (art310_2CessationDateCheck cessationEvent) fun cessEvDayOpt =>
      if isPreDirective2020_285Opt exCodeCommunicatedOrConfirmedDay then
        .blocked (.beforeCoverage euSmallEnterpriseDirectiveEffectiveDay)
      else if notifiedEstablishmentMs == some false && exCodeCommunicatedOrConfirmedDay.isSome then
        .blocked (.conflict 310203 310203)
      else
        let priorAndEstOk : Bool :=
          establishedInOtherEuMs &&
          decide (priorYearEuTurnoverEur ≤ euSmallEnterpriseCeilingArt310s1Eur) &&
          decide (priorYearRoTurnoverBani ≤ domesticSmallEnterpriseCeilingArt310Bani)
        let curEuExceeded : Bool := decide (currentYearEuTurnoverEur > euSmallEnterpriseCeilingArt310s1Eur)
        let curRoExceeded : Bool := decide (currentYearRoTurnoverBani > domesticSmallEnterpriseCeilingArt310Bani)
        let curCeilingsOk : Bool := !curEuExceeded && !curRoExceeded
        if !priorAndEstOk then
          .value {
            status := .ineligiblePriorOrCurrentCeilingOrEstablishment
            exemptionCommencementDay := none
            cessationEffectiveDay := none
            waivesArt316Registration := false
            waivesArt317Registration := false
            waivesArt323VatReturnD300 := false
            inputVatDeductionPermittedArt310_2_6a := none
            showingVatOnInvoicesPermittedArt310_2_6b := none
          }
        else if art310_2TurnoverContradiction cessationEvent curEuExceeded curRoExceeded then
          .blocked (.conflict 310205 310205)
        else if art310_2ChronoContradiction exCodeCommunicatedOrConfirmedDay cessationEvent cessEvDayOpt then
          .blocked (.conflict 310204 310204)
        else match notifiedEstablishmentMs with
            | none => .blocked (.missing [.inputFact "notified_establishment_ms" []])
            | some false =>
                .value {
                  status := .notNotifiedEstablishmentMsArt310_2_2
                  exemptionCommencementDay := none
                  cessationEffectiveDay := none
                  waivesArt316Registration := false
                  waivesArt317Registration := false
                  waivesArt323VatReturnD300 := false
                  inputVatDeductionPermittedArt310_2_6a := none
                  showingVatOnInvoicesPermittedArt310_2_6b := none
                }
            | some true =>
                match exCodeCommunicatedOrConfirmedDay with
                | none =>
                    match cessationEvent with
                    | .noneActive =>
                        if !curCeilingsOk then
                          .value {
                            status := .ineligiblePriorOrCurrentCeilingOrEstablishment
                            exemptionCommencementDay := none
                            cessationEffectiveDay := none
                            waivesArt316Registration := false
                            waivesArt317Registration := false
                            waivesArt323VatReturnD300 := false
                            inputVatDeductionPermittedArt310_2_6a := none
                            showingVatOnInvoicesPermittedArt310_2_6b := none
                          }
                        else
                          .value {
                            status := .pendingExCodeCommunicationOrConfirmationArt310_2_2
                            exemptionCommencementDay := none
                            cessationEffectiveDay := none
                            waivesArt316Registration := false
                            waivesArt317Registration := false
                            waivesArt323VatReturnD300 := false
                            inputVatDeductionPermittedArt310_2_6a := none
                            showingVatOnInvoicesPermittedArt310_2_6b := none
                          }
                    | _ =>
                        -- F6 (CommOnly): omitted EX date alongside a cessation event is missing evidence, not conflict!
                        .blocked (.missing [.inputFact "ex_code_communicated_or_confirmed_date" []])
                | some commDay =>
                    if art310_2NeedsBothBreachDates cessationEvent curEuExceeded curRoExceeded then
                      -- F6 (InBothEu / InBothRo): when BOTH ceilings are exceeded, require both breach dates so the earlier governs!
                      .blocked (.missing [.inputFact "cessation_event" []])
                    else match cessationEvent with
                    | .eu100kCeilingExceededArt310_2_3a bDay | .ro395kCeilingExceededArt310_2_3b bDay =>
                        .value {
                          status := .ceasedOnCeilingBreachDayArt310_2_3ab
                          exemptionCommencementDay := some commDay
                          cessationEffectiveDay := some bDay
                          waivesArt316Registration := false
                          waivesArt317Registration := false
                          waivesArt323VatReturnD300 := false
                          inputVatDeductionPermittedArt310_2_6a := none
                          showingVatOnInvoicesPermittedArt310_2_6b := none
                        }
                    | .bothCeilingsExceededArt310_2_3ab euDay roDay =>
                        let earliestDay := if euDay ≤ roDay then euDay else roDay
                        .value {
                          status := .ceasedOnCeilingBreachDayArt310_2_3ab
                          exemptionCommencementDay := some commDay
                          cessationEffectiveDay := some earliestDay
                          waivesArt316Registration := false
                          waivesArt317Registration := false
                          waivesArt323VatReturnD300 := false
                          inputVatDeductionPermittedArt310_2_6a := none
                          showingVatOnInvoicesPermittedArt310_2_6b := none
                        }
                    | .voluntaryNoticeToEstablishmentMsArt310_2_3c ny nm _ =>
                        let cessDay := crossBorderSmallEnterpriseVoluntaryCessationDay ny nm
                        .value {
                          status := .ceasingOnVoluntaryQuarterlyDateArt310_2_3c
                          exemptionCommencementDay := some commDay
                          cessationEffectiveDay := some cessDay
                          waivesArt316Registration := true
                          waivesArt317Registration := true
                          waivesArt323VatReturnD300 := true
                          inputVatDeductionPermittedArt310_2_6a := some false
                          showingVatOnInvoicesPermittedArt310_2_6b := some false
                        }
                    | .noneActive =>
                        if !curCeilingsOk then
                          -- F6 (InNoBre): active EX communicated and current ceiling exceeded -> ask for breach date!
                          .blocked (.missing [.inputFact "cessation_event" []])
                        else
                          .value {
                            status := .exemptInRomaniaActiveArt310_2
                            exemptionCommencementDay := some commDay
                            cessationEffectiveDay := none
                            waivesArt316Registration := true
                            waivesArt317Registration := true
                            waivesArt323VatReturnD300 := true
                            inputVatDeductionPermittedArt310_2_6a := some false
                            showingVatOnInvoicesPermittedArt310_2_6b := some false
                          }

/-! ## 7. Universal Lean 4 Theorems & Kernel Regression Suite -/

/-- **T1 (`Art. 310(1) & (10)` New-Vehicle Carve-Out & Prohibition-Only Scope)**:
    Whenever a domestic SME is eligible under `Art. 310(1)`, an IC supply of a new means of transport
    (`Art. 294(2)(b)`) is excluded at the transaction level WITHOUT disqualifying the taxpayer,
    and `Art. 310(10)` strictly prohibits deduction and showing VAT on invoices (`some false`);
    whenever domestic SME does NOT apply (`false`), `Art. 310(10)` NEVER grants affirmative permissions (`none`). -/
theorem art310_1_and_10_new_vehicle_and_restrictions
    (est newBiz : Bool) (estOpt : Option Int) (opts excl292 newVeh : Bool)
    (a b c d e f g : Int) (out : Art310DomesticTurnoverResult)
    (h : evalArt310DomesticSmallEnterpriseExemptionAndTurnover est newBiz estOpt opts excl292 newVeh a b c d e f g = .value out) :
    (out.taxpayerEligibleForDomesticSmallEnterpriseArt310_1 = true →
      out.inputVatDeductionPermittedArt310_10a = some false ∧
      out.showingVatOnInvoicesPermittedArt310_10b = some false ∧
      out.queriedTransactionExemptUnderSmallEnterprise = !newVeh) ∧
    (out.taxpayerEligibleForDomesticSmallEnterpriseArt310_1 = false →
      out.inputVatDeductionPermittedArt310_10a = none ∧
      out.showingVatOnInvoicesPermittedArt310_10b = none) := by
  unfold evalArt310DomesticSmallEnterpriseExemptionAndTurnover at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      cases hSt : art310StartupEstCheck newBiz est opts
        (if excl292 = true then false else decide (a + b + c > domesticSmallEnterpriseCeilingArt310Bani)) estOpt with
      | blocked _ => rw [hSt] at h; cases h
      | ask _ _ _ => rw [hSt] at h; cases h
      | value stOpt =>
          rw [hSt] at h; dsimp only [Core.Verdict.bind] at h; cases h
          constructor
          · intro hElig; dsimp only at hElig ⊢; rw [hElig]; simp
          · intro hNot; dsimp only at hNot ⊢; rw [hNot]; simp

/-- **T2 (`Art. 310(2)` Fixed-Asset, Intangible, Ancillary Art. 292 & Foreign-Place Invariance)**:
    Changing tangible fixed-asset disposals, intangible transfers, ancillary `Art. 292(2)(a),(b),(e),(f)`
    revenues or foreign-place supplies (for non-negative values) NEVER changes `referenceTurnoverArt310_2Bani`. -/
theorem art310_2_excluded_revenues_invariant
    (est newBiz : Bool) (estOpt : Option Int) (opts excl292 newVeh : Bool)
    (a b c d1 d2 e1 e2 f1 f2 g1 g2 : Int)
    (o1 o2 : Art310DomesticTurnoverResult)
    (h1 : evalArt310DomesticSmallEnterpriseExemptionAndTurnover est newBiz estOpt opts excl292 newVeh a b c d1 e1 f1 g1 = .value o1)
    (h2 : evalArt310DomesticSmallEnterpriseExemptionAndTurnover est newBiz estOpt opts excl292 newVeh a b c d2 e2 f2 g2 = .value o2) :
    o1.referenceTurnoverArt310_2Bani = o2.referenceTurnoverArt310_2Bani := by
  have hRef : ∀ (d e f g : Int) (o : Art310DomesticTurnoverResult),
      evalArt310DomesticSmallEnterpriseExemptionAndTurnover est newBiz estOpt opts excl292 newVeh a b c d e f g = .value o →
      o.referenceTurnoverArt310_2Bani = a + b + c := by
    intro d e f g o h
    unfold evalArt310DomesticSmallEnterpriseExemptionAndTurnover at h
    split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        cases hSt : art310StartupEstCheck newBiz est opts
          (if excl292 = true then false else decide (a + b + c > domesticSmallEnterpriseCeilingArt310Bani)) estOpt with
        | blocked _ => rw [hSt] at h; cases h
        | ask _ _ _ => rw [hSt] at h; cases h
        | value _ => rw [hSt] at h; dsimp only [Core.Verdict.bind] at h; cases h; rfl
  rw [hRef d1 e1 f1 g1 o1 h1, hRef d2 e2 f2 g2 o2 h2]

/-- **T3 (`Art. 310(6^1)–(6^2)` Signed Regularization Conservation)**:
    For every valid post-OG 22/2025 (and Aug 2025 Art. III(1)) late-registration regularization,
    `vatPayable - negativeVat = outputVat - deductibleVat` and at least one of `vatPayable` and `negativeVat` is zero. -/
theorem art310_6s1_6s2_regularization_conservation
    (byAuth alreadyReg : Bool) (crossDay : Day) (outVat dedVat : Int) (augDualOpt : Option Bool)
    (out : Art310LifecycleResult)
    (h : evalArt310LateRegistrationDeregistrationAndReentry
           (.lateRegistrationRegularizationArt310_6s1_to_6s3 byAuth alreadyReg crossDay outVat dedVat augDualOpt) = .value out) :
    ∃ p n, out.vatPayableRegularizationBani = some p ∧
           out.negativeVatRegularizationBani = some n ∧
           p - n = outVat - dedVat ∧ (p = 0 ∨ n = 0) := by
  dsimp only [evalArt310LateRegistrationDeregistrationAndReentry] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases augDualOpt with
        | none => cases h
        | some b =>
            cases b
            · cases h
            · dsimp only [Core.Verdict.bind] at h; cases h
              refine ⟨intMax0 (outVat - dedVat), intMax0 (dedVat - outVat), rfl, rfl, ?_, ?_⟩ <;> (unfold intMax0; omega)
      · dsimp only [Core.Verdict.bind] at h; cases h
        refine ⟨intMax0 (outVat - dedVat), intMax0 (dedVat - outVat), rfl, rfl, ?_, ?_⟩ <;> (unfold intMax0; omega)

/-- **T4 (`Art. 310^2(5)–(6)` Active Inbound SME Exemption Waives 316/317/323 and Denies Deduction/Invoice VAT)**:
    Whenever inbound EU SME exemption is active in Romania, `Art. 316`, `Art. 317` and `Art. 323` obligations
    are waived for covered supplies and both input VAT deduction and showing VAT on invoices are prohibited (`some false`). -/
theorem art310_2_active_exemption_waivers_and_prohibitions
    (est : Bool) (pe ce : Rat) (pr cr : Int) (notOpt : Option Bool) (commOpt : Option Day)
    (cess : Art310_2CessationEvent) (out : Art310_2Result)
    (h : evalArt310s2InboundEuSmallEnterpriseInRomania est pe ce pr cr notOpt commOpt cess = .value out)
    (hAct : out.status = .exemptInRomaniaActiveArt310_2) :
    out.waivesArt316Registration = true ∧
    out.waivesArt317Registration = true ∧
    out.waivesArt323VatReturnD300 = true ∧
    out.inputVatDeductionPermittedArt310_2_6a = some false ∧
    out.showingVatOnInvoicesPermittedArt310_2_6b = some false := by
  unfold evalArt310s2InboundEuSmallEnterpriseInRomania at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hEv : art310_2CessationDateCheck cess with
      | blocked _ => rw [hEv] at h; cases h
      | ask _ _ _ => rw [hEv] at h; cases h
      | value evOpt =>
          rw [hEv] at h
          dsimp only [Core.Verdict.bind] at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h; cases hAct
              · split at h
                · cases h
                · split at h
                  · cases h
                  · cases notOpt with
                    | none => cases h
                    | some b =>
                        cases b
                        · cases h; cases hAct
                        · cases commOpt with
                          | none =>
                              cases cess with
                              | noneActive =>
                                  dsimp only at h
                                  split at h <;> (cases h; cases hAct)
                              | eu100kCeilingExceededArt310_2_3a _ => cases h
                              | ro395kCeilingExceededArt310_2_3b _ => cases h
                              | bothCeilingsExceededArt310_2_3ab _ _ => cases h
                              | voluntaryNoticeToEstablishmentMsArt310_2_3c _ _ _ => cases h
                          | some _ =>
                              dsimp only at h
                              split at h
                              · cases h
                              · cases cess with
                                | eu100kCeilingExceededArt310_2_3a _ => cases h; cases hAct
                                | ro395kCeilingExceededArt310_2_3b _ => cases h; cases hAct
                                | bothCeilingsExceededArt310_2_3ab _ _ => cases h; cases hAct
                                | voluntaryNoticeToEstablishmentMsArt310_2_3c _ _ _ => cases h; cases hAct
                                | noneActive =>
                                    dsimp only at h
                                    split at h
                                    · cases h
                                    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **T5 (`Art. 310^1(8)` & `Art. 310^2(3)(c)` Last-Month-of-Quarter Voluntary Cessation Shift)**:
    Notice in month 1 or 2 of any quarter takes effect on the 1st of the next quarter, whereas notice in
    month 3, 6, 9, or 12 takes effect on the 1st of the 2nd month of the next quarter (May 1, Aug 1, Nov 1, Feb 1). -/
theorem art310_cross_border_voluntary_cessation_quarters (y : Int) :
    crossBorderSmallEnterpriseVoluntaryCessationDay y 2 = ymd y 4 1 ∧
    crossBorderSmallEnterpriseVoluntaryCessationDay y 3 = ymd y 5 1 ∧
    crossBorderSmallEnterpriseVoluntaryCessationDay y 5 = ymd y 7 1 ∧
    crossBorderSmallEnterpriseVoluntaryCessationDay y 6 = ymd y 8 1 ∧
    crossBorderSmallEnterpriseVoluntaryCessationDay y 8 = ymd y 10 1 ∧
    crossBorderSmallEnterpriseVoluntaryCessationDay y 9 = ymd y 11 1 ∧
    crossBorderSmallEnterpriseVoluntaryCessationDay y 11 = ymd (y + 1) 1 1 ∧
    crossBorderSmallEnterpriseVoluntaryCessationDay y 12 = ymd (y + 1) 2 1 := by
  simp [crossBorderSmallEnterpriseVoluntaryCessationDay, quarterOfMonth, isLastMonthOfQuarter]

/-- Art. 310^1(16) applies from 1 September 2025. Only later quarters can
    rely on prior quarters to cross the annual ceiling. -/
theorem art310_1_quarterly_breach_boundaries :
    let report := fun (y : Int) (q : Nat) (eu : Rat) (day : Option Day) =>
      evalArt310s1OutboundEuSmallEnterpriseScheme
        (.quarterlyReportArt310_1_13_15 y q 0 eu none false none (some true) (some true) day)
    let march := some (ymd 2026 3 31)
    report 2025 3 100001 (some (ymd 2025 8 31)) =
      .blocked (.missing [.historicalText 310 1, .transitionalAct 222025]) ∧
    report 2026 1 0 march = .blocked (.conflict 310124 310124) ∧
    report 2026 1 100000 march = .blocked (.conflict 310124 310124) ∧
    (match report 2025 3 100001 (some (ymd 2025 9 1)), report 2026 1 100000 none,
           report 2026 1 (10000001 / 100) march, report 2026 3 1 (some (ymd 2026 8 10)) with
      | .value first, .value equal, .value over, .value annual =>
          first.euBreach15WorkingDayDeadline == some (ymd 2025 9 22) &&
          !equal.removesExSuffixImmediately && equal.quarterlyReportStrictDueDay == some (ymd 2026 4 30) &&
          over.removesExSuffixImmediately && over.euBreach15WorkingDayDeadline == some (ymd 2026 4 23) &&
          annual.decision == .reportedAnnualEu100kBreachArt310_1_16 &&
          annual.quarterlyReportStrictDueDay.isNone &&
          annual.euBreach15WorkingDayDeadline == some (ymd 2026 8 31)
      | _, _, _, _ => false) = true := by
  decide +kernel

/-- **T6 (Concrete Kernel Regression Suite Across All 4 Evaluators & Astra-3 Findings F1–F7)**. -/
theorem art310_310s2_kernel_checks :
    -- 0. Exact Gregorian calendar year inverse verification on leap/year-end boundaries
    (yearOfDay (ymd 2025 1 1) == 2025 && yearOfDay (ymd 2025 12 31) == 2025 &&
     yearOfDay (ymd 2026 1 1) == 2026 && yearOfDay (ymd 2026 12 31) == 2026 &&
     yearOfDay (ymd 2028 2 29) == 2028 && yearOfDay (ymd 2028 3 1) == 2028) = true ∧
    -- 1. F1 (NewEq / startup 350k->395k / VehicleOver / Only41 / Only21): opening estimate required even for exclusive Art. 292 startups!
    (match evalArt310DomesticSmallEnterpriseExemptionAndTurnover true true none false false false 39500000 0 0 0 0 0 0,
           evalArt310DomesticSmallEnterpriseExemptionAndTurnover true true (some 35000000) false false false 39500000 0 0 0 0 0 0,
           evalArt310DomesticSmallEnterpriseExemptionAndTurnover true true (some 39500000) false false false 39500000 0 0 0 0 0 0,
           evalArt310DomesticSmallEnterpriseExemptionAndTurnover true false none false false true 40000000 0 0 0 0 0 0,
           evalArt310DomesticSmallEnterpriseExemptionAndTurnover true true none false true false 0 0 20000000 0 0 0 0,
           evalArt310DomesticSmallEnterpriseExemptionAndTurnover true true (some 39500000) false true false 0 0 20000000 0 0 0 0,
           evalArt310DomesticSmallEnterpriseExemptionAndTurnover true false none false true false 0 0 50000000 0 0 0 0 with
      | .blocked (.missing [.inputFact "declared_startup_estimate_art310_4_lei" []]), .value oStartOk, .value oStartFail, .value oVehOver,
        .blocked (.missing [.inputFact "declared_startup_estimate_art310_4_lei" []]), .value oOnly21, .value oExclNonStart =>
          oStartOk.taxpayerEligibleForDomesticSmallEnterpriseArt310_1 == true && oStartOk.exceeds395kCeiling == false &&
          oStartOk.startupEstimateFailsStrictArt310_4Below395k == some false &&
          oStartFail.taxpayerEligibleForDomesticSmallEnterpriseArt310_1 == false && oStartFail.exceeds395kCeiling == false &&
          oStartFail.startupEstimateFailsStrictArt310_4Below395k == some true &&
          oStartFail.inputVatDeductionPermittedArt310_10a == none && oStartFail.showingVatOnInvoicesPermittedArt310_10b == none &&
          oVehOver.taxpayerEligibleForDomesticSmallEnterpriseArt310_1 == false &&
          oVehOver.inputVatDeductionPermittedArt310_10a == none && oVehOver.showingVatOnInvoicesPermittedArt310_10b == none &&
          oOnly21.taxpayerEligibleForDomesticSmallEnterpriseArt310_1 == false && oOnly21.queriedTransactionExemptUnderSmallEnterprise == false &&
          oExclNonStart.taxpayerEligibleForDomesticSmallEnterpriseArt310_1 == true && oExclNonStart.exceeds395kCeiling == false
      | _, _, _, _, _, _, _ => false) = true ∧
    -- 2. F2 (OG 22/2025 Art. III(1),(2),(5),(6)): August11 asks 310108, July 300k -> earlier text and OG 22/2025 art. III, dual August -> dedicated Sep 10 action (incl. re-entry)!
    (match evalArt310LateRegistrationDeregistrationAndReentry
            (.deregistrationToSmallEnterpriseArt310_7_and_9 30000001 35000000 .monthly 2025 9 2 none none none (some false) none),
          evalArt310LateRegistrationDeregistrationAndReentry
            (.deregistrationToSmallEnterpriseArt310_7_and_9 30000001 35000000 .monthly 2025 9 2 none none none (some false) (some .incorporatedBefore2025RegBySep1For300kArtIII_2)),
          evalArt310LateRegistrationDeregistrationAndReentry
            (.deregistrationToSmallEnterpriseArt310_7_and_9 30000000 35000000 .monthly 2025 9 2 none none none (some false) none),
          evalArt310LateRegistrationDeregistrationAndReentry
            (.lateRegistrationRegularizationArt310_6s1_to_6s3 false false (ymd 2025 8 31) 500000 100000 none),
          evalArt310LateRegistrationDeregistrationAndReentry
            (.lateRegistrationRegularizationArt310_6s1_to_6s3 false false (ymd 2025 8 31) 500000 100000 (some false)),
          evalArt310LateRegistrationDeregistrationAndReentry
            (.lateRegistrationRegularizationArt310_6s1_to_6s3 true false (ymd 2025 8 31) 500000 100000 (some true)),
          evalArt310LateRegistrationDeregistrationAndReentry
            (.reentryAfterSmallEnterpriseDeregistrationArt310_8 (ymd 2025 8 31) 40000000 none),
          evalArt310LateRegistrationDeregistrationAndReentry
            (.reentryAfterSmallEnterpriseDeregistrationArt310_8 (ymd 2025 8 31) 40000000 (some true)),
          evalArt310s2InboundEuSmallEnterpriseInRomania true 50000 102000 10000000 20000000
            (some true) (some (ymd 2025 8 20)) (.eu100kCeilingExceededArt310_2_3a (ymd 2026 7 14)) with
      | .blocked (.missing [.inputFact "sc_deregistration_to_small_enterprise_art310_7_and_9_og22_transitional2025_cohort" []]), .value oSepNA, .value oSepOK,
        .blocked (.missing [.inputFact "sc_late_registration_regularization_art310_6s1_to_6s3_crossed_legacy300k_ceiling_in_august2025_not_before_art_iii_1" []]), .blocked (.missing [.historicalText 310 1, .transitionalAct 222025]), .value oAugSep10,
        .blocked (.missing [.inputFact "sc_reentry_after_small_enterprise_deregistration_art310_8_crossed_legacy300k_ceiling_in_august2025_not_before_art_iii_1" []]), .value oReentrySep10, .value oPostBr =>
          oSepNA.action == .deregistrationIneligibleCeilingExceeded &&
          oSepOK.action == .deregistrationRequestEligibleArt310_7 &&
          oAugSep10.action == .exOfficioRegistrationOg22ArtIII_1Sep10 &&
          oAugSep10.effectiveRegistrationOrCancellationDay == some (ymd 2025 9 10) &&
          oReentrySep10.action == .reentryRegistrationOg22ArtIII_1Sep10 &&
          oReentrySep10.effectiveRegistrationOrCancellationDay == some (ymd 2025 9 10) &&
          oPostBr.status == .ceasedOnCeilingBreachDayArt310_2_3ab &&
          oPostBr.exemptionCommencementDay == some (ymd 2025 8 20) &&
          oPostBr.cessationEffectiveDay == some (ymd 2026 7 14)
      | _, _, _, _, _, _, _, _, _ => false) = true ∧
    -- 3. F3/F4/F5/F7 (VolOut3, Q3, Qlarge, Quarter101, Annual101, UpdYear2, UpdYear0, NameOnly, NotRoNoFx, PriorNoFx, FailNoFx)
    (match evalArt310s1OutboundEuSmallEnterpriseScheme
            (.updateCessationBreachAndDeactivationArt310_1_8_16_17
              .voluntaryWithdrawalByTaxpayerArt310_1_17c 2026 3 20 false none),
          evalArt310s1OutboundEuSmallEnterpriseScheme
            (.quarterlyReportArt310_1_13_15 2026 3 5 1 (some 5) false none (some true) (some true) none),
          evalArt310s1OutboundEuSmallEnterpriseScheme
            (.quarterlyReportArt310_1_13_15 2026 3 10 100000 (some 5) false none (some true) (some true) none),
          evalArt310s1OutboundEuSmallEnterpriseScheme
            (.quarterlyReportArt310_1_13_15 2026 3 5 100000 none false none (some true) (some true) none),
          evalArt310s1OutboundEuSmallEnterpriseScheme
            (.quarterlyReportArt310_1_13_15 2026 3 10 100000 (some 5) false none (some true) (some true) (some (ymd 2026 8 10))),
          evalArt310s1OutboundEuSmallEnterpriseScheme
            (.euTurnoverAndPriorNotificationArt310_1_2_to_7_9_15 true false 5 100000 0 0 0 none 20000
              (some true) none none none none false false none none none none),
          evalArt310s1OutboundEuSmallEnterpriseScheme
            (.euTurnoverAndPriorNotificationArt310_1_2_to_7_9_15 true false 0 40000 0 0 0 none 20000
              (some true) (some false) none (some false) none true true (some true) (some true) (some false) (some true)),
          evalArt310s1OutboundEuSmallEnterpriseScheme
            (.euTurnoverAndPriorNotificationArt310_1_2_to_7_9_15 true false 0 40000 0 0 0 none 20000
              (some true) (some false) none (some false) none true true (some true) (some true) none none),
          evalArt310s1OutboundEuSmallEnterpriseScheme
            (.euTurnoverAndPriorNotificationArt310_1_2_to_7_9_15 true false 0 40000 0 0 0 none 20000
              (some true) (some false) none (some false) none false false none (some true) none none),
          evalArt310s1OutboundEuSmallEnterpriseScheme
            (.euTurnoverAndPriorNotificationArt310_1_2_to_7_9_15 true false 100000 10000 0 0 0 none 120000
              none none none none none false false none none none none) with
      | .value oVol3, .value oQ3, .value oQlarge, .value oQ101, .value oQlargeDated,
        .value oAnn101, .value oUpdYear2Ok,
        .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_uncovered_current_period_per_ms_turnover_to_update_disclosed_opanaf2509_pt22" []]),
        .blocked (.missing [.inputFact "sc_eu_turnover_and_prior_notification_art310_1_2_to_7_9_15_per_member_state_prior_and_pre_notif_turnover_disclosed_art310_1_3cd" []]),
        .value oPriorFx =>
          oVol3.decision == .voluntaryWithdrawalRemoveExImmediatelyQuarterlyCessationArt310_1_8_17c &&
          oVol3.voluntaryCessationEffectiveDay == some (ymd 2026 5 1) &&
          oVol3.removesExSuffixImmediately == true &&
          oQ3.decision == .quarterlyReportValidStrictCalendarDeadline &&
          oQ3.zeroValueReportingRequiredWhenNoSupplies == true &&
          oQ3.quarterlyReportStrictDueDay == some (ymd 2026 10 31) &&
          oQlarge.decision == .quarterlyReportSignalsEu100kBreachFinalReportArt310_1_16 &&
          oQlarge.quarterlyReportStrictDueDay == none &&
          oQlarge.removesExSuffixImmediately == true &&
          oQlarge.missingFacts == [.inputFact "sc_quarterly_report_art310_1_13_15_eu100k_breach_crossing_day_if_exceeded_art310_1_16_date" []] &&
          oQ101.decision == .quarterlyReportSignalsEu100kBreachFinalReportArt310_1_16 &&
          oQ101.quarterTotalEuTurnoverEur == none && oQ101.quarterlyReportStrictDueDay == none &&
          oQlargeDated.euBreach15WorkingDayDeadline == some (ymd 2026 8 31) &&
          oQlargeDated.missingFacts == [] &&
          oAnn101.decision == .ineligibleNotEstablishedOrEu100kExceeded && oAnn101.annualEuTurnoverCurrentYearEur == none &&
          oUpdYear2Ok.decision == .priorNotificationUpdateValidConfirmExistingExCode &&
          oUpdYear2Ok.exCodeFormat == some .romanianFiscalIdCodePlusEx &&
          oUpdYear2Ok.waivesDuplicateHistoricalDisclosureArt310_1_9 == true &&
          oPriorFx.decision == .ineligibleNotEstablishedOrEu100kExceeded && oPriorFx.annualEuTurnoverCurrentYearEur == none
      | _, _, _, _, _, _, _, _, _, _ => false) = true ∧
    -- 4. F6 (CurrentZero, PriorZero, EarlyBoth -> 310207, InBothEu -> 310202, same-year both -> earlier, InNoBre -> 310203, CommOnly -> 310204)
    (match evalArt310s2InboundEuSmallEnterpriseInRomania true 50000 0 10000000 5000000 (some true) (some (ymd 2026 1 20)) .noneActive,
          evalArt310s2InboundEuSmallEnterpriseInRomania true 0 50000 5000000 10000000 (some true) (some (ymd 2026 1 20)) .noneActive,
          evalArt310s2InboundEuSmallEnterpriseInRomania true 100000 102000 39500000 39600000 (some true) (some (ymd 2025 8 20))
            (.bothCeilingsExceededArt310_2_3ab (ymd 2025 12 15) (ymd 2026 7 22)),
          evalArt310s2InboundEuSmallEnterpriseInRomania true 50000 102000 10000000 39600000 (some true) (some (ymd 2026 1 20))
            (.eu100kCeilingExceededArt310_2_3a (ymd 2026 7 22)),
          evalArt310s2InboundEuSmallEnterpriseInRomania true 50000 102000 10000000 39600000 (some true) (some (ymd 2025 8 20))
            (.bothCeilingsExceededArt310_2_3ab (ymd 2026 7 22) (ymd 2026 7 2)),
          evalArt310s2InboundEuSmallEnterpriseInRomania true 50000 100001 10000000 10000000 (some true) (some (ymd 2026 1 20)) .noneActive,
          evalArt310s2InboundEuSmallEnterpriseInRomania true 50000 50000 10000000 10000000 (some true) none
            (.voluntaryNoticeToEstablishmentMsArt310_2_3c 2026 3 15) with
      | .blocked (.conflict 310206 310206), .blocked (.conflict 310206 310206),
        .blocked (.conflict 310207 310207), .blocked (.missing [.inputFact "cessation_event" []]), .value oBoth,
        .blocked (.missing [.inputFact "cessation_event" []]), .blocked (.missing [.inputFact "ex_code_communicated_or_confirmed_date" []]) =>
          oBoth.status == .ceasedOnCeilingBreachDayArt310_2_3ab &&
          oBoth.exemptionCommencementDay == some (ymd 2025 8 20) &&
          oBoth.cessationEffectiveDay == some (ymd 2026 7 2)
      | _, _, _, _, _, _, _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art310_310s2_SmallEnterprise
