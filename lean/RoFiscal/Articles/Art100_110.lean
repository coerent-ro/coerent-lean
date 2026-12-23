-- ABOUTME: Gold-layer formalization of Fiscal Code Arts. 100, 101, 105, 106, 107, and 110 (Title IV).
-- ABOUTME: Covers private pension funds (lump-sum & instalments), pension non-monthly/arrears/survivor/court-award tax, Art. 105 exemptions, agricultural norms/calamities/associations, and prize/gambling withholding obligations & deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Articles.Art94_97
import RoFiscal.Articles.Art168
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Investment

namespace RoFiscal.Articles.CapitalGains

open RoFiscal.Core

/-- First day of the flat rate of `Art. 101(2)`, as amended by `OUG nr. 11/2025 Art. I pct. 1`
    (`amendment_events.jsonl`, `id_parA1000505399`: "la 13-03-2025, Articolul 101 ... a fost modificat"). -/
def pensionFlatRateFrom : Day := ymd 2025 3 13

export RoFiscal.Articles.Art168 (pensionCassDeductionBani evalPensionCassApplies isPensionCassApplicableOn)

/-- The first covered day of the pension rules, the first step of `pensionIncomeTaxRate`. -/
def pensionCoveredFrom : Day := RoFiscal.Parameters.Investment.pensionIncomeTaxRate.earliest.first

/-- The fact whether a pension taxed under the wording of `Art. 101(2)` before `pensionFlatRateFrom` has a
    non-contributory part. -/
def fkPensionNonContributoryPart : FactKey := .transitionalAct 10102001

/-- A pension with a non-contributory part taxed under the wording of `Art. 101(2)` before
    `pensionFlatRateFrom`. -/
def scopePensionNonContributoryTiers : Nat := 10102

/-- The regime of `Art. 101(2)` on `regimeDay`, the day whose law taxes the pension. Before
    `pensionFlatRateFrom` the stored wording of `2025-01-01` taxes a pension "determinat ca urmare a
    aplicării principiului contributivității" at `10%` (lit. a)), and its non-contributory part progressively
    at `10%`, `15%` and `20%` against the average net and gross wage "utilizat la fundamentarea bugetului
    asigurărilor sociale de stat" (lit. b) and c)). The corpus does not hold that budget law, so a
    non-contributory part blocks, and a pension without one computes as on later days. That wording also
    deducts "plafonul de venit neimpozabil lunar de 2.000 de lei", while `Art. 100(1)`, amended later on
    `2024-10-01`, sets "sumei neimpozabile lunare de 3.000 lei", and `Art. 100(2)-(5)` call it the "plafon de
    venit neimpozabil stabilit conform prevederilor alin. (1)". The rules deduct the `3,000 lei`. -/
def pensionRegimeVerdict (regimeDay : Day) (nonContributoryPart : Option Bool) : Verdict Unit :=
  if regimeDay < pensionFlatRateFrom then
    match nonContributoryPart with
    | some false => .value ()
    | some true => .blocked (.outOfScope scopePensionNonContributoryTiers)
    | none => .blocked (.missing [fkPensionNonContributoryPart])
  else .value ()

/-- On and after `pensionFlatRateFrom` no answer about a non-contributory part is needed. -/
theorem pensionRegimeVerdict_flat (d : Day) (h : pensionFlatRateFrom ≤ d) (nc : Option Bool) :
    pensionRegimeVerdict d nc = .value () := by
  unfold pensionRegimeVerdict
  simp [Int.not_lt.mpr h]

/-- The "plafonul de venit neimpozabil lunar de 2.000 de lei" that the wording of `Art. 101(2)` stored for
    `2025-01-01` deducts in each of its branches, in bani. It is read only before `pensionFlatRateFrom`. -/
def pensionArt101NonTaxableCeilingExactBani : Rat := 200000

/-- `pensionRegimeVerdict` on `regimeDay`, skipped only where the pension bears no income tax under both
    allowances that the wording before `pensionFlatRateFrom` names, `2,000 lei` in `Art. 101(2)` and
    `3,000 lei` in `Art. 100(1)`. `taxedMonthExactBani` is the monthly pension that `Art. 101(2)` taxes after CASS,
    and `0` for a disability (`Art. 60 pct. 1(c)`). At most `pensionArt101NonTaxableCeilingExactBani` it owes no tax
    under either allowance. Above it the tax depends on the regime and on which allowance applies, so the
    regime is asked. From `pensionFlatRateFrom` nothing is asked. -/
def pensionRegimeFor (regimeDay : Day) (taxedMonthExactBani : Rat) (nonContributoryPart : Option Bool) :
    Verdict Unit :=
  if taxedMonthExactBani ≤ pensionArt101NonTaxableCeilingExactBani then .value ()
  else pensionRegimeVerdict regimeDay nonContributoryPart

/-- A pension right of the month of `monthDay` above the deduction of `Art. 157^6` waits for an act where no stored
    one settles its CASS (`Art168.evalPensionCassApplies`, from January 2029), and with it the income tax, which
    `Art. 100(1)` computes after CASS. A right within the deduction and a recipient exempt under `Art. 154` owe none
    on either reading. -/
def evalPensionCassSettled (monthDay : Day) (rightExactBani : Rat) (cassExempt : Bool) : Verdict Unit :=
  (evalPensionCassApplies monthDay
    (cassExempt || decide (rightExactBani ≤ (pensionCassDeductionBani monthDay : Rat)))).map fun _ => ()

/-- `evalPensionCassSettled` around `2029-01-01`: every earlier month is settled, and a later one waits for an act
    only for a right above `3,500 lei` whose recipient is not exempt. -/
theorem pension_cass_settled_by_day (d : Day) (grossBani : Int) (cassExempt : Bool) :
    (d < ymd 2029 1 1 → evalPensionCassSettled d grossBani cassExempt = .value ()) ∧
    (ymd 2029 1 1 ≤ d → cassExempt = true ∨ grossBani ≤ 350000 →
      evalPensionCassSettled d grossBani cassExempt = .value ()) ∧
    (ymd 2029 1 1 ≤ d → cassExempt = false → 350000 < grossBani →
      evalPensionCassSettled d grossBani cassExempt =
        .blocked (.pendingAct "pensionCassDeduction" (ymd 2029 1 1))) := by
  have hded : ymd 2029 1 1 ≤ d → pensionCassDeductionBani d = 350000 := by
    intro h
    have h28 : ymd 2028 1 1 ≤ d := Int.le_trans (by decide) h
    simp [pensionCassDeductionBani, Schedule.stepOn, RoFiscal.Parameters.Investment.pensionCassDeduction, h28]
  have hon : ymd 2029 1 1 ≤ d →
      RoFiscal.Parameters.Investment.pensionCassDeduction.on d = .pendingAct (ymd 2029 1 1) := by
    intro h
    have hnot : ¬ d < ymd 2025 8 1 := Int.not_lt.mpr (Int.le_trans (by decide) h)
    simp [Schedule.on, RoFiscal.Parameters.Investment.pensionCassDeduction, hnot, h]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hopen : ¬ ymd 2029 1 1 ≤ d := Int.not_le.mpr h
    unfold evalPensionCassSettled evalPensionCassApplies Schedule.on
    by_cases h25 : d < ymd 2025 8 1
    · simp [RoFiscal.Parameters.Investment.pensionCassDeduction, h25, Verdict.map]
    · simp [RoFiscal.Parameters.Investment.pensionCassDeduction, h25, hopen, Verdict.map]
  · intro h howes
    have hnone : (cassExempt || decide ((grossBani : Rat) ≤ (pensionCassDeductionBani d : Rat))) = true := by
      rcases howes with hex | hle
      · simp [hex]
      · rw [hded h]
        have hle' : (grossBani : Rat) ≤ ((350000 : Nat) : Rat) := Rat.intCast_le_intCast.mpr hle
        rw [decide_eq_true hle', Bool.or_true]
    simp [evalPensionCassSettled, evalPensionCassApplies, hon h, hnone, Verdict.map]
  · intro h hex hgt
    have howes : (cassExempt || decide ((grossBani : Rat) ≤ (pensionCassDeductionBani d : Rat))) = false := by
      rw [hded h, hex]
      have hlt : ((350000 : Nat) : Rat) < (grossBani : Rat) := Rat.intCast_lt_intCast.mpr hgt
      rw [decide_eq_false (Rat.not_le.mpr hlt), Bool.or_false]
    simp only [evalPensionCassSettled, evalPensionCassApplies, hon h, howes]
    rfl

/-- All 16 statutory plant categories from the `Art. 105(2)` non-taxable table. -/
inductive PlantCategory where
  | cereals | oilseeds | potatoes | sugarBeet | tobacco | hopsBearing | fieldVegetables
  | protectedVegetables | grainLegumes | orchardsBearing | vineyardsBearing | fruitShrubs
  | flowersOrnamentals | medicinalAromatic | strawberries | fodderCrops
deriving DecidableEq, Repr

/-- Exact `Art. 105(2)` non-taxable surface limits in ares (`1 ha = 100 ares`). -/
def plantExemptLimitAres : PlantCategory → Nat
  | .cereals             => 200
  | .oilseeds            => 200
  | .potatoes            => 200
  | .sugarBeet           => 200
  | .tobacco             => 100
  | .hopsBearing         => 200
  | .fieldVegetables     => 50
  | .protectedVegetables => 20
  | .grainLegumes        => 150
  | .orchardsBearing     => 150
  | .vineyardsBearing    => 100
  | .fruitShrubs         => 100
  | .flowersOrnamentals  => 30
  | .medicinalAromatic   => 200
  | .strawberries        => 100
  | .fodderCrops         => 200

/-- All 7 statutory livestock / beekeeping categories from the `Art. 105(2)` non-taxable table. -/
inductive AnimalCategory where
  | cows | buffaloes | sheep | goats | pigs | bees | poultry
deriving DecidableEq, Repr

/-- Exact `Art. 105(2)` non-taxable livestock / hive limits (`sheep = 50`, `goats = 25`). -/
def animalExemptLimitCount : AnimalCategory → Nat
  | .cows      => 2
  | .buffaloes => 2
  | .sheep     => 50
  | .goats     => 25
  | .pigs      => 6
  | .bees      => 75
  | .poultry   => 100

/-- Statutory annual exemption cap for timber from own forests (`Art. 105(1)(a)`): `20 mc/yr`. -/
def ownForestTimberExemptLimitMc : Nat := 20

def isOwnForestTimberExempt (ownedByTaxpayer : Bool) (volumeMc : Nat) : Bool :=
  ownedByTaxpayer && decide (volumeMc ≤ ownForestTimberExemptLimitMc)

/-- Statutory disaster / epizootic damage threshold (`Art. 106(5)`): strictly `> 30%`. -/
def agriculturalCalamityThresholdPct : Nat := 30

/-- Exact `Rat` calamity multiplier (`Art. 106(5),(9)`). -/
def agriculturalCalamityMultiplier (attestedDamagePct : Nat) : Rat :=
  if agriculturalCalamityThresholdPct < attestedDamagePct then
    ((100 - min 100 attestedDamagePct : Nat) : Rat) / 100
  else 1

/-- Input facts for a single prize (`Art. 108(1)-(2), 109, 110(1),(4)(a)`). Zero defaults!
    `isArt108_2ExcludedMaterialOrDiscount` is `true` ONLY for `Art. 108(2)` promotional materials, leaflets,
    samples, bonus points, or commercial price discounts (NOT taxable `Art. 108(1)` product-promotion cash/goods prizes).
    `none` is asked after the income year has been tested. -/
structure PrizeFacts where
  isArt108_2ExcludedMaterialOrDiscount : Option Bool
  grossPrizeBani : Int
deriving DecidableEq, Repr

/-- The fact whether a prize is a material or a discount that `Art. 108(2)` excludes. -/
def fkPrizeArt108Exclusion : FactKey := .transitionalAct 10802002

structure PrizeTaxResult where
  taxableExcessBani : Int
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Gold entrypoint (`Div 10` resolved): prize withholding tax (`Art. 108(2)` exclusion), at the rate of
    `prizeIncomeTaxRate` on the part above `prizeNonTaxableAmount` (`Art. 110(1)`, `(4)(a)`) for the income year.
    A year before the schedules start blocks with `.beforeCoverage`, before the `Art. 108(2)` fact is asked.
    A prize within the non-taxable amount bears no tax without that question. -/
def evalPrize (incomeYear : Nat) (f : PrizeFacts) : Verdict PrizeTaxResult :=
  let day := ymd incomeYear 1 1
  (RoFiscal.Parameters.Investment.prizeIncomeTaxRate.eval day).bind fun rate =>
  (RoFiscal.Parameters.Investment.prizeNonTaxableAmount.eval day).bind fun (threshold : Nat) =>
  let untaxed : PrizeTaxResult :=
    { taxableExcessBani := 0, taxExactBani := 0, taxArt66RoundedBani := 0, channel := .exemptZero }
  if f.grossPrizeBani ≤ threshold then .value untaxed
  else
  match f.isArt108_2ExcludedMaterialOrDiscount with
  | none => .blocked (.missing [fkPrizeArt108Exclusion])
  | some excluded =>
  .value <|
  if excluded then untaxed
  else
    let excess := f.grossPrizeBani - threshold
    let tax := rate.exactBani excess
    { taxableExcessBani := excess
      taxExactBani := tax
      taxArt66RoundedBani := roundArt66HalfDownRat tax
      channel := .withholdingMonthly25 }

/-- Gambling income categories (`Art. 110(2), (2^1), (2^2), (4)(b)`). -/
inductive GamblingKind where
  | general
  | onlineWithdrawal
  | casinoPokerSlotScratch
deriving DecidableEq, Repr

def gamblingBracket1Bani : Int := 1000000
def gamblingBracket2Bani : Int := 6675000
/-- The barem of `Art. 110(2)` in force on a payment day: the rate of the first bracket and the fixed
    amounts in bani of the second and the third bracket. -/
structure GamblingBarem where
  firstBracketRate : Rate
  secondBracketBaseBani : Int
  thirdBracketBaseBani : Int
deriving DecidableEq

/-- The barem of `Art. 110(2)` in force on `d`, read from `gamblingFirstBracketTaxRate`,
    `gamblingSecondBracketBaseAmount` and `gamblingThirdBracketBaseAmount`. `Legea nr. 141/2025` art. VII
    alin. (1) lit. b) applies its barem to payouts "plătite începând cu data de 1 august 2025". A day before
    the first stored step blocks with `.beforeCoverage`. -/
def evalGamblingBarem (d : Day) : Verdict GamblingBarem :=
  (RoFiscal.Parameters.Investment.gamblingFirstBracketTaxRate.eval d).bind fun rate =>
  (RoFiscal.Parameters.Investment.gamblingSecondBracketBaseAmount.eval d).bind fun (second : Nat) =>
  (RoFiscal.Parameters.Investment.gamblingThirdBracketBaseAmount.eval d).map fun (third : Nat) =>
    { firstBracketRate := rate, secondBracketBaseBani := second, thirdBracketBaseBani := third }

/-- General gambling tax of `Art. 110(2)` on one gross payout under the barem `b`. -/
def gamblingGeneralTax (b : GamblingBarem) (grossBani : Int) : Rat :=
  if grossBani ≤ 0 then 0
  else if grossBani ≤ gamblingBracket1Bani then
    b.firstBracketRate.exactBani grossBani
  else if grossBani ≤ gamblingBracket2Bani then
    (b.secondBracketBaseBani : Rat) + rate20Pct.exactBani (grossBani - gamblingBracket1Bani)
  else
    (b.thirdBracketBaseBani : Rat) + rate40Pct.exactBani (grossBani - gamblingBracket2Bani)

/-- Input facts for a gambling payout (`Art. 110`). Zero defaults! `kind = none` is asked after the
    payment day has been tested. -/
structure GamblingFacts where
  payDay : Day
  kind : Option GamblingKind
  grossPayoutBani : Int
deriving DecidableEq, Repr

/-- The fact which kind of gambling a payout comes from (`Art. 110(2), (2^1), (2^2)`). -/
def fkGamblingKind : FactKey := .transitionalAct 11002001

structure GamblingTaxResult where
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  netExactBani : Rat
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Exact `Rat` gambling withholding tax (`Art. 110(2),(2^1),(2^2),(4)(b)`) under the barem `b`. -/
def gamblingTaxExact (b : GamblingBarem) (kind : GamblingKind) (grossBani : Int) : Rat :=
  match kind with
  | .general | .onlineWithdrawal => gamblingGeneralTax b grossBani
  | .casinoPokerSlotScratch =>
      if grossBani ≤ gamblingBracket2Bani then 0
      else gamblingGeneralTax b grossBani - (b.thirdBracketBaseBani : Rat)

/-- Gold entrypoint: gambling withholding tax & net payout (`Art. 110`) under the barem in force on the
    payment day. A payment day before coverage blocks with `.beforeCoverage`. -/
def evalGambling (f : GamblingFacts) : Verdict GamblingTaxResult :=
  (evalGamblingBarem f.payDay).bind fun b =>
  match f.kind with
  | none => .blocked (.missing [fkGamblingKind])
  | some kind =>
  .value <|
    let tax := gamblingTaxExact b kind f.grossPayoutBani
    { taxExactBani := tax
      taxArt66RoundedBani := roundArt66HalfDownRat tax
      netExactBani := (f.grossPayoutBani : Rat) - tax
      channel := if tax == 0 then .exemptZero else .withholdingMonthly25 }

end RoFiscal.Articles.CapitalGains

namespace RoFiscal.Articles.Art100_110

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-!
## 1. Pinned Statutory Citations (`T05` — Fiscal Code 2026-12-10 Snapshot)

All 42 active paragraphs across Arts. 100(1)-(5), 101(1)-(6), 105(1)-(5),
106(1)-(9), 107(1)-(9), and 110(1)-(6), verified against `RoFiscal.Generated.CF.T05.tree`.
-/

private def art100_110_t05_cites : List Cite := [
  -- Art. 100(1)-(5)
  { art := 10000, para := 100, textSha := 0xd82eabc3a94f9e32bebc27678d88edee9c13c186c9ede9d53d89f9b40dcd2028 },
  { art := 10000, para := 200, textSha := 0xb2fc1b3ed38535862cd1cee6e164cbfa06e543e169c6265fbd0d2758fe677d67 },
  { art := 10000, para := 300, textSha := 0xb1a8fe2ecca162a11b8e654b8dc4a99798f4864230d5dfb9cf4a4e2dea6a7f4a },
  { art := 10000, para := 400, textSha := 0x5864bd7696d329df4761f2904c3edf7a4873e7261d132cea45e4059402e30ed3 },
  { art := 10000, para := 500, textSha := 0x9e119a4f1ba6c3f8b73667270d676e9da62cc16c3d3436b746a009efcabf8b0a },
  -- Art. 101(1)-(6)
  { art := 10100, para := 100, textSha := 0xde065b4f7a04e72b18f40e5b9fb51d204a67bdb963285038a547a163aa15c6f1 },
  { art := 10100, para := 200, textSha := 0xd7025aa19ef4fed313c41db7f2a8ee78ccd8be9f03f62e5de86f517418a6c162 },
  { art := 10100, para := 300, textSha := 0x889aa10c57ccf381fc00eecde3506f21f0a5ad85e3a55a84739f8bba0300727e },
  { art := 10100, para := 400, textSha := 0x02dac59e71a5dd4ec910ea5c7c74b515e97950a2d5ee811aca4a44b802484948 },
  { art := 10100, para := 500, textSha := 0x69a00d007c8a3c8673a0c3c37de242a76d464cb3bef73711e01d5d3eb873de92 },
  { art := 10100, para := 600, textSha := 0x81fc4becde1211874a90abf3da3abb0b3fd69a1c0fd836f0c7971f1a82317e26 },
  -- Art. 105(1)-(5)
  { art := 10500, para := 100, textSha := 0x5fbc754ca502ecde75bad25ec23a2f37490df4a36d4a473f3f3819abba988799 },
  { art := 10500, para := 200, textSha := 0x26f97ac1ccc997e2673d92a0675b2b3ceb40816b92d1fce4ed1f1b4337426d00 },
  { art := 10500, para := 300, textSha := 0x24d0704190e73aed7be6a172f8c892afbd04ca3d27af3d08a8be2d97b5b0020a },
  { art := 10500, para := 400, textSha := 0x843abe5e51c53608c0f2c7f6a19fc2e349c756347eda2d5c8c27449a2895481c },
  { art := 10500, para := 500, textSha := 0x0c55a3405cad8130247db9f9266cf1f2bef6aaf6623a79e3f68909a54e59ecdc },
  -- Art. 106(1)-(9)
  { art := 10600, para := 100, textSha := 0x66989e09f45ceac2ec5a859684f69576e38e899ba73210190c1840fcd02722f6 },
  { art := 10600, para := 200, textSha := 0x78d8742a4bbda7d435b2c933a8e73295155992dfa49931f5cf5e9f9cf0c6ae9f },
  { art := 10600, para := 300, textSha := 0x5df35b2661973f49b599db3c854a8d2f13f0a56fa689f1bab68578ca0e2b4ed5 },
  { art := 10600, para := 400, textSha := 0xc13090f033b684a9c3f91cc4c51d046e6e10d7c39ea3a1f961490fef29a1432d },
  { art := 10600, para := 500, textSha := 0xa112f856d57fb014ddfdffcbfb8398000871600aa2732d7086876e8a254427b8 },
  { art := 10600, para := 600, textSha := 0xb686dc1e78272669ea419aeabc2d3dd9f8496654880f0bc2a9f0da79dd0b8433 },
  { art := 10600, para := 700, textSha := 0xbed23351c5c82dda5104e1f6e69a48ddfd4774cf762691dffe9b3219ed624a7f },
  { art := 10600, para := 800, textSha := 0x5ac5c5ab8e4ea00eaf01b3a73c8994164248180b4d9f7b2bed73f2929ef7a8af },
  { art := 10600, para := 900, textSha := 0x1dafe00e38c29afbc9eb7734e4218b59fb5e433b9860683483a1e7d64ab455d8 },
  -- Art. 107(1)-(9)
  { art := 10700, para := 100, textSha := 0x463d8ca84b68dad75903b8572960a7ddc610a877a7340ed079f6aa6d64b73770 },
  { art := 10700, para := 200, textSha := 0x10dcd34cac77ba8afffed657843af470655b32318c233f10a495bed3db236fde },
  { art := 10700, para := 300, textSha := 0xf5c7e64a28e2c9e7791c4f872999056013de12419645d3c814b8c4d451faa4da },
  { art := 10700, para := 400, textSha := 0x6f8139b7065d31495cc712ee17ebd8b621660a51fe4373b8ef0365b22d25a619 },
  { art := 10700, para := 500, textSha := 0x01feccf0e80aef5132d3d4dbd5688634d1c9e986d8d7c617bce9392af26e8421 },
  { art := 10700, para := 600, textSha := 0xbe358959f5495a0feebd34fe16ddec8c450025ce7c0834f3af18599c7081329a },
  { art := 10700, para := 700, textSha := 0xb01c3fa15cd0debd8dc61c07819cc42be728e5085fd73c7811b34434b2b162e3 },
  { art := 10700, para := 800, textSha := 0x1aed3468b730cfeb3f93a38f8c09b14fe92958df35d3b4ac86c9a02907db4115 },
  { art := 10700, para := 900, textSha := 0xa94d56d3112973d21839187f84a3f21e14cd2a43389892df88c2eb1420df7708 },
  -- Art. 110(1)-(6)
  { art := 11000, para := 100, textSha := 0xc36f4cc85a804510cf65722913946b9bdfc638d5ce2ce7828ff6a6aeec319a7e },
  { art := 11000, para := 200, textSha := 0xe1f4851bed085798eb0f0b5e6eb802c9d5a2a40e99f5ef951ffd883d65758896 },
  { art := 11000, para := 201, textSha := 0x475f98f34aa89af980ff6cb486cf07e7b984f2416b1ef863089f8123bcbb247a },
  { art := 11000, para := 202, textSha := 0x99dc914201060ced9da4862bb8018a4a36813a418efbfe644f53b26881b9b3fe },
  { art := 11000, para := 300, textSha := 0xd01f10e5e5b38670d69ab4a636a3348714429c6ab282b6608913eb8980b3af31 },
  { art := 11000, para := 400, textSha := 0x747d3d803727e2274b93e6ac7b9133b855625d205218d1649ca6733d6461a52d },
  { art := 11000, para := 500, textSha := 0x24ac6123670078389877266f8ca1c4be750584d3fc789f4f794682fa13f6da64 },
  { art := 11000, para := 600, textSha := 0x11aad317387533398093a5ae5d5dea19f297887c18b24c6e97a40928986614c8 }
]

theorem art100_110_cites_verified :
    art100_110_t05_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-!
## 2. Typed Blocker Keys, Scope IDs & Conflict Codes
-/

def scopeIdArt105IneligibleTaxpayer : Nat := 1050101
def scopeIdArt105Lease : Nat := 1050301
def scopeIdArt106UnconfirmedNorms : Nat := 1060301
def factKeyArt106Publication : FactKey := .inputFact "inp_norms_published_by_feb5_dgrfp_confirmed" []
def factKeyArt107Allocation (idx : Nat) : FactKey := .inputFact "inp_sources_allocated_exempt_units" [idx]
def clauseIdArt106EmptySources : Nat := 1060101
def clauseIdArt107DisabilityDays : Nat := 1070101
def clauseIdArt107Allocation : Nat := 1070302
def clauseIdArt107AssociationCoop : Nat := 1070902

def factKeyArt105FodderMethodology : FactKey :=
  .inputFact "inp_source_fodder_for_own_livestock_art105_4_madr_methodology_order_complied" []
def factKeyArt107CoopReductionPct  : FactKey := .inputFact "inp_cooperative_norm_reduction_pct" []

def scopeIdArt100IneligibleBeneficiary  : Nat := 1000201
def scopeIdArt101NonFinalJudgment       : Nat := 1010601

def clauseIdArt100EmptyFunds            : Nat := 1000202
def clauseIdArt100Allocation            : Nat := 1000303
def clauseIdArt100DuplicateFundId       : Nat := 1000201
def clauseIdArt100EmptyInstalments      : Nat := 1000301
def clauseIdArt100DuplicateInstalMonth  : Nat := 1000302
def clauseIdArt101EmptyPeriodList       : Nat := 1010301
def clauseIdArt101InvalidMonth          : Nat := 1010302
def clauseIdArt101DuplicateMonth        : Nat := 1010303
def clauseIdArt101ArrearsAfterPayment   : Nat := 1010401
def clauseIdArt101EmptySurvivors        : Nat := 1010501
def clauseIdArt101InflationParts        : Nat := 1010602
def clauseIdArt106InvalidDamagePct      : Nat := 1060501
def clauseIdArt107DuplicateSourceId     : Nat := 1070601
def clauseIdArt107MissingCountyElection : Nat := 1070301
def clauseIdArt107InvalidAssocShares    : Nat := 1070501
def clauseIdArt107InvalidCoopPct        : Nat := 1070901

private def monthlyRemittanceVerdict (paymentDay : Day) : Verdict (Option Day) :=
  let (y, m, _) := Core.dayToYmd paymentDay
  d100DueDateForRegimeVerdict .monthlyWithholding y m

private def hasDuplicatesNat (xs : List Nat) : Bool :=
  let rec go : List Nat → List Nat → Bool
    | [], _ => false
    | x :: rest, seen => if seen.contains x then true else go rest (x :: seen)
  go xs []

private def hasDuplicatesPair (xs : List (Int × Nat)) : Bool :=
  let rec go : List (Int × Nat) → List (Int × Nat) → Bool
    | [], _ => false
    | x :: rest, seen => if seen.contains x then true else go rest (x :: seen)
  go xs []

private def distinctNatCount (xs : List Nat) : Nat :=
  let rec go : List Nat → List Nat → Nat
    | [], seen => seen.length
    | x :: rest, seen => if seen.contains x then go rest seen else go rest (x :: seen)
  go xs []

inductive Art100_110PaymentDestination where
  | stateBudget
  | noneZeroTaxPayable
  | noneNotYetTriggered
deriving DecidableEq, Repr

inductive Art100_110WithholdingTiming where
  | compliantWithheldAtPayment
  | nonCompliantNotWithheldAtPayment
  | unverifiedPaymentTiming
  | notApplicableNoWithholding
deriving DecidableEq, Repr

/-!
## 3. Entrypoint 1 — `evalArt100PrivatePensionFund` (`Arts. 100(2)-(5)`, `Art. 101(2)`, `Art. 157^6`, `CPF Arts. 75 & 155(2)`)
-/

inductive Art100FundKind where
  | pillarIIPrivateLaw411_2004
  | pillarIIIVoluntaryLaw204_2006
  | occupationalLaw1_2020
deriving DecidableEq, Repr

inductive Art100BeneficiaryKind where
  | participant
  | heirOfParticipant
  | ineligibleNonParticipantOrHeir
deriving DecidableEq, Repr

structure Art100MonthlyInstalment where
  payDay : Day
  grossInstalmentBani : Nat
  allocatedNetContributionsBani : Nat
deriving DecidableEq, Repr

inductive Art100PayoutSchedule where
  | lumpSum (payDay : Day) (grossPayoutBani : Nat)
  | monthlyInstalments (instalments : List Art100MonthlyInstalment)
deriving DecidableEq, Repr

structure Art100FundPayoutPlan where
  fundId : Nat
  fundKind : Art100FundKind
  totalNetContributionsBani : Nat
  schedule : Art100PayoutSchedule
deriving DecidableEq, Repr

structure Art100PrivatePensionFacts where
  beneficiaryKind : Art100BeneficiaryKind
  hasSevereOrPronouncedDisability : Bool
  cassExemptArt154 : Bool
  fundPlans : List Art100FundPayoutPlan
deriving DecidableEq, Repr

structure Art100PrivatePensionResult where
  evaluatedFundsCount : Nat
  lumpSumFundsCount : Nat
  instalmentFundsCount : Nat
  applicableArt100Paragraphs : List Nat
  nonTaxableAllowancesGrantedCount : Nat
  totalGrossPayoutsBani : Nat
  totalNetContributionsRecoveredExactBani : Rat
  totalGainAboveContributionsExactBani : Rat
  totalCassDueExactBani : Rat
  totalCassPayableBani : Bani
  totalCassDeductedForPitExactBani : Rat
  totalTaxableBaseExactBani : Rat
  totalPitExactBani : Rat
  totalPitArt66Bani : Bani
  totalNetPayoutExactBani : Rat
  paymentDestination : Art100_110PaymentDestination
  remittanceDueDays : List Day
  latestRemittanceDueDay : Option Day
deriving DecidableEq, Repr

-- A fund payment, monthly entitlement or survivor is a separate rounding unit.
private structure PensionTaxes where
  cass : Rat := 0
  cassDue : Bani := 0
  taxable : Rat := 0
  pit : Rat := 0
  pitDue : Bani := 0

private def PensionTaxes.add (a b : PensionTaxes) : PensionTaxes :=
  ⟨a.cass + b.cass, a.cassDue + b.cassDue, a.taxable + b.taxable, a.pit + b.pit, a.pitDue + b.pitDue⟩

private def PensionTaxes.due (t : PensionTaxes) : Bool := t.pitDue > 0 || t.cassDue > 0

private def pensionTaxes (disability : Bool) (rate : Rate) (preCass cass : Rat) (cassDue : Bani) :
    PensionTaxes :=
  let taxable := if disability then 0 else RatUtil.clampNonneg (preCass - (cassDue : Rat))
  let pit := taxable * rate.toRat
  ⟨cass, cassDue, taxable, pit, roundArt66HalfDownRat pit⟩

private def monthlyTaxes (d : Day) (rate : Rate) (gross preCass : Rat) (disability exempt : Bool) :
    PensionTaxes :=
  let cass := if !exempt && RoFiscal.Articles.CapitalGains.isPensionCassApplicableOn d then
      RatUtil.clampNonneg (gross - (RoFiscal.Articles.CapitalGains.pensionCassDeductionBani d : Rat)) / 10
    else 0
  pensionTaxes disability rate preCass cass (roundArt66HalfDownRat cass)

/-- The non-taxable amount of `Art. 100(1)` in bani and the rate of `Art. 101(2)` in force on `d`, read
    from `pensionNonTaxableMonthlyAmount` and `pensionIncomeTaxRate`. Every caller has tested `d`
    against `pensionCoveredFrom` first. -/
private def pensionTermsOn (d : Day) : Int × Rate :=
  ((RoFiscal.Parameters.Investment.pensionNonTaxableMonthlyAmount.stepOn d).value,
    (RoFiscal.Parameters.Investment.pensionIncomeTaxRate.stepOn d).value)

private def inPaymentCalendar (d : Day) : Bool :=
  holidayTableMinDay ≤ d && d ≤ holidayTableMaxDay

private structure FundTotals where
  gross : Nat := 0
  recovered : Nat := 0
  deducted : Rat := 0
  taxes : PensionTaxes := {}
  deadlines : List Day := []
  payments : Nat := 0

private def fundInstalments (fp : Art100FundPayoutPlan) : Verdict (List Art100MonthlyInstalment) :=
  match fp.schedule with
  | .lumpSum d gross => .value [⟨d, gross, min gross fp.totalNetContributionsBani⟩]
  | .monthlyInstalments rows =>
    let months := rows.map fun i =>
      let (y, m, _) := Core.dayToYmd i.payDay
      (y, m)
    if rows.isEmpty then
      .blocked (.conflict clauseIdArt100EmptyInstalments clauseIdArt100EmptyInstalments)
    else if hasDuplicatesPair months then
      .blocked (.conflict clauseIdArt100DuplicateInstalMonth clauseIdArt100DuplicateInstalMonth)
    else if rows.any (fun i => i.allocatedNetContributionsBani > i.grossInstalmentBani) ||
        (rows.map (·.allocatedNetContributionsBani)).sum > fp.totalNetContributionsBani then
      .blocked (.conflict clauseIdArt100Allocation clauseIdArt100Allocation)
    else .value rows

private def addFundPayment (inp : Art100PrivatePensionFacts) (acc : FundTotals)
    (i : Art100MonthlyInstalment) : Verdict FundTotals :=
  if i.payDay < RoFiscal.Articles.CapitalGains.pensionCoveredFrom then .blocked (.beforeCoverage RoFiscal.Articles.CapitalGains.pensionCoveredFrom)
  else if !inPaymentCalendar i.payDay then .blocked (.missing [.historicalText 139 1])
  else
    Core.Verdict.bind (RoFiscal.Articles.CapitalGains.evalPensionCassSettled i.payDay i.grossInstalmentBani
      inp.cassExemptArt154) fun _ =>
    let gain := i.grossInstalmentBani - i.allocatedNetContributionsBani
    let (allowance, rate) := pensionTermsOn i.payDay
    let preCass := RatUtil.clampNonneg ((gain : Rat) - (allowance : Rat))
    let t := monthlyTaxes i.payDay rate (i.grossInstalmentBani : Rat) preCass
      inp.hasSevereOrPronouncedDisability inp.cassExemptArt154
    Core.Verdict.bind (if t.due then monthlyRemittanceVerdict i.payDay else .value none) fun due =>
    .value {
      gross := acc.gross + i.grossInstalmentBani
      recovered := acc.recovered + i.allocatedNetContributionsBani
      deducted := acc.deducted + RatUtil.minRat preCass (t.cassDue : Rat)
      taxes := acc.taxes.add t
      deadlines := due.toList ++ acc.deadlines
      payments := acc.payments + 1
    }

/-- Art. 100(2)-(5) uses the administrator's allocation for each instalment, even for
    partial schedules. Each fund and instalment has its own allowance and withholding, at the amounts of
    `Art. 100(1)` and `Art. 157^6` in force on its payment day. A payout day before `pensionCoveredFrom` blocks with
    `.beforeCoverage` before any other fact. A payment from January 2029 above the deduction of `Art. 157^6`
    waits for an act, unless its recipient is exempt from CASS (`CapitalGains.evalPensionCassSettled`). -/
def evalArt100PrivatePensionFund (inp : Art100PrivatePensionFacts) : Verdict Art100PrivatePensionResult :=
  let payDays := inp.fundPlans.flatMap fun fp =>
    match fp.schedule with
    | .lumpSum d _ => [d]
    | .monthlyInstalments rows => rows.map (·.payDay)
  if payDays.any (· < RoFiscal.Articles.CapitalGains.pensionCoveredFrom) then .blocked (.beforeCoverage RoFiscal.Articles.CapitalGains.pensionCoveredFrom)
  else if inp.beneficiaryKind == .ineligibleNonParticipantOrHeir then
    .blocked (.outOfScope scopeIdArt100IneligibleBeneficiary)
  else if inp.fundPlans.isEmpty then
    .blocked (.conflict clauseIdArt100EmptyFunds clauseIdArt100EmptyFunds)
  else if hasDuplicatesNat (inp.fundPlans.map (·.fundId)) then
    .blocked (.conflict clauseIdArt100DuplicateFundId clauseIdArt100DuplicateFundId)
  else
    let paragraphs := inp.fundPlans.map fun fp =>
      let base := if fp.fundKind == .pillarIIPrivateLaw411_2004 then 2 else 4
      match fp.schedule with
      | .lumpSum .. => base
      | .monthlyInstalments .. => base + 1
    let lumps := (paragraphs.filter (fun n => n == 2 || n == 4)).length
    let totals : Verdict FundTotals := inp.fundPlans.foldl (fun acc fp =>
      Core.Verdict.bind acc fun prev =>
      Core.Verdict.bind (fundInstalments fp) fun rows =>
      rows.foldl (fun v i => Core.Verdict.bind v fun a => addFundPayment inp a i) (.value prev)) (.value {})
    Core.Verdict.bind totals fun a =>
    .value {
      evaluatedFundsCount := inp.fundPlans.length
      lumpSumFundsCount := lumps
      instalmentFundsCount := inp.fundPlans.length - lumps
      applicableArt100Paragraphs := paragraphs
      nonTaxableAllowancesGrantedCount := a.payments
      totalGrossPayoutsBani := a.gross
      totalNetContributionsRecoveredExactBani := a.recovered
      totalGainAboveContributionsExactBani := (a.gross : Rat) - (a.recovered : Rat)
      totalCassDueExactBani := a.taxes.cass
      totalCassPayableBani := a.taxes.cassDue
      totalCassDeductedForPitExactBani := a.deducted
      totalTaxableBaseExactBani := a.taxes.taxable
      totalPitExactBani := a.taxes.pit
      totalPitArt66Bani := a.taxes.pitDue
      totalNetPayoutExactBani := (a.gross : Rat) - (a.taxes.cassDue : Rat) - (a.taxes.pitDue : Rat)
      paymentDestination := if a.taxes.due then .stateBudget else .noneZeroTaxPayable
      remittanceDueDays := a.deadlines.reverse
      latestRemittanceDueDay := a.deadlines.max?
    }

/-!
## 4. Entrypoint 2 — `evalArt101PensionTaxAndSpecialPayments` (Arts. 100, 101 and 168)
-/

structure Art101YearMonth where
  year : Nat
  month : Nat
  hasSevereOrPronouncedDisability : Bool
  cassExemptArt154 : Bool
deriving DecidableEq, Repr

structure Art101ArrearsMonthEntry where
  entitlementYear : Nat
  entitlementMonth : Nat
  arrearsGrossBani : Nat
  previouslyPaidGrossBani : Nat
  cassExemptArt154 : Bool
  /-- The part of the inflation update that belongs to this month, asked for a court award of several months
      (`evalCourtAwardMonths`). -/
  inflationUpdateBani : Option Nat := none
deriving DecidableEq, Repr

structure Art101Survivor where
  grossShareBani : Nat
  hasSevereOrPronouncedDisability : Bool
  cassExemptArt154 : Bool
deriving DecidableEq, Repr

inductive Art101PensionMode where
  | monthlyRegular (grossPensionBani : Nat) (entitlementDay : Day)
      (hasSevereOrPronouncedDisability cassExemptArt154 : Bool)
  | nonMonthlyPeriodic (totalPaidBani : Nat) (coveredMonths : List Art101YearMonth)
  | retroactiveArrearsNonJudicial (allocatedMonths : List Art101ArrearsMonthEntry)
      (hasSevereOrPronouncedDisability : Bool)
  | survivorPensionIndividualized (survivors : List Art101Survivor) (entitlementDay : Day)
  | courtAwardedPension (judgmentFinalOrEnforceable : Bool) (allocatedMonths : List Art101ArrearsMonthEntry)
      (interestBani : Nat) (inflationUpdateBani : Nat) (hasSevereOrPronouncedDisability : Bool)
deriving DecidableEq, Repr

structure Art101PensionTaxFacts where
  paymentDay : Day
  mode : Art101PensionMode
  taxWithheldAtPaymentDay : Option Bool
  /-- Whether the pension has a non-contributory part, asked only for a pension taxed under the wording of
      `Art. 101(2)` before `pensionFlatRateFrom`. -/
  nonContributoryPart : Option Bool := none
deriving DecidableEq, Repr

structure Art101PensionTaxResult where
  payerObligedToCalculateWithholdPay : Bool
  taxedSeparatelyFromCurrentMonth : Bool
  usesPaymentDateLaw : Bool
  unitsTaxedCount : Nat
  totalGrossBani : Nat
  totalCassExactBani : Rat
  totalCassPayableBani : Bani
  totalTaxableBaseExactBani : Rat
  totalPitExactBani : Rat
  totalPitArt66Bani : Bani
  totalNetPayoutBani : Bani
  taxIsFinalArt101_1_6 : Bool
  withholdingTimingStatus : Art100_110WithholdingTiming
  paymentDestination : Art100_110PaymentDestination
  /-- Deadline of the income tax, or of the CASS when no income tax is due. -/
  remittanceDueDay : Option Day
  /-- Deadline of the CASS. It differs from the deadline of the income tax for a pension of several months paid
      after the last of them: `Art. 168(10)` counts from the month of payment, `Art. 101(1)` from the month for
      which the pension is paid. -/
  cassRemittanceDueDay : Option Day
deriving DecidableEq, Repr

private def evalMonths (paymentDay : Day) (months : List (Int × Nat)) : Verdict Unit :=
  let (y, m, _) := Core.dayToYmd paymentDay
  if months.isEmpty then
    .blocked (.conflict clauseIdArt101EmptyPeriodList clauseIdArt101EmptyPeriodList)
  else if months.any (fun p => p.2 < 1 || p.2 > 12) then
    .blocked (.conflict clauseIdArt101InvalidMonth clauseIdArt101InvalidMonth)
  else if hasDuplicatesPair months then
    .blocked (.conflict clauseIdArt101DuplicateMonth clauseIdArt101DuplicateMonth)
  else if months.any (fun p => p.1 > y || (p.1 == y && p.2 > m)) then
    .blocked (.conflict clauseIdArt101ArrearsAfterPayment clauseIdArt101ArrearsAfterPayment)
  else .value ()

/-- `Art. 101(4)` taxes each month "în conformitate cu reglementările legale în vigoare în luna pentru
    care se acordă drepturile", and `Art. 168(7^2)` takes the CASS of a court award at "cotele de
    contribuții în vigoare în acele perioade", so a month that starts before `pensionCoveredFrom` has no
    stored rule. -/
private def monthsCovered (months : List (Int × Nat)) : Verdict Unit :=
  if months.any (fun p => decide (ymd p.1 p.2 1 < RoFiscal.Articles.CapitalGains.pensionCoveredFrom)) then
    .blocked (.beforeCoverage RoFiscal.Articles.CapitalGains.pensionCoveredFrom)
  else .value ()

/-- The monthly pension that `Art. 101(2)` taxes after CASS, `0` for a disability, as
    `CapitalGains.pensionRegimeFor` reads it. -/
private def taxedMonth (disability : Bool) (gross : Rat) (t : PensionTaxes) : Rat :=
  if disability then 0 else gross - (t.cassDue : Rat)

/-- The CASS of every pension month, given by its day, the whole right of the month and the recipient's `Art. 154`
    exemption, is settled by a stored act or owed on no reading (`CapitalGains.evalPensionCassSettled`). -/
private def evalPensionMonthsSettled (months : List (Day × Rat × Bool)) : Verdict Unit :=
  months.foldl (fun settled (d, right, exempt) => Core.Verdict.bind settled fun _ =>
    RoFiscal.Articles.CapitalGains.evalPensionCassSettled d right exempt) (.value ())

/-- One pension month at the non-taxable amount and the rate in force in that month. -/
private def pensionMonth (d : Day) (gross : Rat) (disability exempt : Bool) : PensionTaxes :=
  let (allowance, rate) := pensionTermsOn d
  monthlyTaxes d rate gross (gross - (allowance : Rat)) disability exempt

/-- The day whose law taxes an arrears month: the payment day when the arrears are taxed by the law of the
    payment day, else the first day of the month. -/
private def arrearsLawDay (paymentLawDay : Option Day) (e : Art101ArrearsMonthEntry) : Day :=
  paymentLawDay.getD (ymd e.entitlementYear e.entitlementMonth 1)

/-- The arrears months as `evalPensionMonthsSettled` reads them: each on its law day, with its whole pension. -/
private def arrearsCassMonths (paymentLawDay : Option Day) (entries : List Art101ArrearsMonthEntry) :
    List (Day × Rat × Bool) :=
  entries.map fun e =>
    (arrearsLawDay paymentLawDay e, (e.previouslyPaidGrossBani : Rat) + e.arrearsGrossBani, e.cassExemptArt154)

/-- The arrears of a month with the inflation update that belongs to it, `partBani` where the month states none. -/
private def Art101ArrearsMonthEntry.withInflation (e : Art101ArrearsMonthEntry) (partBani : Nat := 0) :
    Art101ArrearsMonthEntry :=
  { e with arrearsGrossBani := e.arrearsGrossBani + e.inflationUpdateBani.getD partBani, inflationUpdateBani := none }

/-- The months of a court award as CASS takes them, each with its part of the inflation update. `Art. 155(1) lit. a^2)`
    puts under CASS the pension income "definite conform art. 99", and `Art. 99(1)` includes "sume reprezentând
    actualizarea acestora cu indicele de inflație". Interest is not on that list: `Art. 101(6)` only taxes it. One month
    takes the whole update. Several months need the part of each, unless none of them can owe CASS, even with all of the
    update that is not allocated. A single part that is not stated is what the other parts leave. -/
private def evalCourtAwardMonths (rows : List Art101ArrearsMonthEntry) (inflationBani : Nat) :
    Verdict (List Art101ArrearsMonthEntry) :=
  let stated := (rows.map (·.inflationUpdateBani.getD 0)).sum
  let openBani := inflationBani - stated
  let owesNoCass := rows.all fun e =>
    let monthDay := ymd e.entitlementYear e.entitlementMonth 1
    let mostBani := e.previouslyPaidGrossBani + (e.withInflation openBani).arrearsGrossBani
    e.cassExemptArt154 || mostBani ≤ RoFiscal.Articles.CapitalGains.pensionCassDeductionBani monthDay ||
      RoFiscal.Articles.CapitalGains.evalPensionCassApplies monthDay == .value false
  if stated == inflationBani || owesNoCass && stated < inflationBani then .value (rows.map (·.withInflation))
  else if inflationBani < stated || rows.all (·.inflationUpdateBani.isSome) then
    .blocked (.conflict clauseIdArt101InflationParts clauseIdArt101InflationParts)
  else if (rows.filter (·.inflationUpdateBani.isNone)).length == 1 then .value (rows.map (·.withInflation openBani))
  else .blocked (.missing (rows.zipIdx.filterMap fun (e, idx) =>
    if e.inflationUpdateBani.isNone then
      some (.inputFact "inp_mode_court_awarded_pension_allocated_months_inflation_update_lei" [idx])
    else none))

-- Recalculate the original entitlement, subtracting what was already due, including rounding.
private def arrearsTaxes (paymentLawDay : Option Day) (entries : List Art101ArrearsMonthEntry)
    (disability : Bool) : PensionTaxes :=
  entries.foldl (fun acc e =>
    let d := arrearsLawDay paymentLawDay e
    let before := pensionMonth d e.previouslyPaidGrossBani disability e.cassExemptArt154
    let after := pensionMonth d ((e.previouslyPaidGrossBani : Rat) + e.arrearsGrossBani) disability e.cassExemptArt154
    acc.add ⟨after.cass - before.cass, after.cassDue - before.cassDue,
      after.taxable - before.taxable, after.pit - before.pit, after.pitDue - before.pitDue⟩) {}

/-- The regime of `Art. 101(2)` for each arrears month on its law day, read from the whole pension of the month. -/
private def arrearsRegime (paymentLawDay : Option Day) (entries : List Art101ArrearsMonthEntry)
    (disability : Bool) (nonContributoryPart : Option Bool) : Verdict Unit :=
  entries.foldl (fun v e => Core.Verdict.bind v fun _ =>
    let d := arrearsLawDay paymentLawDay e
    let month : Rat := (e.previouslyPaidGrossBani : Rat) + e.arrearsGrossBani
    RoFiscal.Articles.CapitalGains.pensionRegimeFor d (taxedMonth disability month (pensionMonth d month disability e.cassExemptArt154))
      nonContributoryPart) (.value ())

private def withholdingTiming (due : Bool) (withheld : Option Bool) : Art100_110WithholdingTiming :=
  if !due then .notApplicableNoWithholding
  else match withheld with
    | some true => .compliantWithheldAtPayment
    | some false => .nonCompliantNotWithheldAtPayment
    | none => .unverifiedPaymentTiming

/-- The result of a pension payment whose days have passed the coverage tests. A payment day outside the
    stored holiday calendar blocks here. The income tax is paid by the 25th of the month after `pitMonth`, the CASS by
    the 25th of the month after `cassMonth`. -/
private def pensionResult (inp : Art101PensionTaxFacts) (pitMonth cassMonth : Day) (separate paymentLaw : Bool)
    (units gross : Nat) (t : PensionTaxes) : Verdict Art101PensionTaxResult :=
  if !inPaymentCalendar inp.paymentDay then .blocked (.missing [.historicalText 139 1]) else
  Core.Verdict.bind (if t.cassDue > 0 then monthlyRemittanceVerdict cassMonth else .value none) fun cassDueDay =>
  Core.Verdict.bind (if t.pitDue > 0 then monthlyRemittanceVerdict pitMonth else .value cassDueDay) fun dueDay =>
  .value {
    payerObligedToCalculateWithholdPay := t.due
    taxedSeparatelyFromCurrentMonth := separate
    usesPaymentDateLaw := paymentLaw
    unitsTaxedCount := units
    totalGrossBani := gross
    totalCassExactBani := t.cass
    totalCassPayableBani := t.cassDue
    totalTaxableBaseExactBani := t.taxable
    totalPitExactBani := t.pit
    totalPitArt66Bani := t.pitDue
    totalNetPayoutBani := (gross : Int) - t.cassDue - t.pitDue
    taxIsFinalArt101_1_6 := t.pitDue > 0 && inp.taxWithheldAtPaymentDay == some true
    withholdingTimingStatus := withholdingTiming t.due inp.taxWithheldAtPaymentDay
    paymentDestination := if t.due then .stateBudget else .noneZeroTaxPayable
    remittanceDueDay := dueDay
    cassRemittanceDueDay := cassDueDay
  }

/-- Arts. 101(1)-(6) and 168(7^2),(10). Ordinary remittance follows the entitlement
    month. Arrears and court awards are remitted by reference to the payment month, and so is the CASS of a pension paid
    for several months (`Art. 168(10)`: "până la data de 25 a lunii următoare celei în care au fost plătite aceste
    sume").
    - A payment day or a month before `pensionCoveredFrom` blocks with `.beforeCoverage`, before any question.
    - A monthly or survivor pension takes the regime of `Art. 101(2)` on the payment day (`Art. 101(1)`: "la
      data efectuării plății pensiei"). A non-monthly pension takes it on the first day of each month.
    - Arrears paid before `pensionFlatRateFrom` are taxed by the law of the payment day (`Art. 101(5)` as
      stored for `2025-01-01`: "în vigoare la data plății"), so their months need not be covered. Arrears paid
      later take the law of each month, on its first day (`Art. 101(4)`, `CapitalGains.pensionArrearsLawDay`).
    - A court award pays income tax by the rules "în vigoare la data plății veniturilor respective"
      (`Art. 101(6)`), at the non-taxable amount and the rate of the payment day, and CASS by the rates of its
      months. `Art. 168(7^2)` takes those rates only for amounts "aferente unor perioade în care se datorează"
      CASS, so only a month without a CASS exemption has to be covered. The inflation update enters both bases and
      the interest only the income tax (`evalCourtAwardMonths`).
    - The regime is asked unless the pension owes no income tax under both allowances named before
      `pensionFlatRateFrom` (`CapitalGains.pensionRegimeFor`).
    - Each month takes the amounts of `Art. 100(1)` and `Art. 157^6` in force in it. A month from January 2029 whose
      pension is above the deduction of `Art. 157^6` waits for an act, unless its recipient is exempt from CASS
      (`CapitalGains.evalPensionCassSettled`). -/
def evalArt101PensionTaxAndSpecialPayments (inp : Art101PensionTaxFacts) :
    Verdict Art101PensionTaxResult :=
  if inp.paymentDay < RoFiscal.Articles.CapitalGains.pensionCoveredFrom then .blocked (.beforeCoverage RoFiscal.Articles.CapitalGains.pensionCoveredFrom)
  else
    let nc := inp.nonContributoryPart
    let checkEntitlement := fun (d : Day) =>
      let (y, m, _) := Core.dayToYmd d
      Core.Verdict.bind (monthsCovered [(y, m)]) fun _ =>
      evalMonths inp.paymentDay [(y, m)]
    match inp.mode with
    | .monthlyRegular gross d dis exempt =>
        Core.Verdict.bind (checkEntitlement d) fun _ =>
        Core.Verdict.bind (evalPensionMonthsSettled [(d, gross, exempt)]) fun _ =>
        let taxes := pensionMonth d gross dis exempt
        Core.Verdict.bind (RoFiscal.Articles.CapitalGains.pensionRegimeFor inp.paymentDay (taxedMonth dis gross taxes) nc) fun _ =>
        pensionResult inp d d false false 1 gross taxes
    | .nonMonthlyPeriodic total months =>
        let ms := months.map fun x => ((x.year : Int), x.month)
        Core.Verdict.bind (monthsCovered ms) fun _ =>
        Core.Verdict.bind (evalMonths inp.paymentDay ms) fun _ =>
        let part := (total : Rat) / (months.length : Rat)
        Core.Verdict.bind (evalPensionMonthsSettled
          (months.map fun m => (ymd m.year m.month 1, part, m.cassExemptArt154))) fun _ =>
        let monthTaxes := fun (m : Art101YearMonth) =>
          pensionMonth (ymd m.year m.month 1) part m.hasSevereOrPronouncedDisability m.cassExemptArt154
        let taxes := months.foldl (fun (t : PensionTaxes) m => t.add (monthTaxes m)) {}
        Core.Verdict.bind (months.foldl (fun v m => Core.Verdict.bind v fun _ =>
          RoFiscal.Articles.CapitalGains.pensionRegimeFor (ymd m.year m.month 1) (taxedMonth m.hasSevereOrPronouncedDisability part (monthTaxes m))
            nc) (.value ())) fun _ =>
        let lastMonth := (months.map fun m => ymd m.year m.month 1).max?.getD inp.paymentDay
        pensionResult inp lastMonth inp.paymentDay false false months.length total taxes
    | .retroactiveArrearsNonJudicial entries dis =>
        let rows := entries.map (·.withInflation)
        let months := rows.map fun e => ((e.entitlementYear : Int), e.entitlementMonth)
        let paymentLawDay := if inp.paymentDay < RoFiscal.Articles.CapitalGains.pensionFlatRateFrom then some inp.paymentDay else none
        Core.Verdict.bind (if paymentLawDay.isSome then .value () else monthsCovered months) fun _ =>
        Core.Verdict.bind (evalMonths inp.paymentDay months) fun _ =>
        Core.Verdict.bind (evalPensionMonthsSettled (arrearsCassMonths paymentLawDay rows)) fun _ =>
        Core.Verdict.bind (arrearsRegime paymentLawDay rows dis nc) fun _ =>
        pensionResult inp inp.paymentDay inp.paymentDay true paymentLawDay.isSome rows.length
          (rows.map (·.arrearsGrossBani)).sum (arrearsTaxes paymentLawDay rows dis)
    | .survivorPensionIndividualized shares d =>
        Core.Verdict.bind (checkEntitlement d) fun _ =>
        if shares.isEmpty then
          .blocked (.conflict clauseIdArt101EmptySurvivors clauseIdArt101EmptySurvivors)
        else
          Core.Verdict.bind (evalPensionMonthsSettled
            (shares.map fun s => (d, (s.grossShareBani : Rat), s.cassExemptArt154))) fun _ =>
          let shareTaxes := fun (s : Art101Survivor) =>
            pensionMonth d s.grossShareBani s.hasSevereOrPronouncedDisability s.cassExemptArt154
          let taxes := shares.foldl (fun (t : PensionTaxes) s => t.add (shareTaxes s)) {}
          let largestTaxedShare := shares.foldl (fun m s =>
            max m (taxedMonth s.hasSevereOrPronouncedDisability s.grossShareBani (shareTaxes s))) 0
          Core.Verdict.bind (RoFiscal.Articles.CapitalGains.pensionRegimeFor inp.paymentDay largestTaxedShare nc) fun _ =>
          pensionResult inp d d false false shares.length (shares.map (·.grossShareBani)).sum taxes
    | .courtAwardedPension final rows interest inflation dis =>
        let months := rows.map fun e => ((e.entitlementYear : Int), e.entitlementMonth)
        let cassMonths := (rows.filter (!·.cassExemptArt154)).map fun e =>
          ((e.entitlementYear : Int), e.entitlementMonth)
        Core.Verdict.bind (monthsCovered cassMonths) fun _ =>
        if !final then .blocked (.outOfScope scopeIdArt101NonFinalJudgment)
        else
          Core.Verdict.bind (evalMonths inp.paymentDay months) fun _ =>
          Core.Verdict.bind (evalCourtAwardMonths rows inflation) fun updatedRows =>
          Core.Verdict.bind (evalPensionMonthsSettled (arrearsCassMonths none updatedRows)) fun _ =>
          -- Art. 168(7^2) uses the underlying pension periods, with the inflation update of each. Art. 101(6) adds
          -- the separately awarded accessories once and applies payment-date PIT.
          let c := arrearsTaxes none updatedRows false
          let gross := (rows.map (·.arrearsGrossBani)).sum + interest + inflation
          let (allowance, rate) := pensionTermsOn inp.paymentDay
          let taxes := pensionTaxes dis rate ((gross : Rat) - (allowance : Rat)) c.cass c.cassDue
          Core.Verdict.bind (RoFiscal.Articles.CapitalGains.pensionRegimeFor inp.paymentDay (taxedMonth dis gross taxes) nc) fun _ =>
          pensionResult inp inp.paymentDay inp.paymentDay true true 1 gross taxes

/-!
## 5. Entrypoint 3 — `evalArt105NonTaxableAgriculturalIncome` (`Arts. 105(1), (3)-(5)`, `Art. 107(4)`)
-/

inductive Art105SourceKind where
  | wildFloraNonTimberArt105_1a (soldInNaturalState : Bool)
  | ownForestTimberArt105_1a (soldInNaturalState : Bool) (taxpayerOwnsForest : Bool)
      (annualHarvestEntriesCubicTenths : List Nat)
  | wildFaunaArt105_1b (soldInNaturalState : Bool) (isCommercialFishingActivity : Bool)
  | naturalPasturesAndHayfieldsArt105_3 (directExploitation : Bool)
  | fodderForOwnLivestockArt105_4 (totalFodderAres : Nat) (usedForOwnLivestock : Bool)
      (livestockNormOrArt105_2Qualifying : Bool) (madrMethodologyOrderComplied : Option Bool)
deriving DecidableEq, Repr

inductive Art105TaxRoute where
  | nonTaxableUnderArt105
  | taxableIndependentActivityCommercialFishingChII
  | taxableOutsideArt105Exemption
deriving DecidableEq, Repr

structure Art105NonTaxableFacts where
  isIndividualOrUnincorporatedAssocMember : Bool
  source : Art105SourceKind
deriving DecidableEq, Repr

structure Art105NonTaxableResult where
  isNonTaxableUnderArt105 : Bool
  taxRoute : Art105TaxRoute
  d212FilingExemptUnderArt107_4 : Bool
  annualTimberTotalCubicTenths : Option Nat
  madrOrderWithMfpEndorsementAppliesArt105_5 : Bool
deriving DecidableEq, Repr

/-- Public `Ask RoFiscal` entrypoint: `Art. 105(1)-(4)` & `Art. 107(4)`
    non-taxable agricultural/wild-harvest income evaluator covering non-timber wild flora,
    annual aggregated own-forest timber (`≤ 20.0 mc/year`), wild fauna with the commercial-fishing
    Chapter II exclusion, natural pastures and hayfields (`105(3)`), and fodder cultivated for
    own qualifying livestock with supplied methodology evidence. -/
def evalArt105NonTaxableAgriculturalIncome (inp : Art105NonTaxableFacts) : Verdict Art105NonTaxableResult :=
  if !inp.isIndividualOrUnincorporatedAssocMember then
    .blocked (.outOfScope scopeIdArt105IneligibleTaxpayer)
  else
    match inp.source with
    | .wildFloraNonTimberArt105_1a natState =>
        .value {
          isNonTaxableUnderArt105 := natState
          taxRoute := if natState then .nonTaxableUnderArt105 else .taxableOutsideArt105Exemption
          d212FilingExemptUnderArt107_4 := natState
          annualTimberTotalCubicTenths := none
          madrOrderWithMfpEndorsementAppliesArt105_5 := false
        }
    | .ownForestTimberArt105_1a natState ownsForest entries =>
        let totTenths : Nat := entries.foldl (· + ·) 0
        let exempt : Bool := natState && ownsForest && decide (totTenths ≤ 200)
        .value {
          isNonTaxableUnderArt105 := exempt
          taxRoute := if exempt then .nonTaxableUnderArt105 else .taxableOutsideArt105Exemption
          d212FilingExemptUnderArt107_4 := exempt
          annualTimberTotalCubicTenths := some totTenths
          madrOrderWithMfpEndorsementAppliesArt105_5 := false
        }
    | .wildFaunaArt105_1b natState commFish =>
        if commFish then
          .value {
            isNonTaxableUnderArt105 := false
            taxRoute := .taxableIndependentActivityCommercialFishingChII
            d212FilingExemptUnderArt107_4 := false
            annualTimberTotalCubicTenths := none
            madrOrderWithMfpEndorsementAppliesArt105_5 := false
          }
        else
          .value {
            isNonTaxableUnderArt105 := natState
            taxRoute := if natState then .nonTaxableUnderArt105 else .taxableOutsideArt105Exemption
            d212FilingExemptUnderArt107_4 := natState
            annualTimberTotalCubicTenths := none
            madrOrderWithMfpEndorsementAppliesArt105_5 := false
          }
    | .naturalPasturesAndHayfieldsArt105_3 false =>
        .blocked (.outOfScope scopeIdArt105Lease)
    | .naturalPasturesAndHayfieldsArt105_3 true =>
        .value {
          isNonTaxableUnderArt105 := true
          taxRoute := .nonTaxableUnderArt105
          d212FilingExemptUnderArt107_4 := true
          annualTimberTotalCubicTenths := none
          madrOrderWithMfpEndorsementAppliesArt105_5 := false
        }
    | .fodderForOwnLivestockArt105_4 ares ownLive qualLive orderOpt =>
        let inLimit := decide (ares ≤ RoFiscal.Articles.CapitalGains.plantExemptLimitAres .fodderCrops)
        let special := ownLive && qualLive && !inLimit
        if special && orderOpt.isNone then .blocked (.missing [factKeyArt105FodderMethodology])
        else
          let exempt := inLimit || (special && orderOpt == some true)
          .value {
            isNonTaxableUnderArt105 := exempt
            taxRoute := if exempt then .nonTaxableUnderArt105 else .taxableOutsideArt105Exemption
            d212FilingExemptUnderArt107_4 := exempt
            annualTimberTotalCubicTenths := none
            madrOrderWithMfpEndorsementAppliesArt105_5 := special
          }

/-!
## 6. Entrypoint 4 — `evalArt106And107AgriculturalNormCalamityAndFiling` (`Arts. 106(3),(5)-(9)` & `Arts. 107(2)-(9)`)
-/

inductive Art106CalamityCause where
  | frost
  | hail
  | glazedFrost
  | heavyRain
  | drought
  | flood
  | epizootic
  | otherNonQualifyingCause
deriving DecidableEq, Repr

private def Art106CalamityCause.isQualifying : Art106CalamityCause → Bool
  | .otherNonQualifyingCause => false
  | _ => true

structure Art106CalamityAttestation where
  cause : Art106CalamityCause
  occurredInIncomeYear : Bool
  requestedByTaxpayerOrAssociation : Bool
  commissionAppointedByPrefectOnDajProposal : Bool
  allFourLocalAuthoritiesPresentArt106_6 : Bool
  attestedDamagePct : Nat
deriving DecidableEq, Repr

inductive Art106SourceHolding where
  | plant (category : RoFiscal.Articles.CapitalGains.PlantCategory) (aresAtMay25 : Nat) (unitNormPerHaBani : Nat)
      (qualifyingOwnLivestockFodder : Bool)
  | animal (category : RoFiscal.Articles.CapitalGains.AnimalCategory) (headsAtMay25 : Nat) (unitNormPerUnitBani : Nat)
deriving DecidableEq, Repr

structure Art106AgriculturalSourceEntry where
  sourceId : Nat
  countyId : Nat
  electedCountyForArt105_2Limit : Bool
  allocatedExemptUnits : Option Nat
  holding : Art106SourceHolding
  calamity : Option Art106CalamityAttestation
deriving DecidableEq, Repr

structure Art106_107AgriculturalFacts where
  incomeYear : Nat
  inAssociationWithoutLegalPersonality : Bool
  associationMemberSharePcts : List Nat
  disabilityExemptDays : List Nat
  normsPublishedByFeb5DgrfpConfirmed : Option Bool
  hasCooperativeExemptionLaw566_2004 : Bool
  cooperativeNormReductionPct : Option Nat
  sources : List Art106AgriculturalSourceEntry
deriving DecidableEq, Repr

inductive Art107CountyElectionChannel where
  | noneSingleCounty
  | noneExempt
  | d212IndividualArt107_3
  | associationReturnArt107_8
deriving DecidableEq, Repr

structure Art106_107AgriculturalResult where
  may25SnapshotDay : Day
  midYearStructureChangeRecalculatesNorm : Bool
  determinedPerSourceArt107_6 : Bool
  evaluatedSourcesCount : Nat
  distinctCountiesCount : Nat
  multiCountyElectionRequired : Bool
  multiCountyElectionChannel : Art107CountyElectionChannel
  dgrfpFeb5PublicationConfirmedArt106_3 : Option Bool
  calamityProcedureAnafOrderAppliesArt106_7 : Bool
  qualifyingCalamitySourcesCount : Nat
  exemptFromFiscalRegisterArt106_8 : Bool
  exemptFromAccountingRecordsArt106_8 : Bool
  grossNormIncomeExactBani : Rat
  calamityReductionExactBani : Rat
  cooperativeReductionExactBani : Rat
  hgCooperativeMethodologyAppliesArt107_9 : Bool
  taxableNormIncomeExactBani : Rat
  annualPit10PctExactBani : Rat
  annualPitArt66Bani : Bani
  d212FilingRequired : Bool
  d212AndPaymentDueDay : Option Day
  paymentDestinationArt107_7 : Art100_110PaymentDestination
  associationAnnualReturnAndNoticeDueDay : Option Day
  associationMemberTaxableSharesExactBani : List Rat
  associationMemberPitBani : List Bani
deriving DecidableEq, Repr

private def calamityQualifiesAndPct (cOpt : Option Art106CalamityAttestation) : Bool × Nat :=
  match cOpt with
  | none => (false, 0)
  | some c =>
      let ok : Bool :=
        c.cause.isQualifying && c.occurredInIncomeYear &&
        c.requestedByTaxpayerOrAssociation && c.commissionAppointedByPrefectOnDajProposal &&
        c.allFourLocalAuthoritiesPresentArt106_6 && decide (30 < c.attestedDamagePct)
      (ok, if ok then c.attestedDamagePct else 0)

private def assocFebEndDeadlineVerdict (incomeYear : Nat) : Verdict Day :=
  let nextY : Int := (incomeYear : Int) + 1
  let lastFebDay : Nat := if isLeapYear nextY then 29 else 28
  evalNextWorkingDayVerdict (ymd nextY 2 lastFebDay)

private structure NormRow where
  idx : Nat
  category : RoFiscal.Articles.CapitalGains.PlantCategory ⊕ RoFiscal.Articles.CapitalGains.AnimalCategory
  units : Nat
  limit : Nat
  unitNorm : Rat
  damage : Nat
  elected : Bool
  allocated : Option Nat

private def normRow (idx : Nat) (s : Art106AgriculturalSourceEntry) : NormRow :=
  let damage := (calamityQualifiesAndPct s.calamity).2
  match s.holding with
  | .plant cat ares norm fodder =>
      ⟨idx, .inl cat, if fodder then 0 else ares, RoFiscal.Articles.CapitalGains.plantExemptLimitAres cat, (norm : Rat) / 100,
       damage, s.electedCountyForArt105_2Limit, s.allocatedExemptUnits⟩
  | .animal cat heads norm =>
      ⟨idx, .inr cat, heads, RoFiscal.Articles.CapitalGains.animalExemptLimitCount cat, norm, damage,
       s.electedCountyForArt105_2Limit, s.allocatedExemptUnits⟩

-- The allowance belongs to the category. A split between elected holdings with
-- different norms or losses needs the declared quantities, never list order.
private def exemptUnits (rows : List NormRow) (r : NormRow) : Verdict Nat :=
  let group := rows.filter fun x => x.category == r.category && x.units > 0
  let total := (group.map (·.units)).sum
  let selected := group.filter (·.elected)
  let selectedUnits := (selected.map (·.units)).sum
  let invalid := Blocker.conflict clauseIdArt107Allocation clauseIdArt107Allocation
  if r.units == 0 || total ≤ r.limit then
    if r.allocated.getD r.units != r.units then .blocked invalid else .value r.units
  else if group.length == 1 then
    if r.allocated.getD r.limit != r.limit then .blocked invalid else .value r.limit
  else if selectedUnits < r.limit then
    .blocked (.conflict clauseIdArt107MissingCountyElection clauseIdArt107MissingCountyElection)
  else if !r.elected then
    if r.allocated.getD 0 != 0 then .blocked invalid else .value 0
  else if selected.length == 1 || selectedUnits == r.limit then
    let used := min r.units r.limit
    if r.allocated.getD used != used then .blocked invalid else .value used
  else if selected.any (·.allocated.isNone) then
    let missingRows := selected.filterMap fun x =>
      if x.allocated.isNone then some (factKeyArt107Allocation x.idx) else none
    .blocked (.missing missingRows)
  else if selected.any (fun x => x.allocated.getD 0 > x.units) ||
      (selected.map fun x => x.allocated.getD 0).sum != r.limit then .blocked invalid
  else .value (r.allocated.getD 0)

private structure NormTotals where
  gross : Rat := 0
  reduction : Rat := 0
  affected : Nat := 0
  exceeded : Bool := false

private def normTotals (sources : List Art106AgriculturalSourceEntry) : Verdict NormTotals :=
  let rows := sources.zipIdx.map fun (s, idx) => normRow idx s
  let allMissingAlloc :=
    rows.filterMap fun r =>
      let group := rows.filter fun x => x.category == r.category && x.units > 0
      let total := (group.map (·.units)).sum
      let selected := group.filter (·.elected)
      let selectedUnits := (selected.map (·.units)).sum
      if r.units > 0 && total > r.limit && group.length > 1 && selectedUnits > r.limit &&
          r.elected && selected.length > 1 && r.allocated.isNone then
        some (factKeyArt107Allocation r.idx)
      else none
  let folded :=
    rows.foldl (fun v r =>
      Core.Verdict.bind v fun a =>
      Core.Verdict.bind (exemptUnits rows r) fun exempt =>
      let units := r.units - exempt
      let gross := (units : Rat) * r.unitNorm
      .value {
        gross := a.gross + gross
        reduction := a.reduction + gross * (1 - RoFiscal.Articles.CapitalGains.agriculturalCalamityMultiplier r.damage)
        affected := a.affected + (if units > 0 && r.damage > 0 then 1 else 0)
        exceeded := a.exceeded || units > 0
      }) (.value {})
  match folded with
  | .blocked (.missing _) =>
      if allMissingAlloc.isEmpty then folded else .blocked (.missing allMissingAlloc)
  | other => other

private def validateAgricultural (inp : Art106_107AgriculturalFacts) (days : Nat) : Verdict Nat :=
  let assoc := inp.inAssociationWithoutLegalPersonality
  let shares := inp.associationMemberSharePcts
  if inp.sources.isEmpty then
    .blocked (.conflict clauseIdArt106EmptySources clauseIdArt106EmptySources)
  else if hasDuplicatesNat (inp.sources.map (·.sourceId)) then
    .blocked (.conflict clauseIdArt107DuplicateSourceId clauseIdArt107DuplicateSourceId)
  else if inp.sources.any (fun s => s.calamity.any (fun c => c.attestedDamagePct > 100)) then
    .blocked (.conflict clauseIdArt106InvalidDamagePct clauseIdArt106InvalidDamagePct)
  else if inp.normsPublishedByFeb5DgrfpConfirmed.isNone then .blocked (.missing [factKeyArt106Publication])
  else if inp.normsPublishedByFeb5DgrfpConfirmed == some false then .blocked (.outOfScope scopeIdArt106UnconfirmedNorms)
  else if (assoc && (shares.sum != 100 || shares.contains 0)) || (!assoc && !shares.isEmpty) then
    .blocked (.conflict clauseIdArt107InvalidAssocShares clauseIdArt107InvalidAssocShares)
  else if inp.disabilityExemptDays.length != (if assoc then shares.length else 1) ||
      inp.disabilityExemptDays.any (· > days) then
    .blocked (.conflict clauseIdArt107DisabilityDays clauseIdArt107DisabilityDays)
  else if assoc && (inp.hasCooperativeExemptionLaw566_2004 || inp.cooperativeNormReductionPct.isSome) then
    .blocked (.conflict clauseIdArt107AssociationCoop clauseIdArt107AssociationCoop)
  else if !inp.hasCooperativeExemptionLaw566_2004 then .value 0
  else match inp.cooperativeNormReductionPct with
    | none => .blocked (.missing [factKeyArt107CoopReductionPct])
    | some p =>
        if 100 < p then .blocked (.conflict clauseIdArt107InvalidCoopPct clauseIdArt107InvalidCoopPct)
        else .value p

/-- Art. 106 and Art. 107 for agricultural sources taxed by norms. HG 1/2016
    points 29-31 apply one cap per association and calculate PIT per member. The rate is
    `agricultureNormIncomeTaxRate` for the income year (`Art. 107(1)`), tested before any other fact: a year
    before the schedule starts blocks with `.beforeCoverage`. -/
def evalArt106And107AgriculturalNormCalamityAndFiling (inp : Art106_107AgriculturalFacts) :
    Verdict Art106_107AgriculturalResult :=
  Core.Verdict.bind (RoFiscal.Parameters.Investment.agricultureNormIncomeTaxRate.eval (ymd inp.incomeYear 1 1))
    fun rate =>
  let days := if isLeapYear inp.incomeYear then 366 else 365
  let countyCnt := distinctNatCount (inp.sources.map (·.countyId))
  let multiCounty := decide (1 < countyCnt)
  let assoc := inp.inAssociationWithoutLegalPersonality
  Core.Verdict.bind (validateAgricultural inp days) fun coopPct =>
  Core.Verdict.bind (normTotals inp.sources) fun ag =>
  let afterCal := ag.gross - ag.reduction
  let coopRed := afterCal * (coopPct : Rat) / 100
  let shares := if assoc then inp.associationMemberSharePcts.map fun (pct : Nat) =>
      (roundArt66HalfDownRat (afterCal * (pct : Rat) / 100) : Rat)
    else [afterCal - coopRed]
  let taxable := shares.zipWith (fun amount exempt =>
    amount * ((days - exempt : Nat) : Rat) / (days : Rat)) inp.disabilityExemptDays
  let taxes := taxable.map fun amount => roundArt66HalfDownRat (amount * rate.toRat)
  let pitArt66 := taxes.sum
  let d212DueV : Verdict (Option Day) :=
    if !ag.exceeded then .value none
    else if multiCounty && !inp.sources.any (·.electedCountyForArt105_2Limit) then
      .blocked (.conflict clauseIdArt107MissingCountyElection clauseIdArt107MissingCountyElection)
    else
      Core.Verdict.bind (d212AnnualDueDateVerdict inp.incomeYear) fun d => .value (some d)
  Core.Verdict.bind d212DueV fun d212DueOpt =>
  let assocDueV : Verdict (Option Day) :=
    if assoc && ag.exceeded then
      Core.Verdict.bind (assocFebEndDeadlineVerdict inp.incomeYear) fun d => .value (some d)
    else .value none
  Core.Verdict.bind assocDueV fun assocDueOpt =>
  .value {
    may25SnapshotDay := ymd inp.incomeYear 5 25
    midYearStructureChangeRecalculatesNorm := false
    determinedPerSourceArt107_6 := true
    evaluatedSourcesCount := inp.sources.length
    distinctCountiesCount := countyCnt
    multiCountyElectionRequired := multiCounty && ag.exceeded
    multiCountyElectionChannel :=
      if !multiCounty then .noneSingleCounty
      else if !ag.exceeded then .noneExempt
      else if assoc then .associationReturnArt107_8
      else .d212IndividualArt107_3
    dgrfpFeb5PublicationConfirmedArt106_3 := inp.normsPublishedByFeb5DgrfpConfirmed
    calamityProcedureAnafOrderAppliesArt106_7 := ag.affected > 0
    qualifyingCalamitySourcesCount := ag.affected
    exemptFromFiscalRegisterArt106_8 := true
    exemptFromAccountingRecordsArt106_8 := true
    grossNormIncomeExactBani := ag.gross
    calamityReductionExactBani := ag.reduction
    cooperativeReductionExactBani := coopRed
    hgCooperativeMethodologyAppliesArt107_9 := inp.hasCooperativeExemptionLaw566_2004
    taxableNormIncomeExactBani := taxable.sum
    annualPit10PctExactBani := taxable.sum * rate.toRat
    annualPitArt66Bani := pitArt66
    d212FilingRequired := ag.exceeded
    d212AndPaymentDueDay := d212DueOpt
    paymentDestinationArt107_7 := if pitArt66 > 0 then .stateBudget else .noneZeroTaxPayable
    associationAnnualReturnAndNoticeDueDay := assocDueOpt
    associationMemberTaxableSharesExactBani := if assoc then taxable else []
    associationMemberPitBani := if assoc then taxes else []
  }

/-!
## 7. Entrypoint 5 — `evalArt110PrizeAndGamblingWithholding` (`Arts. 110(1)-(6)`, `CPF Arts. 75 & 155(2)`)
-/

inductive Art110PayoutSpec where
  | prize (isArt108_2ExcludedMaterialOrDiscount : Bool) (grossPrizeBani : Nat)
  | gamblingGeneralLandBased (grossPayoutBani : Nat)
  | gamblingOnlineOug77 (grossAmountBani : Nat) (transferredFromPlatformToBankOrSimilar : Bool)
  | gamblingCasinoPokerSlotScratch (grossPayoutBani : Nat)
deriving DecidableEq, Repr

structure Art110WithholdingFacts where
  paymentOrTransferDay : Day
  payout : Art110PayoutSpec
  taxWithheldAtPaymentOrTransfer : Option Bool
deriving DecidableEq, Repr

structure Art110WithholdingResult where
  withholdingTriggered : Bool
  taxedSeparatelyFromOtherGamblingArt110_4b : Bool
  organizerOrPayerObligedToCalculateWithholdPayArt110_3 : Bool
  taxIsFinalArt110_5 : Bool
  grossPayoutBani : Nat
  taxExactBani : Option Rat
  taxArt66Bani : Option Bani
  netPayoutExactBani : Option Rat
  withholdingTimingStatus : Art100_110WithholdingTiming
  paymentDestinationArt110_6 : Art100_110PaymentDestination
  remittanceDueDayArt110_6 : Option Day
deriving DecidableEq, Repr

/-- The first day of the stored text of `Art. 110`, the consolidation of `2025-01-01`, which is also the first
    step of the gambling barem. -/
def art110CoveredFrom : Day := RoFiscal.Parameters.Investment.gamblingFirstBracketTaxRate.earliest.first

/-- Public `Ask RoFiscal` entrypoint: complete `Art. 110(1)-(6)` prize & gambling withholding
    evaluator enforcing the `Art. 110(2^1)` platform-to-bank transfer trigger for online gaming,
    `Art. 110(3)` organizer/payer statutory obligation to calculate, withhold, and remit,
    `Art. 110(5)` finality of tax withheld at payment/transfer, and `Art. 110(6)` state-budget
    remittance by the 25th of the following month (`CPF Arts. 75 & 155(2)`). -/
def evalArt110PrizeAndGamblingWithholding (inp : Art110WithholdingFacts) :
    Verdict Art110WithholdingResult :=
  if inp.paymentOrTransferDay < art110CoveredFrom then .blocked (.beforeCoverage art110CoveredFrom)
  else if !inPaymentCalendar inp.paymentOrTransferDay then .blocked (.missing [.historicalText 139 1])
  else
    match inp.payout with
    | .gamblingOnlineOug77 gross false =>
        -- Art. 110(2^1): tax is NOT yet triggered while funds stay in the gaming platform wallet
        .value {
          withholdingTriggered := false
          taxedSeparatelyFromOtherGamblingArt110_4b := false
          organizerOrPayerObligedToCalculateWithholdPayArt110_3 := false
          taxIsFinalArt110_5 := false
          grossPayoutBani := gross
          taxExactBani := none
          taxArt66Bani := none
          netPayoutExactBani := none
          withholdingTimingStatus := .notApplicableNoWithholding
          paymentDestinationArt110_6 := .noneNotYetTriggered
          remittanceDueDayArt110_6 := none
        }
    | other =>
        let taxed : Verdict (Nat × Rat × Bani × Bool) :=
          match other with
          | .prize excl g =>
              (RoFiscal.Articles.CapitalGains.evalPrize (Core.dayToYmd inp.paymentOrTransferDay).1.toNat
                  { isArt108_2ExcludedMaterialOrDiscount := some excl, grossPrizeBani := (g : Int) }).map
                fun pr => (g, pr.taxExactBani, pr.taxArt66RoundedBani, false)
          | .gamblingGeneralLandBased g =>
              (RoFiscal.Articles.CapitalGains.evalGambling { payDay := inp.paymentOrTransferDay, kind := some .general, grossPayoutBani := (g : Int) }).map
                fun gr => (g, gr.taxExactBani, gr.taxArt66RoundedBani, false)
          | .gamblingOnlineOug77 g true =>
              (RoFiscal.Articles.CapitalGains.evalGambling { payDay := inp.paymentOrTransferDay, kind := some .onlineWithdrawal, grossPayoutBani := (g : Int) }).map
                fun gr => (g, gr.taxExactBani, gr.taxArt66RoundedBani, false)
          | .gamblingCasinoPokerSlotScratch g =>
              (RoFiscal.Articles.CapitalGains.evalGambling { payDay := inp.paymentOrTransferDay, kind := some .casinoPokerSlotScratch, grossPayoutBani := (g : Int) }).map
                fun gr => (g, gr.taxExactBani, gr.taxArt66RoundedBani, decide ((g : Int) > RoFiscal.Articles.CapitalGains.gamblingBracket2Bani))
          | .gamblingOnlineOug77 g false => .value (g, 0, 0, false)
        Core.Verdict.bind taxed fun (gross, taxExact, tax66, sep4b) =>
        let hasTax : Bool := tax66 > 0
        let timing := withholdingTiming hasTax inp.taxWithheldAtPaymentOrTransfer
        let dueV : Verdict (Option Day) :=
          if hasTax && inp.taxWithheldAtPaymentOrTransfer != some false then monthlyRemittanceVerdict inp.paymentOrTransferDay else .value none
        Core.Verdict.bind dueV fun dueOpt =>
        .value {
          withholdingTriggered := hasTax
          taxedSeparatelyFromOtherGamblingArt110_4b := sep4b
          organizerOrPayerObligedToCalculateWithholdPayArt110_3 := hasTax
          taxIsFinalArt110_5 := hasTax && inp.taxWithheldAtPaymentOrTransfer == some true
          grossPayoutBani := gross
          taxExactBani := some taxExact
          taxArt66Bani := some tax66
          netPayoutExactBani := some ((gross : Rat) - (tax66 : Rat))
          withholdingTimingStatus := timing
          paymentDestinationArt110_6 := if hasTax then .stateBudget else .noneZeroTaxPayable
          remittanceDueDayArt110_6 := dueOpt
        }

/-!
## 8. Universal Algebraic & Statutory Invariants
-/

private theorem bindVerdict_eq_value {α β : Type} {v : Verdict α} {f : α → Verdict β} {y : β}
    (h : Core.Verdict.bind v f = .value y) : ∃ x, v = .value x ∧ f x = .value y := by
  cases v with
  | value x => exact ⟨x, rfl, h⟩
  | blocked _ => simp [Core.Verdict.bind] at h
  | ask _ => simp [Core.Verdict.bind] at h

/-- Universal `Art. 105(3)` invariant: directly exploited natural pastures and hayfields are
    non-taxable and exempt from agricultural D212 filing for individuals / association members. -/
theorem art105_3_pastures_and_hayfields_always_exempt :
    evalArt105NonTaxableAgriculturalIncome {
      isIndividualOrUnincorporatedAssocMember := true
      source := .naturalPasturesAndHayfieldsArt105_3 true
    } = .value {
      isNonTaxableUnderArt105 := true
      taxRoute := .nonTaxableUnderArt105
      d212FilingExemptUnderArt107_4 := true
      annualTimberTotalCubicTenths := none
      madrOrderWithMfpEndorsementAppliesArt105_5 := false
    } := by
  decide +kernel

/-- Universal `Art. 106(8)` invariant: every value result of `evalArt106And107AgriculturalNormCalamityAndFiling`
    confirms exemption from both the Fiscal Record Register and accounting records. -/
theorem art106_8_norm_agricultural_exempt_from_register_and_accounting
    (inp : Art106_107AgriculturalFacts) (out : Art106_107AgriculturalResult)
    (h : evalArt106And107AgriculturalNormCalamityAndFiling inp = .value out) :
    out.exemptFromFiscalRegisterArt106_8 = true ∧
    out.exemptFromAccountingRecordsArt106_8 = true ∧
    out.midYearStructureChangeRecalculatesNorm = false := by
  unfold evalArt106And107AgriculturalNormCalamityAndFiling at h
  obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
  obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
  obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
  obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
  obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
  injection h with hEq
  rw [← hEq]
  exact ⟨rfl, rfl, rfl⟩

/-- Art. 110(3): the trigger and the organizer's duty agree even for zero tax. -/
theorem art110_3_trigger_iff_organizer_duty
    (inp : Art110WithholdingFacts) (out : Art110WithholdingResult)
    (h : evalArt110PrizeAndGamblingWithholding inp = .value out) :
    out.withholdingTriggered = out.organizerOrPayerObligedToCalculateWithholdPayArt110_3 := by
  unfold evalArt110PrizeAndGamblingWithholding at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases hp : inp.payout with
  | gamblingOnlineOug77 gross trans =>
      cases trans with
      | false =>
          simp only [hp] at h
          injection h with hEq; rw [← hEq]
      | true =>
          simp only [hp] at h
          obtain ⟨⟨_, _, _, _⟩, _, h⟩ := bindVerdict_eq_value h
          obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
          injection h with hEq; rw [← hEq]
  | prize excl g =>
      simp only [hp] at h
      obtain ⟨⟨_, _, _, _⟩, _, h⟩ := bindVerdict_eq_value h
      obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
      injection h with hEq; rw [← hEq]
  | gamblingGeneralLandBased g =>
      simp only [hp] at h
      obtain ⟨⟨_, _, _, _⟩, _, h⟩ := bindVerdict_eq_value h
      obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
      injection h with hEq; rw [← hEq]
  | gamblingCasinoPokerSlotScratch g =>
      simp only [hp] at h
      obtain ⟨⟨_, _, _, _⟩, _, h⟩ := bindVerdict_eq_value h
      obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
      injection h with hEq; rw [← hEq]

/-- Universal `Art. 110(2^1)` online wallet invariant: funds not yet transferred from the gaming
    platform account to a bank or similar account never trigger withholding. -/
theorem art110_2s1_online_wallet_untransferred_no_withholding
    (d : Day) (g : Nat) (tw : Option Bool) (hcov : art110CoveredFrom ≤ d) (hd : inPaymentCalendar d = true) :
    (evalArt110PrizeAndGamblingWithholding {
      paymentOrTransferDay := d
      payout := .gamblingOnlineOug77 g false
      taxWithheldAtPaymentOrTransfer := tw
    }) = .value {
      withholdingTriggered := false
      taxedSeparatelyFromOtherGamblingArt110_4b := false
      organizerOrPayerObligedToCalculateWithholdPayArt110_3 := false
      taxIsFinalArt110_5 := false
      grossPayoutBani := g
      taxExactBani := none
      taxArt66Bani := none
      netPayoutExactBani := none
      withholdingTimingStatus := .notApplicableNoWithholding
      paymentDestinationArt110_6 := .noneNotYetTriggered
      remittanceDueDayArt110_6 := none
    } := by simp [evalArt110PrizeAndGamblingWithholding, Int.not_lt.mpr hcov, hd]

/-!
## 9. Kernel-Verified Concrete Statutory Boundary Regressions (`decide +kernel`)
-/

theorem art100_110_checks :
    -- 1. Art. 100(2)+(5): Pillar II lump sum (1 allowance) + Pillar III 2 monthly instalments (2 allowances, allocated contributions)
    evalArt100PrivatePensionFund {
      beneficiaryKind := .participant
      hasSevereOrPronouncedDisability := false
      cassExemptArt154 := false
      fundPlans := [
        { fundId := 1, fundKind := .pillarIIPrivateLaw411_2004, totalNetContributionsBani := 1000000
          schedule := .lumpSum (ymd 2026 5 15) 2000000 },
        { fundId := 2, fundKind := .pillarIIIVoluntaryLaw204_2006, totalNetContributionsBani := 400000
          schedule := .monthlyInstalments [
            { payDay := ymd 2026 10 15, grossInstalmentBani := 600000, allocatedNetContributionsBani := 200000 },
            { payDay := ymd 2026 11 15, grossInstalmentBani := 600000, allocatedNetContributionsBani := 200000 }
          ] }
      ]
    } = .value {
      evaluatedFundsCount := 2
      lumpSumFundsCount := 1
      instalmentFundsCount := 1
      applicableArt100Paragraphs := [2, 5]
      nonTaxableAllowancesGrantedCount := 3
      totalGrossPayoutsBani := 3200000
      totalNetContributionsRecoveredExactBani := 1400000
      totalGainAboveContributionsExactBani := 1800000
      -- Fund 1: gain 10k, thr 3k -> preCass 7k, CASS (20k-3k)*10%=1.7k -> taxable 5.3k -> PIT 530
      -- Fund 2: each inst gross 6k, contrib 2k -> gain 4k, thr 3k -> preCass 1k, CASS (6k-3k)*10%=300 -> taxable 700 -> PIT 70 (x2 = 140)
      totalCassDueExactBani := 230000
      totalCassPayableBani := 230000
      totalCassDeductedForPitExactBani := 230000
      totalTaxableBaseExactBani := 670000
      totalPitExactBani := 67000
      totalPitArt66Bani := 67000
      totalNetPayoutExactBani := 2903000
      paymentDestination := .stateBudget
      remittanceDueDays := [ymd 2026 6 25, ymd 2026 11 25, ymd 2026 12 21]
      latestRemittanceDueDay := some (ymd 2026 12 21)
    } ∧
    -- 2. Art. 101(3): Non-monthly quarterly pension (12,000 lei / 3 months = 4,000/mo in 2026: CASS 100, taxable 900, PIT 90 x 3 = 270)
    evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2026 11 10
      mode := .nonMonthlyPeriodic 1200000 [
        ⟨2026, 9, false, false⟩,
        ⟨2026, 10, false, false⟩,
        ⟨2026, 11, false, false⟩
      ]
      taxWithheldAtPaymentDay := some true
    } = .value {
      payerObligedToCalculateWithholdPay := true
      taxedSeparatelyFromCurrentMonth := false
      usesPaymentDateLaw := false
      unitsTaxedCount := 3
      totalGrossBani := 1200000
      totalCassExactBani := 30000
      totalCassPayableBani := 30000
      totalNetPayoutBani := 1143000
      totalTaxableBaseExactBani := 270000
      totalPitExactBani := 27000
      totalPitArt66Bani := 27000
      taxIsFinalArt101_1_6 := true
      withholdingTimingStatus := .compliantWithheldAtPayment
      paymentDestination := .stateBudget
      remittanceDueDay := some (ymd 2026 12 21)
      cassRemittanceDueDay := some (ymd 2026 12 21)
    } ∧
    -- 3. Art. 101(6): Court-awarded pension + interest + inflation (5,000 + 500 + 500 = 6,000) taxed under Nov 2025 payment-date law -> Dec 19, 2025
    evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 11 10
      mode := .courtAwardedPension true [⟨2025, 4, 500000, 0, false, none⟩] 50000 50000 false
      taxWithheldAtPaymentDay := some true
    } = .value {
      payerObligedToCalculateWithholdPay := true
      taxedSeparatelyFromCurrentMonth := true
      usesPaymentDateLaw := true
      unitsTaxedCount := 1
      totalGrossBani := 600000
      totalCassExactBani := 0
      totalCassPayableBani := 0
      totalNetPayoutBani := 570000
      totalTaxableBaseExactBani := 300000
      totalPitExactBani := 30000
      totalPitArt66Bani := 30000
      taxIsFinalArt101_1_6 := true
      withholdingTimingStatus := .compliantWithheldAtPayment
      paymentDestination := .stateBudget
      remittanceDueDay := some (ymd 2025 12 19)
      cassRemittanceDueDay := none
    } ∧
    -- 4. Art. 105(1)(a): Annual own-forest timber aggregation (12.5 + 7.5 = 20.0 mc -> exempt; + 0.1 -> taxable)
    evalArt105NonTaxableAgriculturalIncome {
      isIndividualOrUnincorporatedAssocMember := true
      source := .ownForestTimberArt105_1a true true [125, 75]
    } = .value {
      isNonTaxableUnderArt105 := true
      taxRoute := .nonTaxableUnderArt105
      d212FilingExemptUnderArt107_4 := true
      annualTimberTotalCubicTenths := some 200
      madrOrderWithMfpEndorsementAppliesArt105_5 := false
    } ∧
    -- 5. Art. 110(2^1),(3),(5),(6): Online gambling bank transfer of 10,000 lei on Nov 10, 2025 -> 4% = 400 lei, Dec 19, 2025
    evalArt110PrizeAndGamblingWithholding {
      paymentOrTransferDay := ymd 2025 11 10
      payout := .gamblingOnlineOug77 1000000 true
      taxWithheldAtPaymentOrTransfer := some true
    } = .value {
      withholdingTriggered := true
      taxedSeparatelyFromOtherGamblingArt110_4b := false
      organizerOrPayerObligedToCalculateWithholdPayArt110_3 := true
      taxIsFinalArt110_5 := true
      grossPayoutBani := 1000000
      taxExactBani := some 40000
      taxArt66Bani := some 40000
      netPayoutExactBani := some 960000
      withholdingTimingStatus := .compliantWithheldAtPayment
      paymentDestinationArt110_6 := .stateBudget
      remittanceDueDayArt110_6 := some (ymd 2025 12 19)
    } := by
  decide +kernel

/-- `Art. 101(4)` and `Art. 168(7^2)` take a month by its own rules: arrears for a month before
    `pensionCoveredFrom` block, also when they are paid in a covered month, and so does a court award for
    such a month when CASS may be due for it. A court award for a month with a CASS exemption pays income tax
    by the law of the payment day: `(5,000 + 500 + 500 - 3,000) * 10% = 300 lei`. Arrears paid from
    `pensionFlatRateFrom` for a month of February 2025 take the wording of `Art. 101(2)` before that day.
    Arrears paid before it take the law of the payment day: `1,000 lei` for December 2024 paid on
    `2025-01-20` owe no tax and the result says the payment day's law applies, and March 2025 rights paid on
    `2025-03-10` need the answer about a non-contributory part, unless a disability leaves no tax. -/
theorem art101_months_before_coverage_block :
    evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 11 10
      mode := .courtAwardedPension true [⟨2024, 12, 500000, 0, false, none⟩] 50000 50000 false
      taxWithheldAtPaymentDay := some true } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (match evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 11 10
      mode := .courtAwardedPension true [⟨2024, 12, 500000, 0, true, none⟩] 50000 50000 false
      taxWithheldAtPaymentDay := some true } with
     | .value r => r.totalPitExactBani == 30000 && r.totalCassExactBani == 0
     | _ => false) = true ∧
    evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 11 10
      mode := .retroactiveArrearsNonJudicial [⟨2024, 12, 100000, 400000, false, none⟩] false
      taxWithheldAtPaymentDay := some true } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 11 10
      mode := .retroactiveArrearsNonJudicial [⟨2025, 2, 100000, 400000, false, none⟩] false
      taxWithheldAtPaymentDay := some true } = .blocked (.missing [RoFiscal.Articles.CapitalGains.fkPensionNonContributoryPart]) ∧
    (match evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 11 10
      mode := .retroactiveArrearsNonJudicial [⟨2025, 2, 100000, 400000, false, none⟩] false
      taxWithheldAtPaymentDay := some true
      nonContributoryPart := some false } with
     | .value r => r.totalPitExactBani == 10000
     | _ => false) = true ∧
    (match evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 3 20
      mode := .monthlyRegular 400000 (ymd 2025 3 20) false false
      taxWithheldAtPaymentDay := some true } with
     | .value r => r.totalPitExactBani == 10000 && r.totalCassExactBani == 0
     | _ => false) = true ∧
    (match evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 1 20
      mode := .retroactiveArrearsNonJudicial [⟨2024, 12, 100000, 0, true, none⟩] false
      taxWithheldAtPaymentDay := some true } with
     | .value r => r.totalPitExactBani == 0 && r.totalCassExactBani == 0 && r.usesPaymentDateLaw
     | _ => false) = true ∧
    evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 3 10
      mode := .retroactiveArrearsNonJudicial [⟨2025, 3, 400000, 0, false, none⟩] false
      taxWithheldAtPaymentDay := some true } = .blocked (.missing [RoFiscal.Articles.CapitalGains.fkPensionNonContributoryPart]) ∧
    evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 3 10
      mode := .monthlyRegular 400000 (ymd 2025 3 1) false false
      taxWithheldAtPaymentDay := some true } = .blocked (.missing [RoFiscal.Articles.CapitalGains.fkPensionNonContributoryPart]) ∧
    (match evalArt101PensionTaxAndSpecialPayments {
      paymentDay := ymd 2025 3 10
      mode := .monthlyRegular 400000 (ymd 2025 3 1) true false
      taxWithheldAtPaymentDay := some true } with
     | .value r => r.totalPitExactBani == 0
     | _ => false) = true := by
  decide +kernel

/-- A pension of `4,000 lei` around each date of `OUG nr. 54/2026 Art. 69(3)-(4)`, in every payment form of
    `Arts. 100-101`, as (CASS, income tax) in bani:
    - for December 2027, `100 lei` CASS and `90 lei` tax (`3,000 lei` deducted from both bases); for a month of 2028,
      `50 lei` and `45 lei` (`3,500 lei`), also as one of two survivor shares or months, or from a private fund;
    - arrears paid in 2028 or 2029 take the amounts of each month they are for, for both charges;
    - a court award takes the CASS of each month it is for (`Art. 168(7^2)`) and the income tax rules of the day of
      payment (`Art. 101(6)`). Paid in February 2028 for December 2027 it owes `100 lei` CASS (`3,000 lei` deducted)
      and `40 lei` tax on `4,000 - 3,500 - 100 lei`. For December 2027 and January 2028 together one allowance of
      `3,500 lei` leaves `435 lei` tax after `150 lei` CASS;
    - for January 2029 every form waits for an act, and a recipient exempt from CASS owes `50 lei` tax. -/
theorem pension_forms_by_month :
    let pay (paymentDay : Day) (mode : Art101PensionMode) :=
      Core.Verdict.map (fun r => (r.totalCassExactBani, r.totalPitExactBani))
        (evalArt101PensionTaxAndSpecialPayments ⟨paymentDay, mode, some true, none⟩)
    let monthly (day : Day) (exempt : Bool) := pay day (.monthlyRegular 400000 day false exempt)
    let arrears (paymentDay : Day) (months : List (Nat × Nat)) :=
      pay paymentDay (.retroactiveArrearsNonJudicial (months.map fun (y, m) => ⟨y, m, 400000, 0, false, none⟩) false)
    let award (paymentDay : Day) (months : List (Nat × Nat)) :=
      pay paymentDay (.courtAwardedPension true (months.map fun (y, m) => ⟨y, m, 400000, 0, false, none⟩) 0 0 false)
    let fund (payDay : Day) (exempt : Bool) :=
      Core.Verdict.map (fun r => (r.totalCassDueExactBani, r.totalPitExactBani))
        (evalArt100PrivatePensionFund ⟨.participant, false, exempt,
          [⟨1, .pillarIIPrivateLaw411_2004, 0, .lumpSum payDay 400000⟩]⟩)
    let waits := Blocker.pendingAct "pensionCassDeduction" (ymd 2029 1 1)
    monthly (ymd 2027 12 15) false = .value (10000, 9000) ∧
    monthly (ymd 2028 1 15) false = .value (5000, 4500) ∧
    monthly (ymd 2028 12 15) false = .value (5000, 4500) ∧
    monthly (ymd 2029 1 15) false = .blocked waits ∧
    monthly (ymd 2029 1 15) true = .value (0, 5000) ∧
    pay (ymd 2028 2 15) (.nonMonthlyPeriodic 800000 [⟨2027, 12, false, false⟩, ⟨2028, 1, false, false⟩]) =
      .value (15000, 13500) ∧
    pay (ymd 2028 1 15) (.survivorPensionIndividualized [⟨400000, false, false⟩, ⟨350000, false, false⟩] (ymd 2028 1 15)) =
      .value (5000, 4500) ∧
    arrears (ymd 2028 2 15) [(2027, 12), (2028, 1)] = .value (15000, 13500) ∧
    arrears (ymd 2029 2 15) [(2028, 12)] = .value (5000, 4500) ∧
    arrears (ymd 2029 2 15) [(2028, 12), (2029, 1)] = .blocked waits ∧
    award (ymd 2027 12 31) [(2027, 12)] = .value (10000, 9000) ∧
    award (ymd 2028 2 15) [(2027, 12)] = .value (10000, 4000) ∧
    award (ymd 2028 2 15) [(2028, 1)] = .value (5000, 4500) ∧
    award (ymd 2028 2 15) [(2027, 12), (2028, 1)] = .value (15000, 43500) ∧
    award (ymd 2029 2 15) [(2028, 12)] = .value (5000, 4500) ∧
    award (ymd 2029 2 15) [(2029, 1)] = .blocked waits ∧
    fund (ymd 2027 12 31) false = .value (10000, 9000) ∧
    fund (ymd 2028 1 1) false = .value (5000, 4500) ∧
    fund (ymd 2029 1 1) false = .blocked waits ∧
    fund (ymd 2029 1 1) true = .value (0, 5000) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The inflation update of a court award is pension income (`Art. 99(1)`), so it enters CASS in the month it belongs
    to, and interest does not, as (CASS, income tax, net) in bani for awards paid in March 2028:
    - `4,000 lei` for January 2028 with an update of `100 lei`: `10%` of `4,100 - 3,500` is `60 lei` CASS, the tax on
      `4,100 - 3,500 - 60` is `54 lei`, and `3,986 lei` are paid. The same `100 lei` as interest leaves CASS at `50 lei`;
    - for two months the part of each month is asked. With `60 lei` for December 2027 and `40 lei` for January 2028
      CASS is `106 + 54 lei`, also when January is left open. Parts above or below the update are refused, and a recipient
      exempt from CASS is not asked;
    - `1,500 lei` for each of January and February 2028 stay below `3,500 lei` with the whole `100 lei`, so nothing is asked
      and `3,100 lei` are paid. With `3,400 lei` in January the update still fits, and `1 ban` more asks the parts. -/
theorem court_award_inflation_update_enters_cass :
    let award (months : List Art101ArrearsMonthEntry) (interest inflation : Nat) :=
      Core.Verdict.map (fun r => (r.totalCassExactBani, r.totalPitExactBani, r.totalNetPayoutBani))
        (evalArt101PensionTaxAndSpecialPayments
          ⟨ymd 2028 3 15, .courtAwardedPension true months interest inflation false, some true, none⟩)
    let twoMonths (december january : Option Nat) : List Art101ArrearsMonthEntry :=
      [⟨2027, 12, 400000, 0, false, december⟩, ⟨2028, 1, 400000, 0, false, january⟩]
    let part := "inp_mode_court_awarded_pension_allocated_months_inflation_update_lei"
    award [⟨2028, 1, 400000, 0, false, none⟩] 0 10000 = .value (6000, 5400, 398600) ∧
    award [⟨2028, 1, 400000, 0, false, some 10000⟩] 0 10000 = .value (6000, 5400, 398600) ∧
    award [⟨2028, 1, 400000, 0, false, none⟩] 10000 0 = .value (5000, 5500, 399500) ∧
    award (twoMonths none none) 0 10000 = .blocked (.missing [.inputFact part [0], .inputFact part [1]]) ∧
    award (twoMonths (some 6000) none) 0 10000 = .value (16000, 44400, 749600) ∧
    award (twoMonths none (some 4000)) 0 10000 = .value (16000, 44400, 749600) ∧
    award (twoMonths (some 11000) none) 0 10000 =
      .blocked (.conflict clauseIdArt101InflationParts clauseIdArt101InflationParts) ∧
    award (twoMonths (some 6000) (some 3000)) 0 10000 =
      .blocked (.conflict clauseIdArt101InflationParts clauseIdArt101InflationParts) ∧
    award [⟨2028, 1, 150000, 0, false, none⟩, ⟨2028, 2, 150000, 0, false, none⟩] 0 10000 = .value (0, 0, 310000) ∧
    award [⟨2028, 1, 340000, 0, false, none⟩, ⟨2028, 2, 10000, 0, false, none⟩] 0 10000 = .value (0, 1000, 359000) ∧
    award [⟨2028, 1, 340001, 0, false, none⟩, ⟨2028, 2, 10000, 0, false, none⟩] 0 10000 =
      .blocked (.missing [.inputFact part [0], .inputFact part [1]]) ∧
    award (twoMonths (some 6000) (some 4000)) 0 10000 = .value (16000, 44400, 749600) ∧
    award (twoMonths (some 6000) (some 5000)) 0 10000 =
      .blocked (.conflict clauseIdArt101InflationParts clauseIdArt101InflationParts) ∧
    award [⟨2027, 12, 400000, 0, true, none⟩, ⟨2028, 1, 400000, 0, true, none⟩] 0 10000 =
      .value (0, 46000, 764000) := by
  decide +kernel

/-- A pension of `8,000 lei` for December 2027 and January 2028 paid on 15 March 2028: its CASS of `150 lei` is withheld in
    March and due on 25 April 2028 (`Art. 168(10)`), also for a recipient whose disability leaves no income tax. The
    income tax follows the last month the pension is for (`Art. 101(1)`). Paid in the last of its months, both share
    one deadline. -/
theorem multi_month_pension_cass_deadline :
    let deadlines (paymentDay : Day) (disability : Bool) :=
      Core.Verdict.map (fun r => (r.totalCassPayableBani, r.remittanceDueDay, r.cassRemittanceDueDay))
        (evalArt101PensionTaxAndSpecialPayments ⟨paymentDay, .nonMonthlyPeriodic 800000
          [⟨2027, 12, disability, false⟩, ⟨2028, 1, disability, false⟩], some true, none⟩)
    deadlines (ymd 2028 3 15) true = .value (15000, some (ymd 2028 4 25), some (ymd 2028 4 25)) ∧
    deadlines (ymd 2028 3 15) false = .value (15000, some (ymd 2028 2 25), some (ymd 2028 4 25)) ∧
    deadlines (ymd 2028 1 31) false = .value (15000, some (ymd 2028 2 25), some (ymd 2028 2 25)) := by
  decide +kernel

end RoFiscal.Articles.Art100_110
