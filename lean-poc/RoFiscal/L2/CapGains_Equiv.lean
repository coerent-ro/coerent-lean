-- ABOUTME: Blind Equivalence Arbiter comparing CapGains_SpecA and CapGains_SpecB_Opus for Legea 227/2015 Title IV Arts. 91-117, 119, 123(1^2) and Art. 157^6.
-- ABOUTME: Proves 17 universal shared-domain equivalences and 13 kernel-checked separating divergence witnesses adjudicated against verbatim law.

import RoFiscal.L2.CapGains_SpecA
import RoFiscal.L2.CapGains_SpecB_Opus

namespace RoFiscal.L2.CapGains_Equiv

open RoFiscal.Core
open RoFiscal.L2.CapGains_SpecA
open RoFiscal.BlindCapGainsOpus

/-!
# Blind Equivalence Arbitration: `CapGains_SpecA` vs `CapGains_SpecB_Opus`

This module imports BOTH independently authored Lane B (`lane-capgains`) specifications without
modifying either spec and establishes:

## Part I — 17 Universal Equivalence Theorems on the Shared Domain
1.  `equiv_broker_holding_rate` — `Art. 97(8^1)` RO broker `1%/3% -> 3%/6%` at `365` days (`∀ dt, heldDays, g`).
2.  `equiv_broker_losses_zero` — `Art. 97(8^5)` non-deductible zero-tax losses (`∀ dt, heldDays, g ≤ 0`).
3.  `equiv_direct_capgains_rate_and_noloss` — `Art. 123(1^2)` direct/foreign capital gains `10% -> 16%` (`∀ year, g`).
4.  `equiv_dividends_2025_2026_and_interim2025` — `Art. 97(7)` + `Legea 141/2025 Art. VII(1)(c),(2)` `10% -> 16%` & 2025 interim protection.
5.  `equiv_interest_and_art97_1_channel` — `Art. 97(1)-(3)` `10%` interest & `Art. 97^1` `2025-08-01` D212 switch.
6.  `equiv_liquidation_10pct_net_base` — `Art. 97(5)` `10%` liquidation withholding on positive excess.
7.  `equiv_pension_cass_window` — `Art. 157^6` & `Art. 220^8(4)` `[2025-08-01, 2028-01-01)` CASS window (`∀ valid dt`).
8.  `equiv_pension_cass_and_pit_whole_lei` — `Art. 157^6` `10%` CASS `> 3,000` + `Art. 100(1), 101(2)` `10%` PIT on `pension - 3,000 - CASS` (`∀ valid dt, ∀ k : Int`).
9.  `equiv_art101_1_repeal_date` — `Art. 101^1` repeal on `2025-03-13` (`∀ dt`).
10. `equiv_gambling_general_both_regimes` — `Art. 110(2)` `3%/20%/40%` -> `4%/20%/40%` on `2025-08-01` (`∀ dt, g`).
11. `equiv_gambling_casino_66750` — `Art. 110(2^2),(4)(b)` `66,750 lei` threshold & `40%` excess invariance (`∀ dt, g`).
12. `equiv_prizes_600` — `Art. 109, 110(1),(4)(a)` `> 600 lei` `10%` prize tax (`∀ g`).
13. `equiv_real_estate_inter_vivos_and_inheritance` — `Art. 111(1),(3)` `3%/1%` at `3y` & `0%/1%` inheritance at `2y` (all non-Feb-29 dates).
14. `equiv_crypto_base_and_tax` — `Art. 116(2^1)` `10% -> 16%` & `< 200 / ≤ 600` cliff (`∀ year, ∀ txs : List CryptoTx`).
15. `equiv_art117_unidentified_70pct` — `Art. 117` `70%` unidentified-source income tax (`∀ b : Int`).
16. `equiv_art105_agriculture_thresholds_and_timber` — `Art. 105(1)(a),(2)` all 16 plants, 7 animals & `20 mc/yr` timber.
17. `equiv_art115_and_art116_other_sources` — `Art. 115(1)` `10% -> 16%` (`lit. h), i)`) & `Art. 116(2)` `10%` D212 (`lit. a), b)`).

## Part II — 13 Formal Separating Divergence Witnesses (`decide +kernel`) & Adjudications
1.  `div01_rat_art66_vs_int_truncation` — Exact `Rat` + `Art. 66` half-down rounding (`SpecA`) vs integer-bani floor truncation (`SpecB`).
2.  `div02_dividend_2024_8pct_and_art93_exemptions` — `OUG 156/2024` 2024 `8%` dividends & `Art. 93(1)(a)` state-bond exemption (`SpecA` covers; `SpecB` 2025+ only).
3.  `div03_liquidation_contribution_deduction_art94_11` — `Art. 94(11)` & `Art. 93(2)(g)` capital-contribution deduction (`SpecA` models; `SpecB` takes pre-netted amount).
4.  `div04_broker_oversell_silent_clamp_bug_specA` — **BUG IN SPECA**: silently clamps `qtySold > openQty` to `openQty`; `SpecB` rejects oversell (`none`).
5.  `div05_broker_wac_basis_conservation_bug_specA` — **BUG IN SPECA**: per-lot cost storage after WAC sale destroys basis conservation by `+2,000 lei` on 2-sale sequence; `SpecB` pooled symbol cost conserves basis!
6.  `div06_broker_wac_int_div_drift_specB` — `SpecB` integer floor division in `soldCost := l.cost * s.qty / l.qty` causes sub-ban drift vs exact `Rat`.
7.  `div07_art119_carryforward_truncation_and_malformed_vintages` — `Art. 119(2)` fractional `70%` cap loss-balance truncation in `SpecA` (`leftoverRat.num / den`) vs cap truncation in `SpecB`, plus future-dated vintage handling.
8.  `div08_pillar2_private_pension_cass_base_art100_2_vs_157_6` — **SUBTLE STATUTORY CATCH**: `SpecA` computes Pillar II/III CASS on `gain - 3,000`, making `Art. 100(2)` `"în limita venitului impozabil"` unreachable; verbatim `Art. 99(2)` + `Art. 157^6` applies CASS to `payout - 3,000`, exercising the `Art. 100(2)` clamp (`SpecB` formula accepts external `cass`).
9.  `div09_agri_fodder_exemption_and_nested_truncation` — `Art. 105(4)` own-livestock fodder exemption (`SpecA`) + triple nested integer division in `SpecB.cropIncome`.
10. `div10_prizes_art108_2_promo_exclusion` — `Art. 108(2)` promotional materials / commercial discounts (`0` in `SpecA` vs taxed in `SpecB`).
11. `div11_art111_leap_year_anniversary_bug_specB` — **BUG IN SPECB**: `Date.addYears` turns `2024-02-29` into invalid `2027-02-29` / `2026-02-29`, which Hinnant maps to March 1 (overtaxing inter vivos `3%` vs `1%` and undertaxing inheritance `0%` vs `1%`); `SpecA` matches Romanian Civil Code `Art. 2.552(2)`.
12. `div12_art111_missing_grid_blocker_and_4s1_20_80_and_inheritance_grid` — Missing notary grid `Verdict` blocker, `Art. 111(4^1)(b),(c)` `20%/80%` floors, `Art. 111(4)` grid on inheritance, `Art. 111(2^2)` subsequent `dare in plata`, & `Art. 111(7)/(7^1)` budget split.
13. `div13_art115_lit_g_affidavit_timber_and_anrp_k1_advance` — `Art. 115(1^1)` registered `lit. g)` `0%`, `Art. 114(2)(e),(f)` `≤ 20 mc` timber `0%`, & `Art. 115(1^2),(2^1)` ANRP `lit. k^1)` advance payment vs `SpecB` unconditional `10%`.
-/

/-! ## 0. Canonical Domain Translation Bridges & Core Arithmetic Lemmas -/

/-- Embed SpecB's Gregorian `Date` into Core `Day` (`ymd`). -/
def dateToDay (dt : Date) : Day :=
  ymd (dt.y : Int) dt.m dt.d

/-- Embed SpecB's `Date` into SpecA's `CalDate`. -/
def dateToCalDate (dt : Date) : CalDate :=
  { year := dt.y, month := dt.m, day := dt.d }

/-- Exact 16-to-16 bijection between SpecA `PlantCategory` and SpecB `Crop`. -/
def plantToCrop : PlantCategory → Crop
  | .cereals             => .cereale
  | .oilseeds            => .oleaginoase
  | .potatoes            => .cartof
  | .sugarBeet           => .sfeclaZahar
  | .tobacco             => .tutun
  | .hopsBearing         => .hamei
  | .fieldVegetables     => .legumeCamp
  | .protectedVegetables => .legumeProtejate
  | .grainLegumes        => .leguminoaseBoabe
  | .orchardsBearing     => .pomi
  | .vineyardsBearing    => .vie
  | .fruitShrubs         => .arbustiFructiferi
  | .flowersOrnamentals  => .flori
  | .medicinalAromatic   => .medicinale
  | .strawberries        => .capsun
  | .fodderCrops         => .furajere

/-- Exact 7-to-7 bijection between SpecA `AnimalCategory` and SpecB `Animal`. -/
def animalToSpecB : AnimalCategory → Animal
  | .cows      => .vaci
  | .buffaloes => .bivolite
  | .sheep     => .oi
  | .goats     => .capre
  | .pigs      => .porciIngrasat
  | .bees      => .albine
  | .poultry   => .pasariCurte

/-- Bijection between SpecA `CryptoTx` and SpecB `CryptoTxn`. -/
def cryptoTxToSpecB (tx : CryptoTx) : CryptoTxn :=
  { salePrice := tx.salePriceBani
    acquisitionPrice := tx.acquisitionPriceBani
    directCosts := tx.directFeesBani }

/-- Core Nat-to-Int Hinnant arithmetic helper for non-negative shifted years. -/
private theorem hinnant_nat_int_eq (yn mp d : Nat) (h1 : 1 ≤ (153 * mp + 2) / 5 + d) :
    let eraI : Int := (yn : Int) / 400
    let yoeI : Int := (yn : Int) - eraI * 400
    let doyI : Int := (153 * (mp : Int) + 2) / 5 + (d : Int) - 1
    let doeI : Int := yoeI * 365 + yoeI / 4 - yoeI / 100 + doyI
    let eraN : Nat := yn / 400
    let yoeN : Nat := yn - eraN * 400
    let doyN : Nat := (153 * mp + 2) / 5 + d - 1
    let doeN : Nat := yoeN * 365 + yoeN / 4 - yoeN / 100 + doyN
    eraI * 146097 + doeI = ((eraN * 146097 + doeN : Nat) : Int) := by
  dsimp only
  have hera_le : (yn / 400) * 400 ≤ yn := Nat.div_mul_le_self yn 400
  have h100_le : (yn - yn / 400 * 400) / 100 ≤ (yn - yn / 400 * 400) * 365 + (yn - yn / 400 * 400) / 4 := by omega
  have hc_era : (yn : Int) / 400 = ((yn / 400 : Nat) : Int) := by omega
  have hc_yoe : (yn : Int) - ((yn / 400 : Nat) : Int) * 400 = ((yn - yn / 400 * 400 : Nat) : Int) := by omega
  have hc_d4 : ((yn - yn / 400 * 400 : Nat) : Int) / 4 = (((yn - yn / 400 * 400) / 4 : Nat) : Int) := by omega
  have hc_d100 : ((yn - yn / 400 * 400 : Nat) : Int) / 100 = (((yn - yn / 400 * 400) / 100 : Nat) : Int) := by omega
  have hc_d5 : (153 * (mp : Int) + 2) / 5 = (((153 * mp + 2) / 5 : Nat) : Int) := by omega
  rw [hc_era, hc_yoe, hc_d4, hc_d100, hc_d5]
  omega

/-- Universal Gregorian calendar bridge: for every date with `y ≥ 1`, `1 ≤ m ≤ 12`, and `1 ≤ d`,
    Core `ymd` and SpecB's `Date.toDays` differ by the exact constant Unix-epoch shift `719468`. -/
theorem dateToDay_eq_toDays (dt : Date) (hy : 1 ≤ dt.y) (hm1 : 1 ≤ dt.m) (hm2 : dt.m ≤ 12)
    (hd1 : 1 ≤ dt.d) :
    dateToDay dt = (dt.toDays : Int) - 719468 := by
  unfold dateToDay ymd Date.toDays
  by_cases hle2 : dt.m ≤ 2
  · have hgt2 : ¬(dt.m > 2) := by omega
    have hmp : ((dt.m : Int) + 9) = (((dt.m + 9) % 12 : Nat) : Int) := by omega
    have hy' : (dt.y : Int) - 1 = ((dt.y - 1 : Nat) : Int) := by omega
    simp only [hle2, hgt2, ↓reduceIte, hy', hmp]
    have hcore := hinnant_nat_int_eq (dt.y - 1) ((dt.m + 9) % 12) dt.d (by omega)
    dsimp only at hcore ⊢
    exact congrArg (· - 719468) hcore
  · have hgt2 : dt.m > 2 := by omega
    have hmp : ((dt.m : Int) + -3) = (((dt.m + 9) % 12 : Nat) : Int) := by omega
    simp only [hle2, hgt2, ↓reduceIte, hmp]
    have hcore := hinnant_nat_int_eq dt.y ((dt.m + 9) % 12) dt.d (by omega)
    dsimp only at hcore ⊢
    exact congrArg (· - 719468) hcore

/-- Date ordering bridge: for valid dates (`y ≥ 1, 1 ≤ m ≤ 12, 1 ≤ d`), SpecB's `a.onOrAfter b`
    agrees identically with Core `dateToDay b ≤ dateToDay a`. -/
theorem onOrAfter_iff_day_le (a b : Date)
    (hya : 1 ≤ a.y) (hma1 : 1 ≤ a.m) (hma2 : a.m ≤ 12) (hda1 : 1 ≤ a.d)
    (hyb : 1 ≤ b.y) (hmb1 : 1 ≤ b.m) (hmb2 : b.m ≤ 12) (hdb1 : 1 ≤ b.d) :
    a.onOrAfter b = decide (dateToDay b ≤ dateToDay a) := by
  have ha := dateToDay_eq_toDays a hya hma1 hma2 hda1
  have hb := dateToDay_eq_toDays b hyb hmb1 hmb2 hdb1
  unfold Date.onOrAfter
  rw [ha, hb]
  by_cases h : b.toDays ≤ a.toDays
  · have h' : (b.toDays : Int) - 719468 ≤ (a.toDays : Int) - 719468 := by omega
    simp [h, h']
  · have h' : ¬((b.toDays : Int) - 719468 ≤ (a.toDays : Int) - 719468) := by omega
    simp [h, h']

/-- Milestone day identities connecting SpecB `Date` constants to SpecA `Day` constants. -/
theorem milestone_days_eq :
    dateToDay day2026 = day2026ReformStart ∧
    dateToDay legea141Day = dayLegea141Start ∧
    dateToDay art101_1RepealDay = dayArt101_1Repealed := by
  decide +kernel

/-- Core exact-`Rat` floor lemma: for any `n : Int` and positive `d : Int`, `((n : Rat) / (d : Rat)).floor = n / d`. -/
private theorem rat_int_div_floor (n : Int) (d : Int) (hd : 0 < d) :
    ((n : Rat) / (d : Rat)).floor = n / d := by
  have hd_rat : (0 : Rat) < (d : Rat) := Rat.intCast_lt_intCast.mpr hd
  let q : Int := n / d
  let r : Int := n % d
  have hdm : d * q + r = n := Int.mul_ediv_add_emod n d
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
  have hrd : r < d := Int.emod_lt_of_pos n hd
  have hle : (q : Rat) ≤ (n : Rat) / (d : Rat) := by
    have hmul : (q : Rat) * (d : Rat) ≤ (n : Rat) := by
      rw [← Rat.intCast_mul]
      exact Rat.intCast_le_intCast.mpr (by have : q * d = d * q := Int.mul_comm q d; omega)
    by_cases hlt : (n : Rat) / (d : Rat) < (q : Rat)
    · have h2 : (n : Rat) < (q : Rat) * (d : Rat) := (Rat.div_lt_iff hd_rat).mp hlt
      grind
    · grind
  have hlt : (n : Rat) / (d : Rat) < ((q + 1 : Int) : Rat) := by
    rw [Rat.div_lt_iff hd_rat, ← Rat.intCast_mul]
    have hmul : (q + 1) * d = d * q + d := by rw [Int.add_mul, Int.one_mul, Int.mul_comm]
    exact Rat.intCast_lt_intCast.mpr (by omega)
  have h1 : q ≤ ((n : Rat) / (d : Rat)).floor := Rat.le_floor_iff.mpr hle
  have h2 : (((n : Rat) / (d : Rat)).floor : Rat) < ((q + 1 : Int) : Rat) := by
    have hf := Rat.floor_le ((n : Rat) / (d : Rat))
    grind
  have h3 : ((n : Rat) / (d : Rat)).floor < q + 1 := Rat.intCast_lt_intCast.mp h2
  omega

/-- Universal floor equivalence between exact-`Rat` percentage `(x : Rat) * ((p : Nat) / (100 : Nat))`
    (for `x ≥ 0`) and SpecB's integer-bani `pct (p * 100) x`. -/
private theorem rat_pct_floor_eq_specB (p : Nat) (x : Int) (hx : 0 ≤ x) :
    ((x : Rat) * ((p : Rat) / ((100 : Nat) : Rat))).floor = pct (p * 100) x := by
  have hmul : (x : Rat) * ((p : Rat) / ((100 : Nat) : Rat)) =
      ((x * (p : Int) : Int) : Rat) / ((100 : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def]
    rfl
  rw [hmul, rat_int_div_floor (x * (p : Int)) 100 (by omega)]
  unfold pct
  rw [Int.max_eq_right hx]
  have h100 : (((p * 100 : Nat) : Int)) = (p : Int) * 100 := by omega
  rw [h100, ← Int.mul_assoc]
  have hdiv : (x * (p : Int)) * 100 / 10000 = (x * (p : Int)) / 100 := by omega
  exact hdiv.symm

/-- Universal exact-`Rat` equivalence on whole-leu amounts `lei k = k * 100` (for `k ≥ 0`):
    `(lei k : Rat) * ((p : Nat) / (100 : Nat)) = (pct (p * 100) (lei k) : Rat)` with ZERO rounding discrepancy! -/
private theorem rat_pct_whole_lei_eq_specB (p : Nat) (k : Int) (hk : 0 ≤ k) :
    ((lei k : Rat) * ((p : Rat) / ((100 : Nat) : Rat))) = (pct (p * 100) (lei k) : Rat) := by
  have hle : 0 ≤ k * 100 := by omega
  have hpct : pct (p * 100) (lei k) = k * (p : Int) := by
    unfold pct lei
    rw [Int.max_eq_right hle]
    have h100 : (((p * 100 : Nat) : Int)) = (p : Int) * 100 := by omega
    rw [h100]
    have hmul : k * 100 * ((p : Int) * 100) = (k * (p : Int)) * 10000 := by
      rw [Int.mul_assoc, Int.mul_comm 100 ((p : Int) * 100), Int.mul_assoc, ← Int.mul_assoc]; rfl
    rw [hmul]
    exact Int.mul_ediv_cancel (k * (p : Int)) (by decide)
  rw [hpct]
  unfold lei
  rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
  have hc : ((100 : Int) : Rat) = ((100 : Nat) : Rat) := rfl
  rw [hc, Rat.mul_assoc]
  have hcancel : ((100 : Nat) : Rat) * ((p : Rat) / ((100 : Nat) : Rat)) = (p : Rat) := by
    rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm ((100 : Nat) : Rat), Rat.mul_assoc]
    have h1 : ((100 : Nat) : Rat) * ((100 : Nat) : Rat)⁻¹ = 1 := by decide +kernel
    rw [h1, Rat.mul_one]
  rw [hcancel]

/-- Helper: `((a : Int) : Rat) + q` floor additivity for integer shifts. -/
private theorem rat_int_add_floor (a : Int) (q : Rat) :
    ((a : Rat) + q).floor = a + q.floor := by
  have h1 : ((a + q.floor : Int) : Rat) ≤ (a : Rat) + q := by
    rw [Rat.intCast_add]
    exact Rat.add_le_add_left.mpr (Rat.floor_le q)
  have h2 : (a : Rat) + q < ((a + q.floor + 1 : Int) : Rat) := by
    rw [Rat.intCast_add, Rat.intCast_add]
    have hq : q < (q.floor : Rat) + 1 := by
      have hlt := Rat.lt_floor_add_one q
      rw [Rat.intCast_add] at hlt
      exact hlt
    rw [Rat.add_assoc]
    exact Rat.add_lt_add_left.mpr hq
  have hl := Rat.le_floor_iff.mpr h1
  have hu : (((a : Rat) + q).floor : Rat) < ((a + q.floor + 1 : Int) : Rat) := by
    have hf := Rat.floor_le ((a : Rat) + q)
    grind
  have hu' : ((a : Rat) + q).floor < a + q.floor + 1 := Rat.intCast_lt_intCast.mp hu
  omega

/-- Helper: `intMaxZero x = pos x` for all `x : Int`. -/
private theorem intMaxZero_eq_pos (x : Int) : intMaxZero x = pos x := by
  unfold intMaxZero pos
  by_cases h : x ≤ 0
  · simp [h, Int.max_eq_left h]
  · have h' : 0 ≤ x := by omega
    simp [h, Int.max_eq_right h']

/-- Helper: `sumInt` over a mapped list matches structural recursion. -/
private theorem sumInt_cons (a : Int) (xs : List Int) :
    sumInt (a :: xs) = a + sumInt xs := by
  have hgen : ∀ (acc : Int) (ys : List Int), ys.foldl (· + ·) acc = acc + ys.foldl (· + ·) 0 := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (acc + y), ih y, Int.add_assoc]
  unfold sumInt
  simp only [List.foldl_cons, Int.zero_add]
  exact hgen a xs

/-! ## Part I — 17 Universal Equivalence Theorems on the Shared Domain -/

/-- E1 (`Art. 97(8^1)`): Resident-broker holding-period rates (`1%/3% -> 3%/6%` at `365d` inclusive)
    agree universally for ALL dates (`y ≥ 1, 1 ≤ m ≤ 12, 1 ≤ d`), ALL holding days `heldDays`, and ALL
    gains `g : Int` (floor-identical for every `g : Int` and exact-`Rat`-identical on every whole-leu
    gain `g = lei k`). -/
theorem equiv_broker_holding_rate (dt : Date) (hy : 1 ≤ dt.y) (hm1 : 1 ≤ dt.m) (hm2 : dt.m ≤ 12)
    (hd1 : 1 ≤ dt.d) (heldDays : Nat) (g : Int) (k : Int) :
    (brokerHoldingRate (dateToDay dt) heldDays).num * 100 = brokerRateBps dt heldDays ∧
    (evalBrokerGainTax (dateToDay dt) heldDays g).floor = pct (brokerRateBps dt heldDays) g ∧
    evalBrokerGainTax (dateToDay dt) heldDays (lei k) =
      (pct (brokerRateBps dt heldDays) (lei k) : Rat) := by
  have hon : dt.onOrAfter day2026 = decide (day2026ReformStart ≤ dateToDay dt) := by
    rw [← milestone_days_eq.1]
    exact onOrAfter_iff_day_le dt day2026 hy hm1 hm2 hd1 (by decide) (by decide) (by decide) (by decide)
  have hrate : (brokerHoldingRate (dateToDay dt) heldDays).num * 100 = brokerRateBps dt heldDays := by
    unfold brokerHoldingRate brokerRateBps brokerLongTermDays
    rw [hon]
    by_cases hd : dateToDay dt < day2026ReformStart
    · have hnd : ¬(day2026ReformStart ≤ dateToDay dt) := Int.not_le.mpr hd
      simp only [hd, hnd, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hh : 365 ≤ heldDays <;> simp [hh, rate1Pct, rate3Pct]
    · have hge : day2026ReformStart ≤ dateToDay dt := Int.not_lt.mp hd
      simp only [hd, hge, decide_true, ↓reduceIte]
      by_cases hh : 365 ≤ heldDays <;> simp [hh, rate3Pct, rate6Pct]
  have hden : (brokerHoldingRate (dateToDay dt) heldDays).den = 100 := by
    unfold brokerHoldingRate; split <;> split <;> rfl
  refine ⟨hrate, ?_, ?_⟩
  · by_cases hg : g ≤ 0
    · simp only [evalBrokerGainTax, hg, ↓reduceIte, pct, Int.max_eq_left hg, Int.zero_mul, Int.zero_ediv]
      decide +kernel
    · have hg0 : 0 ≤ g := by omega
      simp only [evalBrokerGainTax, hg, ↓reduceIte, Rate.exactBani, Rate.toRat, hden]
      rw [← hrate]
      exact rat_pct_floor_eq_specB _ g hg0
  · by_cases hk : k ≤ 0
    · have hlei : lei k ≤ 0 := by unfold lei; omega
      simp only [evalBrokerGainTax, hlei, ↓reduceIte, pct, Int.max_eq_left hlei, Int.zero_mul, Int.zero_ediv]
      rfl
    · have hk0 : 0 ≤ k := by omega
      have hlei : ¬(lei k ≤ 0) := by unfold lei; omega
      simp only [evalBrokerGainTax, hlei, ↓reduceIte, Rate.exactBani, Rate.toRat, hden]
      rw [← hrate]
      exact rat_pct_whole_lei_eq_specB _ k hk0

/-- E2 (`Art. 97(8^5)`): Resident-broker losses (`g ≤ 0`) yield `0` tax universally in both specs. -/
theorem equiv_broker_losses_zero (dt : Date) (heldDays : Nat) (g : Int) (hg : g ≤ 0) :
    evalBrokerGainTax (dateToDay dt) heldDays g = 0 ∧
    pct (brokerRateBps dt heldDays) g = 0 := by
  simp [evalBrokerGainTax, pct, hg, Int.max_eq_left hg]

/-- E3 (`Art. 123(1^2)`): Direct / foreign-broker capital gains (`10%` in 2025 -> `16%` in 2026+)
    agree universally for ALL income years `y`, ALL gains `g : Int` (floor-identical), and ALL
    whole-leu gains `lei k` (exact-`Rat`-identical) with empty prior losses. -/
theorem equiv_direct_capgains_rate_and_noloss (incomeYear : Nat) (g : Int) (k : Int) :
    (directCapGainsRate incomeYear).num * 100 = netGainRateBps incomeYear ∧
    (evalDirectCapGains incomeYear g []).taxExactBani.floor = (netGainYear incomeYear g []).tax ∧
    (evalDirectCapGains incomeYear (lei k) []).taxExactBani =
      ((netGainYear incomeYear (lei k) []).tax : Rat) := by
  have hrate : (directCapGainsRate incomeYear).num * 100 = netGainRateBps incomeYear := by
    unfold directCapGainsRate netGainRateBps
    by_cases h : incomeYear < 2026
    · have h' : ¬(incomeYear ≥ 2026) := by omega
      simp [h, h', rate10Pct]
    · have h' : incomeYear ≥ 2026 := by omega
      simp [h, h', rate16Pct]
  have hden : (directCapGainsRate incomeYear).den = 100 := by
    unfold directCapGainsRate; split <;> rfl
  refine ⟨hrate, ?_, ?_⟩
  · by_cases hg : g ≤ 0
    · simp only [evalDirectCapGains, netGainYear, hg, ↓reduceIte]; decide +kernel
    · have hg0 : 0 ≤ g := by omega
      simp only [evalDirectCapGains, netGainYear, hg, ↓reduceIte, absorbArt119Losses, consumeLosses,
        Int.sub_zero, Rate.toRat, hden]
      have hsub0 : (g : Rat) - 0 = (g : Rat) := by
        rw [Rat.sub_eq_add_neg]; have : -(0 : Rat) = 0 := by decide +kernel
        rw [this, Rat.add_zero]
      rw [hsub0, ← hrate]
      exact rat_pct_floor_eq_specB _ g hg0
  · by_cases hk : k ≤ 0
    · have hlei : lei k ≤ 0 := by unfold lei; omega
      simp only [evalDirectCapGains, netGainYear, hlei, ↓reduceIte]; rfl
    · have hk0 : 0 ≤ k := by omega
      have hlei : ¬(lei k ≤ 0) := by unfold lei; omega
      simp only [evalDirectCapGains, netGainYear, hlei, ↓reduceIte, absorbArt119Losses, consumeLosses,
        Int.sub_zero, Rate.toRat, hden]
      have hsub0 : (lei k : Rat) - 0 = (lei k : Rat) := by
        rw [Rat.sub_eq_add_neg]; have : -(0 : Rat) = 0 := by decide +kernel
        rw [this, Rat.add_zero]
      rw [hsub0, ← hrate]
      exact rat_pct_whole_lei_eq_specB _ k hk0

/-- E4 (`Art. 97(7)` + `Legea 141/2025 Art. VII(1)(c),(2)`): For EVERY date `dt ≥ 2025-01-01`,
    EVERY 2025-interim protection flag `interim25`, and EVERY gross dividend `g` / `lei k`,
    dividend rates (`10% -> 16%`, `10%` protected) and tax outputs agree universally. -/
theorem equiv_dividends_2025_2026_and_interim2025 (dt : Date) (hy : 1 ≤ dt.y) (hm1 : 1 ≤ dt.m)
    (hm2 : dt.m ≤ 12) (hd1 : 1 ≤ dt.d) (h2025 : dayOug156Start ≤ dateToDay dt) (interim25 : Bool)
    (g k : Int) :
    let fA (amt : Int) : DividendFacts :=
      { distDay := dateToDay dt
        grossDividendBani := amt
        is2024InterimProtected := false
        is2025InterimProtected := interim25
        paidByYearEnd := true }
    (dividendTaxRate (fA g)).num * 100 = investmentRateBps .dividend dt interim25 ∧
    (evalDividendTax (fA g)).taxExactBani.floor = investmentTax .dividend dt interim25 g ∧
    (evalDividendTax (fA (lei k))).taxExactBani =
      (investmentTax .dividend dt interim25 (lei k) : Rat) := by
  have hon : dt.onOrAfter day2026 = decide (day2026ReformStart ≤ dateToDay dt) := by
    rw [← milestone_days_eq.1]
    exact onOrAfter_iff_day_le dt day2026 hy hm1 hm2 hd1 (by decide) (by decide) (by decide) (by decide)
  have hnot24 : ¬(dateToDay dt < dayOug156Start) := Int.not_lt.mpr h2025
  let fA (amt : Int) : DividendFacts :=
    { distDay := dateToDay dt
      grossDividendBani := amt
      is2024InterimProtected := false
      is2025InterimProtected := interim25
      paidByYearEnd := true }
  have hrate : ∀ amt : Int,
      (dividendTaxRate (fA amt)).num * 100 = investmentRateBps .dividend dt interim25 := by
    intro amt
    unfold dividendTaxRate investmentRateBps fA
    simp only [Bool.false_eq_true, ↓reduceIte, hnot24, hon]
    cases interim25
    · by_cases hd : dateToDay dt < day2026ReformStart
      · have hnd : ¬(day2026ReformStart ≤ dateToDay dt) := Int.not_le.mpr hd
        simp [hd, hnd, rate10Pct]
      · have hge : day2026ReformStart ≤ dateToDay dt := Int.not_lt.mp hd
        simp [hd, hge, rate16Pct]
    · simp [rate10Pct]
  have hden : ∀ amt : Int, (dividendTaxRate (fA amt)).den = 100 := by
    intro amt; unfold dividendTaxRate fA
    simp only [Bool.false_eq_true, ↓reduceIte, hnot24]
    cases interim25
    · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    · rfl
  dsimp only
  refine ⟨hrate g, ?_, ?_⟩
  · by_cases hg : g ≤ 0
    · simp only [evalDividendTax, investmentTax, hg, ↓reduceIte, pct, Int.max_eq_left hg,
        Int.zero_mul, Int.zero_ediv]
      decide +kernel
    · have hg0 : 0 ≤ g := by omega
      simp only [evalDividendTax, investmentTax, hg, ↓reduceIte, Rate.exactBani, Rate.toRat]
      change ((g : Rat) * ((dividendTaxRate (fA g)).num / (dividendTaxRate (fA g)).den)).floor = _
      rw [hden g, ← hrate g]
      exact rat_pct_floor_eq_specB _ g hg0
  · by_cases hk : k ≤ 0
    · have hlei : lei k ≤ 0 := by unfold lei; omega
      simp only [evalDividendTax, investmentTax, hlei, ↓reduceIte, pct, Int.max_eq_left hlei,
        Int.zero_mul, Int.zero_ediv]
      rfl
    · have hk0 : 0 ≤ k := by omega
      have hlei : ¬(lei k ≤ 0) := by unfold lei; omega
      simp only [evalDividendTax, investmentTax, hlei, ↓reduceIte, Rate.exactBani, Rate.toRat]
      change ((lei k : Rat) * ((dividendTaxRate (fA (lei k))).num / (dividendTaxRate (fA (lei k))).den)) = _
      rw [hden (lei k), ← hrate (lei k)]
      exact rat_pct_whole_lei_eq_specB _ k hk0

/-- E5 (`Art. 97(1)-(3)` & `Art. 97^1`): Standard non-exempt interest (`10%`) AND the `Art. 97^1`
    foreign-market RO corporate bond `2025-08-01` effective switch to D212 agree universally. -/
theorem equiv_interest_and_art97_1_channel (dt : Date) (hy : 1 ≤ dt.y) (hm1 : 1 ≤ dt.m)
    (hm2 : dt.m ≤ 12) (hd1 : 1 ≤ dt.d) (g k : Int) :
    let mkI (amt : Int) : InterestFacts :=
      { creditOrPayDay := dateToDay dt
        kind := .sightOrTermDeposit
        grossInterestBani := amt
        exemption := .none }
    (evalInterestTax (mkI g)).taxExactBani.floor =
      investmentTax .termInterest dt false g ∧
    (evalInterestTax (mkI (lei k))).taxExactBani =
      (investmentTax .termInterest dt false (lei k) : Rat) ∧
    (decide (dayLegea141Start ≤ dateToDay dt) = art97_1Applies dt) := by
  have h141 : art97_1Applies dt = decide (dayLegea141Start ≤ dateToDay dt) := by
    unfold art97_1Applies
    rw [← milestone_days_eq.2.1]
    exact onOrAfter_iff_day_le dt legea141Day hy hm1 hm2 hd1 (by decide) (by decide) (by decide) (by decide)
  dsimp only
  refine ⟨?_, ?_, h141.symm⟩
  · by_cases hg : g ≤ 0
    · simp only [evalInterestTax, Art93Exemption.isExempt, hg, decide_true, Bool.false_or,
        ↓reduceIte, investmentTax, investmentRateBps, pct, Int.max_eq_left hg, Int.zero_mul, Int.zero_ediv]
      decide +kernel
    · have hg0 : 0 ≤ g := by omega
      simp only [evalInterestTax, Art93Exemption.isExempt, hg, decide_false, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, investmentTax, investmentRateBps, Rate.exactBani, Rate.toRat, rate10Pct]
      exact rat_pct_floor_eq_specB 10 g hg0
  · by_cases hk : k ≤ 0
    · have hlei : lei k ≤ 0 := by unfold lei; omega
      simp only [evalInterestTax, Art93Exemption.isExempt, hlei, decide_true, Bool.false_or,
        ↓reduceIte, investmentTax, investmentRateBps, pct, Int.max_eq_left hlei, Int.zero_mul, Int.zero_ediv]
      rfl
    · have hk0 : 0 ≤ k := by omega
      have hlei : ¬(lei k ≤ 0) := by unfold lei; omega
      simp only [evalInterestTax, Art93Exemption.isExempt, hlei, decide_false, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, investmentTax, investmentRateBps, Rate.exactBani, Rate.toRat, rate10Pct]
      exact rat_pct_whole_lei_eq_specB 10 k hk0

/-- E6 (`Art. 97(5)`): Corporate liquidation / capital reduction `10%` final withholding tax on a
    net positive distribution excess agrees universally (`contribution = 0`). -/
theorem equiv_liquidation_10pct_net_base (dt : Date) (netExcess k : Int) :
    let mkL (amt : Int) : LiquidationFacts :=
      { distributionBani := amt
        contributionOrFiscalValueBani := 0
        isCapitalReduction := false
        isPureContributionReturn := false }
    (evalLiquidationTax (mkL netExcess)).taxExactBani.floor =
      investmentTax .liquidation dt false netExcess ∧
    (evalLiquidationTax (mkL (lei k))).taxExactBani =
      (investmentTax .liquidation dt false (lei k) : Rat) := by
  dsimp only
  constructor
  · by_cases hx : netExcess ≤ 0
    · have hm : intMaxZero (netExcess - 0) = 0 := by unfold intMaxZero; simp [hx]
      simp only [evalLiquidationTax, Bool.false_eq_true, ↓reduceIte, hm, Int.le_refl,
        investmentTax, investmentRateBps, pct, Int.max_eq_left hx, Int.zero_mul, Int.zero_ediv]
      decide +kernel
    · have hx0 : 0 ≤ netExcess := by omega
      have hm : intMaxZero (netExcess - 0) = netExcess := by unfold intMaxZero; simp [hx]
      simp only [evalLiquidationTax, Bool.false_eq_true, ↓reduceIte, hm, hx,
        investmentTax, investmentRateBps, Rate.exactBani, Rate.toRat, rate10Pct]
      exact rat_pct_floor_eq_specB 10 netExcess hx0
  · by_cases hk : k ≤ 0
    · have hlei : lei k ≤ 0 := by unfold lei; omega
      have hm : intMaxZero (lei k - 0) = 0 := by unfold intMaxZero; simp [hlei]
      simp only [evalLiquidationTax, Bool.false_eq_true, ↓reduceIte, hm, Int.le_refl,
        investmentTax, investmentRateBps, pct, Int.max_eq_left hlei, Int.zero_mul, Int.zero_ediv]
      rfl
    · have hk0 : 0 ≤ k := by omega
      have hlei : ¬(lei k ≤ 0) := by unfold lei; omega
      have hm : intMaxZero (lei k - 0) = lei k := by unfold intMaxZero; simp [hlei]
      simp only [evalLiquidationTax, Bool.false_eq_true, ↓reduceIte, hm, hlei,
        investmentTax, investmentRateBps, Rate.exactBani, Rate.toRat, rate10Pct]
      exact rat_pct_whole_lei_eq_specB 10 k hk0

/-- Fast O(12)-case calendar decomposition helper for `Date.toDays`. -/
private def monthDayOffset (y m : Nat) : Nat :=
  match m with
  | 1 => 0
  | 2 => 31
  | 3 => if isLeapYear (y : Int) then 60 else 59
  | 4 => if isLeapYear (y : Int) then 91 else 90
  | 5 => if isLeapYear (y : Int) then 121 else 120
  | 6 => if isLeapYear (y : Int) then 152 else 151
  | 7 => if isLeapYear (y : Int) then 182 else 181
  | 8 => if isLeapYear (y : Int) then 213 else 212
  | 9 => if isLeapYear (y : Int) then 244 else 243
  | 10 => if isLeapYear (y : Int) then 274 else 273
  | 11 => if isLeapYear (y : Int) then 305 else 304
  | _ => if isLeapYear (y : Int) then 335 else 334

private def yearBaseDays (y : Nat) : Nat :=
  let era := y / 400
  let yoe := y - era * 400
  era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100)

private theorem leap_year_diff_days (y : Nat) (hy : 1 ≤ y) :
    yearBaseDays y = yearBaseDays (y - 1) + (if isLeapYear (y : Int) then 366 else 365) := by
  have hleap_nat : isLeapYear (y : Int) = ((y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)) := by
    unfold isLeapYear
    have h4 : ((y : Int) % 4 == 0) = (y % 4 == 0) := by
      have hc : (y : Int) % 4 = ((y % 4 : Nat) : Int) := by omega
      rw [hc]; cases y % 4 <;> rfl
    have h100 : ((y : Int) % 100 != 0) = (y % 100 != 0) := by
      have hc : (y : Int) % 100 = ((y % 100 : Nat) : Int) := by omega
      rw [hc]; cases y % 100 <;> rfl
    have h400 : ((y : Int) % 400 == 0) = (y % 400 == 0) := by
      have hc : (y : Int) % 400 = ((y % 400 : Nat) : Int) := by omega
      rw [hc]; cases y % 400 <;> rfl
    rw [h4, h100, h400]
  rw [hleap_nat]
  unfold yearBaseDays
  dsimp only
  by_cases h400 : y % 400 = 0
  · simp [h400]; omega
  · by_cases h100 : y % 100 = 0
    · simp [h400, h100]; omega
    · by_cases h4 : y % 4 = 0
      · simp [h400, h100, h4]; omega
      · simp [h400, h100, h4]; omega

private theorem toDays_as_yearBase (y m d : Nat) :
    (Date.mk y m d).toDays =
      yearBaseDays (if m ≤ 2 then y - 1 else y) + ((153 * ((m + 9) % 12) + 2) / 5 + d - 1) := by
  unfold Date.toDays yearBaseDays
  dsimp only
  omega

private theorem toDays_eq_jan1_add (y m d : Nat) (hy : 1 ≤ y) (hm1 : 1 ≤ m) (hm2 : m ≤ 12)
    (hd1 : 1 ≤ d) :
    (Date.mk y m d).toDays = (Date.mk y 1 1).toDays + monthDayOffset y m + (d - 1) := by
  have hdiff := leap_year_diff_days y hy
  rw [toDays_as_yearBase y m d, toDays_as_yearBase y 1 1]
  have hmc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
             m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold monthDayOffset;
     simp only [show (1 : Nat) ≤ 2 by decide, show (2 : Nat) ≤ 2 by decide,
       show ¬(3 ≤ 2) by decide, show ¬(4 ≤ 2) by decide, show ¬(5 ≤ 2) by decide,
       show ¬(6 ≤ 2) by decide, show ¬(7 ≤ 2) by decide, show ¬(8 ≤ 2) by decide,
       show ¬(9 ≤ 2) by decide, show ¬(10 ≤ 2) by decide, show ¬(11 ≤ 2) by decide,
       show ¬(12 ≤ 2) by decide, ↓reduceIte,
       Nat.reduceAdd, Nat.reduceMod, Nat.reduceMul, Nat.reduceDiv];
     cases hlp : isLeapYear (y : Int) <;>
       simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hdiff ⊢ <;> omega)

private theorem monthDayOffset_step (y m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 11) :
    monthDayOffset y m + daysInMonth (y : Int) m = monthDayOffset y (m + 1) := by
  have hmc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
             m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold monthDayOffset daysInMonth;
     cases isLeapYear (y : Int) <;> simp)

private theorem monthDayOffset_mono (y m1 m2 : Nat) (hm1 : 1 ≤ m1) (hlt : m1 < m2) (hm2 : m2 ≤ 12) :
    monthDayOffset y m1 + daysInMonth (y : Int) m1 ≤ monthDayOffset y m2 := by
  induction m2 with
  | zero => omega
  | succ k ih =>
    by_cases heq : m1 = k
    · subst heq
      have hst := monthDayOffset_step y m1 hm1 (by omega)
      omega
    · have hih := ih (by omega) (by omega)
      have hst := monthDayOffset_step y k (by omega) (by omega)
      omega

private theorem monthDayOffset_end_le (y m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    monthDayOffset y m + daysInMonth (y : Int) m ≤ if isLeapYear (y : Int) then 366 else 365 := by
  have hmc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
             m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold monthDayOffset daysInMonth;
     cases isLeapYear (y : Int) <;> simp)

private theorem jan1_succ_eq (y : Nat) (hy : 1 ≤ y) :
    (Date.mk (y + 1) 1 1).toDays =
      (Date.mk y 1 1).toDays + (if isLeapYear (y : Int) then 366 else 365) := by
  have hdiff := leap_year_diff_days y hy
  rw [toDays_as_yearBase (y + 1) 1 1, toDays_as_yearBase y 1 1]
  simp only [show (1 : Nat) ≤ 2 by decide, ↓reduceIte, Nat.add_sub_cancel]
  omega

private theorem jan1_mono (y1 y2 : Nat) (hy1 : 1 ≤ y1) (hlt : y1 < y2) :
    (Date.mk y1 1 1).toDays + (if isLeapYear (y1 : Int) then 366 else 365) ≤
      (Date.mk y2 1 1).toDays := by
  induction y2 with
  | zero => omega
  | succ k ih =>
    by_cases heq : y1 = k
    · subst heq; rw [jan1_succ_eq y1 hy1]; exact Nat.le_refl _
    · have hih := ih (by omega)
      have hstep := jan1_succ_eq k (by omega)
      omega

/-- Exact lexicographic equivalence for `Date.toDays` on ALL valid Gregorian dates (`O(12)` fast proof). -/
private theorem toDays_le_iff_lex (a b : Date)
    (hya : 1 ≤ a.y) (hma1 : 1 ≤ a.m) (hma2 : a.m ≤ 12) (hda1 : 1 ≤ a.d) (hda2 : a.d ≤ daysInMonth (a.y : Int) a.m)
    (hyb : 1 ≤ b.y) (hmb1 : 1 ≤ b.m) (hmb2 : b.m ≤ 12) (hdb1 : 1 ≤ b.d) (hdb2 : b.d ≤ daysInMonth (b.y : Int) b.m) :
    (b.toDays ≤ a.toDays) ↔
      (b.y < a.y ∨ (b.y = a.y ∧ (b.m < a.m ∨ (b.m = a.m ∧ b.d ≤ a.d)))) := by
  have ha := toDays_eq_jan1_add a.y a.m a.d hya hma1 hma2 hda1
  have hb := toDays_eq_jan1_add b.y b.m b.d hyb hmb1 hmb2 hdb1
  have ha_end := monthDayOffset_end_le a.y a.m hma1 hma2
  have hb_end := monthDayOffset_end_le b.y b.m hmb1 hmb2
  rcases a with ⟨ay, am, ad⟩
  rcases b with ⟨by', bm, bd⟩
  dsimp only at *
  rcases Nat.lt_trichotomy by' ay with hylt | hyeq | hygt
  · have hjm := jan1_mono by' ay hyb hylt
    constructor <;> intro _ <;> omega
  · subst hyeq
    rcases Nat.lt_trichotomy bm am with hmlt | hmeq | hmgt
    · have hmm := monthDayOffset_mono by' bm am hmb1 hmlt hma2
      constructor <;> intro _ <;> omega
    · subst hmeq
      constructor <;> intro h
      · right; exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
      · omega
    · have hmm := monthDayOffset_mono by' am bm hma1 hmgt hmb2
      constructor <;> intro h
      · omega
      · rcases h with h | ⟨_, h | ⟨_, _⟩⟩ <;> omega
  · have hjm := jan1_mono ay by' hya hygt
    constructor <;> intro h
    · omega
    · rcases h with h | ⟨_, _⟩ <;> omega

/-- E7 (`Art. 157^6` & `Art. 220^8(4)`): Any valid Gregorian date `(y, m, d)` lies in
    `[2025-08-01, 2028-01-01)` iff `(2025, 8) ≤ (y, m) ≤ (2027, 12)`. -/
theorem equiv_pension_cass_window (dt : Date) (hy : 1 ≤ dt.y) (hm1 : 1 ≤ dt.m) (hm2 : dt.m ≤ 12)
    (hd1 : 1 ≤ dt.d) (hd2 : dt.d ≤ daysInMonth (dt.y : Int) dt.m) :
    pensionCassActive (dateToDay dt) = pensionCassApplies ⟨dt.y, dt.m⟩ := by
  have hd_eq := dateToDay_eq_toDays dt hy hm1 hm2 hd1
  have hs_eq : dayLegea141Start = ((Date.mk 2025 8 1).toDays : Int) - 719468 := by decide +kernel
  have he_eq : dayPensionCassSunset = ((Date.mk 2028 1 1).toDays : Int) - 719468 := by decide +kernel
  have hge := toDays_le_iff_lex dt ⟨2025, 8, 1⟩ hy hm1 hm2 hd1 hd2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlt := toDays_le_iff_lex dt ⟨2028, 1, 1⟩ hy hm1 hm2 hd1 hd2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold pensionCassActive pensionCassWindow Window.contains pensionCassApplies YearMonth.key
  rw [hd_eq, hs_eq, he_eq]
  dsimp only at hge hlt ⊢
  by_cases hA : 2025 * 12 + 8 ≤ dt.y * 12 + dt.m ∧ dt.y * 12 + dt.m ≤ 2027 * 12 + 12
  · have h1 : (Date.mk 2025 8 1).toDays ≤ dt.toDays := hge.mpr (by omega)
    have h2 : ¬((Date.mk 2028 1 1).toDays ≤ dt.toDays) := by intro hc; have := hlt.mp hc; omega
    have h1' : ((Date.mk 2025 8 1).toDays : Int) - 719468 ≤ (dt.toDays : Int) - 719468 := by omega
    have h2' : (dt.toDays : Int) - 719468 < ((Date.mk 2028 1 1).toDays : Int) - 719468 := by omega
    simp [hA.1, hA.2, h1', h2']
  · by_cases hlow : dt.y * 12 + dt.m < 2025 * 12 + 8
    · have h1 : ¬((Date.mk 2025 8 1).toDays ≤ dt.toDays) := by intro hc; have := hge.mp hc; omega
      have h1' : ¬(((Date.mk 2025 8 1).toDays : Int) - 719468 ≤ (dt.toDays : Int) - 719468) := by omega
      have hlow' : ¬(2025 * 12 + 8 ≤ dt.y * 12 + dt.m) := by omega
      simp [h1', hlow']
    · have hhigh : 2027 * 12 + 12 < dt.y * 12 + dt.m := by omega
      have h2 : (Date.mk 2028 1 1).toDays ≤ dt.toDays := hlt.mpr (by omega)
      have h2' : ¬((dt.toDays : Int) - 719468 < ((Date.mk 2028 1 1).toDays : Int) - 719468) := by omega
      have hhigh' : ¬(dt.y * 12 + dt.m ≤ 2027 * 12 + 12) := by omega
      simp [h2', hhigh']

/-- E8 (`Art. 157^6`, `Art. 100(1)`, `Art. 101(2)`): For EVERY valid date `dt` (inside OR outside
    `[2025-08-01, 2028-01-01)`) and EVERY whole-leu monthly pension `lei k`, SpecA and SpecB produce
    IDENTICAL exact-`Rat` monthly CASS, monthly taxable pension base, AND monthly PIT! -/
theorem equiv_pension_cass_and_pit_whole_lei (dt : Date) (hy : 1 ≤ dt.y) (hm1 : 1 ≤ dt.m)
    (hm2 : dt.m ≤ 12) (hd1 : 1 ≤ dt.d) (hd2 : dt.d ≤ daysInMonth (dt.y : Int) dt.m) (k : Int) :
    pensionMonthlyCassExact (dateToDay dt) (lei k) = (pensionCass ⟨dt.y, dt.m⟩ (lei k) : Rat) ∧
    pensionMonthlyTaxableExact (dateToDay dt) (lei k) = (pensionTaxable ⟨dt.y, dt.m⟩ (lei k) : Rat) ∧
    pensionMonthlyPitExact (dateToDay dt) (lei k) = (pensionTax ⟨dt.y, dt.m⟩ (lei k) : Rat) := by
  have hwin := equiv_pension_cass_window dt hy hm1 hm2 hd1 hd2
  by_cases hle : k ≤ 3000
  · have h3000 : lei k ≤ pensionThresholdBani := by unfold lei pensionThresholdBani; omega
    have hA := pension_at_or_below_3000_zero_universal (dateToDay dt) (lei k) h3000
    have hB := pension_below_threshold_free ⟨dt.y, dt.m⟩ (lei k) (by unfold lei; omega)
    have htaxA : pensionMonthlyTaxableExact (dateToDay dt) (lei k) = 0 := by
      unfold pensionMonthlyTaxableExact
      rw [hA.1]
      have hsub : (lei k : Rat) - (pensionThresholdBani : Rat) - 0 ≤ 0 := by
        have h0 : -(0 : Rat) = 0 := by decide +kernel
        rw [Rat.sub_eq_add_neg, h0, Rat.add_zero]
        have hleR : (lei k : Rat) ≤ (pensionThresholdBani : Rat) := Rat.intCast_le_intCast.mpr h3000
        have := Rat.add_le_add_right (c := -(pensionThresholdBani : Rat)).mpr hleR
        rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
        exact this
      simp [ratMaxZero, hsub]
    have htaxB : pensionTaxable ⟨dt.y, dt.m⟩ (lei k) = 0 := by
      unfold pensionTaxable
      rw [hB.1]
      unfold pos pensionThreshold lei; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hA.1, hB.1]; rfl
    · rw [htaxA, htaxB]; rfl
    · rw [hA.2.1, hB.2]; rfl
  · have hgt : pensionThresholdBani < lei k := by unfold lei pensionThresholdBani; omega
    have hA := pension_above_3000_closed_form_universal (dateToDay dt) (lei k) hgt
    have hex : lei k - pensionThresholdBani = lei (k - 3000) := by unfold lei pensionThresholdBani; omega
    have hex0 : 0 ≤ k - 3000 := by omega
    cases hact : pensionCassActive (dateToDay dt)
    · have hactB : pensionCassApplies ⟨dt.y, dt.m⟩ = false := by rw [← hwin, hact]
      have hA' := hA.2 hact
      have hcassB : pensionCass ⟨dt.y, dt.m⟩ (lei k) = 0 := by simp [pensionCass, hactB]
      have htaxB : pensionTaxable ⟨dt.y, dt.m⟩ (lei k) = lei (k - 3000) := by
        unfold pensionTaxable; rw [hcassB]; unfold pos pensionThreshold lei; omega
      have hpitB : pensionTax ⟨dt.y, dt.m⟩ (lei k) = pct 1000 (lei (k - 3000)) := by
        unfold pensionTax; rw [htaxB]
      have htaxA : pensionMonthlyTaxableExact (dateToDay dt) (lei k) = (lei (k - 3000) : Rat) := by
        unfold pensionMonthlyTaxableExact
        rw [hA'.1]
        dsimp only
        have h0 : -(0 : Rat) = 0 := by decide +kernel
        rw [Rat.sub_eq_add_neg _ 0, h0, Rat.add_zero, ← Rat.intCast_sub, hex]
        have hpos : ¬((lei (k - 3000) : Rat) ≤ 0) := by
          have : (0 : Int) < lei (k - 3000) := by unfold lei; omega
          exact Rat.not_le.mpr (Rat.intCast_lt_intCast.mpr this)
        simp only [ratMaxZero, hpos, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [hA'.1, hcassB]; rfl
      · rw [htaxA, htaxB]
      · rw [hA'.2.1, hex, hpitB]
        exact rat_pct_whole_lei_eq_specB 10 (k - 3000) hex0
    · have hactB : pensionCassApplies ⟨dt.y, dt.m⟩ = true := by rw [← hwin, hact]
      have hA' := hA.1 hact
      have hcassB : pensionCass ⟨dt.y, dt.m⟩ (lei k) = (k - 3000) * 10 := by
        unfold pensionCass; simp only [hactB, ↓reduceIte]
        unfold pensionThreshold pct lei; omega
      have htaxB : pensionTaxable ⟨dt.y, dt.m⟩ (lei k) = (k - 3000) * 90 := by
        unfold pensionTaxable; rw [hcassB]; unfold pos pensionThreshold lei; omega
      have hpitB : pensionTax ⟨dt.y, dt.m⟩ (lei k) = (k - 3000) * 9 := by
        unfold pensionTax; rw [htaxB]; unfold pct; omega
      have hcassA : pensionMonthlyCassExact (dateToDay dt) (lei k) = (((k - 3000) * 10 : Int) : Rat) := by
        rw [hA'.1, hex]
        have h := rat_pct_whole_lei_eq_specB 10 (k - 3000) hex0
        have hp : pct (10 * 100) (lei (k - 3000)) = (k - 3000) * 10 := by unfold pct lei; omega
        rw [hp] at h; exact h
      have htaxA : pensionMonthlyTaxableExact (dateToDay dt) (lei k) = (((k - 3000) * 90 : Int) : Rat) := by
        unfold pensionMonthlyTaxableExact
        rw [hcassA]
        dsimp only
        rw [← Rat.intCast_sub, hex, ← Rat.intCast_sub]
        have h90 : lei (k - 3000) - (k - 3000) * 10 = (k - 3000) * 90 := by unfold lei; omega
        rw [h90]
        have hpos : ¬((((k - 3000) * 90 : Int) : Rat) ≤ 0) := by
          have : (0 : Int) < (k - 3000) * 90 := by omega
          exact Rat.not_le.mpr (Rat.intCast_lt_intCast.mpr this)
        simp only [ratMaxZero, hpos, ↓reduceIte]
      have hpitA : pensionMonthlyPitExact (dateToDay dt) (lei k) = (((k - 3000) * 9 : Int) : Rat) := by
        rw [hA'.2.1, hex]
        have h := rat_pct_whole_lei_eq_specB 9 (k - 3000) hex0
        have hp : pct (9 * 100) (lei (k - 3000)) = (k - 3000) * 9 := by unfold pct lei; omega
        rw [hp] at h; exact h
      refine ⟨?_, ?_, ?_⟩
      · rw [hcassA, hcassB]
      · rw [htaxA, htaxB]
      · rw [hpitA, hpitB]

/-- E9 (`Art. 101^1`): Repeal of special-pension progressive tiers on `2025-03-13` agrees universally. -/
theorem equiv_art101_1_repeal_date (dt : Date) (hy : 1 ≤ dt.y) (hm1 : 1 ≤ dt.m) (hm2 : dt.m ≤ 12)
    (hd1 : 1 ≤ dt.d) :
    decide (dateToDay dt < dayArt101_1Repealed) = art101_1InForce dt := by
  unfold art101_1InForce
  have h := onOrAfter_iff_day_le dt art101_1RepealDay hy hm1 hm2 hd1 (by decide) (by decide) (by decide) (by decide)
  rw [milestone_days_eq.2.2] at h
  rw [h]
  by_cases hlt : dateToDay dt < dayArt101_1Repealed
  · have hnge : ¬(dayArt101_1Repealed ≤ dateToDay dt) := Int.not_le.mpr hlt
    simp [hlt, hnge]
  · have hge : dayArt101_1Repealed ≤ dateToDay dt := Int.not_lt.mp hlt
    simp [hlt, hge]

/-- E10 (`Art. 110(2)`): General gambling progressive withholding (`3%/20%/40%` before `2025-08-01`
    and `4%/20%/40%` from `2025-08-01`) agrees universally across ALL dates and ALL gross payouts
    (`floor`-identical for every `g : Int`, exact-`Rat`-identical for every whole-leu `lei k`). -/
theorem equiv_gambling_general_both_regimes (dt : Date) (hy : 1 ≤ dt.y) (hm1 : 1 ≤ dt.m)
    (hm2 : dt.m ≤ 12) (hd1 : 1 ≤ dt.d) (g k : Int) :
    (evalGamblingTax (dateToDay dt) .general g).floor = gamblingTax dt .other g ∧
    evalGamblingTax (dateToDay dt) .general (lei k) = (gamblingTax dt .other (lei k) : Rat) := by
  have hon : dt.onOrAfter legea141Day = decide (dayLegea141Start ≤ dateToDay dt) := by
    rw [← milestone_days_eq.2.1]
    exact onOrAfter_iff_day_le dt legea141Day hy hm1 hm2 hd1 (by decide) (by decide) (by decide) (by decide)
  have hpre_floor : ∀ x : Int, (gamblingGeneralTaxPreAug2025 x).floor = baremTax baremBeforeAug2025 x := by
    intro x
    unfold gamblingGeneralTaxPreAug2025 baremTax baremBeforeAug2025
    by_cases h0 : x ≤ 0
    · have h1 : x ≤ lei 10000 := by unfold lei; omega
      simp only [h0, h1, ↓reduceIte, pct, Int.max_eq_left h0, Int.zero_mul, Int.zero_ediv]; decide +kernel
    · have hx0 : 0 ≤ x := by omega
      simp only [h0, ↓reduceIte]
      by_cases h1 : x ≤ gamblingBracket1Bani
      · have h1' : x ≤ lei 10000 := by unfold gamblingBracket1Bani lei at *; omega
        simp only [h1, h1', ↓reduceIte, Rate.exactBani, Rate.toRat, rate3Pct]
        exact rat_pct_floor_eq_specB 3 x hx0
      · have h1' : ¬(x ≤ lei 10000) := by unfold gamblingBracket1Bani lei at *; omega
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : x ≤ gamblingBracket2Bani
        · have h2' : x ≤ lei 66750 := by unfold gamblingBracket2Bani lei at *; omega
          have hd0 : 0 ≤ x - gamblingBracket1Bani := by omega
          have heq1 : gamblingBracket1Bani = lei 10000 := by decide +kernel
          have hb1 : gamblingPreAug2025Base1Bani = lei 300 := by decide +kernel
          simp only [h2, h2', ↓reduceIte, Rate.exactBani, Rate.toRat, rate20Pct]
          rw [rat_int_add_floor, rat_pct_floor_eq_specB 20 (x - gamblingBracket1Bani) hd0, heq1, hb1]
        · have h2' : ¬(x ≤ lei 66750) := by unfold gamblingBracket2Bani lei at *; omega
          have hd0 : 0 ≤ x - gamblingBracket2Bani := by omega
          have heq2 : gamblingBracket2Bani = lei 66750 := by decide +kernel
          have hb2 : gamblingPreAug2025Base2Bani = lei 11650 := by decide +kernel
          simp only [h2, h2', ↓reduceIte, Rate.exactBani, Rate.toRat, rate40Pct]
          rw [rat_int_add_floor, rat_pct_floor_eq_specB 40 (x - gamblingBracket2Bani) hd0, heq2, hb2]
  have hpost_floor : ∀ x : Int, (gamblingGeneralTaxFromAug2025 x).floor = baremTax baremFromAug2025 x := by
    intro x
    unfold gamblingGeneralTaxFromAug2025 baremTax baremFromAug2025
    by_cases h0 : x ≤ 0
    · have h1 : x ≤ lei 10000 := by unfold lei; omega
      simp only [h0, h1, ↓reduceIte, pct, Int.max_eq_left h0, Int.zero_mul, Int.zero_ediv]; decide +kernel
    · have hx0 : 0 ≤ x := by omega
      simp only [h0, ↓reduceIte]
      by_cases h1 : x ≤ gamblingBracket1Bani
      · have h1' : x ≤ lei 10000 := by unfold gamblingBracket1Bani lei at *; omega
        simp only [h1, h1', ↓reduceIte, Rate.exactBani, Rate.toRat, rate4Pct]
        exact rat_pct_floor_eq_specB 4 x hx0
      · have h1' : ¬(x ≤ lei 10000) := by unfold gamblingBracket1Bani lei at *; omega
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : x ≤ gamblingBracket2Bani
        · have h2' : x ≤ lei 66750 := by unfold gamblingBracket2Bani lei at *; omega
          have hd0 : 0 ≤ x - gamblingBracket1Bani := by omega
          have heq1 : gamblingBracket1Bani = lei 10000 := by decide +kernel
          have hb1 : gamblingFromAug2025Base1Bani = lei 400 := by decide +kernel
          simp only [h2, h2', ↓reduceIte, Rate.exactBani, Rate.toRat, rate20Pct]
          rw [rat_int_add_floor, rat_pct_floor_eq_specB 20 (x - gamblingBracket1Bani) hd0, heq1, hb1]
        · have h2' : ¬(x ≤ lei 66750) := by unfold gamblingBracket2Bani lei at *; omega
          have hd0 : 0 ≤ x - gamblingBracket2Bani := by omega
          have heq2 : gamblingBracket2Bani = lei 66750 := by decide +kernel
          have hb2 : gamblingFromAug2025Base2Bani = lei 11750 := by decide +kernel
          simp only [h2, h2', ↓reduceIte, Rate.exactBani, Rate.toRat, rate40Pct]
          rw [rat_int_add_floor, rat_pct_floor_eq_specB 40 (x - gamblingBracket2Bani) hd0, heq2, hb2]
  have hpre_exact : ∀ m : Int, gamblingGeneralTaxPreAug2025 (lei m) = (baremTax baremBeforeAug2025 (lei m) : Rat) := by
    intro m
    unfold gamblingGeneralTaxPreAug2025 baremTax baremBeforeAug2025
    by_cases h0 : m ≤ 0
    · have hl0 : lei m ≤ 0 := by unfold lei; omega
      have h1 : lei m ≤ lei 10000 := by unfold lei; omega
      simp only [hl0, h1, ↓reduceIte, pct, Int.max_eq_left hl0, Int.zero_mul, Int.zero_ediv]; rfl
    · have hm0 : 0 ≤ m := by omega
      have hnl0 : ¬(lei m ≤ 0) := by unfold lei; omega
      simp only [hnl0, ↓reduceIte]
      by_cases h1 : m ≤ 10000
      · have h1a : lei m ≤ gamblingBracket1Bani := by unfold lei gamblingBracket1Bani; omega
        have h1b : lei m ≤ lei 10000 := by unfold lei; omega
        simp only [h1a, h1b, ↓reduceIte, Rate.exactBani, Rate.toRat, rate3Pct]
        exact rat_pct_whole_lei_eq_specB 3 m hm0
      · have h1a : ¬(lei m ≤ gamblingBracket1Bani) := by unfold lei gamblingBracket1Bani; omega
        have h1b : ¬(lei m ≤ lei 10000) := by unfold lei; omega
        simp only [h1a, h1b, ↓reduceIte]
        by_cases h2 : m ≤ 66750
        · have h2a : lei m ≤ gamblingBracket2Bani := by unfold lei gamblingBracket2Bani; omega
          have h2b : lei m ≤ lei 66750 := by unfold lei; omega
          have hd : lei m - gamblingBracket1Bani = lei (m - 10000) := by unfold lei gamblingBracket1Bani; omega
          have hd' : lei m - lei 10000 = lei (m - 10000) := by unfold lei; omega
          have hb1 : gamblingPreAug2025Base1Bani = lei 300 := by decide +kernel
          simp only [h2a, h2b, ↓reduceIte, Rate.exactBani, Rate.toRat, rate20Pct]
          rw [hd, hd', hb1, rat_pct_whole_lei_eq_specB 20 (m - 10000) (by omega), Rat.intCast_add]
        · have h2a : ¬(lei m ≤ gamblingBracket2Bani) := by unfold lei gamblingBracket2Bani; omega
          have h2b : ¬(lei m ≤ lei 66750) := by unfold lei; omega
          have hd : lei m - gamblingBracket2Bani = lei (m - 66750) := by unfold lei gamblingBracket2Bani; omega
          have hd' : lei m - lei 66750 = lei (m - 66750) := by unfold lei; omega
          have hb2 : gamblingPreAug2025Base2Bani = lei 11650 := by decide +kernel
          simp only [h2a, h2b, ↓reduceIte, Rate.exactBani, Rate.toRat, rate40Pct]
          rw [hd, hd', hb2, rat_pct_whole_lei_eq_specB 40 (m - 66750) (by omega), Rat.intCast_add]
  have hpost_exact : ∀ m : Int, gamblingGeneralTaxFromAug2025 (lei m) = (baremTax baremFromAug2025 (lei m) : Rat) := by
    intro m
    unfold gamblingGeneralTaxFromAug2025 baremTax baremFromAug2025
    by_cases h0 : m ≤ 0
    · have hl0 : lei m ≤ 0 := by unfold lei; omega
      have h1 : lei m ≤ lei 10000 := by unfold lei; omega
      simp only [hl0, h1, ↓reduceIte, pct, Int.max_eq_left hl0, Int.zero_mul, Int.zero_ediv]; rfl
    · have hm0 : 0 ≤ m := by omega
      have hnl0 : ¬(lei m ≤ 0) := by unfold lei; omega
      simp only [hnl0, ↓reduceIte]
      by_cases h1 : m ≤ 10000
      · have h1a : lei m ≤ gamblingBracket1Bani := by unfold lei gamblingBracket1Bani; omega
        have h1b : lei m ≤ lei 10000 := by unfold lei; omega
        simp only [h1a, h1b, ↓reduceIte, Rate.exactBani, Rate.toRat, rate4Pct]
        exact rat_pct_whole_lei_eq_specB 4 m hm0
      · have h1a : ¬(lei m ≤ gamblingBracket1Bani) := by unfold lei gamblingBracket1Bani; omega
        have h1b : ¬(lei m ≤ lei 10000) := by unfold lei; omega
        simp only [h1a, h1b, ↓reduceIte]
        by_cases h2 : m ≤ 66750
        · have h2a : lei m ≤ gamblingBracket2Bani := by unfold lei gamblingBracket2Bani; omega
          have h2b : lei m ≤ lei 66750 := by unfold lei; omega
          have hd : lei m - gamblingBracket1Bani = lei (m - 10000) := by unfold lei gamblingBracket1Bani; omega
          have hd' : lei m - lei 10000 = lei (m - 10000) := by unfold lei; omega
          have hb1 : gamblingFromAug2025Base1Bani = lei 400 := by decide +kernel
          simp only [h2a, h2b, ↓reduceIte, Rate.exactBani, Rate.toRat, rate20Pct]
          rw [hd, hd', hb1, rat_pct_whole_lei_eq_specB 20 (m - 10000) (by omega), Rat.intCast_add]
        · have h2a : ¬(lei m ≤ gamblingBracket2Bani) := by unfold lei gamblingBracket2Bani; omega
          have h2b : ¬(lei m ≤ lei 66750) := by unfold lei; omega
          have hd : lei m - gamblingBracket2Bani = lei (m - 66750) := by unfold lei gamblingBracket2Bani; omega
          have hd' : lei m - lei 66750 = lei (m - 66750) := by unfold lei; omega
          have hb2 : gamblingFromAug2025Base2Bani = lei 11750 := by decide +kernel
          simp only [h2a, h2b, ↓reduceIte, Rate.exactBani, Rate.toRat, rate40Pct]
          rw [hd, hd', hb2, rat_pct_whole_lei_eq_specB 40 (m - 66750) (by omega), Rat.intCast_add]
  unfold evalGamblingTax gamblingTax gamblingBarem
  rw [hon]
  cases hpost : decide (dayLegea141Start ≤ dateToDay dt)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hpre_floor g, hpre_exact k⟩
  · simp only [↓reduceIte]
    exact ⟨hpost_floor g, hpost_exact k⟩

/-- E11 (`Art. 110(2^2),(4)(b)`): Casino/poker/slot/scratchcard `66,750 lei` threshold and `40%`
    excess tax agree universally across ALL dates and ALL payouts (both before and after `2025-08-01`). -/
theorem equiv_gambling_casino_66750 (dt : Date) (g k : Int) :
    (evalGamblingTax (dateToDay dt) .casinoPokerSlotScratch g).floor =
      gamblingTax dt .casinoType g ∧
    evalGamblingTax (dateToDay dt) .casinoPokerSlotScratch (lei k) =
      (gamblingTax dt .casinoType (lei k) : Rat) := by
  have hB : ∀ x : Int, gamblingTax dt .casinoType x =
      if x ≤ lei 66750 then 0 else pct 4000 (x - lei 66750) := by
    intro x
    by_cases hle : x ≤ lei 66750
    · simp [gamblingTax, hle]
    · have hgt : lei 66750 < x := by omega
      simp only [hle, ↓reduceIte]
      cases hd : dt.onOrAfter legea141Day
      · exact casino_above_threshold_is_40pct_before dt x hd hgt
      · exact casino_above_threshold_is_40pct dt x hd hgt
  rw [gambling_casino_invariance_universal, gambling_casino_invariance_universal, hB g, hB (lei k)]
  have hb : gamblingBracket2Bani = lei 66750 := by decide +kernel
  rw [hb]
  constructor
  · by_cases hle : g ≤ lei 66750
    · simp only [hle, ↓reduceIte]; decide +kernel
    · simp only [hle, ↓reduceIte, Rate.exactBani, Rate.toRat, rate40Pct]
      exact rat_pct_floor_eq_specB 40 (g - lei 66750) (by omega)
  · by_cases hle : lei k ≤ lei 66750
    · simp only [hle, ↓reduceIte]; rfl
    · have hk : 0 ≤ k - 66750 := by unfold lei at hle; omega
      have hsub : lei k - lei 66750 = lei (k - 66750) := by unfold lei; omega
      simp only [hle, ↓reduceIte, Rate.exactBani, Rate.toRat, rate40Pct]
      rw [hsub]
      exact rat_pct_whole_lei_eq_specB 40 (k - 66750) hk

/-- E12 (`Art. 109`, `Art. 110(1),(4)(a)`): Prizes `≤ 600 lei` exempt and `> 600 lei` taxed at
    `10% * (prize - 600)` agree universally (`isPromoOrDiscount = false`). -/
theorem equiv_prizes_600 (g k : Int) :
    (evalPrizeTax false g).floor = prizeTax g ∧
    evalPrizeTax false (lei k) = (prizeTax (lei k) : Rat) := by
  have ht : prizeExemptThresholdBani = prizeThreshold := by decide +kernel
  unfold evalPrizeTax prizeTax
  rw [ht]
  constructor
  · by_cases h : g ≤ prizeThreshold
    · simp only [Bool.false_or, h, decide_true, ↓reduceIte]; decide +kernel
    · simp only [Bool.false_or, h, decide_false, Bool.false_eq_true, ↓reduceIte, Rate.exactBani,
        Rate.toRat, rate10Pct]
      exact rat_pct_floor_eq_specB 10 (g - prizeThreshold) (by omega)
  · by_cases h : lei k ≤ prizeThreshold
    · simp only [Bool.false_or, h, decide_true, ↓reduceIte]; rfl
    · have hk : 0 ≤ k - 600 := by unfold prizeThreshold at h; unfold lei at h; omega
      have hsub : lei k - prizeThreshold = lei (k - 600) := by unfold prizeThreshold; unfold lei; omega
      simp only [Bool.false_or, h, decide_false, Bool.false_eq_true, ↓reduceIte, Rate.exactBani,
        Rate.toRat, rate10Pct]
      rw [hsub]
      exact rat_pct_whole_lei_eq_specB 10 (k - 600) hk

/-- E13 (`Art. 111(1),(3)`): For ALL valid non-Feb-29 acquisition/death dates and valid transfer/
    finalization dates, SpecA's `art111Rate` (`3%/1%` at `3y` inter vivos, `0%/1%` at `2y`
    inheritance) agrees universally with SpecB's `realEstateRateBps` and `inheritanceTax`! -/
theorem equiv_real_estate_inter_vivos_and_inheritance (startD endD : Date)
    (hys : 1 ≤ startD.y) (hms1 : 1 ≤ startD.m) (hms2 : startD.m ≤ 12)
    (hds1 : 1 ≤ startD.d) (hds2 : startD.d ≤ daysInMonth (startD.y : Int) startD.m)
    (hnotFeb29 : startD.m ≠ 2 ∨ startD.d ≠ 29)
    (hye : 1 ≤ endD.y) (hme1 : 1 ≤ endD.m) (hme2 : endD.m ≤ 12)
    (hde1 : 1 ≤ endD.d) (hde2 : endD.d ≤ daysInMonth (endD.y : Int) endD.m)
    (decl grid : Int) (hd0 : 0 ≤ decl) (hg0 : 0 ≤ grid) :
    (art111Rate (.interVivos (dateToCalDate startD) (dateToCalDate endD))).num * 100 =
      realEstateRateBps startD endD ∧
    (match evalRealEstateTransfer {
        mode := .interVivos (dateToCalDate startD) (dateToCalDate endD)
        rightKind := .fullOwnership
        declaredValueBani := decl
        notaryGridMinBani := some grid
        exemption := .none } with
     | .value r => r.taxExactBani.floor = realEstateTax startD endD decl grid none
     | _ => False) ∧
    (match evalRealEstateTransfer {
        mode := .inheritance (dateToCalDate startD) (dateToCalDate endD)
        rightKind := .fullOwnership
        declaredValueBani := decl
        notaryGridMinBani := some 0
        exemption := .none } with
     | .value r => r.taxExactBani.floor = inheritanceTax startD endD decl
     | _ => False) := by
  have hadd_valid : ∀ n : Nat, startD.d ≤ daysInMonth ((startD.y + n : Nat) : Int) startD.m := by
    intro n
    unfold daysInMonth at hds2 ⊢
    rcases startD with ⟨sy, sm, sd⟩; dsimp only at *
    have hmc : sm = 1 ∨ sm = 2 ∨ sm = 3 ∨ sm = 4 ∨ sm = 5 ∨ sm = 6 ∨
               sm = 7 ∨ sm = 8 ∨ sm = 9 ∨ sm = 10 ∨ sm = 11 ∨ sm = 12 := by omega
    rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact hds2
    -- sm = 2, so sd ≠ 29 hence sd ≤ 28
    have h28 : sd ≤ 28 := by
      rcases hnotFeb29 with h | h
      · exact absurd rfl h
      · cases hlp : isLeapYear (sy : Int) <;>
          simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hds2 <;> omega
    cases isLeapYear ((sy + n : Nat) : Int) <;> simp <;> omega
  have hwithin : ∀ n : Nat,
      withinYearsInclusive (dateToCalDate startD) (dateToCalDate endD) n =
        (startD.addYears n).onOrAfter endD := by
    intro n
    have hiff := toDays_le_iff_lex (startD.addYears n) endD
      (by simp [Date.addYears]; omega) hms1 hms2 hds1 (hadd_valid n)
      hye hme1 hme2 hde1 hde2
    unfold Date.addYears at hiff
    unfold withinYearsInclusive dateToCalDate Date.onOrAfter Date.addYears
    dsimp only at hiff ⊢
    by_cases h1 : endD.y < startD.y + n
    · have hR : endD.toDays ≤ (Date.mk (startD.y + n) startD.m startD.d).toDays := hiff.mpr (Or.inl h1)
      simp [h1, hR]
    · by_cases h2 : startD.y + n < endD.y
      · have hR : ¬(endD.toDays ≤ (Date.mk (startD.y + n) startD.m startD.d).toDays) := by
          intro hc; rcases hiff.mp hc with hlt | ⟨heq, _⟩ <;> omega
        simp [h1, h2, hR]
      · have hyEq : endD.y = startD.y + n := by omega
        by_cases hm1' : endD.m < startD.m
        · have hR : endD.toDays ≤ (Date.mk (startD.y + n) startD.m startD.d).toDays :=
            hiff.mpr (Or.inr ⟨hyEq, Or.inl hm1'⟩)
          simp [h1, h2, hm1', hR]
        · by_cases hm2' : startD.m < endD.m
          · have hR : ¬(endD.toDays ≤ (Date.mk (startD.y + n) startD.m startD.d).toDays) := by
              intro hc; rcases hiff.mp hc with hlt | ⟨_, hm | ⟨hmeq, _⟩⟩ <;> omega
            simp [h1, h2, hm1', hm2', hR]
          · have hmEq : endD.m = startD.m := by omega
            by_cases hd' : endD.d ≤ startD.d
            · have hR : endD.toDays ≤ (Date.mk (startD.y + n) startD.m startD.d).toDays :=
                hiff.mpr (Or.inr ⟨hyEq, Or.inr ⟨hmEq, hd'⟩⟩)
              simp [h1, h2, hm1', hm2', hd', hR]
            · have hR : ¬(endD.toDays ≤ (Date.mk (startD.y + n) startD.m startD.d).toDays) := by
                intro hc; rcases hiff.mp hc with hlt | ⟨_, hm | ⟨_, hdl⟩⟩ <;> omega
              simp [h1, h2, hm1', hm2', hd', hR]
  have hw3 := hwithin 3
  have hw2 := hwithin 2
  have hrate3 : (art111Rate (.interVivos (dateToCalDate startD) (dateToCalDate endD))).num * 100 =
      realEstateRateBps startD endD := by
    unfold art111Rate realEstateRateBps
    dsimp only
    rw [hw3]
    cases (startD.addYears 3).onOrAfter endD <;> decide
  refine ⟨hrate3, ?_, ?_⟩
  · have hbase : ratMax (intMaxZero decl : Rat) (art111GridFloor .fullOwnership grid) =
        ((realEstateBase decl grid : Int) : Rat) := by
      unfold art111GridFloor intMaxZero realEstateBase ratMax
      dsimp only
      have hd_eq : (if decl ≤ 0 then (0 : Int) else decl) = decl := by split <;> omega
      have hg_eq : (if grid ≤ 0 then (0 : Int) else grid) = grid := by split <;> omega
      rw [hd_eq, hg_eq]
      by_cases hdg : decl ≤ grid
      · have hdgR : (decl : Rat) ≤ (grid : Rat) := Rat.intCast_le_intCast.mpr hdg
        simp [hdgR, Int.max_eq_right hdg]
      · have hdgR : ¬((decl : Rat) ≤ (grid : Rat)) := fun h => hdg (Rat.intCast_le_intCast.mp h)
        simp [hdgR, Int.max_eq_left (by omega : grid ≤ decl)]
    have hbase0 : 0 ≤ realEstateBase decl grid := by unfold realEstateBase; omega
    unfold evalRealEstateTransfer realEstateTax art111Rate realEstateRateBps
    dsimp only
    rw [hw3]
    cases (startD.addYears 3).onOrAfter endD
    · simp only [Art111Exemption.isExempt, Bool.false_eq_true, ↓reduceIte, rate1Pct, Rate.toRat, hbase]
      exact rat_pct_floor_eq_specB 1 (realEstateBase decl grid) hbase0
    · simp only [Art111Exemption.isExempt, Bool.false_eq_true, ↓reduceIte, rate3Pct, Rate.toRat, hbase]
      exact rat_pct_floor_eq_specB 3 (realEstateBase decl grid) hbase0
  · have hbase : ratMax (intMaxZero decl : Rat) (art111GridFloor .fullOwnership 0) = (decl : Rat) := by
      unfold art111GridFloor intMaxZero ratMax
      dsimp only
      have hd_eq : (if decl ≤ 0 then (0 : Int) else decl) = decl := by split <;> omega
      rw [hd_eq]
      simp only [Int.le_refl, ↓reduceIte]
      by_cases h0 : (decl : Rat) ≤ 0
      · have hd' : decl = 0 := by
          have hle0 : decl ≤ 0 := Rat.intCast_le_intCast.mp (show (decl : Rat) ≤ ((0 : Int) : Rat) from h0)
          omega
        subst hd'; simp
      · simp [h0]
    unfold evalRealEstateTransfer inheritanceTax art111Rate
    dsimp only
    rw [hw2]
    cases (startD.addYears 2).onOrAfter endD
    · simp only [Art111Exemption.isExempt, Bool.false_eq_true, ↓reduceIte, rate1Pct, Rate.toRat, hbase]
      exact rat_pct_floor_eq_specB 1 decl hd0
    · simp only [Art111Exemption.isExempt, Bool.false_eq_true, ↓reduceIte, rate0Pct,
        zeroRealEstateResult, beq_self_eq_true]
      decide +kernel

/-- E14 (`Art. 116(2^1)`): Crypto `10% -> 16%` rate, `< 200 lei/tx` exemption, AND `≤ 600 lei`
    annual cliff agree UNIVERSALLY for EVERY `incomeYear : Nat` and EVERY `txs : List CryptoTx`! -/
theorem equiv_crypto_base_and_tax (incomeYear : Nat) (txs : List CryptoTx) :
    cryptoAnnualTaxableBaseBani txs = cryptoTaxableBase (txs.map cryptoTxToSpecB) ∧
    (evalCryptoAnnualTax incomeYear txs).taxExactBani.floor =
      cryptoTax incomeYear (txs.map cryptoTxToSpecB) := by
  have hgain : ∀ tx : CryptoTx, cryptoTxGainBani tx = (cryptoTxToSpecB tx).gain := by
    intro tx; unfold cryptoTxGainBani CryptoTxn.gain cryptoTxToSpecB
    exact intMaxZero_eq_pos _
  have htotal : ∀ xs : List CryptoTx,
      cryptoTotalPositiveGainsBani xs = sumInt ((xs.map cryptoTxToSpecB).map CryptoTxn.gain) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [cryptoTotalPositiveGainsBani, List.map_cons, sumInt_cons, hgain x, ih]
  have hunder : ∀ xs : List CryptoTx,
      cryptoTaxableGainsUnderAnnualCapBani xs =
        sumInt (((xs.map cryptoTxToSpecB).map CryptoTxn.gain).filter (fun g => decide (g ≥ lei 200))) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [cryptoTaxableGainsUnderAnnualCapBani, List.map_cons, List.filter_cons, hgain x]
      have h200 : cryptoDeMinimisTxLimitBani = lei 200 := by decide +kernel
      rw [h200]
      by_cases hlt : (cryptoTxToSpecB x).gain < lei 200
      · have hnge : ¬((cryptoTxToSpecB x).gain ≥ lei 200) := by omega
        simp [hlt, hnge, ih]
      · have hge : (cryptoTxToSpecB x).gain ≥ lei 200 := by omega
        simp [hlt, hge, sumInt_cons, ih]
  have hbase : cryptoAnnualTaxableBaseBani txs = cryptoTaxableBase (txs.map cryptoTxToSpecB) := by
    unfold cryptoAnnualTaxableBaseBani cryptoTaxableBase
    have h600 : cryptoDeMinimisAnnualCapBani = lei 600 := by decide +kernel
    rw [htotal txs, hunder txs, h600]
  have hbase_nn : 0 ≤ cryptoAnnualTaxableBaseBani txs := by
    have htot_nn : ∀ xs : List CryptoTx, 0 ≤ cryptoTotalPositiveGainsBani xs := by
      intro xs; induction xs with
      | nil => exact Int.le_refl 0
      | cons x xs ih =>
        unfold cryptoTotalPositiveGainsBani cryptoTxGainBani intMaxZero
        split <;> omega
    have hund_nn : ∀ xs : List CryptoTx, 0 ≤ cryptoTaxableGainsUnderAnnualCapBani xs := by
      intro xs; induction xs with
      | nil => exact Int.le_refl 0
      | cons x xs ih =>
        unfold cryptoTaxableGainsUnderAnnualCapBani
        dsimp only
        have hg0 : 0 ≤ cryptoTxGainBani x := by unfold cryptoTxGainBani intMaxZero; split <;> omega
        split <;> omega
    unfold cryptoAnnualTaxableBaseBani
    dsimp only
    split
    · exact hund_nn txs
    · exact htot_nn txs
  have hrate : (cryptoTaxRate incomeYear).num * 100 = cryptoRateBps incomeYear := by
    unfold cryptoTaxRate cryptoRateBps
    by_cases h : incomeYear < 2026
    · have h' : ¬(incomeYear ≥ 2026) := by omega
      simp [h, h', rate10Pct]
    · have h' : incomeYear ≥ 2026 := by omega
      simp [h, h', rate16Pct]
  have hden : (cryptoTaxRate incomeYear).den = 100 := by
    unfold cryptoTaxRate; split <;> rfl
  refine ⟨hbase, ?_⟩
  unfold evalCryptoAnnualTax cryptoTax
  dsimp only
  rw [← hbase]
  by_cases hb0 : cryptoAnnualTaxableBaseBani txs ≤ 0
  · simp only [hb0, ↓reduceIte, pct, Int.max_eq_left hb0, Int.zero_mul, Int.zero_ediv]; decide +kernel
  · simp only [hb0, ↓reduceIte, Rate.exactBani, Rate.toRat, hden]
    rw [← hrate]
    exact rat_pct_floor_eq_specB _ _ hbase_nn

/-- E15 (`Art. 117`): `70%` unidentified-source income tax agrees universally for ALL `b : Int`
    (`floor`-identical) and ALL whole-leu bases `lei k` (exact-`Rat`-identical). -/
theorem equiv_art117_unidentified_70pct (b k : Int) :
    (evalUnidentifiedSourceTax b).floor = unidentifiedIncomeTax b ∧
    evalUnidentifiedSourceTax (lei k) = (unidentifiedIncomeTax (lei k) : Rat) := by
  unfold evalUnidentifiedSourceTax unidentifiedIncomeTax unidentifiedSourceRate
  constructor
  · by_cases hb : b ≤ 0
    · simp only [hb, ↓reduceIte, pct, Int.max_eq_left hb, Int.zero_mul, Int.zero_ediv]; decide +kernel
    · simp only [hb, ↓reduceIte, Rate.exactBani, Rate.toRat, rate70Pct]
      exact rat_pct_floor_eq_specB 70 b (by omega)
  · by_cases hk : k ≤ 0
    · have hl : lei k ≤ 0 := by unfold lei; omega
      simp only [hl, ↓reduceIte, pct, Int.max_eq_left hl, Int.zero_mul, Int.zero_ediv]; rfl
    · have hl : ¬(lei k ≤ 0) := by unfold lei; omega
      simp only [hl, ↓reduceIte, Rate.exactBani, Rate.toRat, rate70Pct]
      exact rat_pct_whole_lei_eq_specB 70 k (by omega)

/-- E16 (`Art. 105(1)(a),(2)`): ALL 16 plant surface limits, ALL 7 animal/beekeeping limits
    (including `sheep = 50` vs `goats = 25`), AND the `20 mc/yr` own-forest timber exemption
    agree 100% identically between SpecA and SpecB! -/
theorem equiv_art105_agriculture_thresholds_and_timber :
    (∀ p : PlantCategory, plantExemptLimitAres p = cropLimitAres (plantToCrop p)) ∧
    (∀ a : AnimalCategory, animalExemptLimitCount a = animalLimit (animalToSpecB a)) ∧
    (∀ (own : Bool) (vol : Nat), isOwnForestTimberExempt own vol = timberExempt own vol) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p; cases p <;> rfl
  · intro a; cases a <;> rfl
  · intro own vol; rfl

/-- E17 (`Art. 115(1)` & `Art. 116(2)`): Other-source withholding rates (`10% -> 16%` on `lit. h), i)`
    from `2026-01-01`; `10%` on general `lit. a)`) and `Art. 116(2)` `10%` self-assessment (`lit. l)` net
    and `lit. m^1)` gross) agree universally across ALL dates and ALL amounts! -/
theorem equiv_art115_and_art116_other_sources (dt : Date) (hy : 1 ≤ dt.y) (hm1 : 1 ≤ dt.m)
    (hm2 : dt.m ≤ 12) (hd1 : 1 ≤ dt.d) (g exp : Int) :
    (evalOtherSourceWithholding (dateToDay dt) .shareholderPersonalUseLitHI g).taxExactBani.floor =
      (match art115RateBps dt .h with | some r => pct r g | none => 0) ∧
    (evalOtherSourceWithholding (dateToDay dt) .generalLitAG_JK_M2 g).taxExactBani.floor =
      (match art115RateBps dt .a with | some r => pct r g | none => 0) ∧
    (evalOtherSourceD212Tax true g exp).floor =
      (match art116Tax .l g exp with | some t => t | none => 0) ∧
    (evalOtherSourceD212Tax false g exp).floor =
      (match art116Tax .m1 g exp with | some t => t | none => 0) := by
  have hon : dt.onOrAfter day2026 = decide (day2026ReformStart ≤ dateToDay dt) := by
    rw [← milestone_days_eq.1]
    exact onOrAfter_iff_day_le dt day2026 hy hm1 hm2 hd1 (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold evalOtherSourceWithholding art115RateBps withheldAtSource
    rw [hon]
    by_cases hg : g ≤ 0
    · simp only [hg, ↓reduceIte, Bool.not_true, Bool.false_eq_true, pct, Int.max_eq_left hg,
        Int.zero_mul, Int.zero_ediv]
      decide +kernel
    · have hg0 : 0 ≤ g := by omega
      simp only [hg, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      by_cases hd : dateToDay dt < day2026ReformStart
      · have hnd : ¬(day2026ReformStart ≤ dateToDay dt) := Int.not_le.mpr hd
        simp only [hd, hnd, decide_false, Bool.false_eq_true, ↓reduceIte, Rate.exactBani, Rate.toRat, rate10Pct]
        exact rat_pct_floor_eq_specB 10 g hg0
      · have hge : day2026ReformStart ≤ dateToDay dt := Int.not_lt.mp hd
        simp only [hd, hge, decide_true, ↓reduceIte, Rate.exactBani, Rate.toRat, rate16Pct]
        exact rat_pct_floor_eq_specB 16 g hg0
  · unfold evalOtherSourceWithholding art115RateBps withheldAtSource
    by_cases hg : g ≤ 0
    · simp only [hg, ↓reduceIte, Bool.not_true, Bool.false_eq_true, pct, Int.max_eq_left hg,
        Int.zero_mul, Int.zero_ediv]
      decide +kernel
    · simp only [hg, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Rate.exactBani, Rate.toRat, rate10Pct]
      exact rat_pct_floor_eq_specB 10 g (by omega)
  · unfold evalOtherSourceD212Tax art116Tax
    simp only [↓reduceIte, intMaxZero_eq_pos]
    by_cases h : pos (g - exp) ≤ 0
    · have hle : g - exp ≤ 0 := by unfold pos at h; omega
      simp only [h, ↓reduceIte, pct, Int.max_eq_left hle, Int.zero_mul, Int.zero_ediv]; decide +kernel
    · have hgt : 0 ≤ g - exp := by unfold pos at h; omega
      have hnge : ¬(g - exp ≤ 0) := by unfold pos at h; omega
      have hpos : pos (g - exp) = g - exp := by unfold pos; exact Int.max_eq_right hgt
      simp only [hpos, hnge, ↓reduceIte, Rate.exactBani, Rate.toRat, rate10Pct]
      exact rat_pct_floor_eq_specB 10 (g - exp) hgt
  · unfold evalOtherSourceD212Tax art116Tax withheldAtSource
    simp only [Bool.false_eq_true, ↓reduceIte, intMaxZero_eq_pos]
    by_cases h : pos g ≤ 0
    · have hle : g ≤ 0 := by unfold pos at h; omega
      simp only [h, ↓reduceIte, pct, Int.max_eq_left hle, Int.zero_mul, Int.zero_ediv]; decide +kernel
    · have hgt : 0 ≤ g := by unfold pos at h; omega
      have hnge : ¬(g ≤ 0) := by unfold pos at h; omega
      have hpos : pos g = g := by unfold pos; exact Int.max_eq_right hgt
      simp only [hpos, hnge, ↓reduceIte, Rate.exactBani, Rate.toRat, rate10Pct]
      exact rat_pct_floor_eq_specB 10 g hgt

/-! ## Part II — 13 Formal Separating Divergence Witnesses (`decide +kernel`) & Adjudications -/

/-- **Divergence 1 (Exact `Rat` + `Art. 66` vs Integer-Bani Floor Truncation)**:
    On a `2026` resident-broker gain of `183.50 lei` (`18,350` bani) held `≥ 365` days (`3%`):
    - Exact statutory tax = `550.50` bani (`5.505 lei`), where `> 50` bani rounds UP to `600` bani (`6 lei`) under `Art. 66`.
    - `SpecA` preserves exact `Rat` `1101/2` (`550.5` bani) and computes `roundArt66HalfDownRat = 600` bani.
    - `SpecB` truncates down to `550` bani (and applying whole-bani `Art. 66` to `550` would wrongly round DOWN to `500`!).
    **Adjudication**: Gold adopts `SpecA`'s exact `Rat` arithmetic and exposes both exact `Rat` and `Art. 66` rounded results. -/
theorem div01_rat_art66_vs_int_truncation :
    let gainBani : Int := 18350
    let taxA : Rat := evalBrokerGainTax (ymd 2026 3 1) 365 gainBani
    let taxB : Int := pct (brokerRateBps ⟨2026, 3, 1⟩ 365) gainBani
    taxA = (1101 : Rat) / 2 ∧
    roundArt66HalfDownRat taxA = 600 ∧
    taxB = 550 ∧
    roundArt66HalfDownBani taxB.toNat = 500 ∧
    taxA ≠ (taxB : Rat) := by
  decide +kernel

/-- **Divergence 2 (`OUG 156/2024 Art. LXV(4)-(5)` 2024 `8%` Dividends & `Art. 93(1)(a)` State-Bond Exemption)**:
    - On a `2024-06-01` dividend (or protected 2024 interim dividend) of `10,000 lei`: `SpecA` yields `800 lei` (`8%`,
      matching `OUG 156/2024 Art. LXV(4)-(5)` pinned in `BatchA/Provenance.lean`), whereas `SpecB` (2025+ scope) yields `1,000 lei` (`10%`).
    - On `10,000 lei` interest from Romanian state bonds (Fidelis/Tezaur): `SpecA` exempts (`0 lei`, matching `Art. 93(1) lit. a)`),
      whereas `SpecB` has no `Art. 93` exemption parameter (`1,000 lei`).
    **Adjudication**: Gold adopts `SpecA`'s `8%/10%/16%` dividend transitions + `Art. 93(1)-(2)` exemptions + `Verdict` blocker for unsupported pre-2024 dates. -/
theorem div02_dividend_2024_8pct_and_art93_exemptions :
    let g : Int := lei 10000
    (evalDividendTax { distDay := ymd 2024 6 1, grossDividendBani := g }).taxExactBani = 80000 ∧
    investmentTax .dividend ⟨2024, 6, 1⟩ false g = 100000 ∧
    (evalInterestTax {
      creditOrPayDay := ymd 2026 6 1
      kind := .sightOrTermDeposit
      grossInterestBani := g
      exemption := .publicDebtInstrument }).taxExactBani = 0 ∧
    investmentTax .termInterest ⟨2026, 6, 1⟩ false g = 100000 := by
  decide +kernel

/-- **Divergence 3 (`Art. 94(11)` & `Art. 93(2) lit. g)` Corporate Liquidation Capital-Contribution Deduction)**:
    For a `100,000 lei` liquidation distribution where the shareholder contributed `60,000 lei` share capital:
    - `SpecA` deducts the `60,000 lei` contribution (`Art. 94(11)`), taxing only the `40,000 lei` excess at `10%` = `4,000 lei`.
    - `SpecB` takes a pre-netted `amount` directly (`investmentTax .liquidation ... 10000000 = 10,000 lei` if gross is passed).
    **Adjudication**: Verbatim `Art. 94(11)` & `Art. 93(2)(g)` confirm `SpecA`'s excess-over-contribution formula and `Art. 97(5)` ONRC vs 25th deadline distinction. -/
theorem div03_liquidation_contribution_deduction_art94_11 :
    (evalLiquidationTax { distributionBani := lei 100000, contributionOrFiscalValueBani := lei 60000 }).taxExactBani = 400000 ∧
    (evalLiquidationTax {
      distributionBani := lei 60000
      contributionOrFiscalValueBani := lei 60000
      isPureContributionReturn := true }).taxExactBani = 0 ∧
    investmentTax .liquidation ⟨2026, 6, 1⟩ false (lei 100000) = 1000000 := by
  decide +kernel

/-- **Divergence 4 (BUG IN `SpecA` — Oversell Silent Clamping in `simulateBrokerSaleFifoWac`)**:
    Holding `10` shares (`1,000 lei` cost) and attempting to sell `11` shares for `2,000 lei` on `2026-03-02`:
    - `SpecA` silently clamps `effectiveSold := min 11 10 = 10`, fabricating a `1,000 lei` gain and `30 lei` tax instead of rejecting!
    - `SpecB` returns `none`, rejecting any sale exceeding open position (`s.qty > l.qty`).
    **Adjudication**: **SpecB wins.** Gold rejects overselling via `Verdict.blocked` (never silently clamps!). -/
theorem div04_broker_oversell_silent_clamp_bug_specA :
    let lotA : SecurityLot := { acquiredDay := ymd 2025 1 2, quantity := 10, totalCostBani := 100000 }
    let resA := simulateBrokerSaleFifoWac (ymd 2026 3 2) 11 200000 0 [lotA]
    let ledB := Ledger.empty.buy ⟨2025, 1, 2⟩ 10 100000
    let resB := ledB.sell ⟨⟨2026, 3, 2⟩, 11, 200000, 0⟩
    resA.realizedGainOrLossBani = 100000 ∧
    resA.taxWithheldExactBani = 3000 ∧
    resB = none := by
  decide +kernel

/-- **Divergence 5 (CRITICAL ACCOUNTING BUG IN `SpecA` — Broker WAC Cost-Basis Conservation Violation)**:
    Buy Lot 1: `100` shares on `2024-06-01` for `10,000 lei`; Buy Lot 2: `100` shares on `2025-11-01` for `14,000 lei`
    (total paid = `24,000 lei`, symbol WAC = `120 lei/sh`).
    Now execute TWO sales of `100` shares each on `2026-03-01` at `150 lei/sh` (`15,000 lei` proceeds each, total proceeds = `30,000 lei`, true total economic gain = `6,000 lei`):
    - `SpecA`: Sale 1 deducts WAC `12,000 lei` (gain `+3,000 lei`, tax `90 lei`), then DROPS Lot 1 and leaves Lot 2 with historical cost `14,000 lei`!
      On Sale 2, `SpecA` recomputes WAC = `140 lei/sh`, deducting `14,000 lei` (gain `+1,000 lei`, tax `60 lei`) — total deducted basis = `26,000 lei` (`+2,000 lei` phantom basis!), total reported gain = `4,000 lei`, total tax = `150 lei` (`-120 lei` undertaxed)!
    - `SpecB`: maintains pooled symbol `Ledger.cost`: Sale 1 deducts `12,000 lei` (gain `+3,000 lei`, tax `90 lei`), leaving `cost = 12,000 lei`;
      Sale 2 deducts `12,000 lei` (gain `+3,000 lei`, tax `180 lei`) — total deducted basis = `24,000 lei` (EXACT conservation!), total gain = `6,000 lei`, total tax = `270 lei`!
    **Adjudication**: **SpecB's pooled-cost architecture wins (`Art. 97(8^1)-(8^2)`).** Gold uses symbol-level exact `Rat` pooled cost + FIFO `(acquiredDay, qty)` lots, proving exact cost-basis conservation universally! -/
theorem div05_broker_wac_basis_conservation_bug_specA :
    let lot1A : SecurityLot := { acquiredDay := ymd 2024 6 1, quantity := 100, totalCostBani := 1000000 }
    let lot2A : SecurityLot := { acquiredDay := ymd 2025 11 1, quantity := 100, totalCostBani := 1400000 }
    let sale1A := simulateBrokerSaleFifoWac (ymd 2026 3 1) 100 1500000 0 [lot1A, lot2A]
    let sale2A := simulateBrokerSaleFifoWac (ymd 2026 3 1) 100 1500000 0 sale1A.remainingLots
    let led0B := (Ledger.empty.buy ⟨2024, 6, 1⟩ 100 1000000).buy ⟨2025, 11, 1⟩ 100 1400000
    let twoSalesB :=
      match led0B.sell ⟨⟨2026, 3, 1⟩, 100, 1500000, 0⟩ with
      | some r1 =>
        match r1.ledger.sell ⟨⟨2026, 3, 1⟩, 100, 1500000, 0⟩ with
        | some r2 => some (r1.gain + r2.gain, r1.tax + r2.tax)
        | none => none
      | none => none
    -- SpecA loses 2,000 lei of gain and undertaxes by 120 lei:
    sale1A.realizedGainOrLossBani + sale2A.realizedGainOrLossBani = 400000 ∧
    sale1A.taxWithheldExactBani + sale2A.taxWithheldExactBani = 15000 ∧
    -- SpecB conserves exact 6,000 lei gain and exact 270 lei tax:
    twoSalesB = some (600000, 27000) := by
  decide +kernel

/-- **Divergence 6 (`SpecB` Integer-Division Drift in Pooled WAC `soldCost`)**:
    Buy `3` shares for `100` bani (`33.333...` bani/share) and sell `1` share for `200` bani:
    - Exact `Rat` gain is `200 - 100/3 = 500/3` bani (`166.666...` bani), tax at `6%` = `10` bani (`100%` exact!).
    - `SpecB` truncates `soldCost := 100 * 1 / 3 = 33`, yielding `gain = 167` bani (`+1/3` ban drift) and `tax = 167 * 600 / 10000 = 10` (or at `1,000` bani proceeds on `3` shares @ `10,000` cost: `soldCost = 3,333` vs exact `10,000/3`).
    **Adjudication**: Gold stores pooled symbol cost as exact `Rat`, eliminating integer-division drift while keeping `SpecB`'s basis-conserving architecture! -/
theorem div06_broker_wac_int_div_drift_specB :
    let lotA : SecurityLot := { acquiredDay := ymd 2026 1 1, quantity := 3, totalCostBani := 10000 }
    let resA := simulateBrokerSaleFifoWac (ymd 2026 2 1) 1 5000 0 [lotA]
    let ledB := Ledger.empty.buy ⟨2026, 1, 1⟩ 3 10000
    let resB := ledB.sell ⟨⟨2026, 2, 1⟩, 1, 5000, 0⟩
    resA.realizedGainOrLossBani = (5000 : Rat) / 3 ∧
    resA.taxWithheldExactBani = 100 ∧
    resB.map (fun r => (r.gain, r.tax)) = some (1667, 100) ∧
    resA.realizedGainOrLossBani ≠ (1667 : Rat) := by
  decide +kernel

/-- **Divergence 7 (`Art. 119(2)` Fractional `70%` Cap Truncation & Future-Dated Vintages)**:
    - On a `1` ban gain (`70%` cap = `0.7` ban) with a `10` ban prior loss from `2024`:
      - `SpecA` applies `0.7` ban, then floors remaining loss `9.3 -> 9` bani (silently destroying `0.3` ban of carried loss!).
      - `SpecB` floors `cap = 1 * 70 / 100 = 0` bani, applying `0` loss and leaving `10` bani.
    - On a malformed future-dated vintage `{ lossYear := 2027, remainingLossBani := 5000 }` evaluated in `2026`:
      - `SpecA` silently drops it; `SpecB` silently retains it.
    **Adjudication**: Gold stores surviving `Art. 119` carryforward balances as exact `Rat` (zero loss destruction, exact conservation `used + leftover = previous`) AND blocks malformed future-dated vintages (`lossYear ≥ incomeYear`) via `Verdict.blocked`! -/
theorem div07_art119_carryforward_truncation_and_malformed_vintages :
    let resA := evalDirectCapGains 2026 1 [{ lossYear := 2024, remainingLossBani := 10 }]
    let resB := netGainYear 2026 1 [{ origin := 2024, amount := 10 }]
    let futA := evalDirectCapGains 2026 (-100) [{ lossYear := 2027, remainingLossBani := 5000 }]
    let futB := netGainYear 2026 (-100) [{ origin := 2027, amount := 5000 }]
    resA.lossOffsetAppliedBani = (7 : Rat) / 10 ∧
    resA.updatedCarryforward = [{ lossYear := 2024, remainingLossBani := 9 }] ∧
    resB.taxable = 1 ∧
    resB.losses = [{ origin := 2024, amount := 10 }] ∧
    futA.updatedCarryforward = [{ lossYear := 2026, remainingLossBani := 100 }] ∧
    futB.losses = [{ origin := 2027, amount := 5000 }, { origin := 2026, amount := 100 }] := by
  decide +kernel

/-- **Divergence 8 (`Art. 100(2)-(5)` & `Art. 157^6` Pillar II/III Private Pension CASS Base)**:
    Consider a Pillar II lump-sum payout of `50,000 lei` with `46,000 lei` net participant contributions
    (`gain = 4,000 lei`) in `2026-03`:
    - Verbatim `Art. 99(2)` defines the entire right received (`50,000 lei`) as `venit din pensie`.
    - Verbatim `Art. 157^6` sets monthly CASS base = `venit din pensie - 3,000 lei` = `47,000 lei` -> `CASS = 4,700 lei`!
    - Verbatim `Art. 100(2)` sets PIT base = `gain - 3,000 - CASS`, deducted **"în limita venitului impozabil"** ->
      `max(0, 4,000 - 3,000 - 4,700) = 0 lei` (`PIT = 0`)!
    - `SpecA` reduces `payout` to `gain = 4,000 lei` BEFORE calling `evalMonthlyPension`, yielding `CASS = 100 lei`
      and `PIT = 90 lei` (which makes `Art. 100(2)`'s `"în limita venitului impozabil"` clause mathematically dead code!).
    - `SpecB`'s `privatePensionTaxable payout netContributions cass` accepts external `cass`, reproducing `0` when fed
      verbatim `Art. 157^6` `CASS = 4,700 lei` (though `SpecB`'s concrete test passed `700`).
    **Adjudication**: Verbatim `Art. 99(2)` + `Art. 157^6` + `Art. 100(2)-(5)` require computing CASS on `max(0, payout - 3,000)`
    and clamping the CASS deduction for PIT `"în limita venitului impozabil"`. Gold implements verbatim `Art. 157^6` + `Art. 100(2)-(5)`! -/
theorem div08_pillar2_private_pension_cass_base_art100_2_vs_157_6 :
    let payout : Int := lei 50000
    let netContrib : Int := lei 46000
    let resA := evalPrivatePensionPayout (ymd 2026 3 15) payout netContrib
    let cassVerbatim : Int := pensionCass ⟨2026, 3⟩ payout
    let taxableVerbatim : Int := privatePensionTaxable payout netContrib cassVerbatim
    resA.cassExactBani = 10000 ∧
    resA.pitExactBani = 9000 ∧
    cassVerbatim = 470000 ∧
    taxableVerbatim = 0 := by
  decide +kernel

/-- **Divergence 9 (`Art. 105(4)` Own-Livestock Fodder Exemption & `SpecB` Triple Nested Integer Truncation)**:
    - `5 ha` fodder crops grown exclusively for own norm-taxed / exempt livestock (`Art. 105(4)`): `SpecA` yields `0` tax;
      `SpecB` omits `Art. 105(4)` and taxes the `3 ha` excess.
    - `250` ares cereals (`50` excess ares), `105` bani/ha norm, `35%` calamity damage: `SpecA` computes exact `3.4125` bani;
      `SpecB` truncates three times (`reducedNorm = 68`, `cropIncome = 34`, `tax = 3` bani).
    **Adjudication**: Verbatim `Art. 105(4)` & `Art. 107(4)` confirm `SpecA`'s fodder exemption, D212 waiver, and exact `Rat` norm arithmetic. -/
theorem div09_agri_fodder_exemption_and_nested_truncation :
    let fodderA := evalAgriNormTax [{
      category := .fodderCrops
      heldAres := 500
      normPerHaBani := 100000
      forOwnNormOrExemptLivestockFodder := true }] []
    let fodderB := agricultureTax [cropIncome .furajere 500 100000 0]
    let truncA := evalAgriNormTax [{
      category := .cereals
      heldAres := 250
      normPerHaBani := 105
      attestedDamagePct := 35 }] []
    let truncB := agricultureTax [cropIncome .cereale 250 105 35]
    fodderA.taxExactBani = 0 ∧
    fodderA.d212Required = false ∧
    fodderB = 30000 ∧
    truncA.taxExactBani = (273 : Rat) / 80 ∧
    truncB = 3 := by
  decide +kernel

/-- **Divergence 10 (`Art. 108(2)` Promotional Materials / Commercial Discounts Exclusion)**:
    A `1,000 lei` commercial discount / promotional item (`Art. 108(2)`):
    - `SpecA` excludes it (`isPromoOrDiscount = true -> 0`).
    - `SpecB` has no `Art. 108(2)` exclusion on `prizeTax` (`40 lei` tax).
    **Adjudication**: Verbatim `Art. 108(2)` confirms `SpecA`'s exclusion. -/
theorem div10_prizes_art108_2_promo_exclusion :
    evalPrizeTax true (lei 1000) = 0 ∧
    prizeTax (lei 1000) = lei 40 := by
  decide +kernel

/-- **Divergence 11 (BUG IN `SpecB` — Leap-Year Feb 29 Anniversary Overflow in `Date.addYears`)**:
    Under Romanian Civil Code `Art. 2.552(2)`, a multi-year period starting on leap day `2024-02-29`
    expires on the last day of February of the final year (`2027-02-28` for `3` years, `2026-02-28` for `2` years):
    - On `2027-03-01` (strictly `> 3` years after `2024-02-29`): `Art. 111(1) lit. b)` requires `1%` (`5,000 lei` on `500,000 lei`).
      `SpecA` returns `1%` (`5,000 lei`). `SpecB`'s `Date.addYears` creates invalid `2027-02-29`, which Hinnant's `toDays`
      maps to `2027-03-01`, wrongly charging `3%` (`15,000 lei` — `+10,000 lei` overtax!).
    - On `2026-03-01` (strictly `> 2` years after death `2024-02-29`): `Art. 111(3)` requires `1%` (`3,000 lei` on `300,000 lei`).
      `SpecA` returns `1%` (`3,000 lei`). `SpecB` maps `2026-02-29` to `2026-03-01`, wrongly charging `0%` (`0 lei`)!
    **Adjudication**: **SpecA wins (Romanian Civil Code `Art. 2.552(2)`).** Gold uses civil-calendar `withinYearsInclusive`! -/
theorem div11_art111_leap_year_anniversary_bug_specB :
    let dLeap : Date := ⟨2024, 2, 29⟩
    let d3Mar1 : Date := ⟨2027, 3, 1⟩
    let d2Mar1 : Date := ⟨2026, 3, 1⟩
    (art111Rate (.interVivos (dateToCalDate dLeap) (dateToCalDate d3Mar1))).toRat = rate1Pct.toRat ∧
    realEstateRateBps dLeap d3Mar1 = 300 ∧
    realEstateTax dLeap d3Mar1 (lei 500000) 0 none = lei 15000 ∧
    (art111Rate (.inheritance (dateToCalDate dLeap) (dateToCalDate d2Mar1))).toRat = rate1Pct.toRat ∧
    inheritanceTax dLeap d2Mar1 (lei 300000) = 0 := by
  decide +kernel

/-- **Divergence 12 (`Art. 111(4^1)` Missing Notary Grid Blocker, `20%/80%` Dismemberment/Bare Ownership,
    `Art. 111(4)` Grid on Inheritance, `Art. 111(2^2)` Subsequent `dare in plata`, & `Art. 111(7)/(7^1)` Split)**:
    - When `notaryGridMinBani = none` on a taxable transfer: `SpecA` blocks via `.blocked (.missing [fkNotaryMarketGrid])`;
      `SpecB` takes a raw `Int` (allowing `0` silently).
    - On a `500,000 lei` property transferring usufruct (dismemberment) declared at `80,000 lei`:
      `SpecA` applies the `Art. 111(4^1) lit. b)` `20%` floor (`100,000 lei` -> `1%` = `1,000 lei`), whereas `SpecB` has only
      full-ownership `100%` floor (`500,000 lei` -> `5,000 lei`).
    - On a `> 2y` inheritance declared at `200,000 lei` with notary grid `300,000 lei`: `Art. 111(4),(4^1)` applies the grid
      floor to `alin. (3)` (`3,000 lei` in `SpecA`), whereas `SpecB.inheritanceTax` ignores the notary grid (`2,000 lei`).
    **Adjudication**: Verbatim `Art. 111(2^2), (4), (4^1), (7), (7^1)` confirm `SpecA`'s `Verdict` blocker, `20%/80%` floors,
    inheritance grid floor, single-use `dare in plata`, and `50/50` vs `100/0` budget split. -/
theorem div12_art111_missing_grid_blocker_and_4s1_20_80_and_inheritance_grid :
    let d0 : CalDate := ⟨2020, 1, 1⟩
    let d1 : CalDate := ⟨2026, 5, 1⟩
    evalRealEstateTransfer {
      mode := .interVivos d0 d1, declaredValueBani := lei 500000, notaryGridMinBani := none
    } = .blocked (.missing [fkNotaryMarketGrid]) ∧
    (match evalRealEstateTransfer {
        mode := .interVivos d0 d1, rightKind := .dismemberment,
        declaredValueBani := lei 80000, notaryGridMinBani := some (lei 500000) } with
     | .value r => r.taxExactBani == 100000
     | _ => false) = true ∧
    realEstateTax ⟨2020, 1, 1⟩ ⟨2026, 5, 1⟩ (lei 80000) (lei 500000) none = lei 5000 ∧
    (match evalRealEstateTransfer {
        mode := .inheritance d0 d1, declaredValueBani := lei 200000, notaryGridMinBani := some (lei 300000) } with
     | .value r => r.taxExactBani == 300000
     | _ => false) = true ∧
    inheritanceTax ⟨2020, 1, 1⟩ ⟨2026, 5, 1⟩ (lei 200000) = lei 2000 := by
  decide +kernel

/-- **Divergence 13 (`Art. 115(1^1)` Registered `lit. g)` Affidavit, `Art. 114(2)(e),(f)` `≤ 20 mc` Timber,
    & `Art. 115(1^2),(2^1)` ANRP `lit. k^1)` Advance Payment)**:
    - Registered `lit. g)` taxpayer submitting affidavit (`Art. 115(1^1)`): `0%` withholding in `SpecA`, `10%` in `SpecB`.
    - `15 mc/yr` own-forest timber (`Art. 114(2) lit. e), f)`): `0%` in `SpecA`, `10%` in `SpecB.art115RateBps _ .e`.
    - ANRP `lit. k^1)` (`Art. 115(1^2),(2^1)`): `10%` CEC Bank withholding is an ADVANCE payment (`isFinalTax = false`) credited
      against `Art. 116(2)(b)` `10%` net D212 tax; `SpecB` exposes `art115RateBps` and `art116Tax` separately without linking the credit.
    **Adjudication**: Gold unifies `SpecB`'s exhaustive 20-letter `Art114Letter` enum with `SpecA`'s `Art. 115(1^1)` carve-out,
    `≤ 20 mc` timber exemption, and explicit ANRP `lit. k^1)` advance-credit regularization! -/
theorem div13_art115_lit_g_affidavit_timber_and_anrp_k1_advance :
    let g : Int := lei 10000
    (evalOtherSourceWithholding (ymd 2026 3 1) .occasionalRegisteredLitG g).taxExactBani = 0 ∧
    art115RateBps ⟨2026, 3, 1⟩ .g = some 1000 ∧
    (evalOtherSourceWithholding (ymd 2026 3 1) (.ownForestTimber 15) g).taxExactBani = 0 ∧
    art115RateBps ⟨2026, 3, 1⟩ .e = some 1000 ∧
    (evalOtherSourceWithholding (ymd 2026 3 1) .anrpClaimLitK1 g).isFinalTax = false := by
  decide +kernel

end RoFiscal.L2.CapGains_Equiv
