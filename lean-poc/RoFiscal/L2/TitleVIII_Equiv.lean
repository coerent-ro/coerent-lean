-- ABOUTME: Blind Equivalence Arbiter comparing Title VIII Spec A (Neon) and Spec B (Astra).
-- ABOUTME: Proves 13 universal shared-domain equivalences and 16 kernel-checked separating witnesses arbitrated against verbatim 2026 law.

import RoFiscal.L2.TitleVIII_SpecA
import RoFiscal.L2.TitleVIII_SpecB_Astra

namespace RoFiscal.L2.TitleVIII_Equiv

open RoFiscal.Core
open RoFiscal.L2.TitleVIII_SpecA
open RoFiscal.BlindTitleVIIIAstra

/-!
## 0. Shared-Domain Canonical Dates, Bridges & Exact `Rat` Helper Lemmas (Zero Mathlib)
-/

/-- Canonical 2026 Q1 date (`2026-03-31`, before April 1 tobacco & Annex 2 switch). -/
def d2026Mar31 : Date26 := ⟨3, 31, by decide⟩

/-- Canonical 2026 Q2 date (`2026-04-01`, on April 1 tobacco & Annex 2 switch). -/
def d2026Apr01 : Date26 := ⟨4, 1, by decide⟩

/-- Canonical 2026 crisis start date (`2026-04-07`, `OUG 24/2026 Art. 1`). -/
def d2026Apr07 : Date26 := ⟨4, 7, by decide⟩

/-- Canonical 2026 May date (`2026-05-01`). -/
def d2026May01 : Date26 := ⟨5, 1, by decide⟩

/-- Canonical 2026 post-OUG-24 date (`2026-07-01`). -/
def d2026Jul01 : Date26 := ⟨7, 1, by decide⟩

/-- Canonical 2026 `Legea 162/2026` half-month window date (`2026-09-01`). -/
def d2026Sep01 : Date26 := ⟨9, 1, by decide⟩

/-- Canonical 2026 `Legea 204/2026` traditional-beverage entry date (`2026-10-25`). -/
def d2026Oct25 : Date26 := ⟨10, 25, by decide⟩

/-- Canonical 2026 November date (`2026-11-10`, triggers `CPF Art. 155(2)` Dec 21 rule). -/
def d2026Nov10 : Date26 := ⟨11, 10, by decide⟩

/-- Canonical 2026 March date (`2026-03-04`, used for `Art. 345(2)(c)` 5-day clear-day check). -/
def d2026Mar04 : Date26 := ⟨3, 4, by decide⟩

/-- Canonical 2026 pre-OUG-13 date (`2026-03-30`, day before `2026-03-31`). -/
def d2026Mar30 : Date26 := ⟨3, 30, by decide⟩

private theorem ymd_add_day (y : Int) (m d : Nat) :
    ymd y m d = ymd y m 1 + ((d : Int) - 1) := by
  unfold ymd; grind

/-- Every valid 2026 `Date26` has serial day `≥ 2026-01-01`. -/
private theorem date26_ge_jan1 (d : Date26) : ymd 2026 1 1 ≤ d.serial := by
  rcases d with ⟨m, day, hval⟩
  have hbounds : 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ day ∧ day ≤ daysInMonth 2026 m := by
    unfold validDate at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    exact ⟨hval.1.1.1, hval.1.1.2, hval.1.2, hval.2⟩
  rcases hbounds with ⟨hm1, hm12, hd1, _⟩
  unfold Date26.serial
  conv => rhs; rw [ymd_add_day]
  have hcase : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
               m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 1 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 2 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 3 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 4 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 5 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 6 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 7 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 8 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 9 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 10 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 11 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 1 1 : Int) ≤ (ymd 2026 12 1 : Int) := by decide +kernel
    grind

/-- Every valid 2026 `Date26` maps to `ExciseScheduleYear.y2026` in SpecA's alcohol/energy tariff. -/
private theorem alcoholEnergyScheduleYear_date26 (d : Date26) :
    alcoholEnergyScheduleYear d.serial = .y2026 := by
  have hge := date26_ge_jan1 d
  have h1 : ymd 2025 8 1 ≤ ymd 2026 1 1 := by decide +kernel
  unfold alcoholEnergyScheduleYear
  have hnot1 : ¬ (d.serial < ymd 2025 8 1) := Int.not_lt.mpr (Int.le_trans h1 hge)
  have hnot2 : ¬ (d.serial < ymd 2026 1 1) := Int.not_lt.mpr hge
  simp [hnot1, hnot2]

/-- Every valid 2026 `Date26` has `d.serial < ymd 2026 4 1 ↔ d.month < 4`. -/
private theorem date26_lt_apr1_iff (d : Date26) :
    d.serial < ymd 2026 4 1 ↔ d.month < 4 := by
  rcases d with ⟨m, day, hval⟩
  have hbounds : 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ day ∧ day ≤ daysInMonth 2026 m := by
    unfold validDate at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    exact ⟨hval.1.1.1, hval.1.1.2, hval.1.2, hval.2⟩
  rcases hbounds with ⟨hm1, hm12, hd1, hdm⟩
  dsimp only [Date26.serial]
  conv => lhs; lhs; rw [ymd_add_day]
  have hcase : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
               m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hdim : daysInMonth 2026 1 = 31 := by decide +kernel
    have h0 : (ymd 2026 1 1 : Int) + 31 ≤ (ymd 2026 4 1 : Int) := by decide +kernel
    grind
  · have hdim : daysInMonth 2026 2 = 28 := by decide +kernel
    have h0 : (ymd 2026 2 1 : Int) + 28 ≤ (ymd 2026 4 1 : Int) := by decide +kernel
    grind
  · have hdim : daysInMonth 2026 3 = 31 := by decide +kernel
    have h0 : (ymd 2026 3 1 : Int) + 31 ≤ (ymd 2026 4 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 4 1 : Int) ≤ (ymd 2026 4 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 4 1 : Int) ≤ (ymd 2026 5 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 4 1 : Int) ≤ (ymd 2026 6 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 4 1 : Int) ≤ (ymd 2026 7 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 4 1 : Int) ≤ (ymd 2026 8 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 4 1 : Int) ≤ (ymd 2026 9 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 4 1 : Int) ≤ (ymd 2026 10 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 4 1 : Int) ≤ (ymd 2026 11 1 : Int) := by decide +kernel
    grind
  · have h0 : (ymd 2026 4 1 : Int) ≤ (ymd 2026 12 1 : Int) := by decide +kernel
    grind

/-- Every valid 2026 `Date26` maps to `.y2025` (Jan–Mar) or `.y2026` (Apr–Dec) under `april1ScheduleYear`. -/
private theorem april1ScheduleYear_date26 (d : Date26) :
    april1ScheduleYear d.serial = if d.month < 4 then .y2025 else .y2026 := by
  have hge := date26_ge_jan1 d
  have h25 : ymd 2025 4 1 ≤ ymd 2026 1 1 := by decide +kernel
  have hnot25 : ¬ (d.serial < ymd 2025 4 1) := Int.not_lt.mpr (Int.le_trans h25 hge)
  unfold april1ScheduleYear
  simp only [hnot25, ↓reduceIte]
  by_cases hlt : d.month < 4
  · have hs : d.serial < ymd 2026 4 1 := (date26_lt_apr1_iff d).mpr hlt
    simp [hlt, hs]
  · have hs : ¬ (d.serial < ymd 2026 4 1) := mt (date26_lt_apr1_iff d).mp hlt
    simp [hlt, hs]

private theorem ratNonneg_of_nonneg {x : Rat} (hx : 0 ≤ x) : ratNonneg x = x := by
  unfold ratNonneg ratMax
  simp [hx]

private theorem rat_sub_zero (x : Rat) : x - 0 = x := by grind

private theorem qty_nonneg (a : Nat) (x : Rat) (hx : 0 ≤ x) :
    (if x < 0 then Verdict.blocked (.conflict a a) else Verdict.value x) = Verdict.value x := by
  simp [Rat.not_lt.mpr hx]

private theorem floor_eq_of_bounds {a : Rat} {k : Int}
    (hlo : (k : Rat) ≤ a) (hhi : a < ((k + 1 : Int) : Rat)) : a.floor = k := by
  have h1 : (a.floor : Rat) ≤ a := Rat.floor_le a
  have h2 : a < ((a.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one a
  have hi1 : a.floor < k + 1 := Rat.intCast_lt_intCast.mp (by grind)
  have hi2 : k < a.floor + 1 := Rat.intCast_lt_intCast.mp (by grind)
  omega

private theorem ceil_eq_of_bounds {a : Rat} {k : Int}
    (hlo : ((k - 1 : Int) : Rat) < a) (hhi : a ≤ (k : Rat)) : a.ceil = k := by
  have hneg_lo : ((-k : Int) : Rat) ≤ -a := by
    have : ((-k : Int) : Rat) = -(k : Rat) := by grind
    grind
  have hneg_hi : -a < ((-k + 1 : Int) : Rat) := by
    have : ((-k + 1 : Int) : Rat) = -((k - 1 : Int) : Rat) := by grind
    grind
  have hf : (-a).floor = -k := floor_eq_of_bounds hneg_lo hneg_hi
  rw [Rat.ceil_eq_neg_floor_neg, hf]
  omega

/-- Canonical 2026 SpecB `SmallFacts` corresponding to SpecA's single-producer measured production. -/
def specBSmallMeasured (annualProd : Rat) : SmallFacts :=
  { independent := true
    separatePremises := true
    noProductLicence := true
    soleAlcoholCategory := true
    documentsSatisfied := some true
    priorYearOverLimit := false
    production := .measured annualProd 0 }

/-- Canonical 2026 SpecA `SmallProducerFacts` corresponding to a domestic independent single-category producer. -/
def specASmall (annualProd : Rat) : SmallProducerFacts :=
  { isLegallyEconomicallyIndependent := true
    producesSingleAlcoholCategory := true
    annualProductionQty := annualProd
    contractDistilledHouseholdPureHl := 0
    fromAnotherEUMemberState := false
    hasValidEUCertificateInDoc := true }

/-!
## 1. Universal Equivalence Theorems on the Shared 2026 Domain (E1–E13)
-/

/-- E1: Universal equivalence on **beer standard & small independent brewery `≤ 200,000 hl`**
    (`Art. 342(1^1)–(1^2)(a)`, `Art. 349`, Annex 1 pct. 1 & 1.1):
    For EVERY `d : Date26`, `hl ≥ 0`, `plato ≥ 0`, and `annualProd ≥ 0`, SpecA (`evalAlcoholExciseLei`)
    and SpecB (`alcoholDuty`) compute the EXACT same RON excise for both standard breweries (`5.83 lei/hl/Plato`)
    and independent single-category breweries (`3.21` when `annualProd ≤ 200,000 hl`, `5.83` above `200,000 hl`)! -/
theorem equiv_beer_standard_and_small_brewery_200k_universal
    (d : Date26) (hl plato annualProd : Rat)
    (hhl : 0 ≤ hl) (hpl : 0 ≤ plato) (hprod : 0 ≤ annualProd) :
    evalAlcoholExciseLei d.serial .exitFromSuspension (.beer plato) hl none .none .commercial =
      alcoholDuty d .standard (.beer hl plato) ∧
    evalAlcoholExciseLei d.serial .exitFromSuspension (.beer plato) hl
      (some (specASmall annualProd)) .none .commercial =
      alcoholDuty d (.claimed (specBSmallMeasured annualProd)) (.beer hl plato) := by
  have hyr := alcoholEnergyScheduleYear_date26 d
  have h583 : (5.83 : Rat) = (583 : Rat) / 100 := by decide +kernel
  have h321 : (3.21 : Rat) = (321 : Rat) / 100 := by decide +kernel
  constructor
  · conv =>
      rhs; whnf
      arg 1; change (if hl < 0 then Verdict.blocked (.conflict 349 349) else Verdict.value hl)
      rw [qty_nonneg 349 hl hhl]
    conv =>
      rhs; whnf
      arg 1; change (if plato < 0 then Verdict.blocked (.conflict 349 349) else Verdict.value plato)
      rw [qty_nonneg 349 plato hpl]
    conv => rhs; whnf
    simp only [evalAlcoholExciseLei, isReleaseForConsumption, isAlcoholExemptArt397,
               taxableReleasedQty, ratNonneg_of_nonneg hhl, effectiveAlcoholUnitRate, hyr,
               standardAlcoholRate, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1; rw [h583]; grind
  · conv =>
      rhs; whnf
      arg 1; change (if hl < 0 then Verdict.blocked (.conflict 349 349) else Verdict.value hl)
      rw [qty_nonneg 349 hl hhl]
    conv =>
      rhs; whnf
      arg 1; change (if plato < 0 then Verdict.blocked (.conflict 349 349) else Verdict.value plato)
      rw [qty_nonneg 349 plato hpl]
    conv =>
      rhs; whnf; arg 1; whnf; arg 1
      change (if annualProd < 0 then Verdict.blocked (.conflict 342103 342103) else Verdict.value annualProd)
      rw [qty_nonneg 342103 annualProd hprod]
    simp only [evalAlcoholExciseLei, isReleaseForConsumption, isAlcoholExemptArt397,
               taxableReleasedQty, ratNonneg_of_nonneg hhl, effectiveAlcoholUnitRate, hyr,
               qualifiesForSmallProducerRate, specASmall, smallBreweryMaxHl,
               smallProducerReducedRate, standardAlcoholRate,
               Bool.not_true, Bool.false_eq_true, Bool.or_false, ↓reduceIte]
    by_cases hle : annualProd ≤ 200000
    · have hle0 : decide (annualProd + 0 ≤ 200000) = true := by rw [decide_eq_true_eq]; grind
      conv =>
        rhs; whnf; arg 1
        change (if (!decide (annualProd + 0 ≤ 200000)) = true then Verdict.value false else Verdict.value true)
        rw [hle0]
      conv => rhs; whnf
      simp only [hle, decide_true, ↓reduceIte]
      congr 1; rw [h321]; grind
    · have hle0 : decide (annualProd + 0 ≤ 200000) = false := by rw [decide_eq_false_iff_not]; grind
      conv =>
        rhs; whnf; arg 1
        change (if (!decide (annualProd + 0 ≤ 200000)) = true then Verdict.value false else Verdict.value true)
        rw [hle0]
      conv => rhs; whnf
      simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1; rw [h583]; grind

/-- E2: Universal equivalence on **ethyl alcohol & small distillery `≤ 10 hl` pure alcohol**
    (`Art. 353(1)–(2)`, Annex 1 pct. 5 & 5.1):
    For EVERY `d : Date26`, `hl ≥ 0`, `0 < abv ≤ 100`, and `annualPureHl ≥ 0` (with 0 contract household alcohol),
    SpecA and SpecB produce the EXACT same RON excise (`2,924.23` when `≤ 10 hl`, `5,848.49` when `> 10 hl`)! -/
theorem equiv_small_distillery_10hl_universal
    (d : Date26) (hl abv annualPureHl : Rat)
    (hhl : 0 ≤ hl) (habv0 : 0 < abv) (habv100 : abv ≤ 100) (hprod : 0 ≤ annualPureHl) :
    evalAlcoholExciseLei d.serial .exitFromSuspension (.ethylAlcohol abv) hl none .none .commercial =
      alcoholDuty d .standard (.spirit hl abv) ∧
    evalAlcoholExciseLei d.serial .exitFromSuspension (.ethylAlcohol abv) hl
      (some (specASmall annualPureHl)) .none .commercial =
      alcoholDuty d (.claimed (specBSmallMeasured annualPureHl)) (.spirit hl abv) := by
  have hyr := alcoholEnergyScheduleYear_date26 d
  have h5848 : (5848.49 : Rat) = (584849 : Rat) / 100 := by decide +kernel
  have h2924 : (2924.23 : Rat) = (292423 : Rat) / 100 := by decide +kernel
  have habvOk : (decide (abv ≤ 0) || decide (abv > 100)) = false := by
    have h1 : ¬ (abv ≤ 0) := Rat.not_le.mpr habv0
    have h2 : ¬ (abv > 100) := Rat.not_lt.mpr habv100
    simp [h1, h2]
  have hsub0 : ratNonneg (annualPureHl - 0) = annualPureHl := by
    rw [rat_sub_zero]; exact ratNonneg_of_nonneg hprod
  constructor
  · conv =>
      rhs; whnf
      arg 1; change (if hl < 0 then Verdict.blocked (.conflict 353 353) else Verdict.value hl)
      rw [qty_nonneg 353 hl hhl]
    conv =>
      rhs
      change (if (decide (abv ≤ 0) || decide (abv > 100)) = true then Verdict.blocked (.conflict 353 353)
              else Verdict.value (hl * abv / 100 * 5848.49))
      rw [habvOk]
    simp only [evalAlcoholExciseLei, isReleaseForConsumption, isAlcoholExemptArt397,
               taxableReleasedQty, ratNonneg_of_nonneg hhl, effectiveAlcoholUnitRate, hyr,
               standardAlcoholRate, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1; rw [h5848]; grind
  · conv =>
      rhs; whnf
      arg 1; change (if hl < 0 then Verdict.blocked (.conflict 353 353) else Verdict.value hl)
      rw [qty_nonneg 353 hl hhl]
    conv =>
      rhs
      change (if (decide (abv ≤ 0) || decide (abv > 100)) = true then Verdict.blocked (.conflict 353 353)
              else _)
      rw [habvOk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    conv =>
      rhs; whnf; arg 1; whnf; arg 1
      change (if annualPureHl < 0 then Verdict.blocked (.conflict 342103 342103) else Verdict.value annualPureHl)
      rw [qty_nonneg 342103 annualPureHl hprod]
    simp only [evalAlcoholExciseLei, isReleaseForConsumption, isAlcoholExemptArt397,
               taxableReleasedQty, ratNonneg_of_nonneg hhl, effectiveAlcoholUnitRate, hyr,
               qualifiesForSmallProducerRate, specASmall, smallDistilleryMaxHlPureAlcohol,
               smallProducerReducedRate, standardAlcoholRate, hsub0,
               Bool.not_true, Bool.false_eq_true, Bool.or_false, ↓reduceIte]
    by_cases hle : annualPureHl ≤ 10
    · have hle0 : decide (annualPureHl + 0 ≤ 10) = true := by rw [decide_eq_true_eq]; grind
      conv =>
        rhs; whnf; arg 1
        change (if (!decide (annualPureHl + 0 ≤ 10)) = true then Verdict.value false else Verdict.value true)
        rw [hle0]
      conv => rhs; whnf
      simp only [hle, decide_true, ↓reduceIte]
      congr 1; rw [h2924]; grind
    · have hle0 : decide (annualPureHl + 0 ≤ 10) = false := by rw [decide_eq_false_iff_not]; grind
      conv =>
        rhs; whnf; arg 1
        change (if (!decide (annualPureHl + 0 ≤ 10)) = true then Verdict.value false else Verdict.value true)
        rw [hle0]
      conv => rhs; whnf
      simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1; rw [h5848]; grind

/-- E3: Universal equivalence on **2026 still wine, sparkling wine, cider/hidromel (`< 8.5% vol`),
    general fermented beverages, and intermediate products** (`Arts. 350–352`, `Legea 141/2025`):
    For EVERY `d : Date26`, `hl ≥ 0`, `1.2 < abv < 8.5`, and `annualProd ≥ 0`, SpecA and SpecB compute
    identical RON excise for still wine (`11`), cider (`11`), sparkling wine (`83.81` / `41.905` for `≤ 1,000 hl`),
    general still fermented (`701.83` / `350.915` for `≤ 15,000 hl`), and intermediate products (`701.83`)! -/
theorem equiv_wine_cider_fermented_intermediate_2026_universal
    (d : Date26) (hl abv annualProd : Rat)
    (hhl : 0 ≤ hl) (habvLo : (12 : Rat) / 10 < abv) (habvHi : abv < (85 : Rat) / 10)
    (hprod : 0 ≤ annualProd) :
    evalAlcoholExciseLei d.serial .exitFromSuspension .stillWine hl none .none .commercial =
      alcoholDuty d .standard (.stillWine hl) ∧
    evalAlcoholExciseLei d.serial .exitFromSuspension .fermentedStillCiderHidromelBerries hl none .none .commercial =
      alcoholDuty d .standard (.fermented hl abv false true) ∧
    evalAlcoholExciseLei d.serial .exitFromSuspension .fermentedSparklingCider hl none .none .commercial =
      alcoholDuty d .standard (.fermented hl abv true true) ∧
    evalAlcoholExciseLei d.serial .exitFromSuspension .intermediateProduct hl none .none .commercial =
      alcoholDuty d .standard (.intermediate hl) ∧
    evalAlcoholExciseLei d.serial .exitFromSuspension .sparklingWine hl
      (some (specASmall annualProd)) .none .commercial =
      alcoholDuty d (.claimed (specBSmallMeasured annualProd)) (.sparklingWine hl) ∧
    evalAlcoholExciseLei d.serial .exitFromSuspension .fermentedStillGeneral hl
      (some (specASmall annualProd)) .none .commercial =
      alcoholDuty d (.claimed (specBSmallMeasured annualProd)) (.fermented hl abv false false) := by
  have hyr := alcoholEnergyScheduleYear_date26 d
  have h12 : (1.2 : Rat) = (12 : Rat) / 10 := by decide +kernel
  have h85 : (8.5 : Rat) = (85 : Rat) / 10 := by decide +kernel
  have h8381 : (83.81 : Rat) = (8381 : Rat) / 100 := by decide +kernel
  have h70183 : (701.83 : Rat) = (70183 : Rat) / 100 := by decide +kernel
  have hfermAbvOk : (decide (abv ≤ 1.2) || decide (abv > 15)) = false := by
    rw [h12]
    have h1 : ¬ (abv ≤ (12 : Rat) / 10) := Rat.not_le.mpr habvLo
    have h2 : ¬ (abv > 15) := Rat.not_lt.mpr (by grind)
    simp [h1, h2]
  have hlt85 : decide (abv < 8.5) = true := by rw [h85]; exact decide_eq_true habvHi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv =>
      rhs; whnf
      arg 1; change (if hl < 0 then Verdict.blocked (.conflict 350 350) else Verdict.value hl)
      rw [qty_nonneg 350 hl hhl]
    conv => rhs; whnf
    simp only [evalAlcoholExciseLei, isReleaseForConsumption, isAlcoholExemptArt397,
               taxableReleasedQty, ratNonneg_of_nonneg hhl, effectiveAlcoholUnitRate, hyr,
               standardAlcoholRate, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1; grind
  · conv =>
      rhs; whnf
      arg 1; change (if hl < 0 then Verdict.blocked (.conflict 351 351) else Verdict.value hl)
      rw [qty_nonneg 351 hl hhl]
    conv =>
      rhs
      change (if (decide (abv ≤ 1.2) || decide (abv > 15)) = true then Verdict.blocked (.conflict 351 352)
              else Verdict.value (hl * (if (true && decide (abv < 8.5)) = true then 11 else 701.83) / 1))
      rw [hfermAbvOk, hlt85]
    simp only [evalAlcoholExciseLei, isReleaseForConsumption, isAlcoholExemptArt397,
               taxableReleasedQty, ratNonneg_of_nonneg hhl, effectiveAlcoholUnitRate, hyr,
               standardAlcoholRate, Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
    congr 1; grind
  · conv =>
      rhs; whnf
      arg 1; change (if hl < 0 then Verdict.blocked (.conflict 351 351) else Verdict.value hl)
      rw [qty_nonneg 351 hl hhl]
    conv =>
      rhs
      change (if (decide (abv ≤ 1.2) || decide (abv > 15)) = true then Verdict.blocked (.conflict 351 352)
              else Verdict.value (hl * (if (true && decide (abv < 8.5)) = true then 11 else 83.81) / 1))
      rw [hfermAbvOk, hlt85]
    simp only [evalAlcoholExciseLei, isReleaseForConsumption, isAlcoholExemptArt397,
               taxableReleasedQty, ratNonneg_of_nonneg hhl, effectiveAlcoholUnitRate, hyr,
               standardAlcoholRate, Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
    congr 1; grind
  · conv =>
      rhs; whnf
      arg 1; change (if hl < 0 then Verdict.blocked (.conflict 352 352) else Verdict.value hl)
      rw [qty_nonneg 352 hl hhl]
    conv => rhs; whnf
    simp only [evalAlcoholExciseLei, isReleaseForConsumption, isAlcoholExemptArt397,
               taxableReleasedQty, ratNonneg_of_nonneg hhl, effectiveAlcoholUnitRate, hyr,
               standardAlcoholRate, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1; rw [h70183]; grind
  · conv =>
      rhs; whnf
      arg 1; change (if hl < 0 then Verdict.blocked (.conflict 350 350) else Verdict.value hl)
      rw [qty_nonneg 350 hl hhl]
    conv =>
      rhs; whnf; arg 1; whnf; arg 1
      change (if annualProd < 0 then Verdict.blocked (.conflict 342103 342103) else Verdict.value annualProd)
      rw [qty_nonneg 342103 annualProd hprod]
    simp only [evalAlcoholExciseLei, isReleaseForConsumption, isAlcoholExemptArt397,
               taxableReleasedQty, ratNonneg_of_nonneg hhl, effectiveAlcoholUnitRate, hyr,
               qualifiesForSmallProducerRate, specASmall, smallWineProducerMaxHl,
               smallProducerReducedRate, standardAlcoholRate,
               Bool.not_true, Bool.false_eq_true, Bool.or_false, ↓reduceIte]
    by_cases hle : annualProd ≤ 1000
    · have hle0 : decide (annualProd + 0 ≤ 1000) = true := by rw [decide_eq_true_eq]; grind
      conv =>
        rhs; whnf; arg 1
        change (if (!decide (annualProd + 0 ≤ 1000)) = true then Verdict.value false else Verdict.value true)
        rw [hle0]
      conv => rhs; whnf
      simp only [hle, decide_true, ↓reduceIte]
      congr 1; rw [h8381]; grind
    · have hle0 : decide (annualProd + 0 ≤ 1000) = false := by rw [decide_eq_false_iff_not]; grind
      conv =>
        rhs; whnf; arg 1
        change (if (!decide (annualProd + 0 ≤ 1000)) = true then Verdict.value false else Verdict.value true)
        rw [hle0]
      conv => rhs; whnf
      simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1; rw [h8381]; grind
  · conv =>
      rhs; whnf
      arg 1; change (if hl < 0 then Verdict.blocked (.conflict 351 351) else Verdict.value hl)
      rw [qty_nonneg 351 hl hhl]
    conv =>
      rhs
      change (if (decide (abv ≤ 1.2) || decide (abv > 15)) = true then Verdict.blocked (.conflict 351 352)
              else _)
      rw [hfermAbvOk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    conv =>
      rhs; whnf; arg 1; whnf; arg 1
      change (if annualProd < 0 then Verdict.blocked (.conflict 342103 342103) else Verdict.value annualProd)
      rw [qty_nonneg 342103 annualProd hprod]
    simp only [evalAlcoholExciseLei, isReleaseForConsumption, isAlcoholExemptArt397,
               taxableReleasedQty, ratNonneg_of_nonneg hhl, effectiveAlcoholUnitRate, hyr,
               qualifiesForSmallProducerRate, specASmall, smallFermentedProducerMaxHl,
               smallProducerReducedRate, standardAlcoholRate,
               Bool.not_true, Bool.false_eq_true, Bool.or_false, ↓reduceIte]
    by_cases hle : annualProd ≤ 15000
    · have hle0 : decide (annualProd + 0 ≤ 15000) = true := by rw [decide_eq_true_eq]; grind
      conv =>
        rhs; whnf; arg 1
        change (if (!decide (annualProd + 0 ≤ 15000)) = true then Verdict.value false else Verdict.value true)
        rw [hle0]
      conv => rhs; whnf
      simp only [hle, decide_true, ↓reduceIte]
      congr 1; rw [h70183]; grind
    · have hle0 : decide (annualProd + 0 ≤ 15000) = false := by rw [decide_eq_false_iff_not]; grind
      conv =>
        rhs; whnf; arg 1
        change (if (!decide (annualProd + 0 ≤ 15000)) = true then Verdict.value false else Verdict.value true)
        rw [hle0]
      conv => rhs; whnf
      simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1; rw [h70183]; grind

/-- E4: Universal equivalence on **year-end small-producer excess clawback**
    (`Arts. 349(4), 350(4), 351(9), 353(6)`):
    For EVERY `d : Date26`, `annualVol ≥ 0`, `excessPlato ≥ 0`, SpecA (`evalSmallProducerExcessClawbackLei`)
    equals SpecB (`excessDuty`) identically across beer (`200k`), sparkling wine (`1k`), fermented (`15k`),
    and small distilleries (`10 hl`)! -/
theorem equiv_small_producer_excess_clawback_universal
    (d : Date26) (annualVol excessPlato : Rat) (hv : 0 ≤ annualVol) (hp : 0 ≤ excessPlato) :
    Verdict.value (evalSmallProducerExcessClawbackLei d.serial (.beer excessPlato) annualVol excessPlato) =
      excessDuty .beer annualVol excessPlato ∧
    Verdict.value (evalSmallProducerExcessClawbackLei d.serial .sparklingWine annualVol) =
      excessDuty .sparklingWine annualVol 0 ∧
    Verdict.value (evalSmallProducerExcessClawbackLei d.serial .fermentedStillGeneral annualVol) =
      excessDuty .fermented annualVol 0 (some ((70183 : Rat) / 100)) ∧
    Verdict.value (evalSmallProducerExcessClawbackLei d.serial (.ethylAlcohol 40) annualVol) =
      excessDuty .spirits annualVol 0 := by
  have hyr := alcoholEnergyScheduleYear_date26 d
  have h583 : (5.83 : Rat) = (583 : Rat) / 100 := by decide +kernel
  have h8381 : (83.81 : Rat) = (8381 : Rat) / 100 := by decide +kernel
  have h5848 : (5848.49 : Rat) = (584849 : Rat) / 100 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv =>
      rhs; whnf
      arg 1; change (if annualVol < 0 then Verdict.blocked (.conflict 3494 3494) else Verdict.value annualVol)
      rw [qty_nonneg 3494 annualVol hv]
    unfold evalSmallProducerExcessClawbackLei
    simp only [hyr, standardAlcoholRate, smallBreweryMaxHl]
    by_cases h : annualVol ≤ 200000
    · have h0 : max (0 : Rat) (annualVol - 200000) = 0 := by grind
      have h1 : ratNonneg (annualVol - 200000) = 0 := by unfold ratNonneg ratMax; grind
      rw [h1]
      conv =>
        rhs; change (if (max (0 : Rat) (annualVol - 200000) == 0) = true then Verdict.value 0 else _)
        rw [h0]
      simp only [beq_self_eq_true, ↓reduceIte]; congr 1; grind
    · have h0 : max (0 : Rat) (annualVol - 200000) = annualVol - 200000 := by grind
      have hne : (max (0 : Rat) (annualVol - 200000) == 0) = false := by rw [h0]; apply beq_false_of_ne; grind
      have h1 : ratNonneg (annualVol - 200000) = annualVol - 200000 := by unfold ratNonneg ratMax; grind
      rw [h1]
      conv =>
        rhs; change (if (max (0 : Rat) (annualVol - 200000) == 0) = true then Verdict.value 0 else _)
        rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      conv =>
        rhs; whnf
        arg 1; change (if excessPlato < 0 then Verdict.blocked (.conflict 3494 3494) else Verdict.value excessPlato)
        rw [qty_nonneg 3494 excessPlato hp]
      conv => rhs; whnf
      change Verdict.value (excessPlato * ((583 : Rat) / 100) * (annualVol - 200000)) =
             Verdict.value (max 0 (annualVol - 200000) * excessPlato * 5.83)
      rw [h0, h583]; congr 1; grind
  · conv =>
      rhs; whnf
      arg 1; change (if annualVol < 0 then Verdict.blocked (.conflict 3494 3494) else Verdict.value annualVol)
      rw [qty_nonneg 3494 annualVol hv]
    unfold evalSmallProducerExcessClawbackLei
    simp only [hyr, standardAlcoholRate, smallWineProducerMaxHl]
    by_cases h : annualVol ≤ 1000
    · have h0 : max (0 : Rat) (annualVol - 1000) = 0 := by grind
      have h1 : ratNonneg (annualVol - 1000) = 0 := by unfold ratNonneg ratMax; grind
      rw [h1]
      conv =>
        rhs; change (if (max (0 : Rat) (annualVol - 1000) == 0) = true then Verdict.value 0
                     else Verdict.value (max (0 : Rat) (annualVol - 1000) * 83.81))
        rw [h0]
      simp only [beq_self_eq_true, ↓reduceIte]; congr 1; grind
    · have h0 : max (0 : Rat) (annualVol - 1000) = annualVol - 1000 := by grind
      have hne : (max (0 : Rat) (annualVol - 1000) == 0) = false := by rw [h0]; apply beq_false_of_ne; grind
      have h1 : ratNonneg (annualVol - 1000) = annualVol - 1000 := by unfold ratNonneg ratMax; grind
      rw [h1]
      conv =>
        rhs; change (if (max (0 : Rat) (annualVol - 1000) == 0) = true then Verdict.value 0
                     else Verdict.value (max (0 : Rat) (annualVol - 1000) * 83.81))
        rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h0, h8381]; congr 1; grind
  · conv =>
      rhs; whnf
      arg 1; change (if annualVol < 0 then Verdict.blocked (.conflict 3494 3494) else Verdict.value annualVol)
      rw [qty_nonneg 3494 annualVol hv]
    unfold evalSmallProducerExcessClawbackLei
    simp only [hyr, standardAlcoholRate, smallFermentedProducerMaxHl]
    by_cases h : annualVol ≤ 15000
    · have h0 : max (0 : Rat) (annualVol - 15000) = 0 := by grind
      have h1 : ratNonneg (annualVol - 15000) = 0 := by unfold ratNonneg ratMax; grind
      rw [h1]
      conv =>
        rhs; change (if (max (0 : Rat) (annualVol - 15000) == 0) = true then Verdict.value 0 else _)
        rw [h0]
      simp only [beq_self_eq_true, ↓reduceIte]; congr 1; grind
    · have h0 : max (0 : Rat) (annualVol - 15000) = annualVol - 15000 := by grind
      have hne : (max (0 : Rat) (annualVol - 15000) == 0) = false := by rw [h0]; apply beq_false_of_ne; grind
      have h1 : ratNonneg (annualVol - 15000) = annualVol - 15000 := by unfold ratNonneg ratMax; grind
      have hmem : (!([11, (83.81 : Rat), 701.83] : List Rat).contains ((70183 : Rat) / 100)) = false := by
        decide +kernel
      rw [h1]
      conv =>
        rhs; change (if (max (0 : Rat) (annualVol - 15000) == 0) = true then Verdict.value 0 else _)
        rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      conv =>
        rhs
        change (if (!([11, (83.81 : Rat), 701.83] : List Rat).contains ((70183 : Rat) / 100)) = true
                then Verdict.blocked (.conflict 3519 342)
                else Verdict.value (max 0 (annualVol - 15000) * ((70183 : Rat) / 100)))
        rw [hmem]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h0]; congr 1; grind
  · conv =>
      rhs; whnf
      arg 1; change (if annualVol < 0 then Verdict.blocked (.conflict 3494 3494) else Verdict.value annualVol)
      rw [qty_nonneg 3494 annualVol hv]
    unfold evalSmallProducerExcessClawbackLei
    simp only [hyr, standardAlcoholRate, smallDistilleryMaxHlPureAlcohol]
    by_cases h : annualVol ≤ 10
    · have h0 : max (0 : Rat) (annualVol - 10) = 0 := by grind
      have h1 : ratNonneg (annualVol - 10) = 0 := by unfold ratNonneg ratMax; grind
      rw [h1]
      conv =>
        rhs; change (if (max (0 : Rat) (annualVol - 10) == 0) = true then Verdict.value 0
                     else Verdict.value (max (0 : Rat) (annualVol - 10) * 5848.49))
        rw [h0]
      simp only [beq_self_eq_true, ↓reduceIte]; congr 1; grind
    · have h0 : max (0 : Rat) (annualVol - 10) = annualVol - 10 := by grind
      have hne : (max (0 : Rat) (annualVol - 10) == 0) = false := by rw [h0]; apply beq_false_of_ne; grind
      have h1 : ratNonneg (annualVol - 10) = annualVol - 10 := by unfold ratNonneg ratMax; grind
      rw [h1]
      conv =>
        rhs; change (if (max (0 : Rat) (annualVol - 10) == 0) = true then Verdict.value 0
                     else Verdict.value (max (0 : Rat) (annualVol - 10) * 5848.49))
        rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h0, h5848]; congr 1; grind

/-- E5: Universal equivalence on **standard `≤ 80 mm` cigarettes** (`Art. 343(2),(4)(d),(5),(6)`):
    For EVERY `d : Date26`, `packs : Nat`, `rollsPerPack > 0`, and `pricePerPack > 0`, using the 2026
    statutory MF specific rates (`576.360` Jan–Mar / `584.025` Apr–Dec, `OMF 377/2026`), SpecA's
    `evalCigaretteExciseLei` (with `100%` Annex 1 floor `703.47` / `718.97` + `10%` ad valorem) equals
    SpecB's `(cigarettes d p).due` IDENTICALLY! -/
theorem equiv_cigarettes_80mm_floor_and_10pct_advalorem_universal
    (d : Date26) (packs rollsPerPack : Nat) (pricePerPack : Rat)
    (hrolls : 0 < rollsPerPack) (hprice : 0 < pricePerPack) :
    let spec2026 : Rat := if d.month < 4 then (576360 : Rat) / 1000 else (584025 : Rat) / 1000
    let thousands : Rat := ((packs * rollsPerPack : Nat) : Rat) / 1000
    let rspPer1000 : Rat := pricePerPack * 1000 / (rollsPerPack : Rat)
    let fA : CigaretteFacts := ⟨thousands, 80, some spec2026, some rspPer1000, false, false, false⟩
    let pB : Pack := ⟨packs, rollsPerPack, 80, some pricePerPack⟩
    ∃ ct : CigaretteTax,
      cigarettes d pB = .value ct ∧
      evalCigaretteExciseLei d.serial .exitFromSuspension fA = .value ct.due := by
  intro spec2026 thousands rspPer1000 fA pB
  have hge := date26_ge_jan1 d
  have hapr := april1ScheduleYear_date26 d
  have hAdVal : cigaretteAdValoremRate d.serial = (10 : Rat) / 100 := by
    have h23 : ymd 2023 4 1 ≤ ymd 2026 1 1 := by decide +kernel
    have h24 : ymd 2024 4 1 ≤ ymd 2026 1 1 := by decide +kernel
    have h25 : ymd 2025 4 1 ≤ ymd 2026 1 1 := by decide +kernel
    unfold cigaretteAdValoremRate
    have hn1 : ¬ (d.serial < ymd 2023 4 1) := Int.not_lt.mpr (Int.le_trans h23 hge)
    have hn2 : ¬ (d.serial < ymd 2024 4 1) := Int.not_lt.mpr (Int.le_trans h24 hge)
    have hn3 : ¬ (d.serial < ymd 2025 4 1) := Int.not_lt.mpr (Int.le_trans h25 hge)
    simp [hn1, hn2, hn3]
  have hRollsNe : (rollsPerPack == 0) = false := beq_false_of_ne (Nat.ne_of_gt hrolls)
  have hRollsRatPos : (0 : Rat) < (rollsPerPack : Rat) := Rat.natCast_lt_natCast.mpr hrolls
  have hRollsRatNe : (rollsPerPack : Rat) ≠ 0 := by grind
  have hPriceNotLe : ¬ (pricePerPack ≤ 0) := Rat.not_le.mpr hprice
  have hEqv80 : equivalentsPerRoll 80 = .value 1 := by decide +kernel
  have hMult80 : cigaretteLengthMultiplier 80 = 1 := by decide +kernel
  have hThNonneg : (0 : Rat) ≤ thousands := by
    change (0 : Rat) ≤ ((packs * rollsPerPack : Nat) : Rat) / 1000
    have h0 : (0 : Rat) ≤ ((packs * rollsPerPack : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have h1000 : (0 : Rat) ≤ (1000 : Rat)⁻¹ := by decide +kernel
    rw [Rat.div_def]; exact Rat.mul_nonneg h0 h1000
  let fl : Rat := if d.month < 4 then (70347 : Rat) / 100 else (71897 : Rat) / 100
  let ct : CigaretteTax :=
    ⟨thousands * spec2026,
     (packs : Rat) * pricePerPack / 10,
     thousands * fl,
     max (thousands * fl) (thousands * spec2026 + (packs : Rat) * pricePerPack / 10)⟩
  have hB : cigarettes d pB = .value ct := by
    unfold cigarettes
    simp only [pB, hRollsNe, Bool.false_eq_true, ↓reduceIte, hEqv80]
    change (if pricePerPack ≤ 0 then Verdict.blocked (.conflict 3438 3439)
            else Verdict.value
              ⟨(((packs * rollsPerPack * 1 : Nat) : Rat) / 1000) * (if d.month < 4 then 576.360 else 584.025),
               (packs : Rat) * pricePerPack / 10,
               (((packs * rollsPerPack * 1 : Nat) : Rat) / 1000) * (if d.month < 4 then 703.47 else 718.97),
               max ((((packs * rollsPerPack * 1 : Nat) : Rat) / 1000) * (if d.month < 4 then 703.47 else 718.97))
                   ((((packs * rollsPerPack * 1 : Nat) : Rat) / 1000) * (if d.month < 4 then 576.360 else 584.025) +
                    (packs : Rat) * pricePerPack / 10)⟩) = .value ct
    simp only [hPriceNotLe, ↓reduceIte, Nat.mul_one]
    have hspec : (if d.month < 4 then (576.360 : Rat) else 584.025) = spec2026 := by
      by_cases hm : d.month < 4 <;> simp [hm, spec2026] <;> decide +kernel
    have hmin : (if d.month < 4 then (703.47 : Rat) else 718.97) = fl := by
      by_cases hm : d.month < 4 <;> simp [hm, fl] <;> decide +kernel
    congr 1
    simp only [ct, thousands]
    rw [hspec, hmin]
  refine ⟨ct, hB, ?_⟩
  have hFloor : cigaretteTotalExciseFloorPer1000 d.serial = fl := by
    unfold cigaretteTotalExciseFloorPer1000
    rw [hapr]
    by_cases hlt : d.month < 4 <;> simp [hlt, fl]
  have hAdValTerm : thousands * (((10 : Rat) / 100) * rspPer1000) = (packs : Rat) * pricePerPack / 10 := by
    change (((packs * rollsPerPack : Nat) : Rat) / 1000) *
      (((10 : Rat) / 100) * (pricePerPack * 1000 / (rollsPerPack : Rat))) =
      (packs : Rat) * pricePerPack / 10
    have hcast : ((packs * rollsPerPack : Nat) : Rat) = (packs : Rat) * (rollsPerPack : Rat) :=
      Rat.natCast_mul packs rollsPerPack
    rw [hcast]
    have hdiv : ((packs : Rat) * (rollsPerPack : Rat) / 1000) *
        (((10 : Rat) / 100) * (pricePerPack * 1000 / (rollsPerPack : Rat))) =
        ((packs : Rat) * pricePerPack / 10) * ((rollsPerPack : Rat) * (rollsPerPack : Rat)⁻¹) := by
      rw [Rat.div_def (pricePerPack * 1000) (rollsPerPack : Rat)]
      grind
    rw [hdiv, Rat.mul_inv_cancel (rollsPerPack : Rat) hRollsRatNe, Rat.mul_one]
  unfold evalCigaretteExciseLei cigaretteExcisePer1000Core
  simp only [fA, isReleaseForConsumption, Bool.not_true, Bool.false_or, Bool.false_eq_true,
             ↓reduceIte, hMult80, taxableReleasedQty, ratNonneg_of_nonneg hThNonneg,
             hAdVal, hFloor]
  congr 1
  have h1 : thousands * ((1 : Nat) : Rat) = thousands := Rat.mul_one thousands
  rw [h1]
  have hDist : thousands * ratMax (spec2026 + (10 : Rat) / 100 * rspPer1000) fl =
               max (thousands * fl) (thousands * spec2026 + thousands * ((10 : Rat) / 100 * rspPer1000)) := by
    unfold ratMax
    have hlin : thousands * (spec2026 + (10 : Rat) / 100 * rspPer1000) =
                thousands * spec2026 + thousands * ((10 : Rat) / 100 * rspPer1000) := Rat.mul_add ..
    by_cases hle : spec2026 + (10 : Rat) / 100 * rspPer1000 ≤ fl
    · have hleT : thousands * (spec2026 + (10 : Rat) / 100 * rspPer1000) ≤ thousands * fl := by
        have hd : 0 ≤ fl - (spec2026 + (10 : Rat) / 100 * rspPer1000) := by grind
        have hp := Rat.mul_nonneg hThNonneg hd
        grind
      simp only [hle, ↓reduceIte]
      rw [← hlin]
      grind
    · have hgtT : thousands * fl ≤ thousands * (spec2026 + (10 : Rat) / 100 * rspPer1000) := by
        have hd : 0 ≤ (spec2026 + (10 : Rat) / 100 * rspPer1000) - fl := by grind
        have hp := Rat.mul_nonneg hThNonneg hd
        grind
      simp only [hle, ↓reduceIte]
      rw [← hlin]
      grind
  rw [hDist, hAdValTerm]

/-- E6: Universal equivalence on **`Art. 354(7)` cigarette length multiplier**:
    For EVERY positive integer roll length `mm : Nat` (`0 < mm`), SpecA's `cigaretteLengthMultiplier mm`
    equals SpecB's `equivalentsPerRoll (mm : Rat)`! -/
theorem equiv_cigarette_length_multiplier_universal (mm : Nat) (hmm : 0 < mm) :
    equivalentsPerRoll (mm : Rat) = .value (cigaretteLengthMultiplier mm) := by
  have hPos : ¬ ((mm : Rat) ≤ 0) := Rat.not_le.mpr (Rat.natCast_lt_natCast.mpr hmm)
  unfold equivalentsPerRoll cigaretteLengthMultiplier
  simp only [hPos, ↓reduceIte]
  congr 1
  by_cases h80 : mm ≤ 80
  · simp only [h80, ↓reduceIte]
    have hle0 : ((mm : Rat) - 80) / 30 ≤ 0 := by
      have h1 : (mm : Rat) ≤ 80 := Rat.natCast_le_natCast.mpr h80
      have h30 : (0 : Rat) ≤ ((30 : Rat)⁻¹) := by decide +kernel
      rw [Rat.div_def]
      have hneg := Rat.mul_nonneg (by grind : 0 ≤ -(mm - 80 : Rat)) h30
      grind
    have hmax0 : max (0 : Rat) (((mm : Rat) - 80) / 30) = 0 := by grind
    rw [hmax0]
    decide +kernel
  · simp only [h80, ↓reduceIte]
    have hgt : 80 < mm := Nat.lt_of_not_le h80
    let diff : Nat := mm - 80
    have hcast_diff : ((mm : Rat) - 80) = (diff : Rat) := by
      have hm_eq : mm = diff + 80 := by omega
      have h1 : (mm : Rat) = (diff : Rat) + 80 := by
        rw [hm_eq]; exact Rat.natCast_add diff 80
      grind
    have hfrac_pos : (0 : Rat) ≤ (diff : Rat) / 30 := by
      have hd0 : (0 : Rat) ≤ (diff : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
      have h30 : (0 : Rat) ≤ ((30 : Rat)⁻¹) := by decide +kernel
      rw [Rat.div_def]; exact Rat.mul_nonneg hd0 h30
    have hmax : max (0 : Rat) (((mm : Rat) - 80) / 30) = (diff : Rat) / 30 := by
      rw [hcast_diff]; grind
    rw [hmax]
    let q : Nat := (diff + 29) / 30
    have h30_cast : ((30 : Nat) : Rat) = (30 : Rat) := by decide +kernel
    have hceil_eq : ((diff : Rat) / 30).ceil = (q : Int) := by
      have hlo : (((q : Int) - 1 : Int) : Rat) < (diff : Rat) / 30 := by
        have hnat : 30 * (q - 1) < diff := by omega
        have hqint : (((q : Int) - 1 : Int) : Rat) = ((q - 1 : Nat) : Rat) := by
          have : (q : Int) - 1 = ((q - 1 : Nat) : Int) := by omega
          rw [this]; rfl
        rw [hqint]
        have hrat : ((30 * (q - 1) : Nat) : Rat) < (diff : Rat) := Rat.natCast_lt_natCast.mpr hnat
        rw [Rat.natCast_mul, h30_cast] at hrat
        have h30 : (0 : Rat) < (30 : Rat)⁻¹ := by decide +kernel
        have hmul := Rat.mul_lt_mul_of_pos_right hrat h30
        rw [Rat.div_def]
        have hcancel : (30 : Rat) * ((q - 1 : Nat) : Rat) * (30 : Rat)⁻¹ = ((q - 1 : Nat) : Rat) := by
          rw [Rat.mul_comm (30 : Rat), Rat.mul_assoc, Rat.mul_inv_cancel 30 (by decide +kernel), Rat.mul_one]
        rwa [hcancel] at hmul
      have hhi : (diff : Rat) / 30 ≤ ((q : Int) : Rat) := by
        have hnat : diff ≤ 30 * q := by omega
        have hrat : (diff : Rat) ≤ ((30 * q : Nat) : Rat) := Rat.natCast_le_natCast.mpr hnat
        rw [Rat.natCast_mul, h30_cast] at hrat
        have h30 : (0 : Rat) ≤ (30 : Rat)⁻¹ := by decide +kernel
        have hdiff_nn : 0 ≤ (30 : Rat) * (q : Rat) - (diff : Rat) := by grind
        have hmul := Rat.mul_nonneg hdiff_nn h30
        have hcancel : (30 : Rat) * (q : Rat) * (30 : Rat)⁻¹ = (q : Rat) := by
          rw [Rat.mul_comm (30 : Rat), Rat.mul_assoc, Rat.mul_inv_cancel 30 (by decide +kernel), Rat.mul_one]
        have hcastq : ((q : Int) : Rat) = (q : Rat) := rfl
        rw [hcastq, Rat.div_def]
        grind
      exact ceil_eq_of_bounds hlo hhi
    rw [hceil_eq]
    omega

/-- E7: Universal equivalence on **other manufactured tobacco** (`Art. 354(1)(b)-(c)`, Annex 1 pct. 7–9):
    For EVERY `d : Date26`, `pieces : Nat`, `kg ≥ 0`, both specs compute `620` (Jan–Mar 2026) and
    `634` (Apr–Dec 2026) identically for cigars/cigarillos, fine-cut rolling tobacco, and other smoking tobacco! -/
theorem equiv_other_tobacco_2026_universal (d : Date26) (pieces : Nat) (kg : Rat) (hkg : 0 ≤ kg) :
    evalOtherTobaccoExciseLei d.serial .exitFromSuspension .cigarsAndCigarillos ((pieces : Rat) / 1000) =
      otherTobaccoDuty d (.cigars pieces) ∧
    evalOtherTobaccoExciseLei d.serial .exitFromSuspension .fineCutRollingTobacco kg =
      otherTobaccoDuty d (.fineCut kg) ∧
    evalOtherTobaccoExciseLei d.serial .exitFromSuspension .otherSmokingTobacco kg =
      otherTobaccoDuty d (.otherSmoking kg) := by
  have hapr := april1ScheduleYear_date26 d
  have hpcs_nn : (0 : Rat) ≤ (pieces : Rat) / 1000 := by
    have h0 : (0 : Rat) ≤ (pieces : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have h1000 : (0 : Rat) ≤ (1000 : Rat)⁻¹ := by decide +kernel
    rw [Rat.div_def]; exact Rat.mul_nonneg h0 h1000
  have hrate : ∀ k, otherTobaccoRate d.serial k = if d.month < 4 then 620 else 634 := by
    intro k; unfold otherTobaccoRate; rw [hapr]
    by_cases hlt : d.month < 4 <;> simp [hlt]
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalOtherTobaccoExciseLei, isReleaseForConsumption, taxableReleasedQty,
               ratNonneg_of_nonneg hpcs_nn, hrate, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl
  · conv =>
      rhs; whnf; arg 1; change (if kg < 0 then Verdict.blocked (.conflict 354 354) else Verdict.value kg)
      rw [qty_nonneg 354 kg hkg]
    conv => rhs; whnf
    simp only [evalOtherTobaccoExciseLei, isReleaseForConsumption, taxableReleasedQty,
               ratNonneg_of_nonneg hkg, hrate, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · conv =>
      rhs; whnf; arg 1; change (if kg < 0 then Verdict.blocked (.conflict 354 354) else Verdict.value kg)
      rw [qty_nonneg 354 kg hkg]
    conv => rhs; whnf
    simp only [evalOtherTobaccoExciseLei, isReleaseForConsumption, taxableReleasedQty,
               ratNonneg_of_nonneg hkg, hrate, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

/-- E8: Universal equivalence on **petrol, ordinary diesel, and household LPG cylinders `≤ 12.5 kg`**
    (Annex 1 pct. 10–12, 14.3, `Legea 141/2025 Art. V(1)`):
    For EVERY `d : Date26` and `qty ≥ 0`, SpecA (`evalEnergyExciseLei`) and SpecB (`energyDuty`)
    agree identically on leaded petrol, unleaded petrol, ordinary diesel (`.otherDiesel`), and household LPG `≤ 12.5 kg`! -/
theorem equiv_petrol_ordinary_diesel_household_lpg_2026_universal
    (d : Date26) (qty : Rat) (hq : 0 ≤ qty) :
    evalEnergyExciseLei d.serial .exitFromSuspension .leadedPetrolPerTonne qty true .none .none false =
      energyDuty d .leaded .tonne qty none .otherDiesel ∧
    evalEnergyExciseLei d.serial .exitFromSuspension .leadedPetrolPer1000L qty true .none .none false =
      energyDuty d .leaded .thousandLitres15C qty none .otherDiesel ∧
    evalEnergyExciseLei d.serial .exitFromSuspension .unleadedPetrolPerTonne qty true .none .none false =
      energyDuty d .unleaded .tonne qty none .otherDiesel ∧
    evalEnergyExciseLei d.serial .exitFromSuspension .unleadedPetrolPer1000L qty true .none .none false =
      energyDuty d .unleaded .thousandLitres15C qty none .otherDiesel ∧
    evalEnergyExciseLei d.serial .exitFromSuspension .dieselPerTonne qty true .none .none false =
      energyDuty d .diesel .tonne qty none .otherDiesel ∧
    evalEnergyExciseLei d.serial .exitFromSuspension .dieselPer1000L qty true .none .none false =
      energyDuty d .diesel .thousandLitres15C qty none .otherDiesel ∧
    evalEnergyExciseLei d.serial .exitFromSuspension (.lpgHouseholdCylinder ((125 : Rat) / 10)) qty true .none .none false =
      energyDuty d .lpgHouseholdCylinder .tonne qty none .otherDiesel := by
  have hyr := alcoholEnergyScheduleYear_date26 d
  have h3598 : (3598.98 : Rat) = (359898 : Rat) / 100 := by decide +kernel
  have h3973 : (3973.79 : Rat) = (397379 : Rat) / 100 := by decide +kernel
  have h3059 : (3059.80 : Rat) = (305980 : Rat) / 100 := by decide +kernel
  have h3318 : (3318.74 : Rat) = (331874 : Rat) / 100 := by decide +kernel
  have h2804 : (2804.29 : Rat) = (280429 : Rat) / 100 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv =>
      rhs; whnf; arg 1; change (if qty < 0 then Verdict.blocked (.conflict 3431 3431) else Verdict.value qty)
      rw [qty_nonneg 3431 qty hq]
    conv => rhs; whnf
    simp only [evalEnergyExciseLei, energyUnitRate, isReleaseForConsumption, isEnergyOutOfScopeArt394,
               isEnergyExemptArt399, requires15CVolumeMeasurement, taxableReleasedQty,
               ratNonneg_of_nonneg hq, hyr, Bool.not_true, Bool.false_or, Bool.and_false,
               Bool.false_eq_true, ↓reduceIte]
  · conv =>
      rhs; whnf; arg 1; change (if qty < 0 then Verdict.blocked (.conflict 3431 3431) else Verdict.value qty)
      rw [qty_nonneg 3431 qty hq]
    conv => rhs; whnf
    simp only [evalEnergyExciseLei, energyUnitRate, isReleaseForConsumption, isEnergyOutOfScopeArt394,
               isEnergyExemptArt399, requires15CVolumeMeasurement, taxableReleasedQty,
               ratNonneg_of_nonneg hq, hyr, Bool.not_true, Bool.false_or, Bool.and_false,
               Bool.false_eq_true, ↓reduceIte]
    congr 1; rw [h3598]
  · conv =>
      rhs; whnf; arg 1; change (if qty < 0 then Verdict.blocked (.conflict 3431 3431) else Verdict.value qty)
      rw [qty_nonneg 3431 qty hq]
    conv => rhs; whnf
    simp only [evalEnergyExciseLei, energyUnitRate, isReleaseForConsumption, isEnergyOutOfScopeArt394,
               isEnergyExemptArt399, requires15CVolumeMeasurement, taxableReleasedQty,
               ratNonneg_of_nonneg hq, hyr, Bool.not_true, Bool.false_or, Bool.and_false,
               Bool.false_eq_true, ↓reduceIte]
    congr 1; rw [h3973]
  · conv =>
      rhs; whnf; arg 1; change (if qty < 0 then Verdict.blocked (.conflict 3431 3431) else Verdict.value qty)
      rw [qty_nonneg 3431 qty hq]
    conv => rhs; whnf
    simp only [evalEnergyExciseLei, energyUnitRate, isReleaseForConsumption, isEnergyOutOfScopeArt394,
               isEnergyExemptArt399, requires15CVolumeMeasurement, taxableReleasedQty,
               ratNonneg_of_nonneg hq, hyr, Bool.not_true, Bool.false_or, Bool.and_false,
               Bool.false_eq_true, ↓reduceIte]
    congr 1; rw [h3059]
  · conv =>
      rhs; whnf; arg 1; change (if qty < 0 then Verdict.blocked (.conflict 3431 3431) else Verdict.value qty)
      rw [qty_nonneg 3431 qty hq]
    conv => rhs; whnf
    simp only [evalEnergyExciseLei, energyUnitRate, dieselTonneRate, isReleaseForConsumption,
               isEnergyOutOfScopeArt394, isEnergyExemptArt399, requires15CVolumeMeasurement,
               taxableReleasedQty, ratNonneg_of_nonneg hq, hyr, Bool.not_true, Bool.false_or,
               Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hwin : (decide (d.serial < ymd 2026 4 7) || (decide (ymd 2026 7 1 ≤ d.serial) && decide (d.serial < ymd 2026 8 16))) = true
    · conv =>
        rhs; arg 1
        change (if (decide (d.serial < ymd 2026 4 7) || (decide (ymd 2026 7 1 ≤ d.serial) && decide (d.serial < ymd 2026 8 16))) = true
                then Verdict.value (3318.74 : Rat) else Verdict.value (3318.74 : Rat))
        rw [hwin]
      conv => rhs; whnf
      congr 1; rw [h3318]
    · conv =>
        rhs; arg 1
        change (if (decide (d.serial < ymd 2026 4 7) || (decide (ymd 2026 7 1 ≤ d.serial) && decide (d.serial < ymd 2026 8 16))) = true
                then Verdict.value (3318.74 : Rat) else Verdict.value (3318.74 : Rat))
        simp [hwin]
      conv => rhs; whnf
      congr 1; rw [h3318]
  · conv =>
      rhs; whnf; arg 1; change (if qty < 0 then Verdict.blocked (.conflict 3431 3431) else Verdict.value qty)
      rw [qty_nonneg 3431 qty hq]
    conv => rhs; whnf
    simp only [evalEnergyExciseLei, energyUnitRate, isReleaseForConsumption, isEnergyOutOfScopeArt394,
               isEnergyExemptArt399, requires15CVolumeMeasurement, taxableReleasedQty,
               ratNonneg_of_nonneg hq, hyr, Bool.not_true, Bool.false_or, Bool.and_false,
               Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hwin : (decide (d.serial < ymd 2026 4 7) || (decide (ymd 2026 7 1 ≤ d.serial) && decide (d.serial < ymd 2026 8 16))) = true
    · conv =>
        rhs; arg 1
        change (if (decide (d.serial < ymd 2026 4 7) || (decide (ymd 2026 7 1 ≤ d.serial) && decide (d.serial < ymd 2026 8 16))) = true
                then Verdict.value (2804.29 : Rat) else Verdict.value (2804.29 : Rat))
        rw [hwin]
      conv => rhs; whnf
      congr 1; rw [h2804]
    · conv =>
        rhs; arg 1
        change (if (decide (d.serial < ymd 2026 4 7) || (decide (ymd 2026 7 1 ≤ d.serial) && decide (d.serial < ymd 2026 8 16))) = true
                then Verdict.value (2804.29 : Rat) else Verdict.value (2804.29 : Rat))
        simp [hwin]
      conv => rhs; whnf
      congr 1; rw [h2804]
  · conv =>
      rhs; whnf; arg 1; change (if qty < 0 then Verdict.blocked (.conflict 3431 3431) else Verdict.value qty)
      rw [qty_nonneg 3431 qty hq]
    conv => rhs; whnf
    simp only [evalEnergyExciseLei, energyUnitRate, isReleaseForConsumption, isEnergyOutOfScopeArt394,
               isEnergyExemptArt399, requires15CVolumeMeasurement, taxableReleasedQty,
               ratNonneg_of_nonneg hq, hyr, Bool.not_true, Bool.false_or, Bool.and_false,
               Bool.false_eq_true, Rat.le_refl, ↓reduceIte]

/-- E9: Universal structural equivalence on **commercial vs non-commercial energy/electricity ordering**:
    Both SpecA (on Annex 1 base rates) and SpecB (on 2026 CPI-indexed rates) satisfy strict commercial
    dominance for heating natural gas, coal/coke, and electricity! -/
theorem equiv_energy_commercial_strictly_below_noncommercial (d : Date26) :
    energyUnitRate d.serial .naturalGasHeatingCommercialPerGJ false <
      energyUnitRate d.serial .naturalGasHeatingNonCommercialPerGJ false ∧
    energyUnitRate d.serial .coalCokeCommercialPerGJ false <
      energyUnitRate d.serial .coalCokeNonCommercialPerGJ false ∧
    energyUnitRate d.serial .electricityCommercialPerMWh false <
      energyUnitRate d.serial .electricityNonCommercialPerMWh false ∧
    energyDuty d .naturalGasBusinessHeat .gj 1 (some ins2026) = .value ((131 : Rat) / 100) ∧
    energyDuty d .naturalGasOtherHeat .gj 1 (some ins2026) = .value ((246 : Rat) / 100) ∧
    energyDuty d .coalBusiness .gj 1 (some ins2026) = .value ((115 : Rat) / 100) ∧
    energyDuty d .coalOther .gj 1 (some ins2026) = .value ((230 : Rat) / 100) ∧
    energyDuty d .powerBusiness .mwh 1 (some ins2026) = .value ((384 : Rat) / 100) ∧
    energyDuty d .powerOther .mwh 1 (some ins2026) = .value ((768 : Rat) / 100) := by
  have hyr := alcoholEnergyScheduleYear_date26 d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [energyUnitRate, hyr]; decide +kernel
  · simp only [energyUnitRate, hyr]; decide +kernel
  · simp only [energyUnitRate, hyr]; decide +kernel
  · unfold energyDuty annexEnergy; dsimp only; decide +kernel
  · unfold energyDuty annexEnergy; dsimp only; decide +kernel
  · unfold energyDuty annexEnergy; dsimp only; decide +kernel
  · unfold energyDuty annexEnergy; dsimp only; decide +kernel
  · unfold energyDuty annexEnergy; dsimp only; decide +kernel
  · unfold energyDuty annexEnergy; dsimp only; decide +kernel

/-- E10: Universal equivalence on **`Art. 439(2)(d)–(e)` sugar-sweetened beverages (`< 5 g / 5–8 g / > 8 g`)
    AND exact `1.5×` upper-to-lower bracket ratio**:
    For EVERY `d : Date26`, `hl ≥ 0`, `sugar ≥ 0`, and `hasAdded : Bool`, SpecA (`evalNonHarmonizedExciseLei`)
    and SpecB (`nonHarmDuty`) agree IDENTICALLY on every sugar concentration and date! -/
theorem equiv_sugar_drink_brackets_and_1_5x_ratio_universal
    (d : Date26) (hl sugar : Rat) (hasAdded : Bool) (hhl : 0 ≤ hl) (hs : 0 ≤ sugar) :
    evalNonHarmonizedExciseLei d.serial .domesticProductionSaleInRO
      (.sugarBeverage hasAdded sugar false) hl 0 =
      nonHarmDuty d (.softDrink hl sugar (some hasAdded)) 0 ∧
    (nonHarmDuty d (.softDrink 1 9 (some true)) 0 =
      .value (if d.month < 4 then 66 else (726 : Rat) / 10) ∧
     nonHarmDuty d (.softDrink 1 6 (some true)) 0 =
      .value (if d.month < 4 then 44 else (484 : Rat) / 10) ∧
     (if d.month < 4 then (66 : Rat) else (726 : Rat) / 10) =
      (if d.month < 4 then (44 : Rat) else (484 : Rat) / 10) * ((3 : Rat) / 2)) := by
  have hapr := april1ScheduleYear_date26 d
  have h484 : (48.4 : Rat) = (484 : Rat) / 10 := by decide +kernel
  have h726 : (72.6 : Rat) = (726 : Rat) / 10 := by decide +kernel
  constructor
  · conv =>
      rhs; whnf; arg 1
      change (if hl < 0 then Verdict.blocked (.conflict 439 439) else Verdict.value hl)
      rw [qty_nonneg 439 hl hhl]
    conv =>
      rhs; whnf; arg 1
      change (if sugar < 0 then Verdict.blocked (.conflict 439 439) else Verdict.value sugar)
      rw [qty_nonneg 439 sugar hs]
    unfold evalNonHarmonizedExciseLei nonHarmonizedUnitRate classifySugarDrinkBracket
    simp only [hapr, ratNonneg_of_nonneg hhl, Bool.or_false, rat_sub_zero]
    cases hasAdded
    · have hcond : (decide (sugar < 5) || (some false == some false)) = true := by simp
      conv =>
        rhs
        change (if (decide (sugar < 5) || (some false == some false)) = true then Verdict.value 0 else _)
        rw [hcond]
      simp only [Bool.not_false, ↓reduceIte, Rat.mul_zero,
                 ratNonneg_of_nonneg (Rat.le_refl : (0 : Rat) ≤ 0)]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt5 : sugar < 5
      · have hcond : (decide (sugar < 5) || (some true == some false)) = true := by simp [hlt5]
        conv =>
          rhs
          change (if (decide (sugar < 5) || (some true == some false)) = true then Verdict.value 0 else _)
          rw [hcond]
        simp only [hlt5, ↓reduceIte, Rat.mul_zero,
                   ratNonneg_of_nonneg (Rat.le_refl : (0 : Rat) ≤ 0)]
      · have hcond : (decide (sugar < 5) || (some true == some false)) = false := by
          have : (some true == some false) = false := by decide +kernel
          simp [hlt5, this]
        conv =>
          rhs
          change (if (decide (sugar < 5) || (some true == some false)) = true then Verdict.value 0
                  else Verdict.value (hl * (if sugar ≤ 8 then (if d.month ≥ 4 then 48.4 else 44)
                                            else (if d.month ≥ 4 then 72.6 else 66))))
          rw [hcond]
        simp only [hlt5, Bool.false_eq_true, ↓reduceIte]
        by_cases hle8 : sugar ≤ 8
        · simp only [hle8, ↓reduceIte]
          by_cases hm4 : d.month < 4
          · have hge4 : ¬ (d.month ≥ 4) := by omega
            have hnn : 0 ≤ hl * 44 := Rat.mul_nonneg hhl (by decide +kernel)
            simp only [hm4, hge4, ↓reduceIte, ratNonneg_of_nonneg hnn]
          · have hge4 : d.month ≥ 4 := by omega
            have hnn : 0 ≤ hl * ((484 : Rat) / 10) := Rat.mul_nonneg hhl (by decide +kernel)
            simp only [hm4, hge4, ↓reduceIte, ratNonneg_of_nonneg hnn]
            congr 1; rw [h484]
        · simp only [hle8, ↓reduceIte]
          by_cases hm4 : d.month < 4
          · have hge4 : ¬ (d.month ≥ 4) := by omega
            have hnn : 0 ≤ hl * 66 := Rat.mul_nonneg hhl (by decide +kernel)
            simp only [hm4, hge4, ↓reduceIte, ratNonneg_of_nonneg hnn]
          · have hge4 : d.month ≥ 4 := by omega
            have hnn : 0 ≤ hl * ((726 : Rat) / 10) := Rat.mul_nonneg hhl (by decide +kernel)
            simp only [hm4, hge4, ↓reduceIte, ratNonneg_of_nonneg hnn]
            congr 1; rw [h726]
  · by_cases hm4 : d.month < 4
    · have hge4 : ¬ (d.month ≥ 4) := by omega
      simp only [hm4, ↓reduceIte]
      refine ⟨?_, ?_, by decide +kernel⟩
      · unfold nonHarmDuty; simp only [hge4, ↓reduceIte]; decide +kernel
      · unfold nonHarmDuty; simp only [hge4, ↓reduceIte]; decide +kernel
    · have hge4 : d.month ≥ 4 := by omega
      simp only [hm4, ↓reduceIte]
      refine ⟨?_, ?_, by decide +kernel⟩
      · unfold nonHarmDuty; simp only [hge4, ↓reduceIte]; decide +kernel
      · unfold nonHarmDuty; simp only [hge4, ↓reduceIte]; decide +kernel

/-- E11: Universal equivalence on **Annex 2 non-harmonized products** (heated tobacco, e-liquids,
    tobacco substitutes, oral nicotine pouches, chewing/nasal tobacco, `Art. 439(2)(a)-(c),(f)-(g)`):
    For EVERY `d : Date26` and `qty ≥ 0`, SpecA and SpecB compute identical RON excise! -/
theorem equiv_non_harmonized_annex2_2026_universal (d : Date26) (qty : Rat) (hq : 0 ≤ qty) :
    evalNonHarmonizedExciseLei d.serial .domesticProductionSaleInRO .heatedTobaccoNC2404_11_00 qty 0 =
      nonHarmDuty d (.heatedTobacco qty) 0 ∧
    evalNonHarmonizedExciseLei d.serial .domesticProductionSaleInRO .nicotineOrNonNicotineLiquid qty 0 =
      nonHarmDuty d (.eLiquid qty) 0 ∧
    evalNonHarmonizedExciseLei d.serial .domesticProductionSaleInRO .tobaccoSubstituteInhalation qty 0 =
      nonHarmDuty d (.substitute qty) 0 ∧
    evalNonHarmonizedExciseLei d.serial .domesticProductionSaleInRO .oralNicotinePouchesNC2404_91_90 qty 0 =
      nonHarmDuty d (.oralPouches qty) 0 ∧
    evalNonHarmonizedExciseLei d.serial .domesticProductionSaleInRO .chewingOrNasalTobaccoNC2403_99_10_00 qty 0 =
      nonHarmDuty d (.chewingOrSnuff qty) 0 := by
  have hge := date26_ge_jan1 d
  have hapr := april1ScheduleYear_date26 d
  have hnot_pre : ¬ (d.serial < ymd 2025 12 15) := by
    have h15 : ymd 2025 12 15 ≤ ymd 2026 1 1 := by decide +kernel
    exact Int.not_lt.mpr (Int.le_trans h15 hge)
  have h1172 : (1172.45 : Rat) = (117245 : Rat) / 100 := by decide +kernel
  have h1198 : (1198.28 : Rat) = (119828 : Rat) / 100 := by decide +kernel
  have h109 : (1.09 : Rat) = (109 : Rat) / 100 := by decide +kernel
  have h131 : (1.31 : Rat) = (131 : Rat) / 100 := by decide +kernel
  have h1205 : (120.5 : Rat) = (1205 : Rat) / 10 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · conv =>
      rhs; whnf; arg 1
      change (if qty < 0 then Verdict.blocked (.conflict 439 439) else Verdict.value qty)
      rw [qty_nonneg 439 qty hq]
    unfold evalNonHarmonizedExciseLei nonHarmonizedUnitRate
    simp only [hapr, ratNonneg_of_nonneg hq, ratNonneg_of_nonneg (Rat.le_refl : (0 : Rat) ≤ 0), rat_sub_zero]
    by_cases hm4 : d.month < 4
    · have hge4 : ¬ (d.month ≥ 4) := by omega
      have hnn : 0 ≤ qty * ((117245 : Rat) / 100) := Rat.mul_nonneg hq (by decide +kernel)
      have h0gt : ¬ ((0 : Rat) > qty * 1172.45) := by rw [h1172]; exact Rat.not_lt.mpr hnn
      simp only [hm4, ↓reduceIte, ratNonneg_of_nonneg hnn]
      conv =>
        rhs
        change (if (0 : Rat) > qty * (if d.month ≥ 4 then 1198.28 else 1172.45)
                then Verdict.blocked (.disputed 4425)
                else Verdict.value (qty * (if d.month ≥ 4 then 1198.28 else 1172.45)))
      simp only [hge4, ↓reduceIte, h0gt]
      congr 1; rw [h1172]
    · have hge4 : d.month ≥ 4 := by omega
      have hnn : 0 ≤ qty * ((119828 : Rat) / 100) := Rat.mul_nonneg hq (by decide +kernel)
      have h0gt : ¬ ((0 : Rat) > qty * 1198.28) := by rw [h1198]; exact Rat.not_lt.mpr hnn
      simp only [hm4, ↓reduceIte, ratNonneg_of_nonneg hnn]
      conv =>
        rhs
        change (if (0 : Rat) > qty * (if d.month ≥ 4 then 1198.28 else 1172.45)
                then Verdict.blocked (.disputed 4425)
                else Verdict.value (qty * (if d.month ≥ 4 then 1198.28 else 1172.45)))
      simp only [hge4, ↓reduceIte, h0gt]
      congr 1; rw [h1198]
  · conv =>
      rhs; whnf; arg 1
      change (if qty < 0 then Verdict.blocked (.conflict 439 439) else Verdict.value qty)
      rw [qty_nonneg 439 qty hq]
    conv => rhs; whnf
    unfold evalNonHarmonizedExciseLei nonHarmonizedUnitRate
    simp only [hapr, ratNonneg_of_nonneg hq, rat_sub_zero]
    by_cases hm4 : d.month < 4
    · have hge4 : ¬ (d.month ≥ 4) := by omega
      have hnn : 0 ≤ qty * ((109 : Rat) / 100) := Rat.mul_nonneg hq (by decide +kernel)
      simp only [hm4, hge4, ↓reduceIte, ratNonneg_of_nonneg hnn]
      congr 1; rw [h109]
    · have hge4 : d.month ≥ 4 := by omega
      have hnn : 0 ≤ qty * ((131 : Rat) / 100) := Rat.mul_nonneg hq (by decide +kernel)
      simp only [hm4, hge4, ↓reduceIte, ratNonneg_of_nonneg hnn]
      congr 1; rw [h131]
  · conv =>
      rhs; whnf; arg 1
      change (if qty < 0 then Verdict.blocked (.conflict 439 439) else Verdict.value qty)
      rw [qty_nonneg 439 qty hq]
    conv => rhs; whnf
    unfold evalNonHarmonizedExciseLei nonHarmonizedUnitRate
    simp only [hapr, ratNonneg_of_nonneg hq, rat_sub_zero]
    by_cases hm4 : d.month < 4
    · have hge4 : ¬ (d.month ≥ 4) := by omega
      have hnn : 0 ≤ qty * ((117245 : Rat) / 100) := Rat.mul_nonneg hq (by decide +kernel)
      simp only [hm4, hge4, ↓reduceIte, ratNonneg_of_nonneg hnn]
      congr 1; rw [h1172]
    · have hge4 : d.month ≥ 4 := by omega
      have hnn : 0 ≤ qty * ((119828 : Rat) / 100) := Rat.mul_nonneg hq (by decide +kernel)
      simp only [hm4, hge4, ↓reduceIte, ratNonneg_of_nonneg hnn]
      congr 1; rw [h1198]
  · conv =>
      rhs; whnf; arg 1
      change (if qty < 0 then Verdict.blocked (.conflict 439 439) else Verdict.value qty)
      rw [qty_nonneg 439 qty hq]
    conv => rhs; whnf
    unfold evalNonHarmonizedExciseLei nonHarmonizedUnitRate
    simp only [hapr, ratNonneg_of_nonneg hq, rat_sub_zero]
    by_cases hm4 : d.month < 4
    · have hge4 : ¬ (d.month ≥ 4) := by omega
      have hnn : 0 ≤ qty * ((1205 : Rat) / 10) := Rat.mul_nonneg hq (by decide +kernel)
      simp only [hm4, hge4, ↓reduceIte, ratNonneg_of_nonneg hnn]
      congr 1; rw [h1205]
    · have hge4 : d.month ≥ 4 := by omega
      have hnn : 0 ≤ qty * 126 := Rat.mul_nonneg hq (by decide +kernel)
      simp only [hm4, hge4, ↓reduceIte, ratNonneg_of_nonneg hnn]
  · conv =>
      rhs; whnf; arg 1
      change (if qty < 0 then Verdict.blocked (.conflict 439 439) else Verdict.value qty)
      rw [qty_nonneg 439 qty hq]
    unfold evalNonHarmonizedExciseLei nonHarmonizedUnitRate
    simp only [hapr, hnot_pre, ↓reduceIte, ratNonneg_of_nonneg hq,
               ratNonneg_of_nonneg (Rat.le_refl : (0 : Rat) ≤ 0), rat_sub_zero]
    by_cases hm4 : d.month < 4
    · have hge4 : ¬ (d.month ≥ 4) := by omega
      have hnn : 0 ≤ qty * ((117245 : Rat) / 100) := Rat.mul_nonneg hq (by decide +kernel)
      have h0gt : ¬ ((0 : Rat) > qty * 1172.45) := by rw [h1172]; exact Rat.not_lt.mpr hnn
      simp only [hm4, ↓reduceIte, ratNonneg_of_nonneg hnn]
      conv =>
        rhs
        change (if (0 : Rat) > qty * (if d.month ≥ 4 then 1198.28 else 1172.45)
                then Verdict.blocked (.disputed 4425)
                else Verdict.value (qty * (if d.month ≥ 4 then 1198.28 else 1172.45)))
      simp only [hge4, ↓reduceIte, h0gt]
      congr 1; rw [h1172]
    · have hge4 : d.month ≥ 4 := by omega
      have hnn : 0 ≤ qty * ((119828 : Rat) / 100) := Rat.mul_nonneg hq (by decide +kernel)
      have h0gt : ¬ ((0 : Rat) > qty * 1198.28) := by rw [h1198]; exact Rat.not_lt.mpr hnn
      simp only [hm4, ↓reduceIte, ratNonneg_of_nonneg hnn]
      conv =>
        rhs
        change (if (0 : Rat) > qty * (if d.month ≥ 4 then 1198.28 else 1172.45)
                then Verdict.blocked (.disputed 4425)
                else Verdict.value (qty * (if d.month ≥ 4 then 1198.28 else 1172.45)))
      simp only [hge4, ↓reduceIte, h0gt]
      congr 1; rw [h1198]

/-- E12: Shared-domain equivalence on **`Art. 345(1),(2)(b)` and `Art. 447(1)–(2)` payment deadlines**:
    - For EVERY `d : Date26`, customs import payment deadline is identically `d.serial` in both specs!
    - On all 2026 ordinary months whose following-month 25th is a working day (Jan, Feb, Apr, May, Jul, Aug, Oct, Dec),
      SpecA (`nextMonthDay25`) and SpecB (`paymentTerm ... .ordinary`) return the EXACT same `Day`! -/
theorem equiv_art345_art447_payment_deadlines_shared (d : Date26) :
    (evalHarmonizedPaymentDeadline .importOutsideSuspension .beer 2026 d.month d.serial false false =
      .atCustomsImportDeclaration d.serial ∧
     evalNonHarmonizedPaymentDeadline .importReleaseFreeCirculation 2026 d.month d.serial =
      .atCustomsImportDeclaration d.serial ∧
     paymentTerm d .importCustomsEntry = .value (.byDay d.serial)) ∧
    (paymentTerm ⟨1, 15, by decide⟩ .ordinary = .value (.byDay (nextMonthDay25 2026 1)) ∧
     paymentTerm ⟨2, 15, by decide⟩ .ordinary = .value (.byDay (nextMonthDay25 2026 2)) ∧
     paymentTerm ⟨4, 15, by decide⟩ .ordinary = .value (.byDay (nextMonthDay25 2026 4)) ∧
     paymentTerm ⟨5, 15, by decide⟩ .ordinary = .value (.byDay (nextMonthDay25 2026 5)) ∧
     paymentTerm ⟨7, 15, by decide⟩ .ordinary = .value (.byDay (nextMonthDay25 2026 7)) ∧
     paymentTerm ⟨8, 15, by decide⟩ .ordinary = .value (.byDay (nextMonthDay25 2026 8)) ∧
     paymentTerm ⟨10, 15, by decide⟩ .ordinary = .value (.byDay (nextMonthDay25 2026 10)) ∧
     paymentTerm ⟨12, 15, by decide⟩ .ordinary = .value (.byDay (nextMonthDay25 2026 12))) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · simp [evalHarmonizedPaymentDeadline, isReleaseForConsumption]
    · rfl
    · rfl
  · decide +kernel

/-- E13: Universal equivalence on **`Art. 394(1)(2)(d)` electricity `> 50%` cost**, **`Art. 397(1)(g)` alcohol
    in foodstuffs**, **`Art. 340(11^1)` partial natural loss (no fraud)**, and **`Art. 342(4)` 2-decimal half-up rounding**! -/
theorem equiv_art394_art397_art340_11_and_art342_4_universal
    (power total litres loss allowance q : Rat)
    (hp : 0 ≤ power) (ht : 0 < total) (hpt : power ≤ total)
    (hl : 0 ≤ litres) (hloss : 0 ≤ loss) (hall : 0 ≤ allowance) (hq : 0 ≤ q) :
    relieved .electricity (.electricityCostShare power total (some true)) =
      .value (isEnergyOutOfScopeArt394 (.electricityOver50PctProductCost power total)) ∧
    relieved .alcohol (.alcoholInFood true litres (some true)) =
      .value (isAlcoholExemptArt397 (.chocolateFoodstuff litres)) ∧
    relieved .alcohol (.alcoholInFood false litres (some true)) =
      .value (isAlcoholExemptArt397 (.otherFoodstuff litres)) ∧
    taxableNaturalLoss loss allowance (some false) =
      .value (taxableReleasedQty (.partialNaturalLoss loss allowance false) loss) ∧
    roundArt342_4TwoDecimals q = halfUpCents q := by
  have hp_n : ¬ (power < 0) := Rat.not_lt.mpr hp
  have ht_n : ¬ (total ≤ 0) := Rat.not_le.mpr ht
  have hpt_n : ¬ (power > total) := Rat.not_lt.mpr hpt
  have h85 : (8.5 : Rat) = (85 : Rat) / 10 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold relieved isEnergyOutOfScopeArt394
    have hguard : (decide (power < 0) || decide (total ≤ 0) || decide (power > total)) = false := by
      simp [hp_n, ht_n, hpt_n]
    change (if (decide (power < 0) || decide (total ≤ 0) || decide (power > total)) = true then Verdict.blocked (.conflict 3941 3941)
            else if (Family.electricity != Family.electricity || decide (2 * power ≤ total)) = true then Verdict.value false
            else Verdict.value true) = _
    rw [hguard]
    simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_or, ht, decide_true, Bool.true_and]
    by_cases hgt : total < 2 * power
    · have hnot : ¬ (2 * power ≤ total) := Rat.not_le.mpr hgt
      simp [hgt, hnot]
    · have hle : 2 * power ≤ total := Rat.not_lt.mp hgt
      simp [hgt, hle]
  · conv =>
      lhs; whnf
      arg 1; change (if litres < 0 then Verdict.blocked (.conflict 3971 3971) else Verdict.value litres)
      rw [qty_nonneg 3971 litres hl]
    change (if (Family.alcohol != Family.alcohol || decide (litres > 8.5)) = true then Verdict.value false
            else Verdict.value true) = _
    unfold isAlcoholExemptArt397
    rw [h85]
    simp only [bne_self_eq_false, Bool.false_or]
    by_cases hle : litres ≤ (85 : Rat) / 10
    · have hngt : ¬ (litres > (85 : Rat) / 10) := Rat.not_lt.mpr hle
      simp [hle, hngt]
    · have hgt : litres > (85 : Rat) / 10 := Rat.not_le.mp hle
      simp [hle, hgt]
  · conv =>
      lhs; whnf
      arg 1; change (if litres < 0 then Verdict.blocked (.conflict 3971 3971) else Verdict.value litres)
      rw [qty_nonneg 3971 litres hl]
    change (if (Family.alcohol != Family.alcohol || decide (litres > 5)) = true then Verdict.value false
            else Verdict.value true) = _
    unfold isAlcoholExemptArt397
    simp only [bne_self_eq_false, Bool.false_or]
    by_cases hle : litres ≤ 5
    · have hngt : ¬ (litres > 5) := Rat.not_lt.mpr hle
      simp [hle, hngt]
    · have hgt : litres > 5 := Rat.not_le.mp hle
      simp [hle, hgt]
  · conv =>
      lhs; whnf
      arg 1; change (if loss < 0 then Verdict.blocked (.conflict 34011 34011) else Verdict.value loss)
      rw [qty_nonneg 34011 loss hloss]
    conv =>
      lhs; whnf
      arg 1; change (if allowance < 0 then Verdict.blocked (.conflict 34011 34011) else Verdict.value allowance)
      rw [qty_nonneg 34011 allowance hall]
    conv => lhs; whnf
    unfold taxableReleasedQty ratNonneg ratMax
    grind
  · unfold roundArt342_4TwoDecimals halfUpCents
    simp only [hq, ↓reduceIte]
    change (((let scaled := q * 100
              let d : Int := (scaled.den : Int)
              let intPart : Int := scaled.num / d
              let rem : Int := scaled.num % d
              if 2 * rem < d then intPart else intPart + 1) : Int) : Rat) / 100 =
           (((100 * q + 1 / 2).floor : Int) : Rat) / 100
    congr 1
    congr 1
    dsimp only
    let s : Rat := q * 100
    have hs_eq : 100 * q = s := Rat.mul_comm 100 q
    rw [hs_eq]
    have hd_pos : (0 : Int) < (s.den : Int) := by have := s.den_pos; omega
    let d : Int := (s.den : Int)
    let k : Int := s.num / d
    let r : Int := s.num % d
    have hdiv_mod : d * k + r = s.num := Int.mul_ediv_add_emod s.num d
    have hrem_nn : 0 ≤ r := Int.emod_nonneg s.num (by omega)
    have hrem_lt : r < d := Int.emod_lt_of_pos s.num hd_pos
    have hd_rat_pos : (0 : Rat) < (d : Rat) := Rat.intCast_lt_intCast.mpr hd_pos
    have hd_rat_ne : (d : Rat) ≠ 0 := by grind
    have hs_mul_d : s * (d : Rat) = (s.num : Rat) := by
      have hdiv : s = (s.num : Rat) / (d : Rat) := by
        have h1 := Rat.num_divInt_den s
        rw [Rat.divInt_eq_div] at h1
        exact h1.symm
      conv => lhs; arg 1; rw [hdiv]
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (d : Rat) hd_rat_ne, Rat.mul_one]
    have hs_decomp : s * (d : Rat) = (k : Rat) * (d : Rat) + (r : Rat) := by
      rw [hs_mul_d, ← hdiv_mod, Rat.intCast_add, Rat.intCast_mul, Rat.mul_comm (d : Rat) (k : Rat)]
    have hinv_pos : (0 : Rat) < (d : Rat)⁻¹ := Rat.inv_pos.mpr hd_rat_pos
    have hmul_cancel : ∀ x : Rat, x * (d : Rat) * (d : Rat)⁻¹ = x := by
      intro x; rw [Rat.mul_assoc, Rat.mul_inv_cancel (d : Rat) hd_rat_ne, Rat.mul_one]
    change (if 2 * r < d then k else k + 1) = (s + 1 / 2).floor
    by_cases hlt : 2 * r < d
    · simp only [hlt, ↓reduceIte]
      symm
      have hlo : (k : Rat) ≤ s + 1 / 2 := by
        have hr0 : (0 : Rat) ≤ (r : Rat) := Rat.intCast_le_intCast.mpr hrem_nn
        have h1 : (k : Rat) * (d : Rat) ≤ s * (d : Rat) := by grind
        have h2 := Rat.mul_nonneg (by grind : 0 ≤ (s - (k : Rat)) * (d : Rat)) (Rat.le_of_lt hinv_pos)
        rw [hmul_cancel] at h2
        grind
      have hhi : s + 1 / 2 < ((k + 1 : Int) : Rat) := by
        have h2r : (2 : Rat) * (r : Rat) < (d : Rat) := by
          have h1 : ((2 * r : Int) : Rat) < (d : Rat) := Rat.intCast_lt_intCast.mpr hlt
          rwa [Rat.intCast_mul] at h1
        have h1 : (s + 1 / 2) * (d : Rat) < ((k + 1 : Int) : Rat) * (d : Rat) := by
          rw [Rat.add_mul, hs_decomp, Rat.intCast_add]
          grind
        have h2 := Rat.mul_lt_mul_of_pos_right h1 hinv_pos
        rwa [hmul_cancel, hmul_cancel] at h2
      exact floor_eq_of_bounds hlo hhi
    · simp only [hlt, ↓reduceIte]
      symm
      have hge : d ≤ 2 * r := by omega
      have hlo : ((k + 1 : Int) : Rat) ≤ s + 1 / 2 := by
        have h2r : (d : Rat) ≤ (2 : Rat) * (r : Rat) := by
          have h1 : (d : Rat) ≤ ((2 * r : Int) : Rat) := Rat.intCast_le_intCast.mpr hge
          rwa [Rat.intCast_mul] at h1
        have h1 : ((k + 1 : Int) : Rat) * (d : Rat) ≤ (s + 1 / 2) * (d : Rat) := by
          rw [Rat.add_mul, hs_decomp, Rat.intCast_add]
          grind
        have h2 := Rat.mul_nonneg (by grind : 0 ≤ ((s + 1 / 2) - ((k + 1 : Int) : Rat)) * (d : Rat))
          (Rat.le_of_lt hinv_pos)
        rw [hmul_cancel] at h2
        grind
      have hhi : s + 1 / 2 < ((k + 1 + 1 : Int) : Rat) := by
        have hr_lt : (r : Rat) < (d : Rat) := Rat.intCast_lt_intCast.mpr hrem_lt
        have h1 : (s + 1 / 2) * (d : Rat) < ((k + 1 + 1 : Int) : Rat) * (d : Rat) := by
          rw [Rat.add_mul, hs_decomp, Rat.intCast_add, Rat.intCast_add]
          grind
        have h2 := Rat.mul_lt_mul_of_pos_right h1 hinv_pos
        rwa [hmul_cancel, hmul_cancel] at h2
      exact floor_eq_of_bounds hlo hhi

/-!
## 2. Concrete Separating Divergence Witnesses (D1–D16) Arbitrated Against Verbatim Law

Every divergence below constructs an explicit concrete witness where `TitleVIII_SpecA` (Neon) and
`TitleVIII_SpecB_Astra` (Astra) disagree, and documents the exact verbatim statutory text from
`fiscal_code_official.json` (Title VIII), `hg_1_2016_norme.json`, `cpf_207_2015.json`, and `batch_a_acts.json`
establishing which specification matches live 2026 Romanian law.
-/

/-- **D1 (MAJOR — SpecB WINS): CPI Indexation of Annex 1 Energy Rows 13–18 (`Art. 342(1)` & `Legea 141/2025 Art. V(1)`)** -/
theorem div_D1_energy_rows_13_18_cpi_indexation :
    evalEnergyExciseLei d2026Apr01.serial .electricitySupplyToFinalConsumer .electricityCommercialPerMWh 1 true .none .none =
      .value ((237 : Rat) / 100) ∧
    energyDuty d2026Apr01 .powerBusiness .mwh 1 (some ins2026) = .value ((384 : Rat) / 100) ∧
    evalEnergyExciseLei d2026Apr01.serial .naturalGasSupplyToFinalConsumer .naturalGasHeatingCommercialPerGJ 1 true .none .none =
      .value ((81 : Rat) / 100) ∧
    energyDuty d2026Apr01 .naturalGasBusinessHeat .gj 1 (some ins2026) = .value ((131 : Rat) / 100) ∧
    evalEnergyExciseLei d2026Apr01.serial .exitFromSuspension .lpgMotorFuelPerTonne 1 true .none .none =
      .value ((60770 : Rat) / 100) ∧
    energyDuty d2026Apr01 .lpgMotor .tonne 1 (some ins2026) = .value ((98460 : Rat) / 100) ∧
    ((237 : Rat) / 100 ≠ (384 : Rat) / 100) := by
  decide +kernel

/-- **D2 (MAJOR — SpecB WINS): Cigarette `> 80 mm` Length Multiplier vs Ad Valorem (`Art. 354(7)`, `HG 1/2016 pct. 5(1)(d)`)** -/
theorem div_D2_long_cigarette_ad_valorem_double_count :
    evalCigaretteExciseLei d2026Apr01.serial .exitFromSuspension
      ⟨1, 81, some ((584025 : Rat) / 1000), some 1500, false, false, false⟩ =
      .value ((146805 : Rat) / 100) ∧
    cigarettes d2026Apr01 ⟨50, 20, 81, some 30⟩ =
      .value ⟨(116805 : Rat) / 100, 150, (143794 : Rat) / 100, (143794 : Rat) / 100⟩ ∧
    ((146805 : Rat) / 100 ≠ (143794 : Rat) / 100) := by
  decide +kernel

/-- **D3 (Hybrid — Gold unifies): 2026 MF Specific Excise Order (`Art. 343(5)` & `OMF 377/2026`)** -/
theorem div_D3_cigarette_mf_specific_order_default_vs_blocker :
    evalCigaretteExciseLei d2026Apr01.serial .exitFromSuspension
      ⟨1, 80, none, some 1500, false, false, false⟩ =
      .blocked blockerMissingSpecificExciseMFOrder ∧
    cigarettes d2026Apr01 ⟨50, 20, 80, some 30⟩ =
      .value ⟨(584025 : Rat) / 1000, 150, (71897 : Rat) / 100, (734025 : Rat) / 1000⟩ := by
  decide +kernel

/-- **D4 (MAJOR — SpecB WINS): Diesel Crisis End-Date (`2026-06-30`), Heavy Oil Motor Leakage (`Art. 355(5)`),
    & `Legea 162/2026` Half-Month Platts Reduction** -/
theorem div_D4_diesel_crisis_window_heavy_oil_and_legea162 :
    let quote : DieselPublication := ⟨⟨d2026Sep01.serial, some (ymd 2026 9 16)⟩, .tonne, 25, (82969 : Rat) / 100⟩
    evalEnergyExciseLei d2026Apr07.serial .exitFromSuspension .heavyFuelOilUsedAsMotorFuelPerTonne 1 true .none .none true =
      .value ((296370 : Rat) / 100) ∧
    heavyOilDuty d2026Apr07 1 true false none = .value ((331874 : Rat) / 100) ∧
    evalEnergyExciseLei d2026Jul01.serial .exitFromSuspension .dieselPer1000L 1 true .none .none true =
      .value ((250429 : Rat) / 100) ∧
    energyDuty d2026Jul01 .diesel .thousandLitres15C 1 none (.domesticStandard none) =
      .value ((280429 : Rat) / 100) ∧
    energyDuty d2026Sep01 .diesel .tonne 1 none (.domesticStandard (some quote)) =
      .value ((248905 : Rat) / 100) ∧
    ((296370 : Rat) / 100 ≠ (331874 : Rat) / 100) := by
  decide +kernel

/-- **D5 (MAJOR — SpecB WINS): Small Producer Startup `<` Boundary (`Art. 349(2)`, `Art. 353(3)`),
    Cooperating Aggregation (`Art. 342(1^3)`), & Next-Month Excess Cutoff (`Art. 342(1^4)`)** -/
theorem div_D5_small_producer_startup_strict_lt_and_next_month_cutoff :
    evalAlcoholExciseLei d2026May01.serial .exitFromSuspension (.beer 10) 1
      (some (specASmall 200000)) .none .commercial = .value ((3210 : Rat) / 100) ∧
    alcoholDuty d2026May01 (.claimed { specBSmallMeasured 0 with production := .newDeclaration 200000 }) (.beer 1 10) =
      .value ((5830 : Rat) / 100) ∧
    alcoholDuty d2026Mar31 (.claimed { specBSmallMeasured 0 with production := .firstExcess 2026 3 }) (.beer 1 10) =
      .value ((3210 : Rat) / 100) ∧
    alcoholDuty d2026Apr01 (.claimed { specBSmallMeasured 0 with production := .firstExcess 2026 3 }) (.beer 1 10) =
      .value ((5830 : Rat) / 100) ∧
    evalAlcoholExciseLei d2026Mar31.serial .exitFromSuspension (.beer 10) 1
      (some (specASmall 200001)) .none .commercial = .value ((5830 : Rat) / 100) := by
  decide +kernel

/-- **D6 (SpecB WINS): Fermented Beverages `< 8.5% vol` Statutory Cap (`Art. 351(1^2)`)** -/
theorem div_D6_fermented_cider_8_5_abv_boundary :
    evalAlcoholExciseLei d2026Apr01.serial .exitFromSuspension .fermentedStillCiderHidromelBerries 1 none .none .commercial =
      .value 11 ∧
    alcoholDuty d2026Apr01 .standard (.fermented 1 ((85 : Rat) / 10) false true) =
      .value ((70183 : Rat) / 100) ∧
    ((11 : Rat) ≠ (70183 : Rat) / 100) := by
  decide +kernel

/-- **D7 (MAJOR — SpecB WINS): November Payment Deadline `Dec 21` (`CPF Art. 155(2)`) & Holiday Rollover (`CPC Art. 181(2)`)** -/
theorem div_D7_november_dec21_and_holiday_rollover :
    evalHarmonizedPaymentDeadline .exitFromSuspension .beer 2026 11 d2026Nov10.serial false false =
      .day25NextMonth (ymd 2026 12 25) ∧
    paymentTerm d2026Nov10 .ordinary = .value (.byDay (ymd 2026 12 21)) ∧
    evalHarmonizedPaymentDeadline .exitFromSuspension .beer 2026 3 d2026Mar31.serial false false =
      .day25NextMonth (ymd 2026 4 25) ∧
    paymentTerm d2026Mar31 .ordinary = .value (.byDay (ymd 2026 4 27)) ∧
    (ymd 2026 12 25 ≠ ymd 2026 12 21) := by
  decide +kernel

/-- **D8 (SpecB WINS): `Art. 345(2)(c)` 5-Day Payment Term (`CPF Art. 75` + `CPC Art. 181(1)(2)` Clear Days)** -/
theorem div_D8_art345_2_c_five_clear_days :
    evalHarmonizedPaymentDeadline .misuseOfExemptProduct .beer 2026 3 d2026Mar04.serial false false =
      .within5DaysOfExigibilitate (ymd 2026 3 9) ∧
    resolveTerm (.withinFiveDaysFrom d2026Mar04.serial) = .value (ymd 2026 3 10) ∧
    (ymd 2026 3 9 ≠ ymd 2026 3 10) := by
  decide +kernel

/-- **D9 (SpecB WINS): Utility Supply Payment Deadline Anchored to Invoice Month (`Art. 345(2)(a)`)** -/
theorem div_D9_utility_invoice_month_deadline_anchor :
    let dec31 : Date26 := ⟨12, 31, by decide⟩
    evalHarmonizedPaymentDeadline .naturalGasSupplyToFinalConsumer .otherEnergyOrElectricity 2026 12 dec31.serial false false =
      .day25NextMonth (ymd 2027 1 25) ∧
    paymentTerm dec31 (.finalUtilityInvoice (some ⟨2027, 1, by decide⟩)) =
      .value (.byDay (ymd 2027 2 25)) ∧
    (ymd 2027 1 25 ≠ ymd 2027 2 25) := by
  decide +kernel

/-- **D10 (SPLIT — Gold fixes BOTH): `Art. 345(3)–(3^5)` Advance Payment: `OUG 13/2026` Renewal Cohort Switch
    (`2026-03-31`) & Zero-Rated Household LPG Cylinder Bug in SpecB** -/
theorem div_D10_advance_pay_oug13_cohort_and_zero_lpg_bug :
    let renewedSite := DispatchFrom.warehouse (ymd 2021 3 15) (ymd 2026 3 15)
    let tobacco := Goods.cigarettes ⟨50, 20, 80, some 30⟩
    let lpgCyl := Goods.energy .lpgHouseholdCylinder .tonne 1 none .unknown
    requiresAdvance d2026Mar30 tobacco renewedSite = .value true ∧
    requiresAdvance d2026Mar31 tobacco renewedSite = .value false ∧
    requiresAdvance d2026Apr01 lpgCyl .registeredConsignee = .value true ∧
    mayDispatch d2026Apr01 lpgCyl .registeredConsignee 0 none = .blocked (.disputed 3453) := by
  decide +kernel

/-- **D11 (SPLIT — Gold unifies BOTH): High-Fiscal-Risk Warehouse `2026-03-31` Entry Date (`Art. 348(1^4)`, `OUG 89/2025`),
    `Art. 367(2)` Reserve Exemption, vs `HG 1/2016 pct. 8` Computed Standard Schedule** -/
theorem div_D11_high_risk_warehouse_mar31_and_standard_schedule :
    evalHighRiskGuaranteeLei 100 0 = 120 ∧
    guarantee d2026Mar30 .warehouse (some true) (some 80) (some 100) (some 0) = .value 80 ∧
    guarantee d2026Mar31 .warehouse (some true) (some 80) (some 100) (some 0) = .value 120 ∧
    guaranteeAutoExtendsOverOverdueDebt true 6 = true ∧
    extendsToArrears d2026Mar30 .warehouse true 6 = false ∧
    extendsToArrears d2026Mar31 .warehouse true 6 = true ∧
    evalStandardProductionGuaranteeLei .beerStandard 1000000 36 = 473801 := by
  decide +kernel

/-- **D12 (SPLIT — Gold fixes BOTH): Misuse of Exempt Product (`Art. 340(4)`) Overriding Exemptions,
    Product-Scoped `Art. 399(1)(e)`, vs `Art. 399(1)(n)` (`< 250 kW`) & Annex 1 fn `**` Kerosene** -/
theorem div_D12_misuse_override_and_art399_product_scoping :
    evalAlcoholExciseLei d2026Apr01.serial .misuseOfExemptProduct .stillWine 10 none .completelyDenatured .commercial =
      .value 0 ∧
    assess d2026Apr01 (some true) .misuseOfRelief (.alcohol .standard (.stillWine 10)) (.alcohol397 true (some true)) =
      .value (.duty 110) ∧
    evalEnergyExciseLei d2026Apr01.serial .exitFromSuspension .unleadedPetrolPer1000L 1 true .none .householdOrCharityGasCoalSolid =
      .value 0 ∧
    exemptEnergyUse .unleaded .householdOrCharity (some true) = .value false ∧
    evalEnergyExciseLei d2026Apr01.serial .exitFromSuspension .keroseneNaturalPersonFuel 5 true .none .none = .value 0 ∧
    evalEnergyExciseLei d2026Apr01.serial .electricitySupplyToFinalConsumer .electricityNonCommercialPerMWh 10 true .none (.smallOrOffGridElectricity 200) = .value 0 := by
  decide +kernel

/-- **D13 (SpecB WINS): SpecA Line-707 Typo Bug on `Art. 342(1^10)` 200 L Household Exemption for Beer** -/
theorem div_D13_specA_traditional_200L_beer_typo :
    evalAlcoholExciseLei d2026Oct25.serial .productionOutsideSuspension (.beer 12) 1 none .none
      (.traditionalAgricolHousehold true true 100) = .value ((6996 : Rat) / 100) ∧
    householdTaxableLitres d2026Oct25 .registeredTraditional 100 0 (some true) = .value 0 := by
  decide +kernel

/-- **D14 (SPLIT — Gold unifies BOTH): `Art. 442(5)` Stamp Deduction Validation, `Art. 448^1` Warehouse Regime,
    & `HG 39/2026` Mixed Refills vs `Art. 448^3` Traveler Limits** -/
theorem div_D14_nonharm_stamp_validation_and_mixed_refills :
    evalNonHarmonizedExciseLei d2026Apr01.serial .domesticProductionSaleInRO .tobaccoSubstituteInhalation 1 10 =
      .value ((119828 : Rat) / 100) ∧
    nonHarmDuty d2026Apr01 (.substitute 1) 10 = .blocked (.conflict 4425 439) ∧
    evalNonHarmonizedExciseLei d2026Apr01.serial .domesticProductionSaleInRO .heatedTobaccoNC2404_11_00 1 2000 =
      .value 0 ∧
    nonHarmDuty d2026Apr01 (.heatedTobacco 1) 2000 = .blocked (.disputed 4425) ∧
    mixedRefill d2026Apr01 10 1 1 3 = .value ((240666 : Rat) / 100) ∧
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 250 900) = true := by
  decide +kernel

/-- **D15 (SpecB WINS): `Art. 400(5)–(7)` Cumulative Prior-Refund Cap & Remission Restricted to `(2)` and `(4)`** -/
theorem div_D15_art400_prior_refund_and_remission_scope :
    cappedExciseRestitution 100 100 = 100 ∧
    reliefCeiling ⟨.exportedOrDeliveredEU, some true, some true, 100, 30, 100, 50⟩ .refund = .value 70 ∧
    reliefCeiling ⟨.exportedOrDeliveredEU, some true, some true, 100, 30, 100, 50⟩ .remission = .value 0 ∧
    reliefCeiling ⟨.returnedToWarehouse, some true, some true, 100, 0, 0, 50⟩ .remission = .value 50 ∧
    ((100 : Rat) ≠ 70) := by
  decide +kernel

/-- **D16 (Interpretation Divergence — Gold models 3-state finding): Suspected Fraud on Partial Natural Loss
    (`Art. 340(11^1)–(11^2)`)** -/
theorem div_D16_partial_natural_loss_suspected_fraud :
    taxableReleasedQty (.partialNaturalLoss 3 5 true) 3 = 3 ∧
    taxableNaturalLoss 3 5 (some true) = .blocked (.disputed 34011) := by
  decide +kernel

end RoFiscal.L2.TitleVIII_Equiv
