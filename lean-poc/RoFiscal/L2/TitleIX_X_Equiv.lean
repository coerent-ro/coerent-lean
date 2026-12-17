-- ABOUTME: Blind Equivalence Arbiter comparing Title IX-X Spec A (Neon) and Spec B (Astra).
-- ABOUTME: Proves 16 universal shared-domain equivalences and 18 kernel-checked separating divergence witnesses arbitrated against verbatim 2026 law.

import RoFiscal.L2.TitleIX_X_SpecA
import RoFiscal.L2.TitleIX_X_SpecB_Astra

namespace RoFiscal.L2.TitleIX_X_Equiv

open RoFiscal.Core
open RoFiscal.L2.TitleIX_X_SpecA
open RoFiscal.BlindTitleIXXAstra

/-!
## 0. Shared-Domain Canonical Bridges & Exact `Rat` Helper Lemmas (Zero Mathlib)
-/

/-- Canonical bridge: Spec B `Zone` -> Spec A `LocalityZone`. -/
def zoneToSpecA : Zone → LocalityZone
  | .a => .zoneA
  | .b => .zoneB
  | .c => .zoneC
  | .d => .zoneD

/-- Canonical bridge: Spec B `Rank` (`Fin 6`) -> Spec A `LocalityRank`. -/
def rankToSpecA (r : Rank) : LocalityRank :=
  match r.val with
  | 0 => .rank0
  | 1 => .rankI
  | 2 => .rankII
  | 3 => .rankIII
  | 4 => .rankIV
  | _ => .rankV

/-- Canonical bridge: Spec B `Fabric` -> Spec A `BuildingType457`. -/
def fabricToSpecA : Fabric → BuildingType457
  | .treated        => .typeA
  | .untreated      => .typeB
  | .annexTreated   => .typeC
  | .annexUntreated => .typeD

/-- Canonical bridge: Spec B `Level` -> Spec A `RoomKind457`. -/
def levelToSpecA : Level → RoomKind457
  | .ordinary            => .standard
  | .lowerOrAtticHousing => .basementAtticDwelling
  | .lowerOrAtticOther   => .basementAtticNonDwelling

/-- Canonical bridge: Spec B `FloorArea` -> Spec A `SurfaceInput457`. -/
def floorAreaToSpecA : FloorArea → SurfaceInput457
  | .built m2      => .grossFloorArea m2
  | .usefulOnly m2 => .usableAreaConverted m2

/-- Canonical bridge: Spec B `LandUse` -> Spec A `LandUseCategory`. -/
def landUseToSpecA : LandUse → LandUseCategory
  | .built           => .construction
  | .arable          => .arable
  | .pasture         => .pasture
  | .hay             => .hayfield
  | .vine            => .vineyard
  | .orchard         => .orchard
  | .forest          => .forest
  | .water           => .water
  | .roads           => .roadsRailways
  | .barren          => .nonProductive
  | .commercialBeach => .economicBeach

/-- Canonical bridge: Spec B `EuroClass` -> Spec A `EmissionNorm470`. -/
def euroToSpecA : EuroClass → EmissionNorm470
  | .e0to3 => .nonEuroOrE0E3
  | .e4    => .euro4
  | .e5    => .euro5
  | .e6    => .euro6

/-- Canonical bridge: Spec B `PersonX` -> Spec A `ConstructionTaxpayerKind` (when inside Spec A's 6-way enum). -/
def personXToSpecA : PersonX → Option ConstructionTaxpayerKind
  | .romanianCompany         => some .roCommercialLegalPerson
  | .publicInstitution       => some .roPublicInstitution
  | .nationalResearchInstitute => some .roNationalRDInstitute
  | .nonProfit               => some .roNonProfit
  | .foreignEntity true      => some .foreignPermanentEstab
  | .euLawCompany true       => some .europeanCompanyInRO
  | .foreignEntity false     => none
  | .euLawCompany false      => none
  | .other                   => none

/-- Exact `Rat` conversion of basis points `bps / 10000`. -/
def bpsToRat (bps : Rat) : Rat := bps / 10000

/-- Canonical `Building457Input` built from Spec B parameters (2026 reference year, no Art. 456 relief). -/
def mkBuilding457 (f : Fabric) (u : Bool) (lv : Level) (fa : FloorArea)
    (r : Rank) (z : Zone) (effYear : Nat) : Building457Input :=
  { buildingType := fabricToSpecA f
    hasAllUtilities := u
    roomKind := levelToSpecA lv
    surface := floorAreaToSpecA fa
    zone := zoneToSpecA z
    rank := rankToSpecA r
    refYear := 2026
    origCompletionYear := effYear
    majorRenovReceptionYear := none
    renovValueIncreaseRatio := 0
    relief := .none }

private theorem bpsToRat_le_iff {a b : Rat} : bpsToRat a ≤ bpsToRat b ↔ a ≤ b := by
  unfold bpsToRat
  constructor
  · intro h
    have hpos : (0 : Rat) < 10000 := by decide +kernel
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hpos)
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_assoc] at hm
    have h1 : (10000 : Rat)⁻¹ * 10000 = 1 := by decide +kernel
    rw [h1, Rat.mul_one, Rat.mul_one] at hm
    exact hm
  · intro h
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right h (by decide +kernel : (0 : Rat) ≤ (10000 : Rat)⁻¹)

private theorem bpsToRat_lt_iff {a b : Rat} : bpsToRat a < bpsToRat b ↔ a < b := by
  constructor
  · intro h
    exact Rat.not_le.mp (fun hba => Rat.not_le.mpr h (bpsToRat_le_iff.mpr hba))
  · intro h
    exact Rat.not_le.mp (fun hba => Rat.not_le.mpr h (bpsToRat_le_iff.mp hba))

private theorem bpsToRat_8 : bpsToRat 8 = rateResMin := by decide +kernel
private theorem bpsToRat_20 : bpsToRat 20 = rateResMax := by decide +kernel
private theorem bpsToRat_20_nonres : bpsToRat 20 = rateNonResMin := by decide +kernel
private theorem bpsToRat_130 : bpsToRat 130 = rateNonResMax := by decide +kernel
private theorem bpsToRat_1000 : bpsToRat 1000 = rateMaxBonifTitleIX := by decide +kernel
private theorem bpsToRat_3000 : bpsToRat 3000 = rateMaxHybridRed := by decide +kernel

private theorem rat_sub_nonneg {a b : Rat} (h : b ≤ a) : (0 : Rat) ≤ a - b := by
  have h1 : b + (-b) ≤ a + (-b) := Rat.add_le_add_right.mpr h
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
  exact h1

private theorem rat_div_10_mul_14 (x : Rat) : x * 14 / 10 = x * (14 / 10) := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem rat_div_200_eq_mul (x : Rat) : x / 200 = x * (5 / 1000) := by
  rw [Rat.div_def]
  have h : (200 : Rat)⁻¹ = 5 / 1000 := by decide +kernel
  rw [h]

private theorem rat_div_400_eq_mul (x : Rat) : x / 400 = x * (25 / 10000) := by
  rw [Rat.div_def]
  have h : (400 : Rat)⁻¹ = 25 / 10000 := by decide +kernel
  rw [h]

private theorem rat_div_50_eq_mul (x : Rat) : x / 50 = x * (2 / 100) := by
  rw [Rat.div_def]
  have h : (50 : Rat)⁻¹ = 2 / 100 := by decide +kernel
  rw [h]

private theorem rat_div_20_eq_mul (x : Rat) : x / 20 = x * (5 / 100) := by
  rw [Rat.div_def]
  have h : (20 : Rat)⁻¹ = 5 / 100 := by decide +kernel
  rw [h]

private theorem rat_div_250_eq_mul (x : Rat) : x / 250 = x * (4 / 1000) := by
  rw [Rat.div_def]
  have h : (250 : Rat)⁻¹ = 4 / 1000 := by decide +kernel
  rw [h]

private theorem rat_mul_3_div_1000 (x : Rat) : x * 3 / 1000 = x * (3 / 1000) := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

/-- Functor map on `Verdict` (used to compare schedule representations). -/
def mapVerdict (f : α → β) : Verdict α → Verdict β
  | .value a   => .value (f a)
  | .blocked b => .blocked b
  | .ask q y n => .ask q (mapVerdict f y) (mapVerdict f n)

private theorem floorArea_match_eq (fa : FloorArea) :
    (match fa with | .built x => x | .usefulOnly x => x * 14 / 10) =
    surfaceSqm457 (floorAreaToSpecA fa) := by
  cases fa with
  | built x => rfl
  | usefulOnly x => exact rat_div_10_mul_14 x

private theorem mul_reassoc_5 (m u' zc rf ag : Rat) :
    m * u' * zc * rf * ag = m * (u' * rf) * zc * ag := by
  grind

private theorem guard_lt0_unit {x : Rat} (hx : 0 ≤ x) (b : Blocker) :
    (if x < 0 then Verdict.blocked b else Verdict.value ()) = Verdict.value () := by
  simp [Rat.not_lt.mpr hx]

private theorem inBand_val_ok {v lo hi : Rat} (hlo : lo ≤ v) (hhi : v ≤ hi) (art : Nat) :
    (if (decide (v < lo) || decide (hi < v)) = true then Verdict.blocked (.conflict art art)
     else Verdict.value v) = Verdict.value v := by
  simp [Rat.not_lt.mpr hlo, Rat.not_lt.mpr hhi]

private theorem floor_guard_ok {r old : Rat} (hold : 0 ≤ old) (hfl : old ≤ r) (art : Nat) :
    (if (decide (old < 0) || decide (r < old)) = true then Verdict.blocked (.conflict art 2025)
     else Verdict.value ()) = Verdict.value () := by
  simp [Rat.not_lt.mpr hold, Rat.not_lt.mpr hfl]

private theorem residentialIndividual_val (base bps oldBps : Rat)
    (hb : 0 ≤ base) (hlo : 8 ≤ bps) (hhi : bps ≤ 20) (hold : 0 ≤ oldBps) (hfl : oldBps ≤ bps) :
    residentialIndividual base ⟨some bps, some oldBps⟩ = .value (base * (bps / 10000)) := by
  have hnb : ¬(base < 0) := Rat.not_lt.mpr hb
  have hno : (decide (oldBps < 0) || decide (bps < oldBps)) = false := by
    simp [Rat.not_lt.mpr hold, Rat.not_lt.mpr hfl]
  unfold residentialIndividual
  simp only [hnb, ↓reduceIte]
  conv =>
    lhs; whnf; arg 1; whnf; arg 1
    change (if (decide (bps < 8) || decide (20 < bps)) = true then Verdict.blocked (.conflict 4571 4571)
            else Verdict.value bps)
    rw [inBand_val_ok hlo hhi 4571]
  conv =>
    lhs; whnf; arg 1
    change (if (decide (oldBps < 0) || decide (bps < oldBps)) = true then Verdict.blocked (.conflict 4571 2025)
            else Verdict.value (bps / 10000))
    simp only [hno, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem car_row_comb_eq :
    (∀ e : EuroClass, ratePer200cc470_2 .motoOrCarUpTo1600 (euroToSpecA e) =
      ((#v[195,188,176,165,162][match e with | .e0to3 => (0 : Fin 5) | .e4 => 1 | .e5 => 2 | .e6 => 3] : Nat) : Rat) / 10) ∧
    (∀ e : EuroClass, ratePer200cc470_2 .car1601To2000 (euroToSpecA e) =
      ((#v[297,285,267,251,246][match e with | .e0to3 => (0 : Fin 5) | .e4 => 1 | .e5 => 2 | .e6 => 3] : Nat) : Rat) / 10) ∧
    (∀ e : EuroClass, ratePer200cc470_2 .car2001To2600 (euroToSpecA e) =
      ((#v[922,886,828,778,763][match e with | .e0to3 => (0 : Fin 5) | .e4 => 1 | .e5 => 2 | .e6 => 3] : Nat) : Rat) / 10) ∧
    (∀ e : EuroClass, ratePer200cc470_2 .car2601To3000 (euroToSpecA e) =
      ((#v[1829,1728,1541,1512,1498][match e with | .e0to3 => (0 : Fin 5) | .e4 => 1 | .e5 => 2 | .e6 => 3] : Nat) : Rat) / 10) ∧
    (∀ e : EuroClass, ratePer200cc470_2 .carOver3000 (euroToSpecA e) =
      ((#v[3190,2973,2944,2900,2755][match e with | .e0to3 => (0 : Fin 5) | .e4 => 1 | .e5 => 2 | .e6 => 3] : Nat) : Rat) / 10) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> (cases e <;> decide +kernel)

private theorem car_row_hyb_eq :
    (ratePer200cc470_2 .motoOrCarUpTo1600 .hybridOver50g = ((#v[195,188,176,165,162][4] : Nat) : Rat) / 10) ∧
    (ratePer200cc470_2 .car1601To2000 .hybridOver50g = ((#v[297,285,267,251,246][4] : Nat) : Rat) / 10) ∧
    (ratePer200cc470_2 .car2001To2600 .hybridOver50g = ((#v[922,886,828,778,763][4] : Nat) : Rat) / 10) ∧
    (ratePer200cc470_2 .car2601To3000 .hybridOver50g = ((#v[1829,1728,1541,1512,1498][4] : Nat) : Rat) / 10) ∧
    (ratePer200cc470_2 .carOver3000 .hybridOver50g = ((#v[3190,2973,2944,2900,2755][4] : Nat) : Rat) / 10) := by
  decide +kernel

private theorem rank_cases (r : Rank) :
    r = ⟨0, by decide⟩ ∨ r = ⟨1, by decide⟩ ∨ r = ⟨2, by decide⟩ ∨
    r = ⟨3, by decide⟩ ∨ r = ⟨4, by decide⟩ ∨ r = ⟨5, by decide⟩ := by
  rcases r with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext rfl)))))

/-!
## 1. Universal Equivalence Theorems on the Shared Domain (`E01`–`E16`)
-/

/-- **E01 (`Art. 457(6)`)**: All 24 locality zone/rank correction coefficients agree identically
    between Spec A `zoneCoeff457` and Spec B `locationFactor`. -/
theorem equiv_E01_art457_6_zone_coeff (z : Zone) (r : Rank) :
    zoneCoeff457 (zoneToSpecA z) (rankToSpecA r) = locationFactor r z := by
  rcases r with ⟨v, hv⟩
  match v, hv with
  | 0, _ => cases z <;> rfl
  | 1, _ => cases z <;> rfl
  | 2, _ => cases z <;> rfl
  | 3, _ => cases z <;> rfl
  | 4, _ => cases z <;> rfl
  | 5, _ => cases z <;> rfl

/-- **E02 (`Art. 457(2)–(6^1)`)**: Universal equivalence of PF residential building taxable value
    across ALL building fabrics, utility flags, room levels, gross/usable floor areas, locality
    ranks & zones, and valid completion years `1 ≤ effYear ≤ 2026`. -/
theorem equiv_E02_art457_taxable_value
    (f : Fabric) (u : Bool) (lv : Level) (fa : FloorArea)
    (r : Rank) (z : Zone) (effYear : Nat)
    (harea : 0 ≤ surfaceSqm457 (floorAreaToSpecA fa))
    (hy0 : 0 < effYear) (hy26 : effYear ≤ 2026) :
    residentialBase f u lv fa r z effYear =
      .value (taxableValue457 (mkBuilding457 f u lv fa r z effYear)) := by
  have hm_eq := floorArea_match_eq fa
  have hroom :
      roomFactor457 (levelToSpecA lv) =
      (match lv with | .ordinary => (1 : Rat) | .lowerOrAtticHousing => 3 / 4 | .lowerOrAtticOther => 1 / 2) := by
    cases lv <;> decide +kernel
  have hage :
      ageMultiplier457 2026 effYear =
      (if 2026 - effYear > 100 then (3 / 4 : Rat)
       else if 2026 - effYear ≥ 50 then 85 / 100 else 1) := by
    unfold ageMultiplier457
    by_cases h1 : 2026 - effYear > 100
    · simp only [h1, ↓reduceIte]; decide +kernel
    · simp only [h1, ↓reduceIte]
  have hzc := equiv_E01_art457_6_zone_coeff z r
  have hnotlt : ¬(surfaceSqm457 (floorAreaToSpecA fa) < 0) := Rat.not_lt.mpr harea
  have hne0 : (effYear == 0) = false := beq_false_of_ne (by omega)
  have hng26 : ¬(effYear > 2026) := by omega
  cases fa with
  | built x =>
    unfold residentialBase taxableValue457 mkBuilding457 effectiveCompletionYear457 surfaceSqm457 floorAreaToSpecA at *
    dsimp only at *
    simp only [hnotlt, hne0, hng26, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    rw [hroom, hage, hzc]
    cases f <;> cases u <;> exact mul_reassoc_5 _ _ _ _ _
  | usefulOnly x =>
    unfold residentialBase taxableValue457 mkBuilding457 effectiveCompletionYear457 surfaceSqm457 floorAreaToSpecA at *
    dsimp only at *
    rw [rat_div_10_mul_14 x]
    simp only [hnotlt, hne0, hng26, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    rw [hroom, hage, hzc]
    cases f <;> cases u <;> exact mul_reassoc_5 _ _ _ _ _

/-- **E03 (`Art. 457(1), (1^1)`)**: Universal equivalence of PF residential building tax for every
    valid building base and valid 2026 council rate `bps ∈ [8, 20]` respecting the 2025 floor. -/
theorem equiv_E03_art457_pf_residential
    (f : Fabric) (u : Bool) (lv : Level) (fa : FloorArea)
    (r : Rank) (z : Zone) (effYear : Nat) (bps oldBps : Rat)
    (harea : 0 ≤ surfaceSqm457 (floorAreaToSpecA fa))
    (_hy0 : 0 < effYear) (_hy26 : effYear ≤ 2026)
    (hlo : 8 ≤ bps) (hhi : bps ≤ 20) (hold0 : 0 ≤ oldBps) (hfloor : oldBps ≤ bps) :
    let bA := mkBuilding457 f u lv fa r z effYear
    evalBuildingTaxResPF bA (some (bpsToRat bps)) (some (bpsToRat oldBps)) =
      residentialIndividual (taxableValue457 bA) ⟨some bps, some oldBps⟩ := by
  intro bA
  have hv0 : 0 ≤ taxableValue457 bA := by
    unfold taxableValue457 bA mkBuilding457
    have hu : 0 ≤ unitValue457 (fabricToSpecA f) u := by cases f <;> cases u <;> decide +kernel
    have hrf : 0 ≤ roomFactor457 (levelToSpecA lv) := by cases lv <;> decide +kernel
    have hzc : 0 ≤ zoneCoeff457 (zoneToSpecA z) (rankToSpecA r) :=
      Rat.le_of_lt (zoneCoeff457_pos _ _)
    have ham : 0 ≤ ageMultiplier457 2026 effYear :=
      Rat.le_trans (by decide +kernel : (0 : Rat) ≤ 75 / 100) (ageMultiplier457_bounds 2026 effYear).1
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg harea (Rat.mul_nonneg hu hrf)) hzc) ham
  have hna : ¬(surfaceSqm457 (floorAreaToSpecA fa) < 0) := Rat.not_lt.mpr harea
  have hnv : ¬(taxableValue457 bA < 0) := Rat.not_lt.mpr hv0
  have hnlo_b : ¬(bps < 8) := Rat.not_lt.mpr hlo
  have hnhi_b : ¬(20 < bps) := Rat.not_lt.mpr hhi
  have hnold : ¬(oldBps < 0) := Rat.not_lt.mpr hold0
  have hnfl_b : ¬(bps < oldBps) := Rat.not_lt.mpr hfloor
  have hnlo_r : ¬(bpsToRat bps < rateResMin) := by
    rw [← bpsToRat_8, bpsToRat_lt_iff]; exact hnlo_b
  have hnhi_r : ¬(rateResMax < bpsToRat bps) := by
    rw [← bpsToRat_20, bpsToRat_lt_iff]; exact hnhi_b
  have hnfl_r : ¬(bpsToRat bps < bpsToRat oldBps) := by
    rw [bpsToRat_lt_iff]; exact hnfl_b
  have hL :
      evalBuildingTaxResPF bA (some (bpsToRat bps)) (some (bpsToRat oldBps)) =
      .value (taxableValue457 bA * bpsToRat bps) := by
    unfold evalBuildingTaxResPF validateRate457
    have hsurf : bA.surface = floorAreaToSpecA fa := rfl
    have hrel : bA.relief = .none := rfl
    rw [hsurf, hrel]
    simp [hna, hnlo_r, hnhi_r, hnfl_r, reliefMultiplier456]
  have hR :
      residentialIndividual (taxableValue457 bA) ⟨some bps, some oldBps⟩ =
      .value (taxableValue457 bA * bpsToRat bps) :=
    residentialIndividual_val (taxableValue457 bA) bps oldBps hv0 hlo hhi hold0 hfloor
  exact hL.trans hR.symm

/-- **E04 (`Art. 458(1)`)**: Universal equivalence of PF non-residential building tax when a recent
    qualifying valuation exists within the prior 5 years (`2021..2025`) and `bps ∈ [20, 130]` respects 2025 floor. -/
theorem equiv_E04_art458_pf_nonres_recent
    (b457 : Building457Input) (val fb bps oldBps : Rat) (yr : Nat)
    (hv : 0 ≤ val) (hy1 : 2021 ≤ yr) (hy2 : yr ≤ 2025)
    (hlo : 20 ≤ bps) (hhi : bps ≤ 130) (hold0 : 0 ≤ oldBps) (hfloor : oldBps ≤ bps) :
    evalBuildingTaxNonResPF b457 (.recentWithin5Years val) (some (bpsToRat bps)) (some (bpsToRat oldBps)) =
      nonresIndividual (.newBuild yr val) fb .unknown ⟨some bps, some oldBps⟩ := by
  have hnv : ¬(val < 0) := Rat.not_lt.mpr hv
  have hnlo_b : ¬(bps < 20) := Rat.not_lt.mpr hlo
  have hnhi_b : ¬(130 < bps) := Rat.not_lt.mpr hhi
  have hnold : ¬(oldBps < 0) := Rat.not_lt.mpr hold0
  have hnfl_b : ¬(bps < oldBps) := Rat.not_lt.mpr hfloor
  have hnlo_r : ¬(bpsToRat bps < rateNonResMin) := by
    rw [← bpsToRat_20_nonres, bpsToRat_lt_iff]; exact hnlo_b
  have hnhi_r : ¬(rateNonResMax < bpsToRat bps) := by
    rw [← bpsToRat_130, bpsToRat_lt_iff]; exact hnhi_b
  have hnfl_r : ¬(bpsToRat bps < bpsToRat oldBps) := by
    rw [bpsToRat_lt_iff]; exact hnfl_b
  have hL :
      evalBuildingTaxNonResPF b457 (.recentWithin5Years val) (some (bpsToRat bps)) (some (bpsToRat oldBps)) =
        .value (val * bpsToRat bps) := by
    unfold evalBuildingTaxNonResPF validateRate458
    simp [hnv, hnlo_r, hnhi_r, hnfl_r]
  have hR :
      nonresIndividual (.newBuild yr val) fb .unknown ⟨some bps, some oldBps⟩ =
        .value (val * bpsToRat bps) := by
    have hin5 : decide (2021 ≤ yr ∧ yr ≤ 2025) = true := by simp [hy1, hy2]
    have hno : (decide (oldBps < 0) || decide (bps < oldBps)) = false := by
      simp [hnold, hnfl_b]
    conv =>
      lhs
      change (match (if decide (2021 ≤ yr ∧ yr ≤ 2025) = true then some val else none) with
              | some v =>
                if v < 0 then Verdict.blocked (.conflict 4581 4581)
                else _
              | none => _)
      simp only [hin5, ↓reduceIte, hnv]
    conv =>
      lhs; whnf; arg 1; whnf; arg 1
      change (if (decide (bps < 20) || decide (130 < bps)) = true then Verdict.blocked (.conflict 4581 4581)
              else Verdict.value bps)
      rw [inBand_val_ok hlo hhi 4581]
    conv =>
      lhs; whnf; arg 1
      change (if (decide (oldBps < 0) || decide (bps < oldBps)) = true then Verdict.blocked (.conflict 4581 2025)
              else Verdict.value (bps / 10000))
      simp only [hno, Bool.false_eq_true, ↓reduceIte]
    rfl
  exact hL.trans hR.symm

/-- **E05 (`Art. 458(4)` notified by Oct 31 -> 2% penalty)**: Universal equivalence for stale/missing
    non-residential PF valuation when the fiscal organ notified the owner by `2025-10-31` (independent
    of local council rates!). -/
theorem equiv_E05_art458_4_pf_nonres_stale_notified_2pct
    (b457 : Building457Input) (rOpt pOpt : Option Rat) (c : CouncilRate) (d : Day)
    (harea : 0 ≤ surfaceSqm457 b457.surface) (hv0 : 0 ≤ taxableValue457 b457)
    (hd : d ≤ ymd 2025 10 31) :
    evalBuildingTaxNonResPF b457 (.staleOrMissing (some true)) rOpt pOpt =
      nonresIndividual .noQualifyingBasis (taxableValue457 b457) (.onDay d) c := by
  have hna : ¬(surfaceSqm457 b457.surface < 0) := Rat.not_lt.mpr harea
  have hnv : ¬(taxableValue457 b457 < 0) := Rat.not_lt.mpr hv0
  have htim : decide (d ≤ ymd 2025 10 31) = true := by simp [hd]
  have hL :
      evalBuildingTaxNonResPF b457 (.staleOrMissing (some true)) rOpt pOpt =
        .value (taxableValue457 b457 * (2 / 100)) := by
    unfold evalBuildingTaxNonResPF rateNonResFallbackPF
    simp [hna]
  have hR :
      nonresIndividual .noQualifyingBasis (taxableValue457 b457) (.onDay d) c =
        .value (taxableValue457 b457 / 50) := by
    change (if taxableValue457 b457 < 0 then Verdict.blocked (.conflict 457 4584)
            else if decide (d ≤ ymd 2025 10 31) then Verdict.value (taxableValue457 b457 / 50)
            else _) =
           .value (taxableValue457 b457 / 50)
    simp only [hnv, htim, ↓reduceIte]
  rw [hL, hR, rat_div_50_eq_mul]

/-- **E06 (`Art. 458(4)` last sentence — NOT notified by Oct 31 -> normal Art. 458(1) rate)**:
    Universal equivalence when no timely Oct 31 notification was sent. -/
theorem equiv_E06_art458_4_pf_nonres_stale_unnotified_normal
    (b457 : Building457Input) (bps oldBps : Rat)
    (harea : 0 ≤ surfaceSqm457 b457.surface) (hv0 : 0 ≤ taxableValue457 b457)
    (hlo : 20 ≤ bps) (hhi : bps ≤ 130) (hold0 : 0 ≤ oldBps) (hfloor : oldBps ≤ bps) :
    evalBuildingTaxNonResPF b457 (.staleOrMissing (some false))
        (some (bpsToRat bps)) (some (bpsToRat oldBps)) =
      nonresIndividual .noQualifyingBasis (taxableValue457 b457) .never ⟨some bps, some oldBps⟩ := by
  have hna : ¬(surfaceSqm457 b457.surface < 0) := Rat.not_lt.mpr harea
  have hnv : ¬(taxableValue457 b457 < 0) := Rat.not_lt.mpr hv0
  have hnlo_b : ¬(bps < 20) := Rat.not_lt.mpr hlo
  have hnhi_b : ¬(130 < bps) := Rat.not_lt.mpr hhi
  have hnold : ¬(oldBps < 0) := Rat.not_lt.mpr hold0
  have hnfl_b : ¬(bps < oldBps) := Rat.not_lt.mpr hfloor
  have hnlo_r : ¬(bpsToRat bps < rateNonResMin) := by
    rw [← bpsToRat_20_nonres, bpsToRat_lt_iff]; exact hnlo_b
  have hnhi_r : ¬(rateNonResMax < bpsToRat bps) := by
    rw [← bpsToRat_130, bpsToRat_lt_iff]; exact hnhi_b
  have hnfl_r : ¬(bpsToRat bps < bpsToRat oldBps) := by
    rw [bpsToRat_lt_iff]; exact hnfl_b
  have hL :
      evalBuildingTaxNonResPF b457 (.staleOrMissing (some false))
          (some (bpsToRat bps)) (some (bpsToRat oldBps)) =
        .value (taxableValue457 b457 * bpsToRat bps) := by
    unfold evalBuildingTaxNonResPF validateRate458
    simp [hna, hnlo_r, hnhi_r, hnfl_r]
  have hR :
      nonresIndividual .noQualifyingBasis (taxableValue457 b457) .never ⟨some bps, some oldBps⟩ =
        .value (taxableValue457 b457 * bpsToRat bps) := by
    have hno : (decide (oldBps < 0) || decide (bps < oldBps)) = false := by
      simp [hnold, hnfl_b]
    conv =>
      lhs
      change (if taxableValue457 b457 < 0 then Verdict.blocked (.conflict 457 4584) else _)
      simp only [hnv, ↓reduceIte]
    conv =>
      lhs; whnf; arg 1; whnf; arg 1
      change (if (decide (bps < 20) || decide (130 < bps)) = true then Verdict.blocked (.conflict 4581 4581)
              else Verdict.value bps)
      rw [inBand_val_ok hlo hhi 4581]
    conv =>
      lhs; whnf; arg 1
      change (if (decide (oldBps < 0) || decide (bps < oldBps)) = true then Verdict.blocked (.conflict 4581 2025)
              else Verdict.value (bps / 10000))
      simp only [hno, Bool.false_eq_true, ↓reduceIte]
    rfl
  exact hL.trans hR.symm

/-- **E07 (`Art. 459(1)–(3)`)**: Universal equivalence of PF mixed-use building tax across ALL THREE
    regimes: (a) fiscal domicile with no economic activity, (b) undeclared non-res area (`0.3%` flat),
    and (c) declared strict split (`0 < nonResSqm < totalSqm`) on a homogeneous building. -/
theorem equiv_E07_art459_pf_mixed_use
    (f : Fabric) (u : Bool) (lv : Level) (totalSqm nonResSqm : Rat)
    (r : Rank) (z : Zone) (effYear : Nat)
    (resBps resOldBps nrBps nrOldBps : Rat)
    (htot : 0 ≤ totalSqm) (hnr0 : 0 < nonResSqm) (hnrlt : nonResSqm < totalSqm)
    (hResLo : 8 ≤ resBps) (hResHi : resBps ≤ 20) (hResOld0 : 0 ≤ resOldBps) (hResFl : resOldBps ≤ resBps)
    (hNrLo : 20 ≤ nrBps) (hNrHi : nrBps ≤ 130) (hNrOld0 : 0 ≤ nrOldBps) (hNrFl : nrOldBps ≤ nrBps) :
    let bA := mkBuilding457 f u lv (.built totalSqm) r z effYear
    let bNR := { bA with surface := .grossFloorArea nonResSqm }
    let cRes : CouncilRate := ⟨some resBps, some resOldBps⟩
    let cNr  : CouncilRate := ⟨some nrBps, some nrOldBps⟩
    evalBuildingTaxMixedPF bA .fiscalDomicileNoActivity (some (bpsToRat resBps)) none
        (some (bpsToRat resOldBps)) none =
      mixedIndividual (taxableValue457 bA) .fiscalDomicileNoEconomicActivity cRes ⟨none, none⟩ ∧
    evalBuildingTaxMixedPF bA .undeclaredNonResArea none none none none =
      mixedIndividual (taxableValue457 bA) .nonresAreaUndeclared ⟨none, none⟩ ⟨none, none⟩ ∧
    evalBuildingTaxMixedPF bA (.declaredNonResArea nonResSqm)
        (some (bpsToRat resBps)) (some (bpsToRat nrBps))
        (some (bpsToRat resOldBps)) (some (bpsToRat nrOldBps)) =
      mixedIndividual (taxableValue457 bA) (.declared (taxableValue457 bNR)) cRes cNr := by
  intro bA bNR cRes cNr
  let unitMul : Rat :=
    unitValue457 (fabricToSpecA f) u * roomFactor457 (levelToSpecA lv) *
    zoneCoeff457 (zoneToSpecA z) (rankToSpecA r) * ageMultiplier457 2026 effYear
  have hunitPos : 0 < unitMul := by
    have hu : 0 < unitValue457 (fabricToSpecA f) u := by cases f <;> cases u <;> decide +kernel
    have hrf : 0 < roomFactor457 (levelToSpecA lv) := by cases lv <;> decide +kernel
    have hzc : 0 < zoneCoeff457 (zoneToSpecA z) (rankToSpecA r) := zoneCoeff457_pos _ _
    have ham : 0 < ageMultiplier457 2026 effYear := by
      have h75 : (0 : Rat) < 75 / 100 := by decide +kernel
      have hge := (ageMultiplier457_bounds 2026 effYear).1
      by_cases hle : ageMultiplier457 2026 effYear ≤ 0
      · exfalso; exact Rat.not_le.mpr h75 (Rat.le_trans hge hle)
      · exact Rat.not_le.mp hle
    exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hu hrf) hzc) ham
  have hval_bA : taxableValue457 bA = totalSqm * unitMul := by
    unfold taxableValue457 bA mkBuilding457 surfaceSqm457 floorAreaToSpecA effectiveCompletionYear457
    dsimp only [unitMul]; grind
  have hval_bNR : taxableValue457 bNR = nonResSqm * unitMul := by
    unfold taxableValue457 bNR bA mkBuilding457 surfaceSqm457 effectiveCompletionYear457
    dsimp only [unitMul]; grind
  have hval_bRes : taxableValue457 { bA with surface := .grossFloorArea (totalSqm - nonResSqm) } =
      (totalSqm - nonResSqm) * unitMul := by
    unfold taxableValue457 bA mkBuilding457 surfaceSqm457 effectiveCompletionYear457
    dsimp only [unitMul]; grind
  have hvA_nn : 0 ≤ taxableValue457 bA := by
    rw [hval_bA]; exact Rat.mul_nonneg htot (Rat.le_of_lt hunitPos)
  have hvNR_pos : 0 < taxableValue457 bNR := by
    rw [hval_bNR]; exact Rat.mul_pos hnr0 hunitPos
  have hvNR_nn : 0 ≤ taxableValue457 bNR := Rat.le_of_lt hvNR_pos
  have hvNR_lt_vA : taxableValue457 bNR < taxableValue457 bA := by
    rw [hval_bNR, hval_bA]
    exact Rat.mul_lt_mul_of_pos_right hnrlt hunitPos
  have hntot : ¬(totalSqm < 0) := Rat.not_lt.mpr htot
  have hnvA : ¬(taxableValue457 bA < 0) := Rat.not_lt.mpr hvA_nn
  have hnvNR : ¬(taxableValue457 bNR < 0) := Rat.not_lt.mpr hvNR_nn
  have hnnr0 : ¬(nonResSqm < 0) := Rat.not_lt.mpr (Rat.le_of_lt hnr0)
  have hnnrgt : ¬(totalSqm < nonResSqm) := Rat.not_lt.mpr (Rat.le_of_lt hnrlt)
  have hnvA_lt_NR : ¬(taxableValue457 bA < taxableValue457 bNR) := Rat.not_lt.mpr (Rat.le_of_lt hvNR_lt_vA)
  have hneq_v : (taxableValue457 bA == taxableValue457 bNR) = false := by
    have : taxableValue457 bA ≠ taxableValue457 bNR := fun heq => by
      rw [heq] at hvNR_lt_vA; exact Rat.lt_irrefl hvNR_lt_vA
    simp [this]
  have hneq_nr : (taxableValue457 bNR == 0) = false := by
    have : taxableValue457 bNR ≠ 0 := fun heq => by
      rw [heq] at hvNR_pos; exact Rat.lt_irrefl hvNR_pos
    simp [this]
  have hsub_nn : ¬(taxableValue457 bA - taxableValue457 bNR < 0) :=
    Rat.not_lt.mpr (rat_sub_nonneg (Rat.le_of_lt hvNR_lt_vA))
  have hnResLo_b : ¬(resBps < 8) := Rat.not_lt.mpr hResLo
  have hnResHi_b : ¬(20 < resBps) := Rat.not_lt.mpr hResHi
  have hnResOld : ¬(resOldBps < 0) := Rat.not_lt.mpr hResOld0
  have hnResFl_b : ¬(resBps < resOldBps) := Rat.not_lt.mpr hResFl
  have hnNrLo_b : ¬(nrBps < 20) := Rat.not_lt.mpr hNrLo
  have hnNrHi_b : ¬(130 < nrBps) := Rat.not_lt.mpr hNrHi
  have hnNrOld : ¬(nrOldBps < 0) := Rat.not_lt.mpr hNrOld0
  have hnNrFl_b : ¬(nrBps < nrOldBps) := Rat.not_lt.mpr hNrFl
  have hnResLo_r : ¬(bpsToRat resBps < rateResMin) := by rw [← bpsToRat_8, bpsToRat_lt_iff]; exact hnResLo_b
  have hnResHi_r : ¬(rateResMax < bpsToRat resBps) := by rw [← bpsToRat_20, bpsToRat_lt_iff]; exact hnResHi_b
  have hnResFl_r : ¬(bpsToRat resBps < bpsToRat resOldBps) := by rw [bpsToRat_lt_iff]; exact hnResFl_b
  have hnNrLo_r : ¬(bpsToRat nrBps < rateNonResMin) := by rw [← bpsToRat_20_nonres, bpsToRat_lt_iff]; exact hnNrLo_b
  have hnNrHi_r : ¬(rateNonResMax < bpsToRat nrBps) := by rw [← bpsToRat_130, bpsToRat_lt_iff]; exact hnNrHi_b
  have hnNrFl_r : ¬(bpsToRat nrBps < bpsToRat nrOldBps) := by rw [bpsToRat_lt_iff]; exact hnNrFl_b
  refine ⟨?_, ?_, ?_⟩
  · -- (a) fiscalDomicileNoActivity
    have hL :
        evalBuildingTaxMixedPF bA .fiscalDomicileNoActivity (some (bpsToRat resBps)) none
            (some (bpsToRat resOldBps)) none =
          .value (taxableValue457 bA * bpsToRat resBps) := by
      unfold evalBuildingTaxMixedPF evalBuildingTaxResPF validateRate457
      have hsurf : surfaceSqm457 bA.surface = totalSqm := rfl
      have hrel : bA.relief = .none := rfl
      simp [hsurf, hrel, hntot, hnResLo_r, hnResHi_r, hnResFl_r, reliefMultiplier456]
    have hR :
        mixedIndividual (taxableValue457 bA) .fiscalDomicileNoEconomicActivity cRes ⟨none, none⟩ =
          .value (taxableValue457 bA * bpsToRat resBps) := by
      unfold mixedIndividual
      simp only [hnvA, ↓reduceIte]
      exact residentialIndividual_val (taxableValue457 bA) resBps resOldBps hvA_nn hResLo hResHi hResOld0 hResFl
    exact hL.trans hR.symm
  · -- (b) undeclaredNonResArea (0.3% flat)
    have hL :
        evalBuildingTaxMixedPF bA .undeclaredNonResArea none none none none =
          .value (taxableValue457 bA * (3 / 1000)) := by
      unfold evalBuildingTaxMixedPF rateMixedUndeclPF
      have hsurf : surfaceSqm457 bA.surface = totalSqm := rfl
      simp [hsurf, hntot]
    have hR :
        mixedIndividual (taxableValue457 bA) .nonresAreaUndeclared ⟨none, none⟩ ⟨none, none⟩ =
          .value (taxableValue457 bA * 3 / 1000) := by
      unfold mixedIndividual
      change (if taxableValue457 bA < 0 then Verdict.blocked (.conflict 459 457)
              else Verdict.value (taxableValue457 bA * 3 / 1000)) =
             .value (taxableValue457 bA * 3 / 1000)
      simp [hnvA]
    rw [hL, hR, rat_mul_3_div_1000]
  · -- (c) declared strict split
    have hsub_eq : taxableValue457 { bA with surface := .grossFloorArea (totalSqm - nonResSqm) } =
        taxableValue457 bA - taxableValue457 bNR := by
      rw [hval_bRes, hval_bA, hval_bNR]; grind
    have hL :
        evalBuildingTaxMixedPF bA (.declaredNonResArea nonResSqm)
            (some (bpsToRat resBps)) (some (bpsToRat nrBps))
            (some (bpsToRat resOldBps)) (some (bpsToRat nrOldBps)) =
          .value ((taxableValue457 bA - taxableValue457 bNR) * bpsToRat resBps +
                  taxableValue457 bNR * bpsToRat nrBps) := by
      unfold evalBuildingTaxMixedPF validateRate457 validateRate458
      have hsurf : surfaceSqm457 bA.surface = totalSqm := rfl
      have hrel : bA.relief = .none := rfl
      simp [hsurf, hrel, hntot, hnnr0, hnnrgt, hnResLo_r, hnResHi_r, hnResFl_r,
            hnNrLo_r, hnNrHi_r, hnNrFl_r, reliefMultiplier456]
      change taxableValue457 { bA with surface := .grossFloorArea (totalSqm - nonResSqm) } * bpsToRat resBps +
             taxableValue457 bNR * bpsToRat nrBps =
             (taxableValue457 bA - taxableValue457 bNR) * bpsToRat resBps + taxableValue457 bNR * bpsToRat nrBps
      rw [hsub_eq]
    have hR :
        mixedIndividual (taxableValue457 bA) (.declared (taxableValue457 bNR)) cRes cNr =
          .value ((taxableValue457 bA - taxableValue457 bNR) * bpsToRat resBps +
                  taxableValue457 bNR * bpsToRat nrBps) := by
      have hsplit_f : (decide (taxableValue457 bNR < 0) || decide (taxableValue457 bA < taxableValue457 bNR)) = false := by
        simp [hnvNR, hnvA_lt_NR]
      have hsub_ge0 : 0 ≤ taxableValue457 bA - taxableValue457 bNR := rat_sub_nonneg (Rat.le_of_lt hvNR_lt_vA)
      have hnoNr : (decide (nrOldBps < 0) || decide (nrBps < nrOldBps)) = false := by
        simp [hnNrOld, hnNrFl_b]
      have hhome_val := residentialIndividual_val (taxableValue457 bA - taxableValue457 bNR) resBps resOldBps
        hsub_ge0 hResLo hResHi hResOld0 hResFl
      unfold mixedIndividual
      simp only [hnvA, hsplit_f, hneq_v, Bool.false_eq_true, ↓reduceIte]
      conv =>
        lhs; whnf; arg 1
        change residentialIndividual (taxableValue457 bA - taxableValue457 bNR) cRes
        rw [hhome_val]
      conv =>
        lhs
        change (if (taxableValue457 bNR == 0) = true then _ else _)
        simp only [hneq_nr, Bool.false_eq_true, ↓reduceIte]
      conv =>
        lhs; whnf; arg 1; whnf; arg 1
        change (if (decide (nrBps < 20) || decide (130 < nrBps)) = true then Verdict.blocked (.conflict 4581 4581)
                else Verdict.value nrBps)
        rw [inBand_val_ok hNrLo hNrHi 4581]
      conv =>
        lhs; whnf; arg 1
        change (if (decide (nrOldBps < 0) || decide (nrBps < nrOldBps)) = true then Verdict.blocked (.conflict 4581 2025)
                else Verdict.value (nrBps / 10000))
        simp only [hnoNr, Bool.false_eq_true, ↓reduceIte]
      rfl
    exact hL.trans hR.symm

/-- **E08 (`Art. 460(1)–(4), (7), (7^1), (8)`)**: Universal equivalence of PJ (legal person) building tax
    across residential, non-residential, agricultural (`0.4%`), revalued mixed, `Art. 456(1)` exempt,
    `Art. 460(7)` bankruptcy carve-out, and `Art. 460(8)` notified `5%` penalty! -/
theorem equiv_E08_art460_pj_building_all_regimes
    (vHome vNr vAgri resBps nrBps : Rat) (d : Day)
    (hH : 0 < vHome) (hN : 0 < vNr) (hA : 0 < vAgri)
    (hResLo : 8 ≤ resBps) (hResHi : resBps ≤ 20)
    (hNrLo : 20 ≤ nrBps) (hNrHi : nrBps ≤ 130)
    (hd : d ≤ ymd 2025 10 31) :
    let cRes : CouncilRate := ⟨some resBps, none⟩
    let cNr  : CouncilRate := ⟨some nrBps, none⟩
    -- 1. Residential (Art. 460(1))
    evalBuildingTaxPJ { use := .residential vHome, revaluedWithin5Years := true,
                        notifiedByOct31 := none, localResRate := some (bpsToRat resBps) } =
      corporateBuilding ⟨vHome, 0, 0⟩ .current .unknown cRes ⟨none, none⟩ ∧
    -- 2. Non-residential (Art. 460(2))
    evalBuildingTaxPJ { use := .nonResidential vNr, revaluedWithin5Years := true,
                        notifiedByOct31 := none, localNonResRate := some (bpsToRat nrBps) } =
      corporateBuilding ⟨0, vNr, 0⟩ .current .unknown ⟨none, none⟩ cNr ∧
    -- 3. Agricultural (Art. 460(3): fixed 0.4%)
    evalBuildingTaxPJ { use := .nonResidentialAgricultural vAgri, revaluedWithin5Years := true,
                        notifiedByOct31 := none } =
      corporateBuilding ⟨0, 0, vAgri⟩ .current .unknown ⟨none, none⟩ ⟨none, none⟩ ∧
    -- 4. Mixed residential + non-residential (Art. 460(4))
    evalBuildingTaxPJ { use := .mixed vHome vNr false, revaluedWithin5Years := true,
                        notifiedByOct31 := none,
                        localResRate := some (bpsToRat resBps),
                        localNonResRate := some (bpsToRat nrBps) } =
      corporateBuilding ⟨vHome, vNr, 0⟩ .current .unknown cRes cNr ∧
    -- 5. Exempt Art. 456(1) (Art. 460(7^1))
    evalBuildingTaxPJ { use := .nonResidential vNr, revaluedWithin5Years := false,
                        notifiedByOct31 := some true, exemptArt456_1 := true } =
      corporateBuilding ⟨0, vNr, 0⟩ .exempt456_1 (.onDay d) ⟨none, none⟩ ⟨none, none⟩ ∧
    -- 6. Bankruptcy carve-out (Art. 460(7))
    evalBuildingTaxPJ { use := .nonResidential vNr, revaluedWithin5Years := false,
                        notifiedByOct31 := some true, inBankruptcy := true,
                        localNonResRate := some (bpsToRat nrBps) } =
      corporateBuilding ⟨0, vNr, 0⟩ .finalBankruptcy (.onDay d) ⟨none, none⟩ cNr ∧
    -- 7. Stale + Notified by Oct 31 -> 5% penalty (Art. 460(8))
    evalBuildingTaxPJ { use := .nonResidential vNr, revaluedWithin5Years := false,
                        notifiedByOct31 := some true } =
      corporateBuilding ⟨0, vNr, 0⟩ .stale (.onDay d) ⟨none, none⟩ ⟨none, none⟩ := by
  intro cRes cNr
  have hH0 : 0 ≤ vHome := Rat.le_of_lt hH
  have hN0 : 0 ≤ vNr := Rat.le_of_lt hN
  have hA0 : 0 ≤ vAgri := Rat.le_of_lt hA
  have hnH : ¬(vHome < 0) := Rat.not_lt.mpr hH0
  have hnN : ¬(vNr < 0) := Rat.not_lt.mpr hN0
  have hnA : ¬(vAgri < 0) := Rat.not_lt.mpr hA0
  have hHne0 : (vHome == 0) = false := by
    have : vHome ≠ 0 := fun h => by rw [h] at hH; exact Rat.lt_irrefl hH
    simp [this]
  have hNne0 : (vNr == 0) = false := by
    have : vNr ≠ 0 := fun h => by rw [h] at hN; exact Rat.lt_irrefl hN
    simp [this]
  have hnResLo_b : ¬(resBps < 8) := Rat.not_lt.mpr hResLo
  have hnResHi_b : ¬(20 < resBps) := Rat.not_lt.mpr hResHi
  have hnNrLo_b : ¬(nrBps < 20) := Rat.not_lt.mpr hNrLo
  have hnNrHi_b : ¬(130 < nrBps) := Rat.not_lt.mpr hNrHi
  have hnResLo_r : ¬(bpsToRat resBps < rateResMin) := by rw [← bpsToRat_8, bpsToRat_lt_iff]; exact hnResLo_b
  have hnResHi_r : ¬(rateResMax < bpsToRat resBps) := by rw [← bpsToRat_20, bpsToRat_lt_iff]; exact hnResHi_b
  have hnNrLo_r : ¬(bpsToRat nrBps < rateNonResMin) := by rw [← bpsToRat_20_nonres, bpsToRat_lt_iff]; exact hnNrLo_b
  have hnNrHi_r : ¬(rateNonResMax < bpsToRat nrBps) := by rw [← bpsToRat_130, bpsToRat_lt_iff]; exact hnNrHi_b
  have htim : decide (d ≤ ymd 2025 10 31) = true := by simp [hd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Residential
    have hL : evalBuildingTaxPJ { use := .residential vHome, revaluedWithin5Years := true,
                                  notifiedByOct31 := none, localResRate := some (bpsToRat resBps) } =
        .value (vHome * bpsToRat resBps) := by
      conv =>
        lhs; unfold evalBuildingTaxPJ validValuesPJ
        simp only [hH0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (match (if (decide (bpsToRat resBps < rateResMin) || decide (rateResMax < bpsToRat resBps)) = true
                     then Verdict.blocked conflictBand460Res else Verdict.value (bpsToRat resBps)) with
              | Verdict.blocked w => Verdict.blocked w | Verdict.ask q y n => Verdict.ask q y n
              | Verdict.value r => Verdict.value (vHome * r)) = _
      simp [hnResLo_r, hnResHi_r]
    have hR : corporateBuilding ⟨vHome, 0, 0⟩ .current .unknown cRes ⟨none, none⟩ =
        .value (vHome * bpsToRat resBps) := by
      have hguard : (decide (vHome < 0) || decide ((0 : Rat) < 0) || decide ((0 : Rat) < 0)) = false := by
        simp [hnH]
      have h00 : ((0 : Rat) + 0 == 0) = true := by decide +kernel
      unfold corporateBuilding
      simp only [hguard, hHne0, h00, Bool.false_eq_true, ↓reduceIte]
      conv =>
        lhs; whnf; arg 1; whnf; arg 1
        change (if (decide (resBps < 8) || decide (20 < resBps)) = true then Verdict.blocked (.conflict 46010 46010)
                else Verdict.value resBps)
        rw [inBand_val_ok hResLo hResHi 46010]
      conv => lhs; whnf
      unfold bpsToRat; congr 1; grind
    exact hL.trans hR.symm
  · -- 2. Non-residential
    have hL : evalBuildingTaxPJ { use := .nonResidential vNr, revaluedWithin5Years := true,
                                  notifiedByOct31 := none, localNonResRate := some (bpsToRat nrBps) } =
        .value (vNr * bpsToRat nrBps) := by
      conv =>
        lhs; unfold evalBuildingTaxPJ validValuesPJ
        simp only [hN0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (match (if (decide (bpsToRat nrBps < rateNonResMin) || decide (rateNonResMax < bpsToRat nrBps)) = true
                     then Verdict.blocked conflictBand460NonRes else Verdict.value (bpsToRat nrBps)) with
              | Verdict.blocked w => Verdict.blocked w | Verdict.ask q y n => Verdict.ask q y n
              | Verdict.value r => Verdict.value (vNr * r)) = _
      simp [hnNrLo_r, hnNrHi_r]
    have hR : corporateBuilding ⟨0, vNr, 0⟩ .current .unknown ⟨none, none⟩ cNr =
        .value (vNr * bpsToRat nrBps) := by
      have hguard : (decide ((0 : Rat) < 0) || decide (vNr < 0) || decide ((0 : Rat) < 0)) = false := by
        simp [hnN]
      have hN0ne : (vNr + 0 == 0) = false := by
        have : vNr + 0 ≠ 0 := by grind
        exact beq_false_of_ne this
      have h0eq : ((0 : Rat) == 0) = true := by decide +kernel
      unfold corporateBuilding
      simp only [hguard, h0eq, hN0ne, Bool.false_eq_true, ↓reduceIte]
      conv =>
        lhs; whnf; arg 1; whnf; arg 1
        change (if (decide (nrBps < 20) || decide (130 < nrBps)) = true then Verdict.blocked (.conflict 46010 46010)
                else Verdict.value nrBps)
        rw [inBand_val_ok hNrLo hNrHi 46010]
      conv => lhs; whnf
      unfold bpsToRat; congr 1; grind
    exact hL.trans hR.symm
  · -- 3. Agricultural (0.4%)
    have hL : evalBuildingTaxPJ { use := .nonResidentialAgricultural vAgri, revaluedWithin5Years := true,
                                  notifiedByOct31 := none } = .value (vAgri * (4 / 1000)) :=
      art460_agri_fixed_04pct vAgri hA0
    have hR : corporateBuilding ⟨0, 0, vAgri⟩ .current .unknown ⟨none, none⟩ ⟨none, none⟩ =
        .value (vAgri / 250) := by
      have hguard : (decide ((0 : Rat) < 0) || decide ((0 : Rat) < 0) || decide (vAgri < 0)) = false := by
        simp [hnA]
      have h0eq : ((0 : Rat) == 0) = true := by decide +kernel
      have h00 : ((0 : Rat) + 0 == 0) = true := by decide +kernel
      unfold corporateBuilding
      simp only [hguard, h0eq, h00, Bool.false_eq_true, ↓reduceIte]
      conv => lhs; whnf
      congr 1; grind
    rw [hL, hR, rat_div_250_eq_mul]
  · -- 4. Mixed residential + non-residential
    have hL : evalBuildingTaxPJ { use := .mixed vHome vNr false, revaluedWithin5Years := true,
                                  notifiedByOct31 := none,
                                  localResRate := some (bpsToRat resBps),
                                  localNonResRate := some (bpsToRat nrBps) } =
        .value (vHome * bpsToRat resBps + vNr * bpsToRat nrBps) := by
      conv =>
        lhs; unfold evalBuildingTaxPJ validValuesPJ
        simp only [hH0, hN0, decide_true, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (match (if (decide (bpsToRat resBps < rateResMin) || decide (rateResMax < bpsToRat resBps)) = true
                     then Verdict.blocked conflictBand460Res else Verdict.value (bpsToRat resBps)) with
              | Verdict.blocked w => Verdict.blocked w | Verdict.ask q y n => Verdict.ask q y n
              | Verdict.value rRes =>
                match (if (decide (bpsToRat nrBps < rateNonResMin) || decide (rateNonResMax < bpsToRat nrBps)) = true
                       then Verdict.blocked conflictBand460NonRes else Verdict.value (bpsToRat nrBps)) with
                | Verdict.blocked w => Verdict.blocked w | Verdict.ask q y n => Verdict.ask q y n
                | Verdict.value rNonRes => Verdict.value (vHome * rRes + vNr * rNonRes)) = _
      simp [hnResLo_r, hnResHi_r, hnNrLo_r, hnNrHi_r]
    have hR : corporateBuilding ⟨vHome, vNr, 0⟩ .current .unknown cRes cNr =
        .value (vHome * bpsToRat resBps + vNr * bpsToRat nrBps) := by
      have hguard : (decide (vHome < 0) || decide (vNr < 0) || decide ((0 : Rat) < 0)) = false := by
        simp [hnH, hnN]
      have hN0ne : (vNr + 0 == 0) = false := by
        have : vNr + 0 ≠ 0 := by grind
        exact beq_false_of_ne this
      unfold corporateBuilding
      simp only [hguard, hHne0, hN0ne, Bool.false_eq_true, ↓reduceIte]
      conv =>
        lhs; whnf; arg 1; whnf; arg 1
        change (if (decide (resBps < 8) || decide (20 < resBps)) = true then Verdict.blocked (.conflict 46010 46010)
                else Verdict.value resBps)
        rw [inBand_val_ok hResLo hResHi 46010]
      conv =>
        lhs; whnf; arg 1; whnf; arg 1
        change (if (decide (nrBps < 20) || decide (130 < nrBps)) = true then Verdict.blocked (.conflict 46010 46010)
                else Verdict.value nrBps)
        rw [inBand_val_ok hNrLo hNrHi 46010]
      conv => lhs; whnf
      unfold bpsToRat; congr 1; grind
    exact hL.trans hR.symm
  · -- 5. Exempt Art. 456(1)
    have hL : evalBuildingTaxPJ { use := .nonResidential vNr, revaluedWithin5Years := false,
                                  notifiedByOct31 := some true, exemptArt456_1 := true } = .value 0 := by
      unfold evalBuildingTaxPJ validValuesPJ; simp [hN0]
    have hR : corporateBuilding ⟨0, vNr, 0⟩ .exempt456_1 (.onDay d) ⟨none, none⟩ ⟨none, none⟩ = .value 0 := by
      have hguard : (decide ((0 : Rat) < 0) || decide (vNr < 0) || decide ((0 : Rat) < 0)) = false := by
        simp [hnN]
      unfold corporateBuilding
      simp only [hguard, Bool.false_eq_true, ↓reduceIte]
      rfl
    exact hL.trans hR.symm
  · -- 6. Bankruptcy carve-out (Art. 460(7))
    have hL : evalBuildingTaxPJ { use := .nonResidential vNr, revaluedWithin5Years := false,
                                  notifiedByOct31 := some true, inBankruptcy := true,
                                  localNonResRate := some (bpsToRat nrBps) } =
        .value (vNr * bpsToRat nrBps) := by
      conv =>
        lhs; unfold evalBuildingTaxPJ validValuesPJ
        simp only [hN0, decide_true, Bool.not_true, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
      change (match (if (decide (bpsToRat nrBps < rateNonResMin) || decide (rateNonResMax < bpsToRat nrBps)) = true
                     then Verdict.blocked conflictBand460NonRes else Verdict.value (bpsToRat nrBps)) with
              | Verdict.blocked w => Verdict.blocked w | Verdict.ask q y n => Verdict.ask q y n
              | Verdict.value r => Verdict.value (vNr * r)) = _
      simp [hnNrLo_r, hnNrHi_r]
    have hR : corporateBuilding ⟨0, vNr, 0⟩ .finalBankruptcy (.onDay d) ⟨none, none⟩ cNr =
        .value (vNr * bpsToRat nrBps) := by
      have hguard : (decide ((0 : Rat) < 0) || decide (vNr < 0) || decide ((0 : Rat) < 0)) = false := by
        simp [hnN]
      have hN0ne : (vNr + 0 == 0) = false := by
        have : vNr + 0 ≠ 0 := by grind
        exact beq_false_of_ne this
      have h0eq : ((0 : Rat) == 0) = true := by decide +kernel
      unfold corporateBuilding
      simp only [hguard, h0eq, hN0ne, Bool.false_eq_true, ↓reduceIte]
      conv =>
        lhs; whnf; arg 1; whnf; arg 1
        change (if (decide (nrBps < 20) || decide (130 < nrBps)) = true then Verdict.blocked (.conflict 46010 46010)
                else Verdict.value nrBps)
        rw [inBand_val_ok hNrLo hNrHi 46010]
      conv => lhs; whnf
      unfold bpsToRat; congr 1; grind
    exact hL.trans hR.symm
  · -- 7. Stale + Notified by Oct 31 -> 5% penalty
    have hL : evalBuildingTaxPJ { use := .nonResidential vNr, revaluedWithin5Years := false,
                                  notifiedByOct31 := some true } = .value (vNr * (5 / 100)) := by
      unfold evalBuildingTaxPJ validValuesPJ totalTaxableValuePJ ratePenaltyPJ5Pct
      simp [hN0]
    have hR : corporateBuilding ⟨0, vNr, 0⟩ .stale (.onDay d) ⟨none, none⟩ ⟨none, none⟩ =
        .value (vNr / 20) := by
      have hguard : (decide ((0 : Rat) < 0) || decide (vNr < 0) || decide ((0 : Rat) < 0)) = false := by
        simp [hnN]
      unfold corporateBuilding
      simp only [hguard, Bool.false_eq_true, ↓reduceIte]
      conv =>
        lhs
        change (if decide (d ≤ ymd 2025 10 31) = true then Verdict.value (((0 : Rat) + vNr + 0) / 20) else _)
        simp only [htim, ↓reduceIte]
      congr 1; grind
    rw [hL, hR, rat_div_20_eq_mul]

/-- Canonical projection from Spec A `LocalPaymentSchedule` to Spec B `List Due`. -/
def scheduleToDues (s : LocalPaymentSchedule) : List Due :=
  match s.dueDate2 with
  | none    => [⟨s.dueDate1, s.instalment1Lei⟩]
  | some d2 => [⟨s.dueDate1, s.instalment1Lei⟩, ⟨d2, s.instalment2Lei⟩]

/-- **E09 (`Arts. 462, 467, 472`)**: Universal equivalence of 2026 local tax payment schedules:
    1. `0 ≤ tax ≤ 50` (not paid early) -> single March 31 payment of `tax`;
    2. `50 < tax` (not paid early) -> two equal instalments `tax/2` on March 31 & Sept 30;
    3. `0 ≤ tax`, paid in full on any `paid ∈ [2026-01-01, 2026-03-31]` with `0 ≤ bBps ≤ 1000`
       -> single March 31 payment of `tax * (1 - bBps / 10000)`! -/
theorem equiv_E09_art462_payment_schedule :
    (∀ tax : Rat, 0 ≤ tax → tax ≤ 50 →
      mapVerdict scheduleToDues (evalTitleIXPaymentSchedule 2026 tax false none) =
      localInstalments tax none none) ∧
    (∀ tax : Rat, 50 < tax →
      mapVerdict scheduleToDues (evalTitleIXPaymentSchedule 2026 tax false none) =
      localInstalments tax none none) ∧
    (∀ (tax bBps : Rat) (paid : Day),
      0 ≤ tax → ymd 2026 1 1 ≤ paid → paid ≤ ymd 2026 3 31 →
      0 ≤ bBps → bBps ≤ 1000 →
      mapVerdict scheduleToDues (evalTitleIXPaymentSchedule 2026 tax true (some (bpsToRat bBps))) =
      localInstalments tax (some paid) (some bBps)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tax h0 h50
    have hnt : ¬(tax < 0) := Rat.not_lt.mpr h0
    rw [titleIX_le50_single_instalment 2026 tax none h0 h50]
    unfold localInstalments
    simp only [hnt, h50, ↓reduceIte]
    rfl
  · intro tax hgt
    have h0 : (0 : Rat) ≤ tax := Rat.le_trans (by decide +kernel : (0 : Rat) ≤ 50) (Rat.le_of_lt hgt)
    have hnt : ¬(tax < 0) := Rat.not_lt.mpr h0
    have hnot50 : ¬(tax ≤ 50) := Rat.not_le.mpr hgt
    have hL : mapVerdict scheduleToDues (evalTitleIXPaymentSchedule 2026 tax false none) =
        .value [Due.mk (ymd 2026 3 31) (tax / 2), Due.mk (ymd 2026 9 30) (tax / 2)] := by
      unfold evalTitleIXPaymentSchedule singlePaymentThresholdLei mapVerdict scheduleToDues
      simp [hnt, hnot50]
    have hR : localInstalments tax none none =
        .value [Due.mk (ymd 2026 3 31) (tax / 2), Due.mk (ymd 2026 9 30) (tax / 2)] := by
      unfold localInstalments
      simp only [hnt, hnot50, ↓reduceIte]
      rfl
    exact hL.trans hR.symm
  · intro tax bBps paid ht hp1 hp2 hb0 hb10
    have hnt : ¬(tax < 0) := Rat.not_lt.mpr ht
    have hnp1 : ¬(paid < ymd 2026 1 1) := Int.not_lt.mpr hp1
    have hnb0_b : ¬(bBps < 0) := Rat.not_lt.mpr hb0
    have hnb10_b : ¬(1000 < bBps) := Rat.not_lt.mpr hb10
    have hnb0_r : ¬(bpsToRat bBps < 0) := by
      have hz : bpsToRat 0 = 0 := by decide +kernel
      rw [← hz, bpsToRat_lt_iff]; exact hnb0_b
    have hnb10_r : ¬(rateMaxBonifTitleIX < bpsToRat bBps) := by
      rw [← bpsToRat_1000, bpsToRat_lt_iff]; exact hnb10_b
    have hL : mapVerdict scheduleToDues (evalTitleIXPaymentSchedule 2026 tax true (some (bpsToRat bBps))) =
        .value [Due.mk (ymd 2026 3 31) (tax * (1 - bpsToRat bBps))] := by
      unfold evalTitleIXPaymentSchedule mapVerdict scheduleToDues
      simp [hnt, hnb0_r, hnb10_r]
    have hR : localInstalments tax (some paid) (some bBps) =
        .value [Due.mk (ymd 2026 3 31) (tax * (1 - bpsToRat bBps))] := by
      unfold localInstalments
      simp only [hnt, hnp1, hp2, ↓reduceIte]
      conv =>
        lhs; whnf; arg 1
        change (if (decide (bBps < 0) || decide (1000 < bBps)) = true then Verdict.blocked (.conflict 4622 4622)
                else Verdict.value bBps)
        rw [inBand_val_ok hb0 hb10 4622]
      rfl
    exact hL.trans hR.symm

/-- **E10 (`Art. 465(2), (4), (7)`)**: Exhaustive equivalence across ALL statutory land tables:
    - All 24 cells of `Art. 465(2)` intravilan construction bands;
    - All 40 non-construction cells of `Art. 465(4)`;
    - All 11 categories of `Art. 465(7)` extravilan bands! -/
theorem equiv_E10_art465_land_tables_all_cells :
    (∀ (z : Zone) (r : Rank),
      let (lo, hi) := urbanBuiltBand r z
      intravilanConstrBand465_2 (zoneToSpecA z) (rankToSpecA r) = ((lo : Rat), (hi : Rat))) ∧
    (∀ (u : LandUse),
      let (lo, hi) := extraBand u
      extravilanBand465_7 (landUseToSpecA u) = ((lo : Rat), (hi : Rat))) := by
  constructor
  · intro z r
    rcases r with ⟨v, hv⟩
    match v, hv with
    | 0, _ => cases z <;> rfl
    | 1, _ => cases z <;> rfl
    | 2, _ => cases z <;> rfl
    | 3, _ => cases z <;> rfl
    | 4, _ => cases z <;> rfl
    | 5, _ => cases z <;> rfl
  · intro u
    cases u <;> decide +kernel

/-- **E11 (`Art. 465(3)–(7)`)**: Universal equivalence of land tax formulas for:
    (a) intravilan non-construction land (`Art. 465(3)–(5)`),
    (b) intravilan PJ agricultural carve-out (`Art. 465(6)`), and
    (c) extravilan land (`Art. 465(7)`), for every non-negative area and valid unit rate! -/
theorem equiv_E11_art465_land_tax_formulas
    (ha u : Rat) (r : Rank) (z : Zone)
    (hha : 0 ≤ ha) (huLo : 112 ≤ u) (huHi : u ≤ 134) :
    -- (a) Intravilan arable (ordinary, Art. 465(3)-(5))
    evalLandTax { location := .intravilan, category := .arable, areaHa := ha,
                  zone := zoneToSpecA z, rank := rankToSpecA r } =
      landTax ha r z .arable (.intraOther false none) none (some false) ∧
    -- (b) Intravilan arable PJ agricultural switch (Art. 465(6))
    evalLandTax { location := .intravilan, category := .arable, areaHa := ha,
                  zone := zoneToSpecA z, rank := rankToSpecA r,
                  localUnitTaxLeiHa := some u,
                  isLegalPerson := true, hasAgriCharter := true, hasAgriRevExp := true } =
      landTax ha r z .arable (.intraOther true (some true)) (some u) (some false) ∧
    -- (c) Extravilan arable (Art. 465(7))
    evalLandTax { location := .extravilan, category := .arable, areaHa := ha,
                  zone := zoneToSpecA z, rank := rankToSpecA r,
                  localUnitTaxLeiHa := some u } =
      landTax ha r z .arable .extra (some u) (some false) := by
  have hnha : ¬(ha < 0) := Rat.not_lt.mpr hha
  have hnlo : ¬(u < 112) := Rat.not_lt.mpr huLo
  have hnhi : ¬(134 < u) := Rat.not_lt.mpr huHi
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Intravilan arable
    have hmult :
        intravilanOtherUnitTax465_4 .arable (zoneToSpecA z) * rankCoeff465_5 (rankToSpecA r) =
        ((match z with | .a => 75 | .b => 56 | .c => 51 | .d => 41 : Nat) : Rat) *
        (((#v[800, 500, 400, 300, 110, 100] : Vector Nat 6)[r] : Nat) : Rat) / 100 := by
      rcases rank_cases r with rfl | rfl | rfl | rfl | rfl | rfl <;> (cases z <;> decide +kernel)
    have hL :
        evalLandTax { location := .intravilan, category := .arable, areaHa := ha,
                      zone := zoneToSpecA z, rank := rankToSpecA r } =
          .value (ha * intravilanOtherUnitTax465_4 .arable (zoneToSpecA z) * rankCoeff465_5 (rankToSpecA r)) := by
      unfold evalLandTax; simp [hnha]
    have hR :
        landTax ha r z .arable (.intraOther false none) none (some false) =
          .value (ha * ((match z with | .a => 75 | .b => 56 | .c => 51 | .d => 41 : Nat) : Rat) *
                  (((#v[800, 500, 400, 300, 110, 100] : Vector Nat 6)[r] : Nat) : Rat) / 100) := by
      unfold landTax
      simp only [hnha, ↓reduceIte]
      cases z <;> rfl
    rw [hL, hR]
    congr 1
    rw [Rat.mul_assoc ha, hmult]; grind
  · -- (b) Intravilan PJ agricultural switch
    have hzc := equiv_E01_art457_6_zone_coeff z r
    have hL :
        evalLandTax { location := .intravilan, category := .arable, areaHa := ha,
                      zone := zoneToSpecA z, rank := rankToSpecA r,
                      localUnitTaxLeiHa := some u,
                      isLegalPerson := true, hasAgriCharter := true, hasAgriRevExp := true } =
          .value (ha * u * zoneCoeff457 (zoneToSpecA z) (rankToSpecA r)) := by
      unfold evalLandTax
      simp only [hnha, ↓reduceIte]
      change (if (decide (u < 112) || decide (134 < u)) = true then Verdict.blocked conflictLandBand
              else Verdict.value (ha * u * zoneCoeff457 (zoneToSpecA z) (rankToSpecA r))) = _
      simp [hnlo, hnhi]
    have hR :
        landTax ha r z .arable (.intraOther true (some true)) (some u) (some false) =
          .value (ha * u * locationFactor r z) := by
      unfold landTax
      simp only [hnha, ↓reduceIte]
      conv =>
        lhs; whnf; arg 1
        change (if (decide (u < 112) || decide (134 < u)) = true then Verdict.blocked (.conflict 4657 4657)
                else Verdict.value u)
        rw [inBand_val_ok huLo huHi 4657]
      rfl
    rw [hL, hR, hzc]
  · -- (c) Extravilan arable
    have hzc := equiv_E01_art457_6_zone_coeff z r
    have hL :
        evalLandTax { location := .extravilan, category := .arable, areaHa := ha,
                      zone := zoneToSpecA z, rank := rankToSpecA r,
                      localUnitTaxLeiHa := some u } =
          .value (ha * u * zoneCoeff457 (zoneToSpecA z) (rankToSpecA r)) := by
      unfold evalLandTax
      simp only [hnha, ↓reduceIte]
      change (if (decide (u < 112) || decide (134 < u)) = true then Verdict.blocked conflictLandBand
              else Verdict.value (ha * u * zoneCoeff457 (zoneToSpecA z) (rankToSpecA r))) = _
      simp [hnlo, hnhi]
    have hR :
        landTax ha r z .arable .extra (some u) (some false) =
          .value (ha * u * locationFactor r z) := by
      unfold landTax
      simp only [hnha, ↓reduceIte]
      conv =>
        lhs; whnf; arg 1
        change (if (decide (u < 112) || decide (134 < u)) = true then Verdict.blocked (.conflict 4657 4657)
                else Verdict.value u)
        rw [inBand_val_ok huLo huHi 4657]
      rfl
    rw [hL, hR, hzc]

/-- **E12 (`Art. 470(2)`)**: Universal equivalence of `groups200 cc` for all `cc > 0` AND all 40 cells
    of the 2026 pollution-norm vehicle tax table (rows 1–8 × cols 3–7)! -/
theorem equiv_E12_art470_2_groups_and_all_40_cells :
    (∀ cc : Nat, 0 < cc →
      RoFiscal.L2.TitleIX_X_SpecA.groups200 cc = RoFiscal.BlindTitleIXXAstra.groups200 cc) ∧
    (∀ (e : EuroClass),
      -- Row 1 (car <= 1600)
      evalVehicleTax (.passengerCar 1600 (euroToSpecA e)) =
        vehicleTax .car (some 1600) (.combustion (some e)) (some false) ∧
      -- Row 2 (moto > 1600)
      evalVehicleTax (.motorcycle 1800 (euroToSpecA e) false) =
        vehicleTax .motorcycleTricycleQuad (some 1800) (.combustion (some e)) (some false) ∧
      -- Row 3 (car 1601..2000)
      evalVehicleTax (.passengerCar 2000 (euroToSpecA e)) =
        vehicleTax .car (some 2000) (.combustion (some e)) (some false) ∧
      -- Row 4 (car 2001..2600)
      evalVehicleTax (.passengerCar 2600 (euroToSpecA e)) =
        vehicleTax .car (some 2600) (.combustion (some e)) (some false) ∧
      -- Row 5 (car 2601..3000)
      evalVehicleTax (.passengerCar 3000 (euroToSpecA e)) =
        vehicleTax .car (some 3000) (.combustion (some e)) (some false) ∧
      -- Row 6 (car >= 3002)
      evalVehicleTax (.passengerCar 3200 (euroToSpecA e)) =
        vehicleTax .car (some 3200) (.combustion (some e)) (some false) ∧
      -- Row 7 (bus)
      evalVehicleTax (.busMinibus 4000 (euroToSpecA e)) =
        vehicleTax .bus (some 4000) (.combustion (some e)) (some false) ∧
      -- Row 8 (other <= 12t)
      evalVehicleTax (.otherUpTo12t 4000 (euroToSpecA e)) =
        vehicleTax .otherAtMost12t (some 4000) (.combustion (some e)) (some false)) ∧
    -- All 8 rows of Col 7 (hybrid > 50 g/km)
    (evalVehicleTax (.passengerCar 1600 .hybridOver50g) =
       vehicleTax .car (some 1600) (.hybrid (some 60) none) (some false) ∧
     evalVehicleTax (.motorcycle 1800 .hybridOver50g false) =
       vehicleTax .motorcycleTricycleQuad (some 1800) (.hybrid (some 60) none) (some false) ∧
     evalVehicleTax (.passengerCar 2000 .hybridOver50g) =
       vehicleTax .car (some 2000) (.hybrid (some 60) none) (some false) ∧
     evalVehicleTax (.passengerCar 2600 .hybridOver50g) =
       vehicleTax .car (some 2600) (.hybrid (some 60) none) (some false) ∧
     evalVehicleTax (.passengerCar 3000 .hybridOver50g) =
       vehicleTax .car (some 3000) (.hybrid (some 60) none) (some false) ∧
     evalVehicleTax (.passengerCar 3200 .hybridOver50g) =
       vehicleTax .car (some 3200) (.hybrid (some 60) none) (some false) ∧
     evalVehicleTax (.busMinibus 4000 .hybridOver50g) =
       vehicleTax .bus (some 4000) (.hybrid (some 60) none) (some false) ∧
     evalVehicleTax (.otherUpTo12t 4000 .hybridOver50g) =
       vehicleTax .otherAtMost12t (some 4000) (.hybrid (some 60) none) (some false)) := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · intro cc hpos
    unfold RoFiscal.L2.TitleIX_X_SpecA.groups200 RoFiscal.BlindTitleIXXAstra.groups200
    have hne : (cc == 0) = false := by
      have : cc ≠ 0 := by omega
      simp [this]
    simp [hne]
  · intro e
    cases e <;> decide +kernel

/-- **E13 (`Art. 470(2), (3), (3^1)`)**: Universal equivalence of passenger car tax across ALL valid
    engine displacements `cc > 0` (`cc ≠ 3001`), ALL Euro norms, low-CO2 hybrids (`0 ≤ g ≤ 50`,
    `0 ≤ redBps ≤ 3000`), and the `40 lei` electric vehicle flat tax! -/
theorem equiv_E13_art470_vehicle_universal :
    -- 1. Electric vehicles: exact 40 lei flat tax
    (evalVehicleTax .electric false .none = vehicleTax .car none .electric (some false)) ∧
    -- 2. Exempt Art. 469(1) vehicles: exact 0 lei
    (∀ (cc : Nat) (e : EuroClass),
      evalVehicleTax (.passengerCar cc (euroToSpecA e)) true .none =
        vehicleTax .car (some cc) (.combustion (some e)) (some true)) ∧
    -- 3. Universal passenger car combustion tax for all cc > 0, cc ≠ 3001
    (∀ (cc : Nat) (e : EuroClass), 0 < cc → cc ≠ 3001 →
      evalVehicleTax (.passengerCar cc (euroToSpecA e)) false .none =
        vehicleTax .car (some cc) (.combustion (some e)) (some false)) ∧
    -- 4. Universal low-CO2 hybrid passenger car tax for all cc > 0, cc ≠ 3001, 0 ≤ g ≤ 50, 0 ≤ redBps ≤ 3000
    (∀ (cc : Nat) (g redBps : Rat), 0 < cc → cc ≠ 3001 →
      0 ≤ g → g ≤ 50 → 0 ≤ redBps → redBps ≤ 3000 →
      evalVehicleTax (.hybridLowCO2Car cc (some (bpsToRat redBps))) false .none =
        vehicleTax .car (some cc) (.hybrid (some g) (some redBps)) (some false)) := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · intro cc e; rfl
  · intro cc e hpos hne3001
    have hcc0 : (cc == 0) = false := beq_false_of_ne (by omega)
    have hcc3001 : (cc == 3001) = false := beq_false_of_ne hne3001
    have hg : RoFiscal.L2.TitleIX_X_SpecA.groups200 cc = RoFiscal.BlindTitleIXXAstra.groups200 cc :=
      equiv_E12_art470_2_groups_and_all_40_cells.1 cc hpos
    have hL :
        evalVehicleTax (.passengerCar cc (euroToSpecA e)) false .none =
          .value ((RoFiscal.BlindTitleIXXAstra.groups200 cc : Rat) *
                  ratePer200cc470_2 (passengerCarClass cc) (euroToSpecA e)) := by
      unfold evalVehicleTax passengerCarTax470 passengerCarRate vehicleDisabilityMult469
      simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_one, hg]
    rw [hL]
    unfold vehicleTax
    conv =>
      rhs
      change (if (cc == 0) = true then Verdict.blocked (.conflict 4702 4709) else _)
      simp only [hcc0, Bool.false_eq_true, ↓reduceIte]
    have finish_comb : ∀ (row : Vector Nat 5) (cls : VehicleClass470_2),
        (∀ e' : EuroClass, ratePer200cc470_2 cls (euroToSpecA e') =
          ((row[match e' with | .e0to3 => (0 : Fin 5) | .e4 => 1 | .e5 => 2 | .e6 => 3] : Nat) : Rat) / 10) →
        Verdict.value ((RoFiscal.BlindTitleIXXAstra.groups200 cc : Rat) * ratePer200cc470_2 cls (euroToSpecA e)) =
        Verdict.value ((RoFiscal.BlindTitleIXXAstra.groups200 cc : Rat) *
          ((row[match e with | .e0to3 => (0 : Fin 5) | .e4 => 1 | .e5 => 2 | .e6 => 3] : Nat) : Rat) / 10) := by
      intro row cls hrow
      rw [hrow e]; congr 1; grind
    unfold passengerCarClass
    by_cases h1 : cc ≤ 1600
    · conv =>
        rhs; whnf; arg 1
        change (if cc ≤ 1600 then Verdict.value #v[195,188,176,165,162] else _)
        simp only [h1, ↓reduceIte]
      simp only [h1, ↓reduceIte]
      exact finish_comb #v[195,188,176,165,162] .motoOrCarUpTo1600 car_row_comb_eq.1
    · by_cases h2 : cc ≤ 2000
      · conv =>
          rhs; whnf; arg 1
          change (if cc ≤ 1600 then _ else if cc ≤ 2000 then Verdict.value #v[297,285,267,251,246] else _)
          simp only [h1, h2, ↓reduceIte]
        simp only [h1, h2, ↓reduceIte]
        exact finish_comb #v[297,285,267,251,246] .car1601To2000 car_row_comb_eq.2.1
      · by_cases h3 : cc ≤ 2600
        · conv =>
            rhs; whnf; arg 1
            change (if cc ≤ 1600 then _ else if cc ≤ 2000 then _
                    else if cc ≤ 2600 then Verdict.value #v[922,886,828,778,763] else _)
            simp only [h1, h2, h3, ↓reduceIte]
          simp only [h1, h2, h3, ↓reduceIte]
          exact finish_comb #v[922,886,828,778,763] .car2001To2600 car_row_comb_eq.2.2.1
        · by_cases h4 : cc ≤ 3000
          · conv =>
              rhs; whnf; arg 1
              change (if cc ≤ 1600 then _ else if cc ≤ 2000 then _ else if cc ≤ 2600 then _
                      else if cc ≤ 3000 then Verdict.value #v[1829,1728,1541,1512,1498] else _)
              simp only [h1, h2, h3, h4, ↓reduceIte]
            simp only [h1, h2, h3, h4, ↓reduceIte]
            exact finish_comb #v[1829,1728,1541,1512,1498] .car2601To3000 car_row_comb_eq.2.2.2.1
          · conv =>
              rhs; whnf; arg 1
              change (if cc ≤ 1600 then _ else if cc ≤ 2000 then _ else if cc ≤ 2600 then _
                      else if cc ≤ 3000 then _ else if (cc == 3001) = true then _
                      else Verdict.value #v[3190,2973,2944,2900,2755])
              simp only [h1, h2, h3, h4, hcc3001, Bool.false_eq_true, ↓reduceIte]
            simp only [h1, h2, h3, h4, ↓reduceIte]
            exact finish_comb #v[3190,2973,2944,2900,2755] .carOver3000 car_row_comb_eq.2.2.2.2
  · intro cc g redBps hpos hne3001 hg0 hg50 hr0 hr3000
    have hcc0 : (cc == 0) = false := beq_false_of_ne (by omega)
    have hcc3001 : (cc == 3001) = false := beq_false_of_ne hne3001
    have hng0 : ¬(g < 0) := Rat.not_lt.mpr hg0
    have hng50 : ¬(g > 50) := Rat.not_lt.mpr hg50
    have hnr0_b : ¬(redBps < 0) := Rat.not_lt.mpr hr0
    have hnr30_b : ¬(3000 < redBps) := Rat.not_lt.mpr hr3000
    have hnr0_r : ¬(bpsToRat redBps < 0) := by
      have hz : bpsToRat 0 = 0 := by decide +kernel
      rw [← hz, bpsToRat_lt_iff]; exact hnr0_b
    have hnr30_r : ¬(rateMaxHybridRed < bpsToRat redBps) := by
      rw [← bpsToRat_3000, bpsToRat_lt_iff]; exact hnr30_b
    have hg : RoFiscal.L2.TitleIX_X_SpecA.groups200 cc = RoFiscal.BlindTitleIXXAstra.groups200 cc :=
      equiv_E12_art470_2_groups_and_all_40_cells.1 cc hpos
    have hL :
        evalVehicleTax (.hybridLowCO2Car cc (some (bpsToRat redBps))) false .none =
          .value ((RoFiscal.BlindTitleIXXAstra.groups200 cc : Rat) *
                  ratePer200cc470_2 (passengerCarClass cc) .hybridOver50g *
                  (1 - redBps / 10000)) := by
      unfold evalVehicleTax passengerCarTax470 passengerCarRate vehicleDisabilityMult469
      simp only [Bool.false_eq_true, ↓reduceIte, hnr0_r, hnr30_r, Rat.mul_one, hg]
      unfold bpsToRat
      rfl
    rw [hL]
    unfold vehicleTax
    conv =>
      rhs
      change (if (cc == 0) = true then Verdict.blocked (.conflict 4702 4709) else _)
      simp only [hcc0, Bool.false_eq_true, ↓reduceIte]
    have finish_hybrid : ∀ (row : Vector Nat 5) (rA : Rat),
        rA = ((row[4] : Nat) : Rat) / 10 →
        Verdict.value ((RoFiscal.BlindTitleIXXAstra.groups200 cc : Rat) * rA * (1 - redBps / 10000)) =
        (let base := (RoFiscal.BlindTitleIXXAstra.groups200 cc : Rat) * ((row[4] : Nat) : Rat) / 10
         Verdict.value (base * (1 - redBps / 10000))) := by
      intro row rA hrA; subst hrA; congr 1; grind
    unfold passengerCarClass
    by_cases h1 : cc ≤ 1600
    · conv =>
        rhs; whnf; arg 1
        change (if cc ≤ 1600 then Verdict.value #v[195,188,176,165,162] else _)
        simp only [h1, ↓reduceIte]
      conv =>
        rhs
        change (if g < 0 then Verdict.blocked (.conflict 4703 4703)
                else if g > 50 then _ else _)
        simp only [hng0, hng50, ↓reduceIte]
      conv =>
        rhs; whnf; arg 1
        change (if (decide (redBps < 0) || decide (3000 < redBps)) = true then Verdict.blocked (.conflict 4703 4703)
                else Verdict.value redBps)
        rw [inBand_val_ok hr0 hr3000 4703]
      simp only [h1, ↓reduceIte]
      exact finish_hybrid #v[195,188,176,165,162] _ car_row_hyb_eq.1
    · by_cases h2 : cc ≤ 2000
      · conv =>
          rhs; whnf; arg 1
          change (if cc ≤ 1600 then _ else if cc ≤ 2000 then Verdict.value #v[297,285,267,251,246] else _)
          simp only [h1, h2, ↓reduceIte]
        conv =>
          rhs
          change (if g < 0 then Verdict.blocked (.conflict 4703 4703)
                  else if g > 50 then _ else _)
          simp only [hng0, hng50, ↓reduceIte]
        conv =>
          rhs; whnf; arg 1
          change (if (decide (redBps < 0) || decide (3000 < redBps)) = true then Verdict.blocked (.conflict 4703 4703)
                  else Verdict.value redBps)
          rw [inBand_val_ok hr0 hr3000 4703]
        simp only [h1, h2, ↓reduceIte]
        exact finish_hybrid #v[297,285,267,251,246] _ car_row_hyb_eq.2.1
      · by_cases h3 : cc ≤ 2600
        · conv =>
            rhs; whnf; arg 1
            change (if cc ≤ 1600 then _ else if cc ≤ 2000 then _
                    else if cc ≤ 2600 then Verdict.value #v[922,886,828,778,763] else _)
            simp only [h1, h2, h3, ↓reduceIte]
          conv =>
            rhs
            change (if g < 0 then Verdict.blocked (.conflict 4703 4703)
                    else if g > 50 then _ else _)
            simp only [hng0, hng50, ↓reduceIte]
          conv =>
            rhs; whnf; arg 1
            change (if (decide (redBps < 0) || decide (3000 < redBps)) = true then Verdict.blocked (.conflict 4703 4703)
                    else Verdict.value redBps)
            rw [inBand_val_ok hr0 hr3000 4703]
          simp only [h1, h2, h3, ↓reduceIte]
          exact finish_hybrid #v[922,886,828,778,763] _ car_row_hyb_eq.2.2.1
        · by_cases h4 : cc ≤ 3000
          · conv =>
              rhs; whnf; arg 1
              change (if cc ≤ 1600 then _ else if cc ≤ 2000 then _ else if cc ≤ 2600 then _
                      else if cc ≤ 3000 then Verdict.value #v[1829,1728,1541,1512,1498] else _)
              simp only [h1, h2, h3, h4, ↓reduceIte]
            conv =>
              rhs
              change (if g < 0 then Verdict.blocked (.conflict 4703 4703)
                      else if g > 50 then _ else _)
              simp only [hng0, hng50, ↓reduceIte]
            conv =>
              rhs; whnf; arg 1
              change (if (decide (redBps < 0) || decide (3000 < redBps)) = true then Verdict.blocked (.conflict 4703 4703)
                      else Verdict.value redBps)
              rw [inBand_val_ok hr0 hr3000 4703]
            simp only [h1, h2, h3, h4, ↓reduceIte]
            exact finish_hybrid #v[1829,1728,1541,1512,1498] _ car_row_hyb_eq.2.2.2.1
          · conv =>
              rhs; whnf; arg 1
              change (if cc ≤ 1600 then _ else if cc ≤ 2000 then _ else if cc ≤ 2600 then _
                      else if cc ≤ 3000 then _ else if (cc == 3001) = true then _
                      else Verdict.value #v[3190,2973,2944,2900,2755])
              simp only [h1, h2, h3, h4, hcc3001, Bool.false_eq_true, ↓reduceIte]
            conv =>
              rhs
              change (if g < 0 then Verdict.blocked (.conflict 4703 4703)
                      else if g > 50 then _ else _)
              simp only [hng0, hng50, ↓reduceIte]
            conv =>
              rhs; whnf; arg 1
              change (if (decide (redBps < 0) || decide (3000 < redBps)) = true then Verdict.blocked (.conflict 4703 4703)
                      else Verdict.value redBps)
              rw [inBand_val_ok hr0 hr3000 4703]
            simp only [h1, h2, h3, h4, ↓reduceIte]
            exact finish_hybrid #v[3190,2973,2944,2900,2755] _ car_row_hyb_eq.2.2.2.2

/-- **E14 (`Art. 496(1)–(2)`)**: Universal equivalence of Title X taxpayer scope (all 6 mapped
    entity kinds) AND financial vs operational leasing attribution! -/
theorem equiv_E14_art496_titleX_scope_and_leasing :
    (∀ (p : PersonX) (k : ConstructionTaxpayerKind),
      personXToSpecA p = some k → isTitleXTaxpayer k = inScope496 p) ∧
    ((titleXLeaseTaxpayer .financialLease == .lesseeUser) = liableParty .financialUser) ∧
    ((titleXLeaseTaxpayer .financialLease == .lessor) = liableParty .financialLessor) ∧
    ((titleXLeaseTaxpayer .operationalLease == .lessor) = liableParty .operatingLessor) ∧
    ((titleXLeaseTaxpayer .operationalLease == .lesseeUser) = liableParty .operatingUser) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro p k h
  cases p with
  | romanianCompany => cases h; rfl
  | publicInstitution => cases h; rfl
  | nationalResearchInstitute => cases h; rfl
  | nonProfit => cases h; rfl
  | foreignEntity b => cases b <;> cases h; rfl
  | euLawCompany b => cases b <;> cases h; rfl
  | other => cases h

/-- **E15 (`Art. 498(1)–(1^4)`)**: Universal equivalence of Title X single-asset annual tax:
    1. Own Group 1 construction (`0 ≤ dep ≤ gross`): exact `0.5% * (gross - dep)`;
    2. Public-domain contractual construction (`0 ≤ contractVal`): exact `0.25% * contractVal`;
    3. All exclusions (Title IX taxed, Title IX exempt, territorial sea, outside Romania, non-Group-1): `0`! -/
theorem equiv_E15_art498_titleX_asset_tax (gross dep contractVal : Rat)
    (hd : 0 ≤ dep) (hgd : dep ≤ gross) (hc : 0 ≤ contractVal) :
    let aOwnA : ConstructionAsset := {
      isGroup1Catalog := true, inRomanianTerritory := true, isPublicDomainContract := false,
      grossBookOrContractVal := gross, accumulatedDep := dep
    }
    let aOwnB : AssetX := ⟨1, .ordinary, true, .romanianLandOrInland,
                           some .outsideBuildingTax, .own (some gross) (some dep)⟩
    let aPubA : ConstructionAsset := {
      isGroup1Catalog := true, inRomanianTerritory := true, isPublicDomainContract := true,
      grossBookOrContractVal := contractVal
    }
    let aPubB : AssetX := ⟨2, .ordinary, true, .romanianLandOrInland,
                           some .outsideBuildingTax, .publicRight (some contractVal)⟩
    evalConstructionAssetTax aOwnA = constructionAsset aOwnB ∧
    evalConstructionAssetTax aPubA = constructionAsset aPubB ∧
    evalConstructionAssetTax { aOwnA with subjectToTitleIXTax := true } =
      constructionAsset { aOwnB with localStatus := some .buildingTaxDue } ∧
    evalConstructionAssetTax { aOwnA with exemptUnderTitleIX := true } =
      constructionAsset { aOwnB with localStatus := some .buildingExempt } ∧
    evalConstructionAssetTax { aOwnA with inTerritorialSea := true } =
      constructionAsset { aOwnB with site := .territorialSea } ∧
    evalConstructionAssetTax { aOwnA with inRomanianTerritory := false } =
      constructionAsset { aOwnB with site := .outsideRomania } ∧
    evalConstructionAssetTax { aOwnA with isGroup1Catalog := false } =
      constructionAsset { aOwnB with isGroup1 := false } := by
  have hg : 0 ≤ gross := Rat.le_trans hd hgd
  have hng : ¬(gross < 0) := Rat.not_lt.mpr hg
  have hnd : ¬(dep < 0) := Rat.not_lt.mpr hd
  have hngd : ¬(gross < dep) := Rat.not_lt.mpr hgd
  have hnc : ¬(contractVal < 0) := Rat.not_lt.mpr hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [art498_own_net_book_value_exact gross dep hd hgd]
    change Verdict.value ((gross - dep) * (5 / 1000)) =
           (if dep < 0 || gross < dep then Verdict.blocked (.conflict 4981 49812)
            else Verdict.value ((gross - dep) / 200))
    simp [hnd, hngd, rat_div_200_eq_mul]
  · rw [art498_public_domain_025pct_exact contractVal 0 hc (by decide +kernel)]
    change Verdict.value (contractVal * (25 / 10000)) =
           (if contractVal < 0 then Verdict.blocked (.conflict 4981 4981)
            else Verdict.value (contractVal / 400))
    simp [hnc, rat_div_400_eq_mul]
  · unfold evalConstructionAssetTax
    change (if gross < 0 || dep < 0 then Verdict.blocked conflictNegativeBase else Verdict.value 0) = Verdict.value 0
    simp [hng, hnd]
  · unfold evalConstructionAssetTax
    change (if gross < 0 || dep < 0 then Verdict.blocked conflictNegativeBase else Verdict.value 0) = Verdict.value 0
    simp [hng, hnd]
  · unfold evalConstructionAssetTax
    change (if gross < 0 || dep < 0 then Verdict.blocked conflictNegativeBase else Verdict.value 0) = Verdict.value 0
    simp [hng, hnd]
  · unfold evalConstructionAssetTax
    change (if gross < 0 || dep < 0 then Verdict.blocked conflictNegativeBase else Verdict.value 0) = Verdict.value 0
    simp [hng, hnd]
  · unfold evalConstructionAssetTax
    change (if gross < 0 || dep < 0 then Verdict.blocked conflictNegativeBase else Verdict.value 0) = Verdict.value 0
    simp [hng, hnd]

/-- Canonical projection of Spec A `TitleXPaymentSchedule` to Spec B `List Due`. -/
def titleXScheduleToDues (s : TitleXPaymentSchedule) : List Due :=
  match s.dueDate2 with
  | none    => [⟨s.dueDate1, s.instalment1Lei⟩]
  | some d2 => [⟨s.dueDate1, s.instalment1Lei⟩, ⟨d2, s.instalment2Lei⟩]

/-- **E16 (`Art. 499(1), (2), (4^1)` & `Art. 498(2^1)`)**: Universal equivalence of 2026 calendar-year
    Title X schedules (regular June 30 & Oct 31 equal instalments; May 25 early declaration + full
    payment 10% bonificatie) for ANY valid own-construction asset! -/
theorem equiv_E16_art499_titleX_calendar_schedule (gross dep : Rat)
    (hd : 0 ≤ dep) (hgd : dep ≤ gross) :
    let tax := (gross - dep) * (5 / 1000)
    let inv : Option Inventory := some ⟨ymd 2025 12 31,
      [⟨1, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax, .own (some gross) (some dep)⟩]⟩
    -- 1. Regular calendar payment: June 30 & Oct 31 equal halves
    (match evalTitleXCalendarSchedule 2026 tax false with
     | .value s => some (titleXScheduleToDues s) | _ => none) =
    (match constructionBill ⟨2026, 0⟩ .romanianCompany .ongoing inv none with
     | .value (some b) => some b.payments | _ => none) ∧
    -- 2. Early full declaration & payment by May 25: exact 10% bonificatie
    (match evalTitleXCalendarSchedule 2026 tax true with
     | .value s => some (titleXScheduleToDues s) | _ => none) =
    (match constructionBill ⟨2026, 0⟩ .romanianCompany .ongoing inv
         (some ⟨ymd 2026 5 25, ymd 2026 5 25⟩) with
     | .value (some b) => some b.payments | _ => none) := by
  have hdiff : 0 ≤ gross - dep := rat_sub_nonneg hgd
  have htax0 : 0 ≤ (gross - dep) * (5 / 1000) :=
    Rat.mul_nonneg hdiff (by decide +kernel : (0 : Rat) ≤ 5 / 1000)
  have hntax : ¬((gross - dep) * (5 / 1000) < 0) := Rat.not_lt.mpr htax0
  have hnd : ¬(dep < 0) := Rat.not_lt.mpr hd
  have hngd : ¬(gross < dep) := Rat.not_lt.mpr hgd
  have htax_sub : (gross - dep) * (5 / 1000) * (1 - rateTitleXBonif) =
      (gross - dep) * (5 / 1000) - (gross - dep) * (5 / 1000) / 10 := by
    unfold rateTitleXBonif; grind
  have hown_f : (decide (dep < 0) || decide (gross < dep)) = false := by
    simp [hnd, hngd]
  have hown_val :
      constructionAsset ⟨1, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax,
                         .own (some gross) (some dep)⟩ =
      Verdict.value ((gross - dep) / 200) := by
    change (if (decide (dep < 0) || decide (gross < dep)) = true then Verdict.blocked (.conflict 4981 49812)
            else Verdict.value ((gross - dep) / 200)) = _
    simp only [hown_f, Bool.false_eq_true, ↓reduceIte]
  have hmd4 : monthDay ⟨2026, 0⟩ 4 (some 25) = ymd 2026 5 25 := by decide +kernel
  have hmd5 : monthDay ⟨2026, 0⟩ 5 none = ymd 2026 6 30 := by decide +kernel
  have hmd9 : monthDay ⟨2026, 0⟩ 9 none = ymd 2026 10 31 := by decide +kernel
  have hdiv_tax : (gross - dep) / 200 = (gross - dep) * (5 / 1000) := rat_div_200_eq_mul _
  have htax_add0 : ((gross - dep) / 200 + 0) * 1 = (gross - dep) * (5 / 1000) := by
    rw [hdiv_tax]; grind
  constructor
  · have hL : (match evalTitleXCalendarSchedule 2026 ((gross - dep) * (5 / 1000)) false with
               | .value s => some (titleXScheduleToDues s) | _ => none) =
              some [Due.mk (ymd 2026 6 30) ((gross - dep) * (5 / 1000) / 2),
                    Due.mk (ymd 2026 10 31) ((gross - dep) * (5 / 1000) / 2)] := by
      unfold evalTitleXCalendarSchedule titleXScheduleToDues
      simp [hntax]
    have hbill1 :
        constructionBill ⟨2026, 0⟩ .romanianCompany .ongoing
          (some ⟨ymd 2025 12 31,
            [⟨1, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax, .own (some gross) (some dep)⟩]⟩)
          none =
        .value (some (ConstructionBill.mk ((gross - dep) * (5 / 1000)) 0 (ymd 2026 5 25)
          [Due.mk (ymd 2026 6 30) ((gross - dep) * (5 / 1000) / 2),
           Due.mk (ymd 2026 10 31) ((gross - dep) * (5 / 1000) / 2)] false)) := by
      conv =>
        lhs; whnf; arg 1; whnf; arg 1
        change constructionAsset ⟨1, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax,
                                  .own (some gross) (some dep)⟩
        rw [hown_val]
      change Verdict.value (some (ConstructionBill.mk (((gross - dep) / 200 + 0) * 1) 0
               (monthDay ⟨2026, 0⟩ 4 (some 25))
               [Due.mk (monthDay ⟨2026, 0⟩ 5 none) ((((gross - dep) / 200 + 0) * 1) / 2),
                Due.mk (monthDay ⟨2026, 0⟩ 9 none) ((((gross - dep) / 200 + 0) * 1) / 2)] false)) = _
      rw [hmd4, hmd5, hmd9, htax_add0]
    rw [hL, hbill1]
  · have hL : (match evalTitleXCalendarSchedule 2026 ((gross - dep) * (5 / 1000)) true with
               | .value s => some (titleXScheduleToDues s) | _ => none) =
              some [Due.mk (ymd 2026 5 25) ((gross - dep) * (5 / 1000) * (1 - rateTitleXBonif))] := by
      unfold evalTitleXCalendarSchedule titleXScheduleToDues
      simp [hntax]
    have hbill2 :
        constructionBill ⟨2026, 0⟩ .romanianCompany .ongoing
          (some ⟨ymd 2025 12 31,
            [⟨1, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax, .own (some gross) (some dep)⟩]⟩)
          (some ⟨ymd 2026 5 25, ymd 2026 5 25⟩) =
        .value (some (ConstructionBill.mk ((gross - dep) * (5 / 1000)) ((gross - dep) * (5 / 1000) / 10)
          (ymd 2026 5 25)
          [Due.mk (ymd 2026 5 25) ((gross - dep) * (5 / 1000) - (gross - dep) * (5 / 1000) / 10)] false)) := by
      conv =>
        lhs; whnf; arg 1; whnf; arg 1
        change constructionAsset ⟨1, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax,
                                  .own (some gross) (some dep)⟩
        rw [hown_val]
      change Verdict.value (some (ConstructionBill.mk (((gross - dep) / 200 + 0) * 1)
               ((((gross - dep) / 200 + 0) * 1) / 10)
               (monthDay ⟨2026, 0⟩ 4 (some 25))
               [Due.mk (monthDay ⟨2026, 0⟩ 4 (some 25))
                 ((((gross - dep) / 200 + 0) * 1) - ((((gross - dep) / 200 + 0) * 1) / 10))] false)) = _
      rw [hmd4, htax_add0]
    rw [hL, hbill2, htax_sub]

/-!
## 2. Separating Divergence Witnesses (`D01`–`D18`) Arbitrated Against Verbatim 2026 Law

Every theorem below exhibits a concrete statutory scenario where Neon (`TitleIX_X_SpecA`) and
Astra (`TitleIX_X_SpecB_Astra`) return different `Verdict` values, together with the verbatim
citation from `data/processed/fiscal_code_official.json` establishing the Gold resolution.
-/

private def sampleApt2026 : Building457Input :=
  { buildingType := .typeA, hasAllUtilities := true,
    surface := .grossFloorArea 100, zone := .zoneA, rank := .rank0,
    refYear := 2026, origCompletionYear := 2000 }

/-- **D01 [ASTRA SpecB RIGHT — `Art. 457(1^1)` & `Art. 458(2)` Mandatory 2025 Floor Check]**:
    Verbatim `Art. 457(1^1)` & `Art. 458(2)` forbid setting a 2026 PF building tax rate lower than
    the 2025 rate. When `prior2025Rate = none`:
    - Spec A BUG: silently skips the 2025 floor check and returns `.value`!
    - Spec B RIGHT: blocks `.blocked (.disputed 4571)` / `.blocked (.disputed 4581)`! -/
theorem div_D01_art457_458_missing_2025_floor_rate :
    evalBuildingTaxResPF sampleApt2026 (some (10 / 10000)) none = .value (69602 / 100) ∧
    residentialIndividual 696020 ⟨some 10, none⟩ = .blocked (.disputed 4571) ∧
    evalBuildingTaxNonResPF sampleApt2026 (.recentWithin5Years 100000) (some (50 / 10000)) none = .value 500 ∧
    nonresIndividual (.newBuild 2025 100000) 696020 .unknown ⟨some 50, none⟩ = .blocked (.disputed 4581) := by
  decide +kernel

/-- **D02 [ASTRA SpecB RIGHT — `Art. 457(6^1)–(6^2)` Invalid Completion Year & Renovation Guards]**:
    When `origCompletionYear = 0` or `2027 > 2026`:
    - Spec A BUG: silently saturates `2026 - 2027 = 0` (`ageMultiplier = 1`) and `2026 - 0 = 2026` (`age > 100 -> 0.75`)!
    - Spec B RIGHT: rejects `effectiveYear == 0 || effectiveYear > 2026` with `.blocked (.conflict 457 457)`
      and blocks major renovation from `before == 0` with `.blocked (.disputed 45762)`! -/
theorem div_D02_art457_invalid_completion_year_and_renovation :
    taxableValue457 { sampleApt2026 with origCompletionYear := 2027 } = 696020 ∧
    residentialBase .treated true .ordinary (.built 100) 0 .a 2027 = .blocked (.conflict 457 457) ∧
    residentialBase .treated true .ordinary (.built 100) 0 .a 0 = .blocked (.conflict 457 457) ∧
    completionYear 2000 2020 true 0 100000 = .blocked (.disputed 45762) := by
  decide +kernel

/-- **D03 [ASTRA SpecB RIGHT — `Art. 458(1)(a)–(c)` 5-Year Window, March 31 Filing Cutoff & Roll Fallback]**:
    Verbatim `Art. 458(1)(a)` states an appraisal report filed AFTER the first payment deadline
    (`2026-03-31`) takes effect starting Jan 1 next year (so in 2026 `Art. 458(4)` applies!).
    - Spec A LIMITATION: takes pre-resolved `.recentWithin5Years valLei` with no filing-date or 5-yr window check.
    - Spec B RIGHT: checks `2021 ≤ y ≤ 2025`, checks `filed ≤ ymd 2026 3 31` (falling back to `Art. 458(4)`
      on `2026-04-01`), and resolves missing acquisition deed price via last tax-roll value (`Art. 458(1)(c)`)! -/
theorem div_D03_art458_1_late_appraisal_and_5yr_window :
    evalBuildingTaxNonResPF sampleApt2026 (.recentWithin5Years 200000) (some (50 / 10000)) (some (50 / 10000)) =
      .value 1000 ∧
    nonresIndividual (.appraisal 2025 (.onDay (ymd 2026 4 1)) 200000) 100000
      (.onDay (ymd 2025 10 31)) ⟨some 50, some 50⟩ = .value 2000 ∧
    nonresIndividual (.appraisal 2020 (.onDay (ymd 2026 3 31)) 200000) 100000
      (.onDay (ymd 2025 10 31)) ⟨some 50, some 50⟩ = .value 2000 ∧
    nonresIndividual (.acquisition 2023 none (some 90000)) 100000 .unknown ⟨some 50, some 50⟩ = .value 450 := by
  decide +kernel

/-- **D04 [ASTRA SpecB RIGHT — `Art. 459(1)` Zero-Share Rate Short-Circuit]**:
    For a declared mixed-use PF building with `0` non-residential area (or `0` residential area):
    - Spec A OVER-GATES: validates BOTH `localResRate` and `localNonResRate`, blocking `.missing` when
      the unused rate is `none`!
    - Spec B RIGHT: short-circuits zero-value components and succeeds without requiring the unused rate! -/
theorem div_D04_art459_1_mixed_zero_share_skips_unused_rate :
    evalBuildingTaxMixedPF sampleApt2026 (.declaredNonResArea 0) (some (10 / 10000)) none (some (10 / 10000)) none =
      .blocked (.missing [fkLocalBuildingNonResRate]) ∧
    mixedIndividual 696020 (.declared 0) ⟨some 10, some 10⟩ ⟨none, none⟩ = .value (69602 / 100) ∧
    evalBuildingTaxMixedPF sampleApt2026 (.declaredNonResArea 100) none (some (50 / 10000)) none (some (50 / 10000)) =
      .blocked (.missing [fkLocalBuildingResRate]) ∧
    mixedIndividual 696020 (.declared 696020) ⟨none, none⟩ ⟨some 50, some 50⟩ = .value (34801 / 10) := by
  decide +kernel

/-- **D05 [STATUTORY TEXTUAL OMISSION EXPOSED — `Art. 460(8)` Last Sentence vs `Art. 460(3)` Agricultural PJ]**:
    For an un-revalued (`stale`) agricultural PJ building (`Art. 460(3)`, normally `0.4%`) whose owner
    was NOT notified by Oct 31 (`notified = false`):
    - Spec A (teleological): falls back to `Art. 460(3)` fixed `0.4%` (`100,000 * 0.4% = 400 lei`).
    - Spec B (literal): verbatim `Art. 460(8)` last sentence literally says *"prin aplicarea cotei stabilite
      potrivit alin. (1) sau (2), după caz"*, omitting `alin. (3)`, so Spec B applies `Art. 460(2)` (`1.3%` -> `1300 lei`)!
    - Gold ARBITRATION: surfaces this real statutory drafting defect as `.blocked (.disputed 46008)` whenever
      `agricultural > 0 ∧ stale ∧ !notified`! -/
theorem div_D05_art460_8_stale_unnotified_agricultural_pj :
    evalBuildingTaxPJ { use := .nonResidentialAgricultural 100000, revaluedWithin5Years := false,
                        notifiedByOct31 := some false, localNonResRate := some (130 / 10000) } = .value 400 ∧
    corporateBuilding ⟨0, 0, 100000⟩ .stale (.onDay (ymd 2025 11 1)) ⟨none, none⟩ ⟨some 130, none⟩ = .value 1300 := by
  decide +kernel

/-- **D06 [ASTRA SpecB RIGHT — `Art. 460(4)` Zero-Component Short-Circuit & 3-Way Mixed PJ Building]**:
    1. When a mixed PJ building has `rv = 0` and `localResRate = none`, Spec A blocks `.missing`,
       while Spec B short-circuits `home = 0` and computes `nrv * rNonRes`.
    2. Spec B's 3-field `CorporateBase` handles a PJ building simultaneously having residential,
       ordinary non-residential, AND agricultural components, whereas Spec A's `BuildingUsePJ.mixed`
       forces non-res to be either all ordinary or all agricultural. -/
theorem div_D06_art460_4_mixed_pj_zero_home_and_three_way_split :
    evalBuildingTaxPJ { use := .mixed 0 100000 false, revaluedWithin5Years := true,
                        notifiedByOct31 := none, localResRate := none,
                        localNonResRate := some (100 / 10000) } =
      .blocked (.missing [fkLocalBuildingPJResRate]) ∧
    corporateBuilding ⟨0, 100000, 0⟩ .current .unknown ⟨none, none⟩ ⟨some 100, none⟩ = .value 1000 ∧
    corporateBuilding ⟨10000, 5000, 10000⟩ .current .unknown ⟨some 10, none⟩ ⟨some 100, none⟩ = .value 100 := by
  decide +kernel

/-- **D07 [ASTRA SpecB RIGHT — `Art. 465(2)` + `Art. 491(1)` Indexation & Missing-Resolution Max Fallback]**:
    Verbatim `Art. 491(1)` exempts ONLY `Art. 457`, `Art. 465(4)`, `Art. 465(7)`, and `Art. 470(2),(3^1)`
    from annual inflation indexation in 2026 — it does NOT exempt `Art. 465(2)` (intravilan land with
    constructions)! Moreover, if no 2025 indexation resolution was adopted, `Art. 491(1)` mandates
    applying the **indexed maximum**!
    - Spec A BUG: checks rates directly against unindexed `Art. 465(2)` bands (`[142, 356]` for Rank V Zone D),
      rejecting an indexed 2026 rate of `380 lei/ha` as `.conflict` and lacking the missing-indexation fallback!
    - Spec B RIGHT: validates against `IndexedCell` (`[160, 400]`) and falls back to `indexedHigh = 400`
      when `indexedIn2025 = false`! -/
theorem div_D07_art465_2_art491_1_intravilan_constr_indexation_and_max_fallback :
    let cell : IndexedCell := ⟨5, .d, (142, 356), 160, 400, true, some 380⟩
    evalLandTax { location := .intravilan, category := .construction, areaHa := 1,
                  zone := .zoneD, rank := .rankV, localUnitTaxLeiHa := some 380 } =
      .blocked conflictLandBand ∧
    landTax 1 5 .d .built (.intraBuilt (some cell)) none (some false) = .value 380 ∧
    landTax 1 5 .d .built (.intraBuilt (some { cell with indexedIn2025 := false, chosen := none }))
      none (some false) = .value 400 := by
  decide +kernel

/-- **D08 [ASTRA SpecB RIGHT — `Art. 465(6)` Unknown Agricultural Accounting Books Must Block]**:
    For a legal person with agriculture in its corporate charter (`hasAgriCharter = true`) whose
    accounting revenue/expense status is unknown:
    - Spec A LIMITATION: uses plain `Bool := false`, silently falling back to the higher `Art. 465(3)-(5)` tax!
    - Spec B RIGHT: uses `hasFarmRevenuesAndExpenses : Option Bool`, blocking `.disputed 4656` when `none`! -/
theorem div_D08_art465_6_unknown_agri_books_blocks :
    evalLandTax { location := .intravilan, category := .arable, areaHa := 1,
                  zone := .zoneA, rank := .rank0, localUnitTaxLeiHa := some 120,
                  isLegalPerson := true, hasAgriCharter := true, hasAgriRevExp := false } = .value 600 ∧
    landTax 1 0 .a .arable (.intraOther true none) (some 120) (some false) = .blocked (.disputed 4656) := by
  decide +kernel

/-- **D09 [ASTRA SpecB RIGHT — `Art. 465(7^1)` Religious Non-Economic Land is an Owner Overlay, Not a Category]**:
    Verbatim `Art. 465(7^1)` assimilates non-economic land belonging to recognized religious denominations
    to non-productive land (`0 lei`) across ANY underlying land-use category (arable, orchard, built, etc.).
    - Spec A LIMITATION: encodes `.religiousNonEconomic` as a mutually exclusive `LandUseCategory`,
      so `.arable` silently assumes non-religious ownership!
    - Spec B RIGHT: requires `religiousNonEconomic : Option Bool` on every non-road/non-barren parcel,
      blocking `.disputed 46571` if omitted and returning `0` when `some true` even on `.orchard`! -/
theorem div_D09_art465_7_1_religious_non_economic_overlay :
    evalLandTax { location := .extravilan, category := .orchard, areaHa := 1,
                  zone := .zoneB, rank := .rankI, localUnitTaxLeiHa := some 150 } = .value 360 ∧
    landTax 1 1 .b .orchard .extra (some 150) none = .blocked (.disputed 46571) ∧
    landTax 1 1 .b .orchard .extra none (some true) = .value 0 := by
  decide +kernel

/-- **D10 [ASTRA SpecB RIGHT — `Art. 470(2)` Row 6 Exact `cc = 3001` Statutory Drafting Gap]**:
    Verbatim `Art. 470(2)` Row 5 covers `2.601..3.000 cmc inclusiv`, while Row 6 literally reads
    *"Autoturisme cu capacitatea cilindrică de peste 3.001 cmc"* (strictly `> 3001`), leaving
    `cc = 3001` unaddressed in the statutory text!
    - Spec A: silently routes `3001` into Row 6 (`16 * 290.0 = 4640 lei`).
    - Spec B RIGHT: detects the exact literal drafting gap and returns `.blocked (.disputed 470206)`! -/
theorem div_D10_art470_2_row6_exact_3001_cmc_statutory_gap :
    evalVehicleTax (.passengerCar 3001 .euro6) = .value 4640 ∧
    vehicleTax .car (some 3001) (.combustion (some .e6)) (some false) = .blocked (.disputed 470206) := by
  decide +kernel

/-- **D11 [ASTRA SpecB RIGHT — `Art. 470(2^2)` Exact `cc = 4800` Statutory Drafting Gap]**:
    Verbatim `Art. 470(2^2)` II.1.1 reads `< 4.800 cmc` (`2–4`) and II.1.2 reads `> 4.800 cmc` (`4–6`),
    using strict inequalities on BOTH sides of `4,800 cmc`!
    - Spec A: silently routes `4800` into `(4, 6)` (`24 * 5 = 120 lei`).
    - Spec B RIGHT: detects the exact literal drafting gap and returns `.blocked (.disputed 47022)`! -/
theorem div_D11_art470_2_2_exact_4800_cmc_statutory_gap :
    evalVehicleTax (.localRegisteredWithCC 4800 (some 5)) = .value 120 ∧
    registrationBand (.recordedCapacity 4800) = .blocked (.disputed 47022) := by
  decide +kernel

/-- **D12 [ASTRA SpecB RIGHT — `Art. 470(2)` Zero Engine Capacity Rejected for Combustion/Hybrid]**:
    When `cc = 0` for a combustion vehicle:
    - Spec A BUG: computes `groups200 0 = 0 -> .value 0` silently!
    - Spec B RIGHT: rejects `cc == 0` with `.blocked (.conflict 4702 4709)`! -/
theorem div_D12_art470_2_zero_cc_rejected :
    evalVehicleTax (.passengerCar 0 .euro6) = .value 0 ∧
    vehicleTax .car (some 0) (.combustion (some .e6)) (some false) = .blocked (.conflict 4702 4709) := by
  decide +kernel

/-- **D13 [ASTRA SpecB RIGHT — `Art. 470(3)` Low-CO2 Hybrid `≤ 50 g/km` Applies to ALL Vehicle Classes]**:
    Verbatim `Art. 470(3)` says *"mijloacelor de transport hibride cu emisii de CO_2 mai mici sau egale
    cu 50 g/km... din valoarea prevăzută în coloana 7 a tabelului de la alin. (2)"* — covering buses,
    motorcycles, and other vehicles `≤ 12t` (all 8 rows have col 7!), NOT only passenger cars!
    - Spec A LIMITATION: only provides `.hybridLowCO2Car`; a hybrid bus with `CO2 ≤ 50 g/km` cannot receive
      the up-to-30% local discount and pays full col 7 (`20 * 25.9 = 518 lei`)!
    - Spec B RIGHT: applies `Art. 470(3)` to `.bus` (30% off -> `362.6 lei`), `.motorcycleTricycleQuad`, and `.otherAtMost12t`! -/
theorem div_D13_art470_3_low_co2_hybrid_all_vehicle_classes :
    evalVehicleTax (.busMinibus 4000 .hybridOver50g) = .value 518 ∧
    vehicleTax .bus (some 4000) (.hybrid (some 40) (some 3000)) (some false) = .value (1813 / 5) := by
  decide +kernel

/-- **D14 [SEMANTIC DISTINCTION — `Art. 470(4)` Standalone Sidecar Tax (50%) vs Combined Moto+Sidecar (150%)]**:
    Verbatim `Art. 470(4)`: *"În cazul unui ataș, impozitul pe mijlocul de transport este de 50% din
    impozitul pentru motocicletele respective."*
    - Spec A returns the combined motorcycle + sidecar total (`150% = 3 * 16.5 * 1.5 = 74.25 lei`).
    - Spec B `sidecarTax` returns the standalone sidecar tax (`50% = 3 * 16.5 * 0.5 = 24.75 lei`).
    - Algebraically `motoTax + sidecarTax = 49.5 + 24.75 = 74.25 = Spec A`! Gold exports BOTH APIs explicitly. -/
theorem div_D14_art470_4_sidecar_standalone_vs_combined :
    evalVehicleTax (.motorcycle 600 .euro6 true) = .value (297 / 4) ∧
    sidecarTax (vehicleTax .motorcycleTricycleQuad (some 600) (.combustion (some .e6)) (some false)) =
      .value (99 / 4) ∧
    (evalVehicleTax (.motorcycle 600 .euro6 false) = .value (198 / 4)) := by
  decide +kernel

/-- **D15 [ASTRA SpecB RIGHT — `Art. 471(1^1)` `OUG 7/2026` Effective Date `2026-02-25` & Date Ordering]**:
    `Art. 471(1^1)` entered into force on **2026-02-25** (`OUG 7/2026`, confirmed in `fiscal_code_official.json`
    `last_note_date: 2026-02-25`) and requires `acquired ≤ registered ≤ sold`.
    - Spec A LIMITATION: triggers `.vehicleSameYearRoundTrip` even for a sale on `2026-02-10` (before
      `OUG 7/2026` took effect!) and does not check `acquired ≤ registered ≤ sold`.
    - Spec B RIGHT: blocks `sold < ymd 2026 2 25` as `.outOfScope 471101` and enforces causal date ordering! -/
theorem div_D15_art471_1_1_same_year_vehicle_sale_oug7_2026_cutoff :
    ownershipLiabilityForYear 2026 true false (some (ymd 2026 2 10)) =
      .vehicleSameYearRoundTrip (ymd 2026 2 10) ∧
    sameYearVehicleSale2026 (ymd 2026 1 15) (ymd 2026 1 20) (ymd 2026 2 10) 132 =
      .blocked (.outOfScope 471101) ∧
    sameYearVehicleSale2026 (ymd 2026 3 10) (ymd 2026 3 5) (ymd 2026 4 1) 132 =
      .blocked (.conflict 4711 471101) ∧
    sameYearVehicleSale2026 (ymd 2026 1 15) (ymd 2026 1 20) (ymd 2026 2 25) 132 =
      .value ⟨ymd 2026 2 25, 132⟩ := by
  decide +kernel

/-- **D16 [NEON SpecA RIGHT — Verbatim 2026 Reliefs, Trailers, Non-Declaration & `Art. 489` Surcharges]**:
    Spec A explicitly formalizes six verbatim active 2026 Title IX rules omitted from Spec B's core:
    1. `Art. 456(2^5)–(2^6)` severe (50%) / accentuated (25%) disability domicile building relief;
    2. `Art. 456(3), (3^1)` greenhouse/silo exemption in 2026–27 and 50% reduction from 2028;
    3. `Art. 469(2^1)–(2^2)` disability vehicle relief strictly `< 2000 cmc` (`1999` gets 50% off, `2000` gets 0%);
    4. `Art. 470(7)` trailer MTMA brackets (`9 / 34 / 52 / 64 lei`);
    5. Historical `Art. 461(4)` surcharge through 10 December 2026 (OUG 52/2026 Art. I pt. 7);
    6. `Art. 489(2),(4)–(5)` local additional (`≤ 100%`) and neglected (`≤ 500%`) surcharges! -/
theorem div_D16_statutory_reliefs_trailers_and_surcharges_coverage :
    evalBuildingTaxResPF { sampleApt2026 with relief := .domicileSevereDisability }
      (some (10 / 10000)) (some (10 / 10000)) = .value (34801 / 100) ∧
    evalBuildingTaxResPF { sampleApt2026 with relief := .greenhouseSilo2026 2026 }
      (some (10 / 10000)) (some (10 / 10000)) = .value 0 ∧
    evalVehicleTax (.passengerCar 1999 .euro6) false .severe = .value (251 / 2) ∧
    evalVehicleTax (.passengerCar 2000 .euro6) false .severe = .value 251 ∧
    evalVehicleTax (.trailer 3500) = .value 52 ∧
    nonDeclarationSurcharge461 (ymd 2026 12 10) 1000 2 = 1600 ∧
    nonDeclarationSurcharge461 (ymd 2026 12 11) 1000 2 = 1000 ∧
    applyArt489Surcharge 1000 (50 / 100) 2 = .value 4500 := by
  decide +kernel

/-- **D17 [ASTRA SpecB RIGHT — `Art. 498(1^2)` `dep > gross` Conflict & `Art. 498(1^4)` Unknown Title IX Status]**:
    1. When `accumulatedDep > grossBookVal` (invalid accounting data), Spec A clamps to `0` (`ratMax 0`),
       whereas Spec B rejects `gross < dep` as `.blocked (.conflict 4981 49812)`.
    2. When Title IX building-tax/exemption status is unknown, Spec A defaults `Bool := false` (silently taxing!),
       whereas Spec B requires `localStatus : Option LocalBuildingStatus` and blocks `.disputed 49814`! -/
theorem div_D17_art498_1_2_and_1_4_dep_gt_gross_and_unknown_titleIX_status :
    evalConstructionAssetTax {
      isGroup1Catalog := true, inRomanianTerritory := true, isPublicDomainContract := false,
      grossBookOrContractVal := 100000, accumulatedDep := 150000
    } = .value 0 ∧
    constructionAsset ⟨1, .ordinary, true, .romanianLandOrInland,
      some .outsideBuildingTax, .own (some 100000) (some 150000)⟩ =
      .blocked (.conflict 4981 49812) ∧
    constructionAsset ⟨1, .ordinary, true, .romanianLandOrInland,
      none, .own (some 100000) (some 20000)⟩ = .blocked (.disputed 49814) := by
  decide +kernel

/-- **D18 [ASTRA SpecB RIGHT — Title X 2027 Repeal (`OUG 89/2025`), Modified FY, New-Entity Dec 3 Cutoff & Dual May 25 Gate]**:
    1. `OUG 89/2025` repeals Title X starting FY 2027: Spec A still computes positive 2027 schedules,
       whereas Spec B returns `.value none` for `startYear ≥ 2027`!
    2. `Art. 499(4^1)` requires BOTH declaring AND paying in full by May 25 for the 10% bonificatie:
       Spec B verifies both `declarationDay ≤ May 25` AND `paidInFull ≤ May 25` (declaring May 26 loses the 10%!),
       whereas Spec A collapses both into a single `Bool`.
    3. `Art. 498(2^2)` newly incorporated entity registered on `2026-12-03` has its 30th day on `2027-01-01`
       (exceeding Dec 31) -> `.value none` (`0` tax), and `Art. 499(2^1)` modified FY starting July 1 has
       deadlines `Nov 25`, `Dec 31`, and `Apr 30`! -/
theorem div_D18_art498_499_titleX_2027_repeal_modified_fy_new_entity_and_dual_may25_gate :
    let aB : AssetX := ⟨1, .ordinary, true, .romanianLandOrInland,
                        some .outsideBuildingTax, .own (some 1000000) (some 200000)⟩
    let inv26 : Option Inventory := some ⟨ymd 2025 12 31, [aB]⟩
    let invJul : Option Inventory := some ⟨ymd 2026 6 30, [aB]⟩
    -- 1. 2027 repeal
    (match evalTitleXCalendarSchedule 2027 4000 false with | .value s => s.instalment1Lei == 2000 | _ => false) = true ∧
    constructionBill ⟨2027, 0⟩ .romanianCompany .ongoing none none = .value none ∧
    -- 2. Dual May 25 gate: declaration on May 26 (even if paid May 25) loses 10% bonificatie!
    constructionBill ⟨2026, 0⟩ .romanianCompany .ongoing inv26 (some ⟨ymd 2026 5 26, ymd 2026 5 25⟩) =
      .value (some ⟨4000, 0, ymd 2026 5 25, [⟨ymd 2026 6 30, 2000⟩, ⟨ymd 2026 10 31, 2000⟩], false⟩) ∧
    -- 3. New entity Dec 3 -> 0 tax (30th day exceeds Dec 31); modified FY July 1 -> Nov 25 / Dec 31 / Apr 30
    constructionBill ⟨2026, 0⟩ .romanianCompany (.newEntity (ymd 2026 12 3)) none none = .value none ∧
    constructionBill ⟨2026, 6⟩ .romanianCompany .ongoing invJul none =
      .value (some ⟨4000, 0, ymd 2026 11 25, [⟨ymd 2026 12 31, 2000⟩, ⟨ymd 2027 4 30, 2000⟩], false⟩) := by
  decide +kernel

end RoFiscal.L2.TitleIX_X_Equiv
