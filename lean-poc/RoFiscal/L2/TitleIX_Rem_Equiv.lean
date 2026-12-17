-- ABOUTME: Blind Equivalence Arbiter comparing Title IX Chapters V-VII Spec A (Neon) and Spec B (Opus).
-- ABOUTME: Proves 17 universal shared-domain equivalences and 16 kernel-checked divergences arbitrated against verbatim 2026 law and HG 1/2016 Norme.

import RoFiscal.L2.TitleIX_Rem_SpecA
import RoFiscal.L2.TitleIX_Rem_SpecB_Opus

namespace RoFiscal.L2.TitleIX_Rem_Equiv

open RoFiscal.Core
open RoFiscal.L2.TitleIX_Rem_SpecA
open RoFiscal.BlindTitleIXRemOpus

/-!
# Title IX Chapters V–VII (`Arts. 473–483`, `Art. 489`, `Art. 491`): Blind Equivalence & Adjudication

This module compares:
- **Spec A** (`RoFiscal.L2.TitleIX_Rem_SpecA`): exact `Rat` RON, `CPFBridge` working-day deadlines,
  `Art. 491(1)` fiscal-year & indexation guard, `HG 1/2016 pct. 138–160` conditions, 51 pinned `T10` cites.
- **Spec B** (`RoFiscal.BlindTitleIXRemOpus`): `Int` bani, `Nat` basis points, `Art. 489(1)–(2)`
  additional quotas (`≤ 100%`), `Art. 491(1)` factor guard, self-contained core Lean 4.

Section 1 defines canonical domain bridges and core `Rat`/`Int` helper lemmas.
Section 2 proves **17 universal shared-domain equivalence theorems** across every article (`Arts. 473–483` & `Art. 491`).
Section 3 proves **16 concrete, kernel-witnessed divergences (`DIV-01`–`DIV-16`)** and adjudicates EACH
against verbatim `fiscal_code_official.json` and `HG 1/2016 Titlul IX pct. 11 lit. n) & pct. 138–160`.
-/

/-! ## 1. Canonical Domain Bridges & Exact Arithmetic Helpers (Core Lean 4.36.0) -/

/-- Functor map over `RoFiscal.Core.Verdict`. -/
def mapV {α β : Type} (f : α → β) (v : RoFiscal.Core.Verdict α) : RoFiscal.Core.Verdict β :=
  bindV v (fun a => .value (f a))

/-- Exact RON value of an integer bani amount (`1 leu = 100 bani`). -/
def baniToLei (b : Int) : Rat := (b : Rat) / 100

/-- Exact rational ratio of a basis-points rate (`100 bps = 1%`, `10000 bps = 100%`). -/
def bpsToRat (bps : Nat) : Rat := (bps : Rat) / 10000

/-- Canonical bridge: Spec B `Zone` -> Spec A `UrbanismAreaZone`. -/
def zoneToSpecA : Zone → UrbanismAreaZone
  | .urban => .urban
  | .rural => .rural

/-- Canonical bridge: Spec B `BuildingUse` -> Spec A `BuildingPermitKind`. -/
def useToSpecA : BuildingUse → BuildingPermitKind
  | .residential => .residentialOrAnnex
  | .other       => .nonResidentialOrOther

/-- Canonical bridge: Spec B `DisplayPlace` -> Spec A `DisplayPlacementKind`. -/
def displayPlaceToSpecA : DisplayPlace → DisplayPlacementKind
  | .economicActivitySite => .atPlaceOfEconomicActivity
  | .elsewhere            => .otherDisplayOrPanel

/-- Canonical bridge: Spec B `ShowKind` -> Spec A `ShowCategoryArt481`. -/
def showKindToSpecA : ShowKind → ShowCategoryArt481
  | .listedCultureOrSport => .theatreBalletOperaConcertCinemaCircusSports
  | .otherArtistic        => .otherArtisticOrEntertainingEvent

/-- Canonical bridge: Spec B `Document` -> Spec A `ChapterVDocCategory`. -/
def docToSpecACat : Document → ChapterVDocCategory
  | .urbanismCert | .urbanismExtension         => .urbanismCertificate
  | .buildingPermit | .buildingPermitExtension => .buildingPermit
  | _                                          => .otherCertificateEndorsementOrAuth

/-- Canonical bridge: Spec B `MandatoryExemption` -> Spec A `ChapterVExemption`. -/
def mandatoryExToSpecA : MandatoryExemption → ChapterVExemption
  | .warVeteran                   => .warVeteranOrWidowArt476_1_a
  | .persecutedPerson             => .persecutedDL118OrOG105Art476_1_b
  | .placeOfWorship               => .placeOfWorshipOrAnnexArt476_1_c
  | .stateTransportInfrastructure => .statePublicTransportInfraArt476_1_d
  | .publicInterestWorks          => .publicInterestWorksArt476_1_e
  | .publicInstitution            => .publicInstitutionBeneficiaryArt476_1_f
  | .concessionedMotorwayRailway  => .concessionMotorwayOrRailwayArt476_1_g
  | .educationOrSportInstitution  => .educationOrYouthSportsUnitArt476_1_h
  | .testamentaryFoundation       => .testamentaryCulturalFoundationArt476_1_i
  | .freeSocialServices           => .freeSocialServicesNgoArt476_1_j
  | .naturalCalamity              => .naturalDisasterArt476_1_k

/-- Canonical bridge: Spec B `DisplayExemption` -> Spec A `DisplayExemptionArt479`
    (with `advertisesEconomic = some false` for `.publicInstitution`). -/
def displayExToSpecA : DisplayExemption → DisplayExemptionArt479
  | .publicInstitution    => .publicInstitution (some false)
  | .rentedToAnother      => .leasedPanelToThirdPartyArt479_2
  | .insideBuilding       => .insideBuildingArt479_3
  | .publicUtilityMarking => .utilityWarningTrafficOrEducationalArt479_4
  | .ordinaryVehicle      => .nonDedicatedTransportVehicleArt479_5
  | .coveredByArt477      => .subjectToArt477Contract

private theorem rat_pos_of_nat_pos {n : Nat} (hn : 0 < n) : ¬ ((n : Rat) ≤ 0) := by
  have h : ((0 : Nat) : Rat) < (n : Rat) := Rat.natCast_lt_natCast.mpr hn
  exact Rat.not_le.mpr (by simpa using h)

private theorem rat_not_lt_zero_of_nat (n : Nat) : ¬ ((n : Rat) < 0) := by
  have h : ((0 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
  exact Rat.not_lt.mpr (by simpa using h)

private theorem rat_nat_le_lit (a k : Nat) (h : a ≤ k) : (a : Rat) ≤ (k : Rat) :=
  Rat.natCast_le_natCast.mpr h

private theorem rat_nat_not_le_lit (a k : Nat) (h : ¬ (a ≤ k)) : ¬ ((a : Rat) ≤ (k : Rat)) :=
  fun hr => h (Rat.natCast_le_natCast.mp hr)

/-- Helper: integer percentage factor `fPct` (`fBps = 100 * fPct`) gives exact `indexed` in bani. -/
private theorem indexed_lei_pct (fPct : Nat) (baseLei : Nat) :
    indexed (100 * fPct) (lei (baseLei : Int)) = (baseLei : Int) * (fPct : Int) := by
  unfold indexed lei
  have h : (baseLei : Int) * 100 * ((100 * fPct : Nat) : Int) = ((baseLei : Int) * (fPct : Int)) * 10000 := by
    push_cast; grind
  rw [h]
  exact Int.mul_ediv_cancel _ (by omega)

/-- Helper: `baniToLei (baseLei * fPct) = (baseLei : Rat) * bpsToRat (100 * fPct)`. -/
private theorem baniToLei_mul_pct (baseLei fPct : Nat) :
    baniToLei ((baseLei : Int) * (fPct : Int)) = (baseLei : Rat) * bpsToRat (100 * fPct) := by
  unfold baniToLei bpsToRat
  push_cast
  grind

/-- Helper: `bpsToRat (100 * fPct) > 0` when `0 < fPct`. -/
private theorem bpsToRat_pct_pos {fPct : Nat} (hf : 0 < fPct) : (0 : Rat) < bpsToRat (100 * fPct) := by
  unfold bpsToRat
  rw [Rat.div_def]
  have h1 : (0 : Rat) < ((100 * fPct : Nat) : Rat) := by
    have hlt : ((0 : Nat) : Rat) < ((100 * fPct : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
    simpa using hlt
  have h2 : (0 : Rat) < (10000 : Rat)⁻¹ := by decide +kernel
  exact Rat.mul_pos h1 h2

/-- Helper: order reflection for `baniToLei`. -/
private theorem baniToLei_le_iff {a b : Int} : baniToLei a ≤ baniToLei b ↔ a ≤ b := by
  unfold baniToLei
  constructor
  · intro h
    have hpos : (0 : Rat) < 100 := by decide +kernel
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hpos)
    have hsimp : ∀ x : Int, ((x : Rat) / 100) * 100 = (x : Rat) := fun x => by grind
    rw [hsimp a, hsimp b] at hm
    exact Rat.intCast_le_intCast.mp hm
  · intro h
    have hrat : (a : Rat) ≤ (b : Rat) := Rat.intCast_le_intCast.mpr h
    have hinv : (0 : Rat) ≤ (100 : Rat)⁻¹ := by decide +kernel
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right hrat hinv

/-- Helper: `councilCeiling` with `additionalPct = 0` equals `indexed`. -/
private theorem councilCeiling_zero_add (fBps : Nat) (hi : Int) :
    councilCeiling ⟨some fBps, 0⟩ fBps hi = indexed fBps hi := by
  unfold councilCeiling
  simp only [Nat.add_zero]
  omega

/-- Helper: core shared-domain bridge between `resolveIndexedBandRate` (Spec A) and `resolveLevel` (Spec B)
    when `additionalPct = 0`, `yr > 2016`, and `fBps = 100 * fPct` (`fPct > 0`). -/
private theorem resolve_band_equiv_council (code : Nat) (c : BlindTitleIXRemOpus.Cite)
    (lo hi : Nat) (hlo : lo ≤ hi) (yr fPct : Nat) (hyr : 2016 < yr) (hf : 0 < fPct)
    (aBani : Int) (hge : (lo : Int) * (fPct : Int) ≤ aBani) (hle : aBani ≤ (hi : Int) * (fPct : Int)) :
    resolveIndexedBandRate code (lo : Rat) (hi : Rat)
      ⟨yr, some (bpsToRat (100 * fPct)), some true⟩ (some (baniToLei aBani)) = .value (baniToLei aBani) ∧
    resolveLevel ⟨some (100 * fPct), 0⟩ c (lei (lo : Int)) (lei (hi : Int)) (.council aBani) = .ok aBani := by
  have hfPos : (0 : Rat) < bpsToRat (100 * fPct) := bpsToRat_pct_pos hf
  have hfn : ¬ (bpsToRat (100 * fPct) ≤ 0) := Rat.not_le.mpr hfPos
  have hloN : ¬ ((lo : Rat) < 0) := rat_not_lt_zero_of_nat lo
  have hhiN : ¬ ((hi : Rat) < (lo : Rat)) := Rat.not_lt.mpr (Rat.natCast_le_natCast.mpr hlo)
  have hyrN : ¬ (yr < 2016) := Nat.not_lt.mpr (Nat.le_of_lt hyr)
  have hyrNe : (yr == 2016) = false := beq_false_of_ne (Nat.ne_of_gt hyr)
  have hgeR : (lo : Rat) * bpsToRat (100 * fPct) ≤ baniToLei aBani := by
    rw [← baniToLei_mul_pct lo fPct]
    exact baniToLei_le_iff.mpr hge
  have hleR : baniToLei aBani ≤ (hi : Rat) * bpsToRat (100 * fPct) := by
    rw [← baniToLei_mul_pct hi fPct]
    exact baniToLei_le_iff.mpr hle
  have hlt1 : ¬ (baniToLei aBani < (lo : Rat) * bpsToRat (100 * fPct)) := Rat.not_lt.mpr hgeR
  have hlt2 : ¬ ((hi : Rat) * bpsToRat (100 * fPct) < baniToLei aBani) := Rat.not_lt.mpr hleR
  constructor
  · unfold resolveIndexedBandRate resolveArt491Factor
    have hcond1 : (decide ((lo : Rat) < 0) || decide ((hi : Rat) < (lo : Rat))) = false := by
      simp [hloN, hhiN]
    have hcond2 : (decide (baniToLei aBani < (lo : Rat) * bpsToRat (100 * fPct)) ||
        decide ((hi : Rat) * bpsToRat (100 * fPct) < baniToLei aBani)) = false := by
      simp [hlt1, hlt2]
    simp only [hcond1, hyrN, hyrNe, hfn, hcond2, Bool.false_eq_true, ↓reduceIte, bindV]
  · unfold resolveLevel
    simp only [show ¬ ((0 : Nat) > 100) by omega, ↓reduceIte, councilCeiling_zero_add,
      indexed_lei_pct, hge, hle, and_self]

/-- Helper: core shared-domain bridge for `Art. 491(1)` fallback (`hclAdoptedIndexation = some false`
    vs `.statutoryMaximum`). -/
private theorem resolve_band_equiv_fallback (code : Nat) (c : BlindTitleIXRemOpus.Cite)
    (lo hi : Nat) (hlo : lo ≤ hi) (yr fPct : Nat) (hyr : 2016 < yr) (hf : 0 < fPct)
    (hclOpt : Option Rat) :
    resolveIndexedBandRate code (lo : Rat) (hi : Rat)
      ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ hclOpt =
      .value (baniToLei ((hi : Int) * (fPct : Int))) ∧
    resolveLevel ⟨some (100 * fPct), 0⟩ c (lei (lo : Int)) (lei (hi : Int)) .statutoryMaximum =
      .ok ((hi : Int) * (fPct : Int)) := by
  have hfPos : (0 : Rat) < bpsToRat (100 * fPct) := bpsToRat_pct_pos hf
  have hlo0 : (0 : Rat) ≤ (lo : Rat) := by
    have : ((0 : Nat) : Rat) ≤ (lo : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le lo)
    simpa using this
  have hloHi : (lo : Rat) ≤ (hi : Rat) := Rat.natCast_le_natCast.mpr hlo
  constructor
  · rw [art491_no_hcl_indexation_forces_indexed_max code (lo : Rat) (hi : Rat)
      (bpsToRat (100 * fPct)) yr hyr hlo0 hloHi hfPos hclOpt]
    rw [baniToLei_mul_pct hi fPct]
  · unfold resolveLevel
    simp only [show ¬ ((0 : Nat) > 100) by omega, ↓reduceIte, indexed_lei_pct]

/-! ## 2. Universal Shared-Domain Equivalence Theorems (17 Kernel-Proved Theorems) -/

/-- **EQ-01 (`Art. 474(1) lit. a)–e)`)**: Urbanism certificate brackets for ALL positive integer areas
    `1 ≤ area ≤ 1,000 mp` agree identically between Spec A and Spec B (`lo * 100 = loBani`, `hi * 100 = hiBani`). -/
theorem eq01_urbanism_brackets_le1000 (area : Nat) (h1 : 1 ≤ area) (h2 : area ≤ 1000) :
    ∃ lo hi : Nat, lo ≤ hi ∧
      urbanismBaseBandLe1000 (area : Rat) = some ((lo : Rat), (hi : Rat)) ∧
      urbanismBand area = some (lei (lo : Int), lei (hi : Int)) := by
  have hpos : ¬ ((area : Rat) ≤ 0) := rat_pos_of_nat_pos (by omega)
  unfold urbanismBaseBandLe1000 urbanismBand
  simp only [hpos, ↓reduceIte]
  by_cases ha : area ≤ 150
  · refine ⟨5, 6, by omega, ?_, ?_⟩
    · have hR : (area : Rat) ≤ 150 := by simpa using rat_nat_le_lit area 150 ha
      simp only [hR, ↓reduceIte]; rfl
    · simp only [ha, ↓reduceIte]; rfl
  · have haR : ¬ ((area : Rat) ≤ 150) := by simpa using rat_nat_not_le_lit area 150 ha
    by_cases hb : area ≤ 250
    · refine ⟨6, 7, by omega, ?_, ?_⟩
      · have hR : (area : Rat) ≤ 250 := by simpa using rat_nat_le_lit area 250 hb
        simp only [haR, hR, ↓reduceIte]; rfl
      · simp only [ha, hb, ↓reduceIte]; rfl
    · have hbR : ¬ ((area : Rat) ≤ 250) := by simpa using rat_nat_not_le_lit area 250 hb
      by_cases hc : area ≤ 500
      · refine ⟨7, 9, by omega, ?_, ?_⟩
        · have hR : (area : Rat) ≤ 500 := by simpa using rat_nat_le_lit area 500 hc
          simp only [haR, hbR, hR, ↓reduceIte]; rfl
        · simp only [ha, hb, hc, ↓reduceIte]; rfl
      · have hcR : ¬ ((area : Rat) ≤ 500) := by simpa using rat_nat_not_le_lit area 500 hc
        by_cases hd : area ≤ 750
        · refine ⟨9, 12, by omega, ?_, ?_⟩
          · have hR : (area : Rat) ≤ 750 := by simpa using rat_nat_le_lit area 750 hd
            simp only [haR, hbR, hcR, hR, ↓reduceIte]; rfl
          · simp only [ha, hb, hc, hd, ↓reduceIte]; rfl
        · have hdR : ¬ ((area : Rat) ≤ 750) := by simpa using rat_nat_not_le_lit area 750 hd
          have heR : (area : Rat) ≤ 1000 := by simpa using rat_nat_le_lit area 1000 h2
          refine ⟨12, 14, by omega, ?_, ?_⟩
          · simp only [haR, hbR, hcR, hdR, heR, ↓reduceIte]; rfl
          · simp only [ha, hb, hc, hd, h2, ↓reduceIte]; rfl

/-- **EQ-02 (`Art. 474(1)–(2)` & `Art. 491(1)`)**: For ALL positive integer areas `1 ≤ area ≤ 1,000 mp`,
    ALL post-2016 years, ALL positive integer percentage inflation factors `fPct`, and `additionalPct = 0`,
    Spec A and Spec B agree universally on the `Art. 491(1)` fallback urban fee, AND on the rural 50% fee
    whenever the urban fee in bani is even (`2 ∣ hi * fPct`). -/
theorem eq02_urbanism_le1000_fallback_urban_and_rural (area yr fPct : Nat)
    (h1 : 1 ≤ area) (h2 : area ≤ 1000) (hyr : 2016 < yr) (hf : 0 < fPct) :
    ∃ uBani : Int,
      evalUrbanismCertificateFee .urban (area : Rat)
        ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none .none = .value (baniToLei uBani) ∧
      urbanismFee ⟨some (100 * fPct), 0⟩ .urban area .statutoryMaximum = .ok uBani ∧
      (2 ∣ uBani →
        evalUrbanismCertificateFee .rural (area : Rat)
          ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none .none = .value (baniToLei (uBani / 2)) ∧
        urbanismFee ⟨some (100 * fPct), 0⟩ .rural area .statutoryMaximum = .ok (uBani / 2)) := by
  obtain ⟨lo, hi, hlo, hA, hB⟩ := eq01_urbanism_brackets_le1000 area h1 h2
  obtain ⟨hResA, hResB⟩ := resolve_band_equiv_fallback 47401 ⟨474, 1⟩ lo hi hlo yr fPct hyr hf none
  have hpos : ¬ ((area : Rat) ≤ 0) := rat_pos_of_nat_pos (by omega)
  refine ⟨(hi : Int) * (fPct : Int), ?_, ?_, ?_⟩
  · unfold evalUrbanismCertificateFee evalChapterVPayableMultiplier
    have h10 : ((1 : Rat) == 0) = false := by decide +kernel
    simp only [hpos, h10, Bool.false_eq_true, ↓reduceIte, bindV, hA, hResA, Rat.mul_one]
  · unfold urbanismFee urbanismUrbanFee
    simp only [hB, hResB, BlindTitleIXRemOpus.Verdict.map]
  · intro heven
    have hnonneg : 0 ≤ (hi : Int) * (fPct : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg hi) (Int.natCast_nonneg fPct)
    have hpct : pct 5000 ((hi : Int) * (fPct : Int)) = ((hi : Int) * (fPct : Int)) / 2 := by
      unfold pct
      have hmax : max 0 ((hi : Int) * (fPct : Int)) = (hi : Int) * (fPct : Int) := by omega
      rw [hmax]
      omega
    have hdiv : baniToLei ((hi : Int) * (fPct : Int)) / 2 = baniToLei (((hi : Int) * (fPct : Int)) / 2) := by
      obtain ⟨k, hk⟩ := heven
      rw [hk]
      have h2k : (2 * k) / 2 = k := by omega
      rw [h2k]
      unfold baniToLei
      push_cast
      grind
    constructor
    · unfold evalUrbanismCertificateFee evalChapterVPayableMultiplier
      have h10 : ((1 : Rat) == 0) = false := by decide +kernel
      simp only [hpos, h10, Bool.false_eq_true, ↓reduceIte, bindV, hA, hResA, Rat.mul_one, hdiv]
    · unfold urbanismFee urbanismUrbanFee
      simp only [hB, hResB, BlindTitleIXRemOpus.Verdict.map, hpct]

/-- **EQ-03 (`Art. 474(1) lit. f)`)**: For ALL areas `area = 1000 + 100 * excessHundreds` (`excessHundreds ≥ 1`),
    ALL post-2016 years, and ALL positive integer percentage inflation factors `fPct`, Spec A and Spec B
    agree identically on the `14 + 0.01 * (area - 1000)` above-1,000 mp formula! -/
theorem eq03_urbanism_above1000 (excessHundreds yr fPct : Nat)
    (he : 1 ≤ excessHundreds) (hyr : 2016 < yr) (hf : 0 < fPct) :
    let area : Nat := 1000 + 100 * excessHundreds
    let expectedBani : Int := ((14 + excessHundreds : Nat) : Int) * (fPct : Int)
    evalUrbanismCertificateFee .urban (area : Rat)
      ⟨yr, some (bpsToRat (100 * fPct)), some true⟩ none .none = .value (baniToLei expectedBani) ∧
    urbanismFee ⟨some (100 * fPct), 0⟩ .urban area .statutoryMaximum = .ok expectedBani := by
  intro area expectedBani
  have hpos : ¬ ((area : Rat) ≤ 0) := rat_pos_of_nat_pos (by omega)
  have hn150 : ¬ ((area : Rat) ≤ 150) := by simpa using rat_nat_not_le_lit area 150 (by omega)
  have hn250 : ¬ ((area : Rat) ≤ 250) := by simpa using rat_nat_not_le_lit area 250 (by omega)
  have hn500 : ¬ ((area : Rat) ≤ 500) := by simpa using rat_nat_not_le_lit area 500 (by omega)
  have hn750 : ¬ ((area : Rat) ≤ 750) := by simpa using rat_nat_not_le_lit area 750 (by omega)
  have hn1000 : ¬ ((area : Rat) ≤ 1000) := by simpa using rat_nat_not_le_lit area 1000 (by omega)
  have hbandA : urbanismBaseBandLe1000 (area : Rat) = none := by
    unfold urbanismBaseBandLe1000
    simp only [hpos, hn150, hn250, hn500, hn750, hn1000, ↓reduceIte]
  have hbandB : urbanismBand area = none := by
    unfold urbanismBand
    simp only [show ¬ (area ≤ 150) by omega, show ¬ (area ≤ 250) by omega,
      show ¬ (area ≤ 500) by omega, show ¬ (area ≤ 750) by omega,
      show ¬ (area ≤ 1000) by omega, ↓reduceIte]
  have hfPos : (0 : Rat) < bpsToRat (100 * fPct) := bpsToRat_pct_pos hf
  have hfn : ¬ (bpsToRat (100 * fPct) ≤ 0) := Rat.not_le.mpr hfPos
  have hyrN : ¬ (yr < 2016) := Nat.not_lt.mpr (Nat.le_of_lt hyr)
  have hyrNe : (yr == 2016) = false := beq_false_of_ne (Nat.ne_of_gt hyr)
  constructor
  · unfold evalUrbanismCertificateFee evalChapterVPayableMultiplier resolveArt491Factor
    have h10 : ((1 : Rat) == 0) = false := by decide +kernel
    simp only [hpos, h10, Bool.false_eq_true, ↓reduceIte, bindV, hbandA, hyrN, hyrNe, hfn, Rat.mul_one]
    congr 1
    unfold baniToLei bpsToRat
    dsimp only [area, expectedBani]
    push_cast
    grind
  · unfold urbanismFee urbanismUrbanFee urbanismAbove1000 indexed lei
    simp only [hbandB, show ¬ ((0 : Nat) > 100) by omega, ↓reduceIte, BlindTitleIXRemOpus.Verdict.map]
    congr 1
    have hsub : area - 1000 = 100 * excessHundreds := by omega
    rw [hsub]
    have hnum : (14 * 100 + ((100 * excessHundreds : Nat) : Int)) * ((100 * fPct : Nat) : Int) =
        expectedBani * 10000 := by
      dsimp only [expectedBani]; push_cast; grind
    rw [hnum]
    exact Int.mul_ediv_cancel _ (by omega)

/-- **EQ-04 (`Art. 474(3)` & `(8)`)**: Extension of an urbanism certificate or building permit is
    universally `30%` of the initial fee across BOTH specs (exact whole bani for every multiple of `10` bani). -/
theorem eq04_extension_30pct (cat : ChapterVDocCategory) (k : Nat) :
    let initBani : Int := 10 * (k : Int)
    evalPermitOrCertExtensionFee cat (baniToLei initBani) .none =
      .value (baniToLei (extensionFee initBani)) := by
  intro initBani
  have hnonneg : ¬ (baniToLei initBani < 0) := by
    have h0 : (0 : Int) ≤ initBani := by omega
    have hle : baniToLei 0 ≤ baniToLei initBani := baniToLei_le_iff.mpr h0
    have hz : baniToLei 0 = 0 := by decide +kernel
    rw [hz] at hle
    exact Rat.not_lt.mpr hle
  unfold evalPermitOrCertExtensionFee evalChapterVPayableMultiplier extensionFee pct
  simp only [hnonneg, ↓reduceIte, bindV, Rat.mul_one]
  congr 1
  have hmax : max 0 initBani = initBani := by omega
  rw [hmax]
  have hdiv : initBani * ((3000 : Nat) : Int) / 10000 = 3 * (k : Int) := by
    dsimp only [initBani]; omega
  rw [hdiv]
  unfold baniToLei
  dsimp only [initBani]
  push_cast
  grind

/-- **EQ-05 (`Art. 474(4)`)**: Urbanism certificate endorsement (`≤ 15 lei`, indexed) agrees universally
    between Spec A and Spec B on both council rates in `[0, 15 * fPct]` and the `Art. 491(1)` fallback! -/
theorem eq05_urbanism_endorsement_le15 (yr fPct : Nat) (hyr : 2016 < yr) (hf : 0 < fPct)
    (aBani : Int) (hge : 0 ≤ aBani) (hle : aBani ≤ 15 * (fPct : Int)) :
    evalUrbanismEndorsementFee ⟨yr, some (bpsToRat (100 * fPct)), some true⟩ (some (baniToLei aBani)) .none =
      .value (baniToLei aBani) ∧
    urbanismEndorsementFee ⟨some (100 * fPct), 0⟩ (.council aBani) = .ok aBani ∧
    evalUrbanismEndorsementFee ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none .none =
      .value (baniToLei (15 * (fPct : Int))) ∧
    urbanismEndorsementFee ⟨some (100 * fPct), 0⟩ .statutoryMaximum = .ok (15 * (fPct : Int)) := by
  have h0f : ((0 : Nat) : Int) * (fPct : Int) ≤ aBani := by omega
  have hle' : aBani ≤ ((15 : Nat) : Int) * (fPct : Int) := by simpa using hle
  obtain ⟨hCA, hCB⟩ := resolve_band_equiv_council 47404 ⟨474, 4⟩ 0 15 (by omega) yr fPct hyr hf aBani h0f hle'
  obtain ⟨hFA, hFB⟩ := resolve_band_equiv_fallback 47404 ⟨474, 4⟩ 0 15 (by omega) yr fPct hyr hf none
  have h10 : ((1 : Rat) == 0) = false := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold evalUrbanismEndorsementFee resolveIndexedCappedRate evalChapterVPayableMultiplier
    simp only [h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
    have hCA' : resolveIndexedBandRate 47404 0 15 ⟨yr, some (bpsToRat (100 * fPct)), some true⟩
        (some (baniToLei aBani)) = .value (baniToLei aBani) := by simpa using hCA
    rw [hCA']; rfl
  · unfold urbanismEndorsementFee
    simpa [lei] using hCB
  · unfold evalUrbanismEndorsementFee resolveIndexedCappedRate evalChapterVPayableMultiplier
    simp only [h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
    have hFA' : resolveIndexedBandRate 47404 0 15 ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none =
        .value (baniToLei (15 * (fPct : Int))) := by simpa using hFA
    rw [hFA']; rfl
  · unfold urbanismEndorsementFee
    simpa [lei] using hFB

/-- **EQ-06 (`Art. 474(5)–(7)`)**: Building permit issuance (`0.5%` residential floored at `Art. 457`,
    `1%` non-residential) AND signed regularization difference agree universally between Spec A and Spec B
    on all nonnegative values in multiples of 2 lei (`200` bani, where `0.5%` is exact whole bani)! -/
theorem eq06_building_permit_and_regularization (use : BuildingUse) (d v457 paid2 : Nat) :
    let declBani : Int := 200 * (d : Int)
    let v457Bani : Int := 200 * (v457 : Int)
    let paidBani : Int := (paid2 : Int)
    evalBuildingPermitFee (useToSpecA use) (baniToLei declBani) (some (baniToLei v457Bani)) .none =
      .value (baniToLei (buildingPermitFee use declBani v457Bani)) ∧
    mapV (·.signedAdjustmentLei)
      (evalBuildingPermitRegularization (useToSpecA use) (baniToLei paidBani) (baniToLei declBani)
        (ymd 2026 5 4) (ymd 2026 6 1) (some (baniToLei v457Bani)) .none) =
      .value (baniToLei (buildingPermitRegularization use paidBani declBani v457Bani)) := by
  intro declBani v457Bani paidBani
  have hdn : ¬ (baniToLei declBani < 0) := by
    have h0 : (0 : Int) ≤ declBani := by omega
    have hle := baniToLei_le_iff.mpr h0
    have hz : baniToLei 0 = 0 := by decide +kernel
    rw [hz] at hle; exact Rat.not_lt.mpr hle
  have hvn : ¬ (baniToLei v457Bani < 0) := by
    have h0 : (0 : Int) ≤ v457Bani := by omega
    have hle := baniToLei_le_iff.mpr h0
    have hz : baniToLei 0 = 0 := by decide +kernel
    rw [hz] at hle; exact Rat.not_lt.mpr hle
  have hpn : ¬ (baniToLei paidBani < 0) := by
    have h0 : (0 : Int) ≤ paidBani := by omega
    have hle := baniToLei_le_iff.mpr h0
    have hz : baniToLei 0 = 0 := by decide +kernel
    rw [hz] at hle; exact Rat.not_lt.mpr hle
  have h10 : ((1 : Rat) == 0) = false := by decide +kernel
  have hMain : evalBuildingPermitFee (useToSpecA use) (baniToLei declBani) (some (baniToLei v457Bani)) .none =
      .value (baniToLei (buildingPermitFee use declBani v457Bani)) := by
    cases use with
    | residential =>
      unfold evalBuildingPermitFee useToSpecA evalChapterVPayableMultiplier buildingPermitRate
        buildingPermitFee buildingPermitRateBps buildingPermitBase pct ratMax
      simp only [hdn, hvn, h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
      congr 1
      by_cases hdv : d ≤ v457
      · have hleI : declBani ≤ v457Bani := by omega
        have hleR : baniToLei declBani ≤ baniToLei v457Bani := baniToLei_le_iff.mpr hleI
        simp only [hleR, ↓reduceIte]
        have hmax1 : max declBani v457Bani = v457Bani := by omega
        have hmax2 : max 0 v457Bani = v457Bani := by omega
        rw [hmax1, hmax2]
        have hdiv : v457Bani * ((50 : Nat) : Int) / 10000 = (v457 : Int) := by dsimp only [v457Bani]; omega
        rw [hdiv]
        unfold baniToLei; dsimp only [v457Bani]; push_cast; grind
      · have hgtI : v457Bani < declBani := by omega
        have hnotleR : ¬ (baniToLei declBani ≤ baniToLei v457Bani) := fun h =>
          by have := baniToLei_le_iff.mp h; omega
        simp only [hnotleR, ↓reduceIte]
        have hmax1 : max declBani v457Bani = declBani := by omega
        have hmax2 : max 0 declBani = declBani := by omega
        rw [hmax1, hmax2]
        have hdiv : declBani * ((50 : Nat) : Int) / 10000 = (d : Int) := by dsimp only [declBani]; omega
        rw [hdiv]
        unfold baniToLei; dsimp only [declBani]; push_cast; grind
    | other =>
      unfold evalBuildingPermitFee useToSpecA evalChapterVPayableMultiplier buildingPermitRate
        buildingPermitFee buildingPermitRateBps buildingPermitBase pct
      simp only [hdn, h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
      congr 1
      have hmax : max 0 declBani = declBani := by omega
      rw [hmax]
      have hdiv : declBani * ((100 : Nat) : Int) / 10000 = 2 * (d : Int) := by dsimp only [declBani]; omega
      rw [hdiv]
      unfold baniToLei; dsimp only [declBani]; push_cast; grind
  refine ⟨hMain, ?_⟩
  unfold mapV evalBuildingPermitRegularization buildingPermitRegularization
  simp only [hpn, ↓reduceIte]
  have hwd : RoFiscal.L3.CPFBridge.nextWorkingDayVerdict
      ((if ymd 2026 5 4 ≤ ymd 2026 6 1 then ymd 2026 5 4 else ymd 2026 6 1) + 15) =
      .value (ymd 2026 5 19) := by decide +kernel
  have hbv : ∀ {α β : Type} (a : α) (f : α → RoFiscal.Core.Verdict β), bindV (.value a) f = f a :=
    fun _ _ => rfl
  rw [hwd, hbv, hMain, hbv, hbv]
  exact congrArg RoFiscal.Core.Verdict.value (by
    generalize buildingPermitFee use declBani v457Bani = fBani
    unfold baniToLei; push_cast; grind)

/-- **EQ-07 (`Art. 474(9)`)**: Demolition permit fee (`0.1%`) agrees universally between Spec A and Spec B
    on all nonnegative values in multiples of 10 lei (`1,000` bani, where `0.1%` is exact whole bani). -/
theorem eq07_demolition_0_1pct (k : Nat) :
    let valBani : Int := 1000 * (k : Int)
    evalDemolitionPermitFee (baniToLei valBani) .none = .value (baniToLei (demolitionFee valBani)) := by
  intro valBani
  have hnn : ¬ (baniToLei valBani < 0) := by
    have h0 : (0 : Int) ≤ valBani := by omega
    have hle := baniToLei_le_iff.mpr h0
    have hz : baniToLei 0 = 0 := by decide +kernel
    rw [hz] at hle; exact Rat.not_lt.mpr hle
  unfold evalDemolitionPermitFee evalChapterVPayableMultiplier demolitionFee pct
  simp only [hnn, ↓reduceIte, bindV, Rat.mul_one]
  congr 1
  have hmax : max 0 valBani = valBani := by omega
  rw [hmax]
  have hdiv : valBani * ((10 : Nat) : Int) / 10000 = (k : Int) := by dsimp only [valBani]; omega
  rw [hdiv]
  unfold baniToLei; dsimp only [valBani]; push_cast; grind

/-- **EQ-08 (`Art. 474(10)`)**: Drilling & excavation fee (`0–15 lei/mp`, indexed) agrees universally
    between Spec A and Spec B for ALL `sqm : Nat`, post-2016 years, `fPct > 0`, and council rates in `[0, 15 * fPct]`. -/
theorem eq08_drilling_excavation (sqm yr fPct : Nat) (hyr : 2016 < yr) (hf : 0 < fPct)
    (aBani : Int) (hge : 0 ≤ aBani) (hle : aBani ≤ 15 * (fPct : Int)) :
    evalDrillingExcavationFee (sqm : Rat) ⟨yr, some (bpsToRat (100 * fPct)), some true⟩
      (some (baniToLei aBani)) .none = .value (baniToLei ((sqm : Int) * aBani)) ∧
    drillingFee ⟨some (100 * fPct), 0⟩ sqm (.council aBani) = .ok ((sqm : Int) * aBani) := by
  have h0f : ((0 : Nat) : Int) * (fPct : Int) ≤ aBani := by omega
  have hle' : aBani ≤ ((15 : Nat) : Int) * (fPct : Int) := by simpa using hle
  obtain ⟨hCA, hCB⟩ := resolve_band_equiv_council 47410 ⟨474, 10⟩ 0 15 (by omega) yr fPct hyr hf aBani h0f hle'
  have hnn : ¬ ((sqm : Rat) < 0) := rat_not_lt_zero_of_nat sqm
  have h10 : ((1 : Rat) == 0) = false := by decide +kernel
  constructor
  · unfold evalDrillingExcavationFee resolveIndexedCappedRate evalChapterVPayableMultiplier
    simp only [hnn, h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
    have hCA' : resolveIndexedBandRate 47410 0 15
        ⟨yr, some (bpsToRat (100 * fPct)), some true⟩ (some (baniToLei aBani)) =
        .value (baniToLei aBani) := by simpa using hCA
    rw [hCA']
    dsimp only [bindV]
    congr 1
    unfold baniToLei; push_cast; grind
  · unfold drillingFee
    have hCB' : resolveLevel ⟨some (100 * fPct), 0⟩ ⟨474, 10⟩ 0 (lei 15) (.council aBani) = .ok aBani := by
      simpa [lei] using hCB
    simp only [hCB', BlindTitleIXRemOpus.Verdict.map]

/-- **EQ-09 (`Art. 474(12)` & `(13)`)**: Site organization (`3%`, when NOT included in another building permit)
    and camping (`2%`) fees agree universally between Spec A and Spec B for ALL `valLei : Nat`! -/
theorem eq09_site_org_3pct_and_camping_2pct (valLei : Nat) :
    evalSiteOrganizationFee (valLei : Rat) (some false) .none =
      .value (baniToLei (siteOrganizationFee (lei (valLei : Int)))) ∧
    evalCampingPermitFee (valLei : Rat) .none =
      .value (baniToLei (campingFee (lei (valLei : Int)))) := by
  have hnn : ¬ ((valLei : Rat) < 0) := rat_not_lt_zero_of_nat valLei
  constructor
  · unfold evalSiteOrganizationFee evalChapterVPayableMultiplier siteOrganizationFee pct lei
    simp only [hnn, ↓reduceIte, bindV, Rat.mul_one]
    congr 1
    have hmax : max 0 ((valLei : Int) * 100) = (valLei : Int) * 100 := by omega
    rw [hmax]
    have hdiv : (valLei : Int) * 100 * ((300 : Nat) : Int) / 10000 = 3 * (valLei : Int) := by omega
    rw [hdiv]
    unfold baniToLei; push_cast; grind
  · unfold evalCampingPermitFee evalChapterVPayableMultiplier campingFee pct lei
    simp only [hnn, ↓reduceIte, bindV, Rat.mul_one]
    congr 1
    have hmax : max 0 ((valLei : Int) * 100) = (valLei : Int) * 100 := by omega
    rw [hmax]
    have hdiv : (valLei : Int) * 100 * ((200 : Nat) : Int) / 10000 = 2 * (valLei : Int) := by omega
    rw [hdiv]
    unfold baniToLei; push_cast; grind

/-- **EQ-10 (`Art. 474(14)–(16)`)**: Public space kiosk/panel placement (`≤ 8 lei/mp`), utility connections
    (`≤ 13 lei/connection`), and street nomenclature (`≤ 9 lei`) agree universally between Spec A and Spec B
    on the `Art. 491(1)` fallback for ALL whole `sqm : Nat`, `conns : Nat`, `yr > 2016`, `fPct > 0`! -/
theorem eq10_kiosks_utilities_and_street_address (sqm conns yr fPct : Nat)
    (hyr : 2016 < yr) (hf : 0 < fPct) :
    evalPublicSpaceKioskPanelAuthFee (sqm : Rat) ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none .none =
      .value (baniToLei ((sqm : Int) * (8 * (fPct : Int)))) ∧
    publicSpacePlacementFee ⟨some (100 * fPct), 0⟩ (100 * sqm) .statutoryMaximum =
      .ok ((sqm : Int) * (8 * (fPct : Int))) ∧
    evalUtilityConnectionsAuthFee conns ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none .none =
      .value (baniToLei ((conns : Int) * (13 * (fPct : Int)))) ∧
    utilityConnectionFee ⟨some (100 * fPct), 0⟩ conns .statutoryMaximum =
      .ok ((conns : Int) * (13 * (fPct : Int))) ∧
    evalStreetNomenclatureCertFee ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none .none =
      .value (baniToLei (9 * (fPct : Int))) ∧
    streetAddressFee ⟨some (100 * fPct), 0⟩ .statutoryMaximum = .ok (9 * (fPct : Int)) := by
  obtain ⟨h8A, h8B⟩ := resolve_band_equiv_fallback 47414 ⟨474, 14⟩ 0 8 (by omega) yr fPct hyr hf none
  obtain ⟨h13A, h13B⟩ := resolve_band_equiv_fallback 47415 ⟨474, 15⟩ 0 13 (by omega) yr fPct hyr hf none
  obtain ⟨h9A, h9B⟩ := resolve_band_equiv_fallback 47416 ⟨474, 16⟩ 0 9 (by omega) yr fPct hyr hf none
  have h10 : ((1 : Rat) == 0) = false := by decide +kernel
  have hnn : ¬ ((sqm : Rat) < 0) := rat_not_lt_zero_of_nat sqm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold evalPublicSpaceKioskPanelAuthFee resolveIndexedCappedRate evalChapterVPayableMultiplier
    simp only [hnn, h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
    have h8A' : resolveIndexedBandRate 47414 0 8 ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none =
        .value (baniToLei (8 * (fPct : Int))) := by simpa using h8A
    rw [h8A']; dsimp only [bindV]; congr 1; unfold baniToLei; push_cast; grind
  · unfold publicSpacePlacementFee
    have h8B' : resolveLevel ⟨some (100 * fPct), 0⟩ ⟨474, 14⟩ 0 (lei 8) .statutoryMaximum =
        .ok (8 * (fPct : Int)) := by simpa [lei] using h8B
    simp only [h8B', BlindTitleIXRemOpus.Verdict.map]
    congr 1
    have hnum : ((100 * sqm : Nat) : Int) * (8 * (fPct : Int)) = ((sqm : Int) * (8 * (fPct : Int))) * 100 := by
      push_cast; grind
    rw [hnum]
    exact Int.mul_ediv_cancel _ (by omega)
  · unfold evalUtilityConnectionsAuthFee resolveIndexedCappedRate evalChapterVPayableMultiplier
    simp only [h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
    have h13A' : resolveIndexedBandRate 47415 0 13 ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none =
        .value (baniToLei (13 * (fPct : Int))) := by simpa using h13A
    rw [h13A']; dsimp only [bindV]; congr 1; unfold baniToLei; push_cast; grind
  · unfold utilityConnectionFee
    have h13B' : resolveLevel ⟨some (100 * fPct), 0⟩ ⟨474, 15⟩ 0 (lei 13) .statutoryMaximum =
        .ok (13 * (fPct : Int)) := by simpa [lei] using h13B
    simp only [h13B', BlindTitleIXRemOpus.Verdict.map]
  · unfold evalStreetNomenclatureCertFee resolveIndexedCappedRate evalChapterVPayableMultiplier
    simp only [h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
    have h9A' : resolveIndexedBandRate 47416 0 9 ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none =
        .value (baniToLei (9 * (fPct : Int))) := by simpa using h9A
    rw [h9A']; rfl
  · unfold streetAddressFee
    simpa [lei] using h9B

/-- **EQ-11 (`Art. 475(1)–(2)`)**: Sanitary operating permit (`≤ 20 lei`) and agricultural producer
    certificate/booklet (`≤ 80 lei`) agree universally between Spec A and Spec B! -/
theorem eq11_sanitary_and_producer_permits (yr fPct : Nat) (hyr : 2016 < yr) (hf : 0 < fPct) :
    evalSanitaryPermitFee ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none .none =
      .value (baniToLei (20 * (fPct : Int))) ∧
    sanitaryPermitFee ⟨some (100 * fPct), 0⟩ .statutoryMaximum = .ok (20 * (fPct : Int)) ∧
    evalAgriculturalProducerCertFee ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none .none =
      .value (baniToLei (80 * (fPct : Int))) ∧
    producerCertFee ⟨some (100 * fPct), 0⟩ .statutoryMaximum = .ok (80 * (fPct : Int)) := by
  obtain ⟨h20A, h20B⟩ := resolve_band_equiv_fallback 47501 ⟨475, 1⟩ 0 20 (by omega) yr fPct hyr hf none
  obtain ⟨h80A, h80B⟩ := resolve_band_equiv_fallback 47502 ⟨475, 2⟩ 0 80 (by omega) yr fPct hyr hf none
  have h10 : ((1 : Rat) == 0) = false := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold evalSanitaryPermitFee resolveIndexedCappedRate evalChapterVPayableMultiplier
    simp only [h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
    have h20A' : resolveIndexedBandRate 47501 0 20 ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none =
        .value (baniToLei (20 * (fPct : Int))) := by simpa using h20A
    rw [h20A']; rfl
  · unfold sanitaryPermitFee; simpa [lei] using h20B
  · unfold evalAgriculturalProducerCertFee resolveIndexedCappedRate evalChapterVPayableMultiplier
    simp only [h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
    have h80A' : resolveIndexedBandRate 47502 0 80 ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none =
        .value (baniToLei (80 * (fPct : Int))) := by simpa using h80A
    rw [h80A']; rfl
  · unfold producerCertFee; simpa [lei] using h80B

/-- **EQ-12 (`Art. 475(3)`)**: HoReCa / recreation CAEN membership (`561`, `563`, `932`) AND both
    surface tiers (`≤ 500 mp -> ≤ 4,000 lei`, `> 500 mp -> ≤ 8,000 lei`) agree universally across BOTH specs! -/
theorem eq12_horeca_caen_and_tiers (caen area yr fPct : Nat)
    (h1 : 1 ≤ area) (hyr : 2016 < yr) (hf : 0 < fPct) :
    isHorecaCaenGroupArt475 caen = decide (caen ∈ horecaCaenGroups) ∧
    (caen ∈ horecaCaenGroups →
      let cap : Nat := if area ≤ 500 then 4000 else 8000
      evalHorecaOperatingVisaFee caen (area : Rat)
        ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none .none =
        .value (baniToLei ((cap : Int) * (fPct : Int))) ∧
      horecaFee ⟨some (100 * fPct), 0⟩ caen area .statutoryMaximum =
        some (.ok ((cap : Int) * (fPct : Int)))) := by
  have hmem : isHorecaCaenGroupArt475 caen = decide (caen ∈ horecaCaenGroups) := by
    unfold isHorecaCaenGroupArt475 horecaCaenGroups
    by_cases h561 : caen = 561
    · subst h561; decide +kernel
    · by_cases h563 : caen = 563
      · subst h563; decide +kernel
      · by_cases h932 : caen = 932
        · subst h932; decide +kernel
        · simp [h561, h563, h932]
  refine ⟨hmem, fun hIn => ?_⟩
  have hpos : ¬ ((area : Rat) ≤ 0) := rat_pos_of_nat_pos (by omega)
  have his : isHorecaCaenGroupArt475 caen = true := by rw [hmem]; exact decide_eq_true hIn
  have h10 : ((1 : Rat) == 0) = false := by decide +kernel
  by_cases ha : area ≤ 500
  · obtain ⟨hA, hB⟩ := resolve_band_equiv_fallback 47503 ⟨475, 3⟩ 0 4000 (by omega) yr fPct hyr hf none
    have haR : (area : Rat) ≤ 500 := by simpa using rat_nat_le_lit area 500 ha
    constructor
    · unfold evalHorecaOperatingVisaFee resolveIndexedCappedRate evalChapterVPayableMultiplier
      simp only [hpos, his, Bool.not_true, h10, Bool.false_eq_true, ↓reduceIte, bindV, haR, ha, Rat.mul_one]
      have hA' : resolveIndexedBandRate 47503 0 4000 ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none =
          .value (baniToLei (4000 * (fPct : Int))) := by simpa using hA
      rw [hA']; rfl
    · unfold horecaFee
      simp only [hIn, ↓reduceIte, ha]
      exact congrArg some (by simpa [lei] using hB)
  · obtain ⟨hA, hB⟩ := resolve_band_equiv_fallback 47503 ⟨475, 3⟩ 0 8000 (by omega) yr fPct hyr hf none
    have haR : ¬ ((area : Rat) ≤ 500) := by simpa using rat_nat_not_le_lit area 500 ha
    constructor
    · unfold evalHorecaOperatingVisaFee resolveIndexedCappedRate evalChapterVPayableMultiplier
      simp only [hpos, his, Bool.not_true, h10, Bool.false_eq_true, ↓reduceIte, bindV, haR, ha, Rat.mul_one]
      have hA' : resolveIndexedBandRate 47503 0 8000 ⟨yr, some (bpsToRat (100 * fPct)), some false⟩ none =
          .value (baniToLei (8000 * (fPct : Int))) := by simpa using hA
      rw [hA']; rfl
    · unfold horecaFee
      simp only [hIn, ↓reduceIte, ha]
      exact congrArg some (by simpa [lei] using hB)

/-- **EQ-13 (`Art. 476(1) lit. a)–k)`)**: Exhaustive `11 × 15 = 165`-case universal equivalence proving
    BOTH specs assign the exact same document-level exemption scope to every mandatory `Art. 476(1)` ground! -/
theorem eq13_art476_mandatory_scoping_exhaustive (e : MandatoryExemption) (d : Document) :
    (evalChapterVPayableMultiplier (docToSpecACat d) (mandatoryExToSpecA e) == .value 0) = e.covers d := by
  cases e <;> cases d <;> decide +kernel

/-- **EQ-14 (`Art. 477` & `Art. 479(1)`)**: Advertising services tax (`1%–3%` on contract + decoration/maintenance,
    excl. VAT; mass-media exclusion; public-institution economic vs non-economic rule) agrees universally across
    BOTH specs for ALL `vLei decLei : Nat` and ALL integer percentage rates `ratePct ∈ {1, 2, 3}` (`additionalPct = 0`)! -/
theorem eq14_advertising_services_and_exclusions (vLei decLei ratePct : Nat)
    (hr1 : 1 ≤ ratePct) (hr3 : ratePct ≤ 3) (ctx : LocalContext) (hadd : ctx.additionalPct = 0) :
    let rRat : Rat := (ratePct : Rat) / 100
    let rBps : Nat := 100 * ratePct
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, (vLei : Rat), (decLei : Rat), false, none, some rRat⟩ =
      .value (baniToLei (((vLei + decLei : Nat) : Int) * (ratePct : Int))) ∧
    advertisingServicesTax ctx (some rBps) .other false false (lei (vLei : Int)) (lei (decLei : Int)) =
      .ok (((vLei + decLei : Nat) : Int) * (ratePct : Int)) ∧
    (evalAdvertisingServicesTax ⟨.internet, (vLei : Rat), (decLei : Rat), false, none, some rRat⟩ = .value 0 ∧
     advertisingServicesTax ctx (some rBps) .massMedia false false (lei (vLei : Int)) (lei (decLei : Int)) = .exempt ⟨477, 1⟩) ∧
    (evalAdvertisingServicesTax ⟨.otherContractualPublicity, (vLei : Rat), (decLei : Rat), true, some false, some rRat⟩ = .value 0 ∧
     advertisingServicesTax ctx (some rBps) .other true false (lei (vLei : Int)) (lei (decLei : Int)) = .exempt ⟨479, 1⟩) := by
  intro rRat rBps
  have hvnn : ¬ ((vLei : Rat) < 0) := rat_not_lt_zero_of_nat vLei
  have hdnn : ¬ ((decLei : Rat) < 0) := rat_not_lt_zero_of_nat decLei
  have hcond : (decide ((vLei : Rat) < 0) || decide ((decLei : Rat) < 0)) = false := by simp [hvnn, hdnn]
  have h1le : (1 : Rat) / 100 ≤ rRat := by
    dsimp only [rRat]
    rw [Rat.div_def, Rat.div_def]
    have h : (1 : Rat) ≤ (ratePct : Rat) := by simpa using rat_nat_le_lit 1 ratePct hr1
    exact Rat.mul_le_mul_of_nonneg_right h (by decide +kernel)
  have hle3 : rRat ≤ (3 : Rat) / 100 := by
    dsimp only [rRat]
    rw [Rat.div_def, Rat.div_def]
    have h : (ratePct : Rat) ≤ (3 : Rat) := by simpa using rat_nat_le_lit ratePct 3 hr3
    exact Rat.mul_le_mul_of_nonneg_right h (by decide +kernel)
  have hrCond : (decide (rRat < (1 : Rat) / 100) || decide ((3 : Rat) / 100 < rRat)) = false := by
    simp [Rat.not_lt.mpr h1le, Rat.not_lt.mpr hle3]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold evalAdvertisingServicesTax isMassMediaExcludedArt477 resolvePercentRate
    simp only [hcond, hrCond, Bool.false_eq_true, Bool.not_false, ↓reduceIte, bindV]
    congr 1
    unfold baniToLei; dsimp only [rRat]; push_cast; grind
  · unfold advertisingServicesTax resolveRate advertisingValue pct lei
    simp only [hadd, show ¬ ((0 : Nat) > 100) by omega, Nat.add_zero, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show 100 ≤ rBps ∧ rBps ≤ 300 * 100 / 100 by omega, and_self, BlindTitleIXRemOpus.Verdict.map]
    congr 1
    have hmax : max 0 ((vLei : Int) * 100 + (decLei : Int) * 100) = ((vLei + decLei : Nat) : Int) * 100 := by
      push_cast; omega
    rw [hmax]
    have hnum : ((vLei + decLei : Nat) : Int) * 100 * (rBps : Int) =
        (((vLei + decLei : Nat) : Int) * (ratePct : Int)) * 10000 := by
      dsimp only [rBps]; push_cast; grind
    rw [hnum]
    exact Int.mul_ediv_cancel _ (by omega)
  · unfold evalAdvertisingServicesTax isMassMediaExcludedArt477
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  · rfl
  · unfold evalAdvertisingServicesTax isMassMediaExcludedArt477
    simp only [hcond, Bool.false_eq_true, Bool.not_true, ↓reduceIte, bindV]
  · rfl

/-- **EQ-15 (`Art. 478` & `Art. 479`)**: Outdoor display tax agrees universally on ALL whole-meter
    dimensions `L W ≥ 1`, `months ∈ [1, 12]`, `fiscalYear = 2026`, `fPct > 0`, and council rates
    `12 * k` bani (`≤ cap * fPct`) AND on ALL 6 `Art. 479` / `Art. 478(1)` exemptions! -/
theorem eq15_display_whole_sqm_and_art479 (place : DisplayPlace) (L W months fPct k : Nat)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hm1 : 1 ≤ months) (hm12 : months ≤ 12) (hf : 0 < fPct)
    (hk : 12 * (k : Int) ≤ (match place with | .economicActivitySite => 32 | .elsewhere => 23) * (fPct : Int)) :
    let rBani : Int := 12 * (k : Int)
    let expectedBani : Int := ((L * W : Nat) : Int) * (k : Int) * (months : Int)
    mapV (·.proratedFeeLei)
      (evalDisplayFee (displayPlaceToSpecA place) (L : Rat) (W : Rat) months
        ⟨2026, some (bpsToRat (100 * fPct)), some true⟩ (some (baniToLei rBani)) .none) =
      .value (baniToLei expectedBani) ∧
    displayTax ⟨some (100 * fPct), 0⟩ place (100 * (L * W)) months (.council rBani) none =
      .ok expectedBani ∧
    (∀ e : DisplayExemption,
      evalDisplayFee (displayPlaceToSpecA place) (L : Rat) (W : Rat) months
        ⟨2026, none, none⟩ none (displayExToSpecA e) = .value ⟨0, 0, 0, 0, .noneDue⟩ ∧
      displayTax ⟨none, 0⟩ place (100 * (L * W)) months .statutoryMaximum (some e) = .exempt e.cite) := by
  intro rBani expectedBani
  have hLp : ¬ ((L : Rat) ≤ 0) := rat_pos_of_nat_pos (by omega)
  have hWp : ¬ ((W : Rat) ≤ 0) := rat_pos_of_nat_pos (by omega)
  have hm1n : ¬ (months < 1) := by omega
  have hm12n : ¬ (12 < months) := by omega
  have hguard : (decide ((L : Rat) ≤ 0) || decide ((W : Rat) ≤ 0) ||
      decide (months < 1) || decide (12 < months)) = false := by simp [hLp, hWp, hm1n, hm12n]
  have hceil : ceilNonnegRat ((L : Rat) * (W : Rat)) = L * W := by
    have hmul : (L : Rat) * (W : Rat) = ((L * W : Nat) : Rat) := by push_cast; rfl
    rw [hmul]
    unfold ceilNonnegRat
    have hpos : ¬ (((L * W : Nat) : Rat) ≤ 0) := rat_pos_of_nat_pos (Nat.mul_pos (by omega) (by omega))
    simp only [hpos, ↓reduceIte]
    have hfl : (((L * W : Nat) : Rat)).floor = ((L * W : Nat) : Int) := by
      have hcast : ((L * W : Nat) : Rat) = (((L * W : Nat) : Int) : Rat) := by push_cast; rfl
      rw [hcast, Rat.floor_intCast]
    rw [hfl]
    simp only [Int.toNat_natCast, beq_self_eq_true, ↓reduceIte]
  have hschedOk : ∀ fee : Rat, 0 ≤ fee →
      ∃ s, buildDisplayPaymentSchedule 2026 fee = .value s := by
    intro fee hfee
    unfold buildDisplayPaymentSchedule
    have hnn : ¬ (fee < 0) := Rat.not_lt.mpr hfee
    simp only [hnn, ↓reduceIte]
    by_cases hz : (fee == 0) = true
    · exact ⟨.noneDue, by simp [hz]⟩
    · have hmar : RoFiscal.L3.CPFBridge.nextWorkingDayVerdict (ymd ((2026 : Nat) : Int) 3 31) =
          .value (ymd 2026 3 31) := by decide +kernel
      have hsep : RoFiscal.L3.CPFBridge.nextWorkingDayVerdict (ymd (2026 : Int) 9 30) =
          .value (ymd 2026 9 30) := by decide +kernel
      simp only [hz, Bool.false_eq_true, ↓reduceIte, hmar, bindV]
      by_cases h50 : fee ≤ 50
      · exact ⟨.singlePayment fee (ymd 2026 3 31), by simp [h50]⟩
      · exact ⟨.twoEqualInstalments (fee / 2) (ymd 2026 3 31) (ymd 2026 9 30), by simp [h50, hsep, bindV]⟩
  have hprorEq : ((L * W : Nat) : Rat) * baniToLei rBani * ((months : Rat) / 12) = baniToLei expectedBani := by
    unfold baniToLei; dsimp only [rBani, expectedBani]; push_cast; grind
  have hprorNN : (0 : Rat) ≤ baniToLei expectedBani := by
    have h0 : (0 : Int) ≤ expectedBani := by
      dsimp only [expectedBani]
      exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    have hle := baniToLei_le_iff.mpr h0
    have hz : baniToLei 0 = 0 := by decide +kernel
    rwa [hz] at hle
  obtain ⟨sched, hsched⟩ := hschedOk (baniToLei expectedBani) hprorNN
  have hcap : ∀ cap : Nat, rBani ≤ (cap : Int) * (fPct : Int) →
      resolveIndexedCappedRate 47802 (cap : Rat) ⟨2026, some (bpsToRat (100 * fPct)), some true⟩
        (some (baniToLei rBani)) = .value (baniToLei rBani) ∧
      resolveLevel ⟨some (100 * fPct), 0⟩ ⟨478, 2⟩ 0 (lei (cap : Int)) (.council rBani) = .ok rBani := by
    intro cap hkle
    have h0r : ((0 : Nat) : Int) * (fPct : Int) ≤ rBani := by omega
    obtain ⟨hA, hB⟩ := resolve_band_equiv_council 47802 ⟨478, 2⟩ 0 cap (by omega) 2026 fPct (by omega) hf rBani h0r hkle
    exact ⟨by simpa [resolveIndexedCappedRate] using hA, by simpa [lei] using hB⟩
  refine ⟨?_, ?_, ?_⟩
  · cases place with
    | economicActivitySite =>
      obtain ⟨hA, _⟩ := hcap 32 hk
      have hA' : resolveIndexedCappedRate 47802 32 ⟨2026, some (bpsToRat (100 * fPct)), some true⟩
          (some (baniToLei rBani)) = .value (baniToLei rBani) := by simpa using hA
      unfold mapV evalDisplayFee displayPlaceToSpecA evalDisplayExemptArt479
      simp only [hguard, Bool.false_eq_true, ↓reduceIte, bindV, hA', hceil, hprorEq, hsched]
    | elsewhere =>
      obtain ⟨hA, _⟩ := hcap 23 hk
      have hA' : resolveIndexedCappedRate 47802 23 ⟨2026, some (bpsToRat (100 * fPct)), some true⟩
          (some (baniToLei rBani)) = .value (baniToLei rBani) := by simpa using hA
      unfold mapV evalDisplayFee displayPlaceToSpecA evalDisplayExemptArt479
      simp only [hguard, Bool.false_eq_true, ↓reduceIte, bindV, hA', hceil, hprorEq, hsched]
  · cases place with
    | economicActivitySite =>
      obtain ⟨_, hB⟩ := hcap 32 hk
      have hB' : resolveLevel ⟨some (100 * fPct), 0⟩ ⟨478, 2⟩ 0 (lei 32) (.council rBani) = .ok rBani := by
        simpa [lei] using hB
      unfold displayTax displayCap
      simp only [hB', BlindTitleIXRemOpus.Verdict.map, show min months 12 = months by omega]
      congr 1
      have hnum : ((100 * (L * W) : Nat) : Int) * rBani * (months : Int) = expectedBani * (100 * 12) := by
        dsimp only [rBani, expectedBani]; push_cast; grind
      rw [hnum]
      exact Int.mul_ediv_cancel _ (by omega)
    | elsewhere =>
      obtain ⟨_, hB⟩ := hcap 23 hk
      have hB' : resolveLevel ⟨some (100 * fPct), 0⟩ ⟨478, 2⟩ 0 (lei 23) (.council rBani) = .ok rBani := by
        simpa [lei] using hB
      unfold displayTax displayCap
      simp only [hB', BlindTitleIXRemOpus.Verdict.map, show min months 12 = months by omega]
      congr 1
      have hnum : ((100 * (L * W) : Nat) : Int) * rBani * (months : Int) = expectedBani * (100 * 12) := by
        dsimp only [rBani, expectedBani]; push_cast; grind
      rw [hnum]
      exact Int.mul_ediv_cancel _ (by omega)
  · intro e
    constructor
    · cases e <;> unfold evalDisplayFee displayExToSpecA evalDisplayExemptArt479 <;>
        simp only [hguard, Bool.false_eq_true, ↓reduceIte, bindV]
    · rfl

/-- **EQ-16 (`Arts. 480–482`)**: Shows tax (`≤ 2%` culture/sport, `≤ 5%` other, with valid pre-sale
    written charity deduction and registered humanitarian exemption) agrees universally between Spec A and Spec B! -/
theorem eq16_shows_tax_charity_and_humanitarian (kind : ShowKind) (recLei charLei ratePct : Nat)
    (hch : charLei ≤ recLei)
    (hr : ratePct ≤ (match kind with | .listedCultureOrSport => 2 | .otherArtistic => 5))
    (ctx : LocalContext) (hadd : ctx.additionalPct = 0) :
    let rRat : Rat := (ratePct : Rat) / 100
    let rBps : Nat := 100 * ratePct
    let netLei : Int := (recLei : Int) - (charLei : Int)
    evalShowTax ⟨showKindToSpecA kind, (recLei : Rat), (charLei : Rat), some true, .nonHumanitarian, some rRat⟩ =
      .value (baniToLei (netLei * (ratePct : Int))) ∧
    showTax ctx kind (some rBps) false (lei (recLei : Int)) (lei (charLei : Int)) =
      .ok (netLei * (ratePct : Int)) ∧
    evalShowTax ⟨showKindToSpecA kind, (recLei : Rat), 0, none, .humanitarian (some true), some rRat⟩ = .value 0 ∧
    showTax ctx kind (some rBps) true (lei (recLei : Int)) 0 = .exempt ⟨482, 0⟩ := by
  intro rRat rBps netLei
  have hrnn : ¬ ((recLei : Rat) < 0) := rat_not_lt_zero_of_nat recLei
  have hcnn : ¬ ((charLei : Rat) < 0) := rat_not_lt_zero_of_nat charLei
  have hcle : ¬ ((recLei : Rat) < (charLei : Rat)) := Rat.not_lt.mpr (Rat.natCast_le_natCast.mpr hch)
  have hcond : (decide ((recLei : Rat) < 0) || decide ((charLei : Rat) < 0) ||
      decide ((recLei : Rat) < (charLei : Rat))) = false := by simp [hrnn, hcnn, hcle]
  have hr0 : (0 : Rat) ≤ rRat := by
    dsimp only [rRat]; rw [Rat.div_def]
    have h : (0 : Rat) ≤ (ratePct : Rat) := by simpa using rat_nat_le_lit 0 ratePct (Nat.zero_le ratePct)
    exact Rat.mul_nonneg h (by decide +kernel)
  have hrmax : rRat ≤ maxShowTaxRate (showKindToSpecA kind) := by
    cases kind with
    | listedCultureOrSport =>
      dsimp only [showKindToSpecA, maxShowTaxRate, rRat] at hr ⊢
      rw [Rat.div_def, Rat.div_def]
      have h : (ratePct : Rat) ≤ 2 := by simpa using rat_nat_le_lit ratePct 2 hr
      exact Rat.mul_le_mul_of_nonneg_right h (by decide +kernel)
    | otherArtistic =>
      dsimp only [showKindToSpecA, maxShowTaxRate, rRat] at hr ⊢
      rw [Rat.div_def, Rat.div_def]
      have h : (ratePct : Rat) ≤ 5 := by simpa using rat_nat_le_lit ratePct 5 hr
      exact Rat.mul_le_mul_of_nonneg_right h (by decide +kernel)
  have hrCond : (decide (rRat < 0) || decide (maxShowTaxRate (showKindToSpecA kind) < rRat)) = false := by
    simp [Rat.not_lt.mpr hr0, Rat.not_lt.mpr hrmax]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold evalShowTax resolvePercentRate
    simp only [hcond, hrCond, Bool.false_eq_true, ↓reduceIte, bindV]
    by_cases hcz : ((charLei : Rat) == 0) = true
    · have hceq : (charLei : Rat) = 0 := by simpa using hcz
      have hceqn : charLei = 0 := by
        have : ((charLei : Rat)) = ((0 : Nat) : Rat) := hceq
        exact Rat.natCast_inj.mp this
      simp only [hcz, ↓reduceIte, bindV]
      congr 1; subst hceqn; unfold baniToLei; dsimp only [netLei, rRat]; push_cast; grind
    · simp only [hcz, Bool.false_eq_true, ↓reduceIte, bindV]
      congr 1; unfold baniToLei; dsimp only [netLei, rRat]; push_cast; grind
  · unfold showTax resolveRate showTaxBase pct lei
    have hcap : rBps ≤ showRateCapBps kind * 100 / 100 := by
      cases kind <;> dsimp only [showRateCapBps, rBps] at hr ⊢ <;> omega
    simp only [hadd, show ¬ ((0 : Nat) > 100) by omega, Nat.add_zero, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_le, hcap, and_self, BlindTitleIXRemOpus.Verdict.map]
    congr 1
    have hmax : max 0 ((recLei : Int) * 100 - (charLei : Int) * 100) = netLei * 100 := by
      dsimp only [netLei]; omega
    rw [hmax]
    have hnum : netLei * 100 * (rBps : Int) = (netLei * (ratePct : Int)) * 10000 := by
      dsimp only [rBps]; push_cast; grind
    rw [hnum]
    exact Int.mul_ediv_cancel _ (by omega)
  · have hcond0 : (decide ((recLei : Rat) < 0) || decide ((0 : Rat) < 0) ||
        decide ((recLei : Rat) < 0)) = false := by
      have h0 : ¬ ((0 : Rat) < 0) := by decide +kernel
      simp [hrnn, h0]
    unfold evalShowTax
    simp only [hcond0, Bool.false_eq_true, ↓reduceIte, bindV]
  · rfl

/-- **EQ-17 (`Art. 491(1)` Guard Universality)**: For ANY post-2016 fiscal year, omitting the
    cumulative inflation indexation factor ALWAYS blocks fixed-leu rate resolution in BOTH Spec A
    and Spec B — neither spec EVER returns unindexed 2016 statutory caps as a 2026 fee! -/
theorem eq17_art491_missing_factor_blocks_both (code : Nat) (c : BlindTitleIXRemOpus.Cite)
    (lo hi yr addPct : Nat) (hlo : lo ≤ hi) (hyr : 2016 < yr) (hadd : addPct ≤ 100)
    (hclAdopted : Option Bool) (hclRate : Option Rat) (lvl : Level) :
    resolveIndexedBandRate code (lo : Rat) (hi : Rat) ⟨yr, none, hclAdopted⟩ hclRate =
      .blocked blockerMissingArt491Indexation ∧
    resolveLevel ⟨none, addPct⟩ c (lei (lo : Int)) (lei (hi : Int)) lvl =
      .blocked (.missingIndexationFactor c) := by
  have hlo0 : (0 : Rat) ≤ (lo : Rat) := by simpa using rat_nat_le_lit 0 lo (Nat.zero_le lo)
  exact ⟨art491_post2016_blocks_without_indexation code (lo : Rat) (hi : Rat) yr hyr
           hlo0 (Rat.natCast_le_natCast.mpr hlo) hclAdopted hclRate,
         resolveLevel_needs_factor ⟨none, addPct⟩ c (lei (lo : Int)) (lei (hi : Int)) lvl rfl hadd⟩

/-!
## 3. Concrete Separating Divergence Witnesses (`DIV-01`–`DIV-16`) & Verbatim Statutory Adjudications

Every divergence between Spec A and Spec B is proved below with a concrete `decide +kernel` witness
and adjudicated against verbatim `fiscal_code_official.json` (`Arts. 473–483, 489, 491`) and
`HG 1/2016 Titlul IX pct. 11 lit. n) & pct. 138–160`.
-/

private def idx2026_125_hcl : Art491Indexation := ⟨2026, some ((125 : Rat) / 100), some true⟩
private def idx2026_125_noHcl : Art491Indexation := ⟨2026, some ((125 : Rat) / 100), some false⟩

/-- **DIV-01 (`Art. 478(2)` & `Norme pct. 151(3), 152(3)`)**: Fractional display area (`5.73 × 4.08 = 23.38 mp`).
    - Spec A rounds UP to `24 mp` (`24 × 40 = 960 lei`).
    - Spec B bills exact fractional `23.38 mp` (`23.38 × 40 = 935.20 lei = 93520 bani`).
    - **Adjudication -> Spec A (`ceilNonnegRat`)**: Verbatim `Art. 478(2)` ("înmulțirea numărului de metri
      pătrați sau a fracțiunii de metru pătrat") parallels `Art. 478(3)` + `pct. 153` ("Fracțiunile mai mici
      de o lună se rotunjesc la lună") and `Art. 470(2)`: every fractional sqm counts as 1 full sqm (`24 mp`).
      `pct. 152(3)` illustrates bounding-rectangle area measurement (`23.38 mp`), not proportional fractional billing. -/
theorem div01_display_fractional_sqm :
    mapV (·.proratedFeeLei)
      (evalDisplayFee .atPlaceOfEconomicActivity ((573 : Rat) / 100) ((408 : Rat) / 100) 12
        idx2026_125_noHcl none) = .value 960 ∧
    displayTax ctx125 .economicActivitySite 2338 12 .statutoryMaximum none = .ok 93520 ∧
    (960 : Rat) ≠ baniToLei 93520 := by
  decide +kernel

/-- **DIV-02 (`Art. 489(1)–(2)`)**: Local council additional quota (`cote adiționale` up to `+100%` over maxima).
    - Spec A rejects any council rate above the indexed statutory cap (fixed-leu AND percentage caps).
    - Spec B enforces `Art. 489(1)–(2)` allowing up to `+100%` over maxima (`additionalPct ≤ 100`).
    - **Adjudication -> Spec B**: Verbatim `Art. 489(1)–(2)` explicitly applies to ALL Title IX local taxes/fees
      except `Art. 494(10)(b)`. Gold incorporates `Art. 489(1)–(2)` additional quotas (`additionalRate ∈ [0, 1]`)
      raising council ceilings while keeping `Art. 491(1)` no-indexation fallback at the un-surcharged indexed max. -/
theorem div02_art489_additional_quota :
    evalUrbanismCertificateFee .urban 100 idx2026_125_hcl (some ((1125 : Rat) / 100)) =
      .blocked (.conflict 47401 491) ∧
    urbanismFee ctxQuota50 .urban 100 (.council 1125) = .ok 1125 ∧
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 0, false, none, some ((4 : Rat) / 100)⟩ =
      .blocked (.conflict 47705 47705) ∧
    advertisingServicesTax ctxQuota50 (some 400) .other false false (lei 10000) 0 = .ok (lei 400) := by
  decide +kernel

/-- **DIV-03 (`HG 1/2016 Titlul IX pct. 11 lit. n)`)**: Rounding policy — exact `Rat` + whole-leu half-up
    vs Spec B's floor-to-whole-bani truncation.
    - Witness: `30%` extension of an `8.75 lei` (`875` bani) rural urbanism certificate (`exact = 2.625 lei`).
    - Spec A computes exact `21 / 8 = 2.625 lei` (`roundHalfUpLei = 3 lei`).
    - Spec B truncates down to `262` bani (`2.62 lei`), asserting "Title IX fixes no rounding".
    - **Adjudication -> HG 1/2016 Titlul IX pct. 11 lit. n) (Spec A exact `Rat` + whole-leu half-up)**:
      Verbatim `pct. 11 lit. n)` mandates whole-leu half-up rounding (`< 50 bani` down, `≥ 50 bani` up)
      with NO intermediate rounding (`(ii)`). Gold preserves `*Exact` (`Rat`) AND exposes whole-leu rounded entrypoints! -/
theorem div03_rounding_exact_and_whole_leu_vs_bani_floor :
    evalPermitOrCertExtensionFee .urbanismCertificate ((875 : Rat) / 100) .none = .value ((21 : Rat) / 8) ∧
    roundHalfUpLei ((21 : Rat) / 8) = 3 ∧
    extensionFee 875 = 262 ∧
    ((21 : Rat) / 8) ≠ baniToLei 262 := by
  decide +kernel

/-- **DIV-04 (`Art. 491(1)`)**: Zero indexation factor (`f = 0`) & unknown `hclAdoptedIndexation`.
    - Spec A rejects `f ≤ 0` with `.conflict 491 491` and blocks unknown `hclAdoptedIndexation = none`.
    - Spec B accepts `indexFactorBps = some 0` and silently returns `0` lei!
    - **Adjudication -> Spec A**: A zero inflation factor (`f ≤ 0`) is legally/mathematically invalid and must block;
      unknown `hclAdoptedIndexation` must block under zero-fact-asserting-defaults. -/
theorem div04_zero_index_factor_and_unknown_hcl_adoption :
    evalSanitaryPermitFee ⟨2026, some 0, some false⟩ none = .blocked (.conflict 491 491) ∧
    evalSanitaryPermitFee ⟨2026, some ((125 : Rat) / 100), none⟩ none = .blocked (.disputed 49101) ∧
    sanitaryPermitFee ⟨some 0, 0⟩ .statutoryMaximum = .ok 0 := by
  decide +kernel

/-- **DIV-05 (`Art. 491(1)`)**: Fiscal year guard (pre-2016 out-of-scope & 2016 enactment base year).
    - Spec A rejects `fiscalYear = 2015` (`.outOfScope 49101`) and allows `2016` unindexed base (`factor = 1`).
    - Spec B carries no `fiscalYear` field and cannot reject pre-2016 years or distinguish 2016 base enactment.
    - **Adjudication -> Spec A**: Explicit `fiscalYear` guard enforces `Legea 227/2015` effective scope (`≥ 2016`). -/
theorem div05_fiscal_year_guard :
    evalSanitaryPermitFee ⟨2015, some 1, some true⟩ (some 20) = .blocked (.outOfScope 49101) ∧
    evalSanitaryPermitFee ⟨2016, none, none⟩ (some 20) = .value 20 ∧
    sanitaryPermitFee ctxNone .statutoryMaximum = .blocked (.missingIndexationFactor ⟨475, 1⟩) := by
  decide +kernel

/-- **DIV-06 (`Art. 474(1)` & `Norme pct. 139(2)`)**: Zero parcel area (`area = 0`) on urbanism certificate.
    - Spec A blocks `area ≤ 0` with `.conflict 47401 47401`.
    - Spec B silently falls into bracket `a)` (`≤ 150 mp`) and charges `7.50 lei` (`750` bani at `f = 1.25`)!
    - **Adjudication -> Spec A**: A parcel/delineated surface must be strictly positive (`areaSqm > 0`). -/
theorem div06_urbanism_zero_area :
    evalUrbanismCertificateFee .urban 0 idx2026_125_noHcl none = .blocked (.conflict 47401 47401) ∧
    urbanismFee ctx125 .urban 0 .statutoryMaximum = .ok 750 := by
  decide +kernel

/-- **DIV-07 (`Art. 474(5), (7)(b)` & `Norme pct. 141(b)`)**: Missing `Art. 457` taxable value floor
    for residential building permits & negative declared works values.
    - Spec A blocks when `art457TaxableValueOpt = none` and blocks negative declared values.
    - Spec B takes plain `Int` (`0` silently removes the floor!) and silently clamps negative values to `0`.
    - **Adjudication -> Spec A**: Zero fact-asserting defaults (`none` must block) and invalid negative values must block. -/
theorem div07_residential_missing_art457_and_negative_value :
    evalBuildingPermitFee .residentialOrAnnex 100000 none = .blocked blockerMissingArt457Floor ∧
    buildingPermitFee .residential (lei 100000) 0 = lei 500 ∧
    evalBuildingPermitFee .nonResidentialOrOther (-1000) none = .blocked (.conflict 47405 47406) ∧
    buildingPermitFee .other (lei (-1000)) 0 = 0 := by
  decide +kernel

/-- **DIV-08 (`Art. 474(12)`)**: Site organization permit exclusion when already included in another building permit.
    - Spec A blocks when `includedInBuildingPermit = none` and returns `0` when `some true`.
    - Spec B omits the statutory exclusion and ALWAYS charges `3%`.
    - **Adjudication -> Spec A**: Verbatim `Art. 474(12)` restricts the 3% fee to works "care nu sunt incluse
      în altă autorizație de construire". -/
theorem div08_site_organization_exclusion :
    evalSiteOrganizationFee 50000 none = .blocked (.disputed 47412) ∧
    evalSiteOrganizationFee 50000 (some true) = .value 0 ∧
    siteOrganizationFee (lei 50000) = lei 1500 := by
  decide +kernel

/-- **DIV-09 (`Art. 475(3)`)**: HoReCa operating visa (`CAEN 561/563/932`) with `area = 0` vs non-HoReCa CAEN.
    - For HoReCa CAEN `561` with `area = 0`: Spec A blocks `.conflict 47503 47503`; Spec B silently returns `≤ 4,000` bracket!
    - For non-HoReCa CAEN `620` with `area = 0`: Spec A blocks on `area ≤ 0` before checking CAEN; Spec B returns `none` (out of scope).
    - **Adjudication -> Synthesized Gold**: Check CAEN scope first (non-HoReCa -> `0`, rejecting only negative area if supplied),
      and strictly block `areaSqm ≤ 0` for in-scope HoReCa CAEN `561`/`563`/`932`! -/
theorem div09_horeca_zero_area_and_scope_order :
    evalHorecaOperatingVisaFee 561 0 idx2026_125_noHcl none = .blocked (.conflict 47503 47503) ∧
    horecaFee ctx125 561 0 .statutoryMaximum = some (.ok (lei 5000)) ∧
    evalHorecaOperatingVisaFee 620 0 idx2026_125_noHcl none = .blocked (.conflict 47503 47503) ∧
    horecaFee ctx125 620 0 .statutoryMaximum = none := by
  decide +kernel

/-- **DIV-10 (`Art. 476(2)(a)–(b)` & `Norme pct. 148(2)`)**: Culture Directorate endorsement & invalid `> 100%` reduction.
    - Spec A blocks missing Culture Directorate endorsement (`none`), denies relief when `some false`, and blocks `reduction > 100%`.
    - Spec B omits `pct. 148(2)` endorsement and silently clamps `reductionPct = 150` to `.exempt`!
    - **Adjudication -> Spec A**: Verbatim `HG 1/2016 pct. 148(2)` mandates Culture Directorate endorsement for
      `Art. 476(2)(a)–(b)`, and reductions `> 100%` must block. Gold also preserves Spec B's multi-ground `List` composition
      and enforces `Art. 476(2)(a)` natural-person owner status (`proprietarii persoane fizice`). -/
theorem div10_art476_culture_endorsement_and_over100 :
    evalBuildingPermitFee .nonResidentialOrOther 100000 none
      (.hclHistoricalMonumentOwnerArt476_2_a (some ((1 : Rat) / 2)) none) = .blocked (.disputed 47602) ∧
    evalBuildingPermitFee .nonResidentialOrOther 100000 none
      (.hclHistoricalMonumentOwnerArt476_2_a (some ((1 : Rat) / 2)) (some false)) = .value 1000 ∧
    applyArt476 .buildingPermit [] (some ⟨.monumentWorksByOwner, 50⟩) (.ok (lei 1000)) = .ok (lei 500) ∧
    evalBuildingPermitFee .nonResidentialOrOther 100000 none
      (.hclUrbanRegenerationArt476_2_d (some ((3 : Rat) / 2))) = .blocked (.conflict 47602 47602) ∧
    applyArt476 .buildingPermit [] (some ⟨.urbanRegeneration, 150⟩) (.ok (lei 1000)) = .exempt ⟨476, 2⟩ := by
  decide +kernel

/-- **DIV-11 (`Art. 479(1)`)**: Public institution advertising with unknown `advertisesEconomicActivity`.
    - Spec A blocks `.disputed 47901` when `isPublicInstitution = true` and `advertisesEconomicActivity = none`.
    - Spec B uses a plain `Bool` / assumes non-economic in `DisplayExemption.publicInstitution`.
    - **Adjudication -> Spec A**: Zero fact-asserting defaults — `Art. 479(1)` economic-activity status must block when unknown. -/
theorem div11_art479_public_institution_unknown_economic :
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 0, true, none, some ((2 : Rat) / 100)⟩ =
      .blocked (.disputed 47901) ∧
    evalDisplayFee .otherDisplayOrPanel 2 1 12 idx2026_125_noHcl none (.publicInstitution none) =
      .blocked (.disputed 47901) ∧
    displayTax ctx125 .elsewhere 200 12 .statutoryMaximum (some .publicInstitution) = .exempt ⟨479, 1⟩ := by
  decide +kernel

/-- **DIV-12 (`Art. 478(3)` & `Norme pct. 153`)**: Out-of-range display months (`0` or `> 12`) & inverted month ranges.
    - Spec A rejects `months < 1 || months > 12` with `.conflict 47802 47803`.
    - Spec B silently clamps `min 15 12 = 12`, accepts `months = 0 -> 0`, and underflows `displayMonths 10 3 = 0`.
    - **Adjudication -> Spec A**: Invalid display durations must block rather than silently clamp or underflow. -/
theorem div12_display_invalid_months :
    evalDisplayFee .otherDisplayOrPanel 2 1 15 idx2026_125_noHcl none = .blocked (.conflict 47802 47803) ∧
    evalDisplayFee .otherDisplayOrPanel 2 1 0 idx2026_125_noHcl none = .blocked (.conflict 47802 47803) ∧
    displayTax ctx125 .elsewhere 200 15 .statutoryMaximum none = .ok 5750 ∧
    displayTax ctx125 .elsewhere 200 0 .statutoryMaximum none = .ok 0 ∧
    displayMonths 10 3 = 0 := by
  decide +kernel

/-- **DIV-13 (`Art. 478(4)` & `HG 1/2016 pct. 11 lit. n)`)**: Odd display fee instalment split & zero-fee schedule.
    - For `75 lei`: Spec A splits into fractional `37.50 + 37.50` lei; Spec B splits `7501` bani into `3750 + 3751` bani.
    - For `0 lei`: Spec A returns `.noneDue`; Spec B returns `[(2026-03-31, 0)]`.
    - **Adjudication -> Gold Harmonized (`pct. 11 lit. n)` + `TitleIX_X_Gold`)**: Round annual display fee to whole lei
      first, return `.noneDue` for `0`, single payment for `≤ 50 lei`, and whole-leu split `((taxLei + 1)/2, taxLei/2)`
      (`75 -> 38 + 37`) with CPF working-day roll-forward for `> 50 lei`! -/
theorem div13_display_instalment_split_and_zero :
    buildDisplayPaymentSchedule 2026 75 =
      .value (.twoEqualInstalments ((75 : Rat) / 2) (ymd 2026 3 31) (ymd 2026 9 30)) ∧
    buildDisplayPaymentSchedule 2026 0 = .value .noneDue ∧
    displayInstalments 2026 7501 = [(⟨2026, 3, 31⟩, 3750), (⟨2026, 9, 30⟩, 3751)] ∧
    displayInstalments 2026 0 = [(⟨2026, 3, 31⟩, 0)] := by
  decide +kernel

/-- **DIV-14 (`Art. 481(3)`)**: Shows tax charity deduction without verified pre-sale written contract & excess charity.
    - Spec A blocks when `writtenCharityContractBeforeTicketSales = none`, disallows deduction when `some false`,
      and blocks `charity > receipts`.
    - Spec B unconditionally deducts `charityUnderPriorContract` and silently clamps `charity > receipts` to `0`.
    - **Adjudication -> Spec A**: Verbatim `Art. 481(3)` requires a written contract in force BEFORE ticket sales;
      missing/false contracts cannot reduce the base and `charity > receipts` is invalid and must block. -/
theorem div14_shows_charity_contract_and_bounds :
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 10000, none, .nonHumanitarian, some ((5 : Rat) / 100)⟩ =
      .blocked (.disputed 48103) ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 10000, some false, .nonHumanitarian, some ((5 : Rat) / 100)⟩ =
      .value 2500 ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 60000, some true, .nonHumanitarian, some ((5 : Rat) / 100)⟩ =
      .blocked (.conflict 48101 48103) ∧
    showTax ctx125 .otherArtistic (some 500) false (lei 50000) (lei 10000) = .ok (lei 2000) ∧
    showTax ctx125 .otherArtistic (some 500) false (lei 50000) (lei 60000) = .ok 0 := by
  decide +kernel

/-- **DIV-15 (`Art. 482` & `Norme pct. 159–160`)**: Humanitarian show exemption requires prior local registration
    of a `Legea 32/1994` sponsorship contract.
    - Spec A blocks when `sponsorshipContractRegisteredPrior = none` and taxes normally when `some false`.
    - Spec B unconditionally grants `.exempt ⟨482, 0⟩` whenever `humanitarian = true`.
    - **Adjudication -> Spec A**: Verbatim `HG 1/2016 pct. 159–160` mandates prior registration of the
      `Legea 32/1994` sponsorship contract with the local authority. -/
theorem div15_shows_humanitarian_prior_registration :
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 0, none, .humanitarian none, some ((5 : Rat) / 100)⟩ =
      .blocked (.disputed 48200) ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 0, none, .humanitarian (some false), some ((5 : Rat) / 100)⟩ =
      .value 2500 ∧
    showTax ctx125 .otherArtistic (some 500) true (lei 50000) 0 = .exempt ⟨482, 0⟩ := by
  decide +kernel

/-- **DIV-16 (`CPF Art. 75` & `CPC Art. 181(2)`)**: Statutory deadline weekend/holiday roll-forward & invalid months.
    - April 2026 -> May 10, 2026 (Sunday): Spec A rolls to Monday `2026-05-11`; Spec B returns Sunday `2026-05-10`.
    - Dec 2026 -> Jan 10, 2027 (Sunday): Spec A rolls to Monday `2027-01-11`; Spec B returns Sunday `2027-01-10`.
    - Display placed `2026-04-01` -> `+30d = 2026-05-01` (Labour Day holiday): Spec A rolls to Mon `2026-05-04`;
      Spec B returns raw holiday `2026-05-01`.
    - Month `13`: Spec A blocks `.conflict 483 483`; Spec B silently returns `⟨2027, 1, 10⟩`.
    - **Adjudication -> Spec A (`CPFBridge.nextWorkingDayVerdict`)**: Verbatim `CPF Art. 75` shifts every
      non-working statutory deadline day to the next working day, and invalid months must block! -/
theorem div16_cpf_art75_deadline_roll_and_invalid_month :
    evalAdvertisingServicesDeadline 2026 4 = .value (ymd 2026 5 11) ∧
    advertisingDeadline 2026 4 = ⟨2026, 5, 10⟩ ∧
    evalShowTaxDeadline 2026 12 = .value (ymd 2027 1 11) ∧
    showTaxDeadline 2026 12 = ⟨2027, 1, 10⟩ ∧
    evalDisplayDeclarationDeadline (ymd 2026 4 1) = .value (ymd 2026 5 4) ∧
    displayDeclarationDeadline ⟨2026, 4, 1⟩ = Date.toDays ⟨2026, 5, 1⟩ ∧
    evalShowTaxDeadline 2026 13 = .blocked (.conflict 483 483) ∧
    showTaxDeadline 2026 13 = ⟨2027, 1, 10⟩ := by
  decide +kernel

end RoFiscal.L2.TitleIX_Rem_Equiv
