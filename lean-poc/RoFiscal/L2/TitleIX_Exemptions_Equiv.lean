-- ABOUTME: Blind Equivalence Arbiter comparing Lane I Title IX Complete Exemptions, Sanctions & Remaining FC Rules SpecA (Neon) and SpecB (Astra).
-- ABOUTME: Proves 19 universal shared-domain equivalences and 20 kernel-witnessed divergences (DIV-01..DIV-20) adjudicated against verbatim 2026 law.

import RoFiscal.L2.TitleIX_Exemptions_SpecA
import RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra

namespace RoFiscal.L2.TitleIX_Exemptions_Equiv

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.BatchC.Provenance

abbrev SpecA := RoFiscal.L2.TitleIX_Exemptions_SpecA.DisabilityGrade
abbrev SpecB := RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Grade

/-!
# Lane I (Title IX Complete Exemptions, Sanctions & Remaining FC Rules): Blind Equivalence & Adjudication

This module systematically compares:
- **SpecA** (`RoFiscal.L2.TitleIX_Exemptions_SpecA`, Neon): 79 live `T10.tree` cites + 5 `BatchC.Provenance`
  pins, exact `Rat` taxable multipliers (`0` = exempt, `1` = taxable), proportional `AreaCarveOut`,
  `Art. 489^1(4)` Apuseni/Danube Delta 5%-cap exemption, `Arts. 495^1–495^2`, and 3-way 2026 regularization
  (`overpayment = offsetToArrears + refundOrCredit`).
- **SpecB** (`RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra`, GPT-6.2-Astra-2): 80 live `T10.tree` cites +
  4 `BatchC.Provenance` pins, tri-valued `Evidence` / `Assessment` (`Option`-guarded unknown facts),
  complete 95-letter active statutory register, historical `Art. 464(2)(m)` dangling-reference detection,
  `beneficiaryShare > 0` co-ownership check, `Art. 489^1(1)` 2026 adoption deadline & 2027 intermediate
  review, `Art. 457(6^1)–(6^2)` multi-renovation Jan 1 cutoff, `Art. 470(3)–(3^1)` electric/hybrid rules,
  `Art. 493(2),(6),(7)` 20 filing obligations + HCL-indexed fine bands, `Art. 494(12)` working-day counter,
  and full `Art. 495(a)–(g)` transitional rules.

Section 1 defines canonical domain bridges between SpecA and SpecB.
Section 2 proves **19 universal shared-domain equivalence theorems** spanning every Lane I domain.
Section 3 proves **20 concrete, kernel-witnessed divergences (`DIV-01`–`DIV-20`)** adjudicated strictly
against verbatim `fiscal_code_official.json` (2026-12-10), `OUG 9/2026`, `OUG 17/2026`, `OUG 26/2026`,
`ÎCCJ HP 67/2026`, and `ÎCCJ HP 94/2026`.
-/

/-! ## 1. Canonical Domain Bridges & Proof Helpers (Core Lean 4.36.0) -/

/-- Canonical bridge: SpecA `DisabilityGrade` → SpecB `Grade`. -/
def gradeToSpecB :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.DisabilityGrade →
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Grade
  | .severe      => .severe
  | .accentuated => .pronounced

/-- Canonical bridge: SpecA `SpecialGeoZone` → SpecB `ListedLocality`. -/
def geoZoneToSpecB :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.SpecialGeoZone →
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.ListedLocality
  | .apuseniHG323          => .hg323
  | .danubeDeltaTulceaHG395 => .hg395

/-- Canonical bridge: SpecA `PermitDocKind476` → SpecB `DocumentKind`. -/
def permitDocToSpecB :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.PermitDocKind476 →
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.DocumentKind
  | .urbanismCertificate          => .urbanismCertificate
  | .buildingPermit               => .buildingAuthorisation
  | .otherCertificateOpinionOrAuth => .otherCertificateEndorsementOrAuthorisation

/-- Canonical bridge: SpecA `PermitMandatory476_1` → SpecB `Ground`. -/
def permit476_1ToSpecB :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.PermitMandatory476_1 →
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Ground
  | .a_warVeteransWidows                => .permit1a
  | .b_persecutedDL118_OG105            => .permit1b
  | .c_religiousWorshipOrAnnex          => .permit1c
  | .d_statePublicDomainTransportInfra  => .permit1d
  | .e_publicInterestWorks              => .permit1e
  | .f_publicInstitutionBeneficiary     => .permit1f
  | .g_concessionMotorwayOrRailway      => .permit1g
  | .h_educationOrYouthSportsInstitution => .permit1h
  | .i_testamentaryFoundation           => .permit1i
  | .j_soleActivitySocialServicesOrg    => .permit1j
  | .k_naturalCalamity                  => .permit1k

/-- Canonical bridge: SpecA `Contravention493` → SpecB `Offence`. -/
def offenceToSpecB :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.Contravention493 →
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Offence
  | .lateDeclarationFiling          => .lateFiling
  | .nonFilingDeclaration           => .nonFiling
  | .showTicketTechnicalBreach      => .showTicketRules
  | .nonCommunicationInfo15WorkDays => .information494

/-- Canonical bridge: SpecA `OffenderKind493` → SpecB `LegalPersonality`. -/
def offenderToSpecB :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.OffenderKind493 →
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.LegalPersonality
  | .naturalPerson => .individual
  | .legalPerson   => .legalEntity

/-- Helper: construct a SpecB `CivilDate` for 2026-01-01. -/
def civilJan2026 : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate :=
  ⟨2026, 1, 1, by decide⟩

/-- Helper: construct a SpecB `CivilDate` for 2025-12-31. -/
def civilDec2025 : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate :=
  ⟨2025, 12, 31, by decide⟩

/-- Helper: construct a SpecB `CivilDate` for 2026-03-31. -/
def civilMar2026 : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate :=
  ⟨2026, 3, 31, by decide⟩

/-- Helper: construct a SpecB `CivilDate` for 2026-04-01. -/
def civilApr2026 : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate :=
  ⟨2026, 4, 1, by decide⟩

/-- Helper: construct a SpecB `Circumstances` where all listed `Fact`s hold and others are `false`. -/
def mkSpecBCtx (d : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate)
    (pos : List RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Fact)
    (doc : Option RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.DocumentKind := some .buildingAuthorisation) :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Circumstances :=
  ⟨d, fun k => some (pos.contains k), fun _ => .didNotOccur, doc⟩

/-- Canonical satisfied-beneficiary SpecB `Circumstances` for each `Art. 476(1)` letter and document kind. -/
def permit476_1SatisfiedCtx (doc : RoFiscal.L2.TitleIX_Exemptions_SpecA.PermitDocKind476)
    (g : RoFiscal.L2.TitleIX_Exemptions_SpecA.PermitMandatory476_1) :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Circumstances :=
  let f : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Fact := match g with
    | .a_warVeteransWidows                => .warVeteranOrQualifyingWidow
    | .b_persecutedDL118_OG105            => .persecutionArt1
    | .c_religiousWorshipOrAnnex          => .worshipOrAnnex
    | .d_statePublicDomainTransportInfra  => .improvementOfStatePublicTransportInfrastructure
    | .e_publicInterestWorks              => .nationalCountyOrLocalPublicInterestWorks
    | .f_publicInstitutionBeneficiary     => .publicInstitutionBeneficiary
    | .g_concessionMotorwayOrRailway      => .concessionMotorwayOrRailway
    | .h_educationOrYouthSportsInstitution => .educationOrYouthMinistryCoordinated
    | .i_testamentaryFoundation           => .qualifyingTestamentaryFoundationBeneficiary
    | .j_soleActivitySocialServicesOrg    => .exclusivelyFreeSpecialisedSocialCareBeneficiary
    | .k_naturalCalamity                  => .naturalDisaster
  mkSpecBCtx civilJan2026 [f] (some (permitDocToSpecB doc))

/-! ## 2. Universal Shared-Domain Equivalence Theorems (19 Theorems) -/

/-- EQ-01: Both SpecA (79 cites) and SpecB (80 cites) pin ALL 51 core active Lane I manifest nodes
    with byte-identical SHA-256 digests (`SpecB.citations.take 51`), and every shared `(art, para)`
    key across both specs has an identical `textSha` in `T10.tree`. -/
theorem equiv_01_provenance_51_manifest_and_shared_digests :
    (RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.citations.take 51).all
      (fun c => RoFiscal.L2.TitleIX_Exemptions_SpecA.titleIX_exemptions_cites.contains c) = true ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.titleIX_exemptions_cites.all
      (fun ca =>
        match RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.citations.find?
                (fun cb => cb.art == ca.art && cb.para == ca.para) with
        | none => true
        | some cb => ca.textSha == cb.textSha) = true := by
  decide +kernel

/-- EQ-02: `OUG 9/2026 Art. VII` disability reduction fractions agree universally for both grades
    (`severe = 1/2`, `accentuated/pronounced = 1/4`). -/
theorem equiv_02_disability_reduction_rates
    (g : RoFiscal.L2.TitleIX_Exemptions_SpecA.DisabilityGrade) :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g =
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityRate (gradeToSpecB g) := by
  cases g <;> rfl

/-- Helper: when `disabilityDiscount` receives positive share `s ≠ 0`, positive rate `r ≠ 0`,
    and `proofApplies = .yes` in `date.year ≥ 2026`, it returns `.value (s * r)`. -/
private theorem disabilityDiscount_of_parts
    (date : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate) (hYr : 2026 ≤ date.year)
    (who : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Beneficiary)
    (asset : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.ReliefAsset)
    (docs : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.DisabilityProof)
    (s r : Rat) (hs0 : s ≠ 0) (hr0 : r ≠ 0)
    (hs : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare asset = .value s)
    (hr : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.beneficiaryRate who = .value r)
    (hp : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.proofApplies date docs = .yes) :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount date who asset docs =
      .value (s * r) := by
  have hNotLtYr : ¬(date.year < 2026) := Nat.not_lt.mpr hYr
  unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount
  simp only [hNotLtYr, ↓reduceIte, hs, hr, hp]
  split <;> simp_all

/-- Helper: when `assetShare asset = .value 0` and `date.year ≥ 2026`, `disabilityDiscount = .value 0`. -/
private theorem disabilityDiscount_of_zero_share
    (date : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate) (hYr : 2026 ≤ date.year)
    (who : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Beneficiary)
    (asset : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.ReliefAsset)
    (docs : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.DisabilityProof)
    (hs : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare asset = .value 0) :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount date who asset docs =
      .value 0 := by
  have hNotLtYr : ¬(date.year < 2026) := Nat.not_lt.mpr hYr
  unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount
  simp only [hNotLtYr, ↓reduceIte, hs]
  rfl

/-- EQ-03: `Art. 456(2^5)–(2^8)` domicile-building disability reduction agrees universally between
    SpecA (taxable multiplier `1 - d`) and SpecB (discount `d`) whenever `own > 0`, `sp ≥ 0`,
    `own + sp ≤ 1`, `date.year ≥ 2026`, and documents were valid on Dec 31 of the prior year. -/
theorem equiv_03_disability_domicile_building_priorDec31
    (g : RoFiscal.L2.TitleIX_Exemptions_SpecA.DisabilityGrade)
    (date : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate) (hYr : 2026 ≤ date.year)
    (own sp : Rat) (hOwn : 0 < own) (hSp : 0 ≤ sp) (hSum : own + sp ≤ 1) :
    ∃ d : Rat,
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount date
        (.person (gradeToSpecB g)) (.domicileBuilding (some true) own sp)
        (.previouslyExempt (some true)) = .value d ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBuildingStatutoryReduction456
        (.disabilityDomicile g true true
          { qualifyingPersonShare := own, spouseShare := sp, thirdPartyShare := 1 - own - sp }
          .validOnPriorDec31) = .value (1 - d) := by
  refine ⟨(own + sp) * RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g, ?_, ?_⟩
  · have hOwnGe : ¬(own < 0) := by grind
    have hSpGe : ¬(sp < 0) := by grind
    have hSumLe : ¬(own + sp > 1) := by grind
    have hOwnNe0 : (own == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; subst heq; grind
    have hRateEq := equiv_02_disability_reduction_rates g
    have hD : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare
        (.domicileBuilding (some true) own sp) = .value (own + sp) := by
      unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare
        RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.domesticShare
      simp [hOwnGe, hSpGe, hSumLe, hOwnNe0]
    have hRate : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.beneficiaryRate
        (.person (gradeToSpecB g)) =
        .value (RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g) := by
      simp [RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.beneficiaryRate, ← hRateEq]
    have hSumNe0 : (own + sp) ≠ 0 := by grind
    have hRateNe0 : RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g ≠ 0 := by
      cases g <;> decide +kernel
    exact disabilityDiscount_of_parts date hYr _ _ _ _ _ hSumNe0 hRateNe0 hD hRate rfl
  · have hOwnGe : ¬(own < 0) := by grind
    have hSpGe : ¬(sp < 0) := by grind
    have hThirdGe : ¬(1 - own - sp < 0) := by grind
    have hTot : own + sp + (1 - own - sp) = 1 := by grind
    have hOneDiv : ((12 : Nat) : Rat) / 12 = 1 := by decide +kernel
    unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBuildingStatutoryReduction456
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalQualifyingCoOwnershipShare,
      hOwnGe, hSpGe, hThirdGe, hTot, bne_self_eq_false, decide_false, Bool.or_self,
      RoFiscal.L2.TitleIX_Exemptions_SpecA.bindV,
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalDisabilityEligibleMonths, hOneDiv, Rat.mul_one]

/-- EQ-04: `Art. 464(2^5)–(2^8)` domicile-appurtenant land disability reduction agrees universally
    between SpecA and SpecB under the same valid co-ownership and Dec 31 prior-year proof conditions. -/
theorem equiv_04_disability_domicile_land_priorDec31
    (g : RoFiscal.L2.TitleIX_Exemptions_SpecA.DisabilityGrade)
    (date : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate) (hYr : 2026 ≤ date.year)
    (own sp : Rat) (hOwn : 0 < own) (hSp : 0 ≤ sp) (hSum : own + sp ≤ 1) :
    ∃ d : Rat,
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount date
        (.person (gradeToSpecB g)) (.domicileLand (some true) own sp)
        (.previouslyExempt (some true)) = .value d ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalLandStatutoryReduction464
        (.disabilityDomicileLand g true true
          { qualifyingPersonShare := own, spouseShare := sp, thirdPartyShare := 1 - own - sp }
          .validOnPriorDec31) = .value (1 - d) := by
  refine ⟨(own + sp) * RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g, ?_, ?_⟩
  · have hOwnGe : ¬(own < 0) := by grind
    have hSpGe : ¬(sp < 0) := by grind
    have hSumLe : ¬(own + sp > 1) := by grind
    have hOwnNe0 : (own == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; subst heq; grind
    have hRateEq := equiv_02_disability_reduction_rates g
    have hD : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare
        (.domicileLand (some true) own sp) = .value (own + sp) := by
      unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare
        RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.domesticShare
      simp [hOwnGe, hSpGe, hSumLe, hOwnNe0]
    have hRate : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.beneficiaryRate
        (.person (gradeToSpecB g)) =
        .value (RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g) := by
      simp [RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.beneficiaryRate, ← hRateEq]
    have hSumNe0 : (own + sp) ≠ 0 := by grind
    have hRateNe0 : RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g ≠ 0 := by
      cases g <;> decide +kernel
    exact disabilityDiscount_of_parts date hYr _ _ _ _ _ hSumNe0 hRateNe0 hD hRate rfl
  · have hOwnGe : ¬(own < 0) := by grind
    have hSpGe : ¬(sp < 0) := by grind
    have hThirdGe : ¬(1 - own - sp < 0) := by grind
    have hTot : own + sp + (1 - own - sp) = 1 := by grind
    have hOneDiv : ((12 : Nat) : Rat) / 12 = 1 := by decide +kernel
    unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalLandStatutoryReduction464
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalQualifyingCoOwnershipShare,
      hOwnGe, hSpGe, hThirdGe, hTot, bne_self_eq_false, decide_false, Bool.or_self,
      RoFiscal.L2.TitleIX_Exemptions_SpecA.bindV,
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalDisabilityEligibleMonths, hOneDiv, Rat.mul_one]

/-- EQ-05: `Art. 469(2^1)–(2^3)` disability vehicle reduction (`strictly < 2000 cmc`, single chosen
    vehicle) agrees universally between SpecA and SpecB for every positive engine displacement `cmc ≥ 1`. -/
theorem equiv_05_disability_vehicle_strict_2000_cmc
    (g : RoFiscal.L2.TitleIX_Exemptions_SpecA.DisabilityGrade)
    (date : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate) (hYr : 2026 ≤ date.year)
    (cmc : Nat) (hPos : 0 < cmc) (single : Bool) :
    ∃ d : Rat,
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount date
        (.person (gradeToSpecB g)) (.vehicle (some true) (some single) (some cmc))
        (.previouslyExempt (some true)) = .value d ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalVehicleStatutoryReduction469
        (.disabilityVehicle g cmc single true .validOnPriorDec31) = .value (1 - d) := by
  have hCmcNe0 : (some cmc == some 0) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; injection heq with h0; omega
  have hOneDiv : (12 : Rat) / 12 = 1 := by decide +kernel
  have hSub0 : (1 : Rat) - 0 = 1 := by decide +kernel
  by_cases hLt : cmc < 2000
  · cases single with
    | false =>
      refine ⟨0, ?_, ?_⟩
      · have hA0 : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare
            (.vehicle (some true) (some false) (some cmc)) = .value 0 := by
          simp [RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare,
            RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Evidence.fromOption,
            RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Evidence.ofBool,
            RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Evidence.both, hLt]
        exact disabilityDiscount_of_zero_share date hYr _ _ _ hA0
      · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalVehicleStatutoryReduction469
        simp [RoFiscal.L2.TitleIX_Exemptions_SpecA.vehicleDisabilityMaxCmcStrict, hSub0]
    | true =>
      refine ⟨RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g, ?_, ?_⟩
      · have hRateEq := equiv_02_disability_reduction_rates g
        have hRateNe0 : RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g ≠ 0 := by
          cases g <;> decide +kernel
        have hOneNe0 : (1 : Rat) ≠ 0 := by decide +kernel
        have hA1 : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare
            (.vehicle (some true) (some true) (some cmc)) = .value 1 := by
          simp [RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare,
            RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Evidence.fromOption,
            RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Evidence.ofBool,
            RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Evidence.both, hLt, hCmcNe0]
        have hRate : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.beneficiaryRate
            (.person (gradeToSpecB g)) =
            .value (RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g) := by
          simp [RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.beneficiaryRate, ← hRateEq]
        have hRes := disabilityDiscount_of_parts date hYr (.person (gradeToSpecB g))
          (.vehicle (some true) (some true) (some cmc)) (.previouslyExempt (some true))
          1 (RoFiscal.L2.TitleIX_Exemptions_SpecA.disabilityReductionRate g)
          hOneNe0 hRateNe0 hA1 hRate rfl
        simpa [Rat.one_mul] using hRes
      · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalVehicleStatutoryReduction469
        simp [RoFiscal.L2.TitleIX_Exemptions_SpecA.vehicleDisabilityMaxCmcStrict, hLt,
          RoFiscal.L2.TitleIX_Exemptions_SpecA.evalDisabilityEligibleMonths,
          RoFiscal.L2.TitleIX_Exemptions_SpecA.bindV, hOneDiv]
  · refine ⟨0, ?_, ?_⟩
    · have hA0 : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare
          (.vehicle (some true) (some single) (some cmc)) = .value 0 := by
        cases single <;>
          simp [RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assetShare,
            RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Evidence.fromOption,
            RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Evidence.ofBool,
            RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Evidence.both, hLt]
      exact disabilityDiscount_of_zero_share date hYr _ _ _ hA0
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalVehicleStatutoryReduction469
      simp [RoFiscal.L2.TitleIX_Exemptions_SpecA.vehicleDisabilityMaxCmcStrict, hLt, hSub0]

/-- EQ-06: `Art. 464(2^4)` Apuseni (`HG 323/1996`) & Tulcea/Danube Delta (`HG 395/1996`) 50% land
    tax reduction agrees universally between SpecA and SpecB. -/
theorem equiv_06_apuseni_danube_delta_land_464_2_4
    (zone : RoFiscal.L2.TitleIX_Exemptions_SpecA.SpecialGeoZone) (dom resides : Bool) :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalLandStatutoryReduction464
      (.apuseniOrDanubeDeltaLand zone dom resides) =
    .value (1 - RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.listedLocalityDiscount
      (geoZoneToSpecB zone) resides resides (.domicileLand dom)) := by
  cases zone <;> cases dom <;> cases resides <;> decide +kernel

/-- EQ-07: `Art. 469(8)` Apuseni (`HG 323/1996`) & Tulcea/Danube Delta (`HG 395/1996`) 50% single-vehicle
    reduction agrees universally between SpecA and SpecB for an owned vehicle. -/
theorem equiv_07_apuseni_danube_delta_vehicle_469_8
    (zone : RoFiscal.L2.TitleIX_Exemptions_SpecA.SpecialGeoZone) (resides single : Bool) :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalVehicleStatutoryReduction469
      (.apuseniOrDanubeDeltaVehicle zone resides single) =
    .value (1 - RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.listedLocalityDiscount
      (geoZoneToSpecB zone) resides resides (.vehicle true single)) := by
  cases zone <;> cases resides <;> cases single <;> decide +kernel

/-- EQ-08: `Art. 485(2)` Apuseni & Tulcea/Danube Delta 50% special-tax reduction agrees universally
    between SpecA and SpecB (and BOTH confirm `actuallyLives` is irrelevant under `Art. 485(2)`). -/
theorem equiv_08_apuseni_danube_delta_special_tax_485_2
    (zone : RoFiscal.L2.TitleIX_Exemptions_SpecA.SpecialGeoZone)
    (isPF dom actuallyLives : Bool) :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalSpecialTaxMandatory485_2 zone isPF dom =
    1 - RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.listedLocalityDiscount
      (geoZoneToSpecB zone) dom actuallyLives (.art484SpecialTax isPF) := by
  cases zone <;> cases isPF <;> cases dom <;> cases actuallyLives <;> decide +kernel

/-- EQ-09: `Art. 456(3)` greenhouse/solarium/seedbed/mushroom-farm/silo/crib statutory relief
    (Art. 456(3^1), exempt in 2026–27, 50% reduction starting 2028) agrees universally between SpecA and SpecB
    for every qualifying `FarmBuilding` (`b ≠ .other`) with zero excluded economic area. -/
theorem equiv_09_greenhouse_silo_art456_3
    (fy : Nat) (hFy : 2026 ≤ fy) (total : Rat) (hTot : 0 < total)
    (b : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.FarmBuilding) (hb : b ≠ .other) :
    ∃ d : Rat,
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.agriculturalBuildingRate fy b false = .value d ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBuildingStatutoryReduction456
        (.greenhouseSilo fy { totalArea := total, excludedArea := 0 }) = .value (1 - d) := by
  have hNotLt : ¬(fy < 2026) := Nat.not_lt.mpr hFy
  have hBNe : (b == .other) = false := beq_false_of_ne hb
  have hA := RoFiscal.L2.TitleIX_Exemptions_SpecA.greenhouse_silo_2026_vs_2027 fy total hTot
  by_cases h26 : fy ≤ 2027
  · refine ⟨1, ?_, ?_⟩
    · simp [RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.agriculturalBuildingRate, hNotLt, hBNe, h26]
    · have hZero : (1 : Rat) - 1 = 0 := by decide +kernel
      simp [hA, hNotLt, h26, hZero]
  · refine ⟨1 / 2, ?_, ?_⟩
    · simp [RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.agriculturalBuildingRate, hNotLt, hBNe, h26]
    · have hHalf : (1 : Rat) - 1 / 2 = 1 / 2 := by decide +kernel
      simp [hA, hNotLt, h26, hHalf]

/-- EQ-10: `Art. 457(6^1)` building-age taxable value reduction (`< 50 yrs → 1`, `50–100 yrs → 85/100`,
    `> 100 yrs → 3/4`) agrees universally between SpecA and SpecB for all `fy ≥ 2026`, `0 < orig ≤ fy`,
    and nonnegative base value `val ≥ 0` (no renovations). -/
theorem equiv_10_old_building_art457_6_1
    (fy orig : Nat) (hFy : 2026 ≤ fy) (hOrigPos : 0 < orig) (hOrigLe : orig ≤ fy)
    (val : Rat) (hVal : 0 ≤ val) :
    ∃ m : Rat,
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalOldBuildingMultiplier457 fy orig = .value m ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.agedTaxableValue fy orig val [] =
        .value (val * m) := by
  have hNotLtFy : ¬(fy < 2026) := Nat.not_lt.mpr hFy
  have hOrigNe0 : (orig == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have hNotGt : ¬(orig > fy) := Nat.not_lt.mpr hOrigLe
  have hValGe : ¬(val < 0) := by grind
  let age := fy - orig
  let m : Rat := if age > 100 then 3 / 4 else if age ≥ 50 then 85 / 100 else 1
  refine ⟨m, ?_, ?_⟩
  · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalOldBuildingMultiplier457
    simp only [hOrigNe0, hNotGt, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, m, age]
    split
    · rfl
    · split <;> rfl
  · unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.agedTaxableValue
    simp [Id.run, hNotLtFy, hNotGt, hValGe, m, age]; rfl

/-- EQ-11: `Art. 457(6^2)` major renovation fiscal completion-year reset (`≥ +50%` value increase,
    i.e. `2 * vAfter ≥ 3 * vBefore`) agrees universally between SpecA and SpecB for a single qualifying
    structural renovation accepted on or before `Jan 1` of `fy ≥ 2026`. -/
theorem equiv_11_major_renovation_art457_6_2
    (fy orig : Nat) (hFy : 2026 ≤ fy) (hOrigPos : 0 < orig) (hOrigLe : orig ≤ fy)
    (acc : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CivilDate)
    (hAccGeOrig : orig ≤ acc.year) (hAccLeJan1 : acc.serial ≤ ymd fy 1 1)
    (hAccYearLe : acc.year ≤ fy)
    (val vStart vEnd : Rat) (hVal : 0 ≤ val) (hStart : 0 < vStart) (hEnd : 0 ≤ vEnd) :
    ∃ effYear : Nat, ∃ m : Rat,
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalEffectiveCompletionYear457
        { originalCompletionYear := orig, hasStructuralWorks := true
          renovationReceptionYear := acc.year, valueBeforeWorks := vStart, valueAfterWorks := vEnd } =
        .value effYear ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalOldBuildingMultiplier457 fy effYear = .value m ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.agedTaxableValue fy orig val
        [{ acceptance := acc, structuralInterventionForResistanceAndStability := true
           meetsStatutoryWorksDefinition := true, valueAtStart := vStart, valueAtCompletion := vEnd }] =
        .value (val * m) := by
  have hNotLtFy : ¬(fy < 2026) := Nat.not_lt.mpr hFy
  have hOrigNe0 : (orig == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have hAccNe0 : (acc.year == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have hNotGtOrig : ¬(orig > fy) := Nat.not_lt.mpr hOrigLe
  have hNotGtAcc : ¬(acc.year > fy) := Nat.not_lt.mpr hAccYearLe
  have hNotLtAccOrig : ¬(acc.year < orig) := Nat.not_lt.mpr hAccGeOrig
  have hValGe : ¬(val < 0) := by grind
  have hStartPos : ¬(vStart ≤ 0) := by grind
  have hStartGe : ¬(vStart < 0) := by grind
  have hStartNe0 : (vStart == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; subst heq; grind
  have hEndGe : ¬(vEnd < 0) := by grind
  have hMaxAcc : max orig acc.year = acc.year := Nat.max_eq_right hAccGeOrig
  have hThresholdIff : (vStart * 3 ≤ vEnd * 2) ↔ (2 * vEnd ≥ 3 * vStart) := by grind
  by_cases hQual : vStart * 3 ≤ vEnd * 2
  · have hQualB : 2 * vEnd ≥ 3 * vStart := hThresholdIff.mp hQual
    let age := fy - acc.year
    let m : Rat := if age > 100 then 3 / 4 else if age ≥ 50 then 85 / 100 else 1
    refine ⟨acc.year, m, ?_, ?_, ?_⟩
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalEffectiveCompletionYear457
      simp [hOrigNe0, hStartGe, hEndGe, hNotLtAccOrig, hStartNe0, hQual]
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalOldBuildingMultiplier457
      simp only [hAccNe0, hNotGtAcc, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, m, age]
      split
      · rfl
      · split <;> rfl
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.agedTaxableValue
      simp [Id.run, hNotLtFy, hNotGtOrig, hValGe, hStartPos, hEndGe, hNotLtAccOrig,
        hAccLeJan1, hQualB, hMaxAcc, m, age]; rfl
  · have hNotQualB : ¬(2 * vEnd ≥ 3 * vStart) := fun h => hQual (hThresholdIff.mpr h)
    let age := fy - orig
    let m : Rat := if age > 100 then 3 / 4 else if age ≥ 50 then 85 / 100 else 1
    refine ⟨orig, m, ?_, ?_, ?_⟩
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalEffectiveCompletionYear457
      simp [hOrigNe0, hStartGe, hEndGe, hNotLtAccOrig, hStartNe0, hQual]
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalOldBuildingMultiplier457
      simp only [hOrigNe0, hNotGtOrig, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, m, age]
      split
      · rfl
      · split <;> rfl
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.agedTaxableValue
      simp [Id.run, hNotLtFy, hNotGtOrig, hValGe, hStartPos, hEndGe, hNotLtAccOrig,
        hAccLeJan1, hNotQualB, m, age]; rfl

/-- EQ-12: `ÎCCJ HP 67/2026` pre-2026 (`2023–2025`, `OUG 168/2022` version of former `Art. 456(1)(h)`)
    agrees universally between SpecA and SpecB on pure medical rooms (`exempt`) vs pure non-medical
    economic rooms (`taxable`) for every `fy ∈ [2023, 2025]` and `total > 0`. -/
theorem equiv_12_iccj_hp67_pre2026_pure_rooms
    (fy : Nat) (hLo : 2023 ≤ fy) (hHi : fy ≤ 2025) (total : Rat) (hTot : 0 < total)
    (isPublicMedicalService : Bool) :
    ∃ d : Rat,
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.hp67PrivateHealth
        .oug168BeforeLaw239 true true isPublicMedicalService = .value d ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalPrivateHealthcareBuildingHP67
        { taxYear := fy, isFamilyMedicineCabinet := false
          nonMedicalEconArea := { totalArea := total
                                  excludedArea := if isPublicMedicalService then 0 else total }
          stateAidCompliant := false, councilGrant2026 := none } = .value (1 - d) := by
  have hNotLt : ¬(fy < 2023) := Nat.not_lt.mpr hLo
  have hNotLeTot : ¬(total ≤ 0) := by grind
  have hNotNegTot : ¬(total < 0) := by grind
  have hNotNeg0 : ¬((0 : Rat) < 0) := by decide +kernel
  have hTotNe0 : total ≠ 0 := by grind
  cases isPublicMedicalService with
  | true =>
    refine ⟨1, rfl, ?_⟩
    have hDiv0 : (0 : Rat) / total = 0 := by rw [Rat.div_def, Rat.zero_mul]
    have hSub1 : (1 : Rat) - 1 = 0 := by decide +kernel
    unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalPrivateHealthcareBuildingHP67
    simp [hNotLt, hHi, RoFiscal.L2.TitleIX_Exemptions_SpecA.evalCarveOutTaxableFraction,
      hNotLeTot, hNotNegTot, hNotNeg0, hDiv0, hSub1]
  | false =>
    refine ⟨0, rfl, ?_⟩
    have hNotLtSelf : ¬(total < total) := by grind
    have hDiv1 : total / total = 1 := by rw [Rat.div_def]; exact Rat.mul_inv_cancel total hTotNe0
    have hSub0 : (1 : Rat) - 0 = 1 := by decide +kernel
    unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalPrivateHealthcareBuildingHP67
    simp [hNotLt, hHi, RoFiscal.L2.TitleIX_Exemptions_SpecA.evalCarveOutTaxableFraction,
      hNotLeTot, hNotNegTot, hNotLtSelf, hDiv1, hSub0]

/-- EQ-13: `ÎCCJ HP 94/2026` de facto possessor land-tax declaration duty agrees universally between
    SpecA and SpecB when no prior declaration exists (and filed in own name). -/
theorem equiv_13_iccj_hp94_no_prior_declarant (proved inBook : Bool) :
    (RoFiscal.L2.TitleIX_Exemptions_SpecA.evalDeFactoPossessorLandDeclarationHP94
      { provesDeFactoPossession := proved, landAlreadyInLandBook := inBook
        priorTitleholderDeclaration := none, priorFiscalClaimCollected := false } ==
      .mustAcceptPossessorDeclaration) =
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.hp94MustConsider true proved inBook [] := by
  cases proved <;> cases inBook <;> decide +kernel

/-- EQ-14: `Art. 476(1)` ALL 11 mandatory permit/certificate/authorization exemption letters (`a`–`k`)
    agree universally between SpecA and SpecB across ALL 3 document types (including `lit. g` building-permit-only
    restriction and `lit. a/b` full-document scope). -/
theorem equiv_14_permit_mandatory_476_1_all_11_letters
    (doc : RoFiscal.L2.TitleIX_Exemptions_SpecA.PermitDocKind476)
    (g : RoFiscal.L2.TitleIX_Exemptions_SpecA.PermitMandatory476_1) :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assessLetter
      (permit476_1ToSpecB g) (permit476_1SatisfiedCtx doc g) .noAward =
    .value (1 - RoFiscal.L2.TitleIX_Exemptions_SpecA.evalPermitMandatory476_1 doc g) := by
  cases doc <;> cases g <;> decide +kernel

/-- EQ-15: `Art. 489(4)` unworked agricultural land surcharge (`≥ 2` consecutive unworked years,
    up to `+500%`) agrees universally between SpecA (total tax) and SpecB (surcharge amount) in 2026. -/
theorem equiv_15_art489_4_unworked_agri_surcharge_2026
    (yrs : Nat) (hYrs : 2 ≤ yrs) (baseTax rate : Rat)
    (hBase : 0 ≤ baseTax) (hRateLo : 0 ≤ rate) (hRateHi : rate ≤ 5) :
    ∃ sur : Rat,
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.surchargeAmount 2026
        (.untilledAgriculturalLand yrs true) baseTax (some rate) = .value sur ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalArt489SurchargedTax baseTax false 0
        (some (.unworkedAgriLand yrs true)) rate = .value (baseTax + sur) := by
  have hBaseGe : ¬(baseTax < 0) := by grind
  have hRateGe : ¬(rate < 0) := by grind
  have hRateLe : ¬(5 < rate) := by grind
  have hRateLeB : ¬(rate > 5) := by grind
  refine ⟨baseTax * rate, ?_, ?_⟩
  · unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.surchargeAmount
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.increaseCeiling
    simp [hYrs, hBaseGe, hRateGe, hRateLeB]
  · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalArt489SurchargedTax
      RoFiscal.L2.TitleIX_Exemptions_SpecA.maxAdditionalRate489_2
      RoFiscal.L2.TitleIX_Exemptions_SpecA.maxNeglectedSurcharge489
      RoFiscal.L2.TitleIX_Exemptions_SpecA.minUnworkedAgriYears489_4
    have h0Lt : ¬((0 : Rat) < 0) := by decide
    have h1Lt0 : ¬((1 : Rat) < 0) := by decide
    simp only [hBaseGe, h0Lt, h1Lt0, hRateGe, hRateLe, hYrs, Bool.or_self,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
    congr 1; grind

/-- EQ-16: `Art. 489(5)–(8)` derelict intravilan property surcharge (up to `+500%`) agrees
    universally between SpecA and SpecB when all intravilan & HCL prerequisites hold in 2026. -/
theorem equiv_16_art489_5_derelict_intravilan_surcharge_2026
    (baseTax rate : Rat) (hBase : 0 ≤ baseTax) (hRateLo : 0 ≤ rate) (hRateHi : rate ≤ 5) :
    ∃ sur : Rat,
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.surchargeAmount 2026
        (.neglectedIntravilan true true true true true) baseTax (some rate) = .value sur ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalArt489SurchargedTax baseTax false 0
        (some (.derelictIntravilanProperty true true true)) rate = .value (baseTax + sur) := by
  have hBaseGe : ¬(baseTax < 0) := by grind
  have hRateGe : ¬(rate < 0) := by grind
  have hRateLe : ¬(5 < rate) := by grind
  have hRateLeB : ¬(rate > 5) := by grind
  refine ⟨baseTax * rate, ?_, ?_⟩
  · unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.surchargeAmount
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.increaseCeiling
    simp [hBaseGe, hRateGe, hRateLeB]
  · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalArt489SurchargedTax
      RoFiscal.L2.TitleIX_Exemptions_SpecA.maxAdditionalRate489_2
      RoFiscal.L2.TitleIX_Exemptions_SpecA.maxNeglectedSurcharge489
    have h0Lt : ¬((0 : Rat) < 0) := by decide
    have h1Lt0 : ¬((1 : Rat) < 0) := by decide
    simp only [hBaseGe, h0Lt, h1Lt0, hRateGe, hRateLe, Bool.or_self,
      decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
    congr 1; grind

/-- EQ-17: `Art. 493(3), (4), (4^1), (5)` nominal statutory fine bands agree universally across ALL
    4 contraventions and BOTH legal forms (`PF` and `PJ`: exact `× 4` on `(3)` & `(4)`, unchanged
    `[500, 2500]` on `(4^1)`). -/
theorem equiv_17_art493_nominal_fines_all_cases
    (o : RoFiscal.L2.TitleIX_Exemptions_SpecA.Contravention493)
    (k : RoFiscal.L2.TitleIX_Exemptions_SpecA.OffenderKind493) :
    let a := RoFiscal.L2.TitleIX_Exemptions_SpecA.evalContraventionFineBand493 o k
    let b := RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.nominalFine (offenceToSpecB o) (offenderToSpecB k)
    a.minLei = b.lowLei ∧ a.maxLei = b.highLei := by
  cases o <;> cases k <;> decide +kernel

/-- EQ-18: `Art. 494(1)–(10)` revenue splits (`100/0`, `60/40` roads-earmarked, `50/50`) agree
    universally between SpecA and SpecB for any nonnegative amount `amt ≥ 0`. -/
theorem equiv_18_art494_budget_splits_and_earmark (amt : Rat) (hAmt : 0 ≤ amt) :
    (RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBudgetAllocation494 .heavyVehicleArt470_5_6 amt =
      .value { localUatOrSectorLei := amt * (3 / 5)
               countyOrBucharestLei := amt * (2 / 5)
               earmarkedForRoadsOnly := true } ∧
     (RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.allocate494 (.heavyRoadVehicle false)).shares.map Prod.snd =
       [3 / 5, 2 / 5] ∧
     (RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.allocate494 (.heavyRoadVehicle false)).restrictedToLocalAndCountyRoads =
       true) ∧
    (RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBudgetAllocation494 .countyPresidentIssuedPermit amt =
      .value { localUatOrSectorLei := amt * (1 / 2)
               countyOrBucharestLei := amt * (1 / 2)
               earmarkedForRoadsOnly := false } ∧
     (RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.allocate494
       .countyPresidentUrbanismOrBuildingPermitWithCommuneMayorOpinion).shares.map Prod.snd =
       [1 / 2, 1 / 2] ∧
     (RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.allocate494
       .countyPresidentUrbanismOrBuildingPermitWithCommuneMayorOpinion).restrictedToLocalAndCountyRoads =
       false) := by
  have hNotNeg : ¬(amt < 0) := by grind
  have h60 : (60 / 100 : Rat) = 3 / 5 := by decide +kernel
  have h40 : (40 / 100 : Rat) = 2 / 5 := by decide +kernel
  have h50 : (50 / 100 : Rat) = 1 / 2 := by decide +kernel
  refine ⟨⟨?_, by decide +kernel, by decide +kernel⟩, ⟨?_, by decide +kernel, by decide +kernel⟩⟩
  · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBudgetAllocation494
    simp [hNotNeg, h60, h40]
  · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBudgetAllocation494
    simp [hNotNeg, h50]

/-- EQ-19: `OUG 9/2026 Art. IX` & `OUG 26/2026 Art. III` total regularisable 2026 overpayment
    (`max 0 (paid - due)`) agrees universally between SpecA and SpecB for all nonnegative amounts. -/
theorem equiv_19_regularization_2026_overpayment (paid due arr : Rat)
    (hP : 0 ≤ paid) (hD : 0 ≤ due) (hA : 0 ≤ arr) :
    ∃ r : RoFiscal.L2.TitleIX_Exemptions_SpecA.Regularization2026Result,
      RoFiscal.L2.TitleIX_Exemptions_SpecA.evalRegularization2026 paid due arr = .value r ∧
      RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.regularisableOverpayment2026 2026 true paid due =
        .value r.overpaymentLei := by
  have hPGe : ¬(paid < 0) := by grind
  have hDGe : ¬(due < 0) := by grind
  have hAGe : ¬(arr < 0) := by grind
  by_cases hLe : paid ≤ due
  · refine ⟨⟨0, 0, 0⟩, ?_, ?_⟩
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalRegularization2026
      simp [hPGe, hDGe, hAGe, hLe]
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.regularisableOverpayment2026
      have hMax0 : max (0 : Rat) (paid - due) = 0 := by grind
      simp [hPGe, hDGe, hMax0]
  · let ex := paid - due
    let off := if arr ≤ ex then arr else ex
    refine ⟨⟨ex, off, ex - off⟩, ?_, ?_⟩
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecA.evalRegularization2026
      simp [hPGe, hDGe, hAGe, hLe, ex, off]
    · unfold RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.regularisableOverpayment2026
      have hMaxEx : max (0 : Rat) (paid - due) = ex := by grind
      simp [hPGe, hDGe, hMaxEx]

/-! ## 3. Kernel-Witnessed Divergences (`DIV-01`–`DIV-20`) & Verbatim Statutory Adjudication -/

/-- Standard valid 2026 HCL grant fixture for SpecA comparisons. -/
def validGrantA (rate : Rat) (isApuseniDelta : Bool := false) (within5Pct : Bool := true) :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.LocalCouncilGrant :=
  { hclAdopted := true, hclAdoptionYear := 2025, taxYear := 2026, reductionRate := rate
    docsFiledWithinDeadline := true, paidPriorYearTaxOnTime := true
    costBenefitAnalysisDone := true, grantDurationYears := 2
    withinFivePctBudgetCap := within5Pct, isApuseniOrDanubeDeltaUat := isApuseniDelta }

/-- Standard valid 2026 HCL award fixture for SpecB comparisons. -/
def validAwardB (g : RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.Ground) (rate : Rat)
    (spend prior : Rat := 50) (priorRev : Rat := 1000) :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.CouncilEvidence :=
  let _ := prior
  .grant ⟨g, civilDec2025, 2026, 2, rate, true, true, spend, priorRev, some true, some true, some true⟩

/-- **DIV-01** (Missing Evidentiary Facts — `Option` Blocking vs Eager `Bool`):
    - SpecB propagates unknown evidence (`none`) honestly to `.missingEvidence` (e.g., legal representative's
      active care/supervision/maintenance `caresSupervisesAndMaintains = none` under `Art. 456(2^5)`).
    - SpecA accepts plain `Bool` inputs, forcing callers to supply a concrete Boolean even when unknown.
    - **Adjudication**: **SpecB wins** — Gold uses `Option` inputs + `Verdict.blocked` on unknown facts
      while short-circuiting decisive statutory disqualifiers! -/
theorem div_01_missing_evidence_propagation :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount civilJan2026
      (.representative .severe none) (.vehicle (some true) (some true) (some 1600))
      (.previouslyExempt (some true)) = .missingEvidence ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount civilJan2026
      (.representative .severe none) (.vehicle (some true) (some true) (some 2000))
      (.previouslyExempt (some true)) = .value 0 := by
  decide +kernel

/-- **DIV-02** Historical reference to missing Art. 456(2)(t) at the January 2026 accrual.
    OUG 52/2026 Art. I pt. 9 substitutes Art. 456(2)(s) from 11 December 2026.
    - Verbatim `Art. 464(2)(m)`: *"suprafețele construite ale terenurilor aferente clădirilor clasate ca
      monumente istorice, de arhitectură sau arheologice, **prevăzute la art. 456 alin. (2) lit. t)**, ..."*
    - In 2026 consolidated Fiscal Code (`Legea 239/2025`), `Art. 456(2)` active letters end at `r, s, ș`;
      there is NO `lit. t)`!
    - SpecA silently grants the reduction (`.value 0`); SpecB detects `.unresolvedReference`.
    - For this historical accrual Gold surfaces `.blocked (.unresolvedRef 4562)` on non-economic
      built-up monument land under `Art. 464(2)(m)` (while still disqualifying economic-use land to taxable `1`). -/
theorem div_02_art464_2_m_dangling_ref_to_456_2_t :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalLandDiscretionary464_2 (validGrantA 1)
      (.m_historicalMonumentBuiltArea { totalArea := 100, excludedArea := 0 }) = .value 0 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assessLetter .land2m
      (mkSpecBCtx civilJan2026 [.builtUpFootprintOfListedMonument]) (validAwardB .land2m 1) =
      .unresolvedReference := by
  decide +kernel

/-- **DIV-03** (`Arts. 456(2^7), 456(5), 464(2^7), 464(5)` — Spouse-Only Title `beneficiaryShare = 0`):
    - Verbatim `Art. 456(2^5)–(2^7)`: *"aflată în proprietatea sau coproprietatea persoanelor cu handicap grav...
      se acordă pentru întreaga clădire de domiciliu deținută în comun cu soțul sau soția, pentru clădirile aflate
      în proprietatea persoanelor prevăzute la alin. (2^5) și (2^6)."*
    - When `qualifyingPersonShare = 0` and `spouseShare = 1` (owned solely by spouse, NOT co-owned by beneficiary),
      SpecA returns `.value (1/2)` (50% reduction!), whereas SpecB returns `.value 0` (0% discount!).
    - **Adjudication**: **SpecB wins strictly on verbatim text** — `beneficiaryShare = 0` is NOT in ownership or
      co-ownership of the beneficiary, so Gold MUST yield `0` qualifying share when `beneficiaryShare == 0`. -/
theorem div_03_spouse_only_title_beneficiary_share_zero :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBuildingStatutoryReduction456
      (.disabilityDomicile .severe true true
        { qualifyingPersonShare := 0, spouseShare := 1, thirdPartyShare := 0 } .validOnPriorDec31) =
      .value (1 / 2) ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount civilJan2026
      (.person .severe) (.domicileBuilding (some true) 0 1) (.previouslyExempt (some true)) =
      .value 0 := by
  decide +kernel

/-- **DIV-04** (`Art. 489^1(4)` — Apuseni `HG 323/1996` & Danube Delta `HG 395/1996` UAT Exemption from 5% Cap):
    - Verbatim `Art. 489^1(4)`: *"Dispozițiile alin. (3) [5% cap] nu se aplică în cazul unităților administrativ-teritoriale
      prevăzute de HG nr. 323/1996 și HG nr. 395/1996."*
    - When a relief programme exceeds 5% (`spend = 100`, `priorCollections = 1000`, i.e. 10%) in an Apuseni/Delta UAT:
      SpecA honors `Art. 489^1(4)` and allows the full grant (`.value 0` taxable); SpecB omits `Art. 489^1(4)` and
      rejects it unconditionally (`.value 0` discount!).
    - **Adjudication**: **SpecA wins strictly on verbatim `Art. 489^1(4)`** — Gold exempts Apuseni/Delta UATs
      from the 5% revenue cap! -/
theorem div_04_art489_1_4_apuseni_delta_exempt_from_5pct_cap :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBuildingDiscretionary456_2
      (validGrantA 1 true false) .a_museumOrMemorialHouse = .value 0 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.councilRate .building2a 2026
      (validAwardB .building2a 1 100 1000) = .value 0 := by
  decide +kernel

/-- **DIV-05** Historical Art. 489^1(1), before OUG 52/2026 Art. I pt. 11.
    - Verbatim `Art. 489^1(1)`: HCL for 2026 must be adopted `≤ 31 Dec 2025`, max duration `2` fiscal years
      (`taxYear < firstYear + years`), and 2027 continuation requires an intermediate review decision.
    - SpecA only checks `hclAdoptionYear < taxYear`, so an HCL adopted in 2025 for `grantDurationYears = 2`
      still grants relief in **2028** (`taxYear = 2028`!) in SpecA, whereas SpecB blocks 2028 (`≥ 2026 + 2`)
      and checks `intermediateReviewContinues2027` in 2027.
    - **Adjudication**: **SpecB wins strictly on verbatim `Art. 489^1(1)`**! -/
theorem div_05_art489_1_1_duration_upper_bound_and_2027_review :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBuildingDiscretionary456_2
      { validGrantA 1 with taxYear := 2028 } .a_museumOrMemorialHouse = .value 0 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.councilRate .building2a 2028
      (validAwardB .building2a 1) = .value 0 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.councilRate .building2a 2027
      (.grant ⟨.building2a, civilDec2025, 2026, 2, 1, true, true, 50, 1000, some false, some true, some true⟩) =
      .value 0 := by
  decide +kernel

/-- **DIV-06** (`OUG 9/2026 Art. XIII` as amended by `OUG 17/2026 Art. XVII` — First-Claim Disability Timing):
    - Verbatim `OUG 9/2026 Art. XIII`: *"în cazul persoanelor... care nu au beneficiat de scutire în anul fiscal
      anterior, reducerea se aplică începând cu luna următoare celei în care documentele justificative sunt depuse
      la organul fiscal local, pe toată durata de valabilitate a acestora."*
    - SpecA computes annual prorated multiplier across the fiscal year (filing month 3, valid through 12 → `9/12 * 1/2 = 3/8` off,
      `5/8` taxable). SpecB computes point-in-time month applicability (`0` in March 2026, `1/2` in April 2026).
    - **Adjudication**: **Union wins** — both are legally sound complementary views; Gold exports BOTH
      point-in-time month eligibility AND exact annual fractional proration! -/
theorem div_06_disability_first_claim_proration_vs_point_in_time :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBuildingStatutoryReduction456
      (.disabilityDomicile .severe true true
        { qualifyingPersonShare := 1, spouseShare := 0, thirdPartyShare := 0 } (.filedInYear 3 12)) =
      .value (5 / 8) ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount civilMar2026
      (.person .severe) (.domicileBuilding (some true) 1 0) (.firstClaim civilMar2026 (some true)) =
      .value 0 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount civilApr2026
      (.person .severe) (.domicileBuilding (some true) 1 0) (.firstClaim civilMar2026 (some true)) =
      .value (1 / 2) := by
  decide +kernel

/-- **DIV-07** (`Art. 456(2^4)` Apuseni/Delta Domicile Building — Explicit Ownership vs Proportional Area Carve-Out):
    - SpecA computes proportional mixed-use carve-out directly (`200 sqm` total, `50 sqm` economic → `3/4 * 1/2 = 3/8`
      off → `5/8` taxable), while omitting an explicit `owned` flag.
    - SpecB explicitly enforces `owned = true` (returning `0` discount if `owned = false`) on a per-portion basis.
    - **Adjudication**: **Union wins** — Gold enforces explicit `owned : Option Bool` AND proportional `AreaCarveOut`! -/
theorem div_07_art456_2_4_ownership_and_proportional_carveout :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBuildingStatutoryReduction456
      (.apuseniOrDanubeDelta .apuseniHG323 true true { totalArea := 200, excludedArea := 50 }) =
      .value (5 / 8) ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.listedLocalityDiscount .hg323 true true
      (.domicileBuilding false true false) = 0 := by
  decide +kernel

/-- **DIV-08** (`Art. 457(6^1)–(6^2)` — Pre-2026 Out-of-Scope Guard & Jan 1 Renovation Reference-Date Cutoff):
    - Verbatim `Art. 457(6^1)` (`OUG 9/2026 Art. VII pct. 3`, effective FY 2026+): age evaluated *"la data de
      1 ianuarie a anului fiscal de referință"*. Pre-2026 `Art. 457(8)` had different brackets (`10%/30%/50%`).
    - SpecA returns `.value (85/100)` for `refYear = 2025` (wrong vintage!) AND updates FY 2026 completion year
      even if renovation reception happened in **June 2026** (after Jan 1, 2026!).
    - SpecB rejects `fiscalYear = 2025` as `.outsidePeriod` AND ignores a June 2026 renovation for FY 2026!
    - **Adjudication**: **SpecB wins strictly on verbatim text**! -/
theorem div_08_art457_pre2026_guard_and_jan1_renovation_cutoff :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalOldBuildingMultiplier457 2025 1970 = .value (85 / 100) ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.agedTaxableValue 2025 1970 100 [] = .outsidePeriod ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalEffectiveCompletionYear457
      { originalCompletionYear := 1920, hasStructuralWorks := true
        renovationReceptionYear := 2026, valueBeforeWorks := 100, valueAfterWorks := 200 } = .value 2026 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.agedTaxableValue 2026 1920 100
      [{ acceptance := ⟨2026, 6, 15, by decide⟩
         structuralInterventionForResistanceAndStability := true
         meetsStatutoryWorksDefinition := true, valueAtStart := 100, valueAtCompletion := 200 }] =
      .value 75 := by
  decide +kernel

/-- **DIV-09** (`ÎCCJ HP 67/2026` — Post-`Legea 239/2025` Scope Boundary vs Unified Dispatcher):
    - Verbatim `ÎCCJ HP 67/2026`: applies strictly to `OUG 168/2022`..`2025-12-31` (`până la intrarea în vigoare a Legii nr. 239/2025`).
    - SpecB's `hp67PrivateHealth` refuses `.law239` with `.outsidePeriod`, preventing misapplication of HP 67 to 2026+.
    - SpecA's `evalPrivateHealthcareBuildingHP67` dispatches 2026+ directly to `Art. 456(1)(f)` / `Art. 456(2)(n)`.
    - **Adjudication**: **Union wins** — Gold exports BOTH an explicit `evalHP67HistoricalPrivateHealth`
      (strictly blocking `≥ 2026` as `.outOfScope`) AND a unified `evalPrivateHealthcareBuilding` dispatcher! -/
theorem div_09_iccj_hp67_scope_guard_vs_unified_dispatcher :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.hp67PrivateHealth .law239 true true true = .outsidePeriod ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalPrivateHealthcareBuildingHP67
      { taxYear := 2026, isFamilyMedicineCabinet := false
        nonMedicalEconArea := { totalArea := 100, excludedArea := 0 }
        stateAidCompliant := true, councilGrant2026 := none } = .value 1 := by
  decide +kernel

/-- **DIV-10** (`ÎCCJ HP 94/2026` — `inOwnName`, `anotherPerson`, `sameParcel`, and Non-Enumerated Prior Declarant):
    - Verbatim `ÎCCJ HP 94/2026`: requires declaration *"în nume propriu"*, and prior declaration blocks ONLY
      if filed by *"o altă persoană, anume titularul dreptului de proprietate sau locatarul/locatorul dintr-un
      contract de leasing financiar ori titularul dreptului de închiriere, administrare, folosință sau concesiune
      al aceluiași teren"*.
    - SpecB checks `inOwnName`, `anotherPerson`, `sameParcel`, and `.other` exclusion; SpecA omits `inOwnName`
      and single-item struct does not filter `anotherPerson`/`sameParcel`/`.other`.
    - **Adjudication**: **SpecB wins strictly on verbatim `ÎCCJ HP 94/2026`** (combined in Gold with SpecA's
      explicit rejection-reason enum)! -/
theorem div_10_iccj_hp94_inOwnName_and_prior_declaration_filters :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.hp94MustConsider false true false [] = false ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.hp94MustConsider true true false
      [⟨.owner, true, false, true⟩, ⟨.other, true, true, true⟩, ⟨.owner, false, true, true⟩] = true ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalDeFactoPossessorLandDeclarationHP94
      { provesDeFactoPossession := true, landAlreadyInLandBook := false
        priorTitleholderDeclaration := some .legalOwner, priorFiscalClaimCollected := true } =
      .rejectPriorTitleholderClaimCollected := by
  decide +kernel

/-- **DIV-11** (`Art. 469(2^1)–(2^2)` `cmc = 0` Guard & `Art. 470(3)–(3^1)` Electric / Low-Emission Hybrid Rules):
    - SpecA accepts `engineCmc = 0` as `< 2000` (`.value (1/2)`), and omits `Art. 470(3)/(3^1)`.
    - SpecB rejects `capacity = some 0` as `.inconsistent`, AND formalizes `Art. 470(3^1)` electric vehicles
      (`40 lei/year`) and `Art. 470(3)` hybrids (`≤ 50 g/km CO2` → up to `30%` HCL reduction on col. 7).
    - **Adjudication**: **SpecB wins** — Gold rejects `0 cmc` as `.conflict` for cylinder-capacity vehicles and
      includes `Art. 470(3)–(3^1)`! -/
theorem div_11_art469_zero_cmc_and_art470_electric_hybrid :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalVehicleStatutoryReduction469
      (.disabilityVehicle .severe 0 true true .validOnPriorDec31) = .value (1 / 2) ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.disabilityDiscount civilJan2026
      (.person .severe) (.vehicle (some true) (some true) (some 0)) (.previouslyExempt (some true)) =
      .inconsistent ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.vehicleTaxBeforeRelief .electric 0 none = .value 40 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.vehicleTaxBeforeRelief (.hybrid 50) 100 (some (3 / 10)) =
      .value 70 := by
  decide +kernel

/-- **DIV-12** (`Art. 489(1)–(2), (4)–(8)` — Pre-2026 `50%` vs 2026+ `100%` Cap & Unlawful Surcharge Handling):
    - Pre-2026 `Art. 489(2)` capped additional quotas at `50%` (`1/2`), raised to `100%` (`1`) for 2026+ (`Legea 239/2025`).
    - When a council tries to impose `+500%` on land unworked for only `1` year (`< 2`): SpecA silently clamps
      to `0%` surcharge (`.value 1000`), whereas SpecB rejects the unlawful HCL rate as `.inconsistent`.
    - **Adjudication**: **SpecB wins** — Gold enforces the `50%` (`2016–2025`) vs `100%` (`2026+`) temporal cap,
      procedural prerequisites (`executiveProposal`, `criteria`, `streetNomenclature`), and rejects unlawful
      non-zero surcharge rates with `.blocked (.conflict ...)`! -/
theorem div_12_art489_temporal_cap_and_unlawful_surcharge_rejection :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalArt489SurchargedTax 1000 false 0
      (some (.unworkedAgriLand 1 true)) 5 = .value 1000 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.surchargeAmount 2026
      (.untilledAgriculturalLand 1 true) 1000 (some 5) = .inconsistent ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.increaseCeiling 2025 (.general true true false) =
      .value (1 / 2) ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.increaseCeiling 2026 (.general true true false) =
      .value 1 := by
  decide +kernel

/-- **DIV-13** (`OUG 9/2026 Art. VIII` — Downward-Only 15-Day Revision of 2026 Additional Quotas):
    - Verbatim `OUG 9/2026 Art. VIII`: local councils may revise 2026 additional quotas within 15 days of
      entry into force ONLY *"în sensul reducerii acestora"* (`0 ≤ proposed < original`).
    - SpecB enforces this strictly (`oug9MayReviseAdditionalRate`); SpecA only pins the calendar constant.
    - **Adjudication**: **SpecB wins** — Gold exports the full downward-only 2026 revision evaluator! -/
theorem div_13_oug9_art8_downward_only_revision :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.oug9MayReviseAdditionalRate 2026 true (1 / 2) (1 / 4) = true ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.oug9MayReviseAdditionalRate 2026 true (1 / 2) (1 / 2) = false ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.oug9MayReviseAdditionalRate 2026 true (1 / 2) (3 / 4) = false ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.oug9_2026AddRateRevisionDeadline = ymd 2026 3 16 := by
  decide +kernel

/-- **DIV-14** (`Art. 493(2), (6), (7)` — 20 Enumerated Filing Refs, Criminal Precedence, & HCL-Indexed Payable Bands):
    - Verbatim `Art. 493(7)`: limits in `alin. (3)` and `(4)` are updated annually by HCL under `Art. 491`,
      whereas `alin. (4^1)` (`[500, 2500]`) is outside BOTH `alin. (5)` (PJ `4×`) and `alin. (7)` (indexation).
    - SpecA provides only unindexed nominal bands; SpecB models all 20 filing obligations, criminal precedence
      (`Art. 493(2)`), competent officers (`Art. 493(6)`), and `currentFine` requiring HCL-updated PF bands for `(3)`/`(4)`.
    - **Adjudication**: **SpecB wins** — Gold exports BOTH nominal bands AND HCL-indexed payable bands (blocking
      on missing HCL band for `(3)`/`(4)`, while returning `[500, 2500]` directly for `(4^1)`), plus `classifyFiling`! -/
theorem div_14_art493_filing_register_and_indexed_current_fines :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.filingObligations493.length = 20 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.currentFine .lateFiling .legalEntity none = .missingEvidence ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.currentFine .information494 .legalEntity none =
      .value ⟨500, 2500⟩ ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.classifyFiling ⟨461, 2, none⟩ 10 12 none true =
      .referCriminal ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalContraventionFineBand493 .lateDeclarationFiling .legalPerson =
      { minLei := 280, maxLei := 1116 } := by
  decide +kernel

/-- **DIV-15** (`Art. 494(12)` & `Art. 493(4^1)` — Working-Day Counting for 15-Working-Day Information Supply Duty):
    - SpecB implements exact working-day deadline counting (`workdaysBefore` / `informationOffence`, proving
      no offence on the 15th working day and offence starting the day after the 15th working day); SpecA only
      pins the constant `15`.
    - **Adjudication**: **SpecB wins** — Gold includes the exact working-day evaluator (plus guarding `delivered < receiptDay`). -/
theorem div_15_art494_12_working_day_deadline :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.infoSupplyDeadlineWorkingDays494 = 15 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.informationOffence ⟨true, true, true, 0⟩ 15 none (fun _ => true) =
      false ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.informationOffence ⟨true, true, true, 0⟩ 16 none (fun _ => true) =
      true := by
  decide +kernel

/-- **DIV-16** (`Art. 494(1)–(10)` — 11-Bucket Destination UAT & Bucharest 60/40 Split vs Exact RON Amounts):
    - SpecB distinguishes all 11 destination budgets (including Bucharest `sector`/`bucharestCity` vs county)
      and the `Art. 494(6)` *"cu avizul primarilor comunelor"* prerequisite; SpecA computes exact RON amounts
      and blocks negative inputs.
    - **Adjudication**: **Union wins** — Gold combines SpecB's 11-bucket destination & Bucharest/commune-opinion
      precision with SpecA's exact RON amount calculation & conservation invariant! -/
theorem div_16_art494_destination_granularity_and_ron_amounts :
    (RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.allocate494 (.heavyRoadVehicle true)).shares =
      [(.sector, 3 / 5), (.bucharestCity, 2 / 5)] ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBudgetAllocation494 .heavyVehicleArt470_5_6 (-10) =
      .blocked (.conflict 494 494) := by
  decide +kernel

/-- **DIV-17** (`Art. 456(2)(o)` vs `Art. 464(2)(k)` `Legea 168/2020` Scope & `Art. 456(1)(a)` vs `Art. 464(1)(a)`
    Public-Law Counterparty Carve-Out):
    - Verbatim `Art. 456(2)(o)` covers `Legea 168/2020 art. 2 lit. c)–f) și j)`, whereas `Art. 464(2)(k)` covers
      ONLY `lit. c), f) și j)` (excluding `d, e`!).
    - Verbatim `Art. 456(1)(a)` exempts economic/leisure rooms *"desfășurate în relație cu persoane juridice de drept
      public"*, whereas `Art. 464(1)(a)` has NO such counterparty exception!
    - SpecB enforces BOTH distinctions structurally; SpecA collapses them into comments / generic `AreaCarveOut`.
    - **Adjudication**: **SpecB wins strictly on verbatim text**! -/
theorem div_17_law168_letter_scope_and_public_law_counterparty :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assessLetter .building1a
      (mkSpecBCtx civilJan2026 [.stateOrMunicipalDomain, .economic, .counterpartyPublicLaw]) .noAward =
      .value 1 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assessLetter .land1a
      (mkSpecBCtx civilJan2026 [.stateOrMunicipalDomain, .economic, .counterpartyPublicLaw]) .noAward =
      .value 0 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assessLetter .building2o
      (mkSpecBCtx civilJan2026 [.domicileOfBeneficiary, .ownedOrCoowned, .law168Art2cThroughFOrJ])
      (validAwardB .building2o 1) = .value 1 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assessLetter .land2k
      (mkSpecBCtx civilJan2026 [.appurtenantToBeneficiaryDomicile, .ownedOrCoowned, .law168Art2cThroughFOrJ])
      (validAwardB .land2k 1) = .value 0 := by
  decide +kernel

/-- **DIV-18** (`Art. 464(1)(h)` Flood-Defense vs Subsoil Bug in SpecA, `Art. 456(1)(r)`/`464(1)(s)` Tenure Check,
    and `Art. 456(2)(r)` Permit-Date Window):
    - Verbatim `Art. 464(1)(h)`: flood-defense/water-management/hydrometeorological/protection land is exempt
      unconditionally; ONLY subsoil-exploitation land requires HCL classification + surface-unaffected!
    - SpecA wrongly requires `hcl && surfOk` on flood-defense land (returning `.value 1` = taxable when `hcl = false`!),
      whereas SpecB correctly returns `.value 1` (exempt) via disjunction!
    - Likewise SpecB enforces tenure (`owned || grantedByPublicBody`) on `OUG 26/2026` `Art. 456(1)(r)`/`464(1)(s)`
      and building-permit start date on `Art. 456(2)(r)`.
    - **Adjudication**: **SpecB wins strictly on verbatim text**! -/
theorem div_18_art464_1_h_flood_vs_subsoil_and_tenure_456_1_r :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalLandMandatory464_1
      (.h_floodWaterProtectionOrSubsoil false true) = .value 1 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assessLetter .land1h
      (mkSpecBCtx civilJan2026 [.floodWaterHydrometeorologicalResourceOrProtectionLand]) .noAward =
      .value 1 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assessLetter .building1r
      (mkSpecBCtx civilJan2026 [.publicUtilityMinorityOrganisation]) .noAward = .value 0 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBuildingMandatory456_1
      (.r_nationalMinorityPublicUtility true { totalArea := 100, excludedArea := 0 }) = .value 0 := by
  decide +kernel

/-- **DIV-19** (Proportional `AreaCarveOut` on Mixed-Use Buildings/Parcels vs Portion-by-Portion Binary Evaluation):
    - SpecA computes exact rational taxable fractions (`50/200 = 1/4`) directly on mixed-use premises;
      SpecB evaluates one room/portion at a time (`0` or `1`).
    - **Adjudication**: **Union wins** — Gold supports BOTH portion-level tri-valued evaluation AND exact
      proportional `AreaCarveOut` multiplier computation! -/
theorem div_19_proportional_area_carveout_vs_portion_binary :
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalBuildingMandatory456_1
      (.c_religiousWorshipOrParish true { totalArea := 200, excludedArea := 50 }) = .value (1 / 4) ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assessLetter .building1c
      (mkSpecBCtx civilJan2026 [.recognisedReligiousPlace, .economic]) .noAward = .value 0 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.assessLetter .building1c
      (mkSpecBCtx civilJan2026 [.recognisedReligiousPlace]) .noAward = .value 1 := by
  decide +kernel

/-- **DIV-20** (`Arts. 495, 495^1, 495^2` & 2026 Regularization Coverage — Complementary Statutory Scope):
    - SpecB models ALL 7 letters of `Art. 495(a)–(g)` (including `Art. 495(d)` `issued ≤ 2015-12-31 ∧ filed ≤ 2016-03-31`,
      `Art. 495(e)` 2017/2018 indexation, and `Art. 495(f)–(g)` council/mayor/secretary fallback) AND guards
      `regularisableOverpayment2026` to `year == 2026 && coveredByAmendment`.
    - SpecA pins & models `Art. 495^1(1)–(2)` (2016-06-30 prorogation), `Art. 495^2` (2021-03-15 mixed-use PF
      declaration), and the 3-way arrears-offset / refund-or-credit split under `OUG 9/2026 Art. IX` / `OUG 26/2026 Art. III`.
    - **Adjudication**: **Union wins** — Gold unifies ALL of `Arts. 495(a)–(g), 495^1, 495^2` AND the guarded
      3-way 2026 regularization engine! -/
theorem div_20_transitional_495_495_1_495_2_and_regularization :
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.transitionReliefStart 2016
      (ymd 2015 12 31) (ymd 2016 3 31) = some (ymd 2016 1 1) ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.transitionAuthority false true true true =
      some .secretaryOrDesignee ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecB_Astra.regularisableOverpayment2026 2025 true 1000 500 =
      .outsidePeriod ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.art495_1_2016FirstPaymentProrog = ymd 2016 6 30 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.art495_2_2021MixedUseDeclDeadline = ymd 2021 3 15 ∧
    RoFiscal.L2.TitleIX_Exemptions_SpecA.evalRegularization2026 1000 500 200 =
      .value { overpaymentLei := 500, offsetToArrearsLei := 200, refundOrCreditLei := 300 } := by
  decide +kernel

end RoFiscal.L2.TitleIX_Exemptions_Equiv
