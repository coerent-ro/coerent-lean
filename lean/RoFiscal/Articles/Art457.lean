-- ABOUTME: Implements Fiscal Code Article 457 (Titlul IX — Calculul impozitului pe cladirile rezidentiale aflate in proprietatea persoanelor fizice).
-- ABOUTME: Covers Art. 457(1)-(6^2) for FY 2026: council/CGMB rate authority and 457(1^1) omitted-year open question, HG 29/31 cumulative utilities and same-address rows E/F with HG 35 distinct section summing, Art. 457(3) predominant wall material and HG 32 evidence, Art. 457(4)-(5) section area summation and HG 34(2) 1.4 fallback guard, Art. 457(6)-(6^2) rank/zone coefficients, age brackets and major structural renovation reception with Jan 1 cutoff, and HG 11(n) 2-decimal intermediate truncation and whole-leu rounding.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Resolve.Resolve
import RoFiscal.Articles.Art489_495s2
import RoFiscal.Articles.Art455_465
import RoFiscal.Parameters.LocalTaxes
import RoFiscal.Parameters.LocalTypes

namespace RoFiscal.Articles.TitleIX_X

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Parameters.LocalTaxes

/-!
## Shared `Art. 457` Locality Zone/Rank, Building Fabric, Age & PF Residential Evaluators

Owned by `Art457`, kept in `namespace RoFiscal.Articles.TitleIX_X` to preserve exact wire
and catalog fully-qualified names.
-/

/-- Locality urban zone (`A–D`, `Art. 457(6)` and `Art. 465`). -/
inductive LocalityZone where
  | zoneA | zoneB | zoneC | zoneD
deriving DecidableEq, Repr

/-- Exact `Art. 457(6)` 24-cell zone/rank correction coefficient table (also incorporated by `Art. 465(7)`). -/
def zoneCoeff457 (z : LocalityZone) (r : LocalityRank) : Rat :=
  match z, r with
  | .zoneA, .rank0   => 260 / 100
  | .zoneA, .rankI   => 250 / 100
  | .zoneA, .rankII  => 240 / 100
  | .zoneA, .rankIII => 230 / 100
  | .zoneA, .rankIV  => 110 / 100
  | .zoneA, .rankV   => 105 / 100
  | .zoneB, .rank0   => 250 / 100
  | .zoneB, .rankI   => 240 / 100
  | .zoneB, .rankII  => 230 / 100
  | .zoneB, .rankIII => 220 / 100
  | .zoneB, .rankIV  => 105 / 100
  | .zoneB, .rankV   => 100 / 100
  | .zoneC, .rank0   => 240 / 100
  | .zoneC, .rankI   => 230 / 100
  | .zoneC, .rankII  => 220 / 100
  | .zoneC, .rankIII => 210 / 100
  | .zoneC, .rankIV  => 100 / 100
  | .zoneC, .rankV   =>  95 / 100
  | .zoneD, .rank0   => 230 / 100
  | .zoneD, .rankI   => 220 / 100
  | .zoneD, .rankII  => 210 / 100
  | .zoneD, .rankIII => 200 / 100
  | .zoneD, .rankIV  =>  95 / 100
  | .zoneD, .rankV   =>  90 / 100

theorem zoneCoeff457_bounds (z : LocalityZone) (r : LocalityRank) :
    (90 / 100 : Rat) ≤ zoneCoeff457 z r ∧ zoneCoeff457 z r ≤ 260 / 100 := by
  cases z <;> cases r <;> decide +kernel

/-- Building structural fabric (`Art. 457(2)` types A–D). -/
inductive BuildingFabric where
  | typeA   -- Concrete frame / exterior walls of burnt brick or thermally/chemically treated materials
  | typeB   -- Exterior walls of wood, natural stone, unburnt brick, cob or untreated materials
  | typeC   -- Annex building with concrete frame / burnt brick / treated materials
  | typeD   -- Annex building with wood, natural stone, unburnt brick, cob or untreated materials
deriving DecidableEq, Repr

/-- Room level factor (`Art. 457(2)` last rows: 100% ordinary, 75% basement/attic dwelling, 50% other). -/
inductive RoomLevel where
  | ordinary
  | basementAtticDwelling
  | basementAtticOther
deriving DecidableEq, Repr

/-- Building surface input (`Art. 457(4)–(5)`): gross floor area, or usable area × `1.4`. -/
inductive FloorAreaFacts where
  | builtSqm (m2 : Rat)
  | usefulSqm (m2 : Rat)
deriving DecidableEq, Repr

/-- Exact 2026 `Art. 457(2)` unit taxable values (lei/sqm) for PF residential buildings (`Legea 239/2025`). -/
def unitValue457 (f : BuildingFabric) (allUtilities : Bool) : Rat :=
  match f, allUtilities with
  | .typeA, true  => 2677
  | .typeA, false => 1606
  | .typeB, true  =>  803
  | .typeB, false =>  535
  | .typeC, true  =>  535
  | .typeC, false =>  469
  | .typeD, true  =>  335
  | .typeD, false =>  201

/-- Room level multiplier (`Art. 457(2)`). -/
def roomFactor457 : RoomLevel → Rat
  | .ordinary              => 1
  | .basementAtticDwelling => 3 / 4
  | .basementAtticOther    => 1 / 2

/-- Gross floor surface in sqm (`Art. 457(4)–(5)`). -/
def surfaceSqm457 : FloorAreaFacts → Rat
  | .builtSqm m2  => m2
  | .usefulSqm m2 => m2 * (14 / 10)

/-- `Art. 457(6^2)` major structural renovation completion-year update (`D02` fix):
    - Rejects negative before/after values or `renovationYear < builtYear` as `.conflict 45762 45762`
    - Blocks `major && before == 0` as `.disputed 45762` (cannot establish ≥ 50% value increase)
    - Updates completion year to `renovationYear` iff `major && before * 3 ≤ after * 2` (i.e. `after ≥ 1.5 * before`). -/
def evalArt457EffectiveCompletionYear (builtYear renovationYear : Nat) (isMajorRenovation : Bool)
    (valueBefore valueAfter : Rat) : Verdict Nat :=
  if valueBefore < 0 || valueAfter < 0 || renovationYear < builtYear then
    .blocked (.conflict 45762 45762)
  else if isMajorRenovation && valueBefore == 0 then
    .blocked (.disputed 45762)
  else
    .value (if isMajorRenovation && valueBefore * 3 ≤ valueAfter * 2 then renovationYear else builtYear)

/-- `Art. 457(6^1)` building age multiplier restored for 2026 by `OUG 9/2026 Art. VII`:
    - `age > 100`: `25%` reduction (`3 / 4`)
    - `50 ≤ age ≤ 100`: `15%` reduction (`85 / 100`)
    - `age < 50`: `0%` reduction (`1`). -/
def ageMultiplier457 (refYear effCompletionYear : Nat) : Rat :=
  let age := refYear - effCompletionYear
  if age > 100 then 3 / 4
  else if age ≥ 50 then 85 / 100
  else 1

/-- **U01 (`Art. 457(6^1)`)**: Building age multiplier lies in `[3/4, 1]` for all years. -/
theorem ageMultiplier457_bounds (refYear effYear : Nat) :
    (3 / 4 : Rat) ≤ ageMultiplier457 refYear effYear ∧ ageMultiplier457 refYear effYear ≤ 1 := by
  unfold ageMultiplier457
  by_cases h1 : refYear - effYear > 100
  · simp [h1]; decide +kernel
  · by_cases h2 : refYear - effYear ≥ 50
    · simp [h1, h2]; decide +kernel
    · simp [h1, h2]; decide +kernel

/-- Input for computing a PF residential building's `Art. 457` taxable base. -/
structure Building457Facts where
  fabric           : BuildingFabric
  allUtilities     : Bool
  level            : RoomLevel := .ordinary
  floorArea        : FloorAreaFacts
  zone             : LocalityZone
  rank             : LocalityRank
  refYear          : Nat := 2026
  effectiveYear    : Nat
  relief           : BuildingRelief456
  disabilityTiming : Option DisabilityTiming := none
  exemptionDocuments : ExemptionDocuments := {}
deriving DecidableEq, Repr

/-- Exact `Art. 457(2)–(6^1)` taxable base in lei for a fiscal year whose unit values are those of the Code
    (`evalCodeAmountsYear`), guarding negative area, `effectiveYear = 0`, and `effectiveYear > refYear`
    (`D02` fix!). -/
def evalResidentialBase457 (b : Building457Facts) : Verdict Rat :=
  Core.Verdict.bind (evalCodeAmountsYear b.refYear) fun _ =>
    let m := surfaceSqm457 b.floorArea
    if m < 0 || b.effectiveYear == 0 || b.effectiveYear > b.refYear then
      .blocked (.conflict 457 457)
    else
      .value (m * unitValue457 b.fabric b.allUtilities *
              zoneCoeff457 b.zone b.rank *
              roomFactor457 b.level *
              ageMultiplier457 b.refYear b.effectiveYear)

/-- **U02 (`Art. 457(2)-(6^1)`)**: For every valid 2026 residential building (`refYear = 2026`, `area ≥ 0`,
    `0 < effYear ≤ 2026`), `evalResidentialBase457` produces a non-negative taxable value. -/
theorem residentialBase457_nonneg (b : Building457Facts)
    (hy2026 : b.refYear = 2026)
    (harea : 0 ≤ surfaceSqm457 b.floorArea)
    (hy0 : 0 < b.effectiveYear) (hy : b.effectiveYear ≤ b.refYear) :
    ∃ v : Rat, evalResidentialBase457 b = .value v ∧ 0 ≤ v := by
  have hna : ¬(surfaceSqm457 b.floorArea < 0) := Rat.not_lt.mpr harea
  have hne0 : (b.effectiveYear == 0) = false := beq_false_of_ne (by omega)
  have hu : 0 ≤ unitValue457 b.fabric b.allUtilities := by cases b.fabric <;> cases b.allUtilities <;> decide +kernel
  have hzc : 0 ≤ zoneCoeff457 b.zone b.rank :=
    Rat.le_trans (by decide +kernel : (0 : Rat) ≤ 90 / 100) (zoneCoeff457_bounds b.zone b.rank).1
  have hrf : 0 ≤ roomFactor457 b.level := by cases b.level <;> decide +kernel
  have ham : 0 ≤ ageMultiplier457 b.refYear b.effectiveYear :=
    Rat.le_trans (by decide +kernel : (0 : Rat) ≤ 3 / 4) (ageMultiplier457_bounds b.refYear b.effectiveYear).1
  refine ⟨_, ?_, Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg harea hu) hzc) hrf) ham⟩
  unfold evalResidentialBase457
  have hng26 : ¬(b.effectiveYear > 2026) := by omega
  simp [hy2026, first_covered_year_keeps_code_amounts, Core.Verdict.bind, hna, hne0, hng26]

/-- Exact (pre-rounding) `Art. 457` PF residential building tax in lei (given `base ≥ 0`,
    `relief`, `CouncilRate`, `refYear`, and `disabilityTiming`). Short-circuits `0%` exemptions without requiring
    council rates, blocks a year before `firstCoveredTaxYear`, enforces the rate floor (`D01` fix!),
    applies `OUG 9/2026` + `OUG 17/2026 Art. XVII` monthly disability proration (`B6` fix!), and adds the
    supplementary rate of the council for the year (`evalCouncilSupplement`). -/
def evalBuildingTaxResPFFromBaseExact (base : Rat) (relief : BuildingRelief456) (c : CouncilRate)
    (refYear : Nat := 2026) (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  if refYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else if base < 0 then .blocked (.conflict 457 457)
  else
    Core.Verdict.bind (evalBuildingReliefMult456 refYear relief disabilityTiming documents) fun mult =>
      if mult == 0 then .value 0
      else Core.Verdict.bind (validateBuildingRate true true c refYear) fun r =>
        Core.Verdict.bind (evalCouncilSupplement refYear councilSupplement) fun supplement =>
          .value (applyCouncilSupplement (base * r * mult) supplement)

/-- Whole-leu rounded (`HG 1/2016 pct. 11 lit. n)`, `B1` fix!) `Art. 457` PF residential building tax
    from an already computed `base ≥ 0`. -/
def evalBuildingTaxResPFFromBase (base : Rat) (relief : BuildingRelief456) (c : CouncilRate)
    (refYear : Nat := 2026) (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  match evalBuildingTaxResPFFromBaseExact base relief c refYear disabilityTiming councilSupplement documents with
  | .blocked (.missing [.transitionalAct 45628]) =>
      .blocked (.missing [FactKey.inputFact "disability_timing" []])
  | .blocked (.disputed 45611) =>
      .blocked (.missing (documents.missingFacts
        (FactKey.inputFact "documents_filing" [])
        (FactKey.inputFact "documents_issued_date" [])
        (FactKey.inputFact "documents_lodged_date" [])))
  | .blocked (.disputed 4571) =>
      let m : List FactKey :=
        if c.currentRate.isNone then [FactKey.inputFact "c_current_rate_pct" []]
        else [FactKey.inputFact "c_prior2025_rate_pct" []]
      .blocked (.missing m)
  | v => Core.Verdict.bind v fun exact => .value (roundHalfUpLei exact : Rat)

/-- Exact (pre-rounding) end-to-end `Art. 457` PF residential building tax from full `Building457Facts`.
    An exemption of `Art. 456(1)` owes nothing in a covered year with its documents (`withExemptionDocuments`),
    before any amount of the year is read. Without them the building is taxed like any other. -/
def evalBuildingTaxResPFExact (b : Building457Facts) (c : CouncilRate)
    (councilSupplement : Option Rate := none) : Verdict Rat :=
  if b.refYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else
    let bill := Core.Verdict.bind (evalResidentialBase457 b) fun base =>
      evalBuildingTaxResPFFromBaseExact base b.relief c b.refYear b.disabilityTiming councilSupplement
        b.exemptionDocuments
    if b.relief == .exemptArt456_1 then
      Core.Verdict.bind (withExemptionDocuments b.refYear b.exemptionDocuments (.value 0)) fun mult =>
        if mult == 0 then .value 0 else bill
    else bill

/-- Whole-leu rounded (`B1` fix!) end-to-end `Art. 457` PF residential building tax from full `Building457Facts`. -/
def evalBuildingTaxResPF (b : Building457Facts) (c : CouncilRate)
    (councilSupplement : Option Rate := none) : Verdict Rat :=
  match evalBuildingTaxResPFExact b c councilSupplement with
  | .blocked (.missing [.transitionalAct 45628]) =>
      .blocked (.missing [FactKey.inputFact "b_disability_timing" []])
  | .blocked (.disputed 45611) =>
      .blocked (.missing (b.exemptionDocuments.missingFacts
        (FactKey.inputFact "b_exemption_documents_filing" [])
        (FactKey.inputFact "b_exemption_documents_issued_date" [])
        (FactKey.inputFact "b_exemption_documents_lodged_date" [])))
  | .blocked (.disputed 4571) =>
      let m : List FactKey :=
        if c.currentRate.isNone then [FactKey.inputFact "c_current_rate_pct" []]
        else [FactKey.inputFact "c_prior2025_rate_pct" []]
      .blocked (.missing m)
  | v => Core.Verdict.bind v fun exact => .value (roundHalfUpLei exact : Rat)

end RoFiscal.Articles.TitleIX_X

namespace RoFiscal.Articles.Art457

open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.Parameters.LocalTaxes (buildingRateFloorYear)

/-!
## 1. Source Text Pins (10 Dec 2026 Official Snapshot — All 9 Active Paragraphs & 3 Repealed Sentinels)
-/

private def art457SourcePins : List Cite := [
  { art := 45700, para := 100, textSha := 0xc03ba403ac2088204d9a9be3aee21e60d7171e87cc896e1f4a1778febfd48b54 }, -- Art. 457(1)
  { art := 45700, para := 101, textSha := 0x5f3639752238fa14cc447bf90fa9ad1d08f571911eec4a058ba7e46af4927436 }, -- Art. 457(1^1)
  { art := 45700, para := 200, textSha := 0x7cdaec5955d8f632bd58eb1233e36a6ef4679857c2705e58e04243663458c548 }, -- Art. 457(2)
  { art := 45700, para := 300, textSha := 0x61046dac092e0ad392b2f082299f2119d3aecc3baae9fd02994c0bd5ba9b888a }, -- Art. 457(3)
  { art := 45700, para := 400, textSha := 0xcb15d58550158d4da41553afbf089fb767e2444478d8a1b08df4f094bab25866 }, -- Art. 457(4)
  { art := 45700, para := 500, textSha := 0x577f1c1dccc7c9b63053e60bceeac8770cbf09621c1287c21b5cc43f1ed81b3a }, -- Art. 457(5)
  { art := 45700, para := 600, textSha := 0x05b586c505671d882c12bcd0bf3cef6a7f046b19d0cd4687679fb2626ef76143 }, -- Art. 457(6)
  { art := 45700, para := 601, textSha := 0x78cd2e450a4ec535099851312f8d2a4b4d14a3d8966cabebec65c5458b64c607 }, -- Art. 457(6^1)
  { art := 45700, para := 602, textSha := 0xa7993e7ee8c1d6235a5e0fa469f93d4ce10dc34d107bc11c37798dd9dca06f62 }  -- Art. 457(6^2)
]

theorem art457_source_pins_verified :
    art457SourcePins.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

theorem art457_repealed_paras_7_to_9_verified :
    (match RoFiscal.Generated.CF.T10.tree.find 45700 with
     | some a =>
         (match a.paras.find 700 with | some p => p.repealed | none => false) &&
         (match a.paras.find 800 with | some p => p.repealed | none => false) &&
         (match a.paras.find 900 with | some p => p.repealed | none => false)
     | none => false) = true := by
  decide +kernel

/-- Exact truncation to 2 decimals for non-negative intermediate calculations per
    `HG 1/2016 Titlul IX pct. 11 lit. n)(ii)-(iii)` ("pentru calculele intermediare se utilizeaza
    primele doua zecimale"). -/
private def trunc2Lei (q : Rat) : Rat :=
  (((q * 100).floor) : Rat) / 100

/-!
## 2. Predominant Exterior-Wall Material (`Art. 457(3)`, `Art. 457(2)`, `HG 1/2016 Titlul IX pct. 32`)
-/

/-- Whether the building is a main residential building (rows A-B) or an annex building (rows C-D). -/
inductive Art457BuildingCategory where
  | mainResidentialBuilding
  | annexBuilding
deriving DecidableEq, Repr

/-- Statutory material classes in the `Art. 457(2)` table. -/
inductive Art457MaterialClass where
  | treatedOrConcrete
  | untreatedNatural
deriving DecidableEq, Repr

/-- Specific exterior-wall materials listed in `Art. 457(2)` letters A-D.
    Reinforced concrete frame ("cu cadre din beton armat") is modeled as an independent boolean
    alternative (`hasReinforcedConcreteFrame`), never as a weighted wall material.
    Open-ended treated/untreated material categories carry an explicit `materialId` so distinct
    materials are never merged while multiple sections of the same material still aggregate. -/
inductive Art457WallMaterial where
  | burntBrick
  | otherTreatedMaterial (materialId : Nat)
  | wood
  | naturalStone
  | unburntBrick
  | cobValatuci
  | otherUntreatedMaterial (materialId : Nat)
deriving DecidableEq, Repr

/-- Map each specific exterior-wall material to its `Art. 457(2)` statutory material class. -/
def wallMaterialClass : Art457WallMaterial → Art457MaterialClass
  | .burntBrick | .otherTreatedMaterial _ => .treatedOrConcrete
  | .wood | .naturalStone | .unburntBrick | .cobValatuci | .otherUntreatedMaterial _ => .untreatedNatural

/-- One exterior-wall material component and its positive share weight (wall area or percentage share). -/
structure Art457WallMaterialEntry where
  material : Art457WallMaterial
  shareWeight : Rat
deriving DecidableEq, Repr

/-- Documentary basis for mixed exterior-wall shares under `HG 1/2016 Titlul IX pct. 32`:
    building permit design project takes precedence; taxpayer self-declaration applies only when
    no permit design project exists. -/
inductive Art457WallEvidenceSource where
  | permitDesignProject
  | selfDeclarationNoProject
  | selfDeclarationDespiteProject
  | unknown
deriving DecidableEq, Repr

/-- Result of identifying the `Art. 457(2)-(3)` building structural fabric.
    `predominantClass` reports the exterior-wall material class computed independently from `wallMaterials`
    (`none` when no wall materials are supplied or when exterior wall shares tie across classes on a
    reinforced-concrete-frame building), never mislabeling wood/untreated infill walls as `treatedOrConcrete`. -/
structure Art457PredominantFabricResult where
  buildingFabric : RoFiscal.Articles.TitleIX_X.BuildingFabric
  predominantClass : Option Art457MaterialClass
  classifiedByReinforcedConcreteFrame : Bool
  maxMaterialShare : Rat
  totalShareWeight : Rat
  predominantShareRatio : Rat
  unitValueWithAllUtilitiesLei : Rat
  unitValueWithoutAllUtilitiesLei : Rat
deriving DecidableEq, Repr

private def addMaterialShare (acc : List (Art457WallMaterial × Rat))
    (m : Art457WallMaterial) (w : Rat) : List (Art457WallMaterial × Rat) :=
  match acc with
  | [] => [(m, w)]
  | (m0, w0) :: rest =>
      if m0 == m then (m0, w0 + w) :: rest
      else (m0, w0) :: addMaterialShare rest m w

private def aggregateWallShares (wallKey : FactKey) :
    List Art457WallMaterialEntry → Verdict (List (Art457WallMaterial × Rat) × Rat)
  | [] => .blocked (.missing [wallKey])
  | entries =>
      let rec go (xs : List Art457WallMaterialEntry)
          (acc : List (Art457WallMaterial × Rat)) (tot : Rat) :
          Verdict (List (Art457WallMaterial × Rat) × Rat) :=
        match xs with
        | [] =>
            if tot ≤ 0 then .blocked (.conflict 4573 4573)
            else .value (acc, tot)
        | e :: rest =>
            if e.shareWeight ≤ 0 then .blocked (.conflict 4573 4573)
            else go rest (addMaterialShare acc e.material e.shareWeight) (tot + e.shareWeight)
      go entries [] 0

private def fabricForCategoryAndClass (cat : Art457BuildingCategory)
    (cls : Art457MaterialClass) : RoFiscal.Articles.TitleIX_X.BuildingFabric :=
  match cat, cls with
  | .mainResidentialBuilding, .treatedOrConcrete => .typeA
  | .mainResidentialBuilding, .untreatedNatural  => .typeB
  | .annexBuilding, .treatedOrConcrete           => .typeC
  | .annexBuilding, .untreatedNatural            => .typeD

private def evalArt457PredominantBuildingFabricWithKeys
    (srcKey wallKey : FactKey)
    (buildingCategory : Art457BuildingCategory)
    (hasReinforcedConcreteFrame : Bool)
    (evidenceSource : Art457WallEvidenceSource)
    (wallMaterials : List Art457WallMaterialEntry) : Verdict Art457PredominantFabricResult :=
  match evidenceSource with
  | .selfDeclarationDespiteProject => .blocked (.conflict 4573 4573)
  | .unknown => .blocked (.missing [srcKey])
  | .permitDesignProject | .selfDeclarationNoProject =>
      if hasReinforcedConcreteFrame then
        let fab := fabricForCategoryAndClass buildingCategory .treatedOrConcrete
        match wallMaterials with
        | [] =>
            .value ⟨fab, none, true, 0, 0, 0,
              RoFiscal.Articles.TitleIX_X.unitValue457 fab true, RoFiscal.Articles.TitleIX_X.unitValue457 fab false⟩
        | _ =>
            Core.Verdict.bind (aggregateWallShares wallKey wallMaterials) fun (grouped, totalW) =>
              match grouped with
              | [] =>
                  .value ⟨fab, none, true, 0, 0, 0,
                    RoFiscal.Articles.TitleIX_X.unitValue457 fab true, RoFiscal.Articles.TitleIX_X.unitValue457 fab false⟩
              | (_, w0) :: _ =>
                  let maxW : Rat := grouped.foldl (fun best (_, w) => if best < w then w else best) w0
                  let hasTreatedMax : Bool :=
                    grouped.any (fun (m, w) => w == maxW && wallMaterialClass m == .treatedOrConcrete)
                  let hasUntreatedMax : Bool :=
                    grouped.any (fun (m, w) => w == maxW && wallMaterialClass m == .untreatedNatural)
                  let wallClassOpt : Option Art457MaterialClass :=
                    if hasTreatedMax && hasUntreatedMax then none
                    else if hasTreatedMax then some .treatedOrConcrete
                    else some .untreatedNatural
                  .value ⟨fab, wallClassOpt, true, maxW, totalW, maxW / totalW,
                    RoFiscal.Articles.TitleIX_X.unitValue457 fab true, RoFiscal.Articles.TitleIX_X.unitValue457 fab false⟩
      else
        Core.Verdict.bind (aggregateWallShares wallKey wallMaterials) fun (grouped, totalW) =>
          match grouped with
          | [] => .blocked (.missing [wallKey])
          | (_, w0) :: _ =>
              let maxW : Rat := grouped.foldl (fun best (_, w) => if best < w then w else best) w0
              let hasTreatedMax : Bool :=
                grouped.any (fun (m, w) => w == maxW && wallMaterialClass m == .treatedOrConcrete)
              let hasUntreatedMax : Bool :=
                grouped.any (fun (m, w) => w == maxW && wallMaterialClass m == .untreatedNatural)
              if hasTreatedMax && hasUntreatedMax then
                .blocked (.disputed 4573)
              else
                let cls : Art457MaterialClass :=
                  if hasTreatedMax then .treatedOrConcrete else .untreatedNatural
                let fab := fabricForCategoryAndClass buildingCategory cls
                .value ⟨
                  fab,
                  some cls,
                  false,
                  maxW,
                  totalW,
                  maxW / totalW,
                  RoFiscal.Articles.TitleIX_X.unitValue457 fab true,
                  RoFiscal.Articles.TitleIX_X.unitValue457 fab false
                ⟩

/-- `Art. 457(2)-(3)` & `HG 1/2016 Titlul IX pct. 32`:
    - First checks the independent reinforced concrete frame alternative ("cu cadre din beton armat
      sau cu pereti exteriori..."), which immediately classifies main residential buildings as Type A
      and annexes as Type C regardless of exterior-wall infill material shares.
    - Otherwise identifies the single exterior-wall material with the largest share ("materialului cu
      ponderea cea mai mare"), preserving material identity via `materialId` on open-ended categories,
      aggregating identical materials, enforcing `HG pct. 32` permit-project precedence, resolving
      same-class ties, and blocking cross-class exact ties with `.disputed 4573`. -/
def evalArt457PredominantBuildingFabric
    (buildingCategory : Art457BuildingCategory)
    (hasReinforcedConcreteFrame : Bool)
    (evidenceSource : Art457WallEvidenceSource)
    (wallMaterials : List Art457WallMaterialEntry) : Verdict Art457PredominantFabricResult :=
  evalArt457PredominantBuildingFabricWithKeys
    (FactKey.inputFact "evidence_source" [])
    (FactKey.inputFact "wall_materials" [])
    buildingCategory hasReinforcedConcreteFrame evidenceSource wallMaterials

/-!
## 3. Gross Floor Area Summation, Exclusions, `1.4` Conversion & Same-Address Rows E/F
##    (`Art. 457(2)` rows E-F, `Art. 457(4)-(5)`, `HG 1/2016 Titlul IX pct. 11(d),(i),(k), pct. 34, pct. 35`)
-/

/-- Building space category for `Art. 457(4)` gross floor area summation and `Art. 457(2)` rows E-F. -/
inductive Art457SectionKind where
  | storeySection
  | balcony
  | loggia
  | loftUsedAsDwelling
  | coveredStairs
  | coveredTerrace
  | basementOrSemiBasementDwelling
  | basementOrSemiBasementOther
  | mansardDwelling
  | mansardOther
  | uninhabitedLoft
  | uncoveredStairs
  | uncoveredTerrace
deriving DecidableEq, Repr

/-- One measured section of a building for `Art. 457(4)` summation.
    `heldAtSameAddress` is required whenever a basement, semi-basement or mansard section has positive area
    so that `Art. 457(2)` row E (75%) and row F (50%) are never applied without verifying same-address holding. -/
structure Art457BuildingSection where
  kind : Art457SectionKind
  areaSqm : Rat
  heldAtSameAddress : Option Bool := none
deriving DecidableEq, Repr

/-- Source of gross floor area under `Art. 457(4)-(5)` and `HG 1/2016 Titlul IX pct. 34(1)-(2)`. -/
inductive Art457AreaFacts where
  | documentedGrossArea
      (ordinaryGrossSqm : Rat)
      (rowEDwellingSqm : Rat := 0)
      (rowFOtherSqm : Rat := 0)
      (subgradeOrMansardAtSameAddress : Option Bool := none)
      (ignoredUsableSqm : Option Rat := none)
  | measuredSectionsArt457_4
      (sections : List Art457BuildingSection)
  | usableAreaFallbackArt457_5
      (ordinaryUsableSqm : Rat)
      (rowEDwellingUsableSqm : Rat := 0)
      (rowFOtherUsableSqm : Rat := 0)
      (subgradeOrMansardAtSameAddress : Option Bool := none)
      (grossAreaInDocuments : Option Bool)
      (exteriorCanBeMeasured : Option Bool)
deriving DecidableEq, Repr

/-- Method certified for determining gross floor area. -/
inductive Art457AreaMethod where
  | documentedGrossHg34
  | summedSectionsArt457_4
  | usableTimes14Art457_5
deriving DecidableEq, Repr

/-- Certified gross floor area breakdown across ordinary, row E (75%), row F (50%) and excluded spaces. -/
structure Art457AreaResult where
  methodApplied : Art457AreaMethod
  ordinaryGrossSqm : Rat
  rowEDwellingGrossSqm : Rat
  rowFOtherGrossSqm : Rat
  excludedGrossSqm : Rat
  totalTaxableGrossSqm : Rat
  conversionFactorApplied : Rat
deriving DecidableEq, Repr

private def splitSameAddressBuckets (sameAddrKey : FactKey) (ord eRaw fRaw : Rat) (sameAddrOpt : Option Bool) :
    Verdict (Rat × Rat × Rat) :=
  if eRaw == 0 && fRaw == 0 then
    .value (ord, 0, 0)
  else
    match sameAddrOpt with
    | none => .blocked (.missing [sameAddrKey])
    | some true => .value (ord, eRaw, fRaw)
    | some false => .value (ord + eRaw + fRaw, 0, 0)

private def sumSections457 :
    List Art457BuildingSection → Nat → Rat → Rat → Rat → Rat → List FactKey → Verdict (Rat × Rat × Rat × Rat)
  | [], _, ord, eSqm, fSqm, excl, missing =>
      if missing.isEmpty then .value (ord, eSqm, fSqm, excl)
      else .blocked (.missing missing)
  | s :: rest, idx, ord, eSqm, fSqm, excl, missing =>
      if s.areaSqm < 0 then
        .blocked (.conflict 4574 4574)
      else
        match s.kind with
        | .storeySection | .balcony | .loggia | .loftUsedAsDwelling | .coveredStairs | .coveredTerrace =>
            sumSections457 rest (idx + 1) (ord + s.areaSqm) eSqm fSqm excl missing
        | .uninhabitedLoft | .uncoveredStairs | .uncoveredTerrace =>
            sumSections457 rest (idx + 1) ord eSqm fSqm (excl + s.areaSqm) missing
        | .basementOrSemiBasementDwelling | .mansardDwelling =>
            if s.areaSqm == 0 then
              sumSections457 rest (idx + 1) ord eSqm fSqm excl missing
            else
              match s.heldAtSameAddress with
              | none =>
                  sumSections457 rest (idx + 1) ord eSqm fSqm excl
                    (missing ++ [FactKey.inputFact "area_input_measured_sections_art457_4_sections_held_at_same_address" [idx]])
              | some true => sumSections457 rest (idx + 1) ord (eSqm + s.areaSqm) fSqm excl missing
              | some false => sumSections457 rest (idx + 1) (ord + s.areaSqm) eSqm fSqm excl missing
        | .basementOrSemiBasementOther | .mansardOther =>
            if s.areaSqm == 0 then
              sumSections457 rest (idx + 1) ord eSqm fSqm excl missing
            else
              match s.heldAtSameAddress with
              | none =>
                  sumSections457 rest (idx + 1) ord eSqm fSqm excl
                    (missing ++ [FactKey.inputFact "area_input_measured_sections_art457_4_sections_held_at_same_address" [idx]])
              | some true => sumSections457 rest (idx + 1) ord eSqm (fSqm + s.areaSqm) excl missing
              | some false => sumSections457 rest (idx + 1) (ord + s.areaSqm) eSqm fSqm excl missing

/-- Determine gross floor area under `Art. 457(4)-(5)`, `Art. 457(2)` rows E-F, and
    `HG 1/2016 Titlul IX pct. 34(1)-(2)`:
    - `documentedGrossArea`: uses deed/cadastre/sketch gross floor area directly and ignores any usable area
      per `HG pct. 34(2)`.
    - `measuredSectionsArt457_4`: sums all included storeys, balconies, loggias, basements/semi-basements,
      mansards, habitable lofts, covered stairs and covered terraces while excluding uninhabited lofts,
      uncovered stairs and uncovered terraces.
    - `usableAreaFallbackArt457_5`: strictly checks that gross area is NOT in documents (`HG pct. 34(2)`)
      and exterior dimensions CANNOT be effectively measured (`Art. 457(5)`) before applying factor `1.4`.
    - In all modes, verifies same-address holding before placing basement/semi-basement/mansard rooms into
      row E (75%) or row F (50%). -/
def evalArt457GrossFloorArea (areaInput : Art457AreaFacts) : Verdict Art457AreaResult :=
  match areaInput with
  | .documentedGrossArea ord eRaw fRaw sameAddrOpt ignoredUsableOpt =>
      let usableBad : Bool :=
        match ignoredUsableOpt with
        | none => false
        | some u => u < 0
      if usableBad || ord < 0 || eRaw < 0 || fRaw < 0 || ord + eRaw + fRaw ≤ 0 then
        .blocked (.conflict 4575 4575)
      else
        Core.Verdict.bind
          (splitSameAddressBuckets
            (FactKey.inputFact "area_input_documented_gross_area_subgrade_or_mansard_at_same_address" [])
            ord eRaw fRaw sameAddrOpt) fun (o, e, f) =>
          .value ⟨.documentedGrossHg34, o, e, f, 0, o + e + f, 1⟩
  | .measuredSectionsArt457_4 sections =>
      match sections with
      | [] => .blocked (.missing [FactKey.inputFact "area_input_measured_sections_art457_4_sections" []])
      | _ =>
          Core.Verdict.bind (sumSections457 sections 0 0 0 0 0 []) fun (o, e, f, excl) =>
            let tot := o + e + f
            if tot ≤ 0 then .blocked (.conflict 4574 4574)
            else .value ⟨.summedSectionsArt457_4, o, e, f, excl, tot, 1⟩
  | .usableAreaFallbackArt457_5 ordU eU fU sameAddrOpt grossInDocsOpt extMeasurableOpt =>
      if ordU < 0 || eU < 0 || fU < 0 || ordU + eU + fU ≤ 0 then
        .blocked (.conflict 4575 4575)
      else if grossInDocsOpt == some true || extMeasurableOpt == some true then
        .blocked (.conflict 4575 4575)
      else if grossInDocsOpt.isNone || extMeasurableOpt.isNone then
        let mf :=
          (if grossInDocsOpt.isNone then [FactKey.inputFact "area_input_usable_area_fallback_art457_5_gross_area_in_documents" []] else []) ++
          (if extMeasurableOpt.isNone then [FactKey.inputFact "area_input_usable_area_fallback_art457_5_exterior_can_be_measured" []] else [])
        .blocked (.missing mf)
      else
        Core.Verdict.bind
          (splitSameAddressBuckets
            (FactKey.inputFact "area_input_usable_area_fallback_art457_5_subgrade_or_mansard_at_same_address" [])
            ordU eU fU sameAddrOpt) fun (oU, eUse, fUse) =>
          let factor : Rat := 14 / 10
          let o := oU * factor
          let e := eUse * factor
          let f := fUse * factor
          .value ⟨.usableTimes14Art457_5, o, e, f, 0, o + e + f, factor⟩

/-!
## 4. Building Age Reductions & Major Structural Renovations (`Art. 457(6^1)-(6^2)`, `OUG 9/2026 Art. VII pct. 3`)
-/

/-- Statutory structural intervention actions listed in `Art. 457(6^2)` ("reconstruire, consolidare,
    modernizare, modificare sau extindere"). -/
inductive Art457StructuralAction where
  | reconstruction
  | consolidation
  | modernization
  | modification
  | extension
  | nonStructuralOnly
  | unknown
deriving DecidableEq, Repr

/-- Formal completion acceptance status ("receptia la terminarea lucrarilor") under `Art. 457(6^2)`. -/
inductive Art457RenovationAcceptance where
  | notYetAccepted
  | acceptedOn (acceptanceDay : Day)
  | unknown
deriving DecidableEq, Repr

/-- One renovation record evaluated under `Art. 457(6^2)`. -/
structure Art457RenovationRecord where
  worksStartDay : Option Day := none
  hasLoadBearingStructureWorks : Option Bool
  structuralAction : Art457StructuralAction
  otherFundamentalRequirementsWorks : Bool := false
  acceptance : Art457RenovationAcceptance
  valueAtStartLei : Option Rat
  valueAtCompletionLei : Option Rat
deriving DecidableEq, Repr

/-- Certified FY 2026 building age and `Art. 457(6^1)-(6^2)` reduction outcome.
    `nextYearEffectiveCompletionYear` is `Option Nat` so unresolved post-Jan-1 current-year renovations
    do not block FY 2026 tax certification while honestly leaving the FY 2027 projection undetermined. -/
structure Art457EffectiveAgeResult where
  refYear : Nat
  referenceDate : Day
  originalCompletionYear : Nat
  effectiveCompletionYearForRefYear : Nat
  nextYearEffectiveCompletionYear : Option Nat
  buildingAgeYearsOnJan1 : Nat
  ageReductionRate : Rat
  ageTaxableMultiplier : Rat
  qualifyingMajorRenovationCountForRefYear : Nat
deriving DecidableEq, Repr

private def foldRenovationsArt457 (refYear origYear : Nat)
    (idx effRef estNext maxUnresolvedNext qualCount : Nat)
    (missing : List FactKey) (zeroStartDispute : Bool) :
    List Art457RenovationRecord → Verdict (Nat × Option Nat × Nat)
  | [] =>
      if zeroStartDispute then .blocked (.disputed 45762)
      else if !missing.isEmpty then .blocked (.missing missing)
      else
        -- Withhold nextYearEffectiveCompletionYear ONLY when an unresolved candidate could exceed estNext.
        let effNextOpt : Option Nat := if maxUnresolvedNext ≤ estNext then some estNext else none
        .value (effRef, effNextOpt, qualCount)
  | r :: rest =>
      let refJan1 : Day := ymd (refYear : Int) 1 1
      let refDec31 : Day := ymd (refYear : Int) 12 31
      let origJan1 : Day := ymd (origYear : Int) 1 1
      let negStart : Bool := match r.valueAtStartLei with | some v => v < 0 | none => false
      let negComp : Bool := match r.valueAtCompletionLei with | some v => v < 0 | none => false
      let badStartDay : Bool :=
        match r.worksStartDay with
        | none => false
        | some sd => sd < origJan1 || refDec31 < sd
      let badAccDay : Bool :=
        match r.acceptance with
        | .acceptedOn ad =>
            ad < origJan1 || refDec31 < ad ||
            (match r.worksStartDay with | some sd => ad < sd | none => false)
        | _ => false
      if negStart || negComp || badStartDay || badAccDay then
        .blocked (.conflict 45762 45762)
      else if r.hasLoadBearingStructureWorks == some true && r.structuralAction == .nonStructuralOnly then
        .blocked (.conflict 45762 45762)
      else
        -- Decisive non-qualification checks first (before requiring missing facts):
        let decisivelyBelow50Pct : Bool :=
          match r.valueAtStartLei, r.valueAtCompletionLei with
          | some vS, some vC => vS > 0 && 2 * vC < 3 * vS
          | _, _ => false
        if r.hasLoadBearingStructureWorks == some false ||
           r.structuralAction == .nonStructuralOnly ||
           r.acceptance == .notYetAccepted ||
           decisivelyBelow50Pct then
          foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount missing zeroStartDispute rest
        else
          -- HG 1/2016 Titlul IX pct. 13 takes the situation of 31 December before `refYear`, so a renovation
          -- accepted on or after 1 January of `refYear` counts only from the next year.
          let strictlyAfterRefJan1 : Bool :=
            match r.acceptance with
            | .acceptedOn ad => refJan1 ≤ ad
            | _ =>
                match r.worksStartDay with
                | some sd => refJan1 ≤ sd
                | none => false
          if strictlyAfterRefJan1 then
            let candYear : Nat :=
              match r.acceptance with
              | .acceptedOn accDay => (Core.dayToYmd accDay).1.toNat
              | _ => refYear
            match r.hasLoadBearingStructureWorks, r.structuralAction, r.acceptance,
                  r.valueAtStartLei, r.valueAtCompletionLei with
            | some true, action, .acceptedOn accDay, some vStart, some vComp =>
                if action == .unknown || vStart == 0 then
                  -- Unknown statutory action or zero starting value cannot certify qualification
                  foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext (max maxUnresolvedNext candYear) qualCount missing zeroStartDispute rest
                else if 2 * vComp ≥ 3 * vStart then
                  let accYear : Nat := (Core.dayToYmd accDay).1.toNat
                  foldRenovationsArt457 refYear origYear (idx + 1) effRef (max estNext accYear) maxUnresolvedNext qualCount missing zeroStartDispute rest
                else
                  foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount missing zeroStartDispute rest
            | _, _, _, _, _ =>
                -- Unresolved post-Jan-1 renovation leaves FY 2027 undetermined only if it can exceed estNext
                foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext (max maxUnresolvedNext candYear) qualCount missing zeroStartDispute rest
          else
            match r.hasLoadBearingStructureWorks, r.structuralAction, r.acceptance with
            | none, _, _ =>
                foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount
                  (missing ++ [FactKey.inputFact "renovations_has_load_bearing_structure_works" [idx]]) zeroStartDispute rest
            | some true, .unknown, .unknown =>
                foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount
                  (missing ++ [FactKey.inputFact "renovations_structural_action" [idx], FactKey.inputFact "renovations_acceptance" [idx]]) zeroStartDispute rest
            | some true, .unknown, _ =>
                foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount
                  (missing ++ [FactKey.inputFact "renovations_structural_action" [idx]]) zeroStartDispute rest
            | some true, _, .unknown =>
                foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount
                  (missing ++ [FactKey.inputFact "renovations_acceptance" [idx]]) zeroStartDispute rest
            | some true, _, .acceptedOn accDay =>
                match r.valueAtStartLei, r.valueAtCompletionLei with
                | none, none =>
                    foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount
                      (missing ++ [FactKey.inputFact "renovations_value_at_start_lei" [idx], FactKey.inputFact "renovations_value_at_completion_lei" [idx]]) zeroStartDispute rest
                | none, some _ =>
                    foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount
                      (missing ++ [FactKey.inputFact "renovations_value_at_start_lei" [idx]]) zeroStartDispute rest
                | some _, none =>
                    foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount
                      (missing ++ [FactKey.inputFact "renovations_value_at_completion_lei" [idx]]) zeroStartDispute rest
                | some vStart, some vComp =>
                    if vStart == 0 then
                      foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount missing true rest
                    else if 2 * vComp ≥ 3 * vStart then
                      let accYear : Nat := (Core.dayToYmd accDay).1.toNat
                      foldRenovationsArt457 refYear origYear (idx + 1) (max effRef accYear)
                        (max estNext accYear) maxUnresolvedNext (qualCount + 1) missing zeroStartDispute rest
                    else
                      foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount missing zeroStartDispute rest
            | _, _, _ =>
                foldRenovationsArt457 refYear origYear (idx + 1) effRef estNext maxUnresolvedNext qualCount missing zeroStartDispute rest

/-- Evaluate building age and the `Art. 457(6^1)-(6^2)` reduction of fiscal year `refYear`:
    - Every year from `firstCoveredTaxYear` (`OUG 9/2026 Art. VII pct. 3` brackets: 15% for 50-100 years
      inclusive, 25% for over 100 years on 1 January of the reference fiscal year; the wording stays in the
      version of 11 December 2026, the last stored for `Art. 457`).
    - Guards `originalCompletionYear ≥ refYear` (same-year completed buildings ordinarily start owing
      from 1 January of the following year under `Art. 461(2)`, matching `LocalProperty.lean`).
    - Resolves decisive non-qualification (non-structural, not accepted, or `< 50%` known value increase)
      before requesting additional evidence, and isolates post-Jan-1 2026 renovations so missing facts
      only leave `nextYearEffectiveCompletionYear = none` without blocking FY 2026.
    - Counts a renovation accepted by 31 December before `refYear` (`HG 1/2016 Titlul IX pct. 13`: "conform
      situației existente la data de 31 decembrie a anului anterior"); one accepted on 1 January counts from
      the next year. -/
def evalArt457EffectiveAge
    (refYear : Nat)
    (originalCompletionYear : Nat)
    (renovations : List Art457RenovationRecord) : Verdict Art457EffectiveAgeResult :=
  if refYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then
    .blocked (.beforeCoverage RoFiscal.Articles.TitleIX_X.firstCoveredDay)
  else if originalCompletionYear == 0 || originalCompletionYear > refYear then
    .blocked (.conflict 45761 45761)
  else if originalCompletionYear == refYear then
    .blocked (.conflict 457 461)
  else
    Core.Verdict.bind (foldRenovationsArt457 refYear originalCompletionYear 0 originalCompletionYear originalCompletionYear 0 0 [] false renovations)
      fun (effRef, effNextOpt, qualCount) =>
        let age := refYear - effRef
        let red : Rat :=
          if age > 100 then 25 / 100
          else if age ≥ 50 then 15 / 100
          else 0
        .value ⟨
          refYear,
          ymd (refYear : Int) 1 1,
          originalCompletionYear,
          effRef,
          effNextOpt,
          age,
          red,
          1 - red,
          qualCount
        ⟩

/-!
## 5. Council Rate Authority & `Art. 457(1^1)` Omitted-Year Open Question
##    (`Art. 457(1)`, `Art. 457(1^1)`, `HG 1/2016 Titlul IX pct. 28`, `Legea 239/2025`, `OUG 52/2026`)
-/

/-- Bucharest administrative sector (`1..6`). -/
inductive Art457BucharestSector where
  | sector1 | sector2 | sector3 | sector4 | sector5 | sector6
deriving DecidableEq, Repr

/-- Territorial location of the building for `Art. 457(1)` rate-setting competence. -/
inductive Art457BuildingTerritory where
  | commune
  | town
  | municipality
  | bucharestSector (sector : Art457BucharestSector)
deriving DecidableEq, Repr

/-- Deliberative body that enacted the local residential building tax rate. -/
inductive Art457EnactingAuthority where
  | localCouncil
  | bucharestGeneralCouncil
  | bucharestSectorCouncil
  | otherInvalidAuthority
deriving DecidableEq, Repr

/-- Competent rate-setting authority under `Art. 457(1)` and `HG 1/2016 Titlul IX pct. 28`. -/
inductive Art457RateCompetence where
  | localCouncilHcl
  | bucharestGeneralCouncilHcgmb
deriving DecidableEq, Repr

/-- How to handle the verbatim drafting omission in pinned 10 Dec 2026 `Art. 457(1^1)`
    ("Cota impozitului pe cladiri stabilita potrivit alin. (1) pentru anul, nu poate fi mai mica
    decat cota stabilita pentru anul 2025", introduced by `Legea 239/2025` Art. XII pct. 27, where
    the target year after "pentru anul" is omitted):
    - `surfaceOmissionBothReadings` (default): passes cleanly when `rate ≥ prior2025Rate`, and when
      `rate < prior2025Rate` explicitly surfaces BOTH the contextual 2026 floor reading (aligned with
      operative `Art. 458(2)` and deferred `Law 239/2025 Art. XII pct. 33` for `Art. 460(10)`, whereas
      operative `Art. 460(10)` governs rate authority; `OUG 52/2026` Art. I pct. 4 & XV took effect
      11 Dec 2026 after the 10 Dec pin) and the literal textual omission of the bound year under `CPF Art. 13`.
    - `apply2025FloorTo2026`: enforces the contextual FY 2026 floor strictly and blocks rates below
      the 2025 rate with `.conflict 45711 2025`. -/
inductive Art457FloorPolicy where
  | surfaceOmissionBothReadings
  | apply2025FloorTo2026
deriving DecidableEq, Repr

/-- Outcome of checking `Art. 457(1^1)` against the supplied 2025 rate. -/
inductive Art457RateFloorStatus where
  | compliantUnderBothReadings
  | ambiguousBelow2025RateDueToOmittedYear
      (contextual2026FloorCompliant : Bool)
      (literalSentenceOmitsTargetYear : Bool)
deriving DecidableEq, Repr

/-- Explicit validity state of the local council / CGMB resolution adopting the residential rate.
    Note: `councilDecisionAdopted` represents a caller-supplied effective annual decision and does
    not verify the `2025-12-31` adoption deadline in `Art. 489^2(1)` or infer automatic nullity of a late act. -/
inductive Art457ResolutionValidity where
  | validlyAdoptedByCompetentAuthority
  | invalidEnactingAuthority
  | councilDecisionNotAdopted
  | invalidAuthorityAndNotAdopted
  | missingAuthorityOrAdoptionEvidence
deriving DecidableEq, Repr

/-- Certified FY 2026 `Art. 457(1)-(1^1)` rate authority and floor assessment result.
    `effectiveAdoptedRate` is populated ONLY when `resolutionValidity == .validlyAdoptedByCompetentAuthority`. -/
structure Art457RateAuthorityResult where
  refYear : Nat
  competentAuthority : Art457RateCompetence
  enactingAuthorityValid : Option Bool
  councilDecisionAdopted : Option Bool
  resolutionValidity : Art457ResolutionValidity
  rateInStatutoryBand : Option Bool
  suppliedRate : Option Rat
  effectiveAdoptedRate : Option Rat
  prior2025Rate : Option Rat
  rateFloorStatus : Option Art457RateFloorStatus
deriving DecidableEq, Repr

private def classifyResolutionValidity (authOk : Option Bool) (adopted : Option Bool) :
    Art457ResolutionValidity :=
  match authOk, adopted with
  | some false, some false => .invalidAuthorityAndNotAdopted
  | some false, _ => .invalidEnactingAuthority
  | _, some false => .councilDecisionNotAdopted
  | some true, some true => .validlyAdoptedByCompetentAuthority
  | _, _ => .missingAuthorityOrAdoptionEvidence

/-- Evaluate `Art. 457(1)`, `Art. 457(1^1)` and `HG 1/2016 Titlul IX pct. 28` for fiscal year `refYear`:
    - Every year from `TitleIX_Rem.storedTextFirstYear`. `Art. 457(1)` keeps its wording since before 2025
      ("Cota impozitului pe clădiri se stabilește prin hotărâre a consiliului local"), and `Art. 457(1^1)` only
      starts on 1 January 2026 (`Legea nr. 239/2025 art. XII pct. 27`), so 2025 has no floor and needs no
      prior rate. For 2026 the floor sentence omits its target year. From the
      wording of 11 December 2026 (`OUG nr. 52/2026 art. I`) the floor is the rate of
      `buildingRateFloorYear` for every fiscal year, so `prior2025RateOpt` then holds that year's rate and a
      lower rate is `.conflict 45711 floorYear`.
    - Identifies local council vs CGMB competence and distinguishes invalid issuer, unadopted decision,
      missing adoption evidence, and validly adopted rates (`effectiveAdoptedRate` is `none` unless
      both competent issuer and supplied effective annual decision hold).
    - Resolves decisive authority/adoption invalidity before a floor conflict or a missing prior rate.
    - Validates `0.08% ≤ rate ≤ 0.20%` and checks the `Art. 457(1^1)` 2025 minimum-rate comparison,
      honestly surfacing the omitted target year whenever `adoptedRate < prior2025Rate` under
      `surfaceOmissionBothReadings`. -/
private def evalArt457RateAuthorityWithKeys
    (adoptedKey priorKey : FactKey)
    (refYear : Nat)
    (territory : Art457BuildingTerritory)
    (enactingAuthority : Option Art457EnactingAuthority)
    (councilDecisionAdopted : Option Bool)
    (adoptedRateOpt : Option Rat)
    (prior2025RateOpt : Option Rat)
    (floorPolicy : Art457FloorPolicy := .surfaceOmissionBothReadings) :
    Verdict Art457RateAuthorityResult :=
  if refYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else
    let floorApplies : Bool := RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear ≤ refYear
    let belowStatedFloor : Bool :=
      refYear != 2026 && floorApplies && (match adoptedRateOpt, prior2025RateOpt with -- statutory-date: Legea nr. 239/2025 Art. XII pct. 27 (Art. 457(1^1))
        | some r, some old => r < old
        | _, _ => false)
    let competent : Art457RateCompetence :=
      match territory with
      | .commune | .town | .municipality => .localCouncilHcl
      | .bucharestSector _ => .bucharestGeneralCouncilHcgmb
    let authOk : Option Bool :=
      match enactingAuthority with
      | none => none
      | some .localCouncil => some (competent == .localCouncilHcl)
      | some .bucharestGeneralCouncil => some (competent == .bucharestGeneralCouncilHcgmb)
      | some .bucharestSectorCouncil | some .otherInvalidAuthority => some false
    let resValidity := classifyResolutionValidity authOk councilDecisionAdopted
    let badCur : Bool :=
      match adoptedRateOpt with
      | some r => r < RoFiscal.Articles.TitleIX_X.rateResMin || RoFiscal.Articles.TitleIX_X.rateResMax < r
      | none => false
    let badOld : Bool :=
      match prior2025RateOpt with
      | some old => old < RoFiscal.Articles.TitleIX_X.rateResMin || RoFiscal.Articles.TitleIX_X.rateResMax < old
      | none => false
    if badCur then
      .blocked (.conflict 4571 4571)
    else if badOld then
      .blocked (.conflict 45711 45711)
    else
      match resValidity with
      | .invalidEnactingAuthority | .councilDecisionNotAdopted | .invalidAuthorityAndNotAdopted =>
          -- Decisive invalidity: retain competent body, report invalidity without calling any rate validated
          let floorOpt : Option Art457RateFloorStatus :=
            match adoptedRateOpt, prior2025RateOpt with
            | some r, some old =>
                if !floorApplies then none
                else if old ≤ r then some .compliantUnderBothReadings
                else if refYear == 2026 then some (.ambiguousBelow2025RateDueToOmittedYear false true) -- statutory-date: Legea nr. 239/2025 Art. XII pct. 27 (Art. 457(1^1))
                else none
            | _, _ => none
          .value ⟨refYear, competent, authOk, councilDecisionAdopted, resValidity,
            adoptedRateOpt.map (fun _ => true), adoptedRateOpt, none, prior2025RateOpt, floorOpt⟩
      | .validlyAdoptedByCompetentAuthority | .missingAuthorityOrAdoptionEvidence =>
          if belowStatedFloor then
            Core.Verdict.bind (buildingRateFloorYear.eval (ymd refYear 1 1)) fun floorYear =>
              .blocked (.conflict 45711 floorYear)
          else
          match adoptedRateOpt with
          | none => .blocked (.missing [adoptedKey])
          | some r =>
              if !floorApplies then
                .value ⟨refYear, competent, authOk, councilDecisionAdopted, resValidity, some true, some r,
                  if resValidity == .validlyAdoptedByCompetentAuthority then some r else none, none, none⟩
              else
              match prior2025RateOpt with
              | none => .blocked (.missing [priorKey])
              | some old =>
                  let effRate : Option Rat :=
                    if resValidity == .validlyAdoptedByCompetentAuthority then some r else none
                  if old ≤ r then
                    .value ⟨refYear, competent, authOk, councilDecisionAdopted, resValidity,
                      some true, some r, effRate, some old, some .compliantUnderBothReadings⟩
                  else
                    match floorPolicy with
                    | .surfaceOmissionBothReadings =>
                        .value ⟨refYear, competent, authOk, councilDecisionAdopted, resValidity,
                          some true, some r, effRate, some old,
                          some (.ambiguousBelow2025RateDueToOmittedYear false true)⟩
                    | .apply2025FloorTo2026 =>
                        .blocked (.conflict 45711 2025)

def evalArt457RateAuthority
    (refYear : Nat)
    (territory : Art457BuildingTerritory)
    (enactingAuthority : Option Art457EnactingAuthority)
    (councilDecisionAdopted : Option Bool)
    (adoptedRateOpt : Option Rat)
    (prior2025RateOpt : Option Rat)
    (floorPolicy : Art457FloorPolicy := .surfaceOmissionBothReadings) :
    Verdict Art457RateAuthorityResult :=
  evalArt457RateAuthorityWithKeys
    (FactKey.inputFact "adopted_rate_opt_pct" [])
    (FactKey.inputFact "prior2025_rate_opt_pct" [])
    refYear territory enactingAuthority councilDecisionAdopted adoptedRateOpt prior2025RateOpt floorPolicy

/-!
## 6. Cumulative Utilities (`HG pct. 29 & pct. 31`) & Full End-to-End FY 2026 Residential Building Tax
##    (`Art. 457(1)-(6^2)`, `Art. 456`, `Art. 489`, `HG 1/2016 Titlul IX pct. 11(n), 28-36`)
-/

/-- Building owner legal capacity for scoping `Art. 457` (natural persons only). -/
inductive Art457OwnerKind where
  | naturalPerson
  | legalPerson
  | unknown
deriving DecidableEq, Repr

/-- Building use classification for scoping `Art. 457` (residential and annex buildings only). -/
inductive Art457BuildingUse where
  | residential
  | annex
  | nonResidential
  | mixedUse
  | unknown
deriving DecidableEq, Repr

/-- Building structural fabric input: either direct `Art. 457(2)` type (`A`-`D`, checked against
    residential vs annex use) or frame/mixed exterior walls resolved via `Art. 457(2)-(3)` and `HG pct. 32`. -/
inductive Art457FabricFacts where
  | directFabric (fabric : RoFiscal.Articles.TitleIX_X.BuildingFabric)
  | mixedExteriorWalls
      (hasReinforcedConcreteFrame : Bool)
      (evidenceSource : Art457WallEvidenceSource)
      (wallMaterials : List Art457WallMaterialEntry)
deriving DecidableEq, Repr

/-- Cumulative four-utility status as of 1 January of the reference fiscal year per
    `Art. 457(2)` and `HG 1/2016 Titlul IX pct. 29 & pct. 31` (mid-year utility additions or removals
    take effect starting the next fiscal year). -/
structure Art457UtilitiesStatus where
  hasWater : Option Bool
  hasSeweragePublicNetwork : Option Bool
  hasElectricity : Option Bool
  hasCentralHeating : Option Bool
  utilityChangedDuringRefYear : Bool := false
deriving DecidableEq, Repr

private def evalCumulativeUtilities457 (u : Art457UtilitiesStatus) : Verdict Bool :=
  if u.hasWater == some false || u.hasSeweragePublicNetwork == some false ||
     u.hasElectricity == some false || u.hasCentralHeating == some false then
    .value false
  else
    match u.hasWater, u.hasSeweragePublicNetwork, u.hasElectricity, u.hasCentralHeating with
    | some true, some true, some true, some true => .value true
    | _, _, _, _ =>
        let mf :=
          (if u.hasWater.isNone then [FactKey.inputFact "utilities_has_water" []] else []) ++
          (if u.hasSeweragePublicNetwork.isNone then [FactKey.inputFact "utilities_has_sewerage_public_network" []] else []) ++
          (if u.hasElectricity.isNone then [FactKey.inputFact "utilities_has_electricity" []] else []) ++
          (if u.hasCentralHeating.isNone then [FactKey.inputFact "utilities_has_central_heating" []] else [])
        .blocked (.missing mf)

private def evalFabricForUse (use : Art457BuildingUse) (fi : Art457FabricFacts) :
    Verdict RoFiscal.Articles.TitleIX_X.BuildingFabric :=
  match use, fi with
  | .residential, .directFabric f =>
      match f with
      | .typeA | .typeB => .value f
      | .typeC | .typeD => .blocked (.conflict 4572 4572)
  | .annex, .directFabric f =>
      match f with
      | .typeC | .typeD => .value f
      | .typeA | .typeB => .blocked (.conflict 4572 4572)
  | .residential, .mixedExteriorWalls hasFrame src mats =>
      Core.Verdict.bind
        (evalArt457PredominantBuildingFabricWithKeys
          (FactKey.inputFact "fabric_input_mixed_exterior_walls_evidence_source" [])
          (FactKey.inputFact "fabric_input_mixed_exterior_walls_wall_materials" [])
          .mainResidentialBuilding hasFrame src mats) fun res =>
        .value res.buildingFabric
  | .annex, .mixedExteriorWalls hasFrame src mats =>
      Core.Verdict.bind
        (evalArt457PredominantBuildingFabricWithKeys
          (FactKey.inputFact "fabric_input_mixed_exterior_walls_evidence_source" [])
          (FactKey.inputFact "fabric_input_mixed_exterior_walls_wall_materials" [])
          .annexBuilding hasFrame src mats) fun res =>
        .value res.buildingFabric
  | _, _ => .blocked (.conflict 4572 4572)

/-- `HG 1/2016 Titlul IX pct. 8(2)` & `pct. 33`: locality rank must be consistent with the
    administrative territory (`rank0` is reserved exclusively to Bucharest; communes use `rankIV`/`rankV`;
    towns use `rankIII` or `rankV` for belonging villages; municipalities use `rankI`/`rankII`/`rankV`). -/
private def territoryRankConsistent (t : Art457BuildingTerritory) (r : RoFiscal.Articles.TitleIX_X.LocalityRank) : Bool :=
  match t, r with
  | .bucharestSector _, .rank0 => true
  | .municipality, .rankI | .municipality, .rankII | .municipality, .rankV => true
  | .town, .rankIII | .town, .rankV => true
  | .commune, .rankIV | .commune, .rankV => true
  | _, _ => false

/-- `Art. 453(c),(f)` & `Art. 456(2^4)-(2^6), (3)`:
    - Agricultural greenhouse/silo relief (`Art. 456(3)`) cannot apply to a residential dwelling
      (permitted for qualifying agricultural annexes such as grain cribs/silos in `Art. 453(c)` for FY 2026).
    - Domicile-only reductions (`Art. 456(2^4)-(2^6)`) cannot apply to a standalone annex outside the dwelling. -/
private def reliefCompatibleWithUse (use : Art457BuildingUse) (rel : RoFiscal.Articles.TitleIX_X.BuildingRelief456) : Bool :=
  match use, rel with
  | .residential, .greenhouseSilo _ => false
  | .annex, .apuseniOrDanubeDeltaDomicile
  | .annex, .domicileSevereDisability
  | .annex, .domicileAccentuatedDisability => false
  | _, _ => true

/-- Final annual tax outcome, preserving explicit ambiguity when `adoptedRate < prior2025Rate`
    under the default `surfaceOmissionBothReadings` policy for `Art. 457(1^1)`. -/
inductive Art457TaxStatus where
  | determinate (annualTaxLei : Int)
  | ambiguousRateFloorArt457_1_1
      (taxUnderSuppliedRateLei : Int)
      (minimumTaxAt2025RateFloorLei : Int)
deriving DecidableEq, Repr

/-- Complete certified FY 2026 `Art. 457(1)-(6^2)` residential or annex building tax assessment. -/
structure Art457ResidentialTaxResult where
  refYear : Nat
  resolvedFabric : RoFiscal.Articles.TitleIX_X.BuildingFabric
  allFourUtilitiesPresent : Bool
  unitValueLeiPerSqm : Rat
  areaMethod : Art457AreaMethod
  ordinaryGrossSqm : Rat
  rowEDwellingGrossSqm : Rat
  rowFOtherGrossSqm : Rat
  excludedGrossSqm : Rat
  zoneRankCoefficient : Rat
  effectiveCompletionYearForRefYear : Nat
  nextYearEffectiveCompletionYear : Option Nat
  ageTaxableMultiplier : Rat
  ordinaryTaxableValueLei : Rat
  rowETaxableValueLei : Rat
  rowFTaxableValueLei : Rat
  totalTaxableValueLei : Rat
  reliefMultiplier : Rat
  competentAuthority : Art457RateCompetence
  appliedRate : Option Rat
  rateFloorStatus : Option Art457RateFloorStatus
  preSurchargeTaxLei : Rat
  outcome : Art457TaxStatus
deriving DecidableEq, Repr

/-- Full end-to-end natural-person residential or annex building tax assessment under
    `Art. 457(1)-(6^2)`, `Art. 456`, `Art. 489`, and `HG 1/2016 Titlul IX pct. 8, 11(n), 28-36`:
    - Every year from `firstCoveredTaxYear` whose table values are those of the Code (`evalCodeAmountsYear`):
      `OUG nr. 52/2026 art. II alin. (1)` keeps the 2026 table for 2027 ("nu se indexează"), and the
      supplementary rate of the council (`evalCouncilSupplement`, `art. II alin. (2)`) applies to the Art. 457 tax
      before the `Art. 489` majorations.
    - Enforces natural-person ownership, residential/annex use, `HG pct. 8(2)`/`pct. 33`
      territory-rank consistency, and `Art. 453(c),(f)`/`Art. 456(2^4)-(3)` relief-use compatibility.
    - Resolves building fabric directly or via independent reinforced concrete frame / `Art. 457(3)`
      predominant wall material (`HG pct. 32`).
    - Evaluates the 4 cumulative utilities as of Jan 1 (`HG pct. 29 & pct. 31`), short-circuiting to
      column 3 whenever any single utility is absent.
    - Computes gross floor area via `Art. 457(4)-(5)` & `HG pct. 34(2)`, enforcing same-address checks
      for rows E (75%) and F (50%).
    - Applies `Art. 457(6)` 24-cell zone/rank coefficient and `Art. 457(6^1)-(6^2)` effective age
      (guarding same-year original completion under `Art. 461(2)`, short-circuiting decisive `< 50%`
      renovations, and isolating unresolved post-Jan-1 renovations to FY 2027).
    - Short-circuits valid `0%` `Art. 456` exemptions without requiring council rates (from
      `exemptionDocumentsFirstYear` with their `documents`, `Art. 456(1^1)`); otherwise resolves
      decisive authority/adoption invalidity BEFORE requesting missing rate facts, then enforces
      `0.08%-0.20%` band and `Art. 457(1^1)` floor/open-question handling.
    - Applies `HG pct. 35` distinct section summing with `HG pct. 11 lit. n)(ii)-(iv)` 2-decimal
      intermediate truncation, `Art. 489` local surcharges, and single whole-leu half-up rounding. -/
def evalArt457ResidentialTax
    (refYear : Nat)
    (ownerKind : Art457OwnerKind)
    (buildingUse : Art457BuildingUse)
    (territory : Art457BuildingTerritory)
    (enactingAuthority : Option Art457EnactingAuthority)
    (councilDecisionAdopted : Option Bool)
    (adoptedRate : Option Rat)
    (prior2025Rate : Option Rat)
    (fabricInput : Art457FabricFacts)
    (utilities : Art457UtilitiesStatus)
    (areaInput : Art457AreaFacts)
    (zone : RoFiscal.Articles.TitleIX_X.LocalityZone)
    (rank : RoFiscal.Articles.TitleIX_X.LocalityRank)
    (originalCompletionYear : Nat)
    (renovations : List Art457RenovationRecord)
    (relief : RoFiscal.Articles.TitleIX_X.BuildingRelief456 := .none)
    (disabilityTiming : Option RoFiscal.Articles.TitleIX_X.DisabilityTiming := none)
    (art489AdditionalRate : Rat := 0)
    (art489NeglectedRate : Rat := 0)
    (floorPolicy : Art457FloorPolicy := .surfaceOmissionBothReadings)
    (councilSupplement : Option Rate := none)
    (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := {}) :
    Verdict Art457ResidentialTaxResult :=
  if refYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then
    .blocked (.beforeCoverage RoFiscal.Articles.TitleIX_X.firstCoveredDay)
  else Core.Verdict.bind (RoFiscal.Articles.TitleIX_X.evalCodeAmountsYear refYear) fun _ =>
  if art489AdditionalRate < 0 || 1 < art489AdditionalRate then
    .blocked (.conflict 4892 4892)
  else if art489NeglectedRate < 0 || 5 < art489NeglectedRate then
    .blocked (.conflict 4894 4895)
  else if !territoryRankConsistent territory rank then
    .blocked (.conflict 4576 4576)
  else
    match ownerKind with
    | .unknown => .blocked (.missing [FactKey.inputFact "owner_kind" []])
    | .legalPerson => .blocked (.outOfScope 460)
    | .naturalPerson =>
        match buildingUse with
        | .unknown => .blocked (.missing [FactKey.inputFact "building_use" []])
        | .nonResidential => .blocked (.outOfScope 458)
        | .mixedUse => .blocked (.outOfScope 459)
        | .residential | .annex =>
            if !reliefCompatibleWithUse buildingUse relief then
              .blocked (.conflict 456 4572)
            else
              Core.Verdict.bind (evalFabricForUse buildingUse fabricInput) fun fab =>
                Core.Verdict.bind (evalCumulativeUtilities457 utilities) fun allUtil =>
                  Core.Verdict.bind (evalArt457GrossFloorArea areaInput) fun areaRes =>
                    Core.Verdict.bind (evalArt457EffectiveAge refYear originalCompletionYear renovations) fun ageRes =>
                      let relMultV :=
                        match RoFiscal.Articles.TitleIX_X.evalBuildingReliefMult456 refYear relief disabilityTiming
                            documents with
                        | .blocked (.missing [.transitionalAct 45628]) =>
                            .blocked (.missing [FactKey.inputFact "disability_timing" []])
                        | .blocked (.disputed 45611) =>
                            .blocked (.missing (documents.missingFacts
                              (FactKey.inputFact "documents_filing" [])
                              (FactKey.inputFact "documents_issued_date" [])
                              (FactKey.inputFact "documents_lodged_date" [])))
                        | v => v
                      Core.Verdict.bind relMultV fun relMult =>
                        let uVal := RoFiscal.Articles.TitleIX_X.unitValue457 fab allUtil
                        let zc := RoFiscal.Articles.TitleIX_X.zoneCoeff457 zone rank
                        let ordVal := areaRes.ordinaryGrossSqm * uVal * zc * ageRes.ageTaxableMultiplier
                        let rowEVal := areaRes.rowEDwellingGrossSqm * uVal * (3 / 4) * zc * ageRes.ageTaxableMultiplier
                        let rowFVal := areaRes.rowFOtherGrossSqm * uVal * (1 / 2) * zc * ageRes.ageTaxableMultiplier
                        let totVal := ordVal + rowEVal + rowFVal
                        let competent : Art457RateCompetence :=
                          match territory with
                          | .commune | .town | .municipality => .localCouncilHcl
                          | .bucharestSector _ => .bucharestGeneralCouncilHcgmb
                        if relMult == 0 then
                          .value ⟨
                            refYear, fab, allUtil, uVal, areaRes.methodApplied,
                            areaRes.ordinaryGrossSqm, areaRes.rowEDwellingGrossSqm,
                            areaRes.rowFOtherGrossSqm, areaRes.excludedGrossSqm,
                            zc, ageRes.effectiveCompletionYearForRefYear,
                            ageRes.nextYearEffectiveCompletionYear, ageRes.ageTaxableMultiplier,
                            ordVal, rowEVal, rowFVal, totVal, 0, competent, none, none, 0,
                            .determinate 0
                          ⟩
                        else
                          -- Check decisive authority/adoption invalidity BEFORE requesting missing rates
                          let authOk : Option Bool :=
                            match enactingAuthority with
                            | none => none
                            | some .localCouncil => some (competent == .localCouncilHcl)
                            | some .bucharestGeneralCouncil => some (competent == .bucharestGeneralCouncilHcgmb)
                            | some .bucharestSectorCouncil | some .otherInvalidAuthority => some false
                          match authOk, councilDecisionAdopted with
                          | some false, _ | _, some false => .blocked (.conflict 4571 4571)
                          | none, _ | _, none =>
                              let mf :=
                                (if enactingAuthority.isNone then [FactKey.inputFact "enacting_authority" []] else []) ++
                                (if councilDecisionAdopted.isNone then [FactKey.inputFact "council_decision_adopted" []] else [])
                              .blocked (.missing mf)
                          | some true, some true =>
                              Core.Verdict.bind
                                (evalArt457RateAuthorityWithKeys
                                  (FactKey.inputFact "adopted_rate_pct" [])
                                  (FactKey.inputFact "prior2025_rate_pct" [])
                                  refYear territory enactingAuthority
                                  councilDecisionAdopted adoptedRate prior2025Rate floorPolicy) fun rateRes =>
                                match rateRes.effectiveAdoptedRate, rateRes.prior2025Rate, rateRes.rateFloorStatus with
                                | some r, some old, some floorSt =>
                                  Core.Verdict.bind (RoFiscal.Articles.TitleIX_X.evalCouncilSupplement refYear councilSupplement) fun supplement =>
                                    let calcTax (rate : Rat) : Rat × Int :=
                                      let ordTax := trunc2Lei (ordVal * rate * relMult)
                                      let rowETax := trunc2Lei (rowEVal * rate * relMult)
                                      let rowFTax := trunc2Lei (rowFVal * rate * relMult)
                                      let pre := ordTax + rowETax + rowFTax
                                      let post := RoFiscal.Articles.TitleIX_X.applyCouncilSupplement pre supplement *
                                        (1 + art489AdditionalRate) * (1 + art489NeglectedRate)
                                      (pre, RoFiscal.Articles.TitleIX_X.roundHalfUpLei post)
                                    let (pre489, taxLei) := calcTax r
                                    let out : Art457TaxStatus :=
                                      match floorSt with
                                      | .compliantUnderBothReadings => .determinate taxLei
                                      | .ambiguousBelow2025RateDueToOmittedYear _ _ =>
                                          let (_, floorTaxLei) := calcTax old
                                          .ambiguousRateFloorArt457_1_1 taxLei floorTaxLei
                                    .value ⟨
                                      refYear, fab, allUtil, uVal, areaRes.methodApplied,
                                      areaRes.ordinaryGrossSqm, areaRes.rowEDwellingGrossSqm,
                                      areaRes.rowFOtherGrossSqm, areaRes.excludedGrossSqm,
                                      zc, ageRes.effectiveCompletionYearForRefYear,
                                      ageRes.nextYearEffectiveCompletionYear, ageRes.ageTaxableMultiplier,
                                      ordVal, rowEVal, rowFVal, totVal, relMult, competent,
                                      some r, some floorSt, pre489, out
                                    ⟩
                                | _, _, _ => .blocked (.disputed 45701)

/-!
## 7. Kernel-Verified Theorems & Counterexample Proofs (`by decide +kernel`)
-/

/-- Art. 457(2)-(3) & HG pct. 32: independent reinforced concrete frame rule (simple-frame, frameT,
    frameAnnex), distinct material identity via `materialId` (twoTT, twoUT), duplicate aggregation,
    same-class ties, cross-class ties, and permit-project precedence over self-declaration. -/
theorem art457_3_predominant_material_verified :
    -- Reinforced concrete frame classifies main residential as Type A and annex as Type C regardless of wood walls,
    -- while predominantClass reports the exterior-wall class independently (untreatedNatural for wood, none for empty or cross-class tie!)
    (match evalArt457PredominantBuildingFabric .mainResidentialBuilding true .permitDesignProject
      [⟨.wood, 100⟩] with
     | .value r =>
         r.buildingFabric == .typeA && r.classifiedByReinforcedConcreteFrame &&
         r.predominantClass == some .untreatedNatural && r.unitValueWithAllUtilitiesLei == 2677
     | _ => false) = true ∧
    (match evalArt457PredominantBuildingFabric .mainResidentialBuilding true .permitDesignProject [] with
     | .value r =>
         r.buildingFabric == .typeA && r.classifiedByReinforcedConcreteFrame && r.predominantClass == none
     | _ => false) = true ∧
    (match evalArt457PredominantBuildingFabric .mainResidentialBuilding true .permitDesignProject
      [⟨.burntBrick, 50⟩, ⟨.wood, 50⟩] with
     | .value r =>
         r.buildingFabric == .typeA && r.classifiedByReinforcedConcreteFrame && r.predominantClass == none
     | _ => false) = true ∧
    (match evalArt457PredominantBuildingFabric .annexBuilding true .permitDesignProject
      [⟨.wood, 45⟩, ⟨.burntBrick, 35⟩] with
     | .value r =>
         r.buildingFabric == .typeC && r.classifiedByReinforcedConcreteFrame &&
         r.predominantClass == some .untreatedNatural && r.unitValueWithAllUtilitiesLei == 535
     | _ => false) = true ∧
    -- Distinct open-ended materials (twoTT & twoUT) are NOT merged
    (match evalArt457PredominantBuildingFabric .mainResidentialBuilding false .permitDesignProject
      [⟨.wood, 40⟩, ⟨.otherTreatedMaterial 1, 35⟩, ⟨.otherTreatedMaterial 2, 25⟩] with
     | .value r => r.buildingFabric == .typeB && r.unitValueWithAllUtilitiesLei == 803
     | _ => false) = true ∧
    (match evalArt457PredominantBuildingFabric .mainResidentialBuilding false .permitDesignProject
      [⟨.burntBrick, 40⟩, ⟨.otherUntreatedMaterial 1, 35⟩, ⟨.otherUntreatedMaterial 2, 25⟩] with
     | .value r => r.buildingFabric == .typeA && r.unitValueWithAllUtilitiesLei == 2677
     | _ => false) = true ∧
    -- Identical named materials aggregate (30 + 25 = 55 > 45 wood -> typeA)
    (match evalArt457PredominantBuildingFabric .mainResidentialBuilding false .permitDesignProject
      [⟨.burntBrick, 30⟩, ⟨.burntBrick, 25⟩, ⟨.wood, 45⟩] with
     | .value r => r.buildingFabric == .typeA && r.unitValueWithAllUtilitiesLei == 2677
     | _ => false) = true ∧
    evalArt457PredominantBuildingFabric .mainResidentialBuilding false .permitDesignProject
      [⟨.burntBrick, 50⟩, ⟨.wood, 50⟩] = .blocked (.disputed 4573) ∧
    (match evalArt457PredominantBuildingFabric .annexBuilding false .selfDeclarationNoProject
      [⟨.burntBrick, 40⟩, ⟨.otherTreatedMaterial 1, 40⟩, ⟨.wood, 20⟩] with
     | .value r => r.buildingFabric == .typeC && r.unitValueWithAllUtilitiesLei == 535
     | _ => false) = true ∧
    evalArt457PredominantBuildingFabric .mainResidentialBuilding false .selfDeclarationDespiteProject
      [⟨.wood, 100⟩] = .blocked (.conflict 4573 4573) := by
  decide +kernel

/-- Art. 457(4)-(5) & HG pct. 34(2): section summation with balcony/loggia/basement/mansard/habitable-loft
    inclusions, uninhabited-loft/uncovered-stairs/uncovered-terrace exclusions, same-address gate for E/F,
    and strict guard blocking 1.4 conversion when gross area is documented or exterior can be measured. -/
theorem art457_4_5_area_and_hg34_verified :
    (match evalArt457GrossFloorArea (.measuredSectionsArt457_4 [
      ⟨.storeySection, 80, none⟩,
      ⟨.balcony, 10, none⟩,
      ⟨.loggia, 5, none⟩,
      ⟨.loftUsedAsDwelling, 15, none⟩,
      ⟨.basementOrSemiBasementDwelling, 20, some true⟩,
      ⟨.mansardOther, 30, some true⟩,
      ⟨.uninhabitedLoft, 40, none⟩,
      ⟨.uncoveredStairs, 6, none⟩,
      ⟨.uncoveredTerrace, 25, none⟩
    ]) with
     | .value r =>
         r.ordinaryGrossSqm == 110 && r.rowEDwellingGrossSqm == 20 &&
         r.rowFOtherGrossSqm == 30 && r.excludedGrossSqm == 71 && r.totalTaxableGrossSqm == 160
     | _ => false) = true ∧
    evalArt457GrossFloorArea (.usableAreaFallbackArt457_5 70 0 0 none (some true) (some false)) =
      .blocked (.conflict 4575 4575) ∧
    evalArt457GrossFloorArea (.usableAreaFallbackArt457_5 70 0 0 none (some false) (some true)) =
      .blocked (.conflict 4575 4575) ∧
    evalArt457GrossFloorArea (.usableAreaFallbackArt457_5 70 0 0 none (some false) none) =
      .blocked (.missing [FactKey.inputFact "area_input_usable_area_fallback_art457_5_exterior_can_be_measured" []]) ∧
    (match evalArt457GrossFloorArea (.usableAreaFallbackArt457_5 70 0 0 none (some false) (some false)) with
     | .value r => r.ordinaryGrossSqm == 98 && r.conversionFactorApplied == 14 / 10
     | _ => false) = true ∧
    evalArt457GrossFloorArea (.measuredSectionsArt457_4 [⟨.basementOrSemiBasementDwelling, 20, none⟩]) =
      .blocked (.missing [FactKey.inputFact "area_input_measured_sections_art457_4_sections_held_at_same_address" [0]]) := by
  decide +kernel

/-- Art. 457(6^1)-(6^2): age boundaries (49 / 50 / 100 / 101), non-structural renovation ignored,
    post-Jan-1 2026 renovation deferred to FY 2027, and pre-Jan-1 qualifying major renovation applied. -/
theorem art457_6_1_and_6_2_age_and_renovation_verified :
    (match evalArt457EffectiveAge 2026 1977 [] with | .value r => r.ageTaxableMultiplier == 1 | _ => false) = true ∧
    (match evalArt457EffectiveAge 2026 1976 [] with | .value r => r.ageTaxableMultiplier == 85 / 100 | _ => false) = true ∧
    (match evalArt457EffectiveAge 2026 1926 [] with | .value r => r.ageTaxableMultiplier == 85 / 100 | _ => false) = true ∧
    (match evalArt457EffectiveAge 2026 1925 [] with | .value r => r.ageTaxableMultiplier == 3 / 4 | _ => false) = true ∧
    (match evalArt457EffectiveAge 2026 1920 [
      { worksStartDay := some (ymd 2025 3 1),
        hasLoadBearingStructureWorks := some false,
        structuralAction := .nonStructuralOnly,
        otherFundamentalRequirementsWorks := true,
        acceptance := .acceptedOn (ymd 2025 11 1),
        valueAtStartLei := some 100000,
        valueAtCompletionLei := some 250000 },
      { worksStartDay := some (ymd 2025 9 1),
        hasLoadBearingStructureWorks := some true,
        structuralAction := .consolidation,
        otherFundamentalRequirementsWorks := false,
        acceptance := .acceptedOn (ymd 2026 6 15),
        valueAtStartLei := some 100000,
        valueAtCompletionLei := some 180000 }
    ] with
     | .value r =>
         r.effectiveCompletionYearForRefYear == 1920 &&
         r.nextYearEffectiveCompletionYear == some 2026 &&
         r.ageTaxableMultiplier == 3 / 4
     | _ => false) = true ∧
    -- ageT-belowunknown: 100k -> 120k decisively fails 50% threshold without blocking on unknown structural flag
    (match evalArt457EffectiveAge 2026 1925 [
      { hasLoadBearingStructureWorks := none,
        structuralAction := .unknown,
        acceptance := .acceptedOn (ymd 2025 6 1),
        valueAtStartLei := some 100000,
        valueAtCompletionLei := some 120000 }
    ] with
     | .value r => r.effectiveCompletionYearForRefYear == 1925 && r.ageTaxableMultiplier == 3 / 4
     | _ => false) = true ∧
    -- ageT-jan2unknown: Jan 2, 2026 acceptance with missing completion value leaves FY 2027 unresolved, not FY 2026
    (match evalArt457EffectiveAge 2026 1925 [
      { hasLoadBearingStructureWorks := some true,
        structuralAction := .consolidation,
        acceptance := .acceptedOn (ymd 2026 1 2),
        valueAtStartLei := some 100000,
        valueAtCompletionLei := none }
    ] with
     | .value r =>
         r.effectiveCompletionYearForRefYear == 1925 &&
         r.nextYearEffectiveCompletionYear == none &&
         r.ageTaxableMultiplier == 3 / 4
     | _ => false) = true ∧
    -- late-unknown-action: post-Jan-1 unknown statutory action keeps FY 2026 = 1925 and withholds FY 2027 projection
    (match evalArt457EffectiveAge 2026 1925 [
      { hasLoadBearingStructureWorks := some true,
        structuralAction := .unknown,
        acceptance := .acceptedOn (ymd 2026 1 2),
        valueAtStartLei := some 100000,
        valueAtCompletionLei := some 150000 }
    ] with
     | .value r =>
         r.effectiveCompletionYearForRefYear == 1925 &&
         r.nextYearEffectiveCompletionYear == none &&
         r.ageTaxableMultiplier == 3 / 4
     | _ => false) = true ∧
    -- ageX-combined-0/1: established 2026 renovation bounds unresolved 2026 candidate in BOTH orders!
    (let qJob : Art457RenovationRecord :=
      { worksStartDay := some (ymd 2026 1 10),
        hasLoadBearingStructureWorks := some true,
        structuralAction := .consolidation,
        acceptance := .acceptedOn (ymd 2026 3 3),
        valueAtStartLei := some 100000,
        valueAtCompletionLei := some 150000 }
     let uJob : Art457RenovationRecord :=
      { worksStartDay := some (ymd 2026 4 4),
        hasLoadBearingStructureWorks := some true,
        structuralAction := .consolidation,
        acceptance := .acceptedOn (ymd 2026 8 8),
        valueAtStartLei := some 150000,
        valueAtCompletionLei := none }
     match evalArt457EffectiveAge 2026 1925 [qJob, uJob], evalArt457EffectiveAge 2026 1925 [uJob, qJob] with
     | .value r1, .value r2 =>
         r1.effectiveCompletionYearForRefYear == 1925 && r1.nextYearEffectiveCompletionYear == some 2026 &&
         r2.effectiveCompletionYearForRefYear == 1925 && r2.nextYearEffectiveCompletionYear == some 2026
     | _, _ => false) = true ∧
    -- ra-False-localCouncil-None-None: rateInStatutoryBand is none when no rate supplied
    (match evalArt457RateAuthority 2026 .municipality (some .localCouncil) (some false) none none with
     | .value r =>
         r.resolutionValidity == .councilDecisionNotAdopted && r.rateInStatutoryBand == none
     | _ => false) = true ∧
    -- yearT2026: same-year original completion guarded under Art. 461(2)
    evalArt457EffectiveAge 2026 2026 [] = .blocked (.conflict 457 461) ∧
    -- HG 1/2016 Titlul IX pct. 13: a renovation accepted on 1 January 2027 counts from 2028
    (match evalArt457EffectiveAge 2027 1977 [
      { worksStartDay := some (ymd 2026 3 1),
        hasLoadBearingStructureWorks := some true,
        structuralAction := .consolidation,
        acceptance := .acceptedOn (ymd 2027 1 1),
        valueAtStartLei := some 100000,
        valueAtCompletionLei := some 150000 }
    ] with
     | .value r => r.ageTaxableMultiplier == 85 / 100 && r.nextYearEffectiveCompletionYear == some 2027
     | _ => false) = true ∧
    -- 2027: age on 1 January 2027, and the floor is the 2026 rate with no omitted year
    (match evalArt457EffectiveAge 2027 1977 [] with | .value r => r.ageTaxableMultiplier == 85 / 100 | _ => false) = true ∧
    evalArt457EffectiveAge 2025 1977 [] = .blocked (.beforeCoverage RoFiscal.Articles.TitleIX_X.firstCoveredDay) ∧
    (match evalArt457RateAuthority 2027 .municipality (some .localCouncil) (some true)
        (some (12 / 10000)) (some (12 / 10000)) with
     | .value r => r.refYear == 2027 && r.rateFloorStatus == some .compliantUnderBothReadings
     | _ => false) = true ∧
    evalArt457RateAuthority 2027 .municipality (some .localCouncil) (some true)
        (some (8 / 10000)) (some (12 / 10000)) = .blocked (.conflict 45711 2026) ∧
    -- 2027: a sector council has no competence in Bucharest, which answers before the floor
    (match evalArt457RateAuthority 2027 (.bucharestSector .sector1) (some .bucharestSectorCouncil) (some true)
        (some (8 / 10000)) (some (12 / 10000)) with
     | .value r => r.resolutionValidity == .invalidEnactingAuthority && r.effectiveAdoptedRate == none
     | _ => false) = true ∧
    -- 2025: Art. 457(1) sets the band and the authority, and no floor exists yet
    (match evalArt457RateAuthority 2025 .municipality (some .localCouncil) (some true) (some (8 / 10000)) none with
     | .value r => r.effectiveAdoptedRate == some (8 / 10000) && r.rateFloorStatus == none
     | _ => false) = true ∧
    evalArt457RateAuthority 2024 .municipality (some .localCouncil) (some true) (some (8 / 10000)) none =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Art. 457(1) & Art. 457(1^1) open question: CGMB vs Bucharest sector council competence,
    distinct validity for invalid/unadopted/missing-adoption resolutions, territory-rank & relief-use
    coherence, and end-to-end residential assessment with HG pct. 35 & pct. 11(n). -/
theorem art457_1_authority_open_question_and_tax_verified :
    (match evalArt457RateAuthority 2026 (.bucharestSector .sector1) (some .bucharestSectorCouncil)
        (some true) (some (10 / 10000)) (some (10 / 10000)) with
     | .value r =>
         r.competentAuthority == .bucharestGeneralCouncilHcgmb &&
         r.resolutionValidity == .invalidEnactingAuthority &&
         r.effectiveAdoptedRate == none
     | _ => false) = true ∧
    (match evalArt457RateAuthority 2026 .municipality (some .localCouncil) (some false)
        (some (10 / 10000)) (some (10 / 10000)) with
     | .value r =>
         r.resolutionValidity == .councilDecisionNotAdopted && r.effectiveAdoptedRate == none
     | _ => false) = true ∧
    (match evalArt457RateAuthority 2026 .municipality (some .localCouncil) none
        (some (10 / 10000)) (some (10 / 10000)) with
     | .value r =>
         r.resolutionValidity == .missingAuthorityOrAdoptionEvidence && r.effectiveAdoptedRate == none
     | _ => false) = true ∧
    (match evalArt457RateAuthority 2026 .municipality (some .localCouncil) (some true)
        (some (8 / 10000)) (some (12 / 10000)) .surfaceOmissionBothReadings with
     | .value r =>
         r.resolutionValidity == .validlyAdoptedByCompetentAuthority &&
         r.effectiveAdoptedRate == some (8 / 10000) &&
         r.rateFloorStatus == some (.ambiguousBelow2025RateDueToOmittedYear false true)
     | _ => false) = true ∧
    evalArt457RateAuthority 2026 .municipality (some .localCouncil) (some true)
        (some (8 / 10000)) (some (12 / 10000)) .apply2025FloorTo2026 = .blocked (.conflict 45711 2025) ∧
    -- buchV & commune0 rejected by HG pct. 8(2)/33 territory-rank check
    evalArt457ResidentialTax 2026 .naturalPerson .residential (.bucharestSector .sector1)
        (some .bucharestGeneralCouncil) (some true) (some (10 / 10000)) (some (10 / 10000))
        (.directFabric .typeA) ⟨some true, some true, some true, some true, false⟩
        (.documentedGrossArea 100 0 0 none none) .zoneB .rankV 2010 [] .none none 0 0
        .surfaceOmissionBothReadings = .blocked (.conflict 4576 4576) ∧
    evalArt457ResidentialTax 2026 .naturalPerson .residential .commune
        (some .localCouncil) (some true) (some (10 / 10000)) (some (10 / 10000))
        (.directFabric .typeA) ⟨some true, some true, some true, some true, false⟩
        (.documentedGrossArea 100 0 0 none none) .zoneB .rank0 2010 [] .none none 0 0
        .surfaceOmissionBothReadings = .blocked (.conflict 4576 4576) ∧
    -- relief-silo-norate & relief-annex rejected by Art. 453(c),(f) / 456(2^4),(3) check
    evalArt457ResidentialTax 2026 .naturalPerson .residential .commune
        (some .localCouncil) (some true) none none
        (.directFabric .typeA) ⟨some true, some true, some true, some true, false⟩
        (.documentedGrossArea 100 0 0 none none) .zoneB .rankV 2010 [] (.greenhouseSilo 2026) none 0 0
        .surfaceOmissionBothReadings = .blocked (.conflict 456 4572) ∧
    evalArt457ResidentialTax 2026 .naturalPerson .annex .commune
        (some .localCouncil) (some true) (some (10 / 10000)) (some (10 / 10000))
        (.directFabric .typeD) ⟨some true, some true, some true, some true, false⟩
        (.documentedGrossArea 100 0 0 none none) .zoneB .rankV 2010 [] .apuseniOrDanubeDeltaDomicile none 0 0
        .surfaceOmissionBothReadings = .blocked (.conflict 456 4572) ∧
    -- missing-prior-nonadopted resolves decisive non-adoption BEFORE requesting 2025 rate
    evalArt457ResidentialTax 2026 .naturalPerson .residential .commune
        (some .localCouncil) (some false) (some (10 / 10000)) none
        (.directFabric .typeA) ⟨some true, some true, some true, some true, false⟩
        (.documentedGrossArea 100 0 0 none none) .zoneB .rankV 2010 [] .none none 0 0
        .surfaceOmissionBothReadings = .blocked (.conflict 4571 4571) ∧
    (match evalArt457ResidentialTax 2026 .naturalPerson .residential (.bucharestSector .sector1)
        (some .bucharestGeneralCouncil) (some true) (some (10 / 10000)) (some (10 / 10000))
        (.directFabric .typeA)
        ⟨some true, some true, some true, some true, false⟩
        (.usableAreaFallbackArt457_5 70 0 0 none (some false) (some false))
        .zoneA .rank0 1970 [] .none none 0 0 .surfaceOmissionBothReadings with
     | .value r => r.outcome == .determinate 580
     | _ => false) = true ∧
    -- 2027: the 2026 table, 100 m² × 2,677 lei × 2.6 × 0.1% = 696.02 lei, then the supplementary rate
    (let tax2027 (year : Nat) (supplement : Option Rate) :=
      (evalArt457ResidentialTax year .naturalPerson .residential (.bucharestSector .sector1)
        (some .bucharestGeneralCouncil) (some true) (some (10 / 10000)) (some (10 / 10000))
        (.directFabric .typeA) ⟨some true, some true, some true, some true, false⟩
        (.documentedGrossArea 100 0 0 none none) .zoneA .rank0 2010 [] .none none 0 0
        .surfaceOmissionBothReadings supplement).map (·.outcome)
     tax2027 2027 (some ⟨0, 1, by decide⟩) = .value (.determinate 696) ∧
     tax2027 2027 (some ⟨73, 1000, by decide⟩) = .value (.determinate 747) ∧
     tax2027 2027 none = .blocked (.pendingAct "councilSupplementaryRate" (ymd 2027 1 1)) ∧
     tax2027 2028 none = .blocked (.pendingAct "localTaxInflationRate" (ymd 2028 1 1)) ∧
     tax2027 2025 none = .blocked (.beforeCoverage RoFiscal.Articles.TitleIX_X.firstCoveredDay)) := by
  decide +kernel

/-- `Art. 456(1^1)`: a home exempt under `Art. 456(1)` owes nothing in 2026 without documents, and in 2027 with documents
    in time. Without the facts the rule asks for the filing duty and the two days, and with late documents or none the
    ordinary tax is due (696 lei, as in `art457_1_authority_open_question_and_tax_verified`). -/
theorem residential_exemption_needs_its_documents_from_2027 :
    let noSupplement : Option Rate := some ⟨0, 1, by decide⟩
    let homeRate : RoFiscal.Articles.TitleIX_X.CouncilRate := ⟨some (10 / 10000), some (10 / 10000)⟩
    let tax (year : Nat) (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments) :=
      (evalArt457ResidentialTax year .naturalPerson .residential (.bucharestSector .sector1)
        (some .bucharestGeneralCouncil) (some true) (some (10 / 10000)) (some (10 / 10000))
        (.directFabric .typeA) ⟨some true, some true, some true, some true, false⟩
        (.documentedGrossArea 100 0 0 none none) .zoneA .rank0 2010 [] .exemptArt456_1 none 0 0
        .surfaceOmissionBothReadings noSupplement documents).map (·.outcome)
    let taxFromBase (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments) :=
      RoFiscal.Articles.TitleIX_X.evalBuildingTaxResPFFromBase 696020 .exemptArt456_1 homeRate 2027 none noSupplement documents
    let documentFacts := [FactKey.inputFact "documents_filing" [], FactKey.inputFact "documents_issued_date" [],
      FactKey.inputFact "documents_lodged_date" []]
    let lateDays : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := ⟨some (ymd 2026 12 31), some (ymd 2027 4 1), none⟩
    tax 2026 {} = .value (.determinate 0) ∧
    tax 2027 {} = .blocked (.missing documentFacts) ∧
    tax 2027 ⟨some (ymd 2026 12 31), some (ymd 2027 3 31), none⟩ = .value (.determinate 0) ∧
    tax 2027 lateDays = .blocked (.missing [FactKey.inputFact "documents_filing" []]) ∧
    tax 2027 { lateDays with filing := some .fileForTheYear } = .value (.determinate 696) ∧
    tax 2027 { filing := some .noValidDocumentsFiled } = .value (.determinate 696) ∧
    taxFromBase {} = .blocked (.missing documentFacts) ∧
    taxFromBase lateDays = .blocked (.missing [FactKey.inputFact "documents_filing" []]) ∧
    taxFromBase { filing := some .noValidDocumentsFiled } = .value 696 := by
  decide +kernel

theorem art457_missing_facts_checks :
    evalArt457GrossFloorArea (.measuredSectionsArt457_4 [
      ⟨.storeySection, 80, none⟩,
      ⟨.basementOrSemiBasementDwelling, 20, none⟩,
      ⟨.mansardOther, 15, none⟩
    ]) = .blocked (.missing [
      FactKey.inputFact "area_input_measured_sections_art457_4_sections_held_at_same_address" [1],
      FactKey.inputFact "area_input_measured_sections_art457_4_sections_held_at_same_address" [2]
    ]) ∧
    evalArt457EffectiveAge 2026 1925 [
      { hasLoadBearingStructureWorks := some false, structuralAction := .nonStructuralOnly,
        acceptance := .acceptedOn (ymd 2024 6 1), valueAtStartLei := none, valueAtCompletionLei := none },
      { hasLoadBearingStructureWorks := none, structuralAction := .consolidation,
        acceptance := .acceptedOn (ymd 2024 6 1), valueAtStartLei := none, valueAtCompletionLei := none },
      { hasLoadBearingStructureWorks := some true, structuralAction := .consolidation,
        acceptance := .acceptedOn (ymd 2025 6 1), valueAtStartLei := some 100000, valueAtCompletionLei := none }
    ] = .blocked (.missing [
      FactKey.inputFact "renovations_has_load_bearing_structure_works" [1],
      FactKey.inputFact "renovations_value_at_completion_lei" [2]
    ]) ∧
    evalArt457EffectiveAge 2026 1925 [
      { hasLoadBearingStructureWorks := some true, structuralAction := .consolidation,
        acceptance := .acceptedOn (ymd 2024 6 1), valueAtStartLei := some 0, valueAtCompletionLei := some 100000 },
      { hasLoadBearingStructureWorks := none, structuralAction := .consolidation,
        acceptance := .acceptedOn (ymd 2025 6 1), valueAtStartLei := none, valueAtCompletionLei := none }
    ] = .blocked (.disputed 45762) ∧
    evalArt457RateAuthority 2026 .municipality (some .localCouncil) (some true) none none =
      .blocked (.missing [FactKey.inputFact "adopted_rate_opt_pct" []]) ∧
    evalArt457ResidentialTax 2026 .naturalPerson .residential .municipality
      (some .localCouncil) (some true) (some (10 / 10000)) none
      (.directFabric .typeA) ⟨some true, some true, some true, some true, false⟩
      (.documentedGrossArea 100 0 0 none none) .zoneA .rankI 2010 [] .domicileSevereDisability none 0 0
      .surfaceOmissionBothReadings =
      .blocked (.missing [FactKey.inputFact "disability_timing" []]) ∧
    evalArt457ResidentialTax 2026 .naturalPerson .residential .municipality
      (some .localCouncil) (some true) (some (10 / 10000)) none
      (.directFabric .typeA) ⟨some true, none, some true, some true, false⟩
      (.documentedGrossArea 100 0 0 none none) .zoneA .rankI 2010 [] .none none 0 0
      .surfaceOmissionBothReadings =
      .blocked (.missing [FactKey.inputFact "utilities_has_sewerage_public_network" []]) := by
  decide +kernel

end RoFiscal.Articles.Art457
