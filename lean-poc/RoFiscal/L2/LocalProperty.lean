-- ABOUTME: Apply 2026 municipal home schedules and published intravilan plot tariffs for individuals.
-- ABOUTME: Keep substitute rates separate from Article 489 increases and round the final tax once.

import RoFiscal.L2.MunicipalRates

namespace RoFiscal.L2.LocalProperty

open RoFiscal.Core RoFiscal.L2.TitleIX_X_Gold

/-- Each case is exclusive. Ordinary means a lawful domicile with no special treatment.
    Unknown or overlapping grounds must be resolved before supplying a case. -/
inductive HomeCase where
  | ordinary
  | permitBreach
  | unpermitted
  | sewerIncrease
  | statutoryInheritance
  | firstOther
  | laterOther
  | other
deriving DecidableEq, Repr


/-- Cluj-Napoca HCL 760/2025 Art. 5(3) and Oradea HCL 854/2025 Annex 1 points 2-4
    add a percentage. Ploiesti HCL 744/2025 and 640/2024 Annex 1 point 4
    apply a different Art. 457 rate in each tier in both assessment years.
    The local classification already accounts for deemed domicile and succession. -/
def homeTerms (base : CouncilRate) (rule : HomeRule) (kind : HomeCase) :
    Verdict (CouncilRate × Rat) :=
  match rule, kind with
  | _, .ordinary => .value (base, 0)
  | .permit, .permitBreach => .value (base, 20 / 100)
  | .permit, .unpermitted => .value (base, 50 / 100)
  | .domicile, .unpermitted | .domicile, .sewerIncrease => .value (base, 50 / 100)
  | .domicile, .firstOther | .domicile, .laterOther => .value (base, 25 / 100)
  | .domicile, .statutoryInheritance | .ordinal, .statutoryInheritance => .value (base, 0)
  | .ordinal, .firstOther => .value (⟨some (15 / 10000), some (15 / 10000)⟩, 0)
  | .ordinal, .laterOther => .value (⟨some (2 / 1000), some (2 / 1000)⟩, 0)
  | _, _ => .blocked (.outOfScope 489)

structure Home where
  fabric : BuildingFabric
  allUtilities : Bool
  area : FloorAreaInput
  effectiveYear : Nat
  treatment : HomeCase

/-- Residential rate and Article 489 increase are ratios. Land is a final lei/ha amount.
    Zero components are used only for the tax the owner did not request. -/
structure Assessment where
  homeRate : Rat := 0
  increase : Rat := 0
  homeLei : Rat := 0
  landTariff : Rat := 0
  landLei : Rat := 0
  totalLei : Rat := 0
deriving DecidableEq, Repr

private def assessHome (s : Schedule) (zone : LocalityZone) (h : Home) : Verdict Assessment :=
  if h.fabric != .typeA && h.fabric != .typeB then .blocked (.outOfScope 457)
  else if surfaceSqm457 h.area ≤ 0 || h.effectiveYear ≥ 2026 then .blocked (.conflict 457 461)
  else
    let b : Building457Input := {
      fabric := h.fabric, allUtilities := h.allUtilities, floorArea := h.area,
      effectiveYear := h.effectiveYear, rank := s.rank, zone := zone }
    Core.Verdict.bind (homeTerms s.home s.rule h.treatment) fun (rate, increase) =>
    Core.Verdict.bind (requireDisputedFact 4571 rate.currentRate) fun ratio =>
    Core.Verdict.bind (evalBuildingTaxResPFExact b rate) fun exact =>
    Core.Verdict.bind (applyArt489Surcharge exact increase 0) fun gross =>
      let tax : Rat := roundHalfUpLei gross
      .value { homeRate := ratio, increase, homeLei := tax, totalLei := tax }

/-- Annual taxes for one individual owner, before early payment, with no relief or
    individual assessment. The land must be intravilan, registered with buildings.
    Art. 465(2) uses the final adopted tariff. It does not re-index that tariff
    or certify the council's Art. 491 indexation history. -/
def assessProperty (year siruta : Nat) (zone : LocalityZone) (eligible : Bool)
    (home : Option Home) (plotSqm : Option Rat) : Verdict Assessment :=
  if year != 2026 then .blocked (.outOfScope year)
  else if !eligible then .blocked (.outOfScope 455)
  else if home.isNone && plotSqm.isNone then .blocked (.disputed 455)
  else match schedule2026 siruta with
    | none => .blocked (.outOfScope siruta)
    | some s =>
      let building := match home with
        | none => Verdict.value ({} : Assessment)
        | some h => assessHome s zone h
      Core.Verdict.bind building fun bill =>
        match plotSqm with
        | none => .value bill
        | some sqm =>
          let tariff := match zone with
            | .zoneA => s.landA
            | .zoneB => s.landB
            | .zoneC => s.landC
            | .zoneD => s.landD
          if sqm ≤ 0 || tariff ≤ 0 then .blocked (.conflict 4651 4652)
          else
            let tax : Rat := roundHalfUpLei (sqm * tariff / 10000)
            .value { bill with landTariff := tariff, landLei := tax, totalLei := bill.homeLei + tax }

theorem unknown_municipality_blocks (id : Nat) (unknown : schedule2026 id = none)
    (z : LocalityZone) (area : Rat) :
    assessProperty 2026 id z true none (some area) = .blocked (.outOfScope id) := by
  simp [assessProperty, unknown]

theorem separate_rounding_example :
    assessProperty 2026 155243 .zoneA true
      (some ⟨.typeA, true, .builtSqm 100, 2010, .ordinary⟩) (some 500) =
    .value ⟨1/1000, 0, 669, 16856, 843, 1512⟩ := by decide +kernel

end RoFiscal.L2.LocalProperty
