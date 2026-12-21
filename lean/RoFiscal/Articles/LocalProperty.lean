-- ABOUTME: Apply the stored municipal home schedules and published intravilan plot tariffs for individuals.
-- ABOUTME: Keep substitute rates separate from Article 489 increases and round the final tax once.

import RoFiscal.Parameters.MunicipalRates
import RoFiscal.Articles.Art457
import RoFiscal.Articles.Art489_495s2

namespace RoFiscal.Articles.LocalProperty

open RoFiscal.Core RoFiscal.Articles.TitleIX_X RoFiscal.Parameters.LocalTaxes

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
  area : FloorAreaFacts
  effectiveYear : Nat
  treatment : HomeCase

/-- Residential rate and Article 489 increase are ratios. Land is a final lei/ha amount.
    Zero components are used only for the tax the owner did not request. -/
structure PropertyTaxResult where
  homeRate : Rat := 0
  increase : Rat := 0
  homeLei : Rat := 0
  landTariff : Rat := 0
  landLei : Rat := 0
  totalLei : Rat := 0
deriving DecidableEq, Repr

private def evalHome (year : Nat) (s : Schedule) (zone : LocalityZone) (h : Home) : Verdict PropertyTaxResult :=
  if h.fabric != .typeA && h.fabric != .typeB then .blocked (.outOfScope 457)
  else if surfaceSqm457 h.area ≤ 0 || h.effectiveYear ≥ year then .blocked (.conflict 457 461)
  else
    let b : Building457Facts := {
      fabric := h.fabric, allUtilities := h.allUtilities, floorArea := h.area, refYear := year,
      effectiveYear := h.effectiveYear, rank := s.rank, zone := zone, relief := .none }
    Core.Verdict.bind (homeTerms s.home s.rule h.treatment) fun (rate, increase) =>
    Core.Verdict.bind (requireDisputedFact 4571 rate.currentRate) fun ratio =>
    Core.Verdict.bind (evalBuildingTaxResPFExact b rate) fun exact =>
    Core.Verdict.bind (evalArt489Surcharge exact increase 0) fun gross =>
      let tax : Rat := roundHalfUpLei gross
      .value { homeRate := ratio, increase, homeLei := tax, totalLei := tax }

/-- Annual taxes for one individual owner, before early payment, with no relief or
    individual assessment. The land must be intravilan, registered with buildings.
    Art. 465(2) uses the final adopted tariff. It does not re-index that tariff
    or certify the council's Art. 491 indexation history.
    The stored council decisions are those of fiscal year 2026, the year `councilSupplementaryRate`
    holds a value for. An earlier year is before coverage. A later year is a pending act: its council
    decision sets the rate, the land tariffs and the supplementary rate, and none of them is stored. -/
def evalProperty (year siruta : Nat) (zone : LocalityZone) (eligible : Bool)
    (home : Option Home) (plotSqm : Option Rat) : Verdict PropertyTaxResult :=
  Core.Verdict.bind (councilSupplementaryRate.eval (ymd year 1 1)) fun _ =>
  if !eligible then .blocked (.outOfScope 455)
  else if home.isNone && plotSqm.isNone then
    .blocked (.missing [
      FactKey.inputFact "facts_home_fabric" [],
      FactKey.inputFact "facts_home_all_utilities" [],
      FactKey.inputFact "facts_home_area" [],
      FactKey.inputFact "facts_home_effective_year" [],
      FactKey.inputFact "facts_home_treatment" [],
      FactKey.inputFact "facts_plot_sqm" []])
  else match municipalSchedule siruta with
    | none => .blocked (.outOfScope siruta)
    | some s =>
      let building := match home with
        | none => Verdict.value ({} : PropertyTaxResult)
        | some h => evalHome year s zone h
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

/-- The stored council decisions cover fiscal year 2026. -/
theorem stored_decisions_cover_2026 :
    councilSupplementaryRate.eval (ymd 2026 1 1) = .value ⟨0, 1, by decide⟩ := by
  decide +kernel

theorem unknown_municipality_blocks (id : Nat) (unknown : municipalSchedule id = none)
    (z : LocalityZone) (area : Rat) :
    evalProperty 2026 id z true none (some area) = .blocked (.outOfScope id) := by
  simp [evalProperty, stored_decisions_cover_2026, Core.Verdict.bind, unknown]

/-- A year before the stored decisions is before coverage, and a year after them is a pending act. -/
theorem other_years_have_no_stored_decision :
    evalProperty 2025 155243 .zoneA true none (some 500) = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalProperty 2027 155243 .zoneA true none (some 500) =
      .blocked (.pendingAct "councilSupplementaryRate" (ymd 2027 1 1)) := by
  decide +kernel

theorem separate_rounding_example :
    evalProperty 2026 155243 .zoneA true
      (some ⟨.typeA, true, .builtSqm 100, 2010, .ordinary⟩) (some 500) =
    .value ⟨1/1000, 0, 669, 16856, 843, 1512⟩ := by decide +kernel

/-- Single-record input for local residential building and built-up plot tax (`Arts. 457, 465(2), 489`). -/
structure LocalPropertyTaxFacts where
  taxYear : Nat
  uatSiruta : Nat
  zone : LocalityZone
  soleIndividualEligible : Bool
  home : Option Home
  plotSqm : Option Rat
  plotWithBuildings : Option Bool

/-- Single-record local property tax calculation delegating to `evalProperty` while enforcing
    that any requested plot is confirmed as built-up land with buildings (`Art. 465(2)`). -/
def evalLocalPropertyTax (facts : LocalPropertyTaxFacts) : Verdict PropertyTaxResult :=
  Core.Verdict.bind (councilSupplementaryRate.eval (ymd facts.taxYear 1 1)) fun _ =>
  if !facts.soleIndividualEligible then
    .blocked (.outOfScope 455)
  else
    match facts.plotSqm, facts.plotWithBuildings with
    | some _, none => .blocked (.missing [FactKey.inputFact "facts_plot_with_buildings" []])
    | some _, some false => .blocked (.outOfScope 455)
    | _, _ =>
        evalProperty facts.taxYear facts.uatSiruta facts.zone true facts.home facts.plotSqm

theorem local_property_tax_matches_eval_property :
    evalLocalPropertyTax
      { taxYear := 2026
        uatSiruta := 155243
        zone := .zoneA
        soleIndividualEligible := true
        home := some ⟨.typeA, true, .builtSqm 100, 2010, .ordinary⟩
        plotSqm := some 500
        plotWithBuildings := some true } =
    .value ⟨1 / 1000, 0, 669, 16856, 843, 1512⟩ ∧
    evalLocalPropertyTax
      { taxYear := 2026
        uatSiruta := 155243
        zone := .zoneA
        soleIndividualEligible := true
        home := none
        plotSqm := some 500
        plotWithBuildings := some false } =
    .blocked (.outOfScope 455) ∧
    evalLocalPropertyTax
      { taxYear := 2026
        uatSiruta := 155243
        zone := .zoneA
        soleIndividualEligible := true
        home := none
        plotSqm := some 500
        plotWithBuildings := none } =
    .blocked (.missing [FactKey.inputFact "facts_plot_with_buildings" []]) ∧
    evalLocalPropertyTax
      { taxYear := 2026
        uatSiruta := 155243
        zone := .zoneA
        soleIndividualEligible := true
        home := none
        plotSqm := none
        plotWithBuildings := none } =
    .blocked (.missing [
      FactKey.inputFact "facts_home_fabric" [],
      FactKey.inputFact "facts_home_all_utilities" [],
      FactKey.inputFact "facts_home_area" [],
      FactKey.inputFact "facts_home_effective_year" [],
      FactKey.inputFact "facts_home_treatment" [],
      FactKey.inputFact "facts_plot_sqm" []]) := by
  decide +kernel

end RoFiscal.Articles.LocalProperty
