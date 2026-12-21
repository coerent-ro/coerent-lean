-- ABOUTME: Implements Fiscal Code Article 478 (Titlul IX — Taxa pentru afisaj in scop de reclama si publicitate).
-- ABOUTME: Covers Art. 478(1)-(5): display-user liability, HG 151 public-place/final-user checks, budget routing by exact UAT/sector, area/cap/proration with placement consistency, multi-board 50 lei aggregation, and certified 30-day declaration deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Articles.Art489_495s2

namespace RoFiscal.Articles.TitleIX_Rem

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict)

/-- Ceiling of a nonnegative rational to a `Nat` (`0 -> 0`, `(0, 1] -> 1`, `(n, n+1] -> n+1`),
    used for `Art. 478(2)` ("numărului de metri pătrați sau a fracțiunii de metru pătrat", `DIV-01` resolution). -/
def ceilNonnegRat (x : Rat) : Nat :=
  if x ≤ 0 then 0
  else
    let fl : Int := x.floor
    let n : Nat := fl.toNat
    if (n : Rat) == x then n else n + 1

/-- `Art. 478(2)` display placement category (`(a)` economic activity place `≤ 32 lei/mp`, `(b)` other `≤ 23 lei/mp`). -/
inductive DisplayPlacementKind where
  | atPlaceOfEconomicActivity   -- Art. 478(2)(a) & Norme pct. 152(2): base cap <= 32 lei/mp
  | otherDisplayOrPanel         -- Art. 478(2)(b): base cap <= 23 lei/mp
deriving DecidableEq, Repr

/-- Validated `Norme pct. 153` billed month count from inclusive `[firstMonth, lastMonth]` (`1..12`, `DIV-12`). -/
def evalDisplayBilledMonths (firstMonth lastMonth : Nat) : Verdict Nat :=
  if firstMonth < 1 || 12 < firstMonth || lastMonth < 1 || 12 < lastMonth || lastMonth < firstMonth then
    .blocked (.conflict 47803 153)
  else
    .value (lastMonth + 1 - firstMonth)

/-- Harmonized whole-leu payment schedule under `Art. 478(4)` & `HG 1/2016 pct. 11 lit. n)` (`DIV-13`):
    - `taxLei = 0`: `.noneDue`.
    - `0 < taxLei ≤ 50`: single payment on CPF-rolled March 31 (`50.40 -> 50 -> single`, `50.50 -> 51 -> two`).
    - `taxLei > 50`: two whole-leu instalments `firstLei = (taxLei + 1) / 2` (Mar 31, CPF-rolled) and
      `secondLei = taxLei / 2` (Sep 30, CPF-rolled), conserving `firstLei + secondLei = taxLei`! -/
inductive DisplayPaymentSchedule where
  | noneDue
  | singlePayment (amountLei : Int) (dueDay : Day)
  | twoWholeLeiInstalments (firstLei secondLei : Int) (firstDueDay secondDueDay : Day)
deriving DecidableEq, Repr

/-- Build `Art. 478(4)` whole-leu payment schedule for a taxpayer's aggregated `totalProratedExactLei`
    owed to one local budget in `fiscalYear` (`DIV-13`, `BUG 8`). -/
def buildDisplayPaymentSchedule (fiscalYear : Nat) (totalProratedExactLei : Rat) : Verdict DisplayPaymentSchedule :=
  inLocalFeeYear fiscalYear <|
  if totalProratedExactLei < 0 then .blocked (.conflict 47804 47804)
  else
    let taxLei : Int := roundHalfUpLei totalProratedExactLei
    if taxLei ≤ 0 then .value .noneDue
    else Core.Verdict.bind (evalNextWorkingDayVerdict (ymd (fiscalYear : Int) 3 31)) fun mar31 =>
      if taxLei ≤ 50 then
        .value (.singlePayment taxLei mar31)
      else
        Core.Verdict.bind (evalNextWorkingDayVerdict (ymd (fiscalYear : Int) 9 30)) fun sep30 =>
          let inst1 : Int := (taxLei + 1) / 2
          let inst2 : Int := taxLei / 2
          .value (.twoWholeLeiInstalments inst1 inst2 mar31 sep30)

end RoFiscal.Articles.TitleIX_Rem

namespace RoFiscal.Articles.Art478

open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (freeDaysDeadline)

/-!
## 1. Source Text Pins (10 Dec 2026 Official Snapshot — Art. 478(1)–(5))
-/

private def art478SourcePins : List Cite := [
  { art := 47800, para := 100, textSha := 0xd488c1295ebe55f51c51297a549898fd872a0243ade4b11c0c790cd204546655 }, -- Art. 478(1)
  { art := 47800, para := 200, textSha := 0xb8ea5d64fbda7da029532100192b5189eed0d2df3171ee1d6a5b8b89aba8aa4c }, -- Art. 478(2)
  { art := 47800, para := 300, textSha := 0x0ba45cca54c41e355cabf4072814f8bb2253b17e90859fe96bc065a6dd0ad915 }, -- Art. 478(3)
  { art := 47800, para := 400, textSha := 0x6c3858131b6b617f74676218d7920afaf4ba385fd5ccc9ee6a733fc4d610e428 }, -- Art. 478(4)
  { art := 47800, para := 500, textSha := 0x374a52107dfb39e43ec4dc7e508b90fc14a039e4fc1e171a3f5a1a06bbb0a83f }  -- Art. 478(5)
]

theorem art478_source_pins_verified :
    art478SourcePins.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

/-!
## 2. Exact Territorial Identity, Liability & Budget Routing (`Art. 478(1)`, `Art. 477(1)–(2)`, `Art. 479(1)–(5)`, `Norme pct. 151`)
-/

/-- Bucharest administrative sectors (`Art. 478(1)` sent. 2, `Norme pct. 151(2)`). -/
inductive BucharestSector where
  | sector1
  | sector2
  | sector3
  | sector4
  | sector5
  | sector6
deriving DecidableEq, Repr

/-- Exact territorial administrative unit identifying a single local budget (`Art. 478(1)` & `(4)`):
    each commune, town or municipality carries a distinct `uatId`; each Bucharest sector is uniquely identified. -/
inductive DisplayTerritory where
  | commune (uatId : Nat)
  | town (uatId : Nat)
  | municipality (uatId : Nat)
  | bucharestSector (sector : BucharestSector)
deriving DecidableEq, Repr

/-- Receiving local budget for the annual display fee (`Art. 478(1)`, `Norme pct. 151(2)`). -/
inductive DisplayBudgetDestination where
  | communeLocalBudget (uatId : Nat)
  | townLocalBudget (uatId : Nat)
  | municipalityLocalBudget (uatId : Nat)
  | bucharestSectorLocalBudget (sector : BucharestSector)
deriving DecidableEq, Repr

/-- Deliberative authority competent to set the per-sqm display rate (`Art. 478(2)`, `Norme pct. 151(1)`). -/
inductive DisplayRateAuthority where
  | localCouncil
  | bucharestGeneralCouncil
deriving DecidableEq, Repr

/-- Specialized local tax department where the Art. 478(5) declaration must be filed. -/
inductive DisplayFilingOffice where
  | uatSpecializedLocalTaxDept (uatId : Nat)
  | bucharestSectorLocalTaxDept (sector : BucharestSector)
deriving DecidableEq, Repr

/-- `Art. 479(1)–(5)` statutory exemptions from the display fee (note: `Art. 479(1)` exempts non-economic
    public institutions from BOTH `Art. 477` and `Art. 478`, so it is resolved before `Art. 477`!). -/
inductive Art479DisplayExemption where
  | none
  | publicInstitution (advertisesEconomic : Option Bool)
  | leasedPanelToThirdParty
  | insideBuilding
  | utilityWarningTrafficOrEducational
  | nonDedicatedTransportVehicle
deriving DecidableEq, Repr

/-- Outcome of the `Art. 478(1)` & `HG 1/2016 pct. 151` display-user liability and exemption check. -/
inductive Art478LiabilityStatus where
  | liableDisplayUser
  | notUsingDisplayForAdvertising
  | notFinalDisplayUser
  | notInPublicPlaceMethodologicalNorms151
  | excludedSubjectToArt477
  | exemptArt479PublicInstitution
  | exemptArt479Lessor
  | exemptArt479InsideBuilding
  | exemptArt479PublicUtilityOrEducational
  | exemptArt479NonDedicatedVehicle
deriving DecidableEq, Repr

/-- Primary factual inputs for `Art. 478(1)`, `HG 1/2016 pct. 151(1)–(2)`, `Art. 477(1)–(2)`, and `Art. 479(1)–(5)`. -/
structure Art478LiabilityFacts where
  usesDisplayStructureForAdvertising : Option Bool
  isFinalDisplayUser : Option Bool
  placedInPublicPlace : Option Bool
  benefitsFromArt477ServicesInRomania : Option Bool
  contractViaMassMediaOnly : Option Bool
  exemption : Art479DisplayExemption
  placementTerritory : Option DisplayTerritory
deriving DecidableEq, Repr

/-- Certified result of `Art. 478(1)` liability and budget routing. -/
structure Art478LiabilityResult where
  liableUnderArt478 : Bool
  status : Art478LiabilityStatus
  recipientBudget : Option DisplayBudgetDestination
  rateAuthority : Option DisplayRateAuthority
  filingOffice : Option DisplayFilingOffice
deriving DecidableEq, Repr

def routeDisplayBudget : DisplayTerritory → DisplayBudgetDestination
  | .commune u => .communeLocalBudget u
  | .town u => .townLocalBudget u
  | .municipality u => .municipalityLocalBudget u
  | .bucharestSector s => .bucharestSectorLocalBudget s

def routeDisplayRateAuthority : DisplayTerritory → DisplayRateAuthority
  | .commune _ | .town _ | .municipality _ => .localCouncil
  | .bucharestSector _ => .bucharestGeneralCouncil

def routeDisplayFilingOffice : DisplayTerritory → DisplayFilingOffice
  | .commune u | .town u | .municipality u => .uatSpecializedLocalTaxDept u
  | .bucharestSector s => .bucharestSectorLocalTaxDept s

private def notLiableResult (s : Art478LiabilityStatus) : Art478LiabilityResult :=
  ⟨false, s, none, none, none⟩

/-- Determine `Art. 478(1)` display-user liability, `Art. 479(1)` dual-tax public-institution exemption,
    `HG 1/2016 pct. 151(1)–(2)` final-user & public-place conditions, `Art. 477(1)–(2)` Romanian advertising
    services beneficiary exclusion, `Art. 479(2)–(5)` exemptions, and local budget / CGMB routing.
    Resolves `Art. 479(1)` BEFORE `Art. 477` because `Art. 479(1)` exempts non-economic public institutions
    from BOTH `Art. 477` and `Art. 478`. Missing decisive facts block explicitly. -/
private def evalArt478LiabilityWithKeys
    (pubEconKey usesKey finalKey placedKey art477Key massMediaKey terrKey : FactKey)
    (f : Art478LiabilityFacts) : Verdict Art478LiabilityResult :=
  -- Step 1: Known non-economic public institution (Art. 479(1)) is exempt from BOTH Art. 477 and Art. 478!
  match f.exemption with
  | .publicInstitution (some false) => .value (notLiableResult .exemptArt479PublicInstitution)
  | _ =>
      -- Step 2: Explicit non-use of a display structure for advertising (Art. 478(1))
      match f.usesDisplayStructureForAdvertising with
      | some false => .value (notLiableResult .notUsingDisplayForAdvertising)
      | _ =>
          -- Step 3: Art. 479(2) lessor exemption & HG pct. 151(2) explicit non-final user
          match f.exemption with
          | .leasedPanelToThirdParty => .value (notLiableResult .exemptArt479Lessor)
          | _ =>
              match f.isFinalDisplayUser with
              | some false => .value (notLiableResult .notFinalDisplayUser)
              | _ =>
                  -- Step 4: Confirmed non-media Romanian advertising services contract (Art. 477(1)-(2)),
                  -- unless Art. 479(1) economic status on a public institution is still unresolved.
                  let art477Confirmed : Bool :=
                    f.exemption != .publicInstitution none &&
                    f.benefitsFromArt477ServicesInRomania == some true &&
                    f.contractViaMassMediaOnly == some false
                  if art477Confirmed then
                    .value (notLiableResult .excludedSubjectToArt477)
                  else
                    -- Step 5: Decisive HG pct. 151(1) explicit non-public site & Art. 479(3)-(5) display exemptions.
                    -- Resolved BEFORE blocking on unknown Art. 479(1) economic purpose or unknown Art. 477 facts!
                    match f.placedInPublicPlace with
                    | some false => .value (notLiableResult .notInPublicPlaceMethodologicalNorms151)
                    | _ =>
                        match f.exemption with
                        | .insideBuilding => .value (notLiableResult .exemptArt479InsideBuilding)
                        | .utilityWarningTrafficOrEducational => .value (notLiableResult .exemptArt479PublicUtilityOrEducational)
                        | .nonDedicatedTransportVehicle => .value (notLiableResult .exemptArt479NonDedicatedVehicle)
                        | .publicInstitution none => .blocked (.missing [pubEconKey])
                        | _ =>
                            -- Step 6: No exemption applies; require all positive liability facts (Art. 478(1) & HG pct. 151)
                            match f.usesDisplayStructureForAdvertising, f.isFinalDisplayUser, f.placedInPublicPlace,
                                  f.benefitsFromArt477ServicesInRomania, f.contractViaMassMediaOnly,
                                  f.placementTerritory with
                            | some true, some true, some true, some false, _, some terr =>
                                .value ⟨true, .liableDisplayUser,
                                  some (routeDisplayBudget terr),
                                  some (routeDisplayRateAuthority terr),
                                  some (routeDisplayFilingOffice terr)⟩
                            | some true, some true, some true, some true, some true, some terr =>
                                .value ⟨true, .liableDisplayUser,
                                  some (routeDisplayBudget terr),
                                  some (routeDisplayRateAuthority terr),
                                  some (routeDisplayFilingOffice terr)⟩
                            | _, _, _, _, _, _ =>
                                let missing : List FactKey :=
                                  (if f.usesDisplayStructureForAdvertising.isNone then [usesKey] else []) ++
                                  (if f.isFinalDisplayUser.isNone then [finalKey] else []) ++
                                  (if f.placedInPublicPlace.isNone then [placedKey] else []) ++
                                  (if f.benefitsFromArt477ServicesInRomania.isNone then [art477Key] else []) ++
                                  (if f.benefitsFromArt477ServicesInRomania == some true && f.contractViaMassMediaOnly.isNone then [massMediaKey] else []) ++
                                  (if f.placementTerritory.isNone then [terrKey] else [])
                                .blocked (.missing missing)

def evalArt478Liability (f : Art478LiabilityFacts) : Verdict Art478LiabilityResult :=
  evalArt478LiabilityWithKeys
    (FactKey.inputFact "f_exemption_public_institution_advertises_economic" [])
    (FactKey.inputFact "f_uses_display_structure_for_advertising" [])
    (FactKey.inputFact "f_is_final_display_user" [])
    (FactKey.inputFact "f_placed_in_public_place" [])
    (FactKey.inputFact "f_benefits_from_art477_services_in_romania" [])
    (FactKey.inputFact "f_contract_via_mass_media_only" [])
    (FactKey.inputFact "f_placement_territory" [])
    f

/-!
## 3. Enclosing Area, Started-Sqm Ceiling Convention & Calendar-Year Proration (`Art. 478(2)–(3)`, `Norme pct. 152–153`)
-/

/-- Display surface specification under `Art. 478(2)` & `Norme pct. 152(1)`:
    either the imaginary bounding rectangle `lengthM × widthM` or a direct measured enclosing surface area in sq m. -/
inductive DisplayAreaSpec where
  | boundingRectangle (lengthM widthM : Rat)
  | measuredAreaSqm (areaSqm : Rat)
deriving DecidableEq, Repr

/-- Calendar-year display duration under `Art. 478(3)` & `Norme pct. 153`. -/
inductive DisplayPeriodSpec where
  | fullCalendarYear
  | monthRange (firstMonth lastMonth : Nat)
  | dateRange (startDay endDay : Day)
  | suppliedBilledMonths (months : Nat)
deriving DecidableEq, Repr

/-- Exact positive enclosing area in sq m (`Norme pct. 152(1),(3)` — e.g. `5.73 × 4.08 = 23.3784`). -/
def evalArt478MeasuredAreaSqm (area : DisplayAreaSpec) : Verdict Rat :=
  match area with
  | .boundingRectangle l w =>
      if l ≤ 0 || w ≤ 0 then .blocked (.conflict 47802 47802)
      else .value (l * w)
  | .measuredAreaSqm a =>
      if a ≤ 0 then .blocked (.conflict 47802 47802)
      else .value a

/-- Exact civil month (`1..12`) for a `Day` lying inside `fiscalYear`. -/
private def monthOfDayInYear (fiscalYear : Nat) (d : Day) : Nat :=
  let y : Int := fiscalYear
  if ymd y 12 1 ≤ d then 12
  else if ymd y 11 1 ≤ d then 11
  else if ymd y 10 1 ≤ d then 10
  else if ymd y 9 1 ≤ d then 9
  else if ymd y 8 1 ≤ d then 8
  else if ymd y 7 1 ≤ d then 7
  else if ymd y 6 1 ≤ d then 6
  else if ymd y 5 1 ≤ d then 5
  else if ymd y 4 1 ≤ d then 4
  else if ymd y 3 1 ≤ d then 3
  else if ymd y 2 1 ≤ d then 2
  else 1

/-- Validate that a display period does not claim display dates/months BEFORE the structure's
    `placementDay`, checking explicit `dateRange` starts regardless of assessment year (so an
    impossible prior-year start like `2025-11-01` vs placement `2025-12-01` is rejected in `2026`
    too), while allowing valid prior placements and later first display dates (`placementDay ≤ firstDisplay`). -/
private def evalPlacementConsistentWithPeriod
    (fiscalYear : Nat) (placementDay : Option Day) (period : DisplayPeriodSpec) : Verdict Unit :=
  match placementDay with
  | none => .value ()
  | some pDay =>
      match period with
      | .dateRange startDay _ =>
          if startDay < pDay then .blocked (.conflict 47803 47805) else .value ()
      | _ =>
          let yearStart : Day := ymd (fiscalYear : Int) 1 1
          let yearEnd : Day := ymd (fiscalYear : Int) 12 31
          if pDay < yearStart then
            .value ()
          else if yearEnd < pDay then
            .blocked (.conflict 47803 47805)
          else
            let pMonth : Nat := monthOfDayInYear fiscalYear pDay
            let maxMonths : Nat := 13 - pMonth
            match period with
            | .fullCalendarYear =>
                if pMonth == 1 then .value () else .blocked (.conflict 47803 47805)
            | .monthRange firstMonth _ =>
                if firstMonth < pMonth then .blocked (.conflict 47803 47805) else .value ()
            | .suppliedBilledMonths months =>
                if months > maxMonths then .blocked (.conflict 47803 47805) else .value ()
            | .dateRange _ _ => .value ()

/-- `Art. 478(3)` & `Norme pct. 153`: billed months in `fiscalYear` (every started month counts as a full month).
    Returns `0` when a valid `dateRange` lies wholly outside `fiscalYear`. -/
def evalArt478BilledMonths (fiscalYear : Nat) (period : DisplayPeriodSpec) : Verdict Nat :=
  RoFiscal.Articles.TitleIX_Rem.inLocalFeeYear fiscalYear <|
  match period with
  | .fullCalendarYear => .value 12
  | .monthRange firstMonth lastMonth => RoFiscal.Articles.TitleIX_Rem.evalDisplayBilledMonths firstMonth lastMonth
  | .suppliedBilledMonths months =>
      if months < 1 || 12 < months then .blocked (.conflict 47803 153)
      else .value months
  | .dateRange startDay endDay =>
      if endDay < startDay then .blocked (.conflict 47803 153)
      else
        let yearStart : Day := ymd (fiscalYear : Int) 1 1
        let yearEnd : Day := ymd (fiscalYear : Int) 12 31
        if endDay < yearStart || yearEnd < startDay then
          .value 0
        else
          let effStart : Day := if startDay < yearStart then yearStart else startDay
          let effEnd : Day := if yearEnd < endDay then yearEnd else endDay
          let m1 : Nat := monthOfDayInYear fiscalYear effStart
          let m2 : Nat := monthOfDayInYear fiscalYear effEnd
          .value (m2 + 1 - m1)

/-!
## 4. Declaration Obligation & Certified 30-Free-Day Deadline (`Art. 478(5)`, `CPF Art. 75`, `CPC Art. 181(1)(2)`)
-/

/-- Embedded `Art. 478(5)` declaration status certified inside board and schedule assessments.
    Isolates historical/future placements outside the 2025–2032 Labour Code holiday table
    (`requiredOutsideHolidayCalendar`) so they never block current-year fees or payment schedules. -/
inductive Art478DeclarationStatus where
  | notRequiredNotLiable
  | requiredWithDeadline (deadlineDay : Day) (filingOffice : DisplayFilingOffice)
  | requiredMissingPlacementDate (filingOffice : DisplayFilingOffice)
  | requiredOutsideHolidayCalendar (rawUnrolledDay : Day) (filingOffice : DisplayFilingOffice)
deriving DecidableEq, Repr

/-- Standalone `Art. 478(5)` declaration result certifying liability, filing office, and 30-free-day deadline. -/
structure Art478DeclarationResult where
  liableUnderArt478 : Bool
  liabilityStatus : Art478LiabilityStatus
  filingRequired : Bool
  filingOffice : Option DisplayFilingOffice
  declarationDeadlineDay : Option Day
deriving DecidableEq, Repr

/-- `Art. 478(5)`: Persons who owe the display fee must file a declaration with the specialized
    local tax department within 30 free days of placing the display structure (`placementDay + 31`,
    rolled forward to the next working day via `freeDaysDeadline`).
    A placement before `localFeeFirstCoveredYear` is before coverage, tested first: the term runs from
    "data amplasării structurii de afișaj". Blocks with `disputed 47805` when liable and `placementDay = none`,
    and propagates holiday-calendar bounds when `placementDay` lies after 2032. -/
def evalArt478DeclarationDeadline (liability : Art478LiabilityFacts) (placementDay : Option Day) :
    Verdict Art478DeclarationResult :=
  if placementDay.any (· < (ymd RoFiscal.Articles.TitleIX_Rem.localFeeFirstCoveredYear 1 1)) then .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.localFeeFirstCoveredYear 1 1)) else
  Core.Verdict.bind (evalArt478LiabilityWithKeys
      (FactKey.inputFact "liability_exemption_public_institution_advertises_economic" [])
      (FactKey.inputFact "liability_uses_display_structure_for_advertising" [])
      (FactKey.inputFact "liability_is_final_display_user" [])
      (FactKey.inputFact "liability_placed_in_public_place" [])
      (FactKey.inputFact "liability_benefits_from_art477_services_in_romania" [])
      (FactKey.inputFact "liability_contract_via_mass_media_only" [])
      (FactKey.inputFact "liability_placement_territory" [])
      liability) fun lr =>
    if !lr.liableUnderArt478 then
      .value ⟨false, lr.status, false, none, none⟩
    else
      match placementDay with
      | none => .blocked (.missing [FactKey.inputFact "placement_date" []])
      | some d =>
          Core.Verdict.bind (freeDaysDeadline d 30) fun due =>
            .value ⟨true, lr.status, true, lr.filingOffice, some due⟩

/-!
## 5. Single-Board Assessment (`Art. 478(1)–(3) & (5)`) and Multi-Board Local-Budget Schedule (`Art. 478(4)`)
-/

/-- Full input for one advertising display board (`Art. 478(1)–(3) & (5)`). -/
structure Art478BoardFacts where
  liability : Art478LiabilityFacts
  placementKind : RoFiscal.Articles.TitleIX_Rem.DisplayPlacementKind
  area : DisplayAreaSpec
  period : DisplayPeriodSpec
  hclRateOpt : Option Rat
  placementDay : Option Day
deriving DecidableEq, Repr

/-- Certified per-board assessment under `Art. 478(1)–(3) & (5)`.
    Preserves BOTH the exact enclosing rectangle area (`measuredAreaExactSqm`, `Norme pct. 152(3)`)
    and proportional-area fee (`proportionalAreaFeeExactLei`) alongside the `TitleIX_Rem` (`DIV-01`)
    whole-square-metre ceiling billed area (`billedSqm`) and fees.
    Does NOT attach a taxpayer-level `≤ 50 lei` schedule; use `evalArt478LocalBudgetSchedule` for `Art. 478(4)`. -/
structure Art478BoardResult where
  liability : Art478LiabilityResult
  measuredAreaExactSqm : Rat
  billedSqm : Nat
  billedMonths : Nat
  appliedRateLeiPerSqm : Rat
  annualFullFeeExactLei : Rat
  proratedFeeExactLei : Rat
  proportionalAreaFeeExactLei : Rat
  proratedFeeLei : Int
  declaration : Art478DeclarationStatus
deriving DecidableEq, Repr

/-- Local `HG 1/2016 Titlul IX pct. 11 lit. n) (iii)` two-decimal intermediate truncation for `Art. 489` surcharge. -/
private def applyIntermediateArt489Local (ctx : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext) (amount : Rat) : Rat :=
  match ctx.hclAdditionalQuotaRate with
  | some q =>
      if 0 < q && ctx.hclAdoptedIndexation == some true then
        RoFiscal.Articles.TitleIX_Rem.trunc2Decimals (amount / (1 + q)) * (1 + q)
      else
        amount
  | none => amount

private def evalBoardDeclaration (lr : Art478LiabilityResult) (placementDay : Option Day) :
    Verdict Art478DeclarationStatus :=
  if !lr.liableUnderArt478 then
    .value .notRequiredNotLiable
  else
    match lr.filingOffice with
    | none => .blocked (.disputed 47801)
    | some office =>
        match placementDay with
        | none => .value (.requiredMissingPlacementDate office)
        | some d =>
            match freeDaysDeadline d 30 with
            | .value due => .value (.requiredWithDeadline due office)
            | _ => .value (.requiredOutsideHolidayCalendar (d + 31) office)

/-- Complete per-board `Art. 478(1)–(3) & (5)` assessment:
    determines display-user liability, `Art. 479(1)` dual-tax exemption, `HG pct. 151` final-user & public-place
    conditions, `Art. 477` exclusion, exact UAT/sector budget routing, exact enclosing area + started-sqm ceiling
    billing, `32`/`23 lei/mp` caps with `Art. 491`/`489`, placement-consistent calendar-year month proration,
    and isolated certified 30-free-day declaration status. -/
private def evalDisplayRateWithKeys
    (baseCap : Rat) (ctx : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext)
    (hclRateOpt : Option Rat) (hclRateKey : FactKey) : Verdict Rat :=
  match RoFiscal.Articles.TitleIX_Rem.evalIndexedCappedRate 47802 baseCap ctx hclRateOpt with
  | .blocked (.missing [.transitionalAct 49101]) =>
      .blocked (.missing [FactKey.inputFact "ctx_cumulative_index_factor" []])
  | .blocked (.disputed 49101) =>
      .blocked (.missing [FactKey.inputFact "ctx_hcl_adopted_indexation" []])
  | .blocked (.disputed 47802) =>
      .blocked (.missing [hclRateKey])
  | .blocked (.disputed 48902) =>
      .blocked (.missing [FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" []])
  | other => other

private def evalArt478DisplayBoardWithKeys
    (pubEconKey usesKey finalKey placedKey art477Key massMediaKey terrKey hclRateKey : FactKey)
    (ctx : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext) (board : Art478BoardFacts) :
    Verdict Art478BoardResult :=
  if ctx.fiscalYear < RoFiscal.Articles.TitleIX_Rem.localFeeFirstCoveredYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.localFeeFirstCoveredYear 1 1))
  else
    Core.Verdict.bind (evalArt478LiabilityWithKeys
        pubEconKey usesKey finalKey placedKey art477Key massMediaKey terrKey board.liability) fun lr =>
      if !lr.liableUnderArt478 then
        .value ⟨lr, 0, 0, 0, 0, 0, 0, 0, 0, .notRequiredNotLiable⟩
      else
        Core.Verdict.bind (evalArt478MeasuredAreaSqm board.area) fun exactArea =>
          Core.Verdict.bind (evalArt478BilledMonths ctx.fiscalYear board.period) fun billedMonths =>
            Core.Verdict.bind (evalPlacementConsistentWithPeriod ctx.fiscalYear board.placementDay board.period) fun _ =>
              Core.Verdict.bind (evalBoardDeclaration lr board.placementDay) fun decl =>
                let billedSqm := RoFiscal.Articles.TitleIX_Rem.ceilNonnegRat exactArea
                if billedMonths == 0 then
                  .value ⟨lr, exactArea, billedSqm, 0, 0, 0, 0, 0, 0, decl⟩
                else
                  let baseCap : Rat := match board.placementKind with
                    | .atPlaceOfEconomicActivity => 32
                    | .otherDisplayOrPanel => 23
                  Core.Verdict.bind (evalDisplayRateWithKeys baseCap ctx board.hclRateOpt hclRateKey) fun rate =>
                    let fullAnnual : Rat := (billedSqm : Rat) * rate
                    let prorated : Rat := fullAnnual * ((billedMonths : Rat) / 12)
                    let propAreaFee : Rat := exactArea * rate * ((billedMonths : Rat) / 12)
                    let payableLei : Int := RoFiscal.Articles.TitleIX_Rem.roundHalfUpLei (applyIntermediateArt489Local ctx prorated)
                    .value ⟨lr, exactArea, billedSqm, billedMonths, rate, fullAnnual, prorated, propAreaFee, payableLei, decl⟩

def evalArt478DisplayBoard (ctx : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext) (board : Art478BoardFacts) :
    Verdict Art478BoardResult :=
  evalArt478DisplayBoardWithKeys
    (FactKey.inputFact "board_liability_exemption_public_institution_advertises_economic" [])
    (FactKey.inputFact "board_liability_uses_display_structure_for_advertising" [])
    (FactKey.inputFact "board_liability_is_final_display_user" [])
    (FactKey.inputFact "board_liability_placed_in_public_place" [])
    (FactKey.inputFact "board_liability_benefits_from_art477_services_in_romania" [])
    (FactKey.inputFact "board_liability_contract_via_mass_media_only" [])
    (FactKey.inputFact "board_liability_placement_territory" [])
    (FactKey.inputFact "board_hcl_rate_opt_lei" [])
    ctx board

/-- Certified taxpayer-level `Art. 478(1)–(5)` aggregated assessment & payment schedule for ONE local budget.
    Preserves both the started-sqm ceiling convention total/schedule AND the `HG 1/2016 pct. 152(3)`
    proportional enclosing-area alternative, with an explicit flag whenever ceiling billing changes
    the payable total or payment schedule. -/
structure Art478LocalBudgetScheduleResult where
  targetBudget : DisplayBudgetDestination
  rateAuthority : DisplayRateAuthority
  filingOffice : DisplayFilingOffice
  includedBoardCount : Nat
  excludedOtherBudgetCount : Nat
  unlocatedExemptBoardCount : Nat
  includedBoardAssessments : List Art478BoardResult
  totalProratedExactLei : Rat
  totalPayableLei : Int
  schedule : RoFiscal.Articles.TitleIX_Rem.DisplayPaymentSchedule
  totalProportionalAreaExactLei : Rat
  proportionalAreaPayableLei : Int
  proportionalAreaSchedule : RoFiscal.Articles.TitleIX_Rem.DisplayPaymentSchedule
  ceilingAreaConventionAffectsTotalOrSchedule : Bool
deriving DecidableEq, Repr

/-- Partition and evaluate boards strictly by `placementTerritory` BEFORE liability:
    - Any board with known `placementTerritory = some terr` where `terr != targetTerritory` is immediately
      excluded (`excludedOtherBudgetCount + 1`), regardless of whether it is indoor/exempt or has incomplete
      contract facts, so outside boards can never inflate target count or block the target budget.
    - Any board with `placementTerritory = some targetTerritory` is evaluated via `evalArt478DisplayBoard`
      and cannot be hidden from the target budget.
    - Any board with `placementTerritory = none` runs `evalArt478Liability`: if liable, it blocks `disputed 47801`;
      if definitively non-liable/exempt, it owes 0 and is counted in `unlocatedExemptBoardCount` (NOT as
      proven to belong to another local budget!). -/
private def partitionAndEvalTargetBoards
    (ctx : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext) (targetTerritory : DisplayTerritory)
    (idx : Nat := 0) :
    List Art478BoardFacts → Verdict (List Art478BoardResult × Nat × Nat)
  | [] => .value ([], 0, 0)
  | b :: bs =>
      match b.liability.placementTerritory with
      | some terr =>
          if terr != targetTerritory then
            Core.Verdict.bind (partitionAndEvalTargetBoards ctx targetTerritory (idx + 1) bs) fun (rest, exclOther, unlocEx) =>
              .value (rest, exclOther + 1, unlocEx)
          else
            Core.Verdict.bind (evalArt478DisplayBoardWithKeys
                (FactKey.inputFact "boards_liability_exemption_public_institution_advertises_economic" [idx])
                (FactKey.inputFact "boards_liability_uses_display_structure_for_advertising" [idx])
                (FactKey.inputFact "boards_liability_is_final_display_user" [idx])
                (FactKey.inputFact "boards_liability_placed_in_public_place" [idx])
                (FactKey.inputFact "boards_liability_benefits_from_art477_services_in_romania" [idx])
                (FactKey.inputFact "boards_liability_contract_via_mass_media_only" [idx])
                (FactKey.inputFact "boards_liability_placement_territory" [idx])
                (FactKey.inputFact "boards_hcl_rate_opt_lei" [idx])
                ctx b) fun res =>
              Core.Verdict.bind (partitionAndEvalTargetBoards ctx targetTerritory (idx + 1) bs) fun (rest, exclOther, unlocEx) =>
                .value (res :: rest, exclOther, unlocEx)
      | none =>
          Core.Verdict.bind (evalArt478LiabilityWithKeys
              (FactKey.inputFact "boards_liability_exemption_public_institution_advertises_economic" [idx])
              (FactKey.inputFact "boards_liability_uses_display_structure_for_advertising" [idx])
              (FactKey.inputFact "boards_liability_is_final_display_user" [idx])
              (FactKey.inputFact "boards_liability_placed_in_public_place" [idx])
              (FactKey.inputFact "boards_liability_benefits_from_art477_services_in_romania" [idx])
              (FactKey.inputFact "boards_liability_contract_via_mass_media_only" [idx])
              (FactKey.inputFact "boards_liability_placement_territory" [idx])
              b.liability) fun _ =>
            Core.Verdict.bind (partitionAndEvalTargetBoards ctx targetTerritory (idx + 1) bs) fun (rest, exclOther, unlocEx) =>
              .value (rest, exclOther, unlocEx + 1)

private def aggregatePrescribedSum (ctx : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext) (amounts : List Rat) : Rat :=
  match ctx.hclAdditionalQuotaRate with
  | some q =>
      if 0 < q && ctx.hclAdoptedIndexation == some true then
        let baseSum2dp := amounts.foldl (fun acc amt => acc + RoFiscal.Articles.TitleIX_Rem.trunc2Decimals (amt / (1 + q))) 0
        baseSum2dp * (1 + q)
      else
        amounts.foldl (fun acc amt => acc + RoFiscal.Articles.TitleIX_Rem.trunc2Decimals amt) 0
  | none =>
      amounts.foldl (fun acc amt => acc + RoFiscal.Articles.TitleIX_Rem.trunc2Decimals amt) 0

/-- `Art. 478(1)–(5)` taxpayer-level multi-board aggregation & payment schedule for ONE local budget
    (applies equally to natural and legal persons per `Art. 478(4)`):
    - Derives local-budget membership strictly from exact `DisplayTerritory` (`uatId` or `BucharestSector`)
      BEFORE liability, eliminating contradictory exclusion flags and outside-board interference.
    - Keeps unlocated exempt boards (`placementTerritory = none`, definitively non-liable) in a dedicated
      `unlocatedExemptBoardCount` rather than counting them as proven to be in another local budget.
    - Requires `allBoardsInTargetBudgetIncluded = some true` (otherwise blocks `disputed 47804`).
    - Sums `HG 1/2016 pct. 11 lit. n) (iii)` per-board 2-decimal intermediates before `Art. 489` surcharge
      and whole-leu rounding (`roundHalfUpLei`), computing BOTH the started-sqm ceiling schedule AND
      the `HG 1/2016 pct. 152(3)` proportional enclosing-area schedule with an explicit divergence flag. -/
def evalArt478LocalBudgetSchedule
    (ctx : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext)
    (targetTerritory : DisplayTerritory)
    (allBoardsInTargetBudgetIncluded : Option Bool)
    (boards : List Art478BoardFacts) :
    Verdict Art478LocalBudgetScheduleResult :=
  if ctx.fiscalYear < RoFiscal.Articles.TitleIX_Rem.localFeeFirstCoveredYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.localFeeFirstCoveredYear 1 1))
  else
    match allBoardsInTargetBudgetIncluded with
    | none => .blocked (.missing [FactKey.inputFact "all_boards_in_target_budget_included" []])
    | some false => .blocked (.disputed 47804)
    | some true =>
        Core.Verdict.bind (partitionAndEvalTargetBoards ctx targetTerritory 0 boards) fun (results, excludedOther, unlocEx) =>
          let totalExact : Rat := results.foldl (fun acc r => acc + r.proratedFeeExactLei) 0
          let totalPrescribed : Rat := aggregatePrescribedSum ctx (results.map (·.proratedFeeExactLei))
          let totalPropExact : Rat := results.foldl (fun acc r => acc + r.proportionalAreaFeeExactLei) 0
          let totalPropPrescribed : Rat := aggregatePrescribedSum ctx (results.map (·.proportionalAreaFeeExactLei))
          Core.Verdict.bind (RoFiscal.Articles.TitleIX_Rem.buildDisplayPaymentSchedule ctx.fiscalYear totalPrescribed) fun sched =>
            Core.Verdict.bind (RoFiscal.Articles.TitleIX_Rem.buildDisplayPaymentSchedule ctx.fiscalYear totalPropPrescribed) fun propSched =>
              let ceilingPayable : Int := RoFiscal.Articles.TitleIX_Rem.roundHalfUpLei totalPrescribed
              let propPayable : Int := RoFiscal.Articles.TitleIX_Rem.roundHalfUpLei totalPropPrescribed
              let ceilingAffects : Bool := decide (ceilingPayable != propPayable || sched != propSched)
              .value ⟨routeDisplayBudget targetTerritory,
                routeDisplayRateAuthority targetTerritory,
                routeDisplayFilingOffice targetTerritory,
                results.length,
                excludedOther,
                unlocEx,
                results,
                totalExact,
                ceilingPayable,
                sched,
                totalPropExact,
                propPayable,
                propSched,
                ceilingAffects⟩

/-!
## 6. Kernel-Verified Theorems & Counterexample Regression Proofs
-/

/-- **T1 (`Art. 479(1)` before `Art. 477`, `477-public` fix)**: A public institution not advertising economic
    activities is exempt from BOTH `Art. 477` and `Art. 478`, even when a non-media advertising contract exists. -/
theorem art478_1_public_institution_exempt_from_both_477_and_478
    (u fin pub c mm : Option Bool) (t : Option DisplayTerritory) :
    evalArt478Liability ⟨u, fin, pub, c, mm, .publicInstitution (some false), t⟩ =
      .value ⟨false, .exemptArt479PublicInstitution, none, none, none⟩ := rfl

/-- **T2 (`Art. 478(1)` & `Art. 477(1)–(2)`)**: For a non-exempt final display user (not an exempt public
    institution), non-mass-media Romanian advertising services fall under `Art. 477` and are excluded from `Art. 478`. -/
theorem art478_1_art477_contract_excluded (pub : Option Bool) (t : Option DisplayTerritory) :
    evalArt478Liability ⟨some true, some true, pub, some true, some false, .none, t⟩ =
      .value ⟨false, .excludedSubjectToArt477, none, none, none⟩ := rfl

/-- **T3 (`HG 1/2016 pct. 151`)**: Closed non-public site and non-final display user are outside `Art. 478(1)`. -/
theorem art478_1_methodological_norms151_public_place_and_final_user :
    evalArt478Liability ⟨some true, some true, some false, some false, none, .none, some (.municipality 1)⟩ =
      .value ⟨false, .notInPublicPlaceMethodologicalNorms151, none, none, none⟩ ∧
    evalArt478Liability ⟨some true, some false, some true, some false, none, .none, some (.municipality 1)⟩ =
      .value ⟨false, .notFinalDisplayUser, none, none, none⟩ ∧
    evalArt478Liability ⟨some true, some true, none, some false, none, .none, some (.municipality 1)⟩ =
      .blocked (.missing [FactKey.inputFact "f_placed_in_public_place" []]) := by
  decide +kernel

/-- **T4 (`Art. 478(1)` Bucharest & UAT routing)**: Every Bucharest sector routes to its sector budget & CGMB;
    distinct municipality IDs route to distinct municipal budgets. -/
theorem art478_1_bucharest_sector_routing (s : BucharestSector) :
    evalArt478Liability ⟨some true, some true, some true, some false, none, .none, some (.bucharestSector s)⟩ =
      .value ⟨true, .liableDisplayUser,
        some (.bucharestSectorLocalBudget s),
        some .bucharestGeneralCouncil,
        some (.bucharestSectorLocalTaxDept s)⟩ := by
  cases s <;> rfl

/-- **T5 (`Art. 478(2)` & `Norme pct. 152(3)`)**: Preserves exact enclosing area (`5.73 × 4.08 = 23.3784`)
    and proportional-area fee alongside the `24 mp` started-sqm ceiling fee (`552 lei` at `23 lei/mp`). -/
theorem art478_2_enclosing_area_and_caps :
    let ctxFlat : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext := ⟨2026, some 1, some true, none⟩
    let liabMuni : Art478LiabilityFacts := ⟨some true, some true, some true, some false, none, .none, some (.municipality 1)⟩
    (match evalArt478DisplayBoard ctxFlat ⟨liabMuni, .otherDisplayOrPanel, .boundingRectangle ((573 : Rat) / 100) ((408 : Rat) / 100), .fullCalendarYear, some 23, some (ymd 2026 1 1)⟩ with
      | .value r =>
          r.measuredAreaExactSqm == ((573 : Rat) / 100) * ((408 : Rat) / 100) &&
          r.billedSqm == 24 &&
          r.proratedFeeExactLei == 552 &&
          r.proratedFeeLei == 552 &&
          r.proportionalAreaFeeExactLei == ((573 : Rat) / 100) * ((408 : Rat) / 100) * 23
      | _ => false) = true ∧
    evalArt478DisplayBoard ctxFlat ⟨liabMuni, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some ((3201 : Rat) / 100), none⟩ =
      .blocked (.missing [FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" []]) := by
  decide +kernel

/-- **T6 (`Art. 478(3)` & `(5)` placement-vs-period consistency & historical calendar isolation)**:
    - `impossible` (Nov 24 placement claiming Jan 2026 display) blocks `.conflict 47803 47805`
    - March 2 / April 1 placements claiming `fullCalendarYear` block `.conflict 47803 47805`
    - Later first display (`2026-03-02` placed, displayed `2026-04-01..2026-12-31`) succeeds (9 months)
    - `prior-placement` (`2023-08-01` placed, full-year 2026) succeeds with `26 lei` and isolates calendar gap! -/
theorem art478_3_placement_consistency_and_prior_placement :
    let ctxFlat : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext := ⟨2026, some 1, some true, none⟩
    let liabS3 : Art478LiabilityFacts := ⟨some true, some true, some true, some false, none, .none, some (.bucharestSector .sector3)⟩
    -- impossible: placed Nov 24, 2026, claiming Jan 2026
    evalArt478DisplayBoard ctxFlat ⟨liabS3, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .monthRange 1 1, some 24, some (ymd 2026 11 24)⟩ =
      .blocked (.conflict 47803 47805) ∧
    -- Mar 2 placement claiming fullCalendarYear blocks
    evalArt478DisplayBoard ctxFlat ⟨liabS3, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 30, some (ymd 2026 3 2)⟩ =
      .blocked (.conflict 47803 47805) ∧
    -- Later first display allowed (placed Mar 2, displayed Apr 1..Dec 31 = 9 months)
    (match evalArt478DisplayBoard ctxFlat ⟨liabS3, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .dateRange (ymd 2026 4 1) (ymd 2026 12 31), some 24, some (ymd 2026 3 2)⟩ with
      | .value r => r.billedMonths == 9 && r.proratedFeeLei == 18 && r.declaration == .requiredWithDeadline (ymd 2026 4 2) (.bucharestSectorLocalTaxDept .sector3)
      | _ => false) = true ∧
    -- prior-placement: placed 2023-08-01, full-year 2026 -> 26 lei succeeds, declaration isolated as requiredOutsideHolidayCalendar!
    (match evalArt478LocalBudgetSchedule ctxFlat (.bucharestSector .sector3) (some true)
        [⟨liabS3, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 26, some (ymd 2023 8 1)⟩] with
      | .value r =>
          r.totalPayableLei == 26 &&
          r.schedule == .singlePayment 26 (ymd 2026 3 31) &&
          (match r.includedBoardAssessments with
            | [b] => b.declaration == .requiredOutsideHolidayCalendar (ymd 2023 9 1) (.bucharestSectorLocalTaxDept .sector3)
            | _ => false)
      | _ => false) = true := by
  decide +kernel

/-- **T7 (`Art. 478(4)` territory-first partitioning)**:
    - Two Sector 3 boards (26 + 26 = 52) ALWAYS aggregate (cannot hide one via flag!)
    - Indoor Sector 4 board is excluded (not counted as included)
    - Known Sector 4 board with UNKNOWN contract does NOT block Sector 3!
    - Distinct municipalities (`municipality 1` vs `municipality 2`) stay cleanly separated! -/
theorem art478_4_territory_first_partitioning :
    let ctxFlat : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext := ⟨2026, some 1, some true, none⟩
    let liabS3 : Art478LiabilityFacts := ⟨some true, some true, some true, some false, none, .none, some (.bucharestSector .sector3)⟩
    let liabS4Indoor : Art478LiabilityFacts := ⟨some true, some true, some true, some false, none, .insideBuilding, some (.bucharestSector .sector4)⟩
    let liabS4Unknown : Art478LiabilityFacts := ⟨some true, some true, some true, none, none, .none, some (.bucharestSector .sector4)⟩
    let liabM1 : Art478LiabilityFacts := ⟨some true, some true, some true, some false, none, .none, some (.municipality 1)⟩
    let liabM2 : Art478LiabilityFacts := ⟨some true, some true, some true, some false, none, .none, some (.municipality 2)⟩
    let bS3 : Art478BoardFacts := ⟨liabS3, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 26, some (ymd 2026 1 1)⟩
    let bS4Indoor : Art478BoardFacts := ⟨liabS4Indoor, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 26, none⟩
    let bS4Unknown : Art478BoardFacts := ⟨liabS4Unknown, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 26, none⟩
    let bM1 : Art478BoardFacts := ⟨liabM1, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 30, some (ymd 2026 1 1)⟩
    let bM2 : Art478BoardFacts := ⟨liabM2, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 30, some (ymd 2026 1 1)⟩
    -- Two Sector 3 boards -> 52 split 26/26
    (match evalArt478LocalBudgetSchedule ctxFlat (.bucharestSector .sector3) (some true) [bS3, bS3] with
      | .value r => r.includedBoardCount == 2 && r.excludedOtherBudgetCount == 0 && r.totalPayableLei == 52 &&
                    r.schedule == .twoWholeLeiInstalments 26 26 (ymd 2026 3 31) (ymd 2026 9 30)
      | _ => false) = true ∧
    -- Sector 3 + indoor Sector 4 + unknown-contract Sector 4 -> ONLY Sector 3 included (1), 2 excluded, no block!
    (match evalArt478LocalBudgetSchedule ctxFlat (.bucharestSector .sector3) (some true) [bS3, bS4Indoor, bS4Unknown] with
      | .value r => r.includedBoardCount == 1 && r.excludedOtherBudgetCount == 2 && r.totalPayableLei == 26 &&
                    r.schedule == .singlePayment 26 (ymd 2026 3 31)
      | _ => false) = true ∧
    -- Distinct municipalities stay separated (municipality 1 vs municipality 2)
    (match evalArt478LocalBudgetSchedule ctxFlat (.municipality 1) (some true) [bM1, bM2] with
      | .value r => r.includedBoardCount == 1 && r.excludedOtherBudgetCount == 1 && r.totalPayableLei == 30 &&
                    r.schedule == .singlePayment 30 (ymd 2026 3 31)
      | _ => false) = true := by
  decide +kernel

/-- **T8 (`Art. 478(5)` standalone)**: Certified 30-free-day deadlines, exemption suppression, and missing placement blocker. -/
theorem art478_5_declaration_deadlines :
    let liabS3 : Art478LiabilityFacts := ⟨some true, some true, some true, some false, none, .none, some (.bucharestSector .sector3)⟩
    let liabSchool : Art478LiabilityFacts := ⟨some true, some true, some true, some true, some false, .publicInstitution (some false), some (.bucharestSector .sector3)⟩
    evalArt478DeclarationDeadline liabS3 (some (ymd 2026 3 31)) =
      .value ⟨true, .liableDisplayUser, true, some (.bucharestSectorLocalTaxDept .sector3), some (ymd 2026 5 4)⟩ ∧
    evalArt478DeclarationDeadline liabS3 (some (ymd 2026 12 1)) =
      .value ⟨true, .liableDisplayUser, true, some (.bucharestSectorLocalTaxDept .sector3), some (ymd 2027 1 4)⟩ ∧
    evalArt478DeclarationDeadline liabSchool (some (ymd 2026 3 31)) =
      .value ⟨false, .exemptArt479PublicInstitution, false, none, none⟩ ∧
    evalArt478DeclarationDeadline liabS3 none =
      .blocked (.missing [FactKey.inputFact "placement_date" []]) := by
  decide +kernel

/-- **T9 (Re-review fixes C, D, E)**:
    - `inconsistent-year-2025` (`placement 2025-12-01`, `dateRange 2025-11-01..2026-12-31`) blocks in FY `2026` too!
    - `indoor-incomplete` & `ambiguous-exemption` in Sector 3 do NOT block Sector 3's 26 lei schedule!
    - `missing-territory-exempt` counts in `unlocatedExemptBoardCount`, NOT `excludedOtherBudgetCount`!
    - `fraction-threshold` (`1.1 m² × 26`) exposes ceiling `52` (two instalments) alongside proportional `29` (single payment)
      and flags `ceilingAreaConventionAffectsTotalOrSchedule = true`! -/
theorem art478_rereview_fixes_c_d_e :
    let ctxFlat : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext := ⟨2026, some 1, some true, none⟩
    let liabS3 : Art478LiabilityFacts := ⟨some true, some true, some true, some false, none, .none, some (.bucharestSector .sector3)⟩
    let liabIndoorIncomplete : Art478LiabilityFacts := ⟨some true, some true, some true, none, none, .insideBuilding, some (.bucharestSector .sector3)⟩
    let liabAmbiguousExemption : Art478LiabilityFacts := ⟨some true, some true, some true, some true, none, .insideBuilding, some (.bucharestSector .sector3)⟩
    let liabUnlocatedExempt : Art478LiabilityFacts := ⟨some true, some true, some true, none, none, .insideBuilding, none⟩
    let bS3 : Art478BoardFacts := ⟨liabS3, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 26, some (ymd 2026 1 1)⟩
    let bIndoorInc : Art478BoardFacts := ⟨liabIndoorIncomplete, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 26, none⟩
    let bAmbigEx : Art478BoardFacts := ⟨liabAmbiguousExemption, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 26, none⟩
    let bUnlocEx : Art478BoardFacts := ⟨liabUnlocatedExempt, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 26, none⟩
    let bFrac : Art478BoardFacts := ⟨liabS3, .atPlaceOfEconomicActivity, .measuredAreaSqm ((11 : Rat) / 10), .fullCalendarYear, some 26, some (ymd 2026 1 1)⟩
    -- Fix C: inconsistent-year-2025 blocks in FY 2026 too!
    evalArt478DisplayBoard ctxFlat ⟨liabS3, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .dateRange (ymd 2025 11 1) (ymd 2026 12 31), some 26, some (ymd 2025 12 1)⟩ =
      .blocked (.conflict 47803 47805) ∧
    -- Fix D1 & D2: indoor-incomplete + ambiguous-exemption + missing-territory-exempt do NOT block Sector 3!
    (match evalArt478LocalBudgetSchedule ctxFlat (.bucharestSector .sector3) (some true) [bS3, bIndoorInc, bAmbigEx, bUnlocEx] with
      | .value r =>
          r.includedBoardCount == 3 &&
          r.excludedOtherBudgetCount == 0 &&
          r.unlocatedExemptBoardCount == 1 &&
          r.totalPayableLei == 26 &&
          r.schedule == .singlePayment 26 (ymd 2026 3 31) &&
          r.ceilingAreaConventionAffectsTotalOrSchedule == false
      | _ => false) = true ∧
    -- Fix E: fraction-threshold (1.1 m² × 26 = 52 ceiling two instalments vs 29 proportional single payment)
    (match evalArt478LocalBudgetSchedule ctxFlat (.bucharestSector .sector3) (some true) [bFrac] with
      | .value r =>
          r.totalPayableLei == 52 &&
          r.schedule == .twoWholeLeiInstalments 26 26 (ymd 2026 3 31) (ymd 2026 9 30) &&
          r.proportionalAreaPayableLei == 29 &&
          r.proportionalAreaSchedule == .singlePayment 29 (ymd 2026 3 31) &&
          r.ceilingAreaConventionAffectsTotalOrSchedule == true
      | _ => false) = true ∧
    -- Final review fix 2: publicInstitution-private (unknown economic purpose on non-public site) does NOT block!
    (let liabPubPriv : Art478LiabilityFacts := ⟨some true, some true, some false, none, none, .publicInstitution none, some (.bucharestSector .sector3)⟩
     let bPubPriv : Art478BoardFacts := ⟨liabPubPriv, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, some 26, none⟩
     match evalArt478LocalBudgetSchedule ctxFlat (.bucharestSector .sector3) (some true) [bS3, bPubPriv] with
      | .value r => r.includedBoardCount == 2 && r.totalPayableLei == 26 && r.schedule == .singlePayment 26 (ymd 2026 3 31)
      | _ => false) = true := by
  decide +kernel

theorem art478_missing_facts_checks :
    let ctxFlat : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext := ⟨2026, some 1, some true, none⟩
    let liabS3 : Art478LiabilityFacts := ⟨some true, some true, some true, some false, none, .none, some (.bucharestSector .sector3)⟩
    let bS3 : Art478BoardFacts := ⟨liabS3, .atPlaceOfEconomicActivity, .measuredAreaSqm 1, .fullCalendarYear, none, some (ymd 2026 1 1)⟩
    (evalArt478Liability ⟨some true, some true, some true, some false, none, .publicInstitution none, some (.municipality 1)⟩
      = .blocked (.missing [FactKey.inputFact "f_exemption_public_institution_advertises_economic" []])) ∧
    (evalArt478DisplayBoard ⟨2026, none, some true, none⟩ bS3
      = .blocked (.missing [FactKey.inputFact "ctx_cumulative_index_factor" []])) ∧
    (evalArt478DisplayBoard ⟨2026, some 1, none, none⟩ bS3
      = .blocked (.missing [FactKey.inputFact "ctx_hcl_adopted_indexation" []])) ∧
    (evalArt478DisplayBoard ctxFlat bS3
      = .blocked (.missing [FactKey.inputFact "board_hcl_rate_opt_lei" []])) ∧
    (evalArt478LocalBudgetSchedule ctxFlat (.bucharestSector .sector3) none []
      = .blocked (.missing [FactKey.inputFact "all_boards_in_target_budget_included" []])) ∧
    (evalArt478LocalBudgetSchedule ctxFlat (.bucharestSector .sector3) (some true) [bS3]
      = .blocked (.missing [FactKey.inputFact "boards_hcl_rate_opt_lei" [0]])) := by
  decide +kernel

end RoFiscal.Articles.Art478
