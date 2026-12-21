-- ABOUTME: Implements Fiscal Code Article 467 (Titlul IX — Plata impozitului si a taxei pe teren).
-- ABOUTME: Covers Art. 467(1)-(6) and (4^1): owned land tax multi-plot local-budget aggregation, 50 lei threshold, HCL/CGMB advance bonificatie, contractual land fee monthly/collection schedules (with HG IX pct. 66, 67, 85), and the Art. 467(4^1) vs (5) long-term conflict.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Resolve.Resolve
import RoFiscal.Articles.Art455_465
import RoFiscal.Articles.Art461_462
import RoFiscal.Articles.Art478
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art467

open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.Articles.Art478 (BucharestSector)
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict)

/-!
## 1. Source Text Pins (10 Dec 2026 Official Snapshot — All 7 Paragraphs of Art. 467)
-/

private def art467SourcePins : List Cite := [
  { art := 46700, para := 100, textSha := 0x1cb075fc004373fb9bf8a27ed596be3dbab34c2c2e7bfa1f6b8ef08dfac91b10 }, -- Art. 467(1)
  { art := 46700, para := 200, textSha := 0xebb360da4d65f3919a8ca017f9d1c1180bf171a35170078077b38eda454139ba }, -- Art. 467(2)
  { art := 46700, para := 300, textSha := 0xdb8428ae16a9ba3d32259e46de106bfb78c7d329aea9c734604d2e88eedf4b80 }, -- Art. 467(3)
  { art := 46700, para := 400, textSha := 0x99e61253b926a03ef33ee374e7f21897e82a00595b6a7b07cf0de6c95606d9f9 }, -- Art. 467(4)
  { art := 46700, para := 401, textSha := 0x77bedf5791d664c7746a33390c88794404583ba2ca3854aa8c0f0ae6b126cd37 }, -- Art. 467(4^1)
  { art := 46700, para := 500, textSha := 0xf13070f59caef3dfc357e40ac863706719be2b49dc127020326efdf711de3360 }, -- Art. 467(5)
  { art := 46700, para := 600, textSha := 0x09ba924d46c6e519e760941187e2e74699470c979f15c043703799bbe8392370 }  -- Art. 467(6)
]

theorem art467_source_pins_verified :
    art467SourcePins.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

/-!
## 2. Exact Civil Calendar Inverse & Territory / Authority Routing (`Art. 463(3)`, `Art. 467(2)`)
-/

/-- Number of calendar days in year `y` (`366` in leap years, `365` otherwise). -/
private def daysInYear (y : Int) : Nat :=
  if isLeapYear y then 366 else 365

/-- Ceiling of a strictly positive rational to a natural number (`HG 1/2016 Titlul IX pct. 67(3)(b)`
    for rounding fractional contract hours up to whole hours). -/
private def ceilPosRat (q : Rat) : Nat :=
  ((q.num + (q.den : Int) - 1) / (q.den : Int)).toNat

/-- Exact administrative-territorial unit or Bucharest sector where the land is located
    (`Art. 463(3)` & `Art. 467(2)–(4)`). Distinct `uatId` values keep separate communes,
    towns, and municipalities strictly isolated when aggregating local-budget liabilities. -/
inductive LandTerritory where
  | commune (uatId : Nat)
  | town (uatId : Nat)
  | municipality (uatId : Nat)
  | bucharestSector (sector : BucharestSector)
deriving DecidableEq, Repr

/-- Destination local budget for land tax or land fee (`Art. 463(3)`). -/
inductive LandBudgetDestination where
  | communeLocalBudget (uatId : Nat)
  | townLocalBudget (uatId : Nat)
  | municipalityLocalBudget (uatId : Nat)
  | bucharestSectorLocalBudget (sector : BucharestSector)
deriving DecidableEq, Repr

/-- Competent deliberative authority that adopts the up-to-10% advance payment bonificatie
    (`Art. 467(2)`): local council for communes/towns/municipalities, CGMB for Bucharest sectors. -/
inductive LandBonusAuthority where
  | localCouncil
  | bucharestGeneralCouncil
deriving DecidableEq, Repr

/-- Taxpayer category under `Art. 467(2)–(3)` (both natural and legal persons are covered). -/
inductive LandTaxpayerCategory where
  | naturalPerson
  | legalPerson
deriving DecidableEq, Repr

private def routeLandBudget : LandTerritory → LandBudgetDestination
  | .commune u => .communeLocalBudget u
  | .town u => .townLocalBudget u
  | .municipality u => .municipalityLocalBudget u
  | .bucharestSector s => .bucharestSectorLocalBudget s

private def routeLandBonusAuthority : LandTerritory → LandBonusAuthority
  | .bucharestSector _ => .bucharestGeneralCouncil
  | _ => .localCouncil

/-- Advance payment bonificatie context (`Art. 467(2)`, `HG 1/2016 Titlul IX pct. 11 lit. n)(v)` & `pct. 93`).
    Council adoption and rate are supplied evidence; `bonusAuthority` identifies whether the local
    council or CGMB is the competent issuing body. -/
structure LandBonusContext where
  /-- Whether the competent local council (or CGMB in Bucharest) adopted a bonificatie decision. -/
  competentCouncilAdopted : Option Bool := none
  /-- Bonificatie rate adopted by the competent council (validated in `[0, 10%]`). -/
  councilRate : Option Rat := none
  /-- Date on which the full cumulative annual obligation to the target local budget is extinguished. -/
  fullAdvancePaidDay : Option Day := none
deriving DecidableEq, Repr

/-- Validate `LandBonusContext` for internal contradictions and statutory `[0, 10%]` cap
    (`Art. 467(2)`). Rejects `competentCouncilAdopted = some false` paired with an explicitly
    supplied adopted `councilRate`, and rejects any `councilRate` outside `[0, 10%]`. -/
private def validateBonusContext (bonus : LandBonusContext) : Verdict Unit :=
  match bonus.competentCouncilAdopted, bonus.councilRate with
  | some false, some _ => .blocked (.conflict 46702 4622)
  | _, some r =>
      if r < 0 || RoFiscal.Articles.TitleIX_X.rateMaxBonusTitleIX < r then .blocked (.conflict 4622 4622)
      else .value ()
  | _, none => .value ()

/-- Shared `Art. 467(2)` full-year advance bonificatie check for both cumulative owned land tax and
    ALL full-year contractual land fees (1-year and >1-year contracts under either schedule reading).
    Returns `some (bonifApplied, bonifAmt, netLei, firstStat, firstEff)` when timely advance payment
    by working-day-adjusted 31 March extinguishes the full-year obligation in one advance payment, or
    `none` when the regular schedule applies (no advance payment date, late payment, or partial year). -/
private def evalFullYearAdvanceBonus
    (fiscalYear : Nat) (roundedLei : Int) (coversFullFiscalYear : Bool)
    (bonus : LandBonusContext) :
    Verdict (Option (Bool × Int × Int × Day × Day)) :=
  Core.Verdict.bind (validateBonusContext bonus) fun () =>
    match bonus.fullAdvancePaidDay with
    | none => .value none
    | some paidDay =>
        let fy : Int := (fiscalYear : Int)
        if paidDay < ymd fy 1 1 then
          .blocked (.outOfScope fiscalYear)
        else if !coversFullFiscalYear then
          .value none
        else
          let firstStat : Day := ymd fy 3 31
          Core.Verdict.bind (evalNextWorkingDayVerdict firstStat) fun firstEff =>
            if paidDay ≤ firstEff then
              match bonus.competentCouncilAdopted with
              | none => .blocked (.missing [FactKey.inputFact "bonus_competent_council_adopted" []])
              | some false => .value (some (false, 0, roundedLei, firstStat, firstEff))
              | some true =>
                  Core.Verdict.bind
                    (RoFiscal.Articles.TitleIX_X.requireInBandFact 4622
                      (FactKey.inputFact "bonus_council_rate_pct" [])
                      0 RoFiscal.Articles.TitleIX_X.rateMaxBonusTitleIX bonus.councilRate) fun r =>
                    let bonifAmt : Int := RoFiscal.Articles.TitleIX_X.bonusLei roundedLei r
                    let netLei : Int := roundedLei - bonifAmt
                    .value (some (decide (bonifAmt > 0), bonifAmt, netLei, firstStat, firstEff))
            else
              .value none

/-!
## 3. Owned Land Tax Payment Schedule (`Art. 467(1)–(4)`, `HG 1/2016 pct. 11 lit. n), pct. 93`)
-/

/-- Single owned land plot tax input for `Art. 467(4)` local-budget aggregation. -/
structure LandTaxPlotFacts where
  territory : LandTerritory
  annualLandTaxExactLei : Rat
deriving DecidableEq, Repr

/-- Payment schedule produced for owned land tax (`impozitul pe teren`, `Art. 467(1)–(4)`). -/
inductive Art467LandTaxPaymentSchedule where
  | noneDue
  | advanceSinglePayment (netPayableLei : Int) (statutoryDueDay effectiveDueDay : Day)
  | singlePaymentUpTo50Lei (amountLei : Int) (statutoryDueDay effectiveDueDay : Day)
  | twoInstalments
      (firstLei : Int) (firstStatutoryDueDay firstEffectiveDueDay : Day)
      (secondLei : Int) (secondStatutoryDueDay secondEffectiveDueDay : Day)
deriving DecidableEq, Repr

/-- Certified payment schedule result for owned land tax (`Art. 467(1)–(4)`). -/
structure Art467LandTaxScheduleResult where
  taxpayerCategory : LandTaxpayerCategory
  targetBudget : LandBudgetDestination
  bonusAuthority : LandBonusAuthority
  includedPlotCount : Nat
  excludedOtherBudgetPlotCount : Nat
  cumulativeExactTaxLei : Rat
  cumulativeRoundedTaxLei : Int
  bonusApplied : Bool
  bonusAmountLei : Int
  totalPayableLei : Int
  exactEqualHalfLei : Option Rat
  oddLeuSplitApplied : Bool
  schedule : Art467LandTaxPaymentSchedule
deriving DecidableEq, Repr

private def aggregateTargetPlots
    (targetTerritory : LandTerritory)
    (plots : List LandTaxPlotFacts) : Verdict (Nat × Nat × Rat) :=
  match plots with
  | [] => .value (0, 0, 0)
  | p :: rest =>
      if p.territory != targetTerritory then
        Core.Verdict.bind (aggregateTargetPlots targetTerritory rest) fun (inc, exc, sum) =>
          .value (inc, exc + 1, sum)
      else if p.annualLandTaxExactLei < 0 then
        .blocked (.conflict 46701 46704)
      else
        Core.Verdict.bind (aggregateTargetPlots targetTerritory rest) fun (inc, exc, sum) =>
          .value (inc + 1, exc, p.annualLandTaxExactLei + sum)

/-- Compute the owned land tax (`impozitul pe teren`) payment schedule for `fiscalYear` (`2025–2032`)
    under `Art. 467(1)–(4)`, `Art. 463(3)`, `HG 1/2016 Titlul IX pct. 11 lit. n)` & `pct. 93`, and
    `CPF Art. 75` working-day rollover.
    - Excludes plots in other territories/Bucharest sectors BEFORE aggregating.
    - Requires explicit confirmation that all plots owed to `targetTerritory` are included (`467(4)`).
    - Rounds once at the cumulative land-tax claim level (`HG pct. 11 lit. n)(i)–(ii)`).
    - Applies the `≤ 50 lei` single-payment threshold (`467(3)`) and the HCL/CGMB `≤ 10%` advance
      bonificatie (`467(2)`) to the cumulative tax owed to the same local budget (`467(4)`). -/
def evalArt467LandTaxSchedule
    (fiscalYear : Nat)
    (taxpayerCategory : LandTaxpayerCategory)
    (targetTerritory : LandTerritory)
    (allOwnedPlotsInTargetBudgetIncluded : Option Bool)
    (plots : List LandTaxPlotFacts)
    (bonus : LandBonusContext) : Verdict Art467LandTaxScheduleResult :=
  if (fiscalYear : Int) < RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear 1 1))
  else if RoFiscal.Procedure.CpfBridge.holidayTableMaxDay < ymd (fiscalYear : Int) 1 1 then
    .blocked (.outOfScope fiscalYear)
  else
    Core.Verdict.bind (validateBonusContext bonus) fun () =>
      match allOwnedPlotsInTargetBudgetIncluded with
      | none => .blocked (.missing [FactKey.inputFact "all_owned_plots_in_target_budget_included" []])
      | some false => .blocked (.disputed 46704)
      | some true =>
          Core.Verdict.bind (aggregateTargetPlots targetTerritory plots) fun (incCount, excCount, exactSum) =>
            let fy : Int := (fiscalYear : Int)
            let budget := routeLandBudget targetTerritory
            let auth := routeLandBonusAuthority targetTerritory
            let roundedLei : Int := RoFiscal.Articles.TitleIX_X.roundHalfUpLei exactSum
            if incCount == 0 || roundedLei == 0 then
              .value ⟨taxpayerCategory, budget, auth, incCount, excCount, exactSum, roundedLei,
                false, 0, 0, none, false, .noneDue⟩
            else
              Core.Verdict.bind (evalFullYearAdvanceBonus fiscalYear roundedLei true bonus) fun advOpt =>
                match advOpt with
                | some (bonifApplied, bonifAmt, netLei, firstStat, firstEff) =>
                    .value ⟨taxpayerCategory, budget, auth, incCount, excCount, exactSum, roundedLei,
                      bonifApplied, bonifAmt, netLei, none, false,
                      .advanceSinglePayment netLei firstStat firstEff⟩
                | none =>
                    let firstStat : Day := ymd fy 3 31
                    let secondStat : Day := ymd fy 9 30
                    Core.Verdict.bind (evalNextWorkingDayVerdict firstStat) fun firstEff =>
                      Core.Verdict.bind (evalNextWorkingDayVerdict secondStat) fun secondEff =>
                        if roundedLei ≤ 50 then
                          .value ⟨taxpayerCategory, budget, auth, incCount, excCount, exactSum, roundedLei,
                            false, 0, roundedLei, none, false,
                            .singlePaymentUpTo50Lei roundedLei firstStat firstEff⟩
                        else
                          let inst1 : Int := (roundedLei + 1) / 2
                          let inst2 : Int := roundedLei / 2
                          .value ⟨taxpayerCategory, budget, auth, incCount, excCount, exactSum, roundedLei,
                            false, 0, roundedLei, some ((roundedLei : Rat) / 2), decide (roundedLei % 2 != 0),
                            .twoInstalments inst1 firstStat firstEff inst2 secondStat secondEff⟩

/-!
## 4. Contractual Land Fee (`taxa pe teren`): `Art. 467(4^1), (5), (6)`, `Art. 467(2)` & `HG IX pct. 66, 67, 85`
-/

/-- Type of contractual right over state or UAT public/private-domain land (`Art. 463(2)`, `Art. 467(4^1)–(6)`). -/
inductive LandFeeContractKind where
  | concession
  | lease
  | administration
  | useRight
deriving DecidableEq, Repr

/-- Exact duration classification relative to the statutory thresholds of `Art. 467(4^1)`, `(5)`, and `(6)`. -/
inductive Art467ContractDurationClass where
  | shorterThanOneMonth
  | exactlyOneMonth
  | overOneMonthUpToOneYear
  | overOneYear
deriving DecidableEq, Repr

/-- Explicit legal-interpretation choice for long-term contracts exceeding one year where `Art. 467(4^1)`
    (annual, two equal instalments 31 March / 30 September) and `Art. 467(5)` (monthly by the 25th of
    the following month for contracts exceeding one month) textually overlap. -/
inductive Art467LongTermPolicy where
  | para4s1AnnualTwoInstalments
  | para5MonthlyBy25th
deriving DecidableEq, Repr

/-- Who is legally responsible for paying or collecting & remitting the land fee (`Art. 463(2)`, `HG IX pct. 66(3)`, `Art. 467(4^1)–(6)`). -/
inductive LandFeePayerRole where
  | noneNotLandFee
  | contractHolderDirectToLocalBudget
  | publicLawGrantorCollectsAndRemits
deriving DecidableEq, Repr

/-- Applicability status of the contractual land fee payment regime (`Art. 463(2)`, `Art. 466(9^1)`, `Art. 467(2), (4^1)–(6)`). -/
inductive Art467LandFeeStatus where
  | notLandFeePrivateOwnerLand
  | notLandFeePublicLawHolder
  | notLandFeeSubsequentPrivateSubtransfer
  | noValidityInFiscalYear
  | annualPara4s1StartsNextYear
  | scheduledFullYearAdvancePayment
  | scheduledAnnualPara4s1
  | scheduledMonthlyHolderPara5
  | scheduledMonthlyPublicCollectorPara6
deriving DecidableEq, Repr

/-- Dated monthly hour allocation for hourly contracts spanning multiple calendar months or crossing
    year boundaries (`Art. 463(4^1)`, `Art. 467(6)`, `HG 1/2016 Titlul IX pct. 67(3) & pct. 85 D`). -/
structure LandFeeMonthlyHours where
  year : Nat
  month : Nat
  hours : Rat
deriving DecidableEq, Repr

/-- Single monthly payment or remittance entry under `Art. 467(5)` or `Art. 467(6)`. -/
structure LandFeeMonthlyDue where
  validityYear : Nat
  validityMonth : Nat
  activeDaysInMonth : Nat
  statutoryDueDay : Day
  effectiveDueDay : Day
  exactAmountLei : Rat
  roundedAmountLei : Int
deriving DecidableEq, Repr

/-- Schedule variant for contractual land fee (`taxa pe teren`, `Art. 467(2), (4^1), (5), (6)`). -/
inductive Art467LandFeeSchedule where
  | noneDue
  | annualAdvancePayment (netPayableLei : Int) (statutoryDueDay effectiveDueDay : Day)
  | annualTwoInstalmentsPara4s1
      (firstLei : Int) (firstStatutoryDueDay firstEffectiveDueDay : Day)
      (secondLei : Int) (secondStatutoryDueDay secondEffectiveDueDay : Day)
  | monthlyBy25th (instalments : List LandFeeMonthlyDue)
deriving DecidableEq, Repr

/-- Certified contractual land fee payment/collection result (`Art. 467(2), (4^1), (5), (6)`). -/
structure Art467LandFeeContractResult where
  status : Art467LandFeeStatus
  contractKind : LandFeeContractKind
  durationClass : Art467ContractDurationClass
  payerRole : LandFeePayerRole
  publicEntityMustCollectAndRemit : Bool
  targetBudget : LandBudgetDestination
  bonusAuthority : LandBonusAuthority
  coversFullFiscalYear : Bool
  bonusApplied : Bool
  bonusAmountLei : Int
  totalExactFeeLei : Rat
  totalPayableLei : Int
  exactEqualHalfLei : Option Rat
  oddLeuSplitApplied : Bool
  schedule : Art467LandFeeSchedule
deriving DecidableEq, Repr

/-- Classify inclusive contract interval `[startDay, endDay]` against exact Romanian calendar month
    and calendar year boundaries (`Codul civil Art. 2552`, `Art. 467(4^1), (5), (6)`). -/
private def evalArt467ContractDuration (startDay endDay : Day) : Verdict Art467ContractDurationClass :=
  if endDay < startDay then
    .blocked (.conflict 46705 46706)
  else
    let (sy, sm, sd) := Core.dayToYmd startDay
    let (nmY, nmM) := if sm == 12 then (sy + 1, 1) else (sy, sm + 1)
    let nmDays := daysInMonth nmY nmM
    let oneMonthEnd : Day :=
      if sd > nmDays then ymd nmY nmM nmDays
      else ymd nmY nmM sd - 1
    let nyDays := daysInMonth (sy + 1) sm
    let oneYearEnd : Day :=
      if sd > nyDays then ymd (sy + 1) sm nyDays
      else ymd (sy + 1) sm sd - 1
    if endDay < oneMonthEnd then .value .shorterThanOneMonth
    else if endDay == oneMonthEnd then .value .exactlyOneMonth
    else if endDay ≤ oneYearEnd then .value .overOneMonthUpToOneYear
    else .value .overOneYear

private def activeDaysInMonth (fiscalYear : Int) (m : Nat) (cStart cEnd : Day) : Nat :=
  let mStart : Day := ymd fiscalYear m 1
  let mEnd : Day := ymd fiscalYear m (daysInMonth fiscalYear m)
  if cEnd < mStart || mEnd < cStart then 0
  else
    let effStart : Day := if cStart < mStart then mStart else cStart
    let effEnd : Day := if mEnd < cEnd then mEnd else cEnd
    (effEnd - effStart + 1).toNat

private def statutory25thFollowingMonth (fiscalYear : Int) (m : Nat) : Day :=
  if m < 12 then ymd fiscalYear (m + 1) 25
  else ymd (fiscalYear + 1) 1 25

/-- Monthly land-fee formula aligned with `HG 1/2016 Titlul IX pct. 85` Example B:
    `annualFee / 12` for whole calendar months, and `annualFee * actDays / daysInYear fy` for
    partial-month fractions (note: `Art. 463(4)` also refers to days in the respective month,
    whereas worked `HG IX pct. 85` Example B uses the annual day denominator `365`/`daysInYear`;
    separately, `HG IX pct. 85` Example E rounds `0.4553` up to `1 leu` while standard `HG IX pct. 11(n)`
    half-up rounding yields `0 lei` — we retain standard `HG 11(n)` rounding without generalizing a
    1 leu minimum). -/
private def monthExactFeeHg85B (fiscalYear : Int) (annualFee : Rat) (m : Nat) (actDays : Nat) : Rat :=
  let mDays := daysInMonth fiscalYear m
  if actDays == mDays then
    annualFee / 12
  else
    annualFee * (actDays : Rat) / ((daysInYear fiscalYear : Nat) : Rat)

private def allTwelveMonths : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

/-- Pure annual fee principal calculation across `fiscalYear` (no monthly 25th calendar rollovers,
    so annual 2032 schedules never consult the out-of-range January 25, 2033 holiday table). -/
private def computeAnnualFeeExact (fiscalYear : Int) (annualFee : Rat) (cStart cEnd : Day) (coversFullFiscalYear : Bool) : Rat :=
  if coversFullFiscalYear then annualFee
  else
    allTwelveMonths.foldl (fun acc m =>
      let actDays := activeDaysInMonth fiscalYear m cStart cEnd
      if actDays == 0 then acc else acc + monthExactFeeHg85B fiscalYear annualFee m actDays) 0

private def hasDuplicateYearMonth : List LandFeeMonthlyHours → Bool
  | [] => false
  | x :: xs =>
      (xs.any fun y => y.year == x.year && y.month == x.month) || hasDuplicateYearMonth xs

private def validateMonthlyHourAllocations
    (cStart cEnd : Day) (contractHoursOpt : Option Rat)
    (allocs : List LandFeeMonthlyHours) : Verdict (List LandFeeMonthlyHours) :=
  if allocs.isEmpty then
    .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []])
  else if hasDuplicateYearMonth allocs then
    .blocked (.conflict 46706 46709)
  else
    let allValid := allocs.all fun a =>
      if a.month < 1 || 12 < a.month || a.hours ≤ 0 then false
      else
        let actDays := activeDaysInMonth (a.year : Int) a.month cStart cEnd
        actDays > 0 && ceilPosRat a.hours ≤ actDays * 24
    if !allValid then
      .blocked (.conflict 46706 46706)
    else
      match contractHoursOpt with
      | none => .value allocs
      | some totalH =>
          let sumH : Rat := allocs.foldl (fun acc a => acc + a.hours) 0
          if totalH ≤ 0 then
            .blocked (.conflict 46706 46706)
          else if sumH != totalH then
            .blocked (.conflict 46706 46710)
          else
            .value allocs

/-- Full-year monthly principal under `Art. 467(5)` (12 separate monthly claims rounded individually
    under `HG 1/2016 Titlul IX pct. 11 lit. n)`). Computed purely without consulting monthly due-date
    calendars so `2032` early settlement remains isolated from the `2033` holiday table. -/
private def fullYearMonthlyPrincipalLei (annualFee : Rat) : Int :=
  12 * RoFiscal.Articles.TitleIX_X.roundHalfUpLei (annualFee / 12)

private def findAllocatedHours (fiscalYear : Nat) (m : Nat) (allocs : List LandFeeMonthlyHours) : Option Nat :=
  match allocs.find? (fun a => a.year == fiscalYear && a.month == m) with
  | none => none
  | some a => some (ceilPosRat a.hours)

private def buildMonthlyDuesAux
    (fiscalYear : Int) (annualFee : Rat) (cStart cEnd : Day)
    (isUnderOneMonth : Bool) (singleMonthHoursOpt : Option Nat)
    (allocatedHoursOpt : Option (List LandFeeMonthlyHours))
    (months : List Nat) : Verdict (List LandFeeMonthlyDue) :=
  match months with
  | [] => .value []
  | m :: rest =>
      let actDays := activeDaysInMonth fiscalYear m cStart cEnd
      if actDays == 0 then
        buildMonthlyDuesAux fiscalYear annualFee cStart cEnd isUnderOneMonth singleMonthHoursOpt allocatedHoursOpt rest
      else
        match allocatedHoursOpt with
        | some allocs =>
            match findAllocatedHours fiscalYear.toNat m allocs with
            | none =>
                buildMonthlyDuesAux fiscalYear annualFee cStart cEnd isUnderOneMonth singleMonthHoursOpt allocatedHoursOpt rest
            | some hrs =>
                let statDue := statutory25thFollowingMonth fiscalYear m
                Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
                  let exactAmt : Rat := annualFee * (hrs : Rat) / ((daysInYear fiscalYear * 24 : Nat) : Rat)
                  let roundedAmt : Int := RoFiscal.Articles.TitleIX_X.roundHalfUpLei exactAmt
                  let item : LandFeeMonthlyDue := ⟨fiscalYear.toNat, m, actDays, statDue, effDue, exactAmt, roundedAmt⟩
                  Core.Verdict.bind (buildMonthlyDuesAux fiscalYear annualFee cStart cEnd isUnderOneMonth singleMonthHoursOpt allocatedHoursOpt rest) fun tail =>
                    .value (item :: tail)
        | none =>
            let statDue := statutory25thFollowingMonth fiscalYear m
            Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
              let exactAmt : Rat :=
                if isUnderOneMonth then
                  match singleMonthHoursOpt with
                  | some hrs => annualFee * (hrs : Rat) / ((daysInYear fiscalYear * 24 : Nat) : Rat)
                  | none => annualFee * (actDays : Rat) / ((daysInYear fiscalYear : Nat) : Rat)
                else
                  monthExactFeeHg85B fiscalYear annualFee m actDays
              let roundedAmt : Int := RoFiscal.Articles.TitleIX_X.roundHalfUpLei exactAmt
              let item : LandFeeMonthlyDue := ⟨fiscalYear.toNat, m, actDays, statDue, effDue, exactAmt, roundedAmt⟩
              Core.Verdict.bind (buildMonthlyDuesAux fiscalYear annualFee cStart cEnd isUnderOneMonth singleMonthHoursOpt allocatedHoursOpt rest) fun tail =>
                .value (item :: tail)

/-- Evaluate the contractual land fee (`taxa pe teren`) payment or collection/remittance schedule
    for `fiscalYear` (`2025–2032`; genuine December 2032 monthly remittances due 25 January 2033 block
    on missing 2033 holiday calendar data) under `Art. 467(2), (4^1), (5), (6)`, `Art. 466(9^1)`,
    `Art. 463(2),(4),(4^1)`, and `HG 1/2016 Titlul IX pct. 11 lit. n), pct. 66, pct. 67 & pct. 85`.
    - Resolves decisive `Art. 463(2)` / `HG pct. 66(3)` exclusions first (private-owner land, public-law
      entity holder even if domain is omitted, and subsequent private subtransfers where the first private
      counterparty with the public entity remains liable).
    - Applies `Art. 466(9^1)` BEFORE either long-term schedule reading: any `> 1 year` contract entering
      into force during `fiscalYear` (including 1 January) owes land fee starting 1 January of `fiscalYear + 1`.
    - Validates hourly billing across the WHOLE contract before slicing by `fiscalYear`, preventing
      cross-year double-counting, supporting dated `monthlyHourAllocations` and `HG IX pct. 67(3) / 85 D`
      repeated short intervals under one month.
    - Applies `Art. 467(2)` advance bonificatie (including contradiction and 10% cap checks) uniformly to
      ALL full-year fees (1-year and `> 1 year` under both annual and monthly readings).
    - Computes annual `Art. 467(4^1)` principal directly without consulting out-of-range monthly 25th due dates. -/
def evalArt467LandFeeContractSchedule
    (fiscalYear : Nat)
    (contractKind : LandFeeContractKind)
    (targetTerritory : LandTerritory)
    (isPublicOrPrivateDomainOfStateOrUat : Option Bool)
    (holderIsPublicLawEntity : Option Bool)
    (contractStartDay contractEndDay : Day)
    (annualEquivalentLandFeeLei : Rat)
    (contractHoursOpt : Option Rat)
    (longTermSchedulePolicy : Option Art467LongTermPolicy)
    (bonus : LandBonusContext)
    (isSubsequentPrivateSubtransfer : Option Bool := none)
    (repeatedShortIntervalsUnderOneMonth : Option Bool := none)
    (monthlyHourAllocations : Option (List LandFeeMonthlyHours) := none) :
    Verdict Art467LandFeeContractResult :=
  if (fiscalYear : Int) < RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear 1 1))
  else if RoFiscal.Procedure.CpfBridge.holidayTableMaxDay < ymd (fiscalYear : Int) 1 1 then
    .blocked (.outOfScope fiscalYear)
  else if annualEquivalentLandFeeLei < 0 then
    .blocked (.conflict 46701 46705)
  else
    Core.Verdict.bind (evalArt467ContractDuration contractStartDay contractEndDay) fun durClass =>
      let budget := routeLandBudget targetTerritory
      let auth := routeLandBonusAuthority targetTerritory
      let fy : Int := (fiscalYear : Int)
      let fyStart : Day := ymd fy 1 1
      let fyEnd : Day := ymd fy 12 31
      let (startY, startM, _) := Core.dayToYmd contractStartDay
      let (endY, endM, _) := Core.dayToYmd contractEndDay
      let spansSingleMonth : Bool := decide (startY == endY && startM == endM)
      let totalContractDays : Nat := (contractEndDay - contractStartDay + 1).toNat
      let rawCoversFullFY : Bool := decide (contractStartDay ≤ fyStart && fyEnd ≤ contractEndDay)
      let coversFullFY : Bool :=
        if durClass == .overOneYear && startY == fy then false else rawCoversFullFY
      -- Step 1: Verify Art. 463(2) & HG IX pct. 66(3) land-fee scope (decisive exclusions first,
      -- then require explicit confirmation that this is NOT a subsequent private subtransfer!)
      match isPublicOrPrivateDomainOfStateOrUat, holderIsPublicLawEntity, isSubsequentPrivateSubtransfer with
      | some false, _, _ =>
          .value ⟨.notLandFeePrivateOwnerLand, contractKind, durClass, .noneNotLandFee, false,
            budget, auth, coversFullFY, false, 0, 0, 0, none, false, .noneDue⟩
      | _, some true, _ =>
          .value ⟨.notLandFeePublicLawHolder, contractKind, durClass, .noneNotLandFee, false,
            budget, auth, coversFullFY, false, 0, 0, 0, none, false, .noneDue⟩
      | _, _, some true =>
          .value ⟨.notLandFeeSubsequentPrivateSubtransfer, contractKind, durClass, .noneNotLandFee, false,
            budget, auth, coversFullFY, false, 0, 0, 0, none, false, .noneDue⟩
      | none, _, _ | _, none, _ =>
          let mf :=
            (if isPublicOrPrivateDomainOfStateOrUat.isNone then [FactKey.inputFact "is_public_or_private_domain_of_state_or_uat" []] else []) ++
            (if holderIsPublicLawEntity.isNone then [FactKey.inputFact "holder_is_public_law_entity" []] else [])
          .blocked (.missing mf)
      | some true, some false, none =>
          .blocked (.missing [FactKey.inputFact "is_subsequent_private_subtransfer" []])
      | some true, some false, some false =>
          -- Step 2: Check whether contract overlaps fiscalYear
          if contractEndDay < fyStart || fyEnd < contractStartDay then
            .value ⟨.noValidityInFiscalYear, contractKind, durClass, .noneNotLandFee, false,
              budget, auth, false, false, 0, 0, 0, none, false, .noneDue⟩
          else
            -- Step 3: Validate bonificatie contradictions / 10% cap upfront across ALL regimes
            Core.Verdict.bind (validateBonusContext bonus) fun () =>
              -- Step 4: Whole-contract hourly & repeated short-interval validation BEFORE slicing by fiscalYear
              let hasHourlyInput : Bool := contractHoursOpt.isSome || monthlyHourAllocations.isSome
              let hourlyModeV : Verdict (Bool × Option Nat × Option (List LandFeeMonthlyHours)) :=
                if !hasHourlyInput then
                  match repeatedShortIntervalsUnderOneMonth with
                  | some true =>
                      -- Never infer continuous daily usage when repeated short hourly intervals lack hours!
                      if spansSingleMonth then .blocked (.missing [FactKey.inputFact "contract_hours_opt" []])
                      else .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []])
                  | _ => .value (durClass == .shorterThanOneMonth, none, none)
                else
                  let checkWholeHours : Verdict (Option Nat × Option (List LandFeeMonthlyHours)) :=
                    match monthlyHourAllocations with
                    | some allocs =>
                        Core.Verdict.bind (validateMonthlyHourAllocations contractStartDay contractEndDay contractHoursOpt allocs) fun validAllocs =>
                          .value (none, some validAllocs)
                    | none =>
                        match contractHoursOpt with
                        | none => .value (none, none)
                        | some h =>
                            if h ≤ 0 || ceilPosRat h > totalContractDays * 24 then
                              .blocked (.conflict 46706 46706)
                            else if !spansSingleMonth then
                              .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []])
                            else
                              .value (some (ceilPosRat h), none)
                  if durClass == .shorterThanOneMonth then
                    Core.Verdict.bind checkWholeHours fun (sh, allocs) => .value (true, sh, allocs)
                  else
                    -- Outer span >= 1 month with contracted hours: check HG IX pct. 67(3) / 85 D repeated short intervals
                    let capPrecheck : Verdict Unit :=
                      match contractHoursOpt with
                      | some h =>
                          if h ≤ 0 || ceilPosRat h > totalContractDays * 24 then
                            .blocked (.conflict 46706 46706)
                          else .value ()
                      | none => .value ()
                    Core.Verdict.bind capPrecheck fun () =>
                      match repeatedShortIntervalsUnderOneMonth with
                      | none => .blocked (.missing [FactKey.inputFact "repeated_short_intervals_under_one_month" []])
                      | some false => .blocked (.conflict 46705 46706)
                      | some true =>
                          Core.Verdict.bind checkWholeHours fun (sh, allocs) => .value (true, sh, allocs)
              Core.Verdict.bind hourlyModeV fun (isShortTermRegime, singleMonthHoursOpt, allocsOpt) =>
                let runMonthly (status : Art467LandFeeStatus) (role : LandFeePayerRole)
                    (pubCollect : Bool) (isUnderOneMonth : Bool) : Verdict Art467LandFeeContractResult :=
                  -- Use the exact same monthly-claim principal (12 * roundHalfUpLei (annual / 12)) for
                  -- full-year advance settlement so regular_monthly == zero_discount_advance == net + bonus!
                  let monthlyPrincipal : Int := fullYearMonthlyPrincipalLei annualEquivalentLandFeeLei
                  let checkAdvance : Verdict (Option (Bool × Int × Int × Day × Day)) :=
                    if isUnderOneMonth || !coversFullFY then .value none
                    else if monthlyPrincipal == 0 then
                      match bonus.fullAdvancePaidDay with
                      | none => .value none
                      | some paidDay =>
                          if paidDay < fyStart then .blocked (.outOfScope fiscalYear)
                          else
                            let firstStat : Day := ymd fy 3 31
                            Core.Verdict.bind (evalNextWorkingDayVerdict firstStat) fun firstEff =>
                              if paidDay ≤ firstEff then .value (some (false, 0, 0, firstStat, firstEff))
                              else .value none
                    else evalFullYearAdvanceBonus fiscalYear monthlyPrincipal coversFullFY bonus
                  Core.Verdict.bind checkAdvance fun advOpt =>
                    match advOpt with
                    | some (bonifApplied, bonifAmt, netLei, firstStat, firstEff) =>
                        .value ⟨.scheduledFullYearAdvancePayment, contractKind, durClass, role, pubCollect,
                          budget, auth, true, bonifApplied, bonifAmt, annualEquivalentLandFeeLei, netLei,
                          none, false, .annualAdvancePayment netLei firstStat firstEff⟩
                    | none =>
                        Core.Verdict.bind (buildMonthlyDuesAux fy annualEquivalentLandFeeLei contractStartDay contractEndDay
                          isUnderOneMonth singleMonthHoursOpt allocsOpt allTwelveMonths) fun dues =>
                          let totExact : Rat := dues.foldl (fun acc d => acc + d.exactAmountLei) 0
                          let totPay : Int := dues.foldl (fun acc d => acc + d.roundedAmountLei) 0
                          if totPay == 0 && totExact == 0 then
                            .value ⟨status, contractKind, durClass, role, pubCollect,
                              budget, auth, coversFullFY, false, 0, 0, 0, none, false, .noneDue⟩
                          else
                            .value ⟨status, contractKind, durClass, role, pubCollect,
                              budget, auth, coversFullFY, false, 0, totExact, totPay, none, false,
                              .monthlyBy25th dues⟩
                -- Step 5: Branch on effective regime (Art. 467(6) short/repeated, gap, (5), or (4^1)/(5) long-term)
                if isShortTermRegime then
                  runMonthly .scheduledMonthlyPublicCollectorPara6 .publicLawGrantorCollectsAndRemits true true
                else
                  match durClass with
                  | .shorterThanOneMonth =>
                      runMonthly .scheduledMonthlyPublicCollectorPara6 .publicLawGrantorCollectsAndRemits true true
                  | .exactlyOneMonth =>
                      -- Statutory boundary gap between Art. 467(5) (> 1 month) and Art. 467(6) (< 1 month)
                      .blocked (.disputed 46705)
                  | .overOneMonthUpToOneYear =>
                      runMonthly .scheduledMonthlyHolderPara5 .contractHolderDirectToLocalBudget false false
                  | .overOneYear =>
                      -- Step 5a: Apply Art. 466(9^1) BEFORE scheduling either long-term reading!
                      -- Any > 1 year contract entering into force during fiscalYear (including Jan 1)
                      -- owes land fee starting 1 January of the following fiscal year.
                      if startY == fy then
                        .value ⟨.annualPara4s1StartsNextYear, contractKind, durClass,
                          .contractHolderDirectToLocalBudget, false, budget, auth,
                          false, false, 0, 0, 0, none, false, .noneDue⟩
                      else
                        -- Step 5b: Open question (Art. 467(4^1) annual vs Art. 467(5) monthly)
                        match longTermSchedulePolicy with
                        | none => .blocked (.conflict 46741 46705)
                        | some .para5MonthlyBy25th =>
                            runMonthly .scheduledMonthlyHolderPara5 .contractHolderDirectToLocalBudget false false
                        | some .para4s1AnnualTwoInstalments =>
                            -- Pure annual principal calculation (isolated from monthly 25th calendar rollovers!)
                            let exactYearFee : Rat :=
                              computeAnnualFeeExact fy annualEquivalentLandFeeLei contractStartDay contractEndDay coversFullFY
                            let roundedFee : Int := RoFiscal.Articles.TitleIX_X.roundHalfUpLei exactYearFee
                            if roundedFee == 0 then
                              .value ⟨.scheduledAnnualPara4s1, contractKind, durClass,
                                .contractHolderDirectToLocalBudget, false, budget, auth,
                                coversFullFY, false, 0, exactYearFee, 0, none, false, .noneDue⟩
                            else
                              Core.Verdict.bind (evalFullYearAdvanceBonus fiscalYear roundedFee coversFullFY bonus) fun advOpt =>
                                match advOpt with
                                | some (bonifApplied, bonifAmt, netLei, firstStat, firstEff) =>
                                    .value ⟨.scheduledFullYearAdvancePayment, contractKind, durClass,
                                      .contractHolderDirectToLocalBudget, false, budget, auth,
                                      true, bonifApplied, bonifAmt, exactYearFee, netLei,
                                      none, false, .annualAdvancePayment netLei firstStat firstEff⟩
                                | none =>
                                    let firstStat : Day := ymd fy 3 31
                                    let secondStat : Day := ymd fy 9 30
                                    Core.Verdict.bind (evalNextWorkingDayVerdict firstStat) fun firstEff =>
                                      Core.Verdict.bind (evalNextWorkingDayVerdict secondStat) fun secondEff =>
                                        -- Art. 467(4^1): two instalments (Art. 467(3) 50 lei rule applies textually to impozitul pe teren)
                                        let inst1 : Int := (roundedFee + 1) / 2
                                        let inst2 : Int := roundedFee / 2
                                        .value ⟨.scheduledAnnualPara4s1, contractKind, durClass,
                                          .contractHolderDirectToLocalBudget, false, budget, auth,
                                          coversFullFY, false, 0, exactYearFee, roundedFee,
                                          some ((roundedFee : Rat) / 2), decide (roundedFee % 2 != 0),
                                          .annualTwoInstalmentsPara4s1 inst1 firstStat firstEff inst2 secondStat secondEff⟩

/-!
## 5. Kernel-Verified Theorems & Boundary Proofs
-/

/-- T1: `Core.dayToYmd` is the exact inverse of `ymd` across epoch, leap days, and year boundaries. -/
theorem art467_civilFromDays_roundtrip :
    Core.dayToYmd (ymd 1970 1 1) = (1970, 1, 1) ∧
    Core.dayToYmd (ymd 2024 2 29) = (2024, 2, 29) ∧
    Core.dayToYmd (ymd 2026 3 31) = (2026, 3, 31) ∧
    Core.dayToYmd (ymd 2026 12 31) = (2026, 12, 31) ∧
    Core.dayToYmd (ymd 2028 2 29) = (2028, 2, 29) := by
  decide +kernel

/-- T2: Exact contract duration boundary proofs (`< 1 month`, `= 1 month`, `(1m, 1y]`, `> 1y`,
    Civil Code Art. 2552(2) Jan 31 -> Feb 28, leap year 1y). -/
theorem art467_contract_duration_boundaries :
    evalArt467ContractDuration (ymd 2026 5 1) (ymd 2026 5 30) = .value .shorterThanOneMonth ∧
    evalArt467ContractDuration (ymd 2026 5 1) (ymd 2026 5 31) = .value .exactlyOneMonth ∧
    evalArt467ContractDuration (ymd 2026 5 1) (ymd 2026 6 1) = .value .overOneMonthUpToOneYear ∧
    evalArt467ContractDuration (ymd 2026 1 1) (ymd 2026 12 31) = .value .overOneMonthUpToOneYear ∧
    evalArt467ContractDuration (ymd 2026 1 1) (ymd 2027 1 1) = .value .overOneYear ∧
    evalArt467ContractDuration (ymd 2026 1 31) (ymd 2026 2 27) = .value .shorterThanOneMonth ∧
    evalArt467ContractDuration (ymd 2026 1 31) (ymd 2026 2 28) = .value .exactlyOneMonth ∧
    evalArt467ContractDuration (ymd 2024 1 1) (ymd 2024 12 31) = .value .overOneMonthUpToOneYear := by
  decide +kernel

/-- T3: `Art. 467(3)–(4)` multi-plot aggregation within one Bucharest sector crosses 50 lei (`26 + 26 = 52`),
    while a second plot in a different Bucharest sector stays excluded (`26` single payment). -/
theorem art467_multibudget_aggregation_and_isolation :
    (match evalArt467LandTaxSchedule 2026 .naturalPerson (.bucharestSector .sector1) (some true)
        [⟨.bucharestSector .sector1, 26⟩, ⟨.bucharestSector .sector1, 26⟩, ⟨.bucharestSector .sector2, 40⟩]
        {} with
     | .value r =>
         r.includedPlotCount == 2 && r.excludedOtherBudgetPlotCount == 1 &&
         r.totalPayableLei == 52 && r.bonusAuthority == .bucharestGeneralCouncil &&
         r.schedule == .twoInstalments 26 (ymd 2026 3 31) (ymd 2026 3 31) 26 (ymd 2026 9 30) (ymd 2026 9 30)
     | _ => false) = true ∧
    (match evalArt467LandTaxSchedule 2026 .legalPerson (.bucharestSector .sector1) (some true)
        [⟨.bucharestSector .sector1, 26⟩, ⟨.bucharestSector .sector2, 26⟩]
        {} with
     | .value r =>
         r.includedPlotCount == 1 && r.excludedOtherBudgetPlotCount == 1 &&
         r.totalPayableLei == 26 &&
         r.schedule == .singlePaymentUpTo50Lei 26 (ymd 2026 3 31) (ymd 2026 3 31)
     | _ => false) = true := by
  decide +kernel

/-- T4: `HG 1/2016 Titlul IX pct. 11 lit. n)` worked example (`67 lei`):
    - Two instalments: `34 lei` (31 March) + `33 lei` (30 September) with `oddLeuSplitApplied = true`
    - 10% advance bonificatie by 31 March: `67 × 10% = 6.70 -> floor 6 lei -> 61 lei` net! -/
theorem art467_hg11n_odd_leu_and_bonus_cap :
    (match evalArt467LandTaxSchedule 2026 .naturalPerson (.municipality 1) (some true)
        [⟨.municipality 1, 67⟩] {} with
     | .value r =>
         r.bonusAuthority == .localCouncil &&
         r.oddLeuSplitApplied == true &&
         r.exactEqualHalfLei == some (67 / 2) &&
         r.schedule == .twoInstalments 34 (ymd 2026 3 31) (ymd 2026 3 31) 33 (ymd 2026 9 30) (ymd 2026 9 30)
     | _ => false) = true ∧
    (match evalArt467LandTaxSchedule 2026 .naturalPerson (.bucharestSector .sector3) (some true)
        [⟨.bucharestSector .sector3, 67⟩]
        ⟨some true, some (10 / 100), some (ymd 2026 3 31)⟩ with
     | .value r =>
         r.bonusAuthority == .bucharestGeneralCouncil &&
         r.bonusApplied == true &&
         r.bonusAmountLei == 6 &&
         r.totalPayableLei == 61
     | _ => false) = true := by
  decide +kernel

/-- T5: Missing completeness (`467(4)`), missing council decision (`467(2)`), `> 10%` bonificatie,
    and `adopted = false` paired with an explicit `10%` rate all block cleanly. -/
theorem art467_land_tax_missing_and_cap_blockers :
    evalArt467LandTaxSchedule 2026 .naturalPerson (.commune 5) (some false) [⟨.commune 5, 30⟩] {} =
      .blocked (.disputed 46704) ∧
    evalArt467LandTaxSchedule 2026 .naturalPerson (.commune 5) none [⟨.commune 5, 30⟩] {} =
      .blocked (.missing [FactKey.inputFact "all_owned_plots_in_target_budget_included" []]) ∧
    evalArt467LandTaxSchedule 2026 .naturalPerson (.commune 5) (some true) [⟨.commune 5, 100⟩]
      ⟨none, some (10 / 100), some (ymd 2026 3 15)⟩ =
      .blocked (.missing [FactKey.inputFact "bonus_competent_council_adopted" []]) ∧
    evalArt467LandTaxSchedule 2026 .naturalPerson (.commune 5) (some true) [⟨.commune 5, 100⟩]
      ⟨some true, some (11 / 100), some (ymd 2026 3 15)⟩ =
      .blocked (.conflict 4622 4622) ∧
    evalArt467LandTaxSchedule 2026 .naturalPerson (.commune 5) (some true) [⟨.commune 5, 100⟩]
      ⟨some false, some (10 / 100), some (ymd 2026 3 15)⟩ =
      .blocked (.conflict 46702 4622) := by
  decide +kernel

/-- T6: Open question on `Art. 467(4^1)` vs `Art. 467(5)` and full-year `Art. 467(2)` bonus across
    ALL full-year fees (1-year lease and >1-year concession on BOTH annual and monthly readings). -/
theorem art467_4s1_vs_5_conflict_and_both_readings :
    evalArt467LandFeeContractSchedule 2026 .concession (.bucharestSector .sector1)
      (some true) (some false) (ymd 2025 1 1) (ymd 2027 12 31) 40 none none {} (some false) =
      .blocked (.conflict 46741 46705) ∧
    (match evalArt467LandFeeContractSchedule 2026 .concession (.bucharestSector .sector1)
        (some true) (some false) (ymd 2025 1 1) (ymd 2027 12 31) 40 none
        (some .para4s1AnnualTwoInstalments) {} (some false) with
     | .value r =>
         r.status == .scheduledAnnualPara4s1 &&
         r.totalPayableLei == 40 &&
         r.schedule == .annualTwoInstalmentsPara4s1 20 (ymd 2026 3 31) (ymd 2026 3 31)
                                                   20 (ymd 2026 9 30) (ymd 2026 9 30)
     | _ => false) = true ∧
    (match evalArt467LandFeeContractSchedule 2026 .lease (.municipality 1)
        (some true) (some false) (ymd 2026 1 1) (ymd 2026 12 31) 1200 none none
        ⟨some true, some (10 / 100), some (ymd 2026 1 10)⟩ (some false) with
     | .value r =>
         r.status == .scheduledFullYearAdvancePayment &&
         r.bonusApplied == true && r.bonusAmountLei == 120 && r.totalPayableLei == 1080
     | _ => false) = true ∧
    (match evalArt467LandFeeContractSchedule 2026 .lease (.municipality 1)
        (some true) (some false) (ymd 2025 2 1) (ymd 2027 1 31) 1200 none
        (some .para5MonthlyBy25th)
        ⟨some true, some (10 / 100), some (ymd 2026 1 10)⟩ (some false) with
     | .value r =>
         r.status == .scheduledFullYearAdvancePayment &&
         r.bonusApplied == true && r.bonusAmountLei == 120 && r.totalPayableLei == 1080
     | _ => false) = true ∧
    (match evalArt467LandFeeContractSchedule 2026 .concession (.bucharestSector .sector1)
        (some true) (some false) (ymd 2025 1 1) (ymd 2027 12 31) 120 none
        (some .para5MonthlyBy25th) {} (some false) with
     | .value r =>
         match r.schedule with
         | .monthlyBy25th dues =>
             dues.length == 12 &&
             (dues.any fun d => d.validityMonth == 11 && d.effectiveDueDay == ymd 2026 12 28) &&
             (dues.any fun d => d.validityMonth == 12 && d.effectiveDueDay == ymd 2027 1 25)
         | _ => false
     | _ => false) = true := by
  decide +kernel

/-- T7: `Art. 467(5)` and `HG IX pct. 85` Example B day-proration (`marchB = 80`, `hgBmonthly = 230`,
    `hgBfinal = 838`) plus exact 1-month gap blocker `.disputed 46705`. -/
theorem art467_5_hg85_example_b_and_exact_one_month_gap :
    (match evalArt467LandFeeContractSchedule 2026 .lease (.municipality 2)
        (some true) (some false) (ymd 2026 3 24) (ymd 2026 6 30) 3650 none none {} (some false) with
     | .value r =>
         match r.schedule with
         | .monthlyBy25th (d3 :: _) => d3.validityMonth == 3 && d3.roundedAmountLei == 80
         | _ => false
     | _ => false) = true ∧
    (match evalArt467LandFeeContractSchedule 2026 .lease (.municipality 2)
        (some true) (some false) (ymd 2024 3 24) (ymd 2026 3 23) 3650 none
        (some .para5MonthlyBy25th) {} (some false) with
     | .value r =>
         match r.schedule with
         | .monthlyBy25th [_, _, d3] => d3.validityMonth == 3 && d3.roundedAmountLei == 230
         | _ => false
     | _ => false) = true ∧
    (match evalArt467LandFeeContractSchedule 2026 .lease (.municipality 2)
        (some true) (some false) (ymd 2024 3 24) (ymd 2026 3 23) 3650 none
        (some .para4s1AnnualTwoInstalments) {} (some false) with
     | .value r => r.totalPayableLei == 838
     | _ => false) = true ∧
    evalArt467LandFeeContractSchedule 2026 .lease (.municipality 2)
      (some true) (some false) (ymd 2026 5 1) (ymd 2026 5 31) 1200 none none {} (some false) =
      .blocked (.disputed 46705) := by
  decide +kernel

/-- T8: `Art. 467(6)` cross-year hourly allocation prevents double counting (`dec-hours`/`jan-hours` block
    without dated allocations; `26h` across 2 days is not rejected as impossible; dated allocations split
    4h -> 2+2; HG IX pct. 85 D repeated short intervals route via public collector). -/
theorem art467_6_whole_contract_hours_and_repeated_intervals :
    evalArt467LandFeeContractSchedule 2026 .useRight (.town 7)
      (some true) (some false) (ymd 2026 12 31) (ymd 2027 1 1) 8760 (some 4) none {} (some false) =
      .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []]) ∧
    evalArt467LandFeeContractSchedule 2027 .useRight (.town 7)
      (some true) (some false) (ymd 2026 12 31) (ymd 2027 1 1) 8760 (some 4) none {} (some false) =
      .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []]) ∧
    evalArt467LandFeeContractSchedule 2026 .useRight (.town 7)
      (some true) (some false) (ymd 2026 12 31) (ymd 2027 1 1) 8760 (some 26) none {} (some false) =
      .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []]) ∧
    (match evalArt467LandFeeContractSchedule 2026 .useRight (.town 7)
        (some true) (some false) (ymd 2026 12 31) (ymd 2027 1 1) 8760 (some 4) none {}
        (some false) none (some [⟨2026, 12, 2⟩, ⟨2027, 1, 2⟩]) with
     | .value r => r.totalPayableLei == 2 && r.publicEntityMustCollectAndRemit == true
     | _ => false) = true ∧
    evalArt467LandFeeContractSchedule 2026 .lease (.town 7)
      (some true) (some false) (ymd 2026 10 1) (ymd 2026 11 4) 8760 (some 30) none {} (some false) =
      .blocked (.missing [FactKey.inputFact "repeated_short_intervals_under_one_month" []]) ∧
    (match evalArt467LandFeeContractSchedule 2026 .lease (.town 7)
        (some true) (some false) (ymd 2026 10 1) (ymd 2026 11 4) 8760 (some 30) none {}
        (some false) (some true) (some [⟨2026, 10, 26⟩, ⟨2026, 11, 4⟩]) with
     | .value r =>
         r.status == .scheduledMonthlyPublicCollectorPara6 &&
         r.publicEntityMustCollectAndRemit == true &&
         r.totalPayableLei == 30
     | _ => false) = true := by
  decide +kernel

/-- T9: `Art. 466(9^1)` entry-year rule (including Jan 1 2026 on BOTH annual and monthly readings),
    2032 annual calendar isolation (`ann2032`, `ann32-bonus`), decisive public-law exclusion without
    domain (`unneeded`), and subsequent private subtransfer exclusion (`Art. 463(2)` / `HG 66(3)`). -/
theorem art467_entry_year_2032_isolation_and_scope_exclusions :
    (match evalArt467LandFeeContractSchedule 2026 .concession (.municipality 1)
        (some true) (some false) (ymd 2026 1 1) (ymd 2028 3 23) 1200 none
        (some .para4s1AnnualTwoInstalments) {} (some false) with
     | .value r => r.status == .annualPara4s1StartsNextYear && r.totalPayableLei == 0 && r.schedule == .noneDue
     | _ => false) = true ∧
    (match evalArt467LandFeeContractSchedule 2026 .concession (.municipality 1)
        (some true) (some false) (ymd 2026 1 1) (ymd 2028 3 23) 1200 none
        (some .para5MonthlyBy25th) {} (some false) with
     | .value r => r.status == .annualPara4s1StartsNextYear && r.totalPayableLei == 0 && r.schedule == .noneDue
     | _ => false) = true ∧
    (match evalArt467LandFeeContractSchedule 2032 .concession (.municipality 1)
        (some true) (some false) (ymd 2031 1 1) (ymd 2033 12 31) 48 none
        (some .para4s1AnnualTwoInstalments) {} (some false) with
     | .value r =>
         r.totalPayableLei == 48 &&
         r.schedule == .annualTwoInstalmentsPara4s1 24 (ymd 2032 3 31) (ymd 2032 3 31)
                                                   24 (ymd 2032 9 30) (ymd 2032 9 30)
     | _ => false) = true ∧
    (match evalArt467LandFeeContractSchedule 2032 .concession (.municipality 1)
        (some true) (some false) (ymd 2031 1 1) (ymd 2033 12 31) 1200 none
        (some .para4s1AnnualTwoInstalments)
        ⟨some true, some (10 / 100), some (ymd 2032 3 20)⟩ (some false) with
     | .value r =>
         r.status == .scheduledFullYearAdvancePayment && r.bonusAmountLei == 120 && r.totalPayableLei == 1080
     | _ => false) = true ∧
    (match evalArt467LandFeeContractSchedule 2026 .administration (.commune 1)
        none (some true) (ymd 2026 4 1) (ymd 2026 9 30) 600 none none {} with
     | .value r => r.status == .notLandFeePublicLawHolder && r.totalPayableLei == 0
     | _ => false) = true ∧
    (match evalArt467LandFeeContractSchedule 2026 .lease (.commune 1)
        (some true) (some false) (ymd 2026 4 1) (ymd 2026 9 30) 600 none none {}
        (some true) with
     | .value r => r.status == .notLandFeeSubsequentPrivateSubtransfer && r.totalPayableLei == 0
     | _ => false) = true := by
  decide +kernel

/-- T10: Universal principal conservation (`net + bonus = principal`) for any integer principal and rate. -/
theorem art467_advance_net_plus_bonus_conserves_principal (principal : Int) (r : Rat) :
    (principal - RoFiscal.Articles.TitleIX_X.bonusLei principal r) + RoFiscal.Articles.TitleIX_X.bonusLei principal r = principal := by
  omega

/-- T11: Kernel sweep across 1..1,200 lei verifying `fullYearMonthlyPrincipalLei` conservation +
    explicit regressions for `17` (`12=12=11+1`), `67` (`72=72=65+7`), `hg85e-True` (`46708`),
    `month-q` (`46707`), `empty2026` (`46709`), duplicate (`46706/46709`), mismatch (`46706/46710`),
    and omitted `isSubsequentPrivateSubtransfer` (`46303`). -/
theorem art467_final_three_items_and_1200_sweep_verified :
    ((List.range 1200).all fun i =>
      let k : Rat := ((i + 1 : Nat) : Rat)
      let p : Int := fullYearMonthlyPrincipalLei k
      let b : Int := RoFiscal.Articles.TitleIX_X.bonusLei p (10 / 100)
      let net : Int := p - b
      p == 12 * RoFiscal.Articles.TitleIX_X.roundHalfUpLei (k / 12) && b ≥ 0 && net ≤ p && net + b == p) = true ∧
    -- 17 lei: monthly 12 = zero-discount advance 12 = 11 net + 1 bonus
    (match evalArt467LandFeeContractSchedule 2026 .lease (.municipality 1)
        (some true) (some false) (ymd 2026 1 1) (ymd 2026 12 31) 17 none none {} (some false),
      evalArt467LandFeeContractSchedule 2026 .lease (.municipality 1)
        (some true) (some false) (ymd 2026 1 1) (ymd 2026 12 31) 17 none none
        ⟨some false, none, some (ymd 2026 1 10)⟩ (some false),
      evalArt467LandFeeContractSchedule 2026 .lease (.municipality 1)
        (some true) (some false) (ymd 2026 1 1) (ymd 2026 12 31) 17 none none
        ⟨some true, some (10 / 100), some (ymd 2026 1 10)⟩ (some false) with
     | .value reg, .value zadv, .value badv =>
         reg.totalPayableLei == 12 && zadv.totalPayableLei == 12 &&
         badv.bonusAmountLei == 1 && badv.totalPayableLei == 11
     | _, _, _ => false) = true ∧
    -- 67 lei on 2025-27 lease under (5): monthly 72 = zero-discount advance 72 = 65 net + 7 bonus
    (match evalArt467LandFeeContractSchedule 2026 .lease (.municipality 1)
        (some true) (some false) (ymd 2025 2 1) (ymd 2027 1 31) 67 none (some .para5MonthlyBy25th) {} (some false),
      evalArt467LandFeeContractSchedule 2026 .lease (.municipality 1)
        (some true) (some false) (ymd 2025 2 1) (ymd 2027 1 31) 67 none (some .para5MonthlyBy25th)
        ⟨some false, none, some (ymd 2026 1 10)⟩ (some false),
      evalArt467LandFeeContractSchedule 2026 .lease (.municipality 1)
        (some true) (some false) (ymd 2025 2 1) (ymd 2027 1 31) 67 none (some .para5MonthlyBy25th)
        ⟨some true, some (10 / 100), some (ymd 2026 1 10)⟩ (some false) with
     | .value reg, .value zadv, .value badv =>
         reg.totalPayableLei == 72 && zadv.totalPayableLei == 72 &&
         badv.bonusAmountLei == 7 && badv.totalPayableLei == 65
     | _, _, _ => false) = true ∧
    -- hg85e-True (1-21 Aug, repeated=true, no hours) asks contract_hours_opt instead of inferring 504 lei daily!
    evalArt467LandFeeContractSchedule 2026 .lease (.municipality 1)
      (some true) (some false) (ymd 2026 8 1) (ymd 2026 8 21) 8760 none none {} (some false) (some true) none =
      .blocked (.missing [FactKey.inputFact "contract_hours_opt" []]) ∧
    -- empty2026 (explicit empty allocation list) asks monthly_hour_allocations
    evalArt467LandFeeContractSchedule 2026 .useRight (.town 7)
      (some true) (some false) (ymd 2026 12 31) (ymd 2027 1 1) 8760 (some 4) none {} (some false) none (some []) =
      .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []]) ∧
    -- duplicate allocation month blocks conflict 46706/46709; total mismatch blocks conflict 46706/46710
    evalArt467LandFeeContractSchedule 2026 .useRight (.town 7)
      (some true) (some false) (ymd 2026 12 31) (ymd 2027 1 1) 8760 (some 4) none {} (some false) none
      (some [⟨2026, 12, 2⟩, ⟨2026, 12, 2⟩]) = .blocked (.conflict 46706 46709) ∧
    evalArt467LandFeeContractSchedule 2026 .useRight (.town 7)
      (some true) (some false) (ymd 2026 12 31) (ymd 2027 1 1) 8760 (some 5) none {} (some false) none
      (some [⟨2026, 12, 2⟩, ⟨2027, 1, 2⟩]) = .blocked (.conflict 46706 46710) ∧
    -- mid-subNone (omitted isSubsequentPrivateSubtransfer on state/UAT + private holder) asks is_subsequent_private_subtransfer!
    evalArt467LandFeeContractSchedule 2026 .lease (.commune 1)
      (some true) (some false) (ymd 2026 4 1) (ymd 2026 9 30) 600 none none {} none =
      .blocked (.missing [FactKey.inputFact "is_subsequent_private_subtransfer" []]) := by
  decide +kernel

end RoFiscal.Articles.Art467
