-- ABOUTME: Audited Gold formalization of Fiscal Code Article 60 (Titlul IV — Scutiri, 10 Dec 2026 snapshot).
-- ABOUTME: Covers Art. 60 pct. 1 disability exemptions & Art. 122(5) activity-bounded proration, pct. 3 R&D gross budget caps & repealed pct. 2/4/5/7, pct. 6 prosumers (<=27 kW/site), and the pct. 1(e)/Art. 111(6^3) open question.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.List
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05

namespace RoFiscal.Articles.Art60

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (7 Active Title IV `T05` Statutory Nodes + Repealed `Art. 60^1` Sentinel)

Pins `Art. 60`, `Art. 66`, `Art. 111(3)`, `Art. 111(6^1)-(6^3)`, and `Art. 122(5)`
against `RoFiscal.Generated.CF.T05.tree`, and confirms `Art. 60^1` is repealed.
-/

private def art60_t05_cites : List Cite := [
  { art :=  6000, para :=   0, textSha := 0x93cb3740439d6d23488b68766e9ff548704909ba1d89a5aceb2f86c946770531 }, -- Art. 60
  { art :=  6600, para :=   0, textSha := 0xebc6590b0298d28a7b3da41d26d2c419c56987a5889ed14ebf17c02e39606aa8 }, -- Art. 66
  { art := 11100, para := 300, textSha := 0x6cd58d647d0f65c7568cd3545d37f310f65e5f5ca0ff5f400a402f9dc048a63e }, -- Art. 111(3)
  { art := 11100, para := 601, textSha := 0xcb39e4404e491b9c09c61b3ed4eaec46b6c1c5145fa8b0ab4258fa993137c5bf }, -- Art. 111(6^1)
  { art := 11100, para := 602, textSha := 0xbf2a5094e489c2be73bde8862321df5f78a95156e4ca6df3661dc8e8cd1895cf }, -- Art. 111(6^2)
  { art := 11100, para := 603, textSha := 0xff4951968bd086ee5b564d2deb31a6040e0d88ef12f0357ade13e8ff8521cba4 }, -- Art. 111(6^3)
  { art := 12200, para := 500, textSha := 0x2b85a07c79b004096b683a6d7b3f49fd28b90a79e8aae6cf890132656f0db959 }  -- Art. 122(5)
]

theorem art60_cites_count :
    art60_t05_cites.length = 7 := by
  decide +kernel

theorem art60_cites_fresh :
    art60_t05_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true ∧
    (match RoFiscal.Generated.CF.T05.tree.find 6001 with | some a => a.repealed | none => false) = true := by
  decide +kernel

theorem art60_cites_catches_single_bit_mutation :
    Corpus.citeFresh RoFiscal.Generated.CF.T05.tree
      { art := 6000, para := 0
        textSha := 0x93cb3740439d6d23488b68766e9ff548704909ba1d89a5aceb2f86c946770531 ^^^ 1 } = false := by
  decide +kernel

/-!
## 2. Typed Blocker & Missing-Fact Identifiers

Note on `scopeIdArt60SuspensiveInheritancePriority`:
`Art. 60 pct. 1 lit. e)` (enacted by `Legea nr. 104/2020`, effective `2020-07-09`) exempts
individuals with severe or pronounced disability for *"transmiterea dreptului de proprietate și a
dezmembrămintelor acestuia cu titlul de moștenire, prevăzute la art. 111, indiferent de momentul
dezbaterii succesiunii"*, while `Art. 111(6^3)` (introduced by `OUG nr. 138/2024`, alongside
`Art. 133(31)-(33)` transitional rules) taxes post-death cash receipts collected by heirs
(*pentru cauză de moarte*) on real estate previously burdened by a suspensive-condition
dismemberment at `3%` (`alin. (1) lit. a)`). Neither `Art. 60`, `Art. 111(3)/(6^1)-(6^7)`, nor
`HG nr. 1/2016 Titlul IV pct. 1 / pct. 33` settles priority when an inheritance involves BOTH a
qualifying disability and subsequent receipts under a suspensive condition. Lean surfaces
`.blocked (.disputed scopeIdArt60SuspensiveInheritancePriority)` on both this rule and `CapitalGains`.
-/

private def scopeIdArt60SuspensiveInheritancePriority : Nat := 60010511
private def scopeIdArt60MidSuccessionDisabilityTiming : Nat := 60010512
private def scopeIdArt60PreLaw104Inheritance : Nat := 60012020
private def scopeIdArt60PreOug138SuspensiveReceipt : Nat := 60012024
private def scopeIdArt60InvalidInheritanceChronology : Nat := 60010111
private def scopeIdArt60InvalidDisabilityPeriod : Nat := 60011225
private def scopeIdArt60ZeroActiveDaysWithIncome : Nat := 60011226
private def scopeIdArt60AlreadyAdjustedNorm : Nat := 60011227
private def scopeIdArt60HistoricalRepealedSector : Nat := 60020250
private def scopeIdArt60PreRdOrder2017 : Nat := 60032017
private def scopeIdArt60RdTaxableExceedsGross : Nat := 60030001
private def scopeIdArt60DuplicateProsumerSite : Nat := 60060100
private def scopeIdArt60ZeroPowerWithSales : Nat := 60060001

private def factKeyArt60DisabilityCertDate : FactKey := .inputFact "inp_classification_date" []
private def factKeyArt60DisabilityCertPayer : FactKey := .inputFact "inp_disability_cert_submitted_to_payer" []
private def factKeyArt60DisabilityCertDomicile : FactKey := .inputFact "inp_disability_cert_held_at_domicile" []
private def factKeyArt60ProrationCert : FactKey := .inputFact "inp_has_justifying_certificate" []
private def factKeyArt60RdProjectOrder : FactKey :=
  .inputFact "inp_claim_rd_innovation_art60_3_project_project_qualifies_og57_and_joint_order" []
private def factKeyArt60RdSeparatePayroll : FactKey :=
  .inputFact "inp_claim_rd_innovation_art60_3_project_has_separate_project_payroll_sheet" []
private def factKeyArt60RdTimesheetsEvidence : FactKey :=
  .inputFact "inp_claim_rd_innovation_art60_3_project_timesheets_and_salary_allocation_evidenced" []

private def day2017Sep15 : Day := ymd 2017 9 15
private def day2018Jan1 : Day := ymd 2018 1 1
private def day2020Jul9 : Day := ymd 2020 7 9
private def day2023Jan1 : Day := ymd 2023 1 1
private def dayOug138Start : Day := ymd 2024 12 5
private def dayCoverageStart : Day := ymd 2025 1 1

/-- Salary PIT rate in force for `incomeMonthDay`: `16%` in 2017 (`Art. 78(2)` pre-OUG 79/2017),
    `10%` from `2018-01-01` onward (`OUG 79/2017 Art. I pct. 23 & 39`, `Art. 133(9),(12)`). -/
private def rdSalaryPitRateForDay (incomeMonthDay : Day) : Rat :=
  if incomeMonthDay < day2018Jan1 then (16 : Rat) / 100 else (10 : Rat) / 100

/-!
## 3. Domain Types
-/

/-- Active individual `Art. 60` salary PIT exemptions from 2025 onward (all sector exemptions repealed from `2025-01-01`). -/
inductive ActivePitExemption where
  | none
  | severeOrAccentuatedDisability  -- Art. 60 pct. 1 lit. b)
  | rdInnovationProject            -- Art. 60 pct. 3
deriving DecidableEq, Repr

/-- Disability degree classification under `Art. 60 pct. 1` (only `severe` and `pronounced` qualify). -/
inductive DisabilityGrade where
  | severe
  | pronounced
  | moderateOrMild
  | none
deriving DecidableEq, Repr

/-- Real-estate inheritance event tested strictly for the `Art. 60 pct. 1 lit. e)` disability ground,
    separating an inherited property/dismemberment transfer (`Art. 111(3)`) from post-death cash
    receipts collected under a suspensive-condition dismemberment (`Art. 111(6^3)`). -/
inductive Art60InheritanceEventKind where
  | inheritanceSuccessionTransfer (deathDay : Day) (successionClosingDay : Day)
  | postDeathSuspensiveReceiptArt111_6s3 (receiptDay : Day)
deriving DecidableEq, Repr

/-- Income category tested under `Art. 60 pct. 1 lit. a), a^1), b), c), d), e)`.
    `hasRoWithholdingObligation` reflects whether a Romanian payer has a legal PIT withholding
    obligation (`Art. 72`, `Art. 78(1)`, domestic pension payer) as opposed to self-declared
    income (`Art. 82` foreign-employer salary, `Art. 130(2^1)` foreign pension, D212 self-assessment). -/
inductive Art60IncomeCategory where
  | independentActivityArt60_1a (hasRoWithholdingObligation : Bool)
  | intellectualPropertyArt60_1a1 (hasRoWithholdingObligation : Bool)
  | salaryOrAssimilatedArt60_1b (hasRoWithholdingObligation : Bool)
  | pensionArt60_1c (hasRoWithholdingObligation : Bool)
  | agricultureForestryPiscicultureArt60_1d (isArt105NonTaxable : Bool)
  | inheritanceRealEstateArt60_1e (event : Art60InheritanceEventKind)
  | nonEligibleCategory
deriving DecidableEq, Repr

/-- Detailed determination strictly for the `Art. 60 pct. 1` disability ground (`HG 1/2016 Titlul IV pct. 1`).
    For inheritances, overall `Art. 111(3)` timely 2-year / `Legea 170/2026` relief is evaluated separately. -/
inductive Art60DisabilityStatus where
  | exemptArt60Pct1
  | alreadyNonTaxableArt105
  | ineligibleDisabilityGrade
  | ineligibleIncomeCategory
  | ineligibleBeforeClassificationDate
  | ineligibleMissingPayerCertificate
  | ineligibleMissingJustifyingCertificate
deriving DecidableEq, Repr

/-- Documentary handling required by `HG 1/2016 Titlul IV pct. 1`. -/
inductive Art60DisabilityDocRule where
  | submitOriginalAndCopyToPayer
  | archiveAtFiscalDomicileNotFiledWithD212
  | retainOrPresentJustifyingCertificate
  | notApplicableAlreadyNonTaxableArt105
  | notApplicableNotExempt
deriving DecidableEq, Repr

/-- Input for `Art. 60 pct. 1` disability exemption evaluation. -/
structure Art60DisabilityFacts where
  disabilityGrade : DisabilityGrade
  classificationDate : Option Day
  incomeRealizationDay : Day
  incomeCategory : Art60IncomeCategory
  disabilityCertSubmittedToPayer : Option Bool
  disabilityCertHeldAtDomicile : Option Bool
deriving DecidableEq, Repr

/-- Output of `Art. 60 pct. 1` disability exemption evaluation (strictly scoped to the disability ground). -/
structure Art60DisabilityResult where
  exemptUnderArt60Pct1 : Bool
  status : Art60DisabilityStatus
  documentationRequirement : Art60DisabilityDocRule
  alreadyNonTaxableUnderArt105 : Bool
deriving DecidableEq, Repr

/-- Inclusive calendar date interval (`endDay = none` means ongoing through year-end). -/
structure DisabilityPeriod where
  startDay : Day
  endDay : Option Day
deriving DecidableEq, Repr

/-- Annual D212 income category tested for `Art. 122(5)` day-based disability reduction.
    Distinguishes self-assessed `Art. 72^1 / Art. 73` IP from final-withholding `Art. 72` IP. -/
inductive Art60AnnualCategory where
  | independentActivityRealOrNormArt60_1a
  | intellectualPropertySelfAssessedArt72s1Or73
  | agricultureForestryPiscicultureArt60_1d
  | intellectualPropertyFinalWithholdingArt72
  | nonEligibleAnnualCategory
deriving DecidableEq, Repr

/-- Activity-period scope for `Art. 122(5)` annual proration (`HG 1/2016 Titlul IV pct. 30(3)-(4)`). -/
inductive Art60AnnualActivityScope where
  | fullCalendarYearActivity
  | partialYearActivityIntervals (activeIntervals : List DisabilityPeriod)
  | incomeNormAlreadyAdjustedForDisability
deriving DecidableEq, Repr

/-- Input for annual D212 disability proration under `Art. 60 pct. 1` and `Art. 122(5)`.
    `preReliefTaxableBaseBani` is the annual pre-relief taxable base after `Art. 118` adjustments
    and deductible CAS/CASS (`D212` section 4). -/
structure Art60AnnualProrationFacts where
  fiscalYear : Nat
  category : Art60AnnualCategory
  activityScope : Art60AnnualActivityScope
  disabilityGrade : DisabilityGrade
  disabilityIntervals : List DisabilityPeriod
  hasJustifyingCertificate : Option Bool
  preReliefTaxableBaseBani : Nat
deriving DecidableEq, Repr

/-- Output of annual D212 disability proration under `Art. 60 pct. 1` and `Art. 122(5)`.
    Day counts, base and PIT figures are `none` when `categoryEligible = false`, avoiding fabricated
    active/taxable day counts or 10% tax on categories outside annual D212 proration. -/
structure Art60AnnualProrationResult where
  categoryEligible : Bool
  activeDaysInYear : Option Nat
  exemptCalendarDays : Option Nat
  taxableCalendarDays : Option Nat
  exemptBaseExactBani : Option Rat
  reducedTaxableBaseExactBani : Option Rat
  pitDueExactBani : Option Rat
  pitDueArt66Bani : Option Bani
deriving DecidableEq, Repr

/-- Project-level facts required ONLY for an active `Art. 60 pct. 3` R&D exemption claim. -/
structure Art60RdProjectFacts where
  isSalaryOrAssimilatedArt76_1_3 : Bool
  workPerformedInRomania : Bool
  qualifyingEngagementAndInstitution : Bool
  timesheetsAndSalaryAllocationEvidenced : Option Bool
  projectQualifiesOg57AndJointOrder : Option Bool
  includedInProjectTeam : Bool
  hasDefinedOutcomeIndicators : Bool
  personnelExpensesDistinctlyBudgeted : Bool
  hasSeparateProjectPayrollSheet : Option Bool
  projectGrossSalaryBani : Nat
  remainingProjectPersonnelBudgetBani : Nat
  projectTaxableBaseBani : Option Nat
  evidencedExemptTaxableBaseBani : Option Nat
deriving DecidableEq, Repr

/-- Employment-sector exemption claim under `Art. 60 pct. 2, 3, 4, 5, 7`.
    Repealed sector claims (`pct. 2, 4, 5, 7`) require no R&D project inputs. -/
inductive Art60EmploymentExemptionClaim where
  | rdInnovationArt60_3 (project : Art60RdProjectFacts)
  | repealedItSoftwareArt60_2
  | repealedSeasonalHorecaArt60_4
  | repealedConstructionArt60_5
  | repealedAgriFoodArt60_7
deriving DecidableEq, Repr

/-- Detailed decision status for `Art. 60 pct. 3` R&D gross-cap and repealed sector exemption checks. -/
inductive Art60RdSectorStatus where
  | fullExemptionWithinProjectBudget
  | partialExemptionCappedAtProjectBudget
  | deniedRepealedSectorExemption
  | deniedNotArt76SalaryIncome
  | deniedWorkOutsideRomaniaOrNonQualifyingInstitution
  | deniedProjectNotQualifyingOg57Order
  | deniedMissingTeamOrOutcomeIndicatorsArt60_3a
  | deniedPersonnelNotDistinctlyBudgetedArt60_3b
  | deniedZeroRemainingProjectBudgetArt60_3b
  | deniedMissingSeparateProjectPayrollArt60_3c
  | deniedMissingTimesheetsOrAllocationEvidence
deriving DecidableEq, Repr

/-- Input for `Art. 60 pct. 3` R&D salary gross-cap check and repealed sector checks (`pct. 2, 4, 5, 7`). -/
structure Art60RdSectorFacts where
  incomeMonthDay : Day
  claim : Art60EmploymentExemptionClaim
deriving DecidableEq, Repr

/-- Output of `Art. 60 pct. 3` R&D gross-cap and repealed sector check.
    `perProjectUnroundedPitExactBani` is computed ONLY from an explicitly evidenced taxable-base
    allocation (never an unverified pro-rata deduction assumption) and left unrounded so multi-project
    monthly payrolls aggregate exact shares before `Art. 66` rounding. -/
structure Art60RdSectorResult where
  status : Art60RdSectorStatus
  exemptGrossBani : Option Nat
  nonExemptExcessGrossBani : Option Nat
  perProjectNonExemptTaxableBaseBani : Option Nat
  perProjectUnroundedPitExactBani : Option Rat
deriving DecidableEq, Repr

/-- Legal form of the electricity prosumer under `Art. 60 pct. 6`. -/
inductive ProsumerTaxpayerForm where
  | naturalPersonNonOug44
  | oug44PfaIiIf
  | legalEntity
deriving DecidableEq, Repr

/-- Single consumption place (*loc de consum*) owned by a prosumer under `Art. 60 pct. 6`. -/
structure ProsumerSiteSpec where
  siteId : Nat
  isRenewableEnergyPlant : Bool
  soldToContractedElectricitySupplier : Bool
  /-- Installed electrical power in hundredths of kW (`27.00 kW` = `2700`, `27.01 kW` = `2701`). -/
  installedPowerHundredthsKw : Nat
  electricitySalesIncomeBani : Nat
deriving DecidableEq, Repr

/-- Input for `Art. 60 pct. 6` prosumer income-tax exemption check. -/
structure Art60ProsumerFacts where
  fiscalYear : Nat
  taxpayerForm : ProsumerTaxpayerForm
  consumptionSites : List ProsumerSiteSpec
deriving DecidableEq, Repr

/-- Output of `Art. 60 pct. 6` prosumer check (strictly scoped to `Art. 60 pct. 6`; sales outside
    `Art. 60 pct. 6` must be checked separately against `Energy Law 123/2012 Art. 73^1`). -/
structure Art60ProsumerResult where
  taxpayerFormEligible : Bool
  exemptSitesCount : Nat
  nonExemptSitesCount : Nat
  exemptSalesIncomeBani : Nat
  nonExemptSalesIncomeBani : Nat
  totalSalesIncomeBani : Nat
deriving DecidableEq, Repr

/-!
## 4. Internal Helpers
-/

private def isQualifyingDisability : DisabilityGrade → Bool
  | .severe | .pronounced => true
  | .moderateOrMild | .none => false

private def validateDisabilityPeriod (p : DisabilityPeriod) : Bool :=
  match p.endDay with
  | none => true
  | some e => decide (p.startDay ≤ e)

private def insertMergedSeg (seg : Day × Day) : List (Day × Day) → List (Day × Day)
  | [] => [seg]
  | (a, b) :: rest =>
      if seg.2 + 1 < a then
        seg :: (a, b) :: rest
      else if b + 1 < seg.1 then
        (a, b) :: insertMergedSeg seg rest
      else
        insertMergedSeg (min seg.1 a, max seg.2 b) rest

private def clipAndMergeDisabilityDays (yearStart yearEnd : Day) (ps : List DisabilityPeriod) : List (Day × Day) :=
  ps.foldl (fun acc p =>
    let lo := max p.startDay yearStart
    let hi := match p.endDay with | none => yearEnd | some e => min e yearEnd
    if lo ≤ hi then insertMergedSeg (lo, hi) acc else acc
  ) []

private def intersectSegLists (xs ys : List (Day × Day)) : List (Day × Day) :=
  xs.foldl (fun acc (a1, b1) =>
    ys.foldl (fun acc2 (a2, b2) =>
      let lo := max a1 a2
      let hi := min b1 b2
      if lo ≤ hi then insertMergedSeg (lo, hi) acc2 else acc2
    ) acc
  ) []

private def mergedDayCount (segs : List (Day × Day)) : Nat :=
  segs.foldl (fun acc (a, b) => acc + (b - a + 1).toNat) 0

private def isQualifyingProsumerSite (s : ProsumerSiteSpec) : Bool :=
  s.isRenewableEnergyPlant &&
  s.soldToContractedElectricitySupplier &&
  decide (s.installedPowerHundredthsKw ≤ 2700)

private def inputSalesTotalBani : List ProsumerSiteSpec → Nat
  | [] => 0
  | s :: ss => s.electricitySalesIncomeBani + inputSalesTotalBani ss

/-!
## 5. Public Catalog Entrypoints
-/

/-- Core of `evalArt60DisabilityExemption` for a covered day: evaluate `Art. 60 pct. 1 lit. a), a^1), b), c), d), e)` and
    `HG 1/2016 Titlul IV pct. 1` disability income-tax exemption (strictly on the disability ground).
    - Conditions payer paperwork (`60010002`) on a legal Romanian withholding obligation across
      `(a)`, `(a^1)`, `(b)`, `(c)`, supporting self-declared foreign salaries (`Art. 82`) and
      foreign pensions (`Art. 130(2^1)`).
    - Enforces `Legea 104/2020` effective date (`2020-07-09`) on `lit. e)`.
    - Separates `Art. 111(3)` succession transfers (blocking mid-succession disability timing
      disputes when `deathDay < classDay ≤ closeDay`) from `Art. 111(6^3)` post-death suspensive
      receipts (blocking on open question `60010511`). -/
def evalArt60DisabilityExemptionOnCoveredDay (inp : Art60DisabilityFacts) : Verdict Art60DisabilityResult :=
  match inp.incomeCategory with
  | .agricultureForestryPiscicultureArt60_1d true =>
      .value {
        exemptUnderArt60Pct1 := false
        status := .alreadyNonTaxableArt105
        documentationRequirement := .notApplicableAlreadyNonTaxableArt105
        alreadyNonTaxableUnderArt105 := true
      }
  | .nonEligibleCategory =>
      .value {
        exemptUnderArt60Pct1 := false
        status := .ineligibleIncomeCategory
        documentationRequirement := .notApplicableNotExempt
        alreadyNonTaxableUnderArt105 := false
      }
  | .inheritanceRealEstateArt60_1e ev =>
      match ev with
      | .inheritanceSuccessionTransfer deathDay closeDay =>
          if closeDay < deathDay then
            .blocked (.conflict scopeIdArt60InvalidInheritanceChronology 6001)
          else if closeDay < day2020Jul9 then
            .blocked (.outOfScope scopeIdArt60PreLaw104Inheritance)
          else if !isQualifyingDisability inp.disabilityGrade then
            .value {
              exemptUnderArt60Pct1 := false
              status := .ineligibleDisabilityGrade
              documentationRequirement := .notApplicableNotExempt
              alreadyNonTaxableUnderArt105 := false
            }
          else
            match inp.classificationDate with
            | none => .blocked (.missing [factKeyArt60DisabilityCertDate])
            | some classDay =>
                if closeDay < classDay then
                  .value {
                    exemptUnderArt60Pct1 := false
                    status := .ineligibleBeforeClassificationDate
                    documentationRequirement := .notApplicableNotExempt
                    alreadyNonTaxableUnderArt105 := false
                  }
                else
                  match inp.disabilityCertHeldAtDomicile with
                  | none => .blocked (.missing [factKeyArt60DisabilityCertDomicile])
                  | some false =>
                      .value {
                        exemptUnderArt60Pct1 := false
                        status := .ineligibleMissingJustifyingCertificate
                        documentationRequirement := .retainOrPresentJustifyingCertificate
                        alreadyNonTaxableUnderArt105 := false
                      }
                  | some true =>
                      if classDay ≤ deathDay then
                        .value {
                          exemptUnderArt60Pct1 := true
                          status := .exemptArt60Pct1
                          documentationRequirement := .retainOrPresentJustifyingCertificate
                          alreadyNonTaxableUnderArt105 := false
                        }
                      else
                        -- Disability classification occurred between deathDay and successionClosingDay:
                        -- preserve the mid-succession open question aligned with Art. 111(3).
                        .blocked (.disputed scopeIdArt60MidSuccessionDisabilityTiming)
      | .postDeathSuspensiveReceiptArt111_6s3 receiptDay =>
          if receiptDay < dayOug138Start then
            .blocked (.outOfScope scopeIdArt60PreOug138SuspensiveReceipt)
          else if !isQualifyingDisability inp.disabilityGrade then
            .value {
              exemptUnderArt60Pct1 := false
              status := .ineligibleDisabilityGrade
              documentationRequirement := .notApplicableNotExempt
              alreadyNonTaxableUnderArt105 := false
            }
          else
            match inp.classificationDate with
            | none => .blocked (.missing [factKeyArt60DisabilityCertDate])
            | some classDay =>
                if receiptDay < classDay then
                  .value {
                    exemptUnderArt60Pct1 := false
                    status := .ineligibleBeforeClassificationDate
                    documentationRequirement := .notApplicableNotExempt
                    alreadyNonTaxableUnderArt105 := false
                  }
                else
                  match inp.disabilityCertHeldAtDomicile with
                  | none => .blocked (.missing [factKeyArt60DisabilityCertDomicile])
                  | some false =>
                      .value {
                        exemptUnderArt60Pct1 := false
                        status := .ineligibleMissingJustifyingCertificate
                        documentationRequirement := .retainOrPresentJustifyingCertificate
                        alreadyNonTaxableUnderArt105 := false
                      }
                  | some true =>
                      -- OPEN QUESTION on fiscal_code:60: primary law does not settle priority
                      -- between Art. 60 pct. 1 lit. e) and Art. 111(6^3) post-death suspensive receipts.
                      .blocked (.disputed scopeIdArt60SuspensiveInheritancePriority)
  | cat =>
      if !isQualifyingDisability inp.disabilityGrade then
        .value {
          exemptUnderArt60Pct1 := false
          status := .ineligibleDisabilityGrade
          documentationRequirement := .notApplicableNotExempt
          alreadyNonTaxableUnderArt105 := false
        }
      else
        match inp.classificationDate with
        | none => .blocked (.missing [factKeyArt60DisabilityCertDate])
        | some classDay =>
            if inp.incomeRealizationDay < classDay then
              .value {
                exemptUnderArt60Pct1 := false
                status := .ineligibleBeforeClassificationDate
                documentationRequirement := .notApplicableNotExempt
                alreadyNonTaxableUnderArt105 := false
              }
            else
              let needsPayerSubmission : Bool :=
                match cat with
                | .independentActivityArt60_1a hasObl => hasObl
                | .intellectualPropertyArt60_1a1 hasObl => hasObl
                | .salaryOrAssimilatedArt60_1b hasObl => hasObl
                | .pensionArt60_1c hasObl => hasObl
                | _ => false
              if needsPayerSubmission then
                match inp.disabilityCertSubmittedToPayer with
                | none => .blocked (.missing [factKeyArt60DisabilityCertPayer])
                | some false =>
                    .value {
                      exemptUnderArt60Pct1 := false
                      status := .ineligibleMissingPayerCertificate
                      documentationRequirement := .submitOriginalAndCopyToPayer
                      alreadyNonTaxableUnderArt105 := false
                    }
                | some true =>
                    .value {
                      exemptUnderArt60Pct1 := true
                      status := .exemptArt60Pct1
                      documentationRequirement := .submitOriginalAndCopyToPayer
                      alreadyNonTaxableUnderArt105 := false
                    }
              else
                match inp.disabilityCertHeldAtDomicile with
                | none => .blocked (.missing [factKeyArt60DisabilityCertDomicile])
                | some false =>
                    .value {
                      exemptUnderArt60Pct1 := false
                      status := .ineligibleMissingJustifyingCertificate
                      documentationRequirement :=
                        match cat with
                        | .agricultureForestryPiscicultureArt60_1d false =>
                            .archiveAtFiscalDomicileNotFiledWithD212
                        | _ => .retainOrPresentJustifyingCertificate
                      alreadyNonTaxableUnderArt105 := false
                    }
                | some true =>
                    .value {
                      exemptUnderArt60Pct1 := true
                      status := .exemptArt60Pct1
                      documentationRequirement :=
                        match cat with
                        | .agricultureForestryPiscicultureArt60_1d false =>
                            .archiveAtFiscalDomicileNotFiledWithD212
                        | _ => .retainOrPresentJustifyingCertificate
                      alreadyNonTaxableUnderArt105 := false
                    }

/-- Public rule of `evalArt60DisabilityExemptionOnCoveredDay`. Income realised before 1 January 2025,
    the first day of the stored law text, is blocked with `beforeCoverage`. -/
def evalArt60DisabilityExemption (inp : Art60DisabilityFacts) : Verdict Art60DisabilityResult :=
  if inp.incomeRealizationDay < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
  else evalArt60DisabilityExemptionOnCoveredDay inp

/-- Public catalog rule: prorate annual D212 pre-relief taxable base (`Art. 118` / post-CAS/CASS)
    for severe or pronounced disability across eligible `Art. 60 pct. 1 lit. a), a^1), d)` categories
    under `Art. 122(5)`, intersected strictly with active income-generating periods.
    Leaves tax figures `none` on ineligible categories rather than fabricating a 10% rate. -/
private def firstCoveredYear60 : Nat := 2025

def evalArt60DisabilityAnnualProration (inp : Art60AnnualProrationFacts) : Verdict Art60AnnualProrationResult :=
  if inp.fiscalYear < firstCoveredYear60 then
    .blocked (.beforeCoverage (ymd firstCoveredYear60 1 1))
  else if !inp.disabilityIntervals.all validateDisabilityPeriod then
    .blocked (.conflict scopeIdArt60InvalidDisabilityPeriod 1225)
  else
    let yInt : Int := (inp.fiscalYear : Int)
    let yearStart : Day := ymd yInt 1 1
    let yearEnd : Day := ymd yInt 12 31
    let totalDays : Nat := if isLeapYear yInt then 366 else 365
    let catElig : Bool :=
      match inp.category with
      | .independentActivityRealOrNormArt60_1a
      | .intellectualPropertySelfAssessedArt72s1Or73
      | .agricultureForestryPiscicultureArt60_1d => true
      | .intellectualPropertyFinalWithholdingArt72
      | .nonEligibleAnnualCategory => false
    let activityValid : Bool :=
      match inp.activityScope with
      | .partialYearActivityIntervals actIvs => actIvs.all validateDisabilityPeriod
      | _ => true
    if !activityValid then
      .blocked (.conflict scopeIdArt60InvalidDisabilityPeriod 1225)
    else if !catElig then
      .value {
        categoryEligible := false
        activeDaysInYear := none
        exemptCalendarDays := none
        taxableCalendarDays := none
        exemptBaseExactBani := none
        reducedTaxableBaseExactBani := none
        pitDueExactBani := none
        pitDueArt66Bani := none
      }
    else
      let activeVerdict : Verdict (List (Day × Day) × Nat) :=
        match inp.activityScope with
        | .incomeNormAlreadyAdjustedForDisability =>
            .blocked (.outOfScope scopeIdArt60AlreadyAdjustedNorm)
        | .fullCalendarYearActivity =>
            .value ([(yearStart, yearEnd)], totalDays)
        | .partialYearActivityIntervals actIvs =>
            let mergedAct := clipAndMergeDisabilityDays yearStart yearEnd actIvs
            let actDays := mergedDayCount mergedAct
            if actDays == 0 && inp.preReliefTaxableBaseBani > 0 then
              .blocked (.conflict scopeIdArt60ZeroActiveDaysWithIncome 1225)
            else
              .value (mergedAct, actDays)
      Core.Verdict.bind activeVerdict fun (activeSegs, activeDays) =>
        let baseRat : Rat := (inp.preReliefTaxableBaseBani : Rat)
        let fullTaxableOutcome : Art60AnnualProrationResult :=
          let pitExact : Rat := baseRat / 10
          {
            categoryEligible := true
            activeDaysInYear := some activeDays
            exemptCalendarDays := some 0
            taxableCalendarDays := some activeDays
            exemptBaseExactBani := some 0
            reducedTaxableBaseExactBani := some baseRat
            pitDueExactBani := some pitExact
            pitDueArt66Bani := some (roundArt66HalfDownRat pitExact)
          }
        if !isQualifyingDisability inp.disabilityGrade || activeDays == 0 then
          .value fullTaxableOutcome
        else
          let mergedDis := clipAndMergeDisabilityDays yearStart yearEnd inp.disabilityIntervals
          let overlapSegs := intersectSegLists activeSegs mergedDis
          let exemptDays := min activeDays (mergedDayCount overlapSegs)
          if exemptDays == 0 then
            .value fullTaxableOutcome
          else
            match inp.hasJustifyingCertificate with
            | none => .blocked (.missing [factKeyArt60ProrationCert])
            | some false => .value fullTaxableOutcome
            | some true =>
                let taxableDays : Nat := activeDays - exemptDays
                let exemptBase : Rat := baseRat * ((exemptDays : Rat) / (activeDays : Rat))
                let reducedBase : Rat := baseRat * ((taxableDays : Rat) / (activeDays : Rat))
                let pitExact : Rat := reducedBase / 10
                .value {
                  categoryEligible := true
                  activeDaysInYear := some activeDays
                  exemptCalendarDays := some exemptDays
                  taxableCalendarDays := some taxableDays
                  exemptBaseExactBani := some exemptBase
                  reducedTaxableBaseExactBani := some reducedBase
                  pitDueExactBani := some pitExact
                  pitDueArt66Bani := some (roundArt66HalfDownRat pitExact)
                }

/-- Core of `evalArt60RdInnovationExemption` for a covered month: evaluate `Art. 60 pct. 3 lit. a)-c)` R&D and innovation salary gross-cap
    exemption (effective from `2017-09-15` under `Legea 136/2017` + `OMFP 2326/2855/2017`) and
    enforce repeal of sector exemptions `Art. 60 pct. 2, 4, 5, 7` without requiring R&D fields.
    Computes unrounded per-project PIT share ONLY when an evidenced taxable-base allocation is supplied. -/
def evalArt60RdInnovationExemptionOnCoveredDay (inp : Art60RdSectorFacts) : Verdict Art60RdSectorResult :=
  let mkDeniedNoPit (st : Art60RdSectorStatus) : Art60RdSectorResult := {
    status := st
    exemptGrossBani := none
    nonExemptExcessGrossBani := none
    perProjectNonExemptTaxableBaseBani := none
    perProjectUnroundedPitExactBani := none
  }
  match inp.claim with
  | .repealedSeasonalHorecaArt60_4 =>
      if inp.incomeMonthDay < day2023Jan1 then
        .blocked (.outOfScope scopeIdArt60HistoricalRepealedSector)
      else
        .value (mkDeniedNoPit .deniedRepealedSectorExemption)
  | .repealedItSoftwareArt60_2 | .repealedConstructionArt60_5 | .repealedAgriFoodArt60_7 =>
      if inp.incomeMonthDay < dayCoverageStart then
        .blocked (.outOfScope scopeIdArt60HistoricalRepealedSector)
      else
        .value (mkDeniedNoPit .deniedRepealedSectorExemption)
  | .rdInnovationArt60_3 p =>
      if inp.incomeMonthDay < day2017Sep15 then
        .blocked (.outOfScope scopeIdArt60PreRdOrder2017)
      else
        let exemptGrossCap : Nat := min p.projectGrossSalaryBani p.remainingProjectPersonnelBudgetBani
        let baseConflict : Bool :=
          (match p.projectTaxableBaseBani with
            | some tb => decide (tb > p.projectGrossSalaryBani)
            | none => false) ||
          (match p.evidencedExemptTaxableBaseBani with
            | some eb => decide (eb > exemptGrossCap)
            | none => false) ||
          (match p.evidencedExemptTaxableBaseBani, p.projectTaxableBaseBani with
            | some eb, some tb => decide (eb > tb)
            | _, _ => false)
        if baseConflict then
          .blocked (.conflict scopeIdArt60RdTaxableExceedsGross 6003)
        else if !p.isSalaryOrAssimilatedArt76_1_3 then
          .value (mkDeniedNoPit .deniedNotArt76SalaryIncome)
        else
          let pitRate : Rat := rdSalaryPitRateForDay inp.incomeMonthDay
          let mkRdDenied (st : Art60RdSectorStatus) : Art60RdSectorResult := {
            status := st
            exemptGrossBani := some 0
            nonExemptExcessGrossBani := some p.projectGrossSalaryBani
            perProjectNonExemptTaxableBaseBani := p.projectTaxableBaseBani
            perProjectUnroundedPitExactBani := p.projectTaxableBaseBani.map (fun tb => (tb : Rat) * pitRate)
          }
          if !p.workPerformedInRomania || !p.qualifyingEngagementAndInstitution then
            .value (mkRdDenied .deniedWorkOutsideRomaniaOrNonQualifyingInstitution)
          else if p.projectQualifiesOg57AndJointOrder == some false then
            .value (mkRdDenied .deniedProjectNotQualifyingOg57Order)
          else if !p.includedInProjectTeam || !p.hasDefinedOutcomeIndicators then
            .value (mkRdDenied .deniedMissingTeamOrOutcomeIndicatorsArt60_3a)
          else if !p.personnelExpensesDistinctlyBudgeted then
            .value (mkRdDenied .deniedPersonnelNotDistinctlyBudgetedArt60_3b)
          else if p.hasSeparateProjectPayrollSheet == some false then
            .value (mkRdDenied .deniedMissingSeparateProjectPayrollArt60_3c)
          else if p.timesheetsAndSalaryAllocationEvidenced == some false then
            .value (mkRdDenied .deniedMissingTimesheetsOrAllocationEvidence)
          else if p.projectGrossSalaryBani > 0 && p.remainingProjectPersonnelBudgetBani == 0 then
            .value (mkRdDenied .deniedZeroRemainingProjectBudgetArt60_3b)
          else
            match p.projectQualifiesOg57AndJointOrder with
            | none => .blocked (.missing [factKeyArt60RdProjectOrder])
            | some false => .value (mkRdDenied .deniedProjectNotQualifyingOg57Order)
            | some true =>
                match p.hasSeparateProjectPayrollSheet with
                | none => .blocked (.missing [factKeyArt60RdSeparatePayroll])
                | some false => .value (mkRdDenied .deniedMissingSeparateProjectPayrollArt60_3c)
                | some true =>
                    match p.timesheetsAndSalaryAllocationEvidenced with
                    | none => .blocked (.missing [factKeyArt60RdTimesheetsEvidence])
                    | some false => .value (mkRdDenied .deniedMissingTimesheetsOrAllocationEvidence)
                    | some true =>
                        let exemptGross : Nat := min p.projectGrossSalaryBani p.remainingProjectPersonnelBudgetBani
                        let excessGross : Nat := p.projectGrossSalaryBani - exemptGross
                        let allocConflict : Bool :=
                          (match p.evidencedExemptTaxableBaseBani with
                            | some eb => decide (eb > exemptGross)
                            | none => false) ||
                          (match p.projectTaxableBaseBani, p.evidencedExemptTaxableBaseBani with
                            | some tb, some eb => decide (tb - eb > excessGross)
                            | _, _ => false)
                        if allocConflict then
                          .blocked (.conflict scopeIdArt60RdTaxableExceedsGross 6003)
                        else if p.projectGrossSalaryBani == 0 || excessGross == 0 then
                          .value {
                            status := .fullExemptionWithinProjectBudget
                            exemptGrossBani := some exemptGross
                            nonExemptExcessGrossBani := some 0
                            perProjectNonExemptTaxableBaseBani := some 0
                            perProjectUnroundedPitExactBani := some 0
                          }
                        else
                          let (nonExBaseOpt, pitOpt) : Option Nat × Option Rat :=
                            match p.projectTaxableBaseBani, p.evidencedExemptTaxableBaseBani with
                            | some tb, some eb =>
                                let neb := tb - eb
                                (some neb, some ((neb : Rat) * pitRate))
                            | _, _ => (none, none)
                          .value {
                            status := .partialExemptionCappedAtProjectBudget
                            exemptGrossBani := some exemptGross
                            nonExemptExcessGrossBani := some excessGross
                            perProjectNonExemptTaxableBaseBani := nonExBaseOpt
                            perProjectUnroundedPitExactBani := pitOpt
                          }

/-- Public rule of `evalArt60RdInnovationExemptionOnCoveredDay`. A month before January 2025, the
    first month of the stored law text, is blocked with `beforeCoverage`. -/
def evalArt60RdInnovationExemption (inp : Art60RdSectorFacts) : Verdict Art60RdSectorResult :=
  if inp.incomeMonthDay < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
  else evalArt60RdInnovationExemptionOnCoveredDay inp

private def prosumerFold (formElig : Bool) (sites : List ProsumerSiteSpec)
    (init : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  match sites with
  | [] => init
  | s :: ss =>
      let (ec, nec, es, nes) := init
      if formElig && isQualifyingProsumerSite s then
        prosumerFold formElig ss (ec + 1, nec, es + s.electricitySalesIncomeBani, nes)
      else
        prosumerFold formElig ss (ec, nec + 1, es, nes + s.electricitySalesIncomeBani)

/-- Public catalog rule: evaluate `Art. 60 pct. 6` prosumer income-tax exemption per consumption
    place (`≤ 27.00 kW` renewable plant, individual outside `OUG 44/2008`, sold to contracted supplier;
    2021 is the first full fiscal year covered following the 24 December 2020 amendment).
    Rejects `0 kW` plants with positive electricity sales as inconsistent. Sales outside `Art. 60 pct. 6`
    must be evaluated separately against `Energy Law 123/2012 Art. 73^1`. -/
def evalArt60ProsumerExemption (inp : Art60ProsumerFacts) : Verdict Art60ProsumerResult :=
  if inp.fiscalYear < firstCoveredYear60 then
    .blocked (.beforeCoverage (ymd firstCoveredYear60 1 1))
  else if !listUnique (inp.consumptionSites.map (·.siteId)) then
    .blocked (.outOfScope scopeIdArt60DuplicateProsumerSite)
  else if inp.consumptionSites.any (fun s => s.electricitySalesIncomeBani > 0 && s.installedPowerHundredthsKw == 0) then
    .blocked (.conflict scopeIdArt60ZeroPowerWithSales 6006)
  else
    let formElig : Bool := inp.taxpayerForm == .naturalPersonNonOug44
    let res := prosumerFold formElig inp.consumptionSites (0, 0, 0, 0)
    .value {
      taxpayerFormEligible := formElig
      exemptSitesCount := res.1
      nonExemptSitesCount := res.2.1
      exemptSalesIncomeBani := res.2.2.1
      nonExemptSalesIncomeBani := res.2.2.2
      totalSalesIncomeBani := res.2.2.1 + res.2.2.2
    }

/-!
## 6. Kernel-Verified Universal Theorems & Statutory Regressions
-/

/-- Universal `Art. 60 pct. 1` flag-status agreement: `exemptUnderArt60Pct1 = true` if and only if
    `status = .exemptArt60Pct1` (never conflating `Art. 105` non-taxable relief with disability entitlement). -/
theorem art60_1_exempt_flag_iff_status (inp : Art60DisabilityFacts) (out : Art60DisabilityResult)
    (h : evalArt60DisabilityExemptionOnCoveredDay inp = .value out) :
    out.exemptUnderArt60Pct1 = true ↔ out.status = .exemptArt60Pct1 := by
  unfold evalArt60DisabilityExemptionOnCoveredDay at h
  cases hcat : inp.incomeCategory with
  | agricultureForestryPiscicultureArt60_1d b =>
      cases b
      · simp only [hcat] at h
        repeat (first | (simp only [Verdict.value.injEq] at h; rw [← h]; decide) | contradiction | (split at h))
      · simp only [hcat, Verdict.value.injEq] at h; rw [← h]; decide
  | nonEligibleCategory =>
      simp only [hcat, Verdict.value.injEq] at h; rw [← h]; decide
  | inheritanceRealEstateArt60_1e ev =>
      cases ev <;> (
        simp only [hcat] at h
        repeat (first | (simp only [Verdict.value.injEq] at h; rw [← h]; decide) | contradiction | (split at h)))
  | independentActivityArt60_1a _
  | intellectualPropertyArt60_1a1 _
  | salaryOrAssimilatedArt60_1b _
  | pensionArt60_1c _ =>
      simp only [hcat] at h
      repeat (first | (simp only [Verdict.value.injEq] at h; rw [← h]; decide) | contradiction | (split at h))

/-- Universal `Art. 60 pct. 1` invariant: mild/moderate/no disability never receives an `Art. 60 pct. 1`
    exemption (both `status ≠ .exemptArt60Pct1` and `exemptUnderArt60Pct1 = false`). -/
theorem art60_1_non_qualifying_grade_never_exempt_art60 (inp : Art60DisabilityFacts) (out : Art60DisabilityResult)
    (hgrade : inp.disabilityGrade = .moderateOrMild ∨ inp.disabilityGrade = .none)
    (h : evalArt60DisabilityExemptionOnCoveredDay inp = .value out) :
    out.status ≠ .exemptArt60Pct1 ∧ out.exemptUnderArt60Pct1 = false := by
  have hiff := art60_1_exempt_flag_iff_status inp out h
  have hst : out.status ≠ .exemptArt60Pct1 := by
    have hnq : isQualifyingDisability inp.disabilityGrade = false := by
      rcases hgrade with h1 | h2
      · simp [h1, isQualifyingDisability]
      · simp [h2, isQualifyingDisability]
    unfold evalArt60DisabilityExemptionOnCoveredDay at h
    cases hcat : inp.incomeCategory with
    | agricultureForestryPiscicultureArt60_1d b =>
        cases b
        · simp [hcat, hnq] at h; rw [← h]; decide
        · simp [hcat] at h; rw [← h]; decide
    | nonEligibleCategory =>
        simp [hcat] at h; rw [← h]; decide
    | inheritanceRealEstateArt60_1e ev =>
        cases ev with
        | inheritanceSuccessionTransfer dd cd =>
            simp only [hcat, hnq, Bool.not_false, ↓reduceIte] at h
            split at h
            · contradiction
            · split at h
              · contradiction
              · simp only [Verdict.value.injEq] at h; rw [← h]; decide
        | postDeathSuspensiveReceiptArt111_6s3 rd =>
            simp only [hcat, hnq, Bool.not_false, ↓reduceIte] at h
            split at h
            · contradiction
            · simp only [Verdict.value.injEq] at h; rw [← h]; decide
    | independentActivityArt60_1a _
    | intellectualPropertyArt60_1a1 _
    | salaryOrAssimilatedArt60_1b _
    | pensionArt60_1c _ =>
        simp [hcat, hnq] at h; rw [← h]; decide
  refine ⟨hst, ?_⟩
  cases hf : out.exemptUnderArt60Pct1
  · rfl
  · exact absurd (hiff.mp hf) hst

/-- Universal `Art. 60 pct. 3` conservation invariant: whenever an R&D gross cap is computed
    (`some ex`, `some nex`), `ex + nex = p.projectGrossSalaryBani` and `ex ≤ p.remainingProjectPersonnelBudgetBani`. -/
theorem art60_3_rd_budget_cap_and_conservation
    (monthDay : Day) (p : Art60RdProjectFacts) (out : Art60RdSectorResult) (ex nex : Nat)
    (h : evalArt60RdInnovationExemptionOnCoveredDay { incomeMonthDay := monthDay, claim := .rdInnovationArt60_3 p } = .value out)
    (hex : out.exemptGrossBani = some ex)
    (hnex : out.nonExemptExcessGrossBani = some nex) :
    ex + nex = p.projectGrossSalaryBani ∧
    ex ≤ p.remainingProjectPersonnelBudgetBani := by
  unfold evalArt60RdInnovationExemptionOnCoveredDay at h
  dsimp only at h
  by_cases hdate : monthDay < day2017Sep15
  · simp [hdate] at h
  · simp only [hdate, ↓reduceIte] at h
    generalize hbc : ((match p.projectTaxableBaseBani with
      | some tb => decide (tb > p.projectGrossSalaryBani)
      | none => false) ||
      (match p.evidencedExemptTaxableBaseBani with
      | some eb => decide (eb > min p.projectGrossSalaryBani p.remainingProjectPersonnelBudgetBani)
      | none => false) ||
      (match p.evidencedExemptTaxableBaseBani, p.projectTaxableBaseBani with
      | some eb, some tb => decide (eb > tb)
      | _, _ => false)) = bc at h
    cases bc
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hsal : p.isSalaryOrAssimilatedArt76_1_3
      · simp only [hsal, Bool.not_false, ↓reduceIte, Verdict.value.injEq] at h; rw [← h] at hex; cases hex
      · simp only [hsal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        repeat (first
          | (simp only [Verdict.value.injEq] at h; rw [← h] at hex hnex;
             simp only [Option.some.injEq] at hex hnex;
             subst hex; subst hnex;
             (try simp only [Bool.or_eq_true, beq_iff_eq] at *); omega)
          | contradiction
          | (split at h))
    · simp at h

private theorem foldProsumer_conservation (formElig : Bool) (sites : List ProsumerSiteSpec)
    (ec nec es nes : Nat) :
    let res := prosumerFold formElig sites (ec, nec, es, nes)
    res.1 + res.2.1 = ec + nec + sites.length ∧
    res.2.2.1 + res.2.2.2 = es + nes + inputSalesTotalBani sites ∧
    (formElig = false → res.2.2.1 = es) := by
  induction sites generalizing ec nec es nes with
  | nil => simp [prosumerFold, inputSalesTotalBani]
  | cons s ss ih =>
      simp only [prosumerFold, List.length_cons, inputSalesTotalBani]
      split
      · rename_i hcond
        have hrec := ih (ec + 1) nec (es + s.electricitySalesIncomeBani) nes
        refine ⟨by omega, by omega, fun hf => ?_⟩
        simp [hf] at hcond
      · have hrec := ih ec (nec + 1) es (nes + s.electricitySalesIncomeBani)
        exact ⟨by omega, by omega, hrec.2.2⟩

/-- Universal `Art. 60 pct. 6` invariants (genuine input-list conservation):
    1. `exemptSalesIncomeBani + nonExemptSalesIncomeBani = inputSalesTotalBani inp.consumptionSites` always.
    2. `totalSalesIncomeBani = inputSalesTotalBani inp.consumptionSites` always.
    3. `exemptSitesCount + nonExemptSitesCount = inp.consumptionSites.length` always.
    4. `OUG 44/2008` entities (`PFA/II/IF`) and legal entities always have `exemptSalesIncomeBani = 0`. -/
theorem art60_6_prosumer_invariants (inp : Art60ProsumerFacts) (out : Art60ProsumerResult)
    (h : evalArt60ProsumerExemption inp = .value out) :
    out.exemptSalesIncomeBani + out.nonExemptSalesIncomeBani = inputSalesTotalBani inp.consumptionSites ∧
    out.totalSalesIncomeBani = inputSalesTotalBani inp.consumptionSites ∧
    out.exemptSitesCount + out.nonExemptSitesCount = inp.consumptionSites.length ∧
    (inp.taxpayerForm ≠ .naturalPersonNonOug44 → out.exemptSalesIncomeBani = 0) := by
  unfold evalArt60ProsumerExemption at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · simp only [Verdict.value.injEq] at h
        rw [← h]
        dsimp only
        have hf := foldProsumer_conservation (inp.taxpayerForm == .naturalPersonNonOug44) inp.consumptionSites 0 0 0 0
        refine ⟨by simpa using hf.2.1, by simpa using hf.2.1, by simpa using hf.1, fun hne => ?_⟩
        have hfalse : (inp.taxpayerForm == .naturalPersonNonOug44) = false := by
          cases htf : inp.taxpayerForm <;> simp_all
        exact hf.2.2 hfalse

/-- Kernel regression suite covering `Art. 60 pct. 1-7`, `HG IV pct. 1`, `Art. 122(5)` activity
    intersection, `Art. 60 pct. 1 lit. e)` effective date & open questions, and `Art. 60 pct. 6` zero-power check. -/
theorem art60_checks :
    -- 1. OPEN QUESTION: disabled heir + post-death suspensive receipt (Art. 111(6^3)) blocks as disputed 60010511
    evalArt60DisabilityExemptionOnCoveredDay {
      disabilityGrade := .severe
      classificationDate := some (ymd 2024 1 10)
      incomeRealizationDay := ymd 2026 5 15
      incomeCategory := .inheritanceRealEstateArt60_1e (.postDeathSuspensiveReceiptArt111_6s3 (ymd 2026 5 15))
      disabilityCertSubmittedToPayer := none
      disabilityCertHeldAtDomicile := some true
    } = .blocked (.disputed scopeIdArt60SuspensiveInheritancePriority) ∧
    -- 2. Mid-succession classification (between death and closing) blocks on mid-succession dispute 60010512
    evalArt60DisabilityExemptionOnCoveredDay {
      disabilityGrade := .severe
      classificationDate := some (ymd 2025 1 1)
      incomeRealizationDay := ymd 2026 5 15
      incomeCategory := .inheritanceRealEstateArt60_1e (.inheritanceSuccessionTransfer (ymd 2024 1 1) (ymd 2026 5 15))
      disabilityCertSubmittedToPayer := none
      disabilityCertHeldAtDomicile := some true
    } = .blocked (.disputed scopeIdArt60MidSuccessionDisabilityTiming) ∧
    -- 3. Pre-Law 104/2020 inheritance on 2020-07-08 -> out of scope
    evalArt60DisabilityExemptionOnCoveredDay {
      disabilityGrade := .severe
      classificationDate := some (ymd 2019 1 1)
      incomeRealizationDay := ymd 2020 7 8
      incomeCategory := .inheritanceRealEstateArt60_1e (.inheritanceSuccessionTransfer (ymd 2018 1 1) (ymd 2020 7 8))
      disabilityCertSubmittedToPayer := none
      disabilityCertHeldAtDomicile := some true
    } = .blocked (.outOfScope scopeIdArt60PreLaw104Inheritance) ∧
    -- 4. Foreign self-declared salary (Art. 82, no RO withholding obligation) exempt with domicile cert only
    evalArt60DisabilityExemptionOnCoveredDay {
      disabilityGrade := .severe
      classificationDate := some (ymd 2026 7 1)
      incomeRealizationDay := ymd 2026 7 1
      incomeCategory := .salaryOrAssimilatedArt60_1b false
      disabilityCertSubmittedToPayer := none
      disabilityCertHeldAtDomicile := some true
    } = .value {
      exemptUnderArt60Pct1 := true
      status := .exemptArt60Pct1
      documentationRequirement := .retainOrPresentJustifyingCertificate
      alreadyNonTaxableUnderArt105 := false
    } ∧
    -- 5. EndedBefore: activity Jan 1..Jun 30, disability Jul 1.. -> 0 exempt days, full 1,810 PIT on 18,100
    evalArt60DisabilityAnnualProration {
      fiscalYear := 2026
      category := .independentActivityRealOrNormArt60_1a
      activityScope := .partialYearActivityIntervals [{ startDay := ymd 2026 1 1, endDay := some (ymd 2026 6 30) }]
      disabilityGrade := .severe
      disabilityIntervals := [{ startDay := ymd 2026 7 1, endDay := none }]
      hasJustifyingCertificate := some true
      preReliefTaxableBaseBani := 1810000
    } = .value {
      categoryEligible := true
      activeDaysInYear := some 181
      exemptCalendarDays := some 0
      taxableCalendarDays := some 181
      exemptBaseExactBani := some 0
      reducedTaxableBaseExactBani := some 1810000
      pitDueExactBani := some 181000
      pitDueArt66Bani := some 181000
    } ∧
    -- 6. PartialActivity: activity Jul 1..Dec 31 while disabled -> 184/184 exempt -> 0 PIT!
    evalArt60DisabilityAnnualProration {
      fiscalYear := 2026
      category := .independentActivityRealOrNormArt60_1a
      activityScope := .partialYearActivityIntervals [{ startDay := ymd 2026 7 1, endDay := some (ymd 2026 12 31) }]
      disabilityGrade := .severe
      disabilityIntervals := [{ startDay := ymd 2026 7 1, endDay := none }]
      hasJustifyingCertificate := some true
      preReliefTaxableBaseBani := 1840000
    } = .value {
      categoryEligible := true
      activeDaysInYear := some 184
      exemptCalendarDays := some 184
      taxableCalendarDays := some 0
      exemptBaseExactBani := some 1840000
      reducedTaxableBaseExactBani := some 0
      pitDueExactBani := some 0
      pitDueArt66Bani := some 0
    } ∧
    -- 7. SimpleIT: repealed IT exemption needs zero R&D fields and does NOT fabricate PIT!
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2026 5 15
      claim := .repealedItSoftwareArt60_2
    } = .value {
      status := .deniedRepealedSectorExemption
      exemptGrossBani := none
      nonExemptExcessGrossBani := none
      perProjectNonExemptTaxableBaseBani := none
      perProjectUnroundedPitExactBani := none
    } ∧
    -- 8. ZeroPower: 0 kW with positive sales -> conflict
    evalArt60ProsumerExemption {
      fiscalYear := 2026
      taxpayerForm := .naturalPersonNonOug44
      consumptionSites := [
        { siteId := 1, isRenewableEnergyPlant := true, soldToContractedElectricitySupplier := true,
          installedPowerHundredthsKw := 0, electricitySalesIncomeBani := 100000 }
      ]
    } = .blocked (.conflict scopeIdArt60ZeroPowerWithSales 6006) := by
  decide +kernel

/-- Kernel regressions for final Art. 60 review fixes: R&D allocation bounds, 2017 16% rate,
    Art. 105 separation, annual proration non-fabrication/validation, and OUG 138/2024 Dec 5 date gate. -/
theorem art60_final5_checks :
    -- 1. Art. 105 agricultural income sets exemptUnderArt60Pct1 := false and alreadyNonTaxableUnderArt105 := true
    evalArt60DisabilityExemptionOnCoveredDay {
      disabilityGrade := .none
      classificationDate := none
      incomeRealizationDay := ymd 2026 5 15
      incomeCategory := .agricultureForestryPiscicultureArt60_1d true
      disabilityCertSubmittedToPayer := none
      disabilityCertHeldAtDomicile := none
    } = .value {
      exemptUnderArt60Pct1 := false
      status := .alreadyNonTaxableArt105
      documentationRequirement := .notApplicableAlreadyNonTaxableArt105
      alreadyNonTaxableUnderArt105 := true
    } ∧
    -- 2. OldSusp (2022-05-01) and HeirBefore138 (2024-12-01) block on pre-OUG 138/2024 (60012024), NOT 60010511
    evalArt60DisabilityExemptionOnCoveredDay {
      disabilityGrade := .severe
      classificationDate := some (ymd 2021 1 1)
      incomeRealizationDay := ymd 2022 5 1
      incomeCategory := .inheritanceRealEstateArt60_1e (.postDeathSuspensiveReceiptArt111_6s3 (ymd 2022 5 1))
      disabilityCertSubmittedToPayer := none
      disabilityCertHeldAtDomicile := some true
    } = .blocked (.outOfScope scopeIdArt60PreOug138SuspensiveReceipt) ∧
    evalArt60DisabilityExemptionOnCoveredDay {
      disabilityGrade := .severe
      classificationDate := some (ymd 2021 1 1)
      incomeRealizationDay := ymd 2024 12 1
      incomeCategory := .inheritanceRealEstateArt60_1e (.postDeathSuspensiveReceiptArt111_6s3 (ymd 2024 12 1))
      disabilityCertSubmittedToPayer := none
      disabilityCertHeldAtDomicile := some true
    } = .blocked (.outOfScope scopeIdArt60PreOug138SuspensiveReceipt) ∧
    -- 3. HeirFrom138 (2024-12-05) stays disputed on 60010511
    evalArt60DisabilityExemptionOnCoveredDay {
      disabilityGrade := .severe
      classificationDate := some (ymd 2021 1 1)
      incomeRealizationDay := ymd 2024 12 5
      incomeCategory := .inheritanceRealEstateArt60_1e (.postDeathSuspensiveReceiptArt111_6s3 (ymd 2024 12 5))
      disabilityCertSubmittedToPayer := none
      disabilityCertHeldAtDomicile := some true
    } = .blocked (.disputed scopeIdArt60SuspensiveInheritancePriority) ∧
    -- 4. IPBrief omits fabricated 365 days; BadCatRev blocks on reversed activity interval
    evalArt60DisabilityAnnualProration {
      fiscalYear := 2026
      category := .intellectualPropertyFinalWithholdingArt72
      activityScope := .partialYearActivityIntervals [{ startDay := ymd 2026 7 1, endDay := some (ymd 2026 7 1) }]
      disabilityGrade := .severe
      disabilityIntervals := [{ startDay := ymd 2026 7 1, endDay := none }]
      hasJustifyingCertificate := some true
      preReliefTaxableBaseBani := 1000000
    } = .value {
      categoryEligible := false
      activeDaysInYear := none
      exemptCalendarDays := none
      taxableCalendarDays := none
      exemptBaseExactBani := none
      reducedTaxableBaseExactBani := none
      pitDueExactBani := none
      pitDueArt66Bani := none
    } ∧
    evalArt60DisabilityAnnualProration {
      fiscalYear := 2026
      category := .nonEligibleAnnualCategory
      activityScope := .partialYearActivityIntervals [{ startDay := ymd 2026 7 2, endDay := some (ymd 2026 7 1) }]
      disabilityGrade := .severe
      disabilityIntervals := [{ startDay := ymd 2026 7 1, endDay := none }]
      hasJustifyingCertificate := some true
      preReliefTaxableBaseBani := 1000000
    } = .blocked (.conflict scopeIdArt60InvalidDisabilityPeriod 1225) ∧
    -- 5. Under2017 uses 16% (728 lei on 4,550 taxable) and ZeroAbove / NonExOver / NoMatchFull block
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2017 11 15
      claim := .rdInnovationArt60_3 {
        isSalaryOrAssimilatedArt76_1_3 := true, workPerformedInRomania := true
        qualifyingEngagementAndInstitution := true, timesheetsAndSalaryAllocationEvidenced := some true
        projectQualifiesOg57AndJointOrder := some true, includedInProjectTeam := true
        hasDefinedOutcomeIndicators := true, personnelExpensesDistinctlyBudgeted := true
        hasSeparateProjectPayrollSheet := some true
        projectGrossSalaryBani := 1000000, remainingProjectPersonnelBudgetBani := 300000
        projectTaxableBaseBani := some 650000, evidencedExemptTaxableBaseBani := some 195000
      }
    } = .value {
      status := .partialExemptionCappedAtProjectBudget
      exemptGrossBani := some 300000
      nonExemptExcessGrossBani := some 700000
      perProjectNonExemptTaxableBaseBani := some 455000
      perProjectUnroundedPitExactBani := some 72800
    } ∧
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2026 5 15
      claim := .rdInnovationArt60_3 {
        isSalaryOrAssimilatedArt76_1_3 := true, workPerformedInRomania := true
        qualifyingEngagementAndInstitution := true, timesheetsAndSalaryAllocationEvidenced := some true
        projectQualifiesOg57AndJointOrder := some true, includedInProjectTeam := true
        hasDefinedOutcomeIndicators := true, personnelExpensesDistinctlyBudgeted := true
        hasSeparateProjectPayrollSheet := some true
        projectGrossSalaryBani := 1000000, remainingProjectPersonnelBudgetBani := 1000000
        projectTaxableBaseBani := some 650000, evidencedExemptTaxableBaseBani := some 10000
      }
    } = .blocked (.conflict scopeIdArt60RdTaxableExceedsGross 6003) ∧
    -- 6. Zero/1-ban/2-ban adjacent budgets + NoBaseZero + PremiseTeam2 + valid zero-budget denials
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2026 5 1
      claim := .rdInnovationArt60_3 {
        isSalaryOrAssimilatedArt76_1_3 := true, workPerformedInRomania := true
        qualifyingEngagementAndInstitution := true, timesheetsAndSalaryAllocationEvidenced := some true
        projectQualifiesOg57AndJointOrder := some true, includedInProjectTeam := true
        hasDefinedOutcomeIndicators := true, personnelExpensesDistinctlyBudgeted := true
        hasSeparateProjectPayrollSheet := some true
        projectGrossSalaryBani := 1000000, remainingProjectPersonnelBudgetBani := 0
        projectTaxableBaseBani := some 650000, evidencedExemptTaxableBaseBani := some 2
      }
    } = .blocked (.conflict scopeIdArt60RdTaxableExceedsGross 6003) ∧
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2026 5 1
      claim := .rdInnovationArt60_3 {
        isSalaryOrAssimilatedArt76_1_3 := true, workPerformedInRomania := true
        qualifyingEngagementAndInstitution := true, timesheetsAndSalaryAllocationEvidenced := some true
        projectQualifiesOg57AndJointOrder := some true, includedInProjectTeam := true
        hasDefinedOutcomeIndicators := true, personnelExpensesDistinctlyBudgeted := true
        hasSeparateProjectPayrollSheet := some true
        projectGrossSalaryBani := 1000000, remainingProjectPersonnelBudgetBani := 0
        projectTaxableBaseBani := some 650000, evidencedExemptTaxableBaseBani := some 650000
      }
    } = .blocked (.conflict scopeIdArt60RdTaxableExceedsGross 6003) ∧
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2026 5 1
      claim := .rdInnovationArt60_3 {
        isSalaryOrAssimilatedArt76_1_3 := true, workPerformedInRomania := true
        qualifyingEngagementAndInstitution := true, timesheetsAndSalaryAllocationEvidenced := some true
        projectQualifiesOg57AndJointOrder := some true, includedInProjectTeam := true
        hasDefinedOutcomeIndicators := true, personnelExpensesDistinctlyBudgeted := true
        hasSeparateProjectPayrollSheet := some true
        projectGrossSalaryBani := 1000000, remainingProjectPersonnelBudgetBani := 0
        projectTaxableBaseBani := none, evidencedExemptTaxableBaseBani := some 100
      }
    } = .blocked (.conflict scopeIdArt60RdTaxableExceedsGross 6003) ∧
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2026 5 1
      claim := .rdInnovationArt60_3 {
        isSalaryOrAssimilatedArt76_1_3 := true, workPerformedInRomania := true
        qualifyingEngagementAndInstitution := true, timesheetsAndSalaryAllocationEvidenced := some true
        projectQualifiesOg57AndJointOrder := some true, includedInProjectTeam := false
        hasDefinedOutcomeIndicators := true, personnelExpensesDistinctlyBudgeted := true
        hasSeparateProjectPayrollSheet := some true
        projectGrossSalaryBani := 1000000, remainingProjectPersonnelBudgetBani := 0
        projectTaxableBaseBani := some 650000, evidencedExemptTaxableBaseBani := some 2
      }
    } = .blocked (.conflict scopeIdArt60RdTaxableExceedsGross 6003) ∧
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2026 5 1
      claim := .rdInnovationArt60_3 {
        isSalaryOrAssimilatedArt76_1_3 := true, workPerformedInRomania := true
        qualifyingEngagementAndInstitution := true, timesheetsAndSalaryAllocationEvidenced := some true
        projectQualifiesOg57AndJointOrder := some true, includedInProjectTeam := true
        hasDefinedOutcomeIndicators := true, personnelExpensesDistinctlyBudgeted := true
        hasSeparateProjectPayrollSheet := some true
        projectGrossSalaryBani := 1000000, remainingProjectPersonnelBudgetBani := 1
        projectTaxableBaseBani := some 650000, evidencedExemptTaxableBaseBani := some 2
      }
    } = .blocked (.conflict scopeIdArt60RdTaxableExceedsGross 6003) ∧
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2026 5 1
      claim := .rdInnovationArt60_3 {
        isSalaryOrAssimilatedArt76_1_3 := true, workPerformedInRomania := true
        qualifyingEngagementAndInstitution := true, timesheetsAndSalaryAllocationEvidenced := some true
        projectQualifiesOg57AndJointOrder := some true, includedInProjectTeam := true
        hasDefinedOutcomeIndicators := true, personnelExpensesDistinctlyBudgeted := true
        hasSeparateProjectPayrollSheet := some true
        projectGrossSalaryBani := 1000000, remainingProjectPersonnelBudgetBani := 2
        projectTaxableBaseBani := some 650000, evidencedExemptTaxableBaseBani := some 2
      }
    } = .value {
      status := .partialExemptionCappedAtProjectBudget
      exemptGrossBani := some 2
      nonExemptExcessGrossBani := some 999998
      perProjectNonExemptTaxableBaseBani := some 649998
      perProjectUnroundedPitExactBani := some ((649998 : Rat) / 10)
    } ∧
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2026 5 1
      claim := .rdInnovationArt60_3 {
        isSalaryOrAssimilatedArt76_1_3 := true, workPerformedInRomania := true
        qualifyingEngagementAndInstitution := true, timesheetsAndSalaryAllocationEvidenced := some true
        projectQualifiesOg57AndJointOrder := some true, includedInProjectTeam := true
        hasDefinedOutcomeIndicators := true, personnelExpensesDistinctlyBudgeted := true
        hasSeparateProjectPayrollSheet := some true
        projectGrossSalaryBani := 1000000, remainingProjectPersonnelBudgetBani := 0
        projectTaxableBaseBani := some 650000, evidencedExemptTaxableBaseBani := none
      }
    } = .value {
      status := .deniedZeroRemainingProjectBudgetArt60_3b
      exemptGrossBani := some 0
      nonExemptExcessGrossBani := some 1000000
      perProjectNonExemptTaxableBaseBani := some 650000
      perProjectUnroundedPitExactBani := some 65000
    } ∧
    evalArt60RdInnovationExemptionOnCoveredDay {
      incomeMonthDay := ymd 2026 5 1
      claim := .rdInnovationArt60_3 {
        isSalaryOrAssimilatedArt76_1_3 := true, workPerformedInRomania := true
        qualifyingEngagementAndInstitution := true, timesheetsAndSalaryAllocationEvidenced := some true
        projectQualifiesOg57AndJointOrder := some true, includedInProjectTeam := true
        hasDefinedOutcomeIndicators := true, personnelExpensesDistinctlyBudgeted := true
        hasSeparateProjectPayrollSheet := some true
        projectGrossSalaryBani := 1000000, remainingProjectPersonnelBudgetBani := 0
        projectTaxableBaseBani := some 650000, evidencedExemptTaxableBaseBani := some 0
      }
    } = .value {
      status := .deniedZeroRemainingProjectBudgetArt60_3b
      exemptGrossBani := some 0
      nonExemptExcessGrossBani := some 1000000
      perProjectNonExemptTaxableBaseBani := some 650000
      perProjectUnroundedPitExactBani := some 65000
    } := by
  decide +kernel

/-- Income realised, or an R&D month, before 1 January 2025 is before coverage. -/
theorem art60_public_rules_before_2025_are_before_coverage
    (dis : Art60DisabilityFacts) (hdis : dis.incomeRealizationDay < ymd 2025 1 1)
    (rd : Art60RdSectorFacts) (hrd : rd.incomeMonthDay < ymd 2025 1 1) :
    evalArt60DisabilityExemption dis = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt60RdInnovationExemption rd = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  exact ⟨by simp [evalArt60DisabilityExemption, hdis], by simp [evalArt60RdInnovationExemption, hrd]⟩

end RoFiscal.Articles.Art60
