-- ABOUTME: Implements Fiscal Code Article 460 (Titlul IX — Calculul impozitului/taxei pe cladirile detinute de persoanele juridice).
-- ABOUTME: Covers Art. 460(1)-(11) for FY 2026: HG 38/39/53 valuation & 5-year revaluation with carry-in, Art. 460(7)/(7^1) waivers preserving report status, assessment-scoped SPV/post notice, shared full-precision intermediate summation with HG 11(n) per-claim rounding, Art. 456(1)/(3) precedence, and honest dual readings for the Art. 460(8) agricultural omission.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Resolve.Resolve
import RoFiscal.Articles.Art489_495s2
import RoFiscal.Articles.Art455_465
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.LocalTaxes

namespace RoFiscal.Articles.TitleIX_X

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Parameters.LocalTaxes

/-!
## Shared `Art. 460` Corporate Building Tax Constants, Types & Evaluators

Owned by `Art460`, kept in `namespace RoFiscal.Articles.TitleIX_X` to preserve exact wire
and catalog fully-qualified names.
-/

def rateAgriculturalPJ              : Rat := 4 / 1000      -- 0.40% (Art. 460(3))
def ratePenaltyPJ5Pct       : Rat := 5 / 100       -- 5.00% (Art. 460(8) notified by Oct 31)

/-- Allocated `Art. 460(5)` PJ building taxable values as of prior Dec 31 (disjoint 3-way split, `D06`). -/
structure CorporateBasePJ where
  home         : Rat
  nonres       : Rat
  agricultural : Rat
deriving DecidableEq, Repr

/-- `Art. 460(6), (7), (7^1), (8)` revaluation / exemption status for a PJ building. -/
inductive UpdateStatusPJ where
  | unknown
  | current
  | stale
  | finalBankruptcy
  | exemptArt456_1
deriving DecidableEq, Repr

/-- `Art. 460(6)` revaluation currency check: a late appraisal filed after March 31 takes effect
    starting next year. `Art. 460(6)` was last amended on 24 December 2020, and a fiscal year before
    `instalmentsFirstCoveredYear`, the first year of the corpus, is before coverage. -/
def evalRevaluationStatusPJ (refYear : Nat) (priorEffectiveYear : Option Nat)
    (valuationRefYear : Nat) (filed : Delivery) : Verdict UpdateStatusPJ :=
  if (refYear : Int) < instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd instalmentsFirstCoveredYear 1 1))
  else
  let prevOk : Verdict Bool :=
    match priorEffectiveYear with
    | none => .value false
    | some old =>
        if old ≥ refYear then .blocked (.conflict 4606 4606)
        else .value (inPriorFiveYears refYear old)
  Core.Verdict.bind prevOk fun alreadyCurrent =>
    if alreadyCurrent then .value .current
    else if valuationRefYear == refYear - 1 then
      Core.Verdict.bind (evalTimely 4606 (ymd (refYear : Int) 3 31) filed) fun timelyFiled =>
        if timelyFiled then .value .current
        else Core.Verdict.bind (requireDisputedFact 4606 priorEffectiveYear) fun _ => .value .stale
    else
      Core.Verdict.bind (requireDisputedFact 4606 priorEffectiveYear) fun _ => .value .stale

/-- Shared `Art. 460(4)` & `HG 1/2016 Titlul IX pct. 11 lit. n)(ii)–(iii)` ordinary-rate component sum:
    when two or more ordinary-rate components are added under `Art. 460(4)`, retains the first two decimal
    places (`TitleIX_Rem.trunc2Decimals`) of each separately calculated component BEFORE addition
    (without intermediate whole-leu rounding). Single-component buildings preserve exact `h + n + a`. -/
def sumOrdinaryComponentsArt460 (h n a : Rat) : Rat :=
  if (h == 0 && a == 0) || (n == 0 && a == 0) || (h == 0 && n == 0) then
    h + n + a
  else
    RoFiscal.Articles.TitleIX_Rem.trunc2Decimals h + RoFiscal.Articles.TitleIX_Rem.trunc2Decimals n + RoFiscal.Articles.TitleIX_Rem.trunc2Decimals a

/-- The first fiscal year without `Art. 460(1)` and `(4)`: `Legea nr. 239/2025 art. XII pct. 32` repeals them,
    and `art. XIII alin. (1) lit. c)`, in the wording of `OUG nr. 52/2026 art. III`, sets 1 January 2028. -/
def residentialCompanyRateLastYear : Nat := 2027

/-- Exact (pre-rounding) `Art. 460(1)–(8)` PJ building tax (`D05`, `D06`, `B2`, `BL-03` fixes):
    - Blocks a `refYear` before `TitleIX_Rem.storedTextFirstYear` as before coverage. `Art. 460(1)–(10)` were
      last amended on 25 July 2022 (`alin. (8), (9)`), so the stored wording governs 2025 too.
    - An exemption of `Art. 456(1)` owes nothing in any covered year (`Art. 460(7^1)`), from
      `exemptionDocumentsFirstYear` with its `documents` (`withExemptionDocuments`). Without them the building is
      taxed like any other, for which a `status` of `.exemptArt456_1` says nothing about its valuation.
    - A residential share after `residentialCompanyRateLastYear` is blocked as `.unresolvedRef 4601`: the
      stored text of that year holds no rate for it.
    - Applies `Art. 456(3)`, `(3^1)` greenhouse/silo relief (`greenhouseBuildingTaxReduction` on `b.agricultural`, while rooms
      used for other economic activities `b.nonres` / `b.home` remain taxable per verbatim `Art. 456(3)`, `BL-03` fix!).
    - 3-way `CorporateBasePJ` (`home`, `nonres`, `agricultural`) with zero-component short-circuit (`D06`)
    - `.exemptArt456_1` -> `0` (`Art. 460(7^1)`)
    - `.finalBankruptcy` -> normal `Art. 460(1)/(2)/(3)` rates (`Art. 460(7)`)
    - `.stale` + timely Oct 31 notice -> `5%` penalty on taxable components (`Art. 460(8)`)
    - `.stale` + NOT notified by Oct 31:
      - If `b.agricultural > 0` (and not exempt under `Art. 456(3)`): **`.blocked (.disputed 46008)`**
        surfacing the verbatim textual omission in `Art. 460(8)` last sentence (`D05` Gold arbitration!).
      - Otherwise: normal `Art. 460(1)/(2)` rates! -/
def evalBuildingTaxPJExact (refYear : Nat) (b : CorporateBasePJ) (status : UpdateStatusPJ)
    (notice : Delivery) (homeRate businessRate : CouncilRate)
    (relief : BuildingRelief456 := .none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  if refYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else if b.home < 0 || b.nonres < 0 || b.agricultural < 0 then .blocked (.conflict 460 460)
  else
  let exemptionV : Verdict Rat :=
    if relief == .exemptArt456_1 || status == .exemptArt456_1 then
      withExemptionDocuments refYear documents (.value 0)
    else .value 1
  Core.Verdict.bind exemptionV fun taxedShare =>
  if taxedShare == 0 then .value 0
  else if residentialCompanyRateLastYear < refYear && 0 < b.home then .blocked (.unresolvedRef 4601)
  else
    let agriMultV : Verdict Rat := match relief with
      | .none | .exemptArt456_1 => .value 1
      | .greenhouseSilo fy => evalBuildingReliefMult456 refYear (.greenhouseSilo fy)
      | .apuseniOrDanubeDeltaDomicile | .domicileSevereDisability | .domicileAccentuatedDisability =>
          .blocked (.conflict 456 460)
    Core.Verdict.bind agriMultV fun agriMult =>
          let effAgri := b.agricultural * agriMult
          if b.home == 0 && b.nonres == 0 && effAgri == 0 then .value 0
          else match status with
          | .exemptArt456_1 | .unknown => .blocked (.disputed 4606)
          | .stale =>
              Core.Verdict.bind (evalTimely 4608 (ymd ((refYear : Int) - 1) 10 31) notice) fun notified =>
                if notified then
                  .value ((b.home + b.nonres + effAgri) * ratePenaltyPJ5Pct)
                else if effAgri > 0 then
                  -- D05 Gold arbitration: verbatim Art. 460(8) last sentence omits alin. (3) agricultural 0.4%!
                  .blocked (.disputed 46008)
                else
                  let hV :=
                    if b.home == 0 then .value (0 : Rat)
                    else Core.Verdict.bind (validateBuildingRate true false homeRate refYear) fun r => .value (b.home * r)
                  Core.Verdict.bind hV fun h =>
                    let nV :=
                      if b.nonres == 0 then .value (0 : Rat)
                      else Core.Verdict.bind (validateBuildingRate false false businessRate refYear) fun r => .value (b.nonres * r)
                    Core.Verdict.bind nV fun n => .value (sumOrdinaryComponentsArt460 h n 0)
          | .current | .finalBankruptcy =>
              let hV :=
                if b.home == 0 then .value (0 : Rat)
                else Core.Verdict.bind (validateBuildingRate true false homeRate refYear) fun r => .value (b.home * r)
              Core.Verdict.bind hV fun h =>
                let nV :=
                  if b.nonres == 0 then .value (0 : Rat)
                  else Core.Verdict.bind (validateBuildingRate false false businessRate refYear) fun r => .value (b.nonres * r)
                Core.Verdict.bind nV fun n => .value (sumOrdinaryComponentsArt460 h n (effAgri * rateAgriculturalPJ))

/-- Whole-leu rounded (`B1` fix!) `Art. 460(1)–(8)` PJ building tax. -/
def evalBuildingTaxPJ (refYear : Nat) (b : CorporateBasePJ) (status : UpdateStatusPJ)
    (notice : Delivery) (homeRate businessRate : CouncilRate)
    (relief : BuildingRelief456 := .none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  Core.Verdict.bind (evalBuildingTaxPJExact refYear b status notice homeRate businessRate relief documents)
    fun exact =>
    .value (roundHalfUpLei exact : Rat)

/-- **U03 (`Art. 460(8)` vs `Art. 460(2)`)**: For any positive non-residential PJ building value `v > 0`
    and any valid normal non-res rate `r ∈ [0.2%, 1.3%]`, the notified 5% penalty strictly exceeds normal
    exact tax (`evalBuildingTaxPJExact`). -/
theorem art460_5pct_penalty_strictly_exceeds_normal (v r : Rat)
    (hv : 0 < v) (hlo : rateNonResMin ≤ r) (hhi : r ≤ rateNonResMax) :
    ∃ pen norm : Rat,
      evalBuildingTaxPJExact 2026 ⟨0, v, 0⟩ .stale (.onDay (ymd 2025 10 31)) ⟨none, none⟩ ⟨some r, none⟩ = .value pen ∧
      evalBuildingTaxPJExact 2026 ⟨0, v, 0⟩ .current .unknown ⟨none, none⟩ ⟨some r, none⟩ = .value norm ∧
      norm < pen := by
  have hv0 : 0 ≤ v := Rat.le_of_lt hv
  have hnv : ¬(v < 0) := Rat.not_lt.mpr hv0
  have hvne0 : (v == 0) = false := beq_false_of_ne (fun h => by rw [h] at hv; exact Rat.lt_irrefl hv)
  have hnlo : ¬(r < rateNonResMin) := Rat.not_lt.mpr hlo
  have hnhi : ¬(rateNonResMax < r) := Rat.not_lt.mpr hhi
  have hlt : r < ratePenaltyPJ5Pct := by
    have h13 : rateNonResMax < ratePenaltyPJ5Pct := by decide +kernel
    grind
  refine ⟨(0 + v + 0 * 1) * ratePenaltyPJ5Pct, 0 + v * r + 0 * 1 * rateAgriculturalPJ, ?_, ?_, ?_⟩
  · unfold evalBuildingTaxPJExact evalTimely
    simp [Core.Verdict.bind, hnv, hvne0, RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear, residentialCompanyRateLastYear]
  · have hfloor : ¬ (companyRateFloorFirstDay ≤ ymd 2026 1 1) := by decide +kernel
    unfold evalBuildingTaxPJExact validateBuildingRate requireInBand sumOrdinaryComponentsArt460
    simp [Core.Verdict.bind, hnv, hvne0, hnlo, hnhi, RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear, residentialCompanyRateLastYear,
      hfloor]
  · have hmul : v * r < v * ratePenaltyPJ5Pct := by
      rw [Rat.mul_comm v r, Rat.mul_comm v ratePenaltyPJ5Pct]
      exact Rat.mul_lt_mul_of_pos_right hlt hv
    grind

end RoFiscal.Articles.TitleIX_X

namespace RoFiscal.Articles.Art460

open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict)

/-!
## 1. Source Text Pins (10 Dec 2026 Official Snapshot — All 12 Active Paragraphs of Art. 460)
-/

private def art460SourcePins : List Cite := [
  { art := 46000, para :=  100, textSha := 0x94566fd4bb2f44f612438fad38130fd6aba867996dcd0d5c60af910bf24dcc28 }, -- Art. 460(1)
  { art := 46000, para :=  200, textSha := 0x2b7743bd9c92600222d01895741346eaf76f1e3e7603f3a23de3e2fd3d284c12 }, -- Art. 460(2)
  { art := 46000, para :=  300, textSha := 0x01fe109e39fc5055f2851669624d58ea663bf3569d9dfec28f074e670c0bae73 }, -- Art. 460(3)
  { art := 46000, para :=  400, textSha := 0x0ac75cb61c40287b8ac19e12455475b4ab7c832ca233814db122880390da2909 }, -- Art. 460(4)
  { art := 46000, para :=  500, textSha := 0xf23ea7a7237b5552d4158282ad7fc1af21aaec56d3f2a82899975c262da8eadb }, -- Art. 460(5)
  { art := 46000, para :=  600, textSha := 0x45a92e6bd361648b3ed7022b8a89b48f172b40451ee0944be8fa2dbd51153eda }, -- Art. 460(6)
  { art := 46000, para :=  700, textSha := 0xe8157d8847f3b8042f004a93a8a6d6f16869672dd6bf7fae195df1685efdc6a4 }, -- Art. 460(7)
  { art := 46000, para :=  701, textSha := 0x70095b74c0a303e605046c999f1383e3802b7b321d14e23b33a37ec3c4f1370c }, -- Art. 460(7^1)
  { art := 46000, para :=  800, textSha := 0x374c5100c36b0a7a725406340dc0ed4ed6a01854f584ad35a779a12108174680 }, -- Art. 460(8)
  { art := 46000, para :=  900, textSha := 0xec70060f1d6b7e9c2ef4d0d6f35404e4aae3258c7ef20c46c568c689b55f8d36 }, -- Art. 460(9)
  { art := 46000, para := 1000, textSha := 0x00a086654f5cc3b36f822573b4beb7eefbaf7cb764bea2ab22baedbe9190aa56 }, -- Art. 460(10)
  { art := 46000, para := 1100, textSha := 0x22cf555c24406f4d7711f7212f5e3f84113098ba1dc0e7696519ea33d8ff2726 }  -- Art. 460(11)
]

theorem art460_source_pins_verified :
    art460SourcePins.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

/-!
## 2. Taxable Value Sources & HG pct. 38 Priority (`Art. 460(5)(a)–(f)` & `Art. 460(11)`, `Norme pct. 38, 39, 53`)
-/

/-- Timely attached appraisal report overriding recent acquisition/construction deeds per
    `HG 1/2016 Titlul IX pct. 38 & pct. 39`. -/
structure Art460TimelyAppraisalOverride where
  reportValueLei : Rat
  valuationAsOfDay : Day
  attachedToLocalDeclaration : Option Bool
  authorizedAppraiser : Option Bool
  compliantWithStandards : Option Bool
deriving DecidableEq, Repr

/-- Statutory source of corporate building taxable value as of 31 December of the preceding year
    (`Art. 460(5)(a)–(f)` & `Art. 460(11)`). -/
inductive Art460ValuationSource where
  | fiscalRecordsArt460_5_a (lastRegisteredValueLei : Rat)
  | appraisalReportArt460_5_b
      (reportValueLei : Rat) (valuationAsOfDay : Day)
      (authorizedAppraiser : Option Bool) (compliantWithStandards : Option Bool)
  | newBuildingPriorYearArt460_5_c (finalConstructionValueLei : Rat) (completionYear : Nat)
  | ownershipTransferArt460_5_d
      (buildingValueInActLei : Option Rat)
      (totalActValueInclLandLei : Option Rat)
      (lastFiscalDatabaseValueLei : Option Rat)
  | financialLeasingAppraisalArt460_5_e
      (reportValueLei : Rat) (valuationAsOfDay : Day)
      (authorizedAppraiser : Option Bool) (compliantWithStandards : Option Bool)
  | buildingChargeOwnerBooksArt460_5_f (ownerAccountingValueLei : Option Rat) (communicatedToHolder : Option Bool)
  | permittedWorksArt460_11 (permitAnnexValueLei : Option Rat) (permitProjectValueLei : Option Rat)
deriving DecidableEq, Repr

/-- Exact statutory basis selected for the building's taxable value. -/
inductive Art460ValuationBasis where
  | letterA_fiscalRecords
  | letterB_appraisalReport
  | letterC_newConstructionPriorYear
  | letterD_transferActDistinctBuildingValue
  | letterD_transferActTotalValueMethodologicalNorms53
  | letterD_fiscalDatabaseFallback
  | letterE_financialLeasingAppraisal
  | letterF_ownerAccountingBooksForCharge
  | para11_permitAnnexOrProject
  | methodologicalNorms38_timelyAppraisalPriority
deriving DecidableEq, Repr

/-- Certified corporate building taxable value as of 31 December 2025 for FY 2026. -/
structure Art460TaxableValueResult where
  valuationReferenceDay : Day
  appliedBasis : Art460ValuationBasis
  taxableValueLei : Rat
deriving DecidableEq, Repr

private def evalPositiveVal (code : Nat) (v : Rat) : Verdict Rat :=
  if v ≤ 0 then .blocked (.conflict code code) else .value v

private def evalAppraisalQualification (authKey stdKey : FactKey) (authorized compliant : Option Bool) : Verdict Unit :=
  if authorized == some false || compliant == some false then
    .blocked (.conflict 46005 46006)
  else match authorized, compliant with
  | some true, some true => .value ()
  | _, _ =>
      let mf :=
        (if authorized.isNone then [authKey] else []) ++
        (if compliant.isNone then [stdKey] else [])
      .blocked (.missing mf)

private def evalAppraisalAsOf (refDay asOfDay : Day) : Verdict Unit :=
  if asOfDay != refDay then .blocked (.conflict 46005 46006) else .value ()

/-- Select and validate the corporate building taxable value of fiscal year `refYear` as of 31 December of the
    year before under `Art. 460(5)(a)–(f)`, `Art. 460(11)`, and `HG 1/2016 Titlul IX pct. 38, 39 & 53`:
    - `Art. 460(5)` was last amended on 24 December 2020 and keeps its wording in the version of 1 January
      2028, so every year from `TitleIX_Rem.storedTextFirstYear` is covered. `Art. 460(11)` exists from
      25 February 2026 (`OUG nr. 7/2026 art. V`), so a 2025 assessment cannot use it (`.conflict 46011 2025`).
    - Validates `distinct ≤ total` when both figures appear in an ownership transfer act (`letter d`).
    - Enforces `valuationAsOfDay` on 31 December of the year before (`HG pct. 39(1)`) on appraisal reports
      (`b`, `e`, override).
    - Applies `HG pct. 38` priority when a valid timely attached appraisal report coexists with a
      recent acquisition deed (`d`), recent construction (`c`), or prior fiscal record (`a`). -/
def evalArt460TaxableValue
    (refYear : Nat)
    (source : Art460ValuationSource)
    (timelyAttachedAppraisalOpt : Option Art460TimelyAppraisalOverride := none) :
    Verdict Art460TaxableValueResult :=
  if refYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else
    let refDay : Day := ymd ((refYear : Int) - 1) 12 31
    let primaryV : Verdict Art460TaxableValueResult :=
      match source with
      | .fiscalRecordsArt460_5_a v =>
          Core.Verdict.bind (evalPositiveVal 46005 v) fun val =>
            .value ⟨refDay, .letterA_fiscalRecords, val⟩
      | .appraisalReportArt460_5_b v asOf auth std =>
          Core.Verdict.bind
            (evalAppraisalQualification
              (FactKey.inputFact "source_appraisal_report_art460_5_b_authorized_appraiser" [])
              (FactKey.inputFact "source_appraisal_report_art460_5_b_compliant_with_standards" [])
              auth std) fun _ =>
            Core.Verdict.bind (evalAppraisalAsOf refDay asOf) fun _ =>
              Core.Verdict.bind (evalPositiveVal 46005 v) fun val =>
                .value ⟨refDay, .letterB_appraisalReport, val⟩
      | .newBuildingPriorYearArt460_5_c v completionYear =>
          if completionYear + 1 != refYear then
            .blocked (.conflict 46005 46005)
          else
            Core.Verdict.bind (evalPositiveVal 46005 v) fun val =>
              .value ⟨refDay, .letterC_newConstructionPriorYear, val⟩
      | .ownershipTransferArt460_5_d distinctOpt totalOpt dbFallbackOpt =>
          match distinctOpt, totalOpt with
          | some d, some tot =>
              if tot < d then .blocked (.conflict 46005 46005)
              else
                Core.Verdict.bind (evalPositiveVal 46005 d) fun val =>
                  .value ⟨refDay, .letterD_transferActDistinctBuildingValue, val⟩
          | some d, none =>
              Core.Verdict.bind (evalPositiveVal 46005 d) fun val =>
                .value ⟨refDay, .letterD_transferActDistinctBuildingValue, val⟩
          | none, some tot =>
              -- Norme pct. 53: when building value is not separated in the transfer act, use total act value.
              Core.Verdict.bind (evalPositiveVal 46005 tot) fun val =>
                .value ⟨refDay, .letterD_transferActTotalValueMethodologicalNorms53, val⟩
          | none, none =>
              -- Art. 460(5)(d) sent. 2: when no value is specified in transfer documents, use last DB value.
              match dbFallbackOpt with
              | none =>
                  .blocked (.missing [
                    FactKey.inputFact "source_ownership_transfer_art460_5_d_building_value_in_act_lei" [],
                    FactKey.inputFact "source_ownership_transfer_art460_5_d_total_act_value_incl_land_lei" [],
                    FactKey.inputFact "source_ownership_transfer_art460_5_d_last_fiscal_database_value_lei" []
                  ])
              | some dbVal =>
                  Core.Verdict.bind (evalPositiveVal 46005 dbVal) fun val =>
                    .value ⟨refDay, .letterD_fiscalDatabaseFallback, val⟩
      | .financialLeasingAppraisalArt460_5_e v asOf auth std =>
          Core.Verdict.bind
            (evalAppraisalQualification
              (FactKey.inputFact "source_financial_leasing_appraisal_art460_5_e_authorized_appraiser" [])
              (FactKey.inputFact "source_financial_leasing_appraisal_art460_5_e_compliant_with_standards" [])
              auth std) fun _ =>
            Core.Verdict.bind (evalAppraisalAsOf refDay asOf) fun _ =>
              Core.Verdict.bind (evalPositiveVal 46005 v) fun val =>
                .value ⟨refDay, .letterE_financialLeasingAppraisal, val⟩
      | .buildingChargeOwnerBooksArt460_5_f valOpt communicatedOpt =>
          match communicatedOpt, valOpt with
          | some true, some v =>
              Core.Verdict.bind (evalPositiveVal 46005 v) fun val =>
                .value ⟨refDay, .letterF_ownerAccountingBooksForCharge, val⟩
          | some false, _ => .blocked (.disputed 46005)
          | none, _ | _, none =>
              let mf :=
                (if communicatedOpt.isNone then [FactKey.inputFact "source_building_charge_owner_books_art460_5_f_communicated_to_holder" []] else []) ++
                (if valOpt.isNone then [FactKey.inputFact "source_building_charge_owner_books_art460_5_f_owner_accounting_value_lei" []] else [])
              .blocked (.missing mf)
      | .permittedWorksArt460_11 annexOpt projectOpt =>
          if refYear < 2026 then .blocked (.conflict 46011 2025) else -- statutory-date: OUG nr. 7/2026 Art. V pct. 1 (Art. 460(11))
          match annexOpt, projectOpt with
          | none, none =>
              .blocked (.missing [
                FactKey.inputFact "source_permitted_works_art460_11_permit_annex_value_lei" [],
                FactKey.inputFact "source_permitted_works_art460_11_permit_project_value_lei" []
              ])
          | some a, none =>
              Core.Verdict.bind (evalPositiveVal 46011 a) fun val =>
                .value ⟨refDay, .para11_permitAnnexOrProject, val⟩
          | none, some p =>
              Core.Verdict.bind (evalPositiveVal 46011 p) fun val =>
                .value ⟨refDay, .para11_permitAnnexOrProject, val⟩
          | some a, some p =>
              if a != p then .blocked (.conflict 46011 46011)
              else Core.Verdict.bind (evalPositiveVal 46011 a) fun val =>
                .value ⟨refDay, .para11_permitAnnexOrProject, val⟩
    match timelyAttachedAppraisalOpt with
    | none => primaryV
    | some ov =>
        match ov.attachedToLocalDeclaration with
        | none => .blocked (.missing [FactKey.inputFact "timely_attached_appraisal_opt_attached_to_local_declaration" []])
        | some false => .blocked (.conflict 46005 46006)
        | some true =>
            Core.Verdict.bind
              (evalAppraisalQualification
                (FactKey.inputFact "timely_attached_appraisal_opt_authorized_appraiser" [])
                (FactKey.inputFact "timely_attached_appraisal_opt_compliant_with_standards" [])
                ov.authorizedAppraiser ov.compliantWithStandards) fun _ =>
              Core.Verdict.bind (evalAppraisalAsOf refDay ov.valuationAsOfDay) fun _ =>
                Core.Verdict.bind (evalPositiveVal 46005 ov.reportValueLei) fun ovVal =>
                  match source with
                  | .ownershipTransferArt460_5_d none none none =>
                      -- HG 1/2016 Titlul IX pct. 38: valid timely attached appraisal takes priority even when
                      -- transfer deed specifies no price and DB fallback is omitted.
                      .value ⟨refDay, .methodologicalNorms38_timelyAppraisalPriority, ovVal⟩
                  | .fiscalRecordsArt460_5_a _
                  | .newBuildingPriorYearArt460_5_c _ _
                  | .ownershipTransferArt460_5_d _ _ _ =>
                      -- Validate supplied deed/construction consistency first (retaining inconsistent deed guard!).
                      Core.Verdict.bind primaryV fun _ =>
                        .value ⟨refDay, .methodologicalNorms38_timelyAppraisalPriority, ovVal⟩
                  | .appraisalReportArt460_5_b v _ _ _ =>
                      Core.Verdict.bind primaryV fun prim =>
                        if v == ovVal then .value prim else .blocked (.conflict 46005 46005)
                  | _ =>
                      Core.Verdict.bind primaryV fun _ => .blocked (.conflict 46005 46005)

/-!
## 3. Five-Year Revaluation Obligation, Exemptions & Late-Report Carry-In (`Art. 460(6), (7), (7^1)`, `HG pct. 39`)
-/

/-- Owner bankruptcy status for `Art. 460(7)` (only a FINAL bankruptcy judgment of the building owner triggers waiver). -/
inductive Art460BankruptcyStatus where
  | none
  | insolvencyOrNonFinalBankruptcy
  | finalBankruptcyJudgmentOfOwner
  | unknown
deriving DecidableEq, Repr

/-- Building exemption category for `Art. 460(7^1)` (only externally established `Art. 456(1)` waives the 5-year update). -/
inductive Art460BuildingExemptionKind where
  | none
  | exemptArt456_1
  | optionalLocalArt456_2
  | greenhouseSiloArt456_3
  | unknown
deriving DecidableEq, Repr

/-- Prior valuation history before `refYear = 2026` (`Art. 460(6)`), including explicit carry-in of a valid
    prior-year late report that took effect on `1 January 2026`. -/
inductive Art460PriorValuationHistory where
  | effectiveInYear (year : Nat)
  | priorYearLateReportEffectiveThisYear (priorValuationAsOfDay : Day) (priorFiledDay : Day)
  | noValuationInLastFiveYears
  | unknown
deriving DecidableEq, Repr

/-- Appraisal report submitted during `refYear = 2026` (`Art. 460(6)` & `HG 1/2016 Titlul IX pct. 39(1)–(2)`). -/
inductive Art460ValuationSubmission where
  | noReportSubmitted
  | reportSubmitted
      (valuationAsOfDay : Day)
      (filedDay : Day)
      (attachedToLocalDeclaration : Option Bool)
      (authorizedAppraiser : Option Bool)
      (compliantWithStandards : Option Bool)
deriving DecidableEq, Repr

/-- Reason why the `Art. 460(6)` five-year update obligation does or does not apply. -/
inductive Art460UpdateExemptionReason where
  | noneApplies
  | finalBankruptcyArt460_7
  | exemptBuildingArt456_1Art460_7_1
deriving DecidableEq, Repr

/-- Qualification and timing outcome of a submitted appraisal report (`Art. 460(6)` & `HG pct. 39`). -/
inductive Art460ReportValidity where
  | noReport
  | waivedNotAssessed
  | validTimelyForRefYear
  | validLateEffectiveNextYear
  | invalidUnqualifiedOrUnattachedReport
  | invalidValuationAsOfDate
deriving DecidableEq, Repr

/-- Certified FY 2026 `Art. 460(6), (7), (7^1)` five-year revaluation obligation and effective-date result. -/
structure Art460RevaluationResult where
  fiveYearUpdateRequired : Bool
  updateStatus : RoFiscal.Articles.TitleIX_X.UpdateStatusPJ
  exemptionReason : Art460UpdateExemptionReason
  firstPaymentDueDay : Day
  submittedReportValidity : Art460ReportValidity
  submittedReportEffectiveFromDay : Option Day
deriving DecidableEq, Repr

private def reportWaivedValidity : Art460ValuationSubmission → Art460ReportValidity
  | .noReportSubmitted => .noReport
  | .reportSubmitted _ _ _ _ _ => .waivedNotAssessed

/-- Evaluate the `Art. 460(6)` 5-year valuation update obligation of fiscal year `refYear`, `Art. 460(7)` owner
    final-bankruptcy waiver, `Art. 460(7^1)` `Art. 456(1)` exemption waiver, prior-year late-report carry-in, and
    `HG pct. 39` requirements on newly filed reports (value as of 31 December of the year before, filed within
    `refYear`, attached to local fiscal declaration, authorized appraiser, compliant with valuation standards).
    `Art. 460(6)–(7^1)` were last amended on 24 December 2020 and keep their wording in the version of
    1 January 2028, so every year from `TitleIX_Rem.storedTextFirstYear` is covered.
    From `exemptionDocumentsFirstYear` = 2027 (`Art. 456(1^1)`, `OUG nr. 54/2026 art. 10 alin. (1) pct. 14`), the
    `Art. 460(7^1)` exemption waiver checks `withExemptionDocuments` before waiving the 5-year update, while
    preserving the independent `Art. 460(7)` final-bankruptcy waiver. A building whose exemption is lost for want of
    documents is not one of the "clădirilor care sunt scutite", so its valuation has to be updated. -/
def evalArt460RevaluationObligation
    (refYear : Nat)
    (bankruptcy : Art460BankruptcyStatus)
    (exemption : Art460BuildingExemptionKind)
    (priorValuation : Art460PriorValuationHistory)
    (submittedReport : Art460ValuationSubmission)
    (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := {}) : Verdict Art460RevaluationResult :=
  if refYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else
    let y : Int := refYear
    Core.Verdict.bind (evalNextWorkingDayVerdict (ymd y 3 31)) fun due1 =>
      let exemptionV : Verdict Art460BuildingExemptionKind :=
        if exemption != .exemptArt456_1 then .value exemption
        else
          let taxedShare := RoFiscal.Articles.TitleIX_X.withExemptionDocumentsFacts
            (FactKey.inputFact "documents_filing" [])
            (FactKey.inputFact "documents_issued_date" [])
            (FactKey.inputFact "documents_lodged_date" [])
            refYear documents (.value 0)
          if bankruptcy == .finalBankruptcyJudgmentOfOwner && taxedShare != .value 0 then .value .none
          else taxedShare.map fun share => if share == 0 then exemption else .none
      Core.Verdict.bind exemptionV fun exemption =>
      match exemption, bankruptcy with
      | .exemptArt456_1, _ =>
          .value ⟨false, .exemptArt456_1, .exemptBuildingArt456_1Art460_7_1, due1,
            reportWaivedValidity submittedReport, none⟩
      | _, .finalBankruptcyJudgmentOfOwner =>
          .value ⟨false, .finalBankruptcy, .finalBankruptcyArt460_7, due1,
            reportWaivedValidity submittedReport, none⟩
      | .unknown, _ => .blocked (.missing [FactKey.inputFact "exemption" []])
      | _, .unknown => .blocked (.missing [FactKey.inputFact "bankruptcy" []])
      | _, _ =>
          -- Step 1: Reject supplied impossible prior history (future years, malformed carry-in) up front,
          -- WITHOUT blocking on missing (.unknown) prior history yet!
          let priorOptV : Verdict (Option Bool) :=
            match priorValuation with
            | .effectiveInYear old =>
                if old ≥ refYear then .blocked (.conflict 4606 4606)
                else .value (some (RoFiscal.Articles.TitleIX_X.inPriorFiveYears refYear old))
            | .priorYearLateReportEffectiveThisYear priorAsOf priorFiled =>
                -- A valid late report of the year before (value as of 31 December two years before, filed after
                -- the first payment term of that year, 31 March moved to the next working day) takes effect on
                -- 1 January of `refYear`.
                Core.Verdict.bind (evalNextWorkingDayVerdict (ymd (y - 1) 3 31)) fun priorDue =>
                  if priorAsOf != ymd (y - 2) 12 31 || priorFiled ≤ priorDue || ymd (y - 1) 12 31 < priorFiled then
                    .blocked (.conflict 4606 4606)
                  else
                    .value (some true)
            | .noValuationInLastFiveYears => .value (some false)
            | .unknown => .value none
          Core.Verdict.bind priorOptV fun priorCurrentOpt =>
            let requirePriorStatus : Verdict RoFiscal.Articles.TitleIX_X.UpdateStatusPJ :=
              match priorCurrentOpt with
              | none => .blocked (.missing [FactKey.inputFact "prior_valuation" []])
              | some alreadyCurrent => .value (if alreadyCurrent then .current else .stale)
            match submittedReport with
            | .noReportSubmitted =>
                Core.Verdict.bind requirePriorStatus fun priorStatus =>
                  .value ⟨true, priorStatus, .noneApplies, due1, .noReport, none⟩
            | .reportSubmitted asOfDay filedDay attachedOpt authOpt stdOpt =>
                -- HG pct. 39(2): the report of `refYear` is filed within that calendar year.
                if filedDay < ymd y 1 1 || ymd y 12 31 < filedDay then
                  .blocked (.conflict 4606 4606)
                else if attachedOpt == some false || authOpt == some false || stdOpt == some false then
                  Core.Verdict.bind requirePriorStatus fun priorStatus =>
                    .value ⟨true, priorStatus, .noneApplies, due1, .invalidUnqualifiedOrUnattachedReport, none⟩
                else
                  match attachedOpt, authOpt, stdOpt with
                  | some true, some true, some true =>
                      -- HG pct. 39(1): the new report reflects the value as of 31 December of the year before.
                      if asOfDay != ymd (y - 1) 12 31 then
                        Core.Verdict.bind requirePriorStatus fun priorStatus =>
                          .value ⟨true, priorStatus, .noneApplies, due1, .invalidValuationAsOfDate, none⟩
                      else if filedDay ≤ due1 then
                        -- A compliant report filed by the first term establishes current status immediately even
                        -- when prior history is unknown (matches evalRevaluationStatusPJ).
                        .value ⟨true, .current, .noneApplies, due1, .validTimelyForRefYear, some (ymd y 1 1)⟩
                      else
                        -- Art. 460(6) sent. 2: a report filed after the first term takes effect on 1 January next.
                        Core.Verdict.bind requirePriorStatus fun priorStatus =>
                          .value ⟨true, priorStatus, .noneApplies, due1, .validLateEffectiveNextYear, some (ymd (y + 1) 1 1)⟩
                  | _, _, _ =>
                      let mf :=
                        (if attachedOpt.isNone then [FactKey.inputFact "submitted_report_report_submitted_attached_to_local_declaration" []] else []) ++
                        (if authOpt.isNone then [FactKey.inputFact "submitted_report_report_submitted_authorized_appraiser" []] else []) ++
                        (if stdOpt.isNone then [FactKey.inputFact "submitted_report_report_submitted_compliant_with_standards" []] else [])
                      .blocked (.missing mf)

/-!
## 4. Local Council & Bucharest General Council Rate Authority (`Art. 460(10)`, `Art. 455(3)`)
-/

inductive Art460BucharestSector where
  | sector1 | sector2 | sector3 | sector4 | sector5 | sector6
deriving DecidableEq, Repr

inductive Art460BuildingTerritory where
  | commune
  | town
  | municipality
  | bucharestSector (sector : Art460BucharestSector)
deriving DecidableEq, Repr

inductive Art460EnactingAuthority where
  | localCouncil
  | bucharestGeneralCouncil
  | bucharestSectorCouncil
deriving DecidableEq, Repr

inductive Art460RateCompetence where
  | localCouncilHcl
  | bucharestGeneralCouncilHcgmb
deriving DecidableEq, Repr

inductive Art460BudgetDestination where
  | communeLocalBudget
  | townLocalBudget
  | municipalityLocalBudget
  | bucharestSectorLocalBudget (sector : Art460BucharestSector)
deriving DecidableEq, Repr

structure Art460RateAuthorityResult where
  competentRateAuthority : Art460RateCompetence
  recipientLocalBudget : Art460BudgetDestination
  enactingAuthorityValid : Option Bool
  validatedResidentialRate : Option Rat
  validatedNonresidentialRate : Option Rat
  statutoryAgriculturalRate : Rat
deriving DecidableEq, Repr

/-- `Art. 460(10)` & `Art. 455(3)`: identifies the deliberative authority competent to set
    `Art. 460(1)` (`0.08%–0.2%`) and `Art. 460(2)` (`0.2%–1.3%`) rates (local council outside Bucharest;
    General Council of the Municipality of Bucharest / CGMB for Bucharest sectors).
    NOTE: `enactingAuthorityValid` and numeric band validation are evaluated independently so callers
    can inspect whether supplied figures lie within statutory bands even when the enacting authority
    is flagged invalid (e.g., a Bucharest sector council). -/
def evalArt460RateAuthority
    (territory : Art460BuildingTerritory)
    (enactingAuthority : Option Art460EnactingAuthority)
    (residentialRateOpt : Option Rat)
    (nonresidentialRateOpt : Option Rat) : Verdict Art460RateAuthorityResult :=
  let (competent, budget) : Art460RateCompetence × Art460BudgetDestination :=
    match territory with
    | .commune => (.localCouncilHcl, .communeLocalBudget)
    | .town => (.localCouncilHcl, .townLocalBudget)
    | .municipality => (.localCouncilHcl, .municipalityLocalBudget)
    | .bucharestSector s => (.bucharestGeneralCouncilHcgmb, .bucharestSectorLocalBudget s)
  let authOk : Option Bool :=
    match enactingAuthority with
    | none => none
    | some .localCouncil => some (competent == .localCouncilHcl)
    | some .bucharestGeneralCouncil => some (competent == .bucharestGeneralCouncilHcgmb)
    | some .bucharestSectorCouncil => some false
  let resV : Verdict (Option Rat) :=
    match residentialRateOpt with
    | none => .value none
    | some r =>
        if r < RoFiscal.Articles.TitleIX_X.rateResMin || RoFiscal.Articles.TitleIX_X.rateResMax < r then .blocked (.conflict 46010 46010)
        else .value (some r)
  let nonresV : Verdict (Option Rat) :=
    match nonresidentialRateOpt with
    | none => .value none
    | some r =>
        if r < RoFiscal.Articles.TitleIX_X.rateNonResMin || RoFiscal.Articles.TitleIX_X.rateNonResMax < r then .blocked (.conflict 46010 46010)
        else .value (some r)
  Core.Verdict.bind resV fun vRes =>
    Core.Verdict.bind nonresV fun vNonRes =>
      .value ⟨competent, budget, authOk, vRes, vNonRes, RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ⟩

/-!
## 5. Assessment-Scoped SPV/Post Notice (`Art. 460(8)`), Mixed-Use Allocation (`Art. 460(4)`),
##    Agricultural Eligibility (`Art. 460(3)`), HG 11(n) Rounding, and Owner Difference (`Art. 460(9)`)
-/

/-- Communication channel used by the local tax authority for the `Art. 460(8)` revaluation notice. -/
inductive Art460NoticeChannel where
  | noneSent
  | spvPublication
  | post
  | otherInvalidChannel
  | unknown
deriving DecidableEq, Repr

/-- Full `Art. 460(8)` & `Law 252/2022` notice communication evidence:
    must be served on the building owner by the competent local tax authority for submitting a
    revaluation report, cover the current `refYear` assessment (an unrelated earlier-year notice
    alone does NOT suffice), use SPV for SPV-enrolled taxpayers or post for non-enrolled taxpayers,
    and be communicated on or before 31 October of `refYear - 1`. -/
structure Art460NoticeFacts where
  enrolledInSpv : Option Bool
  channel : Art460NoticeChannel
  communicatedDay : Option Day
  appliesToCurrentAssessment : Option Bool := none
  servedOnOwnerByCompetentAuthority : Option Bool := none
  forRevaluationReportSubmission : Option Bool := none
deriving DecidableEq, Repr

/-- Evaluate whether the `Art. 460(8)` revaluation notice validly triggers the 5% stale-valuation rate
    for `refYear` (checking decisive failures — including late date even when channel is unknown —
    before channel/SPV enrollment, competent-authority service on owner, revaluation-report purpose,
    and applicability to THIS assessment). -/
def evalArt460NoticeValidTimely (refYear : Nat) (n : Art460NoticeFacts) : Verdict Bool :=
  if refYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1)) else
  let cutoff : Day := ymd ((refYear : Int) - 1) 10 31
  let lateDate : Bool := match n.communicatedDay with | some d => cutoff < d | none => false
  if n.channel == .noneSent ||
     n.channel == .otherInvalidChannel ||
     lateDate ||
     n.servedOnOwnerByCompetentAuthority == some false ||
     n.forRevaluationReportSubmission == some false ||
     n.appliesToCurrentAssessment == some false then
    .value false
  else
    match n.channel with
    | .spvPublication | .post =>
        let expectedSpv : Bool := n.channel == .spvPublication
        match n.enrolledInSpv with
        | some enrolled =>
            if enrolled != expectedSpv then .value false
            else
              match n.communicatedDay, n.servedOnOwnerByCompetentAuthority,
                    n.forRevaluationReportSubmission, n.appliesToCurrentAssessment with
              | some _, some true, some true, some true => .value true
              | _, _, _, _ =>
                  let mf :=
                    (if n.communicatedDay.isNone then [FactKey.inputFact "notice_communicated_date" []] else []) ++
                    (if n.servedOnOwnerByCompetentAuthority.isNone then [FactKey.inputFact "notice_served_on_owner_by_competent_authority" []] else []) ++
                    (if n.forRevaluationReportSubmission.isNone then [FactKey.inputFact "notice_for_revaluation_report_submission" []] else []) ++
                    (if n.appliesToCurrentAssessment.isNone then [FactKey.inputFact "notice_applies_to_current_assessment" []] else [])
                  .blocked (.missing mf)
        | none => .blocked (.missing [FactKey.inputFact "notice_enrolled_in_spv" []])
    | _ => .blocked (.missing [FactKey.inputFact "notice_channel" []])

/-- `Art. 460(4)` & `HG 1/2016 Titlul IX pct. 47`: either directly allocated component bases OR
    total taxable value allocated proportionally by gross built area (`suprafața construită desfășurată`). -/
inductive Art460BaseAllocationSpec where
  | directAllocatedValues (homeLei nonresLei agriculturalLei : Rat)
  | proportionalByGrossBuiltArea (totalTaxableValueLei residentialAreaSqm nonresAreaSqm agriculturalAreaSqm : Rat)
deriving DecidableEq, Repr

/-- `HG 1/2016 Titlul IX pct. 41–42` agricultural activity qualification for `Art. 460(3)`:
    CAEN groups `011–016` used exclusively for agricultural activities. -/
inductive Art460AgriculturalEligibility where
  | notApplicableNoAgriculturalUse
  | caenQualified (caenGroup3Digit : Nat) (usedExclusivelyForAgriculture : Option Bool)
deriving DecidableEq, Repr

inductive Art460AppliedRegime where
  | exemptZero
  | ordinaryRates
  | penalty5PctNotified
  | staleUnnotifiedOrdinaryRates
  | staleUnnotifiedDisputedAgriculturalOmission
deriving DecidableEq, Repr

/-- Tax outcome under `Art. 460(1)–(4), (6)–(8)`: preserves exact unrounded component and aggregate audit
    amounts separately while computing `totalPayableLei` via shared `TitleIX_X.sumOrdinaryComponentsArt460`
    (`HG 1/2016 pct. 11 lit. n)(ii)–(iii)` two-decimal truncation per ordinary component before `Art. 460(4)`
    addition and final whole-leu rounding; single aggregate levy for timely notified `5%`).
    When stale + unnotified + positive agricultural base, BOTH readings (`Art. 460(3)` `0.4%` AND
    `Art. 460(2)` validated `businessRate`) are ALWAYS computed. -/
inductive Art460TaxStatus where
  | determined
      (homeTaxExactLei nonresTaxExactLei agriculturalTaxExactLei totalExactLei : Rat)
      (totalPayableLei : Int)
  | disputedArt460_8AgriculturalOmission
      (homeTaxExactLei nonresTaxExactLei teleologicalPara3AgriculturalTaxExactLei : Rat)
      (teleologicalTotalPayableLei : Int)
      (literalPara2AgriculturalTaxExactLei : Rat)
      (literalTotalPayableLei : Int)
deriving DecidableEq, Repr

structure Art460CorporateTaxResult where
  allocatedHomeBaseLei : Rat
  allocatedNonresBaseLei : Rat
  allocatedAgriculturalBaseLei : Rat
  noticeValidAndTimely : Option Bool
  appliedRegime : Art460AppliedRegime
  outcome : Art460TaxStatus
deriving DecidableEq, Repr

private def allocateCorporateBase (spec : Art460BaseAllocationSpec) : Verdict RoFiscal.Articles.TitleIX_X.CorporateBasePJ :=
  match spec with
  | .directAllocatedValues h n a =>
      if h < 0 || n < 0 || a < 0 then .blocked (.conflict 460 460)
      else .value ⟨h, n, a⟩
  | .proportionalByGrossBuiltArea totalVal rArea nArea aArea =>
      let totalArea := rArea + nArea + aArea
      if totalVal < 0 || rArea < 0 || nArea < 0 || aArea < 0 || totalArea ≤ 0 then
        .blocked (.conflict 460 460)
      else
        .value ⟨totalVal * (rArea / totalArea), totalVal * (nArea / totalArea), totalVal * (aArea / totalArea)⟩

private def evalAgriculturalBase (b : RoFiscal.Articles.TitleIX_X.CorporateBasePJ) (elig : Art460AgriculturalEligibility) : Verdict RoFiscal.Articles.TitleIX_X.CorporateBasePJ :=
  if b.agricultural == 0 then
    .value b
  else
    match elig with
    | .notApplicableNoAgriculturalUse => .blocked (.conflict 46003 46003)
    | .caenQualified caen exclOpt =>
        match exclOpt with
        | none => .blocked (.missing [FactKey.inputFact "agricultural_eligibility_caen_qualified_used_exclusively_for_agriculture" []])
        | some true =>
            if 11 ≤ caen && caen ≤ 16 then .value b
            else .value ⟨b.home, b.nonres + b.agricultural, 0⟩
        | some false =>
            -- Norme pct. 42: non-exclusive agricultural use does not qualify for 0.4%; taxed as ordinary non-res.
            .value ⟨b.home, b.nonres + b.agricultural, 0⟩

private def combineTwoMissingVerdicts {α β : Type} (va : Verdict α) (vb : Verdict β) : Verdict (α × β) :=
  match va, vb with
  | .value a, .value b => .value (a, b)
  | .blocked (.missing ma), .blocked (.missing mb) => .blocked (.missing (ma ++ mb).eraseDups)
  | .blocked b, _ => .blocked b
  | _, .blocked b => .blocked b
  | _, _ => Core.Verdict.bind va (fun a => Core.Verdict.bind vb (fun b => .value (a, b)))

/-- The relief and the valuation status a building is taxed with in a fiscal year. An exemption of `Art. 456(1)`, stated
    as `relief` or as `status`, holds with its documents only (`Art. 456(1^1)`, `withExemptionDocumentsFacts`). Without
    them the building is taxed like any other. A `status` that names the exemption then says nothing about the 5-year
    valuation, so it becomes `.unknown`. -/
private def evalReliefWithDocuments (refYear : Nat) (relief : RoFiscal.Articles.TitleIX_X.BuildingRelief456)
    (status : RoFiscal.Articles.TitleIX_X.UpdateStatusPJ)
    (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments) :
    Verdict (RoFiscal.Articles.TitleIX_X.BuildingRelief456 × RoFiscal.Articles.TitleIX_X.UpdateStatusPJ) :=
  if relief == .exemptArt456_1 || status == .exemptArt456_1 then
    Core.Verdict.bind
      (RoFiscal.Articles.TitleIX_X.withExemptionDocumentsFacts
        (FactKey.inputFact "documents_filing" [])
        (FactKey.inputFact "documents_issued_date" [])
        (FactKey.inputFact "documents_lodged_date" [])
        refYear documents (.value 0)) fun taxedShare =>
      if taxedShare == 0 then .value (relief, status)
      else .value (if relief == .exemptArt456_1 then .none else relief,
                   if status == .exemptArt456_1 then .unknown else status)
  else .value (relief, status)

/-- Corporate building tax of fiscal year `refYear` under `Art. 460(1)–(4), (6)–(8)` & `HG 1/2016 pct. 11(n), 41–42, 47`:
    - Every year from `TitleIX_Rem.storedTextFirstYear`: the rates keep the wording of `Art. 460(1)–(3)`,
      the rate floor of `Art. 460(10)` applies from `companyRateFloorFirstDay`, and a residential share after
      `residentialCompanyRateLastYear` is blocked as `.unresolvedRef 4601`.
    - Checks `Art. 456(1)` full exemption (requiring supporting documents issued by 31 December of the prior
      year and lodged by the first payment term from `exemptionDocumentsFirstYear` = 2027 under
      `Art. 456(1^1)`, `OUG nr. 54/2026 art. 10 alin. (1) pct. 14`) and `Art. 456(3)/(3^1)` qualifying greenhouse/silo
      exemption BEFORE `HG pct. 41–42` CAEN 011–016 reclassification (so exempt Art. 456(1) never blocks on
      `46003` and a 2026 qualifying silo under CAEN 521 stays exempt while only other economic rooms remain taxable).
    - Uses shared `TitleIX_X.sumOrdinaryComponentsArt460` (`HG pct. 11 lit. n)(ii)–(iii)` two-decimal
      truncation per ordinary component before `Art. 460(4)` addition and final `roundHalfUpLei`), while
      preserving exact audit values separately and keeping timely notified `5%` as a single aggregate levy.
    - Validates assessment-scoped `Art. 460(8)` SPV/post notice.
    - Surfaces `disputedArt460_8AgriculturalOmission` with BOTH concrete figures (`0.4%` vs validated `businessRate`),
      blocking explicitly if `businessRate` is missing or out of `[0.2%, 1.3%]`. -/
def evalArt460CorporateTax
    (refYear : Nat)
    (baseSpec : Art460BaseAllocationSpec)
    (agriculturalEligibility : Art460AgriculturalEligibility)
    (status : RoFiscal.Articles.TitleIX_X.UpdateStatusPJ)
    (notice : Art460NoticeFacts)
    (homeRate businessRate : RoFiscal.Articles.TitleIX_X.CouncilRate)
    (relief : RoFiscal.Articles.TitleIX_X.BuildingRelief456 := .none)
    (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := {}) : Verdict Art460CorporateTaxResult :=
  if refYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else
    Core.Verdict.bind (allocateCorporateBase baseSpec) fun rawBase =>
    Core.Verdict.bind (evalReliefWithDocuments refYear relief status documents) fun (relief, status) =>
      -- Step 1: Check Art. 456(1) exemption (with Art. 456(1^1) documents from 2027) & Art. 456(3)/(3^1)
      -- greenhouse/silo relief BEFORE CAEN 011-016 check!
      let reliefV : Verdict (Option Rat) := match relief with
        | .none => .value (some 1)
        | .exemptArt456_1 => .value none
        | .greenhouseSilo fy => Core.Verdict.bind (RoFiscal.Articles.TitleIX_X.evalBuildingReliefMult456 refYear (.greenhouseSilo fy)) fun m => .value (some m)
        | .apuseniOrDanubeDeltaDomicile | .domicileSevereDisability | .domicileAccentuatedDisability =>
            .blocked (.conflict 456 460)
      Core.Verdict.bind reliefV fun agriMultOpt =>
        match agriMultOpt, status with
        | none, _ =>
            .value ⟨rawBase.home, rawBase.nonres, 0, none, .exemptZero, .determined 0 0 0 0 0⟩
        | _, .exemptArt456_1 =>
            .value ⟨rawBase.home, rawBase.nonres, rawBase.agricultural, none, .exemptZero, .determined 0 0 0 0 0⟩
        | some agriMult, _ =>
            if RoFiscal.Articles.TitleIX_X.residentialCompanyRateLastYear < refYear && 0 < rawBase.home then .blocked (.unresolvedRef 4601) else
            let postReliefBase : RoFiscal.Articles.TitleIX_X.CorporateBasePJ := ⟨rawBase.home, rawBase.nonres, rawBase.agricultural * agriMult⟩
            Core.Verdict.bind (evalAgriculturalBase postReliefBase agriculturalEligibility) fun b =>
              if b.home == 0 && b.nonres == 0 && b.agricultural == 0 then
                .value ⟨b.home, b.nonres, 0, none, .exemptZero, .determined 0 0 0 0 0⟩
              else match status with
              | .exemptArt456_1 =>
                  .value ⟨b.home, b.nonres, b.agricultural, none, .exemptZero, .determined 0 0 0 0 0⟩
              | .unknown => .blocked (.missing [FactKey.inputFact "status" []])
              | .current | .finalBankruptcy =>
                  let hV :=
                    if b.home == 0 then .value (0 : Rat)
                    else Core.Verdict.bind
                      (RoFiscal.Articles.TitleIX_X.validateBuildingRateFacts true false homeRate
                        (FactKey.inputFact "home_rate_current_rate_pct" [])
                        (FactKey.inputFact "home_rate_prior2025_rate_pct" []) refYear) fun r => .value (b.home * r)
                  let nV :=
                    if b.nonres == 0 then .value (0 : Rat)
                    else Core.Verdict.bind
                      (RoFiscal.Articles.TitleIX_X.validateBuildingRateFacts false false businessRate
                        (FactKey.inputFact "business_rate_current_rate_pct" [])
                        (FactKey.inputFact "business_rate_prior2025_rate_pct" []) refYear) fun r => .value (b.nonres * r)
                  Core.Verdict.bind (combineTwoMissingVerdicts hV nV) fun (hTax, nTax) =>
                    let aTax := b.agricultural * RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ
                    let totExact := hTax + nTax + aTax
                    let totCalc := RoFiscal.Articles.TitleIX_X.sumOrdinaryComponentsArt460 hTax nTax aTax
                    .value ⟨b.home, b.nonres, b.agricultural, none, .ordinaryRates,
                      .determined hTax nTax aTax totExact (RoFiscal.Articles.TitleIX_X.roundHalfUpLei totCalc)⟩
              | .stale =>
                  Core.Verdict.bind (evalArt460NoticeValidTimely refYear notice) fun notified =>
                    if notified then
                      let hTax := b.home * RoFiscal.Articles.TitleIX_X.ratePenaltyPJ5Pct
                      let nTax := b.nonres * RoFiscal.Articles.TitleIX_X.ratePenaltyPJ5Pct
                      let aTax := b.agricultural * RoFiscal.Articles.TitleIX_X.ratePenaltyPJ5Pct
                      let tot := (b.home + b.nonres + b.agricultural) * RoFiscal.Articles.TitleIX_X.ratePenaltyPJ5Pct
                      .value ⟨b.home, b.nonres, b.agricultural, some true, .penalty5PctNotified,
                        .determined hTax nTax aTax tot (RoFiscal.Articles.TitleIX_X.roundHalfUpLei tot)⟩
                    else
                      let hV :=
                        if b.home == 0 then .value (0 : Rat)
                        else Core.Verdict.bind
                          (RoFiscal.Articles.TitleIX_X.validateBuildingRateFacts true false homeRate
                            (FactKey.inputFact "home_rate_current_rate_pct" [])
                            (FactKey.inputFact "home_rate_prior2025_rate_pct" []) refYear) fun r => .value (b.home * r)
                      let nOrAgriV :=
                        if b.nonres == 0 && b.agricultural == 0 then .value ((0 : Rat), (0 : Rat))
                        else Core.Verdict.bind
                          (RoFiscal.Articles.TitleIX_X.validateBuildingRateFacts false false businessRate
                            (FactKey.inputFact "business_rate_current_rate_pct" [])
                            (FactKey.inputFact "business_rate_prior2025_rate_pct" []) refYear) fun r => .value (b.nonres * r, r)
                      Core.Verdict.bind (combineTwoMissingVerdicts hV nOrAgriV) fun (hTax, (nTax, rNonRes)) =>
                        if b.agricultural > 0 then
                          let teleoAgri := b.agricultural * RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ
                          let teleoCalc := RoFiscal.Articles.TitleIX_X.sumOrdinaryComponentsArt460 hTax nTax teleoAgri
                          let litAgri := b.agricultural * rNonRes
                          let litCalc := RoFiscal.Articles.TitleIX_X.sumOrdinaryComponentsArt460 hTax nTax litAgri
                          .value ⟨b.home, b.nonres, b.agricultural, some false, .staleUnnotifiedDisputedAgriculturalOmission,
                            .disputedArt460_8AgriculturalOmission hTax nTax teleoAgri (RoFiscal.Articles.TitleIX_X.roundHalfUpLei teleoCalc)
                              litAgri (RoFiscal.Articles.TitleIX_X.roundHalfUpLei litCalc)⟩
                        else
                          let totExact := hTax + nTax
                          let totCalc := RoFiscal.Articles.TitleIX_X.sumOrdinaryComponentsArt460 hTax nTax 0
                          .value ⟨b.home, b.nonres, 0, some false, .staleUnnotifiedOrdinaryRates,
                            .determined hTax nTax 0 totExact (RoFiscal.Articles.TitleIX_X.roundHalfUpLei totCalc)⟩

/-- Distinguishes building tax (`impozit pe clădiri`, private ownership) from annual building charge
    (`taxa pe clădiri`, `Art. 455(2)` public OR private domain of the state or UAT under concession,
    lease, administration or use contract) for `Art. 460(9)`. -/
inductive Art460ChargeOrTaxKind where
  | buildingTax
  | buildingChargeFeeStateOrUatDomain
deriving DecidableEq, Repr

/-- Reason why the holder's ordinary charge or private impozit could not be resolved even though the
    owner's `Art. 460(9)` increment is undisputedly zero. -/
inductive Art460HolderRateIssue where
  | missingCouncilRate
  | invalidOutOfBandCouncilRate
deriving DecidableEq, Repr

/-- Holder's annual ordinary building charge outcome under `Art. 460(9)`.
    Preserves both computed figures for stale unnotified agricultural buildings (both `taxa` and `impozit`)
    and distinguishes missing or out-of-band holder rates without blocking the undisputed zero owner increment. -/
inductive Art460HolderChargeStatus where
  | notApplicableTax
  | notApplicableTaxDisputedArt460_8
      (teleologicalPara3ExactLei : Rat) (teleologicalPara3Lei : Int)
      (literalPara2ExactLei : Rat) (literalPara2Lei : Int)
  | notApplicableTaxUnresolvedRate (rateIssue : Art460HolderRateIssue)
  | determined (exactLei : Rat) (roundedLei : Int)
  | disputedArt460_8AgriculturalOmission
      (teleologicalPara3ExactLei : Rat) (teleologicalPara3Lei : Int)
      (literalPara2ExactLei : Rat) (literalPara2Lei : Int)
  | unresolvedHolderRate (rateIssue : Art460HolderRateIssue)
deriving DecidableEq, Repr

/-- Certified annual `Art. 460(9)` allocation of the 5% stale-valuation charge difference to the notified
    building owner (each debtor's claim rounded independently per `HG 1/2016 pct. 11 lit. n)(i)`).
    Scoped to annual full-year tax/charge bases (partial-year `Art. 455(4)–(4^1)` proration is outside this rule). -/
structure Art460OwnerDifferenceResult where
  ownerDifferenceApplies : Bool
  holderOrdinaryCharge : Art460HolderChargeStatus
  totalApplicableExactLei : Option Rat
  totalApplicableLei : Option Int
  ownerTaxDifferenceExactLei : Rat
  ownerTaxDifferenceLei : Int
deriving DecidableEq, Repr

/-- A holder rate within its band and, from `companyRateFloorFirstDay`, not under the rate of the floor year
    (`Art. 460(10)` in the wording of `OUG nr. 52/2026 art. I`). A missing floor-year rate is a missing rate. -/
private def checkRateForOwnerDiff (residential : Bool) (c : RoFiscal.Articles.TitleIX_X.CouncilRate) (refYear : Nat) :
    Except Art460HolderRateIssue Rat :=
  let lo := if residential then RoFiscal.Articles.TitleIX_X.rateResMin else RoFiscal.Articles.TitleIX_X.rateNonResMin
  let hi := if residential then RoFiscal.Articles.TitleIX_X.rateResMax else RoFiscal.Articles.TitleIX_X.rateNonResMax
  match c.currentRate with
  | none => .error .missingCouncilRate
  | some r =>
      if r < lo || hi < r then .error .invalidOutOfBandCouncilRate
      else if ymd refYear 1 1 < RoFiscal.Articles.TitleIX_X.companyRateFloorFirstDay then .ok r
      else match c.prior2025Rate with
        | none => .error .missingCouncilRate
        | some old => if old < 0 || r < old then .error .invalidOutOfBandCouncilRate else .ok r

private def unresolvedForKind (k : Art460ChargeOrTaxKind) (issue : Art460HolderRateIssue) :
    Art460HolderChargeStatus :=
  match k with
  | .buildingTax => .notApplicableTaxUnresolvedRate issue
  | .buildingChargeFeeStateOrUatDomain => .unresolvedHolderRate issue

/-- `Art. 460(9)` & `Art. 460(8)`: for an annual building charge (`taxa pe clădiri`, `Art. 455(2)` state or UAT
    public/private domain) with stale 5-year valuation:
    - Shares `TitleIX_X.sumOrdinaryComponentsArt460` (`HG pct. 11 lit. n)(ii)–(iii)` two-decimal
      truncation per ordinary component before `Art. 460(4)` addition) and rounds each debtor's claim
      independently per `HG 1/2016 pct. 11 lit. n)(i)`.
    - When the owner was validly notified per `Art. 460(8)` (assessment-scoped SPV/post by 31 Oct 2025):
      allocates `penExact - ordExact` to the building owner.
    - Every year from `TitleIX_Rem.storedTextFirstYear`; the holder rate meets the floor of `Art. 460(10)`
      from `companyRateFloorFirstDay`, and a residential share after `residentialCompanyRateLastYear` is blocked.
    - From `exemptionDocumentsFirstYear` = 2027 (`Art. 456(1^1)`, `OUG nr. 54/2026 art. 10 alin. (1) pct. 14`), an
      `Art. 456(1)` exemption (via `relief` or `status`) checks `withExemptionDocuments` before clearing tax/charge.
    - When NOT validly notified (or for private `impozit`, or current/bankruptcy status): certifies
      `ownerDifferenceApplies = false` and `ownerTaxDifferenceLei = 0` without blocking even when a holder
      rate is missing or out of band, while surfacing both `Art. 460(8)` agricultural readings (for both
      `taxa` and `impozit`) whenever rates are valid! -/
def evalArt460OwnerTaxDifference
    (refYear : Nat)
    (obligationKind : Art460ChargeOrTaxKind)
    (b : RoFiscal.Articles.TitleIX_X.CorporateBasePJ)
    (status : RoFiscal.Articles.TitleIX_X.UpdateStatusPJ)
    (notice : Art460NoticeFacts)
    (homeRate businessRate : RoFiscal.Articles.TitleIX_X.CouncilRate)
    (relief : RoFiscal.Articles.TitleIX_X.BuildingRelief456 := .none)
    (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := {}) : Verdict Art460OwnerDifferenceResult :=
  if refYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else if b.home < 0 || b.nonres < 0 || b.agricultural < 0 then .blocked (.conflict 460 460)
  else
    Core.Verdict.bind (evalReliefWithDocuments refYear relief status documents) fun (relief, status) =>
    let agriMultV : Verdict (Option Rat) := match relief with
      | .none => .value (some 1)
      | .exemptArt456_1 => .value none
      | .greenhouseSilo fy => Core.Verdict.bind (RoFiscal.Articles.TitleIX_X.evalBuildingReliefMult456 refYear (.greenhouseSilo fy)) fun m => .value (some m)
      | .apuseniOrDanubeDeltaDomicile | .domicileSevereDisability | .domicileAccentuatedDisability =>
          .blocked (.conflict 456 460)
    Core.Verdict.bind agriMultV fun agriMultOpt =>
      match agriMultOpt, status with
      | none, _ =>
          match obligationKind with
          | .buildingTax => .value ⟨false, .notApplicableTax, some 0, some 0, 0, 0⟩
          | .buildingChargeFeeStateOrUatDomain => .value ⟨false, .determined 0 0, some 0, some 0, 0, 0⟩
      | _, .exemptArt456_1 =>
          match obligationKind with
          | .buildingTax => .value ⟨false, .notApplicableTax, some 0, some 0, 0, 0⟩
          | .buildingChargeFeeStateOrUatDomain => .value ⟨false, .determined 0 0, some 0, some 0, 0, 0⟩
      | some agriMult, _ =>
          let effAgri := b.agricultural * agriMult
          if RoFiscal.Articles.TitleIX_X.residentialCompanyRateLastYear < refYear && 0 < b.home then .blocked (.unresolvedRef 4601)
          else if b.home == 0 && b.nonres == 0 && effAgri == 0 then
            match obligationKind with
            | .buildingTax => .value ⟨false, .notApplicableTax, some 0, some 0, 0, 0⟩
            | .buildingChargeFeeStateOrUatDomain => .value ⟨false, .determined 0 0, some 0, some 0, 0, 0⟩
          else match status with
          | .exemptArt456_1 => .value ⟨false, .determined 0 0, some 0, some 0, 0, 0⟩
          | .unknown => .blocked (.missing [FactKey.inputFact "status" []])
          | .current | .finalBankruptcy =>
              let hRes : Except Art460HolderRateIssue Rat :=
                if b.home == 0 then .ok 0
                else (checkRateForOwnerDiff true homeRate refYear).map (fun r => b.home * r)
              let nRes : Except Art460HolderRateIssue Rat :=
                if b.nonres == 0 then .ok 0
                else (checkRateForOwnerDiff false businessRate refYear).map (fun r => b.nonres * r)
              match hRes, nRes with
              | .error issue, _ | _, .error issue =>
                  .value ⟨false, unresolvedForKind obligationKind issue, none, none, 0, 0⟩
              | .ok hTax, .ok nTax =>
                  let ordExact := hTax + nTax + effAgri * RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ
                  let ordCalc := RoFiscal.Articles.TitleIX_X.sumOrdinaryComponentsArt460 hTax nTax (effAgri * RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ)
                  let ordLei := RoFiscal.Articles.TitleIX_X.roundHalfUpLei ordCalc
                  match obligationKind with
                  | .buildingTax =>
                      .value ⟨false, .notApplicableTax, some ordExact, some ordLei, 0, 0⟩
                  | .buildingChargeFeeStateOrUatDomain =>
                      .value ⟨false, .determined ordExact ordLei, some ordExact, some ordLei, 0, 0⟩
          | .stale =>
              Core.Verdict.bind (evalArt460NoticeValidTimely refYear notice) fun notified =>
                if notified then
                  let penExact := (b.home + b.nonres + effAgri) * RoFiscal.Articles.TitleIX_X.ratePenaltyPJ5Pct
                  let penLei := RoFiscal.Articles.TitleIX_X.roundHalfUpLei penExact
                  match obligationKind with
                  | .buildingTax =>
                      .value ⟨false, .notApplicableTax, some penExact, some penLei, 0, 0⟩
                  | .buildingChargeFeeStateOrUatDomain =>
                      let hV :=
                        if b.home == 0 then .value (0 : Rat)
                        else Core.Verdict.bind
                          (RoFiscal.Articles.TitleIX_X.validateBuildingRateFacts true false homeRate
                            (FactKey.inputFact "home_rate_current_rate_pct" [])
                            (FactKey.inputFact "home_rate_prior2025_rate_pct" []) refYear) fun r => .value (b.home * r)
                      let nV :=
                        if b.nonres == 0 then .value (0 : Rat)
                        else Core.Verdict.bind
                          (RoFiscal.Articles.TitleIX_X.validateBuildingRateFacts false false businessRate
                            (FactKey.inputFact "business_rate_current_rate_pct" [])
                            (FactKey.inputFact "business_rate_prior2025_rate_pct" []) refYear) fun r => .value (b.nonres * r)
                      Core.Verdict.bind (combineTwoMissingVerdicts hV nV) fun (hTax, nTax) =>
                        let ordExact := hTax + nTax + effAgri * RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ
                        let ordCalc := RoFiscal.Articles.TitleIX_X.sumOrdinaryComponentsArt460 hTax nTax (effAgri * RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ)
                        let ordLei := RoFiscal.Articles.TitleIX_X.roundHalfUpLei ordCalc
                        let diffExact := penExact - ordCalc
                        -- HG pct. 11 lit. n)(i): round each debtor's claim independently!
                        let diffLei := RoFiscal.Articles.TitleIX_X.roundHalfUpLei diffExact
                        .value ⟨true, .determined ordExact ordLei, some penExact, some penLei, diffExact, diffLei⟩
                else
                  let hRes : Except Art460HolderRateIssue Rat :=
                    if b.home == 0 then .ok 0
                    else (checkRateForOwnerDiff true homeRate refYear).map (fun r => b.home * r)
                  let nRes : Except Art460HolderRateIssue Rat :=
                    if b.nonres == 0 then .ok 0
                    else (checkRateForOwnerDiff false businessRate refYear).map (fun r => b.nonres * r)
                  match hRes, nRes with
                  | .error issue, _ | _, .error issue =>
                      .value ⟨false, unresolvedForKind obligationKind issue, none, none, 0, 0⟩
                  | .ok hTax, .ok nTax =>
                      if effAgri > 0 then
                        -- Zero owner increment is undisputed under Art. 460(9) even if businessRate is missing/invalid!
                        match checkRateForOwnerDiff false businessRate refYear with
                        | .error issue =>
                            .value ⟨false, unresolvedForKind obligationKind issue, none, none, 0, 0⟩
                        | .ok rNonRes =>
                            let teleoExact := hTax + nTax + effAgri * RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ
                            let teleoCalc := RoFiscal.Articles.TitleIX_X.sumOrdinaryComponentsArt460 hTax nTax (effAgri * RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ)
                            let litExact := hTax + nTax + effAgri * rNonRes
                            let litCalc := RoFiscal.Articles.TitleIX_X.sumOrdinaryComponentsArt460 hTax nTax (effAgri * rNonRes)
                            let holderOut : Art460HolderChargeStatus :=
                              match obligationKind with
                              | .buildingTax =>
                                  .notApplicableTaxDisputedArt460_8 teleoExact (RoFiscal.Articles.TitleIX_X.roundHalfUpLei teleoCalc)
                                    litExact (RoFiscal.Articles.TitleIX_X.roundHalfUpLei litCalc)
                              | .buildingChargeFeeStateOrUatDomain =>
                                  .disputedArt460_8AgriculturalOmission teleoExact (RoFiscal.Articles.TitleIX_X.roundHalfUpLei teleoCalc)
                                    litExact (RoFiscal.Articles.TitleIX_X.roundHalfUpLei litCalc)
                            .value ⟨false, holderOut, none, none, 0, 0⟩
                      else
                        let ordExact := hTax + nTax
                        let ordCalc := RoFiscal.Articles.TitleIX_X.sumOrdinaryComponentsArt460 hTax nTax 0
                        let ordLei := RoFiscal.Articles.TitleIX_X.roundHalfUpLei ordCalc
                        match obligationKind with
                        | .buildingTax =>
                            .value ⟨false, .notApplicableTax, some ordExact, some ordLei, 0, 0⟩
                        | .buildingChargeFeeStateOrUatDomain =>
                            .value ⟨false, .determined ordExact ordLei, some ordExact, some ordLei, 0, 0⟩

/-!
## 6. Kernel-Verified Theorems & Counterexample Regression Proofs
-/

/-- **T1 (`Art. 460(5)(a)–(f)`, `Art. 460(11)`, `HG pct. 38, 39, 53`)**:
    Verifies all 6 sources, `distinct ≤ total` guard (`310k` inside `300k` blocks!), `HG pct. 38`
    timely attached appraisal priority (`250k` overrides `300k` deed), `valuationAsOfDay == 2025-12-31`,
    and strict `refYear == 2026` scope (rejects `2019`). -/
theorem art460_5_and_11_valuation_sources :
    evalArt460TaxableValue 2026 (.fiscalRecordsArt460_5_a 500000) =
      .value ⟨ymd 2025 12 31, .letterA_fiscalRecords, 500000⟩ ∧
    evalArt460TaxableValue 2026 (.appraisalReportArt460_5_b 650000 (ymd 2025 12 31) (some true) (some true)) =
      .value ⟨ymd 2025 12 31, .letterB_appraisalReport, 650000⟩ ∧
    evalArt460TaxableValue 2026 (.appraisalReportArt460_5_b 650000 (ymd 2021 12 31) (some true) (some true)) =
      .blocked (.conflict 46005 46006) ∧
    evalArt460TaxableValue 2026 (.ownershipTransferArt460_5_d (some 310000) (some 300000) none) =
      .blocked (.conflict 46005 46005) ∧
    -- HG pct. 38 priority: timely attached 250k appraisal overrides 300k deed AND transfer with no price/fallback!
    evalArt460TaxableValue 2026 (.ownershipTransferArt460_5_d none (some 300000) none)
      (some ⟨250000, ymd 2025 12 31, some true, some true, some true⟩) =
      .value ⟨ymd 2025 12 31, .methodologicalNorms38_timelyAppraisalPriority, 250000⟩ ∧
    evalArt460TaxableValue 2026 (.ownershipTransferArt460_5_d none none none)
      (some ⟨250000, ymd 2025 12 31, some true, some true, some true⟩) =
      .value ⟨ymd 2025 12 31, .methodologicalNorms38_timelyAppraisalPriority, 250000⟩ ∧
    evalArt460TaxableValue 2026 (.ownershipTransferArt460_5_d (some 310000) (some 300000) none)
      (some ⟨250000, ymd 2025 12 31, some true, some true, some true⟩) =
      .blocked (.conflict 46005 46005) ∧
    evalArt460TaxableValue 2019 (.permittedWorksArt460_11 (some 420000) none) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 2025 and 2027 take the value as of 31 December of the year before; Art. 460(11) exists from 2026
    evalArt460TaxableValue 2025 (.fiscalRecordsArt460_5_a 500000) =
      .value ⟨ymd 2024 12 31, .letterA_fiscalRecords, 500000⟩ ∧
    evalArt460TaxableValue 2025 (.permittedWorksArt460_11 (some 420000) none) = .blocked (.conflict 46011 2025) ∧
    evalArt460TaxableValue 2027 (.newBuildingPriorYearArt460_5_c 400000 2026) =
      .value ⟨ymd 2026 12 31, .letterC_newConstructionPriorYear, 400000⟩ := by
  decide +kernel

/-- **T2 (`Art. 460(6), (7), (7^1)` & `HG pct. 39`)**:
    - 2021 appraisal filed 2026-03-31 is rejected as `invalidValuationAsOfDate` (stale!)
    - 2025 appraisal filed 2016-01-01 blocks `.conflict 4606 4606`!
    - Future prior year 2027 blocks `.conflict 4606 4606` even with a timely 2025 report!
    - Valid prior-year late report carry-in (`2024-12-31` filed `2025-04-01`) makes 2026 `.current`!
    - Waiver with a submitted report returns `.waivedNotAssessed` (NEVER `.noReport`!)
    - 2024 is before the stored text and blocks `.beforeCoverage`! -/
theorem art460_6_7_7_1_revaluation_and_waivers :
    -- 2021 appraisal filed 2026-03-31 -> invalidValuationAsOfDate, stays stale!
    evalArt460RevaluationObligation 2026 .none .none (.effectiveInYear 2020)
      (.reportSubmitted (ymd 2021 12 31) (ymd 2026 3 31) (some true) (some true) (some true)) =
      .value ⟨true, .stale, .noneApplies, ymd 2026 3 31, .invalidValuationAsOfDate, none⟩ ∧
    -- 2025 appraisal filed 2016-01-01 -> blocked!
    evalArt460RevaluationObligation 2026 .none .none (.effectiveInYear 2020)
      (.reportSubmitted (ymd 2025 12 31) (ymd 2016 1 1) (some true) (some true) (some true)) =
      .blocked (.conflict 4606 4606) ∧
    -- Future prior year 2027 -> blocked even with timely 2025 report!
    evalArt460RevaluationObligation 2026 .none .none (.effectiveInYear 2027)
      (.reportSubmitted (ymd 2025 12 31) (ymd 2026 3 31) (some true) (some true) (some true)) =
      .blocked (.conflict 4606 4606) ∧
    -- Unknown prior history + compliant timely 2025-12-31 report filed 2026-03-31 -> current!
    evalArt460RevaluationObligation 2026 .none .none .unknown
      (.reportSubmitted (ymd 2025 12 31) (ymd 2026 3 31) (some true) (some true) (some true)) =
      .value ⟨true, .current, .noneApplies, ymd 2026 3 31, .validTimelyForRefYear, some (ymd 2026 1 1)⟩ ∧
    -- Explicit carry-in of valid 2025 late report -> current for 2026!
    evalArt460RevaluationObligation 2026 .none .none
      (.priorYearLateReportEffectiveThisYear (ymd 2024 12 31) (ymd 2025 4 1)) .noReportSubmitted =
      .value ⟨true, .current, .noneApplies, ymd 2026 3 31, .noReport, none⟩ ∧
    -- 31 March 2029 is a Saturday: a report filed on Monday 2 April 2029 was timely, so it is no late carry-in
    evalArt460RevaluationObligation 2030 .none .none
      (.priorYearLateReportEffectiveThisYear (ymd 2028 12 31) (ymd 2029 4 2)) .noReportSubmitted =
      .blocked (.conflict 4606 4606) ∧
    evalArt460RevaluationObligation 2030 .none .none
      (.priorYearLateReportEffectiveThisYear (ymd 2028 12 31) (ymd 2029 4 3)) .noReportSubmitted =
      .value ⟨true, .current, .noneApplies, ymd 2030 4 1, .noReport, none⟩ ∧
    -- Waiver with a submitted report -> waivedNotAssessed (never noReport)!
    evalArt460RevaluationObligation 2026 .finalBankruptcyJudgmentOfOwner .none .unknown
      (.reportSubmitted (ymd 2025 12 31) (ymd 2026 3 31) (some true) (some true) (some true)) =
      .value ⟨false, .finalBankruptcy, .finalBankruptcyArt460_7, ymd 2026 3 31, .waivedNotAssessed, none⟩ ∧
    -- A year before the corpus is before coverage
    evalArt460RevaluationObligation 2024 .none .none .noValuationInLastFiveYears .noReportSubmitted =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 2027: a report as of 31 December 2026 filed by 31 March 2027 is current from 1 January 2027
    evalArt460RevaluationObligation 2027 .none .none .unknown
      (.reportSubmitted (ymd 2026 12 31) (ymd 2027 3 31) (some true) (some true) (some true)) =
      .value ⟨true, .current, .noneApplies, ymd 2027 3 31, .validTimelyForRefYear, some (ymd 2027 1 1)⟩ := by
  decide +kernel

/-- **T3 (`Art. 460(8)` notice applicability, `HG pct. 11(n)` rounding, `Art. 456(1)/(3)` precedence,
    and honest missing/invalid rate blockers on agricultural omission)**: -/
theorem art460_notice_rounding_exemptions_and_agricultural_dispute :
    let resR : RoFiscal.Articles.TitleIX_X.CouncilRate := ⟨some (10 / 10000), none⟩
    let nrR  : RoFiscal.Articles.TitleIX_X.CouncilRate := ⟨some (100 / 10000), none⟩
    let badNr : RoFiscal.Articles.TitleIX_X.CouncilRate := ⟨some (131 / 10000), none⟩
    let oldUnconfirmedNotice : Art460NoticeFacts := ⟨some true, .spvPublication, some (ymd 2024 10 31), none, some true, some true⟩
    let oldUnrelatedNotice   : Art460NoticeFacts := ⟨some true, .spvPublication, some (ymd 2024 10 31), some false, some true, some true⟩
    let valid2026Notice      : Art460NoticeFacts := ⟨some true, .spvPublication, some (ymd 2025 10 31), some true, some true, some true⟩
    let late2026Notice       : Art460NoticeFacts := ⟨some true, .spvPublication, some (ymd 2025 11 1), some true, some true, some true⟩
    let lateUnknownEnrNotice : Art460NoticeFacts := ⟨none, .spvPublication, some (ymd 2025 11 1), some true, some true, some true⟩
    let lateUnknownChNotice  : Art460NoticeFacts := ⟨none, .unknown, some (ymd 2025 11 1), some true, some true, some true⟩
    -- 1. Unconfirmed 2024-10-31 blocks on missing applicability; unrelated returns false; late 2025-11-01 with unknown enrollment OR unknown channel returns false!
    evalArt460NoticeValidTimely 2026 oldUnconfirmedNotice =
      .blocked (.missing [FactKey.inputFact "notice_applies_to_current_assessment" []]) ∧
    evalArt460NoticeValidTimely 2026 oldUnrelatedNotice = .value false ∧
    evalArt460NoticeValidTimely 2026 lateUnknownEnrNotice = .value false ∧
    evalArt460NoticeValidTimely 2026 lateUnknownChNotice = .value false ∧
    evalArt460NoticeValidTimely 2026 valid2026Notice = .value true ∧
    evalArt460NoticeValidTimely 2024 valid2026Notice = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 2. Shared HG pct. 11(n)(ii)-(iii) two-decimal truncation per ordinary component across BOTH routes:
    --    100,499*0.1% (100.49) + 10,000.10*1% (100.00) = 200.49 -> 200;
    --    100,499*0.1% (100.49) + 10,001*0.2% (20.00) = 120.49 -> 120;
    --    100,489*0.1% (100.48) + 10,001.10*1% (100.01) = 200.49 -> 200;
    --    5% * (100,499.19 + 10,010.90) = 5,525.5045 -> 5,526 (single aggregate levy)!
    evalArt460CorporateTax 2026 (.directAllocatedValues 100499 (1000010 / 100) 0)
      .notApplicableNoAgriculturalUse .current valid2026Notice resR nrR =
      .value ⟨100499, 1000010 / 100, 0, none, .ordinaryRates,
        .determined (100499 / 1000) (100001 / 1000) 0 (2005 / 10) 200⟩ ∧
    evalArt460CorporateTax 2026 (.directAllocatedValues 100499 10001 0)
      .notApplicableNoAgriculturalUse .current valid2026Notice resR ⟨some (20 / 10000), none⟩ =
      .value ⟨100499, 10001, 0, none, .ordinaryRates,
        .determined (100499 / 1000) (20002 / 1000) 0 (120501 / 1000) 120⟩ ∧
    evalArt460CorporateTax 2026 (.directAllocatedValues 100489 (1000110 / 100) 0)
      .notApplicableNoAgriculturalUse .current valid2026Notice resR nrR =
      .value ⟨100489, 1000110 / 100, 0, none, .ordinaryRates,
        .determined (100489 / 1000) (100011 / 1000) 0 (2005 / 10) 200⟩ ∧
    evalArt460CorporateTax 2026 (.directAllocatedValues (10049919 / 100) (1001090 / 100) 0)
      .notApplicableNoAgriculturalUse .stale valid2026Notice resR nrR =
      .value ⟨10049919 / 100, 1001090 / 100, 0, some true, .penalty5PctNotified,
        .determined (10049919 / 2000) (1001090 / 2000) 0 (11051009 / 2000) 5526⟩ ∧
    -- 3. Missing or invalid businessRate (1.31%) blocks cleanly on stale unnotified agri (NEVER silent none)!
    evalArt460CorporateTax 2026 (.directAllocatedValues 0 0 1000000)
      (.caenQualified 11 (some true)) .stale late2026Notice resR ⟨none, none⟩ =
      .blocked (.missing [FactKey.inputFact "business_rate_current_rate_pct" []]) ∧
    evalArt460CorporateTax 2026 (.directAllocatedValues 0 0 1000000)
      (.caenQualified 11 (some true)) .stale late2026Notice resR badNr =
      .blocked (.conflict 46010 46010) ∧
    -- 4. Full Art. 456(1) exemption does NOT block on unknown CAEN exclusivity!
    evalArt460CorporateTax 2026 (.directAllocatedValues 0 0 1000000)
      (.caenQualified 11 none) .current valid2026Notice resR nrR .exemptArt456_1 =
      .value ⟨0, 0, 0, none, .exemptZero, .determined 0 0 0 0 0⟩ ∧
    -- 5. Qualifying 2026 Art. 456(3) grain silo under CAEN 521 stays exempt (0 lei, NOT 10,000)!
    evalArt460CorporateTax 2026 (.directAllocatedValues 0 0 1000000)
      (.caenQualified 521 (some true)) .current valid2026Notice resR nrR (.greenhouseSilo 2026) =
      .value ⟨0, 0, 0, none, .exemptZero, .determined 0 0 0 0 0⟩ := by
  decide +kernel

/-- **T4 (`Art. 460(9)` per-claim HG pct. 11(n)(i) rounding & unnotified agricultural zero owner increment)**:
    - On 100,010 at 1%: holder ordinary 1,000.10 -> 1,000; owner difference 4,000.40 -> **4,000** (NOT 4,001!); total 5,000.50 -> 5,001.
    - On stale unnotified agricultural building: ownerDifferenceApplies = false, ownerTaxDifferenceLei = 0,
      while holder's base charge surfaces both Art. 460(8) readings (4,000 vs 10,000)! -/
theorem art460_9_per_claim_rounding_and_unnotified_agricultural :
    let nrR : RoFiscal.Articles.TitleIX_X.CouncilRate := ⟨some (100 / 10000), none⟩
    let valid2026Notice : Art460NoticeFacts := ⟨some true, .spvPublication, some (ymd 2025 10 31), some true, some true, some true⟩
    let late2026Notice  : Art460NoticeFacts := ⟨some true, .spvPublication, some (ymd 2025 11 1), some true, some true, some true⟩
    evalArt460OwnerTaxDifference 2026 .buildingChargeFeeStateOrUatDomain ⟨0, 100010, 0⟩ .stale valid2026Notice ⟨none, none⟩ nrR =
      .value ⟨true, .determined (100010 / 100) 1000, some (500050 / 100), some 5001, 400040 / 100, 4000⟩ ∧
    evalArt460OwnerTaxDifference 2026 .buildingChargeFeeStateOrUatDomain ⟨0, 0, 1000000⟩ .stale late2026Notice ⟨none, none⟩ nrR =
      .value ⟨false, .disputedArt460_8AgriculturalOmission 4000 4000 10000 10000, none, none, 0, 0⟩ ∧
    evalArt460OwnerTaxDifference 2026 .buildingTax ⟨0, 0, 1000000⟩ .stale late2026Notice ⟨none, none⟩ nrR =
      .value ⟨false, .notApplicableTaxDisputedArt460_8 4000 4000 10000 10000, none, none, 0, 0⟩ ∧
    evalArt460OwnerTaxDifference 2026 .buildingChargeFeeStateOrUatDomain ⟨0, 0, 1000000⟩ .stale late2026Notice ⟨none, none⟩ ⟨none, none⟩ =
      .value ⟨false, .unresolvedHolderRate .missingCouncilRate, none, none, 0, 0⟩ ∧
    evalArt460OwnerTaxDifference 2026 .buildingTax ⟨0, 0, 1000000⟩ .stale late2026Notice ⟨none, none⟩ ⟨some (131 / 10000), none⟩ =
      .value ⟨false, .notApplicableTaxUnresolvedRate .invalidOutOfBandCouncilRate, none, none, 0, 0⟩ := by
  decide +kernel

/-- **T5 (`Art. 460(10)` Universal)**: Every Bucharest sector routes rate-setting competence to CGMB
    and rejects a Bucharest sector council resolution. -/
theorem art460_10_every_bucharest_sector_requires_cgmb (s : Art460BucharestSector) :
    evalArt460RateAuthority (.bucharestSector s) (some .bucharestGeneralCouncil) none none =
      .value ⟨.bucharestGeneralCouncilHcgmb, .bucharestSectorLocalBudget s, some true, none, none, RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ⟩ ∧
    evalArt460RateAuthority (.bucharestSector s) (some .bucharestSectorCouncil) none none =
      .value ⟨.bucharestGeneralCouncilHcgmb, .bucharestSectorLocalBudget s, some false, none, none, RoFiscal.Articles.TitleIX_X.rateAgriculturalPJ⟩ := by
  cases s <;> decide +kernel

/-- **T6 (`Art. 460(7)` & `(7^1)` Universal)**: Owner final bankruptcy and `Art. 456(1)` exemption waive
    the 5-year update for FY 2026 while preserving whether a report was submitted (`noReport` vs `waivedNotAssessed`). -/
theorem art460_7_and_7_1_waive_update_obligation
    (prior : Art460PriorValuationHistory) (rep : Art460ValuationSubmission) :
    evalArt460RevaluationObligation 2026 .finalBankruptcyJudgmentOfOwner .none prior rep =
      .value ⟨false, .finalBankruptcy, .finalBankruptcyArt460_7, ymd 2026 3 31, reportWaivedValidity rep, none⟩ ∧
    evalArt460RevaluationObligation 2026 .none .exemptArt456_1 prior rep =
      .value ⟨false, .exemptArt456_1, .exemptBuildingArt456_1Art460_7_1, ymd 2026 3 31, reportWaivedValidity rep, none⟩ := by
  have hdue : evalNextWorkingDayVerdict (ymd 2026 3 31) = .value (ymd 2026 3 31) := by decide +kernel
  have hdocs : RoFiscal.Articles.TitleIX_X.withExemptionDocumentsFacts
      (FactKey.inputFact "documents_filing" [])
      (FactKey.inputFact "documents_issued_date" [])
      (FactKey.inputFact "documents_lodged_date" []) 2026 {} (.value 0) = .value 0 := by decide +kernel
  simp [evalArt460RevaluationObligation, hdue, hdocs, Core.Verdict.bind, Core.Verdict.map, RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear]

/-- **T7 (`Art. 456(1^1)` via `OUG nr. 54/2026 art. 10 alin. (1) pct. 14`)**: From 2027, an `Art. 456(1)` exemption
    in BOTH `evalArt460CorporateTax` and `evalArt460OwnerTaxDifference` (whether entered via `relief` or
    `status`) asks for the supporting documents (`documents_filing`, `documents_issued_date`,
    `documents_lodged_date`), approves timely documents issued by 31 December 2026 and lodged by 31 March 2027 and
    a person exempt before on documents still valid, and taxes the building like any other when the documents are late.
    An exemption stated as valuation `status` then no longer tells the status, so the rule asks for it. A late exemption
    does not waive the 5-year update either. In 2026 no documents are required. -/
theorem art460_exemption_documents_from_2027 :
    let nrR : RoFiscal.Articles.TitleIX_X.CouncilRate := ⟨some (100 / 10000), some (100 / 10000)⟩
    let noNotice : Art460NoticeFacts := ⟨none, .noneSent, none, none, none, none⟩
    let timely2027 : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := ⟨some (ymd 2026 12 31), some (ymd 2027 3 31), none⟩
    let lateIssued2027 : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := ⟨some (ymd 2027 1 5), some (ymd 2027 3 31), some .fileForTheYear⟩
    let lateLodged2027 : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := ⟨some (ymd 2026 12 31), some (ymd 2027 4 1), some .fileForTheYear⟩
    let missingDocs := Blocker.missing [FactKey.inputFact "documents_filing" [], FactKey.inputFact "documents_issued_date" [],
      FactKey.inputFact "documents_lodged_date" []]
    -- evalArt460CorporateTax: relief = .exemptArt456_1
    evalArt460CorporateTax 2027 (.directAllocatedValues 0 500000 0) .notApplicableNoAgriculturalUse .current noNotice nrR nrR .exemptArt456_1 =
      .blocked missingDocs ∧
    evalArt460CorporateTax 2027 (.directAllocatedValues 0 500000 0) .notApplicableNoAgriculturalUse .current noNotice nrR nrR .exemptArt456_1 timely2027 =
      .value ⟨0, 500000, 0, none, .exemptZero, .determined 0 0 0 0 0⟩ ∧
    evalArt460CorporateTax 2027 (.directAllocatedValues 0 500000 0) .notApplicableNoAgriculturalUse .current noNotice nrR nrR .exemptArt456_1
        { filing := some .coveredByEarlierExemption } =
      .value ⟨0, 500000, 0, none, .exemptZero, .determined 0 0 0 0 0⟩ ∧
    evalArt460CorporateTax 2027 (.directAllocatedValues 0 500000 0) .notApplicableNoAgriculturalUse .current noNotice nrR nrR .exemptArt456_1 lateIssued2027 =
      evalArt460CorporateTax 2027 (.directAllocatedValues 0 500000 0) .notApplicableNoAgriculturalUse .current noNotice nrR nrR ∧
    evalArt460CorporateTax 2027 (.directAllocatedValues 0 500000 0) .notApplicableNoAgriculturalUse .current noNotice nrR nrR .exemptArt456_1
        { filing := some .noValidDocumentsFiled } =
      .value ⟨0, 500000, 0, none, .ordinaryRates, .determined 0 5000 0 5000 5000⟩ ∧
    -- evalArt460CorporateTax: status = .exemptArt456_1
    evalArt460CorporateTax 2027 (.directAllocatedValues 0 500000 0) .notApplicableNoAgriculturalUse .exemptArt456_1 noNotice nrR nrR .none =
      .blocked missingDocs ∧
    evalArt460CorporateTax 2027 (.directAllocatedValues 0 500000 0) .notApplicableNoAgriculturalUse .exemptArt456_1 noNotice nrR nrR .none timely2027 =
      .value ⟨0, 500000, 0, none, .exemptZero, .determined 0 0 0 0 0⟩ ∧
    evalArt460CorporateTax 2027 (.directAllocatedValues 0 500000 0) .notApplicableNoAgriculturalUse .exemptArt456_1 noNotice nrR nrR .none lateLodged2027 =
      .blocked (.missing [FactKey.inputFact "status" []]) ∧
    -- evalArt460CorporateTax: 2026 needs no documents
    evalArt460CorporateTax 2026 (.directAllocatedValues 0 500000 0) .notApplicableNoAgriculturalUse .exemptArt456_1 noNotice nrR nrR .none =
      .value ⟨0, 500000, 0, none, .exemptZero, .determined 0 0 0 0 0⟩ ∧
    -- evalArt460OwnerTaxDifference: relief = .exemptArt456_1
    evalArt460OwnerTaxDifference 2027 .buildingChargeFeeStateOrUatDomain ⟨0, 500000, 0⟩ .current noNotice nrR nrR .exemptArt456_1 =
      .blocked missingDocs ∧
    evalArt460OwnerTaxDifference 2027 .buildingChargeFeeStateOrUatDomain ⟨0, 500000, 0⟩ .current noNotice nrR nrR .exemptArt456_1 timely2027 =
      .value ⟨false, .determined 0 0, some 0, some 0, 0, 0⟩ ∧
    evalArt460OwnerTaxDifference 2027 .buildingChargeFeeStateOrUatDomain ⟨0, 500000, 0⟩ .current noNotice nrR nrR .exemptArt456_1 lateIssued2027 =
      .value ⟨false, .determined 5000 5000, some 5000, some 5000, 0, 0⟩ ∧
    -- evalArt460OwnerTaxDifference: status = .exemptArt456_1
    evalArt460OwnerTaxDifference 2027 .buildingTax ⟨0, 500000, 0⟩ .exemptArt456_1 noNotice nrR nrR .none =
      .blocked missingDocs ∧
    evalArt460OwnerTaxDifference 2027 .buildingTax ⟨0, 500000, 0⟩ .exemptArt456_1 noNotice nrR nrR .none timely2027 =
      .value ⟨false, .notApplicableTax, some 0, some 0, 0, 0⟩ ∧
    evalArt460OwnerTaxDifference 2027 .buildingTax ⟨0, 500000, 0⟩ .exemptArt456_1 noNotice nrR nrR .none lateLodged2027 =
      .blocked (.missing [FactKey.inputFact "status" []]) ∧
    -- evalArt460OwnerTaxDifference: 2026 needs no documents
    evalArt460OwnerTaxDifference 2026 .buildingTax ⟨0, 500000, 0⟩ .exemptArt456_1 noNotice nrR nrR .none =
      .value ⟨false, .notApplicableTax, some 0, some 0, 0, 0⟩ ∧
    -- evalArt460RevaluationObligation: Art. 460(7^1) exemption waiver checks documents from 2027,
    -- while preserving the independent Art. 460(7) final-bankruptcy waiver
    evalArt460RevaluationObligation 2027 .none .exemptArt456_1 .noValuationInLastFiveYears .noReportSubmitted =
      .blocked missingDocs ∧
    evalArt460RevaluationObligation 2027 .none .exemptArt456_1 .noValuationInLastFiveYears .noReportSubmitted timely2027 =
      .value ⟨false, .exemptArt456_1, .exemptBuildingArt456_1Art460_7_1, ymd 2027 3 31, .noReport, none⟩ ∧
    evalArt460RevaluationObligation 2027 .none .exemptArt456_1 .noValuationInLastFiveYears .noReportSubmitted lateIssued2027 =
      .value ⟨true, .stale, .noneApplies, ymd 2027 3 31, .noReport, none⟩ ∧
    evalArt460RevaluationObligation 2027 .none .exemptArt456_1 .noValuationInLastFiveYears .noReportSubmitted lateLodged2027 =
      .value ⟨true, .stale, .noneApplies, ymd 2027 3 31, .noReport, none⟩ ∧
    evalArt460RevaluationObligation 2027 .finalBankruptcyJudgmentOfOwner .none .noValuationInLastFiveYears .noReportSubmitted =
      .value ⟨false, .finalBankruptcy, .finalBankruptcyArt460_7, ymd 2027 3 31, .noReport, none⟩ ∧
    evalArt460RevaluationObligation 2027 .finalBankruptcyJudgmentOfOwner .exemptArt456_1 .noValuationInLastFiveYears .noReportSubmitted =
      .value ⟨false, .finalBankruptcy, .finalBankruptcyArt460_7, ymd 2027 3 31, .noReport, none⟩ ∧
    evalArt460RevaluationObligation 2026 .none .exemptArt456_1 .noValuationInLastFiveYears .noReportSubmitted =
      .value ⟨false, .exemptArt456_1, .exemptBuildingArt456_1Art460_7_1, ymd 2026 3 31, .noReport, none⟩ := by
  decide +kernel

end RoFiscal.Articles.Art460
