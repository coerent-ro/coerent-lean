-- ABOUTME: Kernel-verified Gold evaluators for Legea 227/2015 Article 46^2 (Titlul II^1 - Impozit specific pe cifra de afaceri / ICAS oil & gas).
-- ABOUTME: Covers all 20 open provisions (1)-(22) including OG 3/2025 Art. II/III/IV, both preserved open questions on (1^3)&(1^4), ANRE, OMF, CPF Arts. 155/211(b), guarantees & sanctions.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Resolve.Resolve
import RoFiscal.Corpus.CF.T03
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art46s2

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Resolve
open RoFiscal.Procedure.CpfBridge

/-! ## 1. Provenance Pinning for All 28 Active Paragraphs of Article 46^2 -/

private def art46s2_cites : List Cite := [
  { art := 4602, para :=  100, textSha := 0xd77947c2aa0c3a12e797e97f471535e1a78d8ea171f396b683a824803a34c8b0 }, -- Art. 46^2(1)
  { art := 4602, para :=  101, textSha := 0x1db21b1ee71a3a86da8ea9933917d7c9e0afca706c0a23964cf3dcf514ebf4bb }, -- Art. 46^2(1^1)
  { art := 4602, para :=  102, textSha := 0xcc749400af6726cfc9a2a4d41822bad924390adbe410c2f252490e8c820877d0 }, -- Art. 46^2(1^2)
  { art := 4602, para :=  103, textSha := 0xdc1413d184ef7a3ff6063f4cc70765c48a45bb7331675df673e314fb18c91b0c }, -- Art. 46^2(1^3)
  { art := 4602, para :=  104, textSha := 0x1ccc23bcb337e536fc2bf7f90d2248022ebcfaf7eaa209b15d8678fb5d366743 }, -- Art. 46^2(1^4)
  { art := 4602, para :=  105, textSha := 0x829158f412d9e13f1f826696f3a0148db7dcd125309216869eddafc35aee1af6 }, -- Art. 46^2(1^5)
  { art := 4602, para :=  200, textSha := 0x8fcb969bae70c52dfaf9db81c434e843764da3a94180f364adbe72992d3de321 }, -- Art. 46^2(2)
  { art := 4602, para :=  300, textSha := 0x8c8acde8dfd14cf6af46ec0c1deb130f9b49e365b6e6fc5e33525fdfe307fff0 }, -- Art. 46^2(3)
  { art := 4602, para :=  301, textSha := 0xdaeb5115016b4a43f11acfb7fd44370b2873fc429fe4147244f4cf5f0abee9f4 }, -- Art. 46^2(3^1)
  { art := 4602, para :=  400, textSha := 0x0fbaf86c844c2b7ce7bfb5910c66fadd47d9126747343a66751a8211d31b9c5e }, -- Art. 46^2(4)
  { art := 4602, para :=  500, textSha := 0xb3ce4f1618fbf3c48e6aad1b1ce4d60615471261db9ec09f8ec3cd22abeba91a }, -- Art. 46^2(5)
  { art := 4602, para :=  600, textSha := 0x8b673c11164a9e16bb30572c1a31d0a86c5820c612b7368ef6976a92db2e46e8 }, -- Art. 46^2(6)
  { art := 4602, para :=  700, textSha := 0x04e1323db85830bdb48f0cbfd25432d6b3f50190fb5214572cb634cf745e970f }, -- Art. 46^2(7)
  { art := 4602, para :=  800, textSha := 0x8b836ac8c168543795eda3931f8bb847061bcdfb66f4505c0008462fdc7f3e07 }, -- Art. 46^2(8)
  { art := 4602, para :=  900, textSha := 0x373d702667fea8c1f16afc02607db7da92a4fcf9aa09fe6b84ddab7181696078 }, -- Art. 46^2(9)
  { art := 4602, para := 1000, textSha := 0x5456855f9ec4a639dd0f6ae15a23ebd83d94d060d910f81cb9d26ef8861f2b32 }, -- Art. 46^2(10)
  { art := 4602, para := 1100, textSha := 0x98c865b4507304cbff30c695fca2325bc70911ecaf3921a981d06a2e5eeba991 }, -- Art. 46^2(11)
  { art := 4602, para := 1200, textSha := 0x44446a1a4acbe1e50204a32026110f941f73575f0407876b2b4acb649698af9a }, -- Art. 46^2(12)
  { art := 4602, para := 1300, textSha := 0x91d773e6b517588cd1e8144f21ef2785df7c57deddbd757130819629dacdf35b }, -- Art. 46^2(13)
  { art := 4602, para := 1400, textSha := 0x85d47255ddf8ffcb8e9f594b0a3f2eb81a80b531b0de540ba389845c13b0a3b2 }, -- Art. 46^2(14)
  { art := 4602, para := 1500, textSha := 0x4ec5a133e2132002df6257fda6a48672325c9a0d3093e604f023a270500326c1 }, -- Art. 46^2(15)
  { art := 4602, para := 1600, textSha := 0x06ecf6a4cdcd38f19eb45a8a6e475477715f308fb270dbdf3c3269557a5be1f2 }, -- Art. 46^2(16)
  { art := 4602, para := 1700, textSha := 0x5ea25b99a363b690e438d8d7250cfd7d405ceeda0d01dddffdefa809d7ebede2 }, -- Art. 46^2(17)
  { art := 4602, para := 1800, textSha := 0xf2f39e21e00e9d61394227c1b0bfdcdbacfe56a55e0bf30eec49eb3c886e5af2 }, -- Art. 46^2(18)
  { art := 4602, para := 1900, textSha := 0x531cd63abd74d783329c2ca99aff94acb9daaf9af3c12ce65f252338d3c43585 }, -- Art. 46^2(19)
  { art := 4602, para := 2000, textSha := 0x8e784c8f99a877b53c3b2d56a434fd082b88721978a35c9f79fea5b706f80c1b }, -- Art. 46^2(20)
  { art := 4602, para := 2100, textSha := 0x5aed5718bd1f3c65423b8ac7e1e8029074017ba1b3b5128295db43334adbb3b4 }, -- Art. 46^2(21)
  { art := 4602, para := 2200, textSha := 0x09a0d0dc419ac119abdc463fb348af7dff6c441774007fd9ed1b965213c05a5b }  -- Art. 46^2(22)
]

theorem art46s2_cites_fresh :
    art46s2_cites.all (citeFresh RoFiscal.Generated.CF.T03.tree) = true ∧
    art46s2_cites.length = 28 := by
  decide +kernel

/-! ## Shared Calendar & Working-Day Helpers -/

/-- `Art. 46^2(10)`, as changed by `OUG nr. 54/2026 Art. 10(1) pct. 2`: the tax applies `"până la data de 31 decembrie 2028
    inclusiv"`, the last calendar year that owes it. -/
def art46s2LastCalendarYear : Nat := 2028

/-- `Art. 46^2(10)`, as changed by `OUG nr. 54/2026 Art. 10(1) pct. 2`: `"respectiv ultima zi a anului fiscal modificat care
    se încheie în anul 2029 inclusiv"`, the last year in which a modified fiscal year that owes the tax can end. -/
def art46s2LastModifiedCloseYear : Nat := 2029

/-- Last day of the tax for a calendar fiscal year (`Art. 46^2(10)`). -/
def art46s2LastCalendarDay : Day := ymd art46s2LastCalendarYear 12 31

/-- Last day on which a modified fiscal year that owes the tax can end (`Art. 46^2(10)`). -/
def art46s2LastModifiedCloseDay : Day := ymd art46s2LastModifiedCloseYear 12 31

/-- The first and the last years of the rules are the ones the corpus holds for `Art. 46^2`. -/
theorem art46s2_last_years_match_corpus :
    RoFiscal.Generated.CF.T03.a_4602.app = .startingFromUntilEnd 2025 art46s2LastCalendarYear art46s2LastModifiedCloseYear := by
  decide +kernel

private def credibleYear46 (y : Nat) : Bool :=
  decide (1990 ≤ y ∧ y ≤ 2100)

private def credibleDay46 (d : Day) : Bool :=
  decide (ymd 1990 1 1 ≤ d ∧ d ≤ ymd 2100 12 31)

private def isMonthEndDay46 (d : Day) : Bool :=
  let (_, m1, _) := Core.dayToYmd d
  let (_, m2, _) := Core.dayToYmd (d + 1)
  m1 != m2

private def calendarQuarterEnd46 (y : Nat) (q : Nat) : Option Day :=
  match q with
  | 1 => some (ymd y 3 31)
  | 2 => some (ymd y 6 30)
  | 3 => some (ymd y 9 30)
  | 4 => some (ymd y 12 31)
  | _ => none

private def dayOf25thAfterMonths46 (closeDay : Day) (monthsAhead : Nat) : Day :=
  let (cy, cm, _) := Core.dayToYmd closeDay
  let totalMonths := (cm - 1) + monthsAhead
  let ny := cy + (totalMonths / 12 : Nat)
  let nm := (totalMonths % 12) + 1
  ymd ny nm 25

private def rollCentralBudget46 (raw : Day) : Option Day :=
  match centralBudgetEffectiveDeadline raw roHolidaysFullSpan with
  | .value d => some d
  | _ => none

private def freeDaysRolled46 (anchor : Day) (n : Nat) : Option Day :=
  match freeDaysDeadline anchor n roHolidaysFullSpan with
  | .value d => some d
  | _ => none

private def quarterStart46 (isModified : Bool) (fiscalYearStart qEnd : Day) : Day :=
  let (sy, sm, _) := Core.dayToYmd fiscalYearStart
  let (ey, em, _) := Core.dayToYmd qEnd
  let nominalStart : Day :=
    if !isModified then
      let qStartMonth : Nat := ((em - 1) / 3) * 3 + 1
      ymd ey qStartMonth 1
    else
      let monthsElapsed : Nat := ((ey - sy) * 12 + ((em : Int) - (sm : Int))).toNat
      let offset : Nat := (monthsElapsed / 3) * 3
      let totalMonths : Nat := (sm - 1) + offset
      let ny : Int := sy + (totalMonths / 12 : Nat)
      let nm : Nat := (totalMonths % 12) + 1
      ymd ny nm 1
  if nominalStart < fiscalYearStart then fiscalYearStart else nominalStart

private def incompatibleWithExclusiveElecGasAnre46 (c : Nat) : Bool :=
  c == 610 || c == 620 || c == 910 || c == 1920 || c == 4671 || c == 4681 || c == 4730

/-- Exact 10 qualifying oil & gas 4-digit CAEN codes (`Art. 46^2(1^2) lit. a)-i)`). -/
def icasQualifyingCaenCodes : List Nat :=
  [610, 620, 910, 1920, 3522, 3523, 4671, 4681, 4730, 4950]

/-- Subset of `(1^2)` CAEN codes eligible for `Art. 46^2(1^3)` ancillary fuel/lubricant exemption. -/
def icasAncillaryExemptionCaenCodes : List Nat :=
  [4671, 4681, 4730]

def isIcasQualifyingCaen (code : Nat) : Bool :=
  icasQualifyingCaenCodes.contains code

def isIcasAncillaryCaen (code : Nat) : Bool :=
  icasAncillaryExemptionCaenCodes.contains code

/-! ## 2. Scope, Territorial Nexus, ANRE Exclusive Exemption & Sunset (`Art. 46^2(1)`, `(1^1)`, `(1^5)`, `(9)`, `(10)`, `Law 290/2024` & `OG 3/2025 Arts. III–IV`) -/

inductive Art46s2TaxpayerKind where
  | romanianLegalPerson
  | foreignWithRoPermanentEstablishment
  | foreignWithoutRoPermanentEstablishmentEu
  | foreignWithoutRoPermanentEstablishmentNonEu
deriving DecidableEq, Repr

inductive Art46s2ScopeStatus where
  | preliminarySubjectToArt46s2General
  | preliminarySubjectToArt46s2ForeignWithoutPermanentEstablishment
  | preliminarySubjectToArt46s2ForeignWithoutPermanentEstablishmentUnverifiedVtDocs
  | cessationQuarterStillLiableArt46s2Para1s5
  | governedByLegacyArt18s3ThroughModFiscalYearEndOg3
  | exemptRomanianArt15Entity
  | exemptExclusivelyAnreRegulatedArt46s2Para9
  | outsideScopeNoTerritorialNexusOrActivity
  | outsideTemporalSunsetArt46s2Para10
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

inductive Art46s2PriorCessationStatus where
  | neverHadQualifyingOrExemptActivity
  | ceasedInPriorOrEarlierQuarter
  | activeThroughPriorQuarterEndCeasingNow
deriving DecidableEq, Repr

structure Art46s2ScopeFacts where
  taxpayerKind : Art46s2TaxpayerKind
  isArt15ExemptEntity : Option Bool                                   -- Romanian legal persons only
  suppliesGoodsServicesOrRemovalsInRomania : Option Bool              -- foreign entities (1)/(1^1)
  hasCustomsOrIntraCommunityDocuments : Option Bool                   -- foreign without PE (1^1) VT basis
  activeCaensInQuarter : List Nat                                     -- actual conducted CAEN codes
  priorQuarterCessationStatus : Option Art46s2PriorCessationStatus := none -- Art. 46^2(1^5): distinguishes prior-quarter stop (e.g. mid-Q2) from current-quarter cessation
  activityCessationDay : Option Day := none                           -- Art. 46^2(1^5): optional exact date qualifying activity ceased (stops ICAS from next quarter!)
  conductsExclusivelyElectricityOrGasDistSupplyTransport : Option Bool -- Art. 46^2(9) limb 1
  isAnreRegulatedOrLicensed : Option Bool                             -- Art. 46^2(9) limb 2
  isModifiedFiscalYear : Bool
  fiscalYearStartDay : Day
  fiscalYearCloseDay : Day
  quarterEndDay : Day
  wasSubjectToArt18s3At2024Dec31 : Option Bool                        -- OG 3/2025 Art. IV (mod FY 2024-2025)
deriving DecidableEq, Repr

structure Art46s2ScopeResult where
  status : Art46s2ScopeStatus
  art46s2Applies : Option Bool
  requiresNonPermanentEstablishmentCustomsOrIcDocVtBasis : Option Bool
  governedByOg3ArtIVLegacyArt18s3 : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 46^2(1)`, `(1^1)`, `(1^5)`, `(9)`, `(10)`, `Law 290/2024` & `OG nr. 3/2025 Arts. III–IV`:
    - Accepts both full calendar years and Art. 16(2)–(3) partial calendar periods (e.g., mid-year
      incorporation `2026-07-02..2026-12-31`), while rejecting cross-year non-modified periods and
      calendar years disguised as modified FYs.
    - Enforces `Art. 46^2(10)` & `OG 3/2025 Art. III(2)`: modified fiscal years enter `Art. 46^2`
      starting with modified FYs beginning in `2025` and leave it after those that end by `2029-12-31`.
      For a straddling `2024–2025` modified FY, `OG 3/2025 Art. IV` retains legacy `Art. 18^3` when
      `wasSubjectToArt18s3At2024Dec31 = some true` and excludes the earlier `2024`-start modified FY
      from current `Art. 46^2` when `some false` (never creating a converse!).
    - When no qualifying CAEN is active in the quarter, checks `priorQuarterActiveNonExemptIcas` under
      `Art. 46^2(1^5)` (retaining liability in the first cessation quarter and requesting evidence when omitted).
    - Separates verified customs/intra-Community VT documents from unavailable VT documents on non-PE
      foreign entities (`Art. 46^2(1^1)`), and labels active scope results as preliminary (subject to
      `Art. 46^2(1^3)` ancillary-product checks). -/
def evalArt46s2ScopeAndTemporalRegime (f : Art46s2ScopeFacts) : Art46s2ScopeResult :=
  let (sy, _, _) := Core.dayToYmd f.fiscalYearStartDay
  let (ey, _, _) := Core.dayToYmd f.fiscalYearCloseDay
  let calOk : Bool :=
    if !f.isModifiedFiscalYear then
      sy == ey
    else
      ey ≤ sy + 2 && f.fiscalYearCloseDay - f.fiscalYearStartDay < 731 &&
      !(f.fiscalYearStartDay == ymd sy 1 1 && f.fiscalYearCloseDay == ymd sy 12 31)
  let qStart := quarterStart46 f.isModifiedFiscalYear f.fiscalYearStartDay f.quarterEndDay
  let hasQualActive := f.activeCaensInQuarter.any isIcasQualifyingCaen
  let badCessDay : Bool :=
    match f.activityCessationDay with
    | none => false
    | some cD =>
        !credibleDay46 cD ||
        (hasQualActive && cD < qStart) ||
        (!hasQualActive && f.quarterEndDay < cD)
  let badAnreContradiction : Bool :=
    f.conductsExclusivelyElectricityOrGasDistSupplyTransport == some true &&
    f.activeCaensInQuarter.any incompatibleWithExclusiveElecGasAnre46
  if !credibleDay46 f.fiscalYearStartDay || !credibleDay46 f.fiscalYearCloseDay || !credibleDay46 f.quarterEndDay ||
     f.fiscalYearCloseDay < f.fiscalYearStartDay || f.quarterEndDay < f.fiscalYearStartDay || f.fiscalYearCloseDay < f.quarterEndDay ||
     !calOk || badCessDay || badAnreContradiction then
    ⟨.invalidInput, none, none, none, []⟩
  else if f.quarterEndDay < ymd 2025 1 1 then
    ⟨.outsideTemporalSunsetArt46s2Para10, some false, none, some false, []⟩
  else if (!f.isModifiedFiscalYear && art46s2LastCalendarDay < f.fiscalYearCloseDay) ||
          (f.isModifiedFiscalYear && art46s2LastModifiedCloseDay < f.fiscalYearCloseDay) then
    ⟨.outsideTemporalSunsetArt46s2Para10, some false, none, some false, []⟩
  else if f.isModifiedFiscalYear && sy == 2024 then -- statutory-date: OG nr. 3/2025 Art. III(2), Art. IV (Art. 46^2)
    -- Law 290/2024 & OG 3/2025 Art. III(2): modified FYs enter Art. 46^2 starting with modified FYs
    -- beginning in 2025. OG 3/2025 Art. IV preserves Art. 18^3 for prior Art. 18^3 payers (including
    -- extended 2024-start modified FYs such as 2024-10-01..2026-08-31) without ever forcing any
    -- 2024-start modified FY into current Art. 46^2.
    match f.wasSubjectToArt18s3At2024Dec31 with
    | none => ⟨.needsEvidence, none, none, none, [.inputFact "f_was_subject_to_art18s3_at2024_dec31" []]⟩
    | some true => ⟨.governedByLegacyArt18s3ThroughModFiscalYearEndOg3, some false, none, some true, []⟩
    | some false => ⟨.outsideTemporalSunsetArt46s2Para10, some false, none, some false, []⟩
  else if f.isModifiedFiscalYear && sy < 2024 then -- statutory-date: OG nr. 3/2025 Art. III(2) (Art. 46^2)
    ⟨.outsideTemporalSunsetArt46s2Para10, some false, none, some false, []⟩
  else
    -- Standard 2025-2028 calendar FY (full or Art. 16(2)-(3) partial) or modified FY starting from 2025 and ending <= 2029-12-31
    let evalInactiveCaen (isNonPe : Bool) : Art46s2ScopeResult :=
      match f.activityCessationDay with
      | some cD =>
          if cD < qStart then
            -- Activity already ceased in a prior quarter (e.g. 15 May in Q2 -> Q3 is NOT due under Art. 46^2(1^5))!
            if f.priorQuarterCessationStatus == some .activeThroughPriorQuarterEndCeasingNow then
              ⟨.invalidInput, none, none, none, []⟩
            else
              ⟨.outsideScopeNoTerritorialNexusOrActivity, some false, some false, some false, []⟩
          else
            -- Activity ceased within THIS quarter -> current quarter is the sole cessation quarter!
            if f.priorQuarterCessationStatus == some .neverHadQualifyingOrExemptActivity ||
               f.priorQuarterCessationStatus == some .ceasedInPriorOrEarlierQuarter then
              ⟨.invalidInput, none, none, none, []⟩
            else
              ⟨.cessationQuarterStillLiableArt46s2Para1s5, some true, some isNonPe, some false, []⟩
      | none =>
          match f.priorQuarterCessationStatus with
          | none => ⟨.needsEvidence, none, none, none, [.inputFact "f_prior_quarter_cessation_status" []]⟩
          | some .activeThroughPriorQuarterEndCeasingNow =>
              ⟨.cessationQuarterStillLiableArt46s2Para1s5, some true, some isNonPe, some false, []⟩
          | some .neverHadQualifyingOrExemptActivity | some .ceasedInPriorOrEarlierQuarter =>
              ⟨.outsideScopeNoTerritorialNexusOrActivity, some false, some false, some false, []⟩
    match f.conductsExclusivelyElectricityOrGasDistSupplyTransport, f.isAnreRegulatedOrLicensed with
    | some true, some true =>
        ⟨.exemptExclusivelyAnreRegulatedArt46s2Para9, some false, none, some false, []⟩
    | some true, none => ⟨.needsEvidence, none, none, none, [.inputFact "f_is_anre_regulated_or_licensed" []]⟩
    | none, some true => ⟨.needsEvidence, none, none, none, [.inputFact "f_conducts_exclusively_electricity_or_gas_dist_supply_transport" []]⟩
    | none, none =>
        ⟨.needsEvidence, none, none, none,
          [.inputFact "f_conducts_exclusively_electricity_or_gas_dist_supply_transport" [],
           .inputFact "f_is_anre_regulated_or_licensed" []]⟩
    | _, _ =>
        match f.taxpayerKind with
        | .romanianLegalPerson =>
            match f.isArt15ExemptEntity with
            | none => ⟨.needsEvidence, none, none, none, [.inputFact "f_is_art15_exempt_entity" []]⟩
            | some true => ⟨.exemptRomanianArt15Entity, some false, none, some false, []⟩
            | some false =>
                if hasQualActive then
                  ⟨.preliminarySubjectToArt46s2General, some true, some false, some false, []⟩
                else
                  evalInactiveCaen false
        | .foreignWithRoPermanentEstablishment =>
            match f.suppliesGoodsServicesOrRemovalsInRomania with
            | none => ⟨.needsEvidence, none, none, none, [.inputFact "f_supplies_goods_services_or_removals_in_romania" []]⟩
            | some false => ⟨.outsideScopeNoTerritorialNexusOrActivity, some false, some false, some false, []⟩
            | some true =>
                if hasQualActive then
                  ⟨.preliminarySubjectToArt46s2General, some true, some false, some false, []⟩
                else
                  evalInactiveCaen false
        | .foreignWithoutRoPermanentEstablishmentEu | .foreignWithoutRoPermanentEstablishmentNonEu =>
            match f.suppliesGoodsServicesOrRemovalsInRomania with
            | none => ⟨.needsEvidence, none, none, none, [.inputFact "f_supplies_goods_services_or_removals_in_romania" []]⟩
            | some false => ⟨.outsideScopeNoTerritorialNexusOrActivity, some false, some false, some false, []⟩
            | some true =>
                if !hasQualActive then
                  evalInactiveCaen true
                else match f.hasCustomsOrIntraCommunityDocuments with
                  | none => ⟨.needsEvidence, none, none, none, [.inputFact "f_has_customs_or_intra_community_documents" []]⟩
                  | some true => ⟨.preliminarySubjectToArt46s2ForeignWithoutPermanentEstablishment, some true, some true, some false, []⟩
                  | some false => ⟨.preliminarySubjectToArt46s2ForeignWithoutPermanentEstablishmentUnverifiedVtDocs, some true, some true, some false, []⟩

theorem art46s2_10_mod_fiscal_year_ending_after_last_close_day_outside_sunset (f : Art46s2ScopeFacts)
    (hMod : f.isModifiedFiscalYear = true)
    (hStart : f.fiscalYearStartDay = ymd 2029 1 2)
    (hClose : f.fiscalYearCloseDay = ymd 2030 1 1)
    (hQ : f.quarterEndDay = ymd 2030 1 1)
    (hCess : f.activityCessationDay = none)
    (hExcl : f.conductsExclusivelyElectricityOrGasDistSupplyTransport = some false) :
    (evalArt46s2ScopeAndTemporalRegime f).status = .outsideTemporalSunsetArt46s2Para10 ∧
    (evalArt46s2ScopeAndTemporalRegime f).art46s2Applies = some false := by
  unfold evalArt46s2ScopeAndTemporalRegime
  have hc1 : credibleDay46 (ymd 2029 1 2) = true := by decide
  have hc2 : credibleDay46 (ymd 2030 1 1) = true := by decide
  have hlt1 : ¬ ymd 2030 1 1 < ymd 2029 1 2 := by decide
  have hlt2 : ¬ ymd 2030 1 1 < ymd 2025 1 1 := by decide
  have hlt3 : art46s2LastModifiedCloseDay < ymd 2030 1 1 := by decide
  have hSpan : ymd 2030 1 1 - ymd 2029 1 2 < 731 := by decide
  have hy : (Core.dayToYmd (ymd 2030 1 1)).1 ≤
      (Core.dayToYmd (ymd 2029 1 2)).1 + 2 := by decide
  have hNotCal : ¬ (ymd 2029 1 2 = ymd (Core.dayToYmd (ymd 2029 1 2)).1 1 1 ∧
      ymd 2030 1 1 = ymd (Core.dayToYmd (ymd 2029 1 2)).1 12 31) := by decide
  simp [hMod, hStart, hClose, hQ, hCess, hExcl, hc1, hc2, hlt1, hlt2, hlt3, hSpan, hy, hNotCal]

theorem art46s2_og3_2024_start_mod_fiscal_year_never_enters_art46s2 (f : Art46s2ScopeFacts) (was18s3 : Bool)
    (hMod : f.isModifiedFiscalYear = true)
    (hStart : f.fiscalYearStartDay = ymd 2024 7 1)
    (hClose : f.fiscalYearCloseDay = ymd 2025 6 30)
    (hQ : f.quarterEndDay = ymd 2025 3 31)
    (hCess : f.activityCessationDay = none)
    (hExcl : f.conductsExclusivelyElectricityOrGasDistSupplyTransport = some false)
    (hOg : f.wasSubjectToArt18s3At2024Dec31 = some was18s3) :
    (evalArt46s2ScopeAndTemporalRegime f).art46s2Applies = some false := by
  unfold evalArt46s2ScopeAndTemporalRegime
  have hc1 : credibleDay46 (ymd 2024 7 1) = true := by decide
  have hc2 : credibleDay46 (ymd 2025 6 30) = true := by decide
  have hc3 : credibleDay46 (ymd 2025 3 31) = true := by decide
  have h1 : ¬ ymd 2025 6 30 < ymd 2024 7 1 := by decide
  have h2 : ¬ ymd 2025 3 31 < ymd 2024 7 1 := by decide
  have h3 : ¬ ymd 2025 6 30 < ymd 2025 3 31 := by decide
  have h4 : ¬ ymd 2025 3 31 < ymd 2025 1 1 := by decide
  have h5 : ¬ art46s2LastModifiedCloseDay < ymd 2025 6 30 := by decide
  have h6 : ymd 2025 6 30 - ymd 2024 7 1 < 731 := by decide
  have hSy : (Core.dayToYmd (ymd 2024 7 1)).1 = 2024 := by decide
  have hEy : (Core.dayToYmd (ymd 2025 6 30)).1 = 2025 := by decide
  have hNotCal : ¬ (ymd 2024 7 1 = ymd 2024 1 1 ∧ ymd 2025 6 30 = ymd 2024 12 31) := by decide
  cases was18s3 <;>
    simp [hMod, hStart, hClose, hQ, hCess, hExcl, hOg, hc1, hc2, hc3, h1, h2, h3, h4, h5, h6, hSy, hEy, hNotCal]

/-! ## 3. Ancillary Product Exemption, Mid-Year / New-Entity Entry & Cessation (`Art. 46^2(1^3)`, `(1^4)` & `(1^5)` — BOTH Open Questions!) -/

inductive Art46s2PriorQuarterStatus where
  | noPriorQualifyingOrExemptActivity
  | activeThroughPriorQuarterEndCeasingNow
  | ceasedInPriorOrEarlierQuarter
deriving DecidableEq, Repr

inductive Art46s2AncillaryEntryStatus where
  | exemptUnderArt46s2Para1s3
  | subjectToIcasFromQuarter
  | ongoingIcasLiabilityContinuing
  | cessationQuarterStillLiableArt46s2Para1s5
  | disputedMixedProductSalesOpenQuestion
  | outsideScopeNoQualifyingActivity
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art46s2AncillaryEntryFacts where
  principalCaen : Nat
  activeCaensInQuarter : List Nat
  qualifyingActivityStartedInThisQuarter : Bool
  priorQuarterStatus : Option Art46s2PriorQuarterStatus := none
  cessationQuarter : Option Nat := none           -- Art. 46^2(1^5): quarter (1..4) in which qualifying activity ceased (stops ICAS from next quarter!)
  quarterNumber : Nat                             -- 1..4
  sellsListedExemptProducts : Option Bool         -- listed products sold under secondary CAEN 4671/4681/4730
  sellsOtherNonListedFuelProducts : Option Bool   -- other fuels (petrol/diesel) sold under secondary CAEN 4671/4681/4730
deriving DecidableEq, Repr

structure Art46s2AncillaryEntryResult where
  status : Art46s2AncillaryEntryStatus
  icasDueInQuarter : Option Bool
  firstQuarterIcasDue : Option Nat
  exemptUnderReadingA_literalAnyListed : Option Bool
  exemptUnderReadingB_strictOnlyListed : Option Bool
  firstQuarterUnderReadingA_literal : Option Nat
  firstQuarterUnderReadingB_strict : Option Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 46^2(1^3)`, `(1^4)`, and `(1^5)` — BOTH Statutory Open Questions Preserved Honestly:
    - Uses `qualifyingActivityStartedInThisQuarter` reconciled against `priorQuarterStatus` and
      `cessationQuarter`, so a company stopping activity mid-Q2 (e.g. 15 May, `cessationQuarter = some 2`)
      is liable in Q2 and NOT taxed again in Q3 (`outsideScopeNoQualifyingActivity`, `icasDueInQuarter = some false`)!
    - When `activeCaensInQuarter` has only secondary `4671`/`4681`/`4730` and non-sector `principalCaen`:
      * `sellsListedExemptProducts = some false`: no Art. 46^2(1^3) listed-product revenue -> general rule applies (**liable**!);
      * `(true, false)` (pure listed exempt products): immediately exempt under `(1^3)` (`icasDueInQuarter = some false`);
      * `(true, true)` (mixed listed + other fuels): returns `.disputedMixedProductSalesOpenQuestion`
        exposing BOTH readings (`exemptUnderReadingA_literalAnyListed = some true`,
        `exemptUnderReadingB_strictOnlyListed = some false`) AND the `(1^4)` first-quarter distinction. -/
def evalArt46s2AncillaryExemptionAndEntry (f : Art46s2AncillaryEntryFacts) :
    Art46s2AncillaryEntryResult :=
  let badHistory : Bool :=
    f.qualifyingActivityStartedInThisQuarter && f.priorQuarterStatus == some .activeThroughPriorQuarterEndCeasingNow
  let badCessQ : Bool :=
    match f.cessationQuarter with
    | none => false
    | some cq => cq == 0 || 4 < cq
  if f.quarterNumber == 0 || 4 < f.quarterNumber || badHistory || badCessQ then
    ⟨.invalidInput, none, none, none, none, none, none, []⟩
  else
    let effectivePrior : Option Art46s2PriorQuarterStatus :=
      match f.priorQuarterStatus with
      | some p => some p
      | none => if f.qualifyingActivityStartedInThisQuarter then some .noPriorQualifyingOrExemptActivity else none
    let isEntry : Bool :=
      f.qualifyingActivityStartedInThisQuarter ||
      effectivePrior == some .noPriorQualifyingOrExemptActivity ||
      effectivePrior == some .ceasedInPriorOrEarlierQuarter
    let evalNoCurrentTaxableActivity : Art46s2AncillaryEntryResult :=
      match f.cessationQuarter with
      | some cq =>
          if f.quarterNumber < cq then
            -- Could be a prior-fiscal-year cessation (e.g. Q4 of previous year evaluated in Q1):
            match effectivePrior with
            | some .ceasedInPriorOrEarlierQuarter =>
                ⟨.outsideScopeNoQualifyingActivity, some false, none, none, none, none, none, []⟩
            | none =>
                ⟨.needsEvidence, none, none, none, none, none, none, [.inputFact "f_prior_quarter_status" []]⟩
            | some .noPriorQualifyingOrExemptActivity
            | some .activeThroughPriorQuarterEndCeasingNow =>
                ⟨.invalidInput, none, none, none, none, none, none, []⟩
          else if cq < f.quarterNumber then
            -- Ceased in an earlier quarter (e.g. Q2 stop on May 15 or June 30 -> Q3 is NOT due under Art. 46^2(1^5))!
            if effectivePrior == some .activeThroughPriorQuarterEndCeasingNow then
              ⟨.invalidInput, none, none, none, none, none, none, []⟩
            else
              ⟨.outsideScopeNoQualifyingActivity, some false, none, none, none, none, none, []⟩
          else
            -- Cessation occurs in THIS quarter -> sole cessation quarter still liable!
            if effectivePrior == some .noPriorQualifyingOrExemptActivity ||
               effectivePrior == some .ceasedInPriorOrEarlierQuarter then
              ⟨.invalidInput, none, none, none, none, none, none, []⟩
            else
              ⟨.cessationQuarterStillLiableArt46s2Para1s5, some true, none, none, none, none, none, []⟩
      | none =>
          match effectivePrior with
          | none => ⟨.needsEvidence, none, none, none, none, none, none, [.inputFact "f_prior_quarter_status" []]⟩
          | some .activeThroughPriorQuarterEndCeasingNow =>
              ⟨.cessationQuarterStillLiableArt46s2Para1s5, some true, none, none, none, none, none, []⟩
          | some .noPriorQualifyingOrExemptActivity | some .ceasedInPriorOrEarlierQuarter =>
              ⟨.outsideScopeNoQualifyingActivity, some false, none, none, none, none, none, []⟩
    let emitLiable : Art46s2AncillaryEntryResult :=
      if isEntry then
        ⟨.subjectToIcasFromQuarter, some true, some f.quarterNumber, some false, some false,
          some f.quarterNumber, some f.quarterNumber, []⟩
      else
        ⟨.ongoingIcasLiabilityContinuing, some true, none, some false, some false, none, none, []⟩
    if !f.activeCaensInQuarter.any isIcasQualifyingCaen then
      evalNoCurrentTaxableActivity
    else
      let activeAfterCess : Bool :=
        match f.cessationQuarter with
        | some cq => cq < f.quarterNumber
        | none => false
      if activeAfterCess then
        ⟨.invalidInput, none, none, none, none, none, none, []⟩
      else
        let hasOtherNonAncillarySectorCaen : Bool :=
          f.activeCaensInQuarter.any (fun c => isIcasQualifyingCaen c && !isIcasAncillaryCaen c)
        let structurallyEligibleForPara1s3 : Bool :=
          !isIcasQualifyingCaen f.principalCaen &&
          f.activeCaensInQuarter.any isIcasAncillaryCaen &&
          !hasOtherNonAncillarySectorCaen
        if !structurallyEligibleForPara1s3 then
          emitLiable
        else match f.sellsListedExemptProducts, f.sellsOtherNonListedFuelProducts with
          | none, _ => ⟨.needsEvidence, none, none, none, none, none, none, [.inputFact "f_sells_listed_exempt_products" []]⟩
          | some false, _ =>
              -- Art. 46^2(1^3) exempts ONLY taxpayers that obtain revenue from listed products;
              -- an active 4671/4681/4730 code with no listed-product revenue remains liable!
              emitLiable
          | some true, none => ⟨.needsEvidence, none, none, none, none, none, none, [.inputFact "f_sells_other_non_listed_fuel_products" []]⟩
          | some true, some false =>
              -- Art. 46^2(1^3): pure listed exempt sales under secondary 4671/4681/4730 are exempt
              -- immediately in the current quarter without cessation retention (no CAEN activity ceased).
              ⟨.exemptUnderArt46s2Para1s3, some false, none, some true, some true, none, none, []⟩
          | some true, some true =>
              -- Genuine statutory open questions on Art. 46^2(1^3) AND (1^4): surface BOTH readings & entry quarters!
              let firstB := if isEntry then some f.quarterNumber else none
              ⟨.disputedMixedProductSalesOpenQuestion, none, none, some true, some false, none, firstB, []⟩

theorem art46s2_1s3_sector_principal_caen_defeats_exemption (f : Art46s2AncillaryEntryFacts)
    (hQ : 1 ≤ f.quarterNumber ∧ f.quarterNumber ≤ 4)
    (hAct : f.activeCaensInQuarter.any isIcasQualifyingCaen = true)
    (hPrin : isIcasQualifyingCaen f.principalCaen = true)
    (hEntry : f.qualifyingActivityStartedInThisQuarter = true)
    (hPrior : f.priorQuarterStatus = none)
    (hCess : f.cessationQuarter = none) :
    (evalArt46s2AncillaryExemptionAndEntry f).status = .subjectToIcasFromQuarter ∧
    (evalArt46s2AncillaryExemptionAndEntry f).icasDueInQuarter = some true ∧
    (evalArt46s2AncillaryExemptionAndEntry f).firstQuarterIcasDue = some f.quarterNumber := by
  unfold evalArt46s2AncillaryExemptionAndEntry
  have hq0 : ¬ f.quarterNumber = 0 := by omega
  have hq4 : ¬ 4 < f.quarterNumber := by omega
  simp [hq0, hq4, hAct, hPrin, hEntry, hPrior, hCess]

/-! ## 4. ICAS Base, 7 `Vs` Exclusions, OMF `I`/`A` Gate & ANRE Carve-Out (`Art. 46^2(2)`, `(4)`, `(7)`, `(8)`) -/

inductive Art46s2AnreMode where
  | unregulated
  | mixedAnreRegulatedCarveOut
  | exclusivelyAnreRegulated
deriving DecidableEq, Repr

inductive Art46s2BaseStatus where
  | calculatedPositiveOrZeroBase
  | calculatedNegativeBaseFlooredToZero
  | exemptExclusivelyAnreRegulated
  | invalidDoubleCountedIndicatorIAsset
  | invalidAnreCarveOutExceedsTotalOrNegative
  | needsEvidence
deriving DecidableEq, Repr

structure Art46s2BaseFacts where
  anreMode : Art46s2AnreMode
  vtTotalLei : Rat
  vsNonTaxableArt23_24Lei : Rat
  vsProductInventoryCostLei : Rat
  vsWipServicesCostLei : Rat
  vsSelfConstructedAssetsLei : Rat
  vsSubsidiesLei : Rat
  vsInsuranceIndemnitiesLei : Rat
  vsExciseOffsetLei : Rat
  indicatorIUnderConstructionLei : Rat
  indicatorAHistoricalDepreciationLei : Rat
  anreCarveOutVtLei : Rat
  anreCarveOutVsLei : Rat
  anreCarveOutILei : Rat
  anreCarveOutALei : Rat
  omfOrderAssetEligibilityVerified : Option Bool          -- Art. 46^2(7): OMF 10/2024 (as amended by OMF 109/2025) eligible categories
  historicalCostPost2025Verified : Option Bool            -- Art. 46^2(2) indicator A historical-cost & 2025+ check
  indicatorAExcludesIndicatorIAssets : Option Bool        -- Art. 46^2(2) anti-double-counting (current OR prior period I!)
  priorCumulativeIcasDueLei : Rat                         -- Art. 46^2(4) prior period cumulative ICAS
deriving DecidableEq, Repr

structure Art46s2BaseResult where
  status : Art46s2BaseStatus
  netVtAfterAnreLei : Option Rat
  netVsAfterAnreLei : Option Rat
  netIAfterAnreLei : Option Rat
  netAAfterAnreLei : Option Rat
  rawSignedBaseLei : Option Rat
  cumulativeIcasDueLei : Option Rat
  quarterlyIcasDueLei : Option Rat
  negativeBaseFlooredToZero : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 46^2(2)`, `(4)`, `(7)`, and `(8)`:
    - Rejects negative inputs, ANRE carve-outs exceeding totals, AND nonzero ANRE carve-outs supplied
      under `.unregulated` mode.
    - Gates `I` and `A` sequentially:
      1. If `0 < netI ∨ 0 < netA`, checks `omfOrderAssetEligibilityVerified` (`OMF 10/2024` as amended by `OMF 109/2025`).
         If `some false`, disallows both `I` and `A` immediately without asking immaterial follow-up evidence!
      2. If `0 < netA` and OMF passed, checks `historicalCostPost2025Verified`.
         If `some false`, disallows `A` immediately without asking immaterial non-duplication evidence!
      3. If `0 < netA` and both OMF and historical-cost checks passed, checks `indicatorAExcludesIndicatorIAssets`
         REGARDLESS of whether current `netI` is zero or positive (closing prior-period `I` duplication!),
         rejecting overlap (`some false`) and asking when unknown (`none`).
    - Computes signed `rawSignedBaseLei`, explicitly flagging `negativeBaseFlooredToZero` when `< 0`. -/
def evalArt46s2BaseIndicatorsAndAnreCarveOut (f : Art46s2BaseFacts) : Art46s2BaseResult :=
  let vsSum :=
    f.vsNonTaxableArt23_24Lei + f.vsProductInventoryCostLei + f.vsWipServicesCostLei +
    f.vsSelfConstructedAssetsLei + f.vsSubsidiesLei + f.vsInsuranceIndemnitiesLei +
    f.vsExciseOffsetLei
  let negInput : Bool :=
    f.vtTotalLei < 0 || f.vsNonTaxableArt23_24Lei < 0 || f.vsProductInventoryCostLei < 0 ||
    f.vsWipServicesCostLei < 0 || f.vsSelfConstructedAssetsLei < 0 || f.vsSubsidiesLei < 0 ||
    f.vsInsuranceIndemnitiesLei < 0 || f.vsExciseOffsetLei < 0 ||
    f.indicatorIUnderConstructionLei < 0 || f.indicatorAHistoricalDepreciationLei < 0 ||
    f.anreCarveOutVtLei < 0 || f.anreCarveOutVsLei < 0 ||
    f.anreCarveOutILei < 0 || f.anreCarveOutALei < 0 ||
    f.priorCumulativeIcasDueLei < 0
  let unregHasCarveOut : Bool :=
    f.anreMode == .unregulated &&
    (0 < f.anreCarveOutVtLei || 0 < f.anreCarveOutVsLei ||
     0 < f.anreCarveOutILei || 0 < f.anreCarveOutALei)
  if negInput || unregHasCarveOut then
    ⟨.invalidAnreCarveOutExceedsTotalOrNegative, none, none, none, none, none, none, none, none, []⟩
  else match f.anreMode with
    | .exclusivelyAnreRegulated =>
        ⟨.exemptExclusivelyAnreRegulated, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some false, []⟩
    | _ =>
        let (cVt, cVs, cI, cA) :=
          match f.anreMode with
          | .mixedAnreRegulatedCarveOut =>
              (f.anreCarveOutVtLei, f.anreCarveOutVsLei, f.anreCarveOutILei, f.anreCarveOutALei)
          | _ => (0, 0, 0, 0)
        if f.vtTotalLei < cVt || vsSum < cVs ||
           f.indicatorIUnderConstructionLei < cI || f.indicatorAHistoricalDepreciationLei < cA then
          ⟨.invalidAnreCarveOutExceedsTotalOrNegative, none, none, none, none, none, none, none, none, []⟩
        else
          let netVt := f.vtTotalLei - cVt
          let netVs := vsSum - cVs
          let netI := f.indicatorIUnderConstructionLei - cI
          let netA := f.indicatorAHistoricalDepreciationLei - cA
          let finishCalc (effI effA : Rat) : Art46s2BaseResult :=
            let rawBase := netVt - netVs - effI - effA
            let cumIcas := (5 / 1000 : Rat) * RatUtil.clampNonneg rawBase
            let qIcas := cumIcas - f.priorCumulativeIcasDueLei
            let negFloored := decide (rawBase < 0)
            let st :=
              if negFloored then Art46s2BaseStatus.calculatedNegativeBaseFlooredToZero
              else Art46s2BaseStatus.calculatedPositiveOrZeroBase
            ⟨st, some netVt, some netVs, some effI, some effA,
              some rawBase, some cumIcas, some qIcas, some negFloored, []⟩
          if !(0 < netI || 0 < netA) then
            finishCalc 0 0
          else match f.omfOrderAssetEligibilityVerified with
            | none => ⟨.needsEvidence, none, none, none, none, none, none, none, none, [.inputFact "f_omf_order_asset_eligibility_verified" []]⟩
            | some false => finishCalc 0 0
            | some true =>
                if !(0 < netA) then
                  finishCalc netI 0
                else match f.historicalCostPost2025Verified with
                  | none => ⟨.needsEvidence, none, none, none, none, none, none, none, none, [.inputFact "f_historical_cost_post2025_verified" []]⟩
                  | some false => finishCalc netI 0
                  | some true =>
                      match f.indicatorAExcludesIndicatorIAssets with
                      | none => ⟨.needsEvidence, none, none, none, none, none, none, none, none, [.inputFact "f_indicator_a_excludes_indicator_i_assets" []]⟩
                      | some false =>
                          ⟨.invalidDoubleCountedIndicatorIAsset, none, none, none, none, none, none, none, none, []⟩
                      | some true => finishCalc netI netA

theorem art46s2_2_cumulative_icas_nonneg (raw : Rat) :
    0 ≤ (5 / 1000 : Rat) * RatUtil.clampNonneg raw := by
  have h1 : (0 : Rat) ≤ 5 / 1000 := by decide +kernel
  have h2 : (0 : Rat) ≤ RatUtil.clampNonneg raw := by
    unfold RatUtil.clampNonneg
    split
    · assumption
    · exact Rat.le_refl
  exact Rat.mul_nonneg h1 h2

theorem art46s2_2_exact_half_percent_rate (vt : Rat) (hVt : 0 ≤ vt) :
    (evalArt46s2BaseIndicatorsAndAnreCarveOut
      ⟨.unregulated, vt, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, none, none, none, 0⟩).cumulativeIcasDueLei =
      some ((5 / 1000 : Rat) * vt) := by
  unfold evalArt46s2BaseIndicatorsAndAnreCarveOut
  have hNotLt : ¬ vt < 0 := Rat.not_lt.mpr hVt
  have hz0 : (0 + 0 + 0 + 0 + 0 + 0 + 0 : Rat) = 0 := by decide +kernel
  have h0lt : ¬ (0 : Rat) < 0 := by decide +kernel
  have hSubZ : ∀ x : Rat, x - 0 = x := fun x => by
    rw [Rat.sub_eq_add_neg]
    have : -(0 : Rat) = 0 := by decide +kernel
    rw [this, Rat.add_zero]
  have hNonNeg : RatUtil.clampNonneg vt = vt := by
    unfold RatUtil.clampNonneg
    split
    · rfl
    · rename_i h; exact absurd hVt h
  simp [hNotLt, hz0, h0lt, hSubZ, hNonNeg]

/-! ## 5. Quarterly Deadlines & OPANAF Declaration Form (`Art. 46^2(3)`, `(3^1)`, `(5)`) -/

inductive Art46s2YearEndingKind where
  | ordinaryContinuingYear
  | modifiedFiscalYearReversionToCalendarArt16s5s1a
  | modifiedFiscalYearPreMicroFinalYearArt16s5s2
  | dissolutionWithLiquidationArt41s16
  | dissolutionWithoutLiquidationArt41s17
deriving DecidableEq, Repr

inductive Art46s2DeadlineStatus where
  | deadlineCalculated
  | specialArt41s16Or17FilingDeadlineRequired
  | holidayTableOutOfRange
  | outsideArt46s2Sunset
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art46s2DeadlineFacts where
  isForeignWithoutPermanentEstablishment : Bool                             -- Art. 46^2(3^1) vs (3)
  isModifiedFiscalYear : Bool
  fiscalYearStartYear : Nat
  fiscalYearCloseDay : Option Day := none                       -- required for modified FY non-final quarters to enforce Art. 46^2(10) <= 2029-12-31
  quarterNumber : Nat                                   -- 1..4 (real quarter or 4 allowed for mid-year dissolution)
  quarterEndDay : Day                                   -- for final quarter / dissolution, equals fiscalYearCloseDay
  yearEndingKind : Option Art46s2YearEndingKind := none -- needed for Q4 / closing dissolution general/PE taxpayers
  qualifiesOug153ForFiscalYear2025 : Option Bool := none        -- needed ONLY for Q4 general FY 2025 ordinary year
  specialArt41s16Or17FilingDeadlineDay : Option Day := none -- Art. 41(16): liquidation FS date (>= close); Art. 41(17): optional date <= close (defaults to close)
  annualCitReturnDay : Option Day := none                       -- Art. 46^2(3)(b): day the annual profit tax return was filed, for Q4 of a general/PE taxpayer
deriving DecidableEq, Repr

structure Art46s2DeadlineResult where
  status : Art46s2DeadlineStatus
  nominalStatutoryDeadlineDay : Option Day
  effectiveWorkingDayDeadline : Option Day
  declarationModelSetByOpanafOrder : Option Bool  -- Art. 46^2(5)
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- OUG 153/2020 Art. VI: the last modified fiscal year of the ordinance is the one that closes in 2026. -/
private def oug153LastClosingYear46 : Int := 2026

/-- `Art. 46^2(3)`, `(3^1)`, and `(5)` + `Art. 16(5^1)(a)/(5^2)`, `Art. 41(16)–(17)`, `Art. 42`,
    `Art. 45(21^4)`, `OUG 153/2020`, `CPF Art. 155(2)` / `Art. 75` (`2025–2032`):
    - Strictly validates calendar quarter ends (`Mar 31`, `Jun 30`, `Sep 30`, `Dec 31`) for non-dissolution
      quarters and modified-FY month-end geometry (`qy ∈ [fiscalYearStartYear, fiscalYearStartYear + 2]`, supporting
      Art. 16(5^1)(b) extended cycles), while accepting mid-year close dates (e.g. `2026-08-15`) for
      `dissolutionWithLiquidationArt41s16` and `dissolutionWithoutLiquidationArt41s17`!
    - Excludes pre-2025 modified FYs (`Law 290/2024` / `OG 3/2025 Art. III(2)`) and post-sunset periods
      (`> 2028` calendar or `> 2029-12-31` modified).
    - Separates `Art. 41(16)` (liquidation: requires `specialArt41s16Or17FilingDeadlineDay ≥ quarterEndDay`)
      from `Art. 41(17)` (dissolution without liquidation: deadline is `quarterEndDay` or an explicit date
      `≤ quarterEndDay`, rejecting post-close dates such as `2028-07-14` for a `2026` dissolution!).
    - Rejects impossible `ordinaryContinuingYear` modified FYs whose Q4 closes in `fiscalYearStartYear`
      (e.g. `fiscalYearStartYear = 2026, quarterEndDay = 2026-06-30`) or on `31 December`.
    - Q4 of a general/PE taxpayer is due "până la data depunerii declarației anuale privind impozitul pe profit"
      (`Art. 46^2(3) lit. b)`): on `annualCitReturnDay` when the return was filed before its last day, otherwise on that
      last day. The last day of 25 December is 21 December (`CPF Art. 155(2)`), so a return of 23 December is late. A
      return filed before the quarter ended is refused, except on dissolution without liquidation.
    - The six months of `OUG 153/2020` are asked for a year that starts in 2025, unless it closes after 2026, the last
      closing year of that ordinance, or the return was filed within the three months that hold without it. -/
def evalArt46s2DeadlinesAndFiling (f : Art46s2DeadlineFacts) : Art46s2DeadlineResult :=
  let (qy, qm, qd) := Core.dayToYmd f.quarterEndDay
  let finish (raw : Day) : Art46s2DeadlineResult :=
    match rollCentralBudget46 raw with
    | some eff => ⟨.deadlineCalculated, some raw, some eff, some true, []⟩
    | none => ⟨.holidayTableOutOfRange, some raw, none, some true, []⟩
  let finishWithReturn (lastFilingDay : Day) : Art46s2DeadlineResult :=
    match f.annualCitReturnDay, rollCentralBudget46 lastFilingDay with
    | some d, some lastEffectiveDay =>
        finish (if d < lastFilingDay && d ≤ lastEffectiveDay then d else lastFilingDay)
    | some d, none => finish (min d lastFilingDay)
    | none, _ => finish lastFilingDay
  let isDissolutionKind : Bool :=
    f.yearEndingKind == some .dissolutionWithLiquidationArt41s16 ||
    f.yearEndingKind == some .dissolutionWithoutLiquidationArt41s17
  let isClosingQuarter : Bool :=
    f.quarterNumber == 4 || (!f.isForeignWithoutPermanentEstablishment && isDissolutionKind)
  let realCalQuarter : Nat := ((qm - 1) / 3) + 1
  let geometryOk : Bool :=
    if !f.isModifiedFiscalYear then
      if !f.isForeignWithoutPermanentEstablishment && isDissolutionKind then
        qy == f.fiscalYearStartYear && (f.quarterNumber == realCalQuarter || f.quarterNumber == 4)
      else
        calendarQuarterEnd46 f.fiscalYearStartYear f.quarterNumber == some f.quarterEndDay
    else
      if !f.isForeignWithoutPermanentEstablishment && isDissolutionKind then
        f.fiscalYearStartYear ≤ qy && qy ≤ f.fiscalYearStartYear + 2
      else
        isMonthEndDay46 f.quarterEndDay && f.fiscalYearStartYear ≤ qy && qy ≤ f.fiscalYearStartYear + 2
  let badFyClose : Bool :=
    match f.fiscalYearCloseDay with
    | none => false
    | some cd =>
        let (cy, _, _) := Core.dayToYmd cd
        !credibleDay46 cd || cd < f.quarterEndDay ||
        (if isClosingQuarter then cd != f.quarterEndDay else false) ||
        (if !f.isModifiedFiscalYear then cy != f.fiscalYearStartYear
         else cy < f.fiscalYearStartYear || f.fiscalYearStartYear + 2 < cy || (!isDissolutionKind && !isMonthEndDay46 cd))
  let badSpecialDeadline : Bool :=
    match f.yearEndingKind, f.specialArt41s16Or17FilingDeadlineDay with
    | _, none => false
    | some .dissolutionWithLiquidationArt41s16, some d =>
        f.isForeignWithoutPermanentEstablishment || !credibleDay46 d || d < f.quarterEndDay
    | some .dissolutionWithoutLiquidationArt41s17, some d =>
        f.isForeignWithoutPermanentEstablishment || !credibleDay46 d ||
        d < ymd f.fiscalYearStartYear 1 1 || f.quarterEndDay < d
    | _, some _ => true
  let badAnnualReturn : Bool :=
    match f.annualCitReturnDay with
    | none => false
    | some d =>
        !credibleDay46 d || d < ymd f.fiscalYearStartYear 1 1 ||
        (d < f.quarterEndDay && f.yearEndingKind != some .dissolutionWithoutLiquidationArt41s17)
  if !credibleYear46 f.fiscalYearStartYear || !credibleDay46 f.quarterEndDay ||
     f.quarterNumber == 0 || 4 < f.quarterNumber || !geometryOk || badFyClose || badSpecialDeadline || badAnnualReturn then
    ⟨.invalidInput, none, none, none, []⟩
  else if f.quarterEndDay < ymd 2025 1 1 ||
          (f.isModifiedFiscalYear && f.fiscalYearStartYear < 2025) || -- statutory-date: OG nr. 3/2025 Art. III(2) (Art. 46^2)
          (!f.isModifiedFiscalYear && art46s2LastCalendarYear < f.fiscalYearStartYear) ||
          (f.isModifiedFiscalYear && art46s2LastModifiedCloseDay < f.quarterEndDay) then
    ⟨.outsideArt46s2Sunset, none, none, none, []⟩
  else if f.isModifiedFiscalYear && !isClosingQuarter && f.fiscalYearCloseDay.isNone then
    -- Non-final modified-FY quarter: require fiscalYearCloseDay so 2029-start/extended FYs closing in 2030+ are excluded!
    ⟨.needsEvidence, none, none, some true, [.inputFact "f_fiscal_year_close_date" []]⟩
  else if f.isModifiedFiscalYear && (match f.fiscalYearCloseDay with | some cd => decide (art46s2LastModifiedCloseDay < cd) | none => false) then
    ⟨.outsideArt46s2Sunset, none, none, none, []⟩
  else if f.isForeignWithoutPermanentEstablishment || !isClosingQuarter then
    finish (dayOf25thAfterMonths46 f.quarterEndDay 1)
  else
    -- Q4 or mid-year dissolution for general/PE taxpayer (Art. 46^2(3)(b)): validate yearEndingKind first!
    match f.yearEndingKind with
    | none => ⟨.needsEvidence, none, none, some true, [.inputFact "f_year_ending_kind" []]⟩
    | some .dissolutionWithLiquidationArt41s16 =>
        match f.specialArt41s16Or17FilingDeadlineDay with
        | some d => finishWithReturn d
        | none => ⟨.specialArt41s16Or17FilingDeadlineRequired, none, none, some true, [.inputFact "f_special_art41s16_or17_filing_deadline_date" []]⟩
    | some .dissolutionWithoutLiquidationArt41s17 =>
        match f.specialArt41s16Or17FilingDeadlineDay with
        | some d => finishWithReturn d
        | none => finishWithReturn f.quarterEndDay
    | some .modifiedFiscalYearReversionToCalendarArt16s5s1a
    | some .modifiedFiscalYearPreMicroFinalYearArt16s5s2 =>
        -- Both Art. 16(5^1)(a) reversion and Art. 16(5^2) pre-micro final modified FY end on 31 December!
        if !f.isModifiedFiscalYear || qm != 12 || qd != 31 then
          ⟨.invalidInput, none, none, none, []⟩
        else
          finishWithReturn (dayOf25thAfterMonths46 f.quarterEndDay 3)
    | some .ordinaryContinuingYear =>
        if f.isModifiedFiscalYear && (qy == f.fiscalYearStartYear || (qm == 12 && qd == 31)) then
          ⟨.invalidInput, none, none, none, []⟩
        else if 2026 ≤ f.fiscalYearStartYear then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 12, Art. 10(2) (Art. 42(1))
          finishWithReturn (dayOf25thAfterMonths46 f.quarterEndDay 6)
        else
          let shortDeadline := dayOf25thAfterMonths46 f.quarterEndDay 3
          let isAnswerIndependent := oug153LastClosingYear46 < qy || f.annualCitReturnDay.any (· ≤ shortDeadline)
          match f.qualifiesOug153ForFiscalYear2025 with
          | some true => finishWithReturn (if oug153LastClosingYear46 < qy then shortDeadline
              else dayOf25thAfterMonths46 f.quarterEndDay 6)
          | some false => finishWithReturn shortDeadline
          | none =>
              if isAnswerIndependent then finishWithReturn shortDeadline
              else ⟨.needsEvidence, none, none, some true, [.inputFact "f_qualifies_oug153_for_fiscal_year2025" []]⟩

/-- `Art. 46^2(3) lit. b)`: the day the annual return was filed, on both sides of its last day.
    - Fiscal year July 2026-June 2027: the last day is 25 December 2027, brought forward to 21 December. A return of 20 or
      21 December sets the day, one of 23 December does not move it.
    - Calendar year 2025: a return filed by 25 March 2026 sets the day without the question about `OUG 153/2020`. A return
      of 26 March, or none, needs the answer.
    - Year from April 2025 to January 2027: the ordinance has ended, so the last day is 25 April 2027 (a Sunday) and
      nothing is asked. -/
theorem art46s2_annual_return_day_within_its_last_day :
    let modified := fun (start : Nat) (close : Day) (filed : Option Day) (qualifies : Option Bool) =>
      evalArt46s2DeadlinesAndFiling
        ⟨false, true, start, none, 4, close, some .ordinaryContinuingYear, qualifies, none, filed⟩
    let calendar2025 := fun (filed : Option Day) (qualifies : Option Bool) => evalArt46s2DeadlinesAndFiling
      ⟨false, false, 2025, none, 4, ymd 2025 12 31, some .ordinaryContinuingYear, qualifies, none, filed⟩
    let due := fun (nominal effective : Day) =>
      Art46s2DeadlineResult.mk .deadlineCalculated (some nominal) (some effective) (some true) []
    let asked : Art46s2DeadlineResult :=
      ⟨.needsEvidence, none, none, some true, [.inputFact "f_qualifies_oug153_for_fiscal_year2025" []]⟩
    [none, some (ymd 2027 12 20), some (ymd 2027 12 21), some (ymd 2027 12 22), some (ymd 2027 12 23),
      some (ymd 2028 1 10)].map (modified 2026 (ymd 2027 6 30) · none) =
      [due (ymd 2027 12 25) (ymd 2027 12 21), due (ymd 2027 12 20) (ymd 2027 12 20), due (ymd 2027 12 21) (ymd 2027 12 21),
        due (ymd 2027 12 25) (ymd 2027 12 21), due (ymd 2027 12 25) (ymd 2027 12 21),
        due (ymd 2027 12 25) (ymd 2027 12 21)] ∧
    [calendar2025 (some (ymd 2026 3 16)) none, calendar2025 (some (ymd 2026 3 25)) none,
      calendar2025 (some (ymd 2026 3 26)) none, calendar2025 none none,
      calendar2025 (some (ymd 2026 3 26)) (some true), calendar2025 (some (ymd 2026 3 26)) (some false)] =
      [due (ymd 2026 3 16) (ymd 2026 3 16), due (ymd 2026 3 25) (ymd 2026 3 25), asked, asked,
        due (ymd 2026 3 26) (ymd 2026 3 26), due (ymd 2026 3 25) (ymd 2026 3 25)] ∧
    [none, some true, some false].map (modified 2025 (ymd 2027 1 31) none) =
      List.replicate 3 (due (ymd 2027 4 25) (ymd 2027 4 26)) := by
  decide +kernel

/-! ## 6. Asset Retention & Clawback (`Art. 46^2(11)`) -/

inductive Art46s2DisposalException where
  | none
  | litA_reorganization
  | litB_liquidationOrBankruptcy
  | litC_destroyedLostDefectiveReplaced (properlyDocumented : Bool)
  | litC_stolenReplaced (judicialAuthorityProof : Bool)
  | litD_statutoryLegalObligation
deriving DecidableEq, Repr

inductive Art46s2RetentionStatus where
  | compliantOrSafeHarborNoClawback
  | breachedRecalculateAndFileRectifyingReturn
  | breachedZeroOriginalQuarterDeltaCheckLaterQuarters
  | outsideScopeNoInRegimeDeduction
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art46s2RetentionFacts where
  originalDeductionYear : Nat
  originalDeductionQuarter : Nat                 -- 1..4
  isModifiedFiscalYear : Option Bool := none     -- required for 2025..2029 to exclude 2024-start mod FYs, calendar 2029, and 2030+ close
  originalDeductionFiscalYearStartYear : Option Nat := none -- required when isModifiedFiscalYear = some true
  originalDeductionFiscalYearCloseDay : Option Day := none  -- required when isModifiedFiscalYear = some true to enforce Art. 46^2(10) <= 2029-12-31
  originalDeductionQuarterEndDay : Option Day := none -- actual quarter-end/deduction day when modified-FY boundaries alone cannot rule out post-close quarter
  economicUsefulLifeMonths : Nat
  heldMonths : Rat
  originalQuarterRawBaseLei : Rat                -- signed VT - Vs - I - A in original quarter
  deductedAssetValueLei : Rat
  exception : Art46s2DisposalException
deriving DecidableEq, Repr

structure Art46s2RetentionResult where
  status : Art46s2RetentionStatus
  requiredRetentionMonths : Option Rat
  recomputedAdditionalIcasLei : Option Rat
  accessoriesDueFromOriginalQuarter : Option Bool
  rectifyingReturnRequired : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Shared standalone temporal-scope gate for `Art. 46^2(10)` & `OG 3/2025 Art. III(2)`:
    - Calendar years `2025..2028` are in scope; calendar `2029` is outside scope.
    - Modified fiscal years starting in `2025..2029` AND closing on or before `2029-12-31` are in scope;
      ALL `2024`-start modified FYs (including extended `2024..2026`) and ALL modified FYs closing in
      `2030+` (including `2029-07-01..2030-06-30`) are strictly outside `Art. 46^2`!
    - Never assumes a `2026` or `2028` event with omitted `isModifiedFiscalYear` is automatically in scope
      (it could belong to a `2024`-start extended FY or a `2028`-start FY closing in `2030`).
    - Returns `(invalidInput, inScopeOpt)` where `inScopeOpt` is `some true`, `some false`, or `none`. -/
private def checkStandaloneTemporalScope46 (eventYear : Nat)
    (isModOpt : Option Bool) (fiscalYearStartOpt : Option Nat) (fiscalYearCloseDayOpt : Option Day) : Bool × Option Bool :=
  let badStart : Bool := match fiscalYearStartOpt with
    | none => false
    | some y => !credibleYear46 y || eventYear < y || y + 2 < eventYear
  let badClose : Bool := match fiscalYearCloseDayOpt with
    | none => false
    | some cd =>
        let (cy, _, _) := Core.dayToYmd cd
        !credibleDay46 cd || cy < eventYear ||
        (match fiscalYearStartOpt with
         | none => false
         | some y => cy < y || y + 2 < cy)
  if badStart || badClose then
    (true, none)
  else if eventYear < 2025 || art46s2LastModifiedCloseYear < eventYear then -- statutory-date: Legea nr. 290/2024 Art. I pct. 5 (Art. 46^2)
    (false, some false)
  else match isModOpt with
    | some false =>
        let badCal : Bool :=
          (match fiscalYearStartOpt with | none => false | some y => y != eventYear) ||
          (match fiscalYearCloseDayOpt with
           | none => false
           | some cd => (Core.dayToYmd cd).1 != eventYear)
        if badCal then (true, none)
        else if eventYear ≤ art46s2LastCalendarYear then (false, some true)
        else (false, some false) -- calendar 2029 is outside Art. 46^2(10)!
    | some true =>
        match fiscalYearStartOpt with
        | none => (false, none)
        | some fyS =>
            if fyS < 2025 then -- statutory-date: OG nr. 3/2025 Art. III(2) (Art. 46^2)
              (false, some false) -- 2024-start modified FY outside Art. 46^2 (OG 3/2025 Art. III(2))!
            else match fiscalYearCloseDayOpt with
            | none => (false, none) -- require fiscalYearCloseDay to enforce Art. 46^2(10) <= 2029-12-31!
            | some cd =>
                if art46s2LastModifiedCloseDay < cd then
                  (false, some false) -- modified FY closing in 2030+ is outside Art. 46^2(10)!
                else
                  (false, some true)
    | none =>
        let outsideByStart : Bool := match fiscalYearStartOpt with | some fyS => decide (fyS < 2025) | none => false -- statutory-date: OG nr. 3/2025 Art. III(2) (Art. 46^2)
        let outsideByClose : Bool := match fiscalYearCloseDayOpt with | some cd => decide (art46s2LastModifiedCloseDay < cd) | none => false
        if outsideByStart || outsideByClose then (false, some false)
        else (false, none)

/-- Mutant-killing universal theorem (`P3-5`): any `2024`-start modified FY is ALWAYS outside
    `checkStandaloneTemporalScope46` for every `eventYear ∈ [2025, 2026]` (regardless of `isModOpt`
    and regardless of whether a valid closing date `closeOpt` is omitted or supplied). -/
theorem art46s2_standalone_gate_2024_start_always_outside (eventYear : Nat)
    (isModOpt : Option Bool) (closeOpt : Option Day)
    (hEv : eventYear = 2025 ∨ eventYear = 2026) (hNotCal : isModOpt ≠ some false)
    (hClose : match closeOpt with
      | none => True
      | some cd => credibleDay46 cd = true ∧
          (eventYear : Int) ≤ (Core.dayToYmd cd).1 ∧
          (Core.dayToYmd cd).1 ≤ 2026) :
    checkStandaloneTemporalScope46 eventYear isModOpt (some 2024) closeOpt = (false, some false) := by
  cases closeOpt with
  | none =>
      rcases hEv with rfl | rfl <;> cases isModOpt with
      | none => decide +kernel
      | some b =>
          cases b
          · contradiction
          · decide +kernel
  | some cd =>
      rcases hClose with ⟨hCred, hGe, hLe⟩
      unfold checkStandaloneTemporalScope46
      rcases hEv with rfl | rfl
      · have hNotLtEv : ¬ (Core.dayToYmd cd).1 < (2025 : Int) := Int.not_lt.mpr hGe
        have hNotLt24 : ¬ (Core.dayToYmd cd).1 < (2024 : Int) :=
          Int.not_lt.mpr (Int.le_trans (by decide) hGe)
        have hCred24 : credibleYear46 2024 = true := by decide
        cases isModOpt with
        | none =>
            simp [hCred, hCred24, hNotLtEv, hNotLt24, hLe]
        | some b =>
            cases b
            · contradiction
            · simp [hCred, hCred24, hNotLtEv, hNotLt24, hLe]
      · have hNotLtEv : ¬ (Core.dayToYmd cd).1 < (2026 : Int) := Int.not_lt.mpr hGe
        have hNotLt24 : ¬ (Core.dayToYmd cd).1 < (2024 : Int) :=
          Int.not_lt.mpr (Int.le_trans (by decide) hGe)
        have hCred24 : credibleYear46 2024 = true := by decide
        cases isModOpt with
        | none =>
            simp [hCred, hCred24, hNotLtEv, hNotLt24, hLe]
        | some b =>
            cases b
            · contradiction
            · simp [hCred, hCred24, hNotLtEv, hNotLt24, hLe]

/-- Mutant-killing universal theorem (`P1-1`): a modified FY that closes on ANY day after `2029-12-31` is outside
    `checkStandaloneTemporalScope46`, for every year it can start in and every event year inside it. -/
theorem art46s2_standalone_gate_mod_closing_after_last_close_day_outside (eventYear startYear : Nat) (closeDay : Day)
    (hStart : credibleYear46 startYear = true) (hClose : credibleDay46 closeDay = true)
    (hEvent : startYear ≤ eventYear) (hEventSpan : eventYear ≤ startYear + 2)
    (hEventClose : (eventYear : Int) ≤ (Core.dayToYmd closeDay).1)
    (hCloseSpan : (Core.dayToYmd closeDay).1 ≤ (startYear : Int) + 2)
    (hAfter : art46s2LastModifiedCloseDay < closeDay) :
    checkStandaloneTemporalScope46 eventYear (some true) (some startYear) (some closeDay) = (false, some false) := by
  have h1 : ¬ eventYear < startYear := by omega
  have h2 : ¬ startYear + 2 < eventYear := by omega
  have h3 : ¬ (Core.dayToYmd closeDay).1 < (eventYear : Int) := by omega
  have h4 : ¬ (Core.dayToYmd closeDay).1 < (startYear : Int) := by omega
  have h5 : ¬ (startYear : Int) + 2 < (Core.dayToYmd closeDay).1 := by omega
  simp [checkStandaloneTemporalScope46, hStart, hClose, h1, h2, h3, h4, h5, hAfter]

/-- `checkStandaloneTemporalScope46` around the end of `Art. 46^2(10)`: a modified FY that starts in `2029` is inside
    when it closes by `2029-12-31` and outside when it closes in January or June `2030`; modified FYs that close in
    `2028` and `2029` are inside; calendar `2028` is inside and calendar `2029` is outside. -/
theorem art46s2_standalone_gate_around_last_close_day :
    checkStandaloneTemporalScope46 2029 (some true) (some 2029) (some (ymd 2030 1 31)) = (false, some false) ∧
    checkStandaloneTemporalScope46 2029 (some true) (some 2029) (some (ymd 2030 6 30)) = (false, some false) ∧
    checkStandaloneTemporalScope46 2029 (some true) (some 2029) none = (false, none) ∧
    checkStandaloneTemporalScope46 2029 (some true) (some 2029) (some (ymd 2029 12 31)) = (false, some true) ∧
    checkStandaloneTemporalScope46 2028 (some true) (some 2028) (some (ymd 2029 6 30)) = (false, some true) ∧
    checkStandaloneTemporalScope46 2027 (some true) (some 2027) (some (ymd 2028 6 30)) = (false, some true) ∧
    checkStandaloneTemporalScope46 2028 (some false) none none = (false, some true) ∧
    checkStandaloneTemporalScope46 2029 (some false) none none = (false, some false) ∧
    checkStandaloneTemporalScope46 2029 none none none = (false, none) ∧
    checkStandaloneTemporalScope46 2030 none none none = (false, some false) := by
  decide +kernel

/-- `Art. 46^2(11)` asset retention & clawback:
    - Enforces `Art. 46^2(10)` & `OG 3/2025 Art. III(2)` temporal scope before concluding: requires
      `isModifiedFiscalYear` (and `originalDeductionFiscalYearStartYear` when modified) for `2025` (to exclude
      `2024`-start modified FYs) and `2029` (to exclude calendar `2029`), while preserving later
      post-sunset clawback of earlier valid deductions.
    - Requires an actual positive in-regime `Art. 46^2` deduction (`deductedAssetValueLei > 0`).
    - Computes exact `min(economicUsefulLifeMonths / 2, 60)` months and checks all `lit. a)–d)` exceptions.
    - On breach with positive original-quarter delta (`0 < addIcas`), requires recalculation, rectifying
      return, and CPF accessories where applicable from the deduction quarter; on zero delta (`NoDelta`),
      defers (`none`) accessories and rectifying return pending later cumulative quarters.
    - The duty of paragraph (11) holds while `Art. 46^2` is in force. For a breach after that, `Art. 45(21^1)` keeps it
      for deductions up to `2026-12-31` / the modified FY that ends in 2027 and says nothing of later deductions. -/
def evalArt46s2RetentionClawback (f : Art46s2RetentionFacts) : Art46s2RetentionResult :=
  let (badScope, inScopeOpt) :=
    checkStandaloneTemporalScope46 f.originalDeductionYear f.isModifiedFiscalYear
      f.originalDeductionFiscalYearStartYear f.originalDeductionFiscalYearCloseDay
  let minQuarterStartMonth : Int := (3 * (f.originalDeductionQuarter - 1) + 1 : Nat)
  let badQuarterInModFy : Bool :=
    match f.isModifiedFiscalYear, f.originalDeductionFiscalYearStartYear, f.originalDeductionFiscalYearCloseDay with
    | some true, some fyS, some cd =>
        let (cy, cm, _) := Core.dayToYmd cd
        let maxFyMonths : Int := (cy - (fyS : Int)) * 12 + (cm : Int)
        decide (maxFyMonths < minQuarterStartMonth)
    | _, _, _ => false
  let badQuarterEndDay : Bool :=
    match f.originalDeductionQuarterEndDay with
    | none => false
    | some qEnd =>
        let (qy, qm, _) := Core.dayToYmd qEnd
        let badYr : Bool := qy != (f.originalDeductionYear : Int)
        let badClose : Bool :=
          match f.originalDeductionFiscalYearCloseDay with
          | none => false
          | some cd => decide (cd < qEnd)
        let badStart : Bool :=
          match f.originalDeductionFiscalYearStartYear with
          | none => false
          | some fyS =>
              let evFyMonth : Int := (qy - (fyS : Int)) * 12 + (qm : Int)
              decide (evFyMonth < minQuarterStartMonth)
        let badCalQ : Bool :=
          f.isModifiedFiscalYear == some false &&
            (qm < 3 * (f.originalDeductionQuarter - 1) + 1 || 3 * f.originalDeductionQuarter < qm)
        !credibleDay46 qEnd || badYr || badClose || badStart || badCalQ
  let needsQuarterEndDay : Bool :=
    match f.isModifiedFiscalYear, f.originalDeductionFiscalYearStartYear, f.originalDeductionFiscalYearCloseDay, f.originalDeductionQuarterEndDay with
    | some true, some fyS, some cd, none =>
        let (cy, cm, _) := Core.dayToYmd cd
        let minCalStartMonth : Nat := 3 * (f.originalDeductionQuarter - 1) + 1
        decide (fyS < cy) && decide (cy == f.originalDeductionYear) && decide (cm < minCalStartMonth)
    | _, _, _, _ => false
  if !credibleYear46 f.originalDeductionYear ||
     f.originalDeductionQuarter == 0 || 4 < f.originalDeductionQuarter ||
     f.economicUsefulLifeMonths == 0 || f.heldMonths < 0 || f.deductedAssetValueLei < 0 ||
     badScope || badQuarterInModFy || badQuarterEndDay then
    ⟨.invalidInput, none, none, none, none, []⟩
  else match inScopeOpt with
    | none =>
        let missingScope : List FactKey :=
          if f.isModifiedFiscalYear.isNone then
            [.inputFact "f_is_modified_fiscal_year" []]
          else if f.originalDeductionFiscalYearStartYear.isNone then
            [.inputFact "f_original_deduction_fiscal_year_start_year" []]
          else
            [.inputFact "f_original_deduction_fiscal_year_close_date" []]
        ⟨.needsEvidence, none, none, none, none, missingScope⟩
    | some false => ⟨.outsideScopeNoInRegimeDeduction, none, some 0, some false, some false, []⟩
    | some true =>
        if needsQuarterEndDay then
          ⟨.needsEvidence, none, none, none, none, [.inputFact "f_original_deduction_quarter_end_date" []]⟩
        else
        let reqM := RatUtil.minRat ((f.economicUsefulLifeMonths : Rat) / 2) 60
        if f.deductedAssetValueLei == 0 then
          ⟨.outsideScopeNoInRegimeDeduction, some reqM, some 0, some false, some false, []⟩
        else
          let safe : Bool :=
            match f.exception with
            | .litA_reorganization | .litB_liquidationOrBankruptcy | .litD_statutoryLegalObligation => true
            | .litC_destroyedLostDefectiveReplaced true | .litC_stolenReplaced true => true
            | _ => false
          if safe || reqM ≤ f.heldMonths then
            ⟨.compliantOrSafeHarborNoClawback, some reqM, some 0, some false, some false, []⟩
          else
            let origTax := (5 / 1000 : Rat) * RatUtil.clampNonneg f.originalQuarterRawBaseLei
            let newTax := (5 / 1000 : Rat) * RatUtil.clampNonneg (f.originalQuarterRawBaseLei + f.deductedAssetValueLei)
            let addIcas := newTax - origTax
            if 0 < addIcas then
              ⟨.breachedRecalculateAndFileRectifyingReturn,
                some reqM, some addIcas, some true, some true, []⟩
            else
              ⟨.breachedZeroOriginalQuarterDeltaCheckLaterQuarters,
                some reqM, some 0, none, none, []⟩

theorem art46s2_11_retention_cap_at_60 (lifeM : Nat) :
    RatUtil.minRat ((lifeM : Rat) / 2) 60 ≤ 60 := by
  unfold RatUtil.minRat
  split
  · assumption
  · exact Rat.le_refl

theorem art46s2_11_eval_caps_required_months_at_60 (lifeM : Nat) (hLife : 120 ≤ lifeM) :
    (evalArt46s2RetentionClawback
      ⟨2025, 2, some false, none, none, none, lifeM, 60, 100000, 200000, .none⟩).requiredRetentionMonths =
      some 60 := by
  unfold evalArt46s2RetentionClawback checkStandaloneTemporalScope46
  have hPos : ¬ lifeM = 0 := by omega
  have hHalf : (60 : Rat) ≤ (lifeM : Rat) / 2 := by
    have h120 : (120 : Rat) ≤ (lifeM : Rat) := by
      have hi : (120 : Int) ≤ (lifeM : Int) := by omega
      exact Rat.intCast_le_intCast.mpr hi
    have hMul := Rat.mul_le_mul_of_nonneg_right h120 (show (0 : Rat) ≤ (2 : Rat)⁻¹ by decide +kernel)
    have h60 : (60 : Rat) = (120 : Rat) * (2 : Rat)⁻¹ := by decide +kernel
    rw [Rat.div_def, h60]
    exact hMul
  have hMin : RatUtil.minRat ((lifeM : Rat) / 2) 60 = 60 := by
    unfold RatUtil.minRat
    split
    · exact Rat.le_antisymm (by assumption) hHalf
    · rfl
  have h60n : ¬ (60 : Rat) < 0 := by decide +kernel
  have h200n : ¬ (200000 : Rat) < 0 := by decide +kernel
  simp [credibleYear46, hPos, hMin, h60n, h200n, art46s2LastModifiedCloseYear, art46s2LastCalendarYear]

/-! ## 7. Non-Resident Representation, 1M EUR Guarantee, `OG 3/2025 Art. II`, `CPF Art. 211(b)` & Customs/Excise Sanctions (`Art. 46^2(13)`, `(14)`, `(16)`, `(17)`, `(19)`, `(20)`, `(21)`, `(22)`) -/

inductive Art46s2GuaranteeInstrument where
  | bankGuaranteeLetterByCreditInstitution
  | treasuryCashDeposit
  | otherNonQualifyingInstrument                 -- e.g. standalone insurance guarantee policy / mortgage / pledge
deriving DecidableEq, Repr

inductive Art46s2BankIssuerOrigin where
  | romania
  | euOutsideRomania
  | nonEu
deriving DecidableEq, Repr

inductive Art46s2ConstitutionRegime where
  | ordinaryRegistrationArt46s2s18               -- 15 free days from registrationDay (Art. 46^2(18))
  | og3ArtII_1_preEntryDirect                    -- OG 3/2025 Art. II(1): 15 free days from 2025-02-03 -> 2025-02-19 (sanction under Art. II(2))
  | og3ArtII_1_preEntryViaRepresentative         -- OG 3/2025 Art. II(1): 15 free days from OPANAF 472/2025 publication 2025-04-07 -> 2025-04-23 (sanction under Art. II(2))
deriving DecidableEq, Repr

inductive Art46s2NonEuConfirmationKind where
  | confirmedByRomanianCreditInstitution
  | confirmedByRomanianInsurerOnly               -- CPF Art. 211(b) names Romanian insurer; disputed match with Art. 46^2(16) bank letter
  | noRomanianConfirmation
deriving DecidableEq, Repr

inductive Art46s2NonResidentScenario where
  | stage1_representationAndPayment
      (establishedInEu : Bool)
      (usesFiscalRepresentative : Bool)
      (repIsRoLegalPersonWithRoFiscalDomicile : Option Bool)
      (repAcceptedByAnaf : Option Bool)
      (operationWithinMandateInRomania : Option Bool)
      (paidViaBankSettlement : Option Bool)
  | stage2_guaranteeConstitutionArt16And17
      (registrationDay : Day)
      (constitutionDay : Option Day)
      (assessmentDay : Day)
      (isModifiedFiscalYear : Option Bool)
      (fiscalYearStartYear : Option Nat)
      (fiscalYearCloseDay : Option Day)
      (constitutionRegime : Option Art46s2ConstitutionRegime)
      (bnrEurRateOnConstitutionDayLei : Option Rat)
      (constitutedGuaranteeLei : Rat)
      (instrument : Art46s2GuaranteeInstrument)
      (filedWithCentralTaxAuthority : Option Bool)
      (bankIssuerOrigin : Art46s2BankIssuerOrigin)
      (euDirective2013_36Notified : Option Bool)
      (nonEuConfirmation : Option Art46s2NonEuConfirmationKind)
  | stage3_executionReplenishmentAndSanctions
      (quarterEndDay : Day)
      (evaluationDay : Day)
      (isModifiedFiscalYear : Option Bool)
      (fiscalYearStartYear : Option Nat)
      (fiscalYearCloseDay : Option Day)
      (declaredUnpaidTaxLei : Rat)
      (paymentDay : Option Day)
      (guaranteeExecutedBeforeEval : Option Bool)
      (initialGuaranteeCompliantOnTime : Option Bool)
      (initialGuaranteeCuredDay : Option Day)
      (bnrEurRateOnOriginalConstitutionDayLei : Rat)
      (guaranteeBalanceBeforeThisQuarterExecutionLei : Option Rat)
      (remainingGuaranteeAfterExecutionLei : Rat)
      (replenishmentDecisionCommDay : Option Day)
      (replenishedToFullAmountDay : Option Day)
deriving DecidableEq, Repr

inductive Art46s2NonResidentStatus where
  | compliantNoSanction
  | representationAndPaymentCompliantGuaranteeNotAssessed
  | representativeMandatoryForNonEu
  | representativeNotEngagedForOperation
  | nonCompliantBankSettlementRequired
  | guaranteeInsufficientOrDefectiveDeadlineOpenNoBanYet
  | guaranteeNonCompliantPastDeadlineCustomsBlocked
  | constitutedLateComplianceRestoredBanLifted
  | disputedNonEuBankLetterInsurerConfirmerCpf211b
  | noCurrentExecutionPriorShortfallReferEarlierHistory
  | executionObligationTriggeredSimultaneousNoticeRequired
  | customsAndExciseBlockedNoticeDutyTriggered
  | customsAndExciseBanLiftedUponCompliance
  | outsideArt46s2TemporalScope
  | holidayTableOutOfRange
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art46s2NonResidentResult where
  status : Art46s2NonResidentStatus
  representativeMandatory : Option Bool
  requiredOrShortfallGuaranteeLei : Option Rat
  applicableDeadlineDay : Option Day
  simultaneousTaxpayerNotificationRequired : Option Bool
  customsAndExciseBlocked : Option Bool
  centralTaxMustNotifyCustomsOfBan : Option Bool               -- Art. 46^2(22) breach-blocking notice duty
  centralTaxMustNotifyCustomsOfInitialConstitution : Option Bool -- Joint Order 689/1750/2025 Annex Art. 2(3) initial constitution list (all who constituted)
  centralTaxMustNotifyCustomsOfBanRelease : Option Bool        -- Joint Order 689/1750/2025 Annex Art. 2(5) (late initial) / Art. 3(2) (late replenishment) release notice
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def evalStage3Quarterly (evalD graceLast : Day) (shortfall : Rat)
    (execTriggered : Bool) (commOpt replOpt : Option Day) (wasInitCured : Bool) : Art46s2NonResidentResult :=
  if !execTriggered then
    if wasInitCured then
      -- Late initial guarantee cured with no replenishment needed: Joint Order Annex Art. 2(3) & Art. 2(5)!
      ⟨.constitutedLateComplianceRestoredBanLifted, none, some 0, some graceLast,
        some false, some false, some false, some true, some true, []⟩
    else
      ⟨.compliantNoSanction, none, some 0, some graceLast,
        some false, some false, some false, some false, some false, []⟩
  else match commOpt with
    | none =>
        ⟨.executionObligationTriggeredSimultaneousNoticeRequired, none, some shortfall,
          some graceLast, some true, some false, some false, some wasInitCured, some wasInitCured, []⟩
    | some commD =>
        match freeDaysRolled46 commD 15 with
        | none => ⟨.holidayTableOutOfRange, none, some shortfall, none, some true, none, none, none, none, []⟩
        | some replDue =>
            let curedByEval : Bool :=
              match replOpt with
              | some rDay => decide (rDay ≤ evalD)
              | none => false
            if curedByEval then
              let lateRepl : Bool :=
                match replOpt with
                | some rDay => decide (replDue < rDay)
                | none => false
              let hadPriorProhibition := wasInitCured || lateRepl
              let st :=
                if lateRepl then Art46s2NonResidentStatus.customsAndExciseBanLiftedUponCompliance
                else if wasInitCured then Art46s2NonResidentStatus.constitutedLateComplianceRestoredBanLifted
                else Art46s2NonResidentStatus.compliantNoSanction
              -- Joint Order 689/1750/2025 Annex Art. 2(3)/(5) (initial) & Art. 3(2) (late replenishment)!
              ⟨st, none, some 0, some replDue, some true, some false, some false, some wasInitCured, some hadPriorProhibition, []⟩
            else if replDue < evalD then
              ⟨.customsAndExciseBlockedNoticeDutyTriggered, none, some shortfall,
                some replDue, some true, some true, some true, some wasInitCured, some false, []⟩
            else
              ⟨.executionObligationTriggeredSimultaneousNoticeRequired, none, some shortfall,
                some replDue, some true, some false, some false, some wasInitCured, some false, []⟩

private theorem evalStage3Quarterly_coupled (evalD graceLast : Day) (shortfall : Rat)
    (execTriggered : Bool) (commOpt replOpt : Option Day) (wasInitCured : Bool) :
    (evalStage3Quarterly evalD graceLast shortfall execTriggered commOpt replOpt wasInitCured).customsAndExciseBlocked =
    (evalStage3Quarterly evalD graceLast shortfall execTriggered commOpt replOpt wasInitCured).centralTaxMustNotifyCustomsOfBan := by
  unfold evalStage3Quarterly
  dsimp only
  repeat (first | rfl | split)

private def evalStage3WithInit (initOk : Option Bool) (initCuredByEval : Bool) (reqLei : Rat)
    (evalD graceLast : Day) (shortfall : Rat) (execTriggered : Bool)
    (commOpt replOpt : Option Day) : Art46s2NonResidentResult :=
  match initOk with
  | none => ⟨.needsEvidence, none, none, none, none, none, none, none, none,
      [.inputFact "c_stage3_execution_replenishment_and_sanctions_initial_guarantee_compliant_on_time" []]⟩
  | some false =>
      if !initCuredByEval then
        ⟨.customsAndExciseBlockedNoticeDutyTriggered, none, some reqLei,
          none, some false, some true, some true, some false, some false, []⟩
      else
        evalStage3Quarterly evalD graceLast shortfall execTriggered commOpt replOpt true
  | some true =>
      evalStage3Quarterly evalD graceLast shortfall execTriggered commOpt replOpt false

private theorem evalStage3WithInit_coupled (initOk : Option Bool) (initCuredByEval : Bool) (reqLei : Rat)
    (evalD graceLast : Day) (shortfall : Rat) (execTriggered : Bool)
    (commOpt replOpt : Option Day) :
    (evalStage3WithInit initOk initCuredByEval reqLei evalD graceLast shortfall execTriggered commOpt replOpt).customsAndExciseBlocked =
    (evalStage3WithInit initOk initCuredByEval reqLei evalD graceLast shortfall execTriggered commOpt replOpt).centralTaxMustNotifyCustomsOfBan := by
  unfold evalStage3WithInit
  cases initOk with
  | none => rfl
  | some b =>
      cases b
      · dsimp only
        split
        · rfl
        · exact evalStage3Quarterly_coupled ..
      · exact evalStage3Quarterly_coupled ..

private def evalStage3NoExec (evalD graceLast : Day) (reqLei shortfall remLei : Rat)
    (execBeforeEvalOpt initOk : Option Bool) (initCuredByEval replenishedByEval : Bool)
    (priorBalOpt : Option Rat) (commOpt replOpt : Option Day) : Art46s2NonResidentResult :=
  if execBeforeEvalOpt == some true || commOpt.isSome || replOpt.isSome then
    ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
  else if decide (remLei < reqLei) then
    -- Balance is below 1M EUR despite NO execution for THIS quarter:
    -- * Omitted or different prior balance -> unexplained balance drop / conflict (invalidInput).
    -- * Unchanged prior shortfall (prior == remaining < 1M EUR) -> NO fresh execution duty or
    --   simultaneous notice for THIS quarter; preserve the actual shortfall independently and refer
    --   earlier-quarter replenishment/sanction history (after checking initial guarantee status).
    match priorBalOpt with
    | none => ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
    | some b =>
        if decide (b != remLei) then
          ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
        else match initOk with
          | none => ⟨.needsEvidence, none, none, none, none, none, none, none, none,
              [.inputFact "c_stage3_execution_replenishment_and_sanctions_initial_guarantee_compliant_on_time" []]⟩
          | some false =>
              if !initCuredByEval then
                ⟨.customsAndExciseBlockedNoticeDutyTriggered, none, some reqLei,
                  none, some false, some true, some true, some false, some false, []⟩
              else
                ⟨.noCurrentExecutionPriorShortfallReferEarlierHistory, none, some shortfall,
                  none, some false, none, none, some true, none, []⟩
          | some true =>
              ⟨.noCurrentExecutionPriorShortfallReferEarlierHistory, none, some shortfall,
                none, some false, none, none, some false, none, []⟩
  else
    match priorBalOpt with
    | some b =>
        if decide (b < reqLei) && !replenishedByEval then
          ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
        else
          evalStage3WithInit initOk initCuredByEval reqLei evalD graceLast shortfall false commOpt replOpt
    | none =>
        evalStage3WithInit initOk initCuredByEval reqLei evalD graceLast shortfall false commOpt replOpt

private theorem evalStage3NoExec_coupled (evalD graceLast : Day) (reqLei shortfall remLei : Rat)
    (execBeforeEvalOpt initOk : Option Bool) (initCuredByEval replenishedByEval : Bool)
    (priorBalOpt : Option Rat) (commOpt replOpt : Option Day) :
    (evalStage3NoExec evalD graceLast reqLei shortfall remLei execBeforeEvalOpt initOk initCuredByEval replenishedByEval priorBalOpt commOpt replOpt).customsAndExciseBlocked =
    (evalStage3NoExec evalD graceLast reqLei shortfall remLei execBeforeEvalOpt initOk initCuredByEval replenishedByEval priorBalOpt commOpt replOpt).centralTaxMustNotifyCustomsOfBan := by
  unfold evalStage3NoExec
  repeat (first | rfl | exact evalStage3WithInit_coupled .. | split)

private def evalStage3HandleExec (evalD graceLast : Day) (reqLei unpaidLei shortfall remLei : Rat)
    (execBeforeEvalOpt initOk : Option Bool) (initCuredByEval : Bool)
    (priorBalOpt : Option Rat) (commOpt replOpt : Option Day) : Art46s2NonResidentResult :=
  if execBeforeEvalOpt == some false then
    -- Tax is still unpaid after grace (execution duty is outstanding), but guarantee has NOT yet been executed:
    -- communication/replenishment for this execution is impossible, and balance cannot have dropped!
    let badNoExecDrop : Bool :=
      match priorBalOpt with
      | some b => decide (b != remLei)
      | none => decide (remLei < reqLei)
    if commOpt.isSome || replOpt.isSome || badNoExecDrop then
      ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
    else
      evalStage3WithInit initOk initCuredByEval reqLei evalD graceLast shortfall true none none
  else
    -- Validate the completed execution draw against the supplied historical pre/post-execution balances
    -- BEFORE applying any cure/replenishment (replenishment is tracked separately via `replOpt`):
    -- when completed execution is asserted (execBeforeEval = true, decision communicated, or restoration
    -- date supplied), post-execution balance must strictly decrease by at most declaredUnpaidTaxLei!
    let completedExecAsserted : Bool :=
      execBeforeEvalOpt == some true || commOpt.isSome || replOpt.isSome
    match priorBalOpt with
    | some b =>
        let badDrop : Bool :=
          if completedExecAsserted then
            decide (b ≤ remLei) || decide (unpaidLei < b - remLei)
          else
            decide (b < remLei) || decide (unpaidLei < b - remLei)
        if badDrop then
          ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
        else
          evalStage3WithInit initOk initCuredByEval reqLei evalD graceLast shortfall true commOpt replOpt
    | none =>
        if completedExecAsserted && shortfall == 0 then
          ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
        else if decide (unpaidLei < reqLei - remLei) then
          -- Balance drop exceeds this single quarter's unpaid tax: ask for balance before this execution
          -- (handles multi-quarter unreplenished executions like 5M -> 4.7M -> 4.2M cleanly!).
          ⟨.needsEvidence, none, none, some graceLast, none, none, none, none, none,
            [.inputFact "c_stage3_execution_replenishment_and_sanctions_guarantee_balance_before_this_quarter_execution_lei" []]⟩
        else
          evalStage3WithInit initOk initCuredByEval reqLei evalD graceLast shortfall true commOpt replOpt

private theorem evalStage3HandleExec_coupled (evalD graceLast : Day) (reqLei unpaidLei shortfall remLei : Rat)
    (execBeforeEvalOpt initOk : Option Bool) (initCuredByEval : Bool)
    (priorBalOpt : Option Rat) (commOpt replOpt : Option Day) :
    (evalStage3HandleExec evalD graceLast reqLei unpaidLei shortfall remLei execBeforeEvalOpt initOk initCuredByEval priorBalOpt commOpt replOpt).customsAndExciseBlocked =
    (evalStage3HandleExec evalD graceLast reqLei unpaidLei shortfall remLei execBeforeEvalOpt initOk initCuredByEval priorBalOpt commOpt replOpt).centralTaxMustNotifyCustomsOfBan := by
  unfold evalStage3HandleExec
  dsimp only
  repeat (first | rfl | exact evalStage3WithInit_coupled .. | split)

private def evalStage3AfterGrace (evalD graceLast : Day) (unpaidLei : Rat) (payOpt : Option Day)
    (execBeforeEvalOpt initOk : Option Bool) (initCuredOpt : Option Day) (bnrOrig : Rat)
    (priorBalOpt : Option Rat) (remLei : Rat)
    (commOpt replOpt : Option Day) : Art46s2NonResidentResult :=
  let reqLei := (1000000 : Rat) * bnrOrig
  let shortfall := RatUtil.clampNonneg (reqLei - remLei)
  let paidTimely : Bool :=
    match payOpt with
    | none => false
    | some p => decide (p ≤ graceLast)
  let paidLateBeforeEval : Bool :=
    match payOpt with
    | none => false
    | some p => decide (graceLast < p && p ≤ evalD)
  let replenishedByEval : Bool :=
    match replOpt with
    | some rDay => decide (rDay ≤ evalD)
    | none => false
  let badPriorBal : Bool :=
    match priorBalOpt with
    | none => false
    | some b => decide (b < 0 || reqLei < b)
  let badComm : Bool :=
    match commOpt with
    | none => replOpt.isSome
    | some commD => !credibleDay46 commD || commD ≤ graceLast || evalD < commD
  let badRepl : Bool :=
    match commOpt, replOpt with
    | some commD, some rDay => !credibleDay46 rDay || rDay < commD
    | _, _ => false
  let initCuredByEval : Bool :=
    match initCuredOpt with
    | some cD => decide (cD ≤ evalD)
    | none => false
  if badComm || badRepl || badPriorBal then
    ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
  else if initOk == some false && !initCuredByEval then
    -- Uncured missing initial guarantee: customs ban applies immediately without asking execution/balance questions!
    if execBeforeEvalOpt == some true || commOpt.isSome || replOpt.isSome then
      ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
    else
      ⟨.customsAndExciseBlockedNoticeDutyTriggered, none, some reqLei,
        none, some false, some true, some true, some false, some false, []⟩
  else if decide (unpaidLei == 0) || decide (evalD ≤ graceLast) || paidTimely then
    evalStage3NoExec evalD graceLast reqLei shortfall remLei execBeforeEvalOpt initOk initCuredByEval replenishedByEval priorBalOpt commOpt replOpt
  else if paidLateBeforeEval then
    match execBeforeEvalOpt with
    | none =>
        ⟨.needsEvidence, none, none, some graceLast, none, none, none, none, none,
          [.inputFact "c_stage3_execution_replenishment_and_sanctions_guarantee_executed_before_eval" []]⟩
    | some false =>
        evalStage3NoExec evalD graceLast reqLei shortfall remLei execBeforeEvalOpt initOk initCuredByEval replenishedByEval priorBalOpt commOpt replOpt
    | some true =>
        evalStage3HandleExec evalD graceLast reqLei unpaidLei shortfall remLei execBeforeEvalOpt initOk initCuredByEval priorBalOpt commOpt replOpt
  else
    evalStage3HandleExec evalD graceLast reqLei unpaidLei shortfall remLei execBeforeEvalOpt initOk initCuredByEval priorBalOpt commOpt replOpt

private theorem evalStage3AfterGrace_coupled (evalD graceLast : Day) (unpaidLei : Rat) (payOpt : Option Day)
    (execBeforeEvalOpt initOk : Option Bool) (initCuredOpt : Option Day) (bnrOrig : Rat)
    (priorBalOpt : Option Rat) (remLei : Rat)
    (commOpt replOpt : Option Day) :
    (evalStage3AfterGrace evalD graceLast unpaidLei payOpt execBeforeEvalOpt initOk initCuredOpt bnrOrig priorBalOpt remLei commOpt replOpt).customsAndExciseBlocked =
    (evalStage3AfterGrace evalD graceLast unpaidLei payOpt execBeforeEvalOpt initOk initCuredOpt bnrOrig priorBalOpt remLei commOpt replOpt).centralTaxMustNotifyCustomsOfBan := by
  unfold evalStage3AfterGrace
  dsimp only
  repeat (first | rfl | exact evalStage3NoExec_coupled .. | exact evalStage3HandleExec_coupled .. | split)

private def evalStage2Defective (deadlineExpired : Bool) (reqLeiOpt : Option Rat) (dueD : Day) : Art46s2NonResidentResult :=
  if deadlineExpired then
    ⟨.guaranteeNonCompliantPastDeadlineCustomsBlocked, none, reqLeiOpt, some dueD,
      none, some true, some true, some false, some false, []⟩
  else
    ⟨.guaranteeInsufficientOrDefectiveDeadlineOpenNoBanYet, none, reqLeiOpt, some dueD,
      none, some false, some false, some false, some false, []⟩

private theorem evalStage2Defective_coupled (deadlineExpired : Bool) (reqLeiOpt : Option Rat) (dueD : Day) :
    (evalStage2Defective deadlineExpired reqLeiOpt dueD).customsAndExciseBlocked =
    (evalStage2Defective deadlineExpired reqLeiOpt dueD).centralTaxMustNotifyCustomsOfBan := by
  unfold evalStage2Defective; split <;> rfl

private def evalStage2ValidFullCover (constD dueD : Day) (reqLei : Rat) : Art46s2NonResidentResult :=
  if constD ≤ dueD then
    -- Timely initial constitution: Joint Order 689/1750/2025 Annex Art. 2(3) constitution notice!
    ⟨.compliantNoSanction, none, some reqLei, some dueD,
      none, some false, some false, some true, some false, []⟩
  else
    -- Late valid full cover (dueD < constD <= assessD): Annex Art. 2(3) constitution list AND Art. 2(5) release notice!
    ⟨.constitutedLateComplianceRestoredBanLifted, none, some reqLei, some dueD,
      none, some false, some false, some true, some true, []⟩

private theorem evalStage2ValidFullCover_coupled (constD dueD : Day) (reqLei : Rat) :
    (evalStage2ValidFullCover constD dueD reqLei).customsAndExciseBlocked =
    (evalStage2ValidFullCover constD dueD reqLei).centralTaxMustNotifyCustomsOfBan := by
  unfold evalStage2ValidFullCover; split <;> rfl

/-- `Art. 46^2(13)`, `(14)`, `(16)`, `(17)`, `(18)`, `(19)`, `(20)`, `(21)`, `(22)`,
    `OG 3/2025 Art. II(1)–(2)`, `CPF Art. 155(2)`, `CPF Art. 211(b)` & `Joint Order 689/1750/2025 Annex Arts. 2(3), 2(5), 3(2)`:
    - `stage1`: checks EU/non-EU representation, ANAF acceptance, mandate scope, and bank settlement;
      never asserts `customsAndExciseBlocked = false` without assessing the guarantee!
    - `stage2`:
      * Enforces OG 3/2025 entry into force (`2025-02-03`): assessments before `2025-02-03` return
        `.outsideArt46s2TemporalScope` (no deadline, no ban), and `ordinaryRegistrationArt46s2s18` rejects
        `regD < 2025-02-03` (pre-entry operators must use `og3ArtII_1_preEntryDirect` or `...ViaRepresentative`).
      * Allows optional `constitutionDay` and `bnrEurRateOnConstitutionDayLei` so a taxpayer with NO guarantee
        can be assessed directly without inventing a date or BNR rate (leaving lei amount open when rate is omitted).
      * Emits BOTH Annex Art. 2(3) initial-constitution notice (`true`) AND Annex Art. 2(5) ban-release notice (`true`)
        for a valid late initial guarantee!
    - `stage3`:
      * Uses explicit `guaranteeExecutedBeforeEval : Option Bool` so declared tax paid after grace but BEFORE
        `evaluationDay` without prior execution returns no current execution duty (`Art. 46^2(19)` "declarat si neachitat")!
      * Rejects impossible remaining guarantee drops exceeding `declaredUnpaidTaxLei` when full guarantee was in place.
      * Distinguishes late initial cure (`constitutedLateComplianceRestoredBanLifted`, Annex Art. 2(3) & 2(5)) from
        late replenishment (`customsAndExciseBanLiftedUponCompliance`, Annex Art. 3(2)). -/
def evalArt46s2NonResidentRepGuaranteeAndSanctions (c : Art46s2NonResidentScenario) :
    Art46s2NonResidentResult :=
  match c with
  | .stage1_representationAndPayment inEu usesRep repElig repAcc inMandate bankPay =>
      let repMand := !inEu
      if repMand && !usesRep then
        ⟨.representativeMandatoryForNonEu, some true, none, none, none, none, none, none, none, []⟩
      else if usesRep then
        match repElig, repAcc, inMandate with
        | some false, _, _ | _, some false, _ | _, _, some false =>
            ⟨.representativeNotEngagedForOperation, some repMand, none, none, none, none, none, none, none, []⟩
        | some true, some true, some true =>
            match bankPay with
            | none => ⟨.needsEvidence, some repMand, none, none, none, none, none, none, none,
                [.inputFact "c_stage1_representation_and_payment_paid_via_bank_settlement" []]⟩
            | some false => ⟨.nonCompliantBankSettlementRequired, some repMand, none, none, none, none, none, none, none, []⟩
            | some true =>
                ⟨.representationAndPaymentCompliantGuaranteeNotAssessed, some repMand, none, none, none, none, none, none, none, []⟩
        | _, _, _ =>
            let missingRep : List FactKey :=
              (if repElig.isNone then [.inputFact "c_stage1_representation_and_payment_rep_is_ro_legal_person_with_ro_fiscal_domicile" []] else []) ++
              (if repAcc.isNone then [.inputFact "c_stage1_representation_and_payment_rep_accepted_by_anaf" []] else []) ++
              (if inMandate.isNone then [.inputFact "c_stage1_representation_and_payment_operation_within_mandate_in_romania" []] else [])
            ⟨.needsEvidence, some repMand, none, none, none, none, none, none, none, missingRep⟩
      else
        match bankPay with
        | none => ⟨.needsEvidence, some false, none, none, none, none, none, none, none,
            [.inputFact "c_stage1_representation_and_payment_paid_via_bank_settlement" []]⟩
        | some false => ⟨.nonCompliantBankSettlementRequired, some false, none, none, none, none, none, none, none, []⟩
        | some true =>
            ⟨.representationAndPaymentCompliantGuaranteeNotAssessed, some false, none, none, none, none, none, none, none, []⟩
  | .stage2_guaranteeConstitutionArt16And17 regD constDOpt assessD isModOpt fyStartOpt fyCloseOpt regOpt bnrRateOpt constLei inst filed origin euNotif nonEuConf =>
      let badConstD : Bool :=
        match constDOpt with
        | none => decide (0 < constLei)
        | some cD => !credibleDay46 cD || cD < regD
      let badBnr : Bool :=
        match bnrRateOpt with
        | none => false
        | some r => decide (r ≤ 0)
      let badRegClose : Bool :=
        match fyCloseOpt with
        | none => false
        | some cd => decide (cd < regD)
      if !credibleDay46 regD || !credibleDay46 assessD ||
         assessD < regD || constLei < 0 || badConstD || badBnr || badRegClose then
        ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
      else if assessD < ymd 2025 2 3 || art46s2LastModifiedCloseDay < regD then
        -- OG 3/2025 Art. 46^2(16)-(22) entered into force on 3 February 2025; fresh 2030+ registrations are post-sunset!
        ⟨.outsideArt46s2TemporalScope, none, none, none, none, none, none, none, none, []⟩
      else
        let (ry, _, _) := Core.dayToYmd regD
        let effectiveEventYear : Nat := if ry < 2025 then 2025 else ry.toNat -- statutory-date: Legea nr. 290/2024 Art. I pct. 5 (Art. 46^2)
        let (badScope, inScopeOpt) := checkStandaloneTemporalScope46 effectiveEventYear isModOpt fyStartOpt fyCloseOpt
        if badScope then
          ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
        else match inScopeOpt with
          | none =>
              let missingScope : List FactKey :=
                if isModOpt.isNone then
                  [.inputFact "c_stage2_guarantee_constitution_art16_and17_is_modified_fiscal_year" []]
                else if fyStartOpt.isNone then
                  [.inputFact "c_stage2_guarantee_constitution_art16_and17_fiscal_year_start_year" []]
                else
                  [.inputFact "c_stage2_guarantee_constitution_art16_and17_fiscal_year_close_date" []]
              ⟨.needsEvidence, none, none, none, none, none, none, none, none, missingScope⟩
          | some false => ⟨.outsideArt46s2TemporalScope, none, none, none, none, none, none, none, none, []⟩
          | some true =>
              -- Always require explicit constitutionRegime (registration after 7 April 2025 does not rule out pre-entry activity!).
              match regOpt with
              | none => ⟨.needsEvidence, none, none, none, none, none, none, none, none,
                  [.inputFact "c_stage2_guarantee_constitution_art16_and17_constitution_regime" []]⟩
              | some regime =>
                  let anchorD : Day := match regime with
                    | .ordinaryRegistrationArt46s2s18 => regD
                    | .og3ArtII_1_preEntryDirect => ymd 2025 2 3
                    | .og3ArtII_1_preEntryViaRepresentative => ymd 2025 4 7
                  -- No ordinary Art. 46^2(18) clock may start before OG 3/2025 entry into force (2025-02-03)!
                  if regime == .ordinaryRegistrationArt46s2s18 && regD < ymd 2025 2 3 then
                    ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
                  else match freeDaysRolled46 anchorD 15 with
                  | none => ⟨.holidayTableOutOfRange, none, none, none, none, none, none, none, none, []⟩
                  | some dueD =>
                      let reqLeiOpt : Option Rat := bnrRateOpt.map (fun r => (1000000 : Rat) * r)
                      let deadlineExpired := decide (dueD < assessD)
                      match constDOpt with
                      | none =>
                          -- No guarantee constituted: decide ban directly without inventing constitutionDay or BNR rate!
                          evalStage2Defective deadlineExpired reqLeiOpt dueD
                      | some constD =>
                          if assessD < constD || constLei == 0 || inst == .otherNonQualifyingInstrument then
                            -- Non-qualifying instrument (e.g. insurance policy) is defective regardless of BNR rate!
                            evalStage2Defective deadlineExpired reqLeiOpt dueD
                          else match bnrRateOpt with
                          | none =>
                              ⟨.needsEvidence, none, none, some dueD, none, none, none, none, none,
                                [.inputFact "c_stage2_guarantee_constitution_art16_and17_bnr_eur_rate_on_constitution_day_lei" []]⟩
                          | some bnrRate =>
                              let reqLei := (1000000 : Rat) * bnrRate
                              if constLei < reqLei then
                                evalStage2Defective deadlineExpired (some reqLei) dueD
                              else match inst with
                                | .otherNonQualifyingInstrument => evalStage2Defective deadlineExpired (some reqLei) dueD
                                | .treasuryCashDeposit => evalStage2ValidFullCover constD dueD reqLei
                                | .bankGuaranteeLetterByCreditInstitution =>
                                    match filed with
                                    | none => ⟨.needsEvidence, none, some reqLei, some dueD, none, none, none, none, none,
                                        [.inputFact "c_stage2_guarantee_constitution_art16_and17_filed_with_central_tax_authority" []]⟩
                                    | some false => evalStage2Defective deadlineExpired (some reqLei) dueD
                                    | some true =>
                                        match origin with
                                        | .romania => evalStage2ValidFullCover constD dueD reqLei
                                        | .euOutsideRomania =>
                                            match euNotif with
                                            | none => ⟨.needsEvidence, none, some reqLei, some dueD, none, none, none, none, none,
                                                [.inputFact "c_stage2_guarantee_constitution_art16_and17_eu_directive2013_36_notified" []]⟩
                                            | some false => evalStage2Defective deadlineExpired (some reqLei) dueD
                                            | some true => evalStage2ValidFullCover constD dueD reqLei
                                        | .nonEu =>
                                            match nonEuConf with
                                            | none => ⟨.needsEvidence, none, some reqLei, some dueD, none, none, none, none, none,
                                                [.inputFact "c_stage2_guarantee_constitution_art16_and17_non_eu_confirmation" []]⟩
                                            | some .noRomanianConfirmation => evalStage2Defective deadlineExpired (some reqLei) dueD
                                            | some .confirmedByRomanianInsurerOnly =>
                                                ⟨.disputedNonEuBankLetterInsurerConfirmerCpf211b, none, some reqLei, some dueD,
                                                  none, none, none, none, none, []⟩
                                            | some .confirmedByRomanianCreditInstitution => evalStage2ValidFullCover constD dueD reqLei
  | .stage3_executionReplenishmentAndSanctions qEnd evalD isModOpt fyStartOpt fyCloseOpt unpaidLei payOpt execBeforeEvalOpt initOk initCuredOpt bnrOrig priorBalOpt remLei commOpt replOpt =>
      let (qy, qm, _) := Core.dayToYmd qEnd
      let badPay : Bool :=
        match payOpt with
        | none => false
        | some p => !credibleDay46 p || p < qEnd || evalD < p
      let badInitCure : Bool :=
        match initCuredOpt with
        | none => false
        | some cD =>
            !credibleDay46 cD || cD < ymd 2025 2 20 || initOk == some true
      let badCalQuarter : Bool :=
        isModOpt == some false && !(qm == 3 || qm == 6 || qm == 9 || qm == 12)
      let badQClose : Bool :=
        match fyCloseOpt with
        | none => false
        | some cd => decide (cd < qEnd)
      let (badScope, inScopeOpt) :=
        checkStandaloneTemporalScope46 (if qy < 0 then 0 else qy.toNat) isModOpt fyStartOpt fyCloseOpt
      if !credibleDay46 qEnd || !credibleDay46 evalD || !isMonthEndDay46 qEnd ||
         evalD < qEnd || unpaidLei < 0 || bnrOrig ≤ 0 || remLei < 0 ||
         badPay || badInitCure || badCalQuarter || badQClose || badScope then
        ⟨.invalidInput, none, none, none, none, none, none, none, none, []⟩
      else if qEnd < ymd 2025 1 1 || evalD < ymd 2025 2 3 || art46s2LastModifiedCloseDay < qEnd then
        ⟨.outsideArt46s2TemporalScope, none, none, none, none, none, none, none, none, []⟩
      else match inScopeOpt with
        | none =>
            let missingScope : List FactKey :=
              if isModOpt.isNone then
                [.inputFact "c_stage3_execution_replenishment_and_sanctions_is_modified_fiscal_year" []]
              else if fyStartOpt.isNone then
                [.inputFact "c_stage3_execution_replenishment_and_sanctions_fiscal_year_start_year" []]
              else
                [.inputFact "c_stage3_execution_replenishment_and_sanctions_fiscal_year_close_date" []]
            ⟨.needsEvidence, none, none, none, none, none, none, none, none, missingScope⟩
        | some false => ⟨.outsideArt46s2TemporalScope, none, none, none, none, none, none, none, none, []⟩
        | some true =>
            match rollCentralBudget46 (dayOf25thAfterMonths46 qEnd 1) with
            | none => ⟨.holidayTableOutOfRange, none, none, none, none, none, none, none, none, []⟩
            | some effDue =>
                match freeDaysRolled46 effDue 30 with
                | none => ⟨.holidayTableOutOfRange, none, none, none, none, none, none, none, none, []⟩
                | some graceLast =>
                    evalStage3AfterGrace evalD graceLast unpaidLei payOpt execBeforeEvalOpt
                      initOk initCuredOpt bnrOrig priorBalOpt remLei commOpt replOpt

/-- Exact breach-notice invariant (`Art. 46^2(21)–(22)`): the central tax authority's duty to notify
    territorial customs of an active blocking sanction (`centralTaxMustNotifyCustomsOfBan`) holds
    iff `customsAndExciseBlocked` holds, independently of Joint Order 689/1750/2025 Annex Arts. 2–3 notices! -/
theorem art46s2_21_and_22_ban_and_breach_notice_coupled (c : Art46s2NonResidentScenario) :
    (evalArt46s2NonResidentRepGuaranteeAndSanctions c).customsAndExciseBlocked =
    (evalArt46s2NonResidentRepGuaranteeAndSanctions c).centralTaxMustNotifyCustomsOfBan := by
  cases c with
  | stage1_representationAndPayment inEu usesRep repElig repAcc inMandate bankPay =>
      unfold evalArt46s2NonResidentRepGuaranteeAndSanctions
      dsimp only
      repeat (first | rfl | split)
  | stage2_guaranteeConstitutionArt16And17 regD constDOpt assessD isModOpt fyStartOpt fyCloseOpt regOpt bnrRateOpt constLei inst filed origin euNotif nonEuConf =>
      unfold evalArt46s2NonResidentRepGuaranteeAndSanctions
      dsimp only
      repeat (first | rfl | exact evalStage2Defective_coupled .. | exact evalStage2ValidFullCover_coupled .. | split)
  | stage3_executionReplenishmentAndSanctions qEnd evalD isModOpt fyStartOpt fyCloseOpt unpaidLei payOpt execBeforeEvalOpt initOk initCuredOpt bnrOrig priorBalOpt remLei commOpt replOpt =>
      unfold evalArt46s2NonResidentRepGuaranteeAndSanctions
      dsimp only
      repeat (first | rfl | exact evalStage3AfterGrace_coupled .. | split)

/-- Mutant-killing universal theorem: `OG 3/2025 Art. II(1)` direct pre-entry clock ALWAYS gives `2025-02-19`! -/
theorem art46s2_og3_artII_1_direct_clock_feb_19 (assessD : Day)
    (hAss1 : ymd 2025 2 3 ≤ assessD) (hAss2 : assessD ≤ ymd 2100 12 31) :
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage2_guaranteeConstitutionArt16And17 (ymd 2025 1 6) none assessD (some false) none none
        (some .og3ArtII_1_preEntryDirect) none 0 .treasuryCashDeposit none .romania none none)).applicableDeadlineDay =
      some (ymd 2025 2 19) := by
  unfold evalArt46s2NonResidentRepGuaranteeAndSanctions checkStandaloneTemporalScope46 evalStage2Defective
  have hCred : credibleDay46 assessD = true := by
    unfold credibleDay46
    have h1 : ymd 1990 1 1 ≤ ymd 2025 2 3 := by decide
    have h2 : ymd 1990 1 1 ≤ assessD := Int.le_trans h1 hAss1
    simp [h2, hAss2]
  have hNotBeforeReg : ¬ assessD < ymd 2025 1 6 := by
    have h1 : ymd 2025 1 6 ≤ ymd 2025 2 3 := by decide
    exact Int.not_lt.mpr (Int.le_trans h1 hAss1)
  have hNotBeforeFeb3 : ¬ assessD < ymd 2025 2 3 := Int.not_lt.mpr hAss1
  have hDue : freeDaysRolled46 (ymd 2025 2 3) 15 = some (ymd 2025 2 19) := by decide +kernel
  have hRegCred : credibleDay46 (ymd 2025 1 6) = true := by decide
  have hNotAfterWindow : ¬ art46s2LastModifiedCloseDay < ymd 2025 1 6 := by decide
  have hY : (Core.dayToYmd (ymd 2025 1 6)).1 = 2025 := by decide
  simp [hCred, hNotBeforeReg, hNotBeforeFeb3, hDue, hRegCred, hNotAfterWindow, hY,
        art46s2LastModifiedCloseYear, art46s2LastCalendarYear]
  split <;> rfl

/-- Mutant-killing universal theorem: late full cover in Stage 2 sets BOTH Annex Art. 2(3) initial notice
    AND Annex Art. 2(5) ban-release notice! -/
theorem art46s2_stage2_late_full_cover_both_annex_art2_notices (constD assessD : Day)
    (hLate : ymd 2026 3 18 < constD) (hLe : constD ≤ assessD) (hCredA : assessD ≤ ymd 2100 12 31) :
    let r := evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage2_guaranteeConstitutionArt16And17 (ymd 2026 3 2) (some constD) assessD (some false) none none
        (some .ordinaryRegistrationArt46s2s18) (some 5) 5000000 .treasuryCashDeposit none .romania none none)
    r.status = .constitutedLateComplianceRestoredBanLifted ∧
    r.centralTaxMustNotifyCustomsOfInitialConstitution = some true ∧
    r.centralTaxMustNotifyCustomsOfBanRelease = some true := by
  unfold evalArt46s2NonResidentRepGuaranteeAndSanctions checkStandaloneTemporalScope46 evalStage2ValidFullCover
  have h1 : ymd 1990 1 1 ≤ ymd 2026 3 18 := by decide
  have h2 : ymd 2026 3 2 ≤ ymd 2026 3 18 := by decide
  have h3 : ymd 2025 2 3 ≤ ymd 2026 3 18 := by decide
  have hLateLe : ymd 2026 3 18 ≤ constD := Int.le_of_lt hLate
  have hCredC : credibleDay46 constD = true := by
    unfold credibleDay46
    simp [Int.le_trans h1 hLateLe, Int.le_trans hLe hCredA]
  have hCredAss : credibleDay46 assessD = true := by
    unfold credibleDay46
    simp [Int.le_trans (Int.le_trans h1 hLateLe) hLe, hCredA]
  have hDue : freeDaysRolled46 (ymd 2026 3 2) 15 = some (ymd 2026 3 18) := by decide +kernel
  have hRegCred : credibleDay46 (ymd 2026 3 2) = true := by decide
  have hY : (Core.dayToYmd (ymd 2026 3 2)).1 = 2026 := by decide
  have hNotLe : ¬ constD ≤ ymd 2026 3 18 := Int.not_le.mpr hLate
  have hNotLtA : ¬ assessD < constD := Int.not_lt.mpr hLe
  have hNotLtR1 : ¬ constD < ymd 2026 3 2 := Int.not_lt.mpr (Int.le_trans h2 hLateLe)
  have hNotLtR2 : ¬ assessD < ymd 2026 3 2 := Int.not_lt.mpr (Int.le_trans (Int.le_trans h2 hLateLe) hLe)
  have hNotLtFeb3 : ¬ assessD < ymd 2025 2 3 := Int.not_lt.mpr (Int.le_trans (Int.le_trans h3 hLateLe) hLe)
  have hNotAfterWindow : ¬ art46s2LastModifiedCloseDay < ymd 2026 3 2 := by decide
  have hNotRegFeb3 : ¬ ymd 2026 3 2 < ymd 2025 2 3 := by decide
  have hNotNeg5M : ¬ (5000000 : Rat) < 0 := by decide +kernel
  have hNotLe5 : ¬ (5 : Rat) ≤ 0 := by decide +kernel
  have hNotZero5M : ¬ (5000000 : Rat) = 0 := by decide +kernel
  have hNotShort : ¬ (5000000 : Rat) < (1000000 : Rat) * 5 := by decide +kernel
  simp [hCredC, hCredAss, hDue, hRegCred, hY, hNotLe, hNotLtA, hNotLtR1, hNotLtR2,
        hNotLtFeb3, hNotAfterWindow, hNotRegFeb3, hNotNeg5M, hNotLe5, hNotZero5M, hNotShort,
        art46s2LastModifiedCloseYear, art46s2LastCalendarYear]

/-- Mutant-killing concrete theorem: 30-day grace boundary on Q4 2025 (`2026-02-26` compliant with intact 5M vs `2026-02-27` execution). -/
theorem art46s2_19_grace_30_free_days_exact_boundary :
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 2 26) (some false) none none
        500000 none none (some true) none 5 none 5000000 none none)).status = .compliantNoSanction ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 2 27) (some false) none none
        500000 none none (some true) none 5 none 4500000 none none)).status =
      .executionObligationTriggeredSimultaneousNoticeRequired := by
  decide +kernel

/-! ## 8. Kernel-Verified Boundary & Worked-Example Suite (All Opus P1, P2 & P3 Items Closed!) -/

theorem art46s2_worked_examples :
    -- P1-1 (f4440395): Modified FY 2029-07-01..2030-06-30 is OUTSIDE Art. 46^2(10) on Stage 2, Stage 3, Retention, Deadlines;
    --                  omitting fiscalYearCloseDay asks needsEvidence; closing 2029-12-31 is IN SCOPE!
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage2_guaranteeConstitutionArt16And17 (ymd 2029 7 2) none (ymd 2029 7 25)
        (some true) (some 2029) (some (ymd 2030 6 30)) (some .ordinaryRegistrationArt46s2s18) none 0
        .treasuryCashDeposit none .romania none none)).status = .outsideArt46s2TemporalScope ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage2_guaranteeConstitutionArt16And17 (ymd 2029 7 2) none (ymd 2029 7 25)
        (some true) (some 2029) none (some .ordinaryRegistrationArt46s2s18) none 0
        .treasuryCashDeposit none .romania none none)).status = .needsEvidence ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2029 9 30) (ymd 2029 12 10)
        (some true) (some 2029) (some (ymd 2030 6 30)) 500000 none none (some true) none 5 none 4500000 none none)).status =
      .outsideArt46s2TemporalScope ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2029 9 30) (ymd 2029 12 10)
        (some true) (some 2029) (some (ymd 2029 12 31)) 500000 none none (some true) none 5 none 4500000 none none)).status =
      .executionObligationTriggeredSimultaneousNoticeRequired ∧
    (evalArt46s2RetentionClawback ⟨2029, 3, some true, some 2029, some (ymd 2030 6 30), none, 61, 30, 100000, 200000, .none⟩).status =
      .outsideScopeNoInRegimeDeduction ∧
    (evalArt46s2RetentionClawback ⟨2029, 3, some true, some 2029, some (ymd 2029 12 31), none, 61, 30, 100000, 200000, .none⟩).status =
      .breachedRecalculateAndFileRectifyingReturn ∧
    (evalArt46s2DeadlinesAndFiling ⟨false, true, 2029, some (ymd 2030 6 30), 1, ymd 2029 9 30, none, none, none, none⟩).status =
      .outsideArt46s2Sunset ∧
    (evalArt46s2DeadlinesAndFiling ⟨false, true, 2029, none, 1, ymd 2029 9 30, none, none, none, none⟩).status =
      .needsEvidence ∧
    (evalArt46s2DeadlinesAndFiling ⟨false, true, 2029, some (ymd 2029 12 31), 1, ymd 2029 9 30, none, none, none, none⟩).status =
      .deadlineCalculated ∧
    -- P2-3 (f4440395): Quarter-end cessation 2026-06-30 consistent across both inputs; Q4 prior-year -> Q1 supported!
    (evalArt46s2ScopeAndTemporalRegime
      ⟨.romanianLegalPerson, some false, none, none, [], some .ceasedInPriorOrEarlierQuarter, some (ymd 2026 6 30),
        some false, some false, false, ymd 2026 1 1, ymd 2026 12 31, ymd 2026 9 30, none⟩) =
      ⟨.outsideScopeNoTerritorialNexusOrActivity, some false, some false, some false, []⟩ ∧
    (evalArt46s2AncillaryExemptionAndEntry ⟨610, [], false, some .ceasedInPriorOrEarlierQuarter, some 4, 1, none, none⟩) =
      ⟨.outsideScopeNoQualifyingActivity, some false, none, none, none, none, none, []⟩ ∧
    (evalArt46s2AncillaryExemptionAndEntry ⟨610, [], false, none, some 4, 1, none, none⟩).status = .needsEvidence ∧
    -- P2-4 (f4440395): Extended 2024-start mod FY (2024-10-01..2026-08-31) never enters Art. 46^2;
    --                  Retention 2026 with fiscalYearStart=2024 is outside even when isMod=none!
    (evalArt46s2ScopeAndTemporalRegime
      ⟨.romanianLegalPerson, some false, none, none, [610], none, none,
        some false, some false, true, ymd 2024 10 1, ymd 2026 8 31, ymd 2025 12 31, none⟩).status = .needsEvidence ∧
    (evalArt46s2ScopeAndTemporalRegime
      ⟨.romanianLegalPerson, some false, none, none, [610], none, none,
        some false, some false, true, ymd 2024 10 1, ymd 2026 8 31, ymd 2025 12 31, some false⟩).status =
      .outsideTemporalSunsetArt46s2Para10 ∧
    (evalArt46s2RetentionClawback ⟨2026, 2, none, some 2024, none, none, 61, 30, 100000, 200000, .none⟩).status =
      .outsideScopeNoInRegimeDeduction ∧
    -- P2-5 (f4440395): Mid-year dissolution 2026-08-15 works with real quarterNumber = 3 (and 4)!
    (evalArt46s2DeadlinesAndFiling ⟨false, false, 2026, none, 3, ymd 2026 8 15, some .dissolutionWithoutLiquidationArt41s17, none, none, none⟩) =
      ⟨.deadlineCalculated, some (ymd 2026 8 15), some (ymd 2026 8 17), some true, []⟩ ∧
    (evalArt46s2DeadlinesAndFiling ⟨false, false, 2026, none, 4, ymd 2026 8 15, some .dissolutionWithoutLiquidationArt41s17, none, none, none⟩) =
      ⟨.deadlineCalculated, some (ymd 2026 8 15), some (ymd 2026 8 17), some true, []⟩ ∧
    -- P2-6 (f4440395): Two executed quarters (5M -> 4.7M -> 4.2M with 500k unpaid) asks prior balance when omitted,
    --                  and certifies execution duty with 800k shortfall when priorBal=4.7M; rejects 5M -> 0 with 100k unpaid!
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        500000 none (some true) (some true) none 5 none 4200000 none none)).status = .needsEvidence ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        500000 none (some true) (some true) none 5 (some 4700000) 4200000 none none)) =
      ⟨.executionObligationTriggeredSimultaneousNoticeRequired, none, some 800000, some (ymd 2026 2 26),
        some true, some false, some false, some false, some false, []⟩ ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        100000 none none (some true) none 5 (some 5000000) 0 none none)).status = .invalidInput ∧
    -- P3-1 (f4440395): Partial last quarter 2026-08-15 starts 2026-07-01, so stop on 2026-06-10 -> Q3 NOT due!
    (evalArt46s2ScopeAndTemporalRegime
      ⟨.romanianLegalPerson, some false, none, none, [], none, some (ymd 2026 6 10),
        some false, some false, false, ymd 2026 1 1, ymd 2026 8 15, ymd 2026 8 15, none⟩) =
      ⟨.outsideScopeNoTerritorialNexusOrActivity, some false, some false, some false, []⟩ ∧
    -- P3-2 & P3-3 (f4440395): No execution with unexplained 4.5M/5M balance -> invalidInput;
    --                         execBeforeEval=true with intact 5M balance & tax paid -> invalidInput!
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        500000 (some (ymd 2026 2 28)) (some false) (some true) none 5 none 4500000 none none)).status = .invalidInput ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        500000 (some (ymd 2026 2 28)) (some true) (some true) none 5 none 5000000 none none)).status = .invalidInput ∧
    -- P3-4 (f4440395): Non-qualifying insurance policy does NOT ask BNR rate; uncured initial guarantee does NOT ask execBeforeEval!
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage2_guaranteeConstitutionArt16And17 (ymd 2026 3 2) (some (ymd 2026 3 10)) (ymd 2026 3 19)
        (some false) none none (some .ordinaryRegistrationArt46s2s18) none 5000000
        .otherNonQualifyingInstrument none .romania none none)).status =
      .guaranteeNonCompliantPastDeadlineCustomsBlocked ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        500000 (some (ymd 2026 2 28)) none (some false) none 5 none 0 none none)).status =
      .customsAndExciseBlockedNoticeDutyTriggered ∧
    -- Astra-3 Finding 1 (b3e664d2): Unchanged prior shortfall (4.5M -> 4.5M) with timely payment, zero tax, or
    -- before grace NEVER certifies fresh execution or simultaneous notice; preserves 500k shortfall & refers history!
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        500000 (some (ymd 2026 2 20)) (some false) (some true) none 5 (some 4500000) 4500000 none none)) =
      ⟨.noCurrentExecutionPriorShortfallReferEarlierHistory, none, some 500000, none, some false, none, none, some false, none, []⟩ ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        0 none (some false) (some true) none 5 (some 4500000) 4500000 none none)) =
      ⟨.noCurrentExecutionPriorShortfallReferEarlierHistory, none, some 500000, none, some false, none, none, some false, none, []⟩ ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 2 25) (some false) none none
        500000 none (some false) (some true) none 5 (some 4500000) 4500000 none none)) =
      ⟨.noCurrentExecutionPriorShortfallReferEarlierHistory, none, some 500000, none, some false, none, none, some false, none, []⟩ ∧
    -- Astra-3 Finding 2 (b3e664d2): Future restoration (Apr 15) on intact 5M balance rejected on Mar 10 & Mar 19;
    -- bal-5-0 (exec=true, 4.5M -> 4.5M) & bal-3-1 (exec=false, 5M -> 4.5M) rejected as invalidInput!
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        500000 (some (ymd 2026 2 28)) (some true) (some true) none 5 none 5000000
        (some (ymd 2026 3 2)) (some (ymd 2026 4 15)))).status = .invalidInput ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 19) (some false) none none
        500000 (some (ymd 2026 2 28)) (some true) (some true) none 5 none 5000000
        (some (ymd 2026 3 2)) (some (ymd 2026 4 15)))).status = .invalidInput ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        500000 none (some true) (some true) none 5 (some 4500000) 4500000 none none)).status = .invalidInput ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        500000 none (some false) (some true) none 5 (some 5000000) 4500000 none none)).status = .invalidInput ∧
    -- Astra-3 Finding 3 (b3e664d2): Retention rejects Q3/Q4 after Jan 31, 2027 close (ret-2027-01-31-3/4),
    -- accepts Q1 within Jan 2027, and asks originalDeductionQuarterEndDay for ambiguous 2026..2027-06-30 Q3!
    (evalArt46s2RetentionClawback
      ⟨2027, 3, some true, some 2027, some (ymd 2027 1 31), none, 61, 30, 100000, 200000, .none⟩).status =
      .invalidInput ∧
    (evalArt46s2RetentionClawback
      ⟨2027, 4, some true, some 2027, some (ymd 2027 1 31), none, 61, 30, 100000, 200000, .none⟩).status =
      .invalidInput ∧
    (evalArt46s2RetentionClawback
      ⟨2027, 1, some true, some 2027, some (ymd 2027 1 31), none, 61, 30, 100000, 200000, .none⟩).status =
      .breachedRecalculateAndFileRectifyingReturn ∧
    (evalArt46s2RetentionClawback
      ⟨2027, 3, some true, some 2026, some (ymd 2027 6 30), none, 61, 30, 100000, 200000, .none⟩).status =
      .needsEvidence ∧
    (evalArt46s2RetentionClawback
      ⟨2027, 3, some true, some 2026, some (ymd 2027 6 30), some (ymd 2027 3 31), 61, 30, 100000, 200000, .none⟩).status =
      .breachedRecalculateAndFileRectifyingReturn ∧
    (evalArt46s2RetentionClawback
      ⟨2027, 3, some true, some 2026, some (ymd 2027 6 30), some (ymd 2027 9 30), 61, 30, 100000, 200000, .none⟩).status =
      .invalidInput ∧
    -- Astra-1 Finding 1 (6848fbd4): Restoration by assessment MUST NOT bypass draw validation!
    -- OverEarly (4,700,000.01 -> 4,200,000, repl Mar 16), OverOn (Mar 18), HugeLate (5M -> 0, Mar 19),
    -- ZeroEarly (0 -> 0, Mar 16), IncreaseEarly (4.2M -> 4.5M, Mar 16) ALL reject as invalidInput,
    -- while valid 4.7M -> 4.2M controls on Mar 18 / 19 / 20 give timely / release / continuing ban!
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 19) (some false) none none
        500000 none (some true) (some true) none 5 (some (470000001 / 100)) 4200000
        (some (ymd 2026 3 2)) (some (ymd 2026 3 16)))).status = .invalidInput ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 19) (some false) none none
        500000 none (some true) (some true) none 5 (some (470000001 / 100)) 4200000
        (some (ymd 2026 3 2)) (some (ymd 2026 3 18)))).status = .invalidInput ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 19) (some false) none none
        500000 none (some true) (some true) none 5 (some 5000000) 0
        (some (ymd 2026 3 2)) (some (ymd 2026 3 19)))).status = .invalidInput ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 19) (some false) none none
        500000 none (some true) (some true) none 5 (some 0) 0
        (some (ymd 2026 3 2)) (some (ymd 2026 3 16)))).status = .invalidInput ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 19) (some false) none none
        500000 none (some true) (some true) none 5 (some 4200000) 4500000
        (some (ymd 2026 3 2)) (some (ymd 2026 3 16)))).status = .invalidInput ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 19) (some false) none none
        500000 none (some true) (some true) none 5 (some 4700000) 4200000
        (some (ymd 2026 3 2)) (some (ymd 2026 3 18)))).status = .compliantNoSanction ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 19) (some false) none none
        500000 none (some true) (some true) none 5 (some 4700000) 4200000
        (some (ymd 2026 3 2)) (some (ymd 2026 3 19)))).status = .customsAndExciseBanLiftedUponCompliance ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 19) (some false) none none
        500000 none (some true) (some true) none 5 (some 4700000) 4200000
        (some (ymd 2026 3 2)) (some (ymd 2026 3 20)))).status = .customsAndExciseBlockedNoticeDutyTriggered ∧
    -- Astra-1 Finding 2 (6848fbd4): Reject modified-FY deduction dates before earliest possible quarter!
    (evalArt46s2RetentionClawback
      ⟨2026, 3, some true, some 2026, some (ymd 2027 6 30), some (ymd 2026 3 31), 61, 30, 100000, 200000, .none⟩).status =
      .invalidInput ∧
    (evalArt46s2RetentionClawback
      ⟨2027, 4, some true, some 2027, some (ymd 2027 12 31), some (ymd 2027 1 31), 61, 30, 100000, 200000, .none⟩).status =
      .invalidInput := by
  decide +kernel

/-- `Art. 46^2(10)` in the scope, deadline, retention and guarantee rules, on both sides of its end
    (`OUG nr. 54/2026 Art. 10(1) pct. 2`): the calendar years 2027 and 2028 and the modified years that close in 2028
    and 2029 are taxed; the calendar year 2029 and a modified year that closes in 2030 are not. The fourth quarter of 2028
    is due when the annual profit tax return is filed and no later than 25 June 2029. -/
theorem art46s2_10_last_taxed_years :
    let scope := fun (mod : Bool) (start close : Day) => (evalArt46s2ScopeAndTemporalRegime
      ⟨.romanianLegalPerson, some false, none, none, [610], none, none, some false, some false,
        mod, start, close, close, none⟩).status
    let retention := fun (year : Nat) => (evalArt46s2RetentionClawback
      ⟨year, 1, some false, none, none, none, 61, 30, 100000, 200000, .none⟩).recomputedAdditionalIcasLei
    let registration := fun (day assessed : Day) => (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage2_guaranteeConstitutionArt16And17 day none assessed (some false) none none
        (some .ordinaryRegistrationArt46s2s18) none 0 .treasuryCashDeposit none .romania none none)).status
    let fourthQuarter := fun (returnFiled : Day) => evalArt46s2DeadlinesAndFiling
      ⟨false, false, 2028, none, 4, ymd 2028 12 31, some .ordinaryContinuingYear, none, none, some returnFiled⟩
    let execution := fun (quarterEnd evaluated : Day) => (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions quarterEnd evaluated (some false) none none
        500000 none none (some true) none 5 none 4500000 none none)).status
    scope false (ymd 2026 1 1) (ymd 2026 12 31) = .preliminarySubjectToArt46s2General ∧
    scope false (ymd 2027 1 1) (ymd 2027 12 31) = .preliminarySubjectToArt46s2General ∧
    scope false (ymd 2028 1 1) (ymd 2028 12 31) = .preliminarySubjectToArt46s2General ∧
    scope false (ymd 2029 1 1) (ymd 2029 12 31) = .outsideTemporalSunsetArt46s2Para10 ∧
    scope true (ymd 2027 7 1) (ymd 2028 6 30) = .preliminarySubjectToArt46s2General ∧
    scope true (ymd 2028 7 1) (ymd 2029 6 30) = .preliminarySubjectToArt46s2General ∧
    scope true (ymd 2029 7 1) (ymd 2030 6 30) = .outsideTemporalSunsetArt46s2Para10 ∧
    evalArt46s2DeadlinesAndFiling ⟨false, false, 2027, none, 1, ymd 2027 3 31, none, none, none, none⟩ =
      ⟨.deadlineCalculated, some (ymd 2027 4 25), some (ymd 2027 4 26), some true, []⟩ ∧
    evalArt46s2DeadlinesAndFiling
      ⟨false, false, 2028, none, 4, ymd 2028 12 31, some .ordinaryContinuingYear, none, none, none⟩ =
      ⟨.deadlineCalculated, some (ymd 2029 6 25), some (ymd 2029 6 25), some true, []⟩ ∧
    fourthQuarter (ymd 2029 3 15) = ⟨.deadlineCalculated, some (ymd 2029 3 15), some (ymd 2029 3 15), some true, []⟩ ∧
    fourthQuarter (ymd 2029 9 30) = ⟨.deadlineCalculated, some (ymd 2029 6 25), some (ymd 2029 6 25), some true, []⟩ ∧
    (fourthQuarter (ymd 2028 12 30)).status = .invalidInput ∧
    (evalArt46s2DeadlinesAndFiling ⟨false, false, 2029, none, 1, ymd 2029 3 31, none, none, none, none⟩).status =
      .outsideArt46s2Sunset ∧
    retention 2027 = some 1000 ∧ retention 2028 = some 1000 ∧ retention 2029 = some 0 ∧
    registration (ymd 2028 10 2) (ymd 2028 11 6) = .guaranteeNonCompliantPastDeadlineCustomsBlocked ∧
    registration (ymd 2029 1 8) (ymd 2029 2 12) = .outsideArt46s2TemporalScope ∧
    execution (ymd 2028 9 30) (ymd 2028 12 11) = .executionObligationTriggeredSimultaneousNoticeRequired ∧
    execution (ymd 2029 3 31) (ymd 2029 6 11) = .outsideArt46s2TemporalScope := by
  decide +kernel

theorem art46s2_missing_facts_examples :
    (evalArt46s2ScopeAndTemporalRegime
      ⟨.romanianLegalPerson, some false, none, none, [610], none, none,
        some false, some false, true, ymd 2024 10 1, ymd 2026 8 31, ymd 2025 12 31, none⟩).missingFacts =
      [.inputFact "f_was_subject_to_art18s3_at2024_dec31" []] ∧
    (evalArt46s2AncillaryExemptionAndEntry ⟨610, [], false, none, some 4, 1, none, none⟩).missingFacts =
      [.inputFact "f_prior_quarter_status" []] ∧
    (evalArt46s2BaseIndicatorsAndAnreCarveOut
      ⟨.unregulated, 100000, 0, 0, 0, 0, 0, 0, 0, 1000, 0, 0, 0, 0, 0, none, none, none, 0⟩).missingFacts =
      [.inputFact "f_omf_order_asset_eligibility_verified" []] ∧
    (evalArt46s2DeadlinesAndFiling
      ⟨false, false, 2026, none, 4, ymd 2026 8 15, some .dissolutionWithLiquidationArt41s16, none, none, none⟩).missingFacts =
      [.inputFact "f_special_art41s16_or17_filing_deadline_date" []] ∧
    (evalArt46s2RetentionClawback
      ⟨2027, 3, some true, some 2026, some (ymd 2027 6 30), none, 61, 30, 100000, 200000, .none⟩).missingFacts =
      [.inputFact "f_original_deduction_quarter_end_date" []] ∧
    (evalArt46s2NonResidentRepGuaranteeAndSanctions
      (.stage3_executionReplenishmentAndSanctions (ymd 2025 12 31) (ymd 2026 3 10) (some false) none none
        500000 none (some true) (some true) none 5 none 4200000 none none)).missingFacts =
      [.inputFact "c_stage3_execution_replenishment_and_sanctions_guarantee_balance_before_this_quarter_execution_lei" []] := by
  decide +kernel

end RoFiscal.Articles.Art46s2
