-- ABOUTME: Blind Equivalence Arbiter comparing Lane H Spec A (Neon) and Spec B (Claude Opus 5.5).
-- ABOUTME: Proves full 90-treaty registry & shared-domain equivalences and kernel-checked separating witnesses for all 12 divergences.

import RoFiscal.L2.DttCrossBorder_SpecA
import RoFiscal.L2.DttCrossBorder_SpecB_Opus

namespace RoFiscal.L2.DttCrossBorder_Equiv

open RoFiscal.Core

/-!
## 0. Canonical Bridges Between Spec A (Neon) and Spec B (Opus 5.5)

Both blind specs independently transcribed all 90 ANAF bilateral DTTs from
`data/processed/batch_c_dtt.json` and formalized Romanian WHT (`Art. 224`/`229`/`230`, MLI PPT,
`RU`/`BY` suspension fallback) and EU social-security coordination (`Reg. 883/2004` +
`Reg. 987/2009` consolidated `2026-11-01`) linked to Romanian CAS (`25%`), CASS (`10%`), and
CAM (`2.25%`).

Below we establish:
- **Section 1 (E1–E12)**: Formal kernel-proved equivalences covering ALL 90 bilateral treaties,
  effective-on-day predicates, domestic dividend schedules, anti-haven `50%` override, bilateral
  WHT caps, and EU `883/2004` / `987/2009` applicable-legislation & RO contribution rates.
- **Section 2 (D1–D12)**: Kernel-checked separating witnesses for EVERY material divergence
  between `SpecA` and `SpecB_Opus`, each resolved strictly against verbatim `batch_c_dtt.json`,
  individual ANAF treaty texts (`Spania2.html`, `MareaBritanie2025.pdf`), `TitleVI_Gold`,
  `Payroll_Gold`, and EUR-Lex consolidated `2026-11-01` texts.
-/

/-- Canonical projection of `SpecA.TreatyStatus` onto `SpecB_Opus.TreatyStatus`. -/
def statusAtoB : DttCrossBorder_SpecA.TreatyStatus → DttCrossBorder_SpecB_Opus.TreatyStatus
  | .active => .active
  | .suspended sinceDay _ _ => .suspended sinceDay

/-- Canonical projection of `SpecA.TreatyHoldingReq` onto `SpecB_Opus.HoldingCaveat`. -/
def holdingAtoB : DttCrossBorder_SpecA.TreatyHoldingReq → DttCrossBorder_SpecB_Opus.HoldingCaveat
  | .none => .none
  | .days365 => .minDaysIncludingPayment 365
  | .years1 => .uninterruptedYears 1
  | .years1Strict => .moreThanYears 1
  | .years2 => .uninterruptedYears 2

/-- Check that a pair `(a, b)` of registry rows agrees on ALL 14 core `batch_c_dtt.json` fields:
    row number, ISO2, country name, in-force day, active/suspended status (+ suspension date),
    dividend general/reduced/participation/holding-req, interest general/reduced/sovereign-exempt,
    royalties general/reduced, commissions cap, and MLI coverage flag. -/
def dttPairCoreFieldsMatch (a : DttCrossBorder_SpecA.DttEntry)
    (b : DttCrossBorder_SpecB_Opus.Treaty) : Bool :=
  a.anafRowNr == b.row &&
  a.iso2 == b.iso2 &&
  a.countryEn == b.country &&
  a.inForceDay == b.inForce &&
  statusAtoB a.status == b.status &&
  a.dividendsGeneralBps == b.divGeneralBp &&
  a.dividendsReducedBps == b.divReducedBp &&
  a.participationThresholdPct == b.participationPct &&
  holdingAtoB a.dividendsHoldingReq == b.holding &&
  a.interestBps == b.interestBp &&
  a.interestReducedBps == b.interestReducedBp &&
  a.interestSovereignBankExempt == b.interestSovereignBankExempt &&
  a.royaltiesBps == b.royaltiesBp &&
  a.royaltiesReducedBps == b.royaltiesReducedBp &&
  a.commissionsBps == b.commissionsBp &&
  a.mliCovered == b.mliCovered

/-- Check that `SpecA`'s `dividendsMidTier` & `dividendsReitBps` match `SpecB_Opus`'s `divTiers`
    on the three multi-tier treaties (`NL`, `SM`, `GB`). -/
def multiTierMatch : Bool :=
  let checkIso (iso : String) : Bool :=
    match DttCrossBorder_SpecA.findDtt iso, DttCrossBorder_SpecB_Opus.findTreaty iso with
    | some a, some b =>
        let midOk :=
          match a.dividendsMidTier with
          | none => true
          | some m => b.divTiers.contains ⟨m.rateBps, m.minHoldingPct, .companyHolding⟩
        let reitOk :=
          match a.dividendsReitBps with
          | none => true
          | some r => b.divTiers.contains ⟨r, 0, .realEstateIncome⟩
        midOk && reitOk
    | _, _ => false
  checkIso "NL" && checkIso "SM" && checkIso "GB"

/-- Sample valid 2026 certificate for `SpecA`. -/
def certA2026 : TitleVI_Gold.CertEvidence :=
  .document
    { formalitiesMet := true
      covered := ⟨ymd 2026 1 1, some (ymd 2027 1 1)⟩
      presented := ⟨2026, 2, 1, by decide⟩
      residencyUnchangedNextYear := true }

/-- Sample valid 2024 certificate for `SpecA`. -/
def certA2024 : TitleVI_Gold.CertEvidence :=
  .document
    { formalitiesMet := true
      covered := ⟨ymd 2024 1 1, some (ymd 2025 1 1)⟩
      presented := ⟨2024, 1, 15, by decide⟩
      residencyUnchangedNextYear := true }

/-- Canonical `SpecA` WHT request builder (zero defaults, all gates explicitly populated). -/
def mkReqA (iso : String) (cat : DttCrossBorder_SpecA.DttIncomeCategory)
    (bKind : TitleVI_Gold.BeneficiaryKind) (payDate : TitleVI_Gold.CivilDate)
    (cert : TitleVI_Gold.CertEvidence) (ppt : Option Bool) :
    DttCrossBorder_SpecA.DttWhtRequest :=
  { txnId := 1
    partnerIso2 := iso
    incomeCategory := cat
    beneficiaryKind := bKind
    paymentDate := payDate
    asOfDay := payDate.serial
    dividendTiming := none
    taxResidencyCert := cert
    mliPptPassed := ppt
    paymentAccountHasEOI := some true
    isArtificialTxn := some false
    payerBearsTax := false
    beneficialOwner := some true
    holdingLeg := none
    isReitDistribution := false
    isPensionOrGovRecipient := false
    isSovereignOrCentralBank := false
    qualifiesReducedInterest := false
    qualifiesReducedRoyalty := false
    hasRomanianPE := false
    directiveClaim := .none
    specificExemption := .none }

/-- Canonical `SpecB_Opus` WHT request builder. -/
def mkReqB (iso : String) (eu : Bool) (b : DttCrossBorder_SpecB_Opus.Beneficiary)
    (inc : DttCrossBorder_SpecB_Opus.Income) (d : Day) :
    DttCrossBorder_SpecB_Opus.WhtFacts :=
  DttCrossBorder_SpecB_Opus.payment iso eu b inc d

/-- Extract the effective WHT rate in basis points from a `.value` verdict of `SpecA`. -/
def rateBpsOfA : Verdict DttCrossBorder_SpecA.DttWhtResult → Option Nat
  | .value r => some r.effectiveRateBps
  | _ => none

/-- Extract the effective WHT rate in basis points from a `.value` verdict of `SpecB_Opus`. -/
def rateBpsOfB : DttCrossBorder_SpecB_Opus.Verdict DttCrossBorder_SpecB_Opus.WhtResult → Option Nat
  | .value r => some r.rateBp
  | _ => none

/-- Extract the applicable Member State ISO2 code from a `.value` verdict of `SpecA`. -/
def stateOfA : Verdict DttCrossBorder_SpecA.Eu883Determination → Option String
  | .value d => some d.applicableState.toIso2
  | _ => none

/-- Extract the applicable Member State ISO2 code from a `.value` verdict of `SpecB_Opus`. -/
def stateOfB : DttCrossBorder_SpecB_Opus.Verdict String → Option String
  | .value s => some s
  | _ => none

/-!
## 1. Universal & Complete-Registry Equivalence Theorems (E1–E12)
-/

/-- E1: Exact `ymd` calendar algorithm equivalence between `RoFiscal.Core.ymd` (used by Spec A)
    and `DttCrossBorder_SpecB_Opus.ymd` (definitionally identical for all `(y, m, d)`). -/
theorem equiv_ymd_universal (y : Int) (m d : Nat) :
    RoFiscal.Core.ymd y m d = DttCrossBorder_SpecB_Opus.ymd y m d := rfl

/-- E2: Complete 90-treaty core-field equivalence — EVERY ONE of the 90 ANAF bilateral DTT rows
    in `SpecA.dttRegistry` and `SpecB_Opus.dttRegistry` agrees identically on row order `1..90`,
    ISO2, country name, in-force day, active/suspended status & exact `RU`/`BY` suspension dates,
    all dividend/interest/royalty/commission rates, participation thresholds, holding periods,
    sovereign-bank exemptions, MLI flags, and `NL`/`SM`/`GB` multi-tier structures! -/
theorem equiv_all_90_dtt_core_fields :
    DttCrossBorder_SpecA.dttRegistry.length = 90 ∧
    DttCrossBorder_SpecB_Opus.dttRegistry.length = 90 ∧
    (DttCrossBorder_SpecA.dttRegistry.zip DttCrossBorder_SpecB_Opus.dttRegistry).all
      (fun p => dttPairCoreFieldsMatch p.1 p.2) = true ∧
    multiTierMatch = true := by
  decide +kernel

/-- E3: Complete DTT inventory count equivalence (`90` total = `88` active + `2` suspended `BY`/`RU`,
    `57` active MLI-covered CTAs, `28` distinct commissions caps, pairwise unique ISO2 codes). -/
theorem equiv_dtt_inventory_counts :
    DttCrossBorder_SpecA.dttRegistry.length = DttCrossBorder_SpecB_Opus.dttRegistry.length ∧
    (DttCrossBorder_SpecA.dttRegistry.filter DttCrossBorder_SpecA.DttEntry.isActive).length =
      (DttCrossBorder_SpecB_Opus.dttRegistry.filter (·.status.isActive)).length ∧
    (DttCrossBorder_SpecA.dttRegistry.filter DttCrossBorder_SpecA.DttEntry.isSuspended).length =
      (DttCrossBorder_SpecB_Opus.dttRegistry.filter (!·.status.isActive)).length ∧
    (DttCrossBorder_SpecA.dttRegistry.filter (fun e => e.isActive && e.mliCovered)).length =
      (DttCrossBorder_SpecB_Opus.dttRegistry.filter (fun t => t.status.isActive && t.mliCovered)).length ∧
    (DttCrossBorder_SpecA.dttRegistry.filter DttCrossBorder_SpecA.DttEntry.hasCommissionsCap).length =
      (DttCrossBorder_SpecB_Opus.dttRegistry.filter (·.commissionsBp.isSome)).length ∧
    (DttCrossBorder_SpecA.dttRegistry.map (·.iso2)) =
      (DttCrossBorder_SpecB_Opus.dttRegistry.map (·.iso2)) := by
  decide +kernel

/-- E4: Universal treaty-applicability-on-day equivalence: for ANY pair of matching entries
    `(a, b)` where `a.inForceDay = b.inForce` and `statusAtoB a.status = b.status`, and for EVERY
    civil day `d : Day`, `a.isEffectiveOn d = b.appliesOn d`! -/
theorem equiv_treaty_effective_on_day_universal (a : DttCrossBorder_SpecA.DttEntry)
    (b : DttCrossBorder_SpecB_Opus.Treaty)
    (hForce : a.inForceDay = b.inForce)
    (hStatus : statusAtoB a.status = b.status)
    (d : Day) :
    a.isEffectiveOn d = b.appliesOn d := by
  unfold DttCrossBorder_SpecA.DttEntry.isEffectiveOn DttCrossBorder_SpecB_Opus.Treaty.appliesOn
  rw [hForce]
  cases hs : a.status with
  | active =>
      rw [hs] at hStatus
      simp [statusAtoB] at hStatus
      rw [← hStatus]
  | suspended sinceDay omae sha =>
      rw [hs] at hStatus
      simp [statusAtoB] at hStatus
      rw [← hStatus]

/-- E5: Exact equivalence on the 2025/2026 new treaties (`LI`, `AD`, `GB`) and suspended treaties
    (`RU` from `2024-10-14`, `BY` from `2024-11-12`). -/
theorem equiv_recent_2025_2026_and_suspended_anchors :
    (DttCrossBorder_SpecA.findDtt "LI").map (·.inForceDay) =
      (DttCrossBorder_SpecB_Opus.findTreaty "LI").map (·.inForce) ∧
    (DttCrossBorder_SpecA.findDtt "AD").map (·.inForceDay) =
      (DttCrossBorder_SpecB_Opus.findTreaty "AD").map (·.inForce) ∧
    (DttCrossBorder_SpecA.findDtt "GB").map (·.inForceDay) =
      (DttCrossBorder_SpecB_Opus.findTreaty "GB").map (·.inForce) ∧
    (DttCrossBorder_SpecA.findDtt "RU").map (fun e => statusAtoB e.status) =
      (DttCrossBorder_SpecB_Opus.findTreaty "RU").map (·.status) ∧
    (DttCrossBorder_SpecA.findDtt "BY").map (fun e => statusAtoB e.status) =
      (DttCrossBorder_SpecB_Opus.findTreaty "BY").map (·.status) := by
  decide +kernel

/-- E6: Universal equivalence of `Art. 224(4) lit. b)` domestic dividend WHT schedule for EVERY
    calendar-year distribution day `d ≥ 2024-01-01` (`8%` / `10%` / `16%`) and EVERY interim FY
    `y ≥ 2024`! -/
theorem equiv_dividend_domestic_calendar_and_interim_universal (d : Day) (hd : ymd 2024 1 1 ≤ d)
    (y : Nat) (hy : 2024 ≤ y) :
    (match DttCrossBorder_SpecA.dividendDomesticBps
        { distributionDay := d, payerFY := calendarFY 2026, isInterimDistribution := false,
          interimFYStartYear := none, firstDayOfModifiedFYStarting2026 := none },
      DttCrossBorder_SpecB_Opus.dividendDomesticBp .calendarYear d with
     | .value a, .value b => a = b
     | _, _ => False) ∧
    (match DttCrossBorder_SpecA.dividendDomesticBps
        { distributionDay := d, payerFY := calendarFY y, isInterimDistribution := true,
          interimFYStartYear := some y, firstDayOfModifiedFYStarting2026 := none },
      DttCrossBorder_SpecB_Opus.dividendDomesticBp (.interim y) d with
     | .value a, .value b => a = b
     | _, _ => False) := by
  constructor
  · unfold DttCrossBorder_SpecA.dividendDomesticBps DttCrossBorder_SpecB_Opus.dividendDomesticBp
    have hnotlt : ¬(d < ymd 2024 1 1) := Int.not_lt.mpr hd
    have hmod : (calendarFY 2026).isModified = false := by decide +kernel
    simp only [← equiv_ymd_universal, Bool.false_eq_true, ↓reduceIte, hnotlt, hmod, Bool.not_false]
    by_cases h25 : d < ymd 2025 1 1
    · simp [h25, DttCrossBorder_SpecA.bps800]
    · by_cases h26 : d < ymd 2026 1 1
      · simp [h25, h26, DttCrossBorder_SpecA.bps1000]
      · simp [h25, h26, DttCrossBorder_SpecA.bps1600]
  · unfold DttCrossBorder_SpecA.dividendDomesticBps DttCrossBorder_SpecB_Opus.dividendDomesticBp
    have hnotlt : ¬(y < 2024) := by omega
    simp only [↓reduceIte, hnotlt]
    by_cases h24 : y == 2024
    · simp [h24, DttCrossBorder_SpecA.bps800]
    · by_cases h25 : y == 2025
      · simp [h24, h25, DttCrossBorder_SpecA.bps1000]
      · simp [h24, h25, DttCrossBorder_SpecA.bps1600]

/-- E7: Exact effective WHT rate equivalence across core representative bilateral treaty scenarios:
    DE dividends (5% @ 10%, 15% general), NL 3-tier (0% @ 25%, 5% @ 10%), GB 2026 (0% @ 10%, 5% general,
    15% REIT, 2025 domestic 10%), AD 2026 (0% @ 10% w/ 365d, 5% without), FI reduced royalties (2.5%),
    EE commissions (2%), BE commissions (5%), ZA sovereign interest (0%), GR/PH most-favorable domestic 16%,
    FR MLI PPT abuse fallback (16%), FR individual Art. 224(4)(c^1) (10%), RU/BY suspension fallback (16%),
    and Art. 224(4)(c) 50% anti-haven override (50% on interest, excluded on dividends)! -/
theorem equiv_wht_shared_domain_scenarios :
    let d2026 : TitleVI_Gold.CivilDate := ⟨2026, 6, 1, by decide⟩
    let d2025 : TitleVI_Gold.CivilDate := ⟨2025, 6, 1, by decide⟩
    let dRuPre : TitleVI_Gold.CivilDate := ⟨2024, 10, 13, by decide⟩
    let dRuSusp : TitleVI_Gold.CivilDate := ⟨2024, 10, 14, by decide⟩
    let leg10 : TitleVI_Gold.HoldingLeg := ⟨10, 100, by omega, ⟨2024, 1, 1, by decide⟩⟩
    let leg25 : TitleVI_Gold.HoldingLeg := ⟨25, 100, by omega, ⟨2024, 1, 1, by decide⟩⟩
    let ch := DttCrossBorder_SpecB_Opus.companyHolding
    let nd := DttCrossBorder_SpecB_Opus.noDebtFacts
    -- 1. DE dividends reduced 5% & general 15%
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht { mkReqA "DE" .dividends .legalPerson d2026 certA2026 none with holdingLeg := some leg10 }) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "DE" true .legalPerson (.dividends .calendarYear (ch 1000)) d2026.serial)) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "DE" .dividends .legalPerson d2026 certA2026 none)) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "DE" true .legalPerson (.dividends .calendarYear (ch 500)) d2026.serial)) ∧
    -- 2. NL 3-tier dividends (10%->5%, 25%->0%)
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht { mkReqA "NL" .dividends .legalPerson d2026 certA2026 (some true) with holdingLeg := some leg10 }) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "NL" true .legalPerson (.dividends .calendarYear (ch 1000)) d2026.serial)) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht { mkReqA "NL" .dividends .legalPerson d2026 certA2026 (some true) with holdingLeg := some leg25 }) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "NL" true .legalPerson (.dividends .calendarYear (ch 2500)) d2026.serial)) ∧
    -- 3. GB 2026 (0% @ 10%, 15% REIT, 2025 not yet in force -> 10% domestic)
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht { mkReqA "GB" .dividends .legalPerson d2026 certA2026 (some true) with holdingLeg := some leg10 }) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "GB" false .legalPerson (.dividends .calendarYear (ch 1000)) d2026.serial)) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht { mkReqA "GB" .dividends .legalPerson d2026 certA2026 (some true) with isReitDistribution := true }) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "GB" false .legalPerson (.dividends .calendarYear ⟨500, some true, some false, some true, some true⟩) d2026.serial)) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "GB" .dividends .legalPerson d2025 certA2026 (some true))) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "GB" false .legalPerson (.dividends .calendarYear (ch 500)) d2025.serial)) ∧
    -- 4. AD 2026 (0% w/ 365d holding, 5% without)
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht { mkReqA "AD" .dividends .legalPerson d2026 certA2026 (some true) with holdingLeg := some leg10 }) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "AD" false .legalPerson (.dividends .calendarYear (ch 1000)) d2026.serial)) ∧
    -- 5. FI reduced royalties 2.5% (250 bps), BE commissions 5%, EE commissions 2%, ZA sovereign interest 0%
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht { mkReqA "FI" .royalties .legalPerson d2026 certA2026 (some true) with qualifiesReducedRoyalty := true }) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "FI" true .legalPerson (.royalties ⟨some true, some false⟩) d2026.serial)) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "BE" .commissions .legalPerson d2026 certA2026 (some true))) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "BE" true .legalPerson .commissions d2026.serial)) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "EE" .commissions .legalPerson d2026 certA2026 none)) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "EE" true .legalPerson .commissions d2026.serial)) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht { mkReqA "ZA" .interest .legalPerson d2026 certA2026 (some true) with isSovereignOrCentralBank := true }) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "ZA" false .legalPerson (.interest ⟨some false, some true⟩) d2026.serial)) ∧
    -- 6. GR 25% div cap & PH 25% roy cap -> domestic 16% more favorable
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "GR" .dividends .legalPerson d2026 certA2026 (some true))) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "GR" true .legalPerson (.dividends .calendarYear (ch 0)) d2026.serial)) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "PH" .royalties .legalPerson d2026 certA2026 none)) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "PH" false .legalPerson (.royalties nd) d2026.serial)) ∧
    -- 7. FR MLI PPT abuse denied -> 16% domestic; FR natural person royalties -> 10%
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "FR" .royalties .legalPerson d2026 certA2026 (some false))) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht { mkReqB "FR" true .legalPerson (.royalties nd) d2026.serial with principalPurposeAbuse := some true }) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "FR" .royalties .naturalPerson d2026 certA2026 (some true))) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "FR" true .naturalPerson (.royalties nd) d2026.serial)) ∧
    -- 8. RU suspension boundary (2024-10-13 -> 15%, 2024-10-14 -> 16%) & BY 2026 -> 16%
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "RU" .interest .legalPerson dRuPre certA2024 none)) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "RU" false .legalPerson (.interest nd) dRuPre.serial)) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "RU" .interest .legalPerson dRuSusp certA2024 none)) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "RU" false .legalPerson (.interest nd) dRuSusp.serial)) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht (mkReqA "BY" .royalties .naturalPerson d2026 certA2026 none)) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht (mkReqB "BY" false .naturalPerson (.royalties nd) d2026.serial)) ∧
    -- 9. Anti-haven 50% overrides AT 3% royalties, but NOT DE dividends
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht { mkReqA "AT" .royalties .legalPerson d2026 certA2026 (some true) with paymentAccountHasEOI := some false, isArtificialTxn := some true }) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht { mkReqB "AT" true .legalPerson (.royalties nd) d2026.serial with paymentAccountEoi := some false, artificialTransaction := some true }) ∧
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht { mkReqA "DE" .dividends .legalPerson d2026 certA2026 none with paymentAccountHasEOI := some false, isArtificialTxn := some true }) =
      rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht { mkReqB "DE" true .legalPerson (.dividends .calendarYear (ch 500)) d2026.serial with paymentAccountEoi := some false, artificialTransaction := some true }) := by
  decide +kernel

/-- E8: Universal equivalence of `Reg. 883/2004 Art. 11(3)(a)` (`lex loci laboris`) and `Art. 11(3)(b)`
    (civil servant) across ALL 31 EU/EEA/CH Member States! -/
theorem equiv_eu883_single_state_universal (st : DttCrossBorder_SpecA.CoordMemberState) :
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.singleState (.employed st) none)) =
      stateOfB (DttCrossBorder_SpecB_Opus.applicableLegislation (.singleState st.toIso2) .noAgreement) ∧
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.singleState (.selfEmployed st) none)) =
      stateOfB (DttCrossBorder_SpecB_Opus.applicableLegislation (.singleState st.toIso2) .noAgreement) ∧
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.singleState (.civilServant st) none)) =
      stateOfB (DttCrossBorder_SpecB_Opus.applicableLegislation (.civilServant st.toIso2) .noAgreement) := by
  exact ⟨rfl, rfl, rfl⟩

/-- E9: Universal equivalence of `Reg. 883/2004 Art. 12(1)` posting (within `≤ 24` months with all
    conditions met -> `homeState`; over `24` months without `Art. 16` -> `hostState`; `Art. 16`
    agreement -> `agreedState`) for ANY distinct Member States `home ≠ host`! -/
theorem equiv_eu883_posting_universal (home host agreed : DttCrossBorder_SpecA.CoordMemberState)
    (hNe : home.toIso2 ≠ host.toIso2) (months : Nat) :
    (months ≤ 24 →
      stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.postedEmployed
        { homeState := home, hostState := host, anticipatedMonths := months,
          employerSubstantialInHomeState := some true, directLinkMaintained := some true,
          priorHomeAffiliationMonths := some 6, replacementStatus := .notReplacing,
          coolingOffSatisfied := some true, art16Derogation := none })) =
      stateOfB (DttCrossBorder_SpecB_Opus.applicableLegislation (.posting
        { activity := .employed, sendingState := home.toIso2, hostState := host.toIso2,
          anticipatedMonths := months, replacement := .notReplacing, recruitedForPosting := true,
          substantialHomeActivity := some true, directLink := some true,
          priorThreeMonths := some true, cooldownRespected := some true }) .noAgreement)) ∧
    (24 < months →
      stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.postedEmployed
        { homeState := home, hostState := host, anticipatedMonths := months,
          employerSubstantialInHomeState := some true, directLinkMaintained := some true,
          priorHomeAffiliationMonths := some 6, replacementStatus := .notReplacing,
          coolingOffSatisfied := some true, art16Derogation := none })) =
      stateOfB (DttCrossBorder_SpecB_Opus.applicableLegislation (.posting
        { activity := .employed, sendingState := home.toIso2, hostState := host.toIso2,
          anticipatedMonths := months, replacement := .notReplacing, recruitedForPosting := true,
          substantialHomeActivity := some true, directLink := some true,
          priorThreeMonths := some true, cooldownRespected := some true }) .noAgreement)) ∧
    (stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.postedEmployed
      { homeState := home, hostState := host, anticipatedMonths := months,
        employerSubstantialInHomeState := some true, directLinkMaintained := some true,
        priorHomeAffiliationMonths := some 6, replacementStatus := .notReplacing,
        coolingOffSatisfied := some true,
        art16Derogation := some ⟨agreed, some true, months, months⟩ })) =
     stateOfB (DttCrossBorder_SpecB_Opus.applicableLegislation (.posting
      { activity := .employed, sendingState := home.toIso2, hostState := host.toIso2,
        anticipatedMonths := months, replacement := .notReplacing, recruitedForPosting := true,
        substantialHomeActivity := some true, directLink := some true,
        priorThreeMonths := some true, cooldownRespected := some true }) (.agreed agreed.toIso2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    have hA := DttCrossBorder_SpecA.eu883_posting_within_24m_retains_home home host months 6 hle (by omega)
    have hB := DttCrossBorder_SpecB_Opus.posting_within_24_months_keeps_sending_state
      { activity := .employed, sendingState := home.toIso2, hostState := host.toIso2,
        anticipatedMonths := months, replacement := .notReplacing, recruitedForPosting := true,
        substantialHomeActivity := some true, directLink := some true,
        priorThreeMonths := some true, cooldownRespected := some true }
      hNe hle rfl rfl rfl rfl rfl
    simp [stateOfA, stateOfB, hA, DttCrossBorder_SpecB_Opus.applicableLegislation, hB]
  · intro hgt
    have hA := DttCrossBorder_SpecA.eu883_posting_over_24m_falls_back_to_host
      { homeState := home, hostState := host, anticipatedMonths := months,
        employerSubstantialInHomeState := some true, directLinkMaintained := some true,
        priorHomeAffiliationMonths := some 6, replacementStatus := .notReplacing,
        coolingOffSatisfied := some true, art16Derogation := none }
      rfl hgt
    have hB := DttCrossBorder_SpecB_Opus.posting_over_24_months_switches_to_host
      { activity := .employed, sendingState := home.toIso2, hostState := host.toIso2,
        anticipatedMonths := months, replacement := .notReplacing, recruitedForPosting := true,
        substantialHomeActivity := some true, directLink := some true,
        priorThreeMonths := some true, cooldownRespected := some true }
      hNe hgt
    simp [stateOfA, stateOfB, hA, hB]
  · have hA := DttCrossBorder_SpecA.eu883_art16_overrides_posting_cap
      { homeState := home, hostState := host, anticipatedMonths := months,
        employerSubstantialInHomeState := some true, directLinkMaintained := some true,
        priorHomeAffiliationMonths := some 6, replacementStatus := .notReplacing,
        coolingOffSatisfied := some true,
        art16Derogation := some ⟨agreed, some true, months, months⟩ }
      ⟨agreed, some true, months, months⟩ rfl rfl (Nat.le_refl _)
    simp [stateOfA, stateOfB, hA, DttCrossBorder_SpecB_Opus.applicableLegislation]

/-- E10: Shared-domain equivalence on `Reg. 883/2004 Art. 13(1)-(3)` multi-state employment
    (unanimous `≥ 25%` residence, unanimous `< 25%` across all 4 `Art. 13(1)(b)(i)-(iv)` employer-seat
    configurations, `Art. 13(2)` self-employed centre of interest, and `Art. 13(3)` employed priority
    over self-employed) + `Art. 12(3)` incomplete-work replacement within `24` months! -/
theorem equiv_eu883_multistate_and_art12_3_scenarios :
    let actB := DttCrossBorder_SpecB_Opus.act
    -- 1. Art. 13(1)(a): RO 30%/30% substantial -> RO
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.multiStateEmployed
        ⟨some .RO, [⟨.RO, 3000, 3000⟩, ⟨.DE, 7000, 7000⟩], .singleEmployer .DE, none⟩)) =
      stateOfB (DttCrossBorder_SpecB_Opus.multiStateLegislation
        ⟨"RO", [actB "RO" [3000, 3000], actB "DE" [7000, 7000]], [], ["DE"], none⟩) ∧
    -- 2. Art. 13(1)(b)(i): RO 10%/10% + single employer DE -> DE
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.multiStateEmployed
        ⟨some .RO, [⟨.RO, 1000, 1000⟩, ⟨.DE, 9000, 9000⟩], .singleEmployer .DE, none⟩)) =
      stateOfB (DttCrossBorder_SpecB_Opus.multiStateLegislation
        ⟨"RO", [actB "RO" [1000, 1000], actB "DE" [9000, 9000]], [], ["DE"], none⟩) ∧
    -- 3. Art. 13(1)(b)(iii): RO 10%/10% + employers in RO & AT -> AT
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.multiStateEmployed
        ⟨some .RO, [⟨.RO, 1000, 1000⟩, ⟨.AT, 9000, 9000⟩], .multipleEmployersTwoStatesOneResidence .AT, none⟩)) =
      stateOfB (DttCrossBorder_SpecB_Opus.multiStateLegislation
        ⟨"RO", [actB "RO" [1000, 1000], actB "AT" [9000, 9000]], [], ["RO", "AT"], none⟩) ∧
    -- 4. Art. 13(1)(b)(iv): RO 10%/10% + employers in DE & AT -> RO
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.multiStateEmployed
        ⟨some .RO, [⟨.RO, 1000, 1000⟩, ⟨.AT, 9000, 9000⟩], .multipleEmployersTwoOrMoreNonResidence, none⟩)) =
      stateOfB (DttCrossBorder_SpecB_Opus.multiStateLegislation
        ⟨"RO", [actB "RO" [1000, 1000], actB "AT" [9000, 9000]], [], ["DE", "AT"], none⟩) ∧
    -- 5. Art. 13(2)(b): self-employed RO 10%/10%, HU 90%/90%, centre of interest HU -> HU
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.multiStateSelfEmployed
        ⟨some .RO, [⟨.RO, 1000, 1000⟩, ⟨.HU, 9000, 9000⟩], some .HU, none⟩)) =
      stateOfB (DttCrossBorder_SpecB_Opus.multiStateLegislation
        ⟨"RO", [], [actB "RO" [1000, 1000], actB "HU" [9000, 9000]], [], some "HU"⟩) ∧
    -- 6. Art. 13(3): employed in AT + self-employed in RO -> AT
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.mixedEmployedAndSelfEmployed
        ⟨⟨some .RO, [⟨.AT, 10000, 10000⟩], .singleEmployer .AT, none⟩, [⟨.RO, 10000, 10000⟩], none⟩)) =
      stateOfB (DttCrossBorder_SpecB_Opus.multiStateLegislation
        ⟨"RO", [actB "AT" [10000]], [actB "RO" [10000]], ["AT"], none⟩) ∧
    -- 7. Art. 12(3): incomplete-work replacement combined 20m <= 24m -> retains sending state RO
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.postedEmployed
        ⟨.RO, .DE, 12, some true, some true, some 6, .replacingIncompleteWork 20, some true, none⟩)) =
      stateOfB (DttCrossBorder_SpecB_Opus.postingLegislation
        { DttCrossBorder_SpecB_Opus.postingRoToDe 12 with replacement := .replacesUncompleted 20 }) := by
  decide +kernel

/-- E11: Exact Romanian social contribution rate equivalence (`Payroll_Gold` CAS `25%`, CASS `10%`,
    CAM `2.25%` on payroll vs `0%` on self-employed D212). -/
theorem equiv_ro_social_contribution_rates :
    Payroll_Gold.casEmployeeRate.num * 100 = (DttCrossBorder_SpecB_Opus.roDue .payrollD112).casBp ∧
    Payroll_Gold.cassEmployeeRate.num * 100 = (DttCrossBorder_SpecB_Opus.roDue .payrollD112).cassBp ∧
    Payroll_Gold.camEmployerRate.num = (DttCrossBorder_SpecB_Opus.roDue .payrollD112).camBp ∧
    (DttCrossBorder_SpecB_Opus.roDue .selfDeclaredD212).camBp = 0 := by
  decide +kernel

/-- E12: Exact statutory constant equivalence (`euPostingMaxMonths = 24`, `euSubstantialMinBps = 2500`). -/
theorem equiv_eu_statutory_thresholds :
    DttCrossBorder_SpecA.euPostingMaxMonths = DttCrossBorder_SpecB_Opus.postingMaxMonths ∧
    DttCrossBorder_SpecA.euSubstantialMinBps = DttCrossBorder_SpecB_Opus.substantialThresholdBp := by
  decide +kernel

/-!
## 2. Kernel-Checked Separating Witnesses for All 12 Divergences (D1–D12) & Verbatim Arbiter Rulings

Every divergence below is proved by `decide +kernel` as a concrete input where `SpecA` and
`SpecB_Opus` produce distinct verdicts, accompanied by the binding arbiter ruling grounded in
verbatim `batch_c_dtt.json`, ANAF treaty texts, `TitleVI_Gold`, `Payroll_Gold`, and EUR-Lex
consolidated `2026-11-01` texts (`CELEX:02004R0883-20261101`, `CELEX:02009R0987-20261101`).
-/

/-- **D1 (Spain `ES` `0%` Pension-Scheme Dividend Exemption — `Spania2.html Art. 10(3)(b)`):**
    - `SpecA`: Returns `0%` (`0 bps`) for a Spanish pension scheme receiving RO dividends.
    - `SpecB_Opus`: Returns `5%` (`500 bps`) general rate (omitted ES pension exemption as a gap).
    - **Gold Ruling**: **SpecA wins** per verbatim `Spania2.html Art. 10(3)(b)` (*"va scuti de
      impozit dividendele plătite dacă beneficiarul efectiv al dividendelor este ... b) o schemă de
      pensii care este rezidentă a celuilalt stat contractant"*), refined in Gold by splitting
      `dividendsPensionExempt` vs `dividendsGovExempt` (`ES`: pension=`true`, gov=`false`;
      `GB`: pension=`true`, gov=`true`). -/
theorem div01_es_pension_scheme_dividend :
    let d2026 : TitleVI_Gold.CivilDate := ⟨2026, 6, 1, by decide⟩
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht
      { mkReqA "ES" .dividends .legalPerson d2026 certA2026 (some true) with
          isPensionOrGovRecipient := true }) = some 0 ∧
    rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht
      (mkReqB "ES" true .legalPerson
        (.dividends .calendarYear ⟨0, some false, some true, some false, some false⟩)
        d2026.serial)) = some 500 := by
  decide +kernel

/-- **D2 (Commissions on the 62 Treaties WITHOUT a Distinct Bilateral Commissions Article — e.g., `DE`):**
    - `SpecA`: Unconditionally returns `0%` (`Art. 7` Business Profits).
    - `SpecB_Opus`: Unconditionally blocks `.blocked (.notCovered .commissionsWithoutTreatyCap)`.
    - **Gold Ruling**: **Hybrid synthesis** — requires explicit `commissionsArt7BusinessProfits : Option Bool`
      (when confirmed `some true` for an enterprise without RO PE -> `0%` Art. 7; when `some false` ->
      domestic rate; when `none` -> `.blocked (.missing [fkCommissionsArt7Scope])`, zero silent assumption!). -/
theorem div02_commissions_without_treaty_cap :
    let d2026 : TitleVI_Gold.CivilDate := ⟨2026, 6, 1, by decide⟩
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht
      (mkReqA "DE" .commissions .legalPerson d2026 certA2026 none)) = some 0 ∧
    DttCrossBorder_SpecB_Opus.effectiveWht
      (mkReqB "DE" true .legalPerson .commissions d2026.serial) =
      .blocked (.notCovered .commissionsWithoutTreatyCap) := by
  decide +kernel

/-- **D3 (MLI Art. 7(1) Principal Purpose Test When Unknown (`none`) on the 57 MLI-Covered Treaties):**
    - `SpecA`: Blocks `.blocked (.missing [fkMliPptAssessment])` in `RoFiscal.Core.Verdict`.
    - `SpecB_Opus`: Emits `.ask (.principalPurpose 1) (.value 16%) (.value 10%)` using a custom `Question`.
    - **Gold Ruling**: **SpecA's Core-Verdict representation wins** — `RoFiscal.Core.Question` has no
      separate `.principalPurpose` constructor (reusing `.artificialTransaction` would falsely conflate
      MLI PPT with `Art. 224(4)(c)` inside `Verdict.collapse`), so Gold blocks with
      `.blocked (.missing [fkMliPptAssessment])` and never silently grants an MLI benefit! -/
theorem div03_mli_ppt_unknown_representation :
    let d2026 : TitleVI_Gold.CivilDate := ⟨2026, 6, 1, by decide⟩
    DttCrossBorder_SpecA.evalEffectiveWht
      (mkReqA "FR" .royalties .legalPerson d2026 certA2026 none) =
      .blocked (.missing [DttCrossBorder_SpecA.fkMliPptAssessment]) ∧
    DttCrossBorder_SpecB_Opus.effectiveWht
      { mkReqB "FR" true .legalPerson (.royalties DttCrossBorder_SpecB_Opus.noDebtFacts) d2026.serial with
          principalPurposeAbuse := none } =
      .ask (.principalPurpose 1) (.value ⟨.domesticStandard16, 1600⟩) (.value ⟨.treatyCap, 1000⟩) := by
  decide +kernel

/-- **D4 (`HG 1/2016 pct. 18(5)` Gross-Up Disallowance, Beneficial Ownership Gate, & `Art. 223(2)` RO PE):**
    - `SpecA`: Disallows treaty cap on `payerBearsTax = true` (returning `16%` domestic for DE royalties),
      blocks on `beneficialOwner = none`, and blocks `.outOfScope 2232` when `hasRomanianPE = true`.
    - `SpecB_Opus`: Omits `payerBearsTax`, `beneficialOwner`, and `hasRomanianPE` (returns `3%` DE cap).
    - **Gold Ruling**: **SpecA wins** per `Art. 223(2)`, `Art. 230(2)`, `HG 1/2016 pct. 18(5)`, and
      verbatim `beneficiarul efectiv` clauses in Arts. 10–12 of all 90 Romanian DTTs. -/
theorem div04_gross_up_beneficial_owner_and_pe :
    let d2026 : TitleVI_Gold.CivilDate := ⟨2026, 6, 1, by decide⟩
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht
      { mkReqA "DE" .royalties .legalPerson d2026 certA2026 none with payerBearsTax := true }) = some 1600 ∧
    DttCrossBorder_SpecA.evalEffectiveWht
      { mkReqA "DE" .royalties .legalPerson d2026 certA2026 none with beneficialOwner := none } =
      .blocked (.missing [DttCrossBorder_SpecA.fkBeneficialOwnership]) ∧
    DttCrossBorder_SpecA.evalEffectiveWht
      { mkReqA "DE" .royalties .legalPerson d2026 certA2026 none with hasRomanianPE := true } =
      .blocked (.outOfScope 2232) ∧
    rateBpsOfB (DttCrossBorder_SpecB_Opus.effectiveWht
      (mkReqB "DE" true .legalPerson (.royalties DttCrossBorder_SpecB_Opus.noDebtFacts) d2026.serial)) =
      some 300 := by
  decide +kernel

/-- **D5 (Zero-Default Discipline on Conditional Treaty Limbs — Reduced Royalty/Interest, Sovereign Debt, REIT):**
    - `SpecA`: Uses plain `Bool` flags (`qualifiesReducedRoyalty := false`), so an unspecified reduced-limb
      fact on Finland (`5%` general / `2.5%` reduced) silently returns `5%` (`500 bps`).
    - `SpecB_Opus`: Uses `Option Bool`, blocking `.blocked (.missing [.reducedLimbConditions])` when `none`!
    - **Gold Ruling**: **SpecB_Opus wins** — Gold upgrades all conditional treaty-limb inputs to `Option Bool`,
      blocking whenever the applicable treaty actually contains that limb and the caller leaves it `none`. -/
theorem div05_conditional_treaty_limb_missing_blocks :
    let d2026 : TitleVI_Gold.CivilDate := ⟨2026, 6, 1, by decide⟩
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht
      (mkReqA "FI" .royalties .legalPerson d2026 certA2026 (some true))) = some 500 ∧
    DttCrossBorder_SpecB_Opus.effectiveWht
      (mkReqB "FI" true .legalPerson (.royalties ⟨none, some false⟩) d2026.serial) =
      .blocked (.missing [.reducedLimbConditions]) := by
  decide +kernel

/-- **D6 (`Art. 229(1)` EU/EEA Directive Integration vs Out-of-Scope Claim Blocking):**
    - `SpecA`: Directly invokes `TitleVI_Gold.evalParentSubEU`, so claiming Parent-Sub on commissions
      evaluates to `false` (not eligible for Parent-Sub) and falls through cleanly to the bilateral DTT (`BE` `5%`).
    - `SpecB_Opus`: Takes an abstract `DirectiveOutcome` and blocks `.notCovered .directiveOutsideScope`
      when `.exempt` is asserted on commissions.
    - **Gold Ruling**: **SpecA wins** — Gold directly integrates `TitleVI_Gold` directive evaluators
      (`evalParentSubEU`, `evalParentSubEEA`, `evalInterestRoyaltiesEU`, `SpecificArt229Exemption`) so
      statutory directive criteria are verified end-to-end and ineligible claims fall through to DTT. -/
theorem div06_directive_integration_fallthrough :
    let d2026 : TitleVI_Gold.CivilDate := ⟨2026, 6, 1, by decide⟩
    let psEu : TitleVI_Gold.ParentSubEUInfo :=
      { stake := some ⟨10, 100, by omega, ⟨2024, 1, 1, by decide⟩⟩
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, recipientOrTaxedEUPE := true
        payerQualifyingFormAndProfitTax := true, beneficiarySelfDeclaration := some true
        isGenuineArrangement := some true }
    rateBpsOfA (DttCrossBorder_SpecA.evalEffectiveWht
      { mkReqA "BE" .commissions .legalPerson d2026 certA2026 (some true) with
          directiveClaim := .parentSubEU psEu }) = some 500 ∧
    DttCrossBorder_SpecB_Opus.effectiveWht
      { mkReqB "BE" true .legalPerson .commissions d2026.serial with directive := .exempt } =
      .blocked (.notCovered .directiveOutsideScope) := by
  decide +kernel

/-- **D7 (`Reg. 987/2009 Art. 14(5b)` Marginal Activity Disregard — Hardcoded `< 5%` vs Factual `Option Bool`):**
    - `SpecA`: Hardcodes `< 5%` (`< 500 bps`) working time AND remuneration as automatically marginal
      (disregarding DE `3%` automatically).
    - `SpecB_Opus`: Treats marginality as a factual `Option Bool` (blocking `.missing [.marginalActivity "DE"]`
      when `none`), because verbatim `eurlex_02009R0987_20261101.xhtml Art. 14(5b)` contains NO `5%` threshold!
    - **Gold Ruling**: **SpecB_Opus wins** against verbatim `Reg. 987/2009 Art. 14(5b)` — Gold requires
      explicit `isMarginal : Option Bool` on every activity slice (exposing `< 5%` only as a separate
      non-binding EU Practical Guide advisory indicator). -/
theorem div07_art14_5b_marginal_no_hardcoded_5pct :
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.multiStateEmployed
      ⟨some .RO, [⟨.RO, 9700, 9700⟩, ⟨.DE, 300, 300⟩], .singleEmployer .DE, none⟩)) = some "RO" ∧
    DttCrossBorder_SpecB_Opus.multiStateLegislation
      ⟨"RO", [⟨"RO", [9700, 9700], some false⟩, ⟨"DE", [300, 300], none⟩], [], ["DE"], none⟩ =
      .blocked (.missing [.marginalActivity "DE"]) := by
  decide +kernel

/-- **D8 (`Reg. 987/2009 Art. 14(8)` Substantial Activity `25%` Indicator — Disjunctive `OR` vs Mixed-Criteria Assessment):**
    - `SpecA`: Returns `RO` unconditionally when `workingTime = 30%` (`≥ 25%`) and `remuneration = 10%` (`< 25%`).
    - `SpecB_Opus`: Emits `.ask (.substantialActivity "RO") (.value "RO") (.value "DE")` because the
      indicative criteria disagree inside the Art. 14(8) "overall assessment"!
    - **Gold Ruling**: **SpecB_Opus wins** against verbatim `eurlex_02009R0987_20261101.xhtml Art. 14(8)` —
      Gold yields `true` only when all criteria `≥ 25%`, `false` when all `< 25%`, and requires an explicit
      `overallSubstantialInResidence : Option Bool` assessment (blocking when `none`) on mixed criteria! -/
theorem div08_art14_8_mixed_criteria_overall_assessment :
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.multiStateEmployed
      ⟨some .RO, [⟨.RO, 3000, 1000⟩, ⟨.DE, 7000, 9000⟩], .singleEmployer .DE, none⟩)) = some "RO" ∧
    DttCrossBorder_SpecB_Opus.multiStateLegislation
      ⟨"RO", [DttCrossBorder_SpecB_Opus.act "RO" [3000, 1000],
              DttCrossBorder_SpecB_Opus.act "DE" [7000, 9000]], [], ["DE"], none⟩ =
      .ask (.substantialActivity "RO") (.value "RO") (.value "DE") := by
  decide +kernel

/-- **D9 (`Reg. 987/2009 Art. 14(1)` M7 Prior 3-Month Affiliation Scope for Posted Employed Workers):**
    - `SpecA`: Requires `priorHomeAffiliationMonths ≥ 3` for ALL posted employed workers (blocks on `none`
      even for an existing non-recruited-for-posting employee!).
    - `SpecB_Opus`: Requires 3 months prior affiliation for posted employed workers ONLY when
      `recruitedForPosting = true` (retains `RO` when `recruitedForPosting = false` & `priorThreeMonths = none`!).
    - **Gold Ruling**: **SpecB_Opus wins** per verbatim `eurlex_02009R0987_20261101.xhtml Art. 14(1)`
      (*"shall include a person who is recruited with a view to being sent to another Member State,
      provided that for a period of at least three months immediately before..."*). -/
theorem div09_art14_1_prior_3m_scoped_to_recruited :
    DttCrossBorder_SpecA.evalEu883Coordination (.postedEmployed
      ⟨.RO, .DE, 12, some true, some true, none, .notReplacing, some true, none⟩) =
      .blocked (.missing [DttCrossBorder_SpecA.fkPostingPriorAffiliation]) ∧
    DttCrossBorder_SpecB_Opus.postingLegislation (DttCrossBorder_SpecB_Opus.postingRoToDe 12) =
      .value "RO" := by
  decide +kernel

/-- **D10 (`Reg. 883/2004 Art. 12(1)` Same-State Posting Guard `homeState == hostState`):**
    - `SpecA`: Does not reject `homeState = .RO, hostState = .RO` and returns `.art12_1_postedEmployed`.
    - `SpecB_Opus`: Blocks `.blocked (.notCovered .postingWithinOneState)`.
    - **Gold Ruling**: **SpecB_Opus wins** per verbatim `eurlex_02004R0883_20261101.xhtml Art. 12(1)-(2)`
      (*"sent by that employer to another Member State"*). Gold rejects `homeState == hostState` with
      `.blocked (.outOfScope 88312)`. -/
theorem div10_art12_same_state_posting_rejected :
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.postedEmployed
      ⟨.RO, .RO, 12, some true, some true, some 6, .notReplacing, some true, none⟩)) = some "RO" ∧
    DttCrossBorder_SpecB_Opus.postingLegislation
      { DttCrossBorder_SpecB_Opus.postingRoToDe 12 with hostState := "RO" } =
      .blocked (.notCovered .postingWithinOneState) := by
  decide +kernel

/-- **D11 (Full `2026-11-01` EUR-Lex Title II Coverage & `Art. 16(1)` Duration Cap):**
    - `SpecA`: Models `Art. 11(4)` seafarers, `Art. 11(5)` flight crew home base, `Art. 13(4a)` M10
      unemployment-benefit priority, `Reg. 987/2009 Art. 14(11)` non-EU employer -> residence state,
      `Art. 14(12)` M7 non-EU resident deemed residence, and `Art. 16(1)` `requestedMonths ≤ agreedMaxMonths`
      (so a 48m request under a 36m Art. 16 agreement falls back to host state `DE`!).
    - `SpecB_Opus`: Omits those special Title II rules and has no duration bound on `Art16Status.agreed`.
    - **Gold Ruling**: **SpecA wins** on verbatim `2026-11-01` consolidated EUR-Lex completeness! -/
theorem div11_full_eurlex_2026_coverage_and_art16_cap :
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.postedEmployed
      ⟨.RO, .DE, 48, some true, some true, some 6, .notReplacing, some true,
       some ⟨.RO, some true, 36, 48⟩⟩)) = some "DE" ∧
    stateOfA (DttCrossBorder_SpecA.evalEu883Coordination (.multiStateEmployed
      ⟨some .RO, [⟨.RO, 1500, 1500⟩, ⟨.DE, 8500, 8500⟩], .employerOutsideEU, none⟩)) = some "RO" ∧
    stateOfB (DttCrossBorder_SpecB_Opus.applicableLegislation
      (.posting (DttCrossBorder_SpecB_Opus.postingRoToDe 48)) (.agreed "RO")) = some "RO" := by
  decide +kernel

/-- **D12 (`Reg. 987/2009 Art. 5(1)` Binding A1 Supremacy & Missing Foreign A1 Blocking vs `Art. 21` Mandate):**
    - `SpecA`: Evaluates Title II rules first (charging RO CAS/CASS/CAM on a 25m posting even if a valid
      unwithdrawn German A1 covers `day`!), falls back to provisional RO contributions when `foreignA1Held = some false`,
      AND tracks `Reg. 987/2009 Art. 21(1)-(2)` foreign employer registration/D112 mandate.
    - `SpecB_Opus`: Enforces `Reg. 987/2009 Art. 5(1)` binding A1 supremacy FIRST (valid unwithdrawn DE A1
      exempts RO payroll until withdrawn by Germany!), blocks `.missing [.a1Certificate]` when foreign
      legislation applies with `.noneIssued`, and omits `Art. 21(1)-(2)` employer mandate tracking.
    - **Gold Ruling**: **Combined Gold synthesis** — **SpecB_Opus wins** on verbatim `Reg. 987/2009 Art. 5(1)`
      binding A1 supremacy and missing-foreign-A1 blocking, AND **SpecA wins** on verbatim
      `Reg. 987/2009 Art. 21(1)-(2)` foreign-employer registration/D112 mandate tracking! -/
theorem div12_art5_binding_a1_supremacy_and_missing_a1_blocking :
    let de25A : DttCrossBorder_SpecA.Eu883Scenario := .postedEmployed
      ⟨.DE, .RO, 25, some true, some true, some 12, .notReplacing, some true, none⟩
    let de18A : DttCrossBorder_SpecA.Eu883Scenario := .postedEmployed
      ⟨.DE, .RO, 18, some true, some true, some 12, .notReplacing, some true, none⟩
    let de25B : DttCrossBorder_SpecB_Opus.Situation := .posting
      { DttCrossBorder_SpecB_Opus.postingRoToDe 25 with sendingState := "DE", hostState := "RO" }
    let de18B : DttCrossBorder_SpecB_Opus.Situation := .posting
      { DttCrossBorder_SpecB_Opus.postingRoToDe 18 with sendingState := "DE", hostState := "RO" }
    -- 1. 25m DE->RO posting WITH valid unwithdrawn DE A1: SpecA charges RO, SpecB honors binding DE A1 (Art. 5(1))!
    (match DttCrossBorder_SpecA.evalRoSocialSecurityLinkage de25A true true (some true) with
     | .value o => o.roCasApplicable && o.foreignEmployerArt21MandateOrRegRequired
     | _ => false) = true ∧
    DttCrossBorder_SpecB_Opus.crossBorderContributions de25B .noAgreement
      (.issued "DE" (ymd 2026 1 1) (some (ymd 2027 12 31)) false) .payrollD112 (ymd 2026 6 1) =
      .value DttCrossBorder_SpecB_Opus.roExempt ∧
    -- 2. 18m DE->RO posting with NO A1 issued yet: SpecA falls back to RO, SpecB blocks missing A1!
    (match DttCrossBorder_SpecA.evalRoSocialSecurityLinkage de18A true true (some false) with
     | .value o => o.roCasApplicable
     | _ => false) = true ∧
    DttCrossBorder_SpecB_Opus.crossBorderContributions de18B .noAgreement
      .noneIssued .payrollD112 (ymd 2026 6 1) =
      .blocked (.missing [.a1Certificate]) := by
  decide +kernel

end RoFiscal.L2.DttCrossBorder_Equiv
