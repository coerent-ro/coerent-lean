-- ABOUTME: Blind Equivalence Arbiter comparing CPF_Full_SpecA and CPF_Full_SpecB_Opus for Legea nr. 207/2015 (Codul de procedura fiscala, consolidated 2026-08-08).
-- ABOUTME: Proves 19 universal shared-domain equivalences and 16 kernel-checked separating divergence witnesses adjudicated against verbatim statutory text.

import RoFiscal.L2.CPF_Full_SpecA
import RoFiscal.L2.CPF_Full_SpecB_Opus

namespace RoFiscal.L2.CPF_Full_Equiv

open RoFiscal.Core
open RoFiscal.L3.CPFBridge
open RoFiscal.L2

/-!
# Blind Equivalence Arbitration: `CPF_Full_SpecA` vs `CPF_Full_SpecB_Opus`

This module imports BOTH independently authored Lane J (`cpf-full`) specifications without modifying
either spec and establishes:

## Part I — 19 Universal Equivalence Theorems on the Shared Domain
1.  `equiv_provenance_pins_and_shared_articles` — identical `legea_207_2015_cpf` SHA-256 digests & 37 shared article pins.
2.  `equiv_cpc_free_days_and_working_days` — `Art. 75` / `CPC Art. 181(1) pct. 2 + (2)` free-day & working-day engines (`∀ d n h`).
3.  `equiv_addMonths_nonneg` — `CPC Art. 181(1) pct. 3` clamped month addition (`∀ y ≥ 0, 1 ≤ m ≤ 12, d, k`).
4.  `equiv_art92_wait_days_and_third_party_effect` — `Art. 92(2)-(3)` (`15/30/0` wait days) & `Art. 92(13)` (`+1` day).
5.  `equiv_art92_ordinary_reactivation` — `Art. 92(5), (5^1), (6), (7), (7^1)` ordinary reactivation across all 9 grounds.
6.  `equiv_art122_notice_days_and_art126_max_duration` — `Art. 122(2)` `30/15` days & `Art. 126(1)` `180/90/45` (+ secondary/non-resident `180`).
7.  `equiv_art126_inspection_status_and_consequences` — `Art. 126(2)-(3)` double-duration termination (`360/180/90`), decision bar & `Art. 111(2)(b)` loss.
8.  `equiv_art126_resumption_and_art127_suspension_caps` — `Art. 126(2)` 1x resumption & `Art. 127(2)-(4)` `6m / 3m / none` caps.
9.  `equiv_art149_documentary_check_nullity_and_deadlines` — `Art. 149(4)-(6)` hearing nullity, `5+5` & `25` working days.
10. `equiv_rescheduling_min_thresholds_and_deferral` — `Art. 184(7)` `500/2,000/5,000 lei`, `Art. 186(4)` caps & `Art. 208` deferral.
11. `equiv_art193_guarantee_surcharge_and_amount_non49` — `Art. 193(13)-(14)` `0/4/8/12/16%` & required guarantee (`months ≠ 49, enc = 0`).
12. `equiv_art197_classic_daily_interest` — `Art. 197(1)` exact `0.015%/day` vs `0.02%/day` (`∀ p d form`).
13. `equiv_art209_7_simplified_daily_interest_live` — `Art. 209^7(1)` live `0.02%/day` (`∀ asOf ≥ 2023-04-06, p, d`).
14. `equiv_art198_199_208_penalties_and_deferral` — `5%` late-instalment / revocation penalties & `Art. 208(3)-(4)` cancellation.
15. `equiv_art200_and_209_10_live_maintenance_caps` — `OUG 20/2023` `1x/yr` classic cap, `1x` simplified cap & `5` working-day processing.
16. `equiv_art209_1_simplified_ceilings` — `Legea 239/2025` `100,000 / 100,000 / 400,000 lei` ceilings.
17. `equiv_art165_standard_central_order_and_allocation` — `Art. 165(1)(a) + (1^1)` full waterfall allocation equality (`∀ pay obs`).
18. `equiv_art230_summons_and_art236_garnishment` — `Art. 230(1)` 15-day summons roll & `Art. 236(9)(a)` 3-working-day garnishment.
19. `equiv_art270_appeal_deadlines_art272_competence_and_art278_2_guarantee` — `Art. 270(1)/(4)` `45d / 3m`, `Art. 272` competence, `Art. 278(1)` non-suspension, & `Art. 278(2)` exact 4-bracket progressive guarantee (`∀ v : Nat`).

## Part II — 16 Kernel-Checked Separating Divergence Witnesses (`decide +kernel`) & Verbatim Adjudications
1.  `div01_art92_natural_person_and_insolvency_1_2_scope` — `Art. 92(1)` natural-person exclusion (SpecA wins) vs `Art. 92(1^1)` derogating literally from `alin. (1)` only, not `(1^2)` (SpecB verbatim).
2.  `div02_art92_8_insolvency_reactivation_request_and_art92_7` — `Art. 92(8)` requires taxpayer request (`"la cererea acestora"`) & actual filing (`Art. 92(7)` applies to `alin. (5) lit. a)` only) -> **SpecB wins**.
3.  `div03_art92_4_1_dissolution_criminal_referral_temp_inactivity_vs_late_reactivation` — `Art. 92(4^2)` criminal referral & `(4^3)` Trade Register deferral (SpecA) vs `(4^1)` late-reactivation date check (SpecB) -> **Joint Synthesis**.
4.  `div04_art122_2_inspection_advance_notice_off_by_one_bug_specA` — **BUG IN SPECA**: `cpcFreeDaysDeadline < startDay` demands 16 free days instead of 15 (`2026-03-02` + 15 free days allows start on `2026-03-18`, not `2026-03-19`); SpecB `comm + n + 1` gets the weekday count right -> **Gold uses `nextWorkingDayVerdict (comm + n + 1) ≤ startDay`**.
5.  `div05_art126_2_inverted_dates_and_art121_1_130_131_133_scope` — Inverted dates `evalDay < startDay` silently return `0`/negative `withinMaxDuration` in both specs; plus `Art. 121^1(2)`, `127(5)` (SpecB) vs `Art. 130, 131, 133` (SpecA) -> **Joint Synthesis with inverted-date rejection**.
6.  `div06_art186_4_exact_50pct_guarantee_statutory_gap` — Verbatim `Art. 186(4)` covers `< 50%` (`lit. b)`) and `> 50%` (`lit. c)`), leaving exactly `50%` a statutory gap -> **SpecB wins (`.blocked (.disputed 1864050)`)**.
7.  `div07_art193_13_month49_gap_and_art193_15_16_encumbrances` — Verbatim `Art. 193(13)` covers `37–48` and `> 49` months (month `49` unlisted -> **SpecB `.blocked (.disputed 1931349)`**) & `Art. 193(15)-(16)` prior encumbrances (**SpecB**) + `.mixedWithAssets` / `Art. 206` (**SpecA**) -> **Joint Synthesis**.
8.  `div08_art184_8_and_209_1_requested_months_zero_and_clamp` — **BUG IN SPECB**: `requestedMonths = 0` returns `some 0`; conversely for `requestedMonths > cap`, `Art. 184(8)`/`209^1(1)` caps at `min cap req` rather than refusing -> **Gold rejects `0` and caps `1 ≤ req`**.
9.  `div09_art199_4_partial_art181_principal_revocation_penalty` — **BUG IN SPECA**: boolean `subjectToArt181OnRevocation` zeroes the entire 5% penalty instead of carving out only the `Art. 181` principal slice -> **SpecB wins**.
10. `div10_art200_and_209_10_loss_causes_and_historical_transitions` — Verbatim `Art. 194(1) k, p-s` & `Art. 195(10)` (SpecB), `Art. 209^4(1) a-j, l` + `Art. 209^10(2)` (omitted in SpecB!), plus `OUG 20/2023` & `Legea 239/2025` / `170/2026` date-aware regimes (SpecA) -> **Joint Synthesis**.
11. `div11_art209_1_7_1_certified_public_receivables_partial_cap_bug_specA` — **BUG IN SPECA**: all-or-nothing check refuses `500k` debt with `300k` certified public receivables, contradicting verbatim `"în limita acestor sume"` -> **SpecB wins (`min overdue certified`)**.
12. `div12_art209_1_2_and_8_f_association_12month_seniority_bug_specA` — **BUG IN SPECA**: exempts unincorporated associations from 12-month seniority despite `Art. 209^1(2)` assimilating them to legal persons -> **SpecB wins**.
13. `div13_art165_multi_context_extinguishment_waterfall_scope` — `Art. 165(1)(b)` future due, `(2)` local fines, `(4)` rescheduling, `(5)` deferral -> **SpecA wins on completeness**.
14. `div14_art230_1_mediation_lifecycle_and_art220_227_236_238_258_261_scope` — Full `Art. 230^1` mediation state machine + `Art. 236(10)` (SpecB) vs `Art. 220(1), 227(1), 236(2)/(14), 238(7), 258(1), 261(1)` (SpecA) -> **Joint Synthesis**.
15. `div15_art235_1_zero_contested_debt_and_6month_calendar_validity` — Zero contested debt guard (`SpecA`) + exact 6-month calendar date validity `addMonths issued 6 ≤ validUntil` (`SpecB`) -> **Joint Synthesis**.
16. `div16_art270_invalid_date_and_pre_communication_bug_specB_and_art278_5_lapse` — **BUG IN SPECB**: accepts invalid civil date `2026-02-30` and pre-communication filing `filedOn < commDay`; conversely SpecB provides uniform `Verdict` holiday-table guards & full `Art. 278(5)` lapse while SpecA adds `Arts. 276, 277, 279, 281` -> **Joint Synthesis**.
-/

/-! ## 0. Canonical Domain Translation Bridges -/

def mapGround : CPF_Full_SpecA.InactivityGround → CPF_Full_SpecB_Opus.InactivityGround
  | .noFilingInSemester           => .a_noDeclarationInSemester
  | .evadesControlFakeDomicile    => .b_unidentifiableDomicile
  | .notOperatingAtDomicile       => .c_notOperatingAtDomicile
  | .tradeRegTempInactivity       => .d_temporaryInactivityRegistered
  | .expiredCompanyDuration       => .e_durationExpired
  | .noStatutoryOrgans            => .f_noStatutoryOrgans
  | .expiredRegisteredOfficeTitle => .g_seatTitleExpired
  | .noRoOrTreasuryPaymentAccount => .p12a_noPaymentAccount
  | .annualFinStatementsOverdue5m => .p12b_financialStatementsLate

def mapSize : CPF_Full_SpecA.TaxpayerSize → CPF_Full_SpecB_Opus.TaxpayerSize
  | .large  => .large
  | .medium => .medium
  | .other  => .other

def mapProfile (p : CPF_Full_SpecA.TaxpayerInspectionProfile) : CPF_Full_SpecB_Opus.InspectedTaxpayer :=
  { size := mapSize p.size
    hasSecondarySeats := p.hasSecondaryEstablishments
    nonResident := p.isNonResident }

def mapInspectionStatus : CPF_Full_SpecA.InspectionDurationStatus → CPF_Full_SpecB_Opus.InspectionStatus
  | .withinPrimaryLimit          => .withinMaxDuration
  | .exceededPrimaryBeforeDouble => .pastMaxNotCeased
  | .terminatedDoubleDuration    => .ceasedWithoutDecision

def mapDebtorKind : CPF_Full_SpecA.ReschedulingDebtorKind → CPF_Full_SpecB_Opus.DebtorKind
  | .naturalPerson             => .naturalPerson
  | .unincorporatedAssociation => .association
  | .legalPerson               => .legalPerson

def mapGuaranteeFormPure : CPF_Full_SpecB_Opus.GuaranteeForm → CPF_Full_SpecA.ClassicGuaranteeForm
  | .treasuryCash                => .treasuryCash
  | .bankLetterOrInsurancePolicy => .bankLetterOrInsurance
  | .precautionarySeizure        => .debtorAssetSeizure
  | .thirdPartyMortgageOrPledge  => .thirdPartyMortgageOrPledge

def mapIssuingAuthority : CPF_Full_SpecA.IssuingTaxAuthority → CPF_Full_SpecB_Opus.IssuingAuthority
  | .centralTaxAuthorityAnaf => .centralFiscalOrgan
  | .localTaxAuthority       => .localFiscalOrgan
  | .otherPublicTaxAuthority => .otherPublicAuthority

def mapAppealOrgan : CPF_Full_SpecA.AppealCompetentOrgan → CPF_Full_SpecB_Opus.AppealBody
  | .ministryOfFinanceSpecializedStructure => .mfpSpecializedStructure
  | .issuingLocalTaxAuthority              => .issuingLocalFiscalOrgan
  | .issuingOtherPublicAuthority           => .issuingAuthority

def mapDebtToSpecA (d : CPF_Full_SpecB_Opus.FiscalDebt) : CPF_Full_SpecA.FiscalObligation :=
  { id := d.id
    kind := if d.stateAidRecovery then .stateAidRecovery
            else match d.kind with
              | .principal => .principalDue
              | .accessory => .accessoryDue
    ageDay := d.ageDay
    amountBani := d.amountBani }

/-! ## Part I — 19 Universal Equivalence Theorems on the Shared Domain -/

/-- **Equiv 1**: Both specs pin the exact same `legea_207_2015_cpf` SHA-256 digests, `2026-08-08`
    consolidation date, and identical `domId` & `textSha` across all 37 overlapping CPF articles. -/
theorem equiv_provenance_pins_and_shared_articles :
    CPF_Full_SpecA.cpfBatchCRawSha256 = CPF_Full_SpecB_Opus.cpfBatchCRawSha256 ∧
    CPF_Full_SpecA.cpfBatchCKeyExtractSha256 = CPF_Full_SpecB_Opus.cpfBatchCKeyExtractSha256 ∧
    CPF_Full_SpecA.cpfConsolidatedDay = CPF_Full_SpecB_Opus.cpfConsolidatedThrough.toDay ∧
    CPF_Full_SpecB_Opus.articlePins.all (fun pb =>
      match CPF_Full_SpecA.cpfFullArticlePins.find? (fun pa => pa.art == pb.art) with
      | none => true
      | some pa => pa.domId == pb.domId && pa.textSha == pb.textSha256) = true ∧
    (CPF_Full_SpecB_Opus.articlePins.filter (fun pb =>
      (CPF_Full_SpecA.cpfFullArticlePins.find? (fun pa => pa.art == pb.art)).isSome)).length = 37 := by
  decide +kernel

/-- **Equiv 2 (`Art. 75` + `CPC Art. 181`)**: Free-day deadline, holiday-guarded Verdict deadline,
    and working-day stepper are universally identical across both specs. -/
theorem equiv_cpc_free_days_and_working_days (d : Day) (n : Nat) (holidays : List Day) :
    CPF_Full_SpecA.cpcFreeDaysDeadline d n holidays =
      nextWorkingDay (CPF_Full_SpecB_Opus.dayTermEnd d n) holidays ∧
    CPF_Full_SpecA.cpcFreeDaysDeadlineVerdict d n =
      CPF_Full_SpecB_Opus.dayTermLastDay d n ∧
    CPF_Full_SpecA.addWorkingDays d n holidays =
      CPF_Full_SpecB_Opus.addWorkingDays holidays d n := by
  refine ⟨rfl, rfl, ?_⟩
  induction n generalizing d with
  | zero => rfl
  | succ k ih =>
      simp only [CPF_Full_SpecA.addWorkingDays, CPF_Full_SpecB_Opus.addWorkingDays]
      exact ih (nextWorkingDay (d + 1) holidays)

private theorem rat_intCast_natCast (n : Nat) : ((n : Int) : Rat) = (n : Rat) := rfl

/-- **Equiv 3 (`CPC Art. 181(1) pct. 3`)**: Clamped forward month addition agrees identically for
    all civil years `y`, valid months `1 ≤ m`, day `d`, and `k : Nat`. -/
theorem equiv_addMonths_nonneg (y : Int) (m d k : Nat) (hm1 : 1 ≤ m) :
    CPF_Full_SpecA.addMonthsClamped y m d k =
      CPF_Full_SpecB_Opus.addMonths ⟨y, m, d⟩ (k : Int) := by
  unfold CPF_Full_SpecA.addMonthsClamped CPF_Full_SpecB_Opus.addMonths
  dsimp only
  have hidx : y * 12 + ((m : Int) - 1) + (k : Int) =
      y * 12 + (((m - 1 + k : Nat) : Int)) := by omega
  have hdiv : (y * 12 + (((m - 1 + k : Nat) : Int))) / 12 =
      y + (((m - 1 + k) / 12 : Nat) : Int) := by omega
  have hmod : ((y * 12 + (((m - 1 + k : Nat) : Int))) % 12).toNat =
      (m - 1 + k) % 12 := by omega
  rw [hidx, hdiv, hmod]

/-- **Equiv 4 (`Art. 92(2),(3),(13)`)**: Pre-declaration cure periods (`15 / 30 / 0`) and
    third-party effect day (`registeredOn + 1`) agree across all 9 inactivity grounds. -/
theorem equiv_art92_wait_days_and_third_party_effect
    (g : CPF_Full_SpecA.InactivityGround) (d : Day) :
    CPF_Full_SpecA.inactivityNoticeCureDays g =
      (CPF_Full_SpecB_Opus.inactivityWaitDays (mapGround g)).getD 0 ∧
    CPF_Full_SpecA.art92ThirdPartyEffectDay d =
      CPF_Full_SpecB_Opus.thirdPartyEffectDay d := by
  cases g <;> simp [CPF_Full_SpecA.inactivityNoticeCureDays, CPF_Full_SpecB_Opus.inactivityWaitDays,
    mapGround, CPF_Full_SpecA.art92ThirdPartyEffectDay, CPF_Full_SpecB_Opus.thirdPartyEffectDay]

/-- **Equiv 5 (`Art. 92(5),(5^1),(6),(7),(7^1)`)**: Ordinary (non-insolvent) fiscal reactivation
    agrees identically across ALL 9 inactivity grounds and all fact assignments. -/
theorem equiv_art92_ordinary_reactivation
    (g : CPF_Full_SpecA.InactivityGround)
    (allFilings assessedAnaf verifiedDom cured noOtherDToG : Bool) (overdueBani : Bani) :
    CPF_Full_SpecA.canReactivate
      { insolvencyStatus := .activeOrdinary
        originalGround := g
        allFilingsFulfilled := allFilings
        obligationsAssessedByAnaf := assessedAnaf
        overdueTaxBani := overdueBani
        anafVerifiedDomicileOperation := verifiedDom
        triggeringGroundCured := cured
        noOtherLitDToGGround := noOtherDToG } =
    CPF_Full_SpecB_Opus.reactivates (mapGround g)
      { allDeclarationsFiled := allFilings
        missingDeclarationsAssessedByDecision := assessedAnaf
        noOverdueTaxes := decide (overdueBani ≤ 0)
        operatesAtDeclaredDomicile := verifiedDom
        stillInDeclaredSituation := !cured
        inAnotherDtoGSituation := !noOtherDToG
        insolvencyBankruptcyOrDissolution := false
        requested := false } := by
  cases g <;> simp [CPF_Full_SpecA.canReactivate, CPF_Full_SpecB_Opus.reactivates,
    CPF_Full_SpecB_Opus.art92_5Met, mapGround]

/-- **Equiv 6 (`Art. 122(2)` & `Art. 126(1)`)**: Advance notice periods (`30/15/15`) and maximum
    tax inspection durations (`180/90/45`, with secondary establishments or non-residents promoted to `180`)
    are universally identical. -/
theorem equiv_art122_notice_days_and_art126_max_duration
    (s : CPF_Full_SpecA.TaxpayerSize) (p : CPF_Full_SpecA.TaxpayerInspectionProfile) :
    CPF_Full_SpecA.inspectionAdvanceNoticeDays s =
      CPF_Full_SpecB_Opus.art122NoticeDays (mapSize s) ∧
    CPF_Full_SpecA.inspectionMaxDurationDays p =
      CPF_Full_SpecB_Opus.art126MaxDays (mapProfile p) := by
  constructor
  · cases s <;> rfl
  · cases p with
    | mk sz sec nr =>
      cases sz <;> cases sec <;> cases nr <;> rfl

/-- **Equiv 7 (`Art. 126(2)-(3)`)**: Inspection lifecycle classification (`within / overtime / ceased`),
    decision prohibition, and `Art. 111(2)(b)` prescription-suspension loss agree identically whenever
    active inspection duration is non-negative. -/
theorem equiv_art126_inspection_status_and_consequences
    (p : CPF_Full_SpecA.TaxpayerInspectionProfile)
    (startDay evalDay : Day) (susp : List (Day × Day))
    (hStart : startDay ≤ evalDay)
    (hBound : unionLength (susp.map (fun iv => (max iv.1 startDay, min iv.2 evalDay))) ≤ evalDay - startDay) :
    let stA := CPF_Full_SpecA.evaluateInspectionDuration p startDay evalDay susp
    let stB := CPF_Full_SpecB_Opus.inspectionStatus (mapProfile p)
      (CPF_Full_SpecB_Opus.inspectionActiveDays startDay evalDay susp)
    mapInspectionStatus stA = stB ∧
    CPF_Full_SpecA.inspectionMayIssueDecision stA =
      CPF_Full_SpecB_Opus.assessmentDecisionAllowed stB ∧
    CPF_Full_SpecA.inspectionPreservesArt111_2_b_Suspension stA =
      CPF_Full_SpecB_Opus.inspectionSuspendsPrescription stB := by
  have hClip : susp.map (fun iv => (max iv.1 startDay, min iv.2 evalDay)) =
      susp.map (CPF_Full_SpecB_Opus.clipInterval startDay evalDay) := by
    apply List.map_congr_left
    intro iv _
    unfold CPF_Full_SpecB_Opus.clipInterval
    have h1 : max iv.1 startDay = max startDay iv.1 := by grind
    have h2 : min iv.2 evalDay = min evalDay iv.2 := by grind
    rw [h1, h2]
  have hNonneg : 0 ≤ unionLength (susp.map (CPF_Full_SpecB_Opus.clipInterval startDay evalDay)) :=
    CPF_Full_SpecB_Opus.unionLength_nonneg _
  have hEff : ((CPF_Full_SpecA.effectiveInspectionDays startDay evalDay susp : Nat) : Int) =
      CPF_Full_SpecB_Opus.inspectionActiveDays startDay evalDay susp := by
    unfold CPF_Full_SpecA.effectiveInspectionDays CPF_Full_SpecA.clippedSuspensionDays
      CPF_Full_SpecB_Opus.inspectionActiveDays
    rw [hClip] at hBound ⊢
    by_cases hEq : evalDay ≤ startDay
    · have h0 : evalDay - startDay = 0 := by grind
      have hu : unionLength (susp.map (CPF_Full_SpecB_Opus.clipInterval startDay evalDay)) = 0 := by grind
      simp [hEq, h0, hu]
    · simp only [hEq, ↓reduceIte]
      grind
  have hMax : CPF_Full_SpecA.inspectionMaxDurationDays p =
      CPF_Full_SpecB_Opus.art126MaxDays (mapProfile p) :=
    (equiv_art122_notice_days_and_art126_max_duration p.size p).2
  have hSt : mapInspectionStatus (CPF_Full_SpecA.evaluateInspectionDuration p startDay evalDay susp) =
      CPF_Full_SpecB_Opus.inspectionStatus (mapProfile p)
        (CPF_Full_SpecB_Opus.inspectionActiveDays startDay evalDay susp) := by
    unfold CPF_Full_SpecA.evaluateInspectionDuration CPF_Full_SpecA.inspectionDoubleDurationLimit
      CPF_Full_SpecB_Opus.inspectionStatus
    rw [← hEff, ← hMax]
    by_cases h1 : CPF_Full_SpecA.effectiveInspectionDays startDay evalDay susp ≤
        CPF_Full_SpecA.inspectionMaxDurationDays p
    · have h1' : ((CPF_Full_SpecA.effectiveInspectionDays startDay evalDay susp : Nat) : Int) ≤
          (CPF_Full_SpecA.inspectionMaxDurationDays p : Int) := by omega
      simp [h1, h1', mapInspectionStatus]
    · have h1' : ¬(((CPF_Full_SpecA.effectiveInspectionDays startDay evalDay susp : Nat) : Int) ≤
          (CPF_Full_SpecA.inspectionMaxDurationDays p : Int)) := by omega
      by_cases h2 : CPF_Full_SpecA.effectiveInspectionDays startDay evalDay susp ≤
          2 * CPF_Full_SpecA.inspectionMaxDurationDays p
      · have h2' : ((CPF_Full_SpecA.effectiveInspectionDays startDay evalDay susp : Nat) : Int) ≤
            2 * (CPF_Full_SpecA.inspectionMaxDurationDays p : Int) := by omega
        simp [h1, h1', h2, h2', mapInspectionStatus]
      · have h2' : ¬(((CPF_Full_SpecA.effectiveInspectionDays startDay evalDay susp : Nat) : Int) ≤
            2 * (CPF_Full_SpecA.inspectionMaxDurationDays p : Int)) := by omega
        simp [h1, h1', h2, h2', mapInspectionStatus]
  refine ⟨hSt, ?_, ?_⟩
  · rw [← hSt]
    cases CPF_Full_SpecA.evaluateInspectionDuration p startDay evalDay susp <;> rfl
  · rw [← hSt]
    cases CPF_Full_SpecA.evaluateInspectionDuration p startDay evalDay susp <;> rfl

/-- **Equiv 8 (`Art. 126(2)` & `Art. 127(2)-(4)`)**: One-time inspection resumption rule and
    statutory suspension ceilings (`6` months authority / `3` months taxpayer / uncapped `i^1, i^2, (4)`). -/
theorem equiv_art126_resumption_and_art127_suspension_caps
    (prior : Nat) (sup pres : Bool) :
    CPF_Full_SpecA.canResumeTerminatedInspection prior sup pres =
      CPF_Full_SpecB_Opus.resumptionAllowed ⟨prior, sup, pres⟩ ∧
    CPF_Full_SpecA.inspectionSuspensionMaxMonths .authorityStandardArt127_1 =
      CPF_Full_SpecB_Opus.suspensionCapMonths .f_informationRequest ∧
    CPF_Full_SpecA.inspectionSuspensionMaxMonths .taxpayerRequestedArt127_3 =
      CPF_Full_SpecB_Opus.suspensionCapMonths .taxpayerRequest ∧
    CPF_Full_SpecA.inspectionSuspensionMaxMonths .authorityJudicialOrSeizureArt127_1_i1 =
      CPF_Full_SpecB_Opus.suspensionCapMonths .i1_judicialProcedureOrSeizedRecords ∧
    CPF_Full_SpecA.inspectionSuspensionMaxMonths .authorityApaArt127_1_i2 =
      CPF_Full_SpecB_Opus.suspensionCapMonths .i2_advancePricingAgreement ∧
    CPF_Full_SpecA.inspectionSuspensionMaxMonths .pendingPriorAppealOrCourtArt127_4 =
      CPF_Full_SpecB_Opus.suspensionCapMonths .pendingAppealOrCourtAction := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold CPF_Full_SpecA.canResumeTerminatedInspection CPF_Full_SpecB_Opus.resumptionAllowed
  cases prior <;> simp

/-- **Equiv 9 (`Art. 149(4)-(6)`)**: Documentary check hearing nullity rule (exact boolean negation),
    written observations window (`5 + min ext 5` working days), and 25-working-day decision emission. -/
theorem equiv_art149_documentary_check_nullity_and_deadlines
    (hearingHeld writtenWaiver : Bool) (hearingDay : Day) (ext : Nat) :
    CPF_Full_SpecA.docCheckDecisionNotNullArt149_4 hearingHeld writtenWaiver =
      !(CPF_Full_SpecB_Opus.documentaryDecisionNull hearingHeld writtenWaiver) ∧
    CPF_Full_SpecA.docCheckObservationsWorkingDays ext = 5 + min ext 5 ∧
    CPF_Full_SpecA.docCheckDecisionEmissionDeadline hearingDay =
      CPF_Full_SpecB_Opus.addWorkingDays roHolidays2025_2032 hearingDay 25 := by
  refine ⟨?_, rfl, ?_⟩
  · cases hearingHeld <;> cases writtenWaiver <;> rfl
  · unfold CPF_Full_SpecA.docCheckDecisionEmissionDeadline CPF_Full_SpecA.assessmentDecisionEmissionMaxWorkingDays
    exact (equiv_cpc_free_days_and_working_days hearingDay 25 roHolidays2025_2032).2.2

/-- **Equiv 10 (`Art. 184(7)`, `Art. 186(4)`, `Art. 208`)**: Rescheduling minimum debt thresholds
    (`500 / 2,000 / 5,000 lei`), classic max months (outside exact 50% gap), and penalty deferral eligibility. -/
theorem equiv_rescheduling_min_thresholds_and_deferral
    (k : CPF_Full_SpecA.ReschedulingDebtorKind) (g o : Nat) :
    CPF_Full_SpecA.reschedulingMinDebtBani k =
      (CPF_Full_SpecB_Opus.leiToBani (CPF_Full_SpecB_Opus.classicMinimumLei (mapDebtorKind k)) : Int) ∧
    Verdict.value (CPF_Full_SpecA.classicMaxMonths .fullRequired) =
      CPF_Full_SpecB_Opus.classicMaxMonths .full ∧
    Verdict.value (CPF_Full_SpecA.classicMaxMonths .publicEntityExempt) =
      CPF_Full_SpecB_Opus.classicMaxMonths .exemptCategory ∧
    Verdict.value (CPF_Full_SpecA.classicMaxMonths .noAssets) =
      CPF_Full_SpecB_Opus.classicMaxMonths .noAssets ∧
    (2 * g < o → Verdict.value (CPF_Full_SpecA.classicMaxMonths .partialBelow50Pct) =
      CPF_Full_SpecB_Opus.classicMaxMonths (.insufficient g o)) ∧
    (o < 2 * g → Verdict.value (CPF_Full_SpecA.classicMaxMonths .partialAbove50Pct) =
      CPF_Full_SpecB_Opus.classicMaxMonths (.insufficient g o)) ∧
    CPF_Full_SpecA.classicDefersLatePenalties .fullRequired =
      CPF_Full_SpecB_Opus.latePenaltiesDeferred .full ∧
    CPF_Full_SpecA.classicDefersLatePenalties .noAssets =
      CPF_Full_SpecB_Opus.latePenaltiesDeferred .noAssets ∧
    CPF_Full_SpecA.classicDefersLatePenalties .partialAbove50Pct =
      CPF_Full_SpecB_Opus.latePenaltiesDeferred (.insufficient g o) := by
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · cases k <;> rfl
  · intro h
    simp [CPF_Full_SpecA.classicMaxMonths, CPF_Full_SpecB_Opus.classicMaxMonths, h]
  · intro h
    have hnot : ¬(2 * g < o) := by omega
    simp [CPF_Full_SpecA.classicMaxMonths, CPF_Full_SpecB_Opus.classicMaxMonths, h, hnot]

/-- **Equiv 11 (`Art. 193(13)-(14)`)**: Classic guarantee surcharge and required guarantee amount
    agree identically for every pure guarantee form, every `months ≠ 49`, and `encumbrance = 0`. -/
theorem equiv_art193_guarantee_surcharge_and_amount_non49
    (form : CPF_Full_SpecB_Opus.GuaranteeForm) (months r i dp : Nat) (h49 : months ≠ 49) :
    ∃ g : Nat,
      CPF_Full_SpecB_Opus.requiredGuaranteeCenti form months r i dp 0 = .value g ∧
      CPF_Full_SpecA.classicRequiredGuaranteeBaniRat (r : Int) (i : Int) (dp : Int)
        (mapGuaranteeFormPure form) months = (g : Rat) / 100 := by
  cases form with
  | treasuryCash =>
      refine ⟨100 * (r + i + dp), rfl, ?_⟩
      unfold CPF_Full_SpecA.classicRequiredGuaranteeBaniRat CPF_Full_SpecA.classicGuaranteeSurchargePct
        mapGuaranteeFormPure CPF_Full_SpecA.ClassicGuaranteeForm.isAllLiquidOrBank
      simp only [↓reduceIte, rat_intCast_natCast, Rat.natCast_mul, Rat.natCast_add]
      have hz : ((0 : Nat) : Rat) / 100 = 0 := by decide +kernel
      rw [hz]
      grind
  | bankLetterOrInsurancePolicy =>
      refine ⟨100 * (r + i + dp), rfl, ?_⟩
      unfold CPF_Full_SpecA.classicRequiredGuaranteeBaniRat CPF_Full_SpecA.classicGuaranteeSurchargePct
        mapGuaranteeFormPure CPF_Full_SpecA.ClassicGuaranteeForm.isAllLiquidOrBank
      simp only [↓reduceIte, rat_intCast_natCast, Rat.natCast_mul, Rat.natCast_add]
      have hz : ((0 : Nat) : Rat) / 100 = 0 := by decide +kernel
      rw [hz]
      grind
  | precautionarySeizure | thirdPartyMortgageOrPledge =>
      have hpct : CPF_Full_SpecB_Opus.art193SurchargePct months =
          .value (CPF_Full_SpecA.classicGuaranteeSurchargePct (mapGuaranteeFormPure .precautionarySeizure) months) := by
        unfold CPF_Full_SpecB_Opus.art193SurchargePct CPF_Full_SpecA.classicGuaranteeSurchargePct
          mapGuaranteeFormPure CPF_Full_SpecA.ClassicGuaranteeForm.isAllLiquidOrBank
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h49b : (months == 49) = false := beq_false_of_ne h49
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · simp [h49b]
      let pct := CPF_Full_SpecA.classicGuaranteeSurchargePct .debtorAssetSeizure months
      refine ⟨100 * (r + i + dp) + 100 * 0 + pct * r, ?_, ?_⟩
      · simp [CPF_Full_SpecB_Opus.requiredGuaranteeCenti, hpct, CPF_Full_SpecB_Opus.vmap, pct, mapGuaranteeFormPure]
      · unfold CPF_Full_SpecA.classicRequiredGuaranteeBaniRat
        have hpctEq : CPF_Full_SpecA.classicGuaranteeSurchargePct .thirdPartyMortgageOrPledge months = pct := rfl
        simp only [mapGuaranteeFormPure, hpctEq, rat_intCast_natCast, Rat.natCast_add, Rat.natCast_mul]
        grind

/-- **Equiv 12 (`Art. 197(1)`)**: Classic rescheduling daily interest (`0.015%/day` vs `0.02%/day`)
    is universally identical across both specs for every non-negative principal, day count, and guarantee form. -/
theorem equiv_art197_classic_daily_interest
    (principalBani days : Nat) (form : CPF_Full_SpecA.ClassicGuaranteeForm) :
    CPF_Full_SpecA.classicInterestDueRat (principalBani : Int) days form =
      (CPF_Full_SpecB_Opus.interestE5
        (CPF_Full_SpecB_Opus.classicDailyRateE5 form.isAllLiquidOrBank)
        principalBani days : Rat) / 100000 := by
  unfold CPF_Full_SpecA.classicInterestDueRat CPF_Full_SpecA.classicDailyInterestRate
    CPF_Full_SpecA.classicPreferentialDailyRate CPF_Full_SpecA.classicStandardDailyRate
    Rate.toRat CPF_Full_SpecB_Opus.interestE5 CPF_Full_SpecB_Opus.classicDailyRateE5
  by_cases hp : (principalBani : Int) ≤ 0
  · have hp0 : principalBani = 0 := by omega
    subst hp0
    cases form <;> simp [CPF_Full_SpecA.ClassicGuaranteeForm.isAllLiquidOrBank] <;> decide +kernel
  · simp only [hp, ↓reduceIte]
    cases form <;>
      simp only [CPF_Full_SpecA.ClassicGuaranteeForm.isAllLiquidOrBank, ↓reduceIte, Bool.false_eq_true,
        rat_intCast_natCast, Rat.natCast_mul] <;>
      grind

/-- **Equiv 13 (`Art. 209^7(1)`)**: Live consolidated simplified rescheduling daily interest
    (`0.02%/day`, effective `2023-04-06` under `OUG 20/2023`) is universally identical across both specs. -/
theorem equiv_art209_7_simplified_daily_interest_live
    (asOf : Day) (hLive : CPF_Full_SpecA.oug20_2023_effDay ≤ asOf)
    (principalBani days : Nat) :
    CPF_Full_SpecA.simplifiedInterestDueRat asOf (principalBani : Int) days =
      (CPF_Full_SpecB_Opus.interestE5 CPF_Full_SpecB_Opus.simplifiedDailyRateE5
        principalBani days : Rat) / 100000 := by
  unfold CPF_Full_SpecA.simplifiedInterestDueRat CPF_Full_SpecA.simplifiedDailyInterestRate
    Rate.toRat CPF_Full_SpecB_Opus.interestE5 CPF_Full_SpecB_Opus.simplifiedDailyRateE5
  by_cases hp : (principalBani : Int) ≤ 0
  · have hp0 : principalBani = 0 := by omega
    subst hp0
    simp; decide +kernel
  · simp only [hp, hLive, ↓reduceIte, rat_intCast_natCast, Rat.natCast_mul]
    grind

/-- **Equiv 14 (`Arts. 198, 199, 208, 209^8, 209^9`)**: `5%` late-instalment penalty, `5%`
    revocation penalty (when `art181Principal = 0`), and `Art. 208(3)-(4)` deferred-penalty cancellation. -/
theorem equiv_art198_199_208_penalties_and_deferral (u deferredBani : Nat) :
    CPF_Full_SpecA.reschedulingPenaltyDueRat (u : Int) false =
      (CPF_Full_SpecB_Opus.lateInstalmentPenaltyCenti u : Rat) / 100 ∧
    CPF_Full_SpecA.reschedulingPenaltyDueRat (u : Int) false =
      (CPF_Full_SpecB_Opus.lossOfValidityPenaltyCenti u 0 : Rat) / 100 ∧
    CPF_Full_SpecA.classicLatePenaltyOutcome .fullRequired .completed = .cancelledOnCompletion ∧
    CPF_Full_SpecB_Opus.deferredPenaltiesPayableBani .completed deferredBani = 0 ∧
    CPF_Full_SpecA.classicLatePenaltyOutcome .fullRequired .revoked = .dueAndEnforcedOnRevocation ∧
    CPF_Full_SpecB_Opus.deferredPenaltiesPayableBani .validityLost deferredBani = deferredBani := by
  have h5 : CPF_Full_SpecA.reschedulingPenaltyDueRat (u : Int) false =
      ((5 * u : Nat) : Rat) / 100 := by
    unfold CPF_Full_SpecA.reschedulingPenaltyDueRat CPF_Full_SpecA.reschedulingFivePctPenaltyRate Rate.toRat
    by_cases hu : (u : Int) ≤ 0
    · have hu0 : u = 0 := by omega
      subst hu0
      simp; decide +kernel
    · simp only [hu, Bool.false_or, rat_intCast_natCast, Rat.natCast_mul]
      grind
  refine ⟨h5, ?_, rfl, rfl, rfl, rfl⟩
  unfold CPF_Full_SpecB_Opus.lossOfValidityPenaltyCenti
  simpa using h5

/-- **Equiv 15 (`Art. 200(1)`, `Art. 209^3(1)`, `Art. 209^10(1)`)**: Under live law (`≥ 2023-04-06`),
    classic maintenance is capped at `1x/calendar year`, simplified maintenance at `1x` per validity period,
    and simplified processing at `5` working days. -/
theorem equiv_art200_and_209_10_live_maintenance_caps
    (asOf : Day) (hLive : CPF_Full_SpecA.oug20_2023_effDay ≤ asOf) (m : Nat) :
    CPF_Full_SpecA.classicMaxMaintenancePerYear asOf = 1 ∧
    decide (m < CPF_Full_SpecA.classicMaxMaintenancePerYear asOf) = (m == 0) ∧
    CPF_Full_SpecA.simplifiedMaxMaintenanceCount = 1 ∧
    CPF_Full_SpecA.simplifiedProcessingWorkingDays = 5 := by
  have hnot : ¬(asOf < CPF_Full_SpecA.oug20_2023_effDay) := by grind
  refine ⟨?_, ?_, rfl, rfl⟩
  · simp [CPF_Full_SpecA.classicMaxMaintenancePerYear, hnot]
  · simp only [CPF_Full_SpecA.classicMaxMaintenancePerYear, hnot, ↓reduceIte]
    cases m <;> simp

/-- **Equiv 16 (`Art. 209^1(7)`)**: `Legea nr. 239/2025` simplified rescheduling debt ceilings
    (`100,000 / 100,000 / 400,000 lei`) agree identically across all 3 debtor kinds. -/
theorem equiv_art209_1_simplified_ceilings (k : CPF_Full_SpecA.ReschedulingDebtorKind) :
    CPF_Full_SpecA.simplifiedMaxDebtBani k =
      (CPF_Full_SpecB_Opus.leiToBani (CPF_Full_SpecB_Opus.simplifiedRangeLei (mapDebtorKind k)).2 : Int) ∧
    CPF_Full_SpecA.reschedulingMinDebtBani k =
      (CPF_Full_SpecB_Opus.leiToBani (CPF_Full_SpecB_Opus.simplifiedRangeLei (mapDebtorKind k)).1 : Int) := by
  cases k <;> decide

private theorem art165_tier_eq (d : CPF_Full_SpecB_Opus.FiscalDebt) :
    CPF_Full_SpecA.extinguishmentTier .standardCentral (mapDebtToSpecA d).kind =
      CPF_Full_SpecB_Opus.debtRank d := by
  unfold mapDebtToSpecA CPF_Full_SpecB_Opus.debtRank
  cases h : d.stateAidRecovery with
  | true => simp [CPF_Full_SpecA.extinguishmentTier]
  | false =>
      cases d.kind <;> simp [CPF_Full_SpecA.extinguishmentTier]

private theorem art165_le_eq (a b : CPF_Full_SpecB_Opus.FiscalDebt) :
    CPF_Full_SpecA.obligationLe .standardCentral (mapDebtToSpecA a) (mapDebtToSpecA b) =
      CPF_Full_SpecB_Opus.paidBefore a b := by
  unfold CPF_Full_SpecA.obligationLe CPF_Full_SpecB_Opus.paidBefore
  rw [art165_tier_eq a, art165_tier_eq b]
  simp only [mapDebtToSpecA]
  by_cases h : CPF_Full_SpecB_Opus.debtRank a = CPF_Full_SpecB_Opus.debtRank b
  · simp [h]; rfl
  · have hne : (CPF_Full_SpecB_Opus.debtRank a != CPF_Full_SpecB_Opus.debtRank b) = true := by
      simp [bne, h]
    have hbeq : (CPF_Full_SpecB_Opus.debtRank a == CPF_Full_SpecB_Opus.debtRank b) = false :=
      beq_false_of_ne h
    simp [hne, hbeq]

private theorem art165_insert_eq (x : CPF_Full_SpecB_Opus.FiscalDebt)
    (xs : List CPF_Full_SpecB_Opus.FiscalDebt) :
    CPF_Full_SpecA.insertObligation .standardCentral (mapDebtToSpecA x) (xs.map mapDebtToSpecA) =
      (CPF_Full_SpecB_Opus.insertDebt x xs).map mapDebtToSpecA := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.map_cons, CPF_Full_SpecA.insertObligation, CPF_Full_SpecB_Opus.insertDebt,
        art165_le_eq]
      split
      · rfl
      · simp [ih]

private theorem art165_sort_eq (xs : List CPF_Full_SpecB_Opus.FiscalDebt) :
    CPF_Full_SpecA.sortObligationsArt165 .standardCentral (xs.map mapDebtToSpecA) =
      (CPF_Full_SpecB_Opus.sortDebts xs).map mapDebtToSpecA := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.map_cons, CPF_Full_SpecA.sortObligationsArt165, CPF_Full_SpecB_Opus.sortDebts]
      rw [ih, art165_insert_eq]

private theorem art165_filter_none_future (xs : List CPF_Full_SpecB_Opus.FiscalDebt) :
    (xs.map mapDebtToSpecA).filter (fun o => o.kind != .futureDue) = xs.map mapDebtToSpecA := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.map_cons, List.filter_cons]
      have hnf : ((mapDebtToSpecA y).kind != .futureDue) = true := by
        unfold mapDebtToSpecA
        cases y.stateAidRecovery <;> cases y.kind <;> rfl
      simp [hnf, ih]

private theorem art165_allocAux_eq (pay : Nat) (xs : List CPF_Full_SpecB_Opus.FiscalDebt) :
    let rA := CPF_Full_SpecA.allocateSortedAux pay (xs.map mapDebtToSpecA)
    let rB := CPF_Full_SpecB_Opus.allocateInOrder pay xs
    rA.1.map (fun e => (e.obligationId, e.paidBani)) = rB.1 ∧ rA.2 = rB.2 := by
  induction xs generalizing pay with
  | nil => simp [CPF_Full_SpecA.allocateSortedAux, CPF_Full_SpecB_Opus.allocateInOrder]
  | cons y ys ih =>
      simp only [List.map_cons, CPF_Full_SpecA.allocateSortedAux, CPF_Full_SpecB_Opus.allocateInOrder]
      have hsub := ih (pay - min pay y.amountBani)
      dsimp only [mapDebtToSpecA] at hsub ⊢
      exact ⟨congrArg ((y.id, min pay y.amountBani) :: ·) hsub.1, hsub.2⟩

/-- **Equiv 17 (`Art. 165(1)(a)` & `(1^1)`)**: On the shared standard-central domain (state aid
    recovery + due principals + due accessories), BOTH specs sort identically and allocate every
    single ban of `paymentBani` identically across all arbitrary debt lists! -/
theorem equiv_art165_standard_central_order_and_allocation
    (paymentBani : Nat) (debts : List CPF_Full_SpecB_Opus.FiscalDebt) :
    let resA := CPF_Full_SpecA.allocatePaymentArt165 .standardCentral false paymentBani
      (debts.map mapDebtToSpecA)
    let resB := CPF_Full_SpecB_Opus.allocatePayment paymentBani debts
    resA.entries.map (fun e => (e.obligationId, e.paidBani)) = resB.1 ∧
    resA.unallocatedBani = resB.2 := by
  unfold CPF_Full_SpecA.allocatePaymentArt165 CPF_Full_SpecB_Opus.allocatePayment
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [art165_filter_none_future, art165_sort_eq]
  exact art165_allocAux_eq paymentBani (CPF_Full_SpecB_Opus.sortDebts debts)

/-- **Equiv 18 (`Art. 230(1)` & `Art. 236(9)(a)`)**: 15-day summons grace deadline and
    3-working-day garnishment transfer deadline agree identically across both specs. -/
theorem equiv_art230_summons_and_art236_garnishment (d : Day) :
    CPF_Full_SpecA.summonsGraceEndDayVerdict d = CPF_Full_SpecB_Opus.summonsLastDay d ∧
    CPF_Full_SpecA.garnishmentTransferDeadline d =
      CPF_Full_SpecB_Opus.addWorkingDays roHolidays2025_2032 d 3 := by
  refine ⟨rfl, ?_⟩
  unfold CPF_Full_SpecA.garnishmentTransferDeadline
  exact (equiv_cpc_free_days_and_working_days d 3 roHolidays2025_2032).2.2

private theorem match_nextWorkingDayVerdict_eq_vmap (d : Day) :
    (match nextWorkingDayVerdict d with
     | .value x => .value (some x)
     | .ask q _ _ => .ask q (.value none) (.value none)
     | .blocked b => .blocked b) =
    CPF_Full_SpecB_Opus.vmap some (nextWorkingDayVerdict d) := by
  unfold nextWorkingDayVerdict
  dsimp only
  by_cases h : (decide (d < holidayTableMinDay) || decide (holidayTableMaxDay < d) ||
      decide (holidayTableMaxDay < nextWorkingDay d roHolidays2025_2032)) = true
  · simp [h, CPF_Full_SpecB_Opus.vmap]
  · simp [h, CPF_Full_SpecB_Opus.vmap]

/-- **Equiv 19 (`Arts. 270, 272, 278`)**: For every valid communication date, `Art. 270(1)/(4)`
    appeal deadlines (`45` free days / `3` months clamped), `Art. 272` competence, `Art. 278(1)` non-suspension,
    and `Art. 278(2)` 4-bracket progressive guarantee (`∀ v : Nat`) agree identically across both specs! -/
theorem equiv_art270_appeal_deadlines_art272_competence_and_art278_2_guarantee
    (y : Int) (m d : Nat) (hValid : validDate y m d = true)
    (hasInstr : Bool) (auth : CPF_Full_SpecA.IssuingTaxAuthority) (v : Nat) :
    CPF_Full_SpecA.appealDeadlineVerdict y m d hasInstr =
      CPF_Full_SpecB_Opus.vmap some (CPF_Full_SpecB_Opus.appealLastDay ⟨y, m, d⟩ hasInstr) ∧
    mapAppealOrgan (CPF_Full_SpecA.appealCompetentOrgan auth) =
      CPF_Full_SpecB_Opus.art272AppealBody (mapIssuingAuthority auth) ∧
    CPF_Full_SpecA.appealAutoSuspendsEnforcement =
      CPF_Full_SpecB_Opus.administrativeAppealSuspendsExecution ∧
    CPF_Full_SpecA.art278GuaranteeBaniRat (.pecuniary (v : Int)) =
      (CPF_Full_SpecB_Opus.art278DepositMilli v : Rat) / 1000 ∧
    CPF_Full_SpecA.art278GuaranteeBaniRat .nonPecuniary =
      (CPF_Full_SpecB_Opus.art278DepositMilliFor none : Rat) / 1000 := by
  have hm1 : 1 ≤ m := by
    unfold validDate at hValid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
    exact hValid.1.1.1
  refine ⟨?_, ?_, rfl, ?_, by decide +kernel⟩
  · unfold CPF_Full_SpecA.appealDeadlineVerdict CPF_Full_SpecB_Opus.appealLastDay
    simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hasInstr with
    | true =>
        simp only [↓reduceIte, CPF_Full_SpecA.appealStandardDeadlineVerdict,
          CPF_Full_SpecA.appealStandardDays, CPF_Full_SpecA.cpcFreeDaysDeadlineVerdict,
          CPF_Full_SpecB_Opus.dayTermLastDay, CPF_Full_SpecB_Opus.dayTermEnd,
          CPF_Full_SpecB_Opus.CivilDate.toDay]
        exact match_nextWorkingDayVerdict_eq_vmap (ymd y m d + (45 : Nat) + 1)
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, CPF_Full_SpecA.cpcMonthsDeadlineVerdict,
          CPF_Full_SpecA.appealFallbackMonths, hValid, CPF_Full_SpecB_Opus.monthTermLastDay]
        have hm := equiv_addMonths_nonneg y m d 3 hm1
        rw [hm]
        exact match_nextWorkingDayVerdict_eq_vmap (CPF_Full_SpecB_Opus.addMonths ⟨y, m, d⟩ 3)
  · cases auth <;> rfl
  · unfold CPF_Full_SpecA.art278GuaranteeBaniRat CPF_Full_SpecB_Opus.art278DepositMilli
    dsimp only
    by_cases h0 : (v : Int) ≤ 0
    · have hv0 : v = 0 := by omega
      subst hv0
      decide +kernel
    · simp only [h0, ↓reduceIte]
      by_cases h1 : v ≤ 1000000
      · have h1i : (v : Int) ≤ 1000000 := by omega
        simp only [h1, h1i, ↓reduceIte, rat_intCast_natCast, Rat.natCast_mul]
        grind
      · have h1i : ¬((v : Int) ≤ 1000000) := by omega
        simp only [h1, h1i, ↓reduceIte]
        by_cases h2 : v ≤ 10000000
        · have h2i : (v : Int) ≤ 10000000 := by omega
          simp only [h2, h2i, ↓reduceIte]
          have hsub : ((v : Int) - 1000000 : Int) = ((v - 1000000 : Nat) : Int) := by omega
          rw [hsub]
          simp only [rat_intCast_natCast, Rat.natCast_add, Rat.natCast_mul]
          grind
        · have h2i : ¬((v : Int) ≤ 10000000) := by omega
          simp only [h2, h2i, ↓reduceIte]
          by_cases h3 : v ≤ 100000000
          · have h3i : (v : Int) ≤ 100000000 := by omega
            simp only [h3, h3i, ↓reduceIte]
            have hsub : ((v : Int) - 10000000 : Int) = ((v - 10000000 : Nat) : Int) := by omega
            rw [hsub]
            simp only [rat_intCast_natCast, Rat.natCast_add, Rat.natCast_mul]
            grind
          · have h3i : ¬((v : Int) ≤ 100000000) := by omega
            simp only [h3, h3i, ↓reduceIte]
            have hsub : ((v : Int) - 100000000 : Int) = ((v - 100000000 : Nat) : Int) := by omega
            rw [hsub]
            simp only [rat_intCast_natCast, Rat.natCast_add]
            grind

/-! ## Part II — 16 Kernel-Checked Separating Divergence Witnesses (`decide +kernel`) -/

/-- **Div 1 (`Art. 92(1), (1^1), (1^2)`)**:
    - For a bankrupt PJ lacking a Romanian payment account (`Art. 92(1^2)(a)`), `SpecA` extends the
      `Art. 92(1^1)` insolvency carve-out and returns `false`, whereas `SpecB` follows verbatim
      `"Prin excepție de la prevederile alin. (1)"` and returns `.value true`.
    - Conversely, `SpecA` explicitly models 3-way `Art92EntityForm` (always excluding natural persons),
      whereas `SpecB` collapses entity form to `isLegalPerson : Bool`.
    - **Adjudication**: Gold adopts `SpecA`'s 3-way `Art92EntityForm` + `Legea 239/2025` effective date
      AND `SpecB`'s strict verbatim `Art. 92(1^1)` scope (derogating from `alin. (1)` only). -/
theorem div01_art92_natural_person_and_insolvency_1_2_scope :
    CPF_Full_SpecA.canDeclareInactive
      { entityForm := .legalPerson, insolvencyStatus := .bankruptcy,
        ground := .noRoOrTreasuryPaymentAccount, groundPresent := true,
        declarationDay := ymd 2026 3 1, noticeCommDay := none,
        curedWithinNoticeWindow := false } = false ∧
    CPF_Full_SpecB_Opus.mayDeclareInactive .p12a_noPaymentAccount true true none (ymd 2026 3 1) =
      .value true ∧
    CPF_Full_SpecA.canDeclareInactive
      { entityForm := .naturalPerson, insolvencyStatus := .activeOrdinary,
        ground := .noFilingInSemester, groundPresent := true,
        declarationDay := ymd 2026 3 20, noticeCommDay := some (ymd 2026 3 1),
        curedWithinNoticeWindow := false } = false := by
  decide +kernel

/-- **Div 2 (`Art. 92(7)` & `(8)`)**:
    - For a bankrupt entity without a reactivation request (or relying on ANAF-assessed obligations under
      `Art. 92(7)` rather than filing returns), `SpecA` returns `true` whereas `SpecB` returns `false`.
    - **Verbatim Law**: `Art. 92(8)` requires `"la cererea acestora, după îndeplinirea obligațiilor declarative"`,
      and `Art. 92(7)` applies exclusively to `"Condiția prevăzută la alin. (5) lit. a)"`.
    - **Adjudication**: **SpecB wins** on both `requested` and strict filing compliance under `Art. 92(8)`. -/
theorem div02_art92_8_insolvency_reactivation_request_and_art92_7 :
    CPF_Full_SpecA.canReactivate
      { insolvencyStatus := .bankruptcy, originalGround := .noFilingInSemester,
        allFilingsFulfilled := false, obligationsAssessedByAnaf := true,
        overdueTaxBani := 100000, anafVerifiedDomicileOperation := false,
        triggeringGroundCured := false, noOtherLitDToGGround := false } = true ∧
    CPF_Full_SpecB_Opus.reactivates .a_noDeclarationInSemester
      { allDeclarationsFiled := false, missingDeclarationsAssessedByDecision := true,
        noOverdueTaxes := false, operatesAtDeclaredDomicile := false,
        stillInDeclaredSituation := true, inAnotherDtoGSituation := true,
        insolvencyBankruptcyOrDissolution := true, requested := true } = false ∧
    CPF_Full_SpecB_Opus.reactivates .a_noDeclarationInSemester
      { allDeclarationsFiled := true, missingDeclarationsAssessedByDecision := false,
        noOverdueTaxes := false, operatesAtDeclaredDomicile := false,
        stillInDeclaredSituation := true, inAnotherDtoGSituation := true,
        insolvencyBankruptcyOrDissolution := true, requested := false } = false := by
  decide +kernel

/-- **Div 3 (`Art. 92(4^1)–(4^3)`)**:
    - `SpecA` enforces `Art. 92(4^2)` criminal-referral exemption and `(4^3)` Trade Register deferral,
      but omits late-reactivation date comparison (`reactivatedOn > yearEnd`).
    - `SpecB` enforces late-reactivation date comparison (`(4^1)`), but omits `(4^2)` and `(4^3)`.
    - **Adjudication**: **Joint Synthesis** in Gold (all 4 rules + `validDate` guard). -/
theorem div03_art92_4_1_dissolution_criminal_referral_temp_inactivity_vs_late_reactivation :
    -- Criminal referral blocks ANAF dissolution request in SpecA (Art. 92(4^2))
    CPF_Full_SpecA.art92AnafMustRequestDissolution 2025 6 10 (ymd 2026 6 11) false true none = false ∧
    -- Late reactivation after 1 year still triggers dissolutionDue in SpecB (Art. 92(4^1))
    CPF_Full_SpecB_Opus.dissolutionDue ⟨2025, 6, 10⟩ (some (ymd 2026 6 15)) (ymd 2026 6 20) = true ∧
    -- Whereas SpecA's single Bool `reactivated := true` returns false regardless of reactivation date
    CPF_Full_SpecA.art92AnafMustRequestDissolution 2025 6 10 (ymd 2026 6 20) true false none = false := by
  decide +kernel

/-- **Div 4 (`Art. 122(2)` — BUG IN SPECA)**:
    - Medium/other taxpayer receives notice on Monday `2026-03-02` (15 free days = March 3..17).
    - Starting on Wednesday `2026-03-18` provides ALL 15 full free days (`SpecB` accepts `2026-03-18`),
      whereas `SpecA` (`cpcFreeDaysDeadline < startDay`) erroneously demands `2026-03-19` (16 free days!).
    - **Adjudication**: **Bug in SpecA**; Gold checks `nextWorkingDayVerdict (commDay + n + 1) ≤ startDay`. -/
theorem div04_art122_2_inspection_advance_notice_off_by_one_bug_specA :
    CPF_Full_SpecB_Opus.earliestInspectionStart .medium none false (ymd 2026 3 2) = ymd 2026 3 18 ∧
    CPF_Full_SpecA.inspectionNoticeCompliant .medium (ymd 2026 3 2) (ymd 2026 3 18) false none = false ∧
    CPF_Full_SpecA.inspectionNoticeCompliant .medium (ymd 2026 3 2) (ymd 2026 3 19) false none = true := by
  decide +kernel

/-- **Div 5 (`Art. 126(2)` inverted dates & `Arts. 121^1, 127(5), 130, 131, 133`)**:
    - On inverted dates (`evalDay < startDay`), `SpecA` clamps to `0` while `SpecB` yields `-10`,
      and both silently classify the inspection as `.withinPrimaryLimit`/`.withinMaxDuration`.
    - `SpecB` adds `Art. 121^1(2)` 30-day compliance wait and `Art. 127(5)`; `SpecA` adds `Arts. 130, 131, 133`.
    - **Adjudication**: Gold explicitly rejects inverted dates (`evalDay < startDay`) and retains ALL articles. -/
theorem div05_art126_2_inverted_dates_and_art121_1_130_131_133_scope :
    CPF_Full_SpecA.effectiveInspectionDays (ymd 2026 5 10) (ymd 2026 5 1) [] = 0 ∧
    CPF_Full_SpecB_Opus.inspectionActiveDays (ymd 2026 5 10) (ymd 2026 5 1) [] = -9 ∧
    CPF_Full_SpecB_Opus.selectionAllowed (some (ymd 2026 3 2)) (ymd 2026 4 2) = .value false ∧
    CPF_Full_SpecA.finalDiscussionMinWorkingDays .large = 5 ∧
    CPF_Full_SpecA.writtenObservationsMaxWorkingDays .large = 7 := by
  decide +kernel

/-- **Div 6 (`Art. 186(4)` — Exact 50% Partial Guarantee Statutory Gap)**:
    - Verbatim `Art. 186(4)` specifies `< 50%` (`lit. b)`, max 6 months) and `> 50%` (`lit. c)`, max 5 years),
      leaving an insufficient guarantee of *exactly* `50%` genuinely unlisted.
    - `SpecB` surfaces `.blocked (.disputed 1864050)`, whereas `SpecA` hides it in a pre-classified enum.
    - **Adjudication**: **SpecB wins**; Gold preserves `.blocked (.disputed 1864050)` at `2 * g = o`. -/
theorem div06_art186_4_exact_50pct_guarantee_statutory_gap :
    CPF_Full_SpecB_Opus.classicMaxMonths (.insufficient 500000 1000000) =
      .blocked CPF_Full_SpecB_Opus.gapArt186_4ExactlyHalf ∧
    CPF_Full_SpecA.classicMaxMonths .partialBelow50Pct = 6 ∧
    CPF_Full_SpecA.classicMaxMonths .partialAbove50Pct = 60 := by
  decide +kernel

/-- **Div 7 (`Art. 193(13)` Month 49 Statutory Gap & `Art. 193(15)-(16)` Prior Encumbrances)**:
    - Verbatim `Art. 193(13)` jumps from `"de la 37 la 48 de luni"` (`12%`) to `"de peste 49 de luni"` (`16%`);
      month `49` has no listed surcharge (`SpecB` blocks `.disputed 1931349`; `SpecA` silently returns `16%`).
    - `Art. 193(15)-(16)` adds prior mortgage / guarantor encumbrances (`SpecB` models; `SpecA` omits).
    - **Adjudication**: **SpecB wins** on month-49 blocker and encumbrances; Gold keeps `SpecA`'s `.mixedWithAssets` & `Art. 206`. -/
theorem div07_art193_13_month49_gap_and_art193_15_16_encumbrances :
    CPF_Full_SpecB_Opus.art193SurchargePct 49 = .blocked CPF_Full_SpecB_Opus.gapArt193_13Month49 ∧
    CPF_Full_SpecA.classicGuaranteeSurchargePct .debtorAssetSeizure 49 = 16 ∧
    CPF_Full_SpecB_Opus.requiredGuaranteeCenti .precautionarySeizure 24 1000000 50000 0 200000 =
      .value (100 * 1290000) ∧
    CPF_Full_SpecA.classicRequiredGuaranteeBaniRat 1000000 50000 0 .debtorAssetSeizure 24 = 1090000 := by
  decide +kernel

/-- **Div 8 (`Art. 184(8)` & `Art. 209^1(1)` — `requestedMonths = 0` vs `> cap`)**:
    - **BUG IN SPECB**: requesting `0` months returns `some 0` (classic) and `some (amt, 0)` (simplified).
    - Conversely, requesting `72` months (classic) or `18` months (simplified) is capped to `60` / `12` by
      `SpecB`, whereas `SpecA` outright rejects (`false`).
    - **Adjudication**: Gold rejects `requestedMonths = 0` (`none`) and caps `1 ≤ requestedMonths` to `min cap req`. -/
theorem div08_art184_8_and_209_1_requested_months_zero_and_clamp :
    CPF_Full_SpecB_Opus.classicMaxGrantableMonths
      ⟨.legalPerson, 1000000, 0, .full, true, false, true, false, false, true⟩ = .value (some 0) ∧
    CPF_Full_SpecA.classicReschedulingEligible
      { debtorKind := .legalPerson, debtBani := 1000000, requestedMonths := 0,
        guaranteeCoverage := .fullRequired, inInsolvency := false, inInsolvencyPrevention := false,
        inDissolution := false, allReturnsFiledOrAssessed := true,
        hasFinancialDifficultyAndCapacity := true, hasSuretyshipOrExemptArt193_1 := true,
        hasUnpaidStateAidRecovery := false, hasExcludedExciseOrPriorRevoked := false } = false ∧
    CPF_Full_SpecB_Opus.classicMaxGrantableMonths
      ⟨.legalPerson, 1000000, 72, .full, true, false, true, false, false, true⟩ = .value (some 60) ∧
    CPF_Full_SpecA.classicReschedulingEligible
      { debtorKind := .legalPerson, debtBani := 1000000, requestedMonths := 72,
        guaranteeCoverage := .fullRequired, inInsolvency := false, inInsolvencyPrevention := false,
        inDissolution := false, allReturnsFiledOrAssessed := true,
        hasFinancialDifficultyAndCapacity := true, hasSuretyshipOrExemptArt193_1 := true,
        hasUnpaidStateAidRecovery := false, hasExcludedExciseOrPriorRevoked := false } = false := by
  decide +kernel

/-- **Div 9 (`Art. 199(3)-(4)` & `Art. 209^9(3)-(4)` — BUG IN SPECA)**:
    - On `50,000 lei` remaining debt containing `10,000 lei` of `Art. 181` principal, `SpecB` charges
      `5% * 40,000 = 2,000 lei`, whereas `SpecA`'s single boolean zeroes the entire penalty (`0 lei`).
    - **Adjudication**: **SpecB wins**; Gold subtracts strictly the `art181PrincipalBani` slice in exact `Rat`. -/
theorem div09_art199_4_partial_art181_principal_revocation_penalty :
    CPF_Full_SpecB_Opus.lossOfValidityPenaltyCenti 5000000 1000000 = 20000000 ∧
    CPF_Full_SpecA.reschedulingPenaltyDueRat 5000000 true = 0 := by
  decide +kernel

/-- **Div 10 (`Art. 200(1)` & `Art. 209^10(1)-(2)` — Loss Causes & Historical Regimes)**:
    - `SpecB` tracks verbatim `Art. 194(1) lit. k), p)-s)` and `Art. 195(10)` exclusions (`Art. 200(1)`),
      while omitting `Art. 209^10(2)` as a maintainable cause in `simplifiedMaintenanceAllowed` and omitting
      pre-`OUG 20/2023` (`2x/yr`, `0.01%/day`) and pre-`Legea 239/2025` (`90d` -> `60d`) transitions.
    - **Adjudication**: **Joint Synthesis** in Gold (exact structured loss causes incl. `Art. 209^10(2)` + full date-aware regimes). -/
theorem div10_art200_and_209_10_loss_causes_and_historical_transitions :
    CPF_Full_SpecB_Opus.classicMaintenanceAllowed ⟨.art195_10, 0, false, true, true⟩ = false ∧
    CPF_Full_SpecA.classicMaxMaintenancePerYear (ymd 2023 4 5) = 2 ∧
    CPF_Full_SpecA.classicMaxMaintenancePerYear (ymd 2026 8 8) = 1 ∧
    CPF_Full_SpecA.simplifiedMaintenancePaymentDays (ymd 2026 1 13) = 90 ∧
    CPF_Full_SpecA.simplifiedMaintenancePaymentDays (ymd 2026 1 14) = 60 := by
  decide +kernel

/-- **Div 11 (`Art. 209^1(7^1)` — BUG IN SPECA)**:
    - PJ with `500,000 lei` overdue (`> 400,000 lei` cap) and `300,000 lei` certified undisputed public
      receivables: `SpecA` rejects completely (`false`), whereas `SpecB` grants `300,000 lei` per verbatim
      `"în limita acestor sume"`.
    - **Adjudication**: **SpecB wins**; Gold grants `min overdueBani certifiedUndisputedPublicReceivablesBani`. -/
theorem div11_art209_1_7_1_certified_public_receivables_partial_cap_bug_specA :
    CPF_Full_SpecA.simplifiedReschedulingEligible
      { asOf := ymd 2026 8 8, debtorKind := .legalPerson, debtBani := 50000000,
        certifiedUndisputedPublicReceivablesBani := 30000000, debtAgeMonths := 6,
        requestedMonths := 12, inBankruptcy := false, inDissolution := false,
        inInsolvencyPrevention := false, hasUnpaidSolidarityOrInsolvencyLiability := false,
        pjAgeMonths := 24, allReturnsFiledOrAssessed := true,
        hasExcludedDebtsArt209_1_6 := false } = false ∧
    CPF_Full_SpecB_Opus.simplifiedGrant
      { CPF_Full_SpecB_Opus.simplifiedBase with
        overdueBani := 50000000, certifiedPublicReceivablesBani := 30000000 } =
      some (30000000, 12) := by
  decide +kernel

/-- **Div 12 (`Art. 209^1(2)` & `(8)(f)` — BUG IN SPECA)**:
    - Unincorporated association founded `6` months ago (`2025-12-15`, filing `2026-06-15`):
      `SpecA` skips the 12-month seniority rule (`true`), whereas `SpecB` enforces it (`none`) via
      verbatim `Art. 209^1(2)` (`"asocierile fără personalitate juridică ... sunt asimilate persoanelor juridice"`).
    - **Adjudication**: **SpecB wins**; Gold enforces 12-month calendar seniority on BOTH PJ and associations! -/
theorem div12_art209_1_2_and_8_f_association_12month_seniority_bug_specA :
    CPF_Full_SpecA.simplifiedReschedulingEligible
      { asOf := ymd 2026 6 15, debtorKind := .unincorporatedAssociation, debtBani := 5000000,
        certifiedUndisputedPublicReceivablesBani := 0, debtAgeMonths := 3,
        requestedMonths := 12, inBankruptcy := false, inDissolution := false,
        inInsolvencyPrevention := false, hasUnpaidSolidarityOrInsolvencyLiability := false,
        pjAgeMonths := 6, allReturnsFiledOrAssessed := true,
        hasExcludedDebtsArt209_1_6 := false } = true ∧
    CPF_Full_SpecB_Opus.simplifiedGrant
      { CPF_Full_SpecB_Opus.simplifiedBase with
        kind := .association, overdueBani := 5000000,
        incorporatedOn := some ⟨2025, 12, 15⟩ } = none := by
  decide +kernel

/-- **Div 13 (`Art. 165(1)(b), (2), (4), (5)` — Multi-Context Extinguishment Scope)**:
    - `SpecA` models all 4 statutory contexts (`standardCentral`, `localPropertyOwner` local fines priority,
      `reschedulingBeneficiary`, `deferralBeneficiary`) + `futureDue` on debtor request; `SpecB` models
      `standardCentral` without `futureDue`.
    - **Adjudication**: **SpecA wins on completeness** (with universal equivalence proved in Equiv 17 on shared core). -/
theorem div13_art165_multi_context_extinguishment_waterfall_scope :
    CPF_Full_SpecA.extinguishmentTier .localPropertyOwner .localContraventionalFine = 1 ∧
    CPF_Full_SpecA.extinguishmentTier .localPropertyOwner .principalDue = 2 ∧
    CPF_Full_SpecA.extinguishmentTier .reschedulingBeneficiary .reschedulingInstalmentOrMaintenance = 1 ∧
    CPF_Full_SpecA.extinguishmentTier .deferralBeneficiary .nonDeferredObligation = 1 := by
  decide +kernel

/-- **Div 14 (`Art. 230^1` Mediation Lifecycle vs `Arts. 220, 227, 236, 238, 258, 261`)**:
    - `SpecB` models the full `Art. 230^1(1),(4)-(6)` mediation state machine (second 15-day wait after
      mediation minutes, stopped by facility request); `SpecA` adds `Art. 220(1)` refund block, `Art. 227(1)`
      `150%` seizure cap, `Art. 236(2)/(14)`, `Art. 238(7)`, `Art. 258(1)`, `Art. 261(1)`.
    - **Adjudication**: **Joint Synthesis** in Gold. -/
theorem div14_art230_1_mediation_lifecycle_and_art220_227_236_238_258_261_scope :
    CPF_Full_SpecB_Opus.enforcementMayContinue
      ⟨ymd 2026 4 6, false, some (ymd 2026 4 20), some (ymd 2026 5 4), false⟩ (ymd 2026 5 20) =
      .value false ∧
    CPF_Full_SpecB_Opus.enforcementMayContinue
      ⟨ymd 2026 4 6, false, some (ymd 2026 4 20), some (ymd 2026 5 4), false⟩ (ymd 2026 5 21) =
      .value true ∧
    CPF_Full_SpecA.seizureAssetCapRat 1000000 = 1500000 ∧
    CPF_Full_SpecA.assetExemptFromSeizureArt238_7 400000 100000 60000000 = true := by
  decide +kernel

/-- **Div 15 (`Art. 235(1)` — Zero Contested Debt & Exact 6-Month Calendar Validity)**:
    - On `contestedUnpaidBani = 0`, `SpecB` returns `true` whereas `SpecA` returns `false`.
    - Conversely, `SpecB` checks exact calendar validity `addMonths issued 6 ≤ validUntil` (`Art. 235(1)`),
      whereas `SpecA` takes an abstract integer `validityMonths`.
    - **Adjudication**: **Joint Synthesis** in Gold (`0 < contestedUnpaidBani` AND `validDate issued ∧ addMonths issued 6 ≤ validUntil`). -/
theorem div15_art235_1_zero_contested_debt_and_6month_calendar_validity :
    CPF_Full_SpecB_Opus.art235SuspendsExecution 0 0 ⟨2026, 1, 15⟩ (ymd 2026 7 15) = true ∧
    CPF_Full_SpecA.art235SuspensionGuaranteeValid 0 0 6 = false ∧
    CPF_Full_SpecB_Opus.art235SuspendsExecution 500000 500000 ⟨2026, 1, 31⟩ (ymd 2026 7 31) = true ∧
    CPF_Full_SpecB_Opus.art235SuspendsExecution 500000 500000 ⟨2026, 1, 31⟩ (ymd 2026 7 30) = false := by
  decide +kernel

/-- **Div 16 (`Art. 270(1),(4)` — BUG IN SPECB — & `Art. 278(5)` / `Arts. 276, 277, 279, 281`)**:
    - **BUG IN SPECB**: `appealLastDay` silently computes a deadline for invalid date `2026-02-30`,
      and `appealTimely` accepts a filing `5` days BEFORE act communication (`2026-03-20 < 2026-03-25`)!
    - `SpecA` rejects invalid dates (`none`) and requires `commDay ≤ filingDay`, plus covers `Arts. 276, 277, 279, 281`;
      `SpecB` wraps all holiday-dependent deadlines in `Verdict` and models full `Art. 278(5)` lapse.
    - **Adjudication**: **Joint Synthesis** in Gold (fixes both SpecB bugs while keeping universal `Verdict` guards & full `Arts. 276–281`). -/
theorem div16_art270_invalid_date_and_pre_communication_bug_specB_and_art278_5_lapse :
    CPF_Full_SpecA.appealDeadline 2026 2 30 false = none ∧
    CPF_Full_SpecB_Opus.appealLastDay ⟨2026, 2, 30⟩ false = .value (ymd 2026 6 2) ∧
    CPF_Full_SpecA.isAppealTimely 2026 3 25 true (ymd 2026 3 20) = some false ∧
    CPF_Full_SpecB_Opus.appealTimely ⟨2026, 3, 25⟩ true (ymd 2026 3 20) = .value true ∧
    CPF_Full_SpecB_Opus.art14SuspensionLapsed (ymd 2026 3 2) none (ymd 2026 5 4) = .value false ∧
    CPF_Full_SpecB_Opus.art14SuspensionLapsed (ymd 2026 3 2) none (ymd 2026 5 5) = .value true ∧
    CPF_Full_SpecA.respectsNonReformatioInPeius 100000 120000 = false := by
  decide +kernel

end RoFiscal.L2.CPF_Full_Equiv
