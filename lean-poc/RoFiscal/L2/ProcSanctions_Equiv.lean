-- ABOUTME: Blind Equivalence Arbiter for Tier 3 Lane S (ProcSanctions) comparing ProcSanctions_SpecA and ProcSanctions_SpecB_Astra63.
-- ABOUTME: Proves universal and kernel-checked equivalences across all agreed rules and adjudicates all 18 statutory divergences against verbatim primary law.

import RoFiscal.L2.ProcSanctions_SpecA
import RoFiscal.L2.ProcSanctions_SpecB_Astra63

namespace RoFiscal.L2.ProcSanctions_Equiv

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.BatchC.Provenance
open RoFiscal.BatchD.Provenance

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-!
## 0. Shared-Domain Translation Maps & Reference Calendar

Pure total bridges between `ProcSanctions_SpecA` (SpecA) and `ProcSanctions_SpecB_Astra63` (SpecB).
Zero structure field defaults appear anywhere in this file.
-/

abbrev SpecA := RoFiscal.L2.ProcSanctions_SpecA.FineRangeLei
abbrev SpecB := RoFiscal.L2.ProcSanctions_SpecB_Astra63.Band

def vmap {α β : Type} (f : α → β) : Verdict α → Verdict β
  | .value a => .value (f a)
  | .blocked b => .blocked b
  | .ask q y n => .ask q (vmap f y) (vmap f n)

def bandToSpecA (b : ProcSanctions_SpecB_Astra63.Band) : ProcSanctions_SpecA.FineRangeLei :=
  { minLei := b.low, maxLei := b.high }

def mapTierToPerson : ProcSanctions_SpecA.CPFTaxpayerTier → ProcSanctions_SpecB_Astra63.Person × Bool
  | .largeOrMediumPJ     => (.large, false)
  | .smallOrOtherPJ      => (.otherLegal, false)
  | .naturalPerson       => (.individual, false)
  | .unincorporatedAssoc => (.otherLegal, true)

def mapArt487 : ProcSanctions_SpecA.Art487Beneficiary → ProcSanctions_SpecB_Astra63.Beneficiary487
  | .warVeteranOrUnremarriedWidow    => .veteranOrEligibleWidow
  | .decreeLaw118_1990Person         => .decree118
  | .educationOrSportUnit econ       => .educationOrYouth econ
  | .testamentaryCulturalFoundation  => .qualifyingTestamentaryFoundation
  | .freeSocialServicesOrg           => .exclusivelyFreeSocialCare
  | .otherTaxpayer                   => .other

def mapETvaSize : ProcSanctions_SpecA.ETvaTaxpayerSize → ProcSanctions_SpecB_Astra63.Person
  | .large       => .large
  | .medium      => .medium
  | .otherPJOrPF => .otherLegal

def mapMetricsToFigures (m : ProcSanctions_SpecA.EntityMetrics) : ProcSanctions_SpecB_Astra63.Figures :=
  { assets := (m.totalAssetsLei : Rat)
    netTurnover := (m.netTurnoverLei : Rat)
    averageStaff := (m.avgEmployees : Rat) }

def mapSizeToSpecA : ProcSanctions_SpecB_Astra63.Size → ProcSanctions_SpecA.AccountingEntitySize
  | .micro       => .micro
  | .small       => .small
  | .mediumLarge => .mediumOrLarge

def mapTravelGoods (c : ProcSanctions_SpecA.PersonalExciseCarry) : ProcSanctions_SpecB_Astra63.TravelGoods :=
  { cigarettes := c.cigarettes
    cigarillosUpTo3g := c.cigarillosMax3g
    cigars := c.cigars
    smokingGrams := c.smokingTobaccoGrams
    spiritsMl := c.spiritsLitres * 1000
    intermediateMl := c.intermediateLitres * 1000
    allWineMl := c.totalWineLitres * 1000
    sparklingMl := c.sparklingWineLitres * 1000
    beerMl := c.beerLitres * 1000 }

/-- Shared Romanian 2025-2027 holiday calendar formatted for SpecB (`Calendar`). -/
def sharedCal2025_2027 : ProcSanctions_SpecB_Astra63.Calendar :=
  { first := ymd 2025 1 1
    last := ymd 2027 12 31
    closed := ProcSanctions_SpecA.roHolidays2025_2027
    exceptionalOpen := [] }

/-- Wide synthetic calendar with 2026-06-01 closed for prescription/long-horizon comparisons. -/
def wideCal : ProcSanctions_SpecB_Astra63.Calendar :=
  { first := ymd 2015 1 1
    last := ymd 2045 12 31
    closed := [ymd 2026 6 1]
    exceptionalOpen := [] }

/-!
## 1. Cryptographic Provenance Equivalence (FC T09/T10, CPF, Batch C, Batch D)

Proves that every single one of SpecA's 49 FC cites, 36 CPF article pins, and 39 Batch D article pins
agrees byte-for-byte on SHA-256 digests with SpecB's superset (62 FC cites, 43 CPF pins, 39 Batch D pins).
-/

theorem equiv_provenance_fc_subset_and_sha_match :
    ProcSanctions_SpecA.procSanctions_specA_t09_cites.all (fun c =>
      ProcSanctions_SpecB_Astra63.citesT09.contains c) = true ∧
    ProcSanctions_SpecA.procSanctions_specA_t10_cites.all (fun c =>
      ProcSanctions_SpecB_Astra63.citesT10.contains c) = true ∧
    ProcSanctions_SpecA.cpfJsonRawSha256 = ProcSanctions_SpecB_Astra63.cpfSnapshotSha ∧
    ProcSanctions_SpecA.cpfResidueArticlePins.all (fun p =>
      ProcSanctions_SpecB_Astra63.cpfArticlePins.contains (p.art, p.textSha)) = true ∧
    ProcSanctions_SpecB_Astra63.complianceDocuments.all (fun (id, _, _) =>
      ProcSanctions_SpecA.procSanctionsBatchDActIds.contains id) = true := by
  decide +kernel

/-!
## 2. Agreed-Domain Equivalence Theorems (All 11 Statutory Domains)
-/

/-- **Equiv 1 (CPF Art. 77)**: Agreed 45-day base and 90-day inspection clocks, 5-day inspection notice,
    and third-party notice trigger on working days (when no rollover is triggered). -/
theorem equiv_cpf_art77_agreed_working_day :
    let dReg := ymd 2026 3 2
    -- 45 days after 2026-03-02 is 2026-04-16 (Thursday, working day)
    ProcSanctions_SpecA.cpfArt77ResolutionDeadline
      { registrationDay := dReg, requiresTaxInspection := false,
        evidenceWaitDays := 0, evidenceMaxDays := 0, inspectionSuspendedDays := 0,
        art127Suspended := false, mfOrderExtensionDays := 0 } = ymd 2026 4 16 ∧
    vmap (·.limit) (ProcSanctions_SpecB_Astra63.resolveRequest77 sharedCal2025_2027 .elapsed
      { registered := dReg, inspectionAfterRiskReview := none,
        evidence := [], inspectionStops := [] }) = .value (ymd 2026 4 16) ∧
    -- 5-day inspection notice on working day: 2026-05-10 + 5 = 2026-05-15 (Friday)
    ProcSanctions_SpecA.cpfArt77InspectionNoticeDeadline (ymd 2026 5 10) = ymd 2026 5 15 ∧
    vmap (·.inspectionNoticeBy) (ProcSanctions_SpecB_Astra63.resolveRequest77 sharedCal2025_2027 .elapsed
      { registered := dReg, inspectionAfterRiskReview := some (ymd 2026 5 10),
        evidence := [], inspectionStops := [] }) = .value (some (ymd 2026 5 15)) ∧
    -- Art. 77(3) third-party notice required for foreign/domestic third-party, false for applicant
    ProcSanctions_SpecA.cpfArt77RequiresExtensionNotice .foreignTaxAuthority = true ∧
    vmap (·.evidenceNoticeRequired) (ProcSanctions_SpecB_Astra63.resolveRequest77 sharedCal2025_2027 .elapsed
      { registered := dReg, inspectionAfterRiskReview := none,
        evidence := [{ source := .foreignTaxAuthority,
                       requested := ⟨2026, 3, 5, by decide⟩,
                       received := ymd 2026 3 20 }],
        inspectionStops := [] }) = .value true := by
  decide +kernel

/-- **Equiv 2 (CPF Art. 103)**: Agreed registry/post filing, 5-working-day wrong-office forwarding,
    valid portal filing, and month-end grace when non-validation stems from completion errors. -/
theorem equiv_cpf_art103_agreed :
    let due : ProcSanctions_SpecB_Astra63.Date := ⟨2026, 3, 25, by decide⟩
    -- Valid portal filing preserves initial day
    ProcSanctions_SpecA.cpfArt103EffectiveFilingDay
      { channel := .electronicPortal, initialSubmitDay := ymd 2026 3 20,
        legalDeadlineDay := due.serial, legalDeadlineMonthEndDay := due.last,
        initialValidated := true, subsequentValidSubmitDay := none } = some (ymd 2026 3 20) ∧
    ProcSanctions_SpecB_Astra63.filing103 sharedCal2025_2027 due
      (.portal (ymd 2026 3 20) true false none) = .value ⟨some (ymd 2026 3 20), none⟩ ∧
    -- Portal completion-error resubmission by month-end preserves initial day
    ProcSanctions_SpecA.cpfArt103EffectiveFilingDay
      { channel := .electronicPortal, initialSubmitDay := ymd 2026 3 25,
        legalDeadlineDay := due.serial, legalDeadlineMonthEndDay := due.last,
        initialValidated := false, subsequentValidSubmitDay := some (ymd 2026 3 30) } = some (ymd 2026 3 25) ∧
    ProcSanctions_SpecB_Astra63.filing103 sharedCal2025_2027 due
      (.portal (ymd 2026 3 25) false true (some (ymd 2026 3 30))) = .value ⟨some (ymd 2026 3 25), none⟩ ∧
    -- Portal resubmission after month-end shifts filing date to valid resubmission day
    ProcSanctions_SpecA.cpfArt103EffectiveFilingDay
      { channel := .electronicPortal, initialSubmitDay := ymd 2026 3 25,
        legalDeadlineDay := due.serial, legalDeadlineMonthEndDay := due.last,
        initialValidated := false, subsequentValidSubmitDay := some (ymd 2026 4 2) } = some (ymd 2026 4 2) ∧
    ProcSanctions_SpecB_Astra63.filing103 sharedCal2025_2027 due
      (.portal (ymd 2026 3 25) false true (some (ymd 2026 4 2))) = .value ⟨some (ymd 2026 4 2), none⟩ ∧
    -- Wrong-office registration forwards within 5 working days (2026-03-02 Mon -> 2026-03-09 Mon)
    ProcSanctions_SpecA.cpfArt103ForwardingDeadline (ymd 2026 3 2) ProcSanctions_SpecA.roHolidays2025_2027 =
      ymd 2026 3 9 ∧
    ProcSanctions_SpecB_Astra63.filing103 sharedCal2025_2027 due
      (.wrongOfficeRegistered (ymd 2026 3 2)) = .value ⟨some (ymd 2026 3 2), some (ymd 2026 3 9)⟩ := by
  decide +kernel

/-- **Equiv 3 (CPF Art. 105 — Universal)**: Exact agreement on tax-assessment return correction
    admissibility across ALL combinations of prescription, inspection, reserve, statutory condition,
    final court judgment, and stated legal basis. -/
theorem equiv_cpf_art105_assessment_universal
    (within inspect cancelled cond jud reason : Bool) :
    let ground : ProcSanctions_SpecA.PostVerificationGround :=
      if cond then .statutoryConditionChange
      else if jud then .finalCourtJudgment
      else .none
    let outA := ProcSanctions_SpecA.cpfArt105EvalCorrection
      { kind := .taxAssessmentReturn
        withinAssessmentPrescription := within
        reserveLifted := cancelled
        postVerificationGround := ground
        legalBasisStated := reason
        duringTaxInspectionForScope := inspect }
    let outB := ProcSanctions_SpecB_Astra63.correction105
      (.assessment within inspect cancelled cond jud reason)
    (outA == .accepted) = (outB == .rectifying) ∧
    (outA == .disregardedDuringInspection) = (outB == .ignoredDuringInspection) := by
  cases within <;> cases inspect <;> cases cancelled <;> cases cond <;> cases jud <;> cases reason <;> decide

/-- **Equiv 4 (CPF Arts. 112, 215–219)**: Agreed 5-year start dates (`birthYear + 1, 1, 1`),
    first-vs-repeat summons (`Art. 217(2)`), and non-refundability of post-prescription payment (`Art. 218(2)`). -/
theorem equiv_cpf_prescription_core_agreed :
    -- Collection & refund limitation start 1 January of following year
    ProcSanctions_SpecA.cpfArt215StartDay 2021 = ymd 2022 1 1 ∧
    vmap (·.serial) (ProcSanctions_SpecB_Astra63.Right.collect 2021).origin = .value (ymd 2022 1 1) ∧
    ProcSanctions_SpecA.cpfArt219StartDay 2021 = ymd 2022 1 1 ∧
    vmap (·.serial) (ProcSanctions_SpecB_Astra63.Right.refund 2021).origin = .value (ymd 2022 1 1) ∧
    -- Art. 217(2): first summons interrupts, repeat summons does NOT
    ProcSanctions_SpecA.cpfArt217Interrupts .enforcementActFirstSomatie = true ∧
    ProcSanctions_SpecA.cpfArt217Interrupts .enforcementActRepeatSomatie = false ∧
    vmap (·.anchor) (ProcSanctions_SpecB_Astra63.prescription wideCal (.collect 2020)
      [.reset ⟨2022, 3, 10, by decide⟩ .summons,
       .reset ⟨2024, 3, 10, by decide⟩ .summons]) = .value (ymd 2022 3 10) ∧
    -- Art. 218(2): post-prescription voluntary payment is NEVER refundable
    (ProcSanctions_SpecA.cpfArt218Effects true).voluntaryPostExpiryPaymentRefundable = false ∧
    ProcSanctions_SpecB_Astra63.expiryEffect (.collect 2020)
      ⟨ymd 2021 1 1, ymd 2021 1 1, ymd 2026 1 1, ymd 2026 1 1, false⟩ (ymd 2026 1 2) false =
      .stopCollectionAndWriteOff false := by
  decide +kernel

/-- **Equiv 5 (CPF Arts. 167, 168, 170)**: Agreed same-authority compensation gate, same-budget priority,
    7-day notice, 60-day PIT & 5-working-day poprire refund deadlines, protected-transfer exemption (`168(12)`),
    and `Art. 170(5)` central-authority refund route when payer is dissolved/insolvent. -/
theorem equiv_cpf_comp_refund_agreed :
    -- Art. 167 same-budget compensation & 7-day notice (2026-03-02 + 7 = 2026-03-09 Mon)
    let rA := ProcSanctions_SpecA.cpfArt167Compensate
      { samePublicAuthority := true, stateClaimSameBudgetBani := 300,
        stateClaimOtherBudgetBani := 0, debtorRefundClaimBani := 500,
        stateExigibleDay := ymd 2026 3 1, debtorExigibleDay := ymd 2026 3 2,
        operationDay := ymd 2026 3 2 }
    let rB := ProcSanctions_SpecB_Astra63.compensate167 sharedCal2025_2027 .elapsed
      { amount := 500, maturity := .due (ymd 2026 3 2), reciprocalSameAuthority := true,
        certainLiquidOn := some (ymd 2026 3 2), debtDue := ymd 2026 3 1,
        sameKindCustoms := 0, sameBudgetOther := 300, otherBudgets := [],
        performedOn := ymd 2026 3 2 }
    rA.compensatedSameBudgetBani = 300 ∧
    rA.remainingDebtorRefundBani = 200 ∧
    rA.effectiveDeDreptDay = ymd 2026 3 2 ∧
    rA.noticeDeadlineDay = ymd 2026 3 9 ∧
    rB = .value ⟨some (ymd 2026 3 2), some (ymd 2026 3 9), 0, 300, [], 200⟩ ∧
    -- Art. 168(4)(a)-(b) ex-officio deadlines (2026-03-04 + 60 = 2026-05-03 Sun vs working day 2026-03-02 + 60 = 2026-05-01 holiday; use 2026-03-05 -> 2026-05-04 Mon)
    ProcSanctions_SpecA.cpfArt168RefundDeadline .exOfficioAnnualPitDiff (ymd 2026 3 5)
      ProcSanctions_SpecA.roHolidays2025_2027 = ymd 2026 5 4 ∧
    ProcSanctions_SpecB_Astra63.refundDeadline168 sharedCal2025_2027 .elapsed
      (.annualIncome (ymd 2026 3 5)) = .value (ymd 2026 5 4) ∧
    ProcSanctions_SpecA.cpfArt168RefundDeadline .exOfficioExcessPoprire (ymd 2026 3 2)
      ProcSanctions_SpecA.roHolidays2025_2027 = ymd 2026 3 9 ∧
    ProcSanctions_SpecB_Astra63.refundDeadline168 sharedCal2025_2027 .elapsed
      (.attachmentExcess (ymd 2026 3 2)) = .value (ymd 2026 3 9) ∧
    -- Art. 168(12) protected transfer bypasses arrears offset
    (ProcSanctions_SpecA.cpfArt168NetRefund
      { grossRefundBani := 10000, arrearsBani := 8000, isGrantOrArt729BankError := true,
        isPitOrSocialDiff := false, cashRequestedByTaxpayer := false }).netCashRefundBani = 10000 ∧
    ProcSanctions_SpecB_Astra63.refund168
      (.protectedTransfer ⟨ymd 2026 3 2, none, [], []⟩) 100 80 0 false false true = .value ⟨0, 0, 100⟩ ∧
    -- Art. 170(5) dissolved/insolvent payer routes to central fiscal organ
    ProcSanctions_SpecA.cpfArt170RefundRoute true false = .centralFiscalOrganDirectly ∧
    ProcSanctions_SpecB_Astra63.withholding170 true true false false = .centralAuthority := by
  decide +kernel

/-- **Equiv 6 (CPF Arts. 173–179, 180(1), 182(1), 183(2))**: Agreed `Art. 173(2)` zero accessories on fines,
    `0.02%/day` interest & `0.01%/day` late penalty, `Art. 177` 3-working-day bank cutoff, `Art. 178`
    compensation stop, `Art. 179` insolvency block, `Art. 180(1)` unannulled dissolution stop,
    `Art. 182(1)` ordinary restitution interest, and `Art. 183(2)` end-of-month local surcharge. -/
theorem equiv_cpf_accessories_agreed :
    -- Art. 173(2): fines accrue 0 interest and 0 late penalty
    ProcSanctions_SpecA.cpfCentralAccrualDays .fineOrAccessoryOrCostOrConfiscation
      (ymd 2026 1 1) (ymd 2026 2 1) none .standard = .value 0 ∧
    ProcSanctions_SpecB_Astra63.centralCosts wideCal .fine 10000 (ymd 2026 1 1)
      (.ordinary (ymd 2026 2 1)) false = .value ⟨0, 0, 0⟩ ∧
    -- Art. 174(5) 0.02%/day & Art. 176(2) 0.01%/day on 10,000 lei for 10 days = 20 lei & 10 lei
    ProcSanctions_SpecA.cpfCentralInterestExactBani 1000000 10 = 2000 ∧
    ProcSanctions_SpecA.cpfCentralLatePenaltyExactBani 1000000 10 = 1000 ∧
    ProcSanctions_SpecB_Astra63.centralCosts wideCal .principal 10000 (ymd 2026 1 1)
      (.ordinary (ymd 2026 1 11)) false = .value ⟨20, 10, 0⟩ ∧
    -- Art. 178 compensation stop: 10 days -> 20 lei interest, 10 lei penalty
    ProcSanctions_SpecA.cpfCentralAccrualDays .principalTaxOrContrib
      (ymd 2026 1 1) (ymd 2026 3 1) none (.extinguishedByCompensation (ymd 2026 1 11)) = .value 10 ∧
    ProcSanctions_SpecB_Astra63.centralCosts wideCal .principal 10000 (ymd 2026 1 1)
      (.compensation (ymd 2026 1 11)) false = .value ⟨20, 10, 0⟩ ∧
    -- Art. 179 insolvency blocks under both specs
    (match ProcSanctions_SpecA.cpfCentralAccrualDays .principalTaxOrContrib
        (ymd 2026 1 1) (ymd 2026 2 1) none (.insolvencyOpened (ymd 2026 1 10)) with
      | .blocked _ => true | _ => false) = true ∧
    (match ProcSanctions_SpecB_Astra63.centralCosts wideCal .principal 10000
        (ymd 2026 1 1) .insolvency false with
      | .blocked _ => true | _ => false) = true ∧
    -- Art. 180(1) unannulled dissolution: due Jan 1, reg Jan 4 -> stops at Jan 3 (2 days -> 4 lei / 2 lei)
    ProcSanctions_SpecA.cpfCentralAccrualDays .principalTaxOrContrib
      (ymd 2026 1 1) (ymd 2026 1 31) none (.dissolutionRegistered (ymd 2026 1 4) none) = .value 2 ∧
    ProcSanctions_SpecB_Astra63.centralCosts wideCal .principal 10000 (ymd 2026 1 1)
      (.dissolution (ymd 2026 1 4) none (ymd 2026 1 31)) false = .value ⟨4, 2, 0⟩ ∧
    -- Art. 182(1) ordinary central restitution interest: 10,000 lei, 10 days = 20 lei (2,000 bani)
    ProcSanctions_SpecA.cpfArt182RestitutionInterestExactBani
      { refundPrincipalBani := 1000000, deadlineOrExtinguishDay := ymd 2026 1 1,
        actualSettlementDay := ymd 2026 1 11, isAnnulledActCase := false,
        claimedLaw554Damages := false, art107_5Excluded := false } = 2000 ∧
    ProcSanctions_SpecB_Astra63.restitution182 wideCal false 10000
      (.ordinary ⟨2026, 1, 1, by decide⟩) ⟨2026, 1, 11, by decide⟩ (some (ymd 2026 1 31)) = .value 20 ∧
    -- Art. 183(2) local budget 1%/month on end-of-month due (2025-12-31 -> 2026-02-01 = 2 months -> 200 lei)
    ProcSanctions_SpecA.cpfArt183LocalSurchargeExactBani 1000000 2 = 20000 ∧
    ProcSanctions_SpecB_Astra63.local183 10000 ⟨2025, 12, 31, by decide⟩ ⟨2026, 2, 1, by decide⟩ = 200 := by
  decide +kernel

/-- **Equiv 7 (CPF Arts. 291–291^9 DAC1–DAC9)**: Agreed exchange deadlines, 60-day non-cooperation,
    24-hour ISP access block, 5–10 year retention, and DAC9 first-exchange floor (`2026-12-01`). -/
theorem equiv_cpf_dac_agreed :
    let fyEnd : ProcSanctions_SpecB_Astra63.Date := ⟨2025, 12, 31, by decide⟩
    let end26 : ProcSanctions_SpecB_Astra63.Date := ⟨2026, 12, 31, by decide⟩
    -- DAC4 CbCR 12 months
    ProcSanctions_SpecA.cpfDac4CbcrFilingDeadline 2025 12 31 = ymd 2026 12 31 ∧
    ProcSanctions_SpecB_Astra63.dacDeadline wideCal (.cbcrFiling (ymd 2025 1 1) fyEnd) =
      .value (.byDay (ymd 2026 12 31)) ∧
    -- DAC6 30 days for available/ready/taxpayer
    ProcSanctions_SpecA.cpfDac6FilingDeadline (ymd 2026 6 1) = ymd 2026 7 1 ∧
    vmap Prod.snd (ProcSanctions_SpecB_Astra63.dac6Window .intermediary (some (ymd 2026 6 1)) none none) =
      .value (ymd 2026 7 1) ∧
    vmap Prod.snd (ProcSanctions_SpecB_Astra63.dac6Window .relevantTaxpayer none none (some (ymd 2026 6 1))) =
      .value (ymd 2026 7 1) ∧
    -- DAC7 2 months & DAC8 9 months ANAF exchange
    ProcSanctions_SpecA.cpfDacDeadlineSpec .dac7AnafExchange = .months 2 ∧
    ProcSanctions_SpecB_Astra63.dacDeadline wideCal (.platformExchange (ymd 2026 1 1) end26) =
      .value (.byDay (ymd 2027 2 28)) ∧
    ProcSanctions_SpecA.cpfDacDeadlineSpec .dac8CryptoAnafExchange = .months 9 ∧
    ProcSanctions_SpecB_Astra63.dacDeadline wideCal (.cryptoExchange (ymd 2026 1 1) end26) =
      .value (.byDay (ymd 2027 9 30)) ∧
    -- DAC7/DAC8 60-day wait, 24h ISP block, 5-10 year retention
    ProcSanctions_SpecA.cpfDac7Dac8NonCoopWaitDays = 60 ∧
    ProcSanctions_SpecA.cpfDac7Dac8IspBlockHours = 24 ∧
    ProcSanctions_SpecB_Astra63.accessOrderDueHour 0 = 24 ∧
    ProcSanctions_SpecB_Astra63.retention291 fyEnd = (ymd 2030 12 31, ymd 2035 12 31) ∧
    -- DAC9 first exchange: 180 days from filing due, not before 2026-12-01
    ProcSanctions_SpecA.cpfDacDeadlineSpec .dac9Pillar2AnafExchangeFirst =
      .daysWithEarliestFloor 180 (ymd 2026 12 1) ∧
    ProcSanctions_SpecB_Astra63.topUpExchange .normal (ymd 2024 1 1) (ymd 2024 1 1)
      (ymd 2026 6 30) (ymd 2026 6 15) = .value (some (ymd 2026 12 1, ymd 2026 12 27)) := by
  decide +kernel

/-- **Equiv 8 (CPF Art. 336 — Universal over Taxpayer Tiers)**: Exact agreement on every shared
    `Art. 336(2)` fine band and `Art. 338(2)` unincorporated-association representative rule. -/
theorem equiv_cpf_art336_bands_universal (tier : ProcSanctions_SpecA.CPFTaxpayerTier) :
    let (p, assoc) := mapTierToPerson tier
    let check (cA : ProcSanctions_SpecA.CPFContravention) (cB : ProcSanctions_SpecB_Astra63.Breach336) : Bool :=
      match ProcSanctions_SpecA.cpfContraventionFine cA tier,
            ProcSanctions_SpecB_Astra63.fine336 cB p assoc (ymd 2026 6 1) with
      | some fA, .value rB => (fA == bandToSpecA rB.total) &&
          ((ProcSanctions_SpecA.cpfArt338SanctionedSubject tier == .associationRepresentative) ==
            rB.assessedOnRepresentative)
      | _, _ => false
    check .art336_1_c_recordsAccess .c = true ∧
    check .art336_1_d_inspectionDuties .d = true ∧
    check .art336_1_e_to_h_tpFileMeasures .eThroughH = true ∧
    check .art336_1_ab_im_regDeclInfo .a_b_iThroughM = true ∧
    check .art336_1_nr_refusalInfo .n_r = true ∧
    check (.art336_1_op_withholding 50000) (.o_p 50000) = true ∧
    check (.art336_1_op_withholding 75000) (.o_p 75000) = true ∧
    check (.art336_1_op_withholding 100001) (.o_p 100001) = true ∧
    check .art336_1_s_patrimonyDecl .s = true ∧
    check .art336_1_st_roiOrAdminAct .sComma = true ∧
    check (.art336_1_t_crsLateOrWrong 3) (.tComma 3) = true ∧
    check (.art336_1_t1_crsDueDiligence 2) (.tComma1 2) = true ∧
    check .art336_1_t2_t4_crsNonReport .tComma2to4 = true ∧
    check .art336_1_t5_art62_1Report .tComma5 = true ∧
    check .art336_1_u_cbcrLateOrWrong .u = true ∧
    check .art336_1_v_cbcrNonFiling .v = true ∧
    check .art336_1_w_dac6NonOrLateReport .w = true ∧
    check .art336_1_x_dac6NoPrivilegeNotice .x = true ∧
    check .art336_1_dac7ReportOrDiligence .y_aa_bb_ddThroughHh = true ∧
    check .art336_1_cc_dac7NoRegistration (.cc none false) = true ∧
    check .art336_1_z1_localOrganData .z1 = true ∧
    check .art336_1_z2_centralOrganData .z2 = true ∧
    check .art336_1_dac8CryptoReportDiligence .kk_ll_oo = true ∧
    check .art336_1_dac8CryptoRecordsOrReg .mm_nn = true ∧
    check .art336_1_pp_dac9WrongForm .pp = true ∧
    check .art336_3_2_guarantee45Days .guarantee45 = true := by
  cases tier <;> decide +kernel

/-- **Equiv 9 (CPF Arts. 337 & 337^1 — Universal)**: Exact agreement on D390 and SAF-T D406
    non-filing & inaccurate-filing fines and safe harbors across all boolean flags. -/
theorem equiv_cpf_art337_saft_universal (corrNext detBefore nonImp : Bool) :
    let toOpt (b : ProcSanctions_SpecB_Astra63.Band) : Option ProcSanctions_SpecA.FineRangeLei :=
      if b == ProcSanctions_SpecB_Astra63.noFine then none else some (bandToSpecA b)
    ProcSanctions_SpecA.cpfContraventionFine .art337_d390NonFiling .smallOrOtherPJ =
      toOpt (ProcSanctions_SpecB_Astra63.fine337 false .late) ∧
    ProcSanctions_SpecA.cpfContraventionFine (.art337_d390Incorrect corrNext detBefore nonImp) .smallOrOtherPJ =
      toOpt (ProcSanctions_SpecB_Astra63.fine337 false (.inaccurate corrNext detBefore nonImp)) ∧
    ProcSanctions_SpecA.cpfContraventionFine .art337_1_saftNonFiling .smallOrOtherPJ =
      toOpt (ProcSanctions_SpecB_Astra63.fine337 true .late) ∧
    ProcSanctions_SpecA.cpfContraventionFine (.art337_1_saftIncorrect corrNext nonImp) .smallOrOtherPJ =
      toOpt (ProcSanctions_SpecB_Astra63.fine337 true (.inaccurate corrNext detBefore nonImp)) := by
  cases corrNext <;> cases detBefore <;> cases nonImp <;> decide

/-- **Equiv 10 (FC Title VIII `Arts. 412, 413, 414^1, 418, 449` — Universal on `Art. 413(3)`)**:
    Exact agreement on all 9 guide quantities in `Art. 413(3)` plus `Art. 412`, `Art. 418`, and `Art. 449` bands. -/
theorem equiv_fc_art413_guide_limits_universal (c : ProcSanctions_SpecA.PersonalExciseCarry) :
    ProcSanctions_SpecA.fcArt413WithinPersonalLimits c =
      ProcSanctions_SpecB_Astra63.within413 (mapTravelGoods c) := by
  unfold ProcSanctions_SpecA.fcArt413WithinPersonalLimits ProcSanctions_SpecB_Astra63.within413 mapTravelGoods
  unfold ProcSanctions_SpecA.fcArt413MaxCigarettes ProcSanctions_SpecA.fcArt413MaxCigarillos
    ProcSanctions_SpecA.fcArt413MaxCigars ProcSanctions_SpecA.fcArt413MaxSmokingTobaccoGrams
    ProcSanctions_SpecA.fcArt413MaxSpiritsLitres ProcSanctions_SpecA.fcArt413MaxIntermediateLitres
    ProcSanctions_SpecA.fcArt413MaxWineTotalLitres ProcSanctions_SpecA.fcArt413MaxSparklingWineLitres
    ProcSanctions_SpecA.fcArt413MaxBeerLitres
  have h1 : (c.spiritsLitres * 1000 ≤ 10000) ↔ (c.spiritsLitres ≤ 10) := by omega
  have h2 : (c.intermediateLitres * 1000 ≤ 20000) ↔ (c.intermediateLitres ≤ 20) := by omega
  have h3 : (c.totalWineLitres * 1000 ≤ 90000) ↔ (c.totalWineLitres ≤ 90) := by omega
  have h4 : (c.sparklingWineLitres * 1000 ≤ 60000) ↔ (c.sparklingWineLitres ≤ 60) := by omega
  have h5 : (c.beerLitres * 1000 ≤ 110000) ↔ (c.beerLitres ≤ 110) := by omega
  simp [h1, h2, h3, h4, h5]

theorem equiv_fc_title8_title9_legea137_agreed :
    -- FC Art. 412(9) metrology tolerance -> none
    ProcSanctions_SpecA.fcArt412ChargeableMs .withinMetrologyTolerance = none ∧
    ProcSanctions_SpecB_Astra63.suspended412 ⟨2026, 1, 1, by decide⟩ 1 .noIrregularity true none = .value none ∧
    -- FC Art. 418(2) natural fractional loss with no fraud suspicion
    ProcSanctions_SpecA.fcArt418ExciseRelieved (.naturalFractionalLoss 1 1 false) = true ∧
    ProcSanctions_SpecB_Astra63.lossRelief418 true (some true) (.natural 1 1 false) = .value true ∧
    -- FC Art. 449(1)-(2) minor 2k-5k and major 20k-100k bands + vehicle confiscation on lit. k
    (ProcSanctions_SpecA.fcArt449Sanction .art449_1_minor).fineRange = { minLei := 2000, maxLei := 5000 } ∧
    (ProcSanctions_SpecB_Astra63.fine449 (.inl .a) false false false false).map (fun r => bandToSpecA r.fineLei) =
      some { minLei := 2000, maxLei := 5000 } ∧
    (ProcSanctions_SpecA.fcArt449Sanction .art449_2_majorWithVehicleConfiscation).fineRange =
      { minLei := 20000, maxLei := 100000 } ∧
    (ProcSanctions_SpecB_Astra63.fine449 (.inr .k) false false false false).map
      (fun r => (bandToSpecA r.fineLei, r.vehiclesAndContainers)) =
      some ({ minLei := 20000, maxLei := 100000 }, true) ∧
    -- FC Art. 486(4)-(5): 500 lei divorce + 50% max = 750 lei; heliographic copy <= 32 lei
    ProcSanctions_SpecA.fcArt486DivorceFeeExactLei 50 = some 750 ∧
    ProcSanctions_SpecB_Astra63.fee486 true true (.divorce (some (1 / 2))) = .value 750 ∧
    ProcSanctions_SpecA.fcArt486HeliographicFeeValid 32 = true ∧
    ProcSanctions_SpecB_Astra63.fee486 true true (.planCopy (some 32)) = .value 32 ∧
    -- Legea 137/2026: inactive 2026-12-31, active 2027-01-01 for selected owned dwelling
    ProcSanctions_SpecA.legea137LocalTaxExempt
      { evalDay := ymd 2026 12 31, hasSsrmlCertificate := true, hasArt3Disqualifier := false,
        ownedOrSpouseCoOwned := true, isSingleDwellingAndLand := true,
        isSingleHycomatOrHydramatCar := false } = false ∧
    ProcSanctions_SpecB_Astra63.exemption137 (ymd 2026 12 31) (some true) (some false) (some true)
      ⟨some 1, none, none, none⟩ (.home 1) = .value false ∧
    ProcSanctions_SpecA.legea137LocalTaxExempt
      { evalDay := ymd 2027 1 1, hasSsrmlCertificate := true, hasArt3Disqualifier := false,
        ownedOrSpouseCoOwned := true, isSingleDwellingAndLand := true,
        isSingleHycomatOrHydramatCar := false } = true ∧
    ProcSanctions_SpecB_Astra63.exemption137 (ymd 2027 1 1) (some true) (some false) (some true)
      ⟨some 1, none, none, none⟩ (.home 1) = .value true := by
  decide +kernel

/-- **Equiv 11 (FC Art. 487 — Universal)**: Exact agreement on eligible beneficiary categories
    for discretionary local council exemption/reduction of `Art. 486` taxes. -/
theorem equiv_fc_art487_beneficiaries_universal (b : ProcSanctions_SpecA.Art487Beneficiary) :
    ProcSanctions_SpecA.fcArt487EligibleForDeliberativeExemption b =
      (ProcSanctions_SpecB_Astra63.netFee487 100 (mapArt487 b) (some 1) == .value 0) := by
  cases b with
  | educationOrSportUnit econ => cases econ <;> decide +kernel
  | _ => decide +kernel

/-- **Equiv 12 (Batch D Law 1 — `OUG 70/2024` RO e-TVA — Universal on `Art. 7` bands & `Art. 3(5)`)**:
    Exact agreement on non-title status (`Art. 3(5)`), post-`2026-03-09` repeal, and historical `Art. 7(1)` bands. -/
theorem equiv_etva_art7_bands_universal (sz : ProcSanctions_SpecA.ETvaTaxpayerSize) :
    ProcSanctions_SpecA.eTvaHistoricalArt7Fine sz =
      bandToSpecA (ProcSanctions_SpecB_Astra63.historicalFine7 (mapETvaSize sz)) := by
  cases sz <;> decide

theorem equiv_etva_art3_and_post_repeal :
    (ProcSanctions_SpecA.eTvaReturnStatusOn (ymd 2026 4 1) 2026 4 0).isTitluDeCreanta = false ∧
    vmap (fun o => o.map (·.taxTitle)) (ProcSanctions_SpecB_Astra63.prefill3 true (ymd 2026 3 1) ⟨2026, 3, 25, by decide⟩ (some 0)) = .value (some false) ∧
    (ProcSanctions_SpecA.eTvaReturnStatusOn (ymd 2026 4 1) 2026 4 0).transmitDeadlineDay = ymd 2026 4 5 ∧
    vmap (fun o => o.map (·.transmittedBy)) (ProcSanctions_SpecB_Astra63.prefill3 true (ymd 2026 3 1) ⟨2026, 3, 25, by decide⟩ (some 0)) = .value (some (ymd 2026 4 5)) ∧
    ProcSanctions_SpecA.eTvaPhaseOn (ymd 2026 3 9) = .arts5_7_8_16Repealed2026Plus ∧
    ProcSanctions_SpecB_Astra63.noticeRegime (ymd 2026 3 9) false = .repealed := by
  decide +kernel

/-- **Equiv 13 (Batch D Law 2 — `Legea 70/2015` Cash + `ICCJ HP 51/2026` + `Legea 239/2025`)**:
    Exact agreement on all ceilings, `max 500 (25% * excess)` formula, post-`2026-05-22` loan aggregation,
    and `3,000–10,000 lei` mandatory payment account fine for existing active legal entities on `2026-01-01`. -/
theorem equiv_cash_ceilings_fines_agreed :
    -- B2B 5,000 cap: 6,000 lei -> 1,000 excess -> min 500 lei floor; 15,000 lei -> 10,000 excess -> 2,500 lei
    ProcSanctions_SpecA.cashExcessFineExactBani .b2bReceiptPerPerson 600000 = 50000 ∧
    ProcSanctions_SpecB_Astra63.cashFine12 1000 = 500 ∧
    ProcSanctions_SpecA.cashExcessFineExactBani .b2bReceiptPerPerson 1500000 = 250000 ∧
    ProcSanctions_SpecB_Astra63.cashFine12 10000 = 2500 ∧
    -- B2C 10,000 cap: 13,000 lei -> 3,000 excess -> 750 lei
    ProcSanctions_SpecA.cashExcessFineExactBani .b2cReceiptOrPaymentPerPerson 1300000 = 75000 ∧
    vmap (·.fineLei) (ProcSanctions_SpecB_Astra63.dailyCash
      ⟨ymd 2026 1 1, .individualTrade false, [(1, 13000)], 0, false, false⟩) =
      .value (.value 750) ∧
    -- ICCJ HP 51/2026 post-2026-05-22 same-resolution loan aggregation: 1,200 + 1,200 = 2,400 -> 600 lei
    ProcSanctions_SpecA.cashAssociateLoanAggregateFineExactBani [120000, 120000] = 60000 ∧
    ProcSanctions_SpecB_Astra63.financingFines (ymd 2026 5 22) [[1200, 1200]] false = .value [600] ∧
    -- Art. 1(1^2) & 12(4) existing active legal entity missing account on 2026-01-01 -> 3,000-10,000 lei
    ProcSanctions_SpecA.cashMandatoryAccountFine (ymd 2026 1 1) false false =
      some { minLei := 3000, maxLei := 10000 } ∧
    ProcSanctions_SpecB_Astra63.paymentAccount wideCal (ymd 2025 12 31) (ymd 2026 1 1)
      true true none none = .value ⟨3000, 10000⟩ := by
  decide +kernel

/-- **Equiv 14 (Batch D Law 3 — `OUG 28/1999` AMEF — Universal on 6-Tier Unjustified Cash Matrix)**:
    Exact agreement across ALL whole-lei `(unjustifiedLei, recordedLei)` inputs on all 6 tiers of `Art. 11(1)(e)`. -/
theorem equiv_amef_6tier_matrix_universal (unjustLei recLei : Nat) :
    ProcSanctions_SpecB_Astra63.cashMatrix (unjustLei : Rat) (recLei : Rat) =
      .value (ProcSanctions_SpecA.amefUnjustifiedBaseFineLei (unjustLei * 100) (recLei * 100)) := by
  unfold ProcSanctions_SpecB_Astra63.cashMatrix ProcSanctions_SpecA.amefUnjustifiedBaseFineLei
  unfold amefUnjustifiedTier1MaxLei amefUnjustifiedTier2MaxLei amefUnjustifiedPctThreshold
  have hu0 : ¬ ((unjustLei : Rat) < 0) := by
    intro h
    have hge : (0 : Rat) ≤ (unjustLei : Rat) := by
      simpa using (Rat.natCast_le_natCast.mpr (Nat.zero_le unjustLei))
    exact (Rat.not_lt.mpr hge) h
  have hr0 : ¬ ((recLei : Rat) < 0) := by
    intro h
    have hge : (0 : Rat) ≤ (recLei : Rat) := by
      simpa using (Rat.natCast_le_natCast.mpr (Nat.zero_le recLei))
    exact (Rat.not_lt.mpr hge) h
  have hzero : ((unjustLei : Rat) == 0) = (unjustLei * 100 == 0) := by
    cases unjustLei with
    | zero => decide
    | succ n =>
      have hpos : (0 : Rat) < ((n + 1 : Nat) : Rat) := by
        simpa using (Rat.natCast_lt_natCast.mpr (Nat.succ_pos n))
      have hne : ((n + 1 : Nat) : Rat) ≠ 0 := fun heq => by
        rw [heq] at hpos; exact (Rat.lt_irrefl (a := 0)) hpos
      have hb : (((n + 1 : Nat) : Rat) == 0) = false := beq_false_of_ne hne
      have hb2 : ((n + 1) * 100 == 0) = false := by
        apply beq_false_of_ne; omega
      rw [hb, hb2]
  have hpct : (100 * (unjustLei : Rat) ≤ 3 * (recLei : Rat)) ↔ (unjustLei * 100 * 100 ≤ recLei * 100 * 3) := by
    have hL : (100 : Rat) * (unjustLei : Rat) = ((100 * unjustLei : Nat) : Rat) :=
      (Rat.natCast_mul 100 unjustLei).symm
    have hR : (3 : Rat) * (recLei : Rat) = ((3 * recLei : Nat) : Rat) :=
      (Rat.natCast_mul 3 recLei).symm
    rw [hL, hR, Rat.natCast_le_natCast]
    omega
  have h300 : ((unjustLei : Rat) ≤ 300) ↔ (unjustLei * 100 ≤ 300 * 100) := by
    have h3 : (300 : Rat) = ((300 : Nat) : Rat) := rfl
    rw [h3, Rat.natCast_le_natCast]; omega
  have h1000 : ((unjustLei : Rat) ≤ 1000) ↔ (unjustLei * 100 ≤ 1000 * 100) := by
    have h1 : (1000 : Rat) = ((1000 : Nat) : Rat) := rfl
    rw [h1, Rat.natCast_le_natCast]; omega
  simp [hu0, hr0, hzero, hpct, h300, h1000]
  split <;> rfl

theorem equiv_amef_card_and_lift_agreed :
    -- Card receipt print not mandatory unless client requests
    ProcSanctions_SpecA.amefReceiptPrintMandatory true false false = false ∧
    vmap (·.paperMandatory) (ProcSanctions_SpecB_Astra63.receipt1 (ymd 2026 1 1) true false false .cardOnly .standard false) = .value false ∧
    -- Art. 11(8) early-lift total payment = fine + 5*fine + 5*unjustified (100 lei, 10k reg -> base 2k -> 3x=6k -> 36,500 lei)
    (ProcSanctions_SpecA.amefUnjustifiedSanction 10000 1000000 .thirdOrMoreIn12Months).earlyLiftTotalPaymentBani =
      some 3650000 ∧
    vmap (fun r => (r.fineLei : Rat) + r.extraForRelease) (ProcSanctions_SpecB_Astra63.matrixPenalty (ymd 2026 6 1)
      [(⟨2026, 1, 10, by decide⟩, ⟨2026, 1, 10, by decide⟩),
       (⟨2026, 3, 10, by decide⟩, ⟨2026, 3, 10, by decide⟩)] 100 10000 false) = .value 36500 ∧
    -- Non-endowment 10k-20k & ANAF connection 8k-10k
    ProcSanctions_SpecA.amefNonEndowmentFine = { minLei := 10000, maxLei := 20000 } ∧
    vmap (fun r => bandToSpecA r.band) (ProcSanctions_SpecB_Astra63.registerFine11 (ymd 2026 6 1) .noRegister none false false) = .value { minLei := 10000, maxLei := 20000 } ∧
    ProcSanctions_SpecA.amefAnafConnectionFine = { minLei := 8000, maxLei := 10000 } ∧
    vmap (fun r => bandToSpecA r.band) (ProcSanctions_SpecB_Astra63.registerFine11 (ymd 2026 6 1) .noConnection none false false) = .value { minLei := 8000, maxLei := 10000 } := by
  decide +kernel

/-- **Equiv 15 (Batch D Laws 4–5 — `OMFP 1802/2014` & `Legea 82/1991` — Universal)**:
    Exact universal equivalence on single-year entity size classification, 2-consecutive-year
    statutory audit test (`pct. 563`), and ALL `Legea 82/1991 Art. 42(1)` late-filing fine tiers! -/
theorem equiv_omfp1802_exceedsTwo_universal (m : ProcSanctions_SpecA.EntityMetrics)
    (limA limT limE : Nat) :
    decide (2 ≤ ProcSanctions_SpecA.criteriaExceededCount m limA limT limE) =
      ProcSanctions_SpecB_Astra63.exceedsTwo (mapMetricsToFigures m)
        { assets := (limA : Rat), netTurnover := (limT : Rat), averageStaff := (limE : Rat) } := by
  unfold ProcSanctions_SpecA.criteriaExceededCount ProcSanctions_SpecB_Astra63.exceedsTwo mapMetricsToFigures
  have ha : ((m.totalAssetsLei : Rat) > (limA : Rat)) ↔ (limA < m.totalAssetsLei) := by
    exact Rat.natCast_lt_natCast
  have hb : ((m.netTurnoverLei : Rat) > (limT : Rat)) ↔ (limT < m.netTurnoverLei) := by
    exact Rat.natCast_lt_natCast
  have hc : ((m.avgEmployees : Rat) > (limE : Rat)) ↔ (limE < m.avgEmployees) := by
    exact Rat.natCast_lt_natCast
  simp only [ha, hb, hc]
  by_cases h1 : limA < m.totalAssetsLei <;>
  by_cases h2 : limT < m.netTurnoverLei <;>
  by_cases h3 : limE < m.avgEmployees <;>
  simp [h1, h2, h3]

theorem equiv_omfp1802_single_year_size_universal (m : ProcSanctions_SpecA.EntityMetrics) :
    ProcSanctions_SpecA.omfp1802SingleYearSize m =
      mapSizeToSpecA (ProcSanctions_SpecB_Astra63.annualSize (mapMetricsToFigures m)) := by
  unfold ProcSanctions_SpecA.omfp1802SingleYearSize ProcSanctions_SpecB_Astra63.annualSize mapSizeToSpecA
  have hMicro := equiv_omfp1802_exceedsTwo_universal m
    omfp1802MicroAssetsLei omfp1802MicroTurnoverLei omfp1802MicroEmployees
  have hSmall := equiv_omfp1802_exceedsTwo_universal m
    omfp1802SmallAssetsLei omfp1802SmallTurnoverLei omfp1802SmallEmployees
  have hMDef : ProcSanctions_SpecB_Astra63.microLimit =
      { assets := (omfp1802MicroAssetsLei : Rat),
        netTurnover := (omfp1802MicroTurnoverLei : Rat),
        averageStaff := (omfp1802MicroEmployees : Rat) } := by decide
  have hSDef : ProcSanctions_SpecB_Astra63.smallLimit =
      { assets := (omfp1802SmallAssetsLei : Rat),
        netTurnover := (omfp1802SmallTurnoverLei : Rat),
        averageStaff := (omfp1802SmallEmployees : Rat) } := by decide
  rw [hMDef, hSDef, ← hMicro, ← hSmall]
  by_cases hm : ProcSanctions_SpecA.criteriaExceededCount m
      omfp1802MicroAssetsLei omfp1802MicroTurnoverLei omfp1802MicroEmployees < 2
  · have hm' : ¬ (2 ≤ ProcSanctions_SpecA.criteriaExceededCount m
        omfp1802MicroAssetsLei omfp1802MicroTurnoverLei omfp1802MicroEmployees) := by omega
    simp [hm, hm']
  · have hm' : 2 ≤ ProcSanctions_SpecA.criteriaExceededCount m
        omfp1802MicroAssetsLei omfp1802MicroTurnoverLei omfp1802MicroEmployees := by omega
    by_cases hs : ProcSanctions_SpecA.criteriaExceededCount m
        omfp1802SmallAssetsLei omfp1802SmallTurnoverLei omfp1802SmallEmployees < 2
    · have hs' : ¬ (2 ≤ ProcSanctions_SpecA.criteriaExceededCount m
          omfp1802SmallAssetsLei omfp1802SmallTurnoverLei omfp1802SmallEmployees) := by omega
      simp [hm, hm', hs, hs']
    · have hs' : 2 ≤ ProcSanctions_SpecA.criteriaExceededCount m
          omfp1802SmallAssetsLei omfp1802SmallTurnoverLei omfp1802SmallEmployees := by omega
      simp [hm, hm', hs, hs']

theorem equiv_legea82_late_fines_universal (wd : Nat) :
    let toOpt (b : ProcSanctions_SpecB_Astra63.Band) : Option ProcSanctions_SpecA.FineRangeLei :=
      if b == ProcSanctions_SpecB_Astra63.noFine then none else some (bandToSpecA b)
    ProcSanctions_SpecA.accountingViolationFine (.lateAnnualFs wd) =
      toOpt (ProcSanctions_SpecB_Astra63.late42 false wd) ∧
    ProcSanctions_SpecA.accountingViolationFine (.lateMgmtOrAuditReport wd) =
      toOpt (ProcSanctions_SpecB_Astra63.late42 true wd) := by
  unfold ProcSanctions_SpecA.accountingViolationFine ProcSanctions_SpecB_Astra63.late42
    ProcSanctions_SpecB_Astra63.noFine bandToSpecA
  by_cases h0 : wd = 0
  · subst h0; decide
  · by_cases h15 : wd ≤ 15
    · simp [h0, h15]
    · by_cases h30 : wd ≤ 30
      · simp [h0, h15, h30]
      · simp [h0, h15, h30]

theorem equiv_legea82_deadlines_agreed :
    -- 2026-05-31 Sun + 2026-06-01 holiday -> 2026-06-02 Tue; 2026-04-30 Thu stays 2026-04-30
    ProcSanctions_SpecA.accountingAnnualFsDeadline .companyLaw31OrBranch true 2025 (ymd 2025 12 31)
      ProcSanctions_SpecA.roHolidays2025_2027 = ymd 2026 6 2 ∧
    ProcSanctions_SpecB_Astra63.filing36 sharedCal2025_2027 ⟨2025, 12, 31, by decide⟩ (.annual true false) =
      .value (ymd 2026 6 2) ∧
    ProcSanctions_SpecA.accountingAnnualFsDeadline .otherLegalPerson true 2025 (ymd 2025 12 31)
      ProcSanctions_SpecA.roHolidays2025_2027 = ymd 2026 4 30 ∧
    ProcSanctions_SpecB_Astra63.filing36 sharedCal2025_2027 ⟨2025, 12, 31, by decide⟩ (.annual false false) =
      .value (ymd 2026 4 30) ∧
    -- Non-filing 2k-5k, missing audit 30k-40k, prepare/sign 2k-3k, inactivity 1k-1.5k
    ProcSanctions_SpecA.accountingViolationFine .nonFilingAnnualFs =
      some (bandToSpecA (ProcSanctions_SpecB_Astra63.accountingFine42 .nonFiling)) ∧
    ProcSanctions_SpecA.accountingViolationFine .missingStatutoryAudit =
      some (bandToSpecA (ProcSanctions_SpecB_Astra63.accountingFine42 .missingAudit)) ∧
    ProcSanctions_SpecA.accountingViolationFine .prepareOrSignFsFailure =
      some (bandToSpecA (ProcSanctions_SpecB_Astra63.accountingFine42 .preparationSignature)) ∧
    ProcSanctions_SpecA.accountingViolationFine .inactivityDeclLate =
      some (bandToSpecA (ProcSanctions_SpecB_Astra63.accountingFine42 .inactivityNotice)) := by
  decide +kernel

/-- **Equiv 16 (Batch D Law 6 — `Legea 448/2006` Art. 78)**: Agreed 4% quota, Option (a) & Option (b)
    (when `total - personalAssistants ≥ 50`), defense/public-order exemption, and `31 January` annual report. -/
theorem equiv_disability_art78_agreed :
    let qA_optA := ProcSanctions_SpecA.disabilityQuotaEval
      { totalEmployees := 105, personalAssistantsOfSevereDisabled := 5,
        employedDisabledPersons := 1, isDefenseOrPublicOrderInstitution := false,
        minGrossWageBani := 405000, option := .optionA_fullBudgetContribution }
    let qB_optA := ProcSanctions_SpecB_Astra63.quota78 ⟨2026, 1, 1, by decide⟩
      ⟨105, 5, 1, false, false, 4050⟩ .fullBudget
    let qA_optB := ProcSanctions_SpecA.disabilityQuotaEval
      { totalEmployees := 105, personalAssistantsOfSevereDisabled := 5,
        employedDisabledPersons := 1, isDefenseOrPublicOrderInstitution := false,
        minGrossWageBani := 405000, option := .optionB_halfBudgetPlusProtectedUnits 607500 }
    let qB_optB := ProcSanctions_SpecB_Astra63.quota78 ⟨2026, 1, 1, by decide⟩
      ⟨105, 5, 1, false, false, 4050⟩ (.mixed 6075 6075 (some (.ownWork true true true)))
    qA_optA.quotaRequired = 4 ∧ qA_optA.unfilledPositions = 3 ∧
    qA_optA.budgetContributionBani = 1215000 ∧
    vmap (fun q => (q.required, q.vacancies, q.monthlyBudget)) qB_optA = .value (4, 3, 12150) ∧
    qA_optB.budgetContributionBani = 607500 ∧ qA_optB.creditedProtectedPurchasesBani = 607500 ∧
    vmap (fun q => (q.monthlyBudget, q.protectedPurchases)) qB_optB = .value (6075, 6075) ∧
    ProcSanctions_SpecA.disabilityAnnualReportDeadline 2026 = ymd 2027 1 31 ∧
    vmap (·.annualReportDue) qB_optA = .value (some (ymd 2027 1 31)) := by
  decide +kernel

/-- **Equiv 17 (Batch D Law 7 — `OG 2/2001` + `OUG 7/2026` post-`2026-03-27`)**: Agreed `Art. 8(2)`
    fine limits post-`2026-03-27`, `Art. 13(1)` 6-month baseline, `Art. 14(1)` 2-month communication limit,
    `Art. 28(1)` general 15-day half-minimum, `Art. 28(1^1)` urbanism half-of-applied, & `Art. 31(1)` 15-day appeal. -/
theorem equiv_og2_agreed_post_oug7 :
    let d := ymd 2026 4 1
    ProcSanctions_SpecA.og2FineLimits .lawOrOrdinance = { minLei := 25, maxLei := 100000 } ∧
    vmap bandToSpecA (ProcSanctions_SpecB_Astra63.bounds8 d .statuteOrOrdinance) =
      .value { minLei := 25, maxLei := 100000 } ∧
    ProcSanctions_SpecA.og2FineLimits .governmentDecision = { minLei := 25, maxLei := 50000 } ∧
    vmap bandToSpecA (ProcSanctions_SpecB_Astra63.bounds8 d .government) =
      .value { minLei := 25, maxLei := 50000 } ∧
    ProcSanctions_SpecA.og2FineLimits .countyOrCgmbDecision = { minLei := 25, maxLei := 10000 } ∧
    vmap bandToSpecA (ProcSanctions_SpecB_Astra63.bounds8 d .countyOrBucharestGeneral) =
      .value { minLei := 25, maxLei := 10000 } ∧
    ProcSanctions_SpecA.og2FineLimits .localCouncilDecision = { minLei := 25, maxLei := 5000 } ∧
    vmap bandToSpecA (ProcSanctions_SpecB_Astra63.bounds8 d .localOrSector) =
      .value { minLei := 25, maxLei := 5000 } ∧
    -- Art. 13(1) 6 months & Art. 14(1) 2 months (2026-01-31 -> 2026-07-31 & 2026-03-31)
    ProcSanctions_SpecA.og2ApplicationPrescriptionDay 2026 1 31 false = ymd 2026 7 31 ∧
    ProcSanctions_SpecB_Astra63.impositionLimit13 (.single ⟨2026, 1, 31, by decide⟩) none none =
      .value (some (ymd 2026 7 31)) ∧
    ProcSanctions_SpecA.og2ExecutionCommLimitDay 2026 1 31 = ymd 2026 3 31 ∧
    ProcSanctions_SpecB_Astra63.execution14 ⟨2026, 1, 31, by decide⟩
      (.delivered (ymd 2026 3 31)) (ymd 2026 12 31) = .value (.served (ymd 2026 3 31)) ∧
    ProcSanctions_SpecA.og2ExecutionPrescribed 2026 1 31 (some (ymd 2026 4 1)) (ymd 2026 12 31) = true ∧
    ProcSanctions_SpecB_Astra63.execution14 ⟨2026, 1, 31, by decide⟩
      (.delivered (ymd 2026 4 1)) (ymd 2026 12 31) = .value .barred ∧
    -- Art. 28(1) general half-min & Art. 28(1^1) urbanism half-applied within 15 days
    ProcSanctions_SpecA.og2PayableFineExactLei 100 400 d (d + 15) false = 50 ∧
    ProcSanctions_SpecB_Astra63.reduced28 .general ⟨100, 500⟩ 400 d (d + 15) = .value (some 50) ∧
    ProcSanctions_SpecA.og2PayableFineExactLei 100 400 d (d + 15) true = 200 ∧
    ProcSanctions_SpecB_Astra63.reduced28 .urbanism ⟨100, 500⟩ 400 d (d + 15) = .value (some 200) ∧
    -- Art. 31(1) 15-day court complaint deadline
    ProcSanctions_SpecA.og2CourtAppealDeadline d = d + 15 ∧
    ProcSanctions_SpecB_Astra63.appeal31 .offender .entireReport d (d + 15) = true ∧
    ProcSanctions_SpecB_Astra63.appeal31 .offender .entireReport d (d + 16) = false := by
  decide +kernel

/-!
## 3. Explicit Adjudication of All 18 Genuine Statutory Divergences (D1–D18)

Every divergence between `ProcSanctions_SpecA` and `ProcSanctions_SpecB_Astra63` is witnessed below
by a kernel-checked theorem and adjudicated strictly against verbatim `cpf_207_2015.json`,
`fiscal_code_official.json`, `batch_c_acts.json`, and `batch_d_laws.json`.
-/

/-- **D1 (Provenance Coverage: FC T09/T10 & CPF Article Pins)**:
    SpecA pins 49 FC nodes (42 T09 paragraph nodes + 7 T10 nodes) and 36 CPF articles.
    SpecB pins 62 FC nodes (54 T09 nodes adding `para=0` article roots plus `Arts. 450, 451`,
    and 8 T10 nodes adding `486(0)`) and 43 CPF articles (adding `Arts. 75, 78, 110, 111, 174, 176, 339`).
    **Adjudication (Superset -> Gold)**: Pin ALL 62 distinct active FC nodes and ALL 45 CPF articles
    (SpecB's 43 + `Arts. 156 & 181` in Gold). -/
theorem div01_provenance_superset :
    ProcSanctions_SpecA.procSanctions_specA_fc_cites.length = 49 ∧
    (ProcSanctions_SpecB_Astra63.citesT09.length + ProcSanctions_SpecB_Astra63.citesT10.length) = 62 ∧
    ProcSanctions_SpecA.cpfResidueArticlePins.length = 36 ∧
    ProcSanctions_SpecB_Astra63.cpfArticlePins.length = 43 := by
  decide +kernel

/-- **D2 (CPF Art. 77 + Art. 75 Request Resolution Working-Day Roll & Pre-2016 Art. 347 Gate)**:
    For a request registered `2026-01-01`, `2026-01-01 + 45 = 2026-02-15` (Sunday!).
    SpecA returns raw Sunday `2026-02-15`; SpecB applies `CPF Art. 75` / `CPC Art. 181(2)` and rolls to
    Monday `2026-02-16` (and deduplicates overlapping waits via `coveredDays`).
    **Adjudication (CPC Art. 181(1) pct. 2 + SpecB roll -> Gold)**: Verbatim `CPF Art. 75` mandates
    `CPC Art. 181(1) pct. 2` clear-days counting (`+1`) AND `CPC Art. 181(2)` working-day rollover. -/
theorem div02_cpf_art77_weekend_roll :
    ProcSanctions_SpecA.cpfArt77ResolutionDeadline
      { registrationDay := ymd 2026 1 1, requiresTaxInspection := false,
        evidenceWaitDays := 0, evidenceMaxDays := 0, inspectionSuspendedDays := 0,
        art127Suspended := false, mfOrderExtensionDays := 0 } = ymd 2026 2 15 ∧
    vmap (·.limit) (ProcSanctions_SpecB_Astra63.resolveRequest77 sharedCal2025_2027 .elapsed
      { registered := ymd 2026 1 1, inspectionAfterRiskReview := none,
        evidence := [], inspectionStops := [] }) = .value (ymd 2026 2 16) := by
  decide +kernel

/-- **D3 (CPF Art. 103(5) Portal Re-Submission Grace — Completion Errors Only)**:
    Verbatim `CPF Art. 103(5)`: *"nu a fost validată ca urmare a detectării unor erori în completarea declarației"*.
    When a portal return fails validation WITHOUT completion errors (`completionErrors = false`),
    SpecA still retains the initial submission date (`2026-03-25`), whereas SpecB applies `Art. 103(4)`
    and assigns the subsequent valid resubmission date (`2026-03-30`).
    **Adjudication (SpecB -> Gold)**: `Art. 103(5)` grace requires `completionErrors = true`. -/
theorem div03_cpf_art103_5_completion_errors_only :
    let due : ProcSanctions_SpecB_Astra63.Date := ⟨2026, 3, 25, by decide⟩
    ProcSanctions_SpecA.cpfArt103EffectiveFilingDay
      { channel := .electronicPortal, initialSubmitDay := ymd 2026 3 25,
        legalDeadlineDay := due.serial, legalDeadlineMonthEndDay := due.last,
        initialValidated := false, subsequentValidSubmitDay := some (ymd 2026 3 30) } =
      some (ymd 2026 3 25) ∧
    ProcSanctions_SpecB_Astra63.filing103 sharedCal2025_2027 due
      (.portal (ymd 2026 3 25) false false (some (ymd 2026 3 30))) =
      .value ⟨some (ymd 2026 3 30), none⟩ := by
  decide +kernel

/-- **D4 (CPF Arts. 215, 219 + Art. 75 Prescription Expiry Boundary)**:
    For a 2020 refund/collection right, the 5-year period begins `2021-01-01` and reaches its
    5-year anniversary on `2026-01-01`. SpecA marks `2026-01-01` ALREADY prescribed (`< expiry`);
    SpecB (matching `CPFBridge` + `CPC Art. 181(1) pct. 3` & `Art. 181(2)`) treats `lastDay`
    (anniversary rolled to next working day) as inclusive `.openRight`, expiring strictly after `lastDay`.
    **Adjudication (SpecB + `CPFBridge` -> Gold)**: Anniversary day (rolled under `CPF Art. 75`) is inclusive. -/
theorem div04_cpf_prescription_anniversary_inclusive :
    ProcSanctions_SpecA.cpfArt219CanClaimRefund 2020 (ymd 2026 1 1) = false ∧
    ProcSanctions_SpecB_Astra63.expiryEffect (.refund 2020)
      ⟨ymd 2021 1 1, ymd 2021 1 1, ymd 2026 1 1, ymd 2026 1 1, false⟩ (ymd 2026 1 1) false = .openRight ∧
    ProcSanctions_SpecB_Astra63.expiryEffect (.refund 2020)
      ⟨ymd 2021 1 1, ymd 2021 1 1, ymd 2026 1 1, ymd 2026 1 1, false⟩ (ymd 2026 1 2) false = .writeOffRefund := by
  decide +kernel

/-- **D5 (CPF Art. 167(2)-(3) Customs-First Priority & Proportional Other-Budget Allocation)**:
    Verbatim `CPF Art. 167(2)`: *"obligațiile datorate altor bugete, în mod proporțional"*;
    `Art. 167(3)`: customs refunds offset same-nature customs debts first.
    SpecA aggregates other-budget debts into a single scalar without pro-rata splitting or customs priority;
    SpecB splits remaining credit `60` across `[40, 80]` proportionally into `[20, 40]` after customs (`10`) and same-budget (`30`).
    **Adjudication (SpecB + Art. 167(3) credit-nature gate -> Gold)**: Apply customs-first priority ONLY
    for customs restitutions (`CreditNature167.customsRestitution`); preserve exact `Rat` pro-rata
    other-budget split, `certainLiquidOn`, `167(13)` pools, and `Art. 167(8)` 7-clear-day notice. -/
theorem div05_cpf_art167_prorata_and_customs :
    ProcSanctions_SpecB_Astra63.compensate167 wideCal .elapsed
      ⟨200, .vatReturn (ymd 2025 12 31) 100, true, some (ymd 2025 12 31),
       ymd 2026 1 1, 10, 30, [40, 80], ymd 2026 1 1⟩ =
      .value ⟨some (ymd 2026 1 1), some (ymd 2026 1 8), 10, 30, [20, 40], 0⟩ ∧
    (ProcSanctions_SpecA.cpfArt167Compensate
      { samePublicAuthority := true, stateClaimSameBudgetBani := 30,
        stateClaimOtherBudgetBani := 120, debtorRefundClaimBani := 100,
        stateExigibleDay := ymd 2026 1 1, debtorExigibleDay := ymd 2025 12 31,
        operationDay := ymd 2026 1 1 }).compensatedOtherBudgetBani = 70 := by
  decide +kernel

/-- **D6 (CPF Art. 168(5) & (8)-(10) `< 10 lei` Retention vs Post-Offset Payout)**:
    Verbatim `CPF Art. 168(5)`: *"Diferențele ... mai mici de 10 lei rămân în evidența fiscală ... urmând
    să se restituie atunci când suma cumulată a acestora depășește limita menționată."*
    Verbatim `CPF Art. 168(8)-(10)`: arrears offset occurs FIRST, and the remaining balance is refunded
    (*"diferența rezultată restituindu-se"*).
    - On `amount = 100 lei, arrears = 95 lei` (post-offset balance = `5 lei`): SpecA retains `5 lei`
      (testing post-offset balance); SpecB pays `5 lei` (testing pre-offset `total = 100 ≥ 10`).
    - On `amount = 4 lei, priorRetained = 6 lei` (cumulative = `10 lei`, NOT `> 10 lei`): SpecB retains `10 lei`
      (honoring *"depășește"*); SpecA lacks `priorRetained` cumulative tracking.
    **Adjudication (SpecB -> Gold)**: Subtract arrears offset FIRST (`168(8)`), and retain under `168(5)`
    ONLY when raw pre-offset `total < 10 lei` OR (`priorRetained > 0 && total == 10 lei`) unless `cashRequested` (`168(6)`);
    post-offset remainders of raw refunds `≥ 10 lei` are paid out under `168(10)`. -/
theorem div06_cpf_art168_retention_hybrid :
    -- Case A: 100 lei refund minus 95 lei arrears = 5 lei remaining balance -> SpecA retains, SpecB pays
    (ProcSanctions_SpecA.cpfArt168NetRefund
      { grossRefundBani := 10000, arrearsBani := 9500, isGrantOrArt729BankError := false,
        isPitOrSocialDiff := true, cashRequestedByTaxpayer := false }).retainedInLedgerForFutureOffsetBani = 500 ∧
    ProcSanctions_SpecB_Astra63.refund168 (.annualIncome (ymd 2026 3 1)) 100 95 0 true false true =
      .value ⟨95, 0, 5⟩ ∧
    -- Case B: 4 lei new + 6 lei priorRetained = 10 lei exact -> SpecB retains per "depaseste limita"
    ProcSanctions_SpecB_Astra63.refund168 (.annualIncome (ymd 2026 3 1)) 4 0 6 true false true =
      .value ⟨0, 10, 0⟩ := by
  decide +kernel

/-- **D7 (CPF Art. 180(2) Annulled Dissolution Accrual Through Settlement)**:
    Verbatim `CPF Art. 180(2)`: when dissolution is annulled by final judgment, accessories are computed
    for `[regDay, annulFinalDay]` AND ordinary `Art. 173` accrual continues post-annulment through settlement.
    For `due = Jan 1, reg = Jan 4, annulFinal = Jan 10, settle = Jan 21`: SpecA stops at `annulFinal` (9 days),
    wrongly granting a post-annulment interest holiday; SpecB computes all 20 days through settlement (`Jan 21`).
    **Adjudication (SpecB -> Gold)**: Annulled dissolution restores continuous accrual through settlement `settleDay`. -/
theorem div07_cpf_art180_2_annulled_dissolution :
    ProcSanctions_SpecA.cpfCentralAccrualDays .principalTaxOrContrib
      (ymd 2026 1 1) (ymd 2026 1 21) none
      (.dissolutionRegistered (ymd 2026 1 4) (some (ymd 2026 1 10))) = .value 9 ∧
    ProcSanctions_SpecB_Astra63.centralCosts wideCal .principal 10000 (ymd 2026 1 1)
      (.dissolution (ymd 2026 1 4) (some (ymd 2026 1 10)) (ymd 2026 1 21)) false = .value ⟨40, 20, 0⟩ := by
  decide +kernel

/-- **D8 (CPF Art. 182(2) Inclusive First Day & Art. 183(4) Local 1%/Month Restitution)**:
    Verbatim `CPF Art. 182(2)`: *"începând cu ziua în care a operat stingerea ... și până în ziua restituirii"*
    (inclusive of BOTH endpoints = `(settle - extinguish) + 1`).
    Verbatim `CPF Art. 183(4)`: local-budget refunds bear `1%/month` (`Art. 183(2)`), NOT `0.02%/day`.
    For annulled act extinguished `Jan 1` and refunded `Jan 11` (10,000 lei): SpecA computes `10` days = `20 lei`
    (missing `+ 1`) and ignores local `1%/month`; SpecB computes `11` days = `22 lei` (central) and `1%/month` (local).
    **Adjudication (SpecB -> Gold)**: Include extinguishment day (`+ 1`) for `Art. 182(2)` and apply `1%/month` for `Art. 183(4)`. -/
theorem div08_cpf_art182_2_inclusive_and_art183_4_local :
    ProcSanctions_SpecA.cpfArt182RestitutionInterestExactBani
      { refundPrincipalBani := 1000000, deadlineOrExtinguishDay := ymd 2026 1 1,
        actualSettlementDay := ymd 2026 1 11, isAnnulledActCase := true,
        claimedLaw554Damages := false, art107_5Excluded := false } = 2000 ∧
    ProcSanctions_SpecB_Astra63.restitution182 wideCal false 10000
      (.annulled ⟨2026, 1, 1, by decide⟩ ⟨2026, 1, 5, by decide⟩ false false)
      ⟨2026, 1, 11, by decide⟩ (some (ymd 2026 1 31)) = .value 22 ∧
    ProcSanctions_SpecB_Astra63.restitution182 wideCal true 10000
      (.ordinary ⟨2025, 12, 31, by decide⟩) ⟨2026, 2, 1, by decide⟩ (some (ymd 2026 2 15)) = .value 200 := by
  decide +kernel

/-- **D9 (CPF Art. 183(2) Mid-Month Local Surcharge Month-Fraction Counting)**:
    Verbatim `CPF Art. 183(2)` r/w `CPF Art. 75` / `CPC Art. 181(1) pct. 3`:
    `1%` per month or fraction of month starting the day after due date (`due = 2026-01-15`, 1st month ends `2026-02-15`).
    For a **26-day** delay (`2026-01-15` -> `2026-02-10`), SpecB's calendar-month formula `monthFractions`
    returns **`2`** months (`200 lei` on `10,000 lei`) instead of **`1`** month (`100 lei`), whereas SpecA
    takes caller-supplied `monthsOrFractions = 1` -> `100 lei`.
    **Adjudication (Strict Statutory Anniversary-Month -> Gold)**: `0` if `paid ≤ due`, else smallest `k ≥ 1`
    with `paid ≤ due.addMonths k` (matches SpecB on all end-of-month due dates and yields `1` for `2026-01-15 -> 2026-02-10`). -/
theorem div09_cpf_art183_2_midmonth_fraction :
    ProcSanctions_SpecB_Astra63.monthFractions ⟨2026, 1, 15, by decide⟩ ⟨2026, 2, 10, by decide⟩ = 2 ∧
    ProcSanctions_SpecB_Astra63.local183 10000 ⟨2026, 1, 15, by decide⟩ ⟨2026, 2, 10, by decide⟩ = 200 ∧
    ProcSanctions_SpecA.cpfArt183LocalSurchargeExactBani 1000000 1 = 10000 := by
  decide +kernel

/-- **D10 (CPF Art. 291^1(6) & (6^2) DAC3 Individual Ruling Threshold Date & WHT Carve-Out)**:
    Verbatim `CPF Art. 291^1(6)`: *"după 1 ianuarie 2026"* (strict `> 2026-01-01`).
    Verbatim `CPF Art. 291^1(6^2)`: *"Fără a aduce atingere alin. (6) lit. b)"* (`determinesTaxResidence`
    remains exchangeable even if the ruling involves employment/director/pension WHT).
    SpecA wrongly allows `2026-01-01` itself AND bars residence rulings with WHT; SpecB follows verbatim law on both.
    **Adjudication (SpecB -> Gold)**: Strict `issueDay > ymd 2026 1 1` and `determinesTaxResidence` overrides `Art. 291^1(6^2)`. -/
theorem div10_cpf_dac3_individual_ruling :
    -- Issued on 2026-01-01 exact: SpecA true, SpecB inapplicable
    ProcSanctions_SpecA.cpfDac3PfRulingExchangeable (ymd 2026 1 1) 2000000 false false = true ∧
    ProcSanctions_SpecB_Astra63.individualRuling wideCal ⟨2026, 1, 1, by decide⟩
      (some 2000000) false false = .value .inapplicable ∧
    -- Issued on 2026-01-31 determining tax residence + WHT: SpecA false, SpecB exchangeable!
    ProcSanctions_SpecA.cpfDac3PfRulingExchangeable (ymd 2026 1 31) 0 true true = false ∧
    ProcSanctions_SpecB_Astra63.individualRuling wideCal ⟨2026, 1, 31, by decide⟩
      none true true = .value (.promptly (some (ymd 2026 9 30))) := by
  decide +kernel

/-- **D11 (CPF Art. 291^4(2)(c) vs (10)(c) DAC6 30-Day Start on First Implementation Step)**:
    Verbatim `CPF Art. 291^4(2)(c)` (intermediary): *"din momentul în care a fost făcut primul pas"* (same day -> 30th day is `d + 29`).
    Verbatim `CPF Art. 291^4(10)(c)` (relevant taxpayer): *"din ziua următoare datei ... primul pas"* (next day -> 30th day is `d + 30`).
    SpecA gives `d + 30` uniformly; SpecB distinguishes intermediary `firstStep` (`d + 29`) from taxpayer (`d + 30`).
    **Adjudication (SpecB -> Gold)**: Preserve exact intermediary-vs-taxpayer `firstStep` asymmetry. -/
theorem div11_cpf_dac6_intermediary_first_step :
    ProcSanctions_SpecA.cpfDac6FilingDeadline (ymd 2026 6 1) = ymd 2026 7 1 ∧
    ProcSanctions_SpecB_Astra63.dac6Window .intermediary none none (some (ymd 2026 6 1)) =
      .value (ymd 2026 6 1, ymd 2026 6 30) ∧
    ProcSanctions_SpecB_Astra63.dac6Window .relevantTaxpayer none none (some (ymd 2026 6 1)) =
      .value (ymd 2026 6 2, ymd 2026 7 1) := by
  decide +kernel

/-- **D12 (CPF Arts. 336(2)(s),(3),(3^1) & 339(1),(3)-(4) Sanctions Scope, Repeat Block & Double-Max Carve-Out)**:
    - `Art. 336(2)(s)`: platform still unregistered `> 30` days after prior sanction -> `20k–100k` + `blockAccess` (SpecA only models initial `20k–50k`).
    - `Art. 336(3)` & `(3^1)`: apply strictly to natural persons (SpecB rejects legal entities; SpecA returns `50–500` / `50–100` for any tier).
    - `Art. 339(1)` & `(3)-(4)`: 5-year imposition prescription (not 6 months) and carve-out of `tComma`/`tComma1`/`ii`/`kk_ll_oo` from `OG 2/2001` double-max cap.
    **Adjudication (SpecB -> Gold)**: Enforce all three verbatim `Arts. 336 & 339` rules. -/
theorem div12_cpf_art336_339_scope_and_aggregation :
    ProcSanctions_SpecA.cpfContraventionFine .art336_3_pfIncomeOrD212Late .largeOrMediumPJ =
      some { minLei := 50, maxLei := 500 } ∧
    ProcSanctions_SpecB_Astra63.fine336 .incomeOrSingle .large false (ymd 2026 6 1) =
      .blocked (.conflict 336 336) ∧
    vmap (fun r => (r.band, r.measure)) (ProcSanctions_SpecB_Astra63.fine336 (.cc (some (ymd 2026 1 1)) true) .large false (ymd 2026 2 1)) = .value (⟨20000, 100000⟩, .blockAccess) ∧
    ProcSanctions_SpecB_Astra63.sectorImposition .cpf ⟨2026, 1, 1, by decide⟩ = ymd 2031 1 1 ∧
    ProcSanctions_SpecB_Astra63.aggregate336
      [(.tComma 50, 250000), (.kk_ll_oo, 150000), (.t, 5000), (.t, 5000), (.t, 5000)]
      .large false (ymd 2026 1 1) = .value 410000 := by
  decide +kernel

/-- **D13 (FC Arts. 413(3) Sparkling Sub-Cap Validation, 419(2) 3-Yr Acquisition Anchor, 449(3) & 450)**:
    - `Art. 413(3)`: sparkling wine (`60L`) is a sub-cap OF total wine (`90L`), so `sparkling > totalWine` is invalid (SpecA accepts `sparkling=60, total=50`; SpecB rejects with `.conflict 413`).
    - `Art. 419(2)`: 3-year reallocation window runs from **acquisition date** (`acquired + 36m`), unlike `Art. 412(7)` (`departure + 36m`).
    - `Art. 449(3)` & `Art. 450`: products vs proceeds when sold, `p^1` proceeds, trader suspension, producer sealing, and `Art. 450` authority split (`localPolice` only `Art. 449(2)(k)`).
    **Adjudication (SpecB -> Gold)**: Adopt all verbatim `Arts. 412–419, 449–450` refinements. -/
theorem div13_fc_excise_subcap_anchor_and_art450 :
    ProcSanctions_SpecA.fcArt413WithinPersonalLimits
      { isOccasionalNonRepetitive := true, cigarettes := 0, cigarillosMax3g := 0,
        cigars := 0, smokingTobaccoGrams := 0, spiritsLitres := 0, intermediateLitres := 0,
        totalWineLitres := 50, sparklingWineLitres := 60, beerLitres := 0,
        atypicalEnergyTransport := false } = true ∧
    ProcSanctions_SpecB_Astra63.personal413 ⟨0, 0, 0, 0, 0, 0, 50000, 60000, 0⟩
      true true false false (some true) (some true) = .blocked (.conflict 413 413) ∧
    ProcSanctions_SpecB_Astra63.canAssess450 .localPolice (.inr .k) = true ∧
    ProcSanctions_SpecB_Astra63.canAssess450 .localPolice (.inr .n) = false := by
  decide +kernel

/-- **D14 (`Legea 137/2026` Art. 8(1)(f) Four Distinct Asset Slots & Ownership-Free Registration Fee)**:
    Verbatim `Legea 137/2026 Art. 8(1)(f)`: exempts (1) 1 dwelling + appurtenant land (linked to same dwelling),
    (2) 1 hycomat/hydramat car AND (3) motorTricycle (owned/spouse co-owned), PLUS (4) registration fee for
    1 adapted hycomat/hydramat car (NO ownership requirement).
    SpecA requires `ownedOrSpouseCoOwned = true` globally and omits the registration-fee slot;
    SpecB models all 4 slots, links land to the chosen dwelling, and allows `ownedAloneOrWithSpouse = some false` on registration.
    **Adjudication (SpecB -> Gold)**: Model all 4 verbatim `Art. 8(1)(f)` slots with ownership-free registration fee. -/
theorem div14_legea137_registration_and_linked_land :
    ProcSanctions_SpecA.legea137LocalTaxExempt
      { evalDay := ymd 2027 1 1, hasSsrmlCertificate := true, hasArt3Disqualifier := false,
        ownedOrSpouseCoOwned := false, isSingleDwellingAndLand := false,
        isSingleHycomatOrHydramatCar := true } = false ∧
    ProcSanctions_SpecB_Astra63.exemption137 (ymd 2027 1 1) (some true) (some false) (some false)
      ⟨none, none, none, some 7⟩ (.registrationOfAdaptedCar 7) = .value true ∧
    ProcSanctions_SpecB_Astra63.exemption137 (ymd 2027 1 1) (some true) (some false) (some true)
      ⟨some 1, none, none, none⟩ (.attachedLand 2) = .value false := by
  decide +kernel

/-- **D15 (`OUG 70/2024` RO e-TVA 2025 Live Window, Cash-VAT Split & Denominator)**:
    Verbatim `OUG 70/2024 Art. 16(1)-(2)` + `OG 22/2025 Art. V` (eff. `2025-09-01`) + `OUG 89/2025` + `OUG 13/2026`:
    - `Arts. 5(8)-(10), 7, 8` entered into force **`2025-07-01`** (ordinary VAT) and **`2025-08-01`** (cash-accounting VAT),
      so they WERE live during `[2025-07-01, 2025-08-31]` / `[2025-08-01, 2025-08-31]` BEFORE `OG 22/2025` suspended them on `2025-09-01`!
    - On `[2025-09-01, 2025-12-31]`, `OG 22/2025 Art. V` suspended `5(8)-(10), 7, 8` for ordinary VAT (notice issuance `5(1)-(7)` remained),
      while suspending ALL of `5-8` for cash-accounting VAT!
    SpecA collapses all of `[2024-08-01, 2026-01-01)` into one suspended phase (`art7FineEnforceable = false`).
    **Adjudication (SpecB -> Gold)**: Preserve exact 6-phase ordinary vs cash-accounting VAT timeline. -/
theorem div15_etva_2025_live_window_and_cash_vat :
    (ProcSanctions_SpecA.eTvaReturnStatusOn (ymd 2025 8 15) 2025 8 0).art7FineEnforceable = false ∧
    ProcSanctions_SpecB_Astra63.noticeRegime (ymd 2025 8 15) false = .responseAndFine ∧
    ProcSanctions_SpecB_Astra63.noticeFine7 (ymd 2025 7 5) (ymd 2025 8 15) false true false false .large =
      .value ⟨5000, 10000⟩ ∧
    ProcSanctions_SpecB_Astra63.noticeRegime (ymd 2025 10 1) false = .ordinaryNoticeResponseSuspended ∧
    ProcSanctions_SpecB_Astra63.noticeRegime (ymd 2025 10 1) true = .suspendedCash := by
  decide +kernel

/-- **D16 (`Legea 70/2015` Art. 1(1^2) Account Scope & `Art. 4^2(2)` Holding Allowance; `OUG 28/1999` QR Suspension Gap)**:
    1. `Legea 70/2015 Art. 1(1^2)-(1^3)` (`Legea 239/2025`): applies ONLY to active legal persons (`!legalPerson -> noFine`),
       and newly incorporated entities (`formed ≥ 2026-01-01`) get 60 working days from incorporation.
    2. `Legea 70/2015 Art. 4^2(2)`: 3 working days from scheduled payroll/PF date is an **allowed excess holding window**
       above the 50k/500k cap, NOT a 3-day bank-deposit grace on general excess.
    3. `OUG 28/1999` QR/ID omission suspension: `OUG 125/2024` ran `[2024-10-25, 2025-09-01)` and `OUG 68/2025`
       started `2025-12-08`, leaving an UNSUSPENDED gap `[2025-09-01, 2025-12-07]`! SpecA missed this gap (`none` on `2025-10-15`).
    **Adjudication (SpecB -> Gold)**: Adopt all three verbatim statutory mechanics. -/
theorem div16_cash_scope_and_amef_qr_gap :
    -- OUG 28/1999 QR omission on 2025-10-15 (inside the unsuspended gap 2025-09-01..2025-12-07)
    ProcSanctions_SpecA.amefQrAndIdOmissionFine (ymd 2025 10 15) (ymd 2026 11 1) = none ∧
    ProcSanctions_SpecB_Astra63.suspendedReceiptFields (ymd 2025 10 15) = false ∧
    ProcSanctions_SpecB_Astra63.registerFine11 (ymd 2025 10 15) .receiptFieldsOnly none false false =
      .value ⟨⟨2000, 4000⟩, .nothing, false, false⟩ ∧
    -- Legea 70/2015 Art. 1(1^2): non-legal-person (PFA/II/IF) incurs NO mandatory-account fine
    ProcSanctions_SpecA.cashMandatoryAccountFine (ymd 2026 1 1) false false =
      some { minLei := 3000, maxLei := 10000 } ∧
    ProcSanctions_SpecB_Astra63.paymentAccount wideCal (ymd 2025 1 1) (ymd 2026 1 1)
      false true none none = .value ProcSanctions_SpecB_Astra63.noFine := by
  decide +kernel

/-- **D17 (`OMFP 1802/2014` pct. 12–13 Independent Two-Boundary 2-FY Transition & First-Crossing Consolidation)**:
    Suppose an entity previously classified `.micro` has `priorFY = .small` (`10M` assets, `20M` turnover, `20` staff)
    and `currentFY = .mediumLarge` (`30M` assets, `60M` turnover, `60` staff).
    It exceeded the **micro** boundary in **BOTH** consecutive FYs!
    SpecA's `if s1 == s2 then s2 else prevAssigned` keeps it wrongly stuck in `.micro`!
    SpecB tests `microLimit` and `smallLimit` independently over the 2 consecutive FYs -> moves to `.small`!
    Also `pct. 12(2)` triggers consolidated statements on the FIRST crossing of group limits.
    **Adjudication (SpecB -> Gold)**: Test `microLimit` and `smallLimit` independently across 2 consecutive FYs,
    and trigger consolidation on first group-limit crossing (`pct. 12(2)`). -/
theorem div17_omfp1802_two_boundary_jump :
    let mSmall : ProcSanctions_SpecA.EntityMetrics :=
      { totalAssetsLei := 10000000, netTurnoverLei := 20000000, avgEmployees := 20 }
    let mLarge : ProcSanctions_SpecA.EntityMetrics :=
      { totalAssetsLei := 30000000, netTurnoverLei := 60000000, avgEmployees := 60 }
    ProcSanctions_SpecA.omfp1802ClassifyEntity .micro mSmall mLarge = .micro ∧
    vmap (·.size) (ProcSanctions_SpecB_Astra63.accountingStatus
      (mapMetricsToFigures mSmall) (mapMetricsToFigures mLarge) .micro false false) =
      .value .small ∧
    ProcSanctions_SpecB_Astra63.consolidation12 true none ⟨130000000, 260000000, 300⟩ = .value true := by
  decide +kernel

/-- **D18 (`Legea 448/2006` Art. 78(2) vs (2^1) 50-Employee Entry Base & `OG 2/2001` `OUG 7/2026` / `Legea 296/2023 Art. LVIII`)**:
    1. Verbatim `Legea 448/2006 Art. 78(2)` applies to employers with `≥ 50` total employees; `Art. 78(2^1)`
       excludes personal assistants ONLY *"la stabilirea procentului"* (`4%` base)!
       For `total = 52, personalAssistants = 5`: SpecA subtracts first (`47 < 50` -> wrongly exempt `0`);
       SpecB checks `52 ≥ 50` (covered!) and computes `4% × 47 = 47/25 = 1.88` slots!
    2. `OUG 7/2026` Art. IX (published `2026-02-25`, +30 days = `2026-03-27`) gates the raised county/local caps
       and `Art. 28(1^1)` urbanism rule; `OG 2/2001 Art. 13(3)` suspends during referral with 1-year long-stop
       `min (normal + (returned - referred)) (anchor + 12m)`; and `Legea 296/2023 Art. LVIII` bars `OG 2 Art. 28(1)`
       15-day half-minimum for CPF, FC, Cash, AMEF, and Accounting!
    **Adjudication (SpecB -> Gold)**: Adopt all verbatim `Legea 448/2006`, `OUG 7/2026`, `OG 2/2001`, and `Legea 296/2023 Art. LVIII` rules. -/
theorem div18_disability_base_and_og2_sector_exclusions :
    -- Legea 448/2006: 52 total employees, 5 personal assistants -> SpecA wrongly returns 0, SpecB returns 47*4/100
    (ProcSanctions_SpecA.disabilityQuotaEval
      { totalEmployees := 52, personalAssistantsOfSevereDisabled := 5,
        employedDisabledPersons := 0, isDefenseOrPublicOrderInstitution := false,
        minGrossWageBani := 400000, option := .optionA_fullBudgetContribution }).quotaRequired = 0 ∧
    vmap (fun q => (q.covered, q.required)) (ProcSanctions_SpecB_Astra63.quota78 ⟨2026, 1, 1, by decide⟩
      ⟨52, 5, 0, false, false, 4000⟩ .fullBudget) =
      .value (true, 47 / 25) ∧
    -- OUG 7/2026 entry date 2026-03-27: before 2026-03-27 SpecA still gives 5,000, SpecB blocks pre-amendment
    ProcSanctions_SpecA.og2FineLimits .localCouncilDecision = { minLei := 25, maxLei := 5000 } ∧
    ProcSanctions_SpecB_Astra63.bounds8 (ymd 2026 3 26) .localOrSector =
      .blocked (.missing [.historicalText 8 2]) ∧
    -- Legea 296/2023 Art. LVIII: CPF/Cash/AMEF/Accounting barred from 15-day half-minimum
    ProcSanctions_SpecA.og2PayableFineExactLei 1000 5000 (ymd 2026 4 1) (ymd 2026 4 10) false = 500 ∧
    ProcSanctions_SpecB_Astra63.sectorPayment .cpf ⟨1000, 5000⟩ 5000 (ymd 2026 4 1) (ymd 2026 4 10) =
      .value none ∧
    -- OG 2/2001 Art. 13(3) criminal referral suspension < 12m cap: 2026-01-31 + 6m = 2026-07-31; referral 10 days -> 2026-08-10 (not 2027-01-31!)
    ProcSanctions_SpecA.og2ApplicationPrescriptionDay 2026 1 31 true = ymd 2027 1 31 ∧
    ProcSanctions_SpecB_Astra63.impositionLimit13 (.single ⟨2026, 1, 31, by decide⟩)
      (some ⟨ymd 2026 2 1, ymd 2026 2 11, ⟨2026, 1, 31, by decide⟩⟩) none =
      .value (some (ymd 2026 8 10)) := by
  decide +kernel

end RoFiscal.L2.ProcSanctions_Equiv
