-- ABOUTME: Implements Fiscal Code Title II Chapter IV^1 Arts. 42^1 through 42^11 (CIT fiscal group definitions, 5-year lock-in/continuous eligibility, member entry/exit/reorg notifications, YTD notional tax/Art. 22 reserve/70% loss recovery, early-exit recalculation/exceptions, TP presentation, D100/D101/D107 deadlines, and joint-and-several liability).
-- ABOUTME: Pins all 35 active statutory leaves against RoFiscal.Generated.CF.T02.tree with explicit pendingEvidence/notApplicable outcomes, universal Lean proofs, and zero regressions to the 4 protected supported rows or Art. 42^11 interpretation status.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Profit

namespace RoFiscal.Articles.Art42s1_42s11

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (nextWorkingDay prevWorkingDay roHolidaysFullSpan holidayTableMinDay holidayTableMaxDay)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T02.tree`)

All 35 active leaves across Fiscal Code Arts. 42^1 through 42^11 (Legea 227/2015, 10 Dec 2026 snapshot)
pinned and kernel-verified against `RoFiscal.Generated.CF.T02.tree`.
-/

private def art42s1_42s11Cites : List Cite := [
  { art := 4201, para :=    0, textSha := 0x377317a4d385ee0b0e99d3b6621b011dfd06297d9f9f6648dde5be442d7c1833 }, -- 42^1
  { art := 4202, para :=    0, textSha := 0xbeb59d0cd9bb7ae04593202811da58091ee2bdc3d2e741e1380c6d2b7e5bf5a7 }, -- 42^2
  { art := 4203, para :=  100, textSha := 0x1be95559fe043c05d1333d371411bde8b3c09fda49335506abaf5184370dbd8f }, -- 42^3(1)
  { art := 4203, para :=  200, textSha := 0xe4df32fc9ef6f2778d85203bfd61e29e13aad990ab50d99752609be3e3c4ccd3 }, -- 42^3(2)
  { art := 4203, para :=  300, textSha := 0xc853b25f90da075a5c9e62a4eb9bb8c1fd348f13d2d439c4b8eb0aec31319d38 }, -- 42^3(3)
  { art := 4203, para :=  500, textSha := 0x49fa4cd26e3f02b14239e299137405074dea3defb33aefcf4f657bb21b688bd3 }, -- 42^3(5)
  { art := 4203, para :=  600, textSha := 0x4aaae2ab5ab363faf062b72531dc18120a17c051b0d3d4104c4f43cd53819a71 }, -- 42^3(6)
  { art := 4204, para :=  100, textSha := 0xff3cb1238c2d8545742a58ad51814a873abf84327f4dbee91391844389857e72 }, -- 42^4(1)
  { art := 4204, para :=  200, textSha := 0xfd163db605513f40d7eda58a13b9c790c83986c73f44ad8dfb8712e4b9daddef }, -- 42^4(2)
  { art := 4204, para :=  300, textSha := 0x4a0dd54776a250e33a80cf21ba179c0b78d0c96ccdb2f58c7be9682ed75c7439 }, -- 42^4(3)
  { art := 4204, para :=  400, textSha := 0xf8dc320d5d4f78e8e84804c338b114e009e82c687941fb4ebfa1fe8df739e260 }, -- 42^4(4)
  { art := 4205, para :=  100, textSha := 0xeffcbd171b4956fdfc7963965cea9c534c0695a52e449a8662d345970a27e321 }, -- 42^5(1)
  { art := 4205, para :=  200, textSha := 0x654b6b4345b48f8e02008e050eaea66ad03f09ab50c1f991826672b6c496aa46 }, -- 42^5(2)
  { art := 4205, para :=  300, textSha := 0x39dafcd0cef7dd92b47038e50ac73f910c2277555eeea7399da965ea1f533215 }, -- 42^5(3)
  { art := 4205, para :=  400, textSha := 0xca56e4addf75f480fb9579e8e233a18f31b3b0bb5c434bda567430db9cdc1873 }, -- 42^5(4)
  { art := 4205, para :=  401, textSha := 0xe38ffed09aaccfc7ed9fd14ad263dd890aedbf29ba0a75509b6b21b54c993ad7 }, -- 42^5(4^1)
  { art := 4205, para :=  402, textSha := 0xe11ae2851cf89f6ba80d008667168308aa80377036ca6ffe3f03040e49fe9d69 }, -- 42^5(4^2)
  { art := 4205, para :=  500, textSha := 0x24386f642f19953d41a8a0a4cf780badd1c59f8710c10ae41646981391d52b92 }, -- 42^5(5)
  { art := 4206, para :=    0, textSha := 0xba9622684df493f337188e73940601e50a8d22e60c112c7be393951375bcbc2f }, -- 42^6
  { art := 4207, para :=  100, textSha := 0xd204f52e1bed1ab3729b6f836c95ae7c9dfe5567bfd5bc35696fd60d714fccbd }, -- 42^7(1)
  { art := 4207, para :=  200, textSha := 0x307a50ccf4c458848184143d96b6cd577b8aefbafc28f24292f9301deea99849 }, -- 42^7(2)
  { art := 4207, para :=  201, textSha := 0xad441afa3d01b3e78075a53022c06ad464ca05c2db5cf398d046109608c8a683 }, -- 42^7(2^1)
  { art := 4207, para :=  300, textSha := 0x070e3687996f6765a92c04f6958724cf8fd77f0bc3a35e4a77c582b0f5812b7d }, -- 42^7(3)
  { art := 4208, para :=  100, textSha := 0xa34bb1b7a1913367a0041b60d27abbb2f185e74e88bd3b1d6097e377068563c5 }, -- 42^8(1)
  { art := 4208, para :=  200, textSha := 0x545888f6f98cd61d2381abeee2d6b2c448db317a846aaac590e3def2439b327f }, -- 42^8(2)
  { art := 4208, para :=  300, textSha := 0xba80e4c8033082332bd8da4e4156215e045d6984aa64eb3fc204868009987573 }, -- 42^8(3)
  { art := 4208, para :=  400, textSha := 0x4abc4066d8d10838db00fb88200c3e8770f55c573d5463a38a7ee79fa9f46abb }, -- 42^8(4)
  { art := 4208, para :=  500, textSha := 0x1d85dccf92d31996ddbd9b51ee67952d9fc155fc4fdaeefee4a13e32d8ab8115 }, -- 42^8(5)
  { art := 4209, para :=  100, textSha := 0x11a82142c2c1800df9e18ddde12c045eeba12cb2254068e6f5ad0684246bbdcd }, -- 42^9(1)
  { art := 4209, para :=  200, textSha := 0x1c64dc2da0ffab370d30985df8fab8a95ea8e1d64c9cf08884580017e17882c0 }, -- 42^9(2)
  { art := 4209, para :=  300, textSha := 0x99d9c29359544dd77a29b46f54351a94f191c97e131b0ad46e77560d42ed792b }, -- 42^9(3)
  { art := 4209, para :=  400, textSha := 0xe308a9d169f988cc2c76c490c9718594e13d274c911cd5e8b11b78626955afc7 }, -- 42^9(4)
  { art := 4209, para :=  500, textSha := 0xc35e981a8662d42fdc3d1f22be427d50c737d6fcee514622aa0e95ef8d391396 }, -- 42^9(5)
  { art := 4210, para :=    0, textSha := 0x7b997d2d306a3475443fef94936a9878a9a996f7798c62d0863926218d5621cc }, -- 42^10
  { art := 4211, para :=    0, textSha := 0x07b84ae43b5444f458bf33a09ba5624a52d63fe49ccd6f0bff2902c730ce30bb }  -- 42^11
]

theorem art42s1_42s11_cites_count : art42s1_42s11Cites.length = 35 := by
  decide +kernel

theorem art42s1_42s11_cites_fresh :
    art42s1_42s11Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T02.tree) = true := by
  decide +kernel

theorem art42s1_42s11_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T02.tree
      { art := 4201, para := 0, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Shared Outcomes & CPF Art. 75 Holiday-Guarded Deadlines
-/

inductive Art42GroupBoolStatus where
  | yes
  | no
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art42GroupAmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art42GroupDateStatus where
  | determined (day : Day)
  | outside2025_2032HolidayTable
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art42GroupYearStatus where
  | determined (year : Nat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

private def civilYearFromDay (z : Day) : Nat :=
  (Core.dayToYmd z).1.toNat

private def addCalendarYears (z : Day) (k : Int) : Day :=
  let (y, m, d) := Core.dayToYmd z
  let y' := y + k
  let maxD := daysInMonth y' m
  let d' := if d ≤ maxD then d else maxD
  ymd y' m d'

private def addMonthsYM (y : Int) (m : Nat) (k : Int) : Int × Nat :=
  let total : Int := (m : Int) - 1 + k
  let dy : Int := Int.fdiv total 12
  let m0 : Int := Int.fmod total 12
  (y + dy, (m0 + 1).toNat)

private def cpfAdjustedDate (nominalDay : Day) : Art42GroupDateStatus :=
  if decide (holidayTableMinDay ≤ nominalDay) && decide (nominalDay ≤ holidayTableMaxDay) then
    let adj := nextWorkingDay nominalDay roHolidaysFullSpan
    if decide (adj ≤ holidayTableMaxDay) then .determined adj
    else .outside2025_2032HolidayTable
  else
    .outside2025_2032HolidayTable

/-- CPF Art. 155(2) December 21 pullback to the previous working day for central filing/payment deadlines falling on 25 December. -/
private def cpfDec21PullbackDate (y : Int) : Art42GroupDateStatus :=
  let nom := ymd y 12 21
  if decide (holidayTableMinDay ≤ nom) && decide (nom ≤ holidayTableMaxDay) then
    let adj := prevWorkingDay nom roHolidaysFullSpan
    if decide (holidayTableMinDay ≤ adj) then .determined adj
    else .outside2025_2032HolidayTable
  else
    .outside2025_2032HolidayTable

/-- Central ANAF filing/payment deadline: applies CPF Art. 155(2) pullback to 21 Dec (or prior working day)
    whenever the statutory nominal date is 25 December, and CPF Art. 75 rollover otherwise. -/
private def cpfCentralDeadline (y : Int) (m d : Nat) : Art42GroupDateStatus :=
  if m == 12 && d == 25 then
    cpfDec21PullbackDate y
  else
    cpfAdjustedDate (ymd y m d)

/-!
## 3. Formation, Renewal & Continuous Eligibility (`Arts. 42^2, 42^3(1),(2),(3),(5)`)
-/

inductive Art42s2GroupTopology where
  | roOrSeParentWithSubsidiaries_i
  | roCompaniesHeldByRoIndividual_ii
  | roCompaniesHeldByTreatyOrEoiResident_iii
  | roCompanyAndForeignTreatyOrEoiPermanentEstablishment_iv
  | otherNonQualifyingTopology
deriving DecidableEq, Repr

inductive Art42s3LifecycleMode where
  | initialFormationArt42s3_1_2
  | continuousMaintenanceCheckArt42s3_3
  | fiveYearRenewalArt42s3_5
deriving DecidableEq, Repr

inductive Art42s3EligibilityStatus where
  | eligibleAndCompliant
  | ineligibleOrBreachDetected
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art42s2_42s3EligibilityFacts where
  lifecycleMode : Art42s3LifecycleMode
  topologyArt42s2_1 : Option Art42s2GroupTopology
  memberCount : Option Nat
  directOrIndirectHoldingOrVotingPct : Option Rat
  holdingUninterruptedOneYearPriorArt42s3_2_a : Option Bool
  responsibleEntityRoOrSeDesignatedArt42s2_2 : Option Bool
  allMembersCitPayersSameArt41SystemArt42s3_2_b : Option Bool
  allMembersSameArt16FiscalYearArt42s3_2_c : Option Bool
  noMemberInAnotherCitGroupArt42s3_2_d : Option Bool
  noMemberIsMicroTaxpayerArt42s3_2_e : Option Bool
  noMemberUnderArt18Art42s3_2_f : Option Bool
  noMemberInDissolutionOrLiquidationArt42s3_2_g : Option Bool
  jointApplicationSignedByAllLegalReps : Option Bool
  applicationFiledDay : Option Day
  targetConsolidationStartDay : Option Day
  completedFiveYearCycleBeforeRenewalArt42s3_5 : Option Bool := none
  continuationPeriodDeclaredInRenewalArt42s3_5 : Option Bool
  renewalContinuationYears : Option Nat
deriving DecidableEq, Repr

structure Art42s2_42s3EligibilityResult where
  status : Art42s3EligibilityStatus
  holdingThreshold75PctMet : Art42GroupBoolStatus
  sixtyDayPriorFilingMet : Art42GroupBoolStatus
  fiveYearLockInEndYear : Art42GroupYearStatus
  renewalContinuationEndYearArt42s3_5 : Art42GroupYearStatus
  continuousConditionsIntactArt42s3_3 : Art42GroupBoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Evaluates `Art. 42^2` pct. 1–2 (supplied topology + responsible Romanian/SE entity
    definition) and `Art. 42^3(1),(2),(3),(5)` with `Art. 45(6)` commencement (`≥ 2022`):
    - Initial 5-year election requires `startYr ≥ 2022`, application filed **during the immediately
      preceding fiscal year** and at least 60 days before `targetConsolidationStartDay`, 1-year
      uninterrupted `≥ 75%` holding + `(b)–(g)` conditions, and does NOT certify future continuous
      compliance (`continuousConditionsIntactArt42s3_3 = .notApplicable`).
    - Renewal requires a completed 5-year cycle (`completedFiveYearCycleBeforeRenewalArt42s3_5 = true`
      and `startYr ≥ 2027`), next-FY 60-day filing chronology, and reports declared continuation
      separately in `renewalContinuationEndYearArt42s3_5` (NOT `fiveYearLockInEndYear`). -/
private def art42s2_42s3Outcome
    (f : Art42s2_42s3EligibilityFacts) : Art42s2_42s3EligibilityResult :=
  let badPct : Bool :=
    match f.directOrIndirectHoldingOrVotingPct with
    | some p => decide (p < 0) || decide (100 < p)
    | none => false
  if badPct then
    { status := .invalidInput
    , holdingThreshold75PctMet := .notApplicable
    , sixtyDayPriorFilingMet := .notApplicable
    , fiveYearLockInEndYear := .notApplicable
    , renewalContinuationEndYearArt42s3_5 := .notApplicable
    , continuousConditionsIntactArt42s3_3 := .notApplicable }
  else
    let holdMet : Art42GroupBoolStatus :=
      match f.directOrIndirectHoldingOrVotingPct with
      | some p => if decide (75 ≤ p) then .yes else .no
      | none => .pendingEvidence
    let topoOk : Option Bool :=
      f.topologyArt42s2_1.map (fun t => t != .otherNonQualifyingTopology)
    let countOk : Option Bool :=
      f.memberCount.map (fun n => decide (2 ≤ n))
    let bgList : List (Option Bool) :=
      [ topoOk
      , countOk
      , f.responsibleEntityRoOrSeDesignatedArt42s2_2
      , f.allMembersCitPayersSameArt41SystemArt42s3_2_b
      , f.allMembersSameArt16FiscalYearArt42s3_2_c
      , f.noMemberInAnotherCitGroupArt42s3_2_d
      , f.noMemberIsMicroTaxpayerArt42s3_2_e
      , f.noMemberUnderArt18Art42s3_2_f
      , f.noMemberInDissolutionOrLiquidationArt42s3_2_g ]
    let anyBgFalse : Bool := bgList.any (· == some false) || holdMet == .no
    let anyBgMissing : Bool := bgList.any (· == none) || holdMet == .pendingEvidence
    let bgMissing : List FactKey :=
      (if f.topologyArt42s2_1.isNone then [.inputFact "f_topology_art42s2_1" []] else []) ++
      (if f.memberCount.isNone then [.inputFact "f_member_count" []] else []) ++
      (if f.directOrIndirectHoldingOrVotingPct.isNone then
        [.inputFact "f_direct_or_indirect_holding_or_voting_pct" []] else []) ++
      (if f.responsibleEntityRoOrSeDesignatedArt42s2_2.isNone then
        [.inputFact "f_responsible_entity_ro_or_se_designated_art42s2_2" []] else []) ++
      (if f.allMembersCitPayersSameArt41SystemArt42s3_2_b.isNone then
        [.inputFact "f_all_members_cit_payers_same_art41_system_art42s3_2_b" []] else []) ++
      (if f.allMembersSameArt16FiscalYearArt42s3_2_c.isNone then
        [.inputFact "f_all_members_same_art16_fiscal_year_art42s3_2_c" []] else []) ++
      (if f.noMemberInAnotherCitGroupArt42s3_2_d.isNone then
        [.inputFact "f_no_member_in_another_cit_group_art42s3_2_d" []] else []) ++
      (if f.noMemberIsMicroTaxpayerArt42s3_2_e.isNone then
        [.inputFact "f_no_member_is_micro_taxpayer_art42s3_2_e" []] else []) ++
      (if f.noMemberUnderArt18Art42s3_2_f.isNone then
        [.inputFact "f_no_member_under_art18_art42s3_2_f" []] else []) ++
      (if f.noMemberInDissolutionOrLiquidationArt42s3_2_g.isNone then
        [.inputFact "f_no_member_in_dissolution_or_liquidation_art42s3_2_g" []] else [])
    -- Next-FY chronology: application MUST be filed in the fiscal year immediately preceding targetStartDay
    -- (`addCalendarYears stD (-1) ≤ appD`) AND at least 60 days prior (`appD + 60 ≤ stD`).
    let checkNextFy60 : Art42GroupBoolStatus :=
      match f.applicationFiledDay, f.targetConsolidationStartDay with
      | some appD, some stD =>
          let prevFyStart := addCalendarYears stD (-1)
          if decide (prevFyStart ≤ appD) && decide (appD + 60 ≤ stD) then .yes else .no
      | _, _ => .pendingEvidence
    match f.lifecycleMode with
    | .continuousMaintenanceCheckArt42s3_3 =>
        if anyBgFalse then
          { status := .ineligibleOrBreachDetected
          , holdingThreshold75PctMet := holdMet
          , sixtyDayPriorFilingMet := .notApplicable
          , fiveYearLockInEndYear := .notApplicable
          , renewalContinuationEndYearArt42s3_5 := .notApplicable
          , continuousConditionsIntactArt42s3_3 := .no }
        else if anyBgMissing then
          { status := .needsEvidence
          , holdingThreshold75PctMet := holdMet
          , sixtyDayPriorFilingMet := .notApplicable
          , fiveYearLockInEndYear := .notApplicable
          , renewalContinuationEndYearArt42s3_5 := .notApplicable
          , continuousConditionsIntactArt42s3_3 := .pendingEvidence
          , missingFacts := bgMissing }
        else
          { status := .eligibleAndCompliant
          , holdingThreshold75PctMet := .yes
          , sixtyDayPriorFilingMet := .notApplicable
          , fiveYearLockInEndYear := .notApplicable
          , renewalContinuationEndYearArt42s3_5 := .notApplicable
          , continuousConditionsIntactArt42s3_3 := .yes }
    | .initialFormationArt42s3_1_2 =>
        let pre2022Start : Bool :=
          match f.targetConsolidationStartDay with
          | some d => civilYearFromDay d < 2022
          | none => false
        if anyBgFalse || pre2022Start || f.holdingUninterruptedOneYearPriorArt42s3_2_a == some false
           || f.jointApplicationSignedByAllLegalReps == some false || checkNextFy60 == .no then
          { status := .ineligibleOrBreachDetected
          , holdingThreshold75PctMet := holdMet
          , sixtyDayPriorFilingMet := checkNextFy60
          , fiveYearLockInEndYear := .notApplicable
          , renewalContinuationEndYearArt42s3_5 := .notApplicable
          , continuousConditionsIntactArt42s3_3 := .notApplicable }
        else if anyBgMissing || f.holdingUninterruptedOneYearPriorArt42s3_2_a.isNone
                || f.jointApplicationSignedByAllLegalReps.isNone || checkNextFy60 == .pendingEvidence then
          let m : List FactKey := bgMissing ++
            (if f.holdingUninterruptedOneYearPriorArt42s3_2_a.isNone then
              [.inputFact "f_holding_uninterrupted_one_year_prior_art42s3_2_a" []] else []) ++
            (if f.jointApplicationSignedByAllLegalReps.isNone then
              [.inputFact "f_joint_application_signed_by_all_legal_reps" []] else []) ++
            (if f.applicationFiledDay.isNone then [.inputFact "f_application_filed_date" []] else []) ++
            (if f.targetConsolidationStartDay.isNone then [.inputFact "f_target_consolidation_start_date" []] else [])
          { status := .needsEvidence
          , holdingThreshold75PctMet := holdMet
          , sixtyDayPriorFilingMet := checkNextFy60
          , fiveYearLockInEndYear := .pendingEvidence
          , renewalContinuationEndYearArt42s3_5 := .notApplicable
          , continuousConditionsIntactArt42s3_3 := .notApplicable
          , missingFacts := m }
        else
          let startYr : Nat :=
            match f.targetConsolidationStartDay with
            | some d => civilYearFromDay d
            | none => 0
          { status := .eligibleAndCompliant
          , holdingThreshold75PctMet := .yes
          , sixtyDayPriorFilingMet := .yes
          , fiveYearLockInEndYear := .determined (startYr + 4)
          , renewalContinuationEndYearArt42s3_5 := .notApplicable
          , continuousConditionsIntactArt42s3_3 := .notApplicable }
    | .fiveYearRenewalArt42s3_5 =>
        let badYrs : Bool := match f.renewalContinuationYears with | some y => y == 0 | none => false
        -- Earliest initial 5-year cycle under Art. 45(6) is 2022..2026 -> earliest renewal starts in 2027!
        let pre2027Renewal : Bool :=
          match f.targetConsolidationStartDay with
          | some d => civilYearFromDay d < 2027 -- statutory-date: Codul fiscal Art. 45(6) (Legea nr. 296/2020)
          | none => false
        if badYrs then
          { status := .invalidInput
          , holdingThreshold75PctMet := holdMet
          , sixtyDayPriorFilingMet := checkNextFy60
          , fiveYearLockInEndYear := .notApplicable
          , renewalContinuationEndYearArt42s3_5 := .notApplicable
          , continuousConditionsIntactArt42s3_3 := .notApplicable }
        else if anyBgFalse || pre2027Renewal
                || f.completedFiveYearCycleBeforeRenewalArt42s3_5 == some false
                || f.jointApplicationSignedByAllLegalReps == some false
                || f.continuationPeriodDeclaredInRenewalArt42s3_5 == some false || checkNextFy60 == .no then
          { status := .ineligibleOrBreachDetected
          , holdingThreshold75PctMet := holdMet
          , sixtyDayPriorFilingMet := checkNextFy60
          , fiveYearLockInEndYear := .notApplicable
          , renewalContinuationEndYearArt42s3_5 := .notApplicable
          , continuousConditionsIntactArt42s3_3 := .notApplicable }
        else if anyBgMissing || f.completedFiveYearCycleBeforeRenewalArt42s3_5.isNone
                || f.jointApplicationSignedByAllLegalReps.isNone
                || f.continuationPeriodDeclaredInRenewalArt42s3_5.isNone
                || f.renewalContinuationYears.isNone || checkNextFy60 == .pendingEvidence then
          let m : List FactKey := bgMissing ++
            (if f.completedFiveYearCycleBeforeRenewalArt42s3_5.isNone then
              [.inputFact "f_completed_five_year_cycle_before_renewal_art42s3_5" []] else []) ++
            (if f.jointApplicationSignedByAllLegalReps.isNone then
              [.inputFact "f_joint_application_signed_by_all_legal_reps" []] else []) ++
            (if f.applicationFiledDay.isNone then [.inputFact "f_application_filed_date" []] else []) ++
            (if f.targetConsolidationStartDay.isNone then [.inputFact "f_target_consolidation_start_date" []] else []) ++
            (if f.continuationPeriodDeclaredInRenewalArt42s3_5.isNone then
              [.inputFact "f_continuation_period_declared_in_renewal_art42s3_5" []] else []) ++
            (if f.renewalContinuationYears.isNone then [.inputFact "f_renewal_continuation_years" []] else [])
          { status := .needsEvidence
          , holdingThreshold75PctMet := holdMet
          , sixtyDayPriorFilingMet := checkNextFy60
          , fiveYearLockInEndYear := .notApplicable
          , renewalContinuationEndYearArt42s3_5 := .pendingEvidence
          , continuousConditionsIntactArt42s3_3 := .notApplicable
          , missingFacts := m }
        else
          let startYr : Nat :=
            match f.targetConsolidationStartDay with
            | some d => civilYearFromDay d
            | none => 0
          let span : Nat := f.renewalContinuationYears.getD 5
          { status := .eligibleAndCompliant
          , holdingThreshold75PctMet := .yes
          , sixtyDayPriorFilingMet := .yes
          , fiveYearLockInEndYear := .notApplicable
          , renewalContinuationEndYearArt42s3_5 := .determined (startYr + span - 1)
          , continuousConditionsIntactArt42s3_3 := .notApplicable }

/-!
## 4. Member Entry, Exit, Reorganization & ANAF Notification Deadlines (`Art. 42^4(1)-(4)`)
-/

inductive Art42s4ChangeEventKind where
  | newMemberAdmissionArt42s4_1
  | conditionBreachExitArt42s4_2
  | reorganizationEntryArt42s4_3
  | reorganizationExitArt42s4_3
deriving DecidableEq, Repr

inductive Art42s4EffectiveTiming where
  | nextFiscalYearArt42s4_1
  | nextQuarterArt42s4_2
  | duringFiscalYearArt42s4_3
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art42s4Status where
  | changeValidAndTimelyNotified
  | changeIneligibleOrLateNotification
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art42s4MemberChangeFacts where
  changeEventKind : Art42s4ChangeEventKind
  meetsHoldingAndArt42s3_2Conditions : Option Bool
  amendmentApplicationSignedByAllLegalReps : Option Bool
  targetNextFiscalYearStartDay : Option Day
  generatingEventDay : Option Day
  notificationFiledDay : Option Day
deriving DecidableEq, Repr

structure Art42s4MemberChangeResult where
  status : Art42s4Status
  effectiveTiming : Art42s4EffectiveTiming
  notificationDeadline : Art42GroupDateStatus
  notificationTimely : Art42GroupBoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Evaluates `Art. 42^4(1)-(4)`:
    - `(1)` admission of a qualifying entity: effective **next fiscal year**, via signed amendment
      application communicated **at least 60 days before** target fiscal year start (`42^4(4)(a)`).
    - `(2)` loss of `42^2` pct. 1 or `42^3(2)(b)-(g)`: member exits **starting next quarter**,
      notified within **15 days** from the generating event (`42^4(4)(b)`).
    - `(3)` reorganization (BOTH entry AND exit): takes effect **during the fiscal year**,
      notified within **15 days** from the generating event (`42^4(4)(b)`). -/
private def art42s4Outcome (f : Art42s4MemberChangeFacts) : Art42s4MemberChangeResult :=
  match f.changeEventKind with
  | .newMemberAdmissionArt42s4_1 =>
      match f.meetsHoldingAndArt42s3_2Conditions, f.amendmentApplicationSignedByAllLegalReps, f.targetNextFiscalYearStartDay with
      | some false, _, _ | _, some false, _ =>
          { status := .changeIneligibleOrLateNotification
          , effectiveTiming := .notApplicable
          , notificationDeadline := .notApplicable
          , notificationTimely := .notApplicable }
      | some true, some true, some startD =>
          let dlDay : Day := startD - 60
          let prevFyStart : Day := addCalendarYears startD (-1)
          let dlOut : Art42GroupDateStatus := .determined dlDay
          if civilYearFromDay startD < 2023 then
            { status := .changeIneligibleOrLateNotification
            , effectiveTiming := .notApplicable
            , notificationDeadline := .notApplicable
            , notificationTimely := .no }
          else match f.notificationFiledDay with
          | none =>
              { status := .needsEvidence
              , effectiveTiming := .nextFiscalYearArt42s4_1
              , notificationDeadline := dlOut
              , notificationTimely := .pendingEvidence
              , missingFacts := [.inputFact "f_notification_filed_date" []] }
          | some filedD =>
              if decide (prevFyStart ≤ filedD) && decide (filedD ≤ dlDay) then
                { status := .changeValidAndTimelyNotified
                , effectiveTiming := .nextFiscalYearArt42s4_1
                , notificationDeadline := dlOut
                , notificationTimely := .yes }
              else
                { status := .changeIneligibleOrLateNotification
                , effectiveTiming := .notApplicable
                , notificationDeadline := dlOut
                , notificationTimely := .no }
      | _, _, _ =>
          let m : List FactKey :=
            (if f.meetsHoldingAndArt42s3_2Conditions.isNone then
              [.inputFact "f_meets_holding_and_art42s3_2_conditions" []] else []) ++
            (if f.amendmentApplicationSignedByAllLegalReps.isNone then
              [.inputFact "f_amendment_application_signed_by_all_legal_reps" []] else []) ++
            (if f.targetNextFiscalYearStartDay.isNone then
              [.inputFact "f_target_next_fiscal_year_start_date" []] else []) ++
            (if f.notificationFiledDay.isNone then [.inputFact "f_notification_filed_date" []] else [])
          { status := .needsEvidence
          , effectiveTiming := .pendingEvidence
          , notificationDeadline := .pendingEvidence
          , notificationTimely := .pendingEvidence
          , missingFacts := m }
  | .conditionBreachExitArt42s4_2 | .reorganizationEntryArt42s4_3 | .reorganizationExitArt42s4_3 =>
      let timing : Art42s4EffectiveTiming :=
        match f.changeEventKind with
        | .conditionBreachExitArt42s4_2 => .nextQuarterArt42s4_2
        | _ => .duringFiscalYearArt42s4_3
      match f.generatingEventDay with
      | none =>
          let m : List FactKey :=
            [.inputFact "f_generating_event_date" []] ++
            (if f.notificationFiledDay.isNone then [.inputFact "f_notification_filed_date" []] else [])
          { status := .needsEvidence
          , effectiveTiming := timing
          , notificationDeadline := .pendingEvidence
          , notificationTimely := .pendingEvidence
          , missingFacts := m }
      | some evD =>
          -- Art. 42^4(4)(b) + CPF Art. 75 + CPC Art. 181(1) pct. 2: 15-day procedural deadline
          -- excludes BOTH start day and expiry day -> evD + 16, then rolled to next working day!
          let dlOut : Art42GroupDateStatus := cpfAdjustedDate (evD + 16)
          match f.notificationFiledDay with
          | none =>
              { status := .needsEvidence
              , effectiveTiming := timing
              , notificationDeadline := dlOut
              , notificationTimely := .pendingEvidence
              , missingFacts := [.inputFact "f_notification_filed_date" []] }
          | some filedD =>
              if filedD < evD then
                { status := .invalidInput
                , effectiveTiming := .notApplicable
                , notificationDeadline := dlOut
                , notificationTimely := .notApplicable }
              else match dlOut with
              | .determined dl =>
                  if filedD ≤ dl then
                    { status := .changeValidAndTimelyNotified
                    , effectiveTiming := timing
                    , notificationDeadline := dlOut
                    , notificationTimely := .yes }
                  else
                    { status := .changeIneligibleOrLateNotification
                    , effectiveTiming := timing
                    , notificationDeadline := dlOut
                    , notificationTimely := .no }
              | _ =>
                  { status := .needsEvidence
                  , effectiveTiming := timing
                  , notificationDeadline := dlOut
                  , notificationTimely := .pendingEvidence }

/-!
## 5. YTD Consolidation, Notional Member Tax, Art. 22 Reserve, Fiscal Register & 70% Loss Recovery (`Arts. 42^5(1),(3),(4^1),(4^2),(5)` & `Arts. 42^7(2^1),(3)`)
-/

inductive Art42s5_42s7OperationKind where
  | memberNotionalCitForReliefArt42s5_4_1
  | art22ReserveAllocationAndRegisterArt42s5_4_2_5
  | groupLoss70PctRecoveryAtPaymentDeadlineArt42s7_2_1
  | postDissolutionLossRecoveryByResponsibleArt42s7_3
deriving DecidableEq, Repr

inductive Art42s5YtdPeriod where
  | q1Ytd
  | q2Ytd
  | q3Ytd
  | annualYtd
deriving DecidableEq, Repr

inductive Art42s5_42s7Status where
  | computed
  | nonCompliantRegisterOrExpiredLoss
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art42s7LossVintage where
  originYear : Nat
  availableLossLei : Rat
deriving DecidableEq, Repr

private def insertVintageFifo (v : Art42s7LossVintage) : List Art42s7LossVintage → List Art42s7LossVintage
  | [] => [v]
  | h :: t => if v.originYear ≤ h.originYear then v :: h :: t else h :: insertVintageFifo v t

private def sortVintagesFifo : List Art42s7LossVintage → List Art42s7LossVintage
  | [] => []
  | h :: t => insertVintageFifo h (sortVintagesFifo t)

/-- Allocates eligible vintages chronologically (FIFO) against a single shared `remainingCap`, returning
    `(totalRecovered, totalRemainingEligibleUnrecovered, anyEligibleVintageFound)`. -/
private def allocateFifoVintages (recYr : Nat) (remCap : Rat) : List Art42s7LossVintage → Rat × Rat × Bool
  | [] => (0, 0, false)
  | v :: rest =>
      let maxSpan : Nat := if v.originYear < 2024 then 7 else 5 -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 15 (Art. 31(1),(7))
      let elapsed : Nat := recYr - v.originYear
      if elapsed > maxSpan then
        allocateFifoVintages recYr remCap rest
      else
        let used := RatUtil.minRat v.availableLossLei remCap
        let leftover := RatUtil.clampNonneg (v.availableLossLei - used)
        let (rRec, rLeft, _) := allocateFifoVintages recYr (RatUtil.clampNonneg (remCap - used)) rest
        (used + rRec, leftover + rLeft, true)

structure Art42s5_42s7ConsolidationFacts where
  operationKind : Art42s5_42s7OperationKind
  ytdPeriodArt42s5_3 : Option Art42s5YtdPeriod
  memberYtdTaxableProfitLei : Option Rat
  groupDeductedArt22ReliefLei : Option Rat
  memberTransmittedArt22ReliefLei : Option Rat
  totalTransmittedArt22ReliefLei : Option Rat
  fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5 : Option Bool
  positiveTaxableProfitBaseLei : Option Rat
  lossVintagesFifo : Option (List Art42s7LossVintage) := none
  alreadyRecoveredUnder70PctCapThisPeriodLei : Option Rat := none
  availableLossCarryforwardLei : Option Rat
  lossOriginYear : Option Nat
  recoveryYear : Option Nat
  dissolvedAfterFiveYearPeriodArt42s7_3 : Option Bool
deriving DecidableEq, Repr

structure Art42s5_42s7ConsolidationResult where
  status : Art42s5_42s7Status
  computedAmountLei : Art42GroupAmountStatus
  remainingUnrecoveredEligibleLossLei : Art42GroupAmountStatus
  memberOwesNotionalTaxArt42s5_4_1 : Art42GroupBoolStatus
  notionalTaxTransmittedToResponsibleArt42s5_4_1 : Art42GroupBoolStatus
  art22MemberReserveRequiredLei : Art42GroupAmountStatus
  remainingStatutoryRecoveryYearsArt42s7_3 : Option Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Evaluates `Art. 42^5(1),(3),(4^1),(4^2),(5)` and `Art. 42^7(2^1),(3)`:
    - `(4^1)`: computes member quarterly/annual notional CIT (`16%`) solely for relief calculation.
    - `(4^2) + (5)`: ALWAYS computes and preserves the member's communicated `Art. 42^5(4^2)` share
      independently of fiscal-register compliance (distinguished from final `Art. 22(5)` booking).
    - `42^7(2^1)` & `(3)`: enforces earliest `2022` group loss origin (`Art. 45(6)`), earliest `2027`
      post-5-year dissolution recovery, and a single shared `70%` FIFO cap across multi-vintage ledgers
      (or remaining cap after `alreadyRecoveredUnder70PctCapThisPeriodLei` for single-vintage calls),
      in a covered recovery year. -/
private def art42s5_42s7Outcome
    (f : Art42s5_42s7ConsolidationFacts) : Art42s5_42s7ConsolidationResult :=
  let mkLossRes (st : Art42s5_42s7Status) (recOut remOut : Art42GroupAmountStatus) (remYrs : Option Nat)
      (missing : List FactKey := []) : Art42s5_42s7ConsolidationResult :=
    { status := st
    , computedAmountLei := recOut
    , remainingUnrecoveredEligibleLossLei := remOut
    , memberOwesNotionalTaxArt42s5_4_1 := .notApplicable
    , notionalTaxTransmittedToResponsibleArt42s5_4_1 := .notApplicable
    , art22MemberReserveRequiredLei := .notApplicable
    , remainingStatutoryRecoveryYearsArt42s7_3 := remYrs
    , missingFacts := missing }
  let lossMissingAll : List FactKey :=
    (if f.positiveTaxableProfitBaseLei.isNone then [.inputFact "f_positive_taxable_profit_base_lei" []] else []) ++
    (if f.recoveryYear.isNone then [.inputFact "f_recovery_year" []] else []) ++
    (if f.lossVintagesFifo.isNone then
      (if f.availableLossCarryforwardLei.isNone then [.inputFact "f_available_loss_carryforward_lei" []] else []) ++
      (if f.lossOriginYear.isNone then [.inputFact "f_loss_origin_year" []] else [])
    else []) ++
    (if f.alreadyRecoveredUnder70PctCapThisPeriodLei.isNone then
      [.inputFact "f_already_recovered_under70_pct_cap_this_period_lei" []] else [])
  -- A vintage past its horizon recovers nothing, and a zero cap or an unexpired loss of zero recovers zero, so
  -- profit and earlier cap use are asked only when they can change the amount.
  let evalLoss (isPostDiss : Bool) : Art42s5_42s7ConsolidationResult :=
    let expired := mkLossRes .nonCompliantRegisterOrExpiredLoss (.determined 0) (.determined 0) (some 0)
    let pending (m : List FactKey) := mkLossRes .needsEvidence .pendingEvidence .pendingEvidence none m
    let invalid := mkLossRes .invalidInput .notApplicable .notApplicable none
    let badProfit : Bool := match f.positiveTaxableProfitBaseLei with | some prof => decide (prof < 0) | none => false
    match f.recoveryYear with
    | none => pending lossMissingAll
    | some recYr =>
        if badProfit || (isPostDiss && recYr < 2027) then invalid -- statutory-date: Codul fiscal Art. 45(6) (Legea nr. 296/2020)
        else
          let cap70 : Option Rat := f.positiveTaxableProfitBaseLei.map fun prof => prof * (70 : Rat) / 100
          let capMissing : List FactKey :=
            (if f.positiveTaxableProfitBaseLei.isNone then [.inputFact "f_positive_taxable_profit_base_lei" []] else []) ++
            (if f.alreadyRecoveredUnder70PctCapThisPeriodLei.isNone then
              [.inputFact "f_already_recovered_under70_pct_cap_this_period_lei" []] else [])
          match f.lossVintagesFifo with
          | some vs =>
              -- F5: reject empty FIFO ledger as invalidInput (no empty-question needsEvidence dead-end)
              if vs.isEmpty then invalid
              else if vs.any (fun v => v.originYear < 2022 || recYr ≤ v.originYear || decide (v.availableLossLei < 0)) then
                invalid
              else
                let sorted := sortVintagesFifo vs
                let (_, unexpiredLoss, anyElig) := allocateFifoVintages recYr 0 sorted
                if !anyElig then expired
                else match cap70, f.alreadyRecoveredUnder70PctCapThisPeriodLei with
                | none, _ =>
                    -- No unexpired loss recovers nothing, whatever the result.
                    if unexpiredLoss == 0 then mkLossRes .computed (.determined 0) (.determined 0) none else pending capMissing
                | some cap, none =>
                    -- Art. 31(8): the 70% cap is shared within the period, so its earlier use is needed.
                    if cap == 0 || unexpiredLoss == 0 then
                      mkLossRes .computed (.determined 0) (.determined unexpiredLoss) none
                    else pending [.inputFact "f_already_recovered_under70_pct_cap_this_period_lei" []]
                | some cap, some priorRec =>
                    -- F5: validate prior same-period use against stated 70% cap (0 <= priorRec <= cap70)
                    if decide (priorRec < 0) || decide (cap < priorRec) then invalid
                    else
                      let (totRec, totLeft, _) := allocateFifoVintages recYr (RatUtil.clampNonneg (cap - priorRec)) sorted
                      mkLossRes .computed (.determined totRec) (.determined totLeft) none
          | none =>
              match f.availableLossCarryforwardLei, f.lossOriginYear with
              | some loss, some origYr =>
                  if decide (loss < 0) || origYr < 2022 || recYr ≤ origYr then invalid
                  else
                    let maxSpan : Nat := if origYr < 2024 then 7 else 5 -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 15 (Art. 31(1),(7))
                    let elapsed : Nat := recYr - origYr
                    if elapsed > maxSpan then expired
                    else
                      let recover (remCap : Rat) : Art42s5_42s7ConsolidationResult :=
                        let recAmt := RatUtil.minRat loss remCap
                        mkLossRes .computed (.determined recAmt) (.determined (RatUtil.clampNonneg (loss - recAmt)))
                          (some (maxSpan - elapsed))
                      match cap70, f.alreadyRecoveredUnder70PctCapThisPeriodLei with
                      | some cap, some priorRec =>
                          if decide (priorRec < 0) || decide (cap < priorRec) then invalid
                          else recover (RatUtil.clampNonneg (cap - priorRec))
                      | some cap, none =>
                          if cap == 0 || loss == 0 then recover 0
                          else pending [.inputFact "f_already_recovered_under70_pct_cap_this_period_lei" []]
                      | none, _ => if loss == 0 then recover 0 else pending capMissing
              | _, _ => pending lossMissingAll
  match f.operationKind with
  | .memberNotionalCitForReliefArt42s5_4_1 =>
      match f.ytdPeriodArt42s5_3, f.memberYtdTaxableProfitLei with
      | some _, some prof =>
          let notional : Rat := if prof ≤ 0 then 0 else prof * (16 : Rat) / 100
          { status := .computed
          , computedAmountLei := .determined notional
          , remainingUnrecoveredEligibleLossLei := .notApplicable
          , memberOwesNotionalTaxArt42s5_4_1 := .no
          , notionalTaxTransmittedToResponsibleArt42s5_4_1 := .no
          , art22MemberReserveRequiredLei := .notApplicable
          , remainingStatutoryRecoveryYearsArt42s7_3 := none }
      | _, _ =>
          let m : List FactKey :=
            (if f.ytdPeriodArt42s5_3.isNone then [.inputFact "f_ytd_period_art42s5_3" []] else []) ++
            (if f.memberYtdTaxableProfitLei.isNone then [.inputFact "f_member_ytd_taxable_profit_lei" []] else [])
          { status := .needsEvidence
          , computedAmountLei := .pendingEvidence
          , remainingUnrecoveredEligibleLossLei := .notApplicable
          , memberOwesNotionalTaxArt42s5_4_1 := .no
          , notionalTaxTransmittedToResponsibleArt42s5_4_1 := .no
          , art22MemberReserveRequiredLei := .notApplicable
          , remainingStatutoryRecoveryYearsArt42s7_3 := none
          , missingFacts := m }
  | .art22ReserveAllocationAndRegisterArt42s5_4_2_5 =>
      -- Finding 6: compute & preserve the communicated Art. 42^5(4^2) relief share INDEPENDENTLY
      -- of Art. 42^5(5) fiscal-register compliance!
      let shareCheck : Option (Option Rat) :=
        match f.groupDeductedArt22ReliefLei, f.memberTransmittedArt22ReliefLei, f.totalTransmittedArt22ReliefLei with
        | some grpDed, some memClaim, some totClaim =>
            if grpDed < 0 || memClaim < 0 || totClaim ≤ 0 || totClaim < memClaim || totClaim < grpDed then
              some none -- invalidInput
            else
              some (some (grpDed * (memClaim / totClaim)))
        | _, _, _ => none -- missing arithmetic inputs
      match shareCheck with
      | some none =>
          { status := .invalidInput
          , computedAmountLei := .notApplicable
          , remainingUnrecoveredEligibleLossLei := .notApplicable
          , memberOwesNotionalTaxArt42s5_4_1 := .notApplicable
          , notionalTaxTransmittedToResponsibleArt42s5_4_1 := .notApplicable
          , art22MemberReserveRequiredLei := .notApplicable
          , remainingStatutoryRecoveryYearsArt42s7_3 := none }
      | some (some share) =>
          let st : Art42s5_42s7Status :=
            match f.fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5 with
            | some true => .computed
            | some false => .nonCompliantRegisterOrExpiredLoss
            | none => .needsEvidence
          let m : List FactKey :=
            if f.fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5.isNone then
              [.inputFact "f_fiscal_register_records_all_members_and_own_amounts_art42s5_5" []]
            else []
          { status := st
          , computedAmountLei := .determined share
          , remainingUnrecoveredEligibleLossLei := .notApplicable
          , memberOwesNotionalTaxArt42s5_4_1 := .notApplicable
          , notionalTaxTransmittedToResponsibleArt42s5_4_1 := .notApplicable
          , art22MemberReserveRequiredLei := .determined share
          , remainingStatutoryRecoveryYearsArt42s7_3 := none
          , missingFacts := m }
      | none =>
          let st : Art42s5_42s7Status :=
            match f.fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5 with
            | some false => .nonCompliantRegisterOrExpiredLoss
            | _ => .needsEvidence
          let m : List FactKey :=
            if st == .needsEvidence then
              (if f.fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5.isNone then
                [.inputFact "f_fiscal_register_records_all_members_and_own_amounts_art42s5_5" []] else []) ++
              (if f.groupDeductedArt22ReliefLei.isNone then [.inputFact "f_group_deducted_art22_relief_lei" []] else []) ++
              (if f.memberTransmittedArt22ReliefLei.isNone then [.inputFact "f_member_transmitted_art22_relief_lei" []] else []) ++
              (if f.totalTransmittedArt22ReliefLei.isNone then [.inputFact "f_total_transmitted_art22_relief_lei" []] else [])
            else []
          { status := st
          , computedAmountLei := .pendingEvidence
          , remainingUnrecoveredEligibleLossLei := .notApplicable
          , memberOwesNotionalTaxArt42s5_4_1 := .notApplicable
          , notionalTaxTransmittedToResponsibleArt42s5_4_1 := .notApplicable
          , art22MemberReserveRequiredLei := .pendingEvidence
          , remainingStatutoryRecoveryYearsArt42s7_3 := none
          , missingFacts := m }
  | .groupLoss70PctRecoveryAtPaymentDeadlineArt42s7_2_1 =>
      match f.ytdPeriodArt42s5_3 with
      | none =>
          mkLossRes .needsEvidence .pendingEvidence .pendingEvidence none
            ([.inputFact "f_ytd_period_art42s5_3" []] ++ lossMissingAll)
      | some _ => evalLoss false
  | .postDissolutionLossRecoveryByResponsibleArt42s7_3 =>
      match f.dissolvedAfterFiveYearPeriodArt42s7_3 with
      | some false => mkLossRes .nonCompliantRegisterOrExpiredLoss (.determined 0) (.determined 0) (some 0)
      | none =>
          mkLossRes .needsEvidence .pendingEvidence .pendingEvidence none
            ([.inputFact "f_dissolved_after_five_year_period_art42s7_3" []] ++ lossMissingAll)
      | some true => evalLoss true

/-- First recovery year whose `Art. 31` and `Art. 42^7` wording the corpus holds. -/
def art42s7FirstCoveredRecoveryYear : Nat := 2025

/-- `Art. 42^5` and `Art. 42^7`: a group loss recovery year before `art42s7FirstCoveredRecoveryYear` is before
    coverage, whatever the other facts say. Every other case is `art42s5_42s7Outcome`. -/
def evalArt42s5_42s7ConsolidationNotionalTaxRegisterAndLossRecovery
    (f : Art42s5_42s7ConsolidationFacts) : Verdict Art42s5_42s7ConsolidationResult :=
  match f.operationKind, f.recoveryYear with
  | .groupLoss70PctRecoveryAtPaymentDeadlineArt42s7_2_1, some y
  | .postDissolutionLossRecoveryByResponsibleArt42s7_3, some y =>
      if y < art42s7FirstCoveredRecoveryYear then
        .blocked (.beforeCoverage (ymd art42s7FirstCoveredRecoveryYear 1 1))
      else .value (art42s5_42s7Outcome f)
  | _, _ => .value (art42s5_42s7Outcome f)

/-!
## 6. Early Member Exit, Group Dissolution, Recalculation & Safe-Harbor Exceptions (`Art. 42^8(1)-(5)`)
-/

inductive Art42s8ExitScenario where
  | singleMemberConditionBreachArt42s8_1
  | groupDissolutionByBreachOrUnder2MembersArt42s8_2
  | shareSaleDropBelow25PctExceptionArt42s8_3_a
  | statutoryDissolutionExceptionArt42s8_3_b
  | reorganizationArt32Or33ExceptionArt42s8_3_c
  | voluntaryAllMembersDissolutionArt42s8_5
deriving DecidableEq, Repr

inductive Art42s8RecalcScope where
  | departingMemberAndResponsibleGroupArt42s8_1
  | allMembersAndResponsibleGroupArt42s8_2_5
  | noRecalculationSafeHarborOrCompleted5Years
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art42s8Status where
  | recalculationAndAccessoriesRequired
  | exemptFromRecalculationInspectionAndNoticeRequired
  | noExitHolding75PctStillMaintained
  | ordinaryPostFiveYearExitNoRecalc
  | voluntaryDissolutionInvalidNotUnanimous
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art42s8ExitFacts where
  exitScenario : Art42s8ExitScenario
  completedConsolidationYears : Option Nat
  remainingCompliantMemberCount : Option Nat
  retainedParticipationPctAfterSale : Option Rat
  retainedVotingRightsPctAfterSale : Option Rat
  allMembersUnanimouslyRequestedArt42s8_5 : Option Bool
deriving DecidableEq, Repr

structure Art42s8ExitResult where
  status : Art42s8Status
  recalculationScope : Art42s8RecalcScope
  rectifyingReturnMandatoryArt42s8 : Art42GroupBoolStatus
  cpfAccessoriesContingentOnAdditionalTaxArt42s8 : Art42GroupBoolStatus
  departingMemberIndividualFilingArt41_42Required : Art42GroupBoolStatus
  responsibleEntityChangeNoticeRequiredArt42s8_4 : Art42GroupBoolStatus
  mandatoryFiscalInspectionRequiredArt42s8_4 : Art42GroupBoolStatus
  voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 : Art42GroupBoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Evaluates `Art. 42^8(1)-(5)`:
    - Share sale (`(3)(a)`): FIRST checks whether EITHER `retainedParticipationPct ≥ 75` OR
      `retainedVotingRightsPct ≥ 75` (in which case NO exit occurs -> `noExitHolding75PctStillMaintained`).
      Only after loss of ALL 75% holding alternatives does `< 25%` safe harbor apply.
    - Reorganization (`(3)(c)`) and statutory dissolution (`(3)(b)`) in a continuing group ALWAYS
      trigger `Art. 42^8(4)` mandatory fiscal inspection even when `completedConsolidationYears ≥ 5`!
    - Separates mandatory rectifying returns from contingent CPF accessories (due only if recalculation
      produces additional tax) and surfaces next-FY voluntary dissolution under `(5)`. -/
def evalArt42s8EarlyExitDissolutionAndExceptions (f : Art42s8ExitFacts) : Art42s8ExitResult :=
  let badPart : Bool := match f.retainedParticipationPctAfterSale with | some p => decide (p < 0) || decide (100 < p) | none => false
  let badVote : Bool := match f.retainedVotingRightsPctAfterSale with | some p => decide (p < 0) || decide (100 < p) | none => false
  if badPart || badVote then
    { status := .invalidInput
    , recalculationScope := .notApplicable
    , rectifyingReturnMandatoryArt42s8 := .notApplicable
    , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .notApplicable
    , departingMemberIndividualFilingArt41_42Required := .notApplicable
    , responsibleEntityChangeNoticeRequiredArt42s8_4 := .notApplicable
    , mandatoryFiscalInspectionRequiredArt42s8_4 := .notApplicable
    , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable }
  else match f.exitScenario with
  | .statutoryDissolutionExceptionArt42s8_3_b | .reorganizationArt32Or33ExceptionArt42s8_3_c =>
      -- Finding 4: reorganization or statutory dissolution in a continuing group ALWAYS requires
      -- Art. 42^8(4) mandatory tax inspection & notice (even if completedConsolidationYears ≥ 5)!
      match f.completedConsolidationYears with
      | none =>
          { status := .needsEvidence
          , recalculationScope := .noRecalculationSafeHarborOrCompleted5Years
          , rectifyingReturnMandatoryArt42s8 := .no
          , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .no
          , departingMemberIndividualFilingArt41_42Required := .yes
          , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
          , mandatoryFiscalInspectionRequiredArt42s8_4 := .yes
          , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable
          , missingFacts := [.inputFact "f_completed_consolidation_years" []] }
      | some _ =>
          { status := .exemptFromRecalculationInspectionAndNoticeRequired
          , recalculationScope := .noRecalculationSafeHarborOrCompleted5Years
          , rectifyingReturnMandatoryArt42s8 := .no
          , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .no
          , departingMemberIndividualFilingArt41_42Required := .yes
          , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
          , mandatoryFiscalInspectionRequiredArt42s8_4 := .yes
          , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable }
  | .shareSaleDropBelow25PctExceptionArt42s8_3_a =>
      -- Finding 4: FIRST verify whether ANY qualifying 75% holding alternative (capital OR votes) remains!
      let partGe75 : Bool := match f.retainedParticipationPctAfterSale with | some p => decide (75 ≤ p) | none => false
      let voteGe75 : Bool := match f.retainedVotingRightsPctAfterSale with | some v => decide (75 ≤ v) | none => false
      if partGe75 || voteGe75 then
        { status := .noExitHolding75PctStillMaintained
        , recalculationScope := .notApplicable
        , rectifyingReturnMandatoryArt42s8 := .no
        , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .no
        , departingMemberIndividualFilingArt41_42Required := .no
        , responsibleEntityChangeNoticeRequiredArt42s8_4 := .no
        , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
        , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable }
      else match f.completedConsolidationYears, f.retainedParticipationPctAfterSale, f.retainedVotingRightsPctAfterSale with
      | some yrs, some p, some v =>
          -- F4: Test Art. 42^8(3)(a) strict <25% sale exception BEFORE ordinary 5-year expiry,
          -- matching CitIntlPillar2.evalFiscalGroupExit: Art. 42^8(4) mandatory fiscal inspection
          -- still applies in a continuing group after year 5 when a share sale drops below 25%!
          if decide (p < 25) || decide (v < 25) then
            { status := .exemptFromRecalculationInspectionAndNoticeRequired
            , recalculationScope := .noRecalculationSafeHarborOrCompleted5Years
            , rectifyingReturnMandatoryArt42s8 := .no
            , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .no
            , departingMemberIndividualFilingArt41_42Required := .yes
            , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
            , mandatoryFiscalInspectionRequiredArt42s8_4 := .yes
            , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable }
          else if 5 ≤ yrs then
            { status := .ordinaryPostFiveYearExitNoRecalc
            , recalculationScope := .noRecalculationSafeHarborOrCompleted5Years
            , rectifyingReturnMandatoryArt42s8 := .no
            , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .no
            , departingMemberIndividualFilingArt41_42Required := .yes
            , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
            , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
            , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable }
          else match f.remainingCompliantMemberCount with
          | none =>
              { status := .needsEvidence
              , recalculationScope := .pendingEvidence
              , rectifyingReturnMandatoryArt42s8 := .yes
              , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .yes
              , departingMemberIndividualFilingArt41_42Required := .yes
              , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
              , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
              , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable
              , missingFacts := [.inputFact "f_remaining_compliant_member_count" []] }
          | some rem =>
              let scope : Art42s8RecalcScope :=
                if 2 ≤ rem then .departingMemberAndResponsibleGroupArt42s8_1
                else .allMembersAndResponsibleGroupArt42s8_2_5
              { status := .recalculationAndAccessoriesRequired
              , recalculationScope := scope
              , rectifyingReturnMandatoryArt42s8 := .yes
              , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .yes
              , departingMemberIndividualFilingArt41_42Required := .yes
              , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
              , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
              , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable }
      | _, _, _ =>
          let m : List FactKey :=
            (if f.completedConsolidationYears.isNone then [.inputFact "f_completed_consolidation_years" []] else []) ++
            (if f.retainedParticipationPctAfterSale.isNone then
              [.inputFact "f_retained_participation_pct_after_sale_pct" []] else []) ++
            (if f.retainedVotingRightsPctAfterSale.isNone then
              [.inputFact "f_retained_voting_rights_pct_after_sale_pct" []] else [])
          { status := .needsEvidence
          , recalculationScope := .pendingEvidence
          , rectifyingReturnMandatoryArt42s8 := .pendingEvidence
          , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .pendingEvidence
          , departingMemberIndividualFilingArt41_42Required := .pendingEvidence
          , responsibleEntityChangeNoticeRequiredArt42s8_4 := .pendingEvidence
          , mandatoryFiscalInspectionRequiredArt42s8_4 := .pendingEvidence
          , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable
          , missingFacts := m }
  | .voluntaryAllMembersDissolutionArt42s8_5 =>
      match f.allMembersUnanimouslyRequestedArt42s8_5, f.completedConsolidationYears with
      | some false, _ =>
          { status := .voluntaryDissolutionInvalidNotUnanimous
          , recalculationScope := .notApplicable
          , rectifyingReturnMandatoryArt42s8 := .notApplicable
          , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .notApplicable
          , departingMemberIndividualFilingArt41_42Required := .notApplicable
          , responsibleEntityChangeNoticeRequiredArt42s8_4 := .no
          , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
          , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .no }
      | some true, some yrs =>
          if 5 ≤ yrs then
            { status := .ordinaryPostFiveYearExitNoRecalc
            , recalculationScope := .noRecalculationSafeHarborOrCompleted5Years
            , rectifyingReturnMandatoryArt42s8 := .no
            , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .no
            , departingMemberIndividualFilingArt41_42Required := .yes
            , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
            , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
            , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .yes }
          else
            { status := .recalculationAndAccessoriesRequired
            , recalculationScope := .allMembersAndResponsibleGroupArt42s8_2_5
            , rectifyingReturnMandatoryArt42s8 := .yes
            , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .yes
            , departingMemberIndividualFilingArt41_42Required := .yes
            , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
            , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
            , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .yes }
      | _, _ =>
          let m : List FactKey :=
            (if f.allMembersUnanimouslyRequestedArt42s8_5.isNone then
              [.inputFact "f_all_members_unanimously_requested_art42s8_5" []] else []) ++
            (if f.completedConsolidationYears.isNone then [.inputFact "f_completed_consolidation_years" []] else [])
          { status := .needsEvidence
          , recalculationScope := .pendingEvidence
          , rectifyingReturnMandatoryArt42s8 := .pendingEvidence
          , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .pendingEvidence
          , departingMemberIndividualFilingArt41_42Required := .pendingEvidence
          , responsibleEntityChangeNoticeRequiredArt42s8_4 := .pendingEvidence
          , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
          , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .pendingEvidence
          , missingFacts := m }
  | .singleMemberConditionBreachArt42s8_1 | .groupDissolutionByBreachOrUnder2MembersArt42s8_2 =>
      match f.completedConsolidationYears with
      | none =>
          { status := .needsEvidence
          , recalculationScope := .pendingEvidence
          , rectifyingReturnMandatoryArt42s8 := .pendingEvidence
          , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .pendingEvidence
          , departingMemberIndividualFilingArt41_42Required := .pendingEvidence
          , responsibleEntityChangeNoticeRequiredArt42s8_4 := .pendingEvidence
          , mandatoryFiscalInspectionRequiredArt42s8_4 := .pendingEvidence
          , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable
          , missingFacts := [.inputFact "f_completed_consolidation_years" []] }
      | some yrs =>
          if 5 ≤ yrs then
            { status := .ordinaryPostFiveYearExitNoRecalc
            , recalculationScope := .noRecalculationSafeHarborOrCompleted5Years
            , rectifyingReturnMandatoryArt42s8 := .no
            , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .no
            , departingMemberIndividualFilingArt41_42Required := .yes
            , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
            , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
            , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable }
          else if f.exitScenario == .groupDissolutionByBreachOrUnder2MembersArt42s8_2 then
            { status := .recalculationAndAccessoriesRequired
            , recalculationScope := .allMembersAndResponsibleGroupArt42s8_2_5
            , rectifyingReturnMandatoryArt42s8 := .yes
            , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .yes
            , departingMemberIndividualFilingArt41_42Required := .yes
            , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
            , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
            , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable }
          else match f.remainingCompliantMemberCount with
          | none =>
              { status := .needsEvidence
              , recalculationScope := .pendingEvidence
              , rectifyingReturnMandatoryArt42s8 := .yes
              , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .yes
              , departingMemberIndividualFilingArt41_42Required := .yes
              , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
              , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
              , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable
              , missingFacts := [.inputFact "f_remaining_compliant_member_count" []] }
          | some rem =>
              let scope : Art42s8RecalcScope :=
                if 2 ≤ rem then .departingMemberAndResponsibleGroupArt42s8_1
                else .allMembersAndResponsibleGroupArt42s8_2_5
              { status := .recalculationAndAccessoriesRequired
              , recalculationScope := scope
              , rectifyingReturnMandatoryArt42s8 := .yes
              , cpfAccessoriesContingentOnAdditionalTaxArt42s8 := .yes
              , departingMemberIndividualFilingArt41_42Required := .yes
              , responsibleEntityChangeNoticeRequiredArt42s8_4 := .yes
              , mandatoryFiscalInspectionRequiredArt42s8_4 := .no
              , voluntaryDissolutionEffectiveNextFiscalYearArt42s8_5 := .notApplicable }

/-!
## 7. Declarations, Quarterly Advances, Transfer Pricing Files & Joint-and-Several Liability (`Arts. 42^6, 42^9(1)-(5), 42^10`)
-/

inductive Art42s6_9_10CheckKind where
  | quarterlySystemDeadlinesArt42s9_1_2
  | annualAdvancesQuarterlyArt42s9_3
  | consolidatedAnnualAndSponsorshipReturnsArt42s9_4_5
  | transferPricingFilePresentationArt42s6
  | jointLiabilityAndFiscalControlArt42s10
deriving DecidableEq, Repr

inductive Art42s9Quarter where
  | q1
  | q2
  | q3
  | q4AnnualFinalization
  | q4AdvanceDec25Art41_8
deriving DecidableEq, Repr

inductive Art42s9FiscalPeriodKind where
  | ordinaryCalendarYear
  | modifiedFiscalYearArt16_5
  | specialPeriodDissolutionOrLiquidationArt41_16_17
deriving DecidableEq, Repr

inductive Art42s9ZeroPriorCitBasis where
  | art41_7_or_10_accountingProfitAdvances
  | art41_11_expiredExemptionBase
deriving DecidableEq, Repr

inductive Art42s6_9_10Status where
  | compliantOrDetermined
  | nonCompliantObligationBreached
  | memberOutsidePeriodNoJointLiability
  | referSpecialPeriodArt41_16_17
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art42s6_9_10ComplianceFacts where
  checkKind : Art42s6_9_10CheckKind
  taxYear : Nat
  fiscalYearPeriodKind : Option Art42s9FiscalPeriodKind := none
  modifiedFiscalYearEndDay : Option Day := none
  quarterArt42s9 : Option Art42s9Quarter
  usesOug153June25AnnualDeadline : Option Bool
  priorYearAggregatedMembersCitLei : Option Rat
  art41ZeroPriorCitBasis : Option Art42s9ZeroPriorCitBasis := none
  expiredExemptMembersCitLeiArt41_11 : Option Rat := none
  cpiIndexAdjustmentPct : Option Rat
  q1ConsolidatedAccountingProfitLeiArt41_10_1 : Option Rat := none
  allMemberIndividualD101AttachedArt42s9_4 : Option Bool
  hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 : Option Bool
  tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 : Option Bool
  tpFilePresentedByResponsibleEntityArt42s6 : Option Bool
  taxDebtRelatesToMembershipPeriodArt42s10 : Option Bool
  memberSubmitsToCompetentFiscalControlArt42s10 : Option Bool
deriving DecidableEq, Repr

structure Art42s6_9_10ComplianceResult where
  status : Art42s6_9_10Status
  applicableDeadline : Art42GroupDateStatus
  memberCommunicationDeadlineArt42s9_1 : Art42GroupDateStatus
  quarterlyAdvanceAmountLei : Art42GroupAmountStatus
  sponsorshipInformativeReturnRequiredArt42s9_5 : Art42GroupBoolStatus
  memberJointlyAndSeverallyLiableArt42s10 : Art42GroupBoolStatus
  memberFiscalControlCompliantArt42s10 : Art42GroupBoolStatus
  responsibleEntityPresentationValidArt42s6 : Art42GroupBoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Evaluates `Art. 42^9(1)-(5)`, `Art. 42`, `Art. 45(8),(21^4)`, `Art. 41(7),(8),(10),(10^1)`,
    `CPF 75`/`155(2)`, `Art. 42^6`, and `Art. 42^10`:
    - Ordinary calendar-year annual D101 deadline is ALWAYS **25 June of `y + 1`** from 2026 (`Art. 45(21^4)`),
      independent of `usesOug153June25AnnualDeadline`; modified fiscal years compute ALL fiscal quarters
      and the 6th-month annual D101 from `modifiedFiscalYearEndDay`, rejecting chronologically impossible closes;
      ALL 25 December central deadlines pull back to 21 December or prior working day (`CPF 155(2)`).
    - Preserves `memberCommunicationDeadlineArt42s9_1` separately from central `applicableDeadline`.
    - Under `Art. 41(10^1)` (`taxYear ≥ 2026`), `Art. 45(8)` (`2022..2026` with OUG 153), and `Art. 41(7)/(10)`
      (zero prior-year CIT / prior fiscal loss), quarterly advances apply **16% to positive consolidated
      accounting profit** (0 if ≤ 0) BEFORE requesting prior CIT or CPI.
    - Gates `specialPeriodDissolutionOrLiquidationArt41_16_17` across quarterly, advance, and annual checks.
    - `Art. 42^10` reports `memberJointlyAndSeverallyLiableArt42s10` independently of `memberFiscalControlCompliantArt42s10`. -/
private def art42s6_9_10Outcome
    (f : Art42s6_9_10ComplianceFacts) : Art42s6_9_10ComplianceResult :=
  let mkR (st : Art42s6_9_10Status) (dl : Art42GroupDateStatus := .notApplicable)
      (adv : Art42GroupAmountStatus := .notApplicable) (spon : Art42GroupBoolStatus := .notApplicable)
      (liab : Art42GroupBoolStatus := .notApplicable) (ctrl : Art42GroupBoolStatus := .notApplicable)
      (tp : Art42GroupBoolStatus := .notApplicable)
      (commDl : Art42GroupDateStatus := .notApplicable)
      (missing : List FactKey := []) : Art42s6_9_10ComplianceResult :=
    { status := st, applicableDeadline := dl, memberCommunicationDeadlineArt42s9_1 := commDl
    , quarterlyAdvanceAmountLei := adv
    , sponsorshipInformativeReturnRequiredArt42s9_5 := spon
    , memberJointlyAndSeverallyLiableArt42s10 := liab
    , memberFiscalControlCompliantArt42s10 := ctrl
    , responsibleEntityPresentationValidArt42s6 := tp
    , missingFacts := missing }
  let badPrior : Bool := match f.priorYearAggregatedMembersCitLei with | some v => decide (v < 0) | none => false
  let badCpi : Bool := match f.cpiIndexAdjustmentPct with | some c => decide (c < -100) | none => false
  if f.taxYear < 2022 || badPrior || badCpi then
    mkR .invalidInput
  else
    let y : Int := (f.taxYear : Int)
    -- F1: Enforce ONE unambiguous start year (`taxYear`) and NEVER silently ignore a supplied `modifiedFiscalYearEndDay`:
    -- - explicit `ordinaryCalendarYear` + supplied `modifiedFiscalYearEndDay` -> `.invalidInput`
    -- - omitted `fiscalYearPeriodKind` + supplied `modifiedFiscalYearEndDay` -> `.needsEvidence` (clarify period kind!)
    let resolvePeriodKind : Except (Option Art42s6_9_10Status) Art42s9FiscalPeriodKind :=
      match f.fiscalYearPeriodKind, f.modifiedFiscalYearEndDay with
      | some .ordinaryCalendarYear, some _ => .error (some .invalidInput)
      | none, some _ => .error none
      | some pk, _ => .ok pk
      | none, none => .ok .ordinaryCalendarYear
    -- A regular 12-month Art. 16(5) modified FY starting in `taxYear` (`y`) closes in month 1..11 of `y + 1`!
    -- (Rejects `ey == y` so the same closing date e.g. 2026-06-30 can NEVER be evaluated under two conflicting start years!)
    let modFyEndValid (endD : Day) : Bool :=
      let (ey, em, ed) := Core.dayToYmd endD
      decide (1 ≤ em && em ≤ 11) && decide (ed == daysInMonth ey em) && decide (ey == y + 1)
    -- Resolve nominal (year, month) for quarterly central/communication deadlines and annual D101 deadline
    -- Returns: `Except (Option Art42s6_9_10Status) (Art42GroupDateStatus × Art42GroupDateStatus)`
    -- where `.error (some err)` = invalidInput/referSpecialPeriod, `.error none` = needsEvidence.
    let resolveAnnualDeadline : Except (Option Art42s6_9_10Status) Art42GroupDateStatus := do
      let periodKind ← resolvePeriodKind
      match periodKind with
      | .specialPeriodDissolutionOrLiquidationArt41_16_17 => .error (some .referSpecialPeriodArt41_16_17)
      | .ordinaryCalendarYear =>
          if 2026 ≤ f.taxYear then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 13-14 (Art. 42^9(4), Art. 45(21^4))
            .ok (cpfCentralDeadline (y + 1) 6 25)
          else match f.usesOug153June25AnnualDeadline with
          | some true => .ok (cpfCentralDeadline (y + 1) 6 25)
          | some false => .ok (cpfCentralDeadline (y + 1) 3 25)
          | none => .error none
      | .modifiedFiscalYearArt16_5 =>
          match f.modifiedFiscalYearEndDay with
          | none => .error none
          | some endD =>
              if !modFyEndValid endD then .error (some .invalidInput)
              else
                let (ey, em, _) := Core.dayToYmd endD
                if 2026 ≤ f.taxYear then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 13-14 (Art. 42^9(4), Art. 45(21^4))
                  let (ty, tm) := addMonthsYM ey em 6
                  .ok (cpfCentralDeadline ty tm 25)
                else match f.usesOug153June25AnnualDeadline with
                | some true =>
                    let (ty, tm) := addMonthsYM ey em 6
                    .ok (cpfCentralDeadline ty tm 25)
                | some false =>
                    let (ty, tm) := addMonthsYM ey em 3
                    .ok (cpfCentralDeadline ty tm 25)
                | none => .error none
    let resolveQuarterDeadlines (q : Art42s9Quarter) (isAdvance : Bool) :
        Except (Option Art42s6_9_10Status) (Art42GroupDateStatus × Art42GroupDateStatus) := do
      let periodKind ← resolvePeriodKind
      match periodKind with
      | .specialPeriodDissolutionOrLiquidationArt41_16_17 => .error (some .referSpecialPeriodArt41_16_17)
      | .ordinaryCalendarYear =>
          match q with
          | .q1 => .ok (cpfCentralDeadline y 4 25, cpfAdjustedDate (ymd y 4 25))
          | .q2 => .ok (cpfCentralDeadline y 7 25, cpfAdjustedDate (ymd y 7 25))
          | .q3 => .ok (cpfCentralDeadline y 10 25, cpfAdjustedDate (ymd y 10 25))
          | .q4AdvanceDec25Art41_8 =>
              if isAdvance then .ok (cpfCentralDeadline y 12 25, .notApplicable)
              else .error (some .invalidInput)
          | .q4AnnualFinalization =>
              if isAdvance then .error (some .invalidInput)
              else do
                let annDl ← resolveAnnualDeadline
                .ok (annDl, annDl)
      | .modifiedFiscalYearArt16_5 =>
          match f.modifiedFiscalYearEndDay with
          | none => .error none
          | some endD =>
              if !modFyEndValid endD then .error (some .invalidInput)
              else
                let (ey, em, _) := Core.dayToYmd endD
                match q with
                | .q1 =>
                    let (qy, qm) := addMonthsYM ey em (-8)
                    .ok (cpfCentralDeadline qy qm 25, cpfAdjustedDate (ymd qy qm 25))
                | .q2 =>
                    let (qy, qm) := addMonthsYM ey em (-5)
                    .ok (cpfCentralDeadline qy qm 25, cpfAdjustedDate (ymd qy qm 25))
                | .q3 =>
                    let (qy, qm) := addMonthsYM ey em (-2)
                    .ok (cpfCentralDeadline qy qm 25, cpfAdjustedDate (ymd qy qm 25))
                | .q4AdvanceDec25Art41_8 =>
                    if isAdvance then .ok (cpfCentralDeadline ey em 25, .notApplicable)
                    else .error (some .invalidInput)
                | .q4AnnualFinalization =>
                    if isAdvance then .error (some .invalidInput)
                    else do
                      let annDl ← resolveAnnualDeadline
                      .ok (annDl, annDl)
    let needsOug153Annual : Bool :=
      f.taxYear < 2026 && f.usesOug153June25AnnualDeadline.isNone -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 13-14 (Art. 42^9(4), Art. 45(21^4))
    let annDlMissing : List FactKey :=
      if f.fiscalYearPeriodKind.isNone && f.modifiedFiscalYearEndDay.isSome then
        [.inputFact "f_fiscal_year_period_kind" []]
      else
        (if f.fiscalYearPeriodKind == some .modifiedFiscalYearArt16_5 && f.modifiedFiscalYearEndDay.isNone then
          [.inputFact "f_modified_fiscal_year_end_date" []] else []) ++
        (if needsOug153Annual then
          [.inputFact "f_uses_oug153_june25_annual_deadline" []] else [])
    match f.checkKind with
    | .quarterlySystemDeadlinesArt42s9_1_2 =>
        match resolvePeriodKind with
        | .error (some errSt) => mkR errSt
        | .error none =>
            mkR .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable .pendingEvidence
              [.inputFact "f_fiscal_year_period_kind" []]
        | .ok .specialPeriodDissolutionOrLiquidationArt41_16_17 => mkR .referSpecialPeriodArt41_16_17
        | .ok _ =>
            match f.quarterArt42s9 with
            | none =>
                let m : List FactKey :=
                  [.inputFact "f_quarter_art42s9" []] ++
                  (if f.fiscalYearPeriodKind == some .modifiedFiscalYearArt16_5 && f.modifiedFiscalYearEndDay.isNone then
                    [.inputFact "f_modified_fiscal_year_end_date" []] else [])
                mkR .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable .pendingEvidence m
            | some q =>
                match resolveQuarterDeadlines q false with
                | .error (some errSt) => mkR errSt
                | .error none =>
                    let m : List FactKey :=
                      (if f.fiscalYearPeriodKind == some .modifiedFiscalYearArt16_5 && f.modifiedFiscalYearEndDay.isNone then
                        [.inputFact "f_modified_fiscal_year_end_date" []] else []) ++
                      (if q == .q4AnnualFinalization && needsOug153Annual then
                        [.inputFact "f_uses_oug153_june25_annual_deadline" []] else [])
                    mkR .needsEvidence .pendingEvidence .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable .pendingEvidence m
                | .ok (centralDl, commDl) => mkR .compliantOrDetermined centralDl .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable commDl
    | .annualAdvancesQuarterlyArt42s9_3 =>
        let badExp : Bool := match f.expiredExemptMembersCitLeiArt41_11 with | some v => decide (v < 0) | none => false
        if badExp then
          mkR .invalidInput
        else match resolvePeriodKind with
        | .error (some errSt) => mkR errSt
        | .error none => mkR .needsEvidence .pendingEvidence .pendingEvidence (missing := [.inputFact "f_fiscal_year_period_kind" []])
        | .ok .specialPeriodDissolutionOrLiquidationArt41_16_17 => mkR .referSpecialPeriodArt41_16_17
        | .ok _ =>
            match f.quarterArt42s9 with
            | none =>
                let m : List FactKey :=
                  [.inputFact "f_quarter_art42s9" []] ++
                  (if f.fiscalYearPeriodKind == some .modifiedFiscalYearArt16_5 && f.modifiedFiscalYearEndDay.isNone then
                    [.inputFact "f_modified_fiscal_year_end_date" []] else [])
                mkR .needsEvidence .pendingEvidence .pendingEvidence (missing := m)
            | some q =>
                -- F1: Distinguish `q4AnnualFinalization` (ONLY valid for Art. 41(7)/(10) Q4=0 annual settlement)
                -- from `q4AdvanceDec25Art41_8` (Art. 41(8) Q4 advance due 25th of final FY month / Dec 21 CPF 155(2))!
                if q == .q4AnnualFinalization then
                  match f.art41ZeroPriorCitBasis, f.priorYearAggregatedMembersCitLei with
                  | some .art41_11_expiredExemptionBase, _ =>
                      mkR .invalidInput
                  | _, some priorCit =>
                      if priorCit == 0 then
                        match f.art41ZeroPriorCitBasis with
                        | some .art41_7_or_10_accountingProfitAdvances =>
                            match resolveAnnualDeadline with
                            | .ok annDl => mkR .compliantOrDetermined annDl (.determined 0)
                            | .error (some errSt) => mkR errSt
                            | .error none => mkR .needsEvidence .pendingEvidence (.determined 0) (missing := annDlMissing)
                        | some .art41_11_expiredExemptionBase =>
                            mkR .invalidInput
                        | none =>
                            mkR .needsEvidence .pendingEvidence .pendingEvidence (missing := [.inputFact "f_art41_zero_prior_cit_basis" []])
                      else
                        mkR .invalidInput
                  | _, none =>
                      mkR .needsEvidence .pendingEvidence .pendingEvidence (missing := [.inputFact "f_prior_year_aggregated_members_cit_lei" []])
                else match resolveQuarterDeadlines q true with
                | .error (some errSt) => mkR errSt
                | .error none => mkR .needsEvidence .pendingEvidence .pendingEvidence (missing := [.inputFact "f_modified_fiscal_year_end_date" []])
                | .ok (dl, _) =>
                    let isQ1AccProfit : Bool :=
                      q == .q1 &&
                      (decide (2026 ≤ f.taxYear) || -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 11, Art. 10(2) (Art. 41(10^1))
                       (f.usesOug153June25AnnualDeadline == some true && decide (2022 ≤ f.taxYear && f.taxYear ≤ 2026))) -- statutory-date: OUG nr. 153/2020 Art. I, Codul fiscal Art. 45(8)
                    let needsOug153ForQ1 : Bool :=
                      q == .q1 && decide (2022 ≤ f.taxYear && f.taxYear ≤ 2025) && f.usesOug153June25AnnualDeadline == none -- statutory-date: OUG nr. 153/2020 Art. I, Art. VI
                    -- F1: Keep Art. 41(10^1) / Art. 45(8) 16% Q1 accounting-profit shortcut BEFORE requiring prior CIT or CPI!
                    if isQ1AccProfit then
                      match f.q1ConsolidatedAccountingProfitLeiArt41_10_1 with
                      | none =>
                          mkR .needsEvidence dl .pendingEvidence
                            (missing := [.inputFact "f_q1_consolidated_accounting_profit_lei_art41_10_1_lei" []])
                      | some p =>
                          let amt : Rat := if decide (p ≤ 0) then 0 else p * (16 : Rat) / 100
                          mkR .compliantOrDetermined dl (.determined amt)
                    else if needsOug153ForQ1 then
                      mkR .needsEvidence dl .pendingEvidence (missing := [.inputFact "f_uses_oug153_june25_annual_deadline" []])
                    else if f.priorYearAggregatedMembersCitLei == some 0 then
                      -- F1: Zero prior CIT alone does NOT establish Art. 41(7)/(10) vs Art. 41(11) expired-exemption base!
                      match f.art41ZeroPriorCitBasis with
                      | none =>
                          -- On Q4, the deadline itself depends on the missing basis (D101 annual date vs Q4 advance date).
                          let pendingDl : Art42GroupDateStatus :=
                            if q == .q4AdvanceDec25Art41_8 then .pendingEvidence else dl
                          mkR .needsEvidence pendingDl .pendingEvidence (missing := [.inputFact "f_art41_zero_prior_cit_basis" []])
                      | some .art41_7_or_10_accountingProfitAdvances =>
                          match q with
                          | .q4AdvanceDec25Art41_8 | .q4AnnualFinalization =>
                              match resolveAnnualDeadline with
                              | .ok annDl => mkR .compliantOrDetermined annDl (.determined 0)
                              | .error (some errSt) => mkR errSt
                              | .error none => mkR .needsEvidence .pendingEvidence (.determined 0) (missing := annDlMissing)
                          | .q1 | .q2 | .q3 =>
                              match f.q1ConsolidatedAccountingProfitLeiArt41_10_1 with
                              | none =>
                                  mkR .needsEvidence dl .pendingEvidence
                                    (missing := [.inputFact "f_q1_consolidated_accounting_profit_lei_art41_10_1_lei" []])
                              | some p =>
                                  let amt : Rat := if decide (p ≤ 0) then 0 else p * (16 : Rat) / 100
                                  mkR .compliantOrDetermined dl (.determined amt)
                      | some .art41_11_expiredExemptionBase =>
                          match f.expiredExemptMembersCitLeiArt41_11, f.cpiIndexAdjustmentPct with
                          | some expCit, some cpiPct =>
                              let baseQ : Rat := expCit * (1 + cpiPct / 100) / 4
                              mkR .compliantOrDetermined dl (.determined baseQ)
                          | _, _ =>
                              let m : List FactKey :=
                                (if f.expiredExemptMembersCitLeiArt41_11.isNone then
                                  [.inputFact "f_expired_exempt_members_cit_lei_art41_11_lei" []] else []) ++
                                (if f.cpiIndexAdjustmentPct.isNone then
                                  [.inputFact "f_cpi_index_adjustment_pct" []] else [])
                              mkR .needsEvidence dl .pendingEvidence (missing := m)
                    else if f.art41ZeroPriorCitBasis == some .art41_7_or_10_accountingProfitAdvances &&
                            f.priorYearAggregatedMembersCitLei.isSome then
                      mkR .invalidInput
                    else match f.priorYearAggregatedMembersCitLei, f.cpiIndexAdjustmentPct with
                    | some priorCit, some cpiPct =>
                        -- F1: Include any supplied Art. 41(11) expired-exemption prior-year CIT even when positive prior CIT > 0!
                        let expOpt : Option Rat :=
                          match f.expiredExemptMembersCitLeiArt41_11 with
                          | some expCit => some expCit
                          | none =>
                              if f.art41ZeroPriorCitBasis == some .art41_11_expiredExemptionBase then
                                none
                              else
                                some 0
                        match expOpt with
                        | none =>
                            mkR .needsEvidence dl .pendingEvidence
                              (missing := [.inputFact "f_expired_exempt_members_cit_lei_art41_11_lei" []])
                        | some expCit =>
                            let baseQ : Rat := (priorCit + expCit) * (1 + cpiPct / 100) / 4
                            mkR .compliantOrDetermined dl (.determined baseQ)
                    | _, _ =>
                        let pendingDl : Art42GroupDateStatus :=
                          if q == .q4AdvanceDec25Art41_8 &&
                             f.priorYearAggregatedMembersCitLei == none &&
                             f.art41ZeroPriorCitBasis != some .art41_11_expiredExemptionBase then
                            .pendingEvidence
                          else
                            dl
                        let m : List FactKey :=
                          if f.art41ZeroPriorCitBasis == some .art41_7_or_10_accountingProfitAdvances then
                            [.inputFact "f_prior_year_aggregated_members_cit_lei" []]
                          else
                            (if f.priorYearAggregatedMembersCitLei.isNone then
                              [.inputFact "f_prior_year_aggregated_members_cit_lei" []] else []) ++
                            (if f.cpiIndexAdjustmentPct.isNone then
                              [.inputFact "f_cpi_index_adjustment_pct" []] else []) ++
                            (if f.art41ZeroPriorCitBasis == some .art41_11_expiredExemptionBase &&
                                f.expiredExemptMembersCitLeiArt41_11.isNone then
                              [.inputFact "f_expired_exempt_members_cit_lei_art41_11_lei" []] else [])
                        mkR .needsEvidence pendingDl .pendingEvidence (missing := m)
    | .consolidatedAnnualAndSponsorshipReturnsArt42s9_4_5 =>
        match resolveAnnualDeadline with
        | .error (some errSt) => mkR errSt
        | .error none =>
            let m : List FactKey :=
              if f.fiscalYearPeriodKind.isNone && f.modifiedFiscalYearEndDay.isSome then
                [.inputFact "f_fiscal_year_period_kind" []]
              else
                (if f.allMemberIndividualD101AttachedArt42s9_4.isNone then
                  [.inputFact "f_all_member_individual_d101_attached_art42s9_4" []] else []) ++
                (if f.hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5.isNone then
                  [.inputFact "f_has_member_sponsorships_patronage_or_scholarships_art42s9_5" []] else []) ++
                annDlMissing
            mkR .needsEvidence .pendingEvidence .notApplicable .pendingEvidence (missing := m)
        | .ok dl =>
            match f.allMemberIndividualD101AttachedArt42s9_4, f.hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 with
            | some attOk, some hasSpon =>
                let sponOut : Art42GroupBoolStatus := if hasSpon then .yes else .no
                let st : Art42s6_9_10Status := if attOk then .compliantOrDetermined else .nonCompliantObligationBreached
                mkR st dl .notApplicable sponOut
            | _, _ =>
                let m : List FactKey :=
                  (if f.allMemberIndividualD101AttachedArt42s9_4.isNone then
                    [.inputFact "f_all_member_individual_d101_attached_art42s9_4" []] else []) ++
                  (if f.hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5.isNone then
                    [.inputFact "f_has_member_sponsorships_patronage_or_scholarships_art42s9_5" []] else [])
                mkR .needsEvidence dl .notApplicable .pendingEvidence (missing := m)
    | .transferPricingFilePresentationArt42s6 =>
        match f.tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6, f.tpFilePresentedByResponsibleEntityArt42s6 with
        | some true, some true => mkR .compliantOrDetermined .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable .yes
        | some false, _ | _, some false => mkR .nonCompliantObligationBreached .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable .no
        | _, _ =>
            let m : List FactKey :=
              (if f.tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6.isNone then
                [.inputFact "f_tp_file_covers_both_intra_group_and_external_affiliates_art42s6" []] else []) ++
              (if f.tpFilePresentedByResponsibleEntityArt42s6.isNone then
                [.inputFact "f_tp_file_presented_by_responsible_entity_art42s6" []] else [])
            mkR .needsEvidence .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable .pendingEvidence (missing := m)
    | .jointLiabilityAndFiscalControlArt42s10 =>
        -- Finding 6: evaluate joint liability and fiscal-control compliance INDEPENDENTLY!
        let liabOut : Art42GroupBoolStatus :=
          match f.taxDebtRelatesToMembershipPeriodArt42s10 with
          | some true => .yes
          | some false => .no
          | none => .pendingEvidence
        let ctrlOut : Art42GroupBoolStatus :=
          match f.memberSubmitsToCompetentFiscalControlArt42s10 with
          | some true => .yes
          | some false => .no
          | none => .pendingEvidence
        match f.taxDebtRelatesToMembershipPeriodArt42s10, f.memberSubmitsToCompetentFiscalControlArt42s10 with
        | some false, _ =>
            mkR .memberOutsidePeriodNoJointLiability .notApplicable .notApplicable .notApplicable .no ctrlOut
        | some true, some true =>
            mkR .compliantOrDetermined .notApplicable .notApplicable .notApplicable .yes .yes
        | some true, some false =>
            mkR .nonCompliantObligationBreached .notApplicable .notApplicable .notApplicable .yes .no
        | _, _ =>
            let m : List FactKey :=
              if f.taxDebtRelatesToMembershipPeriodArt42s10.isNone then
                [.inputFact "f_tax_debt_relates_to_membership_period_art42s10" []]
              else
                [.inputFact "f_member_submits_to_competent_fiscal_control_art42s10" []]
            mkR .needsEvidence .notApplicable .notApplicable .notApplicable liabOut ctrlOut (missing := m)

/-- The first day the stored profit tax law covers: the first stored profit tax rate. -/
def art42GroupCoveredFrom : Day := Parameters.Profit.standardProfitTaxRate.earliest.first

private def art42GroupGate {α : Type} (day : Option Day) (outcome : α) : Verdict α :=
  match day with
  | some d => if d < art42GroupCoveredFrom then .blocked (.beforeCoverage art42GroupCoveredFrom) else .value outcome
  | none => .value outcome

/-- `Art. 42^2`-`42^3`: an application filed before `art42GroupCoveredFrom`, or, without its day, one whose last day,
    "cu cel puțin 60 de zile înainte de începerea perioadei" (`Art. 42^3(1)`), is before it, is before coverage,
    whatever the other facts say. Every other case is `art42s2_42s3Outcome`. -/
def evalArt42s2_42s3FormationRenewalAndContinuousEligibility
    (f : Art42s2_42s3EligibilityFacts) : Verdict Art42s2_42s3EligibilityResult :=
  art42GroupGate (f.applicationFiledDay <|> f.targetConsolidationStartDay.map (· - 60)) (art42s2_42s3Outcome f)

/-- `Art. 42^4`: a member change whose generating event, or, without one, whose notification, is before
    `art42GroupCoveredFrom` is before coverage, whatever the other facts say. An admission without either is dated on
    its last notice day, "cu cel puțin 60 de zile înainte de începerea anului fiscal" (`Art. 42^4(4) a)`). Every other
    case is `art42s4Outcome`. -/
def evalArt42s4MemberEntryExitReorganizationAndNotifications (f : Art42s4MemberChangeFacts) : Verdict Art42s4MemberChangeResult :=
  let admissionNoticeDue : Option Day :=
    if f.changeEventKind == .newMemberAdmissionArt42s4_1 then f.targetNextFiscalYearStartDay.map (· - 60) else none
  art42GroupGate (f.generatingEventDay <|> f.notificationFiledDay <|> admissionNoticeDue) (art42s4Outcome f)

/-- The day the obligation `f` asks about falls due, before `CPF Art. 155` moves it to a working day. The fiscal
    year ends in December of the tax year, or in the month a modified year states, or at the latest in November of
    the next year when that month is not given or is not one a modified year of the tax year can end in. A quarter falls due on the 25th of the month after it
    (`Art. 42^9(1)`), the fourth advance on the 25th of the last month (`Art. 41(8)`), and the annual return, the
    annual finalization and a fourth advance that is settled with them on the 25th of the sixth month after the year
    ends, from 2026 (`Art. 45(21^4)`) or under `OUG 153/2020`, or of the third month otherwise (`Art. 42^9(3)-(4)`,
    `Art. 42`). Where the quarter or the advance basis is not given, the latest of these days. The transfer pricing
    file and joint liability belong to the tax year and are dated on its first day. -/
private def art42s6_9_10DueDay (f : Art42s6_9_10ComplianceFacts) : Day :=
  let y : Int := f.taxYear
  let (endY, endM) : Int × Nat :=
    let modifiedEnd : Option (Int × Nat) := f.modifiedFiscalYearEndDay.bind fun endD =>
      let (ey, em, _) := Core.dayToYmd endD
      if ey == y + 1 && 1 ≤ em && em ≤ 11 then some (ey, em) else none
    match f.fiscalYearPeriodKind, modifiedEnd with
    | some .modifiedFiscalYearArt16_5, some endYM => endYM
    | some .modifiedFiscalYearArt16_5, none => (y + 1, 11)
    | _, _ => (y, 12)
  let monthsAfterEnd (k : Int) : Day := let (dy, dm) := addMonthsYM endY endM k; ymd dy dm 25
  let annual : Day :=
    monthsAfterEnd (if 2026 ≤ f.taxYear || f.usesOug153June25AnnualDeadline != some false then 6 else 3) -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 13-14 (Art. 42^9(4), Art. 45(21^4))
  let settledWithAnnual : Bool :=
    f.priorYearAggregatedMembersCitLei.all (· == 0) && f.art41ZeroPriorCitBasis != some .art41_11_expiredExemptionBase
  match f.checkKind, f.quarterArt42s9 with
  | .transferPricingFilePresentationArt42s6, _ | .jointLiabilityAndFiscalControlArt42s10, _ => ymd y 1 1
  | .consolidatedAnnualAndSponsorshipReturnsArt42s9_4_5, _ => annual
  | _, some .q1 => monthsAfterEnd (-8)
  | _, some .q2 => monthsAfterEnd (-5)
  | _, some .q3 => monthsAfterEnd (-2)
  | .annualAdvancesQuarterlyArt42s9_3, some .q4AdvanceDec25Art41_8 => if settledWithAnnual then annual else monthsAfterEnd 0
  | .quarterlySystemDeadlinesArt42s9_1_2, some .q4AdvanceDec25Art41_8 => monthsAfterEnd 0
  | _, _ => annual

/-- `Art. 42^6`, `42^9`, `42^10`: an obligation that falls due before `art42GroupCoveredFrom` (`art42s6_9_10DueDay`)
    is before coverage, whatever the other facts say. An annual return or finalization due in 2025 for a fiscal year
    that ended in 2024 is covered. Every other case is `art42s6_9_10Outcome`. -/
def evalArt42s6_42s9_42s10ComplianceDeadlinesTpAndJointLiability
    (f : Art42s6_9_10ComplianceFacts) : Verdict Art42s6_9_10ComplianceResult :=
  art42GroupGate (some (art42s6_9_10DueDay f)) (art42s6_9_10Outcome f)

/-!
## 8. Universal Kernel-Checked Proofs & Concrete Regressions
-/

/-- Art. 42^5(4^1): a group member NEVER owes its notional CIT and NEVER transmits it to the responsible entity. -/
theorem art42s5_4_1_notional_tax_never_owed_or_transmitted
    (f : Art42s5_42s7ConsolidationFacts)
    (hOp : f.operationKind = .memberNotionalCitForReliefArt42s5_4_1) :
    (art42s5_42s7Outcome f).memberOwesNotionalTaxArt42s5_4_1 = .no ∧
    (art42s5_42s7Outcome f).notionalTaxTransmittedToResponsibleArt42s5_4_1 = .no := by
  cases hPer : f.ytdPeriodArt42s5_3 <;> cases hProf : f.memberYtdTaxableProfitLei <;>
    simp [art42s5_42s7Outcome, hOp, hPer, hProf]

/-- Art. 42^8(3)-(4): statutory dissolution or Art. 32/33 reorganization NEVER triggers recalculation
    and ALWAYS requires both responsible-entity notification and mandatory tax inspection (even after 5 years). -/
theorem art42s8_3_4_dissolution_or_reorganization_exempt_and_inspected
    (f : Art42s8ExitFacts)
    (hScen : f.exitScenario = .statutoryDissolutionExceptionArt42s8_3_b ∨ f.exitScenario = .reorganizationArt32Or33ExceptionArt42s8_3_c)
    (hNoP : f.retainedParticipationPctAfterSale = none)
    (hNoV : f.retainedVotingRightsPctAfterSale = none) :
    let r := evalArt42s8EarlyExitDissolutionAndExceptions f
    r.rectifyingReturnMandatoryArt42s8 = .no ∧
    r.cpfAccessoriesContingentOnAdditionalTaxArt42s8 = .no ∧
    r.responsibleEntityChangeNoticeRequiredArt42s8_4 = .yes ∧
    r.mandatoryFiscalInspectionRequiredArt42s8_4 = .yes := by
  rcases hScen with hS | hS <;> cases hY : f.completedConsolidationYears <;>
    simp [evalArt42s8EarlyExitDissolutionAndExceptions, hS, hY, hNoP, hNoV]

/-- Art. 42^10: a member NEVER bears joint-and-several liability for group CIT relating to periods outside its membership. -/
theorem art42s10_outside_membership_period_no_joint_liability
    (f : Art42s6_9_10ComplianceFacts)
    (hChk : f.checkKind = .jointLiabilityAndFiscalControlArt42s10)
    (hYr : ¬ (f.taxYear < 2022))
    (hNoPrior : f.priorYearAggregatedMembersCitLei = none)
    (hNoCpi : f.cpiIndexAdjustmentPct = none)
    (hOut : f.taxDebtRelatesToMembershipPeriodArt42s10 = some false) :
    (art42s6_9_10Outcome f).memberJointlyAndSeverallyLiableArt42s10 = .no := by
  simp [art42s6_9_10Outcome, hChk, hYr, hNoPrior, hNoCpi, hOut]

/-- Concrete kernel-checked regressions across all 5 evaluators + all 6 review findings. -/
theorem art42s1_42s11_concrete_checks :
    -- 1. Art. 42^3(1)-(2): 5-year lock-in starting 2026-01-01, filed 2025-11-01 -> lock-in ends 2030, continuous not pre-certified
    let form := art42s2_42s3Outcome {
      lifecycleMode := .initialFormationArt42s3_1_2
      topologyArt42s2_1 := some .roOrSeParentWithSubsidiaries_i
      memberCount := some 3
      directOrIndirectHoldingOrVotingPct := some 80
      holdingUninterruptedOneYearPriorArt42s3_2_a := some true
      responsibleEntityRoOrSeDesignatedArt42s2_2 := some true
      allMembersCitPayersSameArt41SystemArt42s3_2_b := some true
      allMembersSameArt16FiscalYearArt42s3_2_c := some true
      noMemberInAnotherCitGroupArt42s3_2_d := some true
      noMemberIsMicroTaxpayerArt42s3_2_e := some true
      noMemberUnderArt18Art42s3_2_f := some true
      noMemberInDissolutionOrLiquidationArt42s3_2_g := some true
      jointApplicationSignedByAllLegalReps := some true
      applicationFiledDay := some (ymd 2025 11 1)
      targetConsolidationStartDay := some (ymd 2026 1 1)
      continuationPeriodDeclaredInRenewalArt42s3_5 := none
      renewalContinuationYears := none
    }
    -- 2. Finding 3: FormEarly (2024-10-25 for 2026-01-01) rejected!
    let formEarly := art42s2_42s3Outcome {
      lifecycleMode := .initialFormationArt42s3_1_2
      topologyArt42s2_1 := some .roOrSeParentWithSubsidiaries_i
      memberCount := some 3, directOrIndirectHoldingOrVotingPct := some 80
      holdingUninterruptedOneYearPriorArt42s3_2_a := some true
      responsibleEntityRoOrSeDesignatedArt42s2_2 := some true
      allMembersCitPayersSameArt41SystemArt42s3_2_b := some true
      allMembersSameArt16FiscalYearArt42s3_2_c := some true
      noMemberInAnotherCitGroupArt42s3_2_d := some true
      noMemberIsMicroTaxpayerArt42s3_2_e := some true
      noMemberUnderArt18Art42s3_2_f := some true
      noMemberInDissolutionOrLiquidationArt42s3_2_g := some true
      jointApplicationSignedByAllLegalReps := some true
      applicationFiledDay := some (ymd 2024 10 25)
      targetConsolidationStartDay := some (ymd 2026 1 1)
      continuationPeriodDeclaredInRenewalArt42s3_5 := none
      renewalContinuationYears := none
    }
    -- 3. Finding 2: D+16 notice — 2026-06-02 -> 2026-06-18 timely; 2026-06-04 -> Mon 2026-06-22!
    let entry16 := art42s4Outcome {
      changeEventKind := .reorganizationEntryArt42s4_3
      meetsHoldingAndArt42s3_2Conditions := none
      amendmentApplicationSignedByAllLegalReps := none
      targetNextFiscalYearStartDay := none
      generatingEventDay := some (ymd 2026 6 2)
      notificationFiledDay := some (ymd 2026 6 18)
    }
    let breachFri := art42s4Outcome {
      changeEventKind := .conditionBreachExitArt42s4_2
      meetsHoldingAndArt42s3_2Conditions := none
      amendmentApplicationSignedByAllLegalReps := none
      targetNextFiscalYearStartDay := none
      generatingEventDay := some (ymd 2026 6 4)
      notificationFiledDay := some (ymd 2026 6 22)
    }
    -- 4. Finding 6: RegFail preserves 15,000 communicated share even when register is false!
    let regFail := art42s5_42s7Outcome {
      operationKind := .art22ReserveAllocationAndRegisterArt42s5_4_2_5
      ytdPeriodArt42s5_3 := none, memberYtdTaxableProfitLei := none
      groupDeductedArt22ReliefLei := some 60000
      memberTransmittedArt22ReliefLei := some 25000
      totalTransmittedArt22ReliefLei := some 100000
      fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5 := some false
      positiveTaxableProfitBaseLei := none, availableLossCarryforwardLei := none
      lossOriginYear := none, recoveryYear := none, dissolvedAfterFiveYearPeriodArt42s7_3 := none
    }
    -- 5. Finding 5: Shared FIFO cap (2022: 60 + 2024: 60 vs 100 profit -> 70 recovered, 50 left) & 2019 rejected & 2026 post-dissolution rejected!
    let fifoFacts : Art42s5_42s7ConsolidationFacts := {
      operationKind := .groupLoss70PctRecoveryAtPaymentDeadlineArt42s7_2_1
      ytdPeriodArt42s5_3 := some .annualYtd, memberYtdTaxableProfitLei := none
      groupDeductedArt22ReliefLei := none, memberTransmittedArt22ReliefLei := none
      totalTransmittedArt22ReliefLei := none, fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5 := none
      positiveTaxableProfitBaseLei := some 100
      lossVintagesFifo := some [⟨2022, 60⟩, ⟨2024, 60⟩], alreadyRecoveredUnder70PctCapThisPeriodLei := some 0
      availableLossCarryforwardLei := none, lossOriginYear := none
      recoveryYear := some 2026, dissolvedAfterFiveYearPeriodArt42s7_3 := none
    }
    let fifoShared := art42s5_42s7Outcome fifoFacts
    -- Art. 31(8): the cap is shared within the period, so unknown earlier use is asked, and 60 used leaves 10.
    let fifoUseUnknown := art42s5_42s7Outcome { fifoFacts with alreadyRecoveredUnder70PctCapThisPeriodLei := none }
    let fifoUsed60 := art42s5_42s7Outcome { fifoFacts with alreadyRecoveredUnder70PctCapThisPeriodLei := some 60 }
    -- 6. Finding 4: Sale75 / SaleVotes / SaleValue -> noExitHolding75PctStillMaintained; Reorg5 -> inspection = yes!
    let saleVotes := evalArt42s8EarlyExitDissolutionAndExceptions {
      exitScenario := .shareSaleDropBelow25PctExceptionArt42s8_3_a
      completedConsolidationYears := some 2, remainingCompliantMemberCount := some 2
      retainedParticipationPctAfterSale := some 24, retainedVotingRightsPctAfterSale := some 80
      allMembersUnanimouslyRequestedArt42s8_5 := none
    }
    let reorg5 := evalArt42s8EarlyExitDissolutionAndExceptions {
      exitScenario := .reorganizationArt32Or33ExceptionArt42s8_3_c
      completedConsolidationYears := some 5, remainingCompliantMemberCount := some 2
      retainedParticipationPctAfterSale := none, retainedVotingRightsPctAfterSale := none
      allMembersUnanimouslyRequestedArt42s8_5 := none
    }
    -- 7. Finding 1: Annual2026False -> 2027-06-25; Q2 advance -> 105,000; Q4 2026 -> 2026-12-21; Q4 2025 -> 2025-12-19; Q1 2026 loss -> 0!
    let annual2026 := art42s6_9_10Outcome {
      checkKind := .consolidatedAnnualAndSponsorshipReturnsArt42s9_4_5
      taxYear := 2026, quarterArt42s9 := none, usesOug153June25AnnualDeadline := some false
      priorYearAggregatedMembersCitLei := none, cpiIndexAdjustmentPct := none
      allMemberIndividualD101AttachedArt42s9_4 := some true
      hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := some false
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none
      tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none
      memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    let advQ2 := art42s6_9_10Outcome {
      checkKind := .annualAdvancesQuarterlyArt42s9_3
      taxYear := 2026, quarterArt42s9 := some .q2, usesOug153June25AnnualDeadline := none
      priorYearAggregatedMembersCitLei := some 400000, cpiIndexAdjustmentPct := some 5
      allMemberIndividualD101AttachedArt42s9_4 := none
      hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none
      tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none
      memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    let advQ4_2025 := art42s6_9_10Outcome {
      checkKind := .annualAdvancesQuarterlyArt42s9_3
      taxYear := 2025, quarterArt42s9 := some .q4AdvanceDec25Art41_8, usesOug153June25AnnualDeadline := some true
      priorYearAggregatedMembersCitLei := some 400000, cpiIndexAdjustmentPct := some 5
      allMemberIndividualD101AttachedArt42s9_4 := none
      hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none
      tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none
      memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    let liabTrueNone := art42s6_9_10Outcome {
      checkKind := .jointLiabilityAndFiscalControlArt42s10
      taxYear := 2026, quarterArt42s9 := none, usesOug153June25AnnualDeadline := none
      priorYearAggregatedMembersCitLei := none, cpiIndexAdjustmentPct := none
      allMemberIndividualD101AttachedArt42s9_4 := none
      hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none
      tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := some true
      memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    form.status = .eligibleAndCompliant ∧
    form.fiveYearLockInEndYear = .determined 2030 ∧
    form.continuousConditionsIntactArt42s3_3 = .notApplicable ∧
    formEarly.status = .ineligibleOrBreachDetected ∧
    entry16.notificationDeadline = .determined (ymd 2026 6 18) ∧
    entry16.notificationTimely = .yes ∧
    breachFri.notificationDeadline = .determined (ymd 2026 6 22) ∧
    regFail.status = .nonCompliantRegisterOrExpiredLoss ∧
    regFail.art22MemberReserveRequiredLei = .determined 15000 ∧
    fifoShared.computedAmountLei = .determined 70 ∧
    fifoShared.remainingUnrecoveredEligibleLossLei = .determined 50 ∧
    fifoUseUnknown.status = .needsEvidence ∧
    fifoUsed60.computedAmountLei = .determined 10 ∧
    saleVotes.status = .noExitHolding75PctStillMaintained ∧
    saleVotes.mandatoryFiscalInspectionRequiredArt42s8_4 = .no ∧
    reorg5.mandatoryFiscalInspectionRequiredArt42s8_4 = .yes ∧
    annual2026.applicableDeadline = .determined (ymd 2027 6 25) ∧
    advQ2.quarterlyAdvanceAmountLei = .determined 105000 ∧
    advQ4_2025.applicableDeadline = .determined (ymd 2025 12 19) ∧
    liabTrueNone.memberJointlyAndSeverallyLiableArt42s10 = .yes ∧
    liabTrueNone.memberFiscalControlCompliantArt42s10 = .pendingEvidence := by
  decide +kernel

/-- Concrete kernel-verified regressions closing the final F1 (Q1 16% profit, Art. 45(8), Art. 41(7)/(10),
    modified FY quarters & CPF 155(2) Dec 21), F4 (HoldLow5/6 inspection after year 5), and F5 (PreCap 2023,
    FifoEmpty, PrevOver/ScalarOver) review items. -/
theorem art42s1_42s11_final_f1_f4_f5_checks :
    let mkAdv (yr : Nat) (pk : Option Art42s9FiscalPeriodKind) (endD : Option Day) (q : Art42s9Quarter)
        (oug : Option Bool) (prior cpi prof : Option Rat) :=
      art42s6_9_10Outcome {
        checkKind := .annualAdvancesQuarterlyArt42s9_3
        taxYear := yr, fiscalYearPeriodKind := pk, modifiedFiscalYearEndDay := endD
        quarterArt42s9 := some q, usesOug153June25AnnualDeadline := oug
        priorYearAggregatedMembersCitLei := prior, cpiIndexAdjustmentPct := cpi
        q1ConsolidatedAccountingProfitLeiArt41_10_1 := prof
        allMemberIndividualD101AttachedArt42s9_4 := none
        hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
        tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none
        tpFilePresentedByResponsibleEntityArt42s6 := none
        taxDebtRelatesToMembershipPeriodArt42s10 := none
        memberSubmitsToCompetentFiscalControlArt42s10 := none
      }
    let q1Profit := mkAdv 2026 none none .q1 none (some 400000) (some 5) (some 50000)
    let q1Double := mkAdv 2026 none none .q1 none (some 400000) (some 5) (some 100000)
    let q1ZeroPrior := mkAdv 2026 none none .q1 none (some 0) (some 5) (some 50000)
    let q1None := mkAdv 2026 none none .q1 none none none (some 50000)
    let q1LossNone := mkAdv 2026 none none .q1 none none none (some (-10000))
    let priorLoss2025 := mkAdv 2025 none none .q1 (some true) (some 400000) (some 5) (some (-10000))
    let juneAdv1 := mkAdv 2026 (some .modifiedFiscalYearArt16_5) (some (ymd 2027 6 30)) .q1 none none none (some 50000)
    let juneAdv2 := mkAdv 2026 (some .modifiedFiscalYearArt16_5) (some (ymd 2027 6 30)) .q2 none (some 400000) (some 5) none
    let juneAdv3 := mkAdv 2026 (some .modifiedFiscalYearArt16_5) (some (ymd 2027 6 30)) .q3 none (some 400000) (some 5) none
    let juneAdv4 := mkAdv 2026 (some .modifiedFiscalYearArt16_5) (some (ymd 2027 6 30)) .q4AdvanceDec25Art41_8 none (some 400000) (some 5) none
    let juneImp := mkAdv 2026 (some .modifiedFiscalYearArt16_5) (some (ymd 2025 6 30)) .q2 none (some 400000) (some 5) none
    let juneD101 := art42s6_9_10Outcome {
      checkKind := .consolidatedAnnualAndSponsorshipReturnsArt42s9_4_5
      taxYear := 2026, fiscalYearPeriodKind := some .modifiedFiscalYearArt16_5
      modifiedFiscalYearEndDay := some (ymd 2027 6 30), quarterArt42s9 := none
      usesOug153June25AnnualDeadline := none, priorYearAggregatedMembersCitLei := none
      cpiIndexAdjustmentPct := none, allMemberIndividualD101AttachedArt42s9_4 := some true
      hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := some false
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none
      tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none
      memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    let juneD101_2026 := art42s6_9_10Outcome {
      checkKind := .consolidatedAnnualAndSponsorshipReturnsArt42s9_4_5
      taxYear := 2025, fiscalYearPeriodKind := some .modifiedFiscalYearArt16_5
      modifiedFiscalYearEndDay := some (ymd 2026 6 30), quarterArt42s9 := none
      usesOug153June25AnnualDeadline := some true, priorYearAggregatedMembersCitLei := none
      cpiIndexAdjustmentPct := none, allMemberIndividualD101AttachedArt42s9_4 := some true
      hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := some false
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none
      tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none
      memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    -- F1 follow-up regressions:
    -- 1. Conflicting same-year close (2026 + 2026-06-30) rejected; 2025 + 2026-06-30 + OUG153 false -> 105k (Q1 2025-10-27) & D101 2026-09-25
    let sameYearJuneAdv1 := mkAdv 2026 (some .modifiedFiscalYearArt16_5) (some (ymd 2026 6 30)) .q1 (some false) (some 400000) (some 5) (some 50000)
    let normalJuneAdv1False := mkAdv 2025 (some .modifiedFiscalYearArt16_5) (some (ymd 2026 6 30)) .q1 (some false) (some 400000) (some 5) (some 50000)
    let normalJuneAdv1True := mkAdv 2025 (some .modifiedFiscalYearArt16_5) (some (ymd 2026 6 30)) .q1 (some true) (some 400000) (some 5) (some 50000)
    let calWithModEnd := mkAdv 2026 (some .ordinaryCalendarYear) (some (ymd 2027 6 30)) .q1 none none none (some 50000)
    let noneWithModEnd := mkAdv 2026 none (some (ymd 2027 6 30)) .q1 none none none (some 50000)
    -- 2. Zero prior CIT on Q2 requires explicit art41ZeroPriorCitBasis (8k under 41(7)/(10) vs 105k under 41(11))
    let q2ZeroUnknown := mkAdv 2026 none none .q2 none (some 0) (some 5) (some 50000)
    let q2ZeroArt41_7_10 := art42s6_9_10Outcome {
      checkKind := .annualAdvancesQuarterlyArt42s9_3
      taxYear := 2026, quarterArt42s9 := some .q2, usesOug153June25AnnualDeadline := none
      priorYearAggregatedMembersCitLei := some 0
      art41ZeroPriorCitBasis := some .art41_7_or_10_accountingProfitAdvances
      cpiIndexAdjustmentPct := some 5, q1ConsolidatedAccountingProfitLeiArt41_10_1 := some 50000
      allMemberIndividualD101AttachedArt42s9_4 := none, hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none, tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none, memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    let q2ZeroArt41_11 := art42s6_9_10Outcome {
      checkKind := .annualAdvancesQuarterlyArt42s9_3
      taxYear := 2026, quarterArt42s9 := some .q2, usesOug153June25AnnualDeadline := none
      priorYearAggregatedMembersCitLei := some 0
      art41ZeroPriorCitBasis := some .art41_11_expiredExemptionBase
      expiredExemptMembersCitLeiArt41_11 := some 400000
      cpiIndexAdjustmentPct := some 5, q1ConsolidatedAccountingProfitLeiArt41_10_1 := some 50000
      allMemberIndividualD101AttachedArt42s9_4 := none, hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none, tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none, memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    -- 3. SepSwitch: q4AnnualFinalization in annualAdvancesQuarterlyArt42s9_3 with positive prior CIT -> invalidInput!
    let sepSwitch := mkAdv 2026 (some .modifiedFiscalYearArt16_5) (some (ymd 2027 6 30)) .q4AnnualFinalization none (some 400000) (some 5) none
    -- 4. F1 final 3 sub-items (TaxedSome, AdvanceNo/BasisZero2026Q4, q4AnnualFinalization omitted prior CIT):
    let taxedSomeCalQ2 := art42s6_9_10Outcome {
      checkKind := .annualAdvancesQuarterlyArt42s9_3
      taxYear := 2026, quarterArt42s9 := some .q2, usesOug153June25AnnualDeadline := none
      priorYearAggregatedMembersCitLei := some 100000
      expiredExemptMembersCitLeiArt41_11 := some 300000
      cpiIndexAdjustmentPct := some 5, q1ConsolidatedAccountingProfitLeiArt41_10_1 := none
      allMemberIndividualD101AttachedArt42s9_4 := none, hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none, tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none, memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    let taxedSomeModQ4 := art42s6_9_10Outcome {
      checkKind := .annualAdvancesQuarterlyArt42s9_3
      taxYear := 2026, fiscalYearPeriodKind := some .modifiedFiscalYearArt16_5
      modifiedFiscalYearEndDay := some (ymd 2027 6 30)
      quarterArt42s9 := some .q4AdvanceDec25Art41_8, usesOug153June25AnnualDeadline := none
      priorYearAggregatedMembersCitLei := some 100000
      expiredExemptMembersCitLeiArt41_11 := some 300000
      cpiIndexAdjustmentPct := some 5, q1ConsolidatedAccountingProfitLeiArt41_10_1 := none
      allMemberIndividualD101AttachedArt42s9_4 := none, hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none, tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none, memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    let q4ZeroUnknownCal := mkAdv 2026 none none .q4AdvanceDec25Art41_8 none (some 0) (some 5) none
    let q4ZeroUnknownMod := mkAdv 2026 (some .modifiedFiscalYearArt16_5) (some (ymd 2027 6 30)) .q4AdvanceDec25Art41_8 none (some 0) (some 5) none
    let q4FinalOmitPrior := art42s6_9_10Outcome {
      checkKind := .annualAdvancesQuarterlyArt42s9_3
      taxYear := 2026, quarterArt42s9 := some .q4AnnualFinalization, usesOug153June25AnnualDeadline := none
      priorYearAggregatedMembersCitLei := none
      art41ZeroPriorCitBasis := some .art41_7_or_10_accountingProfitAdvances
      cpiIndexAdjustmentPct := none, q1ConsolidatedAccountingProfitLeiArt41_10_1 := none
      allMemberIndividualD101AttachedArt42s9_4 := none, hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none, tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none, memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    let endAccCal := art42s6_9_10Outcome {
      checkKind := .annualAdvancesQuarterlyArt42s9_3
      taxYear := 2026, quarterArt42s9 := some .q4AnnualFinalization, usesOug153June25AnnualDeadline := none
      priorYearAggregatedMembersCitLei := some 0
      art41ZeroPriorCitBasis := some .art41_7_or_10_accountingProfitAdvances
      cpiIndexAdjustmentPct := none, q1ConsolidatedAccountingProfitLeiArt41_10_1 := none
      allMemberIndividualD101AttachedArt42s9_4 := none, hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none, tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none, memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    let acc2026Q5Mod := art42s6_9_10Outcome {
      checkKind := .annualAdvancesQuarterlyArt42s9_3
      taxYear := 2026, fiscalYearPeriodKind := some .modifiedFiscalYearArt16_5
      modifiedFiscalYearEndDay := some (ymd 2027 6 30)
      quarterArt42s9 := some .q4AnnualFinalization, usesOug153June25AnnualDeadline := none
      priorYearAggregatedMembersCitLei := some 0
      art41ZeroPriorCitBasis := some .art41_7_or_10_accountingProfitAdvances
      cpiIndexAdjustmentPct := none, q1ConsolidatedAccountingProfitLeiArt41_10_1 := none
      allMemberIndividualD101AttachedArt42s9_4 := none, hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none, tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none, memberSubmitsToCompetentFiscalControlArt42s10 := none
    }
    let holdLow5 := evalArt42s8EarlyExitDissolutionAndExceptions {
      exitScenario := .shareSaleDropBelow25PctExceptionArt42s8_3_a
      completedConsolidationYears := some 5, remainingCompliantMemberCount := some 2
      retainedParticipationPctAfterSale := some 20, retainedVotingRightsPctAfterSale := some 20
      allMembersUnanimouslyRequestedArt42s8_5 := none
    }
    let preCap2023 := evalArt42s5_42s7ConsolidationNotionalTaxRegisterAndLossRecovery {
      operationKind := .groupLoss70PctRecoveryAtPaymentDeadlineArt42s7_2_1
      ytdPeriodArt42s5_3 := some .annualYtd, memberYtdTaxableProfitLei := none
      groupDeductedArt22ReliefLei := none, memberTransmittedArt22ReliefLei := none
      totalTransmittedArt22ReliefLei := none, fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5 := none
      positiveTaxableProfitBaseLei := some 100, alreadyRecoveredUnder70PctCapThisPeriodLei := some 0
      availableLossCarryforwardLei := some 95, lossOriginYear := some 2022
      recoveryYear := some 2023, dissolvedAfterFiveYearPeriodArt42s7_3 := none
    }
    let fifoEmpty := art42s5_42s7Outcome {
      operationKind := .groupLoss70PctRecoveryAtPaymentDeadlineArt42s7_2_1
      ytdPeriodArt42s5_3 := some .annualYtd, memberYtdTaxableProfitLei := none
      groupDeductedArt22ReliefLei := none, memberTransmittedArt22ReliefLei := none
      totalTransmittedArt22ReliefLei := none, fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5 := none
      positiveTaxableProfitBaseLei := some 100, lossVintagesFifo := some []
      availableLossCarryforwardLei := none, lossOriginYear := none
      recoveryYear := some 2026, dissolvedAfterFiveYearPeriodArt42s7_3 := none
    }
    let scalarOver := art42s5_42s7Outcome {
      operationKind := .groupLoss70PctRecoveryAtPaymentDeadlineArt42s7_2_1
      ytdPeriodArt42s5_3 := some .annualYtd, memberYtdTaxableProfitLei := none
      groupDeductedArt22ReliefLei := none, memberTransmittedArt22ReliefLei := none
      totalTransmittedArt22ReliefLei := none, fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5 := none
      positiveTaxableProfitBaseLei := some 100
      alreadyRecoveredUnder70PctCapThisPeriodLei := some ((7001 : Rat) / 100)
      availableLossCarryforwardLei := some 50, lossOriginYear := some 2024
      recoveryYear := some 2026, dissolvedAfterFiveYearPeriodArt42s7_3 := none
    }
    q1Profit.quarterlyAdvanceAmountLei = .determined 8000 ∧
    q1Double.quarterlyAdvanceAmountLei = .determined 16000 ∧
    q1ZeroPrior.quarterlyAdvanceAmountLei = .determined 8000 ∧
    q1None.quarterlyAdvanceAmountLei = .determined 8000 ∧
    q1LossNone.quarterlyAdvanceAmountLei = .determined 0 ∧
    priorLoss2025.quarterlyAdvanceAmountLei = .determined 0 ∧
    juneAdv1.applicableDeadline = .determined (ymd 2026 10 26) ∧
    juneAdv1.quarterlyAdvanceAmountLei = .determined 8000 ∧
    juneAdv2.applicableDeadline = .determined (ymd 2027 1 25) ∧
    juneAdv3.applicableDeadline = .determined (ymd 2027 4 26) ∧
    juneAdv4.applicableDeadline = .determined (ymd 2027 6 25) ∧
    juneImp.status = .invalidInput ∧
    juneD101.applicableDeadline = .determined (ymd 2027 12 21) ∧
    juneD101_2026.applicableDeadline = .determined (ymd 2026 12 21) ∧
    sameYearJuneAdv1.status = .invalidInput ∧
    normalJuneAdv1False.applicableDeadline = .determined (ymd 2025 10 27) ∧
    normalJuneAdv1False.quarterlyAdvanceAmountLei = .determined 105000 ∧
    normalJuneAdv1True.applicableDeadline = .determined (ymd 2025 10 27) ∧
    normalJuneAdv1True.quarterlyAdvanceAmountLei = .determined 8000 ∧
    calWithModEnd.status = .invalidInput ∧
    noneWithModEnd.status = .needsEvidence ∧
    q2ZeroUnknown.status = .needsEvidence ∧
    q2ZeroUnknown.applicableDeadline = .determined (ymd 2026 7 27) ∧
    q2ZeroArt41_7_10.quarterlyAdvanceAmountLei = .determined 8000 ∧
    q2ZeroArt41_11.quarterlyAdvanceAmountLei = .determined 105000 ∧
    sepSwitch.status = .invalidInput ∧
    taxedSomeCalQ2.quarterlyAdvanceAmountLei = .determined 105000 ∧
    taxedSomeModQ4.quarterlyAdvanceAmountLei = .determined 105000 ∧
    taxedSomeModQ4.applicableDeadline = .determined (ymd 2027 6 25) ∧
    q4ZeroUnknownCal.status = .needsEvidence ∧
    q4ZeroUnknownCal.applicableDeadline = .pendingEvidence ∧
    q4ZeroUnknownMod.status = .needsEvidence ∧
    q4ZeroUnknownMod.applicableDeadline = .pendingEvidence ∧
    q4FinalOmitPrior.status = .needsEvidence ∧
    q4FinalOmitPrior.applicableDeadline = .pendingEvidence ∧
    endAccCal.applicableDeadline = .determined (ymd 2027 6 25) ∧
    endAccCal.quarterlyAdvanceAmountLei = .determined 0 ∧
    acc2026Q5Mod.applicableDeadline = .determined (ymd 2027 12 21) ∧
    acc2026Q5Mod.quarterlyAdvanceAmountLei = .determined 0 ∧
    holdLow5.status = .exemptFromRecalculationInspectionAndNoticeRequired ∧
    holdLow5.mandatoryFiscalInspectionRequiredArt42s8_4 = .yes ∧
    preCap2023 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    fifoEmpty.status = .invalidInput ∧
    scalarOver.status = .invalidInput := by
  decide +kernel

/-- `Art. 42^7(2^1)` and `(3)`: recovery is "70% din rezultatul fiscal consolidat pozitiv", within "limita celor 7
    ani, respectiv 5 ani". With a zero result in 2027 a usable 50 lei vintage recovers nothing and stays whole,
    without asking the earlier use of the cap. A vintage of 2022 in 2030 is past its seven years and recovers
    nothing, without asking the result or the earlier use, in the ledger and in the single-loss form. A loss of zero
    recovers nothing without asking the result. -/
theorem group_loss_recovery_asks_only_facts_that_change_it :
    let base : Art42s5_42s7ConsolidationFacts := {
      operationKind := .groupLoss70PctRecoveryAtPaymentDeadlineArt42s7_2_1
      ytdPeriodArt42s5_3 := some .annualYtd, memberYtdTaxableProfitLei := none
      groupDeductedArt22ReliefLei := none, memberTransmittedArt22ReliefLei := none
      totalTransmittedArt22ReliefLei := none, fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5 := none
      positiveTaxableProfitBaseLei := none, availableLossCarryforwardLei := none, lossOriginYear := none
      recoveryYear := none, dissolvedAfterFiveYearPeriodArt42s7_3 := none }
    let amounts := fun (f : Art42s5_42s7ConsolidationFacts) =>
      (evalArt42s5_42s7ConsolidationNotionalTaxRegisterAndLossRecovery f).map
        (fun r => (r.status, r.computedAmountLei, r.remainingUnrecoveredEligibleLossLei))
    amounts { base with
      positiveTaxableProfitBaseLei := some 0, lossVintagesFifo := some [⟨2025, 50⟩], recoveryYear := some 2027 } =
      .value (.computed, .determined 0, .determined 50) ∧
    amounts { base with lossVintagesFifo := some [⟨2022, 50⟩], recoveryYear := some 2030 } =
      .value (.nonCompliantRegisterOrExpiredLoss, .determined 0, .determined 0) ∧
    amounts { base with
      availableLossCarryforwardLei := some 50, lossOriginYear := some 2022, recoveryYear := some 2030 } =
      .value (.nonCompliantRegisterOrExpiredLoss, .determined 0, .determined 0) ∧
    amounts { base with
      positiveTaxableProfitBaseLei := some 0, availableLossCarryforwardLei := some 50, lossOriginYear := some 2025
      recoveryYear := some 2027 } = .value (.computed, .determined 0, .determined 50) ∧
    amounts { base with
      positiveTaxableProfitBaseLei := some 100, lossVintagesFifo := some [⟨2025, 50⟩], recoveryYear := some 2027 } =
      .value (.needsEvidence, .pendingEvidence, .pendingEvidence) ∧
    amounts { base with availableLossCarryforwardLei := some 0, lossOriginYear := some 2025, recoveryYear := some 2027 } =
      .value (.computed, .determined 0, .determined 0) ∧
    amounts { base with lossVintagesFifo := some [⟨2025, 0⟩], recoveryYear := some 2027 } =
      .value (.computed, .determined 0, .determined 0) := by
  decide +kernel

/-- A group application filed in 2024 is before coverage. -/
theorem group_dates_follow_coverage (f : Art42s2_42s3EligibilityFacts)
    (hf : f.applicationFiledDay = some (ymd 2024 10 25)) :
    evalArt42s2_42s3FormationRenewalAndContinuousEligibility f = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  have hcov : art42GroupCoveredFrom = ymd 2025 1 1 := by decide +kernel
  have h1 : ymd 2024 10 25 < ymd 2025 1 1 := by decide +kernel
  simp [evalArt42s2_42s3FormationRenewalAndContinuousEligibility, art42GroupGate, hf, hcov, h1, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse]

/-- An admission to the group for the fiscal year that starts on 1 January 2024, without its notice or event day, was
    to be notified by 2 November 2023 and is before coverage; one for 2026 asks its notice day. -/
theorem group_admission_without_its_day_follows_coverage :
    let admission : Art42s4MemberChangeFacts := {
      changeEventKind := .newMemberAdmissionArt42s4_1, meetsHoldingAndArt42s3_2Conditions := some true
      amendmentApplicationSignedByAllLegalReps := some true, targetNextFiscalYearStartDay := some (ymd 2024 1 1)
      generatingEventDay := none, notificationFiledDay := none }
    (evalArt42s4MemberEntryExitReorganizationAndNotifications admission).map (·.status) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt42s4MemberEntryExitReorganizationAndNotifications { admission with
      targetNextFiscalYearStartDay := some (ymd 2026 1 1) }).map (·.status) = .value .needsEvidence := by
  decide +kernel

/-- The group obligations follow their own due day: the first advance of 2024 is before coverage, while the
    finalization of 2024 and the consolidated return of a modified year that ends on 30 November 2024, both due in
    2025, are covered. That return of a year ending on 31 January 2024, due on 25 July 2024, is not. -/
theorem group_obligations_follow_their_due_day :
    let advance : Art42s6_9_10ComplianceFacts := {
      checkKind := .annualAdvancesQuarterlyArt42s9_3, taxYear := 2024, quarterArt42s9 := some .q1
      usesOug153June25AnnualDeadline := some true, priorYearAggregatedMembersCitLei := some 400000
      cpiIndexAdjustmentPct := some 5, allMemberIndividualD101AttachedArt42s9_4 := some true
      hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := some false
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none, tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := none, memberSubmitsToCompetentFiscalControlArt42s10 := none }
    let finalization := { advance with
      quarterArt42s9 := some .q4AnnualFinalization, priorYearAggregatedMembersCitLei := some 0
      art41ZeroPriorCitBasis := some .art41_7_or_10_accountingProfitAdvances }
    let modifiedReturn := { advance with
      checkKind := .consolidatedAnnualAndSponsorshipReturnsArt42s9_4_5, taxYear := 2023
      fiscalYearPeriodKind := some .modifiedFiscalYearArt16_5, modifiedFiscalYearEndDay := some (ymd 2024 11 30) }
    let status := fun c => (evalArt42s6_42s9_42s10ComplianceDeadlinesTpAndJointLiability c).map (·.status)
    status advance = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    status finalization = .value .compliantOrDetermined ∧
    status modifiedReturn = .value .compliantOrDetermined ∧
    status { modifiedReturn with modifiedFiscalYearEndDay := some (ymd 2024 1 31) } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- The group gates change nothing for a covered day: an application, a member change and a group obligation dated on
    or after `art42GroupCoveredFrom` get what `art42s2_42s3Outcome`, `art42s4Outcome` and `art42s6_9_10Outcome`
    answer, joint liability included, so every theorem about those outcomes holds for the public rules over covered
    days. -/
theorem group_covered_days_keep_their_outcome (f : Art42s2_42s3EligibilityFacts) (m : Art42s4MemberChangeFacts)
    (c : Art42s6_9_10ComplianceFacts) (d e : Day)
    (hf : f.applicationFiledDay = some d) (hd : art42GroupCoveredFrom ≤ d)
    (hm : m.generatingEventDay = some e) (he : art42GroupCoveredFrom ≤ e)
    (hc : art42GroupCoveredFrom ≤ art42s6_9_10DueDay c) :
    evalArt42s2_42s3FormationRenewalAndContinuousEligibility f = .value (art42s2_42s3Outcome f) ∧
    evalArt42s4MemberEntryExitReorganizationAndNotifications m = .value (art42s4Outcome m) ∧
    evalArt42s6_42s9_42s10ComplianceDeadlinesTpAndJointLiability c = .value (art42s6_9_10Outcome c) := by
  simp [evalArt42s2_42s3FormationRenewalAndContinuousEligibility, evalArt42s4MemberEntryExitReorganizationAndNotifications,
    evalArt42s6_42s9_42s10ComplianceDeadlinesTpAndJointLiability, art42GroupGate, hf, hm, HOrElse.hOrElse, OrElse.orElse, Option.orElse,
    Int.not_lt.mpr hd, Int.not_lt.mpr he, Int.not_lt.mpr hc]

/-- Kernel-checked missing-fact reporting across all 5 Arts. 42^1–42^11 rules. -/
theorem art42s1_42s11_missing_facts_examples :
    (art42s2_42s3Outcome {
      lifecycleMode := .initialFormationArt42s3_1_2
      topologyArt42s2_1 := some .roOrSeParentWithSubsidiaries_i
      memberCount := some 3, directOrIndirectHoldingOrVotingPct := some 80
      holdingUninterruptedOneYearPriorArt42s3_2_a := none
      responsibleEntityRoOrSeDesignatedArt42s2_2 := some true
      allMembersCitPayersSameArt41SystemArt42s3_2_b := some true
      allMembersSameArt16FiscalYearArt42s3_2_c := some true
      noMemberInAnotherCitGroupArt42s3_2_d := some true
      noMemberIsMicroTaxpayerArt42s3_2_e := some true
      noMemberUnderArt18Art42s3_2_f := some true
      noMemberInDissolutionOrLiquidationArt42s3_2_g := some true
      jointApplicationSignedByAllLegalReps := some true
      applicationFiledDay := some (ymd 2025 11 1)
      targetConsolidationStartDay := some (ymd 2026 1 1)
      continuationPeriodDeclaredInRenewalArt42s3_5 := none
      renewalContinuationYears := none }).missingFacts =
      [.inputFact "f_holding_uninterrupted_one_year_prior_art42s3_2_a" []] ∧
    (art42s4Outcome {
      changeEventKind := .newMemberAdmissionArt42s4_1
      meetsHoldingAndArt42s3_2Conditions := some true
      amendmentApplicationSignedByAllLegalReps := some true
      targetNextFiscalYearStartDay := some (ymd 2026 1 1)
      generatingEventDay := none, notificationFiledDay := none }).missingFacts =
      [.inputFact "f_notification_filed_date" []] ∧
    (art42s5_42s7Outcome {
      operationKind := .memberNotionalCitForReliefArt42s5_4_1
      ytdPeriodArt42s5_3 := some .q1Ytd, memberYtdTaxableProfitLei := none
      groupDeductedArt22ReliefLei := none, memberTransmittedArt22ReliefLei := none
      totalTransmittedArt22ReliefLei := none, fiscalRegisterRecordsAllMembersAndOwnAmountsArt42s5_5 := none
      positiveTaxableProfitBaseLei := none, availableLossCarryforwardLei := none
      lossOriginYear := none, recoveryYear := none, dissolvedAfterFiveYearPeriodArt42s7_3 := none }).missingFacts =
      [.inputFact "f_member_ytd_taxable_profit_lei" []] ∧
    (evalArt42s8EarlyExitDissolutionAndExceptions {
      exitScenario := .singleMemberConditionBreachArt42s8_1
      completedConsolidationYears := some 2, remainingCompliantMemberCount := none
      retainedParticipationPctAfterSale := none, retainedVotingRightsPctAfterSale := none
      allMembersUnanimouslyRequestedArt42s8_5 := none }).missingFacts =
      [.inputFact "f_remaining_compliant_member_count" []] ∧
    (art42s6_9_10Outcome {
      checkKind := .jointLiabilityAndFiscalControlArt42s10, taxYear := 2026
      quarterArt42s9 := none, usesOug153June25AnnualDeadline := none
      priorYearAggregatedMembersCitLei := none, cpiIndexAdjustmentPct := none
      allMemberIndividualD101AttachedArt42s9_4 := none
      hasMemberSponsorshipsPatronageOrScholarshipsArt42s9_5 := none
      tpFileCoversBothIntraGroupAndExternalAffiliatesArt42s6 := none
      tpFilePresentedByResponsibleEntityArt42s6 := none
      taxDebtRelatesToMembershipPeriodArt42s10 := some true
      memberSubmitsToCompetentFiscalControlArt42s10 := none }).missingFacts =
      [.inputFact "f_member_submits_to_competent_fiscal_control_art42s10" []] := by
  decide +kernel

end RoFiscal.Articles.Art42s1_42s11
