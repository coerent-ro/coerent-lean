-- ABOUTME: Executable Lean 4 formalization of Fiscal Code Title II Arts. 20, 20^1, 21, 22, 22^1, 23, 24, 30, and 31.
-- ABOUTME: Covers R&D 50% deduction & 10% tax credit (incl. group & 4-yr window), IFRS Art. 21, Art. 22 reinvested profit & 2026 accelerated exception, Art. 22^1 innovation, Art. 23 non-taxable, Art. 24 EU dividends, Art. 30 fiducie, and Art. 31 fiscal losses.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Resolve.Resolve

namespace RoFiscal.Articles.Art20_31

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Pinned Corpus Leaf Citations (Fiscal Code Titlul II — 10 Dec 2026 snapshot)
-/

private def art20_31Cites : List Cite := [
  { art := 2000, para :=  100, textSha := 0x803967c695b10a32ab048a18b9c7a8f9c1ecd8898a461c8c9ec8a7db366d03c2 }, -- 20(1)
  { art := 2000, para :=  200, textSha := 0xa845f6f6e250392247ac21c4a0b67d0d3085195502879acc0c4b15e5934cabcf }, -- 20(2)
  { art := 2000, para :=  300, textSha := 0x028c43506e5d8e87a799d7cc92b49a037b880dfd05867c97a896eea8c38e9d90 }, -- 20(3)
  { art := 2000, para :=  400, textSha := 0x0cc0151cc6647ff50676e46655f65d395aa24b5436269763d609264926c4c8c7 }, -- 20(4)
  { art := 2000, para :=  500, textSha := 0x9fe87222c402b8e0ff40fc68aec66a0f6bc0372a48631724776ed4cca775bebd }, -- 20(5)
  { art := 2000, para :=  600, textSha := 0xcbdde308178457bad5da2345bc8845eead72b44d930a75508afba66719aba74f }, -- 20(6)
  { art := 2001, para :=  100, textSha := 0x8224b3bf9dcdb97fc7b26fc942dc8900b9fa220b73ccc20434c1e35bfce512c9 }, -- 20^1(1)
  { art := 2001, para :=  200, textSha := 0x197488e8ab6f99c609b5e79bab20fb53f0d8dfa1d11cf42c80e6c56763795fe5 }, -- 20^1(2)
  { art := 2001, para :=  300, textSha := 0x4022af505468e5a1b17f2801d0b330eb30e2fb2619c4998e844ce63d5f8b5d16 }, -- 20^1(3)
  { art := 2001, para :=  400, textSha := 0x2392e456accebec23b292795090949bc45b0153fdaab1e5af84436595bb5b44b }, -- 20^1(4)
  { art := 2001, para :=  500, textSha := 0x70ffa9acd332e208fc719f1357e40345325080783fe9820c88f5ad68a7e43538 }, -- 20^1(5)
  { art := 2001, para :=  600, textSha := 0x9e812007a52564fa29b1334fde42a0a6dfe38f391013ebcd6a235cba4caecb18 }, -- 20^1(6)
  { art := 2001, para :=  700, textSha := 0xdadfcd4a4388790f36fdea8d8ec08c45136d343771c74009e08ef49a729d16c6 }, -- 20^1(7)
  { art := 2001, para :=  800, textSha := 0xc56d2238e5a44508a0a256389d1aeee7ebdd99a946ab18c6e24dad27f0cea447 }, -- 20^1(8)
  { art := 2001, para :=  900, textSha := 0x9c19ffe2be37d43c7ebe5019b2707028d83e284b8b8e3b0bef9330e5641ad96a }, -- 20^1(9)
  { art := 2001, para := 1000, textSha := 0xac151b671b7d8878d3fbe29b811c7049e3794ebfe1f113714798a76207c2e5c1 }, -- 20^1(10)
  { art := 2001, para := 1100, textSha := 0x83a55bf1888e1731757e1d8cc3de37a7ab452e89794b59de94b4bbbdd83d468b }, -- 20^1(11)
  { art := 2100, para :=    0, textSha := 0xf3822b0142de76f3ec043bd8d38f3d61c03d27f1c63c51fc31773d61766cba53 }, -- 21
  { art := 2200, para :=  100, textSha := 0xf16cf565818e42c3dd5a9b2a6b1f2ff0d240864e590e6df1d6b45043a256fcbf }, -- 22(1)
  { art := 2200, para :=  101, textSha := 0x66b1e56956785b30aa47fcd356c5bd6888cf0d8afcadb18afbfecff6fa11fc88 }, -- 22(1^1)
  { art := 2200, para :=  200, textSha := 0xe5e959481c2374a23a026fbb707dfb5228cdad71a938e4f8167bb4c18fe0d380 }, -- 22(2)
  { art := 2200, para :=  300, textSha := 0x8927d4cb4f0794cbb65f1cf0f470991c7e8816e3b1317ac6ec15358028ca133e }, -- 22(3)
  { art := 2200, para :=  400, textSha := 0xde50678b42efb75a81bece288e00abf931e8f5c078d7114550671349307388b7 }, -- 22(4)
  { art := 2200, para :=  500, textSha := 0x48c583d21bf204562e114df44942406a0da2d7df63967a030267e66f087bb335 }, -- 22(5)
  { art := 2200, para :=  600, textSha := 0x6a3514814884ef277a3251d5aa0bc7d711513220157898e28cd8846f959219b4 }, -- 22(6)
  { art := 2200, para :=  700, textSha := 0x51836972ac425bc337d2ee691150553480cfe38e9de851516fc8c966f41114b3 }, -- 22(7)
  { art := 2200, para :=  800, textSha := 0xa59105c30877ce3e8459a6effbe79d4fbfad55bb8d58533cae54cf67e3c43d06 }, -- 22(8)
  { art := 2200, para :=  900, textSha := 0x67a7bba81bc129f159b3266ee5a1dc30fc0892a4b8d56bbc3291050a03a7041e }, -- 22(9)
  { art := 2200, para := 1000, textSha := 0xc9672f25c0ee572f297f1e14616719c06492409bc589da94741521b466e7f524 }, -- 22(10)
  { art := 2201, para :=    0, textSha := 0x5a6ae965027308d0c26823613d3b68455438072e8a2c7e67c83f9a234edae309 }, -- 22^1
  { art := 2300, para :=    0, textSha := 0x1257cd8ccc33693b2ec29e8dd0a6ebfaf5eb1ac75432b09383eee243bd9b7eae }, -- 23
  { art := 2400, para :=  100, textSha := 0x0ebfc7fe399c52449278c5ac5213020f14ae5f4d4d65fd042cb3d6949ca95e3b }, -- 24(1)
  { art := 2400, para :=  200, textSha := 0xcedbac37d3cb03553df7cf27fcd3b075dc9c826312887e99dc913f064d17a53a }, -- 24(2)
  { art := 2400, para :=  300, textSha := 0x8e68d85fdcc02715190f5f65c48487e87fd8c37644361c04c80bb14f71989f59 }, -- 24(3)
  { art := 2400, para :=  400, textSha := 0x8caa297506217d83431bee8f38f6817611eb3874ccc8f409640af19f2faf9a63 }, -- 24(4)
  { art := 2400, para :=  500, textSha := 0xf118cb9ace8e7894da15d795bea551df1e4b6978ad7ca16ac4b8d2c69cee74f4 }, -- 24(5)
  { art := 2400, para :=  600, textSha := 0xa332edcc63fdec9c200a7a900917f03bb9bff05087f15b4595cb94fc0fd3e8c8 }, -- 24(6)
  { art := 2400, para :=  700, textSha := 0x6d49356d4def1892a57b9c1e47b0c6044ea9b0d86ee41260294486b6dedc9e71 }, -- 24(7)
  { art := 3000, para :=  100, textSha := 0x3a09b11c79b9e4881e569e40e0950424054a83d175f50dabefb4d9315862e312 }, -- 30(1)
  { art := 3000, para :=  200, textSha := 0x1c285739b848c81a08c8c2d1d3ef79fce93c8710ddc434fa8431a71983af4f3a }, -- 30(2)
  { art := 3100, para :=  100, textSha := 0x611b5208db716edceac3488f1e78485890d1027fddb991782cb5ff5a2236a902 }, -- 31(1)
  { art := 3100, para :=  200, textSha := 0xe51a8453d751c0246293c71295db0ca766b0cf573c8beb87e2f7c171384643ea }, -- 31(2)
  { art := 3100, para :=  300, textSha := 0xc950bdbbeab6a422a5cc4bbe7549556d4b834699d36cbab9fd37363bc448ca74 }, -- 31(3)
  { art := 3100, para :=  400, textSha := 0x41ff3fcac3598117d3af22da4a8678f829a88d7e3016550494b54b38ad585334 }, -- 31(4)
  { art := 3100, para :=  500, textSha := 0xad016f892d55231a1820c6d3a1b55d9e356cfeaef125b1c161a8af93bbfb4f5b }, -- 31(5)
  { art := 3100, para :=  600, textSha := 0x817e9776ad6c0fceed9b6a517c0d67040d968b5a7b058c3b0a8782a820800826 }, -- 31(6)
  { art := 3100, para :=  700, textSha := 0x45b547a9f88b454c78f75feab8fcf289a47a9baf622498a2ea30b6f5ff955e53 }, -- 31(7)
  { art := 3100, para :=  800, textSha := 0x83760b106b85ac7bf8c5132d58b54a6c3ef20c23f584e73b426963411852dd89 }  -- 31(8)
]

theorem art20_31_cites_count : art20_31Cites.length = 48 := by
  decide +kernel

theorem art20_31_cites_fresh :
    art20_31Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T02.tree) = true := by
  decide +kernel

theorem art20_31_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T02.tree
      { art := 2000, para := 100, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Shared Outcome Types & Calendar/Rational Helpers
-/

inductive Art20_31BoolStatus where
  | yes
  | no
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art20_31AmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art20_31DateStatus where
  | determined (day : Day)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

/-- Shifts civil day `z` forward by `k` calendar years, clamping Feb 29 to Feb 28 in non-leap target years. -/
private def addCalendarYears (z : Day) (k : Int) : Day :=
  let (y, m, d) := Core.dayToYmd z
  let y' := y + k
  let maxD := daysInMonth y' m
  let d' := if d ≤ maxD then d else maxD
  ymd y' m d'

/-!
## 3. R&D 50% Deduction & 10% Tax Credit, Offset Exclusions, 4-Year Prescription & Group (`Arts. 20, 20^1`)
-/

inductive Art20RdMode where
  | deduction50PctArt20
  | taxCredit10PctArt20s1
deriving DecidableEq, Repr

inductive Art20ResearchCategory where
  | appliedResearchOrExperimentalDevelopment
  | fundamentalResearchIneligible
deriving DecidableEq, Repr

inductive Art20s1TaxBasis where
  | annualProfitTaxArt20s1_4_a
  | annualImcaArt20s1_4_b
deriving DecidableEq, Repr

inductive Art20s1OffsetTargetKind where
  | citOrImcaArrears
  | otherTaxesOrContributions
  | pillar2TopUpOrQdmttLaw431_2023Excluded
  | withholdingTaxExcluded
  | directRefundCpf168
deriving DecidableEq, Repr

inductive Art20RdStatus where
  | deductionApplied
  | creditAppliedWithOffsetOrRefundWindow
  | offsetTargetExcludedArt20s1_5
  | ineligibleRdActivityOrCompliance
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art20_20s1Facts where
  mode : Art20RdMode
  -- Shared Art. 20(2)-(4), (6) / Art. 20^1(9) gates
  researchCategoryArt20_3 : Option Art20ResearchCategory
  relevantToTaxpayerActivityArt20_3 : Option Bool
  conductedInRoEuOrEeaAndUsableArt20_2 : Option Bool
  stateAidCompliantArt20_2 : Option Bool
  eligibleRdExpensesLei : Option Rat
  -- Art. 20(1)(b) / Art. 20^1(8) equipment accelerated depreciation
  equipmentDedicatedToRdActivityArt20_1_b : Option Bool
  -- Art. 20(6) / Art. 20^1(9) project objective outcome (failure does NOT trigger clawback)
  projectObjectivesAchieved : Option Bool
  -- Art. 20^1(3)-(7), (10) credit specifics & OUG 8/2026 Art. 6 pt. 2 / Art. 10(2) commencement
  isFiscalGroupArt20s1_10 : Option Bool
  allOptingMembersCommunicatedCreditArt20s1_10 : Option Bool
  groupCommunicatedMemberCreditsTotalLeiArt20s1_10 : Option Rat := none
  isYearEndDeterminationArt20s1_4 : Option Bool
  recordedInFiscalEvidenceRegisterArt20s1_3 : Option Bool
  taxBasisArt20s1_4 : Option Art20s1TaxBasis
  grossAnnualTaxBeforeOrderedReductionsLei : Option Rat
  foreignTaxCreditLei : Option Rat
  art22ExemptCitLei : Option Rat
  law566ExemptCitLei : Option Rat
  sponsorshipAndPatronageLei : Option Rat
  otherSpecialLawDeductionsLei : Option Rat
  groupMemberArt18s1_11_1RdCreditOnImcaLei : Option Rat
  creditFiscalYearStartDayArt20s1 : Option Day := none
  creditFiscalYearEndDayArt20s1_7 : Option Day
  offsetTargetArt20s1_5 : Option Art20s1OffsetTargetKind
deriving DecidableEq, Repr

structure Art20_20s1Result where
  status : Art20RdStatus
  rdDeductionOrGrossCreditLei : Art20_31AmountStatus
  creditUtilizedAgainstTaxLei : Art20_31AmountStatus
  excessCreditForOffsetOrRefundLei : Art20_31AmountStatus
  acceleratedDepreciationAllowedForRdEquipment : Art20_31BoolStatus
  noRecalculationOnUnmetObjectives : Art20_31BoolStatus
  offsetTargetPermittedArt20s1_5 : Art20_31BoolStatus
  prescriptionStartDayArt20s1_7 : Art20_31DateStatus
  prescriptionEndDayArt20s1_6_7 : Art20_31DateStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkArt20Err (st : Art20RdStatus) (missing : List FactKey := []) : Art20_20s1Result :=
  let a : Art20_31AmountStatus := if st == .invalidInput then .notApplicable else .pendingEvidence
  let b : Art20_31BoolStatus := if st == .invalidInput then .notApplicable else .pendingEvidence
  let d : Art20_31DateStatus := if st == .invalidInput then .notApplicable else .pendingEvidence
  { status := st
  , rdDeductionOrGrossCreditLei := a
  , creditUtilizedAgainstTaxLei := .notApplicable
  , excessCreditForOffsetOrRefundLei := .notApplicable
  , acceleratedDepreciationAllowedForRdEquipment := b
  , noRecalculationOnUnmetObjectives := .notApplicable
  , offsetTargetPermittedArt20s1_5 := .notApplicable
  , prescriptionStartDayArt20s1_7 := d
  , prescriptionEndDayArt20s1_6_7 := d
  , missingFacts := missing }

/-- Evaluates `Arts. 20(1),(3)` and `20^1(3)-(5),(7)-(10)`:
    - Shared project eligibility (applied research / experimental development, activity relevance, RO/EU/EEA, state aid)
      is evaluated BEFORE offset targets (`F3`), and `projectObjectivesAchieved` drives `noRecalculationOnUnmetObjectives`
      (`Art. 20(6)` / `Art. 20^1(9)`).
    - Equipment accelerated depreciation check (`Art. 20(1)(b)` / `Art. 20^1(8)`).
    - `Art. 20^1(3)-(4)` year-end ordered reductions for CIT vs IMCA (requiring explicit reduction amounts and group status,
      with NO silent `0` or non-group defaults).
    - `Art. 20^1(5)` offset eligibility barring Pillar 2 (`Law 431/2023`) and withholding taxes ONLY when positive excess
      credit remains to offset/refund (so fully utilized credits are applied in full!).
    - `Art. 20^1(7)` exact derivation of the 4-year prescription window starting on `creditFiscalYearEndDay + 1`.
    - `Art. 20^1(10)` fiscal-group credit equal to the sum of the credits reported by its members. -/
def evalArt20And20s1RdIncentivesAndTaxCredit (f : Art20_20s1Facts) : Art20_20s1Result :=
  let badNeg : Bool :=
    (match f.eligibleRdExpensesLei with | some v => decide (v < 0) | none => false) ||
    (match f.groupCommunicatedMemberCreditsTotalLeiArt20s1_10 with | some v => decide (v < 0) | none => false) ||
    (match f.grossAnnualTaxBeforeOrderedReductionsLei with | some v => decide (v < 0) | none => false) ||
    (match f.foreignTaxCreditLei with | some v => decide (v < 0) | none => false) ||
    (match f.art22ExemptCitLei with | some v => decide (v < 0) | none => false) ||
    (match f.law566ExemptCitLei with | some v => decide (v < 0) | none => false) ||
    (match f.sponsorshipAndPatronageLei with | some v => decide (v < 0) | none => false) ||
    (match f.otherSpecialLawDeductionsLei with | some v => decide (v < 0) | none => false) ||
    (match f.groupMemberArt18s1_11_1RdCreditOnImcaLei with | some v => decide (v < 0) | none => false)
  let badFyRange : Bool :=
    match f.creditFiscalYearStartDayArt20s1, f.creditFiscalYearEndDayArt20s1_7 with
    -- Art. 16(5): a first modified fiscal year may absorb a calendar-year stub but stays shorter than two years.
    | some fyS, some fyE => decide (fyE < fyS) || decide (addCalendarYears fyS 2 ≤ fyE + 1)
    | _, _ => false
  if badNeg || badFyRange then
    mkArt20Err .invalidInput
  else
    -- 1. Evaluate R&D activity & compliance eligibility FIRST (never preempted by offsetTarget!)
    match f.researchCategoryArt20_3, f.relevantToTaxpayerActivityArt20_3,
          f.conductedInRoEuOrEeaAndUsableArt20_2, f.stateAidCompliantArt20_2 with
    | some .fundamentalResearchIneligible, _, _, _
    | _, some false, _, _
    | _, _, some false, _
    | _, _, _, some false =>
        { status := .ineligibleRdActivityOrCompliance
        , rdDeductionOrGrossCreditLei := .determined 0
        , creditUtilizedAgainstTaxLei := .determined 0
        , excessCreditForOffsetOrRefundLei := .determined 0
        , acceleratedDepreciationAllowedForRdEquipment := .no
        , noRecalculationOnUnmetObjectives := .notApplicable
        , offsetTargetPermittedArt20s1_5 := .notApplicable
        , prescriptionStartDayArt20s1_7 := .notApplicable
        , prescriptionEndDayArt20s1_6_7 := .notApplicable }
    | some .appliedResearchOrExperimentalDevelopment, some true, some true, some true =>
        -- Art. 20(6) / Art. 20^1(9): when project objectives are unmet (or uncertain), recalculation is barred;
        -- when objectives are met (`some true`), the unmet-objectives non-recalculation safeguard is not triggered.
        let noRecalcOut : Art20_31BoolStatus :=
          match f.projectObjectivesAchieved with
          | some true => .notApplicable
          | some false => .yes
          | none => .yes
        match f.mode with
        | .deduction50PctArt20 =>
            match f.eligibleRdExpensesLei, f.equipmentDedicatedToRdActivityArt20_1_b with
            | some exp, some eqDed =>
                let accelOut : Art20_31BoolStatus := if eqDed then .yes else .no
                let ded := exp * (50 : Rat) / 100
                { status := .deductionApplied
                , rdDeductionOrGrossCreditLei := .determined ded
                , creditUtilizedAgainstTaxLei := .notApplicable
                , excessCreditForOffsetOrRefundLei := .notApplicable
                , acceleratedDepreciationAllowedForRdEquipment := accelOut
                , noRecalculationOnUnmetObjectives := noRecalcOut
                , offsetTargetPermittedArt20s1_5 := .notApplicable
                , prescriptionStartDayArt20s1_7 := .notApplicable
                , prescriptionEndDayArt20s1_6_7 := .notApplicable }
            | _, _ =>
                let mDed : List FactKey :=
                  (if f.eligibleRdExpensesLei.isNone then [.inputFact "f_eligible_rd_expenses_lei" []] else []) ++
                  (if f.equipmentDedicatedToRdActivityArt20_1_b.isNone then [.inputFact "f_equipment_dedicated_to_rd_activity_art20_1_b" []] else [])
                mkArt20Err .needsEvidence mDed
        | .taxCredit10PctArt20s1 =>
            -- OUG 8/2026 Art. 6 pt. 2 & Art. 10(2): Art. 20^1 applies starting with FY 2026
            -- or a modified fiscal year BEGINNING in 2026 (`fiscalYearStart >= 2026-01-01`).
            -- Any FY ending before 2026-01-01 or starting before 2026-01-01 is strictly ineligible!
            let jan1_2026 : Day := ymd 2026 1 1
            let preCommencement : Bool :=
              (match f.creditFiscalYearStartDayArt20s1 with | some fyS => decide (fyS < jan1_2026) | none => false) ||
              (match f.creditFiscalYearEndDayArt20s1_7 with | some fyE => decide (fyE < jan1_2026) | none => false)
            if preCommencement then
              { status := .ineligibleRdActivityOrCompliance
              , rdDeductionOrGrossCreditLei := .determined 0
              , creditUtilizedAgainstTaxLei := .determined 0
              , excessCreditForOffsetOrRefundLei := .determined 0
              , acceleratedDepreciationAllowedForRdEquipment := .notApplicable
              , noRecalculationOnUnmetObjectives := .notApplicable
              , offsetTargetPermittedArt20s1_5 := .notApplicable
              , prescriptionStartDayArt20s1_7 := .notApplicable
              , prescriptionEndDayArt20s1_6_7 := .notApplicable }
            else match f.equipmentDedicatedToRdActivityArt20_1_b, f.isFiscalGroupArt20s1_10 with
            | some eqDed, some isGrp =>
                let accelOut : Art20_31BoolStatus := if eqDed then .yes else .no
                -- Art. 20^1(10): the responsible entity deducts the sum of the credits its members reported; a member that
                -- reported nothing adds nothing. A standalone taxpayer computes 10% of eligible R&D expenses.
                if isGrp && f.allOptingMembersCommunicatedCreditArt20s1_10 == none then
                  mkArt20Err .needsEvidence [.inputFact "f_all_opting_members_communicated_credit_art20s1_10" []]
                else
                  let grossCreditOpt : Option Rat :=
                    if isGrp then
                      f.groupCommunicatedMemberCreditsTotalLeiArt20s1_10
                    else
                      f.eligibleRdExpensesLei.map (fun exp => exp * (10 : Rat) / 100)
                  match grossCreditOpt with
                  | none =>
                      let mGross : List FactKey :=
                        if isGrp then [.inputFact "f_group_communicated_member_credits_total_lei_art20s1_10_lei" []]
                        else [.inputFact "f_eligible_rd_expenses_lei" []]
                      mkArt20Err .needsEvidence mGross
                  | some grossCredit =>
                      match f.isYearEndDeterminationArt20s1_4, f.recordedInFiscalEvidenceRegisterArt20s1_3,
                            f.taxBasisArt20s1_4, f.grossAnnualTaxBeforeOrderedReductionsLei,
                            f.creditFiscalYearStartDayArt20s1, f.creditFiscalYearEndDayArt20s1_7 with
                      | some false, _, _, _, _, _ | _, some false, _, _, _, _ =>
                          { status := .ineligibleRdActivityOrCompliance
                          , rdDeductionOrGrossCreditLei := .determined grossCredit
                          , creditUtilizedAgainstTaxLei := .determined 0
                          , excessCreditForOffsetOrRefundLei := .determined 0
                          , acceleratedDepreciationAllowedForRdEquipment := accelOut
                          , noRecalculationOnUnmetObjectives := noRecalcOut
                          , offsetTargetPermittedArt20s1_5 := .no
                          , prescriptionStartDayArt20s1_7 := .notApplicable
                          , prescriptionEndDayArt20s1_6_7 := .notApplicable }
                      | some true, some true, some basis, some grossTax, some _fyStart, some fyEnd =>
                          -- Require explicit ordered reduction inputs per statutory basis (no silent getD 0!)
                          let remainingTaxOpt : Option Rat :=
                            match basis with
                            | .annualProfitTaxArt20s1_4_a =>
                                match f.foreignTaxCreditLei, f.art22ExemptCitLei, f.law566ExemptCitLei,
                                      f.sponsorshipAndPatronageLei, f.otherSpecialLawDeductionsLei with
                                | some fCredit, some art22, some l566, some spon, some spec =>
                                    some (RatUtil.clampNonneg (grossTax - fCredit - art22 - l566 - spon - spec))
                                | _, _, _, _, _ => none
                            | .annualImcaArt20s1_4_b =>
                                match f.foreignTaxCreditLei, f.sponsorshipAndPatronageLei with
                                | some fCredit, some spon =>
                                    if isGrp then
                                      match f.groupMemberArt18s1_11_1RdCreditOnImcaLei with
                                      | some grpRd => some (RatUtil.clampNonneg (grossTax - fCredit - spon - grpRd))
                                      | none => none
                                    else
                                      some (RatUtil.clampNonneg (grossTax - fCredit - spon))
                                | _, _ => none
                          match remainingTaxOpt with
                          | none =>
                              let mRed : List FactKey :=
                                match basis with
                                | .annualProfitTaxArt20s1_4_a =>
                                    (if f.foreignTaxCreditLei.isNone then [.inputFact "f_foreign_tax_credit_lei" []] else []) ++
                                    (if f.art22ExemptCitLei.isNone then [.inputFact "f_art22_exempt_cit_lei" []] else []) ++
                                    (if f.law566ExemptCitLei.isNone then [.inputFact "f_law566_exempt_cit_lei" []] else []) ++
                                    (if f.sponsorshipAndPatronageLei.isNone then [.inputFact "f_sponsorship_and_patronage_lei" []] else []) ++
                                    (if f.otherSpecialLawDeductionsLei.isNone then [.inputFact "f_other_special_law_deductions_lei" []] else [])
                                | .annualImcaArt20s1_4_b =>
                                    (if f.foreignTaxCreditLei.isNone then [.inputFact "f_foreign_tax_credit_lei" []] else []) ++
                                    (if f.sponsorshipAndPatronageLei.isNone then [.inputFact "f_sponsorship_and_patronage_lei" []] else []) ++
                                    (if isGrp && f.groupMemberArt18s1_11_1RdCreditOnImcaLei.isNone then
                                      [.inputFact "f_group_member_art18s1_11_1_rd_credit_on_imca_lei" []] else [])
                              mkArt20Err .needsEvidence mRed
                          | some remainingTax =>
                              let utilized := RatUtil.minRat grossCredit remainingTax
                              let excess := RatUtil.clampNonneg (grossCredit - utilized)
                              let startDay : Day := fyEnd + 1
                              let endDay : Day := addCalendarYears startDay 4 - 1
                              if decide (excess == 0) then
                                -- Credit fully utilized against annual tax: Art. 20^1(5) excess offset target is not applicable!
                                { status := .creditAppliedWithOffsetOrRefundWindow
                                , rdDeductionOrGrossCreditLei := .determined grossCredit
                                , creditUtilizedAgainstTaxLei := .determined utilized
                                , excessCreditForOffsetOrRefundLei := .determined 0
                                , acceleratedDepreciationAllowedForRdEquipment := accelOut
                                , noRecalculationOnUnmetObjectives := noRecalcOut
                                , offsetTargetPermittedArt20s1_5 := .notApplicable
                                , prescriptionStartDayArt20s1_7 := .notApplicable
                                , prescriptionEndDayArt20s1_6_7 := .notApplicable }
                              else
                                -- Positive excess credit: check Art. 20^1(5) offset target explicitly
                                match f.offsetTargetArt20s1_5 with
                                | none =>
                                    { status := .needsEvidence
                                    , rdDeductionOrGrossCreditLei := .determined grossCredit
                                    , creditUtilizedAgainstTaxLei := .determined utilized
                                    , excessCreditForOffsetOrRefundLei := .determined excess
                                    , acceleratedDepreciationAllowedForRdEquipment := accelOut
                                    , noRecalculationOnUnmetObjectives := noRecalcOut
                                    , offsetTargetPermittedArt20s1_5 := .pendingEvidence
                                    , prescriptionStartDayArt20s1_7 := .determined startDay
                                    , prescriptionEndDayArt20s1_6_7 := .determined endDay
                                    , missingFacts := [.inputFact "f_offset_target_art20s1_5" []] }
                                | some .pillar2TopUpOrQdmttLaw431_2023Excluded | some .withholdingTaxExcluded =>
                                    { status := .offsetTargetExcludedArt20s1_5
                                    , rdDeductionOrGrossCreditLei := .determined grossCredit
                                    , creditUtilizedAgainstTaxLei := .determined utilized
                                    , excessCreditForOffsetOrRefundLei := .determined excess
                                    , acceleratedDepreciationAllowedForRdEquipment := accelOut
                                    , noRecalculationOnUnmetObjectives := noRecalcOut
                                    , offsetTargetPermittedArt20s1_5 := .no
                                    , prescriptionStartDayArt20s1_7 := .determined startDay
                                    , prescriptionEndDayArt20s1_6_7 := .determined endDay }
                                | some .citOrImcaArrears | some .otherTaxesOrContributions | some .directRefundCpf168 =>
                                    { status := .creditAppliedWithOffsetOrRefundWindow
                                    , rdDeductionOrGrossCreditLei := .determined grossCredit
                                    , creditUtilizedAgainstTaxLei := .determined utilized
                                    , excessCreditForOffsetOrRefundLei := .determined excess
                                    , acceleratedDepreciationAllowedForRdEquipment := accelOut
                                    , noRecalculationOnUnmetObjectives := noRecalcOut
                                    , offsetTargetPermittedArt20s1_5 := .yes
                                    , prescriptionStartDayArt20s1_7 := .determined startDay
                                    , prescriptionEndDayArt20s1_6_7 := .determined endDay }
                      | _, _, _, _, _, _ =>
                          let mCore : List FactKey :=
                            (if f.isYearEndDeterminationArt20s1_4.isNone then [.inputFact "f_is_year_end_determination_art20s1_4" []] else []) ++
                            (if f.recordedInFiscalEvidenceRegisterArt20s1_3.isNone then [.inputFact "f_recorded_in_fiscal_evidence_register_art20s1_3" []] else []) ++
                            (if f.taxBasisArt20s1_4.isNone then [.inputFact "f_tax_basis_art20s1_4" []] else []) ++
                            (if f.grossAnnualTaxBeforeOrderedReductionsLei.isNone then [.inputFact "f_gross_annual_tax_before_ordered_reductions_lei" []] else []) ++
                            (if f.creditFiscalYearStartDayArt20s1.isNone then [.inputFact "f_credit_fiscal_year_start_day_art20s1_date" []] else []) ++
                            (if f.creditFiscalYearEndDayArt20s1_7.isNone then [.inputFact "f_credit_fiscal_year_end_day_art20s1_7_date" []] else [])
                          mkArt20Err .needsEvidence mCore
            | _, _ =>
                let mEqGrp : List FactKey :=
                  (if f.equipmentDedicatedToRdActivityArt20_1_b.isNone then [.inputFact "f_equipment_dedicated_to_rd_activity_art20_1_b" []] else []) ++
                  (if f.isFiscalGroupArt20s1_10.isNone then [.inputFact "f_is_fiscal_group_art20s1_10" []] else [])
                mkArt20Err .needsEvidence mEqGrp
    | _, _, _, _ =>
        let mBase : List FactKey :=
          (if f.researchCategoryArt20_3.isNone then [.inputFact "f_research_category_art20_3" []] else []) ++
          (if f.relevantToTaxpayerActivityArt20_3.isNone then [.inputFact "f_relevant_to_taxpayer_activity_art20_3" []] else []) ++
          (if f.conductedInRoEuOrEeaAndUsableArt20_2.isNone then [.inputFact "f_conducted_in_ro_eu_or_eea_and_usable_art20_2" []] else []) ++
          (if f.stateAidCompliantArt20_2.isNone then [.inputFact "f_state_aid_compliant_art20_2" []] else [])
        mkArt20Err .needsEvidence mBase

/-!
## 4. IFRS Retained-Earnings & Provision Rules (`Art. 21`) & Fiducie Contracts (`Art. 30(1)-(2)`)
-/

inductive Art21_30DomainKind where
  | ifrsAdjustmentArt21
  | fiducieContractArt30
deriving DecidableEq, Repr

inductive Art21IfrsItemKind where
  | inflationCreditFixedAssetsOrLandArt21_a_1_2
  | inflationCreditOtherAssetsArt21_a_3
  | inflationDebitOtherLiabilitiesArt21_a_4
  | otherCancelPreviouslyDeductedExpenseArt21_b_1
  | otherIfrsRevenueItemArt21_b_2
  | otherIfrsExpenseItemArt21_b_3
  | otherCancelNonDeductedExpenseArt21_b_4
  | otherCancelNonTaxableRevenueArt21_b_5
  | otherCancelTaxableRevenueArt21_b_6
  | provisionRestatementCancelNonDeductibleArt21_c
  | provisionRestatementNewIfrsProvisionArt21_c
deriving DecidableEq, Repr

inductive Art21_30Treatment where
  | treatedAsArt26_5ReserveInDistinctAnalytic
  | taxedOnReserveUseInclInflationDepReductionArt21_a_2_i
  | taxedConcomitantlyWithDepreciationOrDerecognitionArt21_a_2_ii
  | revenueLikeItemTaxable
  | expenseLikeItemDeductible
  | neutralNotRevenueOrExpenseLike
  | fiducieNeutralCarryoverWithQuarterlyStatementAndArt28ContinuityArt30_1
  | fiducieTransferExpenseNonDeductibleArt30_2
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art21_30Facts where
  domainKind : Art21_30DomainKind
  -- Art. 21 IFRS specifics
  ifrsItemKindArt21 : Option Art21IfrsItemKind
  maintainedInDistinctCreditAnalyticArt21_a_1 : Option Bool
  reducedByInflationAdjustedDepreciationArt21_a_2_i : Option Bool
  amountPreviouslyDeductedArt21_a_2 : Option Bool
  exemptUnderArt23Or24ForRevenueItemArt21_b_2 : Option Bool
  deductibleUnderArt25Or26ForExpenseItemArt21_b_3 : Option Bool
  -- Art. 30 Fiducie specifics
  settlorIsAlsoBeneficiaryArt30 : Option Bool
  trusteeMaintainsSeparateAccountingAndQuarterlyStatementArt30_1_b : Option Bool
  settlorCarryoverTaxValueLeiArt30_1_c : Option Rat
deriving DecidableEq, Repr

structure Art21_30Result where
  treatment : Art21_30Treatment
  trusteeCarryoverTaxValueLeiArt30_1_c : Art20_31AmountStatus
  art28DepreciationContinuityAppliesArt30_1_d : Art20_31BoolStatus
  separateAccountingAndQuarterlyStatementCompliantArt30_1_b : Art20_31BoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Evaluates `Art. 21` (IFRS inflation reserve in distinct analytic sub-account, inflation-adjusted
    depreciation reduction triggering reserve use under `(a)(2)(i)`, derecognition/depreciation timing
    under `(a)(2)(ii)`, `(a)(3)-(4)` exclusions, `(b)(1)-(6)` transition/policy adjustments, `(c)` provision
    restatements) and `Art. 30(1)` (fiducie settlor=beneficiary neutrality, separate accounting & quarterly
    statement, carryover tax value, Art. 28 depreciation continuity). -/
def evalArt21IfrsAndArt30Fiducie (f : Art21_30Facts) : Art21_30Result :=
  let mkRes (t : Art21_30Treatment) (v : Art20_31AmountStatus := .notApplicable)
      (dep : Art20_31BoolStatus := .notApplicable) (acc : Art20_31BoolStatus := .notApplicable)
      (missing : List FactKey := []) : Art21_30Result :=
    { treatment := t, trusteeCarryoverTaxValueLeiArt30_1_c := v
    , art28DepreciationContinuityAppliesArt30_1_d := dep
    , separateAccountingAndQuarterlyStatementCompliantArt30_1_b := acc
    , missingFacts := missing }
  match f.domainKind with
  | .ifrsAdjustmentArt21 =>
      match f.ifrsItemKindArt21 with
      | none => mkRes .needsEvidence (missing := [.inputFact "f_ifrs_item_kind_art21" []])
      | some .inflationCreditFixedAssetsOrLandArt21_a_1_2 =>
          -- F5: Check distinct-analytic maintenance first; if maintained, require explicit inflation-dep reduction flag;
          -- and require `amountPreviouslyDeductedArt21_a_2` before certifying Art. 21(a)(2)(i) vs (a)(2)(ii)!
          match f.maintainedInDistinctCreditAnalyticArt21_a_1 with
          | none => mkRes .needsEvidence (missing := [.inputFact "f_maintained_in_distinct_credit_analytic_art21_a_1" []])
          | some true =>
              match f.reducedByInflationAdjustedDepreciationArt21_a_2_i with
              | none => mkRes .needsEvidence (missing := [.inputFact "f_reduced_by_inflation_adjusted_depreciation_art21_a_2_i" []])
              | some false => mkRes .treatedAsArt26_5ReserveInDistinctAnalytic
              | some true =>
                  match f.amountPreviouslyDeductedArt21_a_2 with
                  | some true => mkRes .taxedOnReserveUseInclInflationDepReductionArt21_a_2_i
                  | some false => mkRes .taxedConcomitantlyWithDepreciationOrDerecognitionArt21_a_2_ii
                  | none => mkRes .needsEvidence (missing := [.inputFact "f_amount_previously_deducted_art21_a_2" []])
          | some false =>
              match f.amountPreviouslyDeductedArt21_a_2 with
              | some true => mkRes .taxedOnReserveUseInclInflationDepReductionArt21_a_2_i
              | some false => mkRes .taxedConcomitantlyWithDepreciationOrDerecognitionArt21_a_2_ii
              | none => mkRes .needsEvidence (missing := [.inputFact "f_amount_previously_deducted_art21_a_2" []])
      | some .inflationCreditOtherAssetsArt21_a_3
      | some .inflationDebitOtherLiabilitiesArt21_a_4
      | some .otherCancelNonDeductedExpenseArt21_b_4
      | some .otherCancelNonTaxableRevenueArt21_b_5
      | some .provisionRestatementCancelNonDeductibleArt21_c
      | some .provisionRestatementNewIfrsProvisionArt21_c =>
          mkRes .neutralNotRevenueOrExpenseLike
      | some .otherCancelPreviouslyDeductedExpenseArt21_b_1 =>
          mkRes .revenueLikeItemTaxable
      | some .otherCancelTaxableRevenueArt21_b_6 =>
          mkRes .expenseLikeItemDeductible
      | some .otherIfrsRevenueItemArt21_b_2 =>
          match f.exemptUnderArt23Or24ForRevenueItemArt21_b_2 with
          | some true => mkRes .neutralNotRevenueOrExpenseLike
          | some false => mkRes .revenueLikeItemTaxable
          | none => mkRes .needsEvidence (missing := [.inputFact "f_exempt_under_art23_or24_for_revenue_item_art21_b_2" []])
      | some .otherIfrsExpenseItemArt21_b_3 =>
          match f.deductibleUnderArt25Or26ForExpenseItemArt21_b_3 with
          | some true => mkRes .expenseLikeItemDeductible
          | some false => mkRes .neutralNotRevenueOrExpenseLike
          | none => mkRes .needsEvidence (missing := [.inputFact "f_deductible_under_art25_or26_for_expense_item_art21_b_3" []])
  | .fiducieContractArt30 =>
      -- Validate carryover tax value strictly inside the fiducie domain
      let badVal : Bool :=
        match f.settlorCarryoverTaxValueLeiArt30_1_c with
        | some v => decide (v < 0)
        | none => false
      if badVal then
        mkRes .invalidInput
      else match f.settlorIsAlsoBeneficiaryArt30 with
      | none => mkRes .needsEvidence (missing := [.inputFact "f_settlor_is_also_beneficiary_art30" []])
      | some false => mkRes .fiducieTransferExpenseNonDeductibleArt30_2
      | some true =>
          match f.settlorCarryoverTaxValueLeiArt30_1_c, f.trusteeMaintainsSeparateAccountingAndQuarterlyStatementArt30_1_b with
          | some v, some accOk =>
              mkRes .fiducieNeutralCarryoverWithQuarterlyStatementAndArt28ContinuityArt30_1
                (.determined v) .yes (if accOk then .yes else .no)
          | vOpt, accOpt =>
              let vOut : Art20_31AmountStatus := match vOpt with | some v => .determined v | none => .pendingEvidence
              let accOut : Art20_31BoolStatus := match accOpt with | some true => .yes | some false => .no | none => .pendingEvidence
              let mFid : List FactKey :=
                (if vOpt.isNone then [.inputFact "f_settlor_carryover_tax_value_lei_art30_1_c_lei" []] else []) ++
                (if accOpt.isNone then [.inputFact "f_trustee_maintains_separate_accounting_and_quarterly_statement_art30_1_b" []] else [])
              mkRes .needsEvidence vOut .yes accOut mFid

/-!
## 5. Reinvested Profit Exemption (`Arts. 22(1)-(10)`) & 10-Year Innovation Exemption (`Art. 22^1`)
-/

inductive Art22CheckKind where
  | investmentReliefAnd2026DepExceptionArt22_1_4_6_7_9_10
  | dualEducationReliefArt22_1_1
  | yearEndReserveAllocationArt22_5
  | assetRetentionRecaptureArt22_8
  | innovationTenYearExemptionArt22s1
deriving DecidableEq, Repr

inductive Art22AssetCategory where
  | subgroup2_1TechEquipment
  | computersAndPeripheralsClass2_2_9
  | cashControlAndInvoicingRegistersClass2_2_9
  | omfpProductionProcessingOrRetech
  | softwarePrograms
  | softwareRightOfUseFrom2017Hg11_1
  | otherIneligibleAsset
deriving DecidableEq, Repr

inductive Art22DepreciationChoice where
  | straightLineOrReducingBalance
  | acceleratedArt28_5_b
  | superacceleratedArt28_8_1
deriving DecidableEq, Repr

inductive Art22FiscalWindowKind where
  | calendarYear
  | modifiedFiscalYearStartingInYearArt22_9_a
  | modifiedFiscalYearRevertingToCalendarIn2026Art22_9_b
deriving DecidableEq, Repr

inductive Art22RetentionException where
  | noneEarlyVoluntaryDisposal
  | reorganizationTransfer_a
  | liquidationOrBankruptcyDisposal_b
  | destroyedLostOrReplacedDefect_c
  | stolenAsset_c
  | statutoryObligationRemoval_d
deriving DecidableEq, Repr

inductive Art22Status where
  | reliefOrComplianceApproved
  | ineligibleAssetUsedNonNewOrDepreciationBarred
  | commissioningBeforeMicroSwitchQuarterExcludedArt22_4
  | lossInQuarterOrYearNoRecalculationNoReserveArt22_3_5
  | earlyDisposalRecaptureAccessoriesFromReliefDateAndRectifyingArt22_8
  | outsideInnovationTenYearWindowOrStateAidFailedArt22s1
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art22_22s1Facts where
  checkKind : Art22CheckKind
  -- Art. 22(1), (6), (7)
  assetCategoryArt22_1 : Option Art22AssetCategory
  producedOrAcquiredInclFinLeasingAndCommissionedInEconUse : Option Bool
  assetIsNewPerMethodologicalNormsArt22_7 : Option Bool
  isMultiYearPartialCommissioningWithWorkStatementsArt22_6 : Option Bool
  hasPartialCommissioningWorkStatementsArt22_6 : Option Bool := none
  assetValueOrPartialStatementLei : Option Rat
  -- Art. 22(2)-(4), (10)
  switchedFromMicroArt52InYearArt22_4 : Option Bool
  microToCitSwitchQuarter : Option Nat
  commissioningQuarter : Option Nat
  cumulativeGrossBookProfitLei : Option Rat
  priorRelievedProfitSameYearLeiArt22_3 : Option Rat
  availableCumulativeCitLeiArt22_2 : Option Rat
  -- Art. 22(9) depreciation & 2026 date-derived window
  depreciationChoiceArt22_9 : Option Art22DepreciationChoice
  fiscalWindowKindArt22_9_10 : Option Art22FiscalWindowKind
  commissioningDay : Option Day
  modifiedFiscalYearStartDay : Option Day
  -- Art. 22(1^1) dual education
  dualEducationQualifyingSpendLeiArt22_1_1 : Option Rat
  -- Art. 22(5) year-end reserve & Art. 26(1)(a) legal reserve cap check
  totalRelievedProfitYearLeiArt22_5 : Option Rat
  legalReservePortionLeiArt22_5 : Option Rat
  yearEndAccountingProfitLeiArt22_5 : Option Rat
  subscribedPaidShareCapitalLeiArt26_1_a : Option Rat := none
  openingLegalReserveLeiArt26_1_a : Option Rat := none
  -- Art. 22(8) retention
  economicUsefulLifeMonths : Option Nat
  monthsRetainedInPatrimony : Option Nat
  disposalExceptionArt22_8 : Option Art22RetentionException
  disposalEventDocumentedByTaxpayerArt22_8_c : Option Bool := none
  theftJudicialProofHeldIfStolen : Option Bool
  originalExemptCitOnAssetLei : Option Rat
  -- Art. 22^1 innovation 10-year exemption
  exclusiveOg57InnovationRdActivityArt22s1 : Option Bool
  stateAidCompliantArt22s1 : Option Bool
  activityCommencementDayArt22s1 : Option Day
  evaluationDayArt22s1 : Option Day
deriving DecidableEq, Repr

structure Art22_22s1Result where
  status : Art22Status
  exemptProfitOrReserveLei : Art20_31AmountStatus
  exemptOrRecapturedCitLei : Art20_31AmountStatus
  requiredMinimumRetentionMonthsArt22_8 : Option Rat
  accessoriesFromOriginalReliefDateAndRectifyingRequired : Art20_31BoolStatus
  acceleratedDep2026ExceptionAppliesArt22_9 : Art20_31BoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkArt22Err (st : Art22Status) (missing : List FactKey := []) : Art22_22s1Result :=
  let a : Art20_31AmountStatus := if st == .invalidInput then .notApplicable else .pendingEvidence
  let b : Art20_31BoolStatus := if st == .invalidInput then .notApplicable else .pendingEvidence
  { status := st, exemptProfitOrReserveLei := a, exemptOrRecapturedCitLei := a
  , requiredMinimumRetentionMonthsArt22_8 := none
  , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
  , acceleratedDep2026ExceptionAppliesArt22_9 := b
  , missingFacts := missing }

/-- Checks whether `commissioningDay` falls inside the exact `Art. 22(9)` 2026 accelerated-depreciation
    exception window:
    - Calendar year: `2026-01-01 ≤ d ≤ 2026-12-31`.
    - Modified FY starting in 2026 (`(9)(a)`): `modifiedFiscalYearStartDay ≤ d < addCalendarYears modifiedFiscalYearStartDay 1`
      with `modifiedFiscalYearStartDay` in calendar 2026 (explicitly EXCLUDING `2026-01-01 .. modifiedFiscalYearStartDay - 1`!).
    - Modified FY reverting to calendar year ending in 2026 (`(9)(b)`): `2026-01-01 ≤ d ≤ 2026-12-31`. -/
private def inArt22_9AcceleratedWindow (wk : Art22FiscalWindowKind) (d : Day) (modStartOpt : Option Day) : Option Bool :=
  let jan1_2026 := ymd 2026 1 1
  let dec31_2026 := ymd 2026 12 31
  match wk with
  | .calendarYear | .modifiedFiscalYearRevertingToCalendarIn2026Art22_9_b =>
      some (decide (jan1_2026 ≤ d) && decide (d ≤ dec31_2026))
  | .modifiedFiscalYearStartingInYearArt22_9_a =>
      match modStartOpt with
      | none => none
      | some ms =>
          let msIn2026 := decide (jan1_2026 ≤ ms) && decide (ms ≤ dec31_2026)
          let modEndExcl := addCalendarYears ms 1
          some (msIn2026 && decide (ms ≤ d) && decide (d < modEndExcl))

private def calendarQuarterOf (d : Day) : Nat :=
  let (_, m, _) := Core.dayToYmd d
  (m - 1) / 3 + 1

/-- Quarter of a fiscal year starting on `fiscalYearStart` in which `d` falls; 0 when `d` precedes that year. -/
private def fiscalQuarterOf (fiscalYearStart d : Day) : Nat :=
  if d < fiscalYearStart then 0
  else
    let (y0, m0, _) := Core.dayToYmd fiscalYearStart
    let (y, m, _) := Core.dayToYmd d
    ((y * 12 + (m : Int)) - (y0 * 12 + (m0 : Int))).toNat / 3 + 1

/-- Evaluates `Arts. 22(1)-(10)` (reinvested profit, dual education, micro-to-CIT switch quarter filter
    with date-derived calendar quarter reconciliation, HG II pct. 11(1) 2017 right-of-use start date,
    multi-year interim work statements, new-asset requirement, year-end reserve & Art. 26(1)(a) gross
    base / opening-reserve headroom check, loss short-circuit, retention recapture with accessories from
    original relief date, date-derived 2026 accelerated-depreciation exception) and `Art. 22^1`. -/
def evalArt22ReinvestedProfitAndArt22s1Innovation (f : Art22_22s1Facts) : Art22_22s1Result :=
  let badNeg : Bool :=
    (match f.assetValueOrPartialStatementLei with | some v => decide (v < 0) | none => false) ||
    (match f.priorRelievedProfitSameYearLeiArt22_3 with | some v => decide (v < 0) | none => false) ||
    (match f.availableCumulativeCitLeiArt22_2 with | some v => decide (v < 0) | none => false) ||
    (match f.dualEducationQualifyingSpendLeiArt22_1_1 with | some v => decide (v < 0) | none => false) ||
    (match f.totalRelievedProfitYearLeiArt22_5 with | some v => decide (v < 0) | none => false) ||
    (match f.legalReservePortionLeiArt22_5 with | some v => decide (v < 0) | none => false) ||
    (match f.subscribedPaidShareCapitalLeiArt26_1_a with | some v => decide (v < 0) | none => false) ||
    (match f.openingLegalReserveLeiArt26_1_a with | some v => decide (v < 0) | none => false) ||
    (match f.originalExemptCitOnAssetLei with | some v => decide (v < 0) | none => false)
  let badQuarterRange : Bool :=
    (match f.microToCitSwitchQuarter with | some sq => sq < 1 || sq > 4 | none => false) ||
    (match f.commissioningQuarter with | some cq => cq < 1 || cq > 4 | none => false)
  if badNeg || badQuarterRange then
    mkArt22Err .invalidInput
  else match f.checkKind with
  | .investmentReliefAnd2026DepExceptionArt22_1_4_6_7_9_10 =>
      -- Art. 22(9) universal ban on superaccelerated depreciation (Art. 28(8^1))
      if f.depreciationChoiceArt22_9 == some .superacceleratedArt28_8_1 then
        { status := .ineligibleAssetUsedNonNewOrDepreciationBarred
        , exemptProfitOrReserveLei := .determined 0
        , exemptOrRecapturedCitLei := .determined 0
        , requiredMinimumRetentionMonthsArt22_8 := none
        , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
        , acceleratedDep2026ExceptionAppliesArt22_9 := .no }
      else match f.assetCategoryArt22_1, f.producedOrAcquiredInclFinLeasingAndCommissionedInEconUse,
                 f.assetIsNewPerMethodologicalNormsArt22_7, f.depreciationChoiceArt22_9 with
      | some .otherIneligibleAsset, _, _, _
      | _, some false, _, _
      | _, _, some false, _ =>
          { status := .ineligibleAssetUsedNonNewOrDepreciationBarred
          , exemptProfitOrReserveLei := .determined 0
          , exemptOrRecapturedCitLei := .determined 0
          , requiredMinimumRetentionMonthsArt22_8 := none
          , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
          , acceleratedDep2026ExceptionAppliesArt22_9 := .no }
      | some cat, some true, some true, some depChoice =>
          -- HG II pct. 11(1): software right of use qualifies ONLY if acquired and used from 1 Jan 2017.
          let rightOfUse2017Ok : Option Bool :=
            if cat != .softwareRightOfUseFrom2017Hg11_1 then some true
            else match f.commissioningDay with
            | none => none
            | some cd => some (decide (ymd 2017 1 1 ≤ cd))
          match rightOfUse2017Ok with
          | none => mkArt22Err .needsEvidence [.inputFact "f_commissioning_date" []]
          | some false =>
              { status := .ineligibleAssetUsedNonNewOrDepreciationBarred
              , exemptProfitOrReserveLei := .determined 0
              , exemptOrRecapturedCitLei := .determined 0
              , requiredMinimumRetentionMonthsArt22_8 := none
              , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
              , acceleratedDep2026ExceptionAppliesArt22_9 := .no }
          | some true =>
              -- Check Art. 22(9) accelerated depreciation eligibility:
              -- Strictly ONLY subgroup 2.1 and computers/peripherals (NOT class 2.2.9 cash/control/invoicing registers!)
              let accelOkOpt : Option Bool :=
                if depChoice == .straightLineOrReducingBalance then some true
                else
                  if cat != .subgroup2_1TechEquipment && cat != .computersAndPeripheralsClass2_2_9 then some false
                  else match f.fiscalWindowKindArt22_9_10, f.commissioningDay with
                  | some wk, some cd => inArt22_9AcceleratedWindow wk cd f.modifiedFiscalYearStartDay
                  | _, _ => none
              match accelOkOpt with
              | none =>
                  let mAcc : List FactKey :=
                    (if f.fiscalWindowKindArt22_9_10.isNone then [.inputFact "f_fiscal_window_kind_art22_9_10" []] else []) ++
                    (if f.commissioningDay.isNone then [.inputFact "f_commissioning_date" []] else []) ++
                    (if f.fiscalWindowKindArt22_9_10 == some .modifiedFiscalYearStartingInYearArt22_9_a &&
                        f.modifiedFiscalYearStartDay.isNone then [.inputFact "f_modified_fiscal_year_start_date" []] else [])
                  mkArt22Err .needsEvidence mAcc
              | some false =>
                  { status := .ineligibleAssetUsedNonNewOrDepreciationBarred
                  , exemptProfitOrReserveLei := .determined 0
                  , exemptOrRecapturedCitLei := .determined 0
                  , requiredMinimumRetentionMonthsArt22_8 := none
                  , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
                  , acceleratedDep2026ExceptionAppliesArt22_9 := .no }
              | some true =>
                  let accelUsed : Art20_31BoolStatus :=
                    if depChoice == .acceleratedArt28_5_b then .yes else .no
                  -- Art. 22(6): multi-year consecutive investments qualify ONLY for partially commissioned portions
                  -- backed by partial work statements (`situatii partiale de lucrari`).
                  let multiYearOk : Option Bool :=
                    match f.isMultiYearPartialCommissioningWithWorkStatementsArt22_6 with
                    | none => none
                    | some false => some true
                    | some true => f.hasPartialCommissioningWorkStatementsArt22_6
                  match multiYearOk with
                  | none =>
                      let mMulti : List FactKey :=
                        if f.isMultiYearPartialCommissioningWithWorkStatementsArt22_6.isNone then
                          [.inputFact "f_is_multi_year_partial_commissioning_with_work_statements_art22_6" []]
                        else
                          [.inputFact "f_has_partial_commissioning_work_statements_art22_6" []]
                      mkArt22Err .needsEvidence mMulti
                  | some false =>
                      { status := .ineligibleAssetUsedNonNewOrDepreciationBarred
                      , exemptProfitOrReserveLei := .determined 0
                      , exemptOrRecapturedCitLei := .determined 0
                      , requiredMinimumRetentionMonthsArt22_8 := none
                      , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
                      , acceleratedDep2026ExceptionAppliesArt22_9 := accelUsed }
                  | some true =>
                      -- Art. 22(4): explicit micro-to-CIT switch check; derive calendar quarter from `commissioningDay`
                      -- when available (microenterprises use calendar quarters), reject disagreement with supplied quarter!
                      match f.switchedFromMicroArt52InYearArt22_4 with
                      | none => mkArt22Err .needsEvidence [.inputFact "f_switched_from_micro_art52_in_year_art22_4" []]
                      | some switched =>
                          let effCqRes : Except Art22Status (Option Nat) :=
                            if f.fiscalWindowKindArt22_9_10 == some .modifiedFiscalYearStartingInYearArt22_9_a then
                              -- The stated quarter may follow calendar or fiscal numbering, but must match the date in one of them.
                              match f.commissioningDay, f.commissioningQuarter, f.modifiedFiscalYearStartDay with
                              | some cd, some suppliedCq, some ms =>
                                  if suppliedCq == calendarQuarterOf cd || suppliedCq == fiscalQuarterOf ms cd then .ok (some suppliedCq)
                                  else .error .invalidInput
                              | _, cqOpt, _ => .ok cqOpt
                            else match f.commissioningDay, f.commissioningQuarter with
                            | some cd, some suppliedCq =>
                                let dCq := calendarQuarterOf cd
                                if suppliedCq != dCq then .error .invalidInput else .ok (some dCq)
                            | some cd, none => .ok (some (calendarQuarterOf cd))
                            | none, cqOpt => .ok cqOpt
                          let microCheck : Except Art22Status Bool :=
                            match effCqRes with
                            | .error errSt => .error errSt
                            | .ok effCqOpt =>
                                if !switched then .ok true
                                else match f.microToCitSwitchQuarter, effCqOpt with
                                | some sq, some cq => .ok (sq ≤ cq)
                                | _, _ => .error .needsEvidence
                          match microCheck with
                          | .error .invalidInput => mkArt22Err .invalidInput
                          | .error errSt =>
                              let canDeriveCq : Bool :=
                                f.commissioningDay.isSome &&
                                f.fiscalWindowKindArt22_9_10 != some .modifiedFiscalYearStartingInYearArt22_9_a
                              let mMic : List FactKey :=
                                (if f.microToCitSwitchQuarter.isNone then [.inputFact "f_micro_to_cit_switch_quarter" []] else []) ++
                                (if !canDeriveCq && f.commissioningQuarter.isNone then [.inputFact "f_commissioning_quarter" []] else [])
                              mkArt22Err errSt mMic
                          | .ok false =>
                              { status := .commissioningBeforeMicroSwitchQuarterExcludedArt22_4
                              , exemptProfitOrReserveLei := .determined 0
                              , exemptOrRecapturedCitLei := .determined 0
                              , requiredMinimumRetentionMonthsArt22_8 := none
                              , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
                              , acceleratedDep2026ExceptionAppliesArt22_9 := accelUsed }
                          | .ok true =>
                              -- Art. 22(3) sentence 2: short-circuit established accounting LOSS (< 0) even if other amounts omitted
                              if (match f.cumulativeGrossBookProfitLei with | some gp => decide (gp < 0) | none => false) then
                                { status := .lossInQuarterOrYearNoRecalculationNoReserveArt22_3_5
                                , exemptProfitOrReserveLei := .determined 0
                                , exemptOrRecapturedCitLei := .determined 0
                                , requiredMinimumRetentionMonthsArt22_8 := none
                                , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
                                , acceleratedDep2026ExceptionAppliesArt22_9 := accelUsed }
                              else match f.assetValueOrPartialStatementLei, f.cumulativeGrossBookProfitLei,
                                    f.priorRelievedProfitSameYearLeiArt22_3, f.availableCumulativeCitLeiArt22_2 with
                              | some invVal, some grossProf, some priorRel, some availCit =>
                                  let availProf := RatUtil.clampNonneg (grossProf - priorRel)
                                  let eligibleProf := RatUtil.minRat invVal availProf
                                  let rawTax := eligibleProf * (16 : Rat) / 100
                                  let exemptTax := RatUtil.minRat rawTax availCit
                                  let actualRelievedProf := if decide (rawTax == 0) then 0 else exemptTax * (100 : Rat) / 16
                                  { status := .reliefOrComplianceApproved
                                  , exemptProfitOrReserveLei := .determined actualRelievedProf
                                  , exemptOrRecapturedCitLei := .determined exemptTax
                                  , requiredMinimumRetentionMonthsArt22_8 := none
                                  , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
                                  , acceleratedDep2026ExceptionAppliesArt22_9 := accelUsed }
                              | _, _, _, _ =>
                                  let mAmts : List FactKey :=
                                    (if f.assetValueOrPartialStatementLei.isNone then [.inputFact "f_asset_value_or_partial_statement_lei" []] else []) ++
                                    (if f.cumulativeGrossBookProfitLei.isNone then [.inputFact "f_cumulative_gross_book_profit_lei" []] else []) ++
                                    (if f.priorRelievedProfitSameYearLeiArt22_3.isNone then [.inputFact "f_prior_relieved_profit_same_year_lei_art22_3_lei" []] else []) ++
                                    (if f.availableCumulativeCitLeiArt22_2.isNone then [.inputFact "f_available_cumulative_cit_lei_art22_2_lei" []] else [])
                                  mkArt22Err .needsEvidence mAmts
      | _, _, _, _ =>
          let mGate : List FactKey :=
            (if f.assetCategoryArt22_1.isNone then [.inputFact "f_asset_category_art22_1" []] else []) ++
            (if f.producedOrAcquiredInclFinLeasingAndCommissionedInEconUse.isNone then
              [.inputFact "f_produced_or_acquired_incl_fin_leasing_and_commissioned_in_econ_use" []] else []) ++
            (if f.assetIsNewPerMethodologicalNormsArt22_7.isNone then
              [.inputFact "f_asset_is_new_per_methodological_norms_art22_7" []] else []) ++
            (if f.depreciationChoiceArt22_9.isNone then [.inputFact "f_depreciation_choice_art22_9" []] else [])
          mkArt22Err .needsEvidence mGate
  | .dualEducationReliefArt22_1_1 =>
      if (match f.cumulativeGrossBookProfitLei with | some gp => decide (gp < 0) | none => false) then
        { status := .lossInQuarterOrYearNoRecalculationNoReserveArt22_3_5
        , exemptProfitOrReserveLei := .determined 0, exemptOrRecapturedCitLei := .determined 0
        , requiredMinimumRetentionMonthsArt22_8 := none
        , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
        , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
      else match f.dualEducationQualifyingSpendLeiArt22_1_1, f.cumulativeGrossBookProfitLei,
            f.priorRelievedProfitSameYearLeiArt22_3, f.availableCumulativeCitLeiArt22_2 with
      | some spend, some grossProf, some priorRel, some availCit =>
          let relProf := RatUtil.minRat spend (RatUtil.clampNonneg (grossProf - priorRel))
          let exemptTax := RatUtil.minRat (relProf * (16 : Rat) / 100) availCit
          let actualProf := exemptTax * (100 : Rat) / 16
          { status := .reliefOrComplianceApproved
          , exemptProfitOrReserveLei := .determined actualProf
          , exemptOrRecapturedCitLei := .determined exemptTax
          , requiredMinimumRetentionMonthsArt22_8 := none
          , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
          , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
      | _, _, _, _ =>
          let mDual : List FactKey :=
            (if f.dualEducationQualifyingSpendLeiArt22_1_1.isNone then [.inputFact "f_dual_education_qualifying_spend_lei_art22_1_1_lei" []] else []) ++
            (if f.cumulativeGrossBookProfitLei.isNone then [.inputFact "f_cumulative_gross_book_profit_lei" []] else []) ++
            (if f.priorRelievedProfitSameYearLeiArt22_3.isNone then [.inputFact "f_prior_relieved_profit_same_year_lei_art22_3_lei" []] else []) ++
            (if f.availableCumulativeCitLeiArt22_2.isNone then [.inputFact "f_available_cumulative_cit_lei_art22_2_lei" []] else [])
          mkArt22Err .needsEvidence mDual
  | .yearEndReserveAllocationArt22_5 =>
      -- Short-circuit an established year-end accounting loss (< 0) BEFORE requesting reserve amounts; keep 0 distinct!
      match f.yearEndAccountingProfitLeiArt22_5 with
      | none => mkArt22Err .needsEvidence [.inputFact "f_year_end_accounting_profit_lei_art22_5_lei" []]
      | some yeProf =>
          if decide (yeProf < 0) then
            { status := .lossInQuarterOrYearNoRecalculationNoReserveArt22_3_5
            , exemptProfitOrReserveLei := .determined 0, exemptOrRecapturedCitLei := .determined 0
            , requiredMinimumRetentionMonthsArt22_8 := none
            , accessoriesFromOriginalReliefDateAndRectifyingRequired := .no
            , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
          else match f.totalRelievedProfitYearLeiArt22_5, f.legalReservePortionLeiArt22_5 with
          | some relProf, some legRes =>
              -- Art. 22(5), HG II pct. 11(3), and Art. 26(1)(a):
              -- 1) Legal reserve portion attributable to relieved profit cannot exceed 5% of `relProf`.
              -- 2) If gross accounting profit before CIT (`cumulativeGrossBookProfitLei`) is supplied,
              --    Art. 26(1)(a) 5% deduction base is `RatUtil.clampNonneg grossProf` (NOT net `yeProf`!).
              -- 3) If paid-in share capital is supplied, the remaining 20% headroom deducts the opening legal reserve,
              --    which must then be stated. Without share capital, the portion is taken as already within that limit.
              let openingReserveMissing : Bool :=
                decide (0 < legRes) && f.subscribedPaidShareCapitalLeiArt26_1_a.isSome && f.openingLegalReserveLeiArt26_1_a.isNone
              let exceedsAttributable5Pct : Bool := decide (relProf * (5 : Rat) / 100 < legRes)
              let exceedsArt26GrossBase : Bool :=
                match f.cumulativeGrossBookProfitLei with
                | some gp => decide (RatUtil.clampNonneg gp * (5 : Rat) / 100 < legRes)
                | none => false
              let exceedsArt26CapitalHeadroom : Bool :=
                match f.subscribedPaidShareCapitalLeiArt26_1_a, f.openingLegalReserveLeiArt26_1_a with
                | some cap, some opening => decide (RatUtil.clampNonneg (cap * (20 : Rat) / 100 - opening) < legRes)
                | _, _ => false
              if exceedsAttributable5Pct || exceedsArt26GrossBase || exceedsArt26CapitalHeadroom then
                mkArt22Err .invalidInput
              else if openingReserveMissing then
                mkArt22Err .needsEvidence [.inputFact "f_opening_legal_reserve_lei_art26_1_a_lei" []]
              else
                let netTarget := RatUtil.clampNonneg (relProf - legRes)
                let reqRes := RatUtil.minRat netTarget yeProf
                { status := .reliefOrComplianceApproved
                , exemptProfitOrReserveLei := .determined reqRes
                , exemptOrRecapturedCitLei := .notApplicable
                , requiredMinimumRetentionMonthsArt22_8 := none
                , accessoriesFromOriginalReliefDateAndRectifyingRequired := .no
                , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
          | _, _ =>
              let mRes : List FactKey :=
                (if f.totalRelievedProfitYearLeiArt22_5.isNone then [.inputFact "f_total_relieved_profit_year_lei_art22_5_lei" []] else []) ++
                (if f.legalReservePortionLeiArt22_5.isNone then [.inputFact "f_legal_reserve_portion_lei_art22_5_lei" []] else []) ++
                (if f.subscribedPaidShareCapitalLeiArt26_1_a.isSome && f.openingLegalReserveLeiArt26_1_a.isNone then
                  [.inputFact "f_opening_legal_reserve_lei_art26_1_a_lei" []] else [])
              mkArt22Err .needsEvidence mRes
  | .assetRetentionRecaptureArt22_8 =>
      match f.economicUsefulLifeMonths, f.monthsRetainedInPatrimony with
      | some lifeM, some heldM =>
          if lifeM == 0 then mkArt22Err .invalidInput
          else
            -- M2: Exact rational half-life comparison (min(lifeM / 2, 60) without silent ceiling rounding on odd months!)
            let reqM : Rat := RatUtil.minRat ((lifeM : Rat) / 2) 60
            let heldRat : Rat := (heldM : Rat)
            if decide (reqM ≤ heldRat) then
              { status := .reliefOrComplianceApproved
              , exemptProfitOrReserveLei := .notApplicable
              , exemptOrRecapturedCitLei := .determined 0
              , requiredMinimumRetentionMonthsArt22_8 := some reqM
              , accessoriesFromOriginalReliefDateAndRectifyingRequired := .no
              , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
            else
              let mkRecapture : Art22_22s1Result :=
                match f.originalExemptCitOnAssetLei with
                | some c =>
                    { status := .earlyDisposalRecaptureAccessoriesFromReliefDateAndRectifyingArt22_8
                    , exemptProfitOrReserveLei := .notApplicable
                    , exemptOrRecapturedCitLei := .determined c
                    , requiredMinimumRetentionMonthsArt22_8 := some reqM
                    , accessoriesFromOriginalReliefDateAndRectifyingRequired := .yes
                    , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
                | none =>
                    { status := .needsEvidence
                    , exemptProfitOrReserveLei := .notApplicable
                    , exemptOrRecapturedCitLei := .pendingEvidence
                    , requiredMinimumRetentionMonthsArt22_8 := some reqM
                    , accessoriesFromOriginalReliefDateAndRectifyingRequired := .yes
                    , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable
                    , missingFacts := [.inputFact "f_original_exempt_cit_on_asset_lei" []] }
              match f.disposalExceptionArt22_8 with
              | none => mkArt22Err .needsEvidence [.inputFact "f_disposal_exception_art22_8" []]
              | some .reorganizationTransfer_a | some .liquidationOrBankruptcyDisposal_b | some .statutoryObligationRemoval_d =>
                  { status := .reliefOrComplianceApproved
                  , exemptProfitOrReserveLei := .notApplicable
                  , exemptOrRecapturedCitLei := .determined 0
                  , requiredMinimumRetentionMonthsArt22_8 := some reqM
                  , accessoriesFromOriginalReliefDateAndRectifyingRequired := .no
                  , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
              | some .destroyedLostOrReplacedDefect_c =>
                  -- Art. 22(8)(c): destroyed, lost, or defective-and-replaced requires taxpayer documentation/confirmation (NOT theft judicial proof!)
                  match f.disposalEventDocumentedByTaxpayerArt22_8_c with
                  | some true =>
                      { status := .reliefOrComplianceApproved
                      , exemptProfitOrReserveLei := .notApplicable
                      , exemptOrRecapturedCitLei := .determined 0
                      , requiredMinimumRetentionMonthsArt22_8 := some reqM
                      , accessoriesFromOriginalReliefDateAndRectifyingRequired := .no
                      , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
                  | some false => mkRecapture
                  | none => mkArt22Err .needsEvidence [.inputFact "f_disposal_event_documented_by_taxpayer_art22_8_c" []]
              | some .stolenAsset_c =>
                  -- Art. 22(8)(c) sentence 2: stolen assets specifically require judicial authority proof
                  match f.theftJudicialProofHeldIfStolen with
                  | some true =>
                      { status := .reliefOrComplianceApproved
                      , exemptProfitOrReserveLei := .notApplicable
                      , exemptOrRecapturedCitLei := .determined 0
                      , requiredMinimumRetentionMonthsArt22_8 := some reqM
                      , accessoriesFromOriginalReliefDateAndRectifyingRequired := .no
                      , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
                  | some false => mkRecapture
                  | none => mkArt22Err .needsEvidence [.inputFact "f_theft_judicial_proof_held_if_stolen" []]
              | some .noneEarlyVoluntaryDisposal => mkRecapture
      | _, _ =>
          let mRet : List FactKey :=
            (if f.economicUsefulLifeMonths.isNone then [.inputFact "f_economic_useful_life_months" []] else []) ++
            (if f.monthsRetainedInPatrimony.isNone then [.inputFact "f_months_retained_in_patrimony" []] else [])
          mkArt22Err .needsEvidence mRet
  | .innovationTenYearExemptionArt22s1 =>
      match f.exclusiveOg57InnovationRdActivityArt22s1, f.stateAidCompliantArt22s1 with
      | some false, _ | _, some false =>
          { status := .outsideInnovationTenYearWindowOrStateAidFailedArt22s1
          , exemptProfitOrReserveLei := .notApplicable, exemptOrRecapturedCitLei := .determined 0
          , requiredMinimumRetentionMonthsArt22_8 := none
          , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
          , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
      | some true, some true =>
          match f.activityCommencementDayArt22s1, f.evaluationDayArt22s1 with
          | some startD, some evalD =>
              if decide (evalD < startD) then mkArt22Err .invalidInput
              else
                let windowEndExcl := addCalendarYears startD 10
                if decide (evalD < windowEndExcl) then
                  { status := .reliefOrComplianceApproved
                  , exemptProfitOrReserveLei := .notApplicable, exemptOrRecapturedCitLei := .notApplicable
                  , requiredMinimumRetentionMonthsArt22_8 := none
                  , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
                  , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
                else
                  { status := .outsideInnovationTenYearWindowOrStateAidFailedArt22s1
                  , exemptProfitOrReserveLei := .notApplicable, exemptOrRecapturedCitLei := .determined 0
                  , requiredMinimumRetentionMonthsArt22_8 := none
                  , accessoriesFromOriginalReliefDateAndRectifyingRequired := .notApplicable
                  , acceleratedDep2026ExceptionAppliesArt22_9 := .notApplicable }
          | _, _ =>
              let mInnD : List FactKey :=
                (if f.activityCommencementDayArt22s1.isNone then [.inputFact "f_activity_commencement_day_art22s1_date" []] else []) ++
                (if f.evaluationDayArt22s1.isNone then [.inputFact "f_evaluation_day_art22s1_date" []] else [])
              mkArt22Err .needsEvidence mInnD
      | _, _ =>
          let mInn : List FactKey :=
            (if f.exclusiveOg57InnovationRdActivityArt22s1.isNone then [.inputFact "f_exclusive_og57_innovation_rd_activity_art22s1" []] else []) ++
            (if f.stateAidCompliantArt22s1.isNone then [.inputFact "f_state_aid_compliant_art22s1" []] else [])
          mkArt22Err .needsEvidence mInn

/-!
## 6. Non-Taxable Income (`Art. 23`) & EU Parent-Subsidiary Dividends (`Arts. 24(1),(2),(5)`)
-/

inductive Art23_24CheckKind where
  | art23NonTaxableIncome
  | art24EuParentSubsidiaryDividend
deriving DecidableEq, Repr

inductive Art23LetterCategory where
  | litA_roDividends
  | litB_thirdStateDividends
  | litC_bonusSharesOrCapitalIncrease
  | litD_cancelNonDeductibleOrCapitalReserve
  | litE_ifrsDeferredTaxIncome
  | litF_ifrsFairValuePropertyOrBiological
  | litG_revaluationReversingPriorDecrease
  | litH_statutoryAgreementOrMemorandum
  | litI_participationEvalRevalOrSale
  | litJ_liquidationProceeds
  | litK_wasteManagementCollectedSums
  | litL_ccsdRestitutionPaymentTitles
  | litM_echrDamages
  | litN_foreignPermanentEstablishmentTreatyExemptionMethod
  | litO_shareCapitalReductionReturn
  | litP_devBankLaw207ReceivableReversal
  | litR_art20s1RdCreditRefundOrOffsetIncome
  | litS_fiscalAuthorityBonus
deriving DecidableEq, Repr

inductive Art24RecipientRoute where
  | romanianParentArt24_1_a
  | romanianPermanentEstablishmentOfEuParentArt24_1_b
deriving DecidableEq, Repr

inductive Art23_24Status where
  | nonTaxableImmediately
  | partiallyNonTaxableUpToCostArt23_o_Hg12_6
  | initiallyTaxableRetroactiveExemptOn1YrCompletionArt24_2
  | taxableDeferredToDepreciationOrDerecognitionArt23_f
  | excludedFromArt24LiquidationCheckArt23_j
  | taxableExcludedFromExemption
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art23_24Facts where
  checkKind : Art23_24CheckKind
  -- Art. 23 inputs
  art23Category : Option Art23LetterCategory
  issuerIsThirdStateWithTreatyArt23_b : Option Bool := none
  issuerIsRoOrTreatyState : Option Bool
  issuerPaysCitOrSimilarArt23_b : Option Bool
  sellerResidentInNonTreatyStateSellingRoSharesArt23_i : Option Bool
  litCRealizationEventOccurred : Option Bool
  -- HG II pct. 12(6) Art. 23(o) share-capital reduction return inputs
  litOShareholderAcquiredSharesSubsequentlyHg12_6 : Option Bool := none
  litOReturnedAmountLeiHg12_6 : Option Rat := none
  litOContributedCapitalOrAcquisitionCostLeiHg12_6 : Option Rat := none
  -- Shared 10% / 1-year continuous holding inputs (Art. 23(b),(c),(i),(j) & Art. 24(1)-(2))
  holdingPct : Option Rat
  holdingAcquisitionDay : Option Day
  holdingUninterruptedAtLeast10PctSinceStartDay : Option Bool := none
  incomeRecognitionOrEventDay : Option Day
  oneYearHoldingLaterCompletedArt24_2 : Option Bool
  -- Art. 24(1),(2),(3),(4),(5) EU Parent-Subsidiary specifics
  art24RecipientRoute : Option Art24RecipientRoute
  dividendAttributableToRomanianPermanentEstablishmentArt24_1_b : Option Bool := none
  subsidiaryInEuMemberStateArt24_5_a : Option Bool
  subsidiaryInDifferentEuMemberStateFromParentArt24_1 : Option Bool := none
  subsidiaryAnnex1FormEuResidentNoThirdStateExitAnnex2TaxArt24_5_b : Option Bool
  recipientMeetsArt24_1LegalFormResidenceAndCitWithoutOption : Option Bool
  isLiquidationDistributionArt24_3 : Option Bool
  dividendDeductibleAtSubsidiaryArt24_4 : Option Bool
  dividendGrossAmountLei : Option Rat
  actualCitPaidOnDividendInRecognitionYearLeiArt24_2 : Option Rat := none
deriving DecidableEq, Repr

structure Art23_24Result where
  status : Art23_24Status
  isNonTaxable : Art20_31BoolStatus
  oneYearHoldingCompletionDay : Art20_31DateStatus
  retroactiveRectifyingReturnAndRefundLeiArt24_2 : Art20_31AmountStatus
  subsidiaryQualifiesArt24_5 : Art20_31BoolStatus
  exemptAmountLeiArt23_o : Art20_31AmountStatus := .notApplicable
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkArt23Err (st : Art23_24Status) (missing : List FactKey := []) : Art23_24Result :=
  let b : Art20_31BoolStatus := if st == .invalidInput then .notApplicable else .pendingEvidence
  { status := st, isNonTaxable := b
  , oneYearHoldingCompletionDay := .notApplicable
  , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .notApplicable
  , subsidiaryQualifiesArt24_5 := .notApplicable
  , exemptAmountLeiArt23_o := .notApplicable
  , missingFacts := missing }

/-- Evaluates `Art. 23(a)-(s)` (including `(b)` third-state DTT dividends & contradiction check,
    `(c)` bonus-share realization, `(f)` IFRS fair-value deferral, `(i)` non-DTT seller exclusion,
    `(o)` HG II pct. 12(6) cap at own contributed capital or acquisition cost, `(r)` Art. 20^1 credit income,
    `(s)` fiscal bonus) and `Arts. 24(1),(2),(5)` (continuous >=10% start date, different EU Member
    State on both parent & PE routes, Art. 24(5) subsidiary qualification including >=10% holding,
    Art. 24(3) regime-scoped liquidation exclusion, and Art. 24(2) actual CIT paid adjustment). -/
def evalArt23NonTaxableAndArt24EuDividends (f : Art23_24Facts) : Art23_24Result :=
  let badNeg : Bool :=
    (match f.holdingPct with | some v => decide (v < 0) || decide (100 < v) | none => false) ||
    (match f.dividendGrossAmountLei with | some v => decide (v < 0) | none => false) ||
    (match f.actualCitPaidOnDividendInRecognitionYearLeiArt24_2 with | some v => decide (v < 0) | none => false) ||
    (match f.litOReturnedAmountLeiHg12_6 with | some v => decide (v < 0) | none => false) ||
    (match f.litOContributedCapitalOrAcquisitionCostLeiHg12_6 with | some v => decide (v < 0) | none => false)
  let badCitExceeds16Pct : Bool :=
    match f.dividendGrossAmountLei, f.actualCitPaidOnDividendInRecognitionYearLeiArt24_2 with
    | some div, some paid => decide (div * (16 : Rat) / 100 < paid)
    | _, _ => false
  let badDates : Bool :=
    match f.holdingAcquisitionDay, f.incomeRecognitionOrEventDay with
    | some acq, some ev => decide (ev < acq)
    | _, _ => false
  let mkTaxable (oneYr : Art20_31DateStatus := .notApplicable)
      (refAmt : Art20_31AmountStatus := .notApplicable)
      (subQual : Art20_31BoolStatus := .notApplicable) : Art23_24Result :=
    { status := .taxableExcludedFromExemption, isNonTaxable := .no
    , oneYearHoldingCompletionDay := oneYr
    , retroactiveRectifyingReturnAndRefundLeiArt24_2 := refAmt
    , subsidiaryQualifiesArt24_5 := subQual
    , exemptAmountLeiArt23_o := .notApplicable }
  let holdingBelow10 : Bool :=
    match f.holdingPct with | some hp => decide (hp < 10) | none => false
  let missingHold : List FactKey :=
    (if f.holdingPct.isNone then [.inputFact "f_holding_pct" []] else []) ++
    (if f.holdingAcquisitionDay.isNone then [.inputFact "f_holding_acquisition_date" []] else []) ++
    (if f.holdingUninterruptedAtLeast10PctSinceStartDay.isNone then [.inputFact "f_holding_uninterrupted_at_least10_pct_since_start_day" []] else []) ++
    (if f.incomeRecognitionOrEventDay.isNone then [.inputFact "f_income_recognition_or_event_date" []] else [])
  if badNeg || badCitExceeds16Pct || badDates then
    mkArt23Err .invalidInput
  else match f.checkKind with
  | .art23NonTaxableIncome =>
      match f.art23Category with
      | none => mkArt23Err .needsEvidence [.inputFact "f_art23_category" []]
      | some .litA_roDividends
      | some .litD_cancelNonDeductibleOrCapitalReserve
      | some .litE_ifrsDeferredTaxIncome
      | some .litG_revaluationReversingPriorDecrease
      | some .litH_statutoryAgreementOrMemorandum
      | some .litK_wasteManagementCollectedSums
      | some .litL_ccsdRestitutionPaymentTitles
      | some .litM_echrDamages
      | some .litN_foreignPermanentEstablishmentTreatyExemptionMethod
      | some .litP_devBankLaw207ReceivableReversal
      | some .litR_art20s1RdCreditRefundOrOffsetIncome
      | some .litS_fiscalAuthorityBonus =>
          { status := .nonTaxableImmediately, isNonTaxable := .yes
          , oneYearHoldingCompletionDay := .notApplicable
          , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .notApplicable
          , subsidiaryQualifiesArt24_5 := .notApplicable
          , exemptAmountLeiArt23_o := .notApplicable }
      | some .litO_shareCapitalReductionReturn =>
          -- HG II pct. 12(6): exempt up to the capital contributed from own assets (original shareholder) or the
          -- acquisition cost (later buyer); any excess is not exempt under this letter.
          match f.litOShareholderAcquiredSharesSubsequentlyHg12_6, f.litOReturnedAmountLeiHg12_6,
                f.litOContributedCapitalOrAcquisitionCostLeiHg12_6 with
          | some _, some returned, some limit =>
              let full := decide (returned ≤ limit)
              { status := if full then .nonTaxableImmediately else .partiallyNonTaxableUpToCostArt23_o_Hg12_6
              , isNonTaxable := if full then .yes else .no
              , oneYearHoldingCompletionDay := .notApplicable
              , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .notApplicable
              , subsidiaryQualifiesArt24_5 := .notApplicable
              , exemptAmountLeiArt23_o := .determined (RatUtil.minRat returned limit) }
          | _, _, _ =>
              let mO : List FactKey :=
                if f.litOShareholderAcquiredSharesSubsequentlyHg12_6.isNone then
                  [.inputFact "f_lit_o_shareholder_acquired_shares_subsequently_hg12_6" []]
                else
                  (if f.litOReturnedAmountLeiHg12_6.isNone then [.inputFact "f_lit_o_returned_amount_lei_hg12_6_lei" []] else []) ++
                  (if f.litOContributedCapitalOrAcquisitionCostLeiHg12_6.isNone then [.inputFact "f_lit_o_contributed_capital_or_acquisition_cost_lei_hg12_6_lei" []] else [])
              mkArt23Err .needsEvidence mO
      | some .litF_ifrsFairValuePropertyOrBiological =>
          { status := .taxableDeferredToDepreciationOrDerecognitionArt23_f
          , isNonTaxable := .yes
          , oneYearHoldingCompletionDay := .notApplicable
          , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .notApplicable
          , subsidiaryQualifiesArt24_5 := .notApplicable
          , exemptAmountLeiArt23_o := .notApplicable }
      | some .litB_thirdStateDividends =>
          -- Art. 23(b): reconcile contradictory `issuerIsThirdStateWithTreatyArt23_b=true` vs `issuerIsRoOrTreatyState=false`
          if f.issuerIsThirdStateWithTreatyArt23_b == some true && f.issuerIsRoOrTreatyState == some false then
            mkArt23Err .invalidInput
          else if f.issuerIsThirdStateWithTreatyArt23_b == some false || f.issuerPaysCitOrSimilarArt23_b == some false ||
                  holdingBelow10 || f.holdingUninterruptedAtLeast10PctSinceStartDay == some false then
            mkTaxable
          else match f.issuerIsThirdStateWithTreatyArt23_b, f.issuerPaysCitOrSimilarArt23_b,
                     f.holdingPct, f.holdingAcquisitionDay, f.holdingUninterruptedAtLeast10PctSinceStartDay,
                     f.incomeRecognitionOrEventDay with
          | some true, some true, some hp, some acq, some true, some ev =>
              let oneYrDay := addCalendarYears acq 1
              if decide (10 ≤ hp) && decide (oneYrDay ≤ ev) then
                { status := .nonTaxableImmediately, isNonTaxable := .yes
                , oneYearHoldingCompletionDay := .determined oneYrDay
                , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .notApplicable
                , subsidiaryQualifiesArt24_5 := .notApplicable
                , exemptAmountLeiArt23_o := .notApplicable }
              else
                mkTaxable (.determined oneYrDay)
          | _, _, _, _, _, _ =>
              let mB : List FactKey :=
                (if f.issuerIsThirdStateWithTreatyArt23_b.isNone then [.inputFact "f_issuer_is_third_state_with_treaty_art23_b" []] else []) ++
                (if f.issuerPaysCitOrSimilarArt23_b.isNone then [.inputFact "f_issuer_pays_cit_or_similar_art23_b" []] else []) ++
                missingHold
              mkArt23Err .needsEvidence mB
      | some .litC_bonusSharesOrCapitalIncrease =>
          match f.litCRealizationEventOccurred with
          | none => mkArt23Err .needsEvidence [.inputFact "f_lit_c_realization_event_occurred" []]
          | some false =>
              { status := .nonTaxableImmediately, isNonTaxable := .yes
              , oneYearHoldingCompletionDay := .notApplicable
              , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .notApplicable
              , subsidiaryQualifiesArt24_5 := .notApplicable
              , exemptAmountLeiArt23_o := .notApplicable }
          | some true =>
              -- Art. 23(c) realization: must meet Art. 23(i)/(j), including non-DTT seller exclusion & continuous >=10%!
              if f.sellerResidentInNonTreatyStateSellingRoSharesArt23_i == some true ||
                 f.issuerIsRoOrTreatyState == some false || holdingBelow10 ||
                 f.holdingUninterruptedAtLeast10PctSinceStartDay == some false then
                mkTaxable
              else match f.sellerResidentInNonTreatyStateSellingRoSharesArt23_i, f.issuerIsRoOrTreatyState,
                         f.holdingPct, f.holdingAcquisitionDay, f.holdingUninterruptedAtLeast10PctSinceStartDay,
                         f.incomeRecognitionOrEventDay with
              | some false, some true, some hp, some acq, some true, some ev =>
                  let oneYrDay := addCalendarYears acq 1
                  if decide (10 ≤ hp) && decide (oneYrDay ≤ ev) then
                    { status := .nonTaxableImmediately, isNonTaxable := .yes
                    , oneYearHoldingCompletionDay := .determined oneYrDay
                    , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .notApplicable
                    , subsidiaryQualifiesArt24_5 := .notApplicable
                    , exemptAmountLeiArt23_o := .notApplicable }
                  else
                    mkTaxable (.determined oneYrDay)
              | _, _, _, _, _, _ =>
                  let mC : List FactKey :=
                    (if f.sellerResidentInNonTreatyStateSellingRoSharesArt23_i.isNone then
                      [.inputFact "f_seller_resident_in_non_treaty_state_selling_ro_shares_art23_i" []] else []) ++
                    (if f.issuerIsRoOrTreatyState.isNone then [.inputFact "f_issuer_is_ro_or_treaty_state" []] else []) ++
                    missingHold
                  mkArt23Err .needsEvidence mC
      | some .litI_participationEvalRevalOrSale =>
          if f.sellerResidentInNonTreatyStateSellingRoSharesArt23_i == some true ||
             f.issuerIsRoOrTreatyState == some false || holdingBelow10 ||
             f.holdingUninterruptedAtLeast10PctSinceStartDay == some false then
            mkTaxable
          else match f.sellerResidentInNonTreatyStateSellingRoSharesArt23_i, f.issuerIsRoOrTreatyState,
                     f.holdingPct, f.holdingAcquisitionDay, f.holdingUninterruptedAtLeast10PctSinceStartDay,
                     f.incomeRecognitionOrEventDay with
          | some false, some true, some hp, some acq, some true, some ev =>
              let oneYrDay := addCalendarYears acq 1
              if decide (10 ≤ hp) && decide (oneYrDay ≤ ev) then
                { status := .nonTaxableImmediately, isNonTaxable := .yes
                , oneYearHoldingCompletionDay := .determined oneYrDay
                , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .notApplicable
                , subsidiaryQualifiesArt24_5 := .notApplicable
                , exemptAmountLeiArt23_o := .notApplicable }
              else
                mkTaxable (.determined oneYrDay)
          | _, _, _, _, _, _ =>
              let mI : List FactKey :=
                (if f.sellerResidentInNonTreatyStateSellingRoSharesArt23_i.isNone then
                  [.inputFact "f_seller_resident_in_non_treaty_state_selling_ro_shares_art23_i" []] else []) ++
                (if f.issuerIsRoOrTreatyState.isNone then [.inputFact "f_issuer_is_ro_or_treaty_state" []] else []) ++
                missingHold
              mkArt23Err .needsEvidence mI
      | some .litJ_liquidationProceeds =>
          if f.issuerIsRoOrTreatyState == some false || holdingBelow10 ||
             f.holdingUninterruptedAtLeast10PctSinceStartDay == some false then
            mkTaxable
          else match f.issuerIsRoOrTreatyState, f.holdingPct, f.holdingAcquisitionDay,
                     f.holdingUninterruptedAtLeast10PctSinceStartDay, f.incomeRecognitionOrEventDay with
          | some true, some hp, some acq, some true, some ev =>
              let oneYrDay := addCalendarYears acq 1
              if decide (10 ≤ hp) && decide (oneYrDay ≤ ev) then
                { status := .nonTaxableImmediately, isNonTaxable := .yes
                , oneYearHoldingCompletionDay := .determined oneYrDay
                , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .notApplicable
                , subsidiaryQualifiesArt24_5 := .notApplicable
                , exemptAmountLeiArt23_o := .notApplicable }
              else
                mkTaxable (.determined oneYrDay)
          | _, _, _, _, _ =>
              let mJ : List FactKey :=
                (if f.issuerIsRoOrTreatyState.isNone then [.inputFact "f_issuer_is_ro_or_treaty_state" []] else []) ++
                missingHold
              mkArt23Err .needsEvidence mJ
  | .art24EuParentSubsidiaryDividend =>
      -- Art. 24(1),(5)(b): subsidiary qualification REQUIRES EU Member State, different Member State from parent,
      -- Annex 1/2 form/residence/tax, AND minimum 10% qualifying participation!
      let subQualOpt : Option Bool :=
        match f.subsidiaryInEuMemberStateArt24_5_a,
              f.subsidiaryInDifferentEuMemberStateFromParentArt24_1,
              f.subsidiaryAnnex1FormEuResidentNoThirdStateExitAnnex2TaxArt24_5_b,
              f.holdingPct with
        | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ => some false
        | _, _, _, some hp =>
            if decide (hp < 10) then some false
            else match f.subsidiaryInEuMemberStateArt24_5_a,
                       f.subsidiaryInDifferentEuMemberStateFromParentArt24_1,
                       f.subsidiaryAnnex1FormEuResidentNoThirdStateExitAnnex2TaxArt24_5_b with
            | some true, some true, some true => some true
            | _, _, _ => none
        | _, _, _, none => none
      let subQualOut : Art20_31BoolStatus :=
        match subQualOpt with | some true => .yes | some false => .no | none => .pendingEvidence
      let peAttributionFailed : Bool :=
        f.art24RecipientRoute == some .romanianPermanentEstablishmentOfEuParentArt24_1_b &&
        f.dividendAttributableToRomanianPermanentEstablishmentArt24_1_b == some false
      -- Art. 24(3): liquidation exclusion is scoped strictly to Art. 24 (qualifying liquidation income may still meet Art. 23(j))
      if f.isLiquidationDistributionArt24_3 == some true then
        { status := .excludedFromArt24LiquidationCheckArt23_j
        , isNonTaxable := .notApplicable
        , oneYearHoldingCompletionDay := .notApplicable
        , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .notApplicable
        , subsidiaryQualifiesArt24_5 := .notApplicable
        , exemptAmountLeiArt23_o := .notApplicable }
      else if f.dividendDeductibleAtSubsidiaryArt24_4 == some true then
        mkTaxable .notApplicable (.determined 0) subQualOut
      else if subQualOpt == some false then
        let oneYrOut : Art20_31DateStatus :=
          match f.holdingAcquisitionDay with | some acq => .determined (addCalendarYears acq 1) | none => .notApplicable
        mkTaxable oneYrOut (.determined 0) .no
      else if f.recipientMeetsArt24_1LegalFormResidenceAndCitWithoutOption == some false || peAttributionFailed || holdingBelow10 then
        let oneYrOut : Art20_31DateStatus :=
          match f.holdingAcquisitionDay with | some acq => .determined (addCalendarYears acq 1) | none => .notApplicable
        mkTaxable oneYrOut (.determined 0) subQualOut
      else
        -- Require explicit Art. 24(3)/(4) negative confirmation, different-Member-State, route-specific PE attribution,
        -- and uninterrupted >=10% holding confirmation since `holdingAcquisitionDay`!
        let peOk : Option Bool :=
          match f.art24RecipientRoute with
          | none => none
          | some .romanianParentArt24_1_a => some true
          | some .romanianPermanentEstablishmentOfEuParentArt24_1_b => f.dividendAttributableToRomanianPermanentEstablishmentArt24_1_b
        match f.isLiquidationDistributionArt24_3, f.dividendDeductibleAtSubsidiaryArt24_4,
              peOk, subQualOpt, f.recipientMeetsArt24_1LegalFormResidenceAndCitWithoutOption,
              f.holdingPct, f.holdingAcquisitionDay, f.holdingUninterruptedAtLeast10PctSinceStartDay,
              f.incomeRecognitionOrEventDay with
        | some false, some false, some true, some true, some true, some hp, some acq, some cont10, some ev =>
            let oneYrDay := addCalendarYears acq 1
            if decide (hp < 10) then
              mkTaxable (.determined oneYrDay) (.determined 0) .no
            else if cont10 && decide (oneYrDay ≤ ev) then
              { status := .nonTaxableImmediately, isNonTaxable := .yes
              , oneYearHoldingCompletionDay := .determined oneYrDay
              , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .determined 0
              , subsidiaryQualifiesArt24_5 := .yes
              , exemptAmountLeiArt23_o := .notApplicable }
            else
              -- Art. 24(2): < 1 continuous >=10% year at recognition -> initially taxable;
              -- retroactive adjustment based on ACTUAL CIT paid once continuous 1-year >=10% completes
              let oneYrDisp : Art20_31DateStatus := if cont10 then .determined oneYrDay else .notApplicable
              match f.oneYearHoldingLaterCompletedArt24_2 with
              | some false =>
                  mkTaxable oneYrDisp (.determined 0) .yes
              | none => mkArt23Err .needsEvidence [.inputFact "f_one_year_holding_later_completed_art24_2" []]
              | some true =>
                  match f.actualCitPaidOnDividendInRecognitionYearLeiArt24_2 with
                  | none => mkArt23Err .needsEvidence [.inputFact "f_actual_cit_paid_on_dividend_in_recognition_year_lei_art24_2_lei" []]
                  | some paidCit =>
                      { status := .initiallyTaxableRetroactiveExemptOn1YrCompletionArt24_2
                      , isNonTaxable := .yes
                      , oneYearHoldingCompletionDay := oneYrDisp
                      , retroactiveRectifyingReturnAndRefundLeiArt24_2 := .determined paidCit
                      , subsidiaryQualifiesArt24_5 := .yes
                      , exemptAmountLeiArt23_o := .notApplicable }
        | _, _, _, _, _, _, _, _, _ =>
            let m24 : List FactKey :=
              (if f.isLiquidationDistributionArt24_3.isNone then [.inputFact "f_is_liquidation_distribution_art24_3" []] else []) ++
              (if f.dividendDeductibleAtSubsidiaryArt24_4.isNone then [.inputFact "f_dividend_deductible_at_subsidiary_art24_4" []] else []) ++
              (if f.art24RecipientRoute.isNone then [.inputFact "f_art24_recipient_route" []] else []) ++
              (if f.art24RecipientRoute == some .romanianPermanentEstablishmentOfEuParentArt24_1_b &&
                  f.dividendAttributableToRomanianPermanentEstablishmentArt24_1_b.isNone then
                [.inputFact "f_dividend_attributable_to_romanian_permanent_establishment_art24_1_b" []] else []) ++
              (if f.subsidiaryInEuMemberStateArt24_5_a.isNone then [.inputFact "f_subsidiary_in_eu_member_state_art24_5_a" []] else []) ++
              (if f.subsidiaryInDifferentEuMemberStateFromParentArt24_1.isNone then [.inputFact "f_subsidiary_in_different_eu_member_state_from_parent_art24_1" []] else []) ++
              (if f.subsidiaryAnnex1FormEuResidentNoThirdStateExitAnnex2TaxArt24_5_b.isNone then
                [.inputFact "f_subsidiary_annex1_form_eu_resident_no_third_state_exit_annex2_tax_art24_5_b" []] else []) ++
              (if f.recipientMeetsArt24_1LegalFormResidenceAndCitWithoutOption.isNone then
                [.inputFact "f_recipient_meets_art24_1_legal_form_residence_and_cit_without_option" []] else []) ++
              missingHold
            mkArt23Err .needsEvidence m24

/-!
## 7. Fiscal Loss Recovery, Reorganizations, Micro History, Foreign PE & Liquidation (`Arts. 31(1)-(8)`)
-/

inductive Art31CheckKind where
  | combinedLossRecoveryAndCapArt31_1_7_8
  | reorganizationAndMicroHistoryTransferArt31_2_3
  | foreignPermanentEstablishmentLossScopeArt31_4
  | returningMicroLossRecoveryArt31_5
  | liquidationCollapsedRecoveryYearArt31_6
deriving DecidableEq, Repr

inductive Art31ReorganizationKind where
  | mergerOrTotalDivisionArt31_2
  | partialSpinOffArt31_2
  | microHistoryBeneficiaryArt31_3_a
  | microToMicroFormerCitArt31_3_b
  | microInheritedFromCitArt31_3_c
deriving DecidableEq, Repr

inductive Art31Status where
  | lossEligibleAndRecoveredOrAllocated
  | lossExpiredOutsideHorizon
  | excludedNotDeclaredOrNonPermanentEstablishmentAttributable
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art31LossFacts where
  checkKind : Art31CheckKind
  -- Art. 31(1), (7), (8): SEPARATE origin years for pre-2024 (7-yr) & >=2024 (5-yr) loss buckets
  establishedByCitReturnD101Art31_1_7 : Option Bool
  pre2024LossOriginYearArt31_7 : Option Nat := none
  post2024LossOriginYearArt31_1 : Option Nat := none
  recoveryYear : Option Nat
  positiveTaxableProfitLei : Option Rat
  pre2024RemainingLossLeiArt31_7 : Option Rat
  post2024RemainingLossLeiArt31_1 : Option Rat
  -- Art. 31(2)-(3) reorganization & micro history (incl. HG II pct. 33(4) independent branch & total transferred across beneficiaries)
  reorganizationKindArt31_2_3 : Option Art31ReorganizationKind
  isPartialSpinOff : Option Bool := none
  spinOffTransfersIndependentBranchHg33_4 : Option Bool := none
  transferorUnrecoveredLossLei : Option Rat
  transferredAssetsLei : Option Rat
  totalTransferredAssetsAllBeneficiariesLeiArt31_2 : Option Rat := none
  totalTransferorAssetsLei : Option Rat
  -- Art. 31(4) foreign legal person PE scope
  incomeAndExpensesAttributableToRoPermanentEstablishmentOrDesignatedPermanentEstablishmentArt31_4 : Option Bool
  -- Art. 31(5) returning microenterprise
  returnedToCitFromMicroArt31_5 : Option Bool
  returnToCitYearArt31_5 : Option Nat
  -- Art. 31(6) liquidation
  liquidationCommencementYearArt31_6 : Option Nat
  liquidationClosureYearArt31_6 : Option Nat
deriving DecidableEq, Repr

structure Art31LossResult where
  status : Art31Status
  statutoryHorizonYears : Option Nat
  effectiveElapsedRecoveryYears : Option Nat
  maxRecoverableAt70PctCapLei : Art20_31AmountStatus
  recoveredOrBeneficiaryLossLei : Art20_31AmountStatus
  survivingTransferorRetainedLossLeiArt31_2 : Art20_31AmountStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def mkArt31Err (st : Art31Status) (missing : List FactKey := []) : Art31LossResult :=
  let a : Art20_31AmountStatus := if st == .invalidInput then .notApplicable else .pendingEvidence
  { status := st, statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
  , maxRecoverableAt70PctCapLei := a, recoveredOrBeneficiaryLossLei := a
  , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable
  , missingFacts := missing }

/-- Shared recovery engine for `Arts. 31(1),(4),(5),(6),(7),(8)`:
    - Always verifies `establishedByCitReturnD101Art31_1_7` (`some false` -> excluded, `none` -> needsEvidence).
    - Requires explicit `pre2024RemainingLossLeiArt31_7` and `post2024RemainingLossLeiArt31_1` (NO silent `getD 0`).
    - Evaluates each loss bucket against its OWN statutory origin year & horizon (`< 2024` -> 7 yrs, `>= 2024` -> 5 yrs)
      in strict FIFO order (pre-2024 first, then post-2024) under the single cap.
    - Applies the 70% cap of the stored wording to every covered recovery year.
    - When `liqBounds = some (liqStartY, liqCloseY)`, collapses `[liqStartY + 1 .. liqCloseY]` into ONE single year. -/
private def evalArt31RecoveryCommon
    (f : Art31LossFacts)
    (effRecYear : Nat)
    (liqBounds : Option (Nat × Nat)) : Art31LossResult :=
  match f.establishedByCitReturnD101Art31_1_7 with
  | some false =>
      { status := .excludedNotDeclaredOrNonPermanentEstablishmentAttributable
      , statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
      , maxRecoverableAt70PctCapLei := .determined 0
      , recoveredOrBeneficiaryLossLei := .determined 0
      , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable }
  | none => mkArt31Err .needsEvidence [.inputFact "f_established_by_cit_return_d101_art31_1_7" []]
  | some true =>
      -- Validate any supplied bucket origin years up front (strictly requiring a subsequent recovery period, >=1 elapsed year!)
      let badPreYr : Bool :=
        match f.pre2024LossOriginYearArt31_7 with
        | none => false
        | some py =>
            2024 ≤ py || -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 15 (Art. 31(7))
            (match liqBounds with
             | some (ls, lc) => ls < py || lc ≤ py
             | none => effRecYear ≤ py)
      let badPostYr : Bool :=
        match f.post2024LossOriginYearArt31_1 with
        | none => false
        | some qy =>
            qy < 2024 || -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 15 (Art. 31(1))
            (match liqBounds with
             | some (ls, lc) => ls < qy || lc ≤ qy
             | none => effRecYear ≤ qy)
      if badPreYr || badPostYr then
        mkArt31Err .invalidInput
      else match f.positiveTaxableProfitLei, f.pre2024RemainingLossLeiArt31_7, f.post2024RemainingLossLeiArt31_1 with
      | some prof, some preL, some postL =>
          let needPreYr := decide (0 < preL) && f.pre2024LossOriginYearArt31_7.isNone
          let needPostYr := decide (0 < postL) && f.post2024LossOriginYearArt31_1.isNone
          if needPreYr || needPostYr then
            let mYrs : List FactKey :=
              (if needPreYr then [.inputFact "f_pre2024_loss_origin_year_art31_7_year" []] else []) ++
              (if needPostYr then [.inputFact "f_post2024_loss_origin_year_art31_1_year" []] else [])
            mkArt31Err .needsEvidence mYrs
          else
            let cap : Rat := prof * (70 : Rat) / 100
            let elapsedFor (origY : Nat) : Nat :=
              match liqBounds with
              | some (ls, lc) => (ls - origY) + (if lc > ls then 1 else 0)
              | none => effRecYear - origY
            let preElapsedOpt : Option Nat := f.pre2024LossOriginYearArt31_7.map elapsedFor
            let postElapsedOpt : Option Nat := f.post2024LossOriginYearArt31_1.map elapsedFor
            let preAvail : Rat :=
              match preElapsedOpt with
              | some el => if el ≤ 7 then preL else 0
              | none => 0
            let postAvail : Rat :=
              match postElapsedOpt with
              | some el => if el ≤ 5 then postL else 0
              | none => 0
            let hasPositivePre := decide (0 < preL)
            let hasPositivePost := decide (0 < postL)
            let (repHorizon, repElapsed) : Option Nat × Option Nat :=
              if decide (0 < preAvail) then (some 7, preElapsedOpt)
              else if decide (0 < postAvail) then (some 5, postElapsedOpt)
              else if hasPositivePre then (some 7, preElapsedOpt)
              else if hasPositivePost then (some 5, postElapsedOpt)
              else match preElapsedOpt, postElapsedOpt with
              | some el, _ => (some 7, some el)
              | none, some el => (some 5, some el)
              | none, none => (none, none)
            if (hasPositivePre || hasPositivePost) && decide (preAvail == 0) && decide (postAvail == 0) then
              { status := .lossExpiredOutsideHorizon
              , statutoryHorizonYears := repHorizon
              , effectiveElapsedRecoveryYears := repElapsed
              , maxRecoverableAt70PctCapLei := .determined cap
              , recoveredOrBeneficiaryLossLei := .determined 0
              , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable }
            else
              -- Strict FIFO: pre-2024 bucket first, then post-2024 bucket under remaining cap
              let recPre := RatUtil.minRat preAvail cap
              let remCap := RatUtil.clampNonneg (cap - recPre)
              let recPost := RatUtil.minRat postAvail remCap
              let recTotal := recPre + recPost
              { status := .lossEligibleAndRecoveredOrAllocated
              , statutoryHorizonYears := repHorizon
              , effectiveElapsedRecoveryYears := repElapsed
              , maxRecoverableAt70PctCapLei := .determined cap
              , recoveredOrBeneficiaryLossLei := .determined recTotal
              , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable }
      | _, _, _ =>
          let mAmts : List FactKey :=
            (if f.positiveTaxableProfitLei.isNone then [.inputFact "f_positive_taxable_profit_lei" []] else []) ++
            (if f.pre2024RemainingLossLeiArt31_7.isNone then [.inputFact "f_pre2024_remaining_loss_lei_art31_7_lei" []] else []) ++
            (if f.post2024RemainingLossLeiArt31_1.isNone then [.inputFact "f_post2024_remaining_loss_lei_art31_1_lei" []] else [])
          mkArt31Err .needsEvidence mAmts

/-- Evaluates `Arts. 31(1)-(7)` (consistent with protected `Art. 31(8)`) for a covered recovery year:
    - `(1),(7),(8)`: D101-established pre-2024 losses (`7-yr` horizon) & `>= 2024` losses (`5-yr` horizon)
      evaluated against their separate origin years in FIFO order under the single `70%` cap.
    - `(2),(3)`: Merger/total division & partial spin-off (`desprindere`) proportional asset allocation
      (including retained loss for surviving transferor under BOTH `(2)` and `(3)(a)-(c)`).
    - `(4)`: Foreign legal person PE-attributable / designated-PE aggregation restriction + D101 check.
    - `(5)`: Returning microenterprise recovery resumption from Title II return year + D101 check.
    - `(6)`: Liquidation collapse counting `[liqStart + 1 .. liqClose]` as ONE single recovery year + D101 check! -/
private def art31LossOutcome (f : Art31LossFacts) : Art31LossResult :=
  let badNeg : Bool :=
    (match f.positiveTaxableProfitLei with | some v => decide (v < 0) | none => false) ||
    (match f.pre2024RemainingLossLeiArt31_7 with | some v => decide (v < 0) | none => false) ||
    (match f.post2024RemainingLossLeiArt31_1 with | some v => decide (v < 0) | none => false) ||
    (match f.transferorUnrecoveredLossLei with | some v => decide (v < 0) | none => false) ||
    (match f.transferredAssetsLei with | some v => decide (v < 0) | none => false) ||
    (match f.totalTransferredAssetsAllBeneficiariesLeiArt31_2 with | some v => decide (v < 0) | none => false) ||
    (match f.totalTransferorAssetsLei with | some v => decide (v ≤ 0) | none => false)
  if badNeg then
    mkArt31Err .invalidInput
  else match f.checkKind with
  | .combinedLossRecoveryAndCapArt31_1_7_8 =>
      if f.establishedByCitReturnD101Art31_1_7 == some false then
        { status := .excludedNotDeclaredOrNonPermanentEstablishmentAttributable
        , statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
        , maxRecoverableAt70PctCapLei := .determined 0
        , recoveredOrBeneficiaryLossLei := .determined 0
        , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable }
      else match f.recoveryYear with
      | none =>
          let mRec : List FactKey :=
            if f.establishedByCitReturnD101Art31_1_7.isNone then
              [.inputFact "f_established_by_cit_return_d101_art31_1_7" []]
            else [.inputFact "f_recovery_year" []]
          mkArt31Err .needsEvidence mRec
      | some recY => evalArt31RecoveryCommon f recY none
  | .reorganizationAndMicroHistoryTransferArt31_2_3 =>
      match f.reorganizationKindArt31_2_3, f.transferorUnrecoveredLossLei, f.transferredAssetsLei, f.totalTransferorAssetsLei with
      | some rk, some loss, some trA, some totA =>
          let badTotalTr : Bool :=
            match f.totalTransferredAssetsAllBeneficiariesLeiArt31_2 with
            | some totTrA => decide (totTrA < trA) || decide (totA < totTrA)
            | none => false
          if decide (totA < trA) || badTotalTr then mkArt31Err .invalidInput
          else
            -- Check partial spin-off (`desprindere`) for both Art. 31(2) and Art. 31(3)(a)-(c)
            let spinOffCheck : Except Art31Status Bool :=
              match rk, f.isPartialSpinOff with
              | .mergerOrTotalDivisionArt31_2, some true => .error .invalidInput
              | .mergerOrTotalDivisionArt31_2, _ => .ok false
              | .partialSpinOffArt31_2, some false => .error .invalidInput
              | .partialSpinOffArt31_2, _ => .ok true
              | .microHistoryBeneficiaryArt31_3_a, some b
              | .microToMicroFormerCitArt31_3_b, some b
              | .microInheritedFromCitArt31_3_c, some b => .ok b
              | _, none => .error .needsEvidence
            match spinOffCheck with
            | .error .invalidInput => mkArt31Err .invalidInput
            | .error errSt => mkArt31Err errSt [.inputFact "f_is_partial_spin_off" []]
            | .ok false =>
                let share : Rat := trA / totA
                let benefLoss : Rat := loss * share
                { status := .lossEligibleAndRecoveredOrAllocated
                , statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
                , maxRecoverableAt70PctCapLei := .notApplicable
                , recoveredOrBeneficiaryLossLei := .determined benefLoss
                , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable }
            | .ok true =>
                -- HG II pct. 33(4): partial spin-off transfers loss ONLY if the spun-off patrimony forms an independent branch;
                -- otherwise 100% of the loss remains with the transferor!
                match f.spinOffTransfersIndependentBranchHg33_4 with
                | none => mkArt31Err .needsEvidence [.inputFact "f_spin_off_transfers_independent_branch_hg33_4" []]
                | some false =>
                    { status := .lossEligibleAndRecoveredOrAllocated
                    , statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
                    , maxRecoverableAt70PctCapLei := .notApplicable
                    , recoveredOrBeneficiaryLossLei := .determined 0
                    , survivingTransferorRetainedLossLeiArt31_2 := .determined loss }
                | some true =>
                    let share : Rat := trA / totA
                    let benefLoss : Rat := loss * share
                    let totTrUsed : Rat := f.totalTransferredAssetsAllBeneficiariesLeiArt31_2.getD trA
                    let allBenefLoss : Rat := loss * (totTrUsed / totA)
                    let retLoss : Art20_31AmountStatus := .determined (RatUtil.clampNonneg (loss - allBenefLoss))
                    { status := .lossEligibleAndRecoveredOrAllocated
                    , statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
                    , maxRecoverableAt70PctCapLei := .notApplicable
                    , recoveredOrBeneficiaryLossLei := .determined benefLoss
                    , survivingTransferorRetainedLossLeiArt31_2 := retLoss }
      | _, _, _, _ =>
          let isMicroRk : Bool :=
            f.reorganizationKindArt31_2_3 == some .microHistoryBeneficiaryArt31_3_a ||
            f.reorganizationKindArt31_2_3 == some .microToMicroFormerCitArt31_3_b ||
            f.reorganizationKindArt31_2_3 == some .microInheritedFromCitArt31_3_c
          let mReorg : List FactKey :=
            (if f.reorganizationKindArt31_2_3.isNone then [.inputFact "f_reorganization_kind_art31_2_3" []] else []) ++
            (if f.transferorUnrecoveredLossLei.isNone then [.inputFact "f_transferor_unrecovered_loss_lei" []] else []) ++
            (if f.transferredAssetsLei.isNone then [.inputFact "f_transferred_assets_lei" []] else []) ++
            (if f.totalTransferorAssetsLei.isNone then [.inputFact "f_total_transferor_assets_lei" []] else []) ++
            (if isMicroRk && f.isPartialSpinOff.isNone then [.inputFact "f_is_partial_spin_off" []] else []) ++
            (if (f.reorganizationKindArt31_2_3 == some .partialSpinOffArt31_2 || f.isPartialSpinOff == some true) &&
                f.spinOffTransfersIndependentBranchHg33_4.isNone then
              [.inputFact "f_spin_off_transfers_independent_branch_hg33_4" []] else [])
          mkArt31Err .needsEvidence mReorg
  | .foreignPermanentEstablishmentLossScopeArt31_4 =>
      match f.incomeAndExpensesAttributableToRoPermanentEstablishmentOrDesignatedPermanentEstablishmentArt31_4 with
      | some false =>
          { status := .excludedNotDeclaredOrNonPermanentEstablishmentAttributable
          , statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
          , maxRecoverableAt70PctCapLei := .determined 0
          , recoveredOrBeneficiaryLossLei := .determined 0
          , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable }
      | none => mkArt31Err .needsEvidence
          [.inputFact "f_income_and_expenses_attributable_to_ro_permanent_establishment_or_designated_permanent_establishment_art31_4" []]
      | some true =>
          if f.establishedByCitReturnD101Art31_1_7 == some false then
            { status := .excludedNotDeclaredOrNonPermanentEstablishmentAttributable
            , statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
            , maxRecoverableAt70PctCapLei := .determined 0
            , recoveredOrBeneficiaryLossLei := .determined 0
            , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable }
          else match f.recoveryYear with
          | none =>
              let mRec : List FactKey :=
                if f.establishedByCitReturnD101Art31_1_7.isNone then
                  [.inputFact "f_established_by_cit_return_d101_art31_1_7" []]
                else [.inputFact "f_recovery_year" []]
              mkArt31Err .needsEvidence mRec
          | some recY => evalArt31RecoveryCommon f recY none
  | .returningMicroLossRecoveryArt31_5 =>
      match f.returnedToCitFromMicroArt31_5 with
      | some false =>
          { status := .excludedNotDeclaredOrNonPermanentEstablishmentAttributable
          , statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
          , maxRecoverableAt70PctCapLei := .determined 0
          , recoveredOrBeneficiaryLossLei := .determined 0
          , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable }
      | none => mkArt31Err .needsEvidence [.inputFact "f_returned_to_cit_from_micro_art31_5" []]
      | some true =>
          if f.establishedByCitReturnD101Art31_1_7 == some false then
            { status := .excludedNotDeclaredOrNonPermanentEstablishmentAttributable
            , statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
            , maxRecoverableAt70PctCapLei := .determined 0
            , recoveredOrBeneficiaryLossLei := .determined 0
            , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable }
          else match f.returnToCitYearArt31_5, f.recoveryYear with
          | some retY, some recY =>
              if recY < retY then mkArt31Err .invalidInput
              else evalArt31RecoveryCommon f recY none
          | _, _ =>
              let mRet : List FactKey :=
                if f.establishedByCitReturnD101Art31_1_7.isNone then
                  [.inputFact "f_established_by_cit_return_d101_art31_1_7" []]
                else
                  (if f.returnToCitYearArt31_5.isNone then [.inputFact "f_return_to_cit_year_art31_5_year" []] else []) ++
                  (if f.recoveryYear.isNone then [.inputFact "f_recovery_year" []] else [])
              mkArt31Err .needsEvidence mRet
  | .liquidationCollapsedRecoveryYearArt31_6 =>
      if f.establishedByCitReturnD101Art31_1_7 == some false then
        { status := .excludedNotDeclaredOrNonPermanentEstablishmentAttributable
        , statutoryHorizonYears := none, effectiveElapsedRecoveryYears := none
        , maxRecoverableAt70PctCapLei := .determined 0
        , recoveredOrBeneficiaryLossLei := .determined 0
        , survivingTransferorRetainedLossLeiArt31_2 := .notApplicable }
      else match f.liquidationCommencementYearArt31_6, f.liquidationClosureYearArt31_6 with
      | some liqStartY, some liqCloseY =>
          if liqCloseY < liqStartY then mkArt31Err .invalidInput
          else evalArt31RecoveryCommon f liqCloseY (some (liqStartY, liqCloseY))
      | _, _ =>
          let mLiq : List FactKey :=
            if f.establishedByCitReturnD101Art31_1_7.isNone then
              [.inputFact "f_established_by_cit_return_d101_art31_1_7" []]
            else
              (if f.liquidationCommencementYearArt31_6.isNone then [.inputFact "f_liquidation_commencement_year_art31_6_year" []] else []) ++
              (if f.liquidationClosureYearArt31_6.isNone then [.inputFact "f_liquidation_closure_year_art31_6_year" []] else [])
          mkArt31Err .needsEvidence mLiq

/-- First recovery year whose `Art. 31` wording the corpus holds. An earlier recovery year is answered with
    `beforeCoverage`. -/
def art31FirstCoveredRecoveryYear : Nat := 2025

/-- The year whose profit recovers the loss: the closure year of a liquidation (`Art. 31(6)`), otherwise the
    stated recovery year. A transfer on reorganization (`Art. 31(2)-(3)`) recovers nothing in a year. -/
private def art31RecoveryYearOfCheck (f : Art31LossFacts) : Option Nat :=
  match f.checkKind with
  | .liquidationCollapsedRecoveryYearArt31_6 => f.liquidationClosureYearArt31_6
  | .reorganizationAndMicroHistoryTransferArt31_2_3 => none
  | _ => f.recoveryYear

/-- `Arts. 31(1)-(7)`: a recovery year before `art31FirstCoveredRecoveryYear` is before coverage, whatever the
    other facts say. Every other case is `art31LossOutcome`. -/
def evalArt31FiscalLossRecoveryAndSpecialRegimes (f : Art31LossFacts) : Verdict Art31LossResult :=
  match art31RecoveryYearOfCheck f with
  | some y =>
      if y < art31FirstCoveredRecoveryYear then
        .blocked (.beforeCoverage (ymd art31FirstCoveredRecoveryYear 1 1))
      else .value (art31LossOutcome f)
  | none => .value (art31LossOutcome f)

/-!
## 8. Universal Lean Proofs & Concrete Kernel Regressions
-/

/-- Universal invariant (`Art. 20^1(5)`): For any eligible R&D credit in a fiscal year commencing from
    `2026-01-01` with positive excess credit above remaining annual CIT/IMCA, Pillar 2 top-up/QDMTT
    (`Law 431/2023`) is ALWAYS barred from offset. -/
theorem art20s1_5_bars_pillar2_offset
    (exp grossTax fCredit art22 l566 spon spec : Rat)
    (fyStart fyEnd : Day)
    (eqDed : Bool)
    (h1 : ¬(exp < 0)) (h2 : ¬(grossTax < 0)) (h3 : ¬(fCredit < 0))
    (h4 : ¬(art22 < 0)) (h5 : ¬(l566 < 0)) (h6 : ¬(spon < 0)) (h7 : ¬(spec < 0))
    (hStart : ¬(fyStart < ymd 2026 1 1))
    (hRange : ¬(fyEnd < fyStart))
    (hLength : ¬(addCalendarYears fyStart 2 ≤ fyEnd + 1))
    (hEnd : ¬(fyEnd < ymd 2026 1 1))
    (hExcess : ¬ (RatUtil.clampNonneg (exp * (10 : Rat) / 100 -
      RatUtil.minRat (exp * (10 : Rat) / 100)
        (RatUtil.clampNonneg (grossTax - fCredit - art22 - l566 - spon - spec))) == 0)) :
    let res := evalArt20And20s1RdIncentivesAndTaxCredit {
      mode := .taxCredit10PctArt20s1
      researchCategoryArt20_3 := some .appliedResearchOrExperimentalDevelopment
      relevantToTaxpayerActivityArt20_3 := some true
      conductedInRoEuOrEeaAndUsableArt20_2 := some true
      stateAidCompliantArt20_2 := some true
      eligibleRdExpensesLei := some exp
      equipmentDedicatedToRdActivityArt20_1_b := some eqDed
      projectObjectivesAchieved := some false
      isFiscalGroupArt20s1_10 := some false
      allOptingMembersCommunicatedCreditArt20s1_10 := none
      isYearEndDeterminationArt20s1_4 := some true
      recordedInFiscalEvidenceRegisterArt20s1_3 := some true
      taxBasisArt20s1_4 := some .annualProfitTaxArt20s1_4_a
      grossAnnualTaxBeforeOrderedReductionsLei := some grossTax
      foreignTaxCreditLei := some fCredit
      art22ExemptCitLei := some art22
      law566ExemptCitLei := some l566
      sponsorshipAndPatronageLei := some spon
      otherSpecialLawDeductionsLei := some spec
      groupMemberArt18s1_11_1RdCreditOnImcaLei := none
      creditFiscalYearStartDayArt20s1 := some fyStart
      creditFiscalYearEndDayArt20s1_7 := some fyEnd
      offsetTargetArt20s1_5 := some .pillar2TopUpOrQdmttLaw431_2023Excluded
    }
    res.status = .offsetTargetExcludedArt20s1_5 ∧
    res.offsetTargetPermittedArt20s1_5 = .no := by
  simp [evalArt20And20s1RdIncentivesAndTaxCredit, h1, h2, h3, h4, h5, h6, h7, hStart, hRange, hLength, hEnd, hExcess]

/-- Universal invariant (`Art. 22(9)`): Superaccelerated depreciation (`Art. 28(8^1)`) is ALWAYS
    barred for reinvested-profit assets, even during the 2026 subgroup 2.1 / computer exception window. -/
theorem art22_9_bars_superaccelerated_always (f : Art22_22s1Facts)
    (hChk : f.checkKind = .investmentReliefAnd2026DepExceptionArt22_1_4_6_7_9_10)
    (hDep : f.depreciationChoiceArt22_9 = some .superacceleratedArt28_8_1)
    (h1 : match f.assetValueOrPartialStatementLei with | some v => ¬(v < 0) | none => True)
    (h2 : match f.priorRelievedProfitSameYearLeiArt22_3 with | some v => ¬(v < 0) | none => True)
    (h3 : match f.availableCumulativeCitLeiArt22_2 with | some v => ¬(v < 0) | none => True)
    (h4 : match f.dualEducationQualifyingSpendLeiArt22_1_1 with | some v => ¬(v < 0) | none => True)
    (h5 : match f.totalRelievedProfitYearLeiArt22_5 with | some v => ¬(v < 0) | none => True)
    (h6 : match f.legalReservePortionLeiArt22_5 with | some v => ¬(v < 0) | none => True)
    (h7 : match f.subscribedPaidShareCapitalLeiArt26_1_a with | some v => ¬(v < 0) | none => True)
    (h8 : match f.openingLegalReserveLeiArt26_1_a with | some v => ¬(v < 0) | none => True)
    (h9 : match f.originalExemptCitOnAssetLei with | some v => ¬(v < 0) | none => True)
    (hQ1 : match f.microToCitSwitchQuarter with | some q => ¬(q < 1 ∨ q > 4) | none => True)
    (hQ2 : match f.commissioningQuarter with | some q => ¬(q < 1 ∨ q > 4) | none => True) :
    (evalArt22ReinvestedProfitAndArt22s1Innovation f).status = .ineligibleAssetUsedNonNewOrDepreciationBarred ∧
    (evalArt22ReinvestedProfitAndArt22s1Innovation f).acceleratedDep2026ExceptionAppliesArt22_9 = .no := by
  unfold evalArt22ReinvestedProfitAndArt22s1Innovation
  have hb1 : (match f.assetValueOrPartialStatementLei with | some v => decide (v < 0) | none => false) = false := by
    cases h : f.assetValueOrPartialStatementLei <;> simp_all
  have hb2 : (match f.priorRelievedProfitSameYearLeiArt22_3 with | some v => decide (v < 0) | none => false) = false := by
    cases h : f.priorRelievedProfitSameYearLeiArt22_3 <;> simp_all
  have hb3 : (match f.availableCumulativeCitLeiArt22_2 with | some v => decide (v < 0) | none => false) = false := by
    cases h : f.availableCumulativeCitLeiArt22_2 <;> simp_all
  have hb4 : (match f.dualEducationQualifyingSpendLeiArt22_1_1 with | some v => decide (v < 0) | none => false) = false := by
    cases h : f.dualEducationQualifyingSpendLeiArt22_1_1 <;> simp_all
  have hb5 : (match f.totalRelievedProfitYearLeiArt22_5 with | some v => decide (v < 0) | none => false) = false := by
    cases h : f.totalRelievedProfitYearLeiArt22_5 <;> simp_all
  have hb6 : (match f.legalReservePortionLeiArt22_5 with | some v => decide (v < 0) | none => false) = false := by
    cases h : f.legalReservePortionLeiArt22_5 <;> simp_all
  have hb7 : (match f.subscribedPaidShareCapitalLeiArt26_1_a with | some v => decide (v < 0) | none => false) = false := by
    cases h : f.subscribedPaidShareCapitalLeiArt26_1_a <;> simp_all
  have hb8 : (match f.openingLegalReserveLeiArt26_1_a with | some v => decide (v < 0) | none => false) = false := by
    cases h : f.openingLegalReserveLeiArt26_1_a <;> simp_all
  have hb9 : (match f.originalExemptCitOnAssetLei with | some v => decide (v < 0) | none => false) = false := by
    cases h : f.originalExemptCitOnAssetLei <;> simp_all
  have hbq1 : (match f.microToCitSwitchQuarter with | some sq => decide (sq = 0) || decide (4 < sq) | none => false) = false := by
    cases h : f.microToCitSwitchQuarter with
    | none => rfl
    | some sq =>
        simp only [h] at hQ1
        have h1' : sq ≠ 0 := by omega
        have h2' : ¬(4 < sq) := by omega
        simp [h1', h2']
  have hbq2 : (match f.commissioningQuarter with | some cq => decide (cq = 0) || decide (4 < cq) | none => false) = false := by
    cases h : f.commissioningQuarter with
    | none => rfl
    | some cq =>
        simp only [h] at hQ2
        have h1' : cq ≠ 0 := by omega
        have h2' : ¬(4 < cq) := by omega
        simp [h1', h2']
  simp [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hbq1, hbq2, hChk, hDep]

/-- Universal invariant (`Art. 31(1),(6),(7)`): Liquidation closure in the same year as loss origin
    (`0` elapsed years) is ALWAYS rejected as `invalidInput`, never recovered! -/
theorem art31_6_same_year_liquidation_rejected
    (y : Nat) (prof postL : Rat)
    (hProf : ¬(prof < 0)) (hPost : ¬(postL < 0)) :
    (art31LossOutcome {
      checkKind := .liquidationCollapsedRecoveryYearArt31_6
      establishedByCitReturnD101Art31_1_7 := some true
      pre2024LossOriginYearArt31_7 := none
      post2024LossOriginYearArt31_1 := some y
      recoveryYear := none
      positiveTaxableProfitLei := some prof
      pre2024RemainingLossLeiArt31_7 := some 0
      post2024RemainingLossLeiArt31_1 := some postL
      reorganizationKindArt31_2_3 := none, transferorUnrecoveredLossLei := none
      transferredAssetsLei := none, totalTransferorAssetsLei := none
      incomeAndExpensesAttributableToRoPermanentEstablishmentOrDesignatedPermanentEstablishmentArt31_4 := none
      returnedToCitFromMicroArt31_5 := none, returnToCitYearArt31_5 := none
      liquidationCommencementYearArt31_6 := some y
      liquidationClosureYearArt31_6 := some y
    }).status = .invalidInput := by
  simp [art31LossOutcome, evalArt31RecoveryCommon, mkArt31Err, hProf, hPost]

/-- Universal invariant (`Art. 31(1),(7),(8)`): `RatUtil.minRat` strictly enforces the 70% taxable-profit ceiling. -/
theorem art31_recovery_bounded_by_70pct (avail prof : Rat) :
    RatUtil.minRat avail (prof * (70 : Rat) / 100) ≤ prof * (70 : Rat) / 100 := by
  exact RatUtil.minRat_le_right _ _

/-! ### Concrete Kernel Regressions -/

theorem art20s1_group_imca_4yr_window :
    -- Modified FY starting in 2026 (July 2026 - June 2027) -> 4-year prescription window July 2027 - June 2031!
    let res := evalArt20And20s1RdIncentivesAndTaxCredit
      { mode := .taxCredit10PctArt20s1
      , researchCategoryArt20_3 := some .appliedResearchOrExperimentalDevelopment
      , relevantToTaxpayerActivityArt20_3 := some true
      , conductedInRoEuOrEeaAndUsableArt20_2 := some true
      , stateAidCompliantArt20_2 := some true
      , eligibleRdExpensesLei := none
      , equipmentDedicatedToRdActivityArt20_1_b := some true
      , projectObjectivesAchieved := some false
      , isFiscalGroupArt20s1_10 := some true
      , allOptingMembersCommunicatedCreditArt20s1_10 := some true
      , groupCommunicatedMemberCreditsTotalLeiArt20s1_10 := some 200000
      , isYearEndDeterminationArt20s1_4 := some true
      , recordedInFiscalEvidenceRegisterArt20s1_3 := some true
      , taxBasisArt20s1_4 := some .annualImcaArt20s1_4_b
      , grossAnnualTaxBeforeOrderedReductionsLei := some 300000
      , foreignTaxCreditLei := some 50000
      , art22ExemptCitLei := none
      , law566ExemptCitLei := none
      , sponsorshipAndPatronageLei := some 70000
      , otherSpecialLawDeductionsLei := none
      , groupMemberArt18s1_11_1RdCreditOnImcaLei := some 60000
      , creditFiscalYearStartDayArt20s1 := some (ymd 2026 7 1)
      , creditFiscalYearEndDayArt20s1_7 := some (ymd 2027 6 30)
      , offsetTargetArt20s1_5 := some .citOrImcaArrears }
    res.status = .creditAppliedWithOffsetOrRefundWindow ∧
    res.rdDeductionOrGrossCreditLei = .determined 200000 ∧
    res.creditUtilizedAgainstTaxLei = .determined 120000 ∧
    res.excessCreditForOffsetOrRefundLei = .determined 80000 ∧
    res.prescriptionStartDayArt20s1_7 = .determined (ymd 2027 7 1) ∧
    res.prescriptionEndDayArt20s1_6_7 = .determined (ymd 2031 6 30) := by
  decide +kernel

theorem art21_inflation_dep_reduction_is_reserve_use :
    (evalArt21IfrsAndArt30Fiducie
      { domainKind := .ifrsAdjustmentArt21
      , ifrsItemKindArt21 := some .inflationCreditFixedAssetsOrLandArt21_a_1_2
      , maintainedInDistinctCreditAnalyticArt21_a_1 := some true
      , reducedByInflationAdjustedDepreciationArt21_a_2_i := some true
      , amountPreviouslyDeductedArt21_a_2 := some true
      , exemptUnderArt23Or24ForRevenueItemArt21_b_2 := none
      , deductibleUnderArt25Or26ForExpenseItemArt21_b_3 := none
      , settlorIsAlsoBeneficiaryArt30 := none
      , trusteeMaintainsSeparateAccountingAndQuarterlyStatementArt30_1_b := none
      , settlorCarryoverTaxValueLeiArt30_1_c := none }).treatment =
      .taxedOnReserveUseInclInflationDepReductionArt21_a_2_i := by
  decide +kernel

theorem art22_9_a_pre_modified_stub_barred_vs_modified_fiscal_year_allowed :
    let stub := evalArt22ReinvestedProfitAndArt22s1Innovation
      { checkKind := .investmentReliefAnd2026DepExceptionArt22_1_4_6_7_9_10
      , assetCategoryArt22_1 := some .subgroup2_1TechEquipment
      , producedOrAcquiredInclFinLeasingAndCommissionedInEconUse := some true
      , assetIsNewPerMethodologicalNormsArt22_7 := some true
      , isMultiYearPartialCommissioningWithWorkStatementsArt22_6 := some false
      , assetValueOrPartialStatementLei := some 100000
      , switchedFromMicroArt52InYearArt22_4 := some false
      , microToCitSwitchQuarter := none, commissioningQuarter := some 1
      , cumulativeGrossBookProfitLei := some 200000
      , priorRelievedProfitSameYearLeiArt22_3 := some 0
      , availableCumulativeCitLeiArt22_2 := some 30000
      , depreciationChoiceArt22_9 := some .acceleratedArt28_5_b
      , fiscalWindowKindArt22_9_10 := some .modifiedFiscalYearStartingInYearArt22_9_a
      , commissioningDay := some (ymd 2026 3 15)
      , modifiedFiscalYearStartDay := some (ymd 2026 4 1)
      , dualEducationQualifyingSpendLeiArt22_1_1 := none
      , totalRelievedProfitYearLeiArt22_5 := none, legalReservePortionLeiArt22_5 := none
      , yearEndAccountingProfitLeiArt22_5 := none, economicUsefulLifeMonths := none
      , monthsRetainedInPatrimony := none, disposalExceptionArt22_8 := none
      , theftJudicialProofHeldIfStolen := none, originalExemptCitOnAssetLei := none
      , exclusiveOg57InnovationRdActivityArt22s1 := none, stateAidCompliantArt22s1 := none
      , activityCommencementDayArt22s1 := none, evaluationDayArt22s1 := none }
    stub.status = .ineligibleAssetUsedNonNewOrDepreciationBarred ∧
    stub.acceleratedDep2026ExceptionAppliesArt22_9 = .no := by
  decide +kernel

theorem art24_2_retroactive_1yr_completion_refund :
    let res := evalArt23NonTaxableAndArt24EuDividends
      { checkKind := .art24EuParentSubsidiaryDividend
      , art23Category := none, issuerIsRoOrTreatyState := none
      , issuerPaysCitOrSimilarArt23_b := none
      , sellerResidentInNonTreatyStateSellingRoSharesArt23_i := none
      , litCRealizationEventOccurred := none
      , holdingPct := some 25
      , holdingAcquisitionDay := some (ymd 2025 10 1)
      , holdingUninterruptedAtLeast10PctSinceStartDay := some true
      , incomeRecognitionOrEventDay := some (ymd 2026 4 15)
      , oneYearHoldingLaterCompletedArt24_2 := some true
      , art24RecipientRoute := some .romanianParentArt24_1_a
      , subsidiaryInEuMemberStateArt24_5_a := some true
      , subsidiaryInDifferentEuMemberStateFromParentArt24_1 := some true
      , subsidiaryAnnex1FormEuResidentNoThirdStateExitAnnex2TaxArt24_5_b := some true
      , recipientMeetsArt24_1LegalFormResidenceAndCitWithoutOption := some true
      , isLiquidationDistributionArt24_3 := some false
      , dividendDeductibleAtSubsidiaryArt24_4 := some false
      , dividendGrossAmountLei := some 500000
      , actualCitPaidOnDividendInRecognitionYearLeiArt24_2 := some 80000 }
    res.status = .initiallyTaxableRetroactiveExemptOn1YrCompletionArt24_2 ∧
    res.oneYearHoldingCompletionDay = .determined (ymd 2026 10 1) ∧
    res.retroactiveRectifyingReturnAndRefundLeiArt24_2 = .determined 80000 := by
  decide +kernel

theorem art31_6_liquidation_collapses_years_to_one :
    let res := art31LossOutcome
      { checkKind := .liquidationCollapsedRecoveryYearArt31_6
      , establishedByCitReturnD101Art31_1_7 := some true
      , pre2024LossOriginYearArt31_7 := some 2020
      , post2024LossOriginYearArt31_1 := none
      , recoveryYear := none
      , positiveTaxableProfitLei := some 100000
      , pre2024RemainingLossLeiArt31_7 := some 80000
      , post2024RemainingLossLeiArt31_1 := some 0
      , reorganizationKindArt31_2_3 := none, transferorUnrecoveredLossLei := none
      , transferredAssetsLei := none, totalTransferorAssetsLei := none
      , incomeAndExpensesAttributableToRoPermanentEstablishmentOrDesignatedPermanentEstablishmentArt31_4 := none
      , returnedToCitFromMicroArt31_5 := none, returnToCitYearArt31_5 := none
      , liquidationCommencementYearArt31_6 := some 2025
      , liquidationClosureYearArt31_6 := some 2028 }
    res.status = .lossEligibleAndRecoveredOrAllocated ∧
    res.statutoryHorizonYears = some 7 ∧
    res.effectiveElapsedRecoveryYears = some 6 ∧
    res.recoveredOrBeneficiaryLossLei = .determined 70000 := by
  decide +kernel

/-- Kernel regressions closing ALL F1–F5 & M2 counterexamples from Audit #9 AND all 7 P1 groups from astra-2. -/
theorem art20_31_crossval_f1_to_f5_and_m2 :
    -- F1 Counterexample A: 2018 pre-2024 loss (50k) expired in 2026 (elapsed 8 > 7); only 2024 loss (10k) recovered!
    let f1a := art31LossOutcome {
      checkKind := .combinedLossRecoveryAndCapArt31_1_7_8
      establishedByCitReturnD101Art31_1_7 := some true
      pre2024LossOriginYearArt31_7 := some 2018, post2024LossOriginYearArt31_1 := some 2024
      recoveryYear := some 2026, positiveTaxableProfitLei := some 100000
      pre2024RemainingLossLeiArt31_7 := some 50000, post2024RemainingLossLeiArt31_1 := some 10000
      reorganizationKindArt31_2_3 := none, transferorUnrecoveredLossLei := none
      transferredAssetsLei := none, totalTransferorAssetsLei := none
      incomeAndExpensesAttributableToRoPermanentEstablishmentOrDesignatedPermanentEstablishmentArt31_4 := none
      returnedToCitFromMicroArt31_5 := none, returnToCitYearArt31_5 := none
      liquidationCommencementYearArt31_6 := none, liquidationClosureYearArt31_6 := none }
    -- F1 Counterexample B: 2024 loss (50k) in 2030 (elapsed 6 > 5) MUST expire (NOT granted 7-yr horizon)!
    let f1b := art31LossOutcome {
      checkKind := .combinedLossRecoveryAndCapArt31_1_7_8
      establishedByCitReturnD101Art31_1_7 := some true
      pre2024LossOriginYearArt31_7 := some 2023, post2024LossOriginYearArt31_1 := some 2024
      recoveryYear := some 2030, positiveTaxableProfitLei := some 100000
      pre2024RemainingLossLeiArt31_7 := some 0, post2024RemainingLossLeiArt31_1 := some 50000
      reorganizationKindArt31_2_3 := none, transferorUnrecoveredLossLei := none
      transferredAssetsLei := none, totalTransferorAssetsLei := none
      incomeAndExpensesAttributableToRoPermanentEstablishmentOrDesignatedPermanentEstablishmentArt31_4 := none
      returnedToCitFromMicroArt31_5 := none, returnToCitYearArt31_5 := none
      liquidationCommencementYearArt31_6 := none, liquidationClosureYearArt31_6 := none }
    -- F1 Counterexample C: a recovery year before 2025 is before coverage, whatever the loss.
    let f1c := evalArt31FiscalLossRecoveryAndSpecialRegimes {
      checkKind := .combinedLossRecoveryAndCapArt31_1_7_8
      establishedByCitReturnD101Art31_1_7 := some true
      pre2024LossOriginYearArt31_7 := some 2020, post2024LossOriginYearArt31_1 := none
      recoveryYear := some 2023, positiveTaxableProfitLei := some 100000
      pre2024RemainingLossLeiArt31_7 := some 100000, post2024RemainingLossLeiArt31_1 := some 0
      reorganizationKindArt31_2_3 := none, transferorUnrecoveredLossLei := none
      transferredAssetsLei := none, totalTransferorAssetsLei := none
      incomeAndExpensesAttributableToRoPermanentEstablishmentOrDesignatedPermanentEstablishmentArt31_4 := none
      returnedToCitFromMicroArt31_5 := none, returnToCitYearArt31_5 := none
      liquidationCommencementYearArt31_6 := none, liquidationClosureYearArt31_6 := none }
    -- F2 Bug 1 & M2: Destroyed/replaced asset documented by taxpayer -> NO recapture even with theftJudicialProof=false; 37-month exact half=18.5!
    let f2Fire := evalArt22ReinvestedProfitAndArt22s1Innovation {
      checkKind := .assetRetentionRecaptureArt22_8
      assetCategoryArt22_1 := none, producedOrAcquiredInclFinLeasingAndCommissionedInEconUse := none
      assetIsNewPerMethodologicalNormsArt22_7 := none, isMultiYearPartialCommissioningWithWorkStatementsArt22_6 := none
      assetValueOrPartialStatementLei := none, switchedFromMicroArt52InYearArt22_4 := none
      microToCitSwitchQuarter := none, commissioningQuarter := none, cumulativeGrossBookProfitLei := none
      priorRelievedProfitSameYearLeiArt22_3 := none, availableCumulativeCitLeiArt22_2 := none
      depreciationChoiceArt22_9 := none, fiscalWindowKindArt22_9_10 := none
      commissioningDay := none, modifiedFiscalYearStartDay := none, dualEducationQualifyingSpendLeiArt22_1_1 := none
      totalRelievedProfitYearLeiArt22_5 := none, legalReservePortionLeiArt22_5 := none
      yearEndAccountingProfitLeiArt22_5 := none, economicUsefulLifeMonths := some 37
      monthsRetainedInPatrimony := some 12, disposalExceptionArt22_8 := some .destroyedLostOrReplacedDefect_c
      disposalEventDocumentedByTaxpayerArt22_8_c := some true, theftJudicialProofHeldIfStolen := some false
      originalExemptCitOnAssetLei := some 16000, exclusiveOg57InnovationRdActivityArt22s1 := none
      stateAidCompliantArt22s1 := none, activityCommencementDayArt22s1 := none, evaluationDayArt22s1 := none }
    -- F3 Counterexample B: 50,000 credit fully utilized against 200,000 CIT (0 excess!) -> applies in full despite withholdingTaxExcluded!
    let f3Full := evalArt20And20s1RdIncentivesAndTaxCredit {
      mode := .taxCredit10PctArt20s1
      researchCategoryArt20_3 := some .appliedResearchOrExperimentalDevelopment
      relevantToTaxpayerActivityArt20_3 := some true, conductedInRoEuOrEeaAndUsableArt20_2 := some true
      stateAidCompliantArt20_2 := some true, eligibleRdExpensesLei := some 500000
      equipmentDedicatedToRdActivityArt20_1_b := some true, projectObjectivesAchieved := some true
      isFiscalGroupArt20s1_10 := some false, allOptingMembersCommunicatedCreditArt20s1_10 := none
      isYearEndDeterminationArt20s1_4 := some true, recordedInFiscalEvidenceRegisterArt20s1_3 := some true
      taxBasisArt20s1_4 := some .annualProfitTaxArt20s1_4_a
      grossAnnualTaxBeforeOrderedReductionsLei := some 200000
      foreignTaxCreditLei := some 0, art22ExemptCitLei := some 0, law566ExemptCitLei := some 0
      sponsorshipAndPatronageLei := some 0, otherSpecialLawDeductionsLei := some 0
      groupMemberArt18s1_11_1RdCreditOnImcaLei := none
      creditFiscalYearStartDayArt20s1 := some (ymd 2026 1 1)
      creditFiscalYearEndDayArt20s1_7 := some (ymd 2026 12 31)
      offsetTargetArt20s1_5 := some .withholdingTaxExcluded }
    -- F4 Bug 3: Art. 24(2) loss-year parent (0 CIT paid on dividend) -> 0 lei refund (NOT 80,000)!
    let f4Loss := evalArt23NonTaxableAndArt24EuDividends {
      checkKind := .art24EuParentSubsidiaryDividend
      art23Category := none, issuerIsRoOrTreatyState := none, issuerPaysCitOrSimilarArt23_b := none
      sellerResidentInNonTreatyStateSellingRoSharesArt23_i := none, litCRealizationEventOccurred := none
      holdingPct := some 25, holdingAcquisitionDay := some (ymd 2025 10 1)
      holdingUninterruptedAtLeast10PctSinceStartDay := some true
      incomeRecognitionOrEventDay := some (ymd 2026 4 15), oneYearHoldingLaterCompletedArt24_2 := some true
      art24RecipientRoute := some .romanianParentArt24_1_a, subsidiaryInEuMemberStateArt24_5_a := some true
      subsidiaryInDifferentEuMemberStateFromParentArt24_1 := some true
      subsidiaryAnnex1FormEuResidentNoThirdStateExitAnnex2TaxArt24_5_b := some true
      recipientMeetsArt24_1LegalFormResidenceAndCitWithoutOption := some true
      isLiquidationDistributionArt24_3 := some false, dividendDeductibleAtSubsidiaryArt24_4 := some false
      dividendGrossAmountLei := some 500000, actualCitPaidOnDividendInRecognitionYearLeiArt24_2 := some 0 }
    -- F5 Bug 1: Art. 21(a)(2)(i) does NOT fire when amountPreviouslyDeducted = false!
    let f5Ifrs := evalArt21IfrsAndArt30Fiducie {
      domainKind := .ifrsAdjustmentArt21
      ifrsItemKindArt21 := some .inflationCreditFixedAssetsOrLandArt21_a_1_2
      maintainedInDistinctCreditAnalyticArt21_a_1 := some true
      reducedByInflationAdjustedDepreciationArt21_a_2_i := some true
      amountPreviouslyDeductedArt21_a_2 := some false
      exemptUnderArt23Or24ForRevenueItemArt21_b_2 := none, deductibleUnderArt25Or26ForExpenseItemArt21_b_3 := none
      settlorIsAlsoBeneficiaryArt30 := none, trusteeMaintainsSeparateAccountingAndQuarterlyStatementArt30_1_b := none
      settlorCarryoverTaxValueLeiArt30_1_c := some (-100) }
    -- Astra-2 P1 #1: FY 2025-12-31 (`wrongYear`) & July 2025-June 2026 rejected as pre-commencement!
    let p1WrongYr := evalArt20And20s1RdIncentivesAndTaxCredit {
      mode := .taxCredit10PctArt20s1
      researchCategoryArt20_3 := some .appliedResearchOrExperimentalDevelopment
      relevantToTaxpayerActivityArt20_3 := some true, conductedInRoEuOrEeaAndUsableArt20_2 := some true
      stateAidCompliantArt20_2 := some true, eligibleRdExpensesLei := some 500000
      equipmentDedicatedToRdActivityArt20_1_b := some true, projectObjectivesAchieved := some true
      isFiscalGroupArt20s1_10 := some false, allOptingMembersCommunicatedCreditArt20s1_10 := none
      isYearEndDeterminationArt20s1_4 := some true, recordedInFiscalEvidenceRegisterArt20s1_3 := some true
      taxBasisArt20s1_4 := some .annualProfitTaxArt20s1_4_a
      grossAnnualTaxBeforeOrderedReductionsLei := some 35000
      foreignTaxCreditLei := some 0, art22ExemptCitLei := some 0, law566ExemptCitLei := some 0
      sponsorshipAndPatronageLei := some 0, otherSpecialLawDeductionsLei := some 0
      groupMemberArt18s1_11_1RdCreditOnImcaLei := none
      creditFiscalYearStartDayArt20s1 := none
      creditFiscalYearEndDayArt20s1_7 := some (ymd 2025 12 31)
      offsetTargetArt20s1_5 := some .directRefundCpf168 }
    -- Astra-2 P1 #4: reserveValid (100k relieved, 97k net profit, 100k gross profit, 5k legal reserve, 100k cap) -> 95k!
    let p1ResValid := evalArt22ReinvestedProfitAndArt22s1Innovation {
      checkKind := .yearEndReserveAllocationArt22_5
      assetCategoryArt22_1 := none, producedOrAcquiredInclFinLeasingAndCommissionedInEconUse := none
      assetIsNewPerMethodologicalNormsArt22_7 := none, isMultiYearPartialCommissioningWithWorkStatementsArt22_6 := none
      assetValueOrPartialStatementLei := none, switchedFromMicroArt52InYearArt22_4 := none
      microToCitSwitchQuarter := none, commissioningQuarter := none
      cumulativeGrossBookProfitLei := some 100000
      priorRelievedProfitSameYearLeiArt22_3 := none, availableCumulativeCitLeiArt22_2 := none
      depreciationChoiceArt22_9 := none, fiscalWindowKindArt22_9_10 := none
      commissioningDay := none, modifiedFiscalYearStartDay := none, dualEducationQualifyingSpendLeiArt22_1_1 := none
      totalRelievedProfitYearLeiArt22_5 := some 100000, legalReservePortionLeiArt22_5 := some 5000
      yearEndAccountingProfitLeiArt22_5 := some 97000, subscribedPaidShareCapitalLeiArt26_1_a := some 100000, openingLegalReserveLeiArt26_1_a := some 0
      economicUsefulLifeMonths := none, monthsRetainedInPatrimony := none, disposalExceptionArt22_8 := none
      theftJudicialProofHeldIfStolen := none, originalExemptCitOnAssetLei := none
      exclusiveOg57InnovationRdActivityArt22s1 := none, stateAidCompliantArt22s1 := none
      activityCommencementDayArt22s1 := none, evaluationDayArt22s1 := none }
    -- Astra-2 P1 #6: HG II pct. 33(4) non-independent spin-off leaves 0/100k; 2-beneficiary spin-off leaves 50k retained!
    let p1NonBranch := art31LossOutcome {
      checkKind := .reorganizationAndMicroHistoryTransferArt31_2_3
      establishedByCitReturnD101Art31_1_7 := none, recoveryYear := none
      positiveTaxableProfitLei := none, pre2024RemainingLossLeiArt31_7 := none, post2024RemainingLossLeiArt31_1 := none
      reorganizationKindArt31_2_3 := some .partialSpinOffArt31_2
      spinOffTransfersIndependentBranchHg33_4 := some false
      transferorUnrecoveredLossLei := some 100000, transferredAssetsLei := some 300000, totalTransferorAssetsLei := some 1000000
      incomeAndExpensesAttributableToRoPermanentEstablishmentOrDesignatedPermanentEstablishmentArt31_4 := none
      returnedToCitFromMicroArt31_5 := none, returnToCitYearArt31_5 := none
      liquidationCommencementYearArt31_6 := none, liquidationClosureYearArt31_6 := none }
    f1a.recoveredOrBeneficiaryLossLei = .determined 10000 ∧
    f1b.status = .lossExpiredOutsideHorizon ∧
    f1b.recoveredOrBeneficiaryLossLei = .determined 0 ∧
    f1c = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    f2Fire.status = .reliefOrComplianceApproved ∧
    f2Fire.requiredMinimumRetentionMonthsArt22_8 = some ((37 : Rat) / 2) ∧
    f3Full.status = .creditAppliedWithOffsetOrRefundWindow ∧
    f3Full.creditUtilizedAgainstTaxLei = .determined 50000 ∧
    f3Full.noRecalculationOnUnmetObjectives = .notApplicable ∧
    f4Loss.retroactiveRectifyingReturnAndRefundLeiArt24_2 = .determined 0 ∧
    f5Ifrs.treatment = .taxedConcomitantlyWithDepreciationOrDerecognitionArt21_a_2_ii ∧
    p1WrongYr.status = .ineligibleRdActivityOrCompliance ∧
    p1WrongYr.creditUtilizedAgainstTaxLei = .determined 0 ∧
    p1ResValid.status = .reliefOrComplianceApproved ∧
    p1ResValid.exemptProfitOrReserveLei = .determined 95000 ∧
    p1NonBranch.recoveredOrBeneficiaryLossLei = .determined 0 ∧
    p1NonBranch.survivingTransferorRetainedLossLeiArt31_2 = .determined 100000 := by
  decide +kernel

private def capitalReturn (laterBuyer : Bool) (limit : Option Rat) : Art23_24Status × Art20_31AmountStatus :=
  let r := evalArt23NonTaxableAndArt24EuDividends
    { checkKind := .art23NonTaxableIncome, art23Category := some .litO_shareCapitalReductionReturn
      issuerIsRoOrTreatyState := none, issuerPaysCitOrSimilarArt23_b := none
      sellerResidentInNonTreatyStateSellingRoSharesArt23_i := none, litCRealizationEventOccurred := none
      litOShareholderAcquiredSharesSubsequentlyHg12_6 := some laterBuyer
      litOReturnedAmountLeiHg12_6 := some 12000, litOContributedCapitalOrAcquisitionCostLeiHg12_6 := limit
      holdingPct := none, holdingAcquisitionDay := none, incomeRecognitionOrEventDay := none
      oneYearHoldingLaterCompletedArt24_2 := none, art24RecipientRoute := none
      subsidiaryInEuMemberStateArt24_5_a := none
      subsidiaryAnnex1FormEuResidentNoThirdStateExitAnnex2TaxArt24_5_b := none
      recipientMeetsArt24_1LegalFormResidenceAndCitWithoutOption := none
      isLiquidationDistributionArt24_3 := none, dividendDeductibleAtSubsidiaryArt24_4 := none
      dividendGrossAmountLei := none }
  (r.status, r.exemptAmountLeiArt23_o)

/-- HG II pct. 12(6): a share-capital return is exempt only up to own contributed capital or acquisition cost. -/
theorem art23_o_return_capped_for_every_shareholder :
    [capitalReturn false none, capitalReturn false (some 8000), capitalReturn false (some 12000),
     capitalReturn true none, capitalReturn true (some 8000)] =
    [(.needsEvidence, .notApplicable),
     (.partiallyNonTaxableUpToCostArt23_o_Hg12_6, .determined 8000),
     (.nonTaxableImmediately, .determined 12000),
     (.needsEvidence, .notApplicable),
     (.partiallyNonTaxableUpToCostArt23_o_Hg12_6, .determined 8000)] := by
  decide +kernel

private def oldAndNewLoss (originYear recoveryYear : Nat) (oldLoss newLoss : Rat) :
    Verdict (Art31Status × Art20_31AmountStatus) :=
  Core.Verdict.bind (evalArt31FiscalLossRecoveryAndSpecialRegimes
    { checkKind := .combinedLossRecoveryAndCapArt31_1_7_8, establishedByCitReturnD101Art31_1_7 := some true
      pre2024LossOriginYearArt31_7 := some originYear
      post2024LossOriginYearArt31_1 := if newLoss = 0 then none else some 2024
      recoveryYear := some recoveryYear, positiveTaxableProfitLei := some 100000
      pre2024RemainingLossLeiArt31_7 := some oldLoss, post2024RemainingLossLeiArt31_1 := some newLoss
      reorganizationKindArt31_2_3 := none, transferorUnrecoveredLossLei := none
      transferredAssetsLei := none, totalTransferorAssetsLei := none
      incomeAndExpensesAttributableToRoPermanentEstablishmentOrDesignatedPermanentEstablishmentArt31_4 := none
      returnedToCitFromMicroArt31_5 := none, returnToCitYearArt31_5 := none
      liquidationCommencementYearArt31_6 := none, liquidationClosureYearArt31_6 := none })
    fun r => .value (r.status, r.recoveredOrBeneficiaryLossLei)

/-- Art. 31(7): a 2015 loss has run out by every covered recovery year and never blocks a later loss; a recovery
    year before 2025 is before coverage. -/
theorem art31_7_loss_before_2016_runs_out_under_its_own_horizon :
    [oldAndNewLoss 2015 2022 10000 0, oldAndNewLoss 2015 2025 10000 0,
     oldAndNewLoss 2015 2026 10000 40000, oldAndNewLoss 2014 2015 10000 0] =
    [.blocked (.beforeCoverage (ymd 2025 1 1)),
     .value (.lossExpiredOutsideHorizon, .determined 0),
     .value (.lossEligibleAndRecoveredOrAllocated, .determined 40000),
     .blocked (.beforeCoverage (ymd 2025 1 1))] := by
  decide +kernel

private def yearEndReserve (legalReserve : Rat) (capital opening : Option Rat) : Art22Status × Art20_31AmountStatus :=
  let r := evalArt22ReinvestedProfitAndArt22s1Innovation
    { checkKind := .yearEndReserveAllocationArt22_5
      assetCategoryArt22_1 := none, producedOrAcquiredInclFinLeasingAndCommissionedInEconUse := none
      assetIsNewPerMethodologicalNormsArt22_7 := none, isMultiYearPartialCommissioningWithWorkStatementsArt22_6 := none
      assetValueOrPartialStatementLei := none, switchedFromMicroArt52InYearArt22_4 := none
      microToCitSwitchQuarter := none, commissioningQuarter := none, cumulativeGrossBookProfitLei := none
      priorRelievedProfitSameYearLeiArt22_3 := none, availableCumulativeCitLeiArt22_2 := none
      depreciationChoiceArt22_9 := none, fiscalWindowKindArt22_9_10 := none, commissioningDay := none
      modifiedFiscalYearStartDay := none, dualEducationQualifyingSpendLeiArt22_1_1 := none
      totalRelievedProfitYearLeiArt22_5 := some 100000, legalReservePortionLeiArt22_5 := some legalReserve
      yearEndAccountingProfitLeiArt22_5 := some 97000
      subscribedPaidShareCapitalLeiArt26_1_a := capital, openingLegalReserveLeiArt26_1_a := opening
      economicUsefulLifeMonths := none, monthsRetainedInPatrimony := none, disposalExceptionArt22_8 := none
      theftJudicialProofHeldIfStolen := none, originalExemptCitOnAssetLei := none
      exclusiveOg57InnovationRdActivityArt22s1 := none, stateAidCompliantArt22s1 := none
      activityCommencementDayArt22s1 := none, evaluationDayArt22s1 := none }
  (r.status, r.exemptProfitOrReserveLei)

/-- Art. 26(1)(a): once share capital is stated, a legal-reserve portion needs the existing reserve to prove headroom. -/
theorem art22_5_legal_reserve_headroom_needs_existing_reserve :
    [yearEndReserve 5000 (some 25000) none, yearEndReserve 5000 (some 25000) (some 0),
     yearEndReserve 5000 (some 25000) (some 1), yearEndReserve 0 (some 25000) none, yearEndReserve 5000 none none] =
    [(.needsEvidence, .pendingEvidence),
     (.reliefOrComplianceApproved, .determined 95000),
     (.invalidInput, .notApplicable),
     (.reliefOrComplianceApproved, .determined 97000),
     (.reliefOrComplianceApproved, .determined 95000)] := by
  decide +kernel

/-- Art. 22(4): fiscal quarters of a year starting 1 April, with dates before the year reported as 0. -/
theorem art22_4_fiscal_quarter_numbering :
    [ymd 2026 3 31, ymd 2026 4 1, ymd 2026 6 30, ymd 2026 7 1, ymd 2026 12 31, ymd 2027 1 1, ymd 2027 3 31].map
      (fiscalQuarterOf (ymd 2026 4 1)) = [0, 1, 1, 2, 3, 4, 4] := by
  decide +kernel

private def creditForFiscalYear (fiscalYearStart fiscalYearEnd : Day) : Art20RdStatus × Art20_31DateStatus :=
  let r := evalArt20And20s1RdIncentivesAndTaxCredit
    { mode := .taxCredit10PctArt20s1, researchCategoryArt20_3 := some .appliedResearchOrExperimentalDevelopment
      relevantToTaxpayerActivityArt20_3 := some true, conductedInRoEuOrEeaAndUsableArt20_2 := some true
      stateAidCompliantArt20_2 := some true, eligibleRdExpensesLei := some 500000
      equipmentDedicatedToRdActivityArt20_1_b := some false, projectObjectivesAchieved := some true
      isFiscalGroupArt20s1_10 := some false, allOptingMembersCommunicatedCreditArt20s1_10 := none
      isYearEndDeterminationArt20s1_4 := some true, recordedInFiscalEvidenceRegisterArt20s1_3 := some true
      taxBasisArt20s1_4 := some .annualProfitTaxArt20s1_4_a, grossAnnualTaxBeforeOrderedReductionsLei := some 35000
      foreignTaxCreditLei := some 0, art22ExemptCitLei := some 0, law566ExemptCitLei := some 0
      sponsorshipAndPatronageLei := some 0, otherSpecialLawDeductionsLei := some 0
      groupMemberArt18s1_11_1RdCreditOnImcaLei := none, creditFiscalYearStartDayArt20s1 := some fiscalYearStart
      creditFiscalYearEndDayArt20s1_7 := some fiscalYearEnd, offsetTargetArt20s1_5 := some .citOrImcaArrears }
  (r.status, r.prescriptionStartDayArt20s1_7)

/-- OUG 8/2026 Art. 10(2) and Art. 16(5): the credit needs a fiscal year that starts in 2026 or later and is shorter
    than two years. -/
theorem art20s1_fiscal_year_start_and_length :
    [creditForFiscalYear (ymd 2025 7 1) (ymd 2026 6 30), creditForFiscalYear (ymd 2026 7 1) (ymd 2027 6 30),
     creditForFiscalYear (ymd 2026 1 1) (ymd 2027 11 30), creditForFiscalYear (ymd 2026 1 1) (ymd 2027 12 31)] =
    [(.ineligibleRdActivityOrCompliance, .notApplicable),
     (.creditAppliedWithOffsetOrRefundWindow, .determined (ymd 2027 7 1)),
     (.creditAppliedWithOffsetOrRefundWindow, .determined (ymd 2027 12 1)),
     (.invalidInput, .notApplicable)] := by
  decide +kernel

private def modifiedYearMicroSwitch (switchQuarter statedQuarter : Nat) : Art22Status :=
  (evalArt22ReinvestedProfitAndArt22s1Innovation
    { checkKind := .investmentReliefAnd2026DepExceptionArt22_1_4_6_7_9_10
      assetCategoryArt22_1 := some .computersAndPeripheralsClass2_2_9
      producedOrAcquiredInclFinLeasingAndCommissionedInEconUse := some true
      assetIsNewPerMethodologicalNormsArt22_7 := some true
      isMultiYearPartialCommissioningWithWorkStatementsArt22_6 := some false
      assetValueOrPartialStatementLei := some 70000, switchedFromMicroArt52InYearArt22_4 := some true
      microToCitSwitchQuarter := some switchQuarter, commissioningQuarter := some statedQuarter
      cumulativeGrossBookProfitLei := some 500000, priorRelievedProfitSameYearLeiArt22_3 := some 0
      availableCumulativeCitLeiArt22_2 := some 96000
      depreciationChoiceArt22_9 := some .straightLineOrReducingBalance
      fiscalWindowKindArt22_9_10 := some .modifiedFiscalYearStartingInYearArt22_9_a
      commissioningDay := some (ymd 2026 5 15), modifiedFiscalYearStartDay := some (ymd 2026 4 1)
      dualEducationQualifyingSpendLeiArt22_1_1 := none, totalRelievedProfitYearLeiArt22_5 := none
      legalReservePortionLeiArt22_5 := none, yearEndAccountingProfitLeiArt22_5 := none
      economicUsefulLifeMonths := none, monthsRetainedInPatrimony := none, disposalExceptionArt22_8 := none
      theftJudicialProofHeldIfStolen := none, originalExemptCitOnAssetLei := none
      exclusiveOg57InnovationRdActivityArt22s1 := none, stateAidCompliantArt22s1 := none
      activityCommencementDayArt22s1 := none, evaluationDayArt22s1 := none }).status

/-- Art. 22(4): 15 May in a year starting 1 April is calendar quarter 2 or fiscal quarter 1, never 3 or 4. -/
theorem art22_4_stated_quarter_must_match_date :
    [modifiedYearMicroSwitch 3 4, modifiedYearMicroSwitch 3 3, modifiedYearMicroSwitch 3 2,
     modifiedYearMicroSwitch 2 2, modifiedYearMicroSwitch 1 1] =
    [.invalidInput, .invalidInput, .commissioningBeforeMicroSwitchQuarterExcludedArt22_4,
     .reliefOrComplianceApproved, .reliefOrComplianceApproved] := by
  decide +kernel

theorem art20_31_missing_facts_examples :
    (evalArt21IfrsAndArt30Fiducie {
      domainKind := .ifrsAdjustmentArt21, ifrsItemKindArt21 := none
      maintainedInDistinctCreditAnalyticArt21_a_1 := none
      reducedByInflationAdjustedDepreciationArt21_a_2_i := none
      amountPreviouslyDeductedArt21_a_2 := none
      exemptUnderArt23Or24ForRevenueItemArt21_b_2 := none
      deductibleUnderArt25Or26ForExpenseItemArt21_b_3 := none
      settlorIsAlsoBeneficiaryArt30 := none
      trusteeMaintainsSeparateAccountingAndQuarterlyStatementArt30_1_b := none
      settlorCarryoverTaxValueLeiArt30_1_c := none
    }).missingFacts = [.inputFact "f_ifrs_item_kind_art21" []] ∧
    (evalArt23NonTaxableAndArt24EuDividends {
      checkKind := .art23NonTaxableIncome, art23Category := none
      issuerIsRoOrTreatyState := none, issuerPaysCitOrSimilarArt23_b := none
      sellerResidentInNonTreatyStateSellingRoSharesArt23_i := none
      litCRealizationEventOccurred := none, holdingPct := none
      holdingAcquisitionDay := none, incomeRecognitionOrEventDay := none
      oneYearHoldingLaterCompletedArt24_2 := none, art24RecipientRoute := none
      subsidiaryInEuMemberStateArt24_5_a := none
      subsidiaryAnnex1FormEuResidentNoThirdStateExitAnnex2TaxArt24_5_b := none
      recipientMeetsArt24_1LegalFormResidenceAndCitWithoutOption := none
      isLiquidationDistributionArt24_3 := none, dividendDeductibleAtSubsidiaryArt24_4 := none
      dividendGrossAmountLei := none
    }).missingFacts = [.inputFact "f_art23_category" []] ∧
    (evalArt31FiscalLossRecoveryAndSpecialRegimes {
      checkKind := .combinedLossRecoveryAndCapArt31_1_7_8
      establishedByCitReturnD101Art31_1_7 := none, recoveryYear := some 2026
      positiveTaxableProfitLei := none, pre2024RemainingLossLeiArt31_7 := none
      post2024RemainingLossLeiArt31_1 := none, reorganizationKindArt31_2_3 := none
      transferorUnrecoveredLossLei := none, transferredAssetsLei := none
      totalTransferorAssetsLei := none
      incomeAndExpensesAttributableToRoPermanentEstablishmentOrDesignatedPermanentEstablishmentArt31_4 := none
      returnedToCitFromMicroArt31_5 := none, returnToCitYearArt31_5 := none
      liquidationCommencementYearArt31_6 := none, liquidationClosureYearArt31_6 := none
    }).map (·.missingFacts) = .value [.inputFact "f_established_by_cit_return_d101_art31_1_7" []] := by
  decide +kernel

end RoFiscal.Articles.Art20_31
