-- ABOUTME: Level 2 Gold formalization of Fiscal Code Arts. 135, 135^1, 135^2, 136, 137, 139, 139^1, 140, 141, 142, 144, 145, 147^1, 148 & 150 (Title V CAS).
-- ABOUTME: Covers Title V scope, min-wage selectors, foreign-income coordination, CAS taxpayers/payers & categories, salary/employer/special institutional bases, Art. 141/142 exemptions/exclusions, foreign board D212 duties, and Art. 148/150 annual bases & own-system exemptions.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T06
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Payroll

namespace RoFiscal.Articles.Art135_150_Cas

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (26 Active Title V Statutory Nodes in `T06`)

Pins all active statutory nodes across Fiscal Code Arts. 135, 135^1(1)-(3), 135^2, 136, 137(1)-(2),
138, 139(1),(4), 139^1, 140(1), 141, 142, 143(2), 144, 145(1)-(2), 147^1, 148(1)-(4), and 150(1)-(2)
against `RoFiscal.Generated.CF.T06.tree` using their exact `normalize_v1` SHA-256 digests from the
10 Dec 2026 Fiscal Code snapshot.
-/

/-- All 26 active Title V (`T06`) statutory nodes pinned for the CAS half (Arts. 135–150). -/
def art135_150_cas_cites : List Cite := [
  { art := 13500, para :=    0, textSha := 0xa7aa413808808c01baee497ddfe6dfb2138d8c971a6944309ed1ca1048d6cd8f }, -- Art. 135
  { art := 13501, para :=  100, textSha := 0x96751257627e02378f72bca770c1d8fe4a5c5e522cff289da9e5d56f03e12a67 }, -- Art. 135^1(1)
  { art := 13501, para :=  200, textSha := 0xe9daea07b63fd0a30c776e86af3877b3c66820dc31a974dd59ea30701d890ca7 }, -- Art. 135^1(2)
  { art := 13501, para :=  300, textSha := 0xebd4f9fb0b2ad0f7537f293e9fbf33300490463bc651f8ca399110f5593f7ee2 }, -- Art. 135^1(3)
  { art := 13502, para :=    0, textSha := 0xd84427f95296dcb254fd30a8878fdef1b5316b4c96d50526a785a43caec388bc }, -- Art. 135^2
  { art := 13600, para :=    0, textSha := 0xdf6017c4e5a3229c15debbf657975c0f9b0053aeb96851ef997719e595418d49 }, -- Art. 136
  { art := 13700, para :=  100, textSha := 0xe09244d51ed79cb4436dd199747611dfec0f7f55b9fe02ddd61b5042a5b35d4d }, -- Art. 137(1)
  { art := 13700, para :=  200, textSha := 0xfab26534e3426bfebf4828b4d18ca1210619c8cd92c2ec44ff9d186e12e4e56f }, -- Art. 137(2)
  { art := 13800, para :=    0, textSha := 0xc50ccfa322b72cc2c1405ebc2183a0d0576db99919b34907025ebb5e59e4bf4b }, -- Art. 138
  { art := 13900, para :=  100, textSha := 0xfa3e60e6c370ce31cc01f3cd71be4b55ee494df6342d6303e707d7e697c43df0 }, -- Art. 139(1)
  { art := 13900, para :=  400, textSha := 0x27e0c048969224d149875e30b7e86e2a6ad7218b0832d8677e14672b4e820085 }, -- Art. 139(4)
  { art := 13901, para :=    0, textSha := 0x324ed8af2695a6381d189d7faf0e3c99908d12889abe334461f814ccedc9c933 }, -- Art. 139^1
  { art := 14000, para :=  100, textSha := 0x1606d7f3aeab539931070303f198fcdf7278b1ed58c3d2ae7be5a06c1a748eb0 }, -- Art. 140(1)
  { art := 14100, para :=    0, textSha := 0x309aa3bb4a57bc37c08e72a2728032d05b2d7d41c321de92df1100de8cbd72ae }, -- Art. 141
  { art := 14200, para :=    0, textSha := 0xfa77d34e0363ac868439329063e90608998e1df87a709de67725cc2ff7874a69 }, -- Art. 142
  { art := 14300, para :=  200, textSha := 0x7110ac7accf0099fbf01e41a12c5cf8d8fd8f15d9855a3621bd31b58b8b75dfc }, -- Art. 143(2)
  { art := 14400, para :=    0, textSha := 0xf70e16478a1ae0c72768285a1dd91a4b2295876bdbac1caf99f58bcda9837bd2 }, -- Art. 144
  { art := 14500, para :=  100, textSha := 0x64dd9dc29793bbf27aeea6146198dc458256f6f982e320c9fc76997907e584a2 }, -- Art. 145(1)
  { art := 14500, para :=  200, textSha := 0x909aa6272c1b0a34fd1256d8d848a2fa208fc4e020521a1e5dd2630b646a5668 }, -- Art. 145(2)
  { art := 14701, para :=    0, textSha := 0x198ff3166c17e4222c36fdef0c50283dfb78253e5db71dc2f1b8e2b564f51150 }, -- Art. 147^1
  { art := 14800, para :=  100, textSha := 0x3ae2db3fd80b833396e5414a42913d79a87074352b55ce85f5438f1e5a59bb95 }, -- Art. 148(1)
  { art := 14800, para :=  200, textSha := 0x8cbf942f8f36837af0e689576763cb64e95d708594c990f837926853afda35ee }, -- Art. 148(2)
  { art := 14800, para :=  300, textSha := 0x7e4f2e880837307edde8b618e9fc960d759da8986be92fc08d40747524beccb3 }, -- Art. 148(3)
  { art := 14800, para :=  400, textSha := 0x5e30e03e1e5c4ea0663c4d713ea65e841e00e1bba549046746327b0f82b56cc7 }, -- Art. 148(4)
  { art := 15000, para :=  100, textSha := 0x95c8087ffc644ce70b9a11f190cf6e2449eb1dca77a3a715008bc0345aa69cc8 }, -- Art. 150(1)
  { art := 15000, para :=  200, textSha := 0x59fe03cb8b8cd4c5838622a7422211d5a23dbc27839a13cc2fe9e7a2eac8b16b }  -- Art. 150(2)
]

/-- Check that a pinned `Cite` exists, is active, and matches its SHA-256 digest in `T06.tree`. -/
def citeMatchesT06 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T06.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Every pinned Art. 135–150 node exists, is active, and matches its SHA-256 in `T06.tree`. -/
theorem art135_150_cas_cites_fresh :
    art135_150_cas_cites.length = 26 ∧
    art135_150_cas_cites.all citeMatchesT06 = true := by
  decide +kernel

/-- Negative control: flipping a single bit in ANY of the 26 pinned digests fails immediately. -/
theorem art135_150_cas_cites_mutation_detected :
    art135_150_cas_cites.all (fun c => !citeMatchesT06 { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Shared Statutory Constants and Typed Outcomes
-/

/-- Art. 138 lit. a): 25% standard individual CAS rate. -/
def art135StandardCasRate : Rate := { num := 25, den := 100, den_pos := by omega }

/-- Every stored step of the CAS rate of `Art. 138 lit. a)` equals `art135StandardCasRate`, the rate the
    rules of this module compute with and report as `casRatePct = some 25`. A step with another rate makes
    this fail, and the rules then need the rate of each tax year. -/
theorem art135_cas_rate_steps_match_standard_rate :
    RoFiscal.Parameters.Payroll.casEmployeeRate.steps.all
      (fun step => step.value.toRat == art135StandardCasRate.toRat) = true := by
  decide +kernel

/-- Art. 138 lit. b): 4% employer CAS rate for deosebite working conditions. -/
def art135EmployerParticularRate : Rate := { num := 4, den := 100, den_pos := by omega }

/-- Art. 138 lit. c): 8% employer CAS rate for speciale working conditions only. -/
def art135EmployerSpecialRate : Rate := { num := 8, den := 100, den_pos := by omega }

/-- Art. 136 lit. b): maximum presence days in any 12 consecutive months for digital-nomad exclusion. -/
def art136DigitalNomadMaxDays : Nat := 183

/-- Art. 137(1) lit. b): maximum installed renewable power in hundredths of kW (`27.00 kW`). -/
def art137ProsumerMaxKwHundredths : Nat := 2700

/-- Art. 142 lit. b): 300 lei per-person per-occasion gift exemption ceiling in bani. -/
def art142GiftOccasionCapBani : Nat := 30000

/-- Art. 143(2) & Art. 145(2) & Art. 146(6): 5x BASS average gross salary monthly ceiling multiplier. -/
def art145BassCeilingMult : Nat := 5

/-- Art. 145(1) lit. b) & Art. 145(2): 3x lowest national gross minimum wage ceiling for accompanying spouse. -/
def art145SpouseMinimumWageMult : Nat := 3

/-- Art. 145(1) lit. c): diplomatic/consular training suspension threshold (`> 90` calendar days). -/
def art145DiplomaticTrainingMinDays : Nat := 90

/-- Art. 148(1)-(4): annual CAS threshold multipliers (12 and 24 January-1 minimum wages). -/
def art148LowerThresholdMult : Nat := 12
def art148UpperThresholdMult : Nat := 24

/-- Typed boolean outcome separating `yes`, `no`, `notApplicable`, and `unresolved`. -/
inductive Art135CasTriStatus where
  | yes
  | no
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Minimum of a non-empty list of natural numbers. -/
def listMinNat : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl min x)

private theorem foldl_min_le_init (xs : List Nat) (acc : Nat) :
    xs.foldl min acc ≤ acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons y ys ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (ih (min acc y)) (Nat.min_le_left acc y)

private theorem foldl_min_le_mem (xs : List Nat) (acc : Nat) {z : Nat} (hz : z ∈ xs) :
    xs.foldl min acc ≤ z := by
  induction xs generalizing acc with
  | nil => cases hz
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact Nat.le_trans (foldl_min_le_init ys (min acc z)) (Nat.min_le_right acc z)
      · exact ih (min acc y) hmem

/-- Universal invariant: `listMinNat` returns a value `≤` every element in the list. -/
theorem listMinNat_le_all (xs : List Nat) (m : Nat) (hm : listMinNat xs = some m)
    {z : Nat} (hz : z ∈ xs) : m ≤ z := by
  cases xs with
  | nil => simp [listMinNat] at hm
  | cons y ys =>
      simp only [listMinNat, Option.some.injEq] at hm
      subst hm
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact foldl_min_le_init ys z
      · exact foldl_min_le_mem ys y hmem

/-!
## 3. Arts. 135, 135^1(1)-(3) & 135^2 — Title V Scope, Minimum-Wage Selectors & Foreign-Income Coordination
-/

/-- Contribution type under Art. 2(2) / Art. 135. -/
inductive Art135ContributionKind where
  | casPublicPension
  | cassHealthInsurance
  | camWorkInsurance
  | nonTitleVContributionOrTax
deriving DecidableEq, Repr

/-- Purpose / target article for minimum-wage selection under Art. 135^1(1)-(3). -/
inductive Art135MinimumWagePurpose where
  | generalDefinitionArt135_1_1
  | lowestConcurrentArt145SpouseCap
  | lowestConcurrentArt146PartTimeFloor
  | lowestConcurrentArt157_1SuspensionBase
  | annualJan1Art148CasThresholds
  | annualJan1Art151CasAnnual
  | annualJan1Art170CassThresholds
  | annualJan1Art174CassIndependent
  | annualJan1Art174_1CassOtherIncome
  | foreignIncomeRoutingArt135_2
deriving DecidableEq, Repr

/-- Nature of foreign-source income routed under Art. 135^2. -/
inductive Art135ForeignIncomeNature where
  | notApplicableDomestic
  | foreignSalaryOrAssimilated
  | foreignBoardOrManagementArt139_1
  | foreignIndependentOrSports
  | foreignIntellectualProperty
  | foreignPassiveOrNonCasCategory
deriving DecidableEq, Repr

/-- Target Romanian Title V category rule identified under Art. 135^2. -/
inductive Art135ForeignRoutingRule where
  | salaryRulesArt139_146_147
  | foreignBoardRulesArt139_1_146_12_147_1
  | independentAnnualRulesArt148_151
  | intellectualPropertyRulesArt148_150_151
  | nonCasCategoryCheckCassOnly
  | excludedBySocialSecurityCoordination
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- True iff 1 January of `year` lies before the first stored national minimum wage. -/
def isBeforeWageCoverage (year : Nat) : Bool :=
  decide (ymd year 1 1 < RoFiscal.Parameters.Payroll.minimumGrossWage.earliest.first)

/-- Blocker for a year whose 1 January lies before the first stored national minimum wage. -/
def beforeWageCoverage : Blocker :=
  .beforeCoverage RoFiscal.Parameters.Payroll.minimumGrossWage.earliest.first

/-- Annual 1 January national gross minimum wage in bani (`Art. 135^1(3)`), read from the dated
    wage schedule. Returns `none` before the schedule starts. -/
def evalJan1MinimumWageBani (year : Nat) : Option Nat :=
  match RoFiscal.Parameters.Payroll.minimumGrossWage.on (ymd year 1 1) with
  | .inForce wage _ => some wage
  | _ => none

/-- On 1 January of both 2025 and 2026 the wage in force is the `4,050 lei` (`405,000 bani`) of
    `HG nr. 1506/2024`. -/
theorem jan1MinimumWageBani_eq (year : Nat) (hyear : year = 2025 ∨ year = 2026) :
    evalJan1MinimumWageBani year = some 405000 := by
  rcases hyear with rfl | rfl <;> decide +kernel

/-- A tax year whose 1 January lies before the first stored CAS rate of `Art. 138 lit. a)` has no stored
    rate: the answer is `beforeCoverage` with that rate's first day. -/
def evalCasYearCovered (year : Nat) : Verdict Unit :=
  Core.Verdict.map (fun _ => ()) (RoFiscal.Parameters.Payroll.casEmployeeRate.eval (ymd year 1 1))

/-- Outcome status for `evalArt135TitleVScopeAndMinimumWage`. -/
inductive Art135ScopeStatus where
  | determined
  | outsideTitleVScope
  | invalidMinimumWageInputs
  | needsNormativeActApprovalConfirmation
  | needsConcurrentMinWagesList
  | needsSpecificWagePurpose
  | needsJan1HgMinimumWageForYear
  | needsForeignIncomeNature
  | needsSocialSecurityCoordinationCheck
deriving DecidableEq, Repr

/-- Inputs for `evalArt135TitleVScopeAndMinimumWage` (`Arts. 135, 135^1(1)-(3), 135^2`). -/
structure Art135ScopeFacts where
  contributionKind : Art135ContributionKind
  purpose : Art135MinimumWagePurpose
  taxYear : Nat
  approvedByHgOrNormativeAct : Option Bool
  approvedByGovernmentDecisionHg : Option Bool
  concurrentMinWagesBani : List Nat
  statutoryExceptionOverrideBani : Option Nat
  suppliedJan1HgMinimumWageBani : Option Nat
  foreignIncomeNature : Art135ForeignIncomeNature
  roSocialSecurityCoordinationApplies : Option Bool
deriving DecidableEq, Repr

/-- Result for `evalArt135TitleVScopeAndMinimumWage`. -/
structure Art135ScopeResult where
  status : Art135ScopeStatus
  isMandatoryTitleVContribution : Art135CasTriStatus
  selectedMinimumWageBani : Option Nat
  statutoryOverrideApplied : Art135CasTriStatus
  jan1RuleIgnoresMidYearChanges : Art135CasTriStatus
  foreignRoutingRule : Art135ForeignRoutingRule
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art135ScopeMissingFacts (f : Art135ScopeFacts)
    (st : Art135ScopeStatus) : List FactKey :=
  match st with
  | .needsNormativeActApprovalConfirmation =>
      let isAnnual := match f.purpose with
        | .annualJan1Art148CasThresholds
        | .annualJan1Art151CasAnnual
        | .annualJan1Art170CassThresholds
        | .annualJan1Art174CassIndependent
        | .annualJan1Art174_1CassOtherIncome => true
        | _ => false
      if isAnnual then
        if f.approvedByGovernmentDecisionHg.isNone
        then [.inputFact "f_approved_by_government_decision_hg" []] else []
      else
        if f.approvedByHgOrNormativeAct.isNone
        then [.inputFact "f_approved_by_hg_or_normative_act" []] else []
  | .needsSpecificWagePurpose => [.inputFact "f_purpose" []]
  | .needsConcurrentMinWagesList =>
      if f.concurrentMinWagesBani.isEmpty
      then [.inputFact "f_concurrent_min_wages_lei" []] else []
  | .needsForeignIncomeNature =>
      if f.foreignIncomeNature == .notApplicableDomestic
      then [.inputFact "f_foreign_income_nature" []] else []
  | .needsJan1HgMinimumWageForYear =>
      if f.suppliedJan1HgMinimumWageBani.isNone
      then [.inputFact "f_supplied_jan1_hg_minimum_wage_lei" []] else []
  | .needsSocialSecurityCoordinationCheck =>
      if f.roSocialSecurityCoordinationApplies.isNone
      then [.inputFact "f_ro_social_security_coordination_applies" []] else []
  | _ => []

/-- Arts. 135, 135^1(1)-(3) & 135^2:
    - Art. 135 confirms Art. 2(2) CAS, CASS, and CAM as mandatory social contributions under Title V.
    - Art. 135^1(1) validates national gross minimum wage approved by Government Decision (HG) or other normative act.
    - Art. 135^1(2) selects the lowest concurrent national minimum wage across all three statutory articles
      (`Art. 145`, `Art. 146`, `Art. 157^1`), honoring an explicit statutory override when law provides otherwise.
    - Art. 135^1(3) selects the 1 January HG national minimum wage across all five annual articles
      (`Art. 148`, `Art. 151`, `Art. 170`, `Art. 174`, `Art. 174^1`), ignoring mid-year changes (the stored
      wage in force on 1 January; a wage the user gives stands in where no stored wage is in force).
    - A tax year whose 1 January lies before the first stored minimum wage is answered with `beforeCoverage`.
    - Art. 135^2 routes foreign-source income to its category-specific Title V rules subject to EU social security
      coordination regulations and bilateral social security agreements to which Romania is a party. -/
def evalArt135TitleVScopeAndMinimumWage (f : Art135ScopeFacts) : Verdict Art135ScopeResult :=
  let isMand : Art135CasTriStatus :=
    match f.contributionKind with
    | .nonTitleVContributionOrTax => .no
    | _ => .yes
  let mk (st : Art135ScopeStatus) (mw : Option Nat := none)
      (ovr : Art135CasTriStatus := .notApplicable)
      (jan1Ign : Art135CasTriStatus := .notApplicable)
      (fr : Art135ForeignRoutingRule := .notApplicable) : Art135ScopeResult := {
    status := st
    isMandatoryTitleVContribution := isMand
    selectedMinimumWageBani := mw
    statutoryOverrideApplied := ovr
    jan1RuleIgnoresMidYearChanges := jan1Ign
    foreignRoutingRule := fr
    missingFacts := art135ScopeMissingFacts f st
  }
  if f.contributionKind == .nonTitleVContributionOrTax then
    .value (mk .outsideTitleVScope)
  else if isBeforeWageCoverage f.taxYear then
    .blocked beforeWageCoverage
  else
    .value <|
    match f.purpose with
    | .generalDefinitionArt135_1_1 =>
        match f.approvedByHgOrNormativeAct with
        | none => mk .needsNormativeActApprovalConfirmation
        | some false => mk .invalidMinimumWageInputs
        | some true =>
            if f.concurrentMinWagesBani.any (fun w => w == 0) then
              mk .invalidMinimumWageInputs
            else
              -- The definition alone supplies no rule for choosing between different wages.
              match f.concurrentMinWagesBani with
              | [] => mk .needsConcurrentMinWagesList
              | w :: rest =>
                  if rest.all (· == w) then mk .determined (some w)
                  else mk .needsSpecificWagePurpose
    | .lowestConcurrentArt145SpouseCap
    | .lowestConcurrentArt146PartTimeFloor
    | .lowestConcurrentArt157_1SuspensionBase =>
        match f.statutoryExceptionOverrideBani with
        | some ov =>
            if ov == 0 then mk .invalidMinimumWageInputs
            else mk .determined (some ov) .yes .notApplicable
        | none =>
            match f.approvedByHgOrNormativeAct with
            | none => mk .needsNormativeActApprovalConfirmation
            | some false => mk .invalidMinimumWageInputs
            | some true =>
                if f.concurrentMinWagesBani.isEmpty then
                  mk .needsConcurrentMinWagesList
                else if f.concurrentMinWagesBani.any (fun w => w == 0) then
                  mk .invalidMinimumWageInputs
                else
                  mk .determined (listMinNat f.concurrentMinWagesBani) .no .notApplicable
    | .annualJan1Art148CasThresholds
    | .annualJan1Art151CasAnnual
    | .annualJan1Art170CassThresholds
    | .annualJan1Art174CassIndependent
    | .annualJan1Art174_1CassOtherIncome =>
        -- Jan 1 HG minimum wage of the tax year, from the dated wage schedule (`4,050 lei` for 2025 & 2026).
        match evalJan1MinimumWageBani f.taxYear with
        | some mw =>
            if f.approvedByGovernmentDecisionHg == some false ||
                f.suppliedJan1HgMinimumWageBani.any (· != mw) then
              mk .invalidMinimumWageInputs none .notApplicable .yes
            else mk .determined (some mw) .notApplicable .yes
        | none =>
            match f.approvedByGovernmentDecisionHg with
            | none => mk .needsNormativeActApprovalConfirmation none .notApplicable .yes
            | some false => mk .invalidMinimumWageInputs none .notApplicable .yes
            | some true =>
                match f.suppliedJan1HgMinimumWageBani with
                | none => mk .needsJan1HgMinimumWageForYear none .notApplicable .yes
                | some 0 => mk .invalidMinimumWageInputs none .notApplicable .yes
                | some mw => mk .determined (some mw) .notApplicable .yes
    | .foreignIncomeRoutingArt135_2 =>
        match f.foreignIncomeNature with
        | .notApplicableDomestic => mk .needsForeignIncomeNature none .notApplicable .notApplicable .unresolved
        | nat =>
            match f.roSocialSecurityCoordinationApplies with
            | none => mk .needsSocialSecurityCoordinationCheck none .notApplicable .notApplicable .unresolved
            | some false =>
                mk .determined none .notApplicable .notApplicable .excludedBySocialSecurityCoordination
            | some true =>
                let target : Art135ForeignRoutingRule :=
                  match nat with
                  | .foreignSalaryOrAssimilated => .salaryRulesArt139_146_147
                  | .foreignBoardOrManagementArt139_1 => .foreignBoardRulesArt139_1_146_12_147_1
                  | .foreignIndependentOrSports => .independentAnnualRulesArt148_151
                  | .foreignIntellectualProperty => .intellectualPropertyRulesArt148_150_151
                  | .foreignPassiveOrNonCasCategory => .nonCasCategoryCheckCassOnly
                  | .notApplicableDomestic => .unresolved
                mk .determined none .notApplicable .notApplicable target

/-!
## 4. Arts. 136 & 137(1)-(2) — CAS Taxpayers/Payers, Income Categories, Prosumer Exclusion & Art. 60 Preservation
-/

/-- All six taxpayer/payer categories under Art. 136 lit. a)-f). -/
inductive Art136EntityCategory where
  | residentIndividualLitA
  | nonResidentIndividualLitB
  | employerOrAssimilatedLitC
  | anofmUnemploymentBudgetLitD
  | cnasOug158SicknessLitE
  | sendingUnitMissionAbroadLitF
deriving DecidableEq, Repr

/-- True iff `cat` is an individual contributor (`lit. a)-b)`). -/
private def Art136EntityCategory.isIndividual : Art136EntityCategory → Bool
  | .residentIndividualLitA | .nonResidentIndividualLitB => true
  | _ => false

/-- Income categories under Art. 137(1) lit. a), b), b^1), c), d) plus out-of-scope categories. -/
inductive Art137IncomeCategory where
  | salaryOrAssimilatedLitA
  | independentActivityOrdinaryLitB
  | independentProsumerElectricitySaleLitB
  | intellectualPropertyOrdinaryLitB1
  | intellectualPropertyArt72_3SpecialLitB1
  | unemploymentAllowanceLitC
  | sicknessInsuranceAllowanceLitD
  | otherIncomeOutsideArt137_1
deriving DecidableEq, Repr

/-- Role classification in the public pension system under Art. 136. -/
inductive Art136CasRole where
  | individualCasTaxpayer
  | employerOrInstitutionalCasPayer
  | excludedFromCasTaxpayerStatus
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for `evalArt136And137CasTaxpayerAndScope`. -/
inductive Art136_137Status where
  | inCasScope
  | inCasScopeDespiteArt60PitExemption
  | excludedDigitalNomadUpTo183DaysLitB
  | excludedByInternationalCoordination
  | excludedNoRomanianDeclarationObligation
  | excludedProsumerUpTo27kWNonOug44
  | excludedArt72_3SpecialIp
  | outsideArt137_1IncomeCategories
  | needsCoordinationCheck
  | needsDigitalNomadDetails
  | needsRomanianDeclarationObligationCheck
  | needsProsumerQualificationDetails
  | invalidDaysPresentExceedsYear
  | incompatiblePayerAndIncome
deriving DecidableEq, Repr

/-- Inputs for `evalArt136And137CasTaxpayerAndScope` (`Arts. 136, 137(1), 137(2)`). -/
structure Art136_137Facts where
  entityCategory : Art136EntityCategory
  incomeCategory : Art137IncomeCategory
  taxYear : Nat
  roSocialSecurityCoordinationApplies : Option Bool
  hasRomanianDeclarationObligation : Option Bool
  isDigitalNomadOug194 : Option Bool
  daysPresentInRoLast12Months : Option Nat
  prosumerOrganizedUnderOug44 : Option Bool
  prosumerHasSupplyContract : Option Bool
  prosumerInstalledPowerKwHundredths : Option Nat
  isArt60PitExempt : Bool
deriving DecidableEq, Repr

/-- Result for `evalArt136And137CasTaxpayerAndScope`. -/
structure Art136_137Result where
  status : Art136_137Status
  casRole : Art136CasRole
  isArt136ContributorOrPayer : Art135CasTriStatus
  incomeSubjectToCasArt137 : Art135CasTriStatus
  digitalNomadExcluded : Art135CasTriStatus
  prosumerExcluded : Art135CasTriStatus
  art60PitExemptionPreservesCas : Art135CasTriStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art136_137MissingFacts (f : Art136_137Facts)
    (st : Art136_137Status) : List FactKey :=
  match st with
  | .needsCoordinationCheck =>
      if f.roSocialSecurityCoordinationApplies.isNone
      then [.inputFact "f_ro_social_security_coordination_applies" []] else []
  | .needsDigitalNomadDetails =>
      if f.isDigitalNomadOug194.isNone then [.inputFact "f_is_digital_nomad_oug194" []]
      else if f.daysPresentInRoLast12Months.isNone then [.inputFact "f_days_present_in_ro_last12_months" []]
      else []
  | .needsRomanianDeclarationObligationCheck =>
      if f.hasRomanianDeclarationObligation.isNone
      then [.inputFact "f_has_romanian_declaration_obligation" []] else []
  | .needsProsumerQualificationDetails =>
      (if f.prosumerOrganizedUnderOug44.isNone then [.inputFact "f_prosumer_organized_under_oug44" []] else []) ++
      (if f.prosumerHasSupplyContract.isNone then [.inputFact "f_prosumer_has_supply_contract" []] else []) ++
      (if f.prosumerInstalledPowerKwHundredths.isNone then [.inputFact "f_prosumer_installed_power_kw_hundredths" []] else [])
  | _ => []

/-- Arts. 136 & 137(1)-(2):
    - Classifies ALL 6 taxpayer/payer categories under Art. 136 (`lit. a)-f)`), including the OUG 194/2002
      Art. 2(n^4) digital-nomad exclusion (`≤ 183` days in any 12 consecutive months ending in the calendar year)
      for `lit. b)`.
    - Evaluates ALL 5 statutory income categories under Art. 137(1) (`lit. a)`, `lit. b)` with exact non-OUG 44/2008
      + supply-contract + `≤ 27.00 kW` prosumer exclusion, `lit. b^1)` with `Art. 72(3)` special-IP exclusion,
      `lit. c)` unemployment, `lit. d)` sickness), gated on Romanian declaration obligation and EU/bilateral
      social security coordination.
    - Explicitly preserves CAS across EVERY Art. 137(1) category when the individual is PIT-exempt under Art. 60
      (`Art. 137(2)`), without waiving statutory exemptions under Arts. 141 or 150. -/
def evalArt136And137CasTaxpayerAndScope (f : Art136_137Facts) : Verdict Art136_137Result :=
  let mk (st : Art136_137Status) (role : Art136CasRole)
      (is136 subj dig pros art60 : Art135CasTriStatus) : Art136_137Result := {
    status := st
    casRole := role
    isArt136ContributorOrPayer := is136
    incomeSubjectToCasArt137 := subj
    digitalNomadExcluded := dig
    prosumerExcluded := pros
    art60PitExemptionPreservesCas := art60
    missingFacts := art136_137MissingFacts f st
  }
  Core.Verdict.bind (evalCasYearCovered f.taxYear) fun _ =>
    .value <|
    -- Step 1: Art. 136 taxpayer / payer classification + coordination & digital nomad gate.
    let roleCheck : Except Art136_137Result Art136CasRole :=
      match f.roSocialSecurityCoordinationApplies with
      | none =>
          .error (mk .needsCoordinationCheck .unresolved .unresolved .unresolved .unresolved .unresolved .unresolved)
      | some false =>
          .error (mk .excludedByInternationalCoordination .excludedFromCasTaxpayerStatus .no .no .notApplicable .notApplicable .notApplicable)
      | some true =>
          if !f.entityCategory.isIndividual then
            .ok .employerOrInstitutionalCasPayer
          else
            match f.entityCategory with
            | .residentIndividualLitA => .ok .individualCasTaxpayer
            | .nonResidentIndividualLitB =>
                match f.isDigitalNomadOug194 with
                | none =>
                    .error (mk .needsDigitalNomadDetails .unresolved .unresolved .unresolved .unresolved .unresolved .unresolved)
                | some false => .ok .individualCasTaxpayer
                | some true =>
                    match f.daysPresentInRoLast12Months with
                    | none =>
                        .error (mk .needsDigitalNomadDetails .unresolved .unresolved .unresolved .unresolved .unresolved .unresolved)
                    | some days =>
                        -- N2: Sanity-check presence day count (cannot exceed 366 days in 12 consecutive months)!
                        if days > 366 then
                          .error (mk .invalidDaysPresentExceedsYear .unresolved .unresolved .unresolved .unresolved .unresolved .unresolved)
                        else if days ≤ art136DigitalNomadMaxDays then
                          .error (mk .excludedDigitalNomadUpTo183DaysLitB .excludedFromCasTaxpayerStatus .no .no .yes .notApplicable .notApplicable)
                        else
                          .ok .individualCasTaxpayer
            | _ => .ok .employerOrInstitutionalCasPayer
    match roleCheck with
    | .error errRes => errRes
    | .ok role =>
        let digOut : Art135CasTriStatus :=
          if f.entityCategory == .nonResidentIndividualLitB then .no else .notApplicable
        -- N5: Statutory Romanian public institutions (ANOFM lit. d), CNAS lit. e)) hold D112 duties by law
        -- and do not need an individual foreign-declaration prompt when `hasRomanianDeclarationObligation` is omitted!
        let isInstitutionalPublicPayer : Bool :=
          f.entityCategory == .anofmUnemploymentBudgetLitD ||
          f.entityCategory == .cnasOug158SicknessLitE
        let evalDeclGate (prosOut : Art135CasTriStatus) : Art136_137Result :=
          match f.hasRomanianDeclarationObligation with
          | none =>
              if isInstitutionalPublicPayer then
                let st := if f.isArt60PitExempt then .inCasScopeDespiteArt60PitExemption else .inCasScope
                let a60 := if f.isArt60PitExempt then .yes else .notApplicable
                mk st role .yes .yes digOut prosOut a60
              else
                mk .needsRomanianDeclarationObligationCheck role .yes .unresolved digOut prosOut .unresolved
          | some false => mk .excludedNoRomanianDeclarationObligation role .yes .no digOut prosOut .notApplicable
          | some true =>
              let st := if f.isArt60PitExempt then .inCasScopeDespiteArt60PitExemption else .inCasScope
              let a60 := if f.isArt60PitExempt then .yes else .notApplicable
              mk st role .yes .yes digOut prosOut a60
        -- A payer acting under one of Art. 136(c)-(f) must be assessed in that capacity.
        -- ANOFM also pays sickness allowances charged to the unemployment budget.
        let compatible := match f.entityCategory with
          | .residentIndividualLitA | .nonResidentIndividualLitB => true
          | .employerOrAssimilatedLitC =>
              f.incomeCategory == .salaryOrAssimilatedLitA || f.incomeCategory == .sicknessInsuranceAllowanceLitD
          | .anofmUnemploymentBudgetLitD =>
              f.incomeCategory == .unemploymentAllowanceLitC || f.incomeCategory == .sicknessInsuranceAllowanceLitD
          | .cnasOug158SicknessLitE => f.incomeCategory == .sicknessInsuranceAllowanceLitD
          | .sendingUnitMissionAbroadLitF => f.incomeCategory == .salaryOrAssimilatedLitA
        match f.incomeCategory, compatible with
        | .otherIncomeOutsideArt137_1, _ =>
            mk .outsideArt137_1IncomeCategories role .yes .no digOut .notApplicable .notApplicable
        | _, false =>
            mk .incompatiblePayerAndIncome .unresolved .unresolved .unresolved digOut .notApplicable .notApplicable
        | .intellectualPropertyArt72_3SpecialLitB1, true =>
            mk .excludedArt72_3SpecialIp role .yes .no digOut .notApplicable .notApplicable
        | .independentProsumerElectricitySaleLitB, true =>
            -- N5: Any conclusive disqualifier (`organizedUnderOug44 = true`, `hasSupplyContract = false`,
            -- OR `installedPower > 27.00 kW`) immediately defeats the non-OUG 44 prosumer carve-out without over-asking!
            let kwExceeds27 : Bool :=
              match f.prosumerInstalledPowerKwHundredths with
              | some kwH => kwH > art137ProsumerMaxKwHundredths
              | none => false
            if f.prosumerOrganizedUnderOug44 == some true ||
               f.prosumerHasSupplyContract == some false ||
               kwExceeds27 then
              evalDeclGate .no
            else
              match f.prosumerOrganizedUnderOug44, f.prosumerHasSupplyContract, f.prosumerInstalledPowerKwHundredths with
              | some false, some true, some kwH =>
                  if kwH ≤ art137ProsumerMaxKwHundredths then
                    mk .excludedProsumerUpTo27kWNonOug44 role .yes .no digOut .yes .notApplicable
                  else
                    evalDeclGate .no
              | _, _, _ =>
                  mk .needsProsumerQualificationDetails role .yes .unresolved digOut .unresolved .unresolved
        | _, true =>
            evalDeclGate .notApplicable

/-!
## 5. Arts. 139(1), 139(4) & 140(1) — Monthly Salary/Assimilated CAS Base, Art. 139(4) Invariance & Employer Aggregation
-/

/-- The exempt part of a minimum-wage salary, for a calculation that takes the amount as a stated fact. -/
inductive StatedExemptAmount where
  | applies (exactBani : Rat)
  | needsAmount
  | aboveMaximum
deriving DecidableEq, Repr

/-- `OUG 156/2024 Art. LXVI`, `OUG 89/2025 Art. III` and `OUG 54/2026 Art. 60` leave a fixed monthly part of a
    minimum-wage salary without income tax, CAS, CASS and CAM: "Prin derogare de la prevederile art. 78, art. 139
    alin. (1), art. 140, art. 157 alin. (1) și ale art. 220^4 alin. (1)". Its conditions are decided by the payslip
    calculation (`Calculations.Payslip.evalNonTaxableSlice`), and the calculations of one charge take its exact result as
    `statedExactBani`, a fraction of a ban for a part of the month. `grossExactBani` is the pay under the employment
    contract, of which `uncountedExactBani` may be meal vouchers, holiday vouchers or the food allowance, which do not
    count towards the gross limit. On `days`, the days on which the salary month may begin:
    - an unstated amount is asked while the counted pay may be within the highest gross limit, and is `0` above it;
    - a stated amount is refused above the highest exempt amount or above the gross pay. Gross pay above the limit does
      not refuse it, because all of the excess may be uncounted pay;
    - without an exempt amount in force, as from `2028-01-01`, nothing is asked and only `0` is accepted. -/
def statedExemptAmount (days : List Day) (statedExactBani : Option Rat) (grossExactBani : Rat)
    (uncountedExactBani : Rat := 0) : StatedExemptAmount :=
  let highest (s : Schedule (Option Nat)) : Nat := (days.map fun d => ((s.stepOn d).value).getD 0).foldl max 0
  let maximum := highest RoFiscal.Parameters.Payroll.minimumWageExemptAmount
  let grossLimit := highest RoFiscal.Parameters.Payroll.minimumWageExemptAmountGrossLimit
  match statedExactBani with
  | some amount =>
      if 0 ≤ amount ∧ amount ≤ (maximum : Rat) ∧ amount ≤ grossExactBani then .applies amount else .aboveMaximum
  | none =>
      if 0 < grossLimit ∧ 0 < grossExactBani ∧ grossExactBani - uncountedExactBani ≤ (grossLimit : Rat) then .needsAmount
      else .applies 0

/-- Every day on which the exempt amount changes, for a calculation that does not know the month of the salary. -/
def exemptAmountStepDays : List Day := RoFiscal.Parameters.Payroll.minimumWageExemptAmount.steps.map (·.first)

set_option synthInstance.maxSize 1024 in
/-- On both sides of each date and limit: `200 lei` and a gross of `4,600 lei` in June 2027, `100 lei` and `4,800 lei` in
    July 2027, nothing in January 2028. Without a month the highest amounts of all periods decide, `300 lei` and
    `4,800 lei`. Pay outside the limit keeps the question open, and a fraction of a ban is accepted. -/
theorem statedExemptAmount_by_day :
    let june := [ymd 2027 6 1]
    let july := [ymd 2027 7 1]
    let january := [ymd 2028 1 1]
    statedExemptAmount june (some 20000) 432500 = .applies 20000 ∧
    statedExemptAmount june (some 20001) 432500 = .aboveMaximum ∧
    statedExemptAmount july (some 10000) 432500 = .applies 10000 ∧
    statedExemptAmount july (some 20000) 432500 = .aboveMaximum ∧
    statedExemptAmount january (some 10000) 432500 = .aboveMaximum ∧
    statedExemptAmount january (some 0) 432500 = .applies 0 ∧
    statedExemptAmount june none 460000 = .needsAmount ∧
    statedExemptAmount june none 460001 = .applies 0 ∧
    statedExemptAmount july none 480000 = .needsAmount ∧
    statedExemptAmount july none 480001 = .applies 0 ∧
    statedExemptAmount january none 432500 = .applies 0 ∧
    statedExemptAmount june none 0 = .applies 0 ∧
    statedExemptAmount june none 500000 40000 = .needsAmount ∧
    statedExemptAmount june none 500000 39999 = .applies 0 ∧
    statedExemptAmount january none 432500 432500 = .applies 0 ∧
    statedExemptAmount june (some (200000 / 23)) 188696 = .applies (200000 / 23) ∧
    statedExemptAmount june (some (-1)) 432500 = .aboveMaximum ∧
    statedExemptAmount june (some 20000) 19999 = .aboveMaximum ∧
    statedExemptAmount exemptAmountStepDays (some 30000) 405000 = .applies 30000 ∧
    statedExemptAmount exemptAmountStepDays (some 30001) 405000 = .aboveMaximum ∧
    statedExemptAmount exemptAmountStepDays none 480000 = .needsAmount ∧
    statedExemptAmount exemptAmountStepDays none 480001 = .applies 0 := by
  decide +kernel

/-- Working conditions category under Art. 138 & Art. 140(1). -/
inductive Art140WorkingConditions where
  | normalConditions
  | particularConditions4Pct
  | specialConditions8Pct
  | otherConditions0Pct
deriving DecidableEq, Repr

/-- Delegation / business-travel regime under Art. 139(1) lit. j)-m) & Art. 142 lit. g)-j). -/
inductive Art139DelegationKind where
  | none
  | employeeDomesticLitJ1
  | employeeAbroadLitJ2
  | foreignEmployeeInRomaniaLitK
  | adminDirectorDomesticLitL1
  | adminDirectorAbroadLitL2
  | foreignAdminDirectorInRomaniaLitM
deriving DecidableEq, Repr

/-- One employee's monthly gross CAS base entry for employer-level Art. 140(1) aggregation. -/
structure Art140EmployeeBaseEntry where
  workingConditions : Art140WorkingConditions
  monthlyArt139BaseBani : Nat
  exemptUnderArt141 : Bool
deriving DecidableEq, Repr

/-- Outcome status for `evalArt139And140SalaryAndEmployerCasBase`. -/
inductive Art139_140Status where
  | calculated
  | exemptUnderArt141
  | excludedBySocialSecurityCoordination
  | needsCoordinationCheck
  | needsDelegationKind
  | needsDelegationParameters
  | invalidIncomeMonth
  | outsideStandardWorkCalendar
  | needsTravelDurationOver12hCheck
  | invalidWorkingDaysInMonth
  | invalidTravelDaysInMonth
  | needsMinimumWageExemptAmount
  | invalidMinimumWageExemptAmount
deriving DecidableEq, Repr

/-- Inputs for `evalArt139And140SalaryAndEmployerCasBase` (`Arts. 139(1), 139(4), 140(1)`).
    - Models all standard Art. 139(1) salary/assimilated cash & in-kind gross earnings (`baseAndOtherGrossArt139Bani`),
      explicit Art. 139(1)(d)/(f) board/administrator/censor/committee remuneration (`adminCensorCommitteeArt139_4Bani`)
      which enters the CAS base regardless of entity affiliation, pensioner status, or CIM status (`Art. 139(4)`),
      exact `Rat` delegation/detachment allowance ceiling & taxable excess (`lit. j)-m)`), and employer-level
      multi-employee aggregation across working conditions (`Art. 140(1)`).
    - No branch reads `standardCasRateAppliesArt138a`: the sector reductions of Arts. 138^1, 138^2 and 138^4
      are repealed for income from January 2025 (`OUG 156/2024 Art. LXIV pct. 10-12`, `Art. LXV(3)`), so every
      covered month has the one rate of `Art. 138 lit. a)`. The input stays so recorded requests keep their shape. -/
structure Art139_140Facts where
  taxYear : Nat
  roSocialSecurityCoordinationApplies : Option Bool
  exemptUnderArt141 : Bool
  baseAndOtherGrossArt139Bani : Nat
  adminCensorCommitteeArt139_4Bani : Nat
  recipientIsExternalToEntity : Bool
  recipientIsPensioner : Bool
  recipientIsEmploymentContractEmployee : Bool
  delegationKind : Art139DelegationKind
  delegationAllowancePaidBani : Nat
  publicDailyDiurnaBani : Option Nat
  travelDays : Option Nat
  travelDurationOver12Hours : Option Bool
  baseSalaryOrRemunerationForCapBani : Option Nat
  workingDaysInMonth : Option Nat
  taxableGiftVoucherAnd33PctExcessBani : Nat
  employerEntriesArt140 : List Art140EmployeeBaseEntry
  incomeMonth : Option Nat
  standardCasRateAppliesArt138a : Option Bool
  /-- The part of a minimum-wage salary that owes no contributions, as the payslip calculation shows it, `0` when the
      conditions are not met (`statedExemptAmount`). It leaves the individual base. The bases of the employer entries
      are stated without it. It belongs to the salary alone: "în baza aceluiași contract individual de muncă". -/
  minimumWageExemptAmountExactBani : Option Rat := none
deriving DecidableEq, Repr

/-- Result for `evalArt139And140SalaryAndEmployerCasBase`. -/
structure Art139_140Result where
  status : Art139_140Status
  delegationNonTaxableCeilingBani : Option Rat
  delegationTaxableExcessBani : Option Rat
  adminCensorIncludedArt139_4 : Art135CasTriStatus
  individualMonthlyCasBaseExactBani : Option Rat
  individualCasDue25ExactBani : Option Rat
  employerParticularBaseTotalBani : Option Nat
  employerSpecialAndOtherBaseTotalBani : Option Nat
  employerTotalCasBaseArt140Bani : Option Nat
  employerCasDueExactBani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art139_140MissingFacts (f : Art139_140Facts)
    (st : Art139_140Status) : List FactKey :=
  match st with
  | .needsDelegationKind => [.inputFact "f_delegation_kind" []]
  | .needsMinimumWageExemptAmount => [.inputFact "f_minimum_wage_exempt_amount_lei" []]
  | .needsCoordinationCheck =>
      if f.roSocialSecurityCoordinationApplies.isNone
      then [.inputFact "f_ro_social_security_coordination_applies" []] else []
  | .needsTravelDurationOver12hCheck =>
      if f.travelDurationOver12Hours.isNone
      then [.inputFact "f_travel_duration_over12_hours" []] else []
  | .needsDelegationParameters =>
      let foreignPayer := f.delegationKind == .foreignEmployeeInRomaniaLitK ||
                          f.delegationKind == .foreignAdminDirectorInRomaniaLitM
      let base :=
        (if f.publicDailyDiurnaBani.isNone then [.inputFact "f_public_daily_diurna_lei" []] else []) ++
        (if f.travelDays.isNone then [.inputFact "f_travel_days" []] else [])
      if foreignPayer then base
      else
        base ++
        (if f.baseSalaryOrRemunerationForCapBani.isNone
         then [.inputFact "f_base_salary_or_remuneration_for_cap_lei" []] else []) ++
        (if f.workingDaysInMonth.isNone
         then [.inputFact "f_working_days_in_month" []] else [])
  | _ => []

/-- Art. 139(1)(j)-(m) and Art. 142(g)-(j). Travel days are calendar days, whereas
    the remuneration cap uses the working days of the whole month. -/
private def delegationAmounts (f : Art139_140Facts) : Except Art139_140Status (Rat × Rat) := do
  if f.incomeMonth.any (fun m => m < 1 || m > 12) then throw .invalidIncomeMonth
  if f.delegationKind == .none then
    if f.delegationAllowancePaidBani > 0 then throw .needsDelegationKind
    return (0, 0)
  let monthDays := (f.incomeMonth.map (daysInMonth f.taxYear)).getD 31
  if f.travelDays.any (· > monthDays) then throw .invalidTravelDaysInMonth
  let foreignPayer := f.delegationKind == .foreignEmployeeInRomaniaLitK ||
                      f.delegationKind == .foreignAdminDirectorInRomaniaLitM
  match f.delegationKind with
  | .adminDirectorDomesticLitL1 | .adminDirectorAbroadLitL2 | .foreignAdminDirectorInRomaniaLitM =>
      match f.travelDurationOver12Hours with
      | none => throw .needsTravelDurationOver12hCheck
      | some false => return (0, f.delegationAllowancePaidBani)
      | some true => pure ()
  | _ => pure ()
  let some diurna := f.publicDailyDiurnaBani | throw .needsDelegationParameters
  let some days := f.travelDays | throw .needsDelegationParameters
  let daily : Rat := (diurna * days : Nat)
  let ceiling ← if foreignPayer then pure daily else do
    let some salary := f.baseSalaryOrRemunerationForCapBani | throw .needsDelegationParameters
    let some workDays := f.workingDaysInMonth | throw .needsDelegationParameters
    if workDays == 0 || workDays > monthDays then throw .invalidWorkingDaysInMonth
    -- Refer exceptional calendars. A full ordinary five-day week schedule has at most
    -- five working days per full week plus the remaining calendar days.
    if workDays ≤ 1 || workDays > 5 * (monthDays / 7) + monthDays % 7 then
      throw .outsideStandardWorkCalendar
    let salaryCap : Rat := ((3 * salary * days : Nat) : Rat) / (workDays : Rat)
    pure (min (5 * daily / 2) salaryCap)
  return (ceiling, RatUtil.subNonneg f.delegationAllowancePaidBani ceiling)

/-- Arts. 139(1), 139(4) & 140(1):
    - Computes the individual monthly CAS base including `Art. 139(1)(d)/(f)` administrator/censor/committee
      sums unconditionally (`Art. 139(4)`: regardless of entity affiliation, pensioner status, or CIM status),
      plus exact `Rat` delegation/detachment allowance excess under `Art. 139(1)(j)-(m)` (with the `> 12h` rule
      for `lit. l)-m)` / `Art. 142(i)-(j)` and exact 1x foreign-country ceiling for `lit. k), m)`), less the exempt
      part of a minimum-wage salary (`statedExemptAmount`, for an unknown month with the highest amounts of the year).
    - Aggregates employer monthly CAS bases across all supplied employees under `Art. 140(1)` separately for
      deosebite (`4%`), speciale (`8%`) and other (`0%`) working conditions, excluding `Art. 141`-exempt rows per
      `HG 1/2016 Titlul V pct. 4`. -/
def evalArt139And140SalaryAndEmployerCasBase (f : Art139_140Facts) : Verdict Art139_140Result :=
  let emptyRes (st : Art139_140Status) (a1394 : Art135CasTriStatus := .unresolved) : Art139_140Result := {
    status := st
    delegationNonTaxableCeilingBani := none
    delegationTaxableExcessBani := none
    adminCensorIncludedArt139_4 := a1394
    individualMonthlyCasBaseExactBani := none
    individualCasDue25ExactBani := none
    employerParticularBaseTotalBani := none
    employerSpecialAndOtherBaseTotalBani := none
    employerTotalCasBaseArt140Bani := none
    employerCasDueExactBani := none
    missingFacts := art139_140MissingFacts f st
  }
  Core.Verdict.bind (RoFiscal.Parameters.Payroll.casEmployeeRate.eval (ymd f.taxYear 1 1)) fun casRate =>
    .value <|
    match f.roSocialSecurityCoordinationApplies with
    | none => emptyRes .needsCoordinationCheck
    | some false => emptyRes .excludedBySocialSecurityCoordination .notApplicable
    | some true =>
        -- Art. 140 includes other conditions in the base, but Art. 138(c) taxes only special conditions.
        let baseFor := fun kind => f.employerEntriesArt140.foldl
          (fun acc e => if !e.exemptUnderArt141 && e.workingConditions == kind
                        then acc + e.monthlyArt139BaseBani else acc) 0
        let deosBase := baseFor .particularConditions4Pct
        let specBase := baseFor .specialConditions8Pct
        let specOtherBase := specBase + baseFor .otherConditions0Pct
        let employer := fun status => { emptyRes status with
          employerParticularBaseTotalBani := some deosBase
          employerSpecialAndOtherBaseTotalBani := some specOtherBase
          employerTotalCasBaseArt140Bani := some (deosBase + specOtherBase)
          employerCasDueExactBani := some (
            art135EmployerParticularRate.exactBani (deosBase : Bani) +
            art135EmployerSpecialRate.exactBani (specBase : Bani)) }
        if f.exemptUnderArt141 then
          { employer .exemptUnderArt141 with
            adminCensorIncludedArt139_4 := .notApplicable
            individualMonthlyCasBaseExactBani := some 0
            individualCasDue25ExactBani := some 0 }
        else
          let delCalc := delegationAmounts f
          match delCalc with
          | .error errSt => employer errSt
          | .ok (delCeil, delExcess) =>
              -- Art. 139(4): lit. d) and f) ALWAYS enter monthly CAS base regardless of affiliation, pensioner, or CIM status!
              let adminFlag : Art135CasTriStatus :=
                if f.adminCensorCommitteeArt139_4Bani > 0 then .yes else .notApplicable
              let indBase : Rat :=
                (f.baseAndOtherGrossArt139Bani : Rat) +
                (f.adminCensorCommitteeArt139_4Bani : Rat) +
                delExcess +
                (f.taxableGiftVoucherAnd33PctExcessBani : Rat)
              let months := match f.incomeMonth with
                | some m => [m]
                | none => List.range' 1 12
              -- Pay under a mandate is no part of the salary that carries the exempt amount.
              let underMandate := match f.delegationKind with
                | .adminDirectorDomesticLitL1 | .adminDirectorAbroadLitL2 | .foreignAdminDirectorInRomaniaLitM => delExcess
                | _ => 0
              let salary : Rat := indBase - (f.adminCensorCommitteeArt139_4Bani : Rat) - underMandate
              match statedExemptAmount (months.map fun m => ymd f.taxYear m 1) f.minimumWageExemptAmountExactBani salary with
              | .needsAmount => employer .needsMinimumWageExemptAmount
              | .aboveMaximum => employer .invalidMinimumWageExemptAmount
              | .applies exempt =>
                  let owedBase : Rat := indBase - exempt
                  { employer .calculated with
                    delegationNonTaxableCeilingBani := some delCeil
                    delegationTaxableExcessBani := some delExcess
                    adminCensorIncludedArt139_4 := adminFlag
                    individualMonthlyCasBaseExactBani := some owedBase
                    individualCasDue25ExactBani := some (owedBase * casRate.toRat)
                  }

/-!
## 6. Arts. 141 & 142 — Specific CAS Exemptions & Excluded Salary/Assimilated Items
-/

/-- Specific CAS exemption grounds under Art. 141 lit. a)-d). -/
inductive Art141ExemptionGround where
  | noneArt141
  | bassBudgetBenefitLitA
  | ownSocialInsuranceSystemLitB
  | militaryPoliceLaw223LitC
  | militaryActionDeathOrInvalidityLitD
deriving DecidableEq, Repr

/-- Excluded salary/assimilated benefit category under Art. 142 lit. a)-aa^1). -/
inductive Art142ExclusionItem where
  | noneArt142TaxableSalary
  | publicSubscriptionFoundersLitA
  | socialAidsAndCommuteLitB
  | holidayGiftOccasionLitB
  | serviceHousingOrRentCompLitC
  | diplomaticHousingAbroadLitD
  | ppeSafetyUniformsLitE
  | interLocalityCommuteNoHousingLitF
  | delegationWithinCapLitGToK
  | workRelocationExpensesLitL
  | firstYearInstallationAllowanceLitM
  | publicInstitutionInstallationLitM
  | jobRelatedTrainingLitN
  | workPhoneSubscriptionLitO
  | stockOptionGrantOrExerciseLitP
  | statutoryValueVouchersLitR
  | statutoryVehicleFoodTravelPassLitS
  | unemploymentBudgetSeveranceLitSComma
  | diplomaticLaw153AnnexIVLitTComma
  | emergencyWorkplaceIsolationLitU
  | epidemiologicalTestingOrVaccineLitX
  | camPaidByArt220_1_bLitY
  | courtInterestAndInflationLitAA
  | monthly33PctCappedBenefitLitAA1
deriving DecidableEq, Repr

/-- Outcome status for `evalArt141And142CasExemptionsAndExclusions`. -/
inductive Art141_142Status where
  | exemptUnderArt141
  | excludedInFullUnderArt142
  | partiallyExcludedExcessTaxableArt142
  | fullyIncludedInCasBase
  | needsOwnSystemCompulsoryObligationCheck
  | needsStatutoryConditionConfirmation
  | needsCapParametersForArt142Item
  | needsGiftAmountsPerRecipient
  | inconsistentGiftAmounts
deriving DecidableEq, Repr

/-- Inputs for `evalArt141And142CasExemptionsAndExclusions` (`Arts. 141, 142`). -/
structure Art141_142Facts where
  taxYear : Nat
  art141Ground : Art141ExemptionGround
  ownSystemCompulsoryForActivity : Option Bool
  art142Item : Art142ExclusionItem
  statutoryConditionsMet : Option Bool
  itemAmountBani : Nat
  recipientCountForGift : Option Nat
  hiringBaseSalaryForLitMBani : Option Nat
  monthlyBaseSalaryFor33PctBani : Option Nat
  itemSpecificSubCapBani : Option Nat
  priorUsed33PctCapInMonthBani : Nat
  giftAmountsPerRecipientBani : Option (List Nat)
deriving DecidableEq, Repr

/-- Result for `evalArt141And142CasExemptionsAndExclusions`. -/
structure Art141_142Result where
  status : Art141_142Status
  exemptUnderArt141 : Art135CasTriStatus
  excludedFromCasBaseArt142 : Art135CasTriStatus
  applicableCeilingBani : Option Rat
  excludedAmountBani : Option Rat
  taxableExcessInCasBaseBani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art141_142MissingFacts (f : Art141_142Facts)
    (st : Art141_142Status) : List FactKey :=
  match st with
  | .needsGiftAmountsPerRecipient => [.inputFact "f_gift_amounts_per_recipient_lei" []]
  | .needsOwnSystemCompulsoryObligationCheck =>
      if f.ownSystemCompulsoryForActivity.isNone
      then [.inputFact "f_own_system_compulsory_for_activity" []] else []
  | .needsStatutoryConditionConfirmation =>
      if f.statutoryConditionsMet.isNone
      then [.inputFact "f_statutory_conditions_met" []] else []
  | .needsCapParametersForArt142Item =>
      match f.art142Item with
      | .holidayGiftOccasionLitB =>
          if f.recipientCountForGift.isNone then [.inputFact "f_recipient_count_for_gift" []] else []
      | .firstYearInstallationAllowanceLitM =>
          if f.hiringBaseSalaryForLitMBani.isNone then [.inputFact "f_hiring_base_salary_for_lit_m_lei" []] else []
      | .monthly33PctCappedBenefitLitAA1 =>
          (if f.monthlyBaseSalaryFor33PctBani.isNone then [.inputFact "f_monthly_base_salary_for33_pct_lei" []] else []) ++
          (if f.itemSpecificSubCapBani.isNone then [.inputFact "f_item_specific_sub_cap_lei" []] else [])
      | _ =>
          if f.itemSpecificSubCapBani.isNone then [.inputFact "f_item_specific_sub_cap_lei" []] else []
  | _ => []

/-- Arts. 141 & 142:
    - Evaluates ALL four Art. 141 specific CAS exemptions (`lit. a)` BASS benefits, `lit. b)` own-system
      membership ONLY when legal obligation to insure in that own system applies to the activity, `lit. c)`
      military/police/defense Law 223/2015 state-budget contributors, `lit. d)` death grants and monthly
      invalidity allowances from military actions).
    - Evaluates ALL active Art. 142 salary/assimilated exclusions (`lit. a)-aa^1)`), computing exact
      excluded vs CAS-taxable excess for `300 lei`/person/occasion gifts (`lit. b)`), 1-hiring-salary
      installation allowances (`lit. m)`), and the `33%` monthly base-salary aggregate cap combined with
      individual benefit sub-caps (`lit. aa^1)`). -/
def evalArt141And142CasExemptionsAndExclusions (f : Art141_142Facts) : Verdict Art141_142Result :=
  let mk (st : Art141_142Status) (e141 e142 : Art135CasTriStatus)
      (capOpt exclOpt taxOpt : Option Rat := none) : Art141_142Result := {
    status := st
    exemptUnderArt141 := e141
    excludedFromCasBaseArt142 := e142
    applicableCeilingBani := capOpt
    excludedAmountBani := exclOpt
    taxableExcessInCasBaseBani := taxOpt
    missingFacts := art141_142MissingFacts f st
  }
  Core.Verdict.bind (evalCasYearCovered f.taxYear) fun _ =>
    .value <|
    -- Step 1: Check Art. 141 specific CAS exemptions first.
    match f.art141Ground with
    | .bassBudgetBenefitLitA
    | .militaryPoliceLaw223LitC
    | .militaryActionDeathOrInvalidityLitD =>
        match f.statutoryConditionsMet with
        | none => mk .needsStatutoryConditionConfirmation .unresolved .unresolved
        | some false =>
            mk .fullyIncludedInCasBase .no .no none (some 0) (some (f.itemAmountBani : Rat))
        | some true =>
            mk .exemptUnderArt141 .yes .notApplicable none (some (f.itemAmountBani : Rat)) (some 0)
    | .ownSocialInsuranceSystemLitB =>
        match f.ownSystemCompulsoryForActivity with
        | none => mk .needsOwnSystemCompulsoryObligationCheck .unresolved .unresolved
        | some false =>
            -- Art. 141 lit. b) requires compulsory insurance obligation in the own system for the activity!
            mk .fullyIncludedInCasBase .no .no none (some 0) (some (f.itemAmountBani : Rat))
        | some true =>
            mk .exemptUnderArt141 .yes .notApplicable none (some (f.itemAmountBani : Rat)) (some 0)
    | .noneArt141 =>
        -- Step 2: Evaluate Art. 142 excluded salary/assimilated items.
        match f.art142Item with
        | .noneArt142TaxableSalary =>
            mk .fullyIncludedInCasBase .no .no none (some 0) (some (f.itemAmountBani : Rat))
        | .holidayGiftOccasionLitB =>
            match f.statutoryConditionsMet with
            | none => mk .needsStatutoryConditionConfirmation .no .unresolved
            | some false =>
                mk .fullyIncludedInCasBase .no .no (some 0) (some 0) (some (f.itemAmountBani : Rat))
            | some true =>
                -- One total per distinct recipient on this occasion. Never transfer an unused cap.
                let amounts := match f.giftAmountsPerRecipientBani with
                  | some xs => some xs
                  | none => if f.recipientCountForGift == some 1 then some [f.itemAmountBani] else none
                match amounts with
                | none | some [] =>
                    match f.recipientCountForGift with
                    | none => mk .needsCapParametersForArt142Item .no .unresolved
                    | some 0 => mk .fullyIncludedInCasBase .no .no (some 0) (some 0) (some f.itemAmountBani)
                    | some _ => mk .needsGiftAmountsPerRecipient .no .unresolved
                | some xs =>
                    if xs.sum != f.itemAmountBani || f.recipientCountForGift.any (· != xs.length) then
                      mk .inconsistentGiftAmounts .no .unresolved
                    else
                      let excl := (xs.map (min art142GiftOccasionCapBani)).sum
                      let excess := f.itemAmountBani - excl
                      let st := if excess == 0 then .excludedInFullUnderArt142 else .partiallyExcludedExcessTaxableArt142
                      mk st .no .yes (some art142GiftOccasionCapBani) (some excl) (some excess)
        | .firstYearInstallationAllowanceLitM =>
            match f.statutoryConditionsMet with
            | none => mk .needsStatutoryConditionConfirmation .no .unresolved
            | some false =>
                mk .fullyIncludedInCasBase .no .no (some 0) (some 0) (some (f.itemAmountBani : Rat))
            | some true =>
                match f.hiringBaseSalaryForLitMBani with
                | none => mk .needsCapParametersForArt142Item .no .unresolved
                | some baseSal =>
                    let cap : Rat := (baseSal : Rat)
                    let amt : Rat := (f.itemAmountBani : Rat)
                    let excl : Rat := if amt ≤ cap then amt else cap
                    let excess : Rat := RatUtil.subNonneg amt cap
                    let st := if excess == 0 then .excludedInFullUnderArt142 else .partiallyExcludedExcessTaxableArt142
                    mk st .no .yes (some cap) (some excl) (some excess)
        | .monthly33PctCappedBenefitLitAA1 =>
            match f.statutoryConditionsMet with
            | none => mk .needsStatutoryConditionConfirmation .no .unresolved
            | some false =>
                mk .fullyIncludedInCasBase .no .no (some 0) (some 0) (some (f.itemAmountBani : Rat))
            | some true =>
                match f.monthlyBaseSalaryFor33PctBani, f.itemSpecificSubCapBani with
                | some baseSal, some subCap =>
                    let cap33 : Rat := ((33 : Rat) / (100 : Rat)) * (baseSal : Rat)
                    let rem33 : Rat := RatUtil.subNonneg cap33 (f.priorUsed33PctCapInMonthBani : Rat)
                    let subR : Rat := (subCap : Rat)
                    let effCap : Rat := if rem33 ≤ subR then rem33 else subR
                    let amt : Rat := (f.itemAmountBani : Rat)
                    let excl : Rat := if amt ≤ effCap then amt else effCap
                    let excess : Rat := RatUtil.subNonneg amt effCap
                    let st :=
                      if excl == 0 && amt > 0 then .fullyIncludedInCasBase
                      else if excess == 0 then .excludedInFullUnderArt142
                      else .partiallyExcludedExcessTaxableArt142
                    let e142Out : Art135CasTriStatus := if excl == 0 && amt > 0 then .no else .yes
                    mk st .no e142Out (some effCap) (some excl) (some excess)
                | _, _ => mk .needsCapParametersForArt142Item .no .unresolved
        | .delegationWithinCapLitGToK =>
            match f.statutoryConditionsMet with
            | none => mk .needsStatutoryConditionConfirmation .no .unresolved
            | some false =>
                mk .fullyIncludedInCasBase .no .no (some 0) (some 0) (some (f.itemAmountBani : Rat))
            | some true =>
                match f.itemSpecificSubCapBani with
                | none => mk .needsCapParametersForArt142Item .no .unresolved
                | some capN =>
                    let cap : Rat := (capN : Rat)
                    let amt : Rat := (f.itemAmountBani : Rat)
                    let excl : Rat := if amt ≤ cap then amt else cap
                    let excess : Rat := RatUtil.subNonneg amt cap
                    let st := if excess == 0 then .excludedInFullUnderArt142 else .partiallyExcludedExcessTaxableArt142
                    mk st .no .yes (some cap) (some excl) (some excess)
        | _ =>
            -- All remaining Art. 142 full exclusions (lit. a), b) aids, c), d), e), f), l), m) public, n), o), p), r), s), s_comma), t_comma), u), x), y), aa)).
            match f.statutoryConditionsMet with
            | none => mk .needsStatutoryConditionConfirmation .no .unresolved
            | some false =>
                mk .fullyIncludedInCasBase .no .no none (some 0) (some (f.itemAmountBani : Rat))
            | some true =>
                mk .excludedInFullUnderArt142 .no .yes none (some (f.itemAmountBani : Rat)) (some 0)

/-!
## 7. Arts. 144 & 145(1)-(2) — CNAS OUG 158/2005 Sickness CAS & Sending-Unit Mission Abroad CAS
-/

/-- Beneficiary category across Art. 144 (CNAS under Art. 136(e)) and Art. 145(1)-(2) (sending units under Art. 136(f)). -/
inductive Art144_145BeneficiaryKind where
  | cnasSicknessArt1_2OptionalOug158
  | cnasSicknessArt23_2PostEmploymentOug158
  | cnasSicknessArt32DirectPaymentOug158
  | permanentMissionPersonnelArt145_1_a
  | accompanyingSpouseSuspendedArt145_1_b
  | diplomaticTrainingOver90DaysArt145_1_c
  | hgSpecifiedMissionPersonnelArt145_1_c
  | outsideArt144_145Scope
deriving DecidableEq, Repr

/-- Who bears/withholds the 25% CAS under Arts. 144 and 145. -/
inductive Art144_145CasIncidence where
  | withheldFromSicknessAllowanceArt144
  | borneAndPaidBySendingUnitArt145
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Ceiling type applied under Art. 146(6) / Art. 145(2) / Art. 143(2) / Art. 135^1(2). -/
inductive Art144_145CeilingKind where
  | fiveTimesBassAvgSalary
  | threeTimesLowestMinimumWageSpouse
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for `evalArt144And145SpecialInstitutionalCasBase`. -/
inductive Art144_145Status where
  | calculated
  | outsideScope
  | diplomaticTrainingAtMost90DaysOutsideArt145_1_c
  | needsMonthlyAmount
  | needsAverageGrossSalaryBass
  | needsLowestMinimumWageForSpouseCap
  | needsDiplomaticSuspensionDurationDays
  | invalidCeilingReferenceParameter
deriving DecidableEq, Repr

/-- Inputs for `evalArt144And145SpecialInstitutionalCasBase` (`Arts. 144, 145(1), 145(2)`). -/
structure Art144_145Facts where
  beneficiaryKind : Art144_145BeneficiaryKind
  taxYear : Nat
  monthlyReferenceAmountBani : Option Nat
  avgGrossSalaryBassBani : Option Nat
  lowestActiveMinimumWageBani : Option Nat
  diplomaticTrainingSuspensionDays : Option Nat
deriving DecidableEq, Repr

/-- Result for `evalArt144And145SpecialInstitutionalCasBase`. -/
structure Art144_145Result where
  status : Art144_145Status
  incidence : Art144_145CasIncidence
  ceilingKind : Art144_145CeilingKind
  casRatePct : Option Nat
  ceilingBani : Option Nat
  ceilingApplied : Option Bool
  cappedMonthlyCasBaseBani : Option Nat
  casDueExactBani : Option Rat
  casDueRoundedBani : Option Bani
  withheldFromBenefitBani : Option Rat
  netBenefitAfterWithholdingBani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art144_145MissingFacts (f : Art144_145Facts)
    (st : Art144_145Status) : List FactKey :=
  match st with
  | .needsMonthlyAmount =>
      if f.monthlyReferenceAmountBani.isNone then [.inputFact "f_monthly_reference_amount_lei" []] else []
  | .needsAverageGrossSalaryBass =>
      if f.avgGrossSalaryBassBani.isNone then [.inputFact "f_avg_gross_salary_bass_lei" []] else []
  | .needsLowestMinimumWageForSpouseCap =>
      if f.lowestActiveMinimumWageBani.isNone then [.inputFact "f_lowest_active_minimum_wage_lei" []] else []
  | .needsDiplomaticSuspensionDurationDays =>
      if f.diplomaticTrainingSuspensionDays.isNone then [.inputFact "f_diplomatic_training_suspension_days" []] else []
  | _ => []

/-- Arts. 144 & 145(1)-(2) (coordinated with Art. 135^1(2), Art. 136(e)-(f), Art. 138(a), Art. 143(2), Art. 146(6)):
    - Art. 144 (`OUG 158/2005` `Art. 1(2)`, `Art. 23(2)`, `Art. 32` paid by CNAS under `Art. 136(e)`):
      monthly CAS base = sickness allowance capped at `5 × G` per place (`Art. 146(6)`), `25%` CAS (`Art. 138(a)`),
      **withheld from the sickness allowance** (`net = allowance - cas`).
    - Art. 145(1)(a) & (c) + Art. 145(2): Romanian personnel on permanent/HG-specified mission abroad and
      diplomatic/consular corps suspended for foreign training `> 90` calendar days -> domestic grade salary
      capped at `5 × G` (`Art. 143(2)`), `25%` CAS calculated/paid by the sending unit.
    - Art. 145(1)(b) & Art. 145(2) + Art. 135^1(2): Accompanying spouse with suspended contract -> last salary
      before departure capped at `3 × lowest active national gross minimum wage`, `25%` CAS. -/
def evalArt144And145SpecialInstitutionalCasBase (f : Art144_145Facts) : Verdict Art144_145Result :=
  let mkPartial (st : Art144_145Status) (inc : Art144_145CasIncidence)
      (ck : Art144_145CeilingKind) (rateOpt : Option Nat) (capOpt : Option Nat := none) : Art144_145Result := {
    status := st
    incidence := inc
    ceilingKind := ck
    casRatePct := rateOpt
    ceilingBani := capOpt
    ceilingApplied := none
    cappedMonthlyCasBaseBani := none
    casDueExactBani := none
    casDueRoundedBani := none
    withheldFromBenefitBani := none
    netBenefitAfterWithholdingBani := none
    missingFacts := art144_145MissingFacts f st
  }
  let finish (inc : Art144_145CasIncidence) (ck : Art144_145CeilingKind)
      (amt cap : Nat) (isWithheld : Bool) : Art144_145Result :=
    let capped : Nat := min amt cap
    let capHit : Bool := decide (cap < amt)
    let casExact : Rat := art135StandardCasRate.exactBani (capped : Bani)
    let casRound : Bani := roundHalfUpRat casExact
    let withheld : Rat := if isWithheld then casExact else 0
    let netBen : Rat := if isWithheld then (amt : Rat) - casExact else (amt : Rat)
    {
      status := .calculated
      incidence := inc
      ceilingKind := ck
      casRatePct := some 25
      ceilingBani := some cap
      ceilingApplied := some capHit
      cappedMonthlyCasBaseBani := some capped
      casDueExactBani := some casExact
      casDueRoundedBani := some casRound
      withheldFromBenefitBani := some withheld
      netBenefitAfterWithholdingBani := some netBen
      missingFacts := []
    }
  Core.Verdict.bind (evalCasYearCovered f.taxYear) fun _ =>
    .value <|
    match f.beneficiaryKind with
    | .outsideArt144_145Scope =>
        mkPartial .outsideScope .notApplicable .notApplicable none
    | .cnasSicknessArt1_2OptionalOug158
    | .cnasSicknessArt23_2PostEmploymentOug158
    | .cnasSicknessArt32DirectPaymentOug158 =>
        match f.monthlyReferenceAmountBani with
        | none => mkPartial .needsMonthlyAmount .withheldFromSicknessAllowanceArt144 .fiveTimesBassAvgSalary (some 25)
        | some amt =>
            match f.avgGrossSalaryBassBani with
            | none => mkPartial .needsAverageGrossSalaryBass .withheldFromSicknessAllowanceArt144 .fiveTimesBassAvgSalary (some 25)
            | some 0 => mkPartial .invalidCeilingReferenceParameter .withheldFromSicknessAllowanceArt144 .fiveTimesBassAvgSalary (some 25)
            | some g => finish .withheldFromSicknessAllowanceArt144 .fiveTimesBassAvgSalary amt (art145BassCeilingMult * g) true
    | .accompanyingSpouseSuspendedArt145_1_b =>
        match f.monthlyReferenceAmountBani with
        | none => mkPartial .needsMonthlyAmount .borneAndPaidBySendingUnitArt145 .threeTimesLowestMinimumWageSpouse (some 25)
        | some amt =>
            match f.lowestActiveMinimumWageBani with
            | none => mkPartial .needsLowestMinimumWageForSpouseCap .borneAndPaidBySendingUnitArt145 .threeTimesLowestMinimumWageSpouse (some 25)
            | some 0 => mkPartial .invalidCeilingReferenceParameter .borneAndPaidBySendingUnitArt145 .threeTimesLowestMinimumWageSpouse (some 25)
            | some mw => finish .borneAndPaidBySendingUnitArt145 .threeTimesLowestMinimumWageSpouse amt (art145SpouseMinimumWageMult * mw) false
    | .diplomaticTrainingOver90DaysArt145_1_c =>
        match f.diplomaticTrainingSuspensionDays with
        | none => mkPartial .needsDiplomaticSuspensionDurationDays .unresolved .fiveTimesBassAvgSalary none
        | some d =>
            if d ≤ art145DiplomaticTrainingMinDays then
              mkPartial .diplomaticTrainingAtMost90DaysOutsideArt145_1_c .notApplicable .notApplicable none
            else
              match f.monthlyReferenceAmountBani with
              | none => mkPartial .needsMonthlyAmount .borneAndPaidBySendingUnitArt145 .fiveTimesBassAvgSalary (some 25)
              | some amt =>
                  match f.avgGrossSalaryBassBani with
                  | none => mkPartial .needsAverageGrossSalaryBass .borneAndPaidBySendingUnitArt145 .fiveTimesBassAvgSalary (some 25)
                  | some 0 => mkPartial .invalidCeilingReferenceParameter .borneAndPaidBySendingUnitArt145 .fiveTimesBassAvgSalary (some 25)
                  | some g => finish .borneAndPaidBySendingUnitArt145 .fiveTimesBassAvgSalary amt (art145BassCeilingMult * g) false
    | .permanentMissionPersonnelArt145_1_a
    | .hgSpecifiedMissionPersonnelArt145_1_c =>
        match f.monthlyReferenceAmountBani with
        | none => mkPartial .needsMonthlyAmount .borneAndPaidBySendingUnitArt145 .fiveTimesBassAvgSalary (some 25)
        | some amt =>
            match f.avgGrossSalaryBassBani with
            | none => mkPartial .needsAverageGrossSalaryBass .borneAndPaidBySendingUnitArt145 .fiveTimesBassAvgSalary (some 25)
            | some 0 => mkPartial .invalidCeilingReferenceParameter .borneAndPaidBySendingUnitArt145 .fiveTimesBassAvgSalary (some 25)
            | some g => finish .borneAndPaidBySendingUnitArt145 .fiveTimesBassAvgSalary amt (art145BassCeilingMult * g) false

/-!
## 8. Arts. 139^1 & 147^1 — Foreign Board/Management Annual CAS Base & D212 Declaration Duty
-/

/-- Enumerated foreign management / board roles under Arts. 139^1 & 147^1. -/
inductive Art139_1ForeignRole where
  | boardMemberCA
  | directorateMember
  | supervisoryBoardMember
  | administrator
  | director
  | censor
  | foundingMember
  | shareholdersAssemblyRep
  | similarForeignManagementRole
  | nonQualifyingRole
deriving DecidableEq, Repr

/-- Outcome status for `evalArt139s1And147s1ForeignBoardCasAndD212`. -/
inductive Art139_1Status where
  | calculatedAndD212Required
  | calculatedNominalOnlyOutsideCalendarRange
  | zeroRemunerationNoCasDue
  | outsideArt139_1Scope
  | exemptUnderSocialSecurityCoordination
  | needsSocialSecurityCoordinationCheck
  | needsAnnualGrossRemuneration
deriving DecidableEq, Repr

/-- Inputs for `evalArt139s1And147s1ForeignBoardCasAndD212` (`Arts. 139^1, 147^1, 146(12), 122`). -/
structure Art139_1Facts where
  role : Art139_1ForeignRole
  activityPerformedAbroad : Bool
  payerHasRoPermanentEstablishment : Bool
  payerIsRoTaxResident : Bool
  incomeYear : Nat
  roSocialSecurityCoordinationApplies : Option Bool
  annualGrossCashAndBenefitsBani : Option Nat
deriving DecidableEq, Repr

/-- Result for `evalArt139s1And147s1ForeignBoardCasAndD212`. -/
structure Art139_1Result where
  status : Art139_1Status
  inArt139_1Scope : Art135CasTriStatus
  d212FilingRequiredArt147_1 : Art135CasTriStatus
  casRatePct : Option Nat
  annualCasBaseArt139_1Bani : Option Nat
  annualCasDueExactBani : Option Rat
  annualCasDueRoundedBani : Option Bani
  nominalD212DueDay : Option Day
  adjustedD212DueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art139_1MissingFacts (f : Art139_1Facts)
    (st : Art139_1Status) : List FactKey :=
  match st with
  | .needsSocialSecurityCoordinationCheck =>
      if f.roSocialSecurityCoordinationApplies.isNone
      then [.inputFact "f_ro_social_security_coordination_applies" []] else []
  | .needsAnnualGrossRemuneration =>
      if f.annualGrossCashAndBenefitsBani.isNone
      then [.inputFact "f_annual_gross_cash_and_benefits_lei" []] else []
  | _ => []

/-- Arts. 139^1 & 147^1 (introduced by Law 296/2020 effective from income year 2021):
    Establishes the annual gross CAS base (`Art. 139^1`) and mandatory Art. 122 D212 declaration duty
    (`Art. 147^1`) for foreign board, directorate, supervisory, administrator, director, censor, founder,
    AGA, or similar management remuneration earned abroad from non-resident payers without a Romanian PE,
    subject to EU/bilateral social security coordination and `Art. 146(12)` 25% calculation. -/
def evalArt139s1And147s1ForeignBoardCasAndD212 (f : Art139_1Facts) : Verdict Art139_1Result :=
  let mk (st : Art139_1Status) (inSc d212 : Art135CasTriStatus)
      (rateOpt : Option Nat := none) : Art139_1Result := {
    status := st
    inArt139_1Scope := inSc
    d212FilingRequiredArt147_1 := d212
    casRatePct := rateOpt
    annualCasBaseArt139_1Bani := none
    annualCasDueExactBani := none
    annualCasDueRoundedBani := none
    nominalD212DueDay := none
    adjustedD212DueDay := none
    missingFacts := art139_1MissingFacts f st
  }
  let qualifyingArrangement : Bool :=
    f.role != .nonQualifyingRole && f.activityPerformedAbroad && !f.payerHasRoPermanentEstablishment && !f.payerIsRoTaxResident
  if !qualifyingArrangement then
    .value (mk .outsideArt139_1Scope .no .notApplicable)
  else
    Core.Verdict.bind (evalCasYearCovered f.incomeYear) fun _ =>
    .value <|
    match f.roSocialSecurityCoordinationApplies with
    | none => mk .needsSocialSecurityCoordinationCheck .unresolved .unresolved
    | some false =>
        { mk .exemptUnderSocialSecurityCoordination .yes .no with
          annualCasBaseArt139_1Bani := some 0
          annualCasDueExactBani := some 0
          annualCasDueRoundedBani := some 0 }
    | some true =>
        let nomDue : Day := ymd ((f.incomeYear + 1 : Nat) : Int) 5 25
        let adjDue : Option Day :=
          match RoFiscal.Procedure.CpfBridge.d212AnnualDueDateVerdict (f.incomeYear : Int) with
          | .value d => some d
          | _ => none
        match f.annualGrossCashAndBenefitsBani with
        | none =>
            { mk .needsAnnualGrossRemuneration .yes .yes (some 25) with
              nominalD212DueDay := some nomDue
              adjustedD212DueDay := adjDue }
        | some 0 =>
            -- N4: Zero gross remuneration -> no CAS due and no D212 filing required under Art. 147^1!
            {
              status := .zeroRemunerationNoCasDue
              inArt139_1Scope := .yes
              d212FilingRequiredArt147_1 := .no
              casRatePct := none
              annualCasBaseArt139_1Bani := some 0
              annualCasDueExactBani := some 0
              annualCasDueRoundedBani := some 0
              nominalD212DueDay := none
              adjustedD212DueDay := none
              missingFacts := []
            }
        | some gross =>
            let casExact : Rat := art135StandardCasRate.exactBani (gross : Bani)
            let casRound : Bani := roundHalfUpRat casExact
            let st : Art139_1Status :=
              match adjDue with
              | some _ => .calculatedAndD212Required
              | none => .calculatedNominalOnlyOutsideCalendarRange
            {
              status := st
              inArt139_1Scope := .yes
              d212FilingRequiredArt147_1 := .yes
              casRatePct := some 25
              annualCasBaseArt139_1Bani := some gross
              annualCasDueExactBani := some casExact
              annualCasDueRoundedBani := some casRound
              nominalD212DueDay := some nomDue
              adjustedD212DueDay := adjDue
              missingFacts := []
            }

/-!
## 9. Arts. 148(1), (3), (4) & 150(1)-(2) — Multi-Source Annual CAS Base, Voluntary Option Timeliness & Specific Exemptions
-/

/-- Outcome status for `evalArt148To150AnnualCasBaseAndExemptions`. -/
inductive Art148_150Status where
  | mandatoryCasCalculated
  | mandatoryCasNominalOnlyOutsideCalendarRange
  | voluntaryCasOptionTimely
  | voluntaryCasOptionNominalOnlyOutsideCalendarRange
  | voluntaryCasOptionFiledAfterDeadline
  | voluntaryCasOptionTimelinessUnresolvedOutsideCalendar
  | below12MinimumWageNoMandatoryCas
  | exemptUnderArt150_1Pensioner
  | exemptUnderArt150_1OwnSystemNoPublicObligation
  | exemptIpOnlyUnderArt150_2NoOtherTaxableIncome
  | voluntaryOptionIneligibleZeroOrExemptIncomeArt148_4
  | chosenBaseBelowMinimumFloor
  | invalidMinimumWageOrOptionDate
  | voluntaryEvidenceWithoutElection
  | filingBeforeIncomeYearClosed
  | needsJan1HgMinimumWageForYear
  | needsOwnSystemNoPublicObligationConfirmation
  | needsChosenCasBase
  | needsVoluntaryOptionD212FilingDate
deriving DecidableEq, Repr

/-- Inputs for `evalArt148To150AnnualCasBaseAndExemptions` (`Arts. 148(1)-(4), 150(1)-(2), 135^1(3)`).
    - Separates ALL four Art. 148(3) components: real-system independent net (`Arts. 68, 68^3`),
      annual income norm (`Art. 69`), **gross** sports-contract income (`Art. 68^1`), and net IP
      (`Arts. 72, 72^1, 73`, excluding `Art. 72(3)`).
    - Verifies BOTH prongs of `Art. 150(1)` own-system exemption (`insuredInOwnSystem` AND
      `noCompulsoryPublicPensionObligationByLaw`) and preserves `Art. 150(2)` salary exemption strictly
      on IP (`lit. b^1)`), NEVER on independent or sports income (`lit. b)`).
    - Verifies `Art. 148(4)` voluntary option timely exercise via D212 filing by the `Art. 122(3)` May 25
      deadline (working-day adjusted via CPF Art. 75 in 2025–2032). -/
structure Art148_150Facts where
  incomeYear : Nat
  suppliedJan1HgMinimumWageBani : Option Nat
  isPensionerArt150_1 : Bool
  insuredInOwnSystemArt150_1 : Bool
  noCompulsoryPublicPensionObligationArt150_1 : Option Bool
  hasSalaryIncomeArt150_2 : Bool
  independentNetRealArt68_68s3Bani : Nat
  independentAnnualNormArt69Bani : Nat
  sportsContractGrossArt68s1Bani : Nat
  ipNetArt72_72s1_73Bani : Nat
  optsVoluntaryBelow12MinimumWageArt148_4 : Bool
  voluntaryOptionD212FiledDay : Option Day
  chosenAnnualBaseBani : Option Nat
deriving DecidableEq, Repr

/-- Result for `evalArt148To150AnnualCasBaseAndExemptions`. -/
structure Art148_150Result where
  status : Art148_150Status
  art150_1ExemptionApplied : Art135CasTriStatus
  art150_2IpSalaryExemptionApplied : Art135CasTriStatus
  jan1MinimumWageUsedBani : Option Nat
  cumulatedApplicableIncomeArt148_3Bani : Option Nat
  lowerThreshold12MinimumWageBani : Option Nat
  upperThreshold24MinimumWageBani : Option Nat
  minimumRequiredBaseBani : Option Nat
  casDue25ExactBani : Option Rat
  casDue25RoundedBani : Option Bani
  nominalD212OptionDeadline : Option Day
  adjustedD212OptionDeadline : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art148_150MissingFacts (f : Art148_150Facts)
    (st : Art148_150Status) : List FactKey :=
  match st with
  | .needsJan1HgMinimumWageForYear =>
      if f.suppliedJan1HgMinimumWageBani.isNone
      then [.inputFact "f_supplied_jan1_hg_minimum_wage_lei" []] else []
  | .needsOwnSystemNoPublicObligationConfirmation =>
      if f.noCompulsoryPublicPensionObligationArt150_1.isNone
      then [.inputFact "f_no_compulsory_public_pension_obligation_art150_1" []] else []
  | .needsChosenCasBase =>
      if f.chosenAnnualBaseBani.isNone
      then [.inputFact "f_chosen_annual_base_lei" []] else []
  | .needsVoluntaryOptionD212FilingDate =>
      if f.voluntaryOptionD212FiledDay.isNone
      then [.inputFact "f_voluntary_option_d212_filed_date" []] else []
  | _ => []

/-- Arts. 148(1)-(4) & 150(1)-(2) (coordinated with Art. 135^1(3) & Art. 122(3)):
    - Checks Art. 150(1) pensioner and own-system exemptions (requiring explicit confirmation of absence of
      compulsory public pension obligation for own-system members).
    - Applies Art. 150(2) salary exemption strictly to IP (`lit. b^1)`), preserving independent real/norm and
      gross sports-contract income (`lit. b)`) in the Art. 148(3) cumulative base.
    - Resolves the Jan 1 HG minimum wage from the stored wage schedule (a wage the user gives stands in where
      no stored wage is in force; an income year whose 1 January lies before the first stored wage is answered
      with `beforeCoverage`), evaluates 12 MW / 24 MW floors, rejects under-floor chosen bases without
      silent clamping, and verifies Art. 148(4) voluntary option timeliness against the Art. 122(3) D212 deadline. -/
def evalArt148To150AnnualCasBaseAndExemptions (f : Art148_150Facts) : Verdict Art148_150Result :=
  let mk (st : Art148_150Status) (e150_1 e150_2 : Art135CasTriStatus)
      (mwOpt cumOpt t12Opt t24Opt flrOpt : Option Nat := none)
      (casEx : Option Rat := none) (casRnd : Option Bani := none)
      (nomD adjD : Option Day := none) : Art148_150Result := {
    status := st
    art150_1ExemptionApplied := e150_1
    art150_2IpSalaryExemptionApplied := e150_2
    jan1MinimumWageUsedBani := mwOpt
    cumulatedApplicableIncomeArt148_3Bani := cumOpt
    lowerThreshold12MinimumWageBani := t12Opt
    upperThreshold24MinimumWageBani := t24Opt
    minimumRequiredBaseBani := flrOpt
    casDue25ExactBani := casEx
    casDue25RoundedBani := casRnd
    nominalD212OptionDeadline := nomD
    adjustedD212OptionDeadline := adjD
    missingFacts := art148_150MissingFacts f st
  }
  if isBeforeWageCoverage f.incomeYear then
    .blocked beforeWageCoverage
  else
    .value <|
  if f.isPensionerArt150_1 then
    mk .exemptUnderArt150_1Pensioner .yes .notApplicable none (some 0) none none (some 0) (some 0) (some 0)
  else
    let ownSysCheck : Except Art148_150Result Bool :=
      if !f.insuredInOwnSystemArt150_1 then .ok false
      else
        match f.noCompulsoryPublicPensionObligationArt150_1 with
        | none => .error (mk .needsOwnSystemNoPublicObligationConfirmation .unresolved .unresolved)
        | some true => .ok true
        | some false => .ok false
    match ownSysCheck with
    | .error errRes => errRes
    | .ok true =>
        mk .exemptUnderArt150_1OwnSystemNoPublicObligation .yes .notApplicable none (some 0) none none (some 0) (some 0) (some 0)
    | .ok false =>
        -- Art. 150(2) exempts IP ONLY (never independent real, norm, or sports gross!).
        let ipExempt : Bool := f.hasSalaryIncomeArt150_2 && f.ipNetArt72_72s1_73Bani > 0
        let ipCounted : Nat := if f.hasSalaryIncomeArt150_2 then 0 else f.ipNetArt72_72s1_73Bani
        let indepTotal : Nat :=
          f.independentNetRealArt68_68s3Bani +
          f.independentAnnualNormArt69Bani +
          f.sportsContractGrossArt68s1Bani
        let cumulated : Nat := indepTotal + ipCounted
        let e150_2Out : Art135CasTriStatus :=
          if f.ipNetArt72_72s1_73Bani == 0 then .notApplicable
          else if f.hasSalaryIncomeArt150_2 then .yes else .no
        if ipExempt && indepTotal == 0 then
          -- B2: Art. 148(4) voluntary option applies ONLY to Art. 148(1) taxpayers realizing non-exempt Art. 137(1)(b)/(b^1)
          -- income below 12 MW — NEVER Art. 150(2)-exempt IP-only individuals!
          if f.optsVoluntaryBelow12MinimumWageArt148_4 then
            mk .voluntaryOptionIneligibleZeroOrExemptIncomeArt148_4 .no .yes none (some 0)
          else
            mk .exemptIpOnlyUnderArt150_2NoOtherTaxableIncome .no .yes none (some 0) none none (some 0) (some 0) (some 0)
        else if cumulated == 0 && f.optsVoluntaryBelow12MinimumWageArt148_4 then
          -- B2: Zero Art. 137(1)(b)/(b^1) income is outside D212 Art. 148(4) (requires a CNPP contract under Law 360/2023)!
          mk .voluntaryOptionIneligibleZeroOrExemptIncomeArt148_4 .no e150_2Out none (some 0)
        else
          let mwOpt : Option Nat :=
            match evalJan1MinimumWageBani f.incomeYear with
            | some w => some w
            | none => f.suppliedJan1HgMinimumWageBani
          match mwOpt with
          | none => mk .needsJan1HgMinimumWageForYear .no e150_2Out none (some cumulated)
          | some 0 => mk .invalidMinimumWageOrOptionDate .no e150_2Out none (some cumulated)
          | some mw =>
              if f.suppliedJan1HgMinimumWageBani.any (· != mw) then
                mk .invalidMinimumWageOrOptionDate .no e150_2Out (some mw) (some cumulated)
              else
              let t12 : Nat := art148LowerThresholdMult * mw
              let t24 : Nat := art148UpperThresholdMult * mw
              let nomDue : Day := ymd ((f.incomeYear + 1 : Nat) : Int) 5 25
              let adjDue : Option Day :=
                match RoFiscal.Procedure.CpfBridge.d212AnnualDueDateVerdict (f.incomeYear : Int) with
                | .value d => some d
                | _ => none
              if cumulated ≥ t12 then
                let minFloor : Nat := if cumulated ≥ t24 then t24 else t12
                match f.chosenAnnualBaseBani with
                | none =>
                    mk .needsChosenCasBase .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some minFloor)
                      none none (some nomDue) adjDue
                | some chosen =>
                    if chosen < minFloor then
                      mk .chosenBaseBelowMinimumFloor .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some minFloor)
                        none none (some nomDue) adjDue
                    else
                      let casEx : Rat := art135StandardCasRate.exactBani (chosen : Bani)
                      let casRnd : Bani := roundHalfUpRat casEx
                      let st := match adjDue with
                        | some _ => .mandatoryCasCalculated
                        | none => .mandatoryCasNominalOnlyOutsideCalendarRange
                      mk st .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some minFloor)
                        (some casEx) (some casRnd) (some nomDue) adjDue
              else
                -- Below 12 MW: mandatory CAS = 0 unless voluntary Art. 148(4) option exercised timely via D212.
                if !f.optsVoluntaryBelow12MinimumWageArt148_4 &&
                    (f.chosenAnnualBaseBani.any (· > 0) || f.voluntaryOptionD212FiledDay.isSome) then
                  mk .voluntaryEvidenceWithoutElection .no e150_2Out (some mw) (some cumulated) (some t12) (some t24)
                    none none none (some nomDue) adjDue
                else if !f.optsVoluntaryBelow12MinimumWageArt148_4 then
                  mk .below12MinimumWageNoMandatoryCas .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some 0)
                    (some 0) (some 0) (some nomDue) adjDue
                else
                  match f.voluntaryOptionD212FiledDay with
                  | none =>
                      mk .needsVoluntaryOptionD212FilingDate .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some t12)
                        none none (some nomDue) adjDue
                  | some filed =>
                      -- Only a return for a completed income year is assessed here (Art. 122(3)).
                      if filed < ymd ((f.incomeYear : Int) + 1) 1 1 then
                        mk .filingBeforeIncomeYearClosed .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some t12)
                          none none (some nomDue) adjDue
                      else
                        match adjDue with
                        | some cutoff =>
                            if filed > cutoff then
                              mk .voluntaryCasOptionFiledAfterDeadline .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some 0)
                                (some 0) (some 0) (some nomDue) (some cutoff)
                            else
                              match f.chosenAnnualBaseBani with
                              | none =>
                                  mk .needsChosenCasBase .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some t12)
                                    none none (some nomDue) (some cutoff)
                              | some chosen =>
                                  if chosen < t12 then
                                    mk .chosenBaseBelowMinimumFloor .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some t12)
                                      none none (some nomDue) (some cutoff)
                                  else
                                    let casEx : Rat := art135StandardCasRate.exactBani (chosen : Bani)
                                    let casRnd : Bani := roundHalfUpRat casEx
                                    mk .voluntaryCasOptionTimely .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some t12)
                                      (some casEx) (some casRnd) (some nomDue) (some cutoff)
                        | none =>
                            -- Outside 2025-2032 holiday calendar: on/before May 25 is unambiguously timely;
                            -- after May 25 cannot be declared late without the CPF Art. 75 rollover calendar!
                            if filed ≤ nomDue then
                              match f.chosenAnnualBaseBani with
                              | none =>
                                  mk .needsChosenCasBase .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some t12)
                                    none none (some nomDue) none
                              | some chosen =>
                                  if chosen < t12 then
                                    mk .chosenBaseBelowMinimumFloor .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some t12)
                                      none none (some nomDue) none
                                  else
                                    let casEx : Rat := art135StandardCasRate.exactBani (chosen : Bani)
                                    let casRnd : Bani := roundHalfUpRat casEx
                                    mk .voluntaryCasOptionNominalOnlyOutsideCalendarRange .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some t12)
                                      (some casEx) (some casRnd) (some nomDue) none
                            else
                              mk .voluntaryCasOptionTimelinessUnresolvedOutsideCalendar .no e150_2Out (some mw) (some cumulated) (some t12) (some t24) (some t12)
                                none none (some nomDue) none

/-!
## 10. Universal Statutory Invariants & Kernel Regressions
-/

/-- Universal Art. 135^1(3) invariant: for 2025 and 2026, annual Jan-1 minimum wage is strictly 4,050 lei
    (`405,000 bani`) regardless of concurrent mid-year wages. Conflicting January evidence withholds the result. -/
theorem art135_1_3_jan1_2025_2026_ignores_midyear (c : Art135ContributionKind)
    (hc : c ≠ .nonTitleVContributionOrTax) (y : Nat) (hy : y = 2025 ∨ y = 2026)
    (wages : List Nat) (sup : Option Nat) :
    (evalArt135TitleVScopeAndMinimumWage
      ⟨c, .annualJan1Art148CasThresholds, y, none, none, wages, none, sup, .notApplicableDomestic, none⟩).map
        (·.selectedMinimumWageBani)
      = .value (if sup.any (· != 405000) then none else some 405000) := by
  have hjan := jan1MinimumWageBani_eq y hy
  have hcov : isBeforeWageCoverage y = false := by rcases hy with rfl | rfl <;> decide +kernel
  rcases hy with rfl | rfl <;> cases c <;>
    simp_all [evalArt135TitleVScopeAndMinimumWage, Core.Verdict.map] <;>
    split <;> rfl

/-- Universal Art. 137(2) invariant: Art. 60 PIT exemption NEVER waives CAS on salary income once
    coordination and Romanian declaration duty are confirmed. -/
theorem art137_2_preserves_salary_cas_under_art60 (y : Nat) (hy : evalCasYearCovered y = .value ()) :
    (evalArt136And137CasTaxpayerAndScope
      ⟨.residentIndividualLitA, .salaryOrAssimilatedLitA, y, some true, some true,
       none, none, none, none, none, true⟩).map (·.incomeSubjectToCasArt137) = .value .yes := by
  simp [evalArt136And137CasTaxpayerAndScope, Art136EntityCategory.isIndividual, hy, Core.Verdict.bind,
    Core.Verdict.map]

/-- Universal Art. 139(4) invariant: administrator/censor/committee remuneration enters the monthly CAS base
    identically regardless of entity affiliation, pensioner status, or CIM employee status. -/
theorem art139_4_invariant_to_affiliation_pensioner_employment_contract (y base adm exc : Nat)
    (ext1 pen1 cim1 ext2 pen2 cim2 : Bool) (entries : List Art140EmployeeBaseEntry) :
    evalArt139And140SalaryAndEmployerCasBase
      ⟨y, some true, false, base, adm, ext1, pen1, cim1, .none, 0, none, none, none, none, none, exc, entries, none, none, none⟩ =
    evalArt139And140SalaryAndEmployerCasBase
      ⟨y, some true, false, base, adm, ext2, pen2, cim2, .none, 0, none, none, none, none, none, exc, entries, none, none, none⟩ := by
  have noAllowance (ext pen cim : Bool) : delegationAmounts
      ⟨y, some true, false, base, adm, ext, pen, cim, .none, 0, none, none, none, none, none, exc, entries, none, none, none⟩ =
        .ok (0, 0) := rfl
  simp only [evalArt139And140SalaryAndEmployerCasBase, noAllowance, art139_140MissingFacts, Bool.false_eq_true, ite_false]

/-- Universal Art. 144 + Art. 146(6) invariant: in every tax year with a stored CAS rate, CNAS sickness
    CAS base NEVER exceeds `5 * G`. -/
theorem art144_capped_at_five_bass (y amt g : Nat) (hy : evalCasYearCovered y = .value ()) (hg : 0 < g) :
    (evalArt144And145SpecialInstitutionalCasBase
      ⟨.cnasSicknessArt1_2OptionalOug158, y, some amt, some g, none, none⟩).map (·.cappedMonthlyCasBaseBani)
      = .value (some (min amt (5 * g))) := by
  cases g with
  | zero => omega
  | succ g' =>
      simp [evalArt144And145SpecialInstitutionalCasBase, art145BassCeilingMult, hy, Core.Verdict.bind,
        Core.Verdict.map]

/-- Universal Art. 145(2) spouse invariant: in every tax year with a stored CAS rate, accompanying spouse
    CAS base NEVER exceeds `3 * lowestMW`. -/
theorem art145_2_spouse_capped_at_three_minimum_wage (y amt mw : Nat) (hy : evalCasYearCovered y = .value ()) (hmw : 0 < mw) :
    (evalArt144And145SpecialInstitutionalCasBase
      ⟨.accompanyingSpouseSuspendedArt145_1_b, y, some amt, none, some mw, none⟩).map (·.cappedMonthlyCasBaseBani)
      = .value (some (min amt (3 * mw))) := by
  cases mw with
  | zero => omega
  | succ mw' =>
      simp [evalArt144And145SpecialInstitutionalCasBase, art145SpouseMinimumWageMult, hy, Core.Verdict.bind,
        Core.Verdict.map]

/-- Universal Art. 150(2) invariant: in every income year with a stored minimum wage on 1 January, salary
    income exempts ONLY IP (`lit. b^1)`), NEVER sports gross or independent real/norm income (`lit. b)`). -/
theorem art150_2_salary_never_exempts_sports_or_independent (y indepReal indepNorm sportsGross ipNet : Nat)
    (hy : isBeforeWageCoverage y = false) (hpos : 0 < indepReal + indepNorm + sportsGross) :
    (evalArt148To150AnnualCasBaseAndExemptions
      ⟨y, some 405000, false, false, none, true, indepReal, indepNorm, sportsGross, ipNet, false, none, none⟩).map
        (·.cumulatedApplicableIncomeArt148_3Bani)
      = .value (some (indepReal + indepNorm + sportsGross)) := by
  have hne : ¬ (indepReal + indepNorm + sportsGross = 0) := by omega
  simp only [evalArt148To150AnnualCasBaseAndExemptions, hy, ↓reduceIte, Bool.false_eq_true,
    Bool.not_false, Nat.add_zero, Bool.and_false, Core.Verdict.map]
  congr 1
  split
  · simp_all
  · repeat (first | rfl | split)

set_option synthInstance.maxSize 1024 in
/-- Kernel-checked regression suite across all 7 evaluators (Arts. 135–150). -/
theorem art135_150_cas_checks :
    -- 1. Art. 135^1(2) lowest of [458200, 405000, 432500] = 405000; Art. 135^1(3) 2026 Jan-1 = 405000
    let lowestWageResult := evalArt135TitleVScopeAndMinimumWage
      ⟨.casPublicPension, .lowestConcurrentArt145SpouseCap, 2026, some true, none, [458200, 405000, 432500], none, none, .notApplicableDomestic, none⟩
    let rJan1 := evalArt135TitleVScopeAndMinimumWage
      ⟨.casPublicPension, .annualJan1Art148CasThresholds, 2026, none, none, [432500], none, none, .notApplicableDomestic, none⟩
    let rFor := evalArt135TitleVScopeAndMinimumWage
      ⟨.casPublicPension, .foreignIncomeRoutingArt135_2, 2026, none, none, [], none, none, .foreignBoardOrManagementArt139_1, some true⟩
    -- 2. Art. 136/137: Digital nomad 183d excluded vs 184d taxed; prosumer 27.00 kW non-OUG44 excluded vs 27.01 kW taxed; Art. 60 preserves CAS
    let rNom183 := evalArt136And137CasTaxpayerAndScope
      ⟨.nonResidentIndividualLitB, .independentActivityOrdinaryLitB, 2026, some true, some true, some true, some 183, none, none, none, false⟩
    let rNom184 := evalArt136And137CasTaxpayerAndScope
      ⟨.nonResidentIndividualLitB, .independentActivityOrdinaryLitB, 2026, some true, some true, some true, some 184, none, none, none, false⟩
    let rPros27 := evalArt136And137CasTaxpayerAndScope
      ⟨.residentIndividualLitA, .independentProsumerElectricitySaleLitB, 2026, some true, some true, none, none, some false, some true, some 2700, false⟩
    let rPros2701 := evalArt136And137CasTaxpayerAndScope
      ⟨.residentIndividualLitA, .independentProsumerElectricitySaleLitB, 2026, some true, some true, none, none, some false, some true, some 2701, false⟩
    -- 3. Art. 139(1)(j), 139(4), 140(1): domestic delegation cap + administrator pensioner included + employer 4%/8% aggregation
    let rSal := evalArt139And140SalaryAndEmployerCasBase
      ⟨2026, some true, false, 1000000, 500000, true, true, false,
       .employeeDomesticLitJ1, 100000, some 2300, some 10, none, some 1000000, some 20, 0,
       [⟨.particularConditions4Pct, 1000000, false⟩, ⟨.specialConditions8Pct, 500000, false⟩,
        ⟨.normalConditions, 800000, false⟩, ⟨.specialConditions8Pct, 300000, true⟩], none, none, none⟩
    -- 4. Art. 141(b) requires compulsory own-system obligation; Art. 142(b) 300 lei gift cap (500 -> 300 excl, 200 taxable)
    let r141Own := evalArt141And142CasExemptionsAndExclusions
      ⟨2026, .ownSocialInsuranceSystemLitB, some true, .noneArt142TaxableSalary, none, 500000, none, none, none, none, 0, none⟩
    let r141OwnNo := evalArt141And142CasExemptionsAndExclusions
      ⟨2026, .ownSocialInsuranceSystemLitB, some false, .noneArt142TaxableSalary, none, 500000, none, none, none, none, 0, none⟩
    let r142Gift := evalArt141And142CasExemptionsAndExclusions
      ⟨2026, .noneArt141, none, .holidayGiftOccasionLitB, some true, 50000, some 1, none, none, none, 0, none⟩
    -- 5. Art. 144 CNAS sickness capped at 5*9192=45960 (50000 -> 11490 CAS withheld); Art. 145(2) spouse capped at 3*4050=12150; diplomatic <= 90d outside
    let r144Cap := evalArt144And145SpecialInstitutionalCasBase
      ⟨.cnasSicknessArt1_2OptionalOug158, 2026, some 5000000, some 919200, none, none⟩
    let r145Sp := evalArt144And145SpecialInstitutionalCasBase
      ⟨.accompanyingSpouseSuspendedArt145_1_b, 2026, some 1500000, none, some 405000, none⟩
    let r145Dip90 := evalArt144And145SpecialInstitutionalCasBase
      ⟨.diplomaticTrainingOver90DaysArt145_1_c, 2026, some 1000000, some 919200, none, some 90⟩
    -- 6. Art. 139^1 / 147^1 foreign board 2025 -> 25% due 2026-05-25; pre-2021 rejected
    let r139s1 := evalArt139s1And147s1ForeignBoardCasAndD212
      ⟨.boardMemberCA, true, false, false, 2025, some true, some 4000000⟩
    let r139s1Old := evalArt139s1And147s1ForeignBoardCasAndD212
      ⟨.boardMemberCA, true, false, false, 2020, some true, some 4000000⟩
    -- 7. Art. 148/150: salaried sports(50,000) + IP(40,000) in 2025 -> IP exempt, sports >= 12*4050=48,600 -> floor 48,600;
    --    voluntary option below 12 MW timely on 2026-05-25 vs late on 2026-05-26
    let r148Sp := evalArt148To150AnnualCasBaseAndExemptions
      ⟨2025, none, false, false, none, true, 0, 0, 5000000, 4000000, false, none, some 4860000⟩
    let r148VolOk := evalArt148To150AnnualCasBaseAndExemptions
      ⟨2025, none, false, false, none, false, 2000000, 0, 0, 0, true, some (ymd 2026 5 25), some 4860000⟩
    let r148VolLate := evalArt148To150AnnualCasBaseAndExemptions
      ⟨2025, none, false, false, none, false, 2000000, 0, 0, 0, true, some (ymd 2026 5 26), some 4860000⟩
    lowestWageResult.map (·.selectedMinimumWageBani) = .value (some 405000) ∧
    rJan1.map (·.selectedMinimumWageBani) = .value (some 405000) ∧
    rFor.map (·.foreignRoutingRule) = .value (.foreignBoardRulesArt139_1_146_12_147_1) ∧
    rNom183.map (·.status) = .value (.excludedDigitalNomadUpTo183DaysLitB) ∧
    rNom184.map (·.incomeSubjectToCasArt137) = .value (.yes) ∧
    rPros27.map (·.status) = .value (.excludedProsumerUpTo27kWNonOug44) ∧
    rPros2701.map (·.incomeSubjectToCasArt137) = .value (.yes) ∧
    rSal.map (·.delegationNonTaxableCeilingBani) = .value (some 57500) ∧
    rSal.map (·.delegationTaxableExcessBani) = .value (some 42500) ∧
    rSal.map (·.individualMonthlyCasBaseExactBani) = .value (some 1542500) ∧
    rSal.map (·.employerTotalCasBaseArt140Bani) = .value (some 1500000) ∧
    rSal.map (·.employerCasDueExactBani) = .value (some 80000) ∧
    r141Own.map (·.status) = .value (.exemptUnderArt141) ∧
    r141OwnNo.map (·.status) = .value (.fullyIncludedInCasBase) ∧
    r142Gift.map (·.excludedAmountBani) = .value (some 30000) ∧
    r142Gift.map (·.taxableExcessInCasBaseBani) = .value (some 20000) ∧
    r144Cap.map (·.cappedMonthlyCasBaseBani) = .value (some 4596000) ∧
    r144Cap.map (·.casDueExactBani) = .value (some 1149000) ∧
    r144Cap.map (·.withheldFromBenefitBani) = .value (some 1149000) ∧
    r145Sp.map (·.cappedMonthlyCasBaseBani) = .value (some 1215000) ∧
    r145Sp.map (·.casDueExactBani) = .value (some 303750) ∧
    r145Dip90.map (·.status) = .value (.diplomaticTrainingAtMost90DaysOutsideArt145_1_c) ∧
    r139s1.map (·.status) = .value (.calculatedAndD212Required) ∧
    r139s1.map (·.d212FilingRequiredArt147_1) = .value (.yes) ∧
    r139s1.map (·.annualCasDueExactBani) = .value (some 1000000) ∧
    r139s1.map (·.adjustedD212DueDay) = .value (some (ymd 2026 5 25)) ∧
    r139s1Old = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    r148Sp.map (·.status) = .value (.mandatoryCasCalculated) ∧
    r148Sp.map (·.art150_2IpSalaryExemptionApplied) = .value (.yes) ∧
    r148Sp.map (·.cumulatedApplicableIncomeArt148_3Bani) = .value (some 5000000) ∧
    r148Sp.map (·.minimumRequiredBaseBani) = .value (some 4860000) ∧
    r148Sp.map (·.casDue25ExactBani) = .value (some 1215000) ∧
    r148VolOk.map (·.status) = .value (.voluntaryCasOptionTimely) ∧
    r148VolOk.map (·.casDue25ExactBani) = .value (some 1215000) ∧
    r148VolLate.map (·.status) = .value (.voluntaryCasOptionFiledAfterDeadline) := by
  decide +kernel

/-- Kernel regressions for ALL blocking (B1-B2) and non-blocking (N2-N5) findings in `neon2_crossval_art135_150.md`. -/
theorem art135_150_crossval_checks :
    -- B1: Individual exemptUnderArt141 = true preserves employer Art. 140(1) 4% deosebite base & 400 lei CAS!
    let b1Emp := evalArt139And140SalaryAndEmployerCasBase
      ⟨2026, some true, true, 0, 0, false, false, false, .none, 0, none, none, none, none, none, 0,
       [⟨.particularConditions4Pct, 1000000, false⟩], none, none, none⟩
    -- B2: Pre-enactment historical regimes referred (2020 Art. 148, 2021 Art. 142(b) 300 lei, 2022 Art. 142(aa^1) 33%,
    --     2017 Art. 139/140 & Art. 144/145); Art. 148(4) rejects Art. 150(2)-exempt IP-only and zero-income voluntary options!
    let b2_2020 := evalArt148To150AnnualCasBaseAndExemptions
      ⟨2020, some 223000, false, false, none, false, 6000000, 0, 0, 0, false, none, some 2676000⟩
    let b2_gift21 := evalArt141And142CasExemptionsAndExclusions
      ⟨2021, .noneArt141, none, .holidayGiftOccasionLitB, some true, 50000, some 1, none, none, none, 0, none⟩
    let b2_33_22 := evalArt141And142CasExemptionsAndExclusions
      ⟨2022, .noneArt141, none, .monthly33PctCappedBenefitLitAA1, some true, 50000, none, none, some 500000, some 100000, 0, none⟩
    let b2_sal17 := evalArt139And140SalaryAndEmployerCasBase
      ⟨2017, some true, false, 1000000, 0, false, false, false, .none, 0, none, none, none, none, none, 0, [], none, none, none⟩
    let b2_144_17 := evalArt144And145SpecialInstitutionalCasBase
      ⟨.cnasSicknessArt1_2OptionalOug158, 2017, some 1000000, some 313100, none, none⟩
    let b2_volIpEx := evalArt148To150AnnualCasBaseAndExemptions
      ⟨2025, none, false, false, none, true, 0, 0, 0, 4000000, true, some (ymd 2026 5 25), some 4860000⟩
    let b2_volZero := evalArt148To150AnnualCasBaseAndExemptions
      ⟨2025, none, false, false, none, false, 0, 0, 0, 0, true, some (ymd 2026 5 25), some 4860000⟩
    -- N2: Digital nomad days = 500 rejected
    let n2Days500 := evalArt136And137CasTaxpayerAndScope
      ⟨.nonResidentIndividualLitB, .independentActivityOrdinaryLitB, 2026, some true, some true, some true, some 500, none, none, none, false⟩
    -- N3: Delegation travelDays = 100 rejected
    let n3Trav100 := evalArt139And140SalaryAndEmployerCasBase
      ⟨2026, some true, false, 1000000, 0, false, false, false, .employeeDomesticLitJ1, 100000, some 2300, some 100, none, some 1000000, some 20, 0, [], none, none, none⟩
    -- N4: Art. 139^1 / 147^1 gross = 0 -> zeroRemunerationNoCasDue, d212FilingRequired = .no
    let n4Zero := evalArt139s1And147s1ForeignBoardCasAndD212
      ⟨.boardMemberCA, true, false, false, 2025, some true, some 0⟩
    -- N5: Prosumer > 27 kW (50.00 kW) decides without asking OUG 44/contract; ANOFM payer skips individual declaration prompt
    let n5Pros50 := evalArt136And137CasTaxpayerAndScope
      ⟨.residentIndividualLitA, .independentProsumerElectricitySaleLitB, 2026, some true, some true, none, none, none, none, some 5000, false⟩
    let n5Anofm := evalArt136And137CasTaxpayerAndScope
      ⟨.anofmUnemploymentBudgetLitD, .unemploymentAllowanceLitC, 2026, some true, none, none, none, none, none, none, false⟩
    b1Emp.map (·.status) = .value (.exemptUnderArt141) ∧
    b1Emp.map (·.individualCasDue25ExactBani) = .value (some 0) ∧
    b1Emp.map (·.employerTotalCasBaseArt140Bani) = .value (some 1000000) ∧
    b1Emp.map (·.employerCasDueExactBani) = .value (some 40000) ∧
    b2_2020 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    b2_gift21 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    b2_33_22 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    b2_sal17 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    b2_144_17 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    b2_volIpEx.map (·.status) = .value (.voluntaryOptionIneligibleZeroOrExemptIncomeArt148_4) ∧
    b2_volZero.map (·.status) = .value (.voluntaryOptionIneligibleZeroOrExemptIncomeArt148_4) ∧
    n2Days500.map (·.status) = .value (.invalidDaysPresentExceedsYear) ∧
    n3Trav100.map (·.status) = .value (.invalidTravelDaysInMonth) ∧
    n4Zero.map (·.status) = .value .zeroRemunerationNoCasDue ∧ n4Zero.map (·.d212FilingRequiredArt147_1) = .value .no ∧
    n5Pros50.map (·.status) = .value .inCasScope ∧ n5Pros50.map (·.prosumerExcluded) = .value .no ∧
    n5Anofm.map (·.status) = .value .inCasScope ∧ n5Anofm.map (·.incomeSubjectToCasArt137) = .value .yes := by
  decide +kernel

/-- The two annual thresholds are inclusive. Exactly 12 or 24 wages already require
    the corresponding minimum base, even where the taxpayer has not chosen one. -/
theorem art148_inclusive_thresholds :
    let assess := fun income => evalArt148To150AnnualCasBaseAndExemptions
      ⟨2025, none, false, false, none, false, income, 0, 0, 0, false, none, none⟩
    (assess 4859999).map (·.status) = .value .below12MinimumWageNoMandatoryCas ∧
    (assess 4860000).map (·.minimumRequiredBaseBani) = .value (some 4860000) ∧
    (assess 9719999).map (·.minimumRequiredBaseBani) = .value (some 4860000) ∧
    (assess 9720000).map (·.minimumRequiredBaseBani) = .value (some 9720000) := by
  decide +kernel

/-- The three-salary cap of `Art. 139(1) lit. j)` binds. Employer bases remain independent of
    individual travel evidence, and unused gift exemptions stay with each recipient. A tax year
    before the first stored CAS rate is before coverage. -/
theorem art139_142_independent_limits :
    let f : Art139_140Facts :=
      ⟨2026, some true, false, 1000000, 0, false, false, true, .employeeDomesticLitJ1,
       100000, some 2000, some 20, none, some 30000, some 20, 0,
       [⟨.otherConditions0Pct, 1000000, false⟩, ⟨.particularConditions4Pct, 1000000, false⟩],
       some 5, none, none⟩
    let may := evalArt139And140SalaryAndEmployerCasBase f
    let beforeCoverage := evalArt139And140SalaryAndEmployerCasBase { f with taxYear := 2024 }
    let incomplete := evalArt139And140SalaryAndEmployerCasBase { f with travelDays := none }
    let gifts := evalArt141And142CasExemptionsAndExclusions
      ⟨2026, .noneArt141, none, .holidayGiftOccasionLitB, some true, 60000,
       some 2, none, none, none, 0, some [50000, 10000]⟩
    beforeCoverage = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    may.map (·.delegationNonTaxableCeilingBani) = .value (some 90000) ∧
    may.map (·.delegationTaxableExcessBani) = .value (some 10000) ∧
    may.map (·.individualCasDue25ExactBani) = .value (some 252500) ∧
    incomplete.map (·.employerTotalCasBaseArt140Bani) = .value (some 2000000) ∧
    incomplete.map (·.employerCasDueExactBani) = .value (some 40000) ∧
    gifts.map (·.excludedAmountBani) = .value (some 40000) ∧
    gifts.map (·.taxableExcessInCasBaseBani) = .value (some 20000) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The CAS of a minimum-wage salary of `4,325 lei` without its exempt part (`OUG 54/2026 Art. 60(1)`), as (status, base,
    CAS, missing facts): `1,031.25 lei` on `4,125 lei` in February 2027, `1,056.25 lei` on `4,225 lei` in July 2027, and
    `1,081.25 lei` on the whole salary in January 2028. The amount is asked while a salary may contain it. An amount above
    the one in force is refused. `500 lei` of administrator pay beside the salary enter the base in full and change
    neither the question nor the amount: `1,156.25 lei` on `4,625 lei`. Administrator pay alone carries no exempt part:
    `1,000 lei` on `4,000 lei`, and a stated amount is refused. -/
theorem art139_minimum_wage_exempt_amount :
    let cas (year month gross : Nat) (exempt : Option Rat) (administrator : Nat := 0) :=
      (evalArt139And140SalaryAndEmployerCasBase
        ⟨year, some true, false, gross, administrator, false, false, decide (0 < gross), .none, 0, none, none, none, none,
         none, 0, [], some month, none, exempt⟩).map
        fun r => (r.status, r.individualMonthlyCasBaseExactBani, r.individualCasDue25ExactBani, r.missingFacts)
    let asked := Verdict.value (Art139_140Status.needsMinimumWageExemptAmount, (none : Option Rat), (none : Option Rat),
      [FactKey.inputFact "f_minimum_wage_exempt_amount_lei" []])
    cas 2027 2 432500 (some 20000) = .value (.calculated, some 412500, some 103125, []) ∧
    cas 2027 2 432500 (some 0) = .value (.calculated, some 432500, some 108125, []) ∧
    cas 2027 2 432500 none = asked ∧
    cas 2027 2 460000 none = asked ∧
    cas 2027 2 460001 none = .value (.calculated, some 460001, some (460001 / 4), []) ∧
    cas 2027 2 432500 none 50000 = asked ∧
    cas 2027 2 432500 (some 20000) 50000 = .value (.calculated, some 462500, some 115625, []) ∧
    cas 2027 2 0 none 400000 = .value (.calculated, some 400000, some 100000, []) ∧
    cas 2027 2 0 (some 20000) 400000 = .value (.invalidMinimumWageExemptAmount, none, none, []) ∧
    cas 2027 7 432500 (some 10000) = .value (.calculated, some 422500, some 105625, []) ∧
    cas 2027 7 432500 (some 20000) = .value (.invalidMinimumWageExemptAmount, none, none, []) ∧
    cas 2028 1 432500 none = .value (.calculated, some 432500, some 108125, []) ∧
    cas 2028 1 432500 (some 10000) = .value (.invalidMinimumWageExemptAmount, none, none, []) := by
  decide +kernel

/-!
## 11. Art. 148(2) Threshold Helpers and Universal 12 MW / 24 MW Cliff Proofs
-/

/-- Art. 148 alin. (2): minimum mandatory annual CAS base (in bani) for PFA net income `x` and January MW `mw` (Art. 135^1(3)). -/
def minBase (minimumWage x : Bani) : Bani :=
  if x < 12 * minimumWage then 0
  else if x < 24 * minimumWage then 12 * minimumWage
  else 24 * minimumWage

/-- Independent relational specification of Art. 148 alin. (2). -/
def PermittedMinBase (minimumWage x b : Bani) : Prop :=
  (x < 12 * minimumWage ∧ b = 0) ∨
  (12 * minimumWage ≤ x ∧ x < 24 * minimumWage ∧ b = 12 * minimumWage) ∨
  (24 * minimumWage ≤ x ∧ b = 24 * minimumWage)

/-- Exact rational minimum CAS due in bani (`minBase * 25 / 100`). -/
def minDueExact (minimumWage x : Bani) : Rat :=
  art135StandardCasRate.exactBani (minBase minimumWage x)

/-- Integer minimum CAS due when `minBase` is a multiple of 4 (always true since 0, 12, 24 are divisible by 4). -/
def minDueBani (minimumWage x : Bani) : Bani :=
  if x < 12 * minimumWage then 0
  else if x < 24 * minimumWage then 3 * minimumWage
  else 6 * minimumWage

/-- Equivalence between the functional rule and the independent relational spec (for all `mw > 0`). -/
theorem minBase_spec (mw x b : Bani) (hmw : 0 < mw) :
    PermittedMinBase mw x b ↔ b = minBase mw x := by
  unfold PermittedMinBase minBase
  grind

/-- Exactness bridge: `minDueBani` equals exact `25%` of `minBase` with zero truncation error for all `mw, x`. -/
theorem minDueBani_exact (mw x : Bani) :
    minDueBani mw x * 4 = minBase mw x := by
  unfold minDueBani minBase
  grind

/-- Universal tax cliff at 12 MW: earning 1 extra ban increases mandatory CAS by exactly `3 * mw`. -/
theorem cliff12 (mw : Bani) (hmw : 0 < mw) :
    minDueBani mw (12 * mw) - minDueBani mw (12 * mw - 1) = 3 * mw := by
  unfold minDueBani
  grind

/-- Universal tax cliff at 24 MW: earning 1 extra ban increases mandatory CAS by exactly `3 * mw`. -/
theorem cliff24 (mw : Bani) (hmw : 0 < mw) :
    minDueBani mw (24 * mw) - minDueBani mw (24 * mw - 1) = 3 * mw := by
  unfold minDueBani
  grind

/-- Universal strict non-monotonicity: earning +1 ban across `12 * mw` strictly lowers net-of-CAS income for all `mw > 0`. -/
theorem net_of_cas_drops_at_12 (mw : Bani) (hmw : 0 < mw) :
    12 * mw - minDueBani mw (12 * mw) < (12 * mw - 1) - minDueBani mw (12 * mw - 1) := by
  have hc := cliff12 mw hmw
  grind

/-- Universal strict non-monotonicity at `24 * mw`. -/
theorem net_of_cas_drops_at_24 (mw : Bani) (hmw : 0 < mw) :
    24 * mw - minDueBani mw (24 * mw) < (24 * mw - 1) - minDueBani mw (24 * mw - 1) := by
  have hc := cliff24 mw hmw
  grind

theorem art135_150_missing_facts_examples :
    (evalArt135TitleVScopeAndMinimumWage
      ⟨.casPublicPension, .generalDefinitionArt135_1_1, 2026, none, none, [], none, none, .notApplicableDomestic, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_approved_by_hg_or_normative_act" []] ∧
    (evalArt136And137CasTaxpayerAndScope
      ⟨.nonResidentIndividualLitB, .salaryOrAssimilatedLitA, 2026, some true, none, none, none, none, none, none, false⟩).map (·.missingFacts) =
      .value [.inputFact "f_is_digital_nomad_oug194" []] ∧
    (evalArt139And140SalaryAndEmployerCasBase
      ⟨2026, some true, false, 100000, 0, false, false, true, .foreignEmployeeInRomaniaLitK, 50000, none, none, none, none, none, 0, [], none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_public_daily_diurna_lei" [], .inputFact "f_travel_days" []] ∧
    (evalArt141And142CasExemptionsAndExclusions
      ⟨2026, .noneArt141, none, .monthly33PctCappedBenefitLitAA1, some true, 50000, none, none, none, none, 0, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_monthly_base_salary_for33_pct_lei" [], .inputFact "f_item_specific_sub_cap_lei" []] ∧
    (evalArt144And145SpecialInstitutionalCasBase
      ⟨.accompanyingSpouseSuspendedArt145_1_b, 2026, some 500000, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_lowest_active_minimum_wage_lei" []] ∧
    (evalArt139s1And147s1ForeignBoardCasAndD212
      ⟨.administrator, true, false, false, 2026, some true, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_annual_gross_cash_and_benefits_lei" []] ∧
    (evalArt148To150AnnualCasBaseAndExemptions
      ⟨2026, none, false, true, none, false, 0, 0, 0, 0, false, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_no_compulsory_public_pension_obligation_art150_1" []] := by
  decide +kernel

end RoFiscal.Articles.Art135_150_Cas
