-- ABOUTME: Formalizes Fiscal Code Arts. 219, 220, 220^6, 220^7, and 220^8 (cross-border social contributions, CAM calculation/distribution/D112/retroactive arrears, and Title V transitional rules).
-- ABOUTME: Pins 45 Title V SHA-256 digests in T06 and proves the CAM distribution, effective-date, prior-period and date-consistency invariants.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T06
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Articles.Art146
import RoFiscal.Articles.Art168

namespace RoFiscal.Articles.Art219_220s8

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.Art146

/-!
## 1. Pinned Statutory Corpus Citations (Title V Paragraphs in `T06`)
-/

/-- Exact `normalize_v1` SHA-256 citation check against `RoFiscal.Generated.CF.T06.tree` (Title V). -/
private def citeMatchesT06 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T06.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
           | none => false
           | some p => !p.repealed && p.textSha == c.textSha

/-- Pinned Title V digests (`Arts. 147(1), (1^1), (4), (13), (15), 180(1)-(2), 216(1)-(4), 219(1)-(4), 220(1)-(4), 220^1, 220^3(1), 220^4(1)-(2),
    220^5, 220^6(1)-(7) active, 220^7(1)-(3) active, 220^8(1)-(7)` in `T06`). -/
def art219_220s8_cites : List Cite := [
  { art := 14700, para := 100, textSha := 0xcc45c33bf46a4a02df450ea98b79cc7d960bdb7d76c6a5a00d764210dfe8bf22 }, -- Art. 147(1)
  { art := 14700, para := 101, textSha := 0x61904736989ed015fcd3af4b341b8186e7c8005f1194f9647df6638eceb2c84b }, -- Art. 147(1^1)
  { art := 14700, para := 400, textSha := 0x571436de15cf33967ec9fdc1861cb1ac9d3ea9d208e56164fdc1e9c18e8b4944 }, -- Art. 147(4)
  { art := 14700, para := 1300, textSha := 0x587440033965f3dd41cc74a1967ce8cb1eec3dfefedf0e987605d2a8fc9f2a31 }, -- Art. 147(13)
  { art := 14700, para := 1500, textSha := 0x888c949d46789c2f516165a6e2b82ee14371e5e64810384efd5bce6790fd8d5d }, -- Art. 147(15)
  { art := 18000, para := 100, textSha := 0x97e7af120b7df029701f0efd52883a506336842dbb98292c99f0b4a01081eb72 }, -- Art. 180(1)
  { art := 18000, para := 200, textSha := 0xa4a5616fb5dbb763022f6455b81aa87fbbbf4d90beb63c73a11bd44c88e4fdc0 }, -- Art. 180(2)
  { art := 21600, para := 100, textSha := 0xa438c5abdcdf2fa713a8738f22c56488a7fdfd3dca169dedeb5d00a68c87680a }, -- Art. 216(1)
  { art := 21600, para := 200, textSha := 0xd0e89b398e4444d3371f620395892805a8773c85c7f536fa9dd35d074d63304b }, -- Art. 216(2)
  { art := 21600, para := 300, textSha := 0xc4add817a70c521b85ac742fb80deca55f91d248d93126d74c0db3732aa93d8f }, -- Art. 216(3)
  { art := 21600, para := 400, textSha := 0x523560b31024d73604c0fc6e9a7e5819f7bb95580ace9f393b14f983be0778f7 }, -- Art. 216(4)
  { art := 21900, para := 100, textSha := 0xd0dde27de18cfa8cbffce5ede03903682a463b9c39e88aa6ff0bb85fe45026d2 }, -- Art. 219(1)
  { art := 21900, para := 200, textSha := 0xb245c544d50b823d70e8f1653f687c821a3b22b6c9d71d3b25c4f5435791e2fa }, -- Art. 219(2)
  { art := 21900, para := 300, textSha := 0x0230e0087723998c11bb693cccff1bbf4ef8fcb92c1f11a696b26589dba88a16 }, -- Art. 219(3)
  { art := 21900, para := 400, textSha := 0x57b6cc20369a537a44b134e0ef21ee9a68fd0b0632fd2b77cbd0af30d8d71b82 }, -- Art. 219(4)
  { art := 22000, para := 100, textSha := 0x04b3aa2096690743df095ba3e8e9f9c7608adb3a18143063c70a9e4a7d76e0aa }, -- Art. 220(1)
  { art := 22000, para := 200, textSha := 0x1fe055d51cf7488d231ef0400f765c950915d0c64d246e391dcdacf85e5bb630 }, -- Art. 220(2)
  { art := 22000, para := 300, textSha := 0x9564466303f627d4f6f268afdcf0d881bf75fdd64051c4f4537f4ad240200661 }, -- Art. 220(3)
  { art := 22000, para := 400, textSha := 0x289d5af8fd84b60cff6931762efcb3432c7216e11951a9bcec755277ac803f9a }, -- Art. 220(4)
  { art := 22001, para := 0,   textSha := 0x95acf7add76ef837537f7ebc794ac040e29efdcc447472937e23a4f30ff2b3c0 }, -- Art. 220^1
  { art := 22003, para := 100, textSha := 0x89d52f61133aba05877fa20a0947f2f9190847e7c9ee8ed8cd70e2118e704ade }, -- Art. 220^3(1)
  { art := 22004, para := 100, textSha := 0xfdb3c101f0afb49f7453e1675a13b74044284a3323069dbb148cc0411af30ddd }, -- Art. 220^4(1)
  { art := 22004, para := 200, textSha := 0xbf00d37bc7df4cca9e386bc8e18c314cca58d6f5f420d083eaa0a464e113b29c }, -- Art. 220^4(2)
  { art := 22005, para := 0,   textSha := 0x3453946858a564a26ce7f0285b3bb18e1c2444aeea1be226a9ee4ac55d15dfba }, -- Art. 220^5
  { art := 22006, para := 100, textSha := 0xd4ffaf3ea39c8e8a38339abe30a45c55072c67d80c880730c96d421296d0c361 }, -- Art. 220^6(1)
  { art := 22006, para := 200, textSha := 0x08eea5dc9b2c9ec4f3c20a06d32f35fd913bf8e228323d6fbd1022f17603a9b2 }, -- Art. 220^6(2)
  { art := 22006, para := 201, textSha := 0x24610803c5badea8d4f31d7e77e7deff46568be59adfdd482f424436ff15b179 }, -- Art. 220^6(2^1)
  { art := 22006, para := 202, textSha := 0xdf117f26b7452af6fb610552fa1fc74a033192053fc70557d90d06a4f6f67898 }, -- Art. 220^6(2^2)
  { art := 22006, para := 203, textSha := 0x49883eb02115a21c4b947b2a59da6da284019a7ccbf884395082eedfbcec93ec }, -- Art. 220^6(2^3)
  { art := 22006, para := 300, textSha := 0x5e9468e75f221884f3b75aa4ece11caaeca5b4af74c2e51983d69482488c77ec }, -- Art. 220^6(3)
  { art := 22006, para := 400, textSha := 0x7a24582456808ec78a85a9c550567fe697f088fb48e1be6814bdd6b43bc14f04 }, -- Art. 220^6(4)
  { art := 22006, para := 500, textSha := 0xe37fab04076b1e48d41c1c5d115fa69e52a475ebf2dcc85c562b2f4c1cbbae26 }, -- Art. 220^6(5)
  { art := 22006, para := 600, textSha := 0x821407098e2d9f279f17ac5e5a82d5e3f24c39c0ec754c4687e14b69354212e1 }, -- Art. 220^6(6)
  { art := 22006, para := 700, textSha := 0x2b8a9d445955fd94f258dcb238c4f123e5c8be3545a3de72fad74ec0bb88a735 }, -- Art. 220^6(7)
  { art := 22007, para := 100, textSha := 0x4c448ac5811811b28a3dc98c1ab6820bc0aa52412fe58e510c2933552414e923 }, -- Art. 220^7(1)
  { art := 22007, para := 101, textSha := 0xb400afef0e09b912e271f438d8089e2d0472acd99d3b1de6496aefc5916ad9a9 }, -- Art. 220^7(1^1)
  { art := 22007, para := 200, textSha := 0x322c02479bc4666e9d69ed420814d5a4ba2949a4999eb7d09a713719357e77c7 }, -- Art. 220^7(2)
  { art := 22007, para := 300, textSha := 0x2b0ce7f0438d53a21b4a4697a7d52d652005a35bdfebb108b4da2bcfe4fb17c1 }, -- Art. 220^7(3)
  { art := 22008, para := 100, textSha := 0xc7910005b7493cf2ee86b03f9ec9bab2d9ea0a4a4c4e8830c8dd03493f20ff6e }, -- Art. 220^8(1)
  { art := 22008, para := 200, textSha := 0x29e51cc5abfa269821e7fe0b538600ff8d81dd44157f42cefea411650d0f4619 }, -- Art. 220^8(2)
  { art := 22008, para := 300, textSha := 0x8fe37ca2d112f316405df99b5d5b996bf379d1f5a78f4cad127e43d3ad08ff8c }, -- Art. 220^8(3)
  { art := 22008, para := 400, textSha := 0xf5e42678c05206ad64ed3a20b2eba0321945f3dbfe23dbeff7f2c6c7a4906250 }, -- Art. 220^8(4), repealed from 2028-01-01 by OUG 54/2026 Art. 10(1) pct. 6
  { art := 22008, para := 500, textSha := 0xfd8f21308614d34a8402413bbdc476c74f6edd8bcc8392bc0c05ef84c801e5e0 }, -- Art. 220^8(5)
  { art := 22008, para := 600, textSha := 0xac19dda5d5d9b8cba34ce8c02d4487c819a35ebfa706d8eb8d6649ca4ba27215 }, -- Art. 220^8(6)
  { art := 22008, para := 700, textSha := 0x6e61a3e67d1bba0ee03057fec4e80300a08ea03bb8c1c107e1119e501847c831 }  -- Art. 220^8(7)
]

theorem art219_220s8_cites_fresh :
    art219_220s8_cites.length = 45 ∧
    art219_220s8_cites.all citeMatchesT06 = true := by
  decide +kernel

theorem art219_220s8_cites_mutation_detected :
    ({ art := 22006, para := 100, textSha := 0x0 } :: art219_220s8_cites).all citeMatchesT06 = false := by
  decide +kernel

/-!
## 2. Shared CAM Rate, Budget Distribution Shares & Helpers
-/

/-- Statutory `2.25%` CAM rate (`Art. 220^3(1)`: `9 / 400`). -/
def camStandardRate : Rate := { num := 9, den := 400, den_pos := by omega }

/-- True iff `r` equals `2.25%` (`9 / 400`). -/
def isCamRate225 (r : Rate) : Bool :=
  r.num * 400 == 9 * r.den

/-- CAM payment & D112 filing cadence (`Art. 220^6(1)` & `Art. 220^7(3)` -> `Art. 147(4)-(22)`). -/
inductive Art220_6Cadence where
  | monthly
  | quarterly
deriving DecidableEq, Repr

/-- First income year whose 25 May D212 due date the holiday calendar covers. The D212 deadline texts for
    earlier income years are not part of the pinned corpus. -/
private def firstD212YearWithKnownDeadline : Nat := 2024

/-- Nominal D212 due date (`Art. 122(3)`: May 25 of `incomeYear + 1`) and 2025-2032 working-day adjusted date. -/
private def d212DueDatesForYear (incomeYear : Nat) : Option Day × Option Day :=
  if incomeYear < firstD212YearWithKnownDeadline then (none, none)
  else
    let adj : Option Day :=
      match RoFiscal.Procedure.CpfBridge.d212AnnualDueDateVerdict (incomeYear : Int) with
      | .value d => some d
      | _ => none
    (some (ymd ((incomeYear + 1 : Nat) : Int) 5 25), adj)

/-- Linear month index for comparing calendar months. -/
private def monthIndex (year month : Nat) : Nat := year * 12 + month

/-- `2019-01..2023-10`: `Art. 220^3(2)-(3)` set a reduced CAM rate for some employees (OUG 114/2018, repealed by
    Law 296/2023 from 1 November 2023). The repealed text is not part of the pinned corpus. -/
private def inRepealedReducedRateWindow (year month : Nat) : Bool :=
  monthIndex 2019 1 ≤ monthIndex year month && monthIndex year month ≤ monthIndex 2023 10

/-- Reduced CAM rate of the `2019-01..2023-10` window: `15% × 2.25% = 0.3375%` (`27 / 8000`). -/
private def isRepealedReducedCamRate (r : Rate) : Bool :=
  r.num * 8000 == 27 * r.den

/-- Share of collected whole-leu CAM that goes to one budget (`Art. 220^6(4), (6)`). -/
private def budgetShareExactBani (camCollected : Bani) (pct : Nat) : Rat :=
  (camCollected : Rat) * (pct : Rat) / (100 : Rat)

/-- Last calendar day of the month containing `d` (`Art. 220^6(4)`: distribution by the end of the current month). -/
private def monthEndOf (d : Day) : Day :=
  let (y, m, _) := RoFiscal.Procedure.CpfBridge.civilFromDays d
  ymd y m (daysInMonth y m)

/-- Deduplicate `(refYear, refMonth)` pairs to count exact distinct rectifying D112 filings (`Art. 220^7(2)`). -/
private def insertUniqueYm (acc : List (Nat × Nat)) (p : Nat × Nat) : List (Nat × Nat) :=
  if acc.contains p then acc else p :: acc

/-!
## 3. Arts. 219(1)-(4) & 220(1)-(4) — Cross-Border EU/EEA/CH Foreign Income Social Contributions & Declarations
-/

/-- Cross-border multi-state income combination under `Art. 216(2)-(4)`. -/
inductive Art219ForeignIncomeKind where
  | salariesInRoAndEuEeaChArt216_2
  | independentInRoAndEuEeaChArt216_3
  | salaryInRoAndIndependentInEuEeaChArt216_4
deriving DecidableEq, Repr

/-- Liable payer and declarant under `Arts. 219 & 220`. -/
inductive Art219LiableParty where
  | foreignEmployerD112Art219_1_220_1
  | individualWithEmployerAgreementD112Art219_2_220_2
  | individualSelfAssessmentD212Art219_4_220_4
  | noneOutsideRomanianSocialSecurity
  | unresolved
deriving DecidableEq, Repr

/-- Applicable declaration form under `Art. 220(1)-(4)`. -/
inductive Art220DeclarationForm where
  | d112EmployerRules
  | d112MonthlyEmployeeAgreementRules
  | d212AnnualIndependentActivityRules
  | noneOutsideScope
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for `evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear`. -/
inductive Art219_220Status where
  | determinedD112Employer
  | determinedD112IndividualWithAgreement
  | determinedD212IndependentSelfAssessment
  | determinedNominalOnlyOutsideCalendarRange
  | determinedD212DeadlineOutsidePinnedText
  | outsideScopeForeignSocialSecurityApplies
  | beforeContributionRules2018
  | needsAuthorityDeterminationArt216_1
  | needsEmployerAgreementConfirmation
  | needsEmployerFilingCadence
  | invalidIncomeMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear` (`Arts. 216, 219(1)-(4), 220(1)-(4)`). -/
structure Art219_220Facts where
  incomeKind : Art219ForeignIncomeKind
  roLegislationEstablishedByAuthority : Option Bool
  agreementWithForeignEmployer : Option Bool
  employerFilingCadence : Option Art220_6Cadence
  incomeYear : Nat
  incomeMonth : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear`. -/
structure Art219_220Result where
  status : Art219_220Status
  liableParty : Art219LiableParty
  declarationForm : Art220DeclarationForm
  includesEmployerContributions : Option Bool
  casApplicable : Option Bool
  cassApplicable : Option Bool
  camApplicable : Option Bool
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art219_220MissingFacts (f : Art219_220Facts) (st : Art219_220Status) : List FactKey :=
  match st with
  | .needsAuthorityDeterminationArt216_1 =>
      if f.roLegislationEstablishedByAuthority.isNone
      then [.inputFact "f_ro_legislation_established_by_authority" []] else []
  | .needsEmployerAgreementConfirmation =>
      if f.agreementWithForeignEmployer.isNone
      then [.inputFact "f_agreement_with_foreign_employer" []] else []
  | .needsEmployerFilingCadence =>
      if f.employerFilingCadence.isNone
      then [.inputFact "f_employer_filing_cadence" []] else []
  | _ => []

/-- `Arts. 219(1)-(4) & 220(1)-(4)` (+ `Art. 216(1)-(4)`): Assign calculation, withholding, payment, and
    declaration duties for foreign EU/EEA/Swiss income when competent authorities determine Romanian social
    security law applies: default employer D112 (`219(1), 220(1)`), derogating employee D112 covering both
    individual and employer contributions only upon employer agreement (`219(2), 220(2)`), incorporated
    Chapters II-VII procedures (`219(3), 220(3)`) with the employer's monthly or `Art. 147(4)` quarterly cadence,
    and Chapters II-III D212 independent-activity rules for foreign independent activities (`219(4), 220(4)`).
    Income before 2018 is refused: `Art. 2(2)(c)` CAM applies from 1 January 2018. -/
def evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear (f : Art219_220Facts) : Art219_220Result :=
  let noRes (st : Art219_220Status) (lp : Art219LiableParty := .unresolved)
      (df : Art220DeclarationForm := .unresolved) : Art219_220Result := {
    status := st
    liableParty := lp
    declarationForm := df
    includesEmployerContributions := none
    casApplicable := none
    cassApplicable := none
    camApplicable := none
    nominalDueDay := none
    adjustedDueDay := none
    missingFacts := art219_220MissingFacts f st
  }
  if f.incomeMonth < 1 || f.incomeMonth > 12 then noRes .invalidIncomeMonth
  else if f.incomeYear < 2018 then noRes .beforeContributionRules2018
  else
  match f.roLegislationEstablishedByAuthority with
  | none => noRes .needsAuthorityDeterminationArt216_1
  | some false => noRes .outsideScopeForeignSocialSecurityApplies .noneOutsideRomanianSocialSecurity .noneOutsideScope
  | some true =>
      match f.incomeKind with
      | .salariesInRoAndEuEeaChArt216_2 =>
          let salaried (hasAgr quarterly : Bool) : Art219_220Result :=
            match nominalDue25 f.incomeYear f.incomeMonth quarterly with
            | none => noRes .invalidIncomeMonth
            | some (dueY, dueM, nomDay) =>
                let adj := adjustedDue25 dueY dueM
                let st : Art219_220Status :=
                  match adj with
                  | none => .determinedNominalOnlyOutsideCalendarRange
                  | some _ =>
                      if hasAgr then .determinedD112IndividualWithAgreement
                      else .determinedD112Employer
                {
                  status := st
                  liableParty :=
                    if hasAgr then .individualWithEmployerAgreementD112Art219_2_220_2
                    else .foreignEmployerD112Art219_1_220_1
                  declarationForm :=
                    if hasAgr then .d112MonthlyEmployeeAgreementRules
                    else .d112EmployerRules
                  includesEmployerContributions := some true
                  casApplicable := some true
                  cassApplicable := some true
                  camApplicable := some true
                  nominalDueDay := some nomDay
                  adjustedDueDay := adj
                  missingFacts := []
                }
          match f.agreementWithForeignEmployer, f.employerFilingCadence with
          | none, _ => noRes .needsEmployerAgreementConfirmation
          -- Art. 147(13) and Art. 220^6(2): the employee files and pays monthly.
          | some true, _ => salaried true false
          | some false, none => noRes .needsEmployerFilingCadence
          | some false, some cadence => salaried false (cadence == .quarterly)
      | .independentInRoAndEuEeaChArt216_3 | .salaryInRoAndIndependentInEuEeaChArt216_4 =>
          -- Art. 219(4) & Art. 220(4): Chapters II & III independent activity rules (CAS & CASS via D212; no CAM!)
          let (nomDay, adjDay) := d212DueDatesForYear f.incomeYear
          let st : Art219_220Status :=
            match nomDay, adjDay with
            | none, _ => .determinedD212DeadlineOutsidePinnedText
            | some _, some _ => .determinedD212IndependentSelfAssessment
            | some _, none => .determinedNominalOnlyOutsideCalendarRange
          {
            status := st
            liableParty := .individualSelfAssessmentD212Art219_4_220_4
            declarationForm := .d212AnnualIndependentActivityRules
            includesEmployerContributions := some false
            casApplicable := some true
            cassApplicable := some true
            camApplicable := some false
            nominalDueDay := nomDay
            adjustedDueDay := adjDay
            missingFacts := []
          }

/-!
## 4. Arts. 220^6(1)-(6) & 220^7(1), (1^1), (3) — CAM Duty, Third-Party Allocation, 2.25% Calculation & 5-Budget Distribution
-/

/-- CAM payer/third-party arrangement (`Arts. 220^1, 220^6(1)-(2^3), 220^7(1)-(1^1)`). -/
inductive Art220_6Arrangement where
  | standardEmployerArt220_1_a
  | nonCoordinatedForeignEmployerIndividualArt220_1_b
  | coordinatedForeignEmployerNoRoPresenceArt220_6_2
  | thirdPartyViaRoEmployerArt220_6_2_1_a
  | thirdPartyDirectByRoPayerArt220_6_2_1_b
  | thirdPartyDirectByNonResidentPayerArt220_6_2_1_c
deriving DecidableEq, Repr

/-- Third-party item category (`Art. 220^6(2^1)` benefits vs `(2^3)` cash/in-kind income). -/
inductive Art220_6ThirdPartyItem where
  | notThirdParty
  | thirdPartyBenefitArt220_6_2_1
  | thirdPartyIncomeArt220_6_2_3
deriving DecidableEq, Repr

/-- Employer residency category for CAM third-party and foreign-employer rules. -/
inductive Art220_6EmployerResidency where
  | romanianResidentEmployer
  | foreignEuOrTreatyEmployerNoRoPresence
  | foreignNonEuNonTreatyEmployer
deriving DecidableEq, Repr

/-- Liable CAM payer and D112 declarant (`Arts. 220^6 & 220^7`). -/
inductive Art220_6LiableParty where
  | employerOrAssimilatedPayer
  | romanianResidentThirdPartyPayer
  | individualEmployee
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for `evalArt220_6CamDutyBaseAndDistributionForCoveredYear`. -/
inductive Art220_6Status where
  | calculated
  | calculatedNominalOnlyOutsideCalendarRange
  | needsEmployerAgreementConfirmation
  | needsEmployerElectionConfirmation
  | needsReducedRateConfirmation
  | beforeCamEffectiveDate2018
  | thirdPartyRuleNotInForceForIncomeMonth
  | repealedReducedRateOutsidePinnedText
  | unresolvedDirectThirdPartyNoAgreement
  | invalidElectionByIneligibleEmployer
  | incompatibleArrangementOrCadenceInputs
  | invalidExclusionsExceedGross
  | invalidBudgetDistributionShares
  | invalidCamCollectionDate
  | invalidIncomeMonth
deriving DecidableEq, Repr

/-- Optional custom CAM budget distribution shares under `Art. 220^6(6)` (defaults to `15/20/5/40/20` under `(4)`). -/
structure Art220_6DistributionSharesPct where
  wageGuaranteeFundPct : Nat
  unemploymentBudgetPct : Nat
  workAccidentsSystemPct : Nat
  fnuassMedicalLeavePct : Nat
  stateBudgetDistinctPct : Nat
deriving DecidableEq, Repr

/-- Default statutory CAM distribution shares (`Art. 220^6(4)`: `15% + 20% + 5% + 40% + 20% = 100%`). -/
def defaultArt220_6Shares : Art220_6DistributionSharesPct :=
  ⟨15, 20, 5, 40, 20⟩

/-- Inputs for `evalArt220_6CamDutyBaseAndDistributionForCoveredYear` (`Arts. 220^6(1)-(6) & 220^7(1), (1^1), (3)`). -/
structure Art220_6Facts where
  arrangement : Art220_6Arrangement
  thirdPartyItem : Art220_6ThirdPartyItem
  employerResidency : Art220_6EmployerResidency
  cadence : Art220_6Cadence
  agreementWithForeignEmployer : Option Bool
  employerElectsThirdPartyCam : Option Bool
  incomeYear : Nat
  incomeMonth : Nat
  repealedReducedRateApplied : Option Bool
  grossSalaryBaseBani : Nat
  art142ExcludedAmountsBani : Nat
  art220_5FundedBenefitsBani : Nat
  customAnnualBudgetSharesPct : Option Art220_6DistributionSharesPct
  camCollectedOn : Option Day
deriving DecidableEq, Repr

/-- Result for `evalArt220_6CamDutyBaseAndDistributionForCoveredYear`. -/
structure Art220_6Result where
  status : Art220_6Status
  liableParty : Art220_6LiableParty
  paidToDistinctStateBudgetAccountArt220_6_1 : Option Bool
  mustFileD112Art220_7 : Option Bool
  employerElectionAppliedArt220_6_2_2 : Option Bool
  thirdPartyIncomeExtensionAppliedArt220_6_2_3 : Option Bool
  camRatePct : Option Rat
  taxableCamBaseBani : Option Nat
  camDueExactBani : Option Rat
  camDueRoundedBani : Option Bani
  shareWageGuaranteeBani : Option Rat
  shareUnemploymentBani : Option Rat
  shareWorkAccidentsBani : Option Rat
  shareFnuassMedicalLeaveBani : Option Rat
  shareStateBudgetBani : Option Rat
  opanafDistributionMethodologyAppliesArt220_6_5 : Option Bool
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
  distributionMonthEndDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art220_6MissingFacts (f : Art220_6Facts) (st : Art220_6Status) : List FactKey :=
  match st with
  | .needsEmployerAgreementConfirmation =>
      if f.agreementWithForeignEmployer.isNone
      then [.inputFact "f_agreement_with_foreign_employer" []] else []
  | .needsEmployerElectionConfirmation =>
      if f.employerElectsThirdPartyCam.isNone
      then [.inputFact "f_employer_elects_third_party_cam" []] else []
  | .needsReducedRateConfirmation =>
      if f.repealedReducedRateApplied.isNone
      then [.inputFact "f_repealed_reduced_rate_applied" []] else []
  | _ => []

/-- `Arts. 220^6(1)-(6) & 220^7(1), (1^1), (3)`: Determine CAM payer & D112 declarant (including foreign-employer
    agreement `(2)`, third-party benefits & income `(2^1)-(2^3)`, and eligible employer election `(2^2)`),
    compute `2.25%` CAM net of `Art. 142` and `Art. 220^5` BASS/unemployment/FNUASS exclusions `(3)`,
    distribute the whole-leu CAM due, once collected, across all five statutory budgets (`15/20/5/40/20%` or
    validated budget-law shares under `(4), (6)`) by the end of the collection month, flag OPANAF methodology `(5)`,
    and compute monthly/quarterly D112 & payment deadlines (with CPF Art. 75 + Art. 155(2) Dec 21 rollback!).
    Income months are gated on the dates each provision took effect: CAM from 2018-01, `(2^1)` from 2021-03,
    `(2^2)` from 2021-09 and `(2^3)` from 2024-01. -/
def evalArt220_6CamDutyBaseAndDistributionForCoveredYear (f : Art220_6Facts) : Art220_6Result :=
  let noRes (st : Art220_6Status) : Art220_6Result := {
    status := st
    liableParty := .unresolved
    paidToDistinctStateBudgetAccountArt220_6_1 := none
    mustFileD112Art220_7 := none
    employerElectionAppliedArt220_6_2_2 := none
    thirdPartyIncomeExtensionAppliedArt220_6_2_3 := none
    camRatePct := none
    taxableCamBaseBani := none
    camDueExactBani := none
    camDueRoundedBani := none
    shareWageGuaranteeBani := none
    shareUnemploymentBani := none
    shareWorkAccidentsBani := none
    shareFnuassMedicalLeaveBani := none
    shareStateBudgetBani := none
    opanafDistributionMethodologyAppliesArt220_6_5 := none
    nominalDueDay := none
    adjustedDueDay := none
    distributionMonthEndDay := none
    missingFacts := art220_6MissingFacts f st
  }
  let isQ : Bool := f.cadence == .quarterly
  match nominalDue25 f.incomeYear f.incomeMonth isQ with
  | none => noRes .invalidIncomeMonth
  | some (dueY, dueM, nomDay) =>
      let ym := monthIndex f.incomeYear f.incomeMonth
      let electionInForce : Bool := monthIndex 2021 9 ≤ ym
      let shares := f.customAnnualBudgetSharesPct.getD defaultArt220_6Shares
      let shareSum : Nat :=
        shares.wageGuaranteeFundPct + shares.unemploymentBudgetPct +
        shares.workAccidentsSystemPct + shares.fnuassMedicalLeavePct + shares.stateBudgetDistinctPct
      if f.incomeYear < 2018 then
        noRes .beforeCamEffectiveDate2018
      else if shareSum != 100 then
        noRes .invalidBudgetDistributionShares
      else if f.camCollectedOn.any (fun d => d < ymd (f.incomeYear : Int) f.incomeMonth 1) then
        noRes .invalidCamCollectionDate
      else
        let isTP : Bool :=
          match f.arrangement with
          | .thirdPartyViaRoEmployerArt220_6_2_1_a
          | .thirdPartyDirectByRoPayerArt220_6_2_1_b
          | .thirdPartyDirectByNonResidentPayerArt220_6_2_1_c => true
          | _ => false
        -- Validate arrangement / thirdPartyItem / cadence consistency
        if (isTP && f.thirdPartyItem == .notThirdParty) ||
           (!isTP && f.thirdPartyItem != .notThirdParty) then
          noRes .incompatibleArrangementOrCadenceInputs
        else if (isTP && ym < monthIndex 2021 3) ||
                (f.thirdPartyItem == .thirdPartyIncomeArt220_6_2_3 && ym < monthIndex 2024 1) ||
                (f.arrangement == .thirdPartyDirectByNonResidentPayerArt220_6_2_1_c &&
                 f.employerElectsThirdPartyCam == some true && !electionInForce) then
          noRes .thirdPartyRuleNotInForceForIncomeMonth
        else
          let partyStep : Except Art220_6Status (Art220_6LiableParty × Bool) :=
            match f.arrangement with
            | .standardEmployerArt220_1_a =>
                if f.employerResidency != .romanianResidentEmployer then
                  .error .incompatibleArrangementOrCadenceInputs
                else .ok (.employerOrAssimilatedPayer, false)
            | .nonCoordinatedForeignEmployerIndividualArt220_1_b =>
                if f.employerResidency != .foreignNonEuNonTreatyEmployer then
                  .error .incompatibleArrangementOrCadenceInputs
                else .ok (.individualEmployee, false)
            | .coordinatedForeignEmployerNoRoPresenceArt220_6_2 =>
                if f.employerResidency != .foreignEuOrTreatyEmployerNoRoPresence then
                  .error .incompatibleArrangementOrCadenceInputs
                else
                  match f.agreementWithForeignEmployer with
                  | none => .error .needsEmployerAgreementConfirmation
                  | some true => .ok (.individualEmployee, false)
                  | some false => .ok (.employerOrAssimilatedPayer, false)
            | .thirdPartyViaRoEmployerArt220_6_2_1_a =>
                if f.employerResidency != .romanianResidentEmployer then
                  .error .incompatibleArrangementOrCadenceInputs
                else .ok (.employerOrAssimilatedPayer, false)
            | .thirdPartyDirectByRoPayerArt220_6_2_1_b =>
                if f.employerResidency == .foreignEuOrTreatyEmployerNoRoPresence then
                  match f.agreementWithForeignEmployer with
                  | none => .error .needsEmployerAgreementConfirmation
                  | some true => .ok (.individualEmployee, false)
                  | some false => .error .unresolvedDirectThirdPartyNoAgreement
                else .ok (.romanianResidentThirdPartyPayer, false)
            | .thirdPartyDirectByNonResidentPayerArt220_6_2_1_c =>
                match f.employerElectsThirdPartyCam with
                | none =>
                    if f.employerResidency == .foreignNonEuNonTreatyEmployer || !electionInForce then
                      .ok (.individualEmployee, false)
                    else
                      .error .needsEmployerElectionConfirmation
                | some false => .ok (.individualEmployee, false)
                | some true =>
                    if f.employerResidency == .foreignNonEuNonTreatyEmployer then
                      .error .invalidElectionByIneligibleEmployer
                    else .ok (.employerOrAssimilatedPayer, true)
          match partyStep with
          | .error st => noRes st
          | .ok (liable, elecApplied) =>
              if isQ && liable == .individualEmployee then
                noRes .incompatibleArrangementOrCadenceInputs
              else if f.art142ExcludedAmountsBani + f.art220_5FundedBenefitsBani > f.grossSalaryBaseBani then
                noRes .invalidExclusionsExceedGross
              else if inRepealedReducedRateWindow f.incomeYear f.incomeMonth && f.repealedReducedRateApplied == none then
                noRes .needsReducedRateConfirmation
              else if inRepealedReducedRateWindow f.incomeYear f.incomeMonth && f.repealedReducedRateApplied == some true then
                noRes .repealedReducedRateOutsidePinnedText
              else
                let after142 : Nat := f.grossSalaryBaseBani - f.art142ExcludedAmountsBani
                let taxBase : Nat := after142 - f.art220_5FundedBenefitsBani
                let camExact : Rat := camStandardRate.exactBani (taxBase : Bani)
                let camDue : Bani := roundHalfUpRat camExact
                let adj := adjustedDue25 dueY dueM
                let st : Art220_6Status :=
                  match adj with
                  | some _ => .calculated
                  | none => .calculatedNominalOnlyOutsideCalendarRange
                {
                  status := st
                  liableParty := liable
                  paidToDistinctStateBudgetAccountArt220_6_1 := some true
                  mustFileD112Art220_7 := some true
                  employerElectionAppliedArt220_6_2_2 := some elecApplied
                  thirdPartyIncomeExtensionAppliedArt220_6_2_3 := some (f.thirdPartyItem == .thirdPartyIncomeArt220_6_2_3)
                  camRatePct := some (9 / 4 : Rat)
                  taxableCamBaseBani := some taxBase
                  camDueExactBani := some camExact
                  camDueRoundedBani := some camDue
                  shareWageGuaranteeBani := some (budgetShareExactBani camDue shares.wageGuaranteeFundPct)
                  shareUnemploymentBani := some (budgetShareExactBani camDue shares.unemploymentBudgetPct)
                  shareWorkAccidentsBani := some (budgetShareExactBani camDue shares.workAccidentsSystemPct)
                  shareFnuassMedicalLeaveBani := some (budgetShareExactBani camDue shares.fnuassMedicalLeavePct)
                  shareStateBudgetBani := some (budgetShareExactBani camDue shares.stateBudgetDistinctPct)
                  opanafDistributionMethodologyAppliesArt220_6_5 := some true
                  nominalDueDay := some nomDay
                  adjustedDueDay := adj
                  distributionMonthEndDay := f.camCollectedOn.map monthEndOf
                  missingFacts := []
                }

/-!
## 5. Arts. 220^6(7) & 220^7(2) — Retroactive Salary Arrears CAM Allocation & Rectifying D112 Declarations
-/

/-- One monthly historical tranche of salary arrears or reinstatement pay (`Arts. 220^6(7) & 220^7(2)`). -/
structure Art220_6RetroTranche where
  refYear : Nat
  refMonth : Nat
  allocatedBaseBani : Nat
  historicalCamRate : Rate
deriving DecidableEq

/-- Outcome status for `evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear`. -/
inductive Art220_6RetroStatus where
  | calculated
  | calculatedNominalOnlyOutsideCalendarRange
  | outsideRetroactiveScope
  | needsQualifyingBasisConfirmation
  | beforeCamEffectiveDate2018
  | referenceMonthNotPriorToPayment
  | repealedReducedRateOutsidePinnedText
  | invalidHistoricalCamRate
  | invalidPaymentMonthOrTranches
deriving DecidableEq, Repr

/-- Inputs for `evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear` (`Arts. 220^6(7) & 220^7(2)`). -/
structure Art220_6RetroFacts where
  paymentYear : Nat
  paymentMonth : Nat
  qualifyingLegalBasisConfirmed : Option Bool
  tranches : List Art220_6RetroTranche
deriving DecidableEq

/-- Result for `evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear`. -/
structure Art220_6RetroResult where
  status : Art220_6RetroStatus
  rectifyingD112CountArt220_7_2 : Option Nat
  totalAllocatedBaseBani : Option Nat
  totalCamDueExactBani : Option Rat
  totalCamDueRoundedBani : Option Bani
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- `Arts. 220^6(7) & 220^7(2)`: Allocate salary arrears / reinstatement pay across historical months, gate
    every tranche on `refYear >= 2018` (CAM entered into force 1 January 2018 under OUG 79/2017) and on months
    before the payment month ("perioade anterioare"), verify the statutory `2.25%` CAM rate (refusing the repealed
    `2019-01..2023-10` reduced rate, whose text is not pinned), round to whole lei once per rectified month,
    count one rectifying D112 per distinct month, and compute the 25th-of-following-month deadline (incl. Dec 21 rule). -/
def evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear (f : Art220_6RetroFacts) : Art220_6RetroResult :=
  let noRes (st : Art220_6RetroStatus) : Art220_6RetroResult := {
    status := st
    rectifyingD112CountArt220_7_2 := none
    totalAllocatedBaseBani := none
    totalCamDueExactBani := none
    totalCamDueRoundedBani := none
    nominalDueDay := none
    adjustedDueDay := none
    missingFacts := match st with
      | .needsQualifyingBasisConfirmation =>
          if f.qualifyingLegalBasisConfirmed.isNone
          then [.inputFact "f_qualifying_legal_basis_confirmed" []] else []
      | _ => []
  }
  match nominalDue25 f.paymentYear f.paymentMonth false with
  | none => noRes .invalidPaymentMonthOrTranches
  | some (dueY, dueM, nomDay) =>
      match f.qualifyingLegalBasisConfirmed with
      | none => noRes .needsQualifyingBasisConfirmation
      | some false => noRes .outsideRetroactiveScope
      | some true =>
          let basicOk : Bool :=
            !f.tranches.isEmpty &&
            f.tranches.all (fun t => 1 ≤ t.refMonth && t.refMonth ≤ 12 && t.refYear ≥ 1990 && t.allocatedBaseBani > 0)
          if !basicOk then
            noRes .invalidPaymentMonthOrTranches
          else
            let payYm : Nat := monthIndex f.paymentYear f.paymentMonth
            if f.tranches.any (fun t => monthIndex t.refYear t.refMonth ≥ payYm) then
              noRes .referenceMonthNotPriorToPayment
            else if f.tranches.any (fun t => t.refYear < 2018) then
              -- CAM introduced by OUG 79/2017 effective 1 January 2018: never apply 2.25% to pre-2018 months!
              noRes .beforeCamEffectiveDate2018
            else if f.tranches.any (fun t =>
                inRepealedReducedRateWindow t.refYear t.refMonth && isRepealedReducedCamRate t.historicalCamRate) then
              noRes .repealedReducedRateOutsidePinnedText
            else if !f.tranches.all (fun t => isCamRate225 t.historicalCamRate) then
              noRes .invalidHistoricalCamRate
            else
              let uniqMonths := f.tranches.foldl (fun acc t => insertUniqueYm acc (t.refYear, t.refMonth)) []
              let totalBase : Nat := f.tranches.foldl (fun acc t => acc + t.allocatedBaseBani) 0
              let totalCam : Rat := camStandardRate.exactBani (totalBase : Bani)
              let monthBase (p : Nat × Nat) : Nat :=
                f.tranches.foldl (fun acc t => if (t.refYear, t.refMonth) == p then acc + t.allocatedBaseBani else acc) 0
              let roundedCam : Bani :=
                uniqMonths.foldl (fun acc p => acc + roundHalfUpRat (camStandardRate.exactBani (monthBase p : Bani))) 0
              let adj := adjustedDue25 dueY dueM
              let st : Art220_6RetroStatus :=
                match adj with
                | some _ => .calculated
                | none => .calculatedNominalOnlyOutsideCalendarRange
              {
                status := st
                rectifyingD112CountArt220_7_2 := some uniqMonths.length
                totalAllocatedBaseBani := some totalBase
                totalCamDueExactBani := some totalCam
                totalCamDueRoundedBani := some roundedCam
                nominalDueDay := some nomDay
                adjustedDueDay := adj
                missingFacts := []
              }

/-!
## 6. Art. 220^8(1)-(7) — Title V Transitional Rules (2024/2025 Historical Regimes, Art. 180 Deadline & 2028 Pension CASS Exemption)
-/

/-- Transitional scenario selector covering all seven paragraphs of `Art. 220^8(1)-(7)`. -/
inductive Art220_8Scenario where
  | incomeRealizedIn2024Art220_8_1
  | optionalCassElectedIn2024Art220_8_2
  | optionalCassArt180ElectionDeadlineArt220_8_3
  | pensionIncomeCassExemptionFrom2028Art220_8_4
  | touristRentalIndependent2025Art220_8_5
  | touristRentalPersonalHomeRooms2025Art220_8_6
  | independentActivityCass2025Art220_8_7
deriving DecidableEq, Repr

/-- Net income determination method for 2025 tourist rentals (`Art. 220^8(5)-(6)`). -/
inductive Art220_8NetMethod where
  | realSystem
  | incomeNorm
  | otherNotCovered
deriving DecidableEq, Repr

/-- Outcome status for `evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear`. -/
inductive Art220_8Status where
  | historicalRulesAt2024RealizationDateArt220_8_1
  | historicalRules2024OptionalCassArt220_8_2
  | art180PreAug2025DeadlineMay25_2026Art220_8_3
  | art180PostJuly2025NewRegimeApplies
  | pensionCassExemptFrom2028Art220_8_4
  | pensionCassNotExemptBefore2028Art220_8_4
  | historicalRules2025TouristIndependentArt220_8_5
  | historicalRules2025TouristPersonalHomeRoomsArt220_8_6
  | historicalRules2025IndependentCassArt220_8_7
  | outsideTransitionalRuleScope
  | incomeYearContradictsEventDate
  | needsTransitionalEligibilityFact
deriving DecidableEq, Repr

/-- Inputs for `evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear` (`Art. 220^8(1)-(7)`). -/
structure Art220_8Facts where
  scenario : Art220_8Scenario
  eventDay : Option Day
  incomeYear : Nat
  isPensioner : Option Bool
  isPensionIncome : Option Bool
  netDeterminationMethod : Option Art220_8NetMethod
  isOwnerOfPersonalHomeRooms : Option Bool
  isTouristAccommodationStructure : Option Bool
deriving DecidableEq, Repr

/-- Result for `evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear`. -/
structure Art220_8Result where
  status : Art220_8Status
  historicalRulesAtRealizationApply : Option Bool
  governedByYear : Option Nat
  pensionCassExemptArt220_8_4 : Option Bool
  paymentDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art220_8MissingFacts (f : Art220_8Facts) (st : Art220_8Status) : List FactKey :=
  match st with
  | .needsTransitionalEligibilityFact =>
      match f.scenario with
      | .optionalCassArt180ElectionDeadlineArt220_8_3 =>
          if f.eventDay.isNone then [.inputFact "f_event_date" []] else []
      | .pensionIncomeCassExemptionFrom2028Art220_8_4 =>
          (if f.isPensioner.isNone then [.inputFact "f_is_pensioner" []] else []) ++
          (if f.isPensionIncome.isNone then [.inputFact "f_is_pension_income" []] else [])
      | .touristRentalIndependent2025Art220_8_5 =>
          if f.netDeterminationMethod.isNone then [.inputFact "f_net_determination_method" []] else []
      | .touristRentalPersonalHomeRooms2025Art220_8_6 =>
          (if f.isOwnerOfPersonalHomeRooms.isNone then [.inputFact "f_is_owner_of_personal_home_rooms" []] else []) ++
          (if f.isTouristAccommodationStructure.isNone then [.inputFact "f_is_tourist_accommodation_structure" []] else []) ++
          (if f.netDeterminationMethod.isNone then [.inputFact "f_net_determination_method" []] else [])
      | _ => []
  | _ => []

/-- `Art. 220^8(1)-(7)`: Determine Title V transitional obligations across 2024 income `(1)`, 2024 optional
    CASS elections `(2)`, pre-Aug-2025 Art. 180 payment deadline (`2026-05-25`) `(3)`, the pensioner CASS
    exemption from `2028-01-01` `(4)`, repealed from that day by `OUG nr. 54/2026 Art. 10(1) pct. 6`, 2025 tourist independent rentals `(5)`, 2025 personal-home tourist room rentals
    excluding official tourist structures `(6)`, and 2025 independent-activity CASS historical rules `(7)`.
    A supplied event date must fall in the stated year. -/
def evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear (f : Art220_8Facts) : Art220_8Result :=
  let mk (st : Art220_8Status) (hist : Option Bool := none) (yr : Option Nat := none)
      (penEx : Option Bool := none) (due : Option Day := none) : Art220_8Result := {
    status := st
    historicalRulesAtRealizationApply := hist
    governedByYear := yr
    pensionCassExemptArt220_8_4 := penEx
    paymentDueDay := due
    missingFacts := art220_8MissingFacts f st
  }
  if f.eventDay.any (fun d => (RoFiscal.Procedure.CpfBridge.civilFromDays d).1 != (f.incomeYear : Int)) then
    mk .incomeYearContradictsEventDate
  else
  match f.scenario with
  | .incomeRealizedIn2024Art220_8_1 =>
      if f.incomeYear == 2024 then -- statutory-date: OUG nr. 128/2024 Art. I pct. 29 (Art. 220^8(1))
        mk .historicalRulesAt2024RealizationDateArt220_8_1 (some true) (some 2024)
      else
        mk .outsideTransitionalRuleScope (some false)
  | .optionalCassElectedIn2024Art220_8_2 =>
      if f.incomeYear == 2024 then -- statutory-date: OUG nr. 128/2024 Art. I pct. 29 (Art. 220^8(2))
        mk .historicalRules2024OptionalCassArt220_8_2 (some true) (some 2024)
      else
        mk .outsideTransitionalRuleScope (some false)
  | .optionalCassArt180ElectionDeadlineArt220_8_3 =>
      match f.eventDay with
      | none => mk .needsTransitionalEligibilityFact
      | some d =>
          let jan1_2025 := ymd 2025 1 1
          let jul31_2025 := ymd 2025 7 31
          if d < jan1_2025 then
            if d ≥ ymd 2024 1 1 then
              mk .historicalRules2024OptionalCassArt220_8_2 (some true) (some 2024)
            else
              mk .outsideTransitionalRuleScope (some false)
          else if d ≤ jul31_2025 then
            mk .art180PreAug2025DeadlineMay25_2026Art220_8_3 (some true) (some 2025) none (some (ymd 2026 5 25))
          else
            mk .art180PostJuly2025NewRegimeApplies (some false) none
  | .pensionIncomeCassExemptionFrom2028Art220_8_4 =>
      match f.isPensioner, f.isPensionIncome with
      | some true, some true =>
          if f.incomeYear ≥ 2028 then -- statutory-date: OUG nr. 54/2026 Art. 10(1) pct. 6, Art. 69(3)
            mk .outsideTransitionalRuleScope none none (some false)
          else
            mk .pensionCassNotExemptBefore2028Art220_8_4 none none (some false)
      | some false, _ | _, some false =>
          mk .outsideTransitionalRuleScope none none (some false)
      | _, _ => mk .needsTransitionalEligibilityFact
  | .touristRentalIndependent2025Art220_8_5 =>
      if f.incomeYear != 2025 then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 21 (Art. 220^8(5))
        mk .outsideTransitionalRuleScope (some false)
      else
        match f.netDeterminationMethod with
        | none => mk .needsTransitionalEligibilityFact
        | some .realSystem | some .incomeNorm =>
            mk .historicalRules2025TouristIndependentArt220_8_5 (some true) (some 2025)
        | some .otherNotCovered =>
            mk .outsideTransitionalRuleScope (some false)
  | .touristRentalPersonalHomeRooms2025Art220_8_6 =>
      if f.incomeYear != 2025 then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 21 (Art. 220^8(6))
        mk .outsideTransitionalRuleScope (some false)
      else
        match f.isOwnerOfPersonalHomeRooms, f.isTouristAccommodationStructure, f.netDeterminationMethod with
        | some true, some false, some .realSystem | some true, some false, some .incomeNorm =>
            mk .historicalRules2025TouristPersonalHomeRoomsArt220_8_6 (some true) (some 2025)
        | some false, _, _ | _, some true, _ | _, _, some .otherNotCovered =>
            mk .outsideTransitionalRuleScope (some false)
        | _, _, _ => mk .needsTransitionalEligibilityFact
  | .independentActivityCass2025Art220_8_7 =>
      if f.incomeYear == 2025 then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 21 (Art. 220^8(7))
        mk .historicalRules2025IndependentCassArt220_8_7 (some true) (some 2025)
      else
        mk .outsideTransitionalRuleScope (some false)

/-!
## 7. Universal Invariants & Kernel-Verified Concrete Examples
-/

/-- Universal `Art. 220^6(4), (6)` conservation: whenever the five percentages total 100, the five budget shares
    add up to the CAM collected, for the default `15/20/5/40/20` split and for any budget-law split. -/
theorem art220_6_4_distribution_conserves_collected_cam (cam : Bani) (a b c d e : Nat)
    (h : a + b + c + d + e = 100) :
    budgetShareExactBani cam a + budgetShareExactBani cam b + budgetShareExactBani cam c +
      budgetShareExactBani cam d + budgetShareExactBani cam e = (cam : Rat) := by
  have hq : (a : Rat) + b + c + d + e = 100 := by
    have := congrArg (Nat.cast (R := Rat)) h
    simpa [Rat.natCast_add] using this
  unfold budgetShareExactBani
  grind

/-- Universal `2018-01-01` invariant: no CAM is certified for an income month before CAM took effect. -/
theorem art220_6_pre2018_never_calculated (f : Art220_6Facts) (hy : f.incomeYear < 2018) :
    (evalArt220_6CamDutyBaseAndDistributionForCoveredYear f).camDueRoundedBani = none ∧
    (evalArt220_6CamDutyBaseAndDistributionForCoveredYear f).mustFileD112Art220_7 = none := by
  unfold evalArt220_6CamDutyBaseAndDistributionForCoveredYear
  simp only [hy, ite_true]
  split <;> exact ⟨rfl, rfl⟩

/-- Universal `Arts. 219-220` invariant: no contribution duty or due date is certified for income before 2018. -/
theorem art219_220_pre2018_never_determined (f : Art219_220Facts) (hy : f.incomeYear < 2018) :
    (evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear f).camApplicable = none ∧
    (evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear f).nominalDueDay = none := by
  unfold evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear
  simp only [hy, ite_true]
  split <;> exact ⟨rfl, rfl⟩

/-- Universal `Art. 220^6(2^2)` invariant: a non-EU/non-treaty foreign employer can NEVER elect third-party CAM duties. -/
theorem art220_6_2_2_rejects_ineligible_employer_election (f : Art220_6Facts)
    (hy : 2024 ≤ f.incomeYear)
    (hm : 1 ≤ f.incomeMonth ∧ f.incomeMonth ≤ 12)
    (hcad : f.cadence = .monthly)
    (hsh : f.customAnnualBudgetSharesPct = none)
    (hcol : f.camCollectedOn = none)
    (ha : f.arrangement = .thirdPartyDirectByNonResidentPayerArt220_6_2_1_c)
    (hi : f.thirdPartyItem = .thirdPartyBenefitArt220_6_2_1 ∨ f.thirdPartyItem = .thirdPartyIncomeArt220_6_2_3)
    (hr : f.employerResidency = .foreignNonEuNonTreatyEmployer)
    (he : f.employerElectsThirdPartyCam = some true) :
    (evalArt220_6CamDutyBaseAndDistributionForCoveredYear f).status = .invalidElectionByIneligibleEmployer ∧
    (evalArt220_6CamDutyBaseAndDistributionForCoveredYear f).liableParty = .unresolved := by
  have hm1 : ¬(f.incomeMonth < 1) := by omega
  have hm2 : ¬(f.incomeMonth > 12) := by omega
  have hy18 : ¬(f.incomeYear < 2018) := by omega
  have h21 : ¬(f.incomeYear * 12 + f.incomeMonth < 24255) := by omega
  have h219 : 24261 ≤ f.incomeYear * 12 + f.incomeMonth := by omega
  have h24 : ¬(f.incomeYear * 12 + f.incomeMonth < 24289) := by omega
  rcases hi with h | h <;>
    simp [evalArt220_6CamDutyBaseAndDistributionForCoveredYear, defaultArt220_6Shares, monthIndex,
          nominalDue25, hm1, hm2, hy18, h21, h219, h24, hcad, hsh, hcol, ha, h, hr, he]

/-- Universal `Art. 220^6(7)` effective-date invariant: pre-2018 retroactive tranches are NEVER certified at 2.25% CAM. -/
theorem art220_6_7_pre2018_always_referred (f : Art220_6RetroFacts)
    (hm : 1 ≤ f.paymentMonth ∧ f.paymentMonth ≤ 12)
    (hb : f.qualifyingLegalBasisConfirmed = some true)
    (ht : ∃ t, t ∈ f.tranches ∧ t.refYear < 2018)
    (hvalid : f.tranches.all (fun t =>
      1 ≤ t.refMonth && t.refMonth ≤ 12 && t.refYear ≥ 1990 && t.allocatedBaseBani > 0) = true)
    (hprior : f.tranches.any (fun t =>
      monthIndex t.refYear t.refMonth ≥ monthIndex f.paymentYear f.paymentMonth) = false) :
    (evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear f).status = .beforeCamEffectiveDate2018 := by
  rcases ht with ⟨t0, hmem, hlt⟩
  have hne : f.tranches ≠ [] := by
    intro heq
    rw [heq] at hmem
    cases hmem
  have hm1 : ¬(f.paymentMonth < 1) := by omega
  have hm2 : ¬(f.paymentMonth > 12) := by omega
  have hany : f.tranches.any (fun t => decide (t.refYear < 2018)) = true :=
    List.any_eq_true.mpr ⟨t0, hmem, decide_eq_true hlt⟩
  have hne' : f.tranches.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp only [evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear, nominalDue25, hb, hne', hvalid, hprior, hany]
  simp [hm1, hm2]

/-- Universal `Arts. 220^6(7) & 220^7(2)` invariant: a tranche for the payment month or later is never certified. -/
theorem art220_6_7_non_prior_month_never_calculated (f : Art220_6RetroFacts)
    (ht : f.tranches.any (fun t =>
      monthIndex t.refYear t.refMonth ≥ monthIndex f.paymentYear f.paymentMonth) = true) :
    (evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear f).rectifyingD112CountArt220_7_2 = none := by
  unfold evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear
  cases nominalDue25 f.paymentYear f.paymentMonth false with
  | none => rfl
  | some due =>
      cases f.qualifyingLegalBasisConfirmed with
      | none => rfl
      | some basis =>
          cases basis with
          | false => rfl
          | true =>
              simp only [ht, ite_true]
              split <;> rfl

/-- Universal `Art. 220^8(4)` invariant: the repealed paragraph exempts confirmed pensioner pension income of no
    year. Income of 2028 or later is outside it (`OUG nr. 54/2026 Art. 10(1) pct. 6`). -/
theorem art220_8_4_exempts_no_pension_year (f : Art220_8Facts)
    (hs : f.scenario = .pensionIncomeCassExemptionFrom2028Art220_8_4)
    (hp : f.isPensioner = some true)
    (hi : f.isPensionIncome = some true)
    (hd : f.eventDay = none) :
    (2028 ≤ f.incomeYear →
      (evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear f).status = .outsideTransitionalRuleScope) ∧
    (evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear f).pensionCassExemptArt220_8_4 = some false := by
  by_cases hge : 2028 ≤ f.incomeYear <;>
    simp [evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear, hs, hp, hi, hd, hge]

/-- Universal `Art. 220^8` invariant: an event date outside the stated year is always refused, in every scenario. -/
theorem art220_8_contradictory_event_date_refused (f : Art220_8Facts) (d : Day)
    (hd : f.eventDay = some d)
    (hy : (RoFiscal.Procedure.CpfBridge.civilFromDays d).1 ≠ (f.incomeYear : Int)) :
    (evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear f).status = .incomeYearContradictsEventDate := by
  simp [evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear, hd, hy]

/-- Kernel-verified concrete regression suite across all four Arts. 219, 220, 220^6, 220^7, and 220^8 evaluators. -/
theorem art219_220s8_core_examples :
    -- 1. Art. 219(2) & 220(2): foreign EU salary with employer agreement in Nov 2025 -> individual files D112 (incl. employer contribs), due 2025-12-19!
    let e219Agr := evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear
      ⟨.salariesInRoAndEuEeaChArt216_2, some true, some true, none, 2025, 11⟩
    -- 2. Art. 219(4) & 220(4): foreign EU independent activity in 2026 -> D212 self-assessment (CAS+CASS, NO CAM), due 2027-05-25!
    let e219Ind := evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear
      ⟨.independentInRoAndEuEeaChArt216_3, some true, none, none, 2026, 6⟩
    -- 3. Art. 220^6(1),(3),(4): 12,000 gross - 1,000 Art. 142 - 1,000 FNUASS Art. 220^5 = 10,000 base -> 2.25% = 225 lei (shares: 33.75/45/11.25/90/45), Nov 2025 due 2025-12-19!
    let eCam := evalArt220_6CamDutyBaseAndDistributionForCoveredYear
      ⟨.standardEmployerArt220_1_a, .notThirdParty, .romanianResidentEmployer, .monthly, none, none, 2025, 11, none, 1200000, 100000, 100000, none, some (ymd 2025 12 18)⟩
    -- 4. Art. 220^6(2^2)-(2^3) & 220^7(1^1): non-resident third-party income with RO employer election -> employer pays & files D112!
    let eCamTp := evalArt220_6CamDutyBaseAndDistributionForCoveredYear
      ⟨.thirdPartyDirectByNonResidentPayerArt220_6_2_1_c, .thirdPartyIncomeArt220_6_2_3, .romanianResidentEmployer, .monthly, none, some true, 2026, 6, none, 1000000, 0, 0, none, none⟩
    -- 5. Art. 220^6(7) & 220^7(2): retroactive arrears for 2 duplicate May 2025 rows + 1 June 2025 row (total 20,000) paid Nov 2025 -> 2 rectifying D112s, CAM 450, due 2025-12-19!
    let eRetro := evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear
      ⟨2025, 11, some true, [⟨2025, 5, 500000, camStandardRate⟩, ⟨2025, 5, 500000, camStandardRate⟩, ⟨2025, 6, 1000000, camStandardRate⟩]⟩
    -- 6. Art. 220^8(3): Art. 180 option on 2025-07-31 -> deadline 2026-05-25; on 2025-08-01 -> new regime!
    let e220_8_3 := evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear
      ⟨.optionalCassArt180ElectionDeadlineArt220_8_3, some (ymd 2025 7 31), 2025, none, none, none, none, none⟩
    -- 7. Art. 220^8(6): 2025 personal-home tourist rooms (owner=true, touristStructure=false, incomeNorm) -> 2025 rules!
    let e220_8_6 := evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear
      ⟨.touristRentalPersonalHomeRooms2025Art220_8_6, none, 2025, none, none, some .incomeNorm, some true, some false⟩
    e219Agr.status = .determinedD112IndividualWithAgreement ∧
    e219Agr.includesEmployerContributions = some true ∧
    e219Agr.adjustedDueDay = some (ymd 2025 12 19) ∧
    e219Ind.status = .determinedD212IndependentSelfAssessment ∧
    e219Ind.camApplicable = some false ∧
    e219Ind.adjustedDueDay = some (ymd 2027 5 25) ∧
    eCam.taxableCamBaseBani = some 1000000 ∧
    eCam.camDueExactBani = some (22500 : Rat) ∧
    eCam.shareFnuassMedicalLeaveBani = some (9000 : Rat) ∧
    eCam.distributionMonthEndDay = some (ymd 2025 12 31) ∧
    eCamTp.distributionMonthEndDay = none ∧
    eCam.adjustedDueDay = some (ymd 2025 12 19) ∧
    eCamTp.liableParty = .employerOrAssimilatedPayer ∧
    eCamTp.employerElectionAppliedArt220_6_2_2 = some true ∧
    eCamTp.thirdPartyIncomeExtensionAppliedArt220_6_2_3 = some true ∧
    eRetro.rectifyingD112CountArt220_7_2 = some 2 ∧
    eRetro.totalCamDueExactBani = some (45000 : Rat) ∧
    eRetro.adjustedDueDay = some (ymd 2025 12 19) ∧
    e220_8_3.status = .art180PreAug2025DeadlineMay25_2026Art220_8_3 ∧
    e220_8_3.paymentDueDay = some (ymd 2026 5 25) ∧
    e220_8_6.status = .historicalRules2025TouristPersonalHomeRoomsArt220_8_6 := by
  decide +kernel

/-- Kernel-verified refusals and boundaries for effective dates, the repealed reduced rate, prior periods, per-month
    rounding and contradictory dates. -/
theorem art219_220s8_boundary_examples :
    let cross (kind : Art219ForeignIncomeKind) (agr : Option Bool) (cad : Option Art220_6Cadence) (y m : Nat) :=
      evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear ⟨kind, some true, agr, cad, y, m⟩
    let employer (y m : Nat) (reduced : Option Bool) (gross : Nat) :=
      evalArt220_6CamDutyBaseAndDistributionForCoveredYear
        ⟨.standardEmployerArt220_1_a, .notThirdParty, .romanianResidentEmployer, .monthly, none, none, y, m, reduced,
          gross, 0, 0, none, none⟩
    let nonResidentPayer (item : Art220_6ThirdPartyItem) (elects : Option Bool) (y m : Nat) :=
      evalArt220_6CamDutyBaseAndDistributionForCoveredYear
        ⟨.thirdPartyDirectByNonResidentPayerArt220_6_2_1_c, item, .romanianResidentEmployer, .monthly, none, elects, y, m,
          some false, 1000000, 0, 0, none, none⟩
    let retro (tranches : List Art220_6RetroTranche) :=
      evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear ⟨2026, 11, some true, tranches⟩
    let reducedRate : Rate := { num := 27, den := 8000, den_pos := by omega }
    -- Arts. 219-220: quarterly employer cadence, month validation, 2018 gate, unpinned D212 deadlines
    (cross .salariesInRoAndEuEeaChArt216_2 (some false) none 2026 5).status = .needsEmployerFilingCadence ∧
    (cross .salariesInRoAndEuEeaChArt216_2 (some false) (some .quarterly) 2026 5).nominalDueDay = some (ymd 2026 7 25) ∧
    (cross .salariesInRoAndEuEeaChArt216_2 (some false) (some .monthly) 2026 5).nominalDueDay = some (ymd 2026 6 25) ∧
    (cross .salariesInRoAndEuEeaChArt216_2 (some false) (some .monthly) 2017 12).status = .beforeContributionRules2018 ∧
    (cross .independentInRoAndEuEeaChArt216_3 none none 2026 99).status = .invalidIncomeMonth ∧
    (cross .salaryInRoAndIndependentInEuEeaChArt216_4 none none 2023 6).status = .determinedD212DeadlineOutsidePinnedText ∧
    (cross .salaryInRoAndIndependentInEuEeaChArt216_4 none none 2023 6).nominalDueDay = none ∧
    (cross .salaryInRoAndIndependentInEuEeaChArt216_4 none none 2024 6).adjustedDueDay = some (ymd 2025 5 26) ∧
    -- Art. 220^6: CAM from 2018-01; reduced-rate window 2019-01..2023-10
    (employer 2017 12 none 1000000).status = .beforeCamEffectiveDate2018 ∧
    (employer 2018 12 none 1000000).camDueRoundedBani = some 22500 ∧
    (employer 2019 1 none 1000000).status = .needsReducedRateConfirmation ∧
    (employer 2023 10 (some true) 1000000).status = .repealedReducedRateOutsidePinnedText ∧
    (employer 2023 10 (some false) 1000000).camDueRoundedBani = some 22500 ∧
    (employer 2023 11 none 1000000).camDueRoundedBani = some 22500 ∧
    -- Art. 220^6(4): shares follow the whole-leu amount collected
    (employer 2026 5 none 405000).camDueExactBani = some ((18225 : Rat) / 2) ∧
    (employer 2026 5 none 405000).camDueRoundedBani = some 9100 ∧
    (employer 2026 5 none 405000).shareFnuassMedicalLeaveBani = some (3640 : Rat) ∧
    -- Art. 220^6(2^1) from 2021-03, (2^2) from 2021-09, (2^3) from 2024-01
    (nonResidentPayer .thirdPartyBenefitArt220_6_2_1 none 2021 2).status = .thirdPartyRuleNotInForceForIncomeMonth ∧
    (nonResidentPayer .thirdPartyBenefitArt220_6_2_1 none 2021 3).liableParty = .individualEmployee ∧
    (nonResidentPayer .thirdPartyBenefitArt220_6_2_1 (some true) 2021 8).status = .thirdPartyRuleNotInForceForIncomeMonth ∧
    (nonResidentPayer .thirdPartyBenefitArt220_6_2_1 none 2021 9).status = .needsEmployerElectionConfirmation ∧
    (nonResidentPayer .thirdPartyIncomeArt220_6_2_3 (some true) 2023 12).status = .thirdPartyRuleNotInForceForIncomeMonth ∧
    (nonResidentPayer .thirdPartyIncomeArt220_6_2_3 (some true) 2024 1).liableParty = .employerOrAssimilatedPayer ∧
    -- Arts. 220^6(7), 220^7(2): prior months only, repealed reduced rate, per-month rounding, empty amounts
    (retro [⟨2026, 11, 1000000, camStandardRate⟩]).status = .referenceMonthNotPriorToPayment ∧
    (retro [⟨2026, 10, 1000000, camStandardRate⟩]).rectifyingD112CountArt220_7_2 = some 1 ∧
    (retro [⟨2022, 6, 500000, reducedRate⟩]).status = .repealedReducedRateOutsidePinnedText ∧
    (retro [⟨2023, 11, 500000, reducedRate⟩]).status = .invalidHistoricalCamRate ∧
    (retro [⟨2025, 3, 2000, camStandardRate⟩, ⟨2025, 4, 2000, camStandardRate⟩]).totalCamDueExactBani = some (90 : Rat) ∧
    (retro [⟨2025, 3, 2000, camStandardRate⟩, ⟨2025, 4, 2000, camStandardRate⟩]).totalCamDueRoundedBani = some 0 ∧
    (retro [⟨2025, 3, 2000, camStandardRate⟩, ⟨2025, 3, 2000, camStandardRate⟩]).totalCamDueRoundedBani = some 100 ∧
    (retro [⟨2025, 3, 0, camStandardRate⟩]).status = .invalidPaymentMonthOrTranches ∧
    -- Art. 220^8(3)-(4): the event date must fall in the stated year
    (evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear
      ⟨.optionalCassArt180ElectionDeadlineArt220_8_3, some (ymd 2025 7 31), 2030, none, none, none, none, none⟩).status =
      .incomeYearContradictsEventDate ∧
    (evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear
      ⟨.pensionIncomeCassExemptionFrom2028Art220_8_4, none, 2027, some true, some true, none, none, none⟩).pensionCassExemptArt220_8_4 =
      some false := by
  decide +kernel

/-!
## Public rules

Each rule answers an income year that the stored law text covers and blocks an earlier one with
`beforeCoverage`. The record of a covered year comes from the rule's `ForCoveredYear` definition.
-/

/-- Public rule of `evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear`.
    An income year before 2025, the first year of the stored law text, is blocked with
    `beforeCoverage`. -/
private abbrev firstCoveredYear219 : Nat := 2025

def evalArt219And220CrossBorderForeignIncomeDuties (f : Art219_220Facts) : Verdict Art219_220Result :=
  if f.incomeYear < firstCoveredYear219 then .blocked (.beforeCoverage (ymd firstCoveredYear219 1 1))
  else .value (evalArt219_220CrossBorderForeignIncomeDutiesForCoveredYear f)

/-- Public rule of `evalArt220_6CamDutyBaseAndDistributionForCoveredYear`.
    An income year before 2025, the first year of the stored law text, is blocked with
    `beforeCoverage`. -/
def evalArt220s6CamDutyBaseAndDistribution (f : Art220_6Facts) : Verdict Art220_6Result :=
  if f.incomeYear < firstCoveredYear219 then .blocked (.beforeCoverage (ymd firstCoveredYear219 1 1))
  else .value (evalArt220_6CamDutyBaseAndDistributionForCoveredYear f)

/-- Public rule of `evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear`.
    A payment year before 2025, the first year of the stored law text, is blocked with
    `beforeCoverage`. So is a reference month before 2025: `Art. 220^6(7)` computes it with "prevederile
    legale în vigoare în acea perioadă", which are not stored. -/
def evalArt220s6And220s7RetroactiveCamAndRectifyingD112 (f : Art220_6RetroFacts) : Verdict Art220_6RetroResult :=
  if f.paymentYear < firstCoveredYear219 || f.tranches.any (fun t => t.refYear < firstCoveredYear219) then
    .blocked (.beforeCoverage (ymd firstCoveredYear219 1 1))
  else .value (evalArt220_6_7RetroactiveCamAndRectifyingD112ForCoveredYear f)

/-- Public rule of `evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear`.
    The stored `Art. 220^8(1)-(2)` name income and options of 2024 themselves: "Pentru veniturile
    realizate în anul fiscal 2024, obligațiile fiscale sunt cele în vigoare la data realizării
    venitului". Those paragraphs answer 2024, and the paragraphs on income of 2025 answer that an
    earlier year is outside them. The pension paragraph `(4)` says nothing of a year before 2025, whose
    contribution rules are not stored, so there an income year before 2025 is blocked with
    `beforeCoverage`. Its repeal leaves the CASS on a pensioner's pension of 2028 (`OUG nr. 54/2026
    Art. 69(4)`), and a pension year whose CASS no stored act settles waits for one
    (`Art168.evalPensionCassApplies`). The payment deadline of an election answers options of 2024 ("au optat ... în
    cursul anului 2024", paragraph (2)) and options exercised "până la data de 31 iulie 2025 inclusiv"
    (paragraph (3)), so an election year before 2024 is blocked with `beforeCoverage` from 1 January 2024
    before the election day is asked. -/
def evalArt220s8TransitionalRegimeAndDeadlines (f : Art220_8Facts) : Verdict Art220_8Result :=
  match f.scenario with
  | .pensionIncomeCassExemptionFrom2028Art220_8_4 =>
      if f.incomeYear < firstCoveredYear219 then .blocked (.beforeCoverage (ymd firstCoveredYear219 1 1))
      else
        let r := evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear f
        let isPensionerPension := r.status == .outsideTransitionalRuleScope &&
          f.isPensioner == some true && f.isPensionIncome == some true
        (RoFiscal.Articles.Art168.evalPensionCassApplies (ymd f.incomeYear 12 1) (!isPensionerPension)).map fun _ => r
  | .optionalCassArt180ElectionDeadlineArt220_8_3 =>
      if f.incomeYear < 2024 then .blocked (.beforeCoverage (ymd 2024 1 1)) -- statutory-date: Legea nr. 141/2025 Art. II pct. 40 (Art. 220^8(3))
      else .value (evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear f)
  | _ => .value (evalArt220_8TransitionalRegimeAndDeadlinesForCoveredYear f)

/-- Pension income of a pensioner by year (`Art. 220^8(4)`, `OUG nr. 54/2026 Art. 10(1) pct. 6, Art. 69(3)-(4)`): not
    exempt in 2027, not exempt in 2028 after the repeal, and waiting for an act from 2029. A person who is no
    pensioner is outside the paragraph in every year, and a year without the facts asks for them. -/
theorem art220_8_4_answers_by_income_year :
    let pension (year : Nat) (isPensioner : Option Bool) :=
      (evalArt220s8TransitionalRegimeAndDeadlines
        ⟨.pensionIncomeCassExemptionFrom2028Art220_8_4, none, year, isPensioner, some true, none, none, none⟩).map
        fun r => (r.status, r.pensionCassExemptArt220_8_4)
    pension 2027 (some true) = .value (.pensionCassNotExemptBefore2028Art220_8_4, some false) ∧
    pension 2028 (some true) = .value (.outsideTransitionalRuleScope, some false) ∧
    pension 2029 (some true) =
      .blocked (.pendingAct "pensionHealthContributionDeduction" (ymd 2029 1 1)) ∧
    pension 2029 (some false) = .value (.outsideTransitionalRuleScope, some false) ∧
    pension 2029 none = .value (.needsTransitionalEligibilityFact, none) := by
  decide +kernel

/-- The payment deadline of an election of 2023 is before coverage from 1 January 2024, whether or not
    the election day is given: `Art. 220^8(2)-(3)` answer elections of 2024 and of 2025 only. -/
theorem election_deadline_before_2024_is_before_coverage :
    evalArt220s8TransitionalRegimeAndDeadlines
      ⟨.optionalCassArt180ElectionDeadlineArt220_8_3, none, 2023, none, none, none, none, none⟩ =
      .blocked (.beforeCoverage (ymd 2024 1 1)) ∧
    evalArt220s8TransitionalRegimeAndDeadlines
      ⟨.optionalCassArt180ElectionDeadlineArt220_8_3, some (ymd 2023 5 2), 2023, none, none, none, none, none⟩ =
      .blocked (.beforeCoverage (ymd 2024 1 1)) := by
  constructor <;> simp [evalArt220s8TransitionalRegimeAndDeadlines]

/-- An income year before 2025 is before coverage for the cross-border duties and for the CAM duty. -/
theorem art219_220s8_rules_block_income_before_coverage :
    (∀ f : Art219_220Facts, f.incomeYear < 2025 →
      evalArt219And220CrossBorderForeignIncomeDuties f = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (∀ f : Art220_6Facts, f.incomeYear < 2025 →
      evalArt220s6CamDutyBaseAndDistribution f = .blocked (.beforeCoverage (ymd 2025 1 1))) := by
  refine ⟨?_, ?_⟩
  · intro f h
    unfold evalArt219And220CrossBorderForeignIncomeDuties
    simp [h]
  · intro f h
    unfold evalArt220s6CamDutyBaseAndDistribution
    simp [h]

/-- A payment of November 2026 that carries 10,000 lei for June 2024 is before coverage: the rules in
    force in 2024 that `Art. 220^6(7)` applies are not stored. -/
theorem retroactive_cam_blocks_a_reference_month_before_coverage :
    evalArt220s6And220s7RetroactiveCamAndRectifyingD112
      ⟨2026, 11, some true, [⟨2024, 6, 1000000, camStandardRate⟩]⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  simp [evalArt220s6And220s7RetroactiveCamAndRectifyingD112]

theorem art219_220s8_missing_facts_examples :
    (evalArt219And220CrossBorderForeignIncomeDuties
      ⟨.salariesInRoAndEuEeaChArt216_2, none, none, none, 2026, 5⟩).map (·.missingFacts) =
      .value [.inputFact "f_ro_legislation_established_by_authority" []] ∧
    (evalArt220s6And220s7RetroactiveCamAndRectifyingD112
      ⟨2026, 6, none, [⟨2026, 5, 1000000, camStandardRate⟩]⟩).map (·.missingFacts) =
      .value [.inputFact "f_qualifying_legal_basis_confirmed" []] ∧
    (evalArt220s8TransitionalRegimeAndDeadlines
      ⟨.touristRentalPersonalHomeRooms2025Art220_8_6, none, 2025, none, none, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_is_owner_of_personal_home_rooms" [],
              .inputFact "f_is_tourist_accommodation_structure" [],
              .inputFact "f_net_determination_method" []] := by
  decide +kernel

end RoFiscal.Articles.Art219_220s8
