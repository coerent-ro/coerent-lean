-- ABOUTME: Implements Fiscal Code Title V CASS & CAM provisions (Arts. 157, 157^1-157^9, 169^1-169^2, 182^1(3), 216(1), 217-218, 220^1-220^2, 220^4-220^5).
-- ABOUTME: Incorporates HG 1/2016 Title V pct. 11, 30, 31, exact 2.5x/3-salary travel ceilings, the 30-free-day Art. 217 registration term (CPF Art. 75, CPC Art. 181), CAM Art. 60 & Art. 220^5 exclusions, and kernel proofs.

import RoFiscal.L2.TitleIX_Rem_Gold
import RoFiscal.Parameters.Payroll

namespace RoFiscal.L2.Art157_220s5_CassCam_Gold

open RoFiscal.Core
open RoFiscal.L3.CPFBridge
open RoFiscal.L2.TitleIX_Rem_Gold (freeDaysDeadline)

/-!
## 1. Article 157(1)-(2) — Salary CASS Monthly Base, 2.5x / 3-Salary Travel Ceiling & Exclusions
Covers `Art. 157(1)(a)-(v)`, `Art. 157(2)` + `HG 1/2016 Titlul V pct. 11`.
-/

/-- Taxable part of a travel allowance, or why it cannot be established. -/
inductive TravelExcess where
  | taxable (bani : Rat)
  | needsEvidence
  | contradictory
  deriving Repr, DecidableEq

/-- Part of a monthly travel allowance above the non-taxable ceiling of `Art. 157(1)(m)-(p)` and `Art. 220^4(1)(h)-(k)`.
    The ceiling is `min(2.5 * dailyRate * days, 3 * monthlyPay * days / workingDays)`, or `dailyRate * days` for travel to
    Romania paid by a foreign employer. A paid allowance needs 1-31 travel days and, for the pay ceiling, a month of
    1-23 working days. -/
def travelAllowanceExcess (paidBani dailyRateBani monthlyPayBani travelDays workingDays : Option Nat)
    (foreignEmployerInRo : Option Bool) : TravelExcess :=
  let above (paid : Nat) (ceiling : Rat) : TravelExcess :=
    .taxable (if (paid : Rat) ≤ ceiling then 0 else (paid : Rat) - ceiling)
  match paidBani with
  | none => .needsEvidence
  | some 0 => .taxable 0
  | some paid =>
      if travelDays == some 0 || decide (31 < travelDays.getD 1) ||
          (foreignEmployerInRo != some true && (workingDays == some 0 || decide (23 < workingDays.getD 1))) then
        .contradictory
      else
        match foreignEmployerInRo, dailyRateBani, travelDays, monthlyPayBani, workingDays with
        | some true, some rate, some days, _, _ => above paid ((rate * days : Nat) : Rat)
        | some false, some rate, some days, some pay, some work =>
            let rateCeiling : Rat := ((5 * rate * days : Nat) : Rat) / 2
            let payCeiling : Rat := ((3 * pay * days : Nat) : Rat) / (work : Rat)
            above paid (if rateCeiling ≤ payCeiling then rateCeiling else payCeiling)
        | _, _, _, _, _ => .needsEvidence

structure Art157SalaryCassFacts where
  subjectToRoSocialSecurityLegislation : Option Bool
  grossSalaryAndAssimilatedArt157_1Bani : Option Nat
  mealAndHolidayVouchersNominalBani : Option Nat
  art157_2ExcludedOtherItemsBani : Option Nat
  travelAllowancePaidBani : Option Nat
  travelLegalDailyRateBani : Option Nat
  travelBaseMonthlySalaryBani : Option Nat
  travelDaysInMonth : Option Nat
  workingDaysInMonth : Option Nat
  isForeignEmployerDelegatedInRo : Option Bool
  deriving Repr, DecidableEq

inductive Art157CassStatus where
  | taxableMonthlyCassBaseComputedArt157
  | exemptOutsideRoSocialSecurityCoordination
  | needsEvidence
  | invalidInput
  deriving Repr, DecidableEq

structure Art157SalaryCassResult where
  cassStatus : Art157CassStatus
  taxableTravelExcessBani : Option Rat
  monthlyCassBaseBani : Option Rat
  cassDue10PctBani : Option Rat
  deriving Repr, DecidableEq

/-- `Art. 157(1)-(2)` & `HG Titlul V pct. 11`: monthly salary CASS base and 10% CASS. Gross pay is entered without meal
    and holiday vouchers and without travel allowances. The vouchers are added because Art. 157(2) keeps them in the CASS
    base, and travel allowances are added only above their ceiling. Every amount must be stated, even when zero, and the
    excluded items must be part of the gross pay. Amounts are exact, before whole-leu rounding in the D112 return. -/
def evalArt157SalaryCassBaseAndTravelCeiling (f : Art157SalaryCassFacts) :
    Verdict Art157SalaryCassResult :=
  match f.subjectToRoSocialSecurityLegislation with
  | some false => .value ⟨.exemptOutsideRoSocialSecurityCoordination, none, none, none⟩
  | none => .value ⟨.needsEvidence, none, none, none⟩
  | some true =>
      match f.grossSalaryAndAssimilatedArt157_1Bani, f.art157_2ExcludedOtherItemsBani,
          f.mealAndHolidayVouchersNominalBani,
          travelAllowanceExcess f.travelAllowancePaidBani f.travelLegalDailyRateBani f.travelBaseMonthlySalaryBani
            f.travelDaysInMonth f.workingDaysInMonth f.isForeignEmployerDelegatedInRo with
      | _, _, _, .contradictory => .value ⟨.invalidInput, none, none, none⟩
      | some gross, some excluded, vouchersOpt, travel =>
          if gross < excluded then .value ⟨.invalidInput, none, none, none⟩
          else
            match vouchersOpt, travel with
            | some vouchers, .taxable excess =>
                let base : Rat := ((gross - excluded + vouchers : Nat) : Rat) + excess
                .value ⟨.taxableMonthlyCassBaseComputedArt157, some excess, some base, some (base * 10 / 100)⟩
            | _, _ => .value ⟨.needsEvidence, none, none, none⟩
      | _, _, _, _ => .value ⟨.needsEvidence, none, none, none⟩

/-!
## 2. Articles 157^1, 157^2, 157^4, 157^5, 157^7, 157^8 & 157^9 — Special CASS Monthly & Annual Bases
Covers all 7 special CASS base articles in Title V.
-/

inductive Art157_4BenefitKind where
  | unemploymentBenefitArt155_1_j
  | healthIndemnityArt155_1_i
  | otherSocialProtectionRight
  deriving Repr, DecidableEq

inductive Art157SpecialCassTrack where
  | art157_1SuspendedFromOffice
      (earnedSalaryOrAssimilatedIncomeInMonth : Option Bool)
      (monthlyGrossMinimumWageBani : Option Nat)
  | art157_2ForeignBoardOrDirectorAnnual
      (subjectToRoSocialSecurity : Option Bool)
      (annualGrossForeignRemunerationBani : Option Nat)
  | art157_4UnemploymentSocialProtectionOrHealthAllowance
      (benefitKind : Option Art157_4BenefitKind)
      (medicalLeaveIndemnityCode : Option Nat)
      (monthlyBenefitOrIndemnityBani : Option Nat)
  | art157_5PermanentMissionAbroadStaff
      (domesticBaseSalaryOrFunctionPayBani : Option Nat)
      (statutorySupplementsBani : Option Nat)
  | art157_7Art155_1_kIndemnity
      (monthlyIndemnityBani : Option Nat)
  | art157_8Art155_1_lRights
      (monthlyEntitlementBani : Option Nat)
  | art157_9Art155_1_mMonetaryRights
      (monthlyMonetaryRightsBani : Option Nat)
  | unknown
  deriving Repr, DecidableEq

structure Art157SpecialCassFacts where
  track : Art157SpecialCassTrack
  deriving Repr, DecidableEq

inductive Art157SpecialBaseStatus where
  | monthlyCassBaseDetermined
  | annualCassBaseDeterminedArt157_2
  | exemptOutsideRoSocialSecurityArt157_2
  | notDueSalaryEarnedInMonthArt168_1_2
  | notDueMedicalLeaveCodeOutsideArt155_1_i
  | baseSetButChargeNotListedInArt155_1
  | needsEvidence
  deriving Repr, DecidableEq

structure Art157SpecialCassResult where
  baseStatus : Art157SpecialBaseStatus
  cassBaseBani : Option Nat
  cassDue10PctBani : Option Rat
  deriving Repr, DecidableEq

/-- Exact 10% CASS on a stated base, or a request for the missing amount. -/
def cassOnStatedBase (status : Art157SpecialBaseStatus) (baseBani : Option Nat) : Art157SpecialCassResult :=
  match baseBani with
  | some b => ⟨status, some b, some ((b : Rat) * 10 / 100)⟩
  | none => ⟨.needsEvidence, none, none⟩

/-- `Art. 157^1, 157^2, 157^4, 157^5, 157^7, 157^8, 157^9`: special CASS bases and 10% CASS.
    - 157^1: the minimum wage, only for a suspension month without salary income (`Art. 168(1^2)`).
    - 157^2: annual gross foreign management pay, when Romanian social security applies.
    - 157^4: unemployment benefit (`Art. 155(1)(j)`) and health indemnities for medical-leave codes 01, 07 and 10
      (`Art. 155(1)(i)`). Other social-protection rights get their base from Art. 157^4, but neither `Art. 155(1)` nor
      `Art. 168(1^3)` names them, so no charge is calculated.
    - 157^5: domestic base pay plus statutory supplements for staff on permanent mission abroad.
    - 157^7-157^9: the amount of the `Art. 155(1)(k)`, `(l)` or `(m)` right. -/
def evalArt157_1To157_9SpecialCassBases (f : Art157SpecialCassFacts) :
    Verdict Art157SpecialCassResult :=
  .value <| match f.track with
  | .unknown => ⟨.needsEvidence, none, none⟩
  | .art157_1SuspendedFromOffice earnedSalary minWage =>
      match earnedSalary with
      | some true => ⟨.notDueSalaryEarnedInMonthArt168_1_2, none, none⟩
      | some false => cassOnStatedBase .monthlyCassBaseDetermined minWage
      | none => ⟨.needsEvidence, none, none⟩
  | .art157_2ForeignBoardOrDirectorAnnual coordination annual =>
      match coordination with
      | some false => ⟨.exemptOutsideRoSocialSecurityArt157_2, none, none⟩
      | some true => cassOnStatedBase .annualCassBaseDeterminedArt157_2 annual
      | none => ⟨.needsEvidence, none, none⟩
  | .art157_4UnemploymentSocialProtectionOrHealthAllowance kind code amount =>
      match kind, code with
      | some .unemploymentBenefitArt155_1_j, _ => cassOnStatedBase .monthlyCassBaseDetermined amount
      | some .healthIndemnityArt155_1_i, some c =>
          if c == 1 || c == 7 || c == 10 then cassOnStatedBase .monthlyCassBaseDetermined amount
          else ⟨.notDueMedicalLeaveCodeOutsideArt155_1_i, none, none⟩
      | some .otherSocialProtectionRight, _ =>
          match amount with
          | some b => ⟨.baseSetButChargeNotListedInArt155_1, some b, none⟩
          | none => ⟨.needsEvidence, none, none⟩
      | _, _ => ⟨.needsEvidence, none, none⟩
  | .art157_5PermanentMissionAbroadStaff basePay supplements =>
      match basePay, supplements with
      | some b, some s => cassOnStatedBase .monthlyCassBaseDetermined (some (b + s))
      | _, _ => ⟨.needsEvidence, none, none⟩
  | .art157_7Art155_1_kIndemnity amount
  | .art157_8Art155_1_lRights amount
  | .art157_9Art155_1_mMonetaryRights amount => cassOnStatedBase .monthlyCassBaseDetermined amount

/-!
## 3. Articles 169^1, 169^2 & 182^1(3) — Foreign-Income D212 CASS Declarations & Dependant Option Filing
Covers `Art. 169^1`, `Art. 169^2`, `Art. 182^1(3)` + `CPF Art. 75`. (Preserves protected `182^1(2),(4)` and interpretive `182^1(1)`.)
-/

/-- A deadline that is dated, waits for a fact, or does not exist on the chosen branch. -/
inductive TitleVDeadline where
  | dueOnDay (day : Day)
  | undeterminedNeedsFacts
  | notApplicable
  deriving Repr, DecidableEq

inductive Art169And182_1Track where
  | art169_1ForeignBoardRemunerationD212
      (receivesArt157_2ForeignBoardIncome : Option Bool)
      (subjectToRoSocialSecurity : Option Bool)
  | art169_2ForeignPensionSubjectToCassD212
      (receivesForeignPensionSubjectToCass : Option Bool)
      (subjectToRoSocialSecurity : Option Bool)
  | art182_1_3DependantCassOptionD212
      (payerOwesCassOnArt155_1Income : Option Bool)
      (exercisesOptionViaD212DuringYear : Option Bool)
      (dependantCassDisclosedInD212 : Option Bool)
      (optionFilingDay : Option Day)
  | unknown
  deriving Repr, DecidableEq

structure Art169And182_1Facts where
  track : Art169And182_1Track
  deriving Repr, DecidableEq

inductive Art169And182_1Outcome where
  | mandatoryArt122SingleReturnFilingArt169_1
  | mandatoryArt122SingleReturnFilingArt169_2
  | notRequiredOutsideScopeOrForeignCoordination
  | validDependantCassOptionFiledViaD212Art182_1_3
  | invalidDependantOptionMissingD212OrDisclosureArt182_1_3
  | payerNotEligibleWithoutCassIncomeArt182_1_1
  | optionNotInForceBeforeAugust2025
  | needsEvidence
  deriving Repr, DecidableEq

structure Art169And182_1Result where
  filingOutcome : Art169And182_1Outcome
  secondInstalment75PctMay25Deadline : TitleVDeadline
  deriving Repr, DecidableEq

/-- First day on which Art. 182^1 (Law 141/2025) is in force. -/
def art182_1InForceFrom : Day := ymd 2025 8 1

/-- First day of the stored CASS rate of `Art. 156`. A dependant CASS option filed before it is before coverage. -/
def art182_1FirstCoveredDay : Day := RoFiscal.Parameters.Payroll.cassEmployeeRate.earliest.first

/-- `Art. 169^1, 169^2, 182^1(1),(3),(4)` & `CPF Art. 75`: Single Return (D212) duty for foreign management pay and foreign
    pensions subject to CASS, and the filing requirements of the dependant CASS option. The option needs a payer who owes
    CASS on Art. 155(1) income, a D212 filed on or after 1 August 2025 and the CASS shown in it. Only such an option has
    a 75% instalment, due by 25 May of the next year and moved to a working day. An option filed before the first
    stored CASS rate is answered with `beforeCoverage`. -/
def evalArt169_1To182_1CassDeclarationsAndDependantOption (f : Art169And182_1Facts) :
    Verdict Art169And182_1Result :=
  let d212Duty (income coordination : Option Bool) (duty : Art169And182_1Outcome) : Verdict Art169And182_1Result :=
    if income == some false || coordination == some false then
      .value ⟨.notRequiredOutsideScopeOrForeignCoordination, .notApplicable⟩
    else if income == some true && coordination == some true then
      .value ⟨duty, .notApplicable⟩
    else
      .value ⟨.needsEvidence, .notApplicable⟩
  match f.track with
  | .unknown => .value ⟨.needsEvidence, .undeterminedNeedsFacts⟩
  | .art169_1ForeignBoardRemunerationD212 income coordination =>
      d212Duty income coordination .mandatoryArt122SingleReturnFilingArt169_1
  | .art169_2ForeignPensionSubjectToCassD212 income coordination =>
      d212Duty income coordination .mandatoryArt122SingleReturnFilingArt169_2
  | .art182_1_3DependantCassOptionD212 payer d212 disclosed filingDay =>
      if filingDay.any (fun d => decide (d < art182_1FirstCoveredDay)) then
        .blocked (.beforeCoverage art182_1FirstCoveredDay)
      else if payer == some false then
        .value ⟨.payerNotEligibleWithoutCassIncomeArt182_1_1, .notApplicable⟩
      else if d212 == some false || disclosed == some false then
        .value ⟨.invalidDependantOptionMissingD212OrDisclosureArt182_1_3, .notApplicable⟩
      else if filingDay.any (fun d => decide (d < art182_1InForceFrom)) then
        .value ⟨.optionNotInForceBeforeAugust2025, .notApplicable⟩
      else
        match payer, d212, disclosed, filingDay with
        | some true, some true, some true, some d =>
            Core.Verdict.bind (nextWorkingDayVerdict (ymd ((civilFromDays d).1 + 1) 5 25)) fun due =>
              .value ⟨.validDependantCassOptionFiledViaD212Art182_1_3, .dueOnDay due⟩
        | _, _, _, _ => .value ⟨.needsEvidence, .undeterminedNeedsFacts⟩

/-!
## 4. Articles 216(1), 217 & 218 — Cross-Border EU/EEA/CH Social Security Coverage, 30-Day Registration & Foreign Base
Covers `Art. 216(1)`, `Art. 217`, `Art. 218` + `CPF Art. 75`. (Preserves protected `216(2)-(4)`.)
-/

inductive Art216ActivityCombination where
  | salariesInRoAndEuEeaChArt216_2
  | independentInRoAndEuEeaChArt216_3
  | roSalaryAndForeignIndependentArt216_4
  | roIndependentAndForeignSalaryArt216_1
  | outsideEuEeaChTerritory
  | unknown
  deriving Repr, DecidableEq

structure Art216To218Facts where
  activityCombination : Art216ActivityCombination
  competentAuthorityEstablishesRoLegislation : Option Bool
  categoryEntryDate : Option Day
  foreignIncomeForBaseBani : Option Nat
  deriving Repr, DecidableEq

inductive Art216To218CoverageOutcome where
  | roCasCassCamOnForeignSalaryArts139_157_220_4
  | roCasCassOnForeignIndependentArts148_170
  | noRoContributionsForeignLegislationOrOutsideScope
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art217RegistrationRequirement where
  | mustRegisterWithin30DaysAsSscPayerArt217
  | notRequiredUnderArt217
  | needsEvidence
  deriving Repr, DecidableEq

structure Art216To218Result where
  coverageAndBaseRule : Art216To218CoverageOutcome
  registrationRequirementArt217 : Art217RegistrationRequirement
  registrationDeadline30DaysArt217 : TitleVDeadline
  foreignIncomeSubjectToArt218BaseRulesBani : Option Nat
  deriving Repr, DecidableEq

/-- `Art. 216(1), 217, 218` & `CPF Art. 75`: Romanian contributions on income from another EU/EEA state or Switzerland when the
    competent authorities establish that Romanian legislation applies. Art. 216(3)-(4) payers must register within 30 free
    days from entering the category (`CPC Art. 181(1) pct. 2`: neither the first nor the last day counts). Art. 218 only
    names the articles that set the base, so the foreign income is reported as the amount those rules apply to. -/
def evalArt216To218CrossBorderSscRegistrationAndBase (f : Art216To218Facts) :
    Verdict Art216To218Result :=
  match f.activityCombination, f.competentAuthorityEstablishesRoLegislation with
  | .outsideEuEeaChTerritory, _ | _, some false =>
      .value ⟨.noRoContributionsForeignLegislationOrOutsideScope, .notRequiredUnderArt217, .notApplicable, none⟩
  | .unknown, _ | _, none =>
      .value ⟨.needsEvidence, .needsEvidence, .undeterminedNeedsFacts, none⟩
  | .salariesInRoAndEuEeaChArt216_2, some true | .roIndependentAndForeignSalaryArt216_1, some true =>
      .value ⟨.roCasCassCamOnForeignSalaryArts139_157_220_4, .notRequiredUnderArt217, .notApplicable,
              f.foreignIncomeForBaseBani⟩
  | .independentInRoAndEuEeaChArt216_3, some true | .roSalaryAndForeignIndependentArt216_4, some true =>
      let registration (deadline : TitleVDeadline) : Verdict Art216To218Result :=
        .value ⟨.roCasCassOnForeignIndependentArts148_170, .mustRegisterWithin30DaysAsSscPayerArt217, deadline,
                f.foreignIncomeForBaseBani⟩
      match f.categoryEntryDate with
      | none => registration .undeterminedNeedsFacts
      | some entry => Core.Verdict.bind (freeDaysDeadline entry 30) fun due => registration (.dueOnDay due)

/-!
## 5. Articles 220^1 & 220^2 — CAM Taxpayers, Non-Coordinated Foreign Employers & Art. 60 Non-Exemption
Covers `Art. 220^1(a)-(b)`, `Art. 220^2(1)-(2)` + `HG 1/2016 Titlul V pct. 30`.
-/

inductive Art220_1TaxpayerRelationship where
  | roOrCoordinatedForeignEmployerWithRoDomiciledWorkerArt220_1_a
  | roDomiciledEmployeeOfNonCoordinatedForeignEmployerArt220_1_b
  | workerOutsideRoResidenceAndRoSocialSecurity
  | foreignSocialSecurityAppliesUnderEuOrBilateralAgreement
  | unknown
  deriving Repr, DecidableEq

structure Art220_1And220_2Facts where
  relationship : Art220_1TaxpayerRelationship
  incomeIsArt76_1To3SalaryOrAssimilated : Option Bool
  incomeEarnedInRomaniaArt220_1_b : Option Bool
  workerHasArt60IncomeTaxExemption : Option Bool
  deriving Repr, DecidableEq

inductive Art220_1And220_2Outcome where
  | employerIsCamTaxpayerArt220_1_a
  | employeeSelfIsCamTaxpayerArt220_1_b
  | notLiableForCamOutsideArt220_1OrNotSalary
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art60ExemptionEffectOnCam where
  | camStillDueDespiteArt60ExemptionArt220_2_2
  | noArt60Exemption
  | camDueWhetherOrNotArt60Applies
  | notApplicable
  deriving Repr, DecidableEq

structure Art220_1And220_2Result where
  camTaxpayerOutcome : Art220_1And220_2Outcome
  art60ExemptionEffect : Art60ExemptionEffectOnCam
  deriving Repr, DecidableEq

/-- `Art. 220^1, 220^2(1)-(2)` & `HG Titlul V pct. 30`: who owes CAM on Art. 76(1)-(3) income. Under Art. 220^1(a) it is the
    employer, including a foreign employer whose staff are under Romanian social security. Under Art. 220^1(b) it is the
    person living in Romania who earns the income in Romania from an employer in a state without coordination. An Art. 60
    income tax exemption never removes the CAM (`Art. 220^2(2)`). -/
def evalArt220_1And220_2CamTaxpayerAndScope (f : Art220_1And220_2Facts) :
    Verdict Art220_1And220_2Result :=
  let due (taxpayer : Art220_1And220_2Outcome) : Verdict Art220_1And220_2Result :=
    .value ⟨taxpayer, match f.workerHasArt60IncomeTaxExemption with
      | some true => .camStillDueDespiteArt60ExemptionArt220_2_2
      | some false => .noArt60Exemption
      | none => .camDueWhetherOrNotArt60Applies⟩
  let notLiable : Verdict Art220_1And220_2Result := .value ⟨.notLiableForCamOutsideArt220_1OrNotSalary, .notApplicable⟩
  let ask : Verdict Art220_1And220_2Result := .value ⟨.needsEvidence, .notApplicable⟩
  match f.relationship, f.incomeIsArt76_1To3SalaryOrAssimilated, f.incomeEarnedInRomaniaArt220_1_b with
  | .unknown, _, _ => ask
  | .workerOutsideRoResidenceAndRoSocialSecurity, _, _
  | .foreignSocialSecurityAppliesUnderEuOrBilateralAgreement, _, _ => notLiable
  | _, some false, _ => notLiable
  | .roOrCoordinatedForeignEmployerWithRoDomiciledWorkerArt220_1_a, some true, _ =>
      due .employerIsCamTaxpayerArt220_1_a
  | .roDomiciledEmployeeOfNonCoordinatedForeignEmployerArt220_1_b, _, some false => notLiable
  | .roDomiciledEmployeeOfNonCoordinatedForeignEmployerArt220_1_b, some true, some true =>
      due .employeeSelfIsCamTaxpayerArt220_1_b
  | _, _, _ => ask

/-!
## 6. Articles 220^4 & 220^5 — CAM Monthly Base, Travel Ceiling, Art. 142 & Budget-Funded Benefit Exclusions
Covers `Art. 220^4(1)-(2)`, `Art. 220^5` + `HG 1/2016 Titlul V pct. 31`.
-/

inductive Art220_5BenefitFundingSource where
  | employerOrGeneralSalaryFunding
  | stateSocialInsuranceBudgetArt220_5
  | unemploymentInsuranceBudgetArt220_5
  | singleNationalHealthFundFnuassArt220_5
  | unknown
  deriving Repr, DecidableEq

structure Art220_4And220_5Facts where
  fundingSource : Art220_5BenefitFundingSource
  subjectToRoSocialSecurityLegislation : Option Bool
  grossSalaryAndAssimilatedArt220_4_1Bani : Option Nat
  art142ExcludedItemsInclMealHolidayVouchersBani : Option Nat
  travelAllowancePaidBani : Option Nat
  travelLegalDailyRateBani : Option Nat
  travelBaseMonthlySalaryBani : Option Nat
  travelDaysInMonth : Option Nat
  workingDaysInMonth : Option Nat
  isForeignEmployerDelegatedInRo : Option Bool
  deriving Repr, DecidableEq

inductive Art220_4And220_5Status where
  | taxableMonthlyCamBaseComputedArt220_4
  | excludedFromCamUnderArt220_5BudgetFundedBenefit
  | exemptOutsideRoSocialSecurityCoordination
  | needsEvidence
  | invalidInput
  deriving Repr, DecidableEq

structure Art220_4And220_5Result where
  camBaseStatus : Art220_4And220_5Status
  taxableTravelExcessBani : Option Rat
  monthlyCamBaseBani : Option Rat
  camDue2_25PctBani : Option Rat
  deriving Repr, DecidableEq

/-- `Art. 220^4(1)-(2), 220^5` & `HG Titlul V pct. 31`: monthly CAM base and 2.25% CAM. Gross pay is entered without travel
    allowances, which are added only above their ceiling. The Art. 142 items must be part of the gross pay and leave the
    base, meal and holiday vouchers included. Benefits paid from the social insurance, unemployment or health fund budgets
    owe no CAM, and an employer-paid travel allowance contradicts such a source. Amounts are exact, before whole-leu
    rounding in the D112 return. -/
def evalArt220_4And220_5CamBaseAndBudgetExclusions (f : Art220_4And220_5Facts) :
    Verdict Art220_4And220_5Result :=
  match f.subjectToRoSocialSecurityLegislation, f.fundingSource with
  | some false, _ => .value ⟨.exemptOutsideRoSocialSecurityCoordination, none, none, none⟩
  | _, .stateSocialInsuranceBudgetArt220_5
  | _, .unemploymentInsuranceBudgetArt220_5
  | _, .singleNationalHealthFundFnuassArt220_5 =>
      if f.travelAllowancePaidBani.any (fun paid => decide (0 < paid)) then
        .value ⟨.invalidInput, none, none, none⟩
      else .value ⟨.excludedFromCamUnderArt220_5BudgetFundedBenefit, none, some 0, some 0⟩
  | some true, .employerOrGeneralSalaryFunding =>
      match f.grossSalaryAndAssimilatedArt220_4_1Bani, f.art142ExcludedItemsInclMealHolidayVouchersBani,
          travelAllowanceExcess f.travelAllowancePaidBani f.travelLegalDailyRateBani f.travelBaseMonthlySalaryBani
            f.travelDaysInMonth f.workingDaysInMonth f.isForeignEmployerDelegatedInRo with
      | _, _, .contradictory => .value ⟨.invalidInput, none, none, none⟩
      | some gross, some excluded, travel =>
          if gross < excluded then .value ⟨.invalidInput, none, none, none⟩
          else
            match travel with
            | .taxable excess =>
                let base : Rat := ((gross - excluded : Nat) : Rat) + excess
                .value ⟨.taxableMonthlyCamBaseComputedArt220_4, some excess, some base, some (base * 225 / 10000)⟩
            | _ => .value ⟨.needsEvidence, none, none, none⟩
      | _, _, _ => .value ⟨.needsEvidence, none, none, none⟩
  | _, _ => .value ⟨.needsEvidence, none, none, none⟩

/-!
## 7. Kernel-checked properties and regressions
-/

/-- `Art. 157(1)`: no Romanian salary CASS when another state's social security legislation applies. -/
theorem art157_foreign_social_security_exempt
    (g v e tp tr tb td wd : Option Nat) (fe : Option Bool) :
    evalArt157SalaryCassBaseAndTravelCeiling ⟨some false, g, v, e, tp, tr, tb, td, wd, fe⟩ =
      .value ⟨.exemptOutsideRoSocialSecurityCoordination, none, none, none⟩ := by
  rfl

/-- `Art. 157^1` & `Art. 168(1^2)`: the minimum wage is the base only for a suspension month without salary income. -/
theorem art157_1_suspended_official_base_is_minimum_wage (w : Nat) (wOpt : Option Nat) :
    evalArt157_1To157_9SpecialCassBases ⟨.art157_1SuspendedFromOffice (some false) (some w)⟩ =
      .value ⟨.monthlyCassBaseDetermined, some w, some ((w : Rat) * 10 / 100)⟩ ∧
    evalArt157_1To157_9SpecialCassBases ⟨.art157_1SuspendedFromOffice (some true) wOpt⟩ =
      .value ⟨.notDueSalaryEarnedInMonthArt168_1_2, none, none⟩ := by
  exact ⟨rfl, rfl⟩

/-- `Art. 169^1`: foreign management pay under Romanian social security always needs a Single Return. -/
theorem art169_1_foreign_board_d212_mandatory :
    evalArt169_1To182_1CassDeclarationsAndDependantOption
      ⟨.art169_1ForeignBoardRemunerationD212 (some true) (some true)⟩ =
      .value ⟨.mandatoryArt122SingleReturnFilingArt169_1, .notApplicable⟩ := by
  rfl

/-- `Art. 182^1(1),(3)`: an option from an ineligible payer, or not filed through D212, never has an instalment date,
    for every filing day inside coverage. -/
theorem art182_1_failed_option_has_no_instalment (d212 disclosed payer : Option Bool) (day : Option Day)
    (hday : day.any (fun d => decide (d < art182_1FirstCoveredDay)) = false) :
    evalArt169_1To182_1CassDeclarationsAndDependantOption
      ⟨.art182_1_3DependantCassOptionD212 (some false) d212 disclosed day⟩ =
      .value ⟨.payerNotEligibleWithoutCassIncomeArt182_1_1, .notApplicable⟩ ∧
    (payer ≠ some false →
      evalArt169_1To182_1CassDeclarationsAndDependantOption
        ⟨.art182_1_3DependantCassOptionD212 payer (some false) disclosed day⟩ =
        .value ⟨.invalidDependantOptionMissingD212OrDisclosureArt182_1_3, .notApplicable⟩) := by
  refine ⟨by simp [evalArt169_1To182_1CassDeclarationsAndDependantOption, hday], fun h => ?_⟩
  rcases payer with _ | _ | _
  · simp [evalArt169_1To182_1CassDeclarationsAndDependantOption, hday]
  · exact absurd rfl h
  · simp [evalArt169_1To182_1CassDeclarationsAndDependantOption, hday]

/-- `Art. 217`: the registration term for Art. 216(3)-(4) is 30 free days from entering the category, for every date. -/
theorem art217_registration_term_is_thirty_free_days (entry : Day) (income : Option Nat) :
    evalArt216To218CrossBorderSscRegistrationAndBase
      ⟨.independentInRoAndEuEeaChArt216_3, some true, some entry, income⟩ =
      Core.Verdict.bind (nextWorkingDayVerdict (entry + 31)) fun due =>
        .value ⟨.roCasCassOnForeignIndependentArts148_170, .mustRegisterWithin30DaysAsSscPayerArt217, .dueOnDay due,
                income⟩ := by
  rfl

/-- `Art. 217`: where registration is not required, no entry date can block the answer. -/
theorem art217_entry_date_irrelevant_when_not_required (entry : Option Day) (income : Option Nat) (ro : Option Bool) :
    evalArt216To218CrossBorderSscRegistrationAndBase ⟨.outsideEuEeaChTerritory, ro, entry, income⟩ =
      .value ⟨.noRoContributionsForeignLegislationOrOutsideScope, .notRequiredUnderArt217, .notApplicable, none⟩ ∧
    evalArt216To218CrossBorderSscRegistrationAndBase ⟨.salariesInRoAndEuEeaChArt216_2, some true, entry, income⟩ =
      .value ⟨.roCasCassCamOnForeignSalaryArts139_157_220_4, .notRequiredUnderArt217, .notApplicable, income⟩ := by
  exact ⟨rfl, rfl⟩

/-- `Art. 220^2(2)`: the CAM taxpayer is the same with, without or before knowing of an Art. 60 exemption. -/
theorem art220_2_2_art60_exemption_does_not_exempt_cam (art60 ro : Option Bool) :
    (match evalArt220_1And220_2CamTaxpayerAndScope
        ⟨.roOrCoordinatedForeignEmployerWithRoDomiciledWorkerArt220_1_a, some true, ro, art60⟩ with
      | .value r => some r.camTaxpayerOutcome | _ => none) = some .employerIsCamTaxpayerArt220_1_a ∧
    (match evalArt220_1And220_2CamTaxpayerAndScope
        ⟨.roDomiciledEmployeeOfNonCoordinatedForeignEmployerArt220_1_b, some true, some true, art60⟩ with
      | .value r => some r.camTaxpayerOutcome | _ => none) = some .employeeSelfIsCamTaxpayerArt220_1_b := by
  exact ⟨rfl, rfl⟩

/-- `Art. 220^5`: a health-fund benefit without an employer-paid travel allowance owes no CAM. -/
theorem art220_5_budget_funded_benefits_excluded_from_cam
    (fe : Option Bool) (g e tr tb td wd : Option Nat) :
    evalArt220_4And220_5CamBaseAndBudgetExclusions
      ⟨.singleNationalHealthFundFnuassArt220_5, some true, g, e, none, tr, tb, td, wd, fe⟩ =
      .value ⟨.excludedFromCamUnderArt220_5BudgetFundedBenefit, none, some 0, some 0⟩ := by
  rfl

/-- Travel ceiling: rate ceiling, fractional rate ceiling, pay ceiling, foreign employer, nothing paid, then refusals for
    zero travel days, 32 travel days and zero or 24 working days, and requests for missing facts. -/
theorem art157_220_4_travel_excess_regressions :
    [travelAllowanceExcess (some 100000) (some 2300) (some 500000) (some 10) (some 20) (some false),
     travelAllowanceExcess (some 100000) (some 2301) (some 500000) (some 1) (some 20) (some false),
     travelAllowanceExcess (some 100000) (some 40000) (some 100000) (some 1) (some 21) (some false),
     travelAllowanceExcess (some 70000) (some 5000) none (some 10) none (some true),
     travelAllowanceExcess (some 50000) (some 5000) none (some 10) none (some true),
     travelAllowanceExcess (some 0) none none none none none,
     travelAllowanceExcess (some 100000) (some 2300) (some 500000) (some 0) (some 20) (some false),
     travelAllowanceExcess (some 100000) (some 2300) (some 500000) (some 32) (some 20) (some false),
     travelAllowanceExcess (some 100000) (some 2300) (some 500000) (some 10) (some 0) (some false),
     travelAllowanceExcess (some 100000) (some 2300) (some 500000) (some 10) (some 24) (some false),
     travelAllowanceExcess (some 100000) (some 2300) (some 500000) (some 10) none (some false),
     travelAllowanceExcess none (some 2300) (some 500000) (some 10) (some 20) (some false)] =
    [.taxable 42500, .taxable (188495 / 2), .taxable (600000 / 7), .taxable 20000, .taxable 0, .taxable 0,
     .contradictory, .contradictory, .contradictory, .contradictory, .needsEvidence, .needsEvidence] := by
  decide +kernel

private def salaryCass (gross vouchers excluded travel : Option Nat) : Verdict Art157SalaryCassResult :=
  evalArt157SalaryCassBaseAndTravelCeiling
    ⟨some true, gross, vouchers, excluded, travel, some 2300, some 500000, some 10, some 20, some false⟩

/-- `Art. 157(1)-(2)`: vouchers stay in the base, every amount must be stated, and exclusions above gross pay are refused. -/
theorem art157_salary_cass_regressions :
    [salaryCass (some 500000) (some 40000) (some 0) (some 100000), salaryCass (some 500001) (some 0) (some 10000) (some 0),
     salaryCass (some 500000) none (some 0) (some 0), salaryCass (some 500000) (some 0) none (some 0),
     salaryCass (some 500000) (some 0) (some 0) none, salaryCass (some 100000) (some 40000) (some 250000) (some 0)] =
    [.value ⟨.taxableMonthlyCassBaseComputedArt157, some 42500, some 582500, some 58250⟩,
     .value ⟨.taxableMonthlyCassBaseComputedArt157, some 0, some 490001, some (490001 / 10)⟩,
     .value ⟨.needsEvidence, none, none, none⟩, .value ⟨.needsEvidence, none, none, none⟩,
     .value ⟨.needsEvidence, none, none, none⟩, .value ⟨.invalidInput, none, none, none⟩] := by
  decide +kernel

private def specialCass (track : Art157SpecialCassTrack) : Verdict Art157SpecialCassResult :=
  evalArt157_1To157_9SpecialCassBases ⟨track⟩

/-- `Arts. 157^1, 157^4, 157^5`: special bases, including medical-leave codes inside and outside Art. 155(1)(i). -/
theorem art157s_special_base_regressions :
    [specialCass (.art157_1SuspendedFromOffice none (some 405000)),
     specialCass (.art157_4UnemploymentSocialProtectionOrHealthAllowance (some .unemploymentBenefitArt155_1_j) none (some 150005)),
     specialCass (.art157_4UnemploymentSocialProtectionOrHealthAllowance (some .healthIndemnityArt155_1_i) (some 1) (some 300000)),
     specialCass (.art157_4UnemploymentSocialProtectionOrHealthAllowance (some .healthIndemnityArt155_1_i) (some 7) (some 300000)),
     specialCass (.art157_4UnemploymentSocialProtectionOrHealthAllowance (some .healthIndemnityArt155_1_i) (some 10) (some 300000)),
     specialCass (.art157_4UnemploymentSocialProtectionOrHealthAllowance (some .healthIndemnityArt155_1_i) (some 8) (some 300000)),
     specialCass (.art157_4UnemploymentSocialProtectionOrHealthAllowance (some .healthIndemnityArt155_1_i) none (some 300000)),
     specialCass (.art157_4UnemploymentSocialProtectionOrHealthAllowance (some .otherSocialProtectionRight) none (some 300000)),
     specialCass (.art157_4UnemploymentSocialProtectionOrHealthAllowance none none (some 300000)),
     specialCass (.art157_5PermanentMissionAbroadStaff (some 600000) (some 150000))] =
    [.value ⟨.needsEvidence, none, none⟩,
     .value ⟨.monthlyCassBaseDetermined, some 150005, some (30001 / 2)⟩,
     .value ⟨.monthlyCassBaseDetermined, some 300000, some 30000⟩,
     .value ⟨.monthlyCassBaseDetermined, some 300000, some 30000⟩,
     .value ⟨.monthlyCassBaseDetermined, some 300000, some 30000⟩,
     .value ⟨.notDueMedicalLeaveCodeOutsideArt155_1_i, none, none⟩,
     .value ⟨.needsEvidence, none, none⟩,
     .value ⟨.baseSetButChargeNotListedInArt155_1, some 300000, none⟩,
     .value ⟨.needsEvidence, none, none⟩,
     .value ⟨.monthlyCassBaseDetermined, some 750000, some 75000⟩] := by
  decide +kernel

private def dependantOption (payer : Option Bool) (filed : Option Day) : Verdict Art169And182_1Result :=
  evalArt169_1To182_1CassDeclarationsAndDependantOption
    ⟨.art182_1_3DependantCassOptionD212 payer (some true) (some true) filed⟩

/-- `Art. 182^1`: an option filed on 31 December 2024 is before coverage; the option exists from 1 August 2025;
    25 May 2031 is a Sunday, so that instalment moves to Monday. -/
theorem art182_1_dependant_option_regressions :
    [dependantOption (some true) (some (ymd 2024 12 31)), dependantOption (some true) (some (ymd 2025 1 1)),
     dependantOption (some true) (some (ymd 2025 7 31)), dependantOption (some true) (some (ymd 2025 8 1)),
     dependantOption (some true) (some (ymd 2026 12 31)), dependantOption (some true) (some (ymd 2030 3 1)),
     dependantOption (some true) none, dependantOption none (some (ymd 2026 3 1))] =
    [.blocked (.beforeCoverage (ymd 2025 1 1)), .value ⟨.optionNotInForceBeforeAugust2025, .notApplicable⟩,
     .value ⟨.optionNotInForceBeforeAugust2025, .notApplicable⟩,
     .value ⟨.validDependantCassOptionFiledViaD212Art182_1_3, .dueOnDay (ymd 2026 5 25)⟩,
     .value ⟨.validDependantCassOptionFiledViaD212Art182_1_3, .dueOnDay (ymd 2027 5 25)⟩,
     .value ⟨.validDependantCassOptionFiledViaD212Art182_1_3, .dueOnDay (ymd 2031 5 26)⟩,
     .value ⟨.needsEvidence, .undeterminedNeedsFacts⟩, .value ⟨.needsEvidence, .undeterminedNeedsFacts⟩] := by
  decide +kernel

private def registration (entry : Option Day) : Verdict Art216To218Result :=
  evalArt216To218CrossBorderSscRegistrationAndBase
    ⟨.roSalaryAndForeignIndependentArt216_4, some true, entry, some 1200000⟩

/-- `Art. 217`: entry on 2 June 2026 gives Friday 3 July; a term ending on Saturday 4 July moves to Monday 6 July. -/
theorem art217_registration_regressions :
    [registration (some (ymd 2026 6 2)), registration (some (ymd 2026 6 3)), registration none] =
    [.value ⟨.roCasCassOnForeignIndependentArts148_170, .mustRegisterWithin30DaysAsSscPayerArt217,
             .dueOnDay (ymd 2026 7 3), some 1200000⟩,
     .value ⟨.roCasCassOnForeignIndependentArts148_170, .mustRegisterWithin30DaysAsSscPayerArt217,
             .dueOnDay (ymd 2026 7 6), some 1200000⟩,
     .value ⟨.roCasCassOnForeignIndependentArts148_170, .mustRegisterWithin30DaysAsSscPayerArt217,
             .undeterminedNeedsFacts, some 1200000⟩] := by
  decide +kernel

private def camTaxpayer (relationship : Art220_1TaxpayerRelationship) (inRomania art60 : Option Bool) :
    Verdict Art220_1And220_2Result :=
  evalArt220_1And220_2CamTaxpayerAndScope ⟨relationship, some true, inRomania, art60⟩

/-- `Arts. 220^1-220^2`: effect of an Art. 60 exemption, and income under (b) earned inside or outside Romania. -/
theorem art220_1_taxpayer_regressions :
    [camTaxpayer .roOrCoordinatedForeignEmployerWithRoDomiciledWorkerArt220_1_a none (some true),
     camTaxpayer .roOrCoordinatedForeignEmployerWithRoDomiciledWorkerArt220_1_a none (some false),
     camTaxpayer .roOrCoordinatedForeignEmployerWithRoDomiciledWorkerArt220_1_a none none,
     camTaxpayer .roDomiciledEmployeeOfNonCoordinatedForeignEmployerArt220_1_b (some true) (some false),
     camTaxpayer .roDomiciledEmployeeOfNonCoordinatedForeignEmployerArt220_1_b (some false) none,
     camTaxpayer .roDomiciledEmployeeOfNonCoordinatedForeignEmployerArt220_1_b none none] =
    [.value ⟨.employerIsCamTaxpayerArt220_1_a, .camStillDueDespiteArt60ExemptionArt220_2_2⟩,
     .value ⟨.employerIsCamTaxpayerArt220_1_a, .noArt60Exemption⟩,
     .value ⟨.employerIsCamTaxpayerArt220_1_a, .camDueWhetherOrNotArt60Applies⟩,
     .value ⟨.employeeSelfIsCamTaxpayerArt220_1_b, .noArt60Exemption⟩,
     .value ⟨.notLiableForCamOutsideArt220_1OrNotSalary, .notApplicable⟩,
     .value ⟨.needsEvidence, .notApplicable⟩] := by
  decide +kernel

private def monthlyCam (source : Art220_5BenefitFundingSource) (ro : Option Bool) (gross excluded travel : Option Nat) :
    Verdict Art220_4And220_5Result :=
  evalArt220_4And220_5CamBaseAndBudgetExclusions
    ⟨source, ro, gross, excluded, travel, some 2300, some 500000, some 10, some 20, some false⟩

/-- `Arts. 220^3-220^5`: exact 2.25%, required amounts, and contradictory exclusions or funding sources. -/
theorem art220_4_220_5_cam_regressions :
    [monthlyCam .employerOrGeneralSalaryFunding (some true) (some 1000000) (some 40000) (some 0),
     monthlyCam .employerOrGeneralSalaryFunding (some true) (some 100300) (some 0) (some 0),
     monthlyCam .employerOrGeneralSalaryFunding (some true) (some 500000) (some 0) (some 100000),
     monthlyCam .employerOrGeneralSalaryFunding (some true) (some 500000) none (some 0),
     monthlyCam .employerOrGeneralSalaryFunding (some true) (some 500000) (some 0) none,
     monthlyCam .employerOrGeneralSalaryFunding (some true) (some 500000) (some 500001) (some 0),
     monthlyCam .employerOrGeneralSalaryFunding none (some 500000) (some 0) (some 0),
     monthlyCam .unemploymentInsuranceBudgetArt220_5 (some false) none none none,
     monthlyCam .stateSocialInsuranceBudgetArt220_5 none none none (some 1),
     monthlyCam .stateSocialInsuranceBudgetArt220_5 none none none none] =
    [.value ⟨.taxableMonthlyCamBaseComputedArt220_4, some 0, some 960000, some 21600⟩,
     .value ⟨.taxableMonthlyCamBaseComputedArt220_4, some 0, some 100300, some (9027 / 4)⟩,
     .value ⟨.taxableMonthlyCamBaseComputedArt220_4, some 42500, some 542500, some (48825 / 4)⟩,
     .value ⟨.needsEvidence, none, none, none⟩, .value ⟨.needsEvidence, none, none, none⟩,
     .value ⟨.invalidInput, none, none, none⟩, .value ⟨.needsEvidence, none, none, none⟩,
     .value ⟨.exemptOutsideRoSocialSecurityCoordination, none, none, none⟩,
     .value ⟨.invalidInput, none, none, none⟩,
     .value ⟨.excludedFromCamUnderArt220_5BudgetFundedBenefit, none, some 0, some 0⟩] := by
  decide +kernel

end RoFiscal.L2.Art157_220s5_CassCam_Gold
