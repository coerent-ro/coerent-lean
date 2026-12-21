-- ABOUTME: Checks payroll, contribution, VAT, excise and local-tax witnesses for the December 2026 findings.
-- ABOUTME: Separates the effects computed by the evaluators from the reviewed references in the pinned legal text.

import RoFiscal.Resolve.Census13
import RoFiscal.Findings.StructuralFindings
import RoFiscal.Articles.Art68
import RoFiscal.Calculations.Payslip
import RoFiscal.Articles.Art153_183_Cass
import RoFiscal.Articles.Art268
import RoFiscal.Articles.Art280_291
import RoFiscal.Articles.Art300
import RoFiscal.Articles.Art310_310s2_SmallEnterprise
import RoFiscal.Articles.Art315s1
import RoFiscal.Articles.Art316_317
import RoFiscal.Articles.Art318_325_VatAdmin
import RoFiscal.Articles.Art322_326
import RoFiscal.Articles.VatResidual
import RoFiscal.Articles.Art416_416s6
import RoFiscal.Articles.TitleIX_Exemptions
import RoFiscal.Articles.TitleIX_X
import RoFiscal.Articles.Art461_462
import RoFiscal.Articles.Art466_471
import RoFiscal.Articles.Art467

namespace RoFiscal.Findings.NewFindings

open RoFiscal.Core RoFiscal.Procedure.CpfBridge
open RoFiscal.Generated.CF

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-! Salary and self-employment. Evaluators take bani. -/

open RoFiscal.Calculations.Payslip
open RoFiscal.Articles.Art153_183_Cass (cassRate pfaBaseForYear)

private def decemberNetBani (age dependants grossLei : Nat) : Option Int :=
  match evalMonthlyPayroll {
    incomeMonthDay := ymd 2026 12 15, sector := .general, employment := .fullTimeEmploymentContract,
    workingConditions := .normal, isBaseFunction := true, contractBaseSalaryBani := 100 * grossLei,
    baseSalaryNotReduced := some true, workingTime := { totalWorkingDays := 20, activeWorkingDays := 20 },
    receivesMealVouchers := false, receivesHolidayVouchers := false,
    personal := { residentEligibleArt59 := some true, permanentMissionAbroad := false,
                  employeeAgeYears := age, verifiedExtraDependantsCount := dependants },
    pitExemption := .none, exemptFromCasArt141 := false } with
  | .value r => some r.employeeNetCashBani
  | _ => none

theorem art77_deduction_cliffs :
    decemberNetBani 35 4 6325 = some 380800 ∧ decemberNetBani 35 4 6326 = some 370000 ∧
    decemberNetBani 25 0 6325 = some 376500 ∧ decemberNetBani 25 0 6326 = some 370000 ∧
    decemberNetBani 25 4 6325 = some 387300 ∧ decemberNetBani 25 4 6326 = some 370000 ∧
    -- Exact changes in lei without intermediate rounding, youth alone and with dependants.
    (65/100 : Rat) - (4325 * 15/100 + 65/100) / 10 = -6429/100 ∧
    (65/100 : Rat) - (4325 * 40/100 + 65/100) / 10 = -172415/1000 := by
  decide +kernel

theorem art174_first_leu :
    cassRate.exactLei (pfaBaseForYear 2026 405000 0 false) = 0 ∧
    pfaBaseForYear 2026 405000 100 false = 2430000 ∧
    cassRate.exactLei (pfaBaseForYear 2026 405000 100 false) = 2430 ∧
    1 - cassRate.exactLei (pfaBaseForYear 2026 405000 100 false) = -2429 ∧
    pfaBaseForYear 2026 405000 100 true = 100 := by
  decide +kernel

/-! VAT. Paragraph digests pin the text behind the reviewed letter and point lists.
    The corpus does not infer a letter's subject or legal priority from its digest. -/

open RoFiscal.Articles.Art268 RoFiscal.Articles.Art280_291 RoFiscal.Articles.Art300 RoFiscal.Articles.Art310_310s2_SmallEnterprise RoFiscal.Articles.Art315s1
open RoFiscal.Articles.Art316_317 RoFiscal.Articles.Art318_325_VatAdmin RoFiscal.Articles.Art322_326 RoFiscal.Articles.VatResidual

/-- Distinct cross-reference targets per paragraph. A repealed letter still occupies its slot. -/
private def missingLetters (cited present : String) : List Char :=
  cited.toList.eraseDups.filter (fun c => !present.toList.contains c)

private def art291Food (added : Bool) :=
  isReduced11Art291 2026 12 16
    (.foodOrLiveAnimalsArt291_2b true false false added 10000 false false (some false) none)

private def art291Points : List (Char × List Nat) :=
  [('b', [1, 2, 3, 4]), ('e', []), ('m', [])]

theorem art266_added_sugar :
    RoFiscal.Corpus.citeFresh T08.tree ⟨26600, 100, 0x18b51ef27b369516f3bca3422d031e142a836013de2cd4d38ddb54c193b677c7⟩ = true ∧
    RoFiscal.Corpus.citeFresh T08.tree ⟨29100, 200, 0xf384848802492ad866e77e68397b3165be9c07d4c6988f3eacd34a7cfdff69fe⟩ = true ∧
    art291Points.lookup 'e' = some [] ∧ art291Points.lookup 'b' = some [1, 2, 3, 4] ∧
    art291Food false = .value true ∧ art291Food true = .value false := by
  decide +kernel

theorem art291_housing_targets :
    RoFiscal.Corpus.citeFresh T08.tree ⟨26600, 100, 0x18b51ef27b369516f3bca3422d031e142a836013de2cd4d38ddb54c193b677c7⟩ = true ∧
    RoFiscal.Corpus.citeFresh T08.tree ⟨29100, 308, 0xb5e2dee06a3b3ec142b7ff0674fdd072aaf2b8049987c7d93355281b876bae90⟩ = true ∧
    RoFiscal.Corpus.citeFresh T08.tree ⟨29100, 200, 0xf384848802492ad866e77e68397b3165be9c07d4c6988f3eacd34a7cfdff69fe⟩ = true ∧
    art291Points.lookup 'm' = some [] ∧
    All.allParserExcludedRefs.filter (fun r => r.2.2.2.2.2 == 6) =
      [(1680, 29100, 308, 29100, 200, 6), (1681, 29100, 308, 29100, 200, 6),
       (1682, 29100, 308, 29100, 200, 6), (1683, 29100, 308, 29100, 200, 6)] := by
  decide +kernel

theorem art268_prior_year_breach :
    (33999 ≤ 34000 ∨ 34001 ≤ 34000) ∧ ¬ (33999 ≤ 34000 ∧ 34001 ≤ 34000) ∧
    (evalArt268IcaThresholdTurnover
      ⟨true, [⟨.ordinaryGoodsArt268_5, 3400100⟩], [⟨.ordinaryGoodsArt268_5, 3399900⟩]⟩).exceptionThresholdMetBothYears = some false ∧
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        priorYearIcaBani := some 3400100, currentYearIcaBani := some 3399900,
        optedForGeneralIcaRegimeArt315_1_10 := some false } with
    | .value r => r.readingLiteralDisjunctiveArt315_1_9Taxable == some false &&
                   r.readingDirectiveAndHg87_1Taxable == some true && r.icaTaxableInRomania.isNone
    | _ => false) = true := by
  decide +kernel

theorem art282_cash_vat_exit :
    2000000 ≤ 2250000 ∧ 2250000 < 3000000 ∧
    cashCeilingArt282_3Bani (ymd 2027 1 1) = some 550000000 ∧
    (match evalArt282CashAccountingLifecycleAndAdjustments
      (.eligibilityAndExitArt282_3_to_5 2026 9 10 .alreadyApplyingCashAccounting
        true true false 100000000 300000000 .monthly none none none none none) with
    | .value r => r.decision == .activeContinuing && r.applicableCeilingBani == some 500000000
    | _ => false) = true := by
  decide +kernel

theorem art300_special_pro_rata :
    let triggers : List (Nat × Char) := [(16, 'a'), (17, 'b'), (16, 'b'), (17, 'b')]
    RoFiscal.Corpus.citeFresh T08.tree ⟨30000, 1800, 0x0f969d82c918666ee567a43cf244a5a6dc60d99c7464652eb45fcf72aea19ea7⟩ = true ∧
    [(16, 'a'), (16, 'b'), (17, 'a'), (17, 'b')].map triggers.count = [1, 1, 0, 2] ∧
    (evalArt300SpecialProRata { basis := .ministryImposedSingleArt300_17a }).outcome =
      .statutoryDefectOmittedArt300_17a ∧
    evalArt300SpecialProRata {
      basis := .ministryImposedSectoralArt300_17b,
      decisionDeductibleTurnoverBani := some 2000, decisionTotalTurnoverBani := some 2500,
      sectorDeductibleTurnoverBani := some 2000, sectorTotalTurnoverBani := some 10000 } =
      ⟨.statutoryDefectCollisionArt300_17b, none, some 80, some 20, false, false⟩ ∧
    (1000 : Rat) * (20/25 - 20/100) = 600 := by
  decide +kernel

theorem art315s1_late_registration :
    RoFiscal.Corpus.citeFresh T08.tree ⟨31501, 1400, 0x25ed68d40d70849acceaa76dc1926c2cd4600cf31397eba2dc288a87fac21609⟩ = true ∧
    RoFiscal.Corpus.citeFresh T08.tree ⟨31000, 600, 0x3655f47270f4786d25d63c60740b9f684aee89f11a2ca3ede7ae41e7bd851df9⟩ = true ∧
    RoFiscal.Corpus.citeFresh T08.tree ⟨31000, 601, 0x197972377d4bf3c8de5fa36b22776e0b384cbe0b5ae577a778232747a55dceee⟩ = true ∧
    missingLetters "ab" "" = ['a', 'b'] ∧
    missingLetters "abc" "ab" = ['c'] ∧
    (match evalArt310LateRegistrationDeregistrationAndReentry
      (.lateRegistrationRegularizationArt310_6s1_to_6s3 true false (ymd 2026 6 10) 100000 120000 none) with
    | .value r => r.negativeVatRegularizationBani == some 20000 && r.vatPayableRegularizationBani == some 0
    | _ => false) = true := by
  decide +kernel

theorem art316_election_at_ceiling :
    RoFiscal.Corpus.citeFresh T08.tree ⟨31600, 100, 0x26a5a7ba9c558bda7a299af9b15acd4b1fbc4acfafd405a05d0453edd53b07d8⟩ = true ∧
    395000 ≤ 395000 ∧ ¬ (395000 < 395000 ∨ 395000 > 395000) ∧
    evalArt316RegistrationObligation
      (.domesticSeatRo false false true false 395000 true false (some true) false) =
      .blocked (.disputed 31601) ∧
    evalArt316DomesticRegistration true false false 39500000 true false = .onElection := by
  decide +kernel

theorem hg88_registration_start :
    let request := ymd 2026 6 10
    let hgStart := ymd 2026 (6 + 1) 1
    evalArt316EffectiveRegDay (.excess request) = request ∧
    evalArt316EffectiveRegDay (.choice request) = request ∧
    request < ymd 2026 6 15 ∧ ymd 2026 6 15 < hgStart ∧ hgStart - request = 21 ∧
    evalArt316EffectiveRegDay (.foreignCase request none none) = ymd 2026 6 15 := by
  decide +kernel

theorem hg88_final_return :
    (match evalArt316ChangeAndCessationNotice
      (.cessationOfEconomicActivityArt316_20 (ymd 2026 8 31) true (some (ymd 2026 8 31)) none) with
    | .value r => r.finalD300ReturnDueDay == some (ymd 2026 8 25) && r.finalD300PrecedesDeregistrationDayAnomaly
    | _ => false) = true ∧
    (match evalArt323VatReturnFilingDeadlineContentsAndCorrection
      ⟨some true, some false, some 2026, some 8, some true, some false⟩ with
    | .value r => r.d300FilingDeadline == some (ymd 2026 9 25)
    | _ => false) = true ∧
    effectiveFinalD300DueDateVerdict ⟨2026, 8, 31⟩ = .value (ymd 2026 9 25) ∧
    ymd 2026 8 25 < ymd 2026 8 28 ∧ ymd 2026 8 31 - ymd 2026 8 25 = 6 ∧
    ymd 2026 9 25 - ymd 2026 8 25 = 31 := by
  decide +kernel

theorem hg90_registration_scope :
    evalArt317SpecialRegistrationAndScope ⟨false, false, false, false, false, true, true, false, false⟩
      (.supplyEuB2bServiceArt278_2 true true true false true) =
      .value ⟨.mandatoryBeforeOperation, false, true, false, true⟩ ∧
    evalArt317SpecialRegistrationAndScope ⟨false, false, false, false, true, false, false, false, false⟩
      (.icaOfGoods true 0 34001 false false) =
      .value ⟨.mandatoryBeforeOperation, false, true, false, true⟩ := by
  decide +kernel

theorem art322_quarterly_reversion :
    RoFiscal.Corpus.citeFresh T08.tree ⟨32200, 800, 0x2c80b48e130cca010c7bdbff04ced17833ca10bbe7136d33136af78abfb0ebd1⟩ = true ∧
    Art322VatFrequency.monthly ≠ .quarterly ∧
    (match evalArt322IcaMonthlySwitchAndReversion .quarterly 2025 11 (some true)
      (some ⟨some false, some true, some false⟩) with
    | .value r => r.reversionStatus == .revertsToQuarterlyWithJan25Filing 2027 (ymd 2027 1 25) (ymd 2027 1 25)
    | _ => false) = true := by
  decide +kernel

open RoFiscal.Articles.Art416_416s6

theorem hg122_excise_refund :
    RoFiscal.Corpus.citeFresh T09.tree ⟨41600, 100, 0x9f099843d6d4e619cdb8ec12c7233aa5d6ca7a9d4b46a93b650da11c1dc7a8dd⟩ = true ∧
    missingLetters "d" "" = ['d'] ∧
    evalArt416s1ReceiptReportAndRefund
      ⟨some true, some true, some (ymd 2026 5 28), some (ymd 2026 6 5), none,
       .verifiedCorrectRegisteredAndForwardedArt416_1_2_b, some true⟩ =
      .value ⟨.compliantRegisteredAndForwardedToConsignorArt416_1_2_3,
              .eligibleForOriginMsReimbursementArt416_1_4, some (ymd 2026 6 5), []⟩ := by
  decide +kernel

/-! Local taxes. The contractual fee and the building tax are in lei. -/

open RoFiscal.Articles.TitleIX_Exemptions RoFiscal.Articles.TitleIX_X RoFiscal.Articles.Art461_462 RoFiscal.Articles.Art466_471 RoFiscal.Articles.Art467

theorem art456_greenhouse_overlap :
    let para3Taxable := fun (year : Nat) => if year ≥ 2027 then (1/2 : Rat) else 0
    para3Taxable 2027 ≠ 0 ∧
    evalGreenhouseSilo456_3 2027 .greenhouse ⟨100, 0⟩ = .value 0 ∧
    evalGreenhouseSilo456_3 2028 .greenhouse ⟨100, 0⟩ = .value (para3Taxable 2028) ∧
    evalGreenhouseSilo456_3 2027 .greenhouse ⟨100, 25⟩ = .value (1/4) ∧
    evalGreenhouseSilo456_3 2028 .greenhouse ⟨100, 25⟩ = .value (5/8) := by
  decide +kernel

private def mixedTax (base rate : Rat) (use : MixedUsePF) :=
  evalBuildingTaxMixedPF base use ⟨some (1/1000), some (1/1000)⟩ ⟨some rate, some rate⟩

theorem art459_mixed_use :
    let base : Rat := 100 * 2677
    let business := base / 5
    mixedTax base (1/100) (.declaredNonResBase business) = .value 750 ∧
    roundHalfUpLei ((base - business) / 1000 + (400000 / 5) / 100) = 1014 ∧
    mixedTax base (1/100) .nonresAreaUndeclared = .value 803 ∧
    roundHalfUpLei (base / 1000) = 268 ∧
    mixedTax 1000000 (13/1000) (.declaredNonResBase 500000) = .value 7000 ∧
    mixedTax 1000000 (13/1000) .nonresAreaUndeclared = .value 3000 ∧
    -- At 16.67 m² the exact comparison is strict but the rounded amounts coincide.
    6 * (4462559/100) > base ∧
    mixedTax base (13/1000) (.declaredNonResBase (4462559/100)) = .value 803 ∧
    mixedTax base (13/1000) .nonresAreaUndeclared = .value 803 ∧
    mixedTax base (13/1000) (.declaredNonResBase (base/2)) = .value 1874 := by
  decide +kernel

private def leaseFee (year : Nat) (lastDay : Day) (policy : Art462LongTermPolicy) : Option Int :=
  match evalArt462BuildingFeeContractSchedule year .lease (.municipality 1) (some true) (some false)
      (ymd 2026 1 1) lastDay 1200 none (some policy) {} (some false) none none with
  | .value r => some r.totalPayableLei
  | _ => none

theorem art461_long_lease :
    let finish := ymd 2027 1 31
    leaseFee 2026 (ymd 2026 11 30) .para4s1AnnualTwoInstalments = some 1100 ∧
    leaseFee 2026 finish .para4s1AnnualTwoInstalments = some 0 ∧
    leaseFee 2027 finish .para4s1AnnualTwoInstalments = some 100 ∧
    leaseFee 2026 finish .para5MonthlyBy25th = some 0 ∧
    leaseFee 2027 finish .para5MonthlyBy25th = some 100 ∧
    (match evalArt461BuildingFeeDeclaration (.municipality 1)
      (.newBuildingFeeContract .lease (some true) (some false) (ymd 2026 8 10) (ymd 2028 8 9)
        (some true) (some false) (some false)) none false with
    | .value r => r.effectiveDeadlineDay == some (ymd 2026 9 10) &&
                   r.feeCommencementOrChangeDay == some (ymd 2027 1 1)
    | _ => false) = true ∧
    evalNextWorkingDayVerdict (ymd 2026 9 25) = .value (ymd 2026 9 25) ∧
    ymd 2026 9 25 < ymd 2027 1 1 := by
  decide +kernel

theorem art461_one_month :
    let first := ymd 2026 5 1
    let last := ymd 2026 5 31
    evalArt461BuildingFeeDeclaration (.municipality 1)
      (.newBuildingFeeContract .lease (some true) (some false) first last (some true) (some false) (some false))
      none false = .blocked (.disputed 46111) ∧
    evalArt466LandFeeDeclaration (.municipality 1)
      (.newLandFeeContract .lease (some true) (some false) (some false) first last)
      none false = .blocked (.disputed 46608) ∧
    evalArt462BuildingFeeContractSchedule 2026 .lease (.municipality 1)
      (some true) (some false) first last 1200 none none {} (some false) = .blocked (.disputed 46205) ∧
    evalArt467LandFeeContractSchedule 2026 .lease (.municipality 1)
      (some true) (some false) first last 1200 none none {} (some false) = .blocked (.disputed 46705) := by
  decide +kernel

theorem hg_ix_missing_exemption_letters :
    let buildings := missingLetters "tdmprstvx" "abcdefghijklmnopqr"
    let land := missingLetters "rstuw" "abcdefghijklmnopqrs"
    let council := missingLetters "ilnpqr" "abcdefghijklm"
    let vehicles := missingLetters "go" "abcdef"
    RoFiscal.Corpus.citeFresh T10.tree ⟨45600, 100, 0x2b5201a3ae53bec00feda680293540e226a27a6036ba11f2bd30a0b8be861a45⟩ = true ∧
    RoFiscal.Corpus.citeFresh T10.tree ⟨46400, 100, 0xeefbcade40567f2cbf38c1eacef8fabb9a0747cdbcf51f20aa2a4f77e52cb8a8⟩ = true ∧
    RoFiscal.Corpus.citeFresh T10.tree ⟨46400, 200, 0xb07440b179d25113be380baf98bacb9e37f2953719bbf5a77d127c35e2f10591⟩ = true ∧
    RoFiscal.Corpus.citeFresh T10.tree ⟨46900, 100, 0x014ea364b5eb37780e49bcae2a26a5415989b4ad8c0d31af4f386349a31cfb0f⟩ = true ∧
    buildings = ['t', 's', 'v', 'x'] ∧ land = ['t', 'u', 'w'] ∧
    council = ['n', 'p', 'q', 'r'] ∧ vehicles = ['g', 'o'] ∧
    buildings.length + land.length + council.length + vehicles.length = 13 := by
  decide +kernel

end RoFiscal.Findings.NewFindings

namespace RoFiscal.Articles.Art68

theorem art68_5_n_propagates_from_live_L1 (bnrRefRateBps fxStatutoryCapBps : Nat) :
    evalPfaFxLoanInterestCap RoFiscal.Findings.StructuralFindings.ctxCurrentCal true bnrRefRateBps fxStatutoryCapBps =
      .blocked (.unresolvedRef 1) := by
  unfold evalPfaFxLoanInterestCap
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [RoFiscal.Findings.StructuralFindings.art68_5_n_repealed_ancestor.1]
  rfl

end RoFiscal.Articles.Art68
