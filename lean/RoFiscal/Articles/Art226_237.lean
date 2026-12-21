-- ABOUTME: Implements Fiscal Code Arts. 226, 227, 228, 229, 231, 232, 233, 234, 235, and 237 (Titlul VI non-resident EU/EEA independent & performer net regularization, non-taxable incomes, exemptions, D207 & tax paid certificates, Romanian/foreign transparent associations, and representative office tax & compliance).
-- ABOUTME: Pins all 31 active statutory leaves against RoFiscal.Generated.CF.T07.tree with CPF Art. 75 / Art. 155(2) 2025-2032 holiday guard, pendingEvidence vs notApplicable vs invalidInput outcomes, pure-delegation boundary (Art. 232(3)), and universal kernel-checked Lean proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T07
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art226_237

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict evalPrevWorkingDayVerdict civilFromDays)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T07.tree`)

All 31 active leaves across Fiscal Code Arts. 226 (4), 227 (3), 228 (2), 229 (2), 231 (2),
232 (3), 233 (4), 234 (6), 235 (1), and 237 (4) from the 10 Dec 2026 snapshot pinned and
kernel-verified against `RoFiscal.Generated.CF.T07.tree`.
-/

private def art226_237Cites : List Cite := [
  -- Art. 226 (4 active leaves)
  { art := 22600, para := 100, textSha := 0x438d6e7198309894d3546cfb4f1e658d5fec4c64d3b8c4af965c99c8a563eaf7 }, -- Art. 226(1)
  { art := 22600, para := 200, textSha := 0xf0782322dc99c7bb5d22d410e3b8c626b7d7b0f9d1eed48a054c5318d42eaa2d }, -- Art. 226(2)
  { art := 22600, para := 300, textSha := 0x0bf7e841004d8c28b90b5265f4a1cf77cbb6d2bc44517176a47dfce57b8c7990 }, -- Art. 226(3)
  { art := 22600, para := 400, textSha := 0xe7959ee9158ab303b8b4f4c48037d87fd561087bb1cc063a6b441d086b808e7f }, -- Art. 226(4)
  -- Art. 227 (3 active leaves)
  { art := 22700, para := 100, textSha := 0x9b5a63329a0f9aaf3b1fe4025fa1f03a96182af7795cc89258f748ee9afe98f9 }, -- Art. 227(1)
  { art := 22700, para := 200, textSha := 0x84a09c88f17cd8269ae0007d054a75609b08b79612415c0698d03e21649da1a5 }, -- Art. 227(2)
  { art := 22700, para := 300, textSha := 0x3df8c9b358a858e12bc8ce58cecc1ce5748e8072b486eeae7d2938f6e10a6dc5 }, -- Art. 227(3)
  -- Art. 228 (2 active leaves)
  { art := 22800, para := 100, textSha := 0xf5106b934693d9e801fa86923d1079f58d38438430816580bc3e74ed88423f81 }, -- Art. 228(1)
  { art := 22800, para := 200, textSha := 0x240879f335aa8fab7ee2a2f8836294ea7919f73185d851e6480742d211513337 }, -- Art. 228(2)
  -- Art. 229 (2 active leaves)
  { art := 22900, para := 100, textSha := 0x486ca319b80a77d157a24d3e931afbe75504b31c0a32206be0bc30cfc1caba97 }, -- Art. 229(1)
  { art := 22900, para := 200, textSha := 0x9669386603968c4f5ad5a56da806bc42d372ecb9bf5391837f86ddb17a24dc54 }, -- Art. 229(2)
  -- Art. 231 (2 active leaves; 231(2) repealed)
  { art := 23100, para := 100, textSha := 0x4138b2d2be0119aac39aa4d5a7f201afaa03e0e649c49e699dd21fb3fb7fadd1 }, -- Art. 231(1)
  { art := 23100, para := 101, textSha := 0xddc74340de89a50cf168e36752204651d3f579d2a9f73383f69d5324523591d4 }, -- Art. 231(1^1)
  -- Art. 232 (3 active leaves)
  { art := 23200, para := 100, textSha := 0x0b96d1643eaadd17a887ca68c8729f587726d0d2391cc181800427e4cfb0ed81 }, -- Art. 232(1)
  { art := 23200, para := 200, textSha := 0xb0861e8a6edebdf0b1a5d5dd6d1d6da22a70f5224cbc0cd8a3ff138f76ea55c8 }, -- Art. 232(2)
  { art := 23200, para := 300, textSha := 0x6bcd7f0ed23a65d6e0db72eda716ffac3c66df11f7a23f63f339e2e685aad378 }, -- Art. 232(3)
  -- Art. 233 (4 active leaves)
  { art := 23300, para := 100, textSha := 0xd256ffeb6464589dd3bc07c28cea771c050a71b6fbc73b71ddec7ec0059a2810 }, -- Art. 233(1)
  { art := 23300, para := 200, textSha := 0x95ae140e4737a03d8e90e659270ff9a398ad300e3599bc56cddca1a45b8cce9c }, -- Art. 233(2)
  { art := 23300, para := 300, textSha := 0x6865dc57ebe8fe9d88a5d03c5af1d0a47c3a1e22360162ae26f9ec7fefb465e6 }, -- Art. 233(3)
  { art := 23300, para := 400, textSha := 0xf10756660438b84e03f38e1e8c444323ca73098e3a284872782a2c5d35399f89 }, -- Art. 233(4)
  -- Art. 234 (6 active leaves)
  { art := 23400, para := 100, textSha := 0x8a32993fb8666159db8a001e323cf39c642d99eaf68c6d314f5a1237536b25b7 }, -- Art. 234(1)
  { art := 23400, para := 200, textSha := 0x2df09b5d9802859572b48b8e4852cb5e8dc2539767a7ccfb30930933fa21e68f }, -- Art. 234(2)
  { art := 23400, para := 300, textSha := 0xc84ea811a1cfdf3f6f6823cf3613c38e735c4be38fd6406993076c9298761525 }, -- Art. 234(3)
  { art := 23400, para := 400, textSha := 0xacf861bb520b22a1962518a9460780393476bdab9c0380fb1492735bf64f508e }, -- Art. 234(4)
  { art := 23400, para := 500, textSha := 0x353839747477d52fd303d30c64dd1e8a0ad10b513fb95edd71bfb9da7e53e1c8 }, -- Art. 234(5)
  { art := 23400, para := 600, textSha := 0xae097956881ac56eb142aaaa6ccb598c669a8859cb790176a25c1436f8c96afb }, -- Art. 234(6)
  -- Art. 235 (single-paragraph article)
  { art := 23500, para :=   0, textSha := 0x714a4cc3a92b65807d9fa0720f43ea4f0dede3b6a016235437f1bb79ef326a3f }, -- Art. 235
  -- Art. 237 (4 active leaves)
  { art := 23700, para := 100, textSha := 0x7ef645853d8616d378942c6d601f51c68c76b35784deb80df010f1640851da03 }, -- Art. 237(1)
  { art := 23700, para := 200, textSha := 0x65c9e72cdb84855219a63342a9d25bed75b732db9d6488dc355169035a1fd77b }, -- Art. 237(2)
  { art := 23700, para := 300, textSha := 0x920ab8c3ccae10d0b468fa949f9c1e3e10e048aa03d2fa350499eb4e2faa0a02 }, -- Art. 237(3)
  { art := 23700, para := 400, textSha := 0x7f8e7f18b5c23679af8fcc8f0feeddf5ae9daf7f3761c1879cb8beb2e355aeb3 }  -- Art. 237(4)
]

theorem art226_237_cites_count : art226_237Cites.length = 31 := by
  decide +kernel

theorem art226_237_cites_fresh :
    art226_237Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T07.tree) = true := by
  decide +kernel

/-!
## 2. Shared Outcomes & Date Helpers
-/

inductive Art226BoolStatus where
  | yes
  | no
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

inductive Art226AmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

inductive Art226DateStatus where
  | determined (day : Day)
  | outside2025_2032HolidayTable
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

private def optAnd (a b : Option Bool) : Option Bool :=
  match a, b with
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private def toBoolOutcome : Option Bool → Art226BoolStatus
  | some true => .yes
  | some false => .no
  | none => .pendingEvidence

private def adjustForwardCpf75 (d : Day) : Art226DateStatus :=
  match evalNextWorkingDayVerdict d with
  | .value rolled => .determined rolled
  | .blocked _ => .outside2025_2032HolidayTable
  | .ask _ _ _ => .outside2025_2032HolidayTable

/-- Monthly 25th WHT payment/filing deadline following paymentDay, applying CPF Art. 155(2)
(December 25 advances to December 21 or prior working day) and CPF Art. 75 (other months roll forward). -/
private def monthly25thDeadline (paymentDay : Day) : Art226DateStatus :=
  let (y, m, _) := civilFromDays paymentDay
  let (ny, nm) : Int × Nat := if m == 12 then (y + 1, 1) else (y, m + 1)
  if nm == 12 then
    match evalPrevWorkingDayVerdict (ymd ny 12 21) with
    | .value rolled => .determined rolled
    | .blocked _ => .outside2025_2032HolidayTable
    | .ask _ _ _ => .outside2025_2032HolidayTable
  else
    adjustForwardCpf75 (ymd ny nm 25)

/-!
## 3. Rule 1: Independent Activities & Artists/Sportspersons Net Regularization
(Fiscal Code Arts. 224(4)(c^1),(d), 226(1)-(4), 227(1)-(3); HG 1/2016 Title VI pct. 13 & pct. 14)
-/

inductive Art226_227RegimeKind where
  | independentActivitiesIndividualArt226
  | artistOrSportspersonIndividualArt227_1_3
  | artistOrSportspersonLegalPersonArt227_1_2
  deriving DecidableEq, Repr

inductive Art226_227ResidencyStatus where
  | euMemberStateWithTreaty
  | euMemberStateWithoutTreatyWithEoi
  | euMemberStateWithoutTreatyNoEoi
  | nonEuEeaWithTreaty
  | nonEuEeaWithoutTreatyWithEoi
  | nonEuEeaWithoutTreatyNoEoi
  | nonEuNonEeaWithTreaty
  | thirdStateNoTreaty
  deriving DecidableEq, Repr

inductive Art226_227RegularizationStatus where
  | eligibleForNetRegularization
  | earlierWithholdingLawRequired
  | ineligibleForNetRegularizationWithholdingFinal
  | invalidInput
  | pendingEvidence
  deriving DecidableEq, Repr

inductive Art226_227TargetTitle where
  | titleIVPersonalIncomeTax10Pct
  | titleIICorporateIncomeTax16Pct
  | notApplicable
  deriving DecidableEq, Repr

inductive Art226_227AppliedBasis where
  | art226_2TimelyCertCreditsArt226_1Withholding
  | art226_3LateCertCreditsArt224Withholding
  | art226_4NoTreatyEoiCreditsArt224Withholding
  | art227_2LegalPersonPerformerTitleII
  | art227_3IndividualPerformerDirect
  | art227_3IndividualPerformerEitherRoute
  | art227_3IndividualPerformerViaThirdParty
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art226_227RegularizationFacts where
  regimeKind : Art226_227RegimeKind
  residencyStatus : Art226_227ResidencyStatus
  paidToThirdPartyOnPerformerBehalfArt227_3 : Option Bool
  certificatePresentedAfterRealizationArt226_3 : Option Bool
  twoResidenceCertificatesAttachedHg13_14 : Option Bool
  withinCpfPrescriptionPeriodHg13_14 : Option Bool
  paymentDay : Day
  grossIncomeLei : Rat
  deductibleExpensesLei : Option Rat
  withholdingWithheldAtSourceLei : Option Rat
  deriving DecidableEq, Repr

structure Art226_227RegularizationResult where
  regularizationStatus : Art226_227RegularizationStatus
  regularizationTargetTitle : Art226_227TargetTitle
  appliedRegularizationBasis : Art226_227AppliedBasis
  statutoryGrossWithholdingRatePercent : Option Rat
  withholdingFilingAndPaymentDeadline : Art226DateStatus
  withholdingObligorIsIncomePayer : Bool
  withholdingCreditableAsAdvancePayment : Art226BoolStatus
  netTaxableBaseLei : Art226AmountStatus
  regularizedAnnualTaxLei : Art226AmountStatus
  netBalancePayableOrNegativeRefundLei : Art226AmountStatus
  missingFacts : List FactKey
  deriving DecidableEq, Repr

private def art226_227MissingFacts (f : Art226_227RegularizationFacts)
    (st : Art226_227RegularizationStatus) (basis : Art226_227AppliedBasis) : List FactKey :=
  if st != .pendingEvidence && basis != .pendingEvidence then []
  else
    (if st == .pendingEvidence then
       (if f.twoResidenceCertificatesAttachedHg13_14.isNone
        then [.inputFact "f_two_residence_certificates_attached_hg13_14" []] else []) ++
       (if f.withinCpfPrescriptionPeriodHg13_14.isNone
        then [.inputFact "f_within_cpf_prescription_period_hg13_14" []] else []) ++
       (if f.deductibleExpensesLei.isNone
        then [.inputFact "f_deductible_expenses_lei" []] else []) ++
       (if f.withholdingWithheldAtSourceLei.isNone
        then [.inputFact "f_withholding_withheld_at_source_lei" []] else [])
     else []) ++
    (if basis == .pendingEvidence && f.certificatePresentedAfterRealizationArt226_3.isNone
     then [.inputFact "f_certificate_presented_after_realization_art226_3" []] else [])

private def isEuOrTreatyResidency : Art226_227ResidencyStatus → Bool
  | .euMemberStateWithTreaty
  | .euMemberStateWithoutTreatyWithEoi
  | .euMemberStateWithoutTreatyNoEoi
  | .nonEuEeaWithTreaty
  | .nonEuNonEeaWithTreaty => true
  | .nonEuEeaWithoutTreatyWithEoi
  | .nonEuEeaWithoutTreatyNoEoi
  | .thirdStateNoTreaty => false

/--
Evaluates Fiscal Code Arts. 224(4)(c^1),(d), 226(1)-(4), 227(1)-(3), and HG 1/2016 Title VI pct. 13 & 14:
- `Art. 224(4)(c^1) & (d)`: statutory gross WHT is 10% for individuals resident in an EU Member State
  or a Romanian DTT state, and 16% for non-EU/non-DTT individuals (including non-EU EEA without DTT
  such as Liechtenstein) and all legal persons (subject to Art. 224(4)(c) 50% artificial non-EOI rules).
- `Art. 226(1)-(4)`: EU or EEA individuals with DTT (distinguishing timely `(2)` vs late certificate
  presentation `(3)`) or EU/EEA without DTT having an EOI instrument (`(4)`) may opt for Title IV (10%).
- `Art. 227(1)-(3)`: strictly EU Member State or DTT-state performers (NOT non-EU EEA without DTT);
  third-party look-through payment under `(3)` applies strictly to individuals, not `(2)` legal persons.
- Enforces `withholdingWithheldAtSourceLei ≤ grossIncomeLei` sanity bound and `HG pct. 13 & 14` two-certificate
  and CPF prescription prerequisites.
-/
def evalArt226And227NetRegularizationAndPerformers
    (f : Art226_227RegularizationFacts) : Art226_227RegularizationResult :=
  let grossWhtRate : Rat :=
    match f.regimeKind with
    | .artistOrSportspersonLegalPersonArt227_1_2 => 16
    | .independentActivitiesIndividualArt226
    | .artistOrSportspersonIndividualArt227_1_3 =>
        if isEuOrTreatyResidency f.residencyStatus then 10 else 16
  let targetTitle : Art226_227TargetTitle :=
    match f.regimeKind with
    | .artistOrSportspersonLegalPersonArt227_1_2 => .titleIICorporateIncomeTax16Pct
    | .independentActivitiesIndividualArt226
    | .artistOrSportspersonIndividualArt227_1_3 => .titleIVPersonalIncomeTax10Pct
  let netRate : Rat :=
    match f.regimeKind with
    | .artistOrSportspersonLegalPersonArt227_1_2 => (16 : Rat) / 100
    | .independentActivitiesIndividualArt226
    | .artistOrSportspersonIndividualArt227_1_3 => (10 : Rat) / 100
  -- Law 296/2020 Art. I points 145 and 147 took effect on 1 January 2021.
  let currentRates := decide (ymd 2021 1 1 ≤ f.paymentDay)
  let deadlineOut := monthly25thDeadline f.paymentDay
  let badExp : Bool := match f.deductibleExpensesLei with | some e => decide (e < 0) | none => false
  let badWht : Bool :=
    match f.withholdingWithheldAtSourceLei with
    | some w => decide (w < 0 || w > f.grossIncomeLei)
    | none => false
  -- Art. 227(3) third-party payment rule is individual-only (not Art. 227(2) legal person or Art. 226)
  let badThirdPartyFlag : Bool :=
    f.paidToThirdPartyOnPerformerBehalfArt227_3 == some true &&
    f.regimeKind != .artistOrSportspersonIndividualArt227_1_3
  -- Art. 226(3) late certificate rule applies strictly to Art. 226 EU/EEA with DTT
  let hasArt226Dtt : Bool :=
    f.regimeKind == .independentActivitiesIndividualArt226 &&
    (f.residencyStatus == .euMemberStateWithTreaty || f.residencyStatus == .nonEuEeaWithTreaty)
  let badLateCertFlag : Bool :=
    f.certificatePresentedAfterRealizationArt226_3 == some true && !hasArt226Dtt
  let zoneAllowed : Bool :=
    match f.regimeKind, f.residencyStatus with
    | .independentActivitiesIndividualArt226, .euMemberStateWithTreaty
    | .independentActivitiesIndividualArt226, .euMemberStateWithoutTreatyWithEoi
    | .independentActivitiesIndividualArt226, .nonEuEeaWithTreaty
    | .independentActivitiesIndividualArt226, .nonEuEeaWithoutTreatyWithEoi => true
    | .independentActivitiesIndividualArt226, _ => false
    | .artistOrSportspersonIndividualArt227_1_3, res
    | .artistOrSportspersonLegalPersonArt227_1_2, res => isEuOrTreatyResidency res
  let appliedBasis : Art226_227AppliedBasis :=
    match f.regimeKind with
    | .independentActivitiesIndividualArt226 =>
        if f.residencyStatus == .euMemberStateWithTreaty || f.residencyStatus == .nonEuEeaWithTreaty then
          match f.certificatePresentedAfterRealizationArt226_3 with
          | some true => .art226_3LateCertCreditsArt224Withholding
          | some false => .art226_2TimelyCertCreditsArt226_1Withholding
          | none => .pendingEvidence
        else
          .art226_4NoTreatyEoiCreditsArt224Withholding
    | .artistOrSportspersonLegalPersonArt227_1_2 =>
        .art227_2LegalPersonPerformerTitleII
    | .artistOrSportspersonIndividualArt227_1_3 =>
        match f.paidToThirdPartyOnPerformerBehalfArt227_3 with
        | some true => .art227_3IndividualPerformerViaThirdParty
        | some false => .art227_3IndividualPerformerDirect
        | none => .art227_3IndividualPerformerEitherRoute
  let (st, outTitle, basisOut, credOut, baseOut, taxOut, balOut) :=
    if f.grossIncomeLei ≤ 0 || badExp || badWht || badThirdPartyFlag || badLateCertFlag then
      (.invalidInput, Art226_227TargetTitle.notApplicable, Art226_227AppliedBasis.notApplicable,
       Art226BoolStatus.notApplicable, Art226AmountStatus.notApplicable,
       Art226AmountStatus.notApplicable, Art226AmountStatus.notApplicable)
    else if !currentRates then
      (.earlierWithholdingLawRequired, .notApplicable, .notApplicable, .notApplicable,
       .notApplicable, .notApplicable, .notApplicable)
    else if !zoneAllowed then
      (.ineligibleForNetRegularizationWithholdingFinal, .notApplicable, .notApplicable, .no,
       .notApplicable, .notApplicable, .notApplicable)
    else
      let docsOk := optAnd f.twoResidenceCertificatesAttachedHg13_14 f.withinCpfPrescriptionPeriodHg13_14
      match docsOk with
      | some false =>
          (.ineligibleForNetRegularizationWithholdingFinal, .notApplicable, .notApplicable, .no,
           .notApplicable, .notApplicable, .notApplicable)
      | none =>
          (.pendingEvidence, targetTitle, appliedBasis, .pendingEvidence,
           .pendingEvidence, .pendingEvidence, .pendingEvidence)
      | some true =>
          match f.deductibleExpensesLei, f.withholdingWithheldAtSourceLei with
          | some exp, some wht =>
              let netBase : Rat := if f.grossIncomeLei ≤ exp then 0 else f.grossIncomeLei - exp
              -- Title IV Art. 66 applies to the annual PIT before deducting the advance.
              -- The Title II corporate calculation stays exact.
              let rawTax := netBase * netRate
              let annualTax : Rat := match targetTitle with
                | .titleIVPersonalIncomeTax10Pct => (roundArt66HalfDownRat (rawTax * 100) : Rat) / 100
                | _ => rawTax
              let balance : Rat := annualTax - wht
              (.eligibleForNetRegularization, targetTitle, appliedBasis, .yes,
               .determined netBase, .determined annualTax, .determined balance)
          | _, _ =>
              (.pendingEvidence, targetTitle, appliedBasis, .yes,
               .pendingEvidence, .pendingEvidence, .pendingEvidence)
  { regularizationStatus := st
  , regularizationTargetTitle := outTitle
  , appliedRegularizationBasis := basisOut
  , statutoryGrossWithholdingRatePercent := if currentRates then some grossWhtRate else none
  , withholdingFilingAndPaymentDeadline := if currentRates then deadlineOut else .notApplicable
  , withholdingObligorIsIncomePayer := true
  , withholdingCreditableAsAdvancePayment := credOut
  , netTaxableBaseLei := baseOut
  , regularizedAnnualTaxLei := taxOut
  , netBalancePayableOrNegativeRefundLei := balOut
  , missingFacts := art226_227MissingFacts f st basisOut }

/-!
## 4. Rule 2: Non-Taxable Incomes in Romania (Art. 228(1)-(2))
-/

inductive Art228EventCategory where
  | opcWithoutLegalPersonalityTransferArt228_1_a
  | foreignCapitalMarketTransferArt228_1_b
  | fiduciaryReturnToNonResidentSettlorArt228_1_c
  | digitalNomadSalaryArt228_1_d
  | securitiesLendingOrReturnArt228_2_a
  | securitiesLendingCollateralTransferArt228_2_b
  | otherIncomeNotListedInArt228
  deriving DecidableEq, Repr

inductive Art228TaxabilityStatus where
  | nonTaxableUnderArt228_1
  | noTaxableIncomeGeneratedArt228_2
  | failsArt228ConditionTaxableRulesApply
  | outsideArt228Scope
  | invalidInput
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art228NonTaxableFacts where
  eventCategory : Art228EventCategory
  opcRecognizedByMarketRegulatorArt228_1_a : Option Bool
  beneficiaryIsNonResidentSettlorArt228_1_c : Option Bool
  holdsOug194DigitalNomadStatusArt228_1_d : Option Bool
  remoteIctWorkForForeignCompanyArt228_1_d : Option Bool
  daysPresentInRomaniaAny12MonthsArt228_1_d : Option Nat
  compliantWithApplicableSecuritiesLawArt228_2 : Option Bool
  deriving DecidableEq, Repr

structure Art228NonTaxableResult where
  taxabilityStatus : Art228TaxabilityStatus
  isNonTaxableInRomania : Art226BoolStatus
  digitalNomad183DayLimitRespected : Art226BoolStatus
  missingFacts : List FactKey
  deriving DecidableEq, Repr

private def art228MissingFacts (f : Art228NonTaxableFacts)
    (st : Art228TaxabilityStatus) : List FactKey :=
  if st != .pendingEvidence then []
  else
    match f.eventCategory with
    | .opcWithoutLegalPersonalityTransferArt228_1_a =>
        if f.opcRecognizedByMarketRegulatorArt228_1_a.isNone
        then [.inputFact "f_opc_recognized_by_market_regulator_art228_1_a" []] else []
    | .fiduciaryReturnToNonResidentSettlorArt228_1_c =>
        if f.beneficiaryIsNonResidentSettlorArt228_1_c.isNone
        then [.inputFact "f_beneficiary_is_non_resident_settlor_art228_1_c" []] else []
    | .digitalNomadSalaryArt228_1_d =>
        (if f.holdsOug194DigitalNomadStatusArt228_1_d.isNone
         then [.inputFact "f_holds_oug194_digital_nomad_status_art228_1_d" []] else []) ++
        (if f.remoteIctWorkForForeignCompanyArt228_1_d.isNone
         then [.inputFact "f_remote_ict_work_for_foreign_company_art228_1_d" []] else []) ++
        (if f.daysPresentInRomaniaAny12MonthsArt228_1_d.isNone
         then [.inputFact "f_days_present_in_romania_any12_months_art228_1_d" []] else [])
    | .securitiesLendingOrReturnArt228_2_a | .securitiesLendingCollateralTransferArt228_2_b =>
        if f.compliantWithApplicableSecuritiesLawArt228_2.isNone
        then [.inputFact "f_compliant_with_applicable_securities_law_art228_2" []] else []
    | _ => []

/--
Evaluates Fiscal Code Art. 228(1)(a)-(d) and Art. 228(2)(a)-(b):
- `(1)(a)`: non-resident unincorporated collective investment undertakings recognized by the market
  regulator transferring securities/participation titles held in a Romanian resident.
- `(1)(b)`: non-resident transfers on foreign capital markets of Romanian participation titles or
  securities issued by Romanian residents.
- `(1)(c)`: fiduciary patrimony transfer from resident fiduciary to non-resident beneficiary who is
  also the non-resident settlor (`constituitor`).
- `(1)(d)`: OUG 194/2002 digital nomad remote ICT salary for foreign company, present in Romania
  `≤ 183` days in any 12 consecutive months ending in the calendar year.
- `(2)(a)-(b)`: statutory securities lending transfers, return of borrowed securities, and related
  collateral transfers generate no taxable income.
-/
def evalArt228NonTaxableIncomes
    (f : Art228NonTaxableFacts) : Art228NonTaxableResult :=
  let mk (st : Art228TaxabilityStatus) (nonTax lim : Art226BoolStatus) : Art228NonTaxableResult :=
    { taxabilityStatus := st
    , isNonTaxableInRomania := nonTax
    , digitalNomad183DayLimitRespected := lim
    , missingFacts := art228MissingFacts f st }
  match f.eventCategory with
  | .otherIncomeNotListedInArt228 => mk .outsideArt228Scope .no .notApplicable
  | .foreignCapitalMarketTransferArt228_1_b => mk .nonTaxableUnderArt228_1 .yes .notApplicable
  | .opcWithoutLegalPersonalityTransferArt228_1_a =>
      match f.opcRecognizedByMarketRegulatorArt228_1_a with
      | some true => mk .nonTaxableUnderArt228_1 .yes .notApplicable
      | some false => mk .failsArt228ConditionTaxableRulesApply .no .notApplicable
      | none => mk .pendingEvidence .pendingEvidence .notApplicable
  | .fiduciaryReturnToNonResidentSettlorArt228_1_c =>
      match f.beneficiaryIsNonResidentSettlorArt228_1_c with
      | some true => mk .nonTaxableUnderArt228_1 .yes .notApplicable
      | some false => mk .failsArt228ConditionTaxableRulesApply .no .notApplicable
      | none => mk .pendingEvidence .pendingEvidence .notApplicable
  | .digitalNomadSalaryArt228_1_d =>
      match f.daysPresentInRomaniaAny12MonthsArt228_1_d with
      | some days =>
          if days > 366 then mk .invalidInput .notApplicable .notApplicable
          else
            let daysOk := decide (days ≤ 183)
            let daysOut : Art226BoolStatus := if daysOk then .yes else .no
            let allOk := optAnd (optAnd f.holdsOug194DigitalNomadStatusArt228_1_d f.remoteIctWorkForForeignCompanyArt228_1_d) (some daysOk)
            match allOk with
            | some true => mk .nonTaxableUnderArt228_1 .yes .yes
            | some false => mk .failsArt228ConditionTaxableRulesApply .no daysOut
            | none => mk .pendingEvidence .pendingEvidence daysOut
      | none =>
          if f.holdsOug194DigitalNomadStatusArt228_1_d == some false ||
             f.remoteIctWorkForForeignCompanyArt228_1_d == some false then
            mk .failsArt228ConditionTaxableRulesApply .no .notApplicable
          else
            mk .pendingEvidence .pendingEvidence .pendingEvidence
  | .securitiesLendingOrReturnArt228_2_a | .securitiesLendingCollateralTransferArt228_2_b =>
      match f.compliantWithApplicableSecuritiesLawArt228_2 with
      | some true => mk .noTaxableIncomeGeneratedArt228_2 .yes .notApplicable
      | some false => mk .failsArt228ConditionTaxableRulesApply .no .notApplicable
      | none => mk .pendingEvidence .pendingEvidence .notApplicable

/-!
## 5. Rule 3: Non-Resident Exemptions (Art. 229(1)(a)-(i), (2); HG pct. 15-16)
-/

inductive Art229ExemptionCategory where
  | publicDebtDerivativesAndBnrInstrumentsArt229_1_a
  | corporateProspectusBondsNonAffiliatedArt229_1_b
  | euParentSubsidiaryDividendsArt229_1_c
  | eeaNonEuDividendsArt229_1_c1
  | publicFundedFestivalOrStudentPrizesArt229_1_de
  | grantFinancedConsultancyArt229_1_f
  | chapterVInterestOrRoyaltiesArt229_1_g
  | euEeaPensionFundInterestArt229_1_h
  | foreignGamblingWithRomanianPrizePoolArt229_1_i
  | otherNonExemptIncome
  deriving DecidableEq, Repr

inductive Art229ExemptionStatus where
  | exemptUnderArt229_1
  | deniedAtPaymentRefundAfter1YearHg15_2
  | deniedAtPaymentRefundAfterTwoYearsHg17
  | deniedAntiAbuseArt229_2
  | failsStatutoryExemptionCondition
  | outsideArt229Scope
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art229ExemptionFacts where
  exemptionCategory : Art229ExemptionCategory
  prospectusApprovedByRegulatorArt229_1_b : Option Bool
  recipientNotAffiliatedWithIssuerArt229_1_b : Option Bool
  directHoldingAtLeast10PctArt229_1_c : Option Bool
  uninterruptedOneYearHoldingAtPaymentArt229_1_c : Option Bool
  holdingCompletedOneYearPostPaymentHg15_2 : Option Bool
  euOrEeaEntityAndTaxConditionsMetArt229_1_c_c1 : Option Bool
  arrangementGenuineCommercialReasonsArt229_2 : Option Bool
  paidFromPublicFundsBudgetArt229_1_de_Hg16 : Option Bool
  legalEoiInstrumentExistsArt229_1_h : Option Bool
  chapterVConditionsMetArt229_1_g : Option Bool
  contraryTaxAdvantageMainPurposeArt229_2 : Option Bool
  onlyTwoYearHoldingMissingAtPaymentHg17 : Option Bool
  holdingCompletedTwoYearsPostPaymentHg17 : Option Bool
  beneficialOwnerExcessTaxAndHoldingProofHg15_17 : Option Bool
  deriving DecidableEq, Repr

structure Art229ExemptionResult where
  exemptionOutcome : Art229ExemptionStatus
  isExemptFromWithholding : Art226BoolStatus
  postPaymentDenkavit1YrRefundEligibleHg15_2 : Art226BoolStatus
  postPaymentTwoYearRefundEligibleHg17 : Art226BoolStatus := .notApplicable
  missingFacts : List FactKey
  deriving DecidableEq, Repr

private def art229MissingFacts (f : Art229ExemptionFacts)
    (r : Art229ExemptionResult) : List FactKey :=
  if r.exemptionOutcome != .pendingEvidence && r.postPaymentDenkavit1YrRefundEligibleHg15_2 != .pendingEvidence then []
  else
    match f.exemptionCategory with
    | .euParentSubsidiaryDividendsArt229_1_c =>
        let core0 :=
          (if f.euOrEeaEntityAndTaxConditionsMetArt229_1_c_c1.isNone
           then [.inputFact "f_eu_or_eea_entity_and_tax_conditions_met_art229_1_c_c1" []] else []) ++
          (if f.directHoldingAtLeast10PctArt229_1_c.isNone
           then [.inputFact "f_direct_holding_at_least10_pct_art229_1_c" []] else []) ++
          (if f.uninterruptedOneYearHoldingAtPaymentArt229_1_c.isNone
           then [.inputFact "f_uninterrupted_one_year_holding_at_payment_art229_1_c" []] else [])
        let coreAbuse :=
          if f.contraryTaxAdvantageMainPurposeArt229_2 != some false then
            (if f.arrangementGenuineCommercialReasonsArt229_2.isNone
             then [.inputFact "f_arrangement_genuine_commercial_reasons_art229_2" []] else []) ++
            (if f.arrangementGenuineCommercialReasonsArt229_2 == some false &&
                f.contraryTaxAdvantageMainPurposeArt229_2.isNone
             then [.inputFact "f_contrary_tax_advantage_main_purpose_art229_2" []] else [])
          else []
        let core := core0 ++ coreAbuse
        if !core.isEmpty || f.uninterruptedOneYearHoldingAtPaymentArt229_1_c != some false then core
        else if f.holdingCompletedOneYearPostPaymentHg15_2.isNone then
          [.inputFact "f_holding_completed_one_year_post_payment_hg15_2" []]
        else if f.beneficialOwnerExcessTaxAndHoldingProofHg15_17.isNone then
          [.inputFact "f_beneficial_owner_excess_tax_and_holding_proof_hg15_17" []]
        else []
    | .chapterVInterestOrRoyaltiesArt229_1_g =>
        if f.chapterVConditionsMetArt229_1_g.isNone then
          [.inputFact "f_chapter_v_conditions_met_art229_1_g" []]
        else if f.onlyTwoYearHoldingMissingAtPaymentHg17.isNone then
          [.inputFact "f_only_two_year_holding_missing_at_payment_hg17" []]
        else if f.holdingCompletedTwoYearsPostPaymentHg17.isNone then
          [.inputFact "f_holding_completed_two_years_post_payment_hg17" []]
        else if f.beneficialOwnerExcessTaxAndHoldingProofHg15_17.isNone then
          [.inputFact "f_beneficial_owner_excess_tax_and_holding_proof_hg15_17" []]
        else []
    | .corporateProspectusBondsNonAffiliatedArt229_1_b =>
        (if f.prospectusApprovedByRegulatorArt229_1_b.isNone
         then [.inputFact "f_prospectus_approved_by_regulator_art229_1_b" []] else []) ++
        (if f.recipientNotAffiliatedWithIssuerArt229_1_b.isNone
         then [.inputFact "f_recipient_not_affiliated_with_issuer_art229_1_b" []] else [])
    | .eeaNonEuDividendsArt229_1_c1 =>
        (if f.euOrEeaEntityAndTaxConditionsMetArt229_1_c_c1.isNone
         then [.inputFact "f_eu_or_eea_entity_and_tax_conditions_met_art229_1_c_c1" []] else []) ++
        (if f.directHoldingAtLeast10PctArt229_1_c.isNone
         then [.inputFact "f_direct_holding_at_least10_pct_art229_1_c" []] else []) ++
        (if f.uninterruptedOneYearHoldingAtPaymentArt229_1_c.isNone
         then [.inputFact "f_uninterrupted_one_year_holding_at_payment_art229_1_c" []] else [])
    | .publicFundedFestivalOrStudentPrizesArt229_1_de =>
        if f.paidFromPublicFundsBudgetArt229_1_de_Hg16.isNone
        then [.inputFact "f_paid_from_public_funds_budget_art229_1_de_hg16" []] else []
    | .euEeaPensionFundInterestArt229_1_h =>
        if f.legalEoiInstrumentExistsArt229_1_h.isNone
        then [.inputFact "f_legal_eoi_instrument_exists_art229_1_h" []] else []
    | _ => []

/-- HG 15 and 17 allow a beneficial owner to request repayment of excess withholding
once the payer can substantiate subsequent completion. This does not grant relief at payment. -/
private def deferredRefund229 (dividend : Bool) (completed proof : Option Bool) :
    Art229ExemptionResult :=
  let eligible := toBoolOutcome (optAnd completed proof)
  let st : Art229ExemptionStatus := match eligible with
    | .yes => if dividend then .deniedAtPaymentRefundAfter1YearHg15_2 else .deniedAtPaymentRefundAfterTwoYearsHg17
    | .no => .failsStatutoryExemptionCondition
    | _ => .pendingEvidence
  ⟨st, .no, if dividend then eligible else .notApplicable, if dividend then .notApplicable else eligible, []⟩

/-- Art. 229(1)(a)-(i). The two limbs of paragraph (2) apply together, only to EU
dividends under (c). The underlying legal findings remain external. -/
def evalArt229NonResidentExemptions
    (f : Art229ExemptionFacts) : Art229ExemptionResult :=
  let res : Art229ExemptionResult :=
    match f.exemptionCategory with
    | .otherNonExemptIncome =>
        ⟨.outsideArt229Scope, .no, .notApplicable, .notApplicable, []⟩
    | .publicDebtDerivativesAndBnrInstrumentsArt229_1_a
    | .grantFinancedConsultancyArt229_1_f
    | .foreignGamblingWithRomanianPrizePoolArt229_1_i =>
        ⟨.exemptUnderArt229_1, .yes, .notApplicable, .notApplicable, []⟩
    | .corporateProspectusBondsNonAffiliatedArt229_1_b =>
        match optAnd f.prospectusApprovedByRegulatorArt229_1_b f.recipientNotAffiliatedWithIssuerArt229_1_b with
        | some true => ⟨.exemptUnderArt229_1, .yes, .notApplicable, .notApplicable, []⟩
        | some false => ⟨.failsStatutoryExemptionCondition, .no, .notApplicable, .notApplicable, []⟩
        | none => ⟨.pendingEvidence, .pendingEvidence, .notApplicable, .notApplicable, []⟩
    | .euParentSubsidiaryDividendsArt229_1_c =>
        let abuse := optAnd (f.arrangementGenuineCommercialReasonsArt229_2.map (!·))
          f.contraryTaxAdvantageMainPurposeArt229_2
        let core := optAnd f.euOrEeaEntityAndTaxConditionsMetArt229_1_c_c1 f.directHoldingAtLeast10PctArt229_1_c
        let held := f.uninterruptedOneYearHoldingAtPaymentArt229_1_c
        if abuse == some true then
          ⟨.deniedAntiAbuseArt229_2, .no, .no, .notApplicable, []⟩
        else if core == some false then
          ⟨.failsStatutoryExemptionCondition, .no, .no, .notApplicable, []⟩
        else if held == some false then
          let later := optAnd (optAnd core (abuse.map (!·))) f.holdingCompletedOneYearPostPaymentHg15_2
          deferredRefund229 true later f.beneficialOwnerExcessTaxAndHoldingProofHg15_17
        else if core == some true && abuse == some false && held == some true then
          ⟨.exemptUnderArt229_1, .yes, .notApplicable, .notApplicable, []⟩
        else
          ⟨.pendingEvidence, .pendingEvidence, .notApplicable, .notApplicable, []⟩
    | .eeaNonEuDividendsArt229_1_c1 =>
        match optAnd (optAnd f.euOrEeaEntityAndTaxConditionsMetArt229_1_c_c1 f.directHoldingAtLeast10PctArt229_1_c)
                     f.uninterruptedOneYearHoldingAtPaymentArt229_1_c with
        | some true => ⟨.exemptUnderArt229_1, .yes, .notApplicable, .notApplicable, []⟩
        | some false => ⟨.failsStatutoryExemptionCondition, .no, .notApplicable, .notApplicable, []⟩
        | none => ⟨.pendingEvidence, .pendingEvidence, .notApplicable, .notApplicable, []⟩
    | .publicFundedFestivalOrStudentPrizesArt229_1_de =>
        match f.paidFromPublicFundsBudgetArt229_1_de_Hg16 with
        | some true => ⟨.exemptUnderArt229_1, .yes, .notApplicable, .notApplicable, []⟩
        | some false => ⟨.failsStatutoryExemptionCondition, .no, .notApplicable, .notApplicable, []⟩
        | none => ⟨.pendingEvidence, .pendingEvidence, .notApplicable, .notApplicable, []⟩
    | .chapterVInterestOrRoyaltiesArt229_1_g =>
        match f.chapterVConditionsMetArt229_1_g with
        | some true => ⟨.exemptUnderArt229_1, .yes, .notApplicable, .notApplicable, []⟩
        | none => ⟨.pendingEvidence, .pendingEvidence, .notApplicable, .pendingEvidence, []⟩
        | some false =>
            match f.onlyTwoYearHoldingMissingAtPaymentHg17 with
            | none => ⟨.pendingEvidence, .no, .notApplicable, .pendingEvidence, []⟩
            | some false => ⟨.failsStatutoryExemptionCondition, .no, .notApplicable, .no, []⟩
            | some true => deferredRefund229 false f.holdingCompletedTwoYearsPostPaymentHg17
                f.beneficialOwnerExcessTaxAndHoldingProofHg15_17
    | .euEeaPensionFundInterestArt229_1_h =>
        match f.legalEoiInstrumentExistsArt229_1_h with
        | some true => ⟨.exemptUnderArt229_1, .yes, .notApplicable, .notApplicable, []⟩
        | some false => ⟨.failsStatutoryExemptionCondition, .no, .notApplicable, .notApplicable, []⟩
        | none => ⟨.pendingEvidence, .pendingEvidence, .notApplicable, .notApplicable, []⟩
  { res with missingFacts := art229MissingFacts f res }

/-!
## 6. Rule 4: Annual D207 Disclosure & Non-Resident Tax Paid Certificate
(Fiscal Code Arts. 231(1), (1^1), 232(1)-(2); HG pct. 22-23; CPF Art. 75)
-/

inductive Art231_232ProcedureKind where
  | annualD207FilingArt231
  | taxPaidCertificateArt232
  deriving DecidableEq, Repr

inductive Art232ApplicantKind where
  | nonResidentBeneficiaryArt232_1
  | incomePayerOnBehalfHg23_2
  | unauthorizedThirdParty
  deriving DecidableEq, Repr

inductive Art231_232Status where
  | d207FilingMandatoryByLastDayOfFebruary
  | d207NotRequiredSalaryOrOutsideTitleVI
  | certificateIssuanceMandatoryByPayerTaxOffice
  | certificateRequestIneligible
  | taxPaymentNotEstablishedArt232
  | invalidIncomeYear
  | priorD207RulesRequired
  | pendingEvidence
  deriving DecidableEq, Repr

inductive Art231_232D207LegalBasis where
  | exemptIncomeD207Hg22
  | art231_1StandardWithholdingD207
  | art231_1_1PayerBearsNonResidentTaxD207
  | art231_1Or1_1MandatoryRegardlessOfTaxBearing
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art231_232Facts where
  procedureKind : Art231_232ProcedureKind
  incomeYear : Option Nat
  isTitleVIWithholdingRegimeIncome : Option Bool
  isSalaryIncome : Option Bool
  payerBearsNonResidentTaxArt231_1_1 : Option Bool
  certificateApplicantKind : Option Art232ApplicantKind
  taxPaidToStateBudgetConfirmed : Option Bool
  reportableExemptIncomeHg22 : Option Bool
  deriving DecidableEq, Repr

structure Art231_232Result where
  outcome : Art231_232Status
  d207FilingRequired : Art226BoolStatus
  d207LegalBasis : Art231_232D207LegalBasis
  d207Deadline : Art226DateStatus
  competentOfficeMustIssueCertificateArt232_2 : Art226BoolStatus
  missingFacts : List FactKey
  deriving DecidableEq, Repr

private def art231_232MissingFacts (f : Art231_232Facts)
    (r : Art231_232Result) : List FactKey :=
  if r.outcome != .pendingEvidence && r.d207Deadline != .pendingEvidence then []
  else
    match f.procedureKind with
    | .annualD207FilingArt231 =>
        if r.outcome == .d207NotRequiredSalaryOrOutsideTitleVI then []
        else if r.outcome == .d207FilingMandatoryByLastDayOfFebruary then
          if f.incomeYear.isNone then [.inputFact "f_income_year" []] else []
        else if f.isTitleVIWithholdingRegimeIncome == some false then
          (if f.isSalaryIncome.isNone then [.inputFact "f_is_salary_income" []] else []) ++
          (if f.reportableExemptIncomeHg22.isNone then [.inputFact "f_reportable_exempt_income_hg22" []] else [])
        else if f.reportableExemptIncomeHg22 == some true then
          if f.isSalaryIncome.isNone then [.inputFact "f_is_salary_income" []] else []
        else
          (if f.isTitleVIWithholdingRegimeIncome.isNone then [.inputFact "f_is_title_vi_withholding_regime_income" []] else []) ++
          (if f.isSalaryIncome.isNone then [.inputFact "f_is_salary_income" []] else [])
    | .taxPaidCertificateArt232 =>
        (if f.certificateApplicantKind.isNone then [.inputFact "f_certificate_applicant_kind" []] else []) ++
        (if f.taxPaidToStateBudgetConfirmed.isNone then [.inputFact "f_tax_paid_to_state_budget_confirmed" []] else [])

/--
Evaluates Fiscal Code Arts. 231(1), 231(1^1), 232(1)-(2), HG pct. 22-23, and CPF Art. 75:
- `Art. 231(1) & (1^1)`: payers of Title VI withholding-regime income (excluding salary payers) must
  file annual D207 per beneficiary by the last day of February inclusive of the following year
  (CPF Art. 75 adjusted within 2025-2032 guard), explicitly identifying `Art. 231(1^1)` when
  `payerBearsNonResidentTaxArt231_1_1 = some true` vs `Art. 231(1)` when `some false`.
- `Art. 232(1)-(2)` & `HG pct. 23(1)-(2)`: any non-resident (or income payer on their behalf) may
  apply to the territorial tax office where the income payer is registered, and that competent office
  has a statutory obligation to issue the certificate attesting tax paid to the state budget.
-/
def evalArt231And232AnnualD207AndTaxCertificate
    (f : Art231_232Facts) : Art231_232Result :=
  let res : Art231_232Result :=
    match f.procedureKind with
    | .annualD207FilingArt231 =>
        let dlOut : Art226DateStatus :=
          match f.incomeYear with
          | none => .pendingEvidence
          | some yr =>
              let nextY : Int := ((yr + 1 : Nat) : Int)
              adjustForwardCpf75 (ymd nextY 2 (daysInMonth nextY 2))
        let basisOut : Art231_232D207LegalBasis :=
          match f.payerBearsNonResidentTaxArt231_1_1 with
          | some true => .art231_1_1PayerBearsNonResidentTaxD207
          | some false => .art231_1StandardWithholdingD207
          | none => .art231_1Or1_1MandatoryRegardlessOfTaxBearing
        -- HG 22 and Form 207 instructions I.1 also cover reportable exempt payments.
        -- The payer-borne reporting provision was added by OG 8/2021.
        if f.incomeYear == some 0 then
          ⟨.invalidIncomeYear, .notApplicable, .notApplicable, .notApplicable, .notApplicable, []⟩
        else if f.incomeYear.any (· < 2021) then
          ⟨.priorD207RulesRequired, .notApplicable, .notApplicable, .notApplicable, .notApplicable, []⟩
        else if f.isSalaryIncome == some true ||
            (f.isTitleVIWithholdingRegimeIncome == some false && f.reportableExemptIncomeHg22 == some false) then
          ⟨.d207NotRequiredSalaryOrOutsideTitleVI, .no, .notApplicable, .notApplicable, .notApplicable, []⟩
        else if f.isSalaryIncome == some false && f.reportableExemptIncomeHg22 == some true then
          ⟨.d207FilingMandatoryByLastDayOfFebruary, .yes, .exemptIncomeD207Hg22, dlOut, .notApplicable, []⟩
        else if f.isSalaryIncome == some false && f.isTitleVIWithholdingRegimeIncome == some true then
          ⟨.d207FilingMandatoryByLastDayOfFebruary, .yes, basisOut, dlOut, .notApplicable, []⟩
        else
          ⟨.pendingEvidence, .pendingEvidence, .pendingEvidence, .pendingEvidence, .notApplicable, []⟩
    | .taxPaidCertificateArt232 =>
        let appOk : Option Bool :=
          match f.certificateApplicantKind with
          | some .nonResidentBeneficiaryArt232_1 | some .incomePayerOnBehalfHg23_2 => some true
          | some .unauthorizedThirdParty => some false
          | none => none
        -- Art. 232(1) allows an application independently of confirmation of tax paid.
        match appOk, f.taxPaidToStateBudgetConfirmed with
        | some false, _ => ⟨.certificateRequestIneligible, .notApplicable, .notApplicable, .notApplicable, .no, []⟩
        | some true, some true =>
            ⟨.certificateIssuanceMandatoryByPayerTaxOffice, .notApplicable, .notApplicable, .notApplicable, .yes, []⟩
        | some true, some false =>
            ⟨.taxPaymentNotEstablishedArt232, .notApplicable, .notApplicable, .notApplicable, .pendingEvidence, []⟩
        | _, _ => ⟨.pendingEvidence, .notApplicable, .notApplicable, .notApplicable, .pendingEvidence, []⟩
  { res with missingFacts := art231_232MissingFacts f res }

/-!
## 7. Rule 5: Romanian & Foreign Transparent Associations (Arts. 224(1)-(2), 233(1)-(4) & 234(1)-(6))
-/

inductive Art233_234EntityKind where
  | romanianLawAssociationArt233
  | foreignLawAssociationArt234
  | opcWithoutLegalPersonalityArt234_6
  | pensionFundArt234_6
  deriving DecidableEq, Repr

inductive Art233_234TaxTreatment where
  | excludedOpcOrPensionFundArt234_6
  | transparentRomanianLawArt233Applies
  | nonCompliantMissingDesignatedAssociateArt233_2
  | foreignTransparentArt233AndPermanentEstablishmentNoWithholdingArt234_1_224_2
  | foreignTransparentRomanianPayerWithholdsArt234_2
  | foreignTreatyResidentNonTransparentEntityArt234_3
  | foreignTreatyResidentWithRomanianPermanentEstablishmentTitleIIArt234_4
  | foreignResidentNoTreatyDomesticRulesApply
  | invalidAssociationMembershipArt233_1
  | pendingEvidence
  deriving DecidableEq, Repr

inductive Art233_234WithholdingObligor where
  | designatedAssociateArt233_2_3
  | noWithholdingForPermanentEstablishmentParticipantsDesignatedAssociateForNonPermanentEstablishmentArt224_2_233
  | romanianIncomePayerPerParticipantArt234_2
  | romanianIncomePayerArt224_1
  | entitySelfAssessmentOrPermanentEstablishmentTitleII
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art233_234AssociationFacts where
  entityType : Art233_234EntityKind
  nonResidentParticipantCount : Option Nat
  residentParticipantCount : Option Nat
  designatedAssociateAppointedAndDutiesMetArt233_2 : Option Bool
  hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1 : Option Bool
  treatedAsTaxResidentInForeignRegistrationStateArt234 : Option Bool
  romaniaHasTreatyWithForeignRegistrationStateArt234_3 : Option Bool
  foreignEntityOperatesThroughRomanianPermanentEstablishmentArt234_4 : Option Bool
  foreignEntityPresentedTaxResidenceCertArt234_5 : Option Bool
  incomePaymentDay : Option Day
  selectedIncomeSubjectToWithholdingAfterPermanentEstablishmentExclusionArt224_2 : Option Bool
  deriving DecidableEq, Repr

structure Art233_234AssociationResult where
  taxTreatment : Art233_234TaxTreatment
  membershipPermittedArt233_1 : Art226BoolStatus
  designatedAssociateComplianceArt233_2 : Art226BoolStatus
  withholdingObligor : Art233_234WithholdingObligor
  withheldTaxIsFinalArt233_3 : Art226BoolStatus
  withholdingFilingAndPaymentDeadlineArt233_3 : Art226DateStatus
  participantSelfAssessmentTitleIIOrIVRequiredArt233_4 : Art226BoolStatus
  treatyReliefAvailableArt234_5 : Art226BoolStatus
  missingFacts : List FactKey
  deriving DecidableEq, Repr

private def art233_234MissingFacts (f : Art233_234AssociationFacts)
    (r : Art233_234AssociationResult) : List FactKey :=
  if r.taxTreatment != .pendingEvidence &&
     r.withholdingObligor != .pendingEvidence &&
     r.withholdingFilingAndPaymentDeadlineArt233_3 != .pendingEvidence &&
     r.participantSelfAssessmentTitleIIOrIVRequiredArt233_4 != .pendingEvidence &&
     r.treatyReliefAvailableArt234_5 != .pendingEvidence &&
     r.designatedAssociateComplianceArt233_2 != .pendingEvidence then []
  else
    let body := match f.entityType with
      | .romanianLawAssociationArt233 =>
          if r.membershipPermittedArt233_1 == .pendingEvidence then
            (if f.nonResidentParticipantCount.isNone then [.inputFact "f_non_resident_participant_count" []] else []) ++
            (if f.residentParticipantCount.isNone then [.inputFact "f_resident_participant_count" []] else [])
          else
            (if f.designatedAssociateAppointedAndDutiesMetArt233_2.isNone
             then [.inputFact "f_designated_associate_appointed_and_duties_met_art233_2" []] else []) ++
            (if f.hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1.isNone
             then [.inputFact "f_has_participant_with_romanian_permanent_establishment_or_taxable_income_art233_4_234_1" []] else []) ++
            (if r.participantSelfAssessmentTitleIIOrIVRequiredArt233_4 == .pendingEvidence &&
                f.hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1 == some false &&
                f.residentParticipantCount.isNone
             then [.inputFact "f_resident_participant_count" []] else []) ++
            (if f.hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1 == some true &&
                f.selectedIncomeSubjectToWithholdingAfterPermanentEstablishmentExclusionArt224_2.isNone
             then [.inputFact "f_selected_income_subject_to_withholding_after_permanent_establishment_exclusion_art224_2" []] else [])
      | .foreignLawAssociationArt234 =>
          match f.treatedAsTaxResidentInForeignRegistrationStateArt234 with
          | none => [.inputFact "f_treated_as_tax_resident_in_foreign_registration_state_art234" []]
          | some false =>
              (if f.hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1.isNone
               then [.inputFact "f_has_participant_with_romanian_permanent_establishment_or_taxable_income_art233_4_234_1" []] else []) ++
              (if f.hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1 == some true then
                 (if f.designatedAssociateAppointedAndDutiesMetArt233_2.isNone
                  then [.inputFact "f_designated_associate_appointed_and_duties_met_art233_2" []] else []) ++
                 (if f.selectedIncomeSubjectToWithholdingAfterPermanentEstablishmentExclusionArt224_2.isNone
                  then [.inputFact "f_selected_income_subject_to_withholding_after_permanent_establishment_exclusion_art224_2" []] else [])
               else [])
          | some true =>
              match f.romaniaHasTreatyWithForeignRegistrationStateArt234_3 with
              | none => [.inputFact "f_romania_has_treaty_with_foreign_registration_state_art234_3" []]
              | some hasDtt =>
                  (if f.foreignEntityOperatesThroughRomanianPermanentEstablishmentArt234_4.isNone
                   then [.inputFact "f_foreign_entity_operates_through_romanian_permanent_establishment_art234_4" []] else []) ++
                  (if hasDtt && r.treatyReliefAvailableArt234_5 == .pendingEvidence &&
                      f.foreignEntityPresentedTaxResidenceCertArt234_5.isNone
                   then [.inputFact "f_foreign_entity_presented_tax_residence_cert_art234_5" []] else [])
      | _ => []
    let dl :=
      if r.withholdingFilingAndPaymentDeadlineArt233_3 == .pendingEvidence &&
         r.withholdingObligor != .pendingEvidence && f.incomePaymentDay.isNone
      then [.inputFact "f_income_payment_date" []] else []
    body ++ dl

/-- Arts. 224(1)-(2), 233 and 234. A group-level permanent establishment or net-tax
trigger determines the association regime, not the withholding status of every payment.
Where no such trigger exists the caller supplies Romanian-source withholding income. -/
def evalArt233And234TransparentAndForeignAssociations
    (f : Art233_234AssociationFacts) : Art233_234AssociationResult :=
  let mk (t : Art233_234TaxTreatment) (m d : Art226BoolStatus)
      (o : Art233_234WithholdingObligor) (fin : Art226BoolStatus)
      (dl : Art226DateStatus) (sa tr : Art226BoolStatus) : Art233_234AssociationResult :=
    let base : Art233_234AssociationResult := ⟨t, m, d, o, fin, dl, sa, tr, []⟩
    { base with missingFacts := art233_234MissingFacts f base }
  let whtDeadline : Art226DateStatus :=
    match f.incomePaymentDay with
    | some d => monthly25thDeadline d
    | none => .pendingEvidence
  -- Where Art. 233 applies, distinguish an amount paid to a PE participant from
  -- withholding income paid to another participant in the very same association.
  let designated (trigger : Option Bool) :=
    match trigger, f.selectedIncomeSubjectToWithholdingAfterPermanentEstablishmentExclusionArt224_2 with
    | none, _ | some true, none =>
        (Art233_234WithholdingObligor.pendingEvidence, Art226BoolStatus.pendingEvidence, Art226DateStatus.pendingEvidence)
    | _, some false =>
        (.noWithholdingForPermanentEstablishmentParticipantsDesignatedAssociateForNonPermanentEstablishmentArt224_2_233, .notApplicable, .notApplicable)
    | _, _ => (.designatedAssociateArt233_2_3, .yes, whtDeadline)
  match f.entityType with
  | .opcWithoutLegalPersonalityArt234_6 | .pensionFundArt234_6 =>
      mk .excludedOpcOrPensionFundArt234_6 .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable
  | .romanianLawAssociationArt233 =>
      let memOk : Option Bool :=
        match f.nonResidentParticipantCount, f.residentParticipantCount with
        | some 0, _ => some false
        | some 1, some r => some (decide (r ≥ 1))
        | some (_ + 2), _ => some true
        | _, _ => none
      let selfAssess : Art226BoolStatus :=
        match f.residentParticipantCount, f.hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1 with
        | some r, _ =>
            if r ≥ 1 then .yes
            else toBoolOutcome f.hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1
        | none, some true => .yes
        | none, _ => .pendingEvidence
      let desigComp : Art226BoolStatus :=
        toBoolOutcome f.designatedAssociateAppointedAndDutiesMetArt233_2
      match memOk with
      | some false =>
          mk .invalidAssociationMembershipArt233_1 .no .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable .notApplicable
      | none =>
          mk .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .notApplicable
      | some true =>
          let (obligor, isFinal, due) := designated f.hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1
          let treat : Art233_234TaxTreatment :=
            if f.designatedAssociateAppointedAndDutiesMetArt233_2 == some false then
              .nonCompliantMissingDesignatedAssociateArt233_2
            else if obligor == .pendingEvidence || desigComp == .pendingEvidence then
              .pendingEvidence
            else
              .transparentRomanianLawArt233Applies
          mk treat .yes desigComp obligor isFinal due selfAssess .notApplicable
  | .foreignLawAssociationArt234 =>
      match f.treatedAsTaxResidentInForeignRegistrationStateArt234 with
      | none =>
          mk .pendingEvidence .notApplicable .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
      | some false =>
          match f.hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1 with
          | none =>
              mk .pendingEvidence .notApplicable .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .notApplicable
          | some false =>
              mk .foreignTransparentRomanianPayerWithholdsArt234_2 .notApplicable .notApplicable .romanianIncomePayerPerParticipantArt234_2 .yes whtDeadline .no .notApplicable
          | some true =>
              let desigComp := toBoolOutcome f.designatedAssociateAppointedAndDutiesMetArt233_2
              let (obligor, isFinal, due) := designated (some true)
              let treat : Art233_234TaxTreatment :=
                if f.designatedAssociateAppointedAndDutiesMetArt233_2 == some false then
                  .nonCompliantMissingDesignatedAssociateArt233_2
                else if obligor == .pendingEvidence || desigComp == .pendingEvidence then
                  .pendingEvidence
                else
                  .foreignTransparentArt233AndPermanentEstablishmentNoWithholdingArt234_1_224_2
              mk treat .notApplicable desigComp obligor isFinal due .yes .notApplicable
      | some true =>
          match f.romaniaHasTreatyWithForeignRegistrationStateArt234_3 with
          | none =>
              mk .pendingEvidence .notApplicable .notApplicable .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
          | some false =>
              match f.foreignEntityOperatesThroughRomanianPermanentEstablishmentArt234_4 with
              | some true =>
                  mk .foreignResidentNoTreatyDomesticRulesApply .notApplicable .notApplicable .entitySelfAssessmentOrPermanentEstablishmentTitleII .notApplicable .notApplicable .yes .no
              | some false =>
                  mk .foreignResidentNoTreatyDomesticRulesApply .notApplicable .notApplicable .romanianIncomePayerArt224_1 .yes whtDeadline .no .no
              | none =>
                  mk .pendingEvidence .notApplicable .notApplicable .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence .no
          | some true =>
              let certOut := toBoolOutcome f.foreignEntityPresentedTaxResidenceCertArt234_5
              match f.foreignEntityOperatesThroughRomanianPermanentEstablishmentArt234_4 with
              | some true =>
                  mk .foreignTreatyResidentWithRomanianPermanentEstablishmentTitleIIArt234_4 .notApplicable .notApplicable .entitySelfAssessmentOrPermanentEstablishmentTitleII .notApplicable .notApplicable .yes certOut
              | some false =>
                  mk .foreignTreatyResidentNonTransparentEntityArt234_3 .notApplicable .notApplicable .romanianIncomePayerArt224_1 .yes whtDeadline .no certOut
              | none =>
                  mk .pendingEvidence .notApplicable .notApplicable .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence certOut

/-!
## 8. Rule 6: Representative Office Tax Liability, Mid-Year Establishment Payment & Accounting
(Fiscal Code Arts. 235, 236, 237(2), 237(4); HG pct. 24 & pct. 26; CPF Art. 75)
-/

inductive Art235_237LifecycleKind where
  | fullTaxYearExistingOfficeArt235_237_1
  | midYearEstablishmentArt237_2
  deriving DecidableEq, Repr

inductive Art235_237OfficeStatus where
  | liableForAnnualOrProportionalRepOfficeTax
  | notLiableNoAuthorizedRomanianRepOffice
  | pre2018HistoricalEurRegimeOutsideScope
  | invalidInput
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art235_237RepOfficeFacts where
  isAuthorizedRomanianRepOfficeOfForeignLegalPersonArt235 : Option Bool
  lifecycleKind : Art235_237LifecycleKind
  taxYear : Nat
  establishmentDayArt237_2 : Option Day
  maintainsRomanianStatutoryAccountingArt237_4 : Option Bool
  deriving DecidableEq, Repr

structure Art235_237RepOfficeResult where
  officeTaxStatus : Art235_237OfficeStatus
  taxableMonths : Option Nat
  repOfficeTaxPayableLei : Art226AmountStatus
  declarationAndPaymentDeadline : Art226DateStatus
  romanianAccountingRequiredArt237_4 : Art226BoolStatus
  accountingComplianceArt237_4 : Art226BoolStatus
  missingFacts : List FactKey
  deriving DecidableEq, Repr

private def art235_237MissingFacts (f : Art235_237RepOfficeFacts)
    (st : Art235_237OfficeStatus) : List FactKey :=
  match st with
  | .pendingEvidence =>
      if f.isAuthorizedRomanianRepOfficeOfForeignLegalPersonArt235.isNone then
        [.inputFact "f_is_authorized_romanian_rep_office_of_foreign_legal_person_art235" []]
      else if f.establishmentDayArt237_2.isNone then
        [.inputFact "f_establishment_day_art237_2_date" []]
      else []
  | .liableForAnnualOrProportionalRepOfficeTax =>
      if f.maintainsRomanianStatutoryAccountingArt237_4.isNone then
        [.inputFact "f_maintains_romanian_statutory_accounting_art237_4" []]
      else []
  | _ => []

/--
Evaluates Fiscal Code Arts. 235, 236, 237(2), and 237(4) (alongside protected Art. 237(1),(3)):
- Guards `taxYear == 0` as `invalidInput` and `1 <= taxYear < 2018` as
  `pre2018HistoricalEurRegimeOutsideScope` (prior to OUG 79/2017, Art. 236 was 4,000 EUR/year rather
  than 18,000 lei/year).
- From 2018 onward: annual tax is 18,000 lei/year (1,500 lei/month under Art. 236), mid-year
  establishment owes proportional tax from 1st of the establishment month through Dec 31 with
  declaration and payment due within 30 free days (`estDay + 31`, CPF Art. 75 adjusted within
  2025-2032 guard), and every authorized representative office must keep Romanian accounting records.
-/
def evalArt235To237RepresentativeOfficeTaxAndCompliance
    (f : Art235_237RepOfficeFacts) : Art235_237RepOfficeResult :=
  let mk (st : Art235_237OfficeStatus) (m : Option Nat) (pay : Art226AmountStatus)
      (dl : Art226DateStatus) (req comp : Art226BoolStatus) : Art235_237RepOfficeResult :=
    ⟨st, m, pay, dl, req, comp, art235_237MissingFacts f st⟩
  match f.isAuthorizedRomanianRepOfficeOfForeignLegalPersonArt235 with
  | some false => mk .notLiableNoAuthorizedRomanianRepOffice none .notApplicable .notApplicable .no .notApplicable
  | none => mk .pendingEvidence none .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence
  | some true =>
      let acctComp := toBoolOutcome f.maintainsRomanianStatutoryAccountingArt237_4
      -- A full-year existing office must predate the assessed year. Establishment
      -- in January still has its own Art. 237(2) filing clock.
      if f.taxYear == 0 || (f.lifecycleKind == .fullTaxYearExistingOfficeArt235_237_1 &&
          f.establishmentDayArt237_2.any (· ≥ ymd (f.taxYear : Int) 1 1)) then
        mk .invalidInput none .notApplicable .notApplicable .yes acctComp
      else if f.taxYear < 2018 then
        mk .pre2018HistoricalEurRegimeOutsideScope none .notApplicable .notApplicable .yes acctComp
      else
        match f.lifecycleKind with
        | .fullTaxYearExistingOfficeArt235_237_1 =>
            let dl := adjustForwardCpf75 (ymd (f.taxYear : Int) 2 (daysInMonth (f.taxYear : Int) 2))
            mk .liableForAnnualOrProportionalRepOfficeTax (some 12) (.determined 18000) dl .yes acctComp
        | .midYearEstablishmentArt237_2 =>
            match f.establishmentDayArt237_2 with
            | none => mk .pendingEvidence none .pendingEvidence .pendingEvidence .yes acctComp
            | some estDay =>
                let (ey, em, _) := civilFromDays estDay
                if ey != (f.taxYear : Int) || em == 0 || em > 12 then
                  mk .invalidInput none .notApplicable .notApplicable .yes acctComp
                else
                  let months : Nat := 13 - em
                  let taxLei : Rat := (1500 * months : Nat)
                  let dl := adjustForwardCpf75 (estDay + 31)
                  mk .liableForAnnualOrProportionalRepOfficeTax (some months) (.determined taxLei) dl .yes acctComp

/-!
## 9. Universal Kernel-Checked Lean Proofs
-/

/-- Art. 227(1): the statutory obligation to compute, withhold, declare, and pay WHT always lies
with the income payer. -/
theorem art227_1_payer_always_withholding_obligor
    (f : Art226_227RegularizationFacts) :
    (evalArt226And227NetRegularizationAndPerformers f).withholdingObligorIsIncomePayer = true := by
  rfl

/-- Art. 224(4)(c^1) & (d): non-EU/non-DTT individuals (including non-EU EEA without DTT) are taxed
at 16% statutory gross WHT, never 10%. -/
theorem art224_4_non_eu_non_treaty_individual_gross_withholding_is_16
    (f : Art226_227RegularizationFacts)
    (hCurrent : ymd 2021 1 1 ≤ f.paymentDay)
    (hNonEuNonDtt : isEuOrTreatyResidency f.residencyStatus = false) :
    (evalArt226And227NetRegularizationAndPerformers f).statutoryGrossWithholdingRatePercent = some 16 := by
  cases hReg : f.regimeKind <;>
    simp [evalArt226And227NetRegularizationAndPerformers, hReg, hNonEuNonDtt, hCurrent]

/-- Art. 228(1)(d): exceeding 183 days in Romania during any 12-month window always fails the digital
nomad salary exclusion. -/
theorem art228_1_d_over_183_days_fails_digital_nomad
    (f : Art228NonTaxableFacts)
    (hCat : f.eventCategory = .digitalNomadSalaryArt228_1_d)
    (d : Nat)
    (hDays : f.daysPresentInRomaniaAny12MonthsArt228_1_d = some d)
    (hOver : 183 < d)
    (hValid : d ≤ 366) :
    (evalArt228NonTaxableIncomes f).taxabilityStatus = .failsArt228ConditionTaxableRulesApply ∧
    (evalArt228NonTaxableIncomes f).digitalNomad183DayLimitRespected = .no := by
  have hNotGt : ¬ (d > 366) := by omega
  have hNotLe : ¬ (d ≤ 183) := by omega
  cases hSt : f.holdsOug194DigitalNomadStatusArt228_1_d with
  | none =>
      cases hIct : f.remoteIctWorkForForeignCompanyArt228_1_d with
      | none => simp [evalArt228NonTaxableIncomes, optAnd, hCat, hDays, hNotGt, hNotLe, hSt, hIct]
      | some b => cases b <;> simp [evalArt228NonTaxableIncomes, optAnd, hCat, hDays, hNotGt, hNotLe, hSt, hIct]
  | some s =>
      cases s <;> cases hIct : f.remoteIctWorkForForeignCompanyArt228_1_d with
      | none => simp [evalArt228NonTaxableIncomes, optAnd, hCat, hDays, hNotGt, hNotLe, hSt, hIct]
      | some b => cases b <;> simp [evalArt228NonTaxableIncomes, optAnd, hCat, hDays, hNotGt, hNotLe, hSt, hIct]

/-- Art. 231(1^1): bearing the non-resident's tax never exempts a non-salary Title VI payer from
annual D207 disclosure and explicitly records the Art. 231(1^1) legal basis. -/
theorem art231_1_1_payer_bearing_tax_still_requires_d207
    (f : Art231_232Facts)
    (hKind : f.procedureKind = .annualD207FilingArt231)
    (hTitleVI : f.isTitleVIWithholdingRegimeIncome = some true)
    (hNotSal : f.isSalaryIncome = some false)
    (hBears : f.payerBearsNonResidentTaxArt231_1_1 = some true)
    (hTaxable : f.reportableExemptIncomeHg22 ≠ some true)
    (hYear : f.incomeYear ≠ some 0) (hPeriod : f.incomeYear.any (· < 2021) = false) :
    (evalArt231And232AnnualD207AndTaxCertificate f).d207FilingRequired = .yes ∧
    (evalArt231And232AnnualD207AndTaxCertificate f).d207LegalBasis = .art231_1_1PayerBearsNonResidentTaxD207 := by
  simp [evalArt231And232AnnualD207AndTaxCertificate, hKind, hTitleVI, hNotSal, hBears, hTaxable, hYear, hPeriod]

/-- Art. 233(1): Romanian-law transparent association membership is always invalid when there are
0 non-residents, regardless of resident count. -/
theorem art233_1_zero_non_residents_always_invalid
    (f : Art233_234AssociationFacts)
    (hType : f.entityType = .romanianLawAssociationArt233)
    (hZeroNr : f.nonResidentParticipantCount = some 0) :
    (evalArt233And234TransparentAndForeignAssociations f).membershipPermittedArt233_1 = .no := by
  simp [evalArt233And234TransparentAndForeignAssociations, hType, hZeroNr]

/-- Art. 234(6): unincorporated OPCs and pension funds are unconditionally excluded from Arts. 233 & 234. -/
theorem art234_6_opc_and_pension_funds_always_excluded
    (f : Art233_234AssociationFacts)
    (hExcl : f.entityType = .opcWithoutLegalPersonalityArt234_6 ∨
             f.entityType = .pensionFundArt234_6) :
    (evalArt233And234TransparentAndForeignAssociations f).taxTreatment =
      .excludedOpcOrPensionFundArt234_6 := by
  rcases hExcl with h | h <;> simp [evalArt233And234TransparentAndForeignAssociations, h]

/-- Art. 237(4): every authorized Romanian representative office is statutorily required to keep
Romanian accounting records. -/
theorem art237_4_authorized_rep_office_always_requires_romanian_accounting
    (f : Art235_237RepOfficeFacts)
    (hAuth : f.isAuthorizedRomanianRepOfficeOfForeignLegalPersonArt235 = some true) :
    (evalArt235To237RepresentativeOfficeTaxAndCompliance f).romanianAccountingRequiredArt237_4 = .yes := by
  unfold evalArt235To237RepresentativeOfficeTaxAndCompliance
  simp only [hAuth]
  split
  · rfl
  · split
    · rfl
    · cases hLife : f.lifecycleKind with
      | fullTaxYearExistingOfficeArt235_237_1 => rfl
      | midYearEstablishmentArt237_2 =>
          cases hEst : f.establishmentDayArt237_2 with
          | none => rfl
          | some d => dsimp only; split <;> rfl

/-!
## 10. Kernel-Checked Concrete Regressions
-/

example :
    -- B1 + B3 + N3: Art. 227(3) third-party individual performer vs Liechtenstein (16%, ineligible under Art. 227) vs excessive WHT
    let okInd := evalArt226And227NetRegularizationAndPerformers {
      regimeKind := .artistOrSportspersonIndividualArt227_1_3
      residencyStatus := .euMemberStateWithTreaty
      paidToThirdPartyOnPerformerBehalfArt227_3 := some true
      certificatePresentedAfterRealizationArt226_3 := none
      twoResidenceCertificatesAttachedHg13_14 := some true
      withinCpfPrescriptionPeriodHg13_14 := some true
      paymentDay := ymd 2026 11 10
      grossIncomeLei := 100000
      deductibleExpensesLei := some 40000
      withholdingWithheldAtSourceLei := some 10000
    }
    let liech := evalArt226And227NetRegularizationAndPerformers {
      regimeKind := .artistOrSportspersonIndividualArt227_1_3
      residencyStatus := .nonEuEeaWithoutTreatyWithEoi
      paidToThirdPartyOnPerformerBehalfArt227_3 := none
      certificatePresentedAfterRealizationArt226_3 := none
      twoResidenceCertificatesAttachedHg13_14 := some true
      withinCpfPrescriptionPeriodHg13_14 := some true
      paymentDay := ymd 2026 6 15
      grossIncomeLei := 100000
      deductibleExpensesLei := some 40000
      withholdingWithheldAtSourceLei := some 16000
    }
    let badWht := evalArt226And227NetRegularizationAndPerformers {
      regimeKind := .artistOrSportspersonIndividualArt227_1_3
      residencyStatus := .euMemberStateWithTreaty
      paidToThirdPartyOnPerformerBehalfArt227_3 := some false
      certificatePresentedAfterRealizationArt226_3 := none
      twoResidenceCertificatesAttachedHg13_14 := some true
      withinCpfPrescriptionPeriodHg13_14 := some true
      paymentDay := ymd 2026 6 15
      grossIncomeLei := 100000
      deductibleExpensesLei := some 40000
      withholdingWithheldAtSourceLei := some 200000
    }
    okInd.regularizationStatus = .eligibleForNetRegularization ∧
    okInd.appliedRegularizationBasis = .art227_3IndividualPerformerViaThirdParty ∧
    okInd.statutoryGrossWithholdingRatePercent = some 10 ∧
    okInd.netBalancePayableOrNegativeRefundLei = .determined (-4000) ∧
    okInd.withholdingFilingAndPaymentDeadline = .determined (ymd 2026 12 21) ∧
    liech.statutoryGrossWithholdingRatePercent = some 16 ∧
    liech.regularizationStatus = .ineligibleForNetRegularizationWithholdingFinal ∧
    badWht.regularizationStatus = .invalidInput := by
  decide +kernel

example :
    -- B2: Denkavit with unknown core conditions must NOT certify .yes; missing post-payment completion stays pendingEvidence
    let unkCore := evalArt229NonResidentExemptions {
      exemptionCategory := .euParentSubsidiaryDividendsArt229_1_c
      prospectusApprovedByRegulatorArt229_1_b := none
      recipientNotAffiliatedWithIssuerArt229_1_b := none
      directHoldingAtLeast10PctArt229_1_c := none
      uninterruptedOneYearHoldingAtPaymentArt229_1_c := some false
      holdingCompletedOneYearPostPaymentHg15_2 := some true
      euOrEeaEntityAndTaxConditionsMetArt229_1_c_c1 := none
      arrangementGenuineCommercialReasonsArt229_2 := none
      paidFromPublicFundsBudgetArt229_1_de_Hg16 := none
      legalEoiInstrumentExistsArt229_1_h := none
      chapterVConditionsMetArt229_1_g := none
      contraryTaxAdvantageMainPurposeArt229_2 := none
      onlyTwoYearHoldingMissingAtPaymentHg17 := none
      holdingCompletedTwoYearsPostPaymentHg17 := none
      beneficialOwnerExcessTaxAndHoldingProofHg15_17 := none
    }
    let askDenk := evalArt229NonResidentExemptions {
      exemptionCategory := .euParentSubsidiaryDividendsArt229_1_c
      prospectusApprovedByRegulatorArt229_1_b := none
      recipientNotAffiliatedWithIssuerArt229_1_b := none
      directHoldingAtLeast10PctArt229_1_c := some true
      uninterruptedOneYearHoldingAtPaymentArt229_1_c := some false
      holdingCompletedOneYearPostPaymentHg15_2 := none
      euOrEeaEntityAndTaxConditionsMetArt229_1_c_c1 := some true
      arrangementGenuineCommercialReasonsArt229_2 := some true
      paidFromPublicFundsBudgetArt229_1_de_Hg16 := none
      legalEoiInstrumentExistsArt229_1_h := none
      chapterVConditionsMetArt229_1_g := none
      contraryTaxAdvantageMainPurposeArt229_2 := none
      onlyTwoYearHoldingMissingAtPaymentHg17 := none
      holdingCompletedTwoYearsPostPaymentHg17 := none
      beneficialOwnerExcessTaxAndHoldingProofHg15_17 := none
    }
    unkCore.exemptionOutcome = .pendingEvidence ∧
    unkCore.postPaymentDenkavit1YrRefundEligibleHg15_2 = .pendingEvidence ∧
    askDenk.exemptionOutcome = .pendingEvidence ∧
    askDenk.postPaymentDenkavit1YrRefundEligibleHg15_2 = .pendingEvidence := by
  decide +kernel

example :
    -- B3 + B4 + N2: Art. 233(2) missing designated associate, Art. 234(1)/224(2) PE no-WHT,
    -- Art. 234(3) non-DTT passive payer WHT, and pre-2018 Art. 236 guard.
    let noDesig := evalArt233And234TransparentAndForeignAssociations {
      entityType := .romanianLawAssociationArt233
      nonResidentParticipantCount := some 2
      residentParticipantCount := some 0
      designatedAssociateAppointedAndDutiesMetArt233_2 := some false
      hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1 := some false
      treatedAsTaxResidentInForeignRegistrationStateArt234 := none
      romaniaHasTreatyWithForeignRegistrationStateArt234_3 := none
      foreignEntityOperatesThroughRomanianPermanentEstablishmentArt234_4 := none
      foreignEntityPresentedTaxResidenceCertArt234_5 := none
      incomePaymentDay := some (ymd 2026 6 10)
      selectedIncomeSubjectToWithholdingAfterPermanentEstablishmentExclusionArt224_2 := none
    }
    let forPe := evalArt233And234TransparentAndForeignAssociations {
      entityType := .foreignLawAssociationArt234
      nonResidentParticipantCount := none
      residentParticipantCount := none
      designatedAssociateAppointedAndDutiesMetArt233_2 := some true
      hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1 := some true
      treatedAsTaxResidentInForeignRegistrationStateArt234 := some false
      romaniaHasTreatyWithForeignRegistrationStateArt234_3 := none
      foreignEntityOperatesThroughRomanianPermanentEstablishmentArt234_4 := none
      foreignEntityPresentedTaxResidenceCertArt234_5 := none
      incomePaymentDay := some (ymd 2026 6 10)
      selectedIncomeSubjectToWithholdingAfterPermanentEstablishmentExclusionArt224_2 := some false
    }
    let noDttPassive := evalArt233And234TransparentAndForeignAssociations {
      entityType := .foreignLawAssociationArt234
      nonResidentParticipantCount := none
      residentParticipantCount := none
      designatedAssociateAppointedAndDutiesMetArt233_2 := none
      hasParticipantWithRomanianPermanentEstablishmentOrTaxableIncomeArt233_4_234_1 := none
      treatedAsTaxResidentInForeignRegistrationStateArt234 := some true
      romaniaHasTreatyWithForeignRegistrationStateArt234_3 := some false
      foreignEntityOperatesThroughRomanianPermanentEstablishmentArt234_4 := some false
      foreignEntityPresentedTaxResidenceCertArt234_5 := none
      incomePaymentDay := some (ymd 2026 6 10)
      selectedIncomeSubjectToWithholdingAfterPermanentEstablishmentExclusionArt224_2 := none
    }
    let pre2018 := evalArt235To237RepresentativeOfficeTaxAndCompliance {
      isAuthorizedRomanianRepOfficeOfForeignLegalPersonArt235 := some true
      lifecycleKind := .fullTaxYearExistingOfficeArt235_237_1
      taxYear := 2017
      establishmentDayArt237_2 := none
      maintainsRomanianStatutoryAccountingArt237_4 := some true
    }
    noDesig.taxTreatment = .nonCompliantMissingDesignatedAssociateArt233_2 ∧
    noDesig.designatedAssociateComplianceArt233_2 = .no ∧
    forPe.withholdingObligor = .noWithholdingForPermanentEstablishmentParticipantsDesignatedAssociateForNonPermanentEstablishmentArt224_2_233 ∧
    forPe.withholdingFilingAndPaymentDeadlineArt233_3 = .notApplicable ∧
    noDttPassive.withholdingObligor = .romanianIncomePayerArt224_1 ∧
    pre2018.officeTaxStatus = .pre2018HistoricalEurRegimeOutsideScope := by
  decide +kernel

/-- A non-genuine arrangement alone cannot trigger the two-part anti-abuse test. -/
theorem art229_2_no_contrary_purpose (f : Art229ExemptionFacts)
    (cat : f.exemptionCategory = .euParentSubsidiaryDividendsArt229_1_c)
    (purpose : f.contraryTaxAdvantageMainPurposeArt229_2 = some false)
    (core : f.euOrEeaEntityAndTaxConditionsMetArt229_1_c_c1 = some true)
    (share : f.directHoldingAtLeast10PctArt229_1_c = some true)
    (held : f.uninterruptedOneYearHoldingAtPaymentArt229_1_c = some true) :
    (evalArt229NonResidentExemptions f).isExemptFromWithholding = .yes := by
  cases h : f.arrangementGenuineCommercialReasonsArt229_2 with
  | none => simp [evalArt229NonResidentExemptions, cat, purpose, core, share, held, h, optAnd]
  | some g => cases g <;> simp [evalArt229NonResidentExemptions, cat, purpose, core, share, held, h, optAnd]

example :
    let settle := fun (gross : Rat) => evalArt226And227NetRegularizationAndPerformers
      ⟨.artistOrSportspersonIndividualArt227_1_3, .euMemberStateWithTreaty, none, none, some true,
       some true, ymd 2026 11 1, gross, some 0, some 100⟩
    (settle 1005).netBalancePayableOrNegativeRefundLei = .determined 0 ∧
    (settle (100501 / 100)).netBalancePayableOrNegativeRefundLei = .determined 1 ∧
    (settle 1005).appliedRegularizationBasis = .art227_3IndividualPerformerEitherRoute := by
  decide +kernel

example :
    let d := evalArt231And232AnnualD207AndTaxCertificate
      ⟨.annualD207FilingArt231, some 2026, some false, some false, none, none, none, some true⟩
    d.d207LegalBasis = .exemptIncomeD207Hg22 ∧ d.d207Deadline = .determined (ymd 2027 3 1) ∧
    (evalArt235To237RepresentativeOfficeTaxAndCompliance
      ⟨some true, .fullTaxYearExistingOfficeArt235_237_1, 2026, some (ymd 2026 7 1), none⟩).officeTaxStatus =
        .invalidInput := by
  decide +kernel

theorem art226_237_missing_facts_examples :
    (evalArt228NonTaxableIncomes
      ⟨.opcWithoutLegalPersonalityTransferArt228_1_a, none, none, none, none, none, none⟩).missingFacts =
      [.inputFact "f_opc_recognized_by_market_regulator_art228_1_a" []] ∧
    (evalArt231And232AnnualD207AndTaxCertificate
      ⟨.annualD207FilingArt231, none, some true, some false, none, none, none, none⟩).missingFacts =
      [.inputFact "f_income_year" []] ∧
    (evalArt235To237RepresentativeOfficeTaxAndCompliance
      ⟨some true, .fullTaxYearExistingOfficeArt235_237_1, 2026, none, none⟩).missingFacts =
      [.inputFact "f_maintains_romanian_statutory_accounting_art237_4" []] := by
  decide +kernel

end RoFiscal.Articles.Art226_237
