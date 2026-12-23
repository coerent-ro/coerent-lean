-- ABOUTME: Level 2 Gold formalization of Fiscal Code Art. 168(1)-(11) (Titlul V — CASS duty allocation, suspension-from-office CASS, Art. 157^4-157^9 bases with per-right pension deduplication, dated Art. 168(6^1) CIM floor, retroactive arrears/cumulative benefits, and Art. 168(11) foreign management CASS).
-- ABOUTME: Answers a month before the first stored minimum wage or CASS rate with beforeCoverage, and enforces the Law 141/2025 commencement dates and the OUG 54/2026 pension amount and period, OMF 1855/2022 non-filing fallback, prior-payment pension reconciliation, and typed Option outputs with zero false 0%/No defaults.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T06
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Articles.Art146
import RoFiscal.Parameters.Investment

namespace RoFiscal.Articles.Art168

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.Art146

/-!
## 1. Provenance Citations (29 Active Title V Statutory Nodes in `T06`)

Pins `Art. 156`, `Art. 157^1`, `Art. 157^2`, `Art. 157^4`-`157^9`, and all 20 active paragraphs of
`Art. 168` against `RoFiscal.Generated.CF.T06.tree` using their exact `normalize_v1` SHA-256 digests.
-/

/-- Active Title V (`T06`) statutory nodes pinned for Fiscal Code Art. 168. -/
def art168_cites : List Cite := [
  { art := 15600, para :=    0, textSha := 0xbbd241c913805fa045e475ec3165630e96a1ab8ad7df796c886ec8296ad097ca }, -- Art. 156 (10%)
  { art := 15701, para :=    0, textSha := 0xf432d2a0b6965436a5f628207840d0e5b715e19241a004563443589c2f4f9de7 }, -- Art. 157^1
  { art := 15702, para :=    0, textSha := 0xc47f02fb79b2a953c29137a512d68f87c063d04bd4272415d11ad13cfb3bc876 }, -- Art. 157^2
  { art := 15704, para :=    0, textSha := 0xf1a3a0f723e6d3cfc5aba54a402d9b9b56de0692c32e1ce6667e2b723f207c3e }, -- Art. 157^4
  { art := 15705, para :=    0, textSha := 0xe769206004f07a4922905e067378d2f3fb0b4783e19c15a1b6fe10dcdb2d77be }, -- Art. 157^5
  { art := 15706, para :=    0, textSha := 0x1024a6a098e59f7d093f4fbb5e09e74253a2401eaae1f8025c4f7523bc6b833f }, -- Art. 157^6
  { art := 15707, para :=    0, textSha := 0x3a9b693ff36eb2e89411ee6ba27520259421b891f57ff3a92d30a88ce4f56d98 }, -- Art. 157^7
  { art := 15708, para :=    0, textSha := 0x41b8786bc36326e7e0d352aa60db0d73e17a80eed2c4f60af21f6f62e5c300db }, -- Art. 157^8
  { art := 15709, para :=    0, textSha := 0x92648d3dbe91a096e9f2d8e27481090d4c872cc291fc0e9e38cc4de961bbb66d }, -- Art. 157^9
  { art := 16800, para :=  100, textSha := 0xd6fa0d88f9d8c6d8a87215a4991ccf7d9a2abd7c466f1c79d18695aa8ff6728e }, -- Art. 168(1)
  { art := 16800, para :=  101, textSha := 0x5db6826c5fbc607e20c42b3631bc0b8c145f537f9c0e0ef69256b8015559d901 }, -- Art. 168(1^1)
  { art := 16800, para :=  102, textSha := 0x5b2715c5f2c094796a78b67c186a371745c3156a96bfdda7f408ed33df3f93c0 }, -- Art. 168(1^2)
  { art := 16800, para :=  103, textSha := 0xb73d86f9a9e59cea0fbf26824db9a2eb31a17aba9ccec4484d822b7c4cb3aa63 }, -- Art. 168(1^3)
  { art := 16800, para :=  104, textSha := 0x4e13d7e8ede35da9a5b32036d44d284171bf921d6ac5fb3c07bad721a14422a0 }, -- Art. 168(1^4)
  { art := 16800, para :=  105, textSha := 0x022fd8ab78ea1f115055c12ad5624281812b5f95a1f9cdaa894ff4c5257e416d }, -- Art. 168(1^5)
  { art := 16800, para :=  106, textSha := 0x99036e9db0c3edceaaa2ca7e19187087968f632aecfa511845e3c5a59a585697 }, -- Art. 168(1^6)
  { art := 16800, para :=  200, textSha := 0xb3dd6df1b66789f9097c518f3ae3b0a9e6ac368ddb42d98e4d555e98a63447b6 }, -- Art. 168(2)
  { art := 16800, para :=  201, textSha := 0x6c9e4710a1e24391c1b81cf053cc884f4a81c736e81820d30c083a82fd26b37a }, -- Art. 168(2^1)
  { art := 16800, para :=  202, textSha := 0x1cc4da5709f4e9c924676b077abfa7582e22ae7b5dcc3072434315a60b08e6ba }, -- Art. 168(2^2)
  { art := 16800, para :=  203, textSha := 0x49883eb02115a21c4b947b2a59da6da284019a7ccbf884395082eedfbcec93ec }, -- Art. 168(2^3)
  { art := 16800, para :=  300, textSha := 0x0f2182cd72a874ba386c9671072e0895aa516d766f055b6b4a93e0482edf1c0f }, -- Art. 168(3)
  { art := 16800, para :=  400, textSha := 0xc055df98b2a562b6afcbc56ee6e86682cb29e9d23d7c0bd69abe0a81e589be29 }, -- Art. 168(4)
  { art := 16800, para :=  500, textSha := 0x9c01f68f350b57b616d657d7d20ad7e644ece4067dfc1b95013be0e108719356 }, -- Art. 168(5)
  { art := 16800, para :=  601, textSha := 0x6e08f2b1c0098f5e50e1a701a0db9d48bf1cca6ac594c6c99751e123cbad78b5 }, -- Art. 168(6^1)
  { art := 16800, para :=  700, textSha := 0xec9f8fcdb7aab4495356fd325d7ead6834cee62783b6159c77eae507bbc43d8b }, -- Art. 168(7)
  { art := 16800, para :=  702, textSha := 0x72baef0d2d1cd045115171940b1c106ad687bb8980aea2d904b48ba53ceda277 }, -- Art. 168(7^2)
  { art := 16800, para :=  800, textSha := 0xf070357f7d30925dec91b41be65fe163cd959c96d0cbc8d52d8593cd8b22ef0e }, -- Art. 168(8)
  { art := 16800, para := 1000, textSha := 0x96ab47df4d60bd95dd0020d2e5e2c77f6b05322784f7e9bc4b408ec722c31ab8 }, -- Art. 168(10)
  { art := 16800, para := 1100, textSha := 0x5ab7075aea11b0e110136e1d521f023e63fd6ac279a54ceccd50955ad3957a66 }  -- Art. 168(11)
]

theorem art168_cites_fresh :
    art168_cites.length = 29 ∧
    art168_cites.all citeMatchesT06 = true := by
  decide +kernel

theorem art168_cites_mutation_detected :
    art168_cites.all (fun c => !citeMatchesT06 { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Shared CASS Constants & Statutory Window Helpers
-/

/-- Art. 156: 10% standard CASS rate. -/
def art168StandardCassRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- The sum in bani that `Art. 157^6` deducts from each pension right of the month of `d`, read from its dated
    schedule: `3,000 lei` (`Legea nr. 141/2025 Art. II pct. 25`), and `3,500 lei` from January 2028
    (`OUG nr. 54/2026 Art. 10(1) pct. 5`, `Art. 69(3)`). `evalPensionCassApplies` says for which days CASS applies. -/
def pensionCassDeductionBani (d : Day) : Nat :=
  (RoFiscal.Parameters.Investment.pensionCassDeduction.stepOn d).value

/-- Whether CASS applies to pension income of the month of `d` (`Art. 155(1) lit. a^2)`, `Art. 157^6`), read from
    the schedule `pensionCassDeduction`:
    - before August 2025 it does not, because `Legea nr. 141/2025 Art. VII(3)` applies it to income from
      `2025-08-01`;
    - from August 2025 to December 2028 it does, under that paragraph up to `2027-12-31` and under
      `OUG nr. 54/2026 Art. 69(4)` for income "aferente perioadei cuprinse între 1 ianuarie 2028 și
      31 decembrie 2028". `Art. 10(1) pct. 6` repeals the exemption of `Art. 220^8(4)` on the day it would
      have started;
    - from January 2029 no stored act settles it, so the month waits for one (`pendingAct`). `Art. 69(4)` ends with
      2028, while `Art. 155(1) lit. a^2)` and `Art. 157^6` stay in the Code with no end date and no exemption
      is left. A pension that owes no CASS on either reading (`owesNoneEitherWay`) does not wait. -/
def evalPensionCassApplies (d : Day) (owesNoneEitherWay : Bool := false) : Verdict Bool :=
  let deduction := RoFiscal.Parameters.Investment.pensionCassDeduction
  match deduction.on d with
  | .beforeCoverage _ => .value false
  | .inForce _ _ => .value true
  | .pendingAct stop => if owesNoneEitherWay then .value false else .blocked (.pendingAct deduction.name stop)

/-- True for a day whose pension income a stored act subjects to CASS: `2025-08-01` to `2028-12-31`. -/
def isPensionCassApplicableOn (d : Day) : Bool :=
  evalPensionCassApplies d true == .value true

/-- The dates and amounts of `Art. 157^6` on both sides of each change. -/
theorem pension_cass_period_and_deduction :
    evalPensionCassApplies (ymd 2025 7 31) = .value false ∧
    evalPensionCassApplies (ymd 2025 8 1) = .value true ∧
    pensionCassDeductionBani (ymd 2025 8 1) = 300000 ∧
    evalPensionCassApplies (ymd 2027 12 31) = .value true ∧
    pensionCassDeductionBani (ymd 2027 12 31) = 300000 ∧
    evalPensionCassApplies (ymd 2028 1 1) = .value true ∧
    pensionCassDeductionBani (ymd 2028 1 1) = 350000 ∧
    evalPensionCassApplies (ymd 2028 12 31) = .value true ∧
    evalPensionCassApplies (ymd 2029 1 1) =
      .blocked (.pendingAct "pensionCassDeduction" (ymd 2029 1 1)) ∧
    evalPensionCassApplies (ymd 2029 1 1) true = .value false ∧
    [ymd 2025 7 31, ymd 2025 8 1, ymd 2028 12 31, ymd 2029 1 1].map isPensionCassApplicableOn =
      [false, true, true, false] := by
  decide +kernel

/-- The month's CASS rate of `Art. 156`, read from its dated schedule. A month that starts before the
    first stored step is answered with `beforeCoverage` and that step's first day. -/
def evalArt168CassRate (year month : Nat) : Verdict Rate :=
  RoFiscal.Parameters.Payroll.cassEmployeeRate.eval (ymd year month 1)

/-- Every stored step of the CASS rate of `Art. 156` equals `art168StandardCassRate`, the rate the rules
    of this module compute with. A step with another rate makes this fail, and the rules then need the
    rate of each month. -/
theorem art168_cass_rate_steps_match_standard_rate :
    RoFiscal.Parameters.Payroll.cassEmployeeRate.steps.all
      (fun step => step.value.toRat == art168StandardCassRate.toRat) = true := by
  decide +kernel

/-!
## 3. Art. 168(1), (1^3)-(1^6), (2)-(2^3), (3), (4), (8) — CASS Duty Allocation & Payment Deadlines
-/

/-- Payment/income arrangement governed by Art. 168(1), (1^3)-(1^6), (2)-(2^3), (3), (4), (8). -/
inductive Art168ArrangementKind where
  | domesticOrAssimilatedEmployer
  | pensionPayerArt153f3OrF7
  | anofmUnemploymentArt153f4LitJ
  | cnasOrAnofmMedicalLeaveArt153f4OrF5LitI
  | sendingUnitArt153f6Mission
  | anpisArt153f8LitKL
  | specialRightsPayerArt153f9LitM
  | foreignEmployerEuOrTreaty
  | foreignEmployerNonEuNonTreaty
  | thirdPartyViaRoEmployer
  | thirdPartyDirectByRoPayer
  | thirdPartyDirectByNonResidentPayer
deriving DecidableEq, Repr

/-- True iff `arr` is one of the three third-party routes under Art. 168(2^1)-(2^3). -/
def Art168ArrangementKind.isThirdParty : Art168ArrangementKind → Bool
  | .thirdPartyViaRoEmployer
  | .thirdPartyDirectByRoPayer
  | .thirdPartyDirectByNonResidentPayer => true
  | _ => false

/-- CASS-specific third-party item category (`Art. 168(2^1)` benefits vs `(2^3)` cash/in-kind income). -/
inductive Art168ThirdPartyItemKind where
  | notThirdParty
  | thirdPartyBenefit
  | thirdPartyEmploymentIncome
deriving DecidableEq, Repr

/-- CASS-specific qualifying relationship for third-party items (`Art. 168(2^1)-(2^3)`). -/
inductive Art168ThirdPartyRelationship where
  | notApplicableDirectPay
  | employmentContract
  | publicServiceRelation
  | secondmentAct
  | statutorySpecialStatus
  | contractualRelation
  | unrelatedNoQualifyingBasis
deriving DecidableEq, Repr

/-- CASS-specific employer residency category (no Art. 136 CAS references). -/
inductive Art168EmployerResidencyKind where
  | romanianResidentEmployer
  | foreignEuOrTreatyEmployer
  | foreignNonEuNonTreatyEmployer
  | notApplicableInstitutionalPayer
deriving DecidableEq, Repr

/-- CASS payment cadence under Art. 168 (includes inapplicable cadence where Art. 168 sets no separate payment date). -/
inductive Art168PaymentCadence where
  | monthly
  | quarterly
  | notApplicableNoSeparateArt168Deadline
deriving DecidableEq, Repr

/-- Statutory incidence and withholding characterization under Art. 168 and Law 141/2025 operational guidance. -/
inductive Art168IncidenceTreatment where
  | withheldAtSourceExpressInArt168
  | withheldByPayerUnderLaw141GuidanceNoExpressArt168Deadline
  | payerCalculatesAndPaysIncidenceNotStatedInArt168_1_4
  | individualSelfCalculatesAndPays
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Party responsible for calculating, withholding (where applicable), and paying CASS under Art. 168. -/
inductive Art168LiableParty where
  | employerOrAssimilatedPayer
  | pensionPayerArt153f3OrF7
  | anofmUnemploymentPayerArt153f4
  | medicalLeavePayerArt153f4OrF5
  | sendingUnitArt153f6
  | anpisArt153f8
  | specialRightsPayerArt153f9
  | romanianResidentThirdPartyPayer
  | individualEmployee
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for Art. 168(1), (1^3)-(1^6), (2)-(4), (8) CASS duty and deadline allocation. -/
inductive Art168DutyStatus where
  | determined
  | determinedNoSeparateArt168Deadline
  | determinedNominalOnlyOutsideCalendarRange
  | beforeProvisionEffectiveDate
  | outsideLaw141PensionCassWindow
  | outsideArt168ScopeNoRomanianCassDue
  | outsideThirdPartyScopeUnrelatedBenefit
  | unresolvedDirectThirdPartyNoAgreement
  | needsRomanianNexusAndLiabilityCheck
  | needsForeignEmployerPresenceCheck
  | needsAgreementConfirmation
  | needsEmployerElectionConfirmation
  | invalidElectionByIneligibleEmployer
  | incompatibleArrangementInputs
  | invalidReferenceMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt168CassDutyAndDeadline` (CASS-specific enums, zero CAS Art. 136 coupling). -/
structure Art168DutyFacts where
  arrangement : Art168ArrangementKind
  thirdPartyItem : Art168ThirdPartyItemKind
  thirdPartyRelationship : Art168ThirdPartyRelationship
  employerResidency : Art168EmployerResidencyKind
  romanianNexusAndCassDue : Option Bool
  foreignEmployerHasRoPresence : Option Bool
  cadence : Art168PaymentCadence
  agreementWithForeignEmployer : Option Bool
  employerElectsThirdPartyCass : Option Bool
  incomeYear : Nat
  incomeMonth : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt168CassDutyAndDeadline` with typed `Option` duty flags and explicit incidence treatment. -/
structure Art168DutyResult where
  status : Art168DutyStatus
  liableParty : Art168LiableParty
  incidenceTreatment : Art168IncidenceTreatment
  withholdsAtSource : Option Bool
  payerCalculatesAndPays : Option Bool
  employerElectionApplied : Option Bool
  thirdPartyIncomeExtensionApplied : Option Bool
  effectiveCadence : Option Art168PaymentCadence
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art168DutyMissingFacts (st : Art168DutyStatus) : List FactKey :=
  match st with
  | .needsRomanianNexusAndLiabilityCheck => [.inputFact "f_romanian_nexus_and_cass_due" []]
  | .needsForeignEmployerPresenceCheck => [.inputFact "f_foreign_employer_has_ro_presence" []]
  | .needsAgreementConfirmation => [.inputFact "f_agreement_with_foreign_employer" []]
  | .needsEmployerElectionConfirmation => [.inputFact "f_employer_elects_third_party_cass" []]
  | _ => []

/-- Art. 168(1), (1^3)-(1^6), (2), (2^1)-(2^3), (3), (4), (8): Allocate CASS calculation, withholding,
    and payment duties with the statutory commencement gates inside coverage:
    - A month before the first stored CASS rate of `Art. 156` is answered with `beforeCoverage`;
    - `(1^3)` unemployment, `(1^5)` ANPIS `k/l`, `(1^6)` six-act `f^9` `m` from `2025-08` (Law 141/2025);
    - `(1)` pension payers restricted to `2025-08..2028-12` (`Legea nr. 141/2025 Art. VII(3)`, `OUG nr. 54/2026
      Art. 69(4)`); a later month waits for an act, unless CASS is stated not to be due;
    - Express Art. 168 25th payment dates emitted ONLY where Art. 168 itself prescribes them (`(1)`, `(1^3)`,
      `(2)/(8)`, `(3)`, `(4)`), leaving `(1^4)-(1^6)` and generic third-party routes without an invented date
      (Art. 169 governs D112 filing separately);
    - Refers unresolved `168(2^1)(b)` direct RO third-party benefit with EU/treaty employer lacking an agreement. -/
def evalArt168CassDutyAndDeadline (f : Art168DutyFacts) : Verdict Art168DutyResult :=
  let noResult (st : Art168DutyStatus) (party : Art168LiableParty := .unresolved)
      (inc : Art168IncidenceTreatment := .unresolved) : Art168DutyResult := {
    status := st
    liableParty := party
    incidenceTreatment := inc
    withholdsAtSource := none
    payerCalculatesAndPays := none
    employerElectionApplied := none
    thirdPartyIncomeExtensionApplied := none
    effectiveCadence := none
    nominalDueDay := none
    adjustedDueDay := none
    missingFacts := art168DutyMissingFacts st
  }
  let okDue (party : Art168LiableParty) (inc : Art168IncidenceTreatment)
      (withholdsOpt : Option Bool) (calcPay elected : Bool)
      (effCad : Art168PaymentCadence) (dueY dueM : Nat) (nomDay : Day) : Art168DutyResult :=
    let adj := adjustedDue25 dueY dueM
    let st : Art168DutyStatus :=
      match adj with
      | some _ => .determined
      | none => .determinedNominalOnlyOutsideCalendarRange
    let tpExt : Bool :=
      f.arrangement.isThirdParty && (f.thirdPartyItem == .thirdPartyEmploymentIncome)
    { status := st
      liableParty := party
      incidenceTreatment := inc
      withholdsAtSource := withholdsOpt
      payerCalculatesAndPays := some calcPay
      employerElectionApplied := some elected
      thirdPartyIncomeExtensionApplied := some tpExt
      effectiveCadence := some effCad
      nominalDueDay := some nomDay
      adjustedDueDay := adj
      missingFacts := [] }
  let okNoArt168Due (party : Art168LiableParty) (inc : Art168IncidenceTreatment)
      (withholdsOpt : Option Bool) (elected : Bool := false) : Art168DutyResult :=
    let tpExt : Bool :=
      f.arrangement.isThirdParty && (f.thirdPartyItem == .thirdPartyEmploymentIncome)
    { status := .determinedNoSeparateArt168Deadline
      liableParty := party
      incidenceTreatment := inc
      withholdsAtSource := withholdsOpt
      payerCalculatesAndPays := some true
      employerElectionApplied := some elected
      thirdPartyIncomeExtensionApplied := some tpExt
      effectiveCadence := some .notApplicableNoSeparateArt168Deadline
      nominalDueDay := none
      adjustedDueDay := none
      missingFacts := [] }
  match nominalDue25 f.incomeYear f.incomeMonth false, nominalDue25 f.incomeYear f.incomeMonth true with
  | none, _ | _, none => .value (noResult .invalidReferenceMonth)
  | some (mY, mM, mNom), some (qY, qM, qNom) =>
      Core.Verdict.bind (evalArt168CassRate f.incomeYear f.incomeMonth) fun _ =>
      Core.Verdict.bind
        (if f.arrangement == .pensionPayerArt153f3OrF7 then
          evalPensionCassApplies (ymd f.incomeYear f.incomeMonth 1) (f.romanianNexusAndCassDue == some false)
        else .value true) fun pensionCassApplies =>
      .value <|
      let incompatibleItemRel : Bool :=
        if f.arrangement.isThirdParty then
          f.thirdPartyItem == .notThirdParty || f.thirdPartyRelationship == .notApplicableDirectPay
        else
          f.thirdPartyItem != .notThirdParty || f.thirdPartyRelationship != .notApplicableDirectPay
      let incompatibleResidency : Bool :=
        match f.arrangement with
        | .domesticOrAssimilatedEmployer | .thirdPartyViaRoEmployer =>
            f.employerResidency != .romanianResidentEmployer
        | .foreignEmployerEuOrTreaty =>
            f.employerResidency != .foreignEuOrTreatyEmployer
        | .foreignEmployerNonEuNonTreaty =>
            f.employerResidency != .foreignNonEuNonTreatyEmployer
        | .pensionPayerArt153f3OrF7
        | .anofmUnemploymentArt153f4LitJ
        | .cnasOrAnofmMedicalLeaveArt153f4OrF5LitI
        | .sendingUnitArt153f6Mission
        | .anpisArt153f8LitKL
        | .specialRightsPayerArt153f9LitM =>
            f.employerResidency != .notApplicableInstitutionalPayer
        | .thirdPartyDirectByRoPayer | .thirdPartyDirectByNonResidentPayer =>
            f.employerResidency == .notApplicableInstitutionalPayer
      let incompatibleElection : Bool :=
        f.employerElectsThirdPartyCass == some true &&
        f.arrangement != .thirdPartyDirectByNonResidentPayer
      let incompatibleCadence : Bool :=
        match f.arrangement with
        | .domesticOrAssimilatedEmployer =>
            f.cadence == .notApplicableNoSeparateArt168Deadline
        | .pensionPayerArt153f3OrF7
        | .anofmUnemploymentArt153f4LitJ
        | .cnasOrAnofmMedicalLeaveArt153f4OrF5LitI
        | .foreignEmployerNonEuNonTreaty
        | .foreignEmployerEuOrTreaty =>
            f.cadence != .monthly
        | .sendingUnitArt153f6Mission
        | .anpisArt153f8LitKL
        | .specialRightsPayerArt153f9LitM
        | .thirdPartyViaRoEmployer
        | .thirdPartyDirectByNonResidentPayer =>
            f.cadence != .notApplicableNoSeparateArt168Deadline
        | .thirdPartyDirectByRoPayer =>
            f.cadence == .quarterly
      if incompatibleItemRel || incompatibleResidency || incompatibleElection || incompatibleCadence then
        noResult .incompatibleArrangementInputs
      else
        let ym : Nat := f.incomeYear * 12 + f.incomeMonth
        -- Date commencement gates ALWAYS run before generic liability flags so dates cannot be overridden!
        let dateGate : Option (Art168DutyStatus × Art168LiableParty × Art168IncidenceTreatment) :=
          match f.arrangement with
          | .pensionPayerArt153f3OrF7 =>
              if !pensionCassApplies then
                some (.outsideLaw141PensionCassWindow, .notApplicable, .notApplicable)
              else none
          | .anofmUnemploymentArt153f4LitJ
          | .anpisArt153f8LitKL
          | .specialRightsPayerArt153f9LitM =>
              if ym < 2025 * 12 + 8 then -- statutory-date: Legea nr. 141/2025 Art. II pct. 13, Art. VII(1)(e) (Art. 168)
                some (.beforeProvisionEffectiveDate, .notApplicable, .notApplicable)
              else none
          | .cnasOrAnofmMedicalLeaveArt153f4OrF5LitI
          | .sendingUnitArt153f6Mission
          | .thirdPartyViaRoEmployer
          | .thirdPartyDirectByRoPayer
          | .thirdPartyDirectByNonResidentPayer
          | .domesticOrAssimilatedEmployer
          | .foreignEmployerEuOrTreaty
          | .foreignEmployerNonEuNonTreaty => none
        match dateGate with
        | some (st, lp, inc) => noResult st lp inc
        | none =>
            if f.arrangement.isThirdParty && f.thirdPartyRelationship == .unrelatedNoQualifyingBasis then
              noResult .outsideThirdPartyScopeUnrelatedBenefit .notApplicable .notApplicable
            else
              match f.romanianNexusAndCassDue with
              | some false => noResult .outsideArt168ScopeNoRomanianCassDue .notApplicable .notApplicable
              | none => noResult .needsRomanianNexusAndLiabilityCheck
              | some true =>
                  match f.arrangement with
                  | .domesticOrAssimilatedEmployer =>
                      match f.cadence with
                      | .monthly =>
                          okDue .employerOrAssimilatedPayer .withheldAtSourceExpressInArt168 (some true) true false .monthly mY mM mNom
                      | .quarterly =>
                          okDue .employerOrAssimilatedPayer .withheldAtSourceExpressInArt168 (some true) true false .quarterly qY qM qNom
                      | .notApplicableNoSeparateArt168Deadline => noResult .incompatibleArrangementInputs
                  | .pensionPayerArt153f3OrF7 =>
                      -- Art. 168(1) & (3): pension payers calculate, withhold at source, and pay by 25th (2025-08..2028-12).
                      okDue .pensionPayerArt153f3OrF7 .withheldAtSourceExpressInArt168 (some true) true false .monthly mY mM mNom
                  | .anofmUnemploymentArt153f4LitJ =>
                      -- Art. 168(1^3) & (3): ANOFM calculates, withholds at source, and pays by 25th (from 2025-08).
                      okDue .anofmUnemploymentPayerArt153f4 .withheldAtSourceExpressInArt168 (some true) true false .monthly mY mM mNom
                  | .cnasOrAnofmMedicalLeaveArt153f4OrF5LitI =>
                      -- Art. 168(1^3) & (3): CNAS/ANOFM calculates, withholds at source, and pays by 25th (codes 01/07/10).
                      okDue .medicalLeavePayerArt153f4OrF5 .withheldAtSourceExpressInArt168 (some true) true false .monthly mY mM mNom
                  | .sendingUnitArt153f6Mission =>
                      -- Art. 168(1^4): sending unit calculates and pays; incidence not stated as withholding & no separate (3) date.
                      okNoArt168Due .sendingUnitArt153f6 .payerCalculatesAndPaysIncidenceNotStatedInArt168_1_4 none
                  | .anpisArt153f8LitKL =>
                      -- Art. 168(1^5): ANPIS calculates & pays (ANAF Law 141/2025 & AJPIS guidance confirm withholding; Art. 169 governs D112).
                      okNoArt168Due .anpisArt153f8 .withheldByPayerUnderLaw141GuidanceNoExpressArt168Deadline (some true)
                  | .specialRightsPayerArt153f9LitM =>
                      -- Art. 168(1^6): designated six-act payers calculate & pay (ANAF Law 141/2025 guidance confirms withholding; Art. 169 governs D112).
                      okNoArt168Due .specialRightsPayerArt153f9 .withheldByPayerUnderLaw141GuidanceNoExpressArt168Deadline (some true)
                  | .foreignEmployerNonEuNonTreaty =>
                      -- Art. 168(2) & (8): individual self-calculates under (5) and pays monthly by 25th.
                      okDue .individualEmployee .individualSelfCalculatesAndPays none true false .monthly mY mM mNom
                  | .foreignEmployerEuOrTreaty =>
                      -- Art. 168(4): requires NO RO seat, PE, or representative office AND an agreement.
                      match f.foreignEmployerHasRoPresence with
                      | none => noResult .needsForeignEmployerPresenceCheck
                      | some true =>
                          okDue .employerOrAssimilatedPayer .withheldAtSourceExpressInArt168 (some true) true false .monthly mY mM mNom
                      | some false =>
                          match f.agreementWithForeignEmployer with
                          | none => noResult .needsAgreementConfirmation
                          | some true =>
                              okDue .individualEmployee .individualSelfCalculatesAndPays none true false .monthly mY mM mNom
                          | some false =>
                              okDue .employerOrAssimilatedPayer .withheldAtSourceExpressInArt168 (some true) true false .monthly mY mM mNom
                  | .thirdPartyViaRoEmployer =>
                      -- Art. 168(2^1)(a): Romanian employer calculates, withholds, and pays; no separate Art. 168(3) date (Art. 169 governs D112).
                      okNoArt168Due .employerOrAssimilatedPayer .withheldAtSourceExpressInArt168 (some true)
                  | .thirdPartyDirectByRoPayer =>
                      if f.employerResidency == .foreignEuOrTreatyEmployer &&
                         f.thirdPartyRelationship == .employmentContract then
                        match f.foreignEmployerHasRoPresence with
                        | none => noResult .needsForeignEmployerPresenceCheck
                        | some true =>
                            if f.cadence != .notApplicableNoSeparateArt168Deadline then
                              noResult .incompatibleArrangementInputs
                            else
                              okNoArt168Due .romanianResidentThirdPartyPayer .withheldAtSourceExpressInArt168 (some true)
                        | some false =>
                            match f.agreementWithForeignEmployer with
                            | none => noResult .needsAgreementConfirmation
                            | some true =>
                                -- Art. 168(4) expressly applies and prescribes the monthly 25th payment date!
                                okDue .individualEmployee .individualSelfCalculatesAndPays none true false .monthly mY mM mNom
                            | some false =>
                                -- Art. 168(2^1)(b)/(4) do not establish that the foreign employer withholds a separate direct RO third-party benefit absent agreement!
                                noResult .unresolvedDirectThirdPartyNoAgreement
                      else
                        if f.cadence != .notApplicableNoSeparateArt168Deadline then
                          noResult .incompatibleArrangementInputs
                        else
                          okNoArt168Due .romanianResidentThirdPartyPayer .withheldAtSourceExpressInArt168 (some true)
                  | .thirdPartyDirectByNonResidentPayer =>
                      let eligible : Bool :=
                        f.employerResidency == .romanianResidentEmployer ||
                        f.employerResidency == .foreignEuOrTreatyEmployer
                      if !eligible then
                        match f.employerElectsThirdPartyCass with
                        | some true => noResult .invalidElectionByIneligibleEmployer
                        | _ => okNoArt168Due .individualEmployee .individualSelfCalculatesAndPays none false
                      else
                        match f.employerElectsThirdPartyCass with
                        | none => noResult .needsEmployerElectionConfirmation
                        | some true => okNoArt168Due .employerOrAssimilatedPayer .withheldAtSourceExpressInArt168 (some true) true
                        | some false => okNoArt168Due .individualEmployee .individualSelfCalculatesAndPays none false

/-!
## 4. Art. 168(1^1), (1^2), (5) & Art. 157^1 — Suspension from Office CASS
-/

/-- Eligible work relationship for Art. 168(1^1) suspension-from-office CASS (`art. 153(1) lit. f^1)`). -/
inductive Art168SuspensionRelation where
  | employmentContract
  | publicServiceRelation
  | statutorySpecialStatus
  | otherNotCovered
deriving DecidableEq, Repr

/-- Outcome status for Art. 168(1^1)-(1^2) suspension-from-office CASS. -/
inductive Art168SuspensionStatus where
  | calculated
  | calculatedNominalOnlyOutsideCalendarRange
  | notApplicableSalaryIncomeRealized
  | notApplicableNotSuspended
  | outsideScopeNotLegalEntityOrRelation
  | needsSuspensionConfirmation
  | needsNoSalaryIncomeConfirmation
  | invalidReferenceMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt168SuspensionFromOfficeCass` (Art. 168(1^1)-(1^2) & Art. 157^1). -/
structure Art168SuspensionFacts where
  payerIsLegalEntityEmployer : Bool
  employmentRelation : Art168SuspensionRelation
  lawfullySuspendedFromOffice : Option Bool
  realizedSalaryIncomeInMonth : Option Bool
  incomeYear : Nat
  incomeMonth : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt168SuspensionFromOfficeCass`: 10% of the full statutory gross minimum wage
    in force during the suspension month (Art. 157^1), payable by the 25th of the following month. -/
structure Art168SuspensionResult where
  status : Art168SuspensionStatus
  appliesUnderArt168_1_2 : Option Bool
  cassRatePct : Option Nat
  monthlyCassBaseBani : Option Nat
  cassDueExactBani : Option Rat
  cassDueRoundedBani : Option Bani
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art168SuspensionMissingFacts (st : Art168SuspensionStatus) : List FactKey :=
  match st with
  | .needsSuspensionConfirmation => [.inputFact "f_lawfully_suspended_from_office" []]
  | .needsNoSalaryIncomeConfirmation => [.inputFact "f_realized_salary_income_in_month" []]
  | _ => []

/-- Art. 168(1^1), (1^2), (5) & Art. 157^1:
    - Reads the gross minimum wage of the month FIRST, so a month before the first stored wage is answered
      with `beforeCoverage` and never certifies `appliesUnderArt168_1_2 = some true` or `cassRatePct = some 10`;
    - Short-circuits the Art. 168(1^2) salary/salary-assimilated income veto (`realizedSalaryIncomeInMonth = some true`)
      even when `lawfullySuspendedFromOffice = none`;
    - Computes 10% CASS on the full national gross minimum wage (`4,050 lei` in 2025-H1 2026; `4,325 lei` from H2 2026),
      payable by the 25th inclusive of the following month. -/
def evalArt168SuspensionFromOfficeCass (f : Art168SuspensionFacts) : Verdict Art168SuspensionResult :=
  let noRes (st : Art168SuspensionStatus) (appliesOpt : Option Bool := none)
      (rateOpt : Option Nat := none) : Verdict Art168SuspensionResult := .value {
    status := st
    appliesUnderArt168_1_2 := appliesOpt
    cassRatePct := rateOpt
    monthlyCassBaseBani := none
    cassDueExactBani := none
    cassDueRoundedBani := none
    nominalDueDay := none
    adjustedDueDay := none
    missingFacts := art168SuspensionMissingFacts st
  }
  match nominalDue25 f.incomeYear f.incomeMonth false with
  | none => noRes .invalidReferenceMonth
  | some (dueY, dueM, nomDay) =>
      Core.Verdict.bind (evalStatutoryFloorParams f.incomeYear f.incomeMonth) fun (minWageBani, _) =>
      if !f.payerIsLegalEntityEmployer || f.employmentRelation == .otherNotCovered then
        noRes .outsideScopeNotLegalEntityOrRelation (some false) none
      -- Art. 168(1^2) decisive negative veto: salary or salary-assimilated income disables (1^1) even if suspension is unknown!
      else if f.realizedSalaryIncomeInMonth == some true then
        noRes .notApplicableSalaryIncomeRealized (some false) none
      else
        match f.lawfullySuspendedFromOffice with
        | none => noRes .needsSuspensionConfirmation none none
        | some false => noRes .notApplicableNotSuspended (some false) none
        | some true =>
            match f.realizedSalaryIncomeInMonth with
            | none => noRes .needsNoSalaryIncomeConfirmation none none
            | some true => noRes .notApplicableSalaryIncomeRealized (some false) none
            | some false =>
                    let cassExact : Rat := art168StandardCassRate.exactBani (minWageBani : Bani)
                    let adj := adjustedDue25 dueY dueM
                    let st : Art168SuspensionStatus :=
                      match adj with
                      | some _ => .calculated
                      | none => .calculatedNominalOnlyOutsideCalendarRange
                    .value {
                      status := st
                      appliesUnderArt168_1_2 := some true
                      cassRatePct := some 10
                      monthlyCassBaseBani := some minWageBani
                      cassDueExactBani := some cassExact
                      cassDueRoundedBani := some (roundHalfUpRat cassExact)
                      nominalDueDay := some nomDay
                      adjustedDueDay := adj
                      missingFacts := []
                    }

/-!
## 5. Art. 168(5) & Arts. 156, 157^4-157^9 — Monthly 10% CASS on Enumerated Institutional & Pension Bases
-/

/-- Enumerated monthly CASS base category under Art. 168(5) & Arts. 157^4-157^9.
    `medicalLeaveAllowanceArt157_4_CnasOrAnofm` is kept code-neutral so excluded codes (e.g. code 08) can be
    evaluated without pre-declaring them codes 01/07/10. -/
inductive Art168SpecialBaseKind where
  | unemploymentAllowanceArt157_4_Anofm
  | medicalLeaveAllowanceArt157_4_CnasOrAnofm
  | permanentMissionSalaryArt157_5
  | pensionIncomeArt157_6
  | adoptionOrChildcareAllowanceArt157_7
  | inclusionOrFamilyAidArt157_8
  | specialRightsSixActsArt157_9
deriving DecidableEq, Repr

/-- Medical leave certificate code for Art. 155(1)(i) / OUG 158/2005 (only codes 01, 07, 10 are subject to CASS). -/
inductive Art168MedicalLeaveCode where
  | notApplicableNonMedicalLeave
  | code01OrdinaryIllness
  | code07Quarantine
  | code10ReducedWorkTime
  | otherCodeExcludedFromCass
deriving DecidableEq, Repr

/-- One monthly income right/row under Art. 168(5). Rows sharing `rightId` within the same month
    are merged BEFORE applying Art. 157^6's per-right pension deduction! -/
structure Art168MonthlyRightItem where
  rightId : Nat
  monthlyGrossBani : Nat
deriving DecidableEq, Repr

/-- Merge rows sharing `rightId` before applying Art. 157^6's deduction per pension right. -/
def mergeRightRow (acc : List Art168MonthlyRightItem) (row : Art168MonthlyRightItem) :
    List Art168MonthlyRightItem :=
  match acc with
  | [] => [row]
  | h :: t =>
      if h.rightId == row.rightId then
        { h with monthlyGrossBani := h.monthlyGrossBani + row.monthlyGrossBani } :: t
      else
        h :: mergeRightRow t row

/-- Aggregate all rows sharing `rightId` in the reference month. -/
def aggregateRightsById (xs : List Art168MonthlyRightItem) : List Art168MonthlyRightItem :=
  xs.foldl mergeRightRow []

/-- Outcome status for `evalArt168SpecialBaseCass`. -/
inductive Art168SpecialBaseStatus where
  | calculated
  | beforeLaw141EffectiveDate
  | exemptPensionOutsideLaw141Window
  | exemptMedicalLeaveCodeOutsideArt155_1_i
  | outsideScopeNotCassLiable
  | needsCassLiabilityConfirmation
  | needsMedicalLeaveCodeConfirmation
  | incompatibleBaseInputs
  | invalidEmptyRights
  | invalidReferenceMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt168SpecialBaseCass` (Art. 168(5) & Arts. 157^4-157^9). -/
structure Art168SpecialBaseFacts where
  baseKind : Art168SpecialBaseKind
  medicalLeaveCode : Option Art168MedicalLeaveCode
  incomeYear : Nat
  incomeMonth : Nat
  cassLiabilityConfirmed : Option Bool
  items : List Art168MonthlyRightItem
deriving DecidableEq, Repr

/-- Result for `evalArt168SpecialBaseCass`.
    Note on rounding: for pension paths (`Art. 157^6`), `totalCassDueRoundedBani` is explicitly `none`
    pending statutory tie-rule resolution (exact bani match `CapitalGains` without conflicting `.50` ties). -/
structure Art168SpecialBaseResult where
  status : Art168SpecialBaseStatus
  cassRatePct : Option Nat
  distinctRightsCount : Nat
  totalGrossBani : Option Nat
  totalTaxableCassBaseBani : Option Nat
  totalCassDueExactBani : Option Rat
  totalCassDueRoundedBani : Option Bani
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art168SpecialBaseMissingFacts (st : Art168SpecialBaseStatus) : List FactKey :=
  match st with
  | .needsMedicalLeaveCodeConfirmation => [.inputFact "f_medical_leave_code" []]
  | .needsCassLiabilityConfirmation => [.inputFact "f_cass_liability_confirmed" []]
  | _ => []

/-- Art. 168(5) & Arts. 156, 157^4-157^9: Compute 10% monthly CASS across all enumerated monthly bases
    with exact commencement gates (`2024-04` for OUG 34/2024 medical leave codes 01/07/10 and OUG 26/2024
    permanent missions; `2025-08` for Law 141/2025 unemployment, ANPIS k/l, six-act f^9 m, and pensions through
    `2028-12`), medical leave code 01/07/10 vs excluded code (e.g. 08) gating, per-`rightId` merging before
    Art. 157^6's deduction (`3,000 lei`, `3,500 lei` from `2028-01`), NO invented `0%` rate on exemption, and omitted
    tie-rounding on pensions. A pension month from `2029-01` waits for an act (`evalPensionCassApplies`), unless
    the CASS liability is stated not to exist. -/
def evalArt168SpecialBaseCass (f : Art168SpecialBaseFacts) : Verdict Art168SpecialBaseResult :=
  let merged := aggregateRightsById f.items
  let noRes (st : Art168SpecialBaseStatus) (rateOpt : Option Nat := none) : Art168SpecialBaseResult := {
    status := st
    cassRatePct := rateOpt
    distinctRightsCount := merged.length
    totalGrossBani := none
    totalTaxableCassBaseBani := none
    totalCassDueExactBani := none
    totalCassDueRoundedBani := none
    missingFacts := art168SpecialBaseMissingFacts st
  }
  if f.incomeMonth < 1 || f.incomeMonth > 12 then
    .value (noRes .invalidReferenceMonth)
  else
    Core.Verdict.bind (evalArt168CassRate f.incomeYear f.incomeMonth) fun _ =>
    let monthStart : Day := ymd f.incomeYear f.incomeMonth 1
    Core.Verdict.bind
      (if f.baseKind == .pensionIncomeArt157_6 then
        evalPensionCassApplies monthStart (f.cassLiabilityConfirmed == some false)
      else .value true) fun pensionCassApplies =>
    .value <|
  if merged.isEmpty then
    noRes .invalidEmptyRights
  else
    let ym : Nat := f.incomeYear * 12 + f.incomeMonth
    -- Validate medicalLeaveCode compatibility
    let badCode : Bool :=
      match f.baseKind, f.medicalLeaveCode with
      | .medicalLeaveAllowanceArt157_4_CnasOrAnofm, some .notApplicableNonMedicalLeave => true
      | .medicalLeaveAllowanceArt157_4_CnasOrAnofm, _ => false
      | _, none | _, some .notApplicableNonMedicalLeave => false
      | _, some _ => true
    if badCode then
      noRes .incompatibleBaseInputs
    else
      -- Statutory commencement gates BEFORE generic cassLiabilityConfirmed!
      let totGross : Nat := merged.foldl (fun acc r => acc + r.monthlyGrossBani) 0
      match f.baseKind with
      | .unemploymentAllowanceArt157_4_Anofm
      | .adoptionOrChildcareAllowanceArt157_7
      | .inclusionOrFamilyAidArt157_8
      | .specialRightsSixActsArt157_9 =>
          if ym < 2025 * 12 + 8 then -- statutory-date: Legea nr. 141/2025 Art. II pct. 13, Art. VII(1)(e) (Art. 168)
            noRes .beforeLaw141EffectiveDate
          else
            match f.cassLiabilityConfirmed with
            | none => noRes .needsCassLiabilityConfirmation
            | some false => noRes .outsideScopeNotCassLiable
            | some true =>
                let cassExact : Rat := art168StandardCassRate.exactBani (totGross : Bani)
                { status := .calculated
                  cassRatePct := some 10
                  distinctRightsCount := merged.length
                  totalGrossBani := some totGross
                  totalTaxableCassBaseBani := some totGross
                  totalCassDueExactBani := some cassExact
                  totalCassDueRoundedBani := some (roundHalfUpRat cassExact)
                  missingFacts := [] }
      | .permanentMissionSalaryArt157_5 =>
            match f.cassLiabilityConfirmed with
            | none => noRes .needsCassLiabilityConfirmation
            | some false => noRes .outsideScopeNotCassLiable
            | some true =>
                let cassExact : Rat := art168StandardCassRate.exactBani (totGross : Bani)
                { status := .calculated
                  cassRatePct := some 10
                  distinctRightsCount := merged.length
                  totalGrossBani := some totGross
                  totalTaxableCassBaseBani := some totGross
                  totalCassDueExactBani := some cassExact
                  totalCassDueRoundedBani := some (roundHalfUpRat cassExact)
                  missingFacts := [] }
      | .medicalLeaveAllowanceArt157_4_CnasOrAnofm =>
            match f.medicalLeaveCode with
            | none => noRes .needsMedicalLeaveCodeConfirmation
            | some .notApplicableNonMedicalLeave => noRes .incompatibleBaseInputs
            | some .otherCodeExcludedFromCass =>
                { status := .exemptMedicalLeaveCodeOutsideArt155_1_i
                  cassRatePct := none
                  distinctRightsCount := merged.length
                  totalGrossBani := some totGross
                  totalTaxableCassBaseBani := some 0
                  totalCassDueExactBani := some 0
                  totalCassDueRoundedBani := some 0
                  missingFacts := [] }
            | some .code01OrdinaryIllness | some .code07Quarantine | some .code10ReducedWorkTime =>
                match f.cassLiabilityConfirmed with
                | none => noRes .needsCassLiabilityConfirmation
                | some false => noRes .outsideScopeNotCassLiable
                | some true =>
                    let cassExact : Rat := art168StandardCassRate.exactBani (totGross : Bani)
                    { status := .calculated
                      cassRatePct := some 10
                      distinctRightsCount := merged.length
                      totalGrossBani := some totGross
                      totalTaxableCassBaseBani := some totGross
                      totalCassDueExactBani := some cassExact
                      totalCassDueRoundedBani := some (roundHalfUpRat cassExact)
                      missingFacts := [] }
      | .pensionIncomeArt157_6 =>
          if !pensionCassApplies then
            { status := .exemptPensionOutsideLaw141Window
              cassRatePct := none
              distinctRightsCount := merged.length
              totalGrossBani := some totGross
              totalTaxableCassBaseBani := some 0
              totalCassDueExactBani := some 0
              totalCassDueRoundedBani := none
              missingFacts := [] }
          else
            match f.cassLiabilityConfirmed with
            | none => noRes .needsCassLiabilityConfirmation
            | some false => noRes .outsideScopeNotCassLiable
            | some true =>
                let deduction : Nat := pensionCassDeductionBani monthStart
                let taxableOf (r : Art168MonthlyRightItem) : Nat :=
                  if r.monthlyGrossBani ≤ deduction then 0
                  else r.monthlyGrossBani - deduction
                let totTaxable : Nat := merged.foldl (fun acc r => acc + taxableOf r) 0
                let cassExact : Rat := art168StandardCassRate.exactBani (totTaxable : Bani)
                { status := .calculated
                  cassRatePct := some 10
                  distinctRightsCount := merged.length
                  totalGrossBani := some totGross
                  totalTaxableCassBaseBani := some totTaxable
                  totalCassDueExactBani := some cassExact
                  -- Omitted on pension paths to avoid conflicting with CapitalGains Art. 66 .50 tie-rounding!
                  totalCassDueRoundedBani := none
                  missingFacts := [] }

/-!
## 6. Art. 168(6^1) — Dated CIM CASS Minimum-Base Floor (Art. 146(5^6)-(5^9) & OMF 1855/2022 at 10%)
-/

/-- Inputs for `evalArt168FloorAndExemptions` (Art. 168(6^1) applying Art. 146(5^6)-(5^9) at 10% CASS). -/
structure Art168FloorFacts where
  isEmploymentContract : Bool
  exemptFromCassArt154 : Bool
  incomeYear : Nat
  incomeMonth : Nat
  totalWorkingDays : Nat
  activeWorkingDays : Nat
  actualMonthlyCassBaseBani : Nat
  exemptionGround : Art146FloorExemptionGround
  ageLimitTiming : Art146AgeLimitTiming
  specialOrNonIntegratedPension : Option Bool
  cumulativeEmploymentContractBaseBani : Option Nat
  supportingDocsProvided : Option Bool
  /-- Working days of the month on which at least one of the employment contracts was active
      (`Art146.compareSummedBase`), asked only when the summed base does not decide without it. -/
  employmentContractsActiveWorkingDays : Option Nat := none
deriving DecidableEq, Repr

/-- Outcome status for `evalArt168FloorAndExemptions`. -/
inductive Art168FloorStatus where
  | floorApplied
  | floorAppliedNonFilingFallbackOmf1855
  | aboveFloorNoTopUpDue
  | exemptFromFloor
  | exemptFromCassUnderArt154
  | notSubjectNonEmploymentContract
  | birthdayMonthAgeLimitOpen
  | pendingSupportingDocumentsProof
  | needsSupportingDocsConfirmation
  | needsMinisterialOrderProcedure
  | needsContractsActiveWorkingDays
  | invalidFloorInputs
deriving DecidableEq, Repr

/-- Result for `evalArt168FloorAndExemptions` (10% CASS floor with D112 rounding aligned to `Payslip`). -/
structure Art168FloorResult where
  status : Art168FloorStatus
  employerMustRequestDocs : Bool
  ministerialOrderProcedureApplies : Bool
  statutoryMinimumWageBani : Option Nat
  statutoryFloorReductionBani : Option Nat
  proratedFloorBaseBani : Option Rat
  minCassFloorExactBani : Option Rat
  actualEmployeeCassExactBani : Option Rat
  employerCassTopUpExactBani : Option Rat
  employerCassTopUpD112RoundedBani : Option Bani
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art168FloorMissingFacts (f : Art168FloorFacts) (st : Art168FloorStatus) : List FactKey :=
  match st with
  | .needsSupportingDocsConfirmation =>
      let m0 := if f.exemptionGround == .publicOldAgePensionerLitD && f.specialOrNonIntegratedPension.isNone
        then [.inputFact "f_special_or_non_integrated_pension" []] else []
      let m1 := if f.supportingDocsProvided.isNone
        then [.inputFact "f_supporting_docs_provided" []] else []
      m0 ++ m1
  | .needsMinisterialOrderProcedure =>
      let m0 := if f.cumulativeEmploymentContractBaseBani.isNone
        then [.inputFact "f_cumulative_employment_contract_base_lei" []] else []
      let m1 := if f.supportingDocsProvided.isNone
        then [.inputFact "f_supporting_docs_provided" []] else []
      m0 ++ m1
  | .needsContractsActiveWorkingDays => [.inputFact "f_employment_contracts_active_working_days" []]
  | _ => []

/-- Art. 168(6^1): Apply Art. 146(5^6)-(5^9) mutatis mutandis to 10% CASS on CIM contracts, with the same
    reduction of the floor by the exempt amount of the month (`OUG 156/2024 Art. LXVI(5)`, `OUG 89/2025
    Art. III(5)`, `OUG 54/2026 Art. 60(5)`). A month before the first stored minimum wage is answered with
    `beforeCoverage`:
    - OMF 1855/2022 Art. 2(5),(7) separates pending multiple-CIM declaration (`supportingDocsProvided = none`
      -> `needsMinisterialOrderProcedure`) from established non-filing (`supportingDocsProvided = some false`
      -> `floorAppliedNonFilingFallbackOmf1855` with employee & employer exact/D112 amounts populated!);
    - Missing `a/c/d` supporting documents uses consistent `pendingSupportingDocumentsProof` preserving
      known employee CASS while leaving unresolved employer top-up omitted;
    - Preserves both age-18 and age-26 birthday-month open statuses and known employee CASS. -/
def evalArt168FloorAndExemptions (f : Art168FloorFacts) : Verdict Art168FloorResult :=
  let noAmounts (st : Art168FloorStatus) (reqDocs minOrder : Bool)
      (mwOpt redOpt : Option Nat := none) : Art168FloorResult := {
    status := st
    employerMustRequestDocs := reqDocs
    ministerialOrderProcedureApplies := minOrder
    statutoryMinimumWageBani := mwOpt
    statutoryFloorReductionBani := redOpt
    proratedFloorBaseBani := none
    minCassFloorExactBani := none
    actualEmployeeCassExactBani := none
    employerCassTopUpExactBani := none
    employerCassTopUpD112RoundedBani := none
    missingFacts := art168FloorMissingFacts f st
  }
  if !f.isEmploymentContract then
    .value (noAmounts .notSubjectNonEmploymentContract false false)
  else if f.incomeMonth < 1 || f.incomeMonth > 12 then
    .value (noAmounts .invalidFloorInputs false false)
  else
    Core.Verdict.bind (evalStatutoryFloorParams f.incomeYear f.incomeMonth) fun (mwBani, redBani) =>
      .value <|
        if f.totalWorkingDays == 0 || f.activeWorkingDays > f.totalWorkingDays then
          noAmounts .invalidFloorInputs false false (some mwBani) (some redBani)
        else if f.exemptFromCassArt154 then
          {
            status := .exemptFromCassUnderArt154
            employerMustRequestDocs := false
            ministerialOrderProcedureApplies := false
            statutoryMinimumWageBani := some mwBani
            statutoryFloorReductionBani := some redBani
            proratedFloorBaseBani := some 0
            minCassFloorExactBani := some 0
            actualEmployeeCassExactBani := some 0
            employerCassTopUpExactBani := some 0
            employerCassTopUpD112RoundedBani := some 0
            missingFacts := []
          }
        else
          let effectiveMinWage : Nat := mwBani - redBani
          let proratedBase : Rat :=
            ((effectiveMinWage * f.activeWorkingDays : Nat) : Rat) / (f.totalWorkingDays : Rat)
          let minCass : Rat := proratedBase * art168StandardCassRate.toRat
          let actualCass : Rat := art168StandardCassRate.exactBani (f.actualMonthlyCassBaseBani : Bani)
          let diff : Rat := minCass - actualCass
          let topUpExact : Rat := if diff ≤ 0 then 0 else diff
          let topUpD112 : Bani := max 0 (roundHalfUpRat minCass - roundHalfUpRat actualCass)
          let mkKnown (st : Art168FloorStatus) (reqDocs minOrder : Bool) (topEx : Option Rat) (topRd : Option Bani) :
              Art168FloorResult := {
            status := st
            employerMustRequestDocs := reqDocs
            ministerialOrderProcedureApplies := minOrder
            statutoryMinimumWageBani := some mwBani
            statutoryFloorReductionBani := some redBani
            proratedFloorBaseBani := some proratedBase
            minCassFloorExactBani := some minCass
            actualEmployeeCassExactBani := some actualCass
            employerCassTopUpExactBani := topEx
            employerCassTopUpD112RoundedBani := topRd
            missingFacts := art168FloorMissingFacts f st
          }
          if diff ≤ 0 && topUpD112 == 0 then
            mkKnown .aboveFloorNoTopUpDue false false (some 0) (some 0)
          else
            let applied (reqDocs minOrder : Bool) (st : Art168FloorStatus := .floorApplied) :=
              mkKnown st reqDocs minOrder (some topUpExact) (some topUpD112)
            let exempt (reqDocs minOrder : Bool) :=
              mkKnown .exemptFromFloor reqDocs minOrder (some 0) (some 0)
            let pending (st : Art168FloorStatus) (reqDocs minOrder : Bool) :=
              mkKnown st reqDocs minOrder none none
            let checkDocs (minOrder : Bool) : Art168FloorResult :=
              match f.supportingDocsProvided with
              | some true => exempt true minOrder
              | some false => pending .pendingSupportingDocumentsProof true minOrder
              | none => pending .needsSupportingDocsConfirmation true minOrder
            match f.exemptionGround with
            | .noneClaimed => applied false false
            | .studentLitA =>
                match f.ageLimitTiming with
                | .strictlyBelowLimit => checkDocs false
                | .reachesLimitInMonth => pending .birthdayMonthAgeLimitOpen true false
                | .aboveLimit => applied false false
            | .apprenticeLitB =>
                match f.ageLimitTiming with
                | .strictlyBelowLimit => exempt false false
                | .reachesLimitInMonth => pending .birthdayMonthAgeLimitOpen false false
                | .aboveLimit => applied false false
            | .disabilityOrShortWorkdayLitC => checkDocs false
            | .publicOldAgePensionerLitD =>
                match f.specialOrNonIntegratedPension with
                | some true => applied false false
                | some false => checkDocs false
                | none => pending .needsSupportingDocsConfirmation true false
            | .multipleEmploymentContractsLitE =>
                -- OMF 1855/2022 Art. 2(5),(7): established non-filing (`some false`) triggers the floor fallback!
                match f.supportingDocsProvided with
                | some false => applied false true .floorAppliedNonFilingFallbackOmf1855
                | declaration =>
                    match f.cumulativeEmploymentContractBaseBani with
                    | none => pending .needsMinisterialOrderProcedure false true
                    | some cumBase =>
                        match compareSummedBase effectiveMinWage f.totalWorkingDays f.activeWorkingDays
                            f.employmentContractsActiveWorkingDays cumBase with
                        | .belowMinimum => applied false true
                        | .needsActiveDays => pending .needsContractsActiveWorkingDays false true
                        | .activeDaysOutOfRange => pending .invalidFloorInputs false true
                        | .reachesMinimum =>
                            if declaration == some true then exempt false true
                            else pending .needsMinisterialOrderProcedure false true

/-!
## 7. Art. 168(7), (7^2), (10) — Retroactive Salary/Pension Arrears & Cumulative Benefits
-/

/-- Enumerated retroactive and cumulative CASS categories under Art. 168(7), (7^2), and all five branches of (10). -/
inductive Art168RetroactiveKind where
  | salaryArrearsArt168_7
  | pensionArrearsArt168_7_2
  | cumulativeSocialAidArt168_10
  | cumulativeUnemploymentArt168_10
  | cumulativeAccommodationLeaveArt168_10
  | cumulativeChildRaisingArt168_10
  | cumulativePensionArt168_10
deriving DecidableEq, Repr

/-- Legal basis category distinguishing Art. 168(7) (law, final judgment, first-instance enforceable, reinstatement)
    from narrower Art. 168(7^2) (law or final judgment only) and rejecting standalone administrative acts. -/
inductive Art168RetroactiveLegalBasis where
  | byLaw
  | finalCourtJudgment
  | firstInstanceEnforceableJudgment
  | courtOrderedReinstatement
  | standaloneAdministrativeAct
  | noneOtherNotQualifying
  | notApplicableCumulativeArt168_10
deriving DecidableEq, Repr

/-- Outcome status for `evalArt168RetroactiveCass`. -/
inductive Art168RetroactiveStatus where
  | calculated
  | calculatedNominalOnlyOutsideCalendarRange
  | noCassDueZeroLiability
  | outsideRetroactiveScope
  | unreconciledPriorPensionWithholding
  | needsQualifyingBasisConfirmation
  | needsPriorPensionPaymentHistory
  | needsReferenceMonthExemptionCheck
  | invalidPaymentMonth
  | invalidFutureReferencePeriod
  | invalidHistoricalCassRate
  | invalidPriorWithholdingExceedsTotal
  | invalidTranches
deriving DecidableEq, Repr

/-- One monthly historical tranche under Art. 168(7), (7^2), or (10).
    For pension tranches (`pensionArrearsArt168_7_2` or `cumulativePensionArt168_10`), rows sharing
    `(refYear, refMonth, rightId)` are merged BEFORE applying Art. 157^6's single deduction of that month and
    the prior-payment reconciliation!
    `incomeExemptUnderArt154InMonth` is strictly income-specific (e.g., Art. 154(1)(a) does NOT exempt student wages). -/
structure Art168RetroactiveTranche where
  refYear : Nat
  refMonth : Nat
  rightId : Nat
  allocatedGrossBani : Nat
  priorPaidGrossSameMonthBani : Option Nat
  priorWithheldCassSameMonthBani : Option Nat
  incomeExemptUnderArt154InMonth : Option Bool
  historicalCassRate : Option Rate
deriving DecidableEq

/-- Inputs for `evalArt168RetroactiveCass` (Art. 168(7), (7^2), (10)).
    No branch reads `priorPaidJan2017SalaryGrossBani`: a reference month of January 2017 is before coverage.
    The input stays so recorded requests keep their shape. -/
structure Art168RetroactiveFacts where
  kind : Art168RetroactiveKind
  paymentYear : Nat
  paymentMonth : Nat
  legalBasis : Option Art168RetroactiveLegalBasis
  tranches : List Art168RetroactiveTranche
  priorPaidJan2017SalaryGrossBani : Option Nat := none
deriving DecidableEq

/-- Result for `evalArt168RetroactiveCass`.
    Note: `totalCassDueRoundedBani` is explicitly `none` on pension paths pending statutory `.50` tie-rule
    resolution (exact bani match `CapitalGains`). `mergedMonthRightBucketCount` counts distinct
    `(refYear, refMonth, rightId)` keys (or `none` on invalid/empty tranches), never raw duplicate rows. -/
structure Art168RetroactiveResult where
  status : Art168RetroactiveStatus
  withheldAtPayment : Option Bool
  mergedMonthRightBucketCount : Option Nat
  totalAllocatedGrossBani : Option Nat
  totalTaxableCassBaseBani : Option Nat
  totalCassDueExactBani : Option Rat
  totalCassDueRoundedBani : Option Bani
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- True iff `kind` represents pension arrears (`(7^2)`) or cumulative pensions (`(10)`). -/
def Art168RetroactiveKind.isPension : Art168RetroactiveKind → Bool
  | .pensionArrearsArt168_7_2 | .cumulativePensionArt168_10 => true
  | _ => false

/-- Count distinct `(refYear, refMonth, rightId)` keys without merging conflicting metadata,
    so early exits never report raw row count as merged bucket count. -/
private def countDistinctRetroKeys : List Art168RetroactiveTranche → Nat
  | [] => 0
  | h :: t =>
      let rest := countDistinctRetroKeys t
      if t.any (fun x => x.refYear == h.refYear && x.refMonth == h.refMonth && x.rightId == h.rightId) then
        rest
      else rest + 1

/-- Merge an optional per-bucket attribute across rows sharing `(refYear, refMonth, rightId)`.
    Rejects conflicting values; allows neutral `none` + `some x`. -/
private def mergeOptEq {α : Type} [BEq α] (a b : Option α) : Option (Option α) :=
  match a, b with
  | none, x => some x
  | x, none => some x
  | some x, some y => if x == y then some (some x) else none

/-- Merge two optional `Rate` values by exact rational equality. -/
private def mergeOptRate (a b : Option Rate) : Option (Option Rate) :=
  match a, b with
  | none, x => some x
  | x, none => some x
  | some x, some y => if x.toRat == y.toRat then some (some x) else none

/-- Merge retroactive tranches sharing `(refYear, refMonth, rightId)` so each `(month, rightId)`
    receives the pension deduction of `Art. 157^6` and the prior-payment reconciliation at most once. -/
def mergeArt168RetroBucket (acc : List Art168RetroactiveTranche) (row : Art168RetroactiveTranche) :
    Option (List Art168RetroactiveTranche) :=
  match acc with
  | [] => some [row]
  | h :: t =>
      if h.refYear == row.refYear && h.refMonth == row.refMonth && h.rightId == row.rightId then
        match mergeOptEq h.priorPaidGrossSameMonthBani row.priorPaidGrossSameMonthBani,
              mergeOptEq h.priorWithheldCassSameMonthBani row.priorWithheldCassSameMonthBani,
              mergeOptEq h.incomeExemptUnderArt154InMonth row.incomeExemptUnderArt154InMonth,
              mergeOptRate h.historicalCassRate row.historicalCassRate with
        | some pg, some pc, some ex, some hr =>
            some ({ h with
              allocatedGrossBani := h.allocatedGrossBani + row.allocatedGrossBani
              priorPaidGrossSameMonthBani := pg
              priorWithheldCassSameMonthBani := pc
              incomeExemptUnderArt154InMonth := ex
              historicalCassRate := hr } :: t)
        | _, _, _, _ => none
      else
        match mergeArt168RetroBucket t row with
        | none => none
        | some rest => some (h :: rest)

/-- Aggregate retroactive tranches by `(refYear, refMonth, rightId)`. -/
def aggregateArt168RetroBuckets (xs : List Art168RetroactiveTranche) :
    Option (List Art168RetroactiveTranche) :=
  xs.foldlM mergeArt168RetroBucket []

/-- `Art. 168(7), (7^2), (10)` apply the rules of each reference month. A tranche whose reference month
    starts before the first stored CASS rate is answered with `beforeCoverage` and that rate's first day. -/
def evalArt168TrancheMonthsCovered (tranches : List Art168RetroactiveTranche) : Verdict Unit :=
  tranches.foldl (fun covered t =>
    Core.Verdict.bind covered fun _ =>
      Core.Verdict.map (fun _ => ()) (evalArt168CassRate t.refYear t.refMonth)) (.value ())

/-- `Art. 168(7^2)` takes CASS on pension arrears only for "perioade în care se datorează" it. A pension tranche for a
    month whose CASS no stored act settles waits for one (`evalPensionCassApplies`), unless the income is exempt
    under `Art. 154`. -/
def evalArt168PensionTrancheMonths (kind : Art168RetroactiveKind) (tranches : List Art168RetroactiveTranche) :
    Verdict Unit :=
  if !kind.isPension then .value ()
  else tranches.foldl (fun settled t =>
    Core.Verdict.bind settled fun _ =>
      Core.Verdict.map (fun _ => ())
        (evalPensionCassApplies (ymd t.refYear t.refMonth 1) (t.incomeExemptUnderArt154InMonth == some true))) (.value ())

/-- True iff `t` is statutorily exempt by calendar period (ignoring income-specific Art. 154 exemptions). -/
def isPeriodExemptArt168Retro (kind : Art168RetroactiveKind) (t : Art168RetroactiveTranche) : Bool :=
  let ym := t.refYear * 12 + t.refMonth
  match kind with
  | .salaryArrearsArt168_7 => false
  | .cumulativeSocialAidArt168_10
  | .cumulativeUnemploymentArt168_10
  | .cumulativeAccommodationLeaveArt168_10
  | .cumulativeChildRaisingArt168_10 => ym < 2025 * 12 + 8 -- statutory-date: Legea nr. 141/2025 Art. II pct. 13, Art. VII(1)(e) (Art. 168(10))
  | .pensionArrearsArt168_7_2 | .cumulativePensionArt168_10 =>
      !isPensionCassApplicableOn (ymd t.refYear t.refMonth 1)

/-- Validate caller-supplied `historicalCassRate` against the statutory entitlement-month rate/exemption:
    - Always rejects rates > 100%;
    - On period-exempt or Art. 154-exempt months: accepts `none` or `0%`, REJECTS positive rates;
    - On taxable months: accepts `none` or the `10%` of `Art. 156`. -/
def validArt168RetroRate (kind : Art168RetroactiveKind) (t : Art168RetroactiveTranche) : Bool :=
  let exempt : Bool := isPeriodExemptArt168Retro kind t || (t.incomeExemptUnderArt154InMonth == some true)
  match t.historicalCassRate with
  | none => true
  | some r =>
      if r.num > r.den then false
      else if exempt then
        rateIsPct r 0
      else
        rateIsPct r 10

/-- Art. 168(7), (7^2), (10): Validate distinct legal bases (excluding standalone administrative acts;
    limiting `(7^2)` to law/final judgment), apply the rules of each entitlement month (10% of `Art. 156`,
    Law 141/2025 from August 2025 for benefits and pensions), require income-specific Art. 154 exemption on
    all non-period-exempt buckets, refer unreconciled prior pension withholding (NEVER certifying withholding
    above current payout!), and omit `.50` tie-rounding on pension paths. A pension month takes the deduction of
    `Art. 157^6` in force in that month. A payment month or a reference month before the first stored CASS rate
    is answered with `beforeCoverage`, and a pension month from `2029-01` waits for an act. -/
private def addRetroIdxBucket
    (acc : List ((Nat × Nat × Nat) × Nat × List Art168RetroactiveTranche))
    (idx : Nat) (row : Art168RetroactiveTranche) :
    List ((Nat × Nat × Nat) × Nat × List Art168RetroactiveTranche) :=
  let key := (row.refYear, row.refMonth, row.rightId)
  match acc with
  | [] => [(key, idx, [row])]
  | (k, fIdx, rows) :: rest =>
      if k == key then (k, fIdx, rows ++ [row]) :: rest
      else (k, fIdx, rows) :: addRetroIdxBucket rest idx row

private def buildRetroIdxBuckets (idx : Nat)
    (acc : List ((Nat × Nat × Nat) × Nat × List Art168RetroactiveTranche)) :
    List Art168RetroactiveTranche →
    List ((Nat × Nat × Nat) × Nat × List Art168RetroactiveTranche)
  | [] => acc
  | row :: rest => buildRetroIdxBuckets (idx + 1) (addRetroIdxBucket acc idx row) rest

private def art168RetroMissingFacts (f : Art168RetroactiveFacts)
    (st : Art168RetroactiveStatus) : List FactKey :=
  match st with
  | .needsQualifyingBasisConfirmation => [.inputFact "f_legal_basis" []]
  | .needsReferenceMonthExemptionCheck =>
      let buckets := buildRetroIdxBuckets 0 [] f.tranches
      buckets.foldl (fun acc (_, firstIdx, rows) =>
        match rows with
        | [] => acc
        | r0 :: _ =>
            if isPeriodExemptArt168Retro f.kind r0 then acc
            else if rows.all (·.incomeExemptUnderArt154InMonth.isNone) then
              acc ++ [.inputFact "f_tranches_income_exempt_under_art154_in_month" [firstIdx]]
            else acc) []
  | .needsPriorPensionPaymentHistory =>
      if !f.kind.isPension then []
      else
        let buckets := buildRetroIdxBuckets 0 [] f.tranches
        buckets.foldl (fun acc (_, firstIdx, rows) =>
          match rows with
          | [] => acc
          | r0 :: _ =>
              if isPeriodExemptArt168Retro f.kind r0 then acc
              else if rows.any (·.incomeExemptUnderArt154InMonth == some true) then acc
              else
                let m1 := if rows.all (·.priorPaidGrossSameMonthBani.isNone)
                  then [.inputFact "f_tranches_prior_paid_gross_same_month_lei" [firstIdx]] else []
                let m2 := if rows.all (·.priorWithheldCassSameMonthBani.isNone)
                  then [.inputFact "f_tranches_prior_withheld_cass_same_month_lei" [firstIdx]] else []
                acc ++ m1 ++ m2) []
  | _ => []

def evalArt168RetroactiveCass (f : Art168RetroactiveFacts) : Verdict Art168RetroactiveResult :=
  let distinctOpt : Option Nat :=
    if f.tranches.isEmpty then none else some (countDistinctRetroKeys f.tranches)
  let noRes (st : Art168RetroactiveStatus) (cntOpt : Option Nat := distinctOpt) : Art168RetroactiveResult := {
    status := st
    withheldAtPayment := none
    mergedMonthRightBucketCount := cntOpt
    totalAllocatedGrossBani := none
    totalTaxableCassBaseBani := none
    totalCassDueExactBani := none
    totalCassDueRoundedBani := none
    nominalDueDay := none
    adjustedDueDay := none
    missingFacts := art168RetroMissingFacts f st
  }
  match nominalDue25 f.paymentYear f.paymentMonth false with
  | none => .value (noRes .invalidPaymentMonth none)
  | some (dueY, dueM, nomDay) =>
      Core.Verdict.bind (evalArt168CassRate f.paymentYear f.paymentMonth) fun _ =>
      let basisStatus : Option Art168RetroactiveStatus :=
        match f.kind with
        | .salaryArrearsArt168_7 =>
            match f.legalBasis with
            | none => some .needsQualifyingBasisConfirmation
            | some .byLaw | some .finalCourtJudgment | some .courtOrderedReinstatement
            | some .firstInstanceEnforceableJudgment => none
            | some .standaloneAdministrativeAct | some .noneOtherNotQualifying
            | some .notApplicableCumulativeArt168_10 => some .outsideRetroactiveScope
        | .pensionArrearsArt168_7_2 =>
            -- Art. 168(7^2): law or final court judgment ONLY (no standalone admin act, no first-instance/reinstatement).
            match f.legalBasis with
            | none => some .needsQualifyingBasisConfirmation
            | some .byLaw | some .finalCourtJudgment => none
            | some _ => some .outsideRetroactiveScope
        | .cumulativeSocialAidArt168_10
        | .cumulativeUnemploymentArt168_10
        | .cumulativeAccommodationLeaveArt168_10
        | .cumulativeChildRaisingArt168_10
        | .cumulativePensionArt168_10 => none
      match basisStatus with
      | some st => .value (noRes st)
      | none =>
          let payYm : Nat := f.paymentYear * 12 + f.paymentMonth
          let basicOk : Bool :=
            !f.tranches.isEmpty &&
            f.tranches.all (fun t => 1 ≤ t.refMonth && t.refMonth ≤ 12 && t.refYear ≥ 1990)
          if !basicOk then
            .value (noRes .invalidTranches none)
          else if !f.tranches.all (fun t => t.refYear * 12 + t.refMonth ≤ payYm) then
            .value (noRes .invalidFutureReferencePeriod)
          else
            Core.Verdict.bind (evalArt168TrancheMonthsCovered f.tranches) fun _ =>
            Core.Verdict.bind (evalArt168PensionTrancheMonths f.kind f.tranches) fun _ =>
            .value <|
            match aggregateArt168RetroBuckets f.tranches with
            | none => noRes .invalidTranches none
            | some buckets =>
                -- Require income-specific Art. 154 exemption confirmation on EVERY non-period-exempt active bucket!
                let activeTaxableBuckets :=
                  buckets.filter (fun b => !isPeriodExemptArt168Retro f.kind b)
                if activeTaxableBuckets.any (fun b => b.incomeExemptUnderArt154InMonth.isNone) then
                  noRes .needsReferenceMonthExemptionCheck (some buckets.length)
                else if !buckets.all (validArt168RetroRate f.kind) then
                  noRes .invalidHistoricalCassRate (some buckets.length)
                else
                  let nonExemptActivePensionBuckets :=
                    activeTaxableBuckets.filter (fun b => f.kind.isPension && b.incomeExemptUnderArt154InMonth == some false)
                  if nonExemptActivePensionBuckets.any (fun b =>
                      b.priorPaidGrossSameMonthBani.isNone || b.priorWithheldCassSameMonthBani.isNone) then
                    noRes .needsPriorPensionPaymentHistory (some buckets.length)
                  else
                        -- Compute per-bucket incremental taxable base and incremental exact CASS
                        let stepOtherBucket (b : Art168RetroactiveTranche) : Except Art168RetroactiveStatus (Nat × Rat) :=
                          let exempt : Bool :=
                            isPeriodExemptArt168Retro f.kind b || (b.incomeExemptUnderArt154InMonth == some true)
                          if exempt then
                            .ok (0, 0)
                          else if f.kind.isPension then
                            let pg : Nat := b.priorPaidGrossSameMonthBani.getD 0
                            let pc : Nat := b.priorWithheldCassSameMonthBani.getD 0
                            let deduction : Nat := pensionCassDeductionBani (ymd b.refYear b.refMonth 1)
                            let combinedGross : Nat := pg + b.allocatedGrossBani
                            let combinedTaxable : Nat :=
                              if combinedGross ≤ deduction then 0
                              else combinedGross - deduction
                            let priorTaxable : Nat :=
                              if pg ≤ deduction then 0
                              else pg - deduction
                            let totalCass : Rat := art168StandardCassRate.exactBani (combinedTaxable : Bani)
                            let expectedPriorCass : Rat := art168StandardCassRate.exactBani (priorTaxable : Bani)
                            let pcRat : Rat := (pc : Rat)
                            if (pg == 0 && pc > 0) || pcRat > totalCass then
                              .error .invalidPriorWithholdingExceedsTotal
                            else if pcRat != expectedPriorCass then
                              -- Prior withholding does not reconcile with statutory 10% on prior taxable pension
                              -- (prior shortfall or unexplained prior over-withholding): refer rather than shifting
                              -- prior discrepancies into current withholding or exceeding current payout!
                              .error .unreconciledPriorPensionWithholding
                            else
                              let incTaxable : Nat := combinedTaxable - priorTaxable
                              let incCass : Rat := totalCass - pcRat
                              if incCass > (b.allocatedGrossBani : Rat) then
                                .error .unreconciledPriorPensionWithholding
                              else
                                .ok (incTaxable, incCass)
                          else
                            let cass : Rat := art168StandardCassRate.exactBani (b.allocatedGrossBani : Bani)
                            .ok (b.allocatedGrossBani, cass)
                        let evalAll : Except Art168RetroactiveStatus (Nat × Rat) := buckets.foldlM
                          (fun (accTax, accCass) b =>
                            match stepOtherBucket b with
                            | .error e => .error e
                            | .ok (tB, cB) => .ok (accTax + tB, accCass + cB))
                          (0, (0 : Rat))
                        match evalAll with
                        | .error errSt => noRes errSt (some buckets.length)
                        | .ok (totTaxable, totCassExact) =>
                            let totGross : Nat := buckets.foldl (fun acc t => acc + t.allocatedGrossBani) 0
                            if totCassExact == 0 then
                              {
                                status := .noCassDueZeroLiability
                                withheldAtPayment := some false
                                mergedMonthRightBucketCount := some buckets.length
                                totalAllocatedGrossBani := some totGross
                                totalTaxableCassBaseBani := some totTaxable
                                totalCassDueExactBani := some 0
                                totalCassDueRoundedBani := if f.kind.isPension then none else some 0
                                nominalDueDay := none
                                adjustedDueDay := none
                                missingFacts := []
                              }
                            else
                              let adj := adjustedDue25 dueY dueM
                              let st : Art168RetroactiveStatus :=
                                match adj with
                                | some _ => .calculated
                                | none => .calculatedNominalOnlyOutsideCalendarRange
                              {
                                status := st
                                withheldAtPayment := some true
                                mergedMonthRightBucketCount := some buckets.length
                                totalAllocatedGrossBani := some totGross
                                totalTaxableCassBaseBani := some totTaxable
                                totalCassDueExactBani := some totCassExact
                                -- Omitted on pension paths to avoid conflicting with CapitalGains Art. 66 .50 tie-rounding!
                                totalCassDueRoundedBani :=
                                  if f.kind.isPension then none else some (roundHalfUpRat totCassExact)
                                nominalDueDay := some nomDay
                                adjustedDueDay := adj
                                missingFacts := []
                              }

/-!
## 8. Art. 168(11) & Art. 157^2 & Art. 122 — Foreign Management / Board Remuneration 10% Annual CASS
-/

/-- Outcome status for `evalArt168ForeignManagementCass`. -/
inductive Art168ForeignMgmtStatus where
  | calculated
  | calculatedNominalOnlyOutsideCalendarRange
  | outsideArt168_11Scope
  | exemptUnderSocialSecurityCoordination
  | needsSocialSecurityCoordination
  | needsAnnualGrossAmount
deriving DecidableEq, Repr

/-- Inputs for `evalArt168ForeignManagementCass` (Art. 168(11) & Art. 157^2 directly — board of directors,
    directorate, supervisory board, administrators, directors, censors, founding members, AGA representatives,
    and similar functions, foreign-source cash and/or in-kind remuneration). -/
structure Art168ForeignMgmtFacts where
  roleQualifies : Bool
  activityPerformedAbroad : Bool
  payerNonResidentNoRoPermanentEstablishment : Bool
  roSocialSecurityApplicable : Option Bool
  annualGrossRemunerationBani : Option Nat
  incomeYear : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt168ForeignManagementCass` with `cassRatePct : Option Nat` (omitted on exemption, no false `0%`). -/
structure Art168ForeignMgmtResult where
  status : Art168ForeignMgmtStatus
  cassRatePct : Option Nat
  annualCassBaseBani : Option Nat
  annualCassDueExactBani : Option Rat
  annualCassDueRoundedBani : Option Bani
  nominalPaymentDueDay : Option Day
  adjustedPaymentDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art168ForeignMgmtMissingFacts (f : Art168ForeignMgmtFacts)
    (st : Art168ForeignMgmtStatus) : List FactKey :=
  match st with
  | .needsSocialSecurityCoordination | .needsAnnualGrossAmount =>
      (if f.roSocialSecurityApplicable.isNone
       then [.inputFact "f_ro_social_security_applicable" []] else []) ++
      (if f.annualGrossRemunerationBani.isNone
       then [.inputFact "f_annual_gross_remuneration_lei" []] else [])
  | _ => []

/-- Art. 168(11) & Art. 157^2:
    Calculates 10% annual CASS on the Art. 157^2 gross base payable by the Art. 122 D212 deadline,
    omitting `cassRatePct` on exemption (no false `0%`), and preserving `10%` when Romanian social security
    applicability is confirmed and gross is missing. An income year whose 1 January lies before the first
    stored CASS rate is answered with `beforeCoverage`. -/
def evalArt168ForeignManagementCass (f : Art168ForeignMgmtFacts) : Verdict Art168ForeignMgmtResult :=
  let noCalc (st : Art168ForeignMgmtStatus) (rateOpt : Option Nat := none) : Art168ForeignMgmtResult := {
    status := st
    cassRatePct := rateOpt
    annualCassBaseBani := none
    annualCassDueExactBani := none
    annualCassDueRoundedBani := none
    nominalPaymentDueDay := none
    adjustedPaymentDueDay := none
    missingFacts := art168ForeignMgmtMissingFacts f st
  }
  if !(f.roleQualifies && f.activityPerformedAbroad && f.payerNonResidentNoRoPermanentEstablishment) then
    .value (noCalc .outsideArt168_11Scope none)
  else
    Core.Verdict.bind (evalArt168CassRate f.incomeYear 1) fun _ =>
    .value <|
    match f.roSocialSecurityApplicable with
    | none => noCalc .needsSocialSecurityCoordination none
    | some false => {
        status := .exemptUnderSocialSecurityCoordination
        cassRatePct := none
        annualCassBaseBani := some 0
        annualCassDueExactBani := some 0
        annualCassDueRoundedBani := some 0
        nominalPaymentDueDay := none
        adjustedPaymentDueDay := none
        missingFacts := []
      }
    | some true =>
        match f.annualGrossRemunerationBani with
        | none => noCalc .needsAnnualGrossAmount (some 10)
        | some gross =>
            let cassExact : Rat := art168StandardCassRate.exactBani (gross : Bani)
            let nomDue : Day := ymd ((f.incomeYear + 1 : Nat) : Int) 5 25
            let adjDue : Option Day :=
              match RoFiscal.Procedure.CpfBridge.d212AnnualDueDateVerdict (f.incomeYear : Int) with
              | .value d => some d
              | _ => none
            let st : Art168ForeignMgmtStatus :=
              match adjDue with
              | some _ => .calculated
              | none => .calculatedNominalOnlyOutsideCalendarRange
            {
              status := st
              cassRatePct := some 10
              annualCassBaseBani := some gross
              annualCassDueExactBani := some cassExact
              annualCassDueRoundedBani := some (roundHalfUpRat cassExact)
              nominalPaymentDueDay := some nomDue
              adjustedPaymentDueDay := adjDue
              missingFacts := []
            }

/-!
## 9. Universal Invariants & Kernel-Verified Examples
-/

/-- Art. 168(1^2) universal invariant: in every month with a stored minimum wage, whenever salary or
    salary-assimilated income was realized in the month, Art. 168(1^1) NEVER applies, even if suspension
    is unknown. -/
theorem art168_1_2_salary_income_disables_suspension_cass (f : Art168SuspensionFacts) (params : Nat × Nat)
    (hm : 1 ≤ f.incomeMonth ∧ f.incomeMonth ≤ 12)
    (hper : evalStatutoryFloorParams f.incomeYear f.incomeMonth = .value params)
    (hleg : f.payerIsLegalEntityEmployer = true)
    (hrel : f.employmentRelation = .employmentContract ∨
            f.employmentRelation = .publicServiceRelation ∨
            f.employmentRelation = .statutorySpecialStatus)
    (hsal : f.realizedSalaryIncomeInMonth = some true) :
    ∃ r, evalArt168SuspensionFromOfficeCass f = .value r ∧
      r.status = .notApplicableSalaryIncomeRealized ∧
      r.appliesUnderArt168_1_2 = some false := by
  have hm1 : ¬ (f.incomeMonth < 1) := by omega
  have hm2 : ¬ (f.incomeMonth > 12) := by omega
  rcases hrel with h | h | h <;>
    simp [evalArt168SuspensionFromOfficeCass, nominalDue25, hm1, hm2, hper, hleg, h, hsal, Core.Verdict.bind]

/-- The month before and the first month of the stored minimum wage and CASS rate.
    - Suspension from office in December 2024 is before coverage. January 2025 owes `10%` of the
      `4,050 lei` minimum wage.
    - The CASS floor of December 2024 is before coverage. January 2025 gives the floor base of `3,750 lei`.
    - The duty for a medical leave allowance of December 2024 is before coverage. In January 2025 its
      payer owes it.
    - The CASS on a medical leave allowance of December 2024 is before coverage. January 2025 owes
      `400 lei` on `4,000 lei`.
    - Salary arrears paid in August 2026 for December 2024 are before coverage. For January 2025 they
      owe `400 lei` on `4,000 lei`. A payment made in December 2024 is before coverage too.
    - Foreign management pay of the income year 2024 is before coverage. For 2025 it owes `1,000 lei`
      on `10,000 lei`. -/
theorem art168_first_covered_month :
    let r10 : Rate := { num := 10, den := 100, den_pos := by omega }
    let duty (year month : Nat) := evalArt168CassDutyAndDeadline
      ⟨.cnasOrAnofmMedicalLeaveArt153f4OrF5LitI, .notThirdParty, .notApplicableDirectPay,
       .notApplicableInstitutionalPayer, some true, none, .monthly, none, none, year, month⟩
    let leave (year month : Nat) := evalArt168SpecialBaseCass
      ⟨.medicalLeaveAllowanceArt157_4_CnasOrAnofm, some .code01OrdinaryIllness, year, month, some true, [⟨1, 400000⟩]⟩
    let arrears (payYear payMonth refYear refMonth : Nat) := evalArt168RetroactiveCass
      ⟨.salaryArrearsArt168_7, payYear, payMonth, some .finalCourtJudgment,
       [⟨refYear, refMonth, 1, 400000, none, none, some false, some r10⟩], none⟩
    let management (year : Nat) := evalArt168ForeignManagementCass ⟨true, true, true, some true, some 1000000, year⟩
    duty 2024 12 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (duty 2025 1).map (·.liableParty) = .value .medicalLeavePayerArt153f4OrF5 ∧
    leave 2024 12 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (leave 2025 1).map (·.totalCassDueExactBani) = .value (some (40000 : Rat)) ∧
    arrears 2026 8 2024 12 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    arrears 2024 12 2024 11 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (arrears 2026 8 2025 1).map (·.totalCassDueExactBani) = .value (some (40000 : Rat)) ∧
    management 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (management 2025).map (·.annualCassDueExactBani) = .value (some (100000 : Rat)) ∧
    let suspended (year month : Nat) := evalArt168SuspensionFromOfficeCass
      ⟨true, .employmentContract, some true, some false, year, month⟩
    let floor (year month : Nat) := evalArt168FloorAndExemptions
      ⟨true, false, year, month, 21, 21, 200000, .noneClaimed, .aboveLimit, none, none, none, none⟩
    suspended 2024 12 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (suspended 2025 1).map (fun r => (r.status, r.monthlyCassBaseBani, r.cassDueExactBani)) =
      .value (.calculated, some 405000, some 40500) ∧
    floor 2024 12 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (floor 2025 1).map (fun r => (r.status, r.proratedFloorBaseBani)) =
      .value (.floorApplied, some 375000) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- A pension of `4,000 lei` around each date of `Art. 157^6`: CASS of `100 lei` for December 2027 (`3,000 lei`
    deducted), of `50 lei` for January and December 2028 (`3,500 lei` deducted, `OUG nr. 54/2026 Art. 10(1) pct. 5,
    Art. 69(3)-(4)`). January 2029 waits for an act in the duty, the base and the arrears rules, unless no CASS
    is due on either reading. Two rights of `3,600 lei` each carry their own deduction in 2028. Arrears paid in
    February 2028 for December 2027 and January 2028 take the deduction of each month. -/
theorem art168_pension_amount_and_period :
    let base (year month : Nat) (liable : Option Bool) (items : List Art168MonthlyRightItem) :=
      (evalArt168SpecialBaseCass ⟨.pensionIncomeArt157_6, none, year, month, liable, items⟩).map
        (fun r => (r.status, r.totalTaxableCassBaseBani, r.totalCassDueExactBani))
    let duty (year month : Nat) (due : Option Bool) :=
      (evalArt168CassDutyAndDeadline
        ⟨.pensionPayerArt153f3OrF7, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
         due, none, .monthly, none, none, year, month⟩).map (fun r => (r.status, r.nominalDueDay))
    let arrears (paidYear paidMonth : Nat) (months : List (Nat × Nat)) (exempt : Bool) :=
      (evalArt168RetroactiveCass ⟨.pensionArrearsArt168_7_2, paidYear, paidMonth, some .finalCourtJudgment,
        months.map (fun (y, m) => ⟨y, m, 1, 400000, some 0, some 0, some exempt, none⟩), none⟩).map
        (fun r => (r.status, r.totalCassDueExactBani))
    let waits := Blocker.pendingAct "pensionCassDeduction" (ymd 2029 1 1)
    base 2027 12 (some true) [⟨1, 400000⟩] = .value (.calculated, some 100000, some 10000) ∧
    base 2028 1 (some true) [⟨1, 400000⟩] = .value (.calculated, some 50000, some 5000) ∧
    base 2028 1 (some true) [⟨1, 350000⟩] = .value (.calculated, some 0, some 0) ∧
    base 2028 1 (some true) [⟨1, 360000⟩, ⟨2, 360000⟩] = .value (.calculated, some 20000, some 2000) ∧
    base 2028 12 (some true) [⟨1, 400000⟩] = .value (.calculated, some 50000, some 5000) ∧
    base 2029 1 (some true) [⟨1, 400000⟩] = .blocked waits ∧
    base 2029 1 (some false) [⟨1, 400000⟩] = .value (.exemptPensionOutsideLaw141Window, some 0, some 0) ∧
    duty 2027 12 (some true) = .value (.determined, some (ymd 2028 1 25)) ∧
    (duty 2028 1 (some true)).map (·.2) = .value (some (ymd 2028 2 25)) ∧
    (duty 2028 12 (some true)).map (·.2) = .value (some (ymd 2029 1 25)) ∧
    duty 2029 1 (some true) = .blocked waits ∧
    duty 2029 1 (some false) = .value (.outsideLaw141PensionCassWindow, none) ∧
    (arrears 2028 2 [(2027, 12), (2028, 1)] false).map (·.2) = .value (some 15000) ∧
    arrears 2029 3 [(2028, 12), (2029, 1)] false = .blocked waits ∧
    arrears 2029 3 [(2029, 1)] true = .value (.noCassDueZeroLiability, some 0) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The CASS floor of a contract with a base of `2,000 lei` follows `OUG 54/2026 Art. 60(5)` like the CAS
    floor: `4,125 lei` to June 2027, `4,225 lei` to December 2027 and `4,325 lei` from January 2028. -/
theorem art168_floor_follows_exempt_amount :
    let floor (year month : Nat) :=
      (evalArt168FloorAndExemptions
        ⟨true, false, year, month, 21, 21, 200000, .noneClaimed, .aboveLimit, none, none, none, none⟩).map
        (fun r => (r.status, r.statutoryFloorReductionBani, r.proratedFloorBaseBani, r.employerCassTopUpExactBani))
    floor 2026 12 = .value (.floorApplied, some 20000, some 412500, some 21250) ∧
    floor 2027 1 = floor 2026 12 ∧
    floor 2027 6 = floor 2026 12 ∧
    floor 2027 7 = .value (.floorApplied, some 10000, some 422500, some 22250) ∧
    floor 2027 12 = floor 2027 7 ∧
    floor 2028 1 = .value (.floorApplied, some 0, some 432500, some 23250) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The two contracts of `Art146.art146_summed_base_follows_active_days` at 10% CASS (`Art. 168(6^1)`): active on 10 of 20
    working days of February 2027, their sum of `2,400 lei` reaches `2,062.50 lei` and no employer owes a top-up.
    Without the days of activity they are asked, and without the employee's declaration the floor applies
    (`OMF 1855/2022 Art. 2(5)`). -/
theorem art168_summed_base_follows_active_days :
    let contract (summed : Nat) (activeDays : Option Nat) (filed : Option Bool) :=
      (evalArt168FloorAndExemptions
        ⟨true, false, 2027, 2, 20, 10, 120000, .multipleEmploymentContractsLitE, .aboveLimit, none, some summed,
          filed, activeDays⟩).map
        (fun r => (r.status, r.employerCassTopUpExactBani, r.employerCassTopUpD112RoundedBani))
    contract 240000 (some 10) (some true) = .value (.exemptFromFloor, some 0, some 0) ∧
    contract 206249 (some 10) (some true) = .value (.floorApplied, some 8625, some 8600) ∧
    contract 240000 (some 20) (some true) = .value (.floorApplied, some 8625, some 8600) ∧
    contract 240000 none (some true) = .value (.needsContractsActiveWorkingDays, none, none) ∧
    contract 240000 (some 21) (some true) = .value (.invalidFloorInputs, none, none) ∧
    contract 240000 (some 10) (some false) =
      .value (.floorAppliedNonFilingFallbackOmf1855, some 8625, some 8600) := by
  decide +kernel

/-- Art. 157^6 anti-double-deduction invariant: splitting one pension right `(rid, a + b)` into two rows
    `[(rid, a), (rid, b)]` produces the EXACT same `evalArt168SpecialBaseCass` result! -/
theorem art168_5_split_same_pension_right_equals_merged (yr mo rid a b : Nat) (conf : Option Bool) :
    evalArt168SpecialBaseCass ⟨.pensionIncomeArt157_6, none, yr, mo, conf, [⟨rid, a⟩, ⟨rid, b⟩]⟩ =
    evalArt168SpecialBaseCass ⟨.pensionIncomeArt157_6, none, yr, mo, conf, [⟨rid, a + b⟩]⟩ := by
  simp [evalArt168SpecialBaseCass, aggregateRightsById, mergeRightRow]

/-- Kernel-verified regression examples covering the review findings inside coverage (unreconciled prior
    pension withholding, income-specific Art. 154 exemption, rate validation and distinct bucket count on
    early exits). -/
theorem art168_core_examples :
    let r10 : Rate := { num := 10, den := 100, den_pos := by omega }
    let r50 : Rate := { num := 50, den := 100, den_pos := by omega }
    let r0 : Rate := { num := 0, den := 100, den_pos := by omega }
    -- F1: May 2020 and June 2020 are before coverage; known salary + unknown suspension short-circuits
    let sMay20 := evalArt168SuspensionFromOfficeCass ⟨true, .employmentContract, some true, some false, 2020, 5⟩
    let sJun20 := evalArt168SuspensionFromOfficeCass ⟨true, .employmentContract, some true, some false, 2020, 6⟩
    let sShort := evalArt168SuspensionFromOfficeCass ⟨true, .employmentContract, none, some true, 2026, 7⟩
    let sJul26 := evalArt168SuspensionFromOfficeCass ⟨true, .employmentContract, some true, some false, 2026, 7⟩
    -- F5: Unreconciled prior pension withholding (4,000/0 + 0 or 5; 2,900/50 + 600) referred; ordinary 50 and 60 preserved
    let penShort0 := evalArt168RetroactiveCass ⟨.pensionArrearsArt168_7_2, 2026, 11, some .finalCourtJudgment, [⟨2025, 8, 1, 0, some 400000, some 0, some false, some r10⟩], none⟩
    let penShort5 := evalArt168RetroactiveCass ⟨.pensionArrearsArt168_7_2, 2026, 11, some .finalCourtJudgment, [⟨2025, 8, 1, 500, some 400000, some 0, some false, some r10⟩], none⟩
    let penOver50 := evalArt168RetroactiveCass ⟨.pensionArrearsArt168_7_2, 2026, 11, some .finalCourtJudgment, [⟨2025, 8, 1, 60000, some 290000, some 5000, some false, some r10⟩], none⟩
    let penA := evalArt168RetroactiveCass ⟨.pensionArrearsArt168_7_2, 2026, 8, some .finalCourtJudgment, [⟨2025, 8, 1, 60000, some 290000, some 0, some false, some r10⟩], none⟩
    let penB := evalArt168RetroactiveCass ⟨.pensionArrearsArt168_7_2, 2026, 8, some .finalCourtJudgment, [⟨2025, 8, 1, 60000, some 400000, some 10000, some false, some r10⟩], none⟩
    let penTwoRights := evalArt168RetroactiveCass ⟨.pensionArrearsArt168_7_2, 2026, 8, some .finalCourtJudgment, [⟨2025, 8, 1, 1000000, some 0, some 0, some false, some r10⟩, ⟨2025, 8, 2, 1000000, some 0, some 0, some false, some r10⟩], none⟩
    -- Jan 2026 salary missing exemption prompts
    let salMissEx := evalArt168RetroactiveCass ⟨.salaryArrearsArt168_7, 2026, 8, some .finalCourtJudgment, [⟨2026, 1, 1, 400000, none, none, none, some r10⟩], none⟩
    let retPendingDup := evalArt168RetroactiveCass ⟨.pensionArrearsArt168_7_2, 2026, 9, none, [⟨2026, 3, 1, 200000, some 0, some 0, some false, some r10⟩, ⟨2026, 3, 1, 250000, some 0, some 0, some false, some r10⟩], none⟩
    let retBadRate := evalArt168RetroactiveCass ⟨.salaryArrearsArt168_7, 2026, 8, some .finalCourtJudgment, [⟨2025, 6, 1, 400000, none, none, some false, some r50⟩], none⟩
    let retChildOk := evalArt168RetroactiveCass ⟨.cumulativeChildRaisingArt168_10, 2026, 8, some .notApplicableCumulativeArt168_10, [⟨2025, 7, 1, 120000, none, none, none, some r0⟩, ⟨2025, 8, 1, 200000, none, none, some false, some r10⟩], none⟩
    sMay20 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    sJun20 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    sShort.map (·.status) = .value .notApplicableSalaryIncomeRealized ∧
    sJul26.map (·.cassDueExactBani) = .value (some (43250 : Rat)) ∧
    penShort0.map (·.status) = .value (.unreconciledPriorPensionWithholding) ∧
    penShort5.map (·.status) = .value (.unreconciledPriorPensionWithholding) ∧
    penOver50.map (·.status) = .value (.unreconciledPriorPensionWithholding) ∧
    penA.map (·.totalCassDueExactBani) = .value (some (5000 : Rat)) ∧
    penB.map (·.totalCassDueExactBani) = .value (some (6000 : Rat)) ∧
    penTwoRights.map (·.totalCassDueExactBani) = .value (some (140000 : Rat)) ∧
    salMissEx.map (·.status) = .value (.needsReferenceMonthExemptionCheck) ∧
    retPendingDup.map (·.mergedMonthRightBucketCount) = .value (some 1) ∧
    retBadRate.map (·.status) = .value (.invalidHistoricalCassRate) ∧
    retChildOk.map (·.totalTaxableCassBaseBani) = .value (some 200000) ∧
    retChildOk.map (·.totalCassDueExactBani) = .value (some (20000 : Rat)) := by
  decide +kernel

theorem art168_missing_facts_examples :
    (evalArt168SuspensionFromOfficeCass ⟨true, .employmentContract, none, some false, 2026, 5⟩).map (·.missingFacts) =
      .value [.inputFact "f_lawfully_suspended_from_office" []] ∧
    (evalArt168SpecialBaseCass ⟨.medicalLeaveAllowanceArt157_4_CnasOrAnofm, none, 2026, 5, none, [⟨1, 300000⟩]⟩).map (·.missingFacts) =
      .value [.inputFact "f_medical_leave_code" []] ∧
    (evalArt168RetroactiveCass ⟨.pensionArrearsArt168_7_2, 2026, 8, some .finalCourtJudgment,
      [⟨2025, 7, 1, 200000, none, none, none, none⟩, ⟨2025, 8, 2, 400000, none, none, some false, none⟩], none⟩).map (·.missingFacts) =
      .value [.inputFact "f_tranches_prior_paid_gross_same_month_lei" [1],
              .inputFact "f_tranches_prior_withheld_cass_same_month_lei" [1]] ∧
    (evalArt168ForeignManagementCass ⟨true, true, true, none, none, 2026⟩).map (·.missingFacts) =
      .value [.inputFact "f_ro_social_security_applicable" [], .inputFact "f_annual_gross_remuneration_lei" []] := by
  decide +kernel

end RoFiscal.Articles.Art168
