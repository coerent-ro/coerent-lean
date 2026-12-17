-- ABOUTME: Formalizes Fiscal Code Art. 147 (D112 filing duties, rectifying returns, quarterly regime/options, mid-quarter events, records).
-- ABOUTME: Pins all 24 active Art. 147 and 3 Art. 80 statutory digests with typed outcome enums, historical gates, and CPF Art. 75 / 155(2) deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T05
import RoFiscal.Generated.CF.T06
import RoFiscal.L3.CPFBridge
import RoFiscal.L2.Art146_Gold

namespace RoFiscal.L2.Art147_Gold

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.L2.Art146_Gold

/-!
## 1. Pinned Statutory Corpus Citations (`Art. 80(2)-(4)` in `T05` & `Art. 147(1)-(22)` in `T06`)
-/

/-- Exact `normalize_v1` SHA-256 citation check against `RoFiscal.Generated.CF.T05.tree` (Title IV, Art. 80). -/
private def citeMatchesT05 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T05.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Pinned Title IV (`T05`) statutory nodes for Art. 80(2)-(4) quarterly vs monthly categories. -/
def art147_art80_cites : List Cite := [
  { art := 8000, para := 200, textSha := 0x1085166b9220f8f77f0cbbaaad2cb68d76ea5194ad949ca34508c612bd86dd4a }, -- Art. 80(2)
  { art := 8000, para := 300, textSha := 0x0514c0341e1581cc95ef8319ed52a3e7aa606a19a98c3486570d9b3473988134 }, -- Art. 80(3)
  { art := 8000, para := 400, textSha := 0xbbc3e14d2f6d6ac583924500b208a2a23d287b2b12e7ef6ea50d2eb2db88ac7d }  -- Art. 80(4)
]

/-- All 24 active Title V (`T06`) statutory nodes pinned for Fiscal Code Art. 147(1)-(22) (`(2)` is repealed). -/
def art147_gold_cites : List Cite := [
  { art := 14700, para :=  100, textSha := 0xcc45c33bf46a4a02df450ea98b79cc7d960bdb7d76c6a5a00d764210dfe8bf22 }, -- Art. 147(1)
  { art := 14700, para :=  101, textSha := 0x61904736989ed015fcd3af4b341b8186e7c8005f1194f9647df6638eceb2c84b }, -- Art. 147(1^1)
  { art := 14700, para :=  300, textSha := 0x6299ae1503443e8f5abf89af68327c5925b1baef90a7dd9418490a8429a4e266 }, -- Art. 147(3)
  { art := 14700, para :=  301, textSha := 0x85690006bd9a93bfa0873a07309fe02744ccbb6961f39657627612b24e779824 }, -- Art. 147(3^1)
  { art := 14700, para :=  302, textSha := 0xaece9689a362ad3844c670cdd3afabf6fb36fcbdb42caee6e3b0f7c7daab7731 }, -- Art. 147(3^2)
  { art := 14700, para :=  400, textSha := 0x571436de15cf33967ec9fdc1861cb1ac9d3ea9d208e56164fdc1e9c18e8b4944 }, -- Art. 147(4)
  { art := 14700, para :=  500, textSha := 0xf26c5f2719e547d2bbd1e78db654fd77c3cfe07ff102f4bfa354c850dad25b8a }, -- Art. 147(5)
  { art := 14700, para :=  600, textSha := 0x2758437b74f1dbaec01fd19d90553201d40e54dfd23422c3360f8845759cca11 }, -- Art. 147(6)
  { art := 14700, para :=  700, textSha := 0x525d66d2acdcc11842ae0ad743b10e7e8c5337c8c9a965ddd928de6f7d396252 }, -- Art. 147(7)
  { art := 14700, para :=  800, textSha := 0x9ba8c56358b9884cded6818ccbef7f4a4e87bd72cc6a2cca10c75c6080ae3565 }, -- Art. 147(8)
  { art := 14700, para :=  900, textSha := 0x00218206002533e866253fda49d0ae1a6323aa5d391f55ba81d5a75e38a090c0 }, -- Art. 147(9)
  { art := 14700, para := 1000, textSha := 0x8088a0fabd09395248f82344e2ae955312b37d4121c3767e32308f397b1681e5 }, -- Art. 147(10)
  { art := 14700, para := 1100, textSha := 0x1edaf0f451055e0eee865906359a3afe7d0a29d29de9a444bb2f29dd9b818981 }, -- Art. 147(11)
  { art := 14700, para := 1200, textSha := 0x588d0f0cf1aa8fc0510290e5553958226dbe7a783ddb7d4bb6db640db2a49335 }, -- Art. 147(12)
  { art := 14700, para := 1300, textSha := 0x587440033965f3dd41cc74a1967ce8cb1eec3dfefedf0e987605d2a8fc9f2a31 }, -- Art. 147(13)
  { art := 14700, para := 1400, textSha := 0xb07f802c5ae62b9e8eb63915931797438b36cf562a0327c09cde95d1b659049b }, -- Art. 147(14)
  { art := 14700, para := 1500, textSha := 0x888c949d46789c2f516165a6e2b82ee14371e5e64810384efd5bce6790fd8d5d }, -- Art. 147(15)
  { art := 14700, para := 1600, textSha := 0x783d2da228fde3eeb0f46ab551b78a4fde29e22c1d1aefa5ae8c15206f4cfe11 }, -- Art. 147(16)
  { art := 14700, para := 1700, textSha := 0x4c6733ea1aa65a7533aaceedd970f545fec4bab228a60d4b0c5e85006533513f }, -- Art. 147(17)
  { art := 14700, para := 1800, textSha := 0xe01425ffbf5a6b6c808f83c59b63a2a92f546bacff4fa0923a2f1e56934d1d8d }, -- Art. 147(18)
  { art := 14700, para := 1900, textSha := 0x6b76fbc72b092feeaa467aa070ac1728351f3e6e90ba5dde8feffd24d2b97fc3 }, -- Art. 147(19)
  { art := 14700, para := 2000, textSha := 0x21f4d11f62f92314b6fc729feb712c0016cc9dcefb8320d6a18af7bc1d968044 }, -- Art. 147(20)
  { art := 14700, para := 2100, textSha := 0x8b0c5136fed3cdb488caae2e4cfa45969e0ae21ff9037347441c02f1346e085c }, -- Art. 147(21)
  { art := 14700, para := 2200, textSha := 0xfccd0f1214d6b5645c10cfc2518315d985985e5651edc35d1542f5f64d884e32 }  -- Art. 147(22)
]

theorem art147_gold_cites_fresh :
    art147_art80_cites.length = 3 ∧
    art147_art80_cites.all citeMatchesT05 = true ∧
    art147_gold_cites.length = 24 ∧
    art147_gold_cites.all citeMatchesT06 = true := by
  decide +kernel

theorem art147_gold_cites_mutation_detected :
    ({ art := 14700, para := 100, textSha := 0x0 } :: art147_gold_cites).all citeMatchesT06 = false := by
  decide +kernel

/-!
## 2. Shared Typed Outcomes, Submission Channels & Helpers
-/

/-- Typed boolean outcome separating true non-applicability from unresolved missing evidence. -/
inductive Art147TriOutcome where
  | yes
  | no
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Typed cadence outcome separating monthly/quarterly from true non-applicability and unresolved evidence. -/
inductive Art147CadenceOutcome where
  | monthly
  | quarterly
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Submission channel prescribed by Art. 147(16), separating inapplicable and unresolved states. -/
inductive Art147SubmissionChannel where
  | electronicERomaniaPortal
  | paperAtTaxOffice
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Exact 100,000.00 EUR threshold in euro-cents (`Art. 80(2)(b)` & `Art. 147(10)`). -/
private def art147MaxRevenueEurCents : Nat := 10000000

/-- Working-day adjusted deadline for 31 January (`Art. 147(8)` option under CPF Art. 75),
    returning `none` outside the 2025-2032 Romanian holiday table. -/
private def adjustedJan31 (year : Nat) : Option Day :=
  match RoFiscal.L3.CPFBridge.nextWorkingDayVerdict (ymd (year : Int) 1 31) with
  | .value d => some d
  | _ => none

/-!
## 3. Art. 147(1), (1^1), (12), (13), (14), (15), (16) — Monthly D112 Filer Allocation, Agreement Notice & Deadline
-/

/-- Employment, Art. 136(d)-(f) institutional subtype, cross-border, diplomatic, or third-party arrangement under Art. 147.
    Institutional subtypes align directly with `Art146_Gold` so budget-borne vs withheld CAS stays distinct. -/
inductive Art147FilingArrangement where
  | domesticOrAssimilatedEmployer
  | art136dUnemploymentBudget
  | art136dUnemployedSicknessWithheld
  | art136eCnasSicknessWithheld
  | art136fSendingUnitMission
  | foreignEmployerNonEuNonTreaty
  | missionConsulateOrRoRepOffice
  | foreignEmployerEuOrTreaty
  | thirdPartyViaRoEmployer
  | thirdPartyDirectByRoPayer
  | thirdPartyDirectByNonResidentPayer
deriving DecidableEq, Repr

/-- True iff `arr` is one of the three Art. 147(1^1) third-party routes (Art. 146(2^1)-(2^3)). -/
private def Art147FilingArrangement.isThirdParty : Art147FilingArrangement → Bool
  | .thirdPartyViaRoEmployer
  | .thirdPartyDirectByRoPayer
  | .thirdPartyDirectByNonResidentPayer => true
  | _ => false

/-- True iff `arr` is one of the four Art. 136(d)-(f) institutional routes. -/
private def Art147FilingArrangement.isInstitution : Art147FilingArrangement → Bool
  | .art136dUnemploymentBudget
  | .art136dUnemployedSicknessWithheld
  | .art136eCnasSicknessWithheld
  | .art136fSendingUnitMission => true
  | _ => false

/-- Party obligated to submit monthly D112 under Art. 147(1), (1^1), (12), (13), (15). -/
inductive Art147LiableFiler where
  | employerOrAssimilatedPayer
  | art136dToFInstitution
  | missionOrRepOffice
  | romanianResidentThirdPartyPayer
  | individualEmployee
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for `evalArt147FilingDutyAndDeadline`. -/
inductive Art147DutyStatus where
  | determined
  | determinedNominalOnlyOutsideCalendarRange
  | outsideArt147ScopeNoRomanianContributionsDue
  | outsideThirdPartyScopeUnrelatedBenefit
  | beforeFiscalCode2016EffectiveDate
  | beforeArt147_1_1EffectiveDate
  | beforeArt146_2_2EmployerElectionOct2021
  | historicalJanFeb2021DirectRoPayerRequiresReview
  | beforeThirdPartyIncomeExtension2024
  | needsRomanianNexusCheck
  | needsForeignEmployerPresenceCheck
  | needsAgreementConfirmation
  | needsMissionElectionConfirmation
  | needsEmployerElectionConfirmation
  | invalidElectionByIneligibleEmployer
  | unresolvedDirectThirdPartyNoAgreement
  | incompatibleArrangementInputs
  | invalidReferenceMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt147FilingDutyAndDeadline` (`Art. 147(1), (1^1), (12), (13), (14), (15), (16)`). -/
structure Art147FilingDutyFacts where
  arrangement : Art147FilingArrangement
  thirdPartyItem : Art146ThirdPartyItemKind
  thirdPartyRelationship : Art146ThirdPartyRelationship
  employerResidency : Art146EmployerResidencyKind
  romanianNexusAndSocialContribDue : Option Bool
  foreignEmployerHasRoPresence : Option Bool
  agreementWithForeignEmployer : Option Bool
  missionElectsSocialContributions : Option Bool
  employerElectsThirdPartyD112 : Option Bool
  incomeYear : Nat
  incomeMonth : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt147FilingDutyAndDeadline`. Uses typed outcome enums so unresolved states
    never conflate missing evidence with non-applicability or emit fabricated due dates. -/
structure Art147FilingDutyResult where
  status : Art147DutyStatus
  liableFiler : Art147LiableFiler
  payerWithholdsContributions : Art147TriOutcome
  payerPaysContributions : Art147TriOutcome
  individualPaysContributions : Art147TriOutcome
  employerMustNotifyAgreementArt147_14 : Art147TriOutcome
  employerElectionApplied : Art147TriOutcome
  thirdPartyIncomeExtensionApplied : Art147TriOutcome
  d112SubmissionChannel : Art147SubmissionChannel
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
deriving DecidableEq, Repr

/-- Art. 147(1), (1^1), (12), (13), (14), (15), (16): Determine monthly D112 filing duty, payer withholding
    vs payment incidence (separating budget-borne unemployment/sending-unit CAS from withheld sickness CAS),
    individual payment duty, independent Art. 147(14) agreement notice, electronic e-Romania channel, and
    the monthly 25th deadline (with CPF Art. 75 and Art. 155(2) Dec 21 rollback within 2025-2032).
    Enforces Law 227/2015 entry into force (Jan 2016), Law 296/2020 Art. I pct. 109 & Art. VII(1)(c)
    (Jan 2021 for Art. 147(1^1)), and OUG 115/2023 Art. LIII pct. 98, 100 & Art. LVII(2) (Jan 2024 for
    non-benefit third-party income). For Art. 80(2) quarterly employers, check regime rule first. -/
def evalArt147FilingDutyAndDeadline (f : Art147FilingDutyFacts) : Art147FilingDutyResult :=
  let agreementNotice : Art147TriOutcome :=
    if f.arrangement == .missionConsulateOrRoRepOffice ||
       f.employerResidency != .foreignEuOrTreatyEmployer then .notApplicable
    else
      match f.foreignEmployerHasRoPresence, f.agreementWithForeignEmployer with
      | some true, _ => .no
      | some false, some true => .yes
      | some false, some false => .no
      | _, _ => .unresolved
  let tpExtOutcome : Art147TriOutcome :=
    if !f.arrangement.isThirdParty then .notApplicable
    else if f.thirdPartyItem == .thirdPartyEmploymentIncome then
      if f.incomeYear ≥ 2024 then .yes else .notApplicable
    else .no
  let notAppRes (st : Art147DutyStatus) : Art147FilingDutyResult := {
    status := st
    liableFiler := .notApplicable
    payerWithholdsContributions := .notApplicable
    payerPaysContributions := .notApplicable
    individualPaysContributions := .notApplicable
    employerMustNotifyAgreementArt147_14 := .notApplicable
    employerElectionApplied := .notApplicable
    thirdPartyIncomeExtensionApplied := .notApplicable
    d112SubmissionChannel := .notApplicable
    nominalDueDay := none
    adjustedDueDay := none
  }
  let unresRes (st : Art147DutyStatus)
      (notifyOpt : Art147TriOutcome := .unresolved)
      (tpExtOpt : Art147TriOutcome := .unresolved) : Art147FilingDutyResult := {
    status := st
    liableFiler := .unresolved
    payerWithholdsContributions := .unresolved
    payerPaysContributions := .unresolved
    individualPaysContributions := .unresolved
    employerMustNotifyAgreementArt147_14 := notifyOpt
    employerElectionApplied := .unresolved
    thirdPartyIncomeExtensionApplied := tpExtOpt
    d112SubmissionChannel := .unresolved
    nominalDueDay := none
    adjustedDueDay := none
  }
  let okDue (filer : Art147LiableFiler)
      (payerWithholds payerPays indPays notifyAgr elec : Art147TriOutcome)
      (dueY dueM : Nat) (nomDay : Day) : Art147FilingDutyResult :=
    let adj := adjustedDue25 dueY dueM
    let st : Art147DutyStatus :=
      match adj with
      | some _ => .determined
      | none => .determinedNominalOnlyOutsideCalendarRange
    {
      status := st
      liableFiler := filer
      payerWithholdsContributions := payerWithholds
      payerPaysContributions := payerPays
      individualPaysContributions := indPays
      employerMustNotifyAgreementArt147_14 := notifyAgr
      employerElectionApplied := elec
      thirdPartyIncomeExtensionApplied := tpExtOutcome
      d112SubmissionChannel := .electronicERomaniaPortal
      nominalDueDay := some nomDay
      adjustedDueDay := adj
    }
  match nominalDue25 f.incomeYear f.incomeMonth false with
  | none => unresRes .invalidReferenceMonth
  | some (mY, mM, mNom) =>
      -- Law 227/2015 entered into force on 1 January 2016.
      if f.incomeYear < 2016 then
        unresRes .beforeFiscalCode2016EffectiveDate .notApplicable .notApplicable
      else
        let incompatibleItemRel : Bool :=
          if f.arrangement.isThirdParty then
            f.thirdPartyItem == .notThirdParty || f.thirdPartyRelationship == .notApplicableDirectPay
          else
            f.thirdPartyItem != .notThirdParty || f.thirdPartyRelationship != .notApplicableDirectPay
        let incompatibleResidency : Bool :=
          if f.arrangement.isInstitution then
            f.employerResidency != .notApplicableInstitution
          else
            match f.arrangement with
            | .domesticOrAssimilatedEmployer | .thirdPartyViaRoEmployer =>
                f.employerResidency != .romanianResidentEmployer
            | .foreignEmployerEuOrTreaty =>
                f.employerResidency != .foreignEuOrTreatyEmployer
            | .foreignEmployerNonEuNonTreaty =>
                f.employerResidency != .foreignNonEuNonTreatyEmployer
            | .missionConsulateOrRoRepOffice
            | .thirdPartyDirectByRoPayer | .thirdPartyDirectByNonResidentPayer =>
                f.employerResidency == .notApplicableInstitution
            | _ => false
        let incompatibleElection : Bool :=
          (f.employerElectsThirdPartyD112 == some true && f.arrangement != .thirdPartyDirectByNonResidentPayer) ||
          (f.missionElectsSocialContributions.isSome && f.arrangement != .missionConsulateOrRoRepOffice)
        if incompatibleItemRel || incompatibleResidency || incompatibleElection then
          unresRes .incompatibleArrangementInputs
        else if f.arrangement.isThirdParty && f.incomeYear < 2021 then
          -- Law 296/2020 Art. I pct. 109 & Art. VII(1)(c): Art. 147(1^1) applies from January 2021 income.
          unresRes .beforeArt147_1_1EffectiveDate agreementNotice .notApplicable
        else if f.arrangement.isThirdParty &&
                f.thirdPartyItem == .thirdPartyEmploymentIncome &&
                f.incomeYear < 2024 then
          -- OUG 115/2023 Art. LIII pct. 98, 100 & Art. LVII(2): non-benefit third-party income extension applies from January 2024.
          unresRes .beforeThirdPartyIncomeExtension2024 agreementNotice .notApplicable
        else if f.arrangement.isThirdParty && f.thirdPartyRelationship == .unrelatedNoQualifyingBasis then
          notAppRes .outsideThirdPartyScopeUnrelatedBenefit
        else
          match f.romanianNexusAndSocialContribDue with
          | some false => notAppRes .outsideArt147ScopeNoRomanianContributionsDue
          | none => unresRes .needsRomanianNexusCheck agreementNotice tpExtOutcome
          | some true =>
              match f.arrangement with
              | .domesticOrAssimilatedEmployer =>
                  okDue .employerOrAssimilatedPayer .yes .yes .no .notApplicable .notApplicable mY mM mNom
              | .art136dUnemploymentBudget =>
                  -- Art. 143(3)/(5) & Art. 147(1): ANOFM/AJOFM pays from budget (no withholding) and files D112.
                  okDue .art136dToFInstitution .no .yes .no .notApplicable .notApplicable mY mM mNom
              | .art136dUnemployedSicknessWithheld =>
                  -- Art. 143(4) & Art. 147(1): ANOFM/AJOFM withholds CAS from sickness allowance, pays, and files D112.
                  okDue .art136dToFInstitution .yes .yes .no .notApplicable .notApplicable mY mM mNom
              | .art136eCnasSicknessWithheld =>
                  -- Art. 144 & Art. 147(1): CNAS/CAS withholds CAS from FNUASS sickness allowance, pays, and files D112.
                  okDue .art136dToFInstitution .yes .yes .no .notApplicable .notApplicable mY mM mNom
              | .art136fSendingUnitMission =>
                  -- Art. 145 & Art. 147(1): sending unit pays CAS (no withholding from net) and files D112.
                  okDue .art136dToFInstitution .no .yes .no .notApplicable .notApplicable mY mM mNom
              | .foreignEmployerNonEuNonTreaty =>
                  -- Art. 147(1): individual files monthly D112 by 25th of following month.
                  okDue .individualEmployee .no .no .yes .notApplicable .notApplicable mY mM mNom
              | .missionConsulateOrRoRepOffice =>
                  -- Art. 147(12): requires explicit social-contribution filing & payment election (not just PIT).
                  match f.missionElectsSocialContributions with
                  | none => unresRes .needsMissionElectionConfirmation .notApplicable .notApplicable
                  | some true => okDue .missionOrRepOffice .yes .yes .no .notApplicable .yes mY mM mNom
                  | some false => okDue .individualEmployee .no .no .yes .notApplicable .no mY mM mNom
              | .foreignEmployerEuOrTreaty =>
                  -- Art. 147(13), (14), (15): gated on absence of RO seat/PE/rep office and employee agreement.
                  match f.foreignEmployerHasRoPresence with
                  | none => unresRes .needsForeignEmployerPresenceCheck .unresolved .notApplicable
                  | some true =>
                      -- Has RO seat/PE/rep office -> ordinary Art. 147(1) employer filing.
                      okDue .employerOrAssimilatedPayer .yes .yes .no .no .notApplicable mY mM mNom
                  | some false =>
                      match f.agreementWithForeignEmployer with
                      | none => unresRes .needsAgreementConfirmation .unresolved .notApplicable
                      | some true =>
                          -- Art. 147(13) & (14): individual files D112 & pays; employer must notify ANAF of agreement.
                          okDue .individualEmployee .no .no .yes .yes .notApplicable mY mM mNom
                      | some false =>
                          -- Art. 147(15): foreign employer pays employer contributions, withholds/pays employee ones, and files D112.
                          okDue .employerOrAssimilatedPayer .yes .yes .no .no .notApplicable mY mM mNom
              | .thirdPartyViaRoEmployer =>
                  -- Art. 147(1^1) -> Art. 146(2^1)(a): Romanian resident employer files D112.
                  okDue .employerOrAssimilatedPayer .yes .yes .no .notApplicable .notApplicable mY mM mNom
              | .thirdPartyDirectByRoPayer =>
                  -- Art. 147(1^1) -> Art. 146(2^1)(b): OUG 13/2021 Art. I pct. 8 & Art. V(1)(a) introduced the
                  -- direct Romanian payer exception for foreign EU/treaty employers lacking RO presence starting
                  -- March 2021 income; earlier Jan-Feb 2021 income under original Law 296/2020 text is referred!
                  let ym : Nat := f.incomeYear * 12 + f.incomeMonth
                  if f.employerResidency == .foreignEuOrTreatyEmployer &&
                     f.thirdPartyRelationship == .employmentContract then
                    if ym < 2021 * 12 + 3 then
                      unresRes .historicalJanFeb2021DirectRoPayerRequiresReview agreementNotice tpExtOutcome
                    else
                      match f.foreignEmployerHasRoPresence with
                      | none => unresRes .needsForeignEmployerPresenceCheck .unresolved tpExtOutcome
                      | some true =>
                          okDue .romanianResidentThirdPartyPayer .yes .yes .no .no .notApplicable mY mM mNom
                      | some false =>
                          match f.agreementWithForeignEmployer with
                          | none => unresRes .needsAgreementConfirmation .unresolved tpExtOutcome
                          | some true =>
                              okDue .individualEmployee .no .no .yes .yes .notApplicable mY mM mNom
                          | some false =>
                              unresRes .unresolvedDirectThirdPartyNoAgreement .no tpExtOutcome
                  else
                    okDue .romanianResidentThirdPartyPayer .yes .yes .no agreementNotice .notApplicable mY mM mNom
              | .thirdPartyDirectByNonResidentPayer =>
                  -- Art. 147(1^1) -> Art. 146(2^1)(c) & (2^2): OG 8/2021 Art. I pct. 29-30 & Art. III(1)(c)
                  -- introduced the Art. 146(2^2) employer election starting October 2021 income (ym >= 2021*12+10)!
                  -- Before October 2021, reject purported elections, keep the ordinary individual route without
                  -- prompting for the unavailable election, and preserve the independent Art. 147(14) notice!
                  let ym : Nat := f.incomeYear * 12 + f.incomeMonth
                  if ym < 2021 * 12 + 10 then
                    match f.employerElectsThirdPartyD112 with
                    | some true =>
                        unresRes .beforeArt146_2_2EmployerElectionOct2021 agreementNotice tpExtOutcome
                    | _ =>
                        okDue .individualEmployee .no .no .yes agreementNotice .notApplicable mY mM mNom
                  else
                    let eligible : Bool :=
                      f.employerResidency == .romanianResidentEmployer ||
                      f.employerResidency == .foreignEuOrTreatyEmployer
                    if !eligible then
                      match f.employerElectsThirdPartyD112 with
                      | some true => unresRes .invalidElectionByIneligibleEmployer agreementNotice tpExtOutcome
                      | _ => okDue .individualEmployee .no .no .yes agreementNotice .no mY mM mNom
                    else
                      match f.employerElectsThirdPartyD112 with
                      | none => unresRes .needsEmployerElectionConfirmation agreementNotice tpExtOutcome
                      | some true =>
                          okDue .employerOrAssimilatedPayer .yes .yes .no agreementNotice .yes mY mM mNom
                      | some false =>
                          okDue .individualEmployee .no .no .yes agreementNotice .no mY mM mNom

/-!
## 4. Art. 147(3), (3^1), (3^2) — Rectifying D112 Declarations for Prior Periods
-/

/-- Retroactive or cumulative basis requiring rectifying D112 returns under Art. 147(3), (3^1), (3^2).
    Separates final judgments from first-instance judgments enforceable by law (added by Law 296/2020 I.110). -/
inductive Art147RectifyingKind where
  | cumulativeUnemploymentArt146_10
  | cumulativeSicknessArt146_11
  | judicialSalaryOrReinstatementFinalArt147_3
  | judicialSalaryOrReinstatementFirstInstanceArt147_3
  | statutorySalaryArrearsArt147_3_1
  | judicialWorkingConditionsReclassArt147_3_2
deriving DecidableEq, Repr

/-- Event anchoring the 25th-of-following-month rectifying D112 filing deadline. -/
inductive Art147RectifyingTrigger where
  | paymentDate
  | judgmentEnforceabilityDate
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for `evalArt147RectifyingReturns`. -/
inductive Art147RectifyingStatus where
  | determined
  | determinedNominalOnlyOutsideCalendarRange
  | outsideRectifyingScope
  | outsideOug158Art40Term
  | needsQualifyingBasisConfirmation
  | needsOug158Art40Confirmation
  | needsOug84Dec2016PaymentDay
  | beforeFiscalCode2016EffectiveDate
  | beforeArt147_3_1EffectiveDate
  | beforeArt147_3_2EffectiveDate
  | beforeLaw296Art147_3WordingEffectiveDate
  | unresolvedLaw296TransitionPeriod
  | historicalArt147_3WordingRequiresSeparateReview
  | historicalPre2016ReferencePeriodRequiresReview
  | invalidTriggerMonth
  | invalidAffectedPeriods
  | invalidFutureReferencePeriod
deriving DecidableEq, Repr

/-- One prior period affected by retroactive salary, reclassification, or cumulative benefit payment. -/
structure Art147AffectedPeriod where
  refYear : Nat
  refMonth : Nat
deriving DecidableEq, Repr

/-- Inputs for `evalArt147RectifyingReturns` (`Art. 147(3), (3^1), (3^2)`).
    `triggerDay` is optional and only required for December 2016 `(3^1)` payments (OUG 84/2016 effective 6 Dec 2016). -/
structure Art147RectifyingFacts where
  kind : Art147RectifyingKind
  triggerYear : Nat
  triggerMonth : Nat
  triggerDay : Option Nat
  qualifyingLegalBasisConfirmed : Option Bool
  withinOug158Art40Term : Option Bool
  affectedPeriods : List Art147AffectedPeriod
deriving DecidableEq, Repr

/-- Result for `evalArt147RectifyingReturns`. -/
structure Art147RectifyingResult where
  status : Art147RectifyingStatus
  requiresRectifyingD112PerAffectedMonth : Art147TriOutcome
  distinctAffectedMonthsCount : Option Nat
  deadlineTrigger : Art147RectifyingTrigger
  d112SubmissionChannel : Art147SubmissionChannel
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
deriving DecidableEq, Repr

/-- Deduplicate `(refYear, refMonth)` affected periods so multiple items in the same month produce
    exactly one rectifying D112 return for that month. -/
private def dedupAffectedPeriods : List Art147AffectedPeriod → List Art147AffectedPeriod
  | [] => []
  | h :: t =>
      let rest := dedupAffectedPeriods t
      if rest.any (fun p => p.refYear == h.refYear && p.refMonth == h.refMonth) then rest
      else h :: rest

/-- Art. 147(3), (3^1), (3^2): Determine rectifying D112 filing obligations (one rectifying declaration
    per distinct affected month), enforcing:
    - Law 227/2015 entry into force (`triggerYear ≥ 2016`);
    - OUG 84/2016 Art. I pct. 17 & Art. VII(1) effective `6 December 2016` for `(3^1)`;
    - Law 296/2020 Art. I pct. 111 & Art. VII(1)(c) per-reference-month `refYear ≥ 2021` for `(3^2)`
      (referring mixed pre-2021 and 2021+ sets, aligned with `Art146_Gold`);
    - Law 296/2020 Art. I pct. 110 & Art. VII(1)(c) effective Jan 2021 for `(3)` first-instance orders
      and referral of older pre-2021 `(3)` facts needing prior statutory wording;
    - Art. 40 OUG 158/2005 for `(11)` and the 25th-of-following-month deadline (payment vs enforceability). -/
def evalArt147RectifyingReturns (f : Art147RectifyingFacts) : Art147RectifyingResult :=
  let noRes (st : Art147RectifyingStatus) (notApp : Bool := false) : Art147RectifyingResult := {
    status := st
    requiresRectifyingD112PerAffectedMonth := if notApp then .notApplicable else .unresolved
    distinctAffectedMonthsCount := none
    deadlineTrigger := if notApp then .notApplicable else .unresolved
    d112SubmissionChannel := if notApp then .notApplicable else .unresolved
    nominalDueDay := none
    adjustedDueDay := none
  }
  let triggerDayInvalid : Bool :=
    match f.triggerDay with
    | none => false
    | some d => !validDate (f.triggerYear : Int) f.triggerMonth d
  match nominalDue25 f.triggerYear f.triggerMonth false with
  | none => noRes .invalidTriggerMonth
  | some (dueY, dueM, nomDay) =>
      if triggerDayInvalid then
        noRes .invalidTriggerMonth
      -- Law 227/2015 entered into force on 1 January 2016.
      else if f.triggerYear < 2016 then
        noRes .beforeFiscalCode2016EffectiveDate
      -- Law 296/2020 Art. I pct. 111 & Art. VII(1)(c): Art. 147(3^2) applies from income attributable
      -- to January 2021 (`refYear ≥ 2021`). Triggers before 2021 cannot have strictly prior 2021+ months.
      else if f.kind == .judicialWorkingConditionsReclassArt147_3_2 && f.triggerYear < 2021 then
        noRes .beforeArt147_3_2EffectiveDate
      -- Law 296/2020 Art. I pct. 110 & Art. VII(1)(c): first-instance enforceable orders added to (3) from Jan 2021.
      else if f.kind == .judicialSalaryOrReinstatementFirstInstanceArt147_3 && f.triggerYear < 2021 then
        noRes .beforeLaw296Art147_3WordingEffectiveDate
      -- Older pre-2021 Art. 147(3) facts require the prior statutory wording rather than the pinned 2026 text.
      else if (f.kind == .judicialSalaryOrReinstatementFinalArt147_3 ||
               f.kind == .cumulativeUnemploymentArt146_10 ||
               f.kind == .cumulativeSicknessArt146_11) && f.triggerYear < 2021 then
        noRes .historicalArt147_3WordingRequiresSeparateReview
      -- OUG 84/2016 Art. I pct. 17 & Art. VII(1): Art. 147(3^1) took effect on 6 December 2016.
      else if f.kind == .statutorySalaryArrearsArt147_3_1 &&
              f.triggerYear == 2016 && f.triggerMonth < 12 then
        noRes .beforeArt147_3_1EffectiveDate
      else if f.kind == .statutorySalaryArrearsArt147_3_1 &&
              f.triggerYear == 2016 && f.triggerMonth == 12 && f.triggerDay.isNone then
        noRes .needsOug84Dec2016PaymentDay
      else if f.kind == .statutorySalaryArrearsArt147_3_1 &&
              f.triggerYear == 2016 && f.triggerMonth == 12 &&
              (match f.triggerDay with | some d => d < 6 | none => false) then
        noRes .beforeArt147_3_1EffectiveDate
      else
        match f.qualifyingLegalBasisConfirmed with
        | none => noRes .needsQualifyingBasisConfirmation
        | some false => noRes .outsideRectifyingScope true
        | some true =>
            let art40Gate : Option (Art147RectifyingStatus × Bool) :=
              if f.kind != .cumulativeSicknessArt146_11 then none
              else
                match f.withinOug158Art40Term with
                | none => some (.needsOug158Art40Confirmation, false)
                | some false => some (.outsideOug158Art40Term, true)
                | some true => none
            match art40Gate with
            | some (st, notApp) => noRes st notApp
            | none =>
                let validShape : Bool :=
                  !f.affectedPeriods.isEmpty &&
                  f.affectedPeriods.all (fun p => 1 ≤ p.refMonth && p.refMonth ≤ 12 && p.refYear ≥ 1990)
                if !validShape then
                  noRes .invalidAffectedPeriods
                else
                  let strictlyPrior : Bool :=
                    f.kind == .statutorySalaryArrearsArt147_3_1 ||
                    f.kind == .judicialWorkingConditionsReclassArt147_3_2
                  let trigYm : Nat := f.triggerYear * 12 + f.triggerMonth
                  let periodsOk : Bool :=
                    f.affectedPeriods.all fun p =>
                      let refYm := p.refYear * 12 + p.refMonth
                      if strictlyPrior then refYm < trigYm else refYm ≤ trigYm
                  if !periodsOk then
                    noRes .invalidFutureReferencePeriod
                  -- Per-income-month Law 296/2020 VII(1)(c) gate for (3^2) (aligned with Art146_Gold):
                  else if f.kind == .judicialWorkingConditionsReclassArt147_3_2 &&
                          f.affectedPeriods.all (fun p => p.refYear < 2021) then
                    noRes .beforeArt147_3_2EffectiveDate
                  else if f.kind == .judicialWorkingConditionsReclassArt147_3_2 &&
                          f.affectedPeriods.any (fun p => p.refYear < 2021) then
                    noRes .unresolvedLaw296TransitionPeriod
                  -- Per-income-month Law 296/2020 VII(1)(c) gate for (3) first-instance orders:
                  else if f.kind == .judicialSalaryOrReinstatementFirstInstanceArt147_3 &&
                          f.affectedPeriods.all (fun p => p.refYear < 2021) then
                    noRes .beforeLaw296Art147_3WordingEffectiveDate
                  else if f.kind == .judicialSalaryOrReinstatementFirstInstanceArt147_3 &&
                          f.affectedPeriods.any (fun p => p.refYear < 2021) then
                    noRes .unresolvedLaw296TransitionPeriod
                  -- Older pre-2021 reference periods on other (3) routes require prior statutory wording:
                  else if (f.kind == .judicialSalaryOrReinstatementFinalArt147_3 ||
                           f.kind == .cumulativeUnemploymentArt146_10 ||
                           f.kind == .cumulativeSicknessArt146_11) &&
                          f.affectedPeriods.any (fun p => p.refYear < 2021) then
                    noRes .historicalArt147_3WordingRequiresSeparateReview
                  -- Pre-2016 reference periods on (3^1) precede Law 227/2015:
                  else if f.kind == .statutorySalaryArrearsArt147_3_1 &&
                          f.affectedPeriods.any (fun p => p.refYear < 2016) then
                    noRes .historicalPre2016ReferencePeriodRequiresReview
                  else
                    let distinct := dedupAffectedPeriods f.affectedPeriods
                    let adj := adjustedDue25 dueY dueM
                    let st : Art147RectifyingStatus :=
                      match adj with
                      | some _ => .determined
                      | none => .determinedNominalOnlyOutsideCalendarRange
                    let trig : Art147RectifyingTrigger :=
                      if f.kind == .judicialWorkingConditionsReclassArt147_3_2 then
                        .judgmentEnforceabilityDate
                      else .paymentDate
                    {
                      status := st
                      requiresRectifyingD112PerAffectedMonth := .yes
                      distinctAffectedMonthsCount := some distinct.length
                      deadlineTrigger := trig
                      d112SubmissionChannel := .electronicERomaniaPortal
                      nominalDueDay := some nomDay
                      adjustedDueDay := adj
                    }

/-!
## 5. Art. 147(4)-(10), (16) & Art. 80(2)-(4) — Quarterly vs Monthly Regime, Complete Exact Mean, FS Revenue & Options
-/

/-- Employer entity category under Art. 80(2), (4) & Art. 147(4), (10).
    `pfaIndividualOrUnincorporatedAssocArt80_2_d` covers PFA, II, liberal professions, individuals carrying out
    profit-making activities, and unincorporated associations of individuals (requiring CIM employees). -/
inductive Art147EmployerCategory where
  | publicInstitutionArt80_4
  | ngoNonProfitArt80_2_a
  | profitTaxCompanyArt80_2_b
  | microenterpriseArt80_2_c
  | pfaIndividualOrUnincorporatedAssocArt80_2_d
deriving DecidableEq, Repr

/-- One prior-year monthly D112 employee headcount entry (`Art. 147(6)`). -/
structure Art147MonthlyHeadcount where
  month : Nat
  employeeCount : Nat
deriving DecidableEq, Repr

/-- Outcome status for `evalArt147QuarterlyRegimeAndOptions`. -/
inductive Art147RegimeStatus where
  | determined
  | determinedNominalOnlyOutsideCalendarRange
  | continuingPriorMonthlyOption
  | continuingPriorMonthlyOptionTimelinessUnresolved
  | lateOptionRetainsContinuingMonthlyElection
  | optionFiledAfterJan31DeadlineRemainsQuarterly
  | mandatoryMonthlyIneligibleForQuarterlyOptions
  | returnToQuarterlyFailedMandatoryMonthly
  | returnOptionNotApplicableNoPriorMonthlyOption
  | outsideArt80_2_dNoCimEmployees
  | beforeFiscalCode2016EffectiveDate
  | outsideCalendarRangeOptionTimelinessUnresolved
  | optionFiledOutsideTargetElectionYear
  | optionFiledBeforeIncorporationMonth
  | needsArt80_2_dCimEmploymentConfirmation
  | needsPriorYearMonthlyEmployeeCounts
  | incompletePriorYearMonthlyEmployeeCounts
  | partialPriorYearPeriodRequiresSeparateReview
  | needsFinancialStatementsRevenueConfirmation
  | missingFinancialStatementsEvidence
  | needsPriorYearRevenueAmount
  | needsFiscalRegistrationDeclarationConfirmation
  | needsStartupEmployeeEstimate
  | needsStartupRevenueEstimate
  | needsStartupEmployeeAndRevenueEstimates
  | needsIncorporationMonthInYear
  | needsPriorMonthlyOptionStatus
  | needsOptionFilingDate
  | needsReturnToQuarterlyOptionConfirmation
  | incompatibleOptionInputs
  | invalidPriorYearMonthlyCounts
  | invalidReferenceMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt147QuarterlyRegimeAndOptions` (`Art. 147(4)-(10), (16)` & `Art. 80(2)-(4)`). -/
structure Art147RegimeFacts where
  employerCategory : Art147EmployerCategory
  taxYear : Nat
  referenceMonth : Nat
  isNewlyIncorporatedInYear : Bool
  incorporationMonthInYear : Option Nat
  hasEmployeesUnderCimArt80_2_d : Option Bool
  priorYearOperatingMonthsCount : Option Nat
  priorYearMonthlyEmployees : List Art147MonthlyHeadcount
  priorYearRevenueFromFsConfirmed : Option Bool
  priorYearTotalRevenueEurCents : Option Nat
  declaredEstimatesAtFiscalRegistration : Option Bool
  estimatedAvgEmployeesHundredths : Option Nat
  estimatedTotalRevenueEurCents : Option Nat
  hadPriorMonthlyOptionArt147_8 : Option Bool
  optsForMonthlyFilingArt147_8 : Bool
  optionFiledDay : Option Day
  returningToQuarterlyArt147_9 : Bool
  returnOptionFiledForYear : Option Bool
deriving DecidableEq, Repr

/-- Result for `evalArt147QuarterlyRegimeAndOptions`. -/
structure Art147RegimeResult where
  status : Art147RegimeStatus
  qualifiesForQuarterlyByLaw : Art147TriOutcome
  effectiveCadence : Art147CadenceOutcome
  separateD112PerQuarterMonthRequired : Art147TriOutcome
  declarationsPerFilingCycle : Option Nat
  priorYearAvgEmployeesExact : Option Rat
  optionEffectiveFromMonth : Option Nat
  d112SubmissionChannel : Art147SubmissionChannel
  art147_8OptionSubmissionChannel : Art147SubmissionChannel
  nominalOptionDeadline : Option Day
  adjustedOptionDeadline : Option Day
  nominalD112DueDay : Option Day
  adjustedD112DueDay : Option Day
deriving DecidableEq, Repr

/-- True iff `xs` contains duplicate month entries. -/
private def hasDuplicateHeadcountMonth : List Art147MonthlyHeadcount → Bool
  | [] => false
  | h :: t => t.any (fun x => x.month == h.month) || hasDuplicateHeadcountMonth t

/-- Art. 147(4)-(10), (16) & Art. 80(2)-(4): Determine statutory quarterly vs monthly D112 eligibility
    and options:
    - Requires all 12 prior-year monthly D112 entries under Art. 147(6) (strictly `< 3` exact mean),
      rejecting incomplete subsets and referring partial prior-year existence;
    - Requires Art. 80(2)(d) CIM employment confirmation for PFA/II/liberal professions/individuals/unincorporated associations;
    - Computes mid-quarter startup declaration counts from `incorporationMonthInYear` under Art. 147(10);
    - Binds fresh Art. 147(8) options to `taxYear` (`≥ Jan 1`), withholds timeliness when the 2025-2032
      holiday calendar is unavailable after Jan 31, and prescribes paper ONLY for `(8)` under Art. 147(16);
    - Establishes `hadPriorMonthlyOptionArt147_8` for Art. 147(9) and continuing-elector vs default-quarterly
      cases, and preserves known mandatory monthly cadence when a return option fails eligibility. -/
def evalArt147QuarterlyRegimeAndOptions (f : Art147RegimeFacts) : Art147RegimeResult :=
  let noRes (st : Art147RegimeStatus)
      (qual : Art147TriOutcome := .unresolved)
      (avgOpt : Option Rat := none)
      (notApp : Bool := false) : Art147RegimeResult := {
    status := st
    qualifiesForQuarterlyByLaw := qual
    effectiveCadence := if notApp then .notApplicable else .unresolved
    separateD112PerQuarterMonthRequired := if notApp then .notApplicable else .unresolved
    declarationsPerFilingCycle := none
    priorYearAvgEmployeesExact := avgOpt
    optionEffectiveFromMonth := none
    d112SubmissionChannel := if notApp then .notApplicable else .unresolved
    art147_8OptionSubmissionChannel := if notApp then .notApplicable else .unresolved
    nominalOptionDeadline := none
    adjustedOptionDeadline := none
    nominalD112DueDay := none
    adjustedD112DueDay := none
  }
  let finalize (stOverride : Option Art147RegimeStatus) (qual : Bool) (cad : Art146PaymentCadence)
      (avgOpt : Option Rat) (effFromOpt : Option Nat)
      (optChan : Art147SubmissionChannel) (nomOptDay adjOptDay : Option Day) : Art147RegimeResult :=
    let isQ : Bool := cad == .quarterly
    let declCountExcept : Except Art147RegimeResult Nat :=
      if !isQ then .ok 1
      else if !f.isNewlyIncorporatedInYear then .ok 3
      else
        match f.incorporationMonthInYear with
        | none => .error (noRes .needsIncorporationMonthInYear (if qual then .yes else .no) avgOpt)
        | some incM =>
            let qStart : Nat := ((f.referenceMonth - 1) / 3) * 3 + 1
            let qEnd : Nat := qStart + 2
            let firstM : Nat := if incM > qStart then incM else qStart
            .ok (qEnd - firstM + 1)
    match declCountExcept with
    | .error errRes => errRes
    | .ok declCnt =>
        match nominalDue25 f.taxYear f.referenceMonth isQ with
        | none => noRes .invalidReferenceMonth (if qual then .yes else .no) avgOpt
        | some (dueY, dueM, nomDay) =>
            let adj := adjustedDue25 dueY dueM
            let st : Art147RegimeStatus :=
              match stOverride with
              | some s => s
              | none =>
                  match adj with
                  | some _ => .determined
                  | none => .determinedNominalOnlyOutsideCalendarRange
            {
              status := st
              qualifiesForQuarterlyByLaw := if qual then .yes else .no
              effectiveCadence := if isQ then .quarterly else .monthly
              separateD112PerQuarterMonthRequired := if isQ then .yes else .no
              declarationsPerFilingCycle := some declCnt
              priorYearAvgEmployeesExact := avgOpt
              optionEffectiveFromMonth := effFromOpt
              d112SubmissionChannel := .electronicERomaniaPortal
              art147_8OptionSubmissionChannel := optChan
              nominalOptionDeadline := nomOptDay
              adjustedOptionDeadline := adjOptDay
              nominalD112DueDay := some nomDay
              adjustedD112DueDay := adj
            }
  if f.referenceMonth < 1 || f.referenceMonth > 12 then
    noRes .invalidReferenceMonth
  else if f.taxYear < 2016 then
    noRes .beforeFiscalCode2016EffectiveDate
  else if !f.isNewlyIncorporatedInYear && f.incorporationMonthInYear.isSome then
    noRes .incompatibleOptionInputs
  else if f.isNewlyIncorporatedInYear && f.hadPriorMonthlyOptionArt147_8 == some true then
    noRes .incompatibleOptionInputs
  else if (match f.incorporationMonthInYear with
           | none => false
           | some incM => incM < 1 || incM > 12 || incM > f.referenceMonth) then
    noRes .invalidReferenceMonth
  else
    -- Step 1: Determine statutory quarterly eligibility (`Art. 80(2),(4)` & `Art. 147(4),(6),(7),(10)`).
    let eligibility : Except Art147RegimeResult (Bool × Option Rat) :=
      match f.employerCategory with
      | .publicInstitutionArt80_4 => .ok (false, none)
      | .ngoNonProfitArt80_2_a => .ok (true, none)
      | .pfaIndividualOrUnincorporatedAssocArt80_2_d =>
          match f.hasEmployeesUnderCimArt80_2_d with
          | none => .error (noRes .needsArt80_2_dCimEmploymentConfirmation)
          | some false => .error (noRes .outsideArt80_2_dNoCimEmployees .no none true)
          | some true => .ok (true, none)
      | .profitTaxCompanyArt80_2_b | .microenterpriseArt80_2_c =>
          let needsRev : Bool := f.employerCategory == .profitTaxCompanyArt80_2_b
          if f.isNewlyIncorporatedInYear then
            -- Art. 147(10): must declare estimates with fiscal registration (< 3 employees, and <= 100,000 EUR for lit. b)).
            -- Short-circuit conclusive disqualifiers on conjunctive Art. 80(2)(b) thresholds!
            match f.declaredEstimatesAtFiscalRegistration with
            | none => .error (noRes .needsFiscalRegistrationDeclarationConfirmation)
            | some false => .ok (false, none)
            | some true =>
                let empFail : Bool :=
                  match f.estimatedAvgEmployeesHundredths with
                  | some estEmpH => estEmpH ≥ 300
                  | none => false
                let revFail : Bool :=
                  needsRev &&
                  match f.estimatedTotalRevenueEurCents with
                  | some estRev => estRev > art147MaxRevenueEurCents
                  | none => false
                if empFail || revFail then
                  .ok (false, none)
                else
                  match f.estimatedAvgEmployeesHundredths, needsRev, f.estimatedTotalRevenueEurCents with
                  | none, false, _ => .error (noRes .needsStartupEmployeeEstimate)
                  | none, true, none => .error (noRes .needsStartupEmployeeAndRevenueEstimates)
                  | none, true, some _ => .error (noRes .needsStartupEmployeeEstimate)
                  | some _, true, none => .error (noRes .needsStartupRevenueEstimate)
                  | some estEmpH, true, some estRev =>
                      .ok (estEmpH < 300 && estRev ≤ art147MaxRevenueEurCents, none)
                  | some estEmpH, false, _ =>
                      .ok (estEmpH < 300, none)
          else
            -- Art. 147(6)-(7): evaluate headcount & revenue prongs, keeping structural validation strict
            -- while immediately concluding mandatory monthly when EITHER conjunctive Art. 80(2)(b) prong conclusively fails!
            let hcStructInvalid : Bool :=
              !f.priorYearMonthlyEmployees.isEmpty &&
              (f.priorYearMonthlyEmployees.length > 12 ||
               hasDuplicateHeadcountMonth f.priorYearMonthlyEmployees ||
               !f.priorYearMonthlyEmployees.all (fun x => 1 ≤ x.month && x.month ≤ 12))
            let opCountInvalid : Bool :=
              match f.priorYearOperatingMonthsCount with
              | some k => k < 1 || k > 12
              | none => false
            if hcStructInvalid || opCountInvalid then
              .error (noRes .invalidPriorYearMonthlyCounts)
            else
              let empRes : Except Art147RegimeStatus (Bool × Rat) :=
                if f.priorYearMonthlyEmployees.isEmpty then
                  .error .needsPriorYearMonthlyEmployeeCounts
                else
                  let cnt : Nat := f.priorYearMonthlyEmployees.length
                  let periodCheck : Option Art147RegimeStatus :=
                    match f.priorYearOperatingMonthsCount with
                    | none =>
                        if cnt < 12 then some .incompletePriorYearMonthlyEmployeeCounts else none
                    | some k =>
                        if cnt != k then some .incompletePriorYearMonthlyEmployeeCounts
                        else if k < 12 then some .partialPriorYearPeriodRequiresSeparateReview
                        else none
                  match periodCheck with
                  | some errSt => .error errSt
                  | none =>
                      let sumEmp : Nat := f.priorYearMonthlyEmployees.foldl (fun acc x => acc + x.employeeCount) 0
                      let avgRat : Rat := (sumEmp : Rat) / (12 : Rat)
                      .ok (sumEmp < 36, avgRat)
              if !needsRev then
                match empRes with
                | .error errSt => .error (noRes errSt)
                | .ok (empOk, avgRat) => .ok (empOk, some avgRat)
              else
                let avgOpt : Option Rat :=
                  match empRes with
                  | .ok (_, r) => some r
                  | .error _ => none
                let revRes : Except Art147RegimeStatus Bool :=
                  match f.priorYearRevenueFromFsConfirmed with
                  | none => .error .needsFinancialStatementsRevenueConfirmation
                  | some false => .error .missingFinancialStatementsEvidence
                  | some true =>
                      match f.priorYearTotalRevenueEurCents with
                      | none => .error .needsPriorYearRevenueAmount
                      | some revCents => .ok (revCents ≤ art147MaxRevenueEurCents)
                -- Short-circuit conclusive Art. 80(2)(b) disqualifiers (mean >= 3 OR confirmed FS revenue > EUR 100,000)!
                match empRes, revRes with
                | .ok (false, avgRat), _ => .ok (false, some avgRat)
                | _, .ok false => .ok (false, avgOpt)
                | .ok (true, avgRat), .ok true => .ok (true, some avgRat)
                | .error empErr, _ => .error (noRes empErr)
                | .ok (true, avgRat), .error revErr => .error (noRes revErr .unresolved (some avgRat))
    match eligibility with
    | .error errRes => errRes
    | .ok (qualifiesQ, avgOpt) =>
        if !qualifiesQ then
          -- Preserve the known mandatory monthly regime even when an option or return was requested!
          if f.optsForMonthlyFilingArt147_8 && f.returningToQuarterlyArt147_9 then
            finalize (some .incompatibleOptionInputs) false .monthly avgOpt none .notApplicable none none
          else if f.returningToQuarterlyArt147_9 then
            finalize (some .returnToQuarterlyFailedMandatoryMonthly) false .monthly avgOpt none .notApplicable none none
          else if f.optsForMonthlyFilingArt147_8 then
            finalize (some .mandatoryMonthlyIneligibleForQuarterlyOptions) false .monthly avgOpt none .notApplicable none none
          else
            finalize none false .monthly avgOpt none .notApplicable none none
        else if f.optsForMonthlyFilingArt147_8 && f.returningToQuarterlyArt147_9 then
          noRes .incompatibleOptionInputs .yes avgOpt
        else if f.optsForMonthlyFilingArt147_8 then
          -- Art. 147(8) & (16): fresh monthly option on paper for `taxYear` by 31 Jan (working-day adjusted under CPF Art. 75).
          if f.hadPriorMonthlyOptionArt147_8 == some true && f.optionFiledDay.isNone then
            finalize (some .continuingPriorMonthlyOption) true .monthly avgOpt none .notApplicable none none
          else
            let jan1 : Day := ymd (f.taxYear : Int) 1 1
            let dec31 : Day := ymd (f.taxYear : Int) 12 31
            let nomJan31 : Day := ymd (f.taxYear : Int) 1 31
            let adjJan31 : Option Day := adjustedJan31 f.taxYear
            match f.optionFiledDay with
            | none =>
                { (noRes .needsOptionFilingDate .yes avgOpt) with
                  art147_8OptionSubmissionChannel := .paperAtTaxOffice
                  nominalOptionDeadline := some nomJan31
                  adjustedOptionDeadline := adjJan31 }
            | some filed =>
                if filed < jan1 || filed > dec31 then
                  -- Enforce BOTH ends of `taxYear` (rejects prior-year AND next-year filings such as Jan 2, 2027 for 2026!).
                  { (noRes .optionFiledOutsideTargetElectionYear .yes avgOpt) with
                    art147_8OptionSubmissionChannel := .paperAtTaxOffice
                    nominalOptionDeadline := some nomJan31
                    adjustedOptionDeadline := adjJan31 }
                else if f.isNewlyIncorporatedInYear && f.incorporationMonthInYear.isNone then
                  noRes .needsIncorporationMonthInYear .yes avgOpt
                else if f.isNewlyIncorporatedInYear &&
                        (match f.incorporationMonthInYear with
                         | some incM => filed < ymd (f.taxYear : Int) incM 1
                         | none => false) then
                  -- Startup cannot file a monthly option before its incorporation month (e.g. Jan 30 for a May startup!).
                  { (noRes .optionFiledBeforeIncorporationMonth .yes avgOpt) with
                    art147_8OptionSubmissionChannel := .paperAtTaxOffice
                    nominalOptionDeadline := some nomJan31
                    adjustedOptionDeadline := adjJan31 }
                else
                  let effStartMonth : Nat :=
                    if f.isNewlyIncorporatedInYear then
                      f.incorporationMonthInYear.getD 1
                    else
                      1
                  match adjJan31 with
                  | some cutoff =>
                      if filed ≤ cutoff then
                        finalize none true .monthly avgOpt (some effStartMonth) .paperAtTaxOffice (some nomJan31) (some cutoff)
                      else if f.isNewlyIncorporatedInYear then
                        finalize (some .optionFiledAfterJan31DeadlineRemainsQuarterly) true .quarterly avgOpt
                          none .paperAtTaxOffice (some nomJan31) (some cutoff)
                      else
                        -- Late new filing CANNOT override an existing prior monthly election or assume default quarterly!
                        match f.hadPriorMonthlyOptionArt147_8 with
                        | none =>
                            { (noRes .needsPriorMonthlyOptionStatus .yes avgOpt) with
                              art147_8OptionSubmissionChannel := .paperAtTaxOffice
                              nominalOptionDeadline := some nomJan31
                              adjustedOptionDeadline := some cutoff }
                        | some true =>
                            finalize (some .lateOptionRetainsContinuingMonthlyElection) true .monthly avgOpt
                              none .paperAtTaxOffice (some nomJan31) (some cutoff)
                        | some false =>
                            finalize (some .optionFiledAfterJan31DeadlineRemainsQuarterly) true .quarterly avgOpt
                              none .paperAtTaxOffice (some nomJan31) (some cutoff)
                  | none =>
                      -- Outside 2025-2032 holiday table: on/before Jan 31 is unambiguously timely;
                      -- after Jan 31, preserve confirmed continuing monthly cadence WITHOUT falsely labeling the filing late!
                      if filed ≤ nomJan31 then
                        finalize none true .monthly avgOpt (some effStartMonth) .paperAtTaxOffice (some nomJan31) none
                      else if !f.isNewlyIncorporatedInYear && f.hadPriorMonthlyOptionArt147_8 == some true then
                        finalize (some .continuingPriorMonthlyOptionTimelinessUnresolved) true .monthly avgOpt
                          none .paperAtTaxOffice (some nomJan31) none
                      else
                        { (noRes .outsideCalendarRangeOptionTimelinessUnresolved .yes avgOpt) with
                          art147_8OptionSubmissionChannel := .paperAtTaxOffice
                          nominalOptionDeadline := some nomJan31
                          adjustedOptionDeadline := none }
        else if f.returningToQuarterlyArt147_9 then
          -- Art. 147(9): return from prior elected monthly filing back to quarterly effective January.
          -- Art. 147(16) prescribes paper ONLY for `(8)`, so do NOT prescribe paper for `(9)`.
          match f.hadPriorMonthlyOptionArt147_8 with
          | none => noRes .needsPriorMonthlyOptionStatus .yes avgOpt
          | some false =>
              finalize (some .returnOptionNotApplicableNoPriorMonthlyOption) true .quarterly avgOpt
                none .notApplicable none none
          | some true =>
              match f.returnOptionFiledForYear with
              | none => noRes .needsReturnToQuarterlyOptionConfirmation .yes avgOpt
              | some true =>
                  finalize none true .quarterly avgOpt (some 1) .notApplicable none none
              | some false =>
                  finalize (some .continuingPriorMonthlyOption) true .monthly avgOpt none .notApplicable none none
        else
          -- Neither action requested: distinguish continuing prior monthly elector from default quarterly filer.
          if f.isNewlyIncorporatedInYear then
            finalize none true .quarterly avgOpt none .notApplicable none none
          else
            match f.hadPriorMonthlyOptionArt147_8 with
            | none => noRes .needsPriorMonthlyOptionStatus .yes avgOpt
            | some true =>
                finalize (some .continuingPriorMonthlyOption) true .monthly avgOpt none .notApplicable none none
            | some false =>
                finalize none true .quarterly avgOpt none .notApplicable none none

/-!
## 6. Art. 147(11) & (5) — Mid-Quarter Medical Leave / Cessation Accelerated Filing (Month-by-Month Schedule)
-/

/-- Mid-quarter insurance event under Art. 147(11). -/
inductive Art147QuarterEventKind where
  | medicalLeaveAllowance
  | cessationOfInsuredStatus
  | bothMedicalLeaveAndCessation
  | noQualifyingEvent
deriving DecidableEq, Repr

/-- First applicable month of the employer within the quarter (1 = full quarter, 2/3 = mid-quarter formation). -/
inductive Art147QuarterFirstApplicableMonth where
  | month1FullQuarter
  | month2MidQuarterStart
  | month3QuarterEndStart
deriving DecidableEq, Repr

private def Art147QuarterFirstApplicableMonth.toNat : Art147QuarterFirstApplicableMonth → Nat
  | .month1FullQuarter => 1
  | .month2MidQuarterStart => 2
  | .month3QuarterEndStart => 3

/-- Outcome status for `evalArt147QuarterlyMidQuarterEvent`. -/
inductive Art147QuarterEventStatus where
  | acceleratedFilingRequired
  | acceleratedNominalOnlyOutsideCalendarRange
  | coincidesWithQuarterEnd
  | coincidesWithQuarterEndNominalOnly
  | noEventNormalQuarterlyFiling
  | noEventNominalOnlyOutsideCalendarRange
  | notQuarterlyFilerArt147_11NotApplicable
  | beforeFiscalCode2016EffectiveDate
  | invalidQuarterScheduleInputs
  | invalidEventMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt147QuarterlyMidQuarterEvent` (`Art. 147(11)` & `(5)`).
    Tracks `firstApplicableMonthInQuarter` (so mid-quarter startups never count pre-formation months)
    and prior accelerated/filed months (`month1AlreadyAcceleratedOrFiled`, `month2AlreadyAcceleratedOrFiled`)
    so overlapping events in the same quarter never double-count an earlier month. -/
structure Art147QuarterEventFacts where
  isQuarterlyArt80_2Filer : Bool
  eventKind : Art147QuarterEventKind
  eventYear : Nat
  eventMonth : Nat
  firstApplicableMonthInQuarter : Art147QuarterFirstApplicableMonth
  month1AlreadyAcceleratedOrFiled : Bool
  month2AlreadyAcceleratedOrFiled : Bool
deriving DecidableEq, Repr

/-- Result for `evalArt147QuarterlyMidQuarterEvent` capturing:
    - Conservation across applicable quarter months (`alreadyDueEarlier + accelerated + remaining = 4 - firstPos`);
    - Exact second-month cessation bundling (`[m1, m2]` only when `m1` applies and was NOT already accelerated/filed);
    - Both accelerated (including CPF Art. 155(2) Dec 21 rollback for November) and quarter-end due dates. -/
structure Art147QuarterEventResult where
  status : Art147QuarterEventStatus
  quarterNumber : Option Nat
  monthPositionInQuarter : Option Nat
  secondMonthCessationBundlingApplied : Art147TriOutcome
  alreadyDueEarlierReturnsCount : Option Nat
  acceleratedReturnsCount : Option Nat
  remainingQuarterReturnsCount : Option Nat
  acceleratedNominalDueDay : Option Day
  acceleratedAdjustedDueDay : Option Day
  quarterEndNominalDueDay : Option Day
  quarterEndAdjustedDueDay : Option Day
deriving DecidableEq, Repr

/-- Art. 147(11) & (5): Compute exact non-overlapping month-by-month D112 counts and deadlines for
    quarterly Art. 80(2) employers when medical leave or cessation of insured status occurs mid-quarter.
    Enforces Law 227/2015 entry into force (`≥ 2016`), mid-quarter startup first applicable month,
    retention of earlier accelerated deadlines on overlapping events, and OPANAF 605/2026 distinction
    between second-month cessation bundling vs second-month medical leave alone. -/
def evalArt147QuarterlyMidQuarterEvent (f : Art147QuarterEventFacts) : Art147QuarterEventResult :=
  let noRes (st : Art147QuarterEventStatus) (notApp : Bool := false) : Art147QuarterEventResult := {
    status := st
    quarterNumber := none
    monthPositionInQuarter := none
    secondMonthCessationBundlingApplied := if notApp then .notApplicable else .unresolved
    alreadyDueEarlierReturnsCount := none
    acceleratedReturnsCount := none
    remainingQuarterReturnsCount := none
    acceleratedNominalDueDay := none
    acceleratedAdjustedDueDay := none
    quarterEndNominalDueDay := none
    quarterEndAdjustedDueDay := none
  }
  if !f.isQuarterlyArt80_2Filer then
    noRes .notQuarterlyFilerArt147_11NotApplicable true
  else
    match nominalDue25 f.eventYear f.eventMonth false, nominalDue25 f.eventYear f.eventMonth true with
    | none, _ | _, none => noRes .invalidEventMonth
    | some (accY, accM, accNom), some (qY, qM, qNom) =>
        if f.eventYear < 2016 then
          noRes .beforeFiscalCode2016EffectiveDate
        else
          let qNum : Nat := (f.eventMonth - 1) / 3 + 1
          let pos : Nat := (f.eventMonth - 1) % 3 + 1
          let firstPos : Nat := f.firstApplicableMonthInQuarter.toNat
          let m1Exists : Bool := firstPos == 1
          let m2Exists : Bool := firstPos ≤ 2
          -- Validate schedule consistency uniformly across ALL event kinds (including `noQualifyingEvent`):
          -- - reference/event month cannot predate first applicable month;
          -- - pre-formation, current, or future months cannot be marked already accelerated/filed.
          let invalidSchedule : Bool :=
            pos < firstPos ||
            (f.month1AlreadyAcceleratedOrFiled && !m1Exists) ||
            (f.month2AlreadyAcceleratedOrFiled && !m2Exists) ||
            (pos == 1 && (f.month1AlreadyAcceleratedOrFiled || f.month2AlreadyAcceleratedOrFiled)) ||
            (pos == 2 && f.month2AlreadyAcceleratedOrFiled)
          if invalidSchedule then
            noRes .invalidQuarterScheduleInputs
          else
            let totalApplicable : Nat := 4 - firstPos
            let earlierCount : Nat :=
              (if f.month1AlreadyAcceleratedOrFiled then 1 else 0) +
              (if f.month2AlreadyAcceleratedOrFiled then 1 else 0)
            let outstanding : Nat := totalApplicable - earlierCount
            let accAdj := adjustedDue25 accY accM
            let qAdj := adjustedDue25 qY qM
            match f.eventKind with
            | .noQualifyingEvent =>
                let st : Art147QuarterEventStatus :=
                  match qAdj with
                  | some _ => .noEventNormalQuarterlyFiling
                  | none => .noEventNominalOnlyOutsideCalendarRange
                {
                  status := st
                  quarterNumber := some qNum
                  monthPositionInQuarter := some pos
                  secondMonthCessationBundlingApplied := .no
                  alreadyDueEarlierReturnsCount := some earlierCount
                  acceleratedReturnsCount := some 0
                  remainingQuarterReturnsCount := some outstanding
                  acceleratedNominalDueDay := none
                  acceleratedAdjustedDueDay := none
                  quarterEndNominalDueDay := some qNom
                  quarterEndAdjustedDueDay := qAdj
                }
            | _ =>
                if pos == 3 then
                  -- Third month of quarter: all outstanding applicable months are due at quarter-end 25th.
                  let st : Art147QuarterEventStatus :=
                    match qAdj with
                    | some _ => .coincidesWithQuarterEnd
                    | none => .coincidesWithQuarterEndNominalOnly
                  {
                    status := st
                    quarterNumber := some qNum
                    monthPositionInQuarter := some 3
                    secondMonthCessationBundlingApplied := .no
                    alreadyDueEarlierReturnsCount := some earlierCount
                    acceleratedReturnsCount := some outstanding
                    remainingQuarterReturnsCount := some 0
                    acceleratedNominalDueDay := some qNom
                    acceleratedAdjustedDueDay := qAdj
                    quarterEndNominalDueDay := some qNom
                    quarterEndAdjustedDueDay := qAdj
                  }
                else
                  let hasCessation : Bool :=
                    f.eventKind == .cessationOfInsuredStatus ||
                    f.eventKind == .bothMedicalLeaveAndCessation
                  -- Second-month cessation bundles month 1 ONLY if month 1 exists AND was not already accelerated/filed.
                  let m1Outstanding : Bool := m1Exists && !f.month1AlreadyAcceleratedOrFiled
                  let bundled : Bool := pos == 2 && hasCessation && m1Outstanding
                  let accCount : Nat := if bundled then 2 else 1
                  let remCount : Nat := outstanding - accCount
                  let st : Art147QuarterEventStatus :=
                    match accAdj, qAdj with
                    | some _, some _ => .acceleratedFilingRequired
                    | _, _ => .acceleratedNominalOnlyOutsideCalendarRange
                  {
                    status := st
                    quarterNumber := some qNum
                    monthPositionInQuarter := some pos
                    secondMonthCessationBundlingApplied := if bundled then .yes else .no
                    alreadyDueEarlierReturnsCount := some earlierCount
                    acceleratedReturnsCount := some accCount
                    remainingQuarterReturnsCount := some remCount
                    acceleratedNominalDueDay := some accNom
                    acceleratedAdjustedDueDay := accAdj
                    quarterEndNominalDueDay := some qNom
                    quarterEndAdjustedDueDay := qAdj
                  }

/-!
## 7. Art. 147(16)-(22) — D112 Mandatory Content (6 Groups), Separate Record Keys & Privacy Redirection
-/

/-- Filer role distinguishing employers (keeping CIF records under Art. 147(18)) from individual filers
    (Art. 147(1), (12), (13)) for whom employer CIF ledgers do not apply. -/
inductive Art147ComplianceFilerRole where
  | employerOrAssimilatedPayer
  | individualFilerArt147_1_12_13
deriving DecidableEq, Repr

/-- Statutory record-keeping identifier required under Art. 147(18). -/
inductive Art147RecordIdentifierKind where
  | fiscalIdCodeCif
  | personalNumberCnpOrNif
deriving DecidableEq, Repr

/-- Static statutory reference note for Art. 147(20) personal-data redirection (Law 677/2001 -> GDPR via Law 129/2018 Art. V). -/
inductive Art147PrivacyFrameworkNote where
  | law677RedirectedToGdprFrom25May2018
deriving DecidableEq, Repr

/-- Static statutory reference note for Art. 147(17) joint order scope (consultation and ministry opinions). -/
inductive Art147JointOrderScopeNote where
  | jointOrderAnpisConsultationAndMinistryOpinions
deriving DecidableEq, Repr

/-- Static statutory reference note for Art. 147(21) Interior Ministry free personal-data supply population. -/
inductive Art147MaiDataSupplyScopeNote where
  | freeUpdatedDataRoEuEeaChAndResidentForeigners
deriving DecidableEq, Repr

/-- Outcome status for `evalArt147RecordContentAndCompliance`. -/
inductive Art147ComplianceStatus where
  | checklistComplete
  | missingMandatoryD112ContentFields
  | missingEmployerCifRecordArt147_18
  | needsEmployerCifRecordConfirmation
  | invalidSubmissionChannelForD112
  | needsCurrentPersonalDataComplianceConfirmation
  | nonCompliantPersonalDataProcessing
deriving DecidableEq, Repr

/-- Inputs for `evalArt147RecordContentAndCompliance` (`Art. 147(16)-(22)`). -/
structure Art147ComplianceFacts where
  filerRole : Art147ComplianceFilerRole
  submittedElectronicallyERomania : Bool
  hasEmployerCifRecord : Option Bool
  hasFilerIdDataLitA : Bool
  hasIndividualCnpOrNifLitB : Bool
  hasNameAndInsuredStatusLitC : Bool
  hasEmploymentAndActivityDataLitD : Bool
  hasWorkingConditionsDataLitE : Bool
  hasIncomeBenefitsAllowancesLitF : Bool
  gdprAndLaw129PersonalDataCompliant : Option Bool
deriving DecidableEq, Repr

/-- Result for `evalArt147RecordContentAndCompliance`.
    Counts ONLY the 6 Art. 147(19)(a)-(f) mandatory D112 content groups in `missingMandatoryD112ContentCount`,
    keeps Art. 147(18) employer CIF record status separate (and `.notApplicable` for individual filers),
    records the Law 677/2001 -> Law 129/2018 Art. V GDPR redirection, and states `(16)` option channel,
    `(17)`, `(21)`, and `(22)` honestly as statutory reference facts. -/
structure Art147ComplianceResult where
  status : Art147ComplianceStatus
  d112MinimumContentComplete : Bool
  missingMandatoryD112ContentCount : Nat
  employerCifRecordStatusArt147_18 : Art147TriOutcome
  requiredFilerRecordKeyArt147_18 : Art147RecordIdentifierKind
  individualRecordKeyArt147_18 : Art147RecordIdentifierKind
  requiredD112ChannelArt147_16 : Art147SubmissionChannel
  statedArt147_8OptionChannelArt147_16 : Art147SubmissionChannel
  privacyFrameworkRedirectArt147_20 : Art147PrivacyFrameworkNote
  jointOrderScopeArt147_17 : Art147JointOrderScopeNote
  maiDataSupplyScopeArt147_21 : Art147MaiDataSupplyScopeNote
  protocolWindowDaysFromJan2016Art147_22 : Nat
deriving DecidableEq, Repr

/-- Art. 147(16)-(22): Separately check the six mandatory Art. 147(19)(a)-(f) D112 content groups,
    electronic e-Romania D112 channel (Art. 147(16)), Art. 147(18) employer CIF record vs individual CNP/NIF key
    (without auditing external ledgers), current GDPR/Law 129/2018 Art. V personal-data confirmation (retaining
    the literal Law 677/2001 citation under Art. 147(20)), and static reference facts for `(16)` option channel,
    `(17)` joint order with ANPIS consultation and ministry opinions, `(21)` MAI free supply population, and
    `(22)` 90-day protocol clock from 1 January 2016 entry into force. -/
def evalArt147RecordContentAndCompliance (f : Art147ComplianceFacts) : Art147ComplianceResult :=
  let b2n (b : Bool) : Nat := if b then 0 else 1
  -- Count ONLY the 6 Art. 147(19) lit. a)-f) mandatory D112 content groups (never include Art. 147(18) CIF record!).
  let missingContentCount : Nat :=
    b2n f.hasFilerIdDataLitA +
    b2n f.hasIndividualCnpOrNifLitB +
    b2n f.hasNameAndInsuredStatusLitC +
    b2n f.hasEmploymentAndActivityDataLitD +
    b2n f.hasWorkingConditionsDataLitE +
    b2n f.hasIncomeBenefitsAllowancesLitF
  let cifStatus : Art147TriOutcome :=
    match f.filerRole with
    | .individualFilerArt147_1_12_13 => .notApplicable
    | .employerOrAssimilatedPayer =>
        match f.hasEmployerCifRecord with
        | some true => .yes
        | some false => .no
        | none => .unresolved
  let filerKey : Art147RecordIdentifierKind :=
    match f.filerRole with
    | .employerOrAssimilatedPayer => .fiscalIdCodeCif
    | .individualFilerArt147_1_12_13 => .personalNumberCnpOrNif
  let st : Art147ComplianceStatus :=
    if !f.submittedElectronicallyERomania then .invalidSubmissionChannelForD112
    else if missingContentCount > 0 then .missingMandatoryD112ContentFields
    else if cifStatus == .unresolved then .needsEmployerCifRecordConfirmation
    else if cifStatus == .no then .missingEmployerCifRecordArt147_18
    else
      match f.gdprAndLaw129PersonalDataCompliant with
      | none => .needsCurrentPersonalDataComplianceConfirmation
      | some false => .nonCompliantPersonalDataProcessing
      | some true => .checklistComplete
  {
    status := st
    d112MinimumContentComplete := missingContentCount == 0
    missingMandatoryD112ContentCount := missingContentCount
    employerCifRecordStatusArt147_18 := cifStatus
    requiredFilerRecordKeyArt147_18 := filerKey
    individualRecordKeyArt147_18 := .personalNumberCnpOrNif
    requiredD112ChannelArt147_16 := .electronicERomaniaPortal
    statedArt147_8OptionChannelArt147_16 := .paperAtTaxOffice
    privacyFrameworkRedirectArt147_20 := .law677RedirectedToGdprFrom25May2018
    jointOrderScopeArt147_17 := .jointOrderAnpisConsultationAndMinistryOpinions
    maiDataSupplyScopeArt147_21 := .freeUpdatedDataRoEuEeaChAndResidentForeigners
    protocolWindowDaysFromJan2016Art147_22 := 90
  }

/-!
## 8. Universal Invariants & Kernel-Verified Regression Examples
-/

/-- Art. 147(11) universal invariant: for ANY year `y ≥ 2016` and ALL FOUR second quarter months
    (`m ∈ {2, 5, 8, 11}`), cessation of insured status in a full quarter with no earlier month-1 event
    ALWAYS bundles months 1 and 2 (`2` accelerated, `1` remaining, `0` earlier, `bundling = .yes`). -/
theorem art147_11_month2_cessation_bundles_all_four_quarters (y : Nat) (hy : y ≥ 2016) :
    ∀ m ∈ [2, 5, 8, 11],
      let r := evalArt147QuarterlyMidQuarterEvent
        ⟨true, .cessationOfInsuredStatus, y, m, .month1FullQuarter, false, false⟩
      r.secondMonthCessationBundlingApplied = .yes ∧
      r.alreadyDueEarlierReturnsCount = some 0 ∧
      r.acceleratedReturnsCount = some 2 ∧
      r.remainingQuarterReturnsCount = some 1 := by
  intro m hm
  have hy1 : ¬ (y < 2016) := by omega
  rcases List.mem_cons.mp hm with rfl | hm
  · simp [evalArt147QuarterlyMidQuarterEvent, nominalDue25, Art147QuarterFirstApplicableMonth.toNat, hy1]
  · rcases List.mem_cons.mp hm with rfl | hm
    · simp [evalArt147QuarterlyMidQuarterEvent, nominalDue25, Art147QuarterFirstApplicableMonth.toNat, hy1]
    · rcases List.mem_cons.mp hm with rfl | hm
      · simp [evalArt147QuarterlyMidQuarterEvent, nominalDue25, Art147QuarterFirstApplicableMonth.toNat, hy1]
      · rcases List.mem_cons.mp hm with rfl | hm
        · simp [evalArt147QuarterlyMidQuarterEvent, nominalDue25, Art147QuarterFirstApplicableMonth.toNat, hy1]
        · cases hm

/-- Art. 147(11) overlapping-event conservation: when month 1 already had an accelerated deadline
    (`month1AlreadyAcceleratedOrFiled = true`), second-month cessation in ANY quarter (`m ∈ {2, 5, 8, 11}`)
    for ANY `y ≥ 2016` NEVER double-counts month 1 (`1` earlier + `1` accelerated + `1` remaining = `3`). -/
theorem art147_11_overlapping_month2_cessation_no_double_count (y : Nat) (hy : y ≥ 2016) :
    ∀ m ∈ [2, 5, 8, 11],
      let r := evalArt147QuarterlyMidQuarterEvent
        ⟨true, .cessationOfInsuredStatus, y, m, .month1FullQuarter, true, false⟩
      r.secondMonthCessationBundlingApplied = .no ∧
      r.alreadyDueEarlierReturnsCount = some 1 ∧
      r.acceleratedReturnsCount = some 1 ∧
      r.remainingQuarterReturnsCount = some 1 := by
  intro m hm
  have hy1 : ¬ (y < 2016) := by omega
  rcases List.mem_cons.mp hm with rfl | hm
  · simp [evalArt147QuarterlyMidQuarterEvent, nominalDue25, Art147QuarterFirstApplicableMonth.toNat, hy1]
  · rcases List.mem_cons.mp hm with rfl | hm
    · simp [evalArt147QuarterlyMidQuarterEvent, nominalDue25, Art147QuarterFirstApplicableMonth.toNat, hy1]
    · rcases List.mem_cons.mp hm with rfl | hm
      · simp [evalArt147QuarterlyMidQuarterEvent, nominalDue25, Art147QuarterFirstApplicableMonth.toNat, hy1]
      · rcases List.mem_cons.mp hm with rfl | hm
        · simp [evalArt147QuarterlyMidQuarterEvent, nominalDue25, Art147QuarterFirstApplicableMonth.toNat, hy1]
        · cases hm

/-- Art. 147(3^2) universal invariant: for ANY valid trigger in `2016..2020` with any calendar-valid
    (or omitted) `triggerDay`, `judicialWorkingConditionsReclassArt147_3_2` ALWAYS returns `beforeArt147_3_2EffectiveDate`. -/
theorem art147_3_2_pre_2021_triggers_rejected (f : Art147RectifyingFacts)
    (hk : f.kind = .judicialWorkingConditionsReclassArt147_3_2)
    (hm : 1 ≤ f.triggerMonth ∧ f.triggerMonth ≤ 12)
    (hd : match f.triggerDay with | none => True | some d => validDate (f.triggerYear : Int) f.triggerMonth d = true)
    (hyLo : 2016 ≤ f.triggerYear)
    (hyHi : f.triggerYear < 2021) :
    (evalArt147RectifyingReturns f).status = .beforeArt147_3_2EffectiveDate := by
  have hm1 : ¬ (f.triggerMonth < 1) := by omega
  have hm2 : ¬ (f.triggerMonth > 12) := by omega
  have hy1 : ¬ (f.triggerYear < 2016) := by omega
  cases hday : f.triggerDay with
  | none =>
      simp [evalArt147RectifyingReturns, nominalDue25, hm1, hm2, hday, hy1, hk, hyHi]
  | some d =>
      rw [hday] at hd
      simp [evalArt147RectifyingReturns, nominalDue25, hm1, hm2, hday, hd, hy1, hk, hyHi]

/-- Art. 147(13)-(14) universal invariant:
    - For ANY `y ≥ 2016`, `1 ≤ m ≤ 12`, direct salary under a coordinated foreign employer lacking RO presence
      with a confirmed `(13)` agreement ALWAYS triggers `liableFiler = .individualEmployee` and
      `employerMustNotifyAgreementArt147_14 = .yes`;
    - For ANY `y ≥ 2021`, `1 ≤ m ≤ 12` (covering BOTH pre-Oct 2021 and Oct 2021+ OG 8/2021 windows),
      direct nonresident third-party routing ALWAYS preserves `employerMustNotifyAgreementArt147_14 = .yes`
      regardless of `employerElectsThirdPartyD112`! -/
theorem art147_13_14_agreement_notice_survives_salary_and_third_party
    (ySal yTp m : Nat) (hySal : ySal ≥ 2016) (hyTp : yTp ≥ 2021) (hm : 1 ≤ m ∧ m ≤ 12) (elec : Bool) :
    let rSal := evalArt147FilingDutyAndDeadline
      ⟨.foreignEmployerEuOrTreaty, .notThirdParty, .notApplicableDirectPay,
       .foreignEuOrTreatyEmployer, some true, some false, some true, none, none, ySal, m⟩
    let rTp := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyDirectByNonResidentPayer, .thirdPartyBenefit, .employmentContract,
       .foreignEuOrTreatyEmployer, some true, some false, some true, none, some elec, yTp, m⟩
    rSal.liableFiler = .individualEmployee ∧
    rSal.employerMustNotifyAgreementArt147_14 = .yes ∧
    rTp.employerMustNotifyAgreementArt147_14 = .yes := by
  have hm1 : ¬ (m < 1) := by omega
  have hm2 : ¬ (m > 12) := by omega
  have hySal16 : ¬ (ySal < 2016) := by omega
  have hyTp16 : ¬ (yTp < 2016) := by omega
  have hyTp21 : ¬ (yTp < 2021) := by omega
  by_cases hoct : yTp * 12 + m < 2021 * 12 + 10
  · cases elec <;>
      simp [evalArt147FilingDutyAndDeadline, Art147FilingArrangement.isThirdParty,
            Art147FilingArrangement.isInstitution, nominalDue25, hm1, hm2, hySal16, hyTp16, hyTp21, hoct]
  · cases elec <;>
      simp [evalArt147FilingDutyAndDeadline, Art147FilingArrangement.isThirdParty,
            Art147FilingArrangement.isInstitution, nominalDue25, hm1, hm2, hySal16, hyTp16, hyTp21, hoct]

/-- Art. 147(19) universal invariant: `missingMandatoryD112ContentCount` is at most 6 and is
    definitionally independent of `hasEmployerCifRecord` (Art. 147(18)). -/
theorem art147_19_missing_count_at_most_six (f : Art147ComplianceFacts) (c1 c2 : Option Bool) :
    (evalArt147RecordContentAndCompliance f).missingMandatoryD112ContentCount ≤ 6 ∧
    (evalArt147RecordContentAndCompliance { f with hasEmployerCifRecord := c1 }).missingMandatoryD112ContentCount =
    (evalArt147RecordContentAndCompliance { f with hasEmployerCifRecord := c2 }).missingMandatoryD112ContentCount := by
  constructor
  · simp only [evalArt147RecordContentAndCompliance]
    cases f.hasFilerIdDataLitA <;>
    cases f.hasIndividualCnpOrNifLitB <;>
    cases f.hasNameAndInsuredStatusLitC <;>
    cases f.hasEmploymentAndActivityDataLitD <;>
    cases f.hasWorkingConditionsDataLitE <;>
    cases f.hasIncomeBenefitsAllowancesLitF <;> decide
  · rfl

/-- Kernel-verified concrete regression suite covering all F1-F7 counterexamples across all five Art. 147 evaluators. -/
theorem art147_core_examples :
    -- F1: Pre-2016 Fiscal Code rejected; Dec 2020 (1^1) & Dec 2023 non-benefit income rejected; Jan 2021 & Jan 2024 controls pass
    let ePre2016Sal := evalArt147FilingDutyAndDeadline
      ⟨.domesticOrAssimilatedEmployer, .notThirdParty, .notApplicableDirectPay,
       .romanianResidentEmployer, some true, none, none, none, none, 2015, 2⟩
    let eDec20Tp := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyViaRoEmployer, .thirdPartyBenefit, .employmentContract,
       .romanianResidentEmployer, some true, none, none, none, none, 2020, 12⟩
    let eJan21Tp := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyViaRoEmployer, .thirdPartyBenefit, .employmentContract,
       .romanianResidentEmployer, some true, none, none, none, none, 2021, 1⟩
    let eDec23Inc := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyViaRoEmployer, .thirdPartyEmploymentIncome, .employmentContract,
       .romanianResidentEmployer, some true, none, none, none, none, 2023, 12⟩
    let eJan24Inc := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyViaRoEmployer, .thirdPartyEmploymentIncome, .employmentContract,
       .romanianResidentEmployer, some true, none, none, none, none, 2024, 1⟩
    -- F2: Art. 136(d)-(f) institutional withholding parity with Art146_Gold + Art. 147(14) surviving third-party election
    let eUnempNov26 := evalArt147FilingDutyAndDeadline
      ⟨.art136dUnemploymentBudget, .notThirdParty, .notApplicableDirectPay,
       .notApplicableInstitution, some true, none, none, none, none, 2026, 11⟩
    let eCnasSickNov26 := evalArt147FilingDutyAndDeadline
      ⟨.art136eCnasSicknessWithheld, .notThirdParty, .notApplicableDirectPay,
       .notApplicableInstitution, some true, none, none, none, none, 2026, 11⟩
    let eTpNonResElect := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyDirectByNonResidentPayer, .thirdPartyBenefit, .employmentContract,
       .foreignEuOrTreatyEmployer, some true, some false, some true, none, some true, 2026, 6⟩
    -- F1: Rectifying (3^2) per-income-month >= 2021-01 (Dec 2020 alone rejected, mixed Dec 2020 + Jan 2021 referred, Jan 2021 passes)
    --     and (3^1) OUG 84/2016 Dec 6, 2016 day gate
    let eRect32Dec20 := evalArt147RectifyingReturns
      ⟨.judicialWorkingConditionsReclassArt147_3_2, 2025, 11, none, some true, none, [⟨2020, 12⟩]⟩
    let eRect32Mixed := evalArt147RectifyingReturns
      ⟨.judicialWorkingConditionsReclassArt147_3_2, 2025, 11, none, some true, none, [⟨2020, 12⟩, ⟨2021, 1⟩]⟩
    let eRect32Jan21 := evalArt147RectifyingReturns
      ⟨.judicialWorkingConditionsReclassArt147_3_2, 2025, 11, none, some true, none, [⟨2021, 1⟩]⟩
    let eRect31Dec5 := evalArt147RectifyingReturns
      ⟨.statutorySalaryArrearsArt147_3_1, 2016, 12, some 5, some true, none, [⟨2016, 10⟩]⟩
    let eRect31Dec6 := evalArt147RectifyingReturns
      ⟨.statutorySalaryArrearsArt147_3_1, 2016, 12, some 6, some true, none, [⟨2016, 10⟩]⟩
    -- F3/F4/F5/F7: Incomplete 11-month series rejected; 12-month 35/12 passes; Monday 2021-02-01 withheld;
    --              2020-07-01 rejected for 2026; May startup gets 2 declarations; failed return keeps mandatory monthly
    let hc11 : List Art147MonthlyHeadcount :=
      [⟨1,2⟩, ⟨2,3⟩, ⟨3,3⟩, ⟨4,3⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨9,3⟩, ⟨10,3⟩, ⟨11,3⟩]
    let hc35 : List Art147MonthlyHeadcount := hc11 ++ [⟨12,3⟩]
    let hc36 : List Art147MonthlyHeadcount := hc11 ++ [⟨12,4⟩]
    let eInc11 := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 4, false, none, none, none, hc11, some true, some 10000000,
       none, none, none, some false, false, none, false, none⟩
    let eQ35 := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 4, false, none, none, none, hc35, some true, some 10000000,
       none, none, none, some false, false, none, false, none⟩
    let eM36Ret := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 4, false, none, none, none, hc36, some true, some 10000000,
       none, none, none, some true, false, none, true, some true⟩
    let eOpt2021Mon := evalArt147QuarterlyRegimeAndOptions
      ⟨.microenterpriseArt80_2_c, 2021, 4, false, none, none, none, hc35, none, none,
       none, none, none, some false, true, some (ymd 2021 2 1), false, none⟩
    let eOptStale2020 := evalArt147QuarterlyRegimeAndOptions
      ⟨.microenterpriseArt80_2_c, 2026, 4, false, none, none, none, hc35, none, none,
       none, none, none, some false, true, some (ymd 2020 7 1), false, none⟩
    let eStartupMay := evalArt147QuarterlyRegimeAndOptions
      ⟨.microenterpriseArt80_2_c, 2026, 5, true, some 5, none, none, [], none, none,
       some true, some 299, none, none, false, none, false, none⟩
    let eMicroMissEmp := evalArt147QuarterlyRegimeAndOptions
      ⟨.microenterpriseArt80_2_c, 2026, 5, true, some 5, none, none, [], none, none,
       some true, none, none, none, false, none, false, none⟩
    -- F5: Pre-2016 event rejected; overlapping Jan leave + Feb cessation gives 1 earlier + 1 accel + 1 rem
    let eEv2012 := evalArt147QuarterlyMidQuarterEvent
      ⟨true, .medicalLeaveAllowance, 2012, 2, .month1FullQuarter, false, false⟩
    let eFebAfterJan := evalArt147QuarterlyMidQuarterEvent
      ⟨true, .cessationOfInsuredStatus, 2026, 2, .month1FullQuarter, true, false⟩
    -- Final review regressions (F1-F7 + date/schedule validation):
    -- 1. OG 8/2021 Oct 2021 gate on (1^1)/(2^2) + OUG 13/2021 Mar 2021 direct RO payer gate
    let eSep21ElecTrue := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyDirectByNonResidentPayer, .thirdPartyBenefit, .employmentContract,
       .romanianResidentEmployer, some true, none, none, none, some true, 2021, 9⟩
    let eSep21ElecNone := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyDirectByNonResidentPayer, .thirdPartyBenefit, .employmentContract,
       .foreignEuOrTreatyEmployer, some true, some false, some true, none, none, 2021, 9⟩
    let eOct21ElecNone := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyDirectByNonResidentPayer, .thirdPartyBenefit, .employmentContract,
       .romanianResidentEmployer, some true, none, none, none, none, 2021, 10⟩
    let eFeb21DirectRo := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyDirectByRoPayer, .thirdPartyBenefit, .employmentContract,
       .foreignEuOrTreatyEmployer, some true, some false, some true, none, none, 2021, 2⟩
    let eMar21DirectRo := evalArt147FilingDutyAndDeadline
      ⟨.thirdPartyDirectByRoPayer, .thirdPartyBenefit, .employmentContract,
       .foreignEuOrTreatyEmployer, some true, some false, some true, none, none, 2021, 3⟩
    -- 2. Late (8) preserves prior active monthly (Dec 21) / asks when prior missing; startup Jan 30 & next-year Jan 2 rejected
    let eLatePriorMon := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 11, false, none, none, none, hc35, some true, some 10000000,
       none, none, none, some true, true, some (ymd 2026 2 3), false, none⟩
    let eLatePriorMiss := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 11, false, none, none, none, hc35, some true, some 10000000,
       none, none, none, none, true, some (ymd 2026 2 3), false, none⟩
    let eStartupPreIncOpt := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 5, true, some 5, none, none, [], none, none,
       some true, some 299, some 10000000, none, true, some (ymd 2026 1 30), false, none⟩
    let eNextYearOpt := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 11, false, none, none, none, hc35, some true, some 10000000,
       none, none, none, some false, true, some (ymd 2027 1 2), false, none⟩
    -- 3. Conclusive Art. 80(2)(b) disqualifiers short-circuit without demanding the other prong
    let hcMean3 : List Art147MonthlyHeadcount :=
      [⟨1,3⟩, ⟨2,3⟩, ⟨3,3⟩, ⟨4,3⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨9,3⟩, ⟨10,3⟩, ⟨11,3⟩, ⟨12,3⟩]
    let eMean3NoFs := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 11, false, none, none, none, hcMean3, none, none,
       none, none, none, some true, false, none, true, some true⟩
    let eRevOverNoHc := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 11, false, none, none, none, [], some true, some 10000100,
       none, none, none, some false, false, none, false, none⟩
    -- 4. Calendar-invalid Feb 31 rejected on (3) & future Feb already-filed rejected on Jan noQualifyingEvent
    let eFeb31Bad := evalArt147RectifyingReturns
      ⟨.judicialSalaryOrReinstatementFirstInstanceArt147_3, 2025, 2, some 31, some true, none, [⟨2025, 1⟩]⟩
    let eJanNoEvFutFeb := evalArt147QuarterlyMidQuarterEvent
      ⟨true, .noQualifyingEvent, 2026, 1, .month1FullQuarter, false, true⟩
    -- F6: Missing employer CIF keeps D112 content complete (0 missing); individual filer skips employer CIF
    let eCompNoCif := evalArt147RecordContentAndCompliance
      ⟨.employerOrAssimilatedPayer, true, some false, true, true, true, true, true, true, some true⟩
    let eCompInd := evalArt147RecordContentAndCompliance
      ⟨.individualFilerArt147_1_12_13, true, none, true, true, true, true, true, true, some true⟩
    ePre2016Sal.status = .beforeFiscalCode2016EffectiveDate ∧
    eDec20Tp.status = .beforeArt147_1_1EffectiveDate ∧
    eJan21Tp.status = .determinedNominalOnlyOutsideCalendarRange ∧
    eJan21Tp.thirdPartyIncomeExtensionApplied = .no ∧
    eDec23Inc.status = .beforeThirdPartyIncomeExtension2024 ∧
    eJan24Inc.thirdPartyIncomeExtensionApplied = .yes ∧
    eUnempNov26.payerWithholdsContributions = .no ∧
    eUnempNov26.payerPaysContributions = .yes ∧
    eUnempNov26.adjustedDueDay = some (ymd 2026 12 21) ∧
    eCnasSickNov26.payerWithholdsContributions = .yes ∧
    eCnasSickNov26.adjustedDueDay = some (ymd 2026 12 21) ∧
    eTpNonResElect.liableFiler = .employerOrAssimilatedPayer ∧
    eTpNonResElect.employerMustNotifyAgreementArt147_14 = .yes ∧
    eRect32Dec20.status = .beforeArt147_3_2EffectiveDate ∧
    eRect32Mixed.status = .unresolvedLaw296TransitionPeriod ∧
    eRect32Jan21.status = .determined ∧
    eRect32Jan21.adjustedDueDay = some (ymd 2025 12 19) ∧
    eRect31Dec5.status = .beforeArt147_3_1EffectiveDate ∧
    eRect31Dec6.status = .determinedNominalOnlyOutsideCalendarRange ∧
    eInc11.status = .incompletePriorYearMonthlyEmployeeCounts ∧
    eInc11.effectiveCadence = .unresolved ∧
    eQ35.effectiveCadence = .quarterly ∧
    eM36Ret.status = .returnToQuarterlyFailedMandatoryMonthly ∧
    eM36Ret.effectiveCadence = .monthly ∧
    eOpt2021Mon.status = .outsideCalendarRangeOptionTimelinessUnresolved ∧
    eOpt2021Mon.effectiveCadence = .unresolved ∧
    eOptStale2020.status = .optionFiledOutsideTargetElectionYear ∧
    eStartupMay.declarationsPerFilingCycle = some 2 ∧
    eMicroMissEmp.status = .needsStartupEmployeeEstimate ∧
    eEv2012.status = .beforeFiscalCode2016EffectiveDate ∧
    eFebAfterJan.alreadyDueEarlierReturnsCount = some 1 ∧
    eFebAfterJan.acceleratedReturnsCount = some 1 ∧
    eFebAfterJan.remainingQuarterReturnsCount = some 1 ∧
    eCompNoCif.status = .missingEmployerCifRecordArt147_18 ∧
    eCompNoCif.d112MinimumContentComplete = true ∧
    eCompNoCif.missingMandatoryD112ContentCount = 0 ∧
    eCompInd.status = .checklistComplete ∧
    eCompInd.employerCifRecordStatusArt147_18 = .notApplicable ∧
    eSep21ElecTrue.status = .beforeArt146_2_2EmployerElectionOct2021 ∧
    eSep21ElecNone.liableFiler = .individualEmployee ∧
    eSep21ElecNone.employerMustNotifyAgreementArt147_14 = .yes ∧
    eOct21ElecNone.status = .needsEmployerElectionConfirmation ∧
    eFeb21DirectRo.status = .historicalJanFeb2021DirectRoPayerRequiresReview ∧
    eMar21DirectRo.liableFiler = .individualEmployee ∧
    eLatePriorMon.status = .lateOptionRetainsContinuingMonthlyElection ∧
    eLatePriorMon.effectiveCadence = .monthly ∧
    eLatePriorMon.adjustedD112DueDay = some (ymd 2026 12 21) ∧
    eLatePriorMiss.status = .needsPriorMonthlyOptionStatus ∧
    eStartupPreIncOpt.status = .optionFiledBeforeIncorporationMonth ∧
    eNextYearOpt.status = .optionFiledOutsideTargetElectionYear ∧
    eMean3NoFs.status = .returnToQuarterlyFailedMandatoryMonthly ∧
    eMean3NoFs.effectiveCadence = .monthly ∧
    eMean3NoFs.adjustedD112DueDay = some (ymd 2026 12 21) ∧
    eRevOverNoHc.effectiveCadence = .monthly ∧
    eRevOverNoHc.adjustedD112DueDay = some (ymd 2026 12 21) ∧
    eFeb31Bad.status = .invalidTriggerMonth ∧
    eJanNoEvFutFeb.status = .invalidQuarterScheduleInputs := by
  decide +kernel

/-- Kernel regressions for Art. 147(8) out-of-calendar continuing monthly elections (2021-02-01)
    and startup option effective start months bounded to incorporation month (2026 & 2027). -/
theorem art147_gold_option_timing_regressions :
    let hc35 : List Art147MonthlyHeadcount :=
      [⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 3⟩, ⟨4, 3⟩, ⟨5, 3⟩, ⟨6, 3⟩, ⟨7, 3⟩, ⟨8, 3⟩, ⟨9, 3⟩, ⟨10, 3⟩, ⟨11, 3⟩, ⟨12, 3⟩]
    let ePriorMon2021Feb1 := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2021, 1, false, none, none, some 12, hc35,
       some true, some 10000000, none, none, none, some true, true, some (ymd 2021 2 1), false, none⟩
    let ePriorFalse2021Feb1 := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2021, 1, false, none, none, some 12, hc35,
       some true, some 10000000, none, none, none, some false, true, some (ymd 2021 2 1), false, none⟩
    let eStartupFeb26Timely := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 2, true, some 2, none, none, [],
       none, none, some true, some 299, some 10000000, none, true, some (ymd 2026 2 2), false, none⟩
    let eStartupFeb27Timely := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2027, 2, true, some 2, none, none, [],
       none, none, some true, some 299, some 10000000, none, true, some (ymd 2027 2 1), false, none⟩
    let eStartupFeb26Late := evalArt147QuarterlyRegimeAndOptions
      ⟨.profitTaxCompanyArt80_2_b, 2026, 2, true, some 2, none, none, [],
       none, none, some true, some 299, some 10000000, none, true, some (ymd 2026 2 3), false, none⟩
    ePriorMon2021Feb1.status = .continuingPriorMonthlyOptionTimelinessUnresolved ∧
    ePriorMon2021Feb1.effectiveCadence = .monthly ∧
    ePriorMon2021Feb1.adjustedOptionDeadline = none ∧
    ePriorFalse2021Feb1.status = .outsideCalendarRangeOptionTimelinessUnresolved ∧
    ePriorFalse2021Feb1.effectiveCadence = .unresolved ∧
    eStartupFeb26Timely.status = .determined ∧
    eStartupFeb26Timely.effectiveCadence = .monthly ∧
    eStartupFeb26Timely.optionEffectiveFromMonth = some 2 ∧
    eStartupFeb26Timely.adjustedD112DueDay = some (ymd 2026 3 25) ∧
    eStartupFeb27Timely.status = .determined ∧
    eStartupFeb27Timely.effectiveCadence = .monthly ∧
    eStartupFeb27Timely.optionEffectiveFromMonth = some 2 ∧
    eStartupFeb27Timely.adjustedD112DueDay = some (ymd 2027 3 25) ∧
    eStartupFeb26Late.status = .optionFiledAfterJan31DeadlineRemainsQuarterly ∧
    eStartupFeb26Late.effectiveCadence = .quarterly ∧
    eStartupFeb26Late.optionEffectiveFromMonth = none := by
  decide +kernel

end RoFiscal.L2.Art147_Gold
