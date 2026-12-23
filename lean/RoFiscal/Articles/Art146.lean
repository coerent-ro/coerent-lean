-- ABOUTME: Level 2 Gold formalization of Fiscal Code Art. 146(1)-(12) (Titlul V — CAS duty allocation, third-party benefits, per-source 5x cap with sourceId aggregation, dated Art. 141-gated floor/exemptions/docs, retroactive arrears/reclassification differentials/capped cumulative benefits, and foreign management CAS).
-- ABOUTME: Enforces Romanian CAS nexus, Art. 146(4) presence exclusions, sourceId aggregation, OUG 156/2024, OUG 89/2025 & OUG 54/2026 dated floor reductions, D112 rounding alignment, prior-rate differentials for (9^2), per-month 5xG caps for (10)/(11), Law 296/2020 effective-date gating for (12), and preserves the open Art. 146(5^7) birthday-month question.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T06
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Payroll

namespace RoFiscal.Articles.Art146

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (25 Active Title V Statutory Nodes in `T06`)

Pins `Art. 136`, `Art. 138`, `Art. 139^1`, `Art. 140(1)`, and all 21 active paragraphs of `Art. 146`
against `RoFiscal.Generated.CF.T06.tree` using their exact `normalize_v1` SHA-256 digests.
-/

/-- Active Title V (`T06`) statutory nodes pinned for Fiscal Code Art. 146. -/
def art146_cites : List Cite := [
  { art := 13600, para :=    0, textSha := 0xdf6017c4e5a3229c15debbf657975c0f9b0053aeb96851ef997719e595418d49 }, -- Art. 136
  { art := 13800, para :=    0, textSha := 0xc50ccfa322b72cc2c1405ebc2183a0d0576db99919b34907025ebb5e59e4bf4b }, -- Art. 138
  { art := 13901, para :=    0, textSha := 0x324ed8af2695a6381d189d7faf0e3c99908d12889abe334461f814ccedc9c933 }, -- Art. 139^1
  { art := 14000, para :=  100, textSha := 0x1606d7f3aeab539931070303f198fcdf7278b1ed58c3d2ae7be5a06c1a748eb0 }, -- Art. 140(1)
  { art := 14600, para :=  100, textSha := 0x16dc261a09b065b661f4fd435ded7c44350f895e796037ccb56c4d21c1b38d5a }, -- Art. 146(1)
  { art := 14600, para :=  200, textSha := 0x6776b9bb7f9e9c561d32e417a6de6cd2318205c7466760fa6646da21cca356de }, -- Art. 146(2)
  { art := 14600, para :=  201, textSha := 0x511a75259ea4c122de548755dd93673f6da711af6e235eee5e4c919350fe850f }, -- Art. 146(2^1)
  { art := 14600, para :=  202, textSha := 0xa5fedfff789870349ac8a2e46cab0eaf3498ecfbca7a766cafe599d1f189a569 }, -- Art. 146(2^2)
  { art := 14600, para :=  203, textSha := 0x49883eb02115a21c4b947b2a59da6da284019a7ccbf884395082eedfbcec93ec }, -- Art. 146(2^3)
  { art := 14600, para :=  300, textSha := 0x4fde2a81d402b0c898be5e70b8ee382c00376ec250233807b482ae209e1487d6 }, -- Art. 146(3)
  { art := 14600, para :=  400, textSha := 0x5532df7dfca393d40718968d06f6f4cb6f1b3d7d463467274755e8ccf3ebc658 }, -- Art. 146(4)
  { art := 14600, para :=  500, textSha := 0xd48e330d625e5211128b9f4a033dfce5a81dece2c29ce7a3d156dd88a8b16294 }, -- Art. 146(5)
  { art := 14600, para :=  506, textSha := 0x9bca6ce13be99c1164570adf46f2aa7e70754604b71a09123529505a8872a5be }, -- Art. 146(5^6)
  { art := 14600, para :=  507, textSha := 0xa53601e4a37f622666d71959cb7519bc13f42c3b8bd56fe36601b588fa8e25d6 }, -- Art. 146(5^7)
  { art := 14600, para :=  508, textSha := 0xbbd14d8e1dcfebe6b76bcc370734200ccdb90b24b7c678651e733a53454b0bec }, -- Art. 146(5^8)
  { art := 14600, para :=  509, textSha := 0x601f0d555ef27111bdb2ccec4cfe713ae98571b019cff2e6cedce1bf4e8d3d96 }, -- Art. 146(5^9)
  { art := 14600, para :=  600, textSha := 0x676537c3f3999c1e1244cb0b309f472b068e5ce300b427eef63a955865b3a77b }, -- Art. 146(6)
  { art := 14600, para :=  700, textSha := 0xbd254faca2bb029b686e0f30a850e1c4f8d2ce63b825d2d23a0dfa7000c6a5ab }, -- Art. 146(7)
  { art := 14600, para :=  800, textSha := 0xd267b77e1648ae0859584fd76ed492373d2d130f447ee174bedbd8b0e9ec4ab3 }, -- Art. 146(8)
  { art := 14600, para :=  900, textSha := 0x858b14c93e858442e1d257d92627cfbb845fb974a17de85f26a310d4c4a908b9 }, -- Art. 146(9)
  { art := 14600, para :=  901, textSha := 0x36c57edbefb8efac5cd0645c8ee43200aaba7f6117bf6a115b74aa8b1bcd178f }, -- Art. 146(9^1)
  { art := 14600, para :=  902, textSha := 0xfefffbf8f8c2432368fb428e326f8a1a8f069703aefe59d6635207228db47362 }, -- Art. 146(9^2)
  { art := 14600, para := 1000, textSha := 0xdd39bdd7746feae53ef3165d7c392b69b676dbb9d1f8ba4cfed88761d25b9875 }, -- Art. 146(10)
  { art := 14600, para := 1100, textSha := 0x259a2d906ac31236409003e1ce75cf242a5f5e1b0703cc6f5f0544c8442a85b8 }, -- Art. 146(11)
  { art := 14600, para := 1200, textSha := 0x96d5efb4c07d3c04809cda5949a2ff86183b1b01c677f991574e8dfc27d5b727 }  -- Art. 146(12)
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

/-- Every pinned Art. 136, Art. 138, Art. 139^1, Art. 140(1), and Art. 146(1)-(12) node matches `T06.tree`. -/
theorem art146_cites_fresh :
    art146_cites.length = 25 ∧
    art146_cites.all citeMatchesT06 = true := by
  decide +kernel

/-- Negative control: flipping a single bit in an Art. 146 digest fails verification immediately. -/
theorem art146_cites_catches_single_bit_mutation :
    citeMatchesT06
      { art := 14600, para := 201
        textSha := 0x511a75259ea4c122de548755dd93673f6da711af6e235eee5e4c919350fe850f ^^^ 1 } = false ∧
    citeMatchesT06
      { art := 14600, para := 507
        textSha := 0xa53601e4a37f622666d71959cb7519bc13f42c3b8bd56fe36601b588fa8e25d6 ^^^ 1 } = false := by
  decide +kernel

/-!
## 2. Shared Statutory Constants and Calendar Helpers
-/

/-- Art. 138 lit. a) / Art. 146(5), (5^6), (6), (12): 25% standard individual CAS rate (from 2018-01-01). -/
def art146StandardCasRate : Rate := { num := 25, den := 100, den_pos := by omega }

/-- Art. 146(6) / Art. 143(2): monthly CAS base ceiling multiplier (5x BASS average gross salary). -/
def art146CeilingMultiplier : Nat := 5

/-- Compute nominal 25th payment date after a reference month or quarter (`Art. 146(3),(4),(8)-(11)`). -/
def nominalDue25 (year month : Nat) (quarterly : Bool) : Option (Nat × Nat × Day) :=
  if month < 1 || month > 12 then none
  else
    let lastMonth := if quarterly then ((month - 1) / 3 + 1) * 3 else month
    let (dueY, dueM) := if lastMonth == 12 then (year + 1, 1) else (year, lastMonth + 1)
    some (dueY, dueM, ymd (dueY : Int) dueM 25)

/-- Adjust a nominal 25th payment date under CPF Art. 75 and Art. 155(2) (25 Dec rolls back to 21 Dec or
    preceding working day; other non-working days roll forward to the next working day within 2025-2032). -/
def adjustedDue25 (dueY dueM : Nat) : Option Day :=
  let v :=
    if dueM == 12 then
      RoFiscal.Procedure.CpfBridge.evalPrevWorkingDayVerdict (ymd (dueY : Int) 12 21)
    else
      RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd (dueY : Int) dueM 25)
  match v with
  | .value d => some d
  | _ => none

/-!
## 3. Art. 146(1), (2), (2^1), (2^2), (2^3), (3), (4), (8) — CAS Duty Allocation & Payment Deadlines
-/

/-- Payment/employment arrangement governed by Art. 146(1)-(4) and (8), distinguishing institutional
    budget-borne CAS (`136(d)` unemployment, `136(f)` missions) from withheld sickness allowances
    (`136(d)` Art. 143(4), `136(e)` Art. 144). -/
inductive Art146ArrangementKind where
  | domesticOrAssimilatedEmployer
  | art136dUnemploymentBudget
  | art136dUnemployedSicknessWithheld
  | art136eCnasSicknessWithheld
  | art136fSendingUnitMission
  | foreignEmployerEuOrTreaty
  | foreignEmployerNonEuNonTreaty
  | thirdPartyViaRoEmployer
  | thirdPartyDirectByRoPayer
  | thirdPartyDirectByNonResidentPayer
deriving DecidableEq, Repr

/-- Whether an item is direct salary/institutional pay, a third-party benefit (`2^1`-`2^2`), or
    employment-related third-party cash/in-kind income (`2^3`). -/
inductive Art146ThirdPartyItemKind where
  | notThirdParty
  | thirdPartyBenefit
  | thirdPartyEmploymentIncome
deriving DecidableEq, Repr

/-- Qualifying legal relationship under Art. 146(2^1) & (2^3) (five statutory bases vs unrelated). -/
inductive Art146ThirdPartyRelationship where
  | notApplicableDirectPay
  | employmentContract
  | publicServiceRelation
  | secondmentAct
  | statutorySpecialStatus
  | contractualRelationBetweenParties
  | unrelatedNoQualifyingBasis
deriving DecidableEq, Repr

/-- Tax residency and social security coordination status of the employer. -/
inductive Art146EmployerResidencyKind where
  | romanianResidentEmployer
  | foreignEuOrTreatyEmployer
  | foreignNonEuNonTreatyEmployer
  | notApplicableInstitution
deriving DecidableEq, Repr

/-- Caller-validated payment cadence under Art. 146(3) / Art. 80(2)-(4) / Art. 147(4)-(11). -/
inductive Art146PaymentCadence where
  | monthly
  | quarterly
deriving DecidableEq, Repr

/-- Party responsible for calculating, withholding (where applicable), and paying CAS under Art. 146. -/
inductive Art146LiableParty where
  | employerOrAssimilatedPayer
  | art136dToFInstitution
  | romanianResidentThirdPartyPayer
  | individualEmployee
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for Art. 146(1)-(4), (8) duty allocation and payment deadline determination. -/
inductive Art146DutyStatus where
  | determined
  | determinedNominalOnlyOutsideCalendarRange
  | outsideArt146ScopeNoRomanianCasDue
  | outsideThirdPartyScopeUnrelatedBenefit
  | needsRomanianNexusAndLiabilityCheck
  | needsForeignEmployerPresenceCheck
  | needsAgreementConfirmation
  | needsEmployerElectionConfirmation
  | invalidElectionByIneligibleEmployer
  | unresolvedDirectThirdPartyNoAgreement
  | incompatibleArrangementInputs
  | invalidReferenceMonth
deriving DecidableEq, Repr

/-- The month's CAS rate of `Art. 138 lit. a)`, read from its dated schedule. A month that starts before
    the first stored step is answered with `beforeCoverage` and that step's first day. -/
def evalArt146CasRate (year month : Nat) : Verdict Rate :=
  RoFiscal.Parameters.Payroll.casEmployeeRate.eval (ymd year month 1)

/-- Every stored step of the CAS rate of `Art. 138 lit. a)` equals `art146StandardCasRate`, the rate the
    floor and top-up rules of this module compute with and `evalArt146ForeignManagementCas` reports as
    `casRatePct = some 25`. A step with another rate makes this fail, and those rules then need the rate
    of each month. -/
theorem art146_cas_rate_steps_match_standard_rate :
    RoFiscal.Parameters.Payroll.casEmployeeRate.steps.all
      (fun step => step.value.toRat == art146StandardCasRate.toRat) = true := by
  decide +kernel

/-- Inputs for Art. 146(1), (2), (2^1)-(2^3), (3), (4), (8) CAS duty and deadline allocation.
    - `romanianSalaryNexusAndCasDue`: confirms Romanian salary/benefit nexus and actual Romanian CAS
      liability under Title V and applicable EU/treaty social security coordination;
    - `foreignEmployerHasRoPresence`: whether a foreign EU/treaty employer has a registered office,
      permanent establishment, or representative office in Romania (disqualifying Art. 146(4) employee agreement);
    - `cadence`: caller-validated monthly or quarterly cadence under Art. 80(2)-(4) / Art. 147(4)-(11). -/
structure Art146DutyFacts where
  arrangement : Art146ArrangementKind
  thirdPartyItem : Art146ThirdPartyItemKind
  thirdPartyRelationship : Art146ThirdPartyRelationship
  employerResidency : Art146EmployerResidencyKind
  romanianSalaryNexusAndCasDue : Option Bool
  foreignEmployerHasRoPresence : Option Bool
  cadence : Art146PaymentCadence
  agreementWithForeignEmployer : Option Bool
  employerElectsThirdPartyCas : Option Bool
  incomeYear : Nat
  incomeMonth : Nat
deriving DecidableEq, Repr

/-- Structured result for Art. 146(1)-(4) and (8) duty allocation and payment deadline.
    Uses typed `Option` flags so unresolved/incompatible states never emit false `false` ("No") defaults. -/
structure Art146DutyResult where
  status : Art146DutyStatus
  liableParty : Art146LiableParty
  withholdsAtSource : Option Bool
  calculatesOwnOrEmployerCas : Option Bool
  jointPaymentWithEmployerCas : Option Bool
  employerElectionApplied : Option Bool
  thirdPartyIncomeExtensionApplied : Option Bool
  effectiveCadence : Option Art146PaymentCadence
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art146DutyMissingFacts (st : Art146DutyStatus) : List FactKey :=
  match st with
  | .needsRomanianNexusAndLiabilityCheck => [.inputFact "f_romanian_salary_nexus_and_cas_due" []]
  | .needsForeignEmployerPresenceCheck => [.inputFact "f_foreign_employer_has_ro_presence" []]
  | .needsAgreementConfirmation => [.inputFact "f_agreement_with_foreign_employer" []]
  | .needsEmployerElectionConfirmation => [.inputFact "f_employer_elects_third_party_cas" []]
  | _ => []

/-- True iff `arr` is one of the three third-party routes under Art. 146(2^1)-(2^3). -/
def Art146ArrangementKind.isThirdParty : Art146ArrangementKind → Bool
  | .thirdPartyViaRoEmployer
  | .thirdPartyDirectByRoPayer
  | .thirdPartyDirectByNonResidentPayer => true
  | _ => false

/-- Art. 146(1), (2), (2^1), (2^2), (2^3), (3), (4), (8): Allocate CAS calculation, withholding,
    joint employer-CAS payment, and monthly/quarterly 25th payment deadlines (with CPF Art. 75 / 155(2)
    working-day adjustment within 2025-2032, explicitly flagging dates outside that calendar range).
    Rejects incompatible arrangement/item/residency/cadence combinations and requires Romanian nexus,
    Art. 146(4) no-RO-presence (seat/PE/representative office), and the five `(2^1)/(2^3)` relationships. -/
def evalArt146CasDutyAndDeadline (f : Art146DutyFacts) : Verdict Art146DutyResult :=
  let noResult (st : Art146DutyStatus) (party : Art146LiableParty := .unresolved) : Art146DutyResult := {
    status := st
    liableParty := party
    withholdsAtSource := none
    calculatesOwnOrEmployerCas := none
    jointPaymentWithEmployerCas := none
    employerElectionApplied := none
    thirdPartyIncomeExtensionApplied := none
    effectiveCadence := none
    nominalDueDay := none
    adjustedDueDay := none
    missingFacts := art146DutyMissingFacts st
  }
  let ok (party : Art146LiableParty) (withholds ownOrEmp joint elected : Bool)
      (effCad : Art146PaymentCadence) (dueY dueM : Nat) (nomDay : Day) : Art146DutyResult :=
    let adj := adjustedDue25 dueY dueM
    let st : Art146DutyStatus :=
      match adj with
      | some _ => .determined
      | none => .determinedNominalOnlyOutsideCalendarRange
    let tpExt : Bool :=
      f.arrangement.isThirdParty && (f.thirdPartyItem == .thirdPartyEmploymentIncome)
    { status := st
      liableParty := party
      withholdsAtSource := some withholds
      calculatesOwnOrEmployerCas := some ownOrEmp
      jointPaymentWithEmployerCas := some joint
      employerElectionApplied := some elected
      thirdPartyIncomeExtensionApplied := some tpExt
      effectiveCadence := some effCad
      nominalDueDay := some nomDay
      adjustedDueDay := adj
      missingFacts := [] }
  -- 1. Validate calendar month
  match nominalDue25 f.incomeYear f.incomeMonth false, nominalDue25 f.incomeYear f.incomeMonth true with
  | none, _ | _, none => .value (noResult .invalidReferenceMonth)
  | some (mY, mM, mNom), some (qY, qM, qNom) =>
      Core.Verdict.bind (evalArt146CasRate f.incomeYear f.incomeMonth) fun _ =>
      .value <|
      -- 2. Reject incompatible input combinations BEFORE allocating duties
      let incompatibleItemRel : Bool :=
        if f.arrangement.isThirdParty then
          f.thirdPartyItem == .notThirdParty || f.thirdPartyRelationship == .notApplicableDirectPay
        else
          f.thirdPartyItem != .notThirdParty || f.thirdPartyRelationship != .notApplicableDirectPay
      let incompatibleResidency : Bool :=
        match f.arrangement with
        | .domesticOrAssimilatedEmployer => f.employerResidency != .romanianResidentEmployer
        | .thirdPartyViaRoEmployer => f.employerResidency != .romanianResidentEmployer
        | .foreignEmployerEuOrTreaty => f.employerResidency != .foreignEuOrTreatyEmployer
        | .foreignEmployerNonEuNonTreaty => f.employerResidency != .foreignNonEuNonTreatyEmployer
        | .art136dUnemploymentBudget
        | .art136dUnemployedSicknessWithheld
        | .art136eCnasSicknessWithheld
        | .art136fSendingUnitMission => f.employerResidency != .notApplicableInstitution
        | .thirdPartyDirectByRoPayer
        | .thirdPartyDirectByNonResidentPayer => f.employerResidency == .notApplicableInstitution
      let incompatibleElection : Bool :=
        f.employerElectsThirdPartyCas == some true &&
        f.arrangement != .thirdPartyDirectByNonResidentPayer
      let incompatibleCadence : Bool :=
        f.cadence == .quarterly && f.arrangement != .domesticOrAssimilatedEmployer
      if incompatibleItemRel || incompatibleResidency || incompatibleElection || incompatibleCadence then
        noResult .incompatibleArrangementInputs
      else if f.arrangement.isThirdParty && f.thirdPartyRelationship == .unrelatedNoQualifyingBasis then
        noResult .outsideThirdPartyScopeUnrelatedBenefit .notApplicable
      else
        -- 3. Require Romanian salary/benefit nexus & actual Romanian CAS liability
        match f.romanianSalaryNexusAndCasDue with
        | some false => noResult .outsideArt146ScopeNoRomanianCasDue .notApplicable
        | none => noResult .needsRomanianNexusAndLiabilityCheck
        | some true =>
            match f.arrangement with
            | .domesticOrAssimilatedEmployer =>
                match f.cadence with
                | .monthly => ok .employerOrAssimilatedPayer true true true false .monthly mY mM mNom
                | .quarterly => ok .employerOrAssimilatedPayer true true true false .quarterly qY qM qNom
            | .art136dUnemploymentBudget =>
                -- Art. 143(3)/(5) & Art. 146(1): unemployment insurance budget bears CAS (no withholding from net).
                ok .art136dToFInstitution false true false false .monthly mY mM mNom
            | .art136dUnemployedSicknessWithheld =>
                -- Art. 143(4) & Art. 146(1): CAS withheld from unemployed person's sickness allowance.
                ok .art136dToFInstitution true false false false .monthly mY mM mNom
            | .art136eCnasSicknessWithheld =>
                -- Art. 144 & Art. 146(1): CAS withheld from FNUASS sickness allowance.
                ok .art136dToFInstitution true false false false .monthly mY mM mNom
            | .art136fSendingUnitMission =>
                -- Art. 145 & Art. 146(1): sending unit calculates and pays CAS on permanent mission spouse/personnel.
                ok .art136dToFInstitution false true false false .monthly mY mM mNom
            | .foreignEmployerNonEuNonTreaty =>
                -- Art. 146(2) & (8): individual self-assesses and pays monthly by 25th.
                ok .individualEmployee false true true false .monthly mY mM mNom
            | .foreignEmployerEuOrTreaty =>
                -- Art. 146(4): requires NO RO registered seat, PE, or representative office AND an agreement.
                match f.foreignEmployerHasRoPresence with
                | none => noResult .needsForeignEmployerPresenceCheck
                | some true =>
                    -- Has RO seat/PE/representative office -> Art. 146(4) exception does NOT apply; employer pays.
                    ok .employerOrAssimilatedPayer true true true false .monthly mY mM mNom
                | some false =>
                    match f.agreementWithForeignEmployer with
                    | none => noResult .needsAgreementConfirmation
                    | some true => ok .individualEmployee false true true false .monthly mY mM mNom
                    | some false => ok .employerOrAssimilatedPayer true true true false .monthly mY mM mNom
            | .thirdPartyViaRoEmployer =>
                -- Art. 146(2^1) lit. a) & (2^3): Romanian tax-resident employer calculates, withholds, and pays.
                ok .employerOrAssimilatedPayer true false false false .monthly mY mM mNom
            | .thirdPartyDirectByRoPayer =>
                -- Art. 146(2^1) lit. b) & (2^3): RO resident third-party payer, EXCEPT employment contract with
                -- non-resident EU/treaty employer lacking RO seat/PE/representative office -> Art. 146(4).
                if f.employerResidency == .foreignEuOrTreatyEmployer &&
                   f.thirdPartyRelationship == .employmentContract then
                  match f.foreignEmployerHasRoPresence with
                  | none => noResult .needsForeignEmployerPresenceCheck
                  | some true =>
                      -- Foreign employer has RO seat/PE/representative office -> Art. 146(4) not applicable; RO third party pays.
                      ok .romanianResidentThirdPartyPayer true false false false .monthly mY mM mNom
                  | some false =>
                      match f.agreementWithForeignEmployer with
                      | none => noResult .needsAgreementConfirmation
                      | some true => ok .individualEmployee false true true false .monthly mY mM mNom
                      | some false =>
                          -- Art. 146(2^1)(b) carves out employees for whom alin. (4) applies; alin. (4) requires
                          -- an agreement. Without an agreement, neither Art. 146(2^1)(b) nor Art. 147(13)/(15)
                          -- resolves whether a separately paid resident third-party benefit stays with the
                          -- resident payer or shifts to the non-resident employer.
                          noResult .unresolvedDirectThirdPartyNoAgreement
                else
                  ok .romanianResidentThirdPartyPayer true false false false .monthly mY mM mNom
            | .thirdPartyDirectByNonResidentPayer =>
                -- Art. 146(2^1) lit. c), (2^2) & (2^3): individual pays unless an eligible employer elects to take over.
                let employerEligibleToElect : Bool :=
                  f.employerResidency == .romanianResidentEmployer ||
                  f.employerResidency == .foreignEuOrTreatyEmployer
                if !employerEligibleToElect then
                  match f.employerElectsThirdPartyCas with
                  | some true => noResult .invalidElectionByIneligibleEmployer
                  | _ => ok .individualEmployee false false false false .monthly mY mM mNom
                else
                  match f.employerElectsThirdPartyCas with
                  | none => noResult .needsEmployerElectionConfirmation
                  | some true => ok .employerOrAssimilatedPayer true false false true .monthly mY mM mNom
                  | some false => ok .individualEmployee false false false false .monthly mY mM mNom

/-!
## 4. Art. 146(6) — Per-Source 5x Average Gross Salary Ceiling for Art. 136 lit. d)-f) (Aggregated by `sourceId`)
-/

/-- Category under Art. 136 lit. d)-f) for the per-source 5x CAS base ceiling (Art. 146(6)). -/
inductive Art146InstitutionalCategory where
  | anofmUnemploymentLitD
  | cnasSicknessLitE
  | sendingUnitMissionLitF
  | notArt136dToF
deriving DecidableEq, Repr

/-- One monthly income row for a place of income (`loc de realizare al venitului`) under Art. 146(6).
    Multiple rows with the same `sourceId` in the same month are aggregated before applying `5 * G`. -/
structure Art146SourceBase where
  sourceId : Nat
  monthlyBaseBani : Nat
deriving DecidableEq, Repr

/-- Insert/merge one row into an aggregated per-`sourceId` list, summing `monthlyBaseBani` for matching `sourceId`. -/
def mergeSourceRow (acc : List Art146SourceBase) (row : Art146SourceBase) : List Art146SourceBase :=
  match acc with
  | [] => [row]
  | h :: t =>
      if h.sourceId == row.sourceId then
        { h with monthlyBaseBani := h.monthlyBaseBani + row.monthlyBaseBani } :: t
      else
        h :: mergeSourceRow t row

/-- Aggregate all monthly rows sharing the same `sourceId` before applying Art. 146(6)'s per-place `5 * G` cap. -/
def aggregateSourcesById (xs : List Art146SourceBase) : List Art146SourceBase :=
  xs.foldl mergeSourceRow []

/-- Decision status for Art. 146(6) per-source 5x CAS base cap. -/
inductive Art146CapStatus where
  | calculated
  | outsideArt146_6Scope
  | needsAverageGrossSalary
  | invalidAverageGrossSalary
  | invalidEmptySources
deriving DecidableEq, Repr

/-- Inputs scoped to ONE reference month for Art. 146(6) per-source 5x BASS average gross salary ceiling. -/
structure Art146InstitutionalSourcesFacts where
  category : Art146InstitutionalCategory
  avgGrossSalaryBani : Option Nat
  sources : List Art146SourceBase
deriving DecidableEq, Repr

/-- Result for Art. 146(6): aggregates rows by `sourceId`, caps each distinct income source at `5 * G`, and applies 25% CAS. -/
structure Art146InstitutionalSourcesResult where
  status : Art146CapStatus
  ceilingPerSourceBani : Option Nat
  sourcesCount : Nat
  sourcesCappedCount : Nat
  totalUncappedBaseBani : Option Nat
  totalCappedBaseBani : Option Nat
  totalCasDueExactBani : Option Rat
  totalCasDueRoundedBani : Option Bani
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Art. 146(6) & (5): For persons under Art. 136 lit. d)-f) in one reference month, aggregate rows by `sourceId`
    first so a single place of income can NEVER receive the `5 * G` ceiling twice, cap each distinct source at
    `5 * avgGrossSalaryBani`, sum capped bases, and apply 25% CAS (Art. 138 lit. a)). -/
def evalArt146InstitutionalSourcesCap (f : Art146InstitutionalSourcesFacts) : Art146InstitutionalSourcesResult :=
  let merged := aggregateSourcesById f.sources
  let emptyRes (st : Art146CapStatus) : Art146InstitutionalSourcesResult := {
    status := st
    ceilingPerSourceBani := none
    sourcesCount := merged.length
    sourcesCappedCount := 0
    totalUncappedBaseBani := none
    totalCappedBaseBani := none
    totalCasDueExactBani := none
    totalCasDueRoundedBani := none
    missingFacts := match st with
      | .needsAverageGrossSalary => [.inputFact "f_avg_gross_salary_lei" []]
      | _ => []
  }
  match f.category with
  | .notArt136dToF => emptyRes .outsideArt146_6Scope
  | _ =>
      if merged.isEmpty then emptyRes .invalidEmptySources
      else
        match f.avgGrossSalaryBani with
        | none => emptyRes .needsAverageGrossSalary
        | some 0 => emptyRes .invalidAverageGrossSalary
        | some avg =>
            let cap : Nat := art146CeilingMultiplier * avg
            let totalUncapped : Nat := merged.foldl (fun acc s => acc + s.monthlyBaseBani) 0
            let totalCapped : Nat := merged.foldl (fun acc s => acc + min s.monthlyBaseBani cap) 0
            let cappedCnt : Nat := merged.foldl (fun acc s => if cap < s.monthlyBaseBani then acc + 1 else acc) 0
            let casExact : Rat := art146StandardCasRate.exactBani (totalCapped : Bani)
            let casRounded : Bani := roundHalfUpRat casExact
            {
              status := .calculated
              ceilingPerSourceBani := some cap
              sourcesCount := merged.length
              sourcesCappedCount := cappedCnt
              totalUncappedBaseBani := some totalUncapped
              totalCappedBaseBani := some totalCapped
              totalCasDueExactBani := some casExact
              totalCasDueRoundedBani := some casRounded
              missingFacts := []
            }

/-!
## 5. Art. 146(5^6), (5^7), (5^8) — Dated, Art. 141-Gated Minimum-Base CAS Floor & Open Birthday-Month Question
-/

/-- Statutory minimum wage and OUG 156/2024 LXVI(5) / OUG 89/2025 III(5) / OUG 54/2026 60(5) floor
    reduction in bani for a calendar month, read from the dated payroll schedules on the first day of the
    month (`2025-01..2026-06`: `4,050 - 300 = 3,750 lei`; `2026-07..2027-06`: `4,325 - 200 = 4,125 lei`;
    `2027-07..2027-12`: `4,325 - 100 = 4,225 lei`; from `2028-01` the law holds no exempt amount, so nothing
    reduces the floor). A month before the
    first stored wage is answered with `beforeCoverage` and that wage's first day. The caller checks
    that `month` is a calendar month. -/
def evalStatutoryFloorParams (year month : Nat) : Verdict (Nat × Nat) :=
  let firstDay := ymd year month 1
  Core.Verdict.bind (RoFiscal.Parameters.Payroll.minimumGrossWage.eval firstDay) fun wageBani =>
  Core.Verdict.bind (RoFiscal.Parameters.Payroll.minimumWageExemptAmount.eval firstDay) fun reductionBani =>
    .value (wageBani, reductionBani.getD 0)

/-- For every month of 2025 to 2028 the schedules give the pinned wage and reduction. -/
theorem evalStatutoryFloorParams_eq (year month : Nat)
    (hyear : year = 2025 ∨ year = 2026 ∨ year = 2027 ∨ year = 2028)
    (hmonth : 1 ≤ month ∧ month ≤ 12) :
    evalStatutoryFloorParams year month =
      if year == 2025 then .value (405000, 30000)
      else if year == 2026 && month ≤ 6 then .value (405000, 30000)
      else if year == 2026 || year == 2027 && month ≤ 6 then .value (432500, 20000)
      else if year == 2027 then .value (432500, 10000)
      else .value (432500, 0) := by
  have hrange : month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨
      month = 7 ∨ month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 ∨ month = 12 := by omega
  rcases hyear with rfl | rfl | rfl | rfl <;>
    rcases hrange with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

/-- A month that starts before the first stored minimum wage has no floor parameters: the answer is
    `beforeCoverage` with the first day of that wage. -/
theorem evalStatutoryFloorParams_before_coverage (year month : Nat)
    (hbefore : ymd year month 1 < RoFiscal.Parameters.Payroll.minimumGrossWage.earliest.first) :
    evalStatutoryFloorParams year month =
      .blocked (.beforeCoverage RoFiscal.Parameters.Payroll.minimumGrossWage.earliest.first) := by
  simp [evalStatutoryFloorParams, eval_before_coverage _ _ hbefore, Verdict.bind]

/-- Age relation to the Art. 146(5^7) statutory age limit (26 for students lit. a), 18 for apprentices lit. b)).
    Explicitly separates `reachesLimitInMonth` because the statute and HG 1/2016 norms do not resolve
    whether the exemption holds during the month the age limit is reached. -/
inductive Art146AgeLimitTiming where
  | strictlyBelowLimit
  | reachesLimitInMonth
  | aboveLimit
deriving DecidableEq, Repr

/-- How the summed contribution base of several employment contracts compares with the minimum wage of
    `Art. 146(5^7) lit. e)`. -/
inductive SummedBaseComparison where
  | reachesMinimum
  | belowMinimum
  | needsActiveDays
  | activeDaysOutOfRange
deriving DecidableEq, Repr

/-- `Art. 146(5^7) lit. e)` for a month in which the contracts were active on some working days only.
    `OMF 1855/2022`, the procedure of `Art. 146(5^8)`, prorates the minimum wage by the days worked (`Art. 1(3)`) and
    compares the summed base with the minimum wage "aferent zilelor lucrate în care contractele au fost active"
    (`Art. 5`, example 3). `activeDays` counts the working days on which at least one of the contracts was active. It
    lies between the active days of one contract and the whole month: another number is refused, and without it only a
    sum for which both ends give the same answer is decided. `minimumWageBani` is the wage of the month less its exempt amount. -/
def compareSummedBase (minimumWageBani totalDays contractActiveDays : Nat) (activeDays : Option Nat)
    (summedBaseBani : Nat) : SummedBaseComparison :=
  let reaches (days : Nat) : Bool := decide (minimumWageBani * days ≤ summedBaseBani * totalDays)
  match activeDays with
  | some days =>
      if days < contractActiveDays || totalDays < days then .activeDaysOutOfRange
      else if reaches days then .reachesMinimum
      else .belowMinimum
  | none =>
      if reaches totalDays then .reachesMinimum
      else if reaches contractActiveDays then .needsActiveDays
      else .belowMinimum

/-- Without the days on which the contracts were active, a decided comparison holds for every possible number of
    them. -/
theorem compareSummedBase_none_agrees (minimumWageBani totalDays contractActiveDays days summedBaseBani : Nat)
    (hlow : contractActiveDays ≤ days) (hhigh : days ≤ totalDays)
    (hdecided : compareSummedBase minimumWageBani totalDays contractActiveDays none summedBaseBani ≠ .needsActiveDays) :
    compareSummedBase minimumWageBani totalDays contractActiveDays none summedBaseBani =
      compareSummedBase minimumWageBani totalDays contractActiveDays (some days) summedBaseBani := by
  have h1 : minimumWageBani * contractActiveDays ≤ minimumWageBani * days := Nat.mul_le_mul_left _ hlow
  have h2 : minimumWageBani * days ≤ minimumWageBani * totalDays := Nat.mul_le_mul_left _ hhigh
  have hrange : ¬ (days < contractActiveDays ∨ totalDays < days) := by omega
  unfold compareSummedBase at hdecided ⊢
  by_cases ht : minimumWageBani * totalDays ≤ summedBaseBani * totalDays
  · simp [ht, hrange, Nat.le_trans h2 ht]
  · by_cases hc : minimumWageBani * contractActiveDays ≤ summedBaseBani * totalDays
    · simp [ht, hc] at hdecided
    · simp [ht, hc, hrange, show ¬ minimumWageBani * days ≤ summedBaseBani * totalDays from fun h => hc (Nat.le_trans h1 h)]

/-- Claimed exemption ground under Art. 146(5^7) lit. a)-e). -/
inductive Art146FloorExemptionGround where
  | noneClaimed
  | studentLitA
  | apprenticeLitB
  | disabilityOrShortWorkdayLitC
  | publicOldAgePensionerLitD
  | multipleEmploymentContractsLitE
deriving DecidableEq, Repr

/-- Outcome status for Art. 146(5^6)-(5^8) floor, exemption, and documentary duty assessment. -/
inductive Art146FloorStatus where
  | floorApplied
  | aboveFloorNoTopUpDue
  | exemptFromFloor
  | exemptFromCasUnderArt141
  | notSubjectNonEmploymentContract
  | birthdayMonthAgeLimitOpen
  | missingSupportingDocuments
  | needsSupportingDocsConfirmation
  | needsMinisterialOrderProcedure
  | needsContractsActiveWorkingDays
  | invalidFloorInputs
deriving DecidableEq, Repr

/-- Inputs for Art. 146(5^6)-(5^8) dated CAS minimum-base floor, Art. 141 liability gate, exemptions,
    and Art. 146(5^8) proof obligations. Derives minimum wage and OUG 156/2024 / OUG 89/2025 /
    OUG 54/2026 floor reduction directly from `(incomeYear, incomeMonth)`. -/
structure Art146FloorFacts where
  isEmploymentContract : Bool
  exemptFromCasArt141 : Bool
  incomeYear : Nat
  incomeMonth : Nat
  totalWorkingDays : Nat
  activeWorkingDays : Nat
  actualMonthlyCasBaseBani : Nat
  exemptionGround : Art146FloorExemptionGround
  ageLimitTiming : Art146AgeLimitTiming
  specialOrNonIntegratedPension : Option Bool
  cumulativeEmploymentContractBaseBani : Option Nat
  supportingDocsProvided : Option Bool
  /-- Working days of the month on which at least one of the employment contracts was active (`compareSummedBase`),
      asked only when the summed base does not decide without it. -/
  employmentContractsActiveWorkingDays : Option Nat := none
deriving DecidableEq, Repr

/-- Result for Art. 146(5^6)-(5^8): derives dated statutory floor base (`3,750` to `4,325` lei),
    preserves known `actualEmployeeCasExactBani` even on `birthdayMonthAgeLimitOpen`, and aligns
    `employerCasTopUpD112RoundedBani` with `Payslip` (`max 0 (round minCas - round actualCas)`). -/
structure Art146FloorResult where
  status : Art146FloorStatus
  employerMustRequestDocs : Bool
  ministerialOrderProcedureApplies : Bool
  statutoryMinimumWageBani : Option Nat
  statutoryFloorReductionBani : Option Nat
  proratedFloorBaseBani : Option Rat
  minCasFloorExactBani : Option Rat
  actualEmployeeCasExactBani : Option Rat
  employerCasTopUpExactBani : Option Rat
  employerCasTopUpD112RoundedBani : Option Bani
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art146FloorMissingFacts (f : Art146FloorFacts) (st : Art146FloorStatus) : List FactKey :=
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

/-- Art. 146(5^6), (5^7), (5^8): Assess the dated CAS minimum-base floor on full-time or part-time CIM
    contracts with an explicit Art. 141 CAS-exemption gate, statutory OUG 156/2024 / OUG 89/2025 / OUG 54/2026 floor reduction,
    known-CAS preservation on open birthday months, immediate zero-top-up resolution when `actualCas >= minCas`,
    and D112 rounding reconciled with `Payslip.lean`. A month before the first stored minimum wage
    is answered with `beforeCoverage`. -/
def evalArt146FloorAndExemptions (f : Art146FloorFacts) : Verdict Art146FloorResult :=
  let noAmounts (st : Art146FloorStatus) (reqDocs minOrder : Bool)
      (mwOpt redOpt : Option Nat := none) (baseOpt minCasOpt actCasOpt : Option Rat := none) :
      Art146FloorResult := {
    status := st
    employerMustRequestDocs := reqDocs
    ministerialOrderProcedureApplies := minOrder
    statutoryMinimumWageBani := mwOpt
    statutoryFloorReductionBani := redOpt
    proratedFloorBaseBani := baseOpt
    minCasFloorExactBani := minCasOpt
    actualEmployeeCasExactBani := actCasOpt
    employerCasTopUpExactBani := none
    employerCasTopUpD112RoundedBani := none
    missingFacts := art146FloorMissingFacts f st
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
        else if f.exemptFromCasArt141 then
          {
            status := .exemptFromCasUnderArt141
            employerMustRequestDocs := false
            ministerialOrderProcedureApplies := false
            statutoryMinimumWageBani := some mwBani
            statutoryFloorReductionBani := some redBani
            proratedFloorBaseBani := some 0
            minCasFloorExactBani := some 0
            actualEmployeeCasExactBani := some 0
            employerCasTopUpExactBani := some 0
            employerCasTopUpD112RoundedBani := some 0
            missingFacts := []
          }
        else
          let effectiveMinWage : Nat := mwBani - redBani
          let proratedBase : Rat :=
            ((effectiveMinWage * f.activeWorkingDays : Nat) : Rat) / (f.totalWorkingDays : Rat)
          let minCas : Rat := proratedBase * art146StandardCasRate.toRat
          let actualCas : Rat := art146StandardCasRate.exactBani (f.actualMonthlyCasBaseBani : Bani)
          let diff : Rat := minCas - actualCas
          let topUpExact : Rat := if diff ≤ 0 then 0 else diff
          let minCasD112 : Bani := roundHalfUpRat minCas
          let actualCasD112 : Bani := roundHalfUpRat actualCas
          let topUpD112 : Bani := max 0 (minCasD112 - actualCasD112)
          let mkKnown (st : Art146FloorStatus) (reqDocs minOrder : Bool) (topEx : Option Rat) (topRd : Option Bani) :
              Art146FloorResult := {
            status := st
            employerMustRequestDocs := reqDocs
            ministerialOrderProcedureApplies := minOrder
            statutoryMinimumWageBani := some mwBani
            statutoryFloorReductionBani := some redBani
            proratedFloorBaseBani := some proratedBase
            minCasFloorExactBani := some minCas
            actualEmployeeCasExactBani := some actualCas
            employerCasTopUpExactBani := topEx
            employerCasTopUpD112RoundedBani := topRd
            missingFacts := art146FloorMissingFacts f st
          }
          -- When actual employee CAS already meets or exceeds the prorated floor (both exact and D112),
          -- no employer top-up is due regardless of exemptions or birthday-month ambiguity!
          if diff ≤ 0 && topUpD112 == 0 then
            mkKnown .aboveFloorNoTopUpDue false false (some 0) (some 0)
          else
            let applied (reqDocs minOrder : Bool) :=
              mkKnown .floorApplied reqDocs minOrder (some topUpExact) (some topUpD112)
            let exempt (reqDocs minOrder : Bool) :=
              mkKnown .exemptFromFloor reqDocs minOrder (some 0) (some 0)
            let pending (st : Art146FloorStatus) (reqDocs minOrder : Bool) :=
              mkKnown st reqDocs minOrder none none
            let checkDocs (minOrder : Bool) : Art146FloorResult :=
              match f.supportingDocsProvided with
              | some true => exempt true minOrder
              | some false => pending .missingSupportingDocuments true minOrder
              | none => pending .needsSupportingDocsConfirmation true minOrder
            match f.exemptionGround with
            | .noneClaimed => applied false false
            | .studentLitA =>
                match f.ageLimitTiming with
                | .strictlyBelowLimit => checkDocs false
                | .reachesLimitInMonth => pending .birthdayMonthAgeLimitOpen true false
                | .aboveLimit => applied false false
            | .apprenticeLitB =>
                -- Art. 146(5^8) lists lit. a), c), d) for supporting documents and lit. e) for ministerial order; NOT lit. b).
                match f.ageLimitTiming with
                | .strictlyBelowLimit => exempt false false
                | .reachesLimitInMonth => pending .birthdayMonthAgeLimitOpen false false
                | .aboveLimit => applied false false
            | .disabilityOrShortWorkdayLitC =>
                checkDocs false
            | .publicOldAgePensionerLitD =>
                match f.specialOrNonIntegratedPension with
                | some true => applied false false
                | some false => checkDocs false
                | none => pending .needsSupportingDocsConfirmation true false
            | .multipleEmploymentContractsLitE =>
                -- OMF 1855/2022 Art. 2(5): without the employee's declaration each employer applies the floor.
                if f.supportingDocsProvided == some false then applied false true
                else match f.cumulativeEmploymentContractBaseBani with
                | none => pending .needsMinisterialOrderProcedure false true
                | some cumBase =>
                    match compareSummedBase effectiveMinWage f.totalWorkingDays f.activeWorkingDays
                        f.employmentContractsActiveWorkingDays cumBase with
                    | .belowMinimum => applied false true
                    | .needsActiveDays => pending .needsContractsActiveWorkingDays false true
                    | .activeDaysOutOfRange => pending .invalidFloorInputs false true
                    | .reachesMinimum =>
                      if f.supportingDocsProvided == some true then exempt false true
                      else pending .needsMinisterialOrderProcedure false true

/-!
## 6. Art. 146(9), (9^1), (9^2), (10), (11) — Retroactive Arrears, `(9^2)` Differentials, and Capped `(10)/(11)` Benefits
-/

/-- Type of retroactive CAS settlement governed by Art. 146(9)-(11). -/
inductive Art146RetroactiveKind where
  | judicialSalaryArrearsArt146_9
  | statutorySalaryArrearsArt146_9_1
  | judicialWorkingConditionsReclassArt146_9_2
  | cumulativeUnemploymentArt146_10
  | cumulativeSicknessArt146_11
deriving DecidableEq, Repr

/-- Event month triggering the 25th-of-following-month payment deadline under Art. 146(9)-(11). -/
inductive Art146DeadlineTrigger where
  | paymentDate
  | judgmentEnforceabilityDate
  | unresolved
deriving DecidableEq, Repr

/-- Statutory incidence of retroactive CAS, distinguishing employee/recipient withholding,
    employer-borne `(9^2)` working-condition differences, and Art. 143(3) budget-borne unemployment CAS. -/
inductive Art146RetroactiveIncidence where
  | withheldFromEmployeeOrRecipient
  | employerBorneDifference
  | unemploymentBudgetBorneArt143_3
  | unresolved
deriving DecidableEq, Repr

/-- Outcome status for Art. 146(9)-(11) retroactive CAS calculation. -/
inductive Art146RetroactiveStatus where
  | calculated
  | calculatedNominalOnlyOutsideCalendarRange
  | outsideRetroactiveScope
  | outsideOug158Art40Term
  | needsQualifyingBasisConfirmation
  | needsOug158Art40Confirmation
  | needsSicknessPayerScope
  | needsPeriodAverageGrossSalary
  | conflictingPeriodAverageGrossSalary
  | invalidTriggerMonth
  | invalidFutureReferencePeriod
  | invalidHistoricalRateOrPriorRate
  | invalidTranches
deriving DecidableEq, Repr

/-- Payer category for Art. 146(11) cumulative medical-leave allowances:
    - `ordinaryEmployerArt136c`: ordinary employer under Art. 136 lit. c) paying Art. 139(1) lit. o)
      medical leave, including leave reimbursed from FNUASS (outside the Art. 146(6) 5x ceiling; uncapped CAS);
    - `art136dToFInstitution`: Art. 136 lit. d)-f) institutional payer (ANOFM/AJOFM, CNAS/CAS, or
      sending unit under Art. 136 lit. f)) subject to the Art. 146(6) 5x cap. -/
inductive Art146RetroSicknessPayerScope where
  | ordinaryEmployerArt136c
  | art136dToFInstitution
deriving DecidableEq, Repr

/-- Whether the applied CAS rate of the tranche periods is the one rate the stored schedule of
    `Art. 138 lit. a)` holds, or relies on caller-supplied Art. 138(b)/(c) working-condition tiers
    (`(9^2)` verified only for allowed tiers and ordering). The sector reductions of Arts. 138^1,
    138^2 and 138^4 are repealed for income from January 2025 (`OUG 156/2024 Art. LXIV pct. 10-12`,
    `Art. LXV(3)`), so no covered month has a second rate. -/
inductive Art146RetroRateBasis where
  | verifiedSingleStatutoryRate
  | callerSuppliedWorkingConditionTiers
  | notApplicable
deriving DecidableEq, Repr

/-- One monthly historical tranche allocated to a prior reference period (`Art. 146(9)-(11)`):
    - `sourceId`: place-of-income identifier so `(10)/(11)` tranches sharing `(refYear, refMonth, sourceId)`
      are aggregated before applying `5 * periodAvgGrossSalaryBani`;
    - `priorRate`: required for `(9^2)` working-condition reclassifications so only the exact differential
      `(historicalRate - priorRate) * allocatedBaseBani` is charged to the employer;
    - `periodAvgGrossSalaryBani`: required for positive `(10)/(11)` tranches to enforce Art. 146(6) / 143(2). -/
structure Art146RetroactiveTranche where
  refYear : Nat
  refMonth : Nat
  sourceId : Nat
  allocatedBaseBani : Nat
  historicalRate : Rate
  priorRate : Option Rate
  periodAvgGrossSalaryBani : Option Nat
deriving DecidableEq

/-- Inputs for Art. 146(9), (9^1), (9^2), (10), (11) retroactive CAS settlement.
    - `qualifyingLegalBasisConfirmed`: confirms final/enforceable judgment (or first-instance judgment
      enforceable by law, plus employer-payment order for `(9^2)`), statutory act (`(9^1)`), or
      statutory benefit grant (`(10)/(11)`). -/
structure Art146RetroactiveFacts where
  kind : Art146RetroactiveKind
  triggerYear : Nat
  triggerMonth : Nat
  qualifyingLegalBasisConfirmed : Option Bool
  withinOug158Art40Term : Option Bool
  sicknessPayerScope : Option Art146RetroSicknessPayerScope
  tranches : List Art146RetroactiveTranche
deriving DecidableEq

/-- Structured result for Art. 146(9)-(11) retroactive monthly allocation, historical rates/differentials,
    per-period per-source `5 * G` capping for institutional `(10)/(11)`, incidence, rate basis, and 25th deadline. -/
structure Art146RetroactiveResult where
  status : Art146RetroactiveStatus
  incidence : Art146RetroactiveIncidence
  rateBasis : Art146RetroRateBasis
  withheldAtPayment : Option Bool
  employerBorneDifference : Option Bool
  deadlineTrigger : Art146DeadlineTrigger
  trancheCount : Nat
  totalAllocatedBaseBani : Option Nat
  totalCappedBaseBani : Option Nat
  totalCasDueExactBani : Option Rat
  totalCasDueRoundedBani : Option Bani
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art146RetroTrancheMissing (idx : Nat) : List Art146RetroactiveTranche → List FactKey
  | [] => []
  | t :: rest =>
      let here := if t.allocatedBaseBani > 0 && t.periodAvgGrossSalaryBani.isNone
        then [.inputFact "f_tranches_period_avg_gross_salary_lei" [idx]] else []
      here ++ art146RetroTrancheMissing (idx + 1) rest

private def art146RetroMissingFacts (f : Art146RetroactiveFacts)
    (st : Art146RetroactiveStatus) : List FactKey :=
  match st with
  | .needsPeriodAverageGrossSalary => art146RetroTrancheMissing 0 f.tranches
  | .needsQualifyingBasisConfirmation => [.inputFact "f_qualifying_legal_basis_confirmed" []]
  | .needsOug158Art40Confirmation => [.inputFact "f_within_oug158_art40_term" []]
  | .needsSicknessPayerScope => [.inputFact "f_sickness_payer_scope" []]
  | _ => []

/-- True iff `r` equals `numPct / 100` (exact rational check). -/
def rateIsPct (r : Rate) (numPct : Nat) : Bool :=
  r.num * 100 == numPct * r.den

/-- The first day of the reference month of a tranche. -/
def Art146RetroactiveTranche.referenceMonthDay (t : Art146RetroactiveTranche) : Day :=
  ymd t.refYear t.refMonth 1

/-- `Art. 146(9)-(11)` apply the rates in force in each reference month. They are read from the dated
    schedule of `Art. 138`. A tranche whose reference month starts before the first stored step has no
    stored rate: the answer is `beforeCoverage` with that step's first day. -/
def evalTrancheMonthsCovered (tranches : List Art146RetroactiveTranche) : Verdict Unit :=
  tranches.foldl (fun covered t =>
    Core.Verdict.bind covered fun _ =>
      Core.Verdict.map (fun _ => ())
        (RoFiscal.Parameters.Payroll.casEmployeeRate.eval t.referenceMonthDay)) (.value ())

/-- Validate `historicalRate` and `priorRate` against the stored rates of the reference month:
    - For `(9^2)`: requires `priorRate = some rPrev` within the tiers `{0%, arduous} -> {arduous, special}`
      of `Art. 138 lit. b), c)` (`rPrev < r`);
    - For `(9)`, `(9^1)`, `(10)` and `(11)`: requires the rate of `Art. 138 lit. a)`. -/
def validTrancheRates (kind : Art146RetroactiveKind) (t : Art146RetroactiveTranche) : Bool :=
  let r := t.historicalRate
  match kind with
  | .judicialWorkingConditionsReclassArt146_9_2 =>
      match t.priorRate,
            RoFiscal.Parameters.Payroll.casEmployerArduousConditionsRate.eval t.referenceMonthDay,
            RoFiscal.Parameters.Payroll.casEmployerSpecialConditionsRate.eval t.referenceMonthDay with
      | some rPrev, .value arduous, .value special =>
          (rPrev.toRat == 0 || rPrev.toRat == arduous.toRat) &&
          (r.toRat == arduous.toRat || r.toRat == special.toRat) &&
          rPrev.toRat < r.toRat
      | _, _, _ => false
  | _ =>
      match RoFiscal.Parameters.Payroll.casEmployeeRate.eval t.referenceMonthDay with
      | .value standard => r.toRat == standard.toRat
      | _ => false

/-- Whether the applied rate is the one stored rate of `Art. 138 lit. a)` (`verifiedSingleStatutoryRate`)
    or relies on caller-supplied working-condition tiers (`callerSuppliedWorkingConditionTiers` for `(9^2)`). -/
def classifyRetroRateBasis (kind : Art146RetroactiveKind) : Art146RetroRateBasis :=
  match kind with
  | .judicialWorkingConditionsReclassArt146_9_2 => .callerSuppliedWorkingConditionTiers
  | _ => .verifiedSingleStatutoryRate

/-- True iff any two tranches in the same `(refYear, refMonth)` carry different positive average gross
    salaries `G` (even across distinct `sourceId`s, preventing inconsistent or unresolved transition-month `G`). -/
def hasConflictingSameMonthG : List Art146RetroactiveTranche → Bool
  | [] => false
  | h :: t =>
      t.any (fun r =>
        r.refYear == h.refYear && r.refMonth == h.refMonth &&
        match h.periodAvgGrossSalaryBani, r.periodAvgGrossSalaryBani with
        | some g1, some g2 => g1 != g2
        | _, _ => false) ||
      hasConflictingSameMonthG t

/-- Merge two optional period average gross salaries `G` on the same `(refYear, refMonth, sourceId)`:
    an omitted `none` (on a zero-base row) merges neutrally with a supplied `some g` in either order,
    while two differing supplied values return `none` (conflict). -/
private def mergeOptionalG (g1 g2 : Option Nat) : Option (Option Nat) :=
  match g1, g2 with
  | none, g => some g
  | g, none => some g
  | some a, some b => if a == b then some (some a) else none

/-- Merge `(10)/(11)` tranches sharing `(refYear, refMonth, sourceId)` so each `(month, source)` receives
    the `5 * G` cap only once. Zero-base rows with omitted `G` merge neutrally with positive rows that
    supply `G`; duplicate rows carrying conflicting supplied `G` or `historicalRate` return `none`. -/
def mergeRetroBucket (acc : List Art146RetroactiveTranche) (row : Art146RetroactiveTranche) :
    Option (List Art146RetroactiveTranche) :=
  match acc with
  | [] => some [row]
  | h :: t =>
      if h.refYear == row.refYear && h.refMonth == row.refMonth && h.sourceId == row.sourceId then
        match mergeOptionalG h.periodAvgGrossSalaryBani row.periodAvgGrossSalaryBani with
        | none => none
        | some mergedG =>
            if h.historicalRate.toRat == row.historicalRate.toRat then
              some ({ h with
                allocatedBaseBani := h.allocatedBaseBani + row.allocatedBaseBani
                periodAvgGrossSalaryBani := mergedG } :: t)
            else none
      else
        match mergeRetroBucket t row with
        | none => none
        | some rest => some (h :: rest)

/-- Aggregate `(10)/(11)` tranches by `(refYear, refMonth, sourceId)`. -/
def aggregateRetroBuckets (xs : List Art146RetroactiveTranche) : Option (List Art146RetroactiveTranche) :=
  xs.foldlM mergeRetroBucket []

/-- Art. 146(9), (9^1), (9^2), (10), (11): Validate qualifying basis, reference periods (no future months),
    and historical/prior rates; compute `(revisedRate - priorRate)` differentials for `(9^2)`; aggregate
    and cap `(10)/(11)` benefits per `(refYear, refMonth, sourceId)` at `5 * G`; distinguish Art. 143(3)
    budget incidence from withholding; enforce Art. 40 OUG 158/2005 for `(11)`; and compute the 25th deadline.
    A reference month before the first stored CAS rate is answered with `beforeCoverage`. -/
def evalArt146RetroactiveCas (f : Art146RetroactiveFacts) : Verdict Art146RetroactiveResult :=
  let noRes (st : Art146RetroactiveStatus) : Verdict Art146RetroactiveResult := .value {
    status := st
    incidence := .unresolved
    rateBasis := .notApplicable
    withheldAtPayment := none
    employerBorneDifference := none
    deadlineTrigger := .unresolved
    trancheCount := f.tranches.length
    totalAllocatedBaseBani := none
    totalCappedBaseBani := none
    totalCasDueExactBani := none
    totalCasDueRoundedBani := none
    nominalDueDay := none
    adjustedDueDay := none
    missingFacts := art146RetroMissingFacts f st
  }
  match nominalDue25 f.triggerYear f.triggerMonth false with
  | none => noRes .invalidTriggerMonth
  | some (dueY, dueM, nomDay) =>
        match f.qualifyingLegalBasisConfirmed with
        | none => noRes .needsQualifyingBasisConfirmation
        | some false => noRes .outsideRetroactiveScope
        | some true =>
            let sicknessGate : Option Art146RetroactiveStatus :=
              if f.kind != .cumulativeSicknessArt146_11 then none
              else
                match f.withinOug158Art40Term with
                | none => some .needsOug158Art40Confirmation
                | some false => some .outsideOug158Art40Term
                | some true =>
                    match f.sicknessPayerScope with
                    | none => some .needsSicknessPayerScope
                    | some _ => none
            match sicknessGate with
            | some st => noRes st
            | none =>
                let isPriorOnly : Bool :=
                  f.kind == .statutorySalaryArrearsArt146_9_1 ||
                  f.kind == .judicialWorkingConditionsReclassArt146_9_2
                let triggerYm : Nat := f.triggerYear * 12 + f.triggerMonth
                let basicValid : Bool :=
                  !f.tranches.isEmpty &&
                  f.tranches.all (fun t => 1 ≤ t.refMonth && t.refMonth ≤ 12 && t.refYear ≥ 1990)
                if !basicValid then
                  noRes .invalidTranches
                else
                  let periodOk : Bool :=
                    f.tranches.all fun t =>
                      let refYm := t.refYear * 12 + t.refMonth
                      if isPriorOnly then refYm < triggerYm else refYm ≤ triggerYm
                  if !periodOk then
                    noRes .invalidFutureReferencePeriod
                  else
                    Core.Verdict.bind (evalTrancheMonthsCovered f.tranches) fun _ =>
                    if !f.tranches.all (validTrancheRates f.kind) then
                      noRes .invalidHistoricalRateOrPriorRate
                    else
                    let adj := adjustedDue25 dueY dueM
                    let calcStatus : Art146RetroactiveStatus :=
                      match adj with
                      | some _ => .calculated
                      | none => .calculatedNominalOnlyOutsideCalendarRange
                    let rBasis : Art146RetroRateBasis := classifyRetroRateBasis f.kind
                    match f.kind with
                    | .cumulativeSicknessArt146_11 =>
                        match f.sicknessPayerScope with
                        | some .ordinaryEmployerArt136c =>
                            -- Art. 136 lit. c) & Art. 139(1) lit. o): ordinary employer medical leave is OUTSIDE Art. 146(6) 5x cap!
                            let totalBase : Nat := f.tranches.foldl (fun acc t => acc + t.allocatedBaseBani) 0
                            let totalCasExact : Rat :=
                              f.tranches.foldl
                                (fun acc t => acc + t.historicalRate.exactBani (t.allocatedBaseBani : Bani)) 0
                            .value {
                              status := calcStatus
                              incidence := .withheldFromEmployeeOrRecipient
                              rateBasis := rBasis
                              withheldAtPayment := some true
                              employerBorneDifference := some false
                              deadlineTrigger := .paymentDate
                              trancheCount := f.tranches.length
                              totalAllocatedBaseBani := some totalBase
                              totalCappedBaseBani := some totalBase
                              totalCasDueExactBani := some totalCasExact
                              totalCasDueRoundedBani := some (roundHalfUpRat totalCasExact)
                              nominalDueDay := some nomDay
                              adjustedDueDay := adj
                              missingFacts := []
                            }
                        | some .art136dToFInstitution =>
                            if f.tranches.any (fun t => t.allocatedBaseBani > 0 && t.periodAvgGrossSalaryBani.isNone) then
                              noRes .needsPeriodAverageGrossSalary
                            else if f.tranches.any (fun t => t.periodAvgGrossSalaryBani == some 0) then
                              noRes .invalidTranches
                            else if hasConflictingSameMonthG f.tranches then
                              noRes .conflictingPeriodAverageGrossSalary
                            else
                              match aggregateRetroBuckets f.tranches with
                              | none => noRes .invalidTranches
                              | some buckets =>
                                  let totalRaw : Nat := buckets.foldl (fun acc t => acc + t.allocatedBaseBani) 0
                                  let cappedOf (t : Art146RetroactiveTranche) : Nat :=
                                    match t.periodAvgGrossSalaryBani with
                                    | some g => min t.allocatedBaseBani (art146CeilingMultiplier * g)
                                    | none => 0
                                  let totalCapped : Nat := buckets.foldl (fun acc t => acc + cappedOf t) 0
                                  let totalCasExact : Rat :=
                                    buckets.foldl
                                      (fun acc t => acc + t.historicalRate.exactBani ((cappedOf t : Nat) : Bani)) 0
                                  .value {
                                    status := calcStatus
                                    incidence := .withheldFromEmployeeOrRecipient
                                    rateBasis := rBasis
                                    withheldAtPayment := some true
                                    employerBorneDifference := some false
                                    deadlineTrigger := .paymentDate
                                    trancheCount := buckets.length
                                    totalAllocatedBaseBani := some totalRaw
                                    totalCappedBaseBani := some totalCapped
                                    totalCasDueExactBani := some totalCasExact
                                    totalCasDueRoundedBani := some (roundHalfUpRat totalCasExact)
                                    nominalDueDay := some nomDay
                                    adjustedDueDay := adj
                                    missingFacts := []
                                  }
                        | none => noRes .needsSicknessPayerScope
                    | .cumulativeUnemploymentArt146_10 =>
                        if f.tranches.any (fun t => t.allocatedBaseBani > 0 && t.periodAvgGrossSalaryBani.isNone) then
                          noRes .needsPeriodAverageGrossSalary
                        else if f.tranches.any (fun t => t.periodAvgGrossSalaryBani == some 0) then
                          noRes .invalidTranches
                        else if hasConflictingSameMonthG f.tranches then
                          noRes .conflictingPeriodAverageGrossSalary
                        else
                          match aggregateRetroBuckets f.tranches with
                          | none => noRes .invalidTranches
                          | some buckets =>
                              let totalRaw : Nat := buckets.foldl (fun acc t => acc + t.allocatedBaseBani) 0
                              let cappedOf (t : Art146RetroactiveTranche) : Nat :=
                                match t.periodAvgGrossSalaryBani with
                                | some g => min t.allocatedBaseBani (art146CeilingMultiplier * g)
                                | none => 0
                              let totalCapped : Nat := buckets.foldl (fun acc t => acc + cappedOf t) 0
                              let totalCasExact : Rat :=
                                buckets.foldl
                                  (fun acc t => acc + t.historicalRate.exactBani ((cappedOf t : Nat) : Bani)) 0
                              .value {
                                status := calcStatus
                                incidence := .unemploymentBudgetBorneArt143_3
                                rateBasis := rBasis
                                withheldAtPayment := some false
                                employerBorneDifference := some false
                                deadlineTrigger := .paymentDate
                                trancheCount := buckets.length
                                totalAllocatedBaseBani := some totalRaw
                                totalCappedBaseBani := some totalCapped
                                totalCasDueExactBani := some totalCasExact
                                totalCasDueRoundedBani := some (roundHalfUpRat totalCasExact)
                                nominalDueDay := some nomDay
                                adjustedDueDay := adj
                                missingFacts := []
                              }
                    | .judicialWorkingConditionsReclassArt146_9_2 =>
                        -- Compute exact employer differential: (revisedRate - priorRate) * allocatedBaseBani!
                        let totalBase : Nat := f.tranches.foldl (fun acc t => acc + t.allocatedBaseBani) 0
                        let diffOf (t : Art146RetroactiveTranche) : Rat :=
                          match t.priorRate with
                          | some rPrev => (t.historicalRate.toRat - rPrev.toRat) * (t.allocatedBaseBani : Rat)
                          | none => 0
                        let totalCasExact : Rat := f.tranches.foldl (fun acc t => acc + diffOf t) 0
                        .value {
                          status := calcStatus
                          incidence := .employerBorneDifference
                          rateBasis := rBasis
                          withheldAtPayment := some false
                          employerBorneDifference := some true
                          deadlineTrigger := .judgmentEnforceabilityDate
                          trancheCount := f.tranches.length
                          totalAllocatedBaseBani := some totalBase
                          totalCappedBaseBani := some totalBase
                          totalCasDueExactBani := some totalCasExact
                          totalCasDueRoundedBani := some (roundHalfUpRat totalCasExact)
                          nominalDueDay := some nomDay
                          adjustedDueDay := adj
                          missingFacts := []
                        }
                    | .judicialSalaryArrearsArt146_9 | .statutorySalaryArrearsArt146_9_1 =>
                        let totalBase : Nat := f.tranches.foldl (fun acc t => acc + t.allocatedBaseBani) 0
                        let totalCasExact : Rat :=
                          f.tranches.foldl
                            (fun acc t => acc + t.historicalRate.exactBani (t.allocatedBaseBani : Bani)) 0
                        .value {
                          status := calcStatus
                          incidence := .withheldFromEmployeeOrRecipient
                          rateBasis := rBasis
                          withheldAtPayment := some true
                          employerBorneDifference := some false
                          deadlineTrigger := .paymentDate
                          trancheCount := f.tranches.length
                          totalAllocatedBaseBani := some totalBase
                          totalCappedBaseBani := some totalBase
                          totalCasDueExactBani := some totalCasExact
                          totalCasDueRoundedBani := some (roundHalfUpRat totalCasExact)
                          nominalDueDay := some nomDay
                          adjustedDueDay := adj
                          missingFacts := []
                        }

/-!
## 7. Art. 146(12) — Foreign Management / Board Remuneration (Law 296/2020 effective 2021+, Art. 139^1 & Art. 122)
-/

/-- Outcome status for Art. 146(12) foreign board/management remuneration CAS. -/
inductive Art146ForeignMgmtStatus where
  | calculated
  | calculatedNominalOnlyOutsideCalendarRange
  | outsideArt146_12Scope
  | exemptUnderSocialSecurityCoordination
  | needsSocialSecurityCoordination
  | needsAnnualGrossAmount
deriving DecidableEq, Repr

/-- Inputs for Art. 146(12) annual CAS on foreign board/management remuneration under Art. 139^1. -/
structure Art146ForeignMgmtFacts where
  roleQualifies : Bool
  activityPerformedAbroad : Bool
  payerNonResidentNoRoPermanentEstablishment : Bool
  roSocialSecurityApplicable : Option Bool
  annualGrossRemunerationBani : Option Nat
  incomeYear : Nat
deriving DecidableEq, Repr

/-- Result for Art. 146(12): 25% CAS on the Art. 139^1 annual gross base payable by the Art. 122 D212 deadline.
    Uses `casRatePct : Option Nat` so unknown coordination never shows `0%`, while confirmed Romanian
    applicability preserves `casRatePct = some 25` even before annual gross is provided. -/
structure Art146ForeignMgmtResult where
  status : Art146ForeignMgmtStatus
  casRatePct : Option Nat
  annualCasBaseBani : Option Nat
  annualCasDueExactBani : Option Rat
  annualCasDueRoundedBani : Option Bani
  nominalPaymentDueDay : Option Day
  adjustedPaymentDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art146ForeignMgmtMissingFacts (f : Art146ForeignMgmtFacts)
    (st : Art146ForeignMgmtStatus) : List FactKey :=
  match st with
  | .needsSocialSecurityCoordination | .needsAnnualGrossAmount =>
      let m0 := if f.roSocialSecurityApplicable.isNone
        then [.inputFact "f_ro_social_security_applicable" []] else []
      let m1 := if f.annualGrossRemunerationBani.isNone
        then [.inputFact "f_annual_gross_remuneration_lei" []] else []
      m0 ++ m1
  | _ => []

/-- Art. 146(12):
    Avoids false `0%` on unresolved inputs, preserves known 25% rate once Romanian social security
    applicability is confirmed, and flags nominal-only due dates outside the D212 working-day calendar.
    An income year whose 1 January lies before the first stored CAS rate is answered with `beforeCoverage`. -/
def evalArt146ForeignManagementCas (f : Art146ForeignMgmtFacts) : Verdict Art146ForeignMgmtResult :=
  let noCalc (st : Art146ForeignMgmtStatus) (rateOpt : Option Nat := none) : Art146ForeignMgmtResult := {
    status := st
    casRatePct := rateOpt
    annualCasBaseBani := none
    annualCasDueExactBani := none
    annualCasDueRoundedBani := none
    nominalPaymentDueDay := none
    adjustedPaymentDueDay := none
    missingFacts := art146ForeignMgmtMissingFacts f st
  }
  if !(f.roleQualifies && f.activityPerformedAbroad && f.payerNonResidentNoRoPermanentEstablishment) then
    .value (noCalc .outsideArt146_12Scope none)
  else
    Core.Verdict.bind (evalArt146CasRate f.incomeYear 1) fun casRate =>
    .value <|
    match f.roSocialSecurityApplicable with
    | none => noCalc .needsSocialSecurityCoordination none
    | some false => {
        status := .exemptUnderSocialSecurityCoordination
        casRatePct := none
        annualCasBaseBani := some 0
        annualCasDueExactBani := some 0
        annualCasDueRoundedBani := some 0
        nominalPaymentDueDay := none
        adjustedPaymentDueDay := none
        missingFacts := []
      }
    | some true =>
        match f.annualGrossRemunerationBani with
        | none => noCalc .needsAnnualGrossAmount (some 25)
        | some gross =>
            let casExact : Rat := casRate.exactBani (gross : Bani)
            let nomDue : Day := ymd ((f.incomeYear + 1 : Nat) : Int) 5 25
            let adjDue : Option Day :=
              match RoFiscal.Procedure.CpfBridge.d212AnnualDueDateVerdict (f.incomeYear : Int) with
              | .value d => some d
              | _ => none
            let st : Art146ForeignMgmtStatus :=
              match adjDue with
              | some _ => .calculated
              | none => .calculatedNominalOnlyOutsideCalendarRange
            {
              status := st
              casRatePct := some 25
              annualCasBaseBani := some gross
              annualCasDueExactBani := some casExact
              annualCasDueRoundedBani := some (roundHalfUpRat casExact)
              nominalPaymentDueDay := some nomDue
              adjustedPaymentDueDay := adjDue
              missingFacts := []
            }

/-!
## 8. Universal Invariants, Boundary Theorems, and Kernel-Checked Review Regressions
-/

/-- Finding 1 universal invariant: splitting one income source `(sid, a + b)` into two rows
    `[(sid, a), (sid, b)]` produces the EXACT same Art. 146(6) result (never double-counting `5 * G`). -/
theorem art146_6_split_same_source_equals_merged (cat : Art146InstitutionalCategory)
    (avgOpt : Option Nat) (sid a b : Nat) :
    evalArt146InstitutionalSourcesCap ⟨cat, avgOpt, [⟨sid, a⟩, ⟨sid, b⟩]⟩ =
    evalArt146InstitutionalSourcesCap ⟨cat, avgOpt, [⟨sid, a + b⟩]⟩ := by
  simp [evalArt146InstitutionalSourcesCap, aggregateSourcesById, mergeSourceRow]

/-- Finding 5 universal invariant: a non-EU/non-treaty foreign employer can NEVER elect to assume third-party CAS duties. -/
theorem art146_2_2_rejects_ineligible_employer_election (f : Art146DutyFacts)
    (hm : 1 ≤ f.incomeMonth ∧ f.incomeMonth ≤ 12)
    (ha : f.arrangement = .thirdPartyDirectByNonResidentPayer)
    (hi : f.thirdPartyItem = .thirdPartyBenefit ∨ f.thirdPartyItem = .thirdPartyEmploymentIncome)
    (hrel : f.thirdPartyRelationship = .employmentContract)
    (hr : f.employerResidency = .foreignNonEuNonTreatyEmployer)
    (hnex : f.romanianSalaryNexusAndCasDue = some true)
    (hcad : f.cadence = .monthly)
    (he : f.employerElectsThirdPartyCas = some true)
    (rate : Rate) (hcov : evalArt146CasRate f.incomeYear f.incomeMonth = .value rate) :
    ∃ r, evalArt146CasDutyAndDeadline f = .value r ∧
      r.status = .invalidElectionByIneligibleEmployer ∧
      r.liableParty = .unresolved := by
  have hm1 : ¬ (f.incomeMonth < 1) := by omega
  have hm2 : ¬ (f.incomeMonth > 12) := by omega
  rcases hi with h | h <;>
    simp [evalArt146CasDutyAndDeadline, Art146ArrangementKind.isThirdParty,
          nominalDue25, hm1, hm2, ha, h, hrel, hr, hnex, hcad, he, hcov, Core.Verdict.bind]

/-- Finding 6 universal invariant: an Art. 141 CAS-exempt CIM contract ALWAYS owes zero employer top-up. -/
theorem art146_floor_art141_exempt_zero_topup (f : Art146FloorFacts) (params : Nat × Nat)
    (hcim : f.isEmploymentContract = true)
    (hex : f.exemptFromCasArt141 = true)
    (hmonth : 1 ≤ f.incomeMonth ∧ f.incomeMonth ≤ 12)
    (hper : evalStatutoryFloorParams f.incomeYear f.incomeMonth = .value params)
    (hdays : f.totalWorkingDays > 0 ∧ f.activeWorkingDays ≤ f.totalWorkingDays) :
    ∃ r, evalArt146FloorAndExemptions f = .value r ∧
      r.status = .exemptFromCasUnderArt141 ∧
      r.employerCasTopUpExactBani = some 0 ∧
      r.employerCasTopUpD112RoundedBani = some 0 := by
  have hm1 : ¬ (f.incomeMonth < 1) := by omega
  have hm2 : ¬ (f.incomeMonth > 12) := by omega
  have h1 : f.totalWorkingDays ≠ 0 := by omega
  have h2 : ¬ (f.activeWorkingDays > f.totalWorkingDays) := by omega
  simp [evalArt146FloorAndExemptions, hcim, hex, hm1, hm2, hper, h1, h2, Core.Verdict.bind]

/-- The month before and the first month of the stored minimum wage and CAS rate.
    - The floor of December 2024 is before coverage. January 2025 gives the floor base of `3,750 lei`
      and a top-up of `437.50 lei` on a `2,000 lei` base.
    - Arrears paid in August 2026 for December 2024 are before coverage, whatever rate is stated.
      For January 2025 the stored `25%` gives `1,250 lei` on `5,000 lei`, and the `20.25%` of the sector
      reduction repealed from January 2025 (`OUG 156/2024 Art. LXIV pct. 10-12`, `Art. LXV(3)`) is refused.
    - A working-conditions difference for January 2021 is before coverage too.
    - The payment duty for December 2024 is before coverage. For January 2025 the employer pays by
      25 February 2025.
    - Foreign management pay of the income year 2024 is before coverage. For 2025 it owes `25%` of
      `12,000 lei`. -/
theorem art146_first_covered_month :
    let r25 : Rate := { num := 25, den := 100, den_pos := by omega }
    let r2025 : Rate := { num := 81, den := 400, den_pos := by omega }
    let r4 : Rate := { num := 4, den := 100, den_pos := by omega }
    let r8 : Rate := { num := 8, den := 100, den_pos := by omega }
    let floor (year month : Nat) := evalArt146FloorAndExemptions
      ⟨true, false, year, month, 21, 21, 200000, .noneClaimed, .aboveLimit, none, none, none, none⟩
    let arrears (year month : Nat) (rate : Rate) := evalArt146RetroactiveCas
      ⟨.judicialSalaryArrearsArt146_9, 2026, 8, some true, none, none, [⟨year, month, 1, 500000, rate, none, none⟩]⟩
    let duty (year month : Nat) := evalArt146CasDutyAndDeadline
      ⟨.domesticOrAssimilatedEmployer, .notThirdParty, .notApplicableDirectPay, .romanianResidentEmployer,
       some true, none, .monthly, none, none, year, month⟩
    let management (year : Nat) := evalArt146ForeignManagementCas ⟨true, true, true, some true, some 1200000, year⟩
    duty 2024 12 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (duty 2025 1).map (fun r => (r.status, r.nominalDueDay)) = .value (.determined, some (ymd 2025 2 25)) ∧
    management 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (management 2025).map (·.annualCasDueExactBani) = .value (some (300000 : Rat)) ∧
    floor 2024 12 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (floor 2025 1).map (fun r => (r.status, r.proratedFloorBaseBani, r.employerCasTopUpExactBani)) =
      .value (.floorApplied, some 375000, some 43750) ∧
    arrears 2024 12 r25 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    arrears 2024 12 r2025 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (arrears 2025 1 r25).map (fun r => (r.status, r.rateBasis, r.totalCasDueExactBani)) =
      .value (.calculated, .verifiedSingleStatutoryRate, some 125000) ∧
    (arrears 2025 1 r2025).map (·.status) = .value .invalidHistoricalRateOrPriorRate ∧
    evalArt146RetroactiveCas ⟨.judicialWorkingConditionsReclassArt146_9_2, 2026, 10, some true, none, none,
      [⟨2021, 1, 1, 1000000, r8, some r4, none⟩]⟩ = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The floor of a contract with a base of `2,000 lei` around each start date of `OUG 54/2026 Art. 60`: the
    reduction of `Art. 60(5)` is `200 lei` to June 2027 and `100 lei` to December 2027, and from January 2028
    the floor is the full minimum wage of `4,325 lei`. A sum of bases of `4,125 lei` over several contracts
    (`Art. 146(5^7) lit. e)`) reaches the floor of June 2027 and not that of July 2027. -/
theorem art146_floor_follows_exempt_amount :
    let floor (year month : Nat) :=
      (evalArt146FloorAndExemptions
        ⟨true, false, year, month, 21, 21, 200000, .noneClaimed, .aboveLimit, none, none, none, none⟩).map
        (fun r => (r.status, r.statutoryFloorReductionBani, r.proratedFloorBaseBani, r.employerCasTopUpExactBani))
    let severalContracts (year month : Nat) :=
      (evalArt146FloorAndExemptions
        ⟨true, false, year, month, 21, 21, 200000, .multipleEmploymentContractsLitE, .aboveLimit, none, some 412500,
          some true, none⟩).map (·.status)
    floor 2026 12 = .value (.floorApplied, some 20000, some 412500, some 53125) ∧
    floor 2027 1 = floor 2026 12 ∧
    floor 2027 6 = floor 2026 12 ∧
    floor 2027 7 = .value (.floorApplied, some 10000, some 422500, some 55625) ∧
    floor 2027 12 = floor 2027 7 ∧
    floor 2028 1 = .value (.floorApplied, some 0, some 432500, some 58125) ∧
    severalContracts 2027 6 = .value .exemptFromFloor ∧
    severalContracts 2027 7 = .value .floorApplied := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- Two contracts with a base of `1,200 lei` each in February 2027, both active on 10 of 20 working days
    (`OMF 1855/2022 Art. 1(3)` and `Art. 5` example 3): the sum of `2,400 lei` is compared with
    `4,125 * 10 / 20 = 2,062.50 lei` and reaches it. The number of days decides: the same sum misses the `4,125 lei` of
    a whole month, and is asked for the days when they are not given. Contracts active all month keep the whole
    amount, and fewer days than those of the contract itself are refused. An employee who did not file the
    declaration of `Art. 2(1)` leaves each employer with the floor (`Art. 2(5)`), whatever the sum. -/
theorem art146_summed_base_follows_active_days :
    let contract (active : Nat) (summed : Nat) (activeDays : Option Nat) (filed : Option Bool := some true) :=
      (evalArt146FloorAndExemptions
        ⟨true, false, 2027, 2, 20, active, 120000, .multipleEmploymentContractsLitE, .aboveLimit, none, some summed,
          filed, activeDays⟩).map
        (fun r => (r.status, r.employerCasTopUpD112RoundedBani, r.missingFacts))
    contract 10 240000 (some 10) = .value (.exemptFromFloor, some 0, []) ∧
    contract 10 206250 (some 10) = .value (.exemptFromFloor, some 0, []) ∧
    contract 10 206249 (some 10) = .value (.floorApplied, some 21600, []) ∧
    contract 10 240000 (some 20) = .value (.floorApplied, some 21600, []) ∧
    contract 10 240000 none = .value (.needsContractsActiveWorkingDays, none,
      [.inputFact "f_employment_contracts_active_working_days" []]) ∧
    contract 10 206249 none = .value (.floorApplied, some 21600, []) ∧
    contract 10 412500 none = .value (.exemptFromFloor, some 0, []) ∧
    contract 20 412499 none = .value (.floorApplied, some 73100, []) ∧
    contract 10 240000 (some 9) = .value (.invalidFloorInputs, none, []) ∧
    contract 10 240000 (some 10) (some false) = .value (.floorApplied, some 21600, []) ∧
    contract 10 240000 (some 10) none = .value (.needsMinisterialOrderProcedure, none,
      [.inputFact "f_supporting_docs_provided" []]) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- Kernel-verified regression suite covering EVERY counterexample cited in `art_146_fbe790e1.md`:
    - F1: `G = 9,192`, rows `(7, 30,000) + (7, 20,000)` == `(7, 50,000)` -> `11,490` (1 capped source), vs `(7, 30,000) + (8, 20,000)` -> `12,500`;
    - F2: future ref `2027-01` vs trigger `2026-08` rejected; `120%` rate on `2026-01` rejected;
    - F3: `(9^2)` May 2025 base `10,000`, `4% -> 8%`, enforceable Oct 2026 -> due `2026-11-25`, employer difference **`400`** (not `800`);
    - F4: `(10)` Feb (`G=8,620`) + Jun (`G=9,192`) 2026 `44,000` each paid Aug 2026 -> capped `43,100 + 44,000`, CAS **`21,775`** (not `22,000`), budget-borne (`withheldAtPayment = some false`);
    - F5: `art136dUnemployedSicknessWithheld` & `art136eCnasSicknessWithheld` withhold at source (`some true`); contradictory inputs rejected; Dec 2032 returns `determinedNominalOnlyOutsideCalendarRange`;
    - F6: Art. 141-exempt CIM zero base -> `0` top-up; July 2026 `2,000` -> `531.25`; July 2026 `1,999` -> exact `531.50`, D112 rounded **`531`** matching `Payslip`; birthday month at `5,000` -> `aboveFloorNoTopUpDue` with known CAS `1,250` and `0` top-up; birthday month at `2,000` -> `birthdayMonthAgeLimitOpen` preserving known CAS `500`;
    - F7: a 2016 director is before coverage; confirmed RO applicability + missing gross preserves `casRatePct = some 25`. -/
theorem art146_review_counterexample_checks :
    -- F1: split same sourceId=7 vs distinct 7 & 8 at G=9,192
    let f1Split := evalArt146InstitutionalSourcesCap ⟨.anofmUnemploymentLitD, some 919200, [⟨7, 3000000⟩, ⟨7, 2000000⟩]⟩
    let f1Merged := evalArt146InstitutionalSourcesCap ⟨.anofmUnemploymentLitD, some 919200, [⟨7, 5000000⟩]⟩
    let f1Distinct := evalArt146InstitutionalSourcesCap ⟨.anofmUnemploymentLitD, some 919200, [⟨7, 3000000⟩, ⟨8, 2000000⟩]⟩
    -- F2: future ref 2027-01 vs trigger 2026-08; impossible 120% rate
    let r25 : Rate := { num := 25, den := 100, den_pos := by omega }
    let r120 : Rate := { num := 120, den := 100, den_pos := by omega }
    let r4 : Rate := { num := 4, den := 100, den_pos := by omega }
    let r8 : Rate := { num := 8, den := 100, den_pos := by omega }
    let f2Future := evalArt146RetroactiveCas ⟨.judicialSalaryArrearsArt146_9, 2026, 8, some true, none, none, [⟨2027, 1, 1, 1000000, r25, none, none⟩]⟩
    let f2Rate120 := evalArt146RetroactiveCas ⟨.statutorySalaryArrearsArt146_9_1, 2026, 8, some true, none, none, [⟨2026, 1, 1, 500000, r120, none, none⟩]⟩
    -- F3: (9^2) 4% -> 8% on 10,000 May 2025, enforceable Oct 2026 -> 400 lei, due 25 Nov 2026
    let f3Diff := evalArt146RetroactiveCas ⟨.judicialWorkingConditionsReclassArt146_9_2, 2026, 10, some true, none, none, [⟨2025, 5, 1, 1000000, r8, some r4, none⟩]⟩
    -- F4: (10) Feb (G=8,620) & Jun (G=9,192) 2026 at 44,000 each -> 21,775 lei, budget-borne
    let f4Cap := evalArt146RetroactiveCas ⟨.cumulativeUnemploymentArt146_10, 2026, 8, some true, none, none, [
      ⟨2026, 2, 1, 4400000, r25, none, some 862000⟩,
      ⟨2026, 6, 1, 4400000, r25, none, some 919200⟩
    ]⟩
    -- F5: institutional sickness withholds; incompatible inputs rejected; Dec 2032 nominal-only
    let f5SickD := evalArt146CasDutyAndDeadline ⟨.art136dUnemployedSicknessWithheld, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitution, some true, none, .monthly, none, none, 2026, 6⟩
    let f5SickE := evalArt146CasDutyAndDeadline ⟨.art136eCnasSicknessWithheld, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitution, some true, none, .monthly, none, none, 2026, 6⟩
    let f5BadCombo := evalArt146CasDutyAndDeadline ⟨.thirdPartyDirectByNonResidentPayer, .notThirdParty, .notApplicableDirectPay, .romanianResidentEmployer, some true, none, .monthly, none, some true, 2026, 6⟩
    let f5Dec2032 := evalArt146CasDutyAndDeadline ⟨.domesticOrAssimilatedEmployer, .notThirdParty, .notApplicableDirectPay, .romanianResidentEmployer, some true, none, .monthly, none, none, 2032, 12⟩
    -- F6: Art. 141 exempt; July 2026 2,000 -> 531.25; July 2026 1,999 -> exact 531.50, D112 531; birthday at 5,000 vs 2,000
    let f6Art141 := evalArt146FloorAndExemptions ⟨true, true, 2026, 7, 23, 23, 0, .noneClaimed, .aboveLimit, none, none, none, none⟩
    let f6Jul2k := evalArt146FloorAndExemptions ⟨true, false, 2026, 7, 23, 23, 200000, .noneClaimed, .aboveLimit, none, none, none, none⟩
    let f6Jul1999 := evalArt146FloorAndExemptions ⟨true, false, 2026, 7, 23, 23, 199900, .noneClaimed, .aboveLimit, none, none, none, none⟩
    let f6Bday5k := evalArt146FloorAndExemptions ⟨true, false, 2026, 7, 23, 23, 500000, .studentLitA, .reachesLimitInMonth, none, none, some true, none⟩
    let f6Bday2k := evalArt146FloorAndExemptions ⟨true, false, 2026, 7, 23, 23, 200000, .studentLitA, .reachesLimitInMonth, none, none, some true, none⟩
    -- F7: a 2016 director is before coverage; confirmed RO + missing gross preserves 25%
    let f7Pre2021 := evalArt146ForeignManagementCas ⟨true, true, true, some true, some 1200000, 2016⟩
    let f7MissGross := evalArt146ForeignManagementCas ⟨true, true, true, some true, none, 2026⟩
    f1Split = f1Merged ∧
    f1Split.sourcesCount = 1 ∧
    f1Split.sourcesCappedCount = 1 ∧
    f1Split.totalCasDueExactBani = some (1149000 : Rat) ∧
    f1Distinct.sourcesCount = 2 ∧
    f1Distinct.totalCasDueExactBani = some (1250000 : Rat) ∧
    f2Future.map (·.status) = .value (.invalidFutureReferencePeriod) ∧
    f2Rate120.map (·.status) = .value (.invalidHistoricalRateOrPriorRate) ∧
    f3Diff.map (·.status) = .value (.calculated) ∧
    f3Diff.map (·.rateBasis) = .value (.callerSuppliedWorkingConditionTiers) ∧
    f3Diff.map (·.totalCasDueExactBani) = .value (some (40000 : Rat)) ∧
    f3Diff.map (·.nominalDueDay) = .value (some (ymd 2026 11 25)) ∧
    f3Diff.map (·.withheldAtPayment) = .value (some false) ∧
    f3Diff.map (·.employerBorneDifference) = .value (some true) ∧
    f4Cap.map (·.status) = .value (.calculated) ∧
    f4Cap.map (·.totalCappedBaseBani) = .value (some 8710000) ∧
    f4Cap.map (·.totalCasDueExactBani) = .value (some (2177500 : Rat)) ∧
    f4Cap.map (·.withheldAtPayment) = .value (some false) ∧
    f4Cap.map (·.incidence) = .value (.unemploymentBudgetBorneArt143_3) ∧
    f5SickD.map (·.withholdsAtSource) = .value (some true) ∧
    f5SickE.map (·.withholdsAtSource) = .value (some true) ∧
    f5BadCombo.map (·.status) = .value (.incompatibleArrangementInputs) ∧
    f5Dec2032.map (·.status) = .value (.determinedNominalOnlyOutsideCalendarRange) ∧
    f6Art141.map (·.status) = .value (.exemptFromCasUnderArt141) ∧
    f6Art141.map (·.employerCasTopUpExactBani) = .value (some 0) ∧
    f6Jul2k.map (·.employerCasTopUpExactBani) = .value (some (53125 : Rat)) ∧
    f6Jul1999.map (·.employerCasTopUpExactBani) = .value (some (53150 : Rat)) ∧
    f6Jul1999.map (·.employerCasTopUpD112RoundedBani) = .value (some 53100) ∧
    f6Bday5k.map (·.status) = .value (.aboveFloorNoTopUpDue) ∧
    f6Bday5k.map (·.actualEmployeeCasExactBani) = .value (some (125000 : Rat)) ∧
    f6Bday5k.map (·.employerCasTopUpExactBani) = .value (some 0) ∧
    f6Bday2k.map (·.status) = .value (.birthdayMonthAgeLimitOpen) ∧
    f6Bday2k.map (·.actualEmployeeCasExactBani) = .value (some (50000 : Rat)) ∧
    f6Bday2k.map (·.employerCasTopUpExactBani) = .value (none) ∧
    f7Pre2021 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    f7MissGross.map (·.status) = .value (.needsAnnualGrossAmount) ∧
    f7MissGross.map (·.casRatePct) = .value (some 25) := by
  decide +kernel

/-- Kernel-verified regression suite covering EVERY counterexample cited in `art_146_0772c69d.md`:
    1. Ordinary employer sickness (`136(c)`) May 1,000 + June 47,000 -> `12,000` on `48,000` vs institution `11,740` on `46,960`;
    2. Conflicting same-month `G` across two June 2026 sources rejected (`conflictingPeriodAverageGrossSalary`) vs consistent `G = 9,192` -> `22,000`;
    3. Reference months before the first stored CAS rate are before coverage: `(9^2)` for May 2018 and May 2019,
       April 2019 at the construction rate of `21.25%`, and January 2017;
    4. Direct resident third-party payment with coordinated foreign employer lacking RO presence & no agreement -> `unresolvedDirectThirdPartyNoAgreement`;
    5. Confirmed foreign-only coverage under Art. 146(12) -> `casRatePct = none` (no `0%` label) while preserving `annualCasDueExactBani = some 0`. -/
theorem art146_rereview_counterexample_checks :
    let r25 : Rate := { num := 25, den := 100, den_pos := by omega }
    let r2125 : Rate := { num := 85, den := 400, den_pos := by omega }
    let r50 : Rate := { num := 50, den := 100, den_pos := by omega }
    let r4 : Rate := { num := 4, den := 100, den_pos := by omega }
    let r8 : Rate := { num := 8, den := 100, den_pos := by omega }
    let f2Constr2019 := evalArt146RetroactiveCas ⟨.judicialSalaryArrearsArt146_9, 2026, 8, some true, none, none, [⟨2019, 4, 1, 500000, r2125, none, none⟩]⟩
    let f2Pre2018 := evalArt146RetroactiveCas ⟨.judicialSalaryArrearsArt146_9, 2026, 8, some true, none, none, [⟨2017, 1, 1, 500000, r50, none, none⟩]⟩
    let f3PreLaw := evalArt146RetroactiveCas ⟨.judicialWorkingConditionsReclassArt146_9_2, 2019, 10, some true, none, none, [⟨2018, 5, 1, 1000000, r8, some r4, none⟩]⟩
    let f3Dec2020 := evalArt146RetroactiveCas ⟨.judicialWorkingConditionsReclassArt146_9_2, 2020, 12, some true, none, none, [⟨2019, 5, 1, 1000000, r8, some r4, none⟩]⟩
    let f4ConflictG := evalArt146RetroactiveCas ⟨.cumulativeUnemploymentArt146_10, 2026, 8, some true, none, none, [
      ⟨2026, 6, 1, 4400000, r25, none, some 862000⟩,
      ⟨2026, 6, 2, 4400000, r25, none, some 919200⟩
    ]⟩
    let f4ConsistentG := evalArt146RetroactiveCas ⟨.cumulativeUnemploymentArt146_10, 2026, 8, some true, none, none, [
      ⟨2026, 6, 1, 4400000, r25, none, some 919200⟩,
      ⟨2026, 6, 2, 4400000, r25, none, some 919200⟩
    ]⟩
    let f4SickEmp := evalArt146RetroactiveCas ⟨.cumulativeSicknessArt146_11, 2026, 8, some true, some true, some .ordinaryEmployerArt136c, [
      ⟨2026, 5, 7, 100000, r25, none, none⟩,
      ⟨2026, 6, 7, 4700000, r25, none, none⟩
    ]⟩
    let f4SickInst := evalArt146RetroactiveCas ⟨.cumulativeSicknessArt146_11, 2026, 8, some true, some true, some .art136dToFInstitution, [
      ⟨2026, 5, 7, 100000, r25, none, some 919200⟩,
      ⟨2026, 6, 7, 4700000, r25, none, some 919200⟩
    ]⟩
    let f4SickNoScope := evalArt146RetroactiveCas ⟨.cumulativeSicknessArt146_11, 2026, 8, some true, some true, none, [
      ⟨2026, 5, 7, 100000, r25, none, some 919200⟩
    ]⟩
    let f5DirectNoAgr := evalArt146CasDutyAndDeadline ⟨.thirdPartyDirectByRoPayer, .thirdPartyBenefit, .employmentContract, .foreignEuOrTreatyEmployer, some true, some false, .monthly, some false, none, 2026, 6⟩
    let f7Exempt := evalArt146ForeignManagementCas ⟨true, true, true, some false, some 1200000, 2026⟩
    f2Constr2019 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    f2Pre2018 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    f3PreLaw = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    f3Dec2020 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    f4ConflictG.map (·.status) = .value (.conflictingPeriodAverageGrossSalary) ∧
    f4ConsistentG.map (·.status) = .value (.calculated) ∧
    f4ConsistentG.map (·.totalCasDueExactBani) = .value (some (2200000 : Rat)) ∧
    f4SickEmp.map (·.status) = .value (.calculated) ∧
    f4SickEmp.map (·.totalCappedBaseBani) = .value (some 4800000) ∧
    f4SickEmp.map (·.totalCasDueExactBani) = .value (some (1200000 : Rat)) ∧
    f4SickInst.map (·.status) = .value (.calculated) ∧
    f4SickInst.map (·.totalCappedBaseBani) = .value (some 4696000) ∧
    f4SickInst.map (·.totalCasDueExactBani) = .value (some (1174000 : Rat)) ∧
    f4SickNoScope.map (·.status) = .value (.needsSicknessPayerScope) ∧
    f5DirectNoAgr.map (·.status) = .value (.unresolvedDirectThirdPartyNoAgreement) ∧
    f5DirectNoAgr.map (·.liableParty) = .value (.unresolved) ∧
    f7Exempt.map (·.status) = .value (.exemptUnderSocialSecurityCoordination) ∧
    f7Exempt.map (·.casRatePct) = .value (none) ∧
    f7Exempt.map (·.annualCasDueExactBani) = .value (some 0) := by
  decide +kernel

/-- Kernel-verified regression suite covering EVERY counterexample cited in `art_146_7e8a3e19.md`:
    1. F3 (rate basis): `(9^2)` 0%->4% and 0%->8% both report `callerSuppliedWorkingConditionTiers` (never unique rate);
    2. F4 (zero-row G merge): zero-base row with omitted `G` on `(May 2026, source 7)` merges neutrally in BOTH
       orders with a positive row supplying `G = 9,192` -> `250` on both `(10)` and institutional `(11)`. -/
theorem art146_approval_pass_checks :
    let r25 : Rate := { num := 25, den := 100, den_pos := by omega }
    let r0 : Rate := { num := 0, den := 100, den_pos := by omega }
    let r4 : Rate := { num := 4, den := 100, den_pos := by omega }
    let r8 : Rate := { num := 8, den := 100, den_pos := by omega }
    -- F3: rateBasis honesty on 0%->4% and 0%->8%
    let f3Tier4 := evalArt146RetroactiveCas ⟨.judicialWorkingConditionsReclassArt146_9_2, 2026, 10, some true, none, none, [⟨2025, 5, 1, 1000000, r4, some r0, none⟩]⟩
    let f3Tier8 := evalArt146RetroactiveCas ⟨.judicialWorkingConditionsReclassArt146_9_2, 2026, 10, some true, none, none, [⟨2025, 5, 1, 1000000, r8, some r0, none⟩]⟩
    -- F4: zero-base row with omitted G merges neutrally in BOTH orders on (10) and institutional (11)
    let f4ZeroAfter10 := evalArt146RetroactiveCas ⟨.cumulativeUnemploymentArt146_10, 2026, 8, some true, none, none, [
      ⟨2026, 5, 7, 100000, r25, none, some 919200⟩,
      ⟨2026, 5, 7, 0, r25, none, none⟩
    ]⟩
    let f4ZeroBefore10 := evalArt146RetroactiveCas ⟨.cumulativeUnemploymentArt146_10, 2026, 8, some true, none, none, [
      ⟨2026, 5, 7, 0, r25, none, none⟩,
      ⟨2026, 5, 7, 100000, r25, none, some 919200⟩
    ]⟩
    let f4ZeroBefore11 := evalArt146RetroactiveCas ⟨.cumulativeSicknessArt146_11, 2026, 8, some true, some true, some .art136dToFInstitution, [
      ⟨2026, 5, 7, 0, r25, none, none⟩,
      ⟨2026, 5, 7, 100000, r25, none, some 919200⟩
    ]⟩
    f3Tier4.map (·.rateBasis) = .value (.callerSuppliedWorkingConditionTiers) ∧
    f3Tier4.map (·.totalCasDueExactBani) = .value (some (40000 : Rat)) ∧
    f3Tier8.map (·.rateBasis) = .value (.callerSuppliedWorkingConditionTiers) ∧
    f3Tier8.map (·.totalCasDueExactBani) = .value (some (80000 : Rat)) ∧
    f4ZeroAfter10.map (·.status) = .value (.calculated) ∧
    f4ZeroAfter10.map (·.totalCasDueExactBani) = .value (some (25000 : Rat)) ∧
    f4ZeroBefore10 = f4ZeroAfter10 ∧
    f4ZeroBefore11.map (·.status) = .value (.calculated) ∧
    f4ZeroBefore11.map (·.totalCasDueExactBani) = .value (some (25000 : Rat)) := by
  decide +kernel

theorem art146_missing_facts_examples :
    let r25 : Rate := { num := 25, den := 100, den_pos := by omega }
    (evalArt146InstitutionalSourcesCap ⟨.anofmUnemploymentLitD, none, [⟨1, 500000⟩]⟩).missingFacts =
      [.inputFact "f_avg_gross_salary_lei" []] ∧
    (evalArt146FloorAndExemptions ⟨true, false, 2026, 5, 20, 20, 100000, .publicOldAgePensionerLitD, .aboveLimit, none, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_special_or_non_integrated_pension" [], .inputFact "f_supporting_docs_provided" []] ∧
    (evalArt146RetroactiveCas ⟨.cumulativeUnemploymentArt146_10, 2026, 8, some true, none, none, [
      ⟨2026, 5, 1, 0, r25, none, none⟩,
      ⟨2026, 5, 2, 100000, r25, none, none⟩
    ]⟩).map (·.missingFacts) = .value [.inputFact "f_tranches_period_avg_gross_salary_lei" [1]] ∧
    (evalArt146ForeignManagementCas ⟨true, true, true, none, none, 2026⟩).map (·.missingFacts) =
      .value [.inputFact "f_ro_social_security_applicable" [], .inputFact "f_annual_gross_remuneration_lei" []] := by
  decide +kernel

end RoFiscal.Articles.Art146
