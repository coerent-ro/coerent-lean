-- ABOUTME: Level 2 Gold formalization of Fiscal Code Arts. 153, 154, 155, 169, 170, 180, 182 & 183 (Title V CASS).
-- ABOUTME: Covers CASS taxpayers/payers & foreign insurance, income-specific Art. 154 exemptions & Art. 155(2) Art. 60 interaction, Art. 169 D112 filing, Art. 170 bases & Art. 93/105 exclusions, and Arts. 180/182/183 optional CASS, 25%/75% payment tranches & death proration.

import RoFiscal.Core.Dated
import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T06
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Articles.Art94_97
import RoFiscal.Articles.Art146
import RoFiscal.Articles.Art168
import RoFiscal.Parameters.Income
import RoFiscal.Parameters.Payroll

namespace RoFiscal.Articles.Art153_183_Cass

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.Art146
open RoFiscal.Articles.Art168

/-!
## 1. Provenance Citations (25 Active Title V Statutory Nodes in `T06`)
-/

/-- All 25 active Title V (`T06`) statutory nodes pinned for Arts. 153, 154, 155, 169, 170, 180, 182 & 183. -/
def art153_183_cass_cites : List Cite := [
  { art := 15300, para :=  100, textSha := 0xf97cc35e50acf9fa42a5eb2827a92ce855c7f08868b04d817aa8e3310b263b05 }, -- Art. 153(1)
  { art := 15300, para :=  200, textSha := 0x4e7cf36ca4703ce8edb249b3c087bb629d3ed28488891e32ba7c38412beac516 }, -- Art. 153(2)
  { art := 15400, para :=  100, textSha := 0x011ca1bab6135097e5bb1909cb978b21ea2867737313645280ca61d35042da94 }, -- Art. 154(1)
  { art := 15400, para :=  200, textSha := 0x8c2d641eb839a7f25986be167b25d135e5d2c729d596e299711297b8f1dc6e5d }, -- Art. 154(2)
  { art := 15400, para :=  300, textSha := 0x7df93ccc12d20ad06197519410295e46d08a59203246548403361e48b9947e88 }, -- Art. 154(3)
  { art := 15500, para :=  100, textSha := 0x818186361731860f3dd7831392b5d6e80f0a7d967842c1dbdcd78856220a0028 }, -- Art. 155(1)
  { art := 15500, para :=  200, textSha := 0x9cd38bb65348bd90bb68cae8279b6143d965986db96acc52a797b1cda8fc6b79 }, -- Art. 155(2)
  { art := 16900, para :=  100, textSha := 0x1f1ca74ee48bacaf7f531bd708c9bc1bccf39758de95843135115b5a14c47574 }, -- Art. 169(1)
  { art := 16900, para :=  101, textSha := 0xe28595f8ce52c2524fefafb3dcdf1e0de71c9ed059595cdcd99d572b1b5ba90d }, -- Art. 169(1^1)
  { art := 16900, para :=  300, textSha := 0x21e455d3c504fea04f0ee8ea320576dd657c9911015722cf6e3fc02c59d2e221 }, -- Art. 169(3)
  { art := 16900, para :=  302, textSha := 0x12ae8fc9f49460e118bc464b4cd24a5d291af8e4d2e13715c7c2f8ad1f5fa891 }, -- Art. 169(3^2)
  { art := 16900, para :=  400, textSha := 0x2b0ce7f0438d53a21b4a4697a7d52d652005a35bdfebb108b4da2bcfe4fb17c1 }, -- Art. 169(4)
  { art := 17000, para :=  100, textSha := 0xe3b770c1e730e0da164861bcdb4d5219fa628c8e88c34a6a635e88639a5b71ff }, -- Art. 170(1)
  { art := 17000, para :=  200, textSha := 0xde3b53c72f0d5ef532361a696e5d3511bbfd31ca04ea07fd697537fde531573b }, -- Art. 170(2)
  { art := 17000, para :=  300, textSha := 0x7c495d76e96e09f8373a0464535ac2b1665db9a37d2a060f2f323866fd0e6401 }, -- Art. 170(3)
  { art := 17000, para :=  400, textSha := 0x7311c48064ae1a68833fd2bed3da9d68eb7dc9a83e4a4c4a42da606f13e83ea2 }, -- Art. 170(4)
  { art := 17000, para :=  500, textSha := 0xf250ffca9fe2b1bdd4269801409907868fd1720aa41d8b307dd3ad9c3e44509b }, -- Art. 170(5)
  { art := 18000, para :=  100, textSha := 0x97e7af120b7df029701f0efd52883a506336842dbb98292c99f0b4a01081eb72 }, -- Art. 180(1)
  { art := 18000, para :=  200, textSha := 0xa4a5616fb5dbb763022f6455b81aa87fbbbf4d90beb63c73a11bd44c88e4fdc0 }, -- Art. 180(2)
  { art := 18000, para :=  300, textSha := 0x897958431c5ff20bf73d10b8795e86e880cbca932dbbededf0ff27dc4ad768c0 }, -- Art. 180(3)
  { art := 18000, para :=  400, textSha := 0x2f81a4e67d7c725d92fbeacc63b7fa55451450ae38aed06869b9f7b2b1ba8a8f }, -- Art. 180(4)
  { art := 18000, para :=  500, textSha := 0xe8dbfad951951adf4e89f9287c57fb2401dd5840d132e14d1b56fca7864ca476 }, -- Art. 180(5)
  { art := 18200, para :=    0, textSha := 0x2b6c0950416f678b1a8811b1d0c1786937c9f75a74fdb7b0b432c169714f2eb1 }, -- Art. 182
  { art := 18300, para :=  100, textSha := 0x36a42c6cb54c48670ed44c530db1ea1d75828cca8378f959cf09f5e1d33e2b73 }, -- Art. 183(1)
  { art := 18300, para :=  200, textSha := 0x2c5a08048720272da59b78aa0d240c1529f49a14ba31b8ad3de673a27f6b7bea }  -- Art. 183(2)
]

theorem art153_183_cites_fresh :
    art153_183_cass_cites.length = 25 ∧
    art153_183_cass_cites.all citeMatchesT06 = true := by
  decide +kernel

theorem art153_183_cites_mutation_detected :
    art153_183_cass_cites.all (fun c => !citeMatchesT06 { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Shared Typed Outcomes
-/

/-- Typed boolean outcome separating `yes`, `no`, `notApplicable`, and `unresolved`. -/
inductive Art153CassTriStatus where
  | yes
  | no
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-!
## 3. Art. 153(1)-(2) — CASS Taxpayer / Institutional Payer Status & Foreign Health Insurance Exclusion
-/

/-- All active individual (`lit. a)-d)`) and institutional/employer payer (`lit. f), f^1), f^3)-f^9)`) categories under Art. 153(1). -/
inductive Art153EntityCategory where
  | roCitizenDomiciledOrResidentLitA
  | foreignerOrStatelessResidentLitB
  | euEeaChCitizenOver3MonthsLitC
  | euEeaChFrontierWorkerLitD
  | employerOrAssimilatedLitF
  | legalEntityEmployerSuspendedStaffLitF1
  | otherPensionPayerLitF3
  | anofmUnemploymentOrSicknessLitF4
  | cnasMedicalLeaveLitF5
  | sendingUnitPermanentMissionLitF6
  | cnppOrSectoralPensionHouseLitF7
  | anpisAdoptionChildcareVmiLitF8
  | specialRightsSixActsPayerLitF9
deriving DecidableEq, Repr

/-- True iff `cat` is an individual contributor category (`Art. 153(1) lit. a)-d)`). -/
private def Art153EntityCategory.isIndividual : Art153EntityCategory → Bool
  | .roCitizenDomiciledOrResidentLitA
  | .foreignerOrStatelessResidentLitB
  | .euEeaChCitizenOver3MonthsLitC
  | .euEeaChFrontierWorkerLitD => true
  | _ => false

/-- Role in the Romanian CASS system under Art. 153(1). -/
inductive Art153CassRole where
  | individualTaxpayer
  | employerOrInstitutionalPayer
  | excludedFromCassTaxpayerStatus
  | unresolved
deriving DecidableEq, Repr

/-- Benefit kind paid by ANOFM/AJOFM (`Art. 153(1)(f^4)`): OUG 158/2005 medical leave entered CASS in Jan 2024
    (`OUG 115/2023`), whereas Law 76/2002 unemployment allowances entered CASS in Aug 2025 (`Law 141/2025`). -/
inductive Art153AnofmBenefitKind where
  | unemploymentAllowanceLaw76
  | medicalLeaveOug158
deriving DecidableEq, Repr

/-- Outcome status for `evalArt153CassTaxpayerAndPayerStatusForCoveredYear`. -/
inductive Art153TaxpayerStatus where
  | qualifiesAsIndividualCassTaxpayer
  | qualifiesAsCassIncomePayer
  | excludedDigitalNomadUpTo183DaysLitB
  | excludedEuStayUnder3MonthsLitC
  | excludedEuMemberStateInsuranceLitC
  | excludedUnderArt153_2ForeignInsurance
  | excludedByInternationalCoordination
  | outsideProvisionEffectiveWindow
  | beforeLaw69_2023DigitalNomadEffectiveDate
  | beforeFiscalCode2016EffectiveDate
  | needsCoordinationCheck
  | needsDigitalNomadDetails
  | needsEuStayOver3MonthsCheck
  | needsForeignInsuranceCheckArt153_2
  | needsMemberStateVsBilateralInsuranceCheck
  | needsAnofmBenefitKindCheck
  | incompatibleForeignInsuranceInputs
  | invalidDaysPresentExceedsYear
  | invalidReferenceMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt153CassTaxpayerAndPayerStatusForCoveredYear` (`Art. 153(1)-(2)`).
    Separates all four statutory requirements of Art. 153(2), distinguishes EU/EEA/CH member-state coverage
    under Art. 153(1)(c) / HG V pct. 9(2) from bilateral treaty coverage, and separates ANOFM medical leave
    (Jan 2024+) from unemployment allowances (Aug 2025+). -/
structure Art153TaxpayerFacts where
  category : Art153EntityCategory
  incomeYear : Nat
  incomeMonth : Nat
  roCoordinationPermitsTaxpayerStatus : Option Bool
  isDigitalNomadOug194 : Option Bool
  daysPresentInRoLast12Months : Option Nat
  rightOfStayOver3MonthsConfirmed : Option Bool
  claimsForeignInsuranceArt153_2 : Option Bool
  foreignInsuranceQualifyingState : Option Bool
  coversSicknessAndMaternity : Option Bool
  producesEffectsInRomania : Option Bool
  validityProofSubmittedJointOrder : Option Bool
  foreignInsuranceIsEuEeaChMemberState : Option Bool := none
  anofmBenefitKind : Option Art153AnofmBenefitKind := none
deriving DecidableEq, Repr

/-- Result for `evalArt153CassTaxpayerAndPayerStatusForCoveredYear`. -/
structure Art153TaxpayerResult where
  status : Art153TaxpayerStatus
  cassRole : Art153CassRole
  isCassTaxpayerOrPayer : Art153CassTriStatus
  digitalNomadExclusionApplied : Art153CassTriStatus
  art153_2ForeignInsuranceExclusionApplied : Art153CassTriStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art153TaxpayerMissingFacts (f : Art153TaxpayerFacts)
    (st : Art153TaxpayerStatus) : List FactKey :=
  match st with
  | .needsCoordinationCheck =>
      if f.roCoordinationPermitsTaxpayerStatus.isNone
      then [.inputFact "f_ro_coordination_permits_taxpayer_status" []] else []
  | .needsAnofmBenefitKindCheck =>
      if f.anofmBenefitKind.isNone
      then [.inputFact "f_anofm_benefit_kind" []] else []
  | .needsDigitalNomadDetails =>
      if f.isDigitalNomadOug194.isNone then [.inputFact "f_is_digital_nomad_oug194" []]
      else if f.daysPresentInRoLast12Months.isNone then [.inputFact "f_days_present_in_ro_last12_months" []]
      else []
  | .needsEuStayOver3MonthsCheck =>
      if f.rightOfStayOver3MonthsConfirmed.isNone
      then [.inputFact "f_right_of_stay_over3_months_confirmed" []] else []
  | .needsMemberStateVsBilateralInsuranceCheck =>
      if f.foreignInsuranceIsEuEeaChMemberState.isNone
      then [.inputFact "f_foreign_insurance_is_eu_eea_ch_member_state" []] else []
  | .needsForeignInsuranceCheckArt153_2 =>
      if f.claimsForeignInsuranceArt153_2.isNone then [.inputFact "f_claims_foreign_insurance_art153_2" []]
      else
        let isEuLitC := f.category == .euEeaChCitizenOver3MonthsLitC
        let isMs := f.foreignInsuranceIsEuEeaChMemberState == some true
        (if !isMs && f.foreignInsuranceQualifyingState.isNone
         then [.inputFact "f_foreign_insurance_qualifying_state" []] else []) ++
        (if f.coversSicknessAndMaternity.isNone
         then [.inputFact "f_covers_sickness_and_maternity" []] else []) ++
        (if f.producesEffectsInRomania.isNone
         then [.inputFact "f_produces_effects_in_romania" []] else []) ++
        (if !(isEuLitC && isMs) && f.validityProofSubmittedJointOrder.isNone
         then [.inputFact "f_validity_proof_submitted_joint_order" []] else [])
  | _ => []

/-- Shared statutory commencement window check for Art. 153(1) institutional/employer payer categories,
    used consistently across both `evalArt153CassTaxpayerAndPayerStatusForCoveredYear` and `evalArt169CassD112FilingAndDeadlineForCoveredYear`. -/
private def payerCategoryInEffectiveWindow (cat : Art153EntityCategory) (y m : Nat) : Bool :=
  let ym : Nat := y * 12 + m
  match cat with
  | .legalEntityEmployerSuspendedStaffLitF1 => ym ≥ 2020 * 12 + 6
  | .anofmUnemploymentOrSicknessLitF4 => ym ≥ 2024 * 12 + 1 -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 102 (Art. 153(1))
  | .cnasMedicalLeaveLitF5 => ym ≥ 2024 * 12 + 1 -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 102 (Art. 153(1))
  | .sendingUnitPermanentMissionLitF6 => ym ≥ 2024 * 12 + 4 -- statutory-date: OUG nr. 26/2024 Art. X pct. 1 (Art. 153(1))
  | .otherPensionPayerLitF3 | .cnppOrSectoralPensionHouseLitF7 => isPensionCassApplicableOn (ymd y m 1)
  | .anpisAdoptionChildcareVmiLitF8 | .specialRightsSixActsPayerLitF9 => ym ≥ 2025 * 12 + 8 -- statutory-date: Legea nr. 141/2025 Art. II pct. 13, Art. VII(1)(e) (Art. 153(1))
  | _ => true

/-- Art. 153(1)-(2): Determine individual CASS taxpayer or employer/institutional payer status across
    all active `lit. a)-d)` and `f), f^1), f^3)-f^9)` categories, enforcing Law 69/2023 digital nomad
    `≤ 183` days from April 2023 (`OUG 194/2002 Art. 2(n^4)`), EU/EEA/CH `> 3` months stay and member-state
    coverage under `Art. 153(1)(c)` & `HG 1/2016 Title V pct. 9(2)`, statutory commencement windows for payer
    categories (including ANOFM medical leave Jan 2024+ vs unemployment Aug 2025+), and Art. 153(2). -/
def evalArt153CassTaxpayerAndPayerStatusForCoveredYear (f : Art153TaxpayerFacts) : Art153TaxpayerResult :=
  let mkRes (st : Art153TaxpayerStatus) (role : Art153CassRole)
      (qual digNom fIns : Art153CassTriStatus) : Art153TaxpayerResult := {
    status := st
    cassRole := role
    isCassTaxpayerOrPayer := qual
    digitalNomadExclusionApplied := digNom
    art153_2ForeignInsuranceExclusionApplied := fIns
    missingFacts := art153TaxpayerMissingFacts f st
  }
  if f.incomeMonth < 1 || f.incomeMonth > 12 then
    mkRes .invalidReferenceMonth .unresolved .unresolved .unresolved .unresolved
  else if f.incomeYear < 2016 then
    mkRes .beforeFiscalCode2016EffectiveDate .unresolved .unresolved .notApplicable .notApplicable
  else
    let ym : Nat := f.incomeYear * 12 + f.incomeMonth
    if !payerCategoryInEffectiveWindow f.category f.incomeYear f.incomeMonth then
      mkRes .outsideProvisionEffectiveWindow .excludedFromCassTaxpayerStatus .no .notApplicable .notApplicable
    else if f.category == .anofmUnemploymentOrSicknessLitF4 && ym < 2025 * 12 + 8 then -- statutory-date: Legea nr. 141/2025 Art. II pct. 12, Art. VII(1)(e) (Art. 153(1))
      -- Jan 2024 - Jul 2025: ANOFM f^4 applied ONLY to OUG 158/2005 medical-leave indemnities (OUG 115/2023),
      -- NOT Law 76/2002 unemployment allowances (which entered in Aug 2025 via Law 141/2025)!
      match f.anofmBenefitKind with
      | none => mkRes .needsAnofmBenefitKindCheck .unresolved .unresolved .notApplicable .notApplicable
      | some .unemploymentAllowanceLaw76 =>
          mkRes .outsideProvisionEffectiveWindow .excludedFromCassTaxpayerStatus .no .notApplicable .notApplicable
      | some .medicalLeaveOug158 =>
          match f.roCoordinationPermitsTaxpayerStatus with
          | none => mkRes .needsCoordinationCheck .unresolved .unresolved .notApplicable .notApplicable
          | some false =>
              mkRes .excludedByInternationalCoordination .excludedFromCassTaxpayerStatus .no .notApplicable .notApplicable
          | some true =>
              mkRes .qualifiesAsCassIncomePayer .employerOrInstitutionalPayer .yes .notApplicable .notApplicable
    else
      match f.roCoordinationPermitsTaxpayerStatus with
      | none => mkRes .needsCoordinationCheck .unresolved .unresolved .unresolved .unresolved
      | some false =>
          mkRes .excludedByInternationalCoordination .excludedFromCassTaxpayerStatus .no .notApplicable .notApplicable
      | some true =>
          if !f.category.isIndividual then
            mkRes .qualifiesAsCassIncomePayer .employerOrInstitutionalPayer .yes .notApplicable .notApplicable
          else
            -- Individual categories a)-d): check category-specific gates first, then Art. 153(1)(c)/HG V pct. 9(2) & Art. 153(2)!
            let checkArt153_2 (digNom : Art153CassTriStatus) : Art153TaxpayerResult :=
              -- Finding 2 (`EU10-all`): Reject contradictory member-state vs qualifying-state / no-claim inputs,
              -- infer the broader qualifying-state fact from `foreignInsuranceIsEuEeaChMemberState = some true`,
              -- and evaluate Art. 153(1)(c) & HG V pct. 9(2) INDEPENDENTLY before any false-proof shortcut!
              if (f.foreignInsuranceIsEuEeaChMemberState == some true &&
                  f.foreignInsuranceQualifyingState == some false) ||
                 (f.claimsForeignInsuranceArt153_2 == some false &&
                  f.foreignInsuranceIsEuEeaChMemberState == some true) then
                mkRes .incompatibleForeignInsuranceInputs .unresolved .unresolved digNom .unresolved
              else
                match f.claimsForeignInsuranceArt153_2 with
                | none => mkRes .needsForeignInsuranceCheckArt153_2 .unresolved .unresolved digNom .unresolved
                | some false =>
                    mkRes .qualifiesAsIndividualCassTaxpayer .individualTaxpayer .yes digNom .no
                | some true =>
                    let effQualState : Option Bool :=
                      if f.foreignInsuranceIsEuEeaChMemberState == some true then some true
                      else f.foreignInsuranceQualifyingState
                    if effQualState == some true && f.coversSicknessAndMaternity == some true &&
                       f.producesEffectsInRomania == some true && f.validityProofSubmittedJointOrder == some true then
                      mkRes .excludedUnderArt153_2ForeignInsurance .excludedFromCassTaxpayerStatus .no digNom .yes
                    else if f.category == .euEeaChCitizenOver3MonthsLitC then
                      -- Evaluate Art. 153(1)(c) & HG V pct. 9(2) independently BEFORE any false-proof shortcut!
                      match f.foreignInsuranceIsEuEeaChMemberState with
                      | some true =>
                          match f.coversSicknessAndMaternity, f.producesEffectsInRomania with
                          | some true, some true =>
                              mkRes .excludedEuMemberStateInsuranceLitC .excludedFromCassTaxpayerStatus .no digNom .no
                          | some false, _ | _, some false =>
                              mkRes .qualifiesAsIndividualCassTaxpayer .individualTaxpayer .yes digNom .no
                          | _, _ =>
                              mkRes .needsForeignInsuranceCheckArt153_2 .unresolved .unresolved digNom .unresolved
                      | some false =>
                          -- Bilateral / non-member-state coverage: only Art. 153(2) can exclude.
                          match effQualState, f.coversSicknessAndMaternity,
                                f.producesEffectsInRomania, f.validityProofSubmittedJointOrder with
                          | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some false =>
                              mkRes .qualifiesAsIndividualCassTaxpayer .individualTaxpayer .yes digNom .no
                          | _, _, _, _ =>
                              mkRes .needsForeignInsuranceCheckArt153_2 .unresolved .unresolved digNom .unresolved
                      | none =>
                          -- Member-state vs bilateral not yet established: a false state/covers/effects defeats BOTH
                          -- Art. 153(1)(c) and (2), while a false proof with unknown covers/effects/state MUST ask!
                          match effQualState, f.coversSicknessAndMaternity, f.producesEffectsInRomania with
                          | some false, _, _ | _, some false, _ | _, _, some false =>
                              mkRes .qualifiesAsIndividualCassTaxpayer .individualTaxpayer .yes digNom .no
                          | some true, some true, some true =>
                              match f.validityProofSubmittedJointOrder with
                              | some false =>
                                  mkRes .needsMemberStateVsBilateralInsuranceCheck .unresolved .unresolved digNom .unresolved
                              | _ =>
                                  mkRes .needsForeignInsuranceCheckArt153_2 .unresolved .unresolved digNom .unresolved
                          | _, _, _ =>
                              mkRes .needsForeignInsuranceCheckArt153_2 .unresolved .unresolved digNom .unresolved
                    else
                      match effQualState, f.coversSicknessAndMaternity,
                            f.producesEffectsInRomania, f.validityProofSubmittedJointOrder with
                      | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some false =>
                          mkRes .qualifiesAsIndividualCassTaxpayer .individualTaxpayer .yes digNom .no
                      | _, _, _, _ =>
                          mkRes .needsForeignInsuranceCheckArt153_2 .unresolved .unresolved digNom .unresolved
            match f.category with
            | .roCitizenDomiciledOrResidentLitA | .euEeaChFrontierWorkerLitD =>
                checkArt153_2 .notApplicable
            | .foreignerOrStatelessResidentLitB =>
                match f.isDigitalNomadOug194 with
                | none => mkRes .needsDigitalNomadDetails .unresolved .unresolved .unresolved .unresolved
                | some false => checkArt153_2 .no
                | some true =>
                    -- Finding 1 (`nomad-2022-183`): Law 69/2023 introduced the <= 183 days digital nomad exclusion
                    -- effective April 2023 (`ym >= 2023*12 + 4`); refer earlier periods!
                    if ym < 2023 * 12 + 4 then
                      mkRes .beforeLaw69_2023DigitalNomadEffectiveDate .unresolved .unresolved .no .unresolved
                    else
                      match f.daysPresentInRoLast12Months with
                      | none => mkRes .needsDigitalNomadDetails .unresolved .unresolved .unresolved .unresolved
                      | some d =>
                          if d > 366 then
                            mkRes .invalidDaysPresentExceedsYear .unresolved .unresolved .unresolved .unresolved
                          else if d ≤ 183 then
                            mkRes .excludedDigitalNomadUpTo183DaysLitB .excludedFromCassTaxpayerStatus .no .yes .notApplicable
                          else
                            checkArt153_2 .no
            | .euEeaChCitizenOver3MonthsLitC =>
                match f.rightOfStayOver3MonthsConfirmed with
                | none => mkRes .needsEuStayOver3MonthsCheck .unresolved .unresolved .notApplicable .unresolved
                | some false =>
                    mkRes .excludedEuStayUnder3MonthsLitC .excludedFromCassTaxpayerStatus .no .notApplicable .notApplicable
                | some true => checkArt153_2 .notApplicable
            | _ => mkRes .qualifiesAsCassIncomePayer .employerOrInstitutionalPayer .yes .notApplicable .notApplicable

/-!
## 4. Art. 154(1)-(3) & Art. 155(1)-(2) — Income-Specific CASS Exemptions, Taxable Categories & Art. 60 Interaction
-/

/-- All 13 active personal/income exemption categories under Art. 154(1) (`c, d, h, j, k, l, o, r, s` are repealed). -/
inductive Art154ExemptionCategory where
  | noneClaimed
  | childOrStudentUnder26OrPhdOrMilitaryLitA
  | youngUpTo26ChildProtectionLitB
  | disabledPersonLaw448IncomeLitE
  | oncologyPatientLaw293LitF
  | pregnantOrPostpartumLitG
  | salariedOrPensionerForIpLitH1
  | pensionerUpTo3000LeiMonthlyLitH2
  | workAccidentOrExcludedMedLeaveLitI
  | detainedOrCustodialMeasureLitM
  | foreignerReturnCenterOrTraffickingLitN
  | roCitizenTraffickingVictim12MonthsLitP
  | emergencyVolunteerOg88LitQ
  | stemCellDonor10YearsLitSComma
deriving DecidableEq, Repr

/-- All 14 active Art. 155(1) taxable income categories (`a, a^2, b, c, d, e, f, g, h, i, j, k, l, m`) plus
    explicit Law 448 disability allowance, Law 346/2002 work-accident/occupational-disease leave, OUG 158/2005
    non-01/07/10 medical leave (transition-dated across Jan-Apr 2024), and no-Art.-155-income items. -/
inductive Art155IncomeCategory where
  | salaryOrAssimilatedLitA
  | pensionIncomeLitA2
  | independentActivitiesLitB
  | intellectualPropertyLitC
  | associationWithLegalPersonLitD
  | rentalIncomeLitE
  | agricultureForestryFisheriesLitF
  | investmentIncomeLitG
  | otherSourcesLitH
  | medicalLeaveCodes01_07_10LitI
  | unemploymentAllowanceLitJ
  | adoptionOrChildcareAllowanceLitK
  | inclusionOrFamilyAidLitL
  | specialRightsSixActsLitM
  | law448DisabilityAllowanceOnly
  | workAccidentOrOccupationalDiseaseLaw346
  | workAccidentOrNon01_07_10MedicalLeave
  | noArt155TaxableIncome
deriving DecidableEq, Repr

/-- Art. 60 income-tax exemption status tested under Art. 155(2) (all Art. 60 categories owe CASS EXCEPT pct. 6). -/
inductive Art155Art60PitStatus where
  | none
  | art60OtherPointNotPct6
  | art60Pct6CarveOut
deriving DecidableEq, Repr

/-- Static reference note for Art. 154(3) CNAS-to-ANAF PIAS registry transmission. -/
inductive Art154RegistryProtocolNote where
  | cnasPiasToAnafJointOrderWithin90Days
deriving DecidableEq, Repr

/-- Outcome status for `evalArt154And155CassExemptionAndScopeForCoveredYear`. -/
inductive Art154And155ScopeStatus where
  | cassDueOnThisIncome
  | inArt155ScopeSubjectToAnnualArt170And174Assessment
  | exemptUnderArt154_1ForThisIncome
  | exemptUnderArt155_2Art60Pct6CarveOut
  | outsideArt155ScopeNoTaxableIncomeOrNotTaxpayer
  | outsideStatutoryIncomeEffectiveWindow
  | requiresApril2024Oug34TransitionAssessment
  | needsTaxpayerAndCoordinationCheck
  | needsCategorySpecificConditionCheck
  | incompatibleArt60Pct6IncomeCategory
  | incompatibleExemptionEvidence
  | beforeFiscalCode2016EffectiveDate
  | invalidReferenceMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt154And155CassExemptionAndScopeForCoveredYear` (`Art. 154(1)-(3)` & `Art. 155(1)-(2)`). -/
structure Art154And155ScopeFacts where
  incomeYear : Nat
  incomeMonth : Nat
  isArt153TaxpayerConfirmed : Option Bool
  roReportingAndCoordinationConfirmed : Option Bool
  exemptionCategory : Art154ExemptionCategory
  incomeCategory : Art155IncomeCategory
  art60PitStatus : Art155Art60PitStatus
  alsoHasSalaryOrPensionForLitH1 : Option Bool
  monthlyPensionGrossBaniForLitH2 : Option Nat
  withinStatutoryDurationWindowForLitPOrS : Option Bool
deriving DecidableEq, Repr

/-- Result for `evalArt154And155CassExemptionAndScopeForCoveredYear`. -/
structure Art154And155ScopeResult where
  status : Art154And155ScopeStatus
  incomeInArt155_1Catalog : Art153CassTriStatus
  exemptUnderArt154ForThisIncome : Art153CassTriStatus
  art154_2OverrideApplies : Art153CassTriStatus
  art155_2RetainsCassDespiteArt60PitExemption : Art153CassTriStatus
  cassOwedOnThisIncome : Art153CassTriStatus
  cnasAnafRegistryProtocolArt154_3 : Art154RegistryProtocolNote
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art154And155ScopeMissingFacts (f : Art154And155ScopeFacts)
    (st : Art154And155ScopeStatus) : List FactKey :=
  match st with
  | .needsTaxpayerAndCoordinationCheck =>
      (if f.isArt153TaxpayerConfirmed.isNone then [.inputFact "f_is_art153_taxpayer_confirmed" []] else []) ++
      (if f.roReportingAndCoordinationConfirmed.isNone then [.inputFact "f_ro_reporting_and_coordination_confirmed" []] else [])
  | .needsCategorySpecificConditionCheck =>
      if f.incomeCategory == .pensionIncomeLitA2 && f.monthlyPensionGrossBaniForLitH2.isNone then
        [.inputFact "f_monthly_pension_gross_bani_for_lit_h2_lei" []]
      else if f.incomeCategory == .intellectualPropertyLitC && f.alsoHasSalaryOrPensionForLitH1.isNone then
        [.inputFact "f_also_has_salary_or_pension_for_lit_h1" []]
      else
        match f.exemptionCategory with
        | .salariedOrPensionerForIpLitH1 =>
            if f.alsoHasSalaryOrPensionForLitH1.isNone
            then [.inputFact "f_also_has_salary_or_pension_for_lit_h1" []] else []
        | .pensionerUpTo3000LeiMonthlyLitH2 =>
            if f.monthlyPensionGrossBaniForLitH2.isNone
            then [.inputFact "f_monthly_pension_gross_bani_for_lit_h2_lei" []] else []
        | .roCitizenTraffickingVictim12MonthsLitP | .stemCellDonor10YearsLitSComma =>
            if f.withinStatutoryDurationWindowForLitPOrS.isNone
            then [.inputFact "f_within_statutory_duration_window_for_lit_p_or_s" []] else []
        | _ => []
  | _ => []

/-- True iff `cat` is one of the 14 active Art. 155(1) taxable categories (`a, a^2, b-m`). -/
private def Art155IncomeCategory.isArt155_1Taxable : Art155IncomeCategory → Bool
  | .law448DisabilityAllowanceOnly
  | .workAccidentOrOccupationalDiseaseLaw346
  | .workAccidentOrNon01_07_10MedicalLeave
  | .noArt155TaxableIncome => false
  | _ => true

/-- True iff actual payable CASS for this Art. 155(1) category depends on annual Art. 170 / 174 / 174^1
    bases and 6/12/24 minimum-wage thresholds (`lit. b)-h)`) rather than direct monthly assessment (`a, a^2, i-m`). -/
private def Art155IncomeCategory.isAnnualThresholdAssessed : Art155IncomeCategory → Bool
  | .independentActivitiesLitB
  | .intellectualPropertyLitC
  | .associationWithLegalPersonLitD
  | .rentalIncomeLitE
  | .agricultureForestryFisheriesLitF
  | .investmentIncomeLitG
  | .otherSourcesLitH => true
  | _ => false

/-- Art. 154(1)-(3) & Art. 155(1)-(2): Evaluate whether a specific income category falls within CASS scope or
    exemption, applying decisive `lit. h^1)` (salaried/pensioner IP) and `lit. h^2)` (pension up to `3,000` lei,
    from January 2028 up to `3,500` lei, `OUG nr. 54/2026 Art. 10(1) pct. 4`)
    exemptions independently of `exemptionCategory`, distinguishing direct monthly CASS (`a, a^2, i-m`) from
    annual threshold-assessed scope (`b-h`, Arts. 170/174/174^1), separating Law 346 work accidents from
    OUG 158/2005 non-01/07/10 medical leave (taxable Jan-Mar 2024, OUG 34/2024 transition Apr 2024, exempt May 2024+),
    guarding Art. 154(2) override when status is false/unknown, and enforcing Art. 155(2) Art. 60 interaction. -/
def evalArt154And155CassExemptionAndScopeForCoveredYear (f : Art154And155ScopeFacts) : Art154And155ScopeResult :=
  let mk (st : Art154And155ScopeStatus) (inCat ex154 ov154_2 art60Keep owed : Art153CassTriStatus) :
      Art154And155ScopeResult := {
    status := st
    incomeInArt155_1Catalog := inCat
    exemptUnderArt154ForThisIncome := ex154
    art154_2OverrideApplies := ov154_2
    art155_2RetainsCassDespiteArt60PitExemption := art60Keep
    cassOwedOnThisIncome := owed
    cnasAnafRegistryProtocolArt154_3 := .cnasPiasToAnafJointOrderWithin90Days
    missingFacts := art154And155ScopeMissingFacts f st
  }
  -- Scope vs payable helper (Finding 3): monthly/direct categories (`a, a^2, i-m`) yield `cassDueOnThisIncome` / `.yes`,
  -- whereas annual threshold-assessed categories (`b-h`) yield `inArt155ScopeSubjectToAnnualArt170And174Assessment` / `.unresolved`!
  let mkTaxable (ov154_2 art60Keep : Art153CassTriStatus) : Art154And155ScopeResult :=
    if f.incomeCategory.isAnnualThresholdAssessed then
      mk .inArt155ScopeSubjectToAnnualArt170And174Assessment .yes .no ov154_2 art60Keep .unresolved
    else
      mk .cassDueOnThisIncome .yes .no ov154_2 art60Keep .yes
  if f.incomeMonth < 1 || f.incomeMonth > 12 then
    mk .invalidReferenceMonth .unresolved .unresolved .unresolved .unresolved .unresolved
  else if f.incomeYear < 2016 then
    mk .beforeFiscalCode2016EffectiveDate .unresolved .unresolved .unresolved .unresolved .unresolved
  else
    let ym : Nat := f.incomeYear * 12 + f.incomeMonth
    -- `Art. 154(1) lit. h^2)` names the same sum as the deduction of `Art. 157^6`
    let exemptPensionBani : Nat := pensionCassDeductionBani (ymd f.incomeYear f.incomeMonth 1)
    let inCat : Bool := f.incomeCategory.isArt155_1Taxable
    let inCatTri : Art153CassTriStatus := if inCat then .yes else .no
    match f.isArt153TaxpayerConfirmed, f.roReportingAndCoordinationConfirmed with
    | some false, _ | _, some false =>
        mk .outsideArt155ScopeNoTaxableIncomeOrNotTaxpayer inCatTri .notApplicable .notApplicable .notApplicable .no
    | none, _ | _, none =>
        mk .needsTaxpayerAndCoordinationCheck inCatTri .unresolved .unresolved .unresolved .unresolved
    | some true, some true =>
        if !inCat then
          -- Non-Art. 155 items: Law 448 allowance, Law 346 work-accident leave, OUG 158 non-01/07/10 leave, or no income
          match f.incomeCategory with
          | .law448DisabilityAllowanceOnly =>
              if f.exemptionCategory == .disabledPersonLaw448IncomeLitE then
                mk .exemptUnderArt154_1ForThisIncome .no .yes .no .notApplicable .no
              else
                mk .outsideArt155ScopeNoTaxableIncomeOrNotTaxpayer .no .notApplicable .no .notApplicable .no
          | .workAccidentOrOccupationalDiseaseLaw346 =>
              -- Finding 4: Law 346/2002 work-accident/occupational-disease allowances are ALWAYS exempt (Art. 154(1)(i))!
              mk .exemptUnderArt154_1ForThisIncome .no .yes .no .notApplicable .no
          | .workAccidentOrNon01_07_10MedicalLeave =>
              -- Finding 4 (`code08-2024-1`, `code08-2024-4`): OUG 158/2005 codes outside 01/07/10 (e.g. code 08):
              --   Jan-Mar 2024 (OUG 115/2023): ALL OUG 158 codes owed CASS under Art. 155(1)(i)!
              --   Apr 2024 (OUG 34/2024 Arts. 16-17): depends on leave end date vs 12 Apr 2024 -> refer!
              --   Pre-2024 or May 2024+: exempt / outside Art. 155(1)(i)!
              if ym ≥ 2024 * 12 + 1 && ym ≤ 2024 * 12 + 3 then -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 102, OUG nr. 34/2024 Art. 17(2)
                mk .cassDueOnThisIncome .yes .no .no .notApplicable .yes
              else if ym == 2024 * 12 + 4 then -- statutory-date: OUG nr. 34/2024 Art. 17(2) (Art. 155(1))
                mk .requiresApril2024Oug34TransitionAssessment .unresolved .unresolved .unresolved .notApplicable .unresolved
              else if f.exemptionCategory == .workAccidentOrExcludedMedLeaveLitI then
                mk .exemptUnderArt154_1ForThisIncome .no .yes .no .notApplicable .no
              else
                mk .outsideArt155ScopeNoTaxableIncomeOrNotTaxpayer .no .notApplicable .no .notApplicable .no
          | _ =>
              -- B2: On noArt155TaxableIncome, NEVER blindly certify exemption for duration/condition-gated
              -- categories (lit. h^1, h^2, p, s-comma) when the statutory condition is missing or expired!
              match f.exemptionCategory with
              | .noneClaimed =>
                  mk .outsideArt155ScopeNoTaxableIncomeOrNotTaxpayer .no .no .no .notApplicable .no
              | .roCitizenTraffickingVictim12MonthsLitP
              | .stemCellDonor10YearsLitSComma =>
                  match f.withinStatutoryDurationWindowForLitPOrS with
                  | none => mk .needsCategorySpecificConditionCheck .no .unresolved .no .notApplicable .no
                  | some true => mk .exemptUnderArt154_1ForThisIncome .no .yes .no .notApplicable .no
                  | some false => mk .outsideArt155ScopeNoTaxableIncomeOrNotTaxpayer .no .no .no .notApplicable .no
              | .salariedOrPensionerForIpLitH1 =>
                  match f.alsoHasSalaryOrPensionForLitH1 with
                  | none => mk .needsCategorySpecificConditionCheck .no .unresolved .no .notApplicable .no
                  | some true => mk .exemptUnderArt154_1ForThisIncome .no .yes .no .notApplicable .no
                  | some false => mk .outsideArt155ScopeNoTaxableIncomeOrNotTaxpayer .no .no .no .notApplicable .no
              | .pensionerUpTo3000LeiMonthlyLitH2 =>
                  match f.monthlyPensionGrossBaniForLitH2 with
                  | none => mk .needsCategorySpecificConditionCheck .no .unresolved .no .notApplicable .no
                  | some gross =>
                      if gross ≤ exemptPensionBani then
                        mk .exemptUnderArt154_1ForThisIncome .no .yes .no .notApplicable .no
                      else
                        mk .outsideArt155ScopeNoTaxableIncomeOrNotTaxpayer .no .no .no .notApplicable .no
              | _ =>
                  mk .exemptUnderArt154_1ForThisIncome .no .yes .no .notApplicable .no
        else
          -- Check statutory effective windows for Law 141/2025 & OUG 115/2023 Art. 155(1) categories
          let outsideWindow : Bool :=
            match f.incomeCategory with
            | .pensionIncomeLitA2 => !isPensionCassApplicableOn (ymd f.incomeYear f.incomeMonth 1)
            | .medicalLeaveCodes01_07_10LitI => ym < 2024 * 12 + 1 -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 102 (Art. 155(1))
            | .unemploymentAllowanceLitJ | .adoptionOrChildcareAllowanceLitK
            | .inclusionOrFamilyAidLitL | .specialRightsSixActsLitM => ym < 2025 * 12 + 8 -- statutory-date: Legea nr. 141/2025 Art. II pct. 22, Art. VII(1)(e) (Art. 155(1))
            | _ => false
          if outsideWindow then
            mk .outsideStatutoryIncomeEffectiveWindow .yes .notApplicable .notApplicable .notApplicable .no
          -- B3: Art. 155(2) carve-out for Art. 60 pct. 6 applies ONLY to natural-person prosumer electricity sales
          -- (`otherSourcesLitH`, <= 27 kW) — NEVER salary, pension, rent, or independent activities!
          else if f.art60PitStatus == .art60Pct6CarveOut then
            if f.incomeCategory == .otherSourcesLitH then
              mk .exemptUnderArt155_2Art60Pct6CarveOut .yes .notApplicable .no .no .no
            else
              mk .incompatibleArt60Pct6IncomeCategory .yes .unresolved .unresolved .unresolved .unresolved
          else
            let art60Keep : Art153CassTriStatus :=
              if f.art60PitStatus == .art60OtherPointNotPct6 then .yes else .notApplicable
            -- Evaluate Art. 154(1)(a)-(b) first (students/child-protection are exempt on IP/pensions/rent/etc.,
            -- taxed ONLY on a), b), f)), then apply decisive h^1) (IP) & h^2) (pension <= 3,000 / 3,500) INDEPENDENTLY
            -- of `exemptionCategory` (Finding 2: `pension-0-3000`, `ip-salary-5`)!
            let isLitAB : Bool :=
              f.exemptionCategory == .childOrStudentUnder26OrPhdOrMilitaryLitA ||
              f.exemptionCategory == .youngUpTo26ChildProtectionLitB
            if isLitAB then
              let taxedForAB : Bool :=
                f.incomeCategory == .salaryOrAssimilatedLitA ||
                f.incomeCategory == .independentActivitiesLitB ||
                f.incomeCategory == .agricultureForestryFisheriesLitF
              if taxedForAB then
                mkTaxable .no art60Keep
              else
                mk .exemptUnderArt154_1ForThisIncome .yes .yes .no art60Keep .no
            else if f.incomeCategory == .pensionIncomeLitA2 then
              -- Finding 2 (`pension-0-3000`): Art. 154(1)(h^2) exempts monthly pensions up to its sum regardless
              -- of which `exemptionCategory` was selected, and asks for monthly gross when omitted!
              match f.monthlyPensionGrossBaniForLitH2 with
              | none => mk .needsCategorySpecificConditionCheck .yes .unresolved .unresolved art60Keep .unresolved
              | some gross =>
                  if gross ≤ exemptPensionBani then
                    mk .exemptUnderArt154_1ForThisIncome .yes .yes .no art60Keep .no
                  else
                    let ov : Art153CassTriStatus :=
                      match f.exemptionCategory with
                      | .noneClaimed | .pensionerUpTo3000LeiMonthlyLitH2 => .no
                      | .salariedOrPensionerForIpLitH1 =>
                          match f.alsoHasSalaryOrPensionForLitH1 with
                          | some true => .yes | some false => .no | none => .unresolved
                      | .roCitizenTraffickingVictim12MonthsLitP | .stemCellDonor10YearsLitSComma =>
                          match f.withinStatutoryDurationWindowForLitPOrS with
                          | some true => .yes | some false => .no | none => .unresolved
                      | _ => .yes
                    mk .cassDueOnThisIncome .yes .no ov art60Keep .yes
            else if f.incomeCategory == .intellectualPropertyLitC then
              -- Finding 2 (`ip-salary-5`) & P2 (`ip7-2`, `ip7-0`, `ip7-1`): Reconcile same-period positive pension
              -- evidence (`monthlyPensionGrossBaniForLitH2 > 0`) with Art. 154(1)(h^1) & (2):
              --   - positive pension + `alsoHasSalaryOrPensionForLitH1 = some false` -> reject contradiction!
              --   - positive pension + `alsoHasSalaryOrPensionForLitH1 = none` -> exempt under lit. h^1) without asking!
              let hasPositivePension : Bool :=
                match f.monthlyPensionGrossBaniForLitH2 with
                | some g => g > 0
                | none => false
              if hasPositivePension && f.alsoHasSalaryOrPensionForLitH1 == some false then
                mk .incompatibleExemptionEvidence .yes .unresolved .unresolved art60Keep .unresolved
              else if f.alsoHasSalaryOrPensionForLitH1 == some true || hasPositivePension then
                mk .exemptUnderArt154_1ForThisIncome .yes .yes .no art60Keep .no
              else
                match f.alsoHasSalaryOrPensionForLitH1 with
                | none => mk .needsCategorySpecificConditionCheck .yes .unresolved .unresolved art60Keep .unresolved
                | some true => mk .exemptUnderArt154_1ForThisIncome .yes .yes .no art60Keep .no
                | some false =>
                    let ov : Art153CassTriStatus :=
                      match f.exemptionCategory with
                      | .noneClaimed | .salariedOrPensionerForIpLitH1 | .pensionerUpTo3000LeiMonthlyLitH2 => .no
                      | .roCitizenTraffickingVictim12MonthsLitP | .stemCellDonor10YearsLitSComma =>
                          match f.withinStatutoryDurationWindowForLitPOrS with
                          | some true => .yes | some false => .no | none => .unresolved
                      | _ => .yes
                    mkTaxable ov art60Keep
            else
              -- Remaining Art. 155(1) categories: guard `art154_2OverrideApplies` so it NEVER certifies `.yes`
              -- when the claimed qualifying status (h^1, h^2, p, s-comma) is false or unknown (`over-6-5-False`, `over-7-5-None`)!
              let ov : Art153CassTriStatus :=
                match f.exemptionCategory with
                | .noneClaimed => .no
                | .salariedOrPensionerForIpLitH1 =>
                    match f.alsoHasSalaryOrPensionForLitH1 with
                    | some true => .yes
                    | some false => .no
                    | none => .unresolved
                | .pensionerUpTo3000LeiMonthlyLitH2 =>
                    match f.monthlyPensionGrossBaniForLitH2 with
                    | some g => if g ≤ exemptPensionBani then .yes else .no
                    | none => .unresolved
                | .roCitizenTraffickingVictim12MonthsLitP
                | .stemCellDonor10YearsLitSComma =>
                    match f.withinStatutoryDurationWindowForLitPOrS with
                    | some true => .yes
                    | some false => .no
                    | none => .unresolved
                | _ => .yes
              mkTaxable ov art60Keep

/-!
## 5. Art. 169(1), (1^1), (3), (3^2), (4) — CASS D112 Filing Duties, Rectifying vs Regular Returns & Deadlines
-/

/-- Filing scenario under Art. 169(1), (1^1), (3), (3^2), (4). -/
inductive Art169FilingScenario where
  | monthlyEmployerOrPayerArt169_1_a
  | monthlyInstitutionArt169_1_a1_Anofm
  | monthlyInstitutionArt169_1_a1_CnasMedLeave
  | monthlyInstitutionArt169_1_a1_SendingUnit
  | monthlyNonEuEmployeeArt169_1_b
  | thirdPartyViaRoEmployerArt169_1_1_a
  | thirdPartyDirectByRoPayerArt169_1_1_b
  | thirdPartyDirectByNonResidentPayerArt169_1_1_c
  | retroactiveSalaryRectifyingArt169_3
  | retroactivePensionOrBenefitArt169_3_2
  | quarterlyCrossAppliedArt169_4
deriving DecidableEq, Repr

/-- Type of D112 declaration required under Art. 169.
    Captures the key statutory distinction: Art. 169(3) requires separate rectifying D112s per affected month,
    whereas Art. 169(3^2) declares via the Art. 169(1) D112 by the 25th of the month following payment! -/
inductive Art169DeclarationMode where
  | monthlyRegularD112
  | quarterlySeparateMonthlyD112sArt147_4_22
  | rectifyingD112PerAffectedMonthArt169_3
  | regularD112InPaymentMonthArt169_3_2
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- One prior month affected by retroactive Art. 168(7)/(7^2)/(10) payments under Art. 169(3)/(3^2). -/
structure Art169AffectedPeriod where
  refYear : Nat
  refMonth : Nat
deriving DecidableEq, Repr

/-- Deduplicate `(refYear, refMonth)` affected periods for Art. 169(3). -/
private def dedupArt169Periods : List Art169AffectedPeriod → List Art169AffectedPeriod
  | [] => []
  | h :: t =>
      let rest := dedupArt169Periods t
      if rest.any (fun p => p.refYear == h.refYear && p.refMonth == h.refMonth) then rest
      else h :: rest

/-- Outcome status for `evalArt169CassD112FilingAndDeadlineForCoveredYear`. -/
inductive Art169FilingStatus where
  | determined
  | determinedNominalOnlyOutsideCalendarRange
  | outsideArt169ScopeNoCassDue
  | outsideThirdPartyScopeUnrelated
  | beforeProvisionEffectiveDate
  | beforeFiscalCode2016EffectiveDate
  | outsideSupportedHistoricalPeriod
  | unresolvedDirectThirdPartyNoAgreement
  | invalidElectionByIneligibleEmployer
  | needsCassDueConfirmation
  | needsForeignEmployerPresenceCheck
  | needsAgreementConfirmation
  | needsEmployerElectionConfirmation
  | needsQuarterlyQualificationArt147_4
  | needsPayerCategoryArt169
  | needsAnofmBenefitKindCheck
  | invalidPayerCategoryForScenario
  | incompatibleScenarioInputs
  | invalidAffectedPeriods
  | invalidFutureReferencePeriod
  | invalidReferenceMonth
deriving DecidableEq, Repr

/-- Inputs for `evalArt169CassD112FilingAndDeadlineForCoveredYear` (`Art. 169(1), (1^1), (3), (3^2), (4)`). -/
structure Art169FilingFacts where
  scenario : Art169FilingScenario
  referenceOrPaymentYear : Nat
  referenceOrPaymentMonth : Nat
  cassDueAndQualifyingBasisConfirmed : Option Bool
  thirdPartyItem : Art168ThirdPartyItemKind
  thirdPartyRelationship : Art168ThirdPartyRelationship
  employerResidency : Art168EmployerResidencyKind
  foreignEmployerHasRoPresence : Option Bool
  agreementWithForeignEmployer : Option Bool
  employerElectsThirdPartyCass : Option Bool
  qualifiesQuarterlyArt80_2Confirmed : Option Bool
  payerCategoryArt153 : Option Art153EntityCategory := none
  affectedPeriods : List Art169AffectedPeriod
  anofmBenefitKind : Option Art153AnofmBenefitKind := none
deriving DecidableEq, Repr

/-- Result for `evalArt169CassD112FilingAndDeadlineForCoveredYear`. -/
structure Art169FilingResult where
  status : Art169FilingStatus
  liableD112Filer : Art168LiableParty
  declarationMode : Art169DeclarationMode
  distinctAffectedMonthsCount : Option Nat
  art147_4_To_22AppliesMutatisMutandis : Art153CassTriStatus
  nominalDueDay : Option Day
  adjustedDueDay : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art169FilingMissingFacts (f : Art169FilingFacts)
    (st : Art169FilingStatus) : List FactKey :=
  match st with
  | .needsCassDueConfirmation =>
      if f.cassDueAndQualifyingBasisConfirmed.isNone
      then [.inputFact "f_cass_due_and_qualifying_basis_confirmed" []] else []
  | .needsForeignEmployerPresenceCheck =>
      if f.foreignEmployerHasRoPresence.isNone
      then [.inputFact "f_foreign_employer_has_ro_presence" []] else []
  | .needsAgreementConfirmation =>
      if f.agreementWithForeignEmployer.isNone
      then [.inputFact "f_agreement_with_foreign_employer" []] else []
  | .needsEmployerElectionConfirmation =>
      if f.employerElectsThirdPartyCass.isNone
      then [.inputFact "f_employer_elects_third_party_cass" []] else []
  | .needsQuarterlyQualificationArt147_4 =>
      if f.qualifiesQuarterlyArt80_2Confirmed.isNone
      then [.inputFact "f_qualifies_quarterly_art80_2_confirmed" []] else []
  | .needsPayerCategoryArt169 =>
      if f.payerCategoryArt153.isNone
      then [.inputFact "f_payer_category_art153" []] else []
  | .needsAnofmBenefitKindCheck =>
      if f.anofmBenefitKind.isNone
      then [.inputFact "f_anofm_benefit_kind" []] else []
  | _ => []

/-- Art. 169(1), (1^1), (3), (3^2), (4): Determine CASS D112 filing party, declaration mode (regular monthly,
    quarterly under Art. 169(4) -> Art. 147(4)-(22), per-month rectifying D112 under Art. 169(3), or payment-month
    Art. 169(1) D112 under Art. 169(3^2)), third-party transitions (Jan 2021 `(2^1)`, Mar 2021 OUG 13/2021 `(2^1)(b)`,
    Oct 2021 OG 8/2021 `(2^2)`, Jan 2024 OUG 115/2023 `(2^3)`), and CPF Art. 75 / Art. 155(2) 25th due dates. -/
def evalArt169CassD112FilingAndDeadlineForCoveredYear (f : Art169FilingFacts) : Art169FilingResult :=
  let noRes (st : Art169FilingStatus) (notApp : Bool := false) : Art169FilingResult := {
    status := st
    liableD112Filer := if notApp then .notApplicable else .unresolved
    declarationMode := if notApp then .notApplicable else .unresolved
    distinctAffectedMonthsCount := none
    art147_4_To_22AppliesMutatisMutandis := if notApp then .notApplicable else .unresolved
    nominalDueDay := none
    adjustedDueDay := none
    missingFacts := art169FilingMissingFacts f st
  }
  let okRes (filer : Art168LiableParty) (mode : Art169DeclarationMode) (cntOpt : Option Nat)
      (dueY dueM : Nat) (nomDay : Day) : Art169FilingResult :=
    let adj := adjustedDue25 dueY dueM
    let st : Art169FilingStatus :=
      match adj with
      | some _ => .determined
      | none => .determinedNominalOnlyOutsideCalendarRange
    {
      status := st
      liableD112Filer := filer
      declarationMode := mode
      distinctAffectedMonthsCount := cntOpt
      art147_4_To_22AppliesMutatisMutandis := .yes
      nominalDueDay := some nomDay
      adjustedDueDay := adj
      missingFacts := []
    }
  let isQuarterly : Bool := f.scenario == .quarterlyCrossAppliedArt169_4
  match nominalDue25 f.referenceOrPaymentYear f.referenceOrPaymentMonth isQuarterly with
  | none => noRes .invalidReferenceMonth
  | some (dueY, dueM, nomDay) =>
      if f.referenceOrPaymentYear < 2016 then
        noRes .beforeFiscalCode2016EffectiveDate
      else
        let ym : Nat := f.referenceOrPaymentYear * 12 + f.referenceOrPaymentMonth
        let isTp : Bool :=
          f.scenario == .thirdPartyViaRoEmployerArt169_1_1_a ||
          f.scenario == .thirdPartyDirectByRoPayerArt169_1_1_b ||
          f.scenario == .thirdPartyDirectByNonResidentPayerArt169_1_1_c
        -- Finding 6: Reject contradictory scenario / residency / third-party / payer inputs BEFORE
        -- evaluating `cassDueAndQualifyingBasisConfirmed` (`who-1-11`, `tp-nodirect-7`, `tp-2-5-0`, `who-9-8/9/12`)!
        let scenarioPayerMismatch : Bool :=
          match f.scenario, f.payerCategoryArt153 with
          | .monthlyEmployerOrPayerArt169_1_a, none => false
          | .monthlyEmployerOrPayerArt169_1_a, some .employerOrAssimilatedLitF
          | .monthlyEmployerOrPayerArt169_1_a, some .legalEntityEmployerSuspendedStaffLitF1
          | .monthlyEmployerOrPayerArt169_1_a, some .otherPensionPayerLitF3
          | .monthlyEmployerOrPayerArt169_1_a, some .cnppOrSectoralPensionHouseLitF7
          | .monthlyEmployerOrPayerArt169_1_a, some .anpisAdoptionChildcareVmiLitF8
          | .monthlyEmployerOrPayerArt169_1_a, some .specialRightsSixActsPayerLitF9 => false
          | .monthlyEmployerOrPayerArt169_1_a, some _ => true
          | .monthlyInstitutionArt169_1_a1_Anofm, none
          | .monthlyInstitutionArt169_1_a1_Anofm, some .anofmUnemploymentOrSicknessLitF4 => false
          | .monthlyInstitutionArt169_1_a1_Anofm, some _ => true
          | .monthlyInstitutionArt169_1_a1_CnasMedLeave, none
          | .monthlyInstitutionArt169_1_a1_CnasMedLeave, some .cnasMedicalLeaveLitF5 => false
          | .monthlyInstitutionArt169_1_a1_CnasMedLeave, some _ => true
          | .monthlyInstitutionArt169_1_a1_SendingUnit, none
          | .monthlyInstitutionArt169_1_a1_SendingUnit, some .sendingUnitPermanentMissionLitF6 => false
          | .monthlyInstitutionArt169_1_a1_SendingUnit, some _ => true
          | .monthlyNonEuEmployeeArt169_1_b, none => false
          | .monthlyNonEuEmployeeArt169_1_b, some cat => !cat.isIndividual
          | .thirdPartyViaRoEmployerArt169_1_1_a, none
          | .thirdPartyViaRoEmployerArt169_1_1_a, some .employerOrAssimilatedLitF
          | .thirdPartyViaRoEmployerArt169_1_1_a, some .legalEntityEmployerSuspendedStaffLitF1 => false
          | .thirdPartyViaRoEmployerArt169_1_1_a, some _ => true
          | .thirdPartyDirectByRoPayerArt169_1_1_b, none
          | .thirdPartyDirectByRoPayerArt169_1_1_b, some .employerOrAssimilatedLitF
          | .thirdPartyDirectByRoPayerArt169_1_1_b, some .legalEntityEmployerSuspendedStaffLitF1 => false
          | .thirdPartyDirectByRoPayerArt169_1_1_b, some cat => !cat.isIndividual
          | .thirdPartyDirectByNonResidentPayerArt169_1_1_c, none
          | .thirdPartyDirectByNonResidentPayerArt169_1_1_c, some .employerOrAssimilatedLitF
          | .thirdPartyDirectByNonResidentPayerArt169_1_1_c, some .legalEntityEmployerSuspendedStaffLitF1 => false
          | .thirdPartyDirectByNonResidentPayerArt169_1_1_c, some cat => !cat.isIndividual
          | .retroactiveSalaryRectifyingArt169_3, none
          | .retroactiveSalaryRectifyingArt169_3, some .employerOrAssimilatedLitF
          | .retroactiveSalaryRectifyingArt169_3, some .legalEntityEmployerSuspendedStaffLitF1 => false
          | .retroactiveSalaryRectifyingArt169_3, some _ => true
          | .retroactivePensionOrBenefitArt169_3_2, none
          | .retroactivePensionOrBenefitArt169_3_2, some .otherPensionPayerLitF3
          | .retroactivePensionOrBenefitArt169_3_2, some .cnppOrSectoralPensionHouseLitF7
          | .retroactivePensionOrBenefitArt169_3_2, some .anofmUnemploymentOrSicknessLitF4
          | .retroactivePensionOrBenefitArt169_3_2, some .anpisAdoptionChildcareVmiLitF8 => false
          | .retroactivePensionOrBenefitArt169_3_2, some _ => true
          | .quarterlyCrossAppliedArt169_4, none
          | .quarterlyCrossAppliedArt169_4, some .employerOrAssimilatedLitF
          | .quarterlyCrossAppliedArt169_4, some .legalEntityEmployerSuspendedStaffLitF1 => false
          | .quarterlyCrossAppliedArt169_4, some _ => true
        let tpInputMismatch : Bool :=
          if isTp then
            f.thirdPartyItem == .notThirdParty || f.thirdPartyRelationship == .notApplicableDirectPay
          else
            f.thirdPartyItem != .notThirdParty || f.thirdPartyRelationship != .notApplicableDirectPay
        -- Finding 3 (`res1-0-True`, `tp-1-5-0`, `res1-1-True`) & Finding 4 (`back1-3`):
        -- Require exact employer residency categories (`Art. 168(2^1)(a)` = strictly Romanian resident;
        -- `Art. 169(1)(b)` = strictly non-EU/non-treaty foreign employer) and reject `medicalLeaveOug158` under
        -- `Art. 169(3^2)` (outside Art. 168(10)'s list) BEFORE accepting `cassDueAndQualifyingBasisConfirmed`!
        let residencyMismatch : Bool :=
          match f.scenario with
          | .thirdPartyViaRoEmployerArt169_1_1_a =>
              f.employerResidency != .romanianResidentEmployer
          | .thirdPartyDirectByRoPayerArt169_1_1_b
          | .thirdPartyDirectByNonResidentPayerArt169_1_1_c
          | .retroactiveSalaryRectifyingArt169_3
          | .quarterlyCrossAppliedArt169_4 =>
              f.employerResidency == .notApplicableInstitutionalPayer
          | .monthlyNonEuEmployeeArt169_1_b =>
              f.employerResidency != .foreignNonEuNonTreatyEmployer
          | .monthlyEmployerOrPayerArt169_1_a =>
              match f.payerCategoryArt153 with
              | some .employerOrAssimilatedLitF | some .legalEntityEmployerSuspendedStaffLitF1 =>
                  f.employerResidency == .notApplicableInstitutionalPayer
              | _ => false
          | _ => false
        let benefitKindMismatch : Bool :=
          f.scenario == .retroactivePensionOrBenefitArt169_3_2 &&
          f.anofmBenefitKind == some .medicalLeaveOug158
        if scenarioPayerMismatch then
          noRes .invalidPayerCategoryForScenario
        else if tpInputMismatch || residencyMismatch || benefitKindMismatch then
          noRes .incompatibleScenarioInputs
        -- Finding 5: Shared statutory commencement gates across Art. 153 & Art. 169 (`fil-11-2025-7`, `anofm-2023-12`)!
        else if f.scenario == .monthlyEmployerOrPayerArt169_1_a &&
                match f.payerCategoryArt153 with
                | some cat => !payerCategoryInEffectiveWindow cat f.referenceOrPaymentYear f.referenceOrPaymentMonth
                | none => false then
          noRes .beforeProvisionEffectiveDate true
        else if f.scenario == .monthlyInstitutionArt169_1_a1_Anofm && ym < 2024 * 12 + 1 then -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 112 (Art. 169(1^1))
          noRes .beforeProvisionEffectiveDate true
        else if f.scenario == .monthlyInstitutionArt169_1_a1_Anofm && ym < 2025 * 12 + 8 && -- statutory-date: Legea nr. 141/2025 Art. II pct. 31, Art. VII(1)(e) (Art. 169(1))
                f.anofmBenefitKind == some .unemploymentAllowanceLaw76 then
          noRes .beforeProvisionEffectiveDate true
        else if f.scenario == .monthlyInstitutionArt169_1_a1_CnasMedLeave && ym < 2024 * 12 + 1 then -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 112 (Art. 169(1^1))
          noRes .beforeProvisionEffectiveDate true
        else if f.scenario == .monthlyInstitutionArt169_1_a1_SendingUnit && ym < 2024 * 12 + 4 then -- statutory-date: OUG nr. 26/2024 Art. X pct. 6, Art. XVI (Art. 169(1))
          noRes .beforeProvisionEffectiveDate true
        else if isTp && f.thirdPartyItem == .thirdPartyEmploymentIncome && ym < 2024 * 12 + 1 then -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 112 (Art. 169(1^1))
          noRes .beforeProvisionEffectiveDate true
        else if isTp && ym < 2021 * 12 + 1 then
          noRes .beforeProvisionEffectiveDate true
        else if f.scenario == .thirdPartyDirectByRoPayerArt169_1_1_b &&
                f.employerResidency == .foreignEuOrTreatyEmployer &&
                f.thirdPartyRelationship == .employmentContract &&
                ym < 2021 * 12 + 3 then
          noRes .outsideSupportedHistoricalPeriod
        else if f.scenario == .thirdPartyDirectByNonResidentPayerArt169_1_1_c &&
                f.employerElectsThirdPartyCass == some true &&
                ym < 2021 * 12 + 10 then
          noRes .beforeProvisionEffectiveDate true
        else if isTp && f.thirdPartyRelationship == .unrelatedNoQualifyingBasis then
          noRes .outsideThirdPartyScopeUnrelated true
        else
          match f.cassDueAndQualifyingBasisConfirmed with
          | none => noRes .needsCassDueConfirmation
          | some false => noRes .outsideArt169ScopeNoCassDue true
          | some true =>
              match f.scenario with
              | .monthlyEmployerOrPayerArt169_1_a =>
                  -- Finding 5 (`who-missing-institution`): When institutional residency is indicated and
                  -- `payerCategoryArt153` is omitted, prompt via `needsPayerCategoryArt169` instead of assuming employer!
                  match f.payerCategoryArt153 with
                  | none =>
                      if f.employerResidency == .notApplicableInstitutionalPayer then
                        noRes .needsPayerCategoryArt169
                      else
                        okRes .employerOrAssimilatedPayer .monthlyRegularD112 none dueY dueM nomDay
                  | some .employerOrAssimilatedLitF | some .legalEntityEmployerSuspendedStaffLitF1 =>
                      okRes .employerOrAssimilatedPayer .monthlyRegularD112 none dueY dueM nomDay
                  | some .otherPensionPayerLitF3 | some .cnppOrSectoralPensionHouseLitF7 =>
                      okRes .pensionPayerArt153f3OrF7 .monthlyRegularD112 none dueY dueM nomDay
                  | some .anpisAdoptionChildcareVmiLitF8 =>
                      okRes .anpisArt153f8 .monthlyRegularD112 none dueY dueM nomDay
                  | some .specialRightsSixActsPayerLitF9 =>
                      okRes .specialRightsPayerArt153f9 .monthlyRegularD112 none dueY dueM nomDay
                  | some _ => noRes .invalidPayerCategoryForScenario
              | .monthlyInstitutionArt169_1_a1_Anofm =>
                  -- Finding 4 (`jobfile0-2025-8`, `jobfile1-2025-8`, `jobfile2-2025-8`): Require explicit
                  -- `anofmBenefitKind` BEFORE assigning a specific ANOFM unemployment vs medical-leave filer!
                  match f.anofmBenefitKind with
                  | none => noRes .needsAnofmBenefitKindCheck
                  | some .unemploymentAllowanceLaw76 =>
                      if ym < 2025 * 12 + 8 then noRes .beforeProvisionEffectiveDate true -- statutory-date: Legea nr. 141/2025 Art. II pct. 31, Art. VII(1)(e) (Art. 169(1))
                      else okRes .anofmUnemploymentPayerArt153f4 .monthlyRegularD112 none dueY dueM nomDay
                  | some .medicalLeaveOug158 =>
                      okRes .medicalLeavePayerArt153f4OrF5 .monthlyRegularD112 none dueY dueM nomDay
              | .monthlyInstitutionArt169_1_a1_CnasMedLeave =>
                  okRes .medicalLeavePayerArt153f4OrF5 .monthlyRegularD112 none dueY dueM nomDay
              | .monthlyInstitutionArt169_1_a1_SendingUnit =>
                  okRes .sendingUnitArt153f6 .monthlyRegularD112 none dueY dueM nomDay
              | .monthlyNonEuEmployeeArt169_1_b =>
                  okRes .individualEmployee .monthlyRegularD112 none dueY dueM nomDay
              | .thirdPartyViaRoEmployerArt169_1_1_a =>
                  okRes .employerOrAssimilatedPayer .monthlyRegularD112 none dueY dueM nomDay
              | .thirdPartyDirectByRoPayerArt169_1_1_b =>
                  if f.employerResidency == .foreignEuOrTreatyEmployer &&
                     f.thirdPartyRelationship == .employmentContract then
                    match f.foreignEmployerHasRoPresence with
                    | none => noRes .needsForeignEmployerPresenceCheck
                    | some true =>
                        okRes .romanianResidentThirdPartyPayer .monthlyRegularD112 none dueY dueM nomDay
                    | some false =>
                        match f.agreementWithForeignEmployer with
                        | none => noRes .needsAgreementConfirmation
                        | some true =>
                            okRes .individualEmployee .monthlyRegularD112 none dueY dueM nomDay
                        | some false => noRes .unresolvedDirectThirdPartyNoAgreement
                  else
                    okRes .romanianResidentThirdPartyPayer .monthlyRegularD112 none dueY dueM nomDay
              | .thirdPartyDirectByNonResidentPayerArt169_1_1_c =>
                  let eligible : Bool :=
                    f.employerResidency == .romanianResidentEmployer ||
                    f.employerResidency == .foreignEuOrTreatyEmployer
                  if !eligible then
                    match f.employerElectsThirdPartyCass with
                    | some true => noRes .invalidElectionByIneligibleEmployer
                    | _ => okRes .individualEmployee .monthlyRegularD112 none dueY dueM nomDay
                  else if ym < 2021 * 12 + 10 then
                    okRes .individualEmployee .monthlyRegularD112 none dueY dueM nomDay
                  else
                    match f.employerElectsThirdPartyCass with
                    | none => noRes .needsEmployerElectionConfirmation
                    | some true => okRes .employerOrAssimilatedPayer .monthlyRegularD112 none dueY dueM nomDay
                    | some false => okRes .individualEmployee .monthlyRegularD112 none dueY dueM nomDay
              | .retroactiveSalaryRectifyingArt169_3 =>
                  let validShape : Bool :=
                    !f.affectedPeriods.isEmpty &&
                    f.affectedPeriods.all (fun p => 1 ≤ p.refMonth && p.refMonth ≤ 12 && p.refYear ≥ 2016)
                  if !validShape then
                    noRes .invalidAffectedPeriods
                  else if !f.affectedPeriods.all (fun p => p.refYear * 12 + p.refMonth ≤ ym) then
                    noRes .invalidFutureReferencePeriod
                  else
                    let distinct := dedupArt169Periods f.affectedPeriods
                    okRes .employerOrAssimilatedPayer .rectifyingD112PerAffectedMonthArt169_3
                      (some distinct.length) dueY dueM nomDay
              | .retroactivePensionOrBenefitArt169_3_2 =>
                  -- Finding 6 (`who-9-8`, `who-9-9`, `who-9-12`, `retro-anpis-july`):
                  -- Art. 169(3^2) covers ONLY Art. 168(7^2) pensions (f^3, f^7) and Art. 168(10) benefits
                  -- (f^4 ANOFM unemployment, f^8 ANPIS childcare/adoption/VMI), validating EVERY affected
                  -- entitlement period against the statutory effective window!
                  let validShape : Bool :=
                    !f.affectedPeriods.isEmpty &&
                    f.affectedPeriods.all (fun p => 1 ≤ p.refMonth && p.refMonth ≤ 12 && p.refYear ≥ 2016)
                  if !validShape then
                    noRes .invalidAffectedPeriods
                  else if !f.affectedPeriods.all (fun p => p.refYear * 12 + p.refMonth ≤ ym) then
                    noRes .invalidFutureReferencePeriod
                  else
                    match f.payerCategoryArt153 with
                    | none => noRes .needsPayerCategoryArt169
                    | some cat =>
                        match cat with
                        | .otherPensionPayerLitF3 | .cnppOrSectoralPensionHouseLitF7 =>
                            -- Align with Art168 (isSupportedArt168RetroPeriod / isPeriodExemptArt168Retro):
                            -- refer genuinely unmodeled 2022 (OUG 130/2021 & CCR Dec. 650/2022), skip known
                            -- statutorily exempt months (before Aug 2025) when filtering, preserve qualifying
                            -- months (e.g. Aug 2025 alongside Jul 2025), and keep all-exempt inputs from
                            -- generating a positive filing!
                            let hasUnmodeled : Bool :=
                              f.affectedPeriods.any (fun p => p.refYear == 2022)
                            if hasUnmodeled then
                              noRes .outsideSupportedHistoricalPeriod
                            else
                              let qualifying := f.affectedPeriods.filter (fun p =>
                                isPensionCassApplicableOn (ymd p.refYear p.refMonth 1) ||
                                p.refYear * 12 + p.refMonth ≤ 2017 * 12 + 1)
                              if qualifying.isEmpty then
                                noRes .outsideArt169ScopeNoCassDue true
                              else
                                let distinct := dedupArt169Periods qualifying
                                okRes .pensionPayerArt153f3OrF7 .regularD112InPaymentMonthArt169_3_2
                                  (some distinct.length) dueY dueM nomDay
                        | .anofmUnemploymentOrSicknessLitF4 =>
                            -- Finding 1 (`back2-2`): Preserve qualifying >= 2025-08 months in mixed arrears,
                            -- returning `beforeProvisionEffectiveDate` ONLY when ALL affected months are pre-Aug 2025!
                            let qualifying := f.affectedPeriods.filter (fun p => p.refYear * 12 + p.refMonth ≥ 2025 * 12 + 8) -- statutory-date: Legea nr. 141/2025 Art. II pct. 32, Art. VII(1)(e) (Art. 169(3^2))
                            if qualifying.isEmpty then
                              noRes .beforeProvisionEffectiveDate true
                            else
                              let distinct := dedupArt169Periods qualifying
                              okRes .anofmUnemploymentPayerArt153f4 .regularD112InPaymentMonthArt169_3_2
                                (some distinct.length) dueY dueM nomDay
                        | .anpisAdoptionChildcareVmiLitF8 =>
                            -- Finding 1 (`f8back-2`): Preserve qualifying >= 2025-08 months in mixed arrears,
                            -- returning `beforeProvisionEffectiveDate` ONLY when ALL affected months are pre-Aug 2025!
                            let qualifying := f.affectedPeriods.filter (fun p => p.refYear * 12 + p.refMonth ≥ 2025 * 12 + 8) -- statutory-date: Legea nr. 141/2025 Art. II pct. 32, Art. VII(1)(e) (Art. 169(3^2))
                            if qualifying.isEmpty then
                              noRes .beforeProvisionEffectiveDate true
                            else
                              let distinct := dedupArt169Periods qualifying
                              okRes .anpisArt153f8 .regularD112InPaymentMonthArt169_3_2
                                (some distinct.length) dueY dueM nomDay
                        | _ => noRes .invalidPayerCategoryForScenario
              | .quarterlyCrossAppliedArt169_4 =>
                  match f.qualifiesQuarterlyArt80_2Confirmed with
                  | none => noRes .needsQuarterlyQualificationArt147_4
                  | some false =>
                      match nominalDue25 f.referenceOrPaymentYear f.referenceOrPaymentMonth false with
                      | none => noRes .invalidReferenceMonth
                      | some (mY, mM, mNom) =>
                          okRes .employerOrAssimilatedPayer .monthlyRegularD112 none mY mM mNom
                  | some true =>
                      okRes .employerOrAssimilatedPayer .quarterlySeparateMonthlyD112sArt147_4_22
                        none dueY dueM nomDay

/-!
## 6. Art. 170(1), (4), (5) — Independent Activity Base (72 MW, No Loss Netting) & Pooled Non-Salary Base (Art. 93/105 Exclusions)
-/

/-- One independent activity source under Art. 170(1) (`Art. 155(1)(b)`). Losses (`≤ 0`) are excluded per Art. 118. -/
structure Art170IndependentSourceItem where
  netOrGrossOrNormBani : Int
deriving DecidableEq, Repr

/-- Outcome status for `evalArt170AnnualCassBaseComposition`. -/
inductive Art170BaseStatus where
  | calculated
  | needsIpSalaryOrPensionExemptionCheck
  | invalidZeroMinimumWage
deriving DecidableEq, Repr

/-- Inputs for `evalArt170AnnualCassBaseComposition` (`Art. 170(1), (4), (5)` — keeping protected `(2),(3)` intact). -/
structure Art170BaseCompositionFacts where
  incomeYear : Nat
  jan1MinimumWageBani : Option Nat
  independentSources : List Art170IndependentSourceItem
  litA_ipNetAfterForfaitOrRealBani : Nat
  hasSalaryOrPensionArt154_1_h1 : Option Bool
  litB_assocDistributedNetArt125Bani : Nat
  litC_rentalNetArt84_85Bani : Nat
  litD_investmentGainsAndNetInterestBani : Nat
  litD_paidNetDividendsPost2018Bani : Nat
  litD_pre2018DistributedDividendsBani : Nat
  litE_agricultureNetOrNormArt104_106Bani : Nat
  litF_otherSourcesTaxableArt114_116Bani : Nat
  art93NonTaxableInvestmentBani : Nat
  art105NonTaxableAgricultureBani : Nat
deriving DecidableEq, Repr

/-- Result for `evalArt170AnnualCassBaseComposition`. -/
structure Art170BaseCompositionResult where
  status : Art170BaseStatus
  bucketAPositiveSourcesSumBani : Option Nat
  bucketAExcludedLossesArt118Bani : Option Nat
  bucketACappedBaseBani : Option Nat
  bucketAReachedCap : Art153CassTriStatus
  bucketBQualifyingCumulatedBani : Option Nat
  bucketBExcludedArt93And105Bani : Option Nat
  bucketBExcludedPre2018DividendsBani : Option Nat
  bucketBExcludedIpArt154_1_h1Bani : Option Nat
  bucketBThresholdBandMinimumWage : Option Nat
  bucketBAnnualCassBaseBani : Option Nat
  bucketBAnnualCassExactBani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Art. 170(1), (4), (5) at a given January minimum wage and a given ceiling in minimum wages. Computes both:
    - Bucket A (`Art. 170(1)`): sums strictly positive independent activity sources while excluding annual
      fiscal losses (`Art. 118`), capped at the ceiling;
    - Bucket B (`Art. 170(4)-(5)`): aggregates all six statutory letters `a)-f)` (excluding Art. 154(1)(h^1)
      salaried/pensioner IP, pre-2018 dividends, AND Art. 93 / Art. 105 non-taxable income under Art. 170(5))
      into the `0 / 6 / 12 / 24 MW` annual CASS base and 10% exact CASS. -/
def evalArt170AnnualCassBaseCompositionAtJanuaryWage (jan1MinimumWageBani ceilingInMinimumWages : Nat)
    (f : Art170BaseCompositionFacts) : Art170BaseCompositionResult :=
  let noRes (st : Art170BaseStatus) : Art170BaseCompositionResult := {
    status := st
    bucketAPositiveSourcesSumBani := none
    bucketAExcludedLossesArt118Bani := none
    bucketACappedBaseBani := none
    bucketAReachedCap := .unresolved
    bucketBQualifyingCumulatedBani := none
    bucketBExcludedArt93And105Bani := none
    bucketBExcludedPre2018DividendsBani := none
    bucketBExcludedIpArt154_1_h1Bani := none
    bucketBThresholdBandMinimumWage := none
    bucketBAnnualCassBaseBani := none
    bucketBAnnualCassExactBani := none
    missingFacts := match st with
      | .needsIpSalaryOrPensionExemptionCheck =>
          if f.hasSalaryOrPensionArt154_1_h1.isNone
          then [.inputFact "f_has_salary_or_pension_art154_1_h1" []] else []
      | _ => []
  }
  if jan1MinimumWageBani == 0 then
    noRes .invalidZeroMinimumWage
  else if f.litA_ipNetAfterForfaitOrRealBani > 0 && f.hasSalaryOrPensionArt154_1_h1.isNone then
    noRes .needsIpSalaryOrPensionExemptionCheck
  else
    -- Bucket A (Art. 170(1)): exclude Art. 118 losses (<= 0), cap at the ceiling; N3: reached cap uses `≥`!
    let posSumA : Nat :=
      f.independentSources.foldl
        (fun acc s => if s.netOrGrossOrNormBani > 0 then acc + s.netOrGrossOrNormBani.toNat else acc) 0
    let lossSumA : Nat :=
      f.independentSources.foldl
        (fun acc s => if s.netOrGrossOrNormBani < 0 then acc + (-s.netOrGrossOrNormBani).toNat else acc) 0
    let cap : Nat := ceilingInMinimumWages * jan1MinimumWageBani
    let cappedA : Nat := min posSumA cap
    let hitCap : Bool := posSumA ≥ cap
    -- Bucket B (Art. 170(4)-(5)): exclude Art. 93/105 non-taxable, pre-2018 dividends, and Art. 154(1)(h^1) IP
    let ipExempt : Bool := f.hasSalaryOrPensionArt154_1_h1 == some true
    let includedIp : Nat := if ipExempt then 0 else f.litA_ipNetAfterForfaitOrRealBani
    let excludedIp : Nat := if ipExempt then f.litA_ipNetAfterForfaitOrRealBani else 0
    let excluded93_105 : Nat := f.art93NonTaxableInvestmentBani + f.art105NonTaxableAgricultureBani
    let qualB : Nat :=
      includedIp +
      f.litB_assocDistributedNetArt125Bani +
      f.litC_rentalNetArt84_85Bani +
      f.litD_investmentGainsAndNetInterestBani +
      f.litD_paidNetDividendsPost2018Bani +
      f.litE_agricultureNetOrNormArt104_106Bani +
      f.litF_otherSourcesTaxableArt114_116Bani
    let mw6 : Nat := 6 * jan1MinimumWageBani
    let mw12 : Nat := 12 * jan1MinimumWageBani
    let mw24 : Nat := 24 * jan1MinimumWageBani
    let bandMw : Nat :=
      if mw24 ≤ qualB then 24
      else if mw12 ≤ qualB then 12
      else if mw6 ≤ qualB then 6
      else 0
    let baseB : Nat := bandMw * jan1MinimumWageBani
    let cassB : Rat := art168StandardCassRate.exactBani (baseB : Bani)
    {
      status := .calculated
      bucketAPositiveSourcesSumBani := some posSumA
      bucketAExcludedLossesArt118Bani := some lossSumA
      bucketACappedBaseBani := some cappedA
      bucketAReachedCap := if hitCap then .yes else .no
      bucketBQualifyingCumulatedBani := some qualB
      bucketBExcludedArt93And105Bani := some excluded93_105
      bucketBExcludedPre2018DividendsBani := some f.litD_pre2018DistributedDividendsBani
      bucketBExcludedIpArt154_1_h1Bani := some excludedIp
      bucketBThresholdBandMinimumWage := some bandMw
      bucketBAnnualCassBaseBani := some baseB
      bucketBAnnualCassExactBani := some cassB
      missingFacts := []
    }

/-- Art. 170(1), (4), (5) for an income year, with the ceiling of that year from the schedule
    `cassCeilingInMinimumWages` (60 minimum wages for income of 2025, 72 from income of 2026,
    `Legea 239/2025 Art. XII pct. 19`, `Art. XIII alin. (2) lit. b)`) and the minimum wage in force on
    1 January of that year (`Art. 135^1(3)`). A wage the user gives counts only for a year whose wage is
    not published. An income year before the schedules start is blocked with `beforeCoverage`. -/
def evalArt170AnnualCassBaseComposition (f : Art170BaseCompositionFacts) : Verdict Art170BaseCompositionResult :=
  let jan1 : Day := ymd (f.incomeYear : Int) 1 1
  (RoFiscal.Parameters.Income.cassCeilingInMinimumWages.eval jan1).bind fun ceiling =>
    (RoFiscal.Parameters.Payroll.minimumGrossWage.evalOr f.jan1MinimumWageBani jan1).map fun wage =>
      evalArt170AnnualCassBaseCompositionAtJanuaryWage wage ceiling f

/-!
## 7. Arts. 180(1), (3), (4), (5), 182 & 183(1)-(2) — Optional CASS, Two-Tranche Payment & Death Cessation
-/

/-- Eligible applicant category under Art. 180(1) (`lit. a)-d)`) or dependant under Art. 182^1 (for Art. 183(1)). -/
inductive Art180OptionCategory where
  | startsIndependentOrPriorLossOrZeroLitA
  | earnsArt155CtoHLitB
  | noArt155IncomeLitC
  | earnsIncomeWithoutCassLitD
  | dependantInsuredArt182_1
deriving DecidableEq, Repr

/-- Static statutory reference note for Art. 183(2) ex officio recalculation procedure (OPANAF). -/
inductive Art183ProcedureNote where
  | exOfficioByAnafProcedureApprovedByOpanaf
deriving DecidableEq, Repr

/-- Outcome status for `evalArt180To183OptionalCassAndDeathCessation`. -/
inductive Art180To183Status where
  | calculated
  | calculatedNominalOnlyOutsideCalendarRange
  | proratedOnDeathExOfficioArt183
  | ineligibleSportsContractLitA
  | ineligibleAlreadyArt154ExemptLitC
  | art183_1NotApplicableToArt180_1_a
  | optionFilingOutsideElectionYear
  | incompatibleCategoryAndIncomeFacts
  | incompatibleDeathFacts
  | needsSportsContractCheck
  | needsArt154ExemptionAtElectionCheck
  | needsDeathStatusCheck
  | needsInsuredMonthsPrecedingDeath
  | invalidInsuredMonthsCount
  | invalidZeroMinimumWage
deriving DecidableEq, Repr

/-- Inputs for `evalArt180To183OptionalCassAndDeathCessation` (`Arts. 180(1)-(5), 182, 183(1)-(2)`). -/
structure Art180To183Facts where
  category : Art180OptionCategory
  optionYear : Nat
  optionFilingDay : Day
  jan1MinimumWageBani : Option Nat
  isSportsContractLaw69 : Option Bool
  exemptUnderArt154AtElection : Option Bool
  realizesArt155BtoHInYear : Option Bool
  laterExemptUnderArt154InSameYear : Option Bool
  insuredPersonDiedInInsuredPeriod : Option Bool
  insuredMonthsPrecedingDeathMonth : Option Nat
  cassAmountActuallyPaidBani : Option Nat := none
deriving DecidableEq, Repr

/-- Result for `evalArt180To183OptionalCassAndDeathCessation`. -/
structure Art180To183Result where
  status : Art180To183Status
  eligibleToOptArt180_1 : Art153CassTriStatus
  mustDeclareInD212AnytimeInYearArt180_3 : Art153CassTriStatus
  art174Or174_1AnnualRulesApplyArt180_4 : Art153CassTriStatus
  recalculatedForLaterArt154ExemptionArt180_5 : Art153CassTriStatus
  exOfficioDeathRecalculationArt183_2 : Art153CassTriStatus
  fullAnnualCassBase6MinimumWageBani : Option Nat
  effectiveCassDueExactBani : Option Rat
  tranche1DueAtFiling25PctExactBani : Option Rat
  tranche2DueByMay25NextYear75PctExactBani : Option Rat
  assessmentReductionOnDeathExactBani : Option Rat
  remainingPayableAfterDeathAndPaymentsExactBani : Option Rat
  excessPaidBeforeCpfOffsetsExactBani : Option Rat
  tranche1DueDay : Option Day
  tranche2NominalDueDay : Option Day
  tranche2AdjustedDueDay : Option Day
  /-- The one payment deadline of an option exercised by 31 July 2025 (`Art. 220^8(3)`). -/
  paymentDueDayArt220_8_3 : Option Day
  art183_2ProcedureNote : Art183ProcedureNote
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art180To183MissingFacts (f : Art180To183Facts) (st : Art180To183Status)
    (art174Flag recalc180_5 : Art153CassTriStatus) : List FactKey :=
  match st with
  | .needsSportsContractCheck =>
      if f.isSportsContractLaw69.isNone then [.inputFact "f_is_sports_contract_law69" []] else []
  | .needsArt154ExemptionAtElectionCheck =>
      if f.exemptUnderArt154AtElection.isNone then [.inputFact "f_exempt_under_art154_at_election" []] else []
  | .needsDeathStatusCheck =>
      if f.insuredPersonDiedInInsuredPeriod.isNone then [.inputFact "f_insured_person_died_in_insured_period" []] else []
  | .needsInsuredMonthsPrecedingDeath =>
      if f.insuredMonthsPrecedingDeathMonth.isNone then [.inputFact "f_insured_months_preceding_death_month" []] else []
  | .calculated | .calculatedNominalOnlyOutsideCalendarRange | .proratedOnDeathExOfficioArt183 =>
      (if art174Flag == .unresolved && f.realizesArt155BtoHInYear.isNone
       then [.inputFact "f_realizes_art155_bto_h_in_year" []] else []) ++
      (if recalc180_5 == .unresolved && f.laterExemptUnderArt154InSameYear.isNone
       then [.inputFact "f_later_exempt_under_art154_in_same_year" []] else [])
  | _ => []

/-- Law 141/2025 effective date (`2025-08-01`) for Art. 182's 25%/75% two-tranche optional CASS payment schedule. -/
private def art182Law141EffDay : Day := ymd 2025 8 1

/-- `Art. 220^8(3)`: for an option exercised "până la data de 31 iulie 2025 inclusiv", "termenul de plată
    este cel în vigoare la data exercitării opțiunii, respectiv 25 mai 2026". -/
private def art220_8_3PaymentDay : Day := ymd 2026 5 25

/-- Arts. 180(1)-(5), 182 & 183(1)-(2): Validate optional CASS eligibility (excluding Law 69/2000 sports contracts
    on `lit. a)` and already Art. 154(1)-exempt persons on `lit. c)`), verify D212 filing anytime within `optionYear`
    (`Art. 180(3)`), enforce `Art. 174/174^1` coordination on `Art. 155(1)(b)-(h)` income (`Art. 180(4)`, deriving
    it automatically on `lit. b)` and rejecting contradictory `some false`), preserve unchanged liability on
    subsequent same-year `Art. 154(1)` exemption (`Art. 180(5)`), preserve the original Art. 182 `25%` / `75%`
    schedule (`25%` at filing + `75%` by 25 May of `optionYear + 1` from 1 Aug 2025 Law 141/2025), and prorate to
    months preceding death with ex officio ANAF recalculation for `Art. 180(1)(b)-(d)` and `Art. 182^1` dependants
    (`Art. 183`), reporting remaining payable and excess paid before CPF Art. 167/168 offsets ONLY when actual
    payments are supplied! -/
def evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage (jan1MinimumWageBani : Nat)
    (f : Art180To183Facts) : Art180To183Result :=
  let noRes (st : Art180To183Status) (elig : Art153CassTriStatus := .unresolved)
      (notApp : Bool := false) : Art180To183Result := {
    status := st
    eligibleToOptArt180_1 := elig
    mustDeclareInD212AnytimeInYearArt180_3 := if notApp then .notApplicable else .unresolved
    art174Or174_1AnnualRulesApplyArt180_4 := if notApp then .notApplicable else .unresolved
    recalculatedForLaterArt154ExemptionArt180_5 := if notApp then .notApplicable else .unresolved
    exOfficioDeathRecalculationArt183_2 := if notApp then .notApplicable else .unresolved
    fullAnnualCassBase6MinimumWageBani := none
    effectiveCassDueExactBani := none
    tranche1DueAtFiling25PctExactBani := none
    tranche2DueByMay25NextYear75PctExactBani := none
    assessmentReductionOnDeathExactBani := none
    remainingPayableAfterDeathAndPaymentsExactBani := none
    excessPaidBeforeCpfOffsetsExactBani := none
    tranche1DueDay := none
    tranche2NominalDueDay := none
    tranche2AdjustedDueDay := none
    paymentDueDayArt220_8_3 := none
    art183_2ProcedureNote := .exOfficioByAnafProcedureApprovedByOpanaf
    missingFacts := art180To183MissingFacts f st .unresolved .unresolved
  }
  if jan1MinimumWageBani == 0 then
    noRes .invalidZeroMinimumWage
  else
    let jan1 : Day := ymd (f.optionYear : Int) 1 1
    let dec31 : Day := ymd (f.optionYear : Int) 12 31
    if f.optionFilingDay < jan1 || f.optionFilingDay > dec31 then
      noRes .optionFilingOutsideElectionYear
    else
      -- Step 1: Check Art. 180(1) category eligibility
      let eligGate : Option (Art180To183Status × Art153CassTriStatus × Bool) :=
        match f.category with
        | .startsIndependentOrPriorLossOrZeroLitA =>
            match f.isSportsContractLaw69 with
            | none => some (.needsSportsContractCheck, .unresolved, false)
            | some true => some (.ineligibleSportsContractLitA, .no, true)
            | some false => none
        | .noArt155IncomeLitC =>
            match f.exemptUnderArt154AtElection with
            | none => some (.needsArt154ExemptionAtElectionCheck, .unresolved, false)
            | some true => some (.ineligibleAlreadyArt154ExemptLitC, .no, true)
            | some false => none
        | .earnsArt155CtoHLitB | .earnsIncomeWithoutCassLitD | .dependantInsuredArt182_1 => none
      match eligGate with
      | some (st, elig, na) => noRes st elig na
      | none =>
          -- Finding 8 (`b-false`): Art. 180(1)(b) explicitly applies to persons earning Art. 155(1)(c)-(h) income,
          -- which is a subset of Art. 155(1)(b)-(h); denying same-year b)-h) income contradicts the category!
          if f.category == .earnsArt155CtoHLitB && f.realizesArt155BtoHInYear == some false then
            noRes .incompatibleCategoryAndIncomeFacts
          else
            -- B1: Distinguish Art. 182^1 dependant filing from Art. 180(1)-(5) self-option!
            let isDependant : Bool := f.category == .dependantInsuredArt182_1
            let elig180 : Art153CassTriStatus := if isDependant then .notApplicable else .yes
            let decl180_3 : Art153CassTriStatus := if isDependant then .notApplicable else .yes
            let base6Mw : Nat := 6 * jan1MinimumWageBani
            let fullCass : Rat := art168StandardCassRate.exactBani (base6Mw : Bani)
            let t1Full : Rat := fullCass * ((25 : Rat) / (100 : Rat))
            let t2Full : Rat := fullCass * ((75 : Rat) / (100 : Rat))
            -- Finding 8 (`b-omitted`): For `earnsArt155CtoHLitB`, Art. 155(1)(c)-(h) income implies Art. 155(1)(b)-(h),
            -- so `art174Or174_1AnnualRulesApplyArt180_4 = .yes` even when `realizesArt155BtoHInYear` is omitted!
            let art174Flag : Art153CassTriStatus :=
              if isDependant then .notApplicable
              else if f.category == .earnsArt155CtoHLitB then .yes
              else
                match f.realizesArt155BtoHInYear with
                | some true => .yes
                | some false => .no
                | none => .unresolved
            let recalc180_5 : Art153CassTriStatus :=
              if isDependant then .notApplicable
              else
                match f.laterExemptUnderArt154InSameYear with
                | some true => .no   -- Art. 180(5): expressly NOT recalculated!
                | some false => .notApplicable
                | none => .unresolved -- N4: never map omitted fact to notApplicable!
            let nomMay25 : Day := ymd ((f.optionYear + 1 : Nat) : Int) 5 25
            let adjMay25 : Option Day :=
              match RoFiscal.Procedure.CpfBridge.d212AnnualDueDateVerdict (f.optionYear : Int) with
              | .value d => some d
              | _ => none
            -- Finding 7 (`death-2-2`, `late-death`): NEVER assume 25% was paid!
            -- Preserve original Art. 182 25%/75% instalments, report `assessmentReductionOnDeathExactBani` separately,
            -- and compute remaining payable & excess paid before CPF Art. 167/168 offsets ONLY from `cassAmountActuallyPaidBani`!
            let payRecon (eff : Rat) : Option Rat × Option Rat :=
              match f.cassAmountActuallyPaidBani with
              | none => (none, none)
              | some paid =>
                  let paidR : Rat := (paid : Rat)
                  let rem : Rat := if eff ≤ paidR then 0 else eff - paidR
                  let exc : Rat := if paidR ≤ eff then 0 else paidR - eff
                  (some rem, some exc)
            match f.insuredPersonDiedInInsuredPeriod with
            | none =>
                noRes .needsDeathStatusCheck elig180 false
            | some true =>
                if f.category == .startsIndependentOrPriorLossOrZeroLitA then
                  noRes .art183_1NotApplicableToArt180_1_a elig180 false
                else
                  match f.insuredMonthsPrecedingDeathMonth with
                  | none => noRes .needsInsuredMonthsPrecedingDeath elig180 false
                  | some m =>
                      if m > 11 then
                        noRes .invalidInsuredMonthsCount elig180 false
                      else
                        let prorated : Rat := fullCass * ((m : Rat) / (12 : Rat))
                        let reduction : Rat := fullCass - prorated
                        let (remOpt, excOpt) := payRecon prorated
                        {
                          status := .proratedOnDeathExOfficioArt183
                          eligibleToOptArt180_1 := elig180
                          mustDeclareInD212AnytimeInYearArt180_3 := decl180_3
                          art174Or174_1AnnualRulesApplyArt180_4 := art174Flag
                          recalculatedForLaterArt154ExemptionArt180_5 := recalc180_5
                          exOfficioDeathRecalculationArt183_2 := .yes
                          fullAnnualCassBase6MinimumWageBani := some base6Mw
                          effectiveCassDueExactBani := some prorated
                          tranche1DueAtFiling25PctExactBani :=
                            if f.optionFilingDay < art182Law141EffDay then none else some t1Full
                          tranche2DueByMay25NextYear75PctExactBani :=
                            if f.optionFilingDay < art182Law141EffDay then none else some t2Full
                          assessmentReductionOnDeathExactBani := some reduction
                          remainingPayableAfterDeathAndPaymentsExactBani := remOpt
                          excessPaidBeforeCpfOffsetsExactBani := excOpt
                          tranche1DueDay :=
                            if f.optionFilingDay < art182Law141EffDay then none else some f.optionFilingDay
                          tranche2NominalDueDay :=
                            if f.optionFilingDay < art182Law141EffDay then none else some nomMay25
                          tranche2AdjustedDueDay :=
                            if f.optionFilingDay < art182Law141EffDay then none else adjMay25
                          paymentDueDayArt220_8_3 :=
                            if f.optionFilingDay < art182Law141EffDay then some art220_8_3PaymentDay else none
                          art183_2ProcedureNote := .exOfficioByAnafProcedureApprovedByOpanaf
                          missingFacts := art180To183MissingFacts f .proratedOnDeathExOfficioArt183 art174Flag recalc180_5
                        }
            | some false =>
                -- Finding 8 (`life-2-False`): Reject supplied months-preceding-death when death is explicitly false!
                if f.insuredMonthsPrecedingDeathMonth.isSome then
                  noRes .incompatibleDeathFacts elig180 false
                else
                  let st : Art180To183Status :=
                    match adjMay25 with
                    | some _ => .calculated
                    | none => .calculatedNominalOnlyOutsideCalendarRange
                  let (remOpt, excOpt) := payRecon fullCass
                  {
                    status := st
                    eligibleToOptArt180_1 := elig180
                    mustDeclareInD212AnytimeInYearArt180_3 := decl180_3
                    art174Or174_1AnnualRulesApplyArt180_4 := art174Flag
                    recalculatedForLaterArt154ExemptionArt180_5 := recalc180_5
                    exOfficioDeathRecalculationArt183_2 := .no
                    fullAnnualCassBase6MinimumWageBani := some base6Mw
                    effectiveCassDueExactBani := some fullCass
                    tranche1DueAtFiling25PctExactBani :=
                      if f.optionFilingDay < art182Law141EffDay then none else some t1Full
                    tranche2DueByMay25NextYear75PctExactBani :=
                      if f.optionFilingDay < art182Law141EffDay then none else some t2Full
                    assessmentReductionOnDeathExactBani := some 0
                    remainingPayableAfterDeathAndPaymentsExactBani := remOpt
                    excessPaidBeforeCpfOffsetsExactBani := excOpt
                    tranche1DueDay :=
                      if f.optionFilingDay < art182Law141EffDay then none else some f.optionFilingDay
                    tranche2NominalDueDay :=
                      if f.optionFilingDay < art182Law141EffDay then none else some nomMay25
                    tranche2AdjustedDueDay :=
                      if f.optionFilingDay < art182Law141EffDay then none else adjMay25
                    paymentDueDayArt220_8_3 :=
                      if f.optionFilingDay < art182Law141EffDay then some art220_8_3PaymentDay else none
                    art183_2ProcedureNote := .exOfficioByAnafProcedureApprovedByOpanaf
                    missingFacts := art180To183MissingFacts f st art174Flag recalc180_5
                  }

/-- Arts. 180(1)-(5), 182 & 183(1)-(2) for an option year, with the minimum wage in force on 1 January of
    that year (`Art. 135^1(3)`), read from the wage schedule. A wage the user gives counts only for a year
    whose wage is not published. An option year before the schedule starts is blocked with `beforeCoverage`.
    An option exercised before 1 August 2025 owes the contribution of `Art. 180(2)` in one payment by
    25 May 2026 (`Art. 220^8(3)`), not in the tranches of `Art. 182` as worded by `Legea 141/2025 Art. II
    pct. 37`, which `Art. VII alin. (1) lit. g)` applies to options "exercitate ... începând cu data de
    1 august 2025". Before that day `Art. 182^1` does not exist (`Art. II pct. 38`, same letter g)), so a
    dependant's option is before coverage, and the earlier wording of `Art. 180(1) lit. d)`, which
    `Art. II pct. 36` replaced on 1 August 2025, is not stored. A death proration of such an option
    follows `Art. 183(1)` as stored for 1 January and 15 March 2025 (`fiscal_code_dated_articles.json`):
    for "persoanele fizice prevăzute la art. 180 alin. (1) lit. b)-d)" who die, the contribution due "este
    cea aferentă perioadei de până la luna în care survine decesul". The wording of 1 August 2025 adds
    only the dependants of `Art. 182^1`, so both wordings prorate the options this rule computes. -/
def evalArt180To183OptionalCassAndDeathCessation (f : Art180To183Facts) : Verdict Art180To183Result :=
  if f.optionFilingDay < art182Law141EffDay && f.category == .dependantInsuredArt182_1 then
    .blocked (.beforeCoverage art182Law141EffDay)
  else
  (RoFiscal.Parameters.Payroll.minimumGrossWage.evalOr f.jan1MinimumWageBani (ymd (f.optionYear : Int) 1 1)).bind
    fun mw =>
      if f.optionFilingDay < art182Law141EffDay && f.category == .earnsIncomeWithoutCassLitD then
        .blocked (.missing [.historicalText 180 1])
      else .value (evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage mw f)

/-- `Art. 220^8(3)`: an option exercised on 15 March 2025 owes 10% of 6 wages of 4,050 lei, 2,430 lei,
    due in one payment on 25 May 2026 with no tranche. A dependant's option of that day is before
    `Art. 182^1`, and one of `Art. 180(1) lit. d)` needs the wording that is not stored. -/
theorem optional_cass_chosen_before_august_2025 :
    Verdict.map (fun r => (r.status, r.effectiveCassDueExactBani, r.tranche1DueAtFiling25PctExactBani,
        r.tranche2DueByMay25NextYear75PctExactBani, r.paymentDueDayArt220_8_3))
      (evalArt180To183OptionalCassAndDeathCessation
        ⟨.earnsArt155CtoHLitB, 2025, ymd 2025 3 15, none, none, none, some true, some false, some false, none, none⟩) =
      .value (.calculated, some (243000 : Rat), none, none, some (ymd 2026 5 25)) ∧
    evalArt180To183OptionalCassAndDeathCessation
      ⟨.dependantInsuredArt182_1, 2025, ymd 2025 3 15, none, none, none, none, none, some false, none, none⟩ =
      .blocked (.beforeCoverage (ymd 2025 8 1)) ∧
    evalArt180To183OptionalCassAndDeathCessation
      ⟨.dependantInsuredArt182_1, 2024, ymd 2024 12 31, none, none, none, none, none, some false, none, none⟩ =
      .blocked (.beforeCoverage (ymd 2025 8 1)) ∧
    evalArt180To183OptionalCassAndDeathCessation
      ⟨.earnsIncomeWithoutCassLitD, 2025, ymd 2025 3 15, none, none, none, none, none, some false, none, none⟩ =
      .blocked (.missing [.historicalText 180 1]) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- `Art. 183(1)` as stored for 15 March 2025: an option of `Art. 180(1) lit. b)` exercised that day by a
    person who dies after two insured months owes 2 / 12 of 2,430 lei, 405 lei, in the one payment of
    25 May 2026 (`Art. 220^8(3)`). -/
theorem death_before_august_2025_prorates_under_its_wording :
    Verdict.map (fun r => (r.status, r.effectiveCassDueExactBani, r.paymentDueDayArt220_8_3))
      (evalArt180To183OptionalCassAndDeathCessation
        ⟨.earnsArt155CtoHLitB, 2025, ymd 2025 3 15, none, none, none, some true, some false, some true, some 2, none⟩) =
      .value (.proratedOnDeathExOfficioArt183, some (40500 : Rat), some (ymd 2026 5 25)) := by
  decide +kernel

/-!
## 8. Universal Invariants & Kernel-Verified Concrete Examples
-/

/-- Art. 153(2) universal invariant: for ANY `y ≥ 2016`, `1 ≤ m ≤ 12`, and EITHER a Romanian citizen (`lit. a)`)
    OR an EU/EEA/CH frontier worker (`lit. d)`) with coordination permitting taxpayer status and all four
    Art. 153(2) foreign health insurance elements confirmed, the person is excluded from Romanian CASS taxpayer status. -/
theorem art153_2_complete_foreign_insurance_excludes_ro_citizen (cat : Art153EntityCategory) (y m : Nat)
    (hcat : cat = .roCitizenDomiciledOrResidentLitA ∨ cat = .euEeaChFrontierWorkerLitD)
    (hy : y ≥ 2016) (hm : 1 ≤ m ∧ m ≤ 12) :
    let r := evalArt153CassTaxpayerAndPayerStatusForCoveredYear
      ⟨cat, y, m, some true, none, none, none,
       some true, some true, some true, some true, some true, none, none⟩
    r.status = .excludedUnderArt153_2ForeignInsurance ∧
    r.isCassTaxpayerOrPayer = .no ∧
    r.art153_2ForeignInsuranceExclusionApplied = .yes := by
  have hy1 : ¬ (y < 2016) := by omega
  have hm1 : ¬ (m < 1) := by omega
  have hm2 : ¬ (m > 12) := by omega
  rcases hcat with rfl | rfl <;>
    simp [evalArt153CassTaxpayerAndPayerStatusForCoveredYear, payerCategoryInEffectiveWindow,
          Art153EntityCategory.isIndividual, hy1, hm1, hm2]

/-- Art. 154(1)(a) universal invariant: for ANY `y ≥ 2016`, `1 ≤ m ≤ 12`, a confirmed CASS taxpayer under `lit. a)`
    (student/child under 26, no Art. 60 PIT status) is NOT exempt on salary (`155(1)(a)` -> direct `cassDueOnThisIncome`),
    independent activities (`155(1)(b)`), or agriculture (`155(1)(f)` -> annual Art. 170/174 scope). -/
theorem art154_1_a_student_owes_cass_on_salary_indep_agricultural (y m : Nat)
    (hy : y ≥ 2016) (hm : 1 ≤ m ∧ m ≤ 12)
    (inc : Art155IncomeCategory)
    (hinc : inc = .salaryOrAssimilatedLitA ∨ inc = .independentActivitiesLitB ∨ inc = .agricultureForestryFisheriesLitF) :
    let r := evalArt154And155CassExemptionAndScopeForCoveredYear
      ⟨y, m, some true, some true, .childOrStudentUnder26OrPhdOrMilitaryLitA, inc, .none, none, none, none⟩
    r.exemptUnderArt154ForThisIncome = .no ∧
    r.incomeInArt155_1Catalog = .yes ∧
    (inc = .salaryOrAssimilatedLitA → r.cassOwedOnThisIncome = .yes) ∧
    (inc ≠ .salaryOrAssimilatedLitA → r.status = .inArt155ScopeSubjectToAnnualArt170And174Assessment) := by
  have hy1 : ¬ (y < 2016) := by omega
  have hm1 : ¬ (m < 1) := by omega
  have hm2 : ¬ (m > 12) := by omega
  rcases hinc with rfl | rfl | rfl <;>
    simp [evalArt154And155CassExemptionAndScopeForCoveredYear, Art155IncomeCategory.isArt155_1Taxable,
          Art155IncomeCategory.isAnnualThresholdAssessed, hy1, hm1, hm2]

/-- Art. 170(5) universal invariant: for ANY `f : Art170BaseCompositionFacts` and ANY non-taxable amounts `a93, a105`,
    Art. 93 and Art. 105 non-taxable income leave BOTH `bucketBQualifyingCumulatedBani` AND `bucketBThresholdBandMinimumWage`
    identically unchanged. -/
theorem art170_5_art93_105_excluded_from_threshold (mw ceiling : Nat) (f : Art170BaseCompositionFacts)
    (a93 a105 : Nat) :
    (evalArt170AnnualCassBaseCompositionAtJanuaryWage mw ceiling
      { f with art93NonTaxableInvestmentBani := a93, art105NonTaxableAgricultureBani := a105 }).bucketBQualifyingCumulatedBani =
    (evalArt170AnnualCassBaseCompositionAtJanuaryWage mw ceiling
      { f with art93NonTaxableInvestmentBani := 0, art105NonTaxableAgricultureBani := 0 }).bucketBQualifyingCumulatedBani ∧
    (evalArt170AnnualCassBaseCompositionAtJanuaryWage mw ceiling
      { f with art93NonTaxableInvestmentBani := a93, art105NonTaxableAgricultureBani := a105 }).bucketBThresholdBandMinimumWage =
    (evalArt170AnnualCassBaseCompositionAtJanuaryWage mw ceiling
      { f with art93NonTaxableInvestmentBani := 0, art105NonTaxableAgricultureBani := 0 }).bucketBThresholdBandMinimumWage := by
  constructor
  · simp only [evalArt170AnnualCassBaseCompositionAtJanuaryWage]
    split
    · rfl
    · split
      · rfl
      · rfl
  · simp only [evalArt170AnnualCassBaseCompositionAtJanuaryWage]
    split
    · rfl
    · split
      · rfl
      · rfl

/-- The annual CASS rules read the ceiling and the January minimum wage of their year from the schedules:
    60 minimum wages of `4,050 lei` for income of 2025 (`Art. 170(1)` as in force for 2025), 72 of `4,050 lei`
    for 2026 (`Legea 239/2025 Art. XII pct. 19`), 72 of `4,325 lei` for 2027 (`HG 146/2026`) whatever wage the
    user gives, and a year before 2025 is blocked with `beforeCoverage`. -/
theorem annual_cass_rules_read_the_schedules :
    Verdict.map (·.bucketACappedBaseBani) (evalArt170AnnualCassBaseComposition
      ⟨2025, none, [⟨30000000⟩], 0, none, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) = .value (some 24300000) ∧
    Verdict.map (·.bucketACappedBaseBani) (evalArt170AnnualCassBaseComposition
      ⟨2026, none, [⟨30000000⟩], 0, none, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) = .value (some 29160000) ∧
    Verdict.map (·.bucketACappedBaseBani) (evalArt170AnnualCassBaseComposition
      ⟨2027, some 405000, [⟨40000000⟩], 0, none, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) = .value (some 31140000) ∧
    evalArt170AnnualCassBaseComposition
      ⟨2024, some 405000, [], 0, none, 0, 3000000, 0, 0, 0, 0, 0, 0, 0⟩ = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    Verdict.map (·.effectiveCassDueExactBani) (evalArt180To183OptionalCassAndDeathCessation
      ⟨.earnsArt155CtoHLitB, 2027, ymd 2027 3 15, some 405000, none, none, some true, some true, some false, none, none⟩) =
      .value (some (259500 : Rat)) ∧
    evalArt180To183OptionalCassAndDeathCessation
      ⟨.earnsArt155CtoHLitB, 2024, ymd 2024 3 15, none, none, none, some true, some true, some false, none, none⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Art. 180(5) & Art. 182 universal conservation invariant on the `2026-03-15` `earnsArt155CtoHLitB` alive fixture:
    for ANY `mw : Nat`, subsequent same-year Art. 154(1) exemption leaves `effectiveCassDueExactBani` unchanged,
    and for ANY `mw > 0`, `recalculatedForLaterArt154ExemptionArt180_5 = .no` and `tranche1 + tranche2 = effectiveCass`. -/
theorem art180_5_and_art182_no_recalc_and_tranches_conserved (mw : Nat) :
    let rNoEx := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage mw
      ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, some true, some false, some false, none, none⟩
    let rLatEx := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage mw
      ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, some true, some true, some false, none, none⟩
    rLatEx.effectiveCassDueExactBani = rNoEx.effectiveCassDueExactBani ∧
    (mw > 0 →
      rLatEx.recalculatedForLaterArt154ExemptionArt180_5 = .no ∧
      ∃ eff t1 t2,
        rNoEx.effectiveCassDueExactBani = some eff ∧
        rNoEx.tranche1DueAtFiling25PctExactBani = some t1 ∧
        rNoEx.tranche2DueByMay25NextYear75PctExactBani = some t2 ∧
        t1 + t2 = eff) := by
  have hd1 : (ymd 2026 3 15 < ymd ((2026 : Nat) : Int) 1 1 || ymd 2026 3 15 > ymd ((2026 : Nat) : Int) 12 31) = false := by
    decide +kernel
  have hd2 : ¬ (ymd 2026 3 15 < art182Law141EffDay) := by decide +kernel
  by_cases h0 : mw = 0
  · subst h0
    simp [evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage]
  · have hmw0 : (mw == 0) = false := beq_false_of_ne h0
    have hneqDep : (Art180OptionCategory.earnsArt155CtoHLitB == .dependantInsuredArt182_1) = false := by decide +kernel
    constructor
    · simp only [evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage, hmw0, hd1, hd2, hneqDep,
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · intro _
      simp only [evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage, hmw0, hd1, hd2, hneqDep,
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, _, _, _, rfl, rfl, rfl, ?_⟩
      grind

/-- Kernel-verified concrete regression suite covering all 5 evaluators across Arts. 153, 154, 155, 169, 170, 180, 182 & 183. -/
theorem art153_183_core_examples :
    -- 1. Art. 153(1)-(2): Digital nomad 183 days excluded vs 184 days taxpayer; Art. 153(2) 4-element exclusion; ANPIS f^8 Aug 2025 vs Jul 2025
    let eNom183 := evalArt153CassTaxpayerAndPayerStatusForCoveredYear ⟨.foreignerOrStatelessResidentLitB, 2026, 6, some true, some true, some 183, none, some false, none, none, none, none, none, none⟩
    let eNom184 := evalArt153CassTaxpayerAndPayerStatusForCoveredYear ⟨.foreignerOrStatelessResidentLitB, 2026, 6, some true, some true, some 184, none, some false, none, none, none, none, none, none⟩
    let eForIns := evalArt153CassTaxpayerAndPayerStatusForCoveredYear ⟨.euEeaChCitizenOver3MonthsLitC, 2026, 6, some true, none, none, some true, some true, some true, some true, some true, some true, none, none⟩
    let eAnpisAug := evalArt153CassTaxpayerAndPayerStatusForCoveredYear ⟨.anpisAdoptionChildcareVmiLitF8, 2025, 8, some true, none, none, none, none, none, none, none, none, none, none⟩
    let eAnpisJul := evalArt153CassTaxpayerAndPayerStatusForCoveredYear ⟨.anpisAdoptionChildcareVmiLitF8, 2025, 7, some true, none, none, none, none, none, none, none, none, none, none⟩
    -- 2. Art. 154(1)-(2) & Art. 155(1)-(2): Student salary taxable vs student dividends exempt; Art. 60 other keeps CASS vs pct. 6 exempt; Law 448 disabled exempt on Law 448 vs in Art. 155(1) annual scope on rent
    let eStuSal := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .childOrStudentUnder26OrPhdOrMilitaryLitA, .salaryOrAssimilatedLitA, .none, none, none, none⟩
    let eStuDiv := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .childOrStudentUnder26OrPhdOrMilitaryLitA, .investmentIncomeLitG, .none, none, none, none⟩
    let eArt60Other := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .noneClaimed, .salaryOrAssimilatedLitA, .art60OtherPointNotPct6, none, none, none⟩
    let eArt60Pct6 := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .noneClaimed, .otherSourcesLitH, .art60Pct6CarveOut, none, none, none⟩
    let eDis448 := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .disabledPersonLaw448IncomeLitE, .law448DisabilityAllowanceOnly, .none, none, none, none⟩
    let eDisRent := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .disabledPersonLaw448IncomeLitE, .rentalIncomeLitE, .none, none, none, none⟩
    -- 3. Art. 169(1),(1^1),(3),(3^2),(4): Rectifying (3) deduplicates 2 months; (3^2) uses payment-month regular D112; Sep 2021 election rejected
    let e169_3 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.retroactiveSalaryRectifyingArt169_3, 2025, 11, some true, .notThirdParty, .notApplicableDirectPay, .romanianResidentEmployer, none, none, none, none, none, [⟨2025, 4⟩, ⟨2025, 4⟩, ⟨2025, 5⟩], none⟩
    let e169_3_2 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.retroactivePensionOrBenefitArt169_3_2, 2026, 11, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, some .cnppOrSectoralPensionHouseLitF7, [⟨2026, 3⟩], none⟩
    let e169_Sep21 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.thirdPartyDirectByNonResidentPayerArt169_1_1_c, 2021, 9, some true, .thirdPartyBenefit, .employmentContract, .romanianResidentEmployer, none, none, some true, none, none, [], none⟩
    -- 4. Art. 170(1),(4),(5): Bucket A excludes -50k loss and caps at 72*4,050 = 291,600; Bucket B excludes Art. 93 & 105 keeping below 6 MW
    let e170 := evalArt170AnnualCassBaseCompositionAtJanuaryWage 405000 72
      ⟨2026, none, [⟨30000000⟩, ⟨-5000000⟩], 0, none, 0, 2000000, 0, 0, 5000000, 0, 0, 10000000, 10000000⟩
    -- 5. Arts. 180(1)-(5), 182 & 183(1)-(2): 2026 optional CASS (6*4,050 = 24,300 -> 2,430 = 607.50 + 1,822.50 due 2027-05-25);
    --    subsequent Art. 154(1) exemption keeps 2,430 unchanged; death after 4 full months prorates to 810.00 ex officio,
    --    preserving original 607.50 + 1,822.50 schedule and recording 1,620.00 assessment reduction!
    let e180 := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000
      ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, some true, some true, some false, none, none⟩
    let e183Death := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000
      ⟨.dependantInsuredArt182_1, 2026, ymd 2026 2 10, none, none, none, some false, some false, some true, some 4, some 60750⟩
    let e183LitA := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000
      ⟨.startsIndependentOrPriorLossOrZeroLitA, 2026, ymd 2026 2 10, none, some false, none, some true, some false, some true, some 4, none⟩
    eNom183.status = .excludedDigitalNomadUpTo183DaysLitB ∧
    eNom184.status = .qualifiesAsIndividualCassTaxpayer ∧
    eForIns.status = .excludedUnderArt153_2ForeignInsurance ∧
    eAnpisAug.status = .qualifiesAsCassIncomePayer ∧
    eAnpisJul.status = .outsideProvisionEffectiveWindow ∧
    eStuSal.cassOwedOnThisIncome = .yes ∧
    eStuDiv.cassOwedOnThisIncome = .no ∧
    eArt60Other.cassOwedOnThisIncome = .yes ∧
    eArt60Pct6.status = .exemptUnderArt155_2Art60Pct6CarveOut ∧
    eDis448.cassOwedOnThisIncome = .no ∧
    eDisRent.status = .inArt155ScopeSubjectToAnnualArt170And174Assessment ∧
    eDisRent.cassOwedOnThisIncome = .unresolved ∧
    eDisRent.art154_2OverrideApplies = .yes ∧
    e169_3.declarationMode = .rectifyingD112PerAffectedMonthArt169_3 ∧
    e169_3.distinctAffectedMonthsCount = some 2 ∧
    e169_3.adjustedDueDay = some (ymd 2025 12 19) ∧
    e169_3_2.declarationMode = .regularD112InPaymentMonthArt169_3_2 ∧
    e169_3_2.adjustedDueDay = some (ymd 2026 12 21) ∧
    e169_Sep21.status = .beforeProvisionEffectiveDate ∧
    e170.bucketAExcludedLossesArt118Bani = some 5000000 ∧
    e170.bucketACappedBaseBani = some 29160000 ∧
    e170.bucketBExcludedArt93And105Bani = some 20000000 ∧
    e170.bucketBThresholdBandMinimumWage = some 0 ∧
    e180.effectiveCassDueExactBani = some (243000 : Rat) ∧
    e180.tranche1DueAtFiling25PctExactBani = some (60750 : Rat) ∧
    e180.tranche2DueByMay25NextYear75PctExactBani = some (182250 : Rat) ∧
    e180.recalculatedForLaterArt154ExemptionArt180_5 = .no ∧
    e180.tranche2AdjustedDueDay = some (ymd 2027 5 25) ∧
    e183Death.status = .proratedOnDeathExOfficioArt183 ∧
    e183Death.effectiveCassDueExactBani = some (81000 : Rat) ∧
    e183Death.tranche1DueAtFiling25PctExactBani = some (60750 : Rat) ∧
    e183Death.tranche2DueByMay25NextYear75PctExactBani = some (182250 : Rat) ∧
    e183Death.assessmentReductionOnDeathExactBani = some (162000 : Rat) ∧
    e183Death.remainingPayableAfterDeathAndPaymentsExactBani = some (20250 : Rat) ∧
    e183Death.excessPaidBeforeCpfOffsetsExactBani = some (0 : Rat) ∧
    e183Death.eligibleToOptArt180_1 = .notApplicable ∧
    e183Death.mustDeclareInD212AnytimeInYearArt180_3 = .notApplicable ∧
    e183Death.exOfficioDeathRecalculationArt183_2 = .yes ∧
    e183LitA.status = .art183_1NotApplicableToArt180_1_a := by
  decide +kernel

/-- Universal Art. 182 & Art. 183(1)-(2) death-proration & payment-reconciliation conservation theorem on the
    `2026-02-10` `dependantInsuredArt182_1` fixture: for ANY `mw > 0`, `m ≤ 11`, and `paid : Nat`,
    (1) `effectiveProratedCass + assessmentReduction = originalTranche1 + originalTranche2`, and
    (2) `(paid : Rat) + remainingPayable - excessPaidBeforeCpfOffsets = effectiveProratedCass`. -/
theorem art182_183_death_proration_conservation (mw m paid : Nat) (hmw : mw > 0) (hm : m ≤ 11) :
    let r := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage mw
      ⟨.dependantInsuredArt182_1, 2026, ymd 2026 2 10, none, none, none, none, none, some true, some m, some paid⟩
    ∃ eff t1 t2 red rem exc,
      r.effectiveCassDueExactBani = some eff ∧
      r.tranche1DueAtFiling25PctExactBani = some t1 ∧
      r.tranche2DueByMay25NextYear75PctExactBani = some t2 ∧
      r.assessmentReductionOnDeathExactBani = some red ∧
      r.remainingPayableAfterDeathAndPaymentsExactBani = some rem ∧
      r.excessPaidBeforeCpfOffsetsExactBani = some exc ∧
      eff + red = t1 + t2 ∧
      (paid : Rat) + rem - exc = eff := by
  have hmw0 : (mw == 0) = false := beq_false_of_ne (by omega)
  have hm11 : ¬ (m > 11) := by omega
  have hd1 : (ymd 2026 2 10 < ymd ((2026 : Nat) : Int) 1 1 || ymd 2026 2 10 > ymd ((2026 : Nat) : Int) 12 31) = false := by
    decide +kernel
  have hd2 : ¬ (ymd 2026 2 10 < art182Law141EffDay) := by decide +kernel
  simp only [evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage, hmw0, hd1, hd2, hm11,
             beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · grind
  · by_cases h1 : art168StandardCassRate.exactBani ((6 * mw : Nat) : Bani) * ((m : Rat) / (12 : Rat)) ≤ (paid : Rat)
    · by_cases h2 : (paid : Rat) ≤ art168StandardCassRate.exactBani ((6 * mw : Nat) : Bani) * ((m : Rat) / (12 : Rat))
      · simp only [h1, h2, ↓reduceIte]
        have heq : art168StandardCassRate.exactBani ((6 * mw : Nat) : Bani) * ((m : Rat) / (12 : Rat)) = (paid : Rat) :=
          Rat.le_antisymm h1 h2
        grind
      · simp only [h1, h2, ↓reduceIte]
        grind
    · have h2 : (paid : Rat) ≤ art168StandardCassRate.exactBani ((6 * mw : Nat) : Bani) * ((m : Rat) / (12 : Rat)) := by
        grind
      simp only [h1, h2, ↓reduceIte]
      grind

/-- Kernel regressions for ALL blocking (B1-B4) and non-blocking (N1-N5) findings in `neon2_crossval_art153_183.md`. -/
theorem art153_183_crossval_checks :
    -- B1: m=2 -> prorated 405, original t1=607.50, t2=1822.50, reduction=2025; with paid=607.50 -> rem=0, excess=202.50;
    --     with paid=none -> rem=none, excess=none; m=12 rejected; death=none -> needsDeathStatusCheck
    let b1M2Paid := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000
      ⟨.dependantInsuredArt182_1, 2026, ymd 2026 2 10, none, none, none, none, none, some true, some 2, some 60750⟩
    let b1M2Unk := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000
      ⟨.dependantInsuredArt182_1, 2026, ymd 2026 2 10, none, none, none, none, none, some true, some 2, none⟩
    let b1M12 := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000
      ⟨.dependantInsuredArt182_1, 2026, ymd 2026 2 10, none, none, none, none, none, some true, some 12, none⟩
    let b1None := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000
      ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, some true, some false, none, none, none⟩
    -- B2: lit. p/s on noArt155TaxableIncome checks duration (expired -> not exempt, none -> needsCheck);
    --     on rent returns annual scope referral and sets art154_2OverrideApplies = unresolved / no when none / expired!
    let b2NoIncExp := evalArt154And155CassExemptionAndScopeForCoveredYear
      ⟨2026, 6, some true, some true, .roCitizenTraffickingVictim12MonthsLitP, .noArt155TaxableIncome, .none, none, none, some false⟩
    let b2NoIncNone := evalArt154And155CassExemptionAndScopeForCoveredYear
      ⟨2026, 6, some true, some true, .stemCellDonor10YearsLitSComma, .noArt155TaxableIncome, .none, none, none, none⟩
    let b2TaxNone := evalArt154And155CassExemptionAndScopeForCoveredYear
      ⟨2026, 6, some true, some true, .roCitizenTraffickingVictim12MonthsLitP, .rentalIncomeLitE, .none, none, none, none⟩
    let b2TaxExp := evalArt154And155CassExemptionAndScopeForCoveredYear
      ⟨2026, 6, some true, some true, .roCitizenTraffickingVictim12MonthsLitP, .rentalIncomeLitE, .none, none, none, some false⟩
    -- B3: Art. 60 pct. 6 on salary rejected as incompatibleArt60Pct6IncomeCategory (only valid on otherSourcesLitH!)
    let b3Sal := evalArt154And155CassExemptionAndScopeForCoveredYear
      ⟨2026, 6, some true, some true, .noneClaimed, .salaryOrAssimilatedLitA, .art60Pct6CarveOut, none, none, none⟩
    -- B4 & N5: Art. 169(3^2) identifies ANPIS on valid >= 2025-08 periods and CNPP on 2016-2017/2025-08+ periods,
    --          ANOFM pre-Aug 2025 allowed for OUG 158 medical leave, Art. 169(1)(a) supports ANPIS f^8 from Aug 2025!
    let b4Anpis32 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.retroactivePensionOrBenefitArt169_3_2, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, some .anpisAdoptionChildcareVmiLitF8, [⟨2025, 8⟩, ⟨2025, 9⟩], none⟩
    let b4Cnpp2016 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.retroactivePensionOrBenefitArt169_3_2, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, some .cnppOrSectoralPensionHouseLitF7, [⟨2016, 5⟩, ⟨2017, 1⟩], none⟩
    let b4Anofm2024 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.monthlyInstitutionArt169_1_a1_Anofm, 2024, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, none, [], some .medicalLeaveOug158⟩
    let b4Anofm2025 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.monthlyInstitutionArt169_1_a1_Anofm, 2025, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, none, [], some .medicalLeaveOug158⟩
    let n5Anpis1a := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.monthlyEmployerOrPayerArt169_1_a, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, some .anpisAdoptionChildcareVmiLitF8, [], none⟩
    -- N1: Digital nomad days=500 rejected
    let n1Days500 := evalArt153CassTaxpayerAndPayerStatusForCoveredYear
      ⟨.foreignerOrStatelessResidentLitB, 2026, 6, some true, some true, some 500, none, some false, none, none, none, none, none, none⟩
    -- N3: 2025 Bucket B with empty independentSources succeeds; exact 72*4050=291,600 sets bucketAReachedCap = .yes!
    let n3B2025 := evalArt170AnnualCassBaseCompositionAtJanuaryWage 405000 60
      ⟨2025, none, [], 0, none, 0, 3000000, 0, 0, 0, 0, 0, 0, 0⟩
    let n3Exact72 := evalArt170AnnualCassBaseCompositionAtJanuaryWage 405000 72
      ⟨2026, none, [⟨29160000⟩], 0, none, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    -- N4: laterExemptUnderArt154InSameYear = none -> .unresolved (never .notApplicable); lit. b implies Art. 174/174^1 = .yes!
    let n4Unres := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000
      ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, none, none, some false, none, none⟩
    b1M2Paid.status = .proratedOnDeathExOfficioArt183 ∧
    b1M2Paid.effectiveCassDueExactBani = some (40500 : Rat) ∧
    b1M2Paid.tranche1DueAtFiling25PctExactBani = some (60750 : Rat) ∧
    b1M2Paid.tranche2DueByMay25NextYear75PctExactBani = some (182250 : Rat) ∧
    b1M2Paid.assessmentReductionOnDeathExactBani = some (202500 : Rat) ∧
    b1M2Paid.remainingPayableAfterDeathAndPaymentsExactBani = some (0 : Rat) ∧
    b1M2Paid.excessPaidBeforeCpfOffsetsExactBani = some (20250 : Rat) ∧
    b1M2Unk.remainingPayableAfterDeathAndPaymentsExactBani = none ∧
    b1M2Unk.excessPaidBeforeCpfOffsetsExactBani = none ∧
    b1M2Paid.eligibleToOptArt180_1 = .notApplicable ∧
    b1M12.status = .invalidInsuredMonthsCount ∧
    b1None.status = .needsDeathStatusCheck ∧
    b2NoIncExp.status = .outsideArt155ScopeNoTaxableIncomeOrNotTaxpayer ∧
    b2NoIncExp.exemptUnderArt154ForThisIncome = .no ∧
    b2NoIncNone.status = .needsCategorySpecificConditionCheck ∧
    b2TaxNone.status = .inArt155ScopeSubjectToAnnualArt170And174Assessment ∧ b2TaxNone.art154_2OverrideApplies = .unresolved ∧
    b2TaxExp.status = .inArt155ScopeSubjectToAnnualArt170And174Assessment ∧ b2TaxExp.art154_2OverrideApplies = .no ∧
    b3Sal.status = .incompatibleArt60Pct6IncomeCategory ∧
    b4Anpis32.status = .determined ∧ b4Anpis32.liableD112Filer = .anpisArt153f8 ∧
    b4Anpis32.distinctAffectedMonthsCount = some 2 ∧
    b4Cnpp2016.status = .determined ∧ b4Cnpp2016.liableD112Filer = .pensionPayerArt153f3OrF7 ∧
    b4Anofm2024.status = .determinedNominalOnlyOutsideCalendarRange ∧
    b4Anofm2025.status = .determined ∧
    n5Anpis1a.status = .determined ∧ n5Anpis1a.liableD112Filer = .anpisArt153f8 ∧
    n1Days500.status = .invalidDaysPresentExceedsYear ∧
    n3B2025.status = .calculated ∧ n3B2025.bucketBThresholdBandMinimumWage = some 6 ∧
    n3Exact72.bucketAReachedCap = .yes ∧
    n4Unres.recalculatedForLaterArt154ExemptionArt180_5 = .unresolved ∧
    n4Unres.art174Or174_1AnnualRulesApplyArt180_4 = .yes := by
  decide +kernel

/-- Kernel regressions for ALL 8 correction groups in Astra-2 review `art_153_183_1dea95e4.md`. -/
theorem art153_183_8groups_checks :
    -- Group 1: `eu-proof` (member state vs bilateral vs omitted) & `nomad-2022-183`
    let euProofMember := evalArt153CassTaxpayerAndPayerStatusForCoveredYear ⟨.euEeaChCitizenOver3MonthsLitC, 2026, 6, some true, none, none, some true, some true, some true, some true, some true, some false, some true, none⟩
    let euProofBilat := evalArt153CassTaxpayerAndPayerStatusForCoveredYear ⟨.euEeaChCitizenOver3MonthsLitC, 2026, 6, some true, none, none, some true, some true, some true, some true, some true, some false, some false, none⟩
    let euProofAsk := evalArt153CassTaxpayerAndPayerStatusForCoveredYear ⟨.euEeaChCitizenOver3MonthsLitC, 2026, 6, some true, none, none, some true, some true, some true, some true, some true, some false, none, none⟩
    let nomad2022 := evalArt153CassTaxpayerAndPayerStatusForCoveredYear ⟨.foreignerOrStatelessResidentLitB, 2022, 6, some true, some true, some 183, none, some false, none, none, none, none, none, none⟩
    -- Group 2: `pension-0-3000`, omitted pension gross, `ip-salary-5`, `over-6-5-False`, `over-7-5-None`
    let pension0_3000 := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .noneClaimed, .pensionIncomeLitA2, .none, none, some 300000, none⟩
    let pension0_none := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .noneClaimed, .pensionIncomeLitA2, .none, none, none, none⟩
    let ipSalary5 := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .pregnantOrPostpartumLitG, .intellectualPropertyLitC, .none, some true, none, none⟩
    let over65False := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .salariedOrPensionerForIpLitH1, .rentalIncomeLitE, .none, some false, none, none⟩
    let over75None := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .pensionerUpTo3000LeiMonthlyLitH2, .rentalIncomeLitE, .none, none, none, none⟩
    -- Group 3: `scope-0-5` (rent -> annual scope referral, NOT cassOwedOnThisIncome = yes!)
    let scope05 := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2026, 6, some true, some true, .noneClaimed, .rentalIncomeLitE, .none, none, none, none⟩
    -- Group 4: `code08-2024-1`, `code08-2024-4`, `code08-2024-5`, Law 346 Jan 2024
    let code08Jan24 := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2024, 1, some true, some true, .workAccidentOrExcludedMedLeaveLitI, .workAccidentOrNon01_07_10MedicalLeave, .none, none, none, none⟩
    let code08Apr24 := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2024, 4, some true, some true, .workAccidentOrExcludedMedLeaveLitI, .workAccidentOrNon01_07_10MedicalLeave, .none, none, none, none⟩
    let code08May24 := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2024, 5, some true, some true, .workAccidentOrExcludedMedLeaveLitI, .workAccidentOrNon01_07_10MedicalLeave, .none, none, none, none⟩
    let law346Jan24 := evalArt154And155CassExemptionAndScopeForCoveredYear ⟨2024, 1, some true, some true, .noneClaimed, .workAccidentOrOccupationalDiseaseLaw346, .none, none, none, none⟩
    -- Group 5: `who-missing-institution`, `fil-11-2025-7`, `pay-7-2023-12`, `anofm-2023-12`, ANOFM Jan 2024 unemp vs medLeave
    let whoMissingInst := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.monthlyEmployerOrPayerArt169_1_a, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, none, [], none⟩
    let fil11_2025_7 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.monthlyEmployerOrPayerArt169_1_a, 2025, 7, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, some .anpisAdoptionChildcareVmiLitF8, [], none⟩
    let pay7_2023_12 := evalArt153CassTaxpayerAndPayerStatusForCoveredYear ⟨.anofmUnemploymentOrSicknessLitF4, 2023, 12, some true, none, none, none, none, none, none, none, none, none, none⟩
    let anofm2023_12 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.monthlyInstitutionArt169_1_a1_Anofm, 2023, 12, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, none, [], none⟩
    let anofm2024Unemp := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.monthlyInstitutionArt169_1_a1_Anofm, 2024, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, none, [], some .unemploymentAllowanceLaw76⟩
    -- Group 6: `who-9-8`, `who-9-9`, `who-9-12`, `retro-anpis-july`, `who-1-11`, `tp-nodirect-7`, `tp-2-5-0`
    let who9_8 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.retroactivePensionOrBenefitArt169_3_2, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, some .cnasMedicalLeaveLitF5, [⟨2026, 3⟩], none⟩
    let who9_9 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.retroactivePensionOrBenefitArt169_3_2, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, some .sendingUnitPermanentMissionLitF6, [⟨2026, 3⟩], none⟩
    let who9_12 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.retroactivePensionOrBenefitArt169_3_2, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, some .specialRightsSixActsPayerLitF9, [⟨2026, 3⟩], none⟩
    let retroAnpisJul := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.retroactivePensionOrBenefitArt169_3_2, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, some .anpisAdoptionChildcareVmiLitF8, [⟨2025, 7⟩], none⟩
    let who1_11 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.monthlyInstitutionArt169_1_a1_Anofm, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer, none, none, none, none, some .anpisAdoptionChildcareVmiLitF8, [], none⟩
    let tpNoDirect7 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.thirdPartyDirectByNonResidentPayerArt169_1_1_c, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .romanianResidentEmployer, none, none, some false, none, none, [], none⟩
    let tp250 := evalArt169CassD112FilingAndDeadlineForCoveredYear ⟨.thirdPartyViaRoEmployerArt169_1_1_a, 2026, 6, some true, .thirdPartyBenefit, .employmentContract, .foreignNonEuNonTreatyEmployer, none, none, none, none, none, [], none⟩
    -- Group 7: `death-2-2` (paid=none, 0, 607.50, 2430) & `late-death` (m=9, paid=2430 -> 607.50 excess)
    let death22None := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000 ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, some true, some false, some true, some 2, none⟩
    let death22Zero := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000 ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, some true, some false, some true, some 2, some 0⟩
    let death22Full := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000 ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, some true, some false, some true, some 2, some 243000⟩
    let lateDeath := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000 ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, some true, some false, some true, some 9, some 243000⟩
    -- Group 8: `b-false`, `b-omitted`, `life-2-False`
    let bFalse := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000 ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, some false, some false, some false, none, none⟩
    let bOmitted := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000 ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, none, some false, some false, none, none⟩
    let life2False := evalArt180To183OptionalCassAndDeathCessationAtJanuaryWage 405000 ⟨.earnsArt155CtoHLitB, 2026, ymd 2026 3 15, none, none, none, some true, some false, some false, some 2, none⟩
    euProofMember.status = .excludedEuMemberStateInsuranceLitC ∧ euProofMember.isCassTaxpayerOrPayer = .no ∧
    euProofBilat.status = .qualifiesAsIndividualCassTaxpayer ∧
    euProofAsk.status = .needsMemberStateVsBilateralInsuranceCheck ∧
    nomad2022.status = .beforeLaw69_2023DigitalNomadEffectiveDate ∧
    pension0_3000.status = .exemptUnderArt154_1ForThisIncome ∧ pension0_3000.cassOwedOnThisIncome = .no ∧
    pension0_none.status = .needsCategorySpecificConditionCheck ∧
    ipSalary5.status = .exemptUnderArt154_1ForThisIncome ∧ ipSalary5.cassOwedOnThisIncome = .no ∧
    over65False.art154_2OverrideApplies = .no ∧
    over75None.art154_2OverrideApplies = .unresolved ∧
    scope05.status = .inArt155ScopeSubjectToAnnualArt170And174Assessment ∧ scope05.cassOwedOnThisIncome = .unresolved ∧
    code08Jan24.status = .cassDueOnThisIncome ∧ code08Jan24.cassOwedOnThisIncome = .yes ∧
    code08Apr24.status = .requiresApril2024Oug34TransitionAssessment ∧
    code08May24.status = .exemptUnderArt154_1ForThisIncome ∧
    law346Jan24.status = .exemptUnderArt154_1ForThisIncome ∧
    whoMissingInst.status = .needsPayerCategoryArt169 ∧
    fil11_2025_7.status = .beforeProvisionEffectiveDate ∧
    pay7_2023_12.status = .outsideProvisionEffectiveWindow ∧
    anofm2023_12.status = .beforeProvisionEffectiveDate ∧
    anofm2024Unemp.status = .beforeProvisionEffectiveDate ∧
    who9_8.status = .invalidPayerCategoryForScenario ∧
    who9_9.status = .invalidPayerCategoryForScenario ∧
    who9_12.status = .invalidPayerCategoryForScenario ∧
    retroAnpisJul.status = .beforeProvisionEffectiveDate ∧
    who1_11.status = .invalidPayerCategoryForScenario ∧
    tpNoDirect7.status = .incompatibleScenarioInputs ∧
    tp250.status = .incompatibleScenarioInputs ∧
    death22None.effectiveCassDueExactBani = some (40500 : Rat) ∧
    death22None.tranche2DueByMay25NextYear75PctExactBani = some (182250 : Rat) ∧
    death22None.assessmentReductionOnDeathExactBani = some (202500 : Rat) ∧
    death22None.remainingPayableAfterDeathAndPaymentsExactBani = none ∧
    death22None.excessPaidBeforeCpfOffsetsExactBani = none ∧
    death22Zero.remainingPayableAfterDeathAndPaymentsExactBani = some (40500 : Rat) ∧
    death22Zero.excessPaidBeforeCpfOffsetsExactBani = some (0 : Rat) ∧
    death22Full.remainingPayableAfterDeathAndPaymentsExactBani = some (0 : Rat) ∧
    death22Full.excessPaidBeforeCpfOffsetsExactBani = some (202500 : Rat) ∧
    lateDeath.effectiveCassDueExactBani = some (182250 : Rat) ∧
    lateDeath.assessmentReductionOnDeathExactBani = some (60750 : Rat) ∧
    lateDeath.excessPaidBeforeCpfOffsetsExactBani = some (60750 : Rat) ∧
    bFalse.status = .incompatibleCategoryAndIncomeFacts ∧
    bOmitted.status = .calculated ∧ bOmitted.art174Or174_1AnnualRulesApplyArt180_4 = .yes ∧
    life2False.status = .incompatibleDeathFacts := by
  decide +kernel

/-- Kernel regressions for ALL 4 P1 + 1 P2 findings in Astra-2 final review `art_153_183_cc199477.md`. -/
theorem art153_183_final_5items_checks :
    -- 1. P1 (`f8back-2`, `back2-2`): Mixed Jul+Aug 2025 arrears paid Nov 2026 preserve Aug 2025 (1 qualifying month, due 2026-12-21)!
    let f8Back2 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.retroactivePensionOrBenefitArt169_3_2, 2026, 11, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
       none, none, none, none, some .anpisAdoptionChildcareVmiLitF8, [⟨2025, 7⟩, ⟨2025, 8⟩], none⟩
    let back2_2 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.retroactivePensionOrBenefitArt169_3_2, 2026, 11, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
       none, none, none, none, some .anofmUnemploymentOrSicknessLitF4, [⟨2025, 7⟩, ⟨2025, 8⟩], some .unemploymentAllowanceLaw76⟩
    -- 2. P1 (`EU10-all` variants): omit qualifyingState -> excluded via member state; omit producesEffects -> asks; contradiction rejected!
    let euOmitState := evalArt153CassTaxpayerAndPayerStatusForCoveredYear
      ⟨.euEeaChCitizenOver3MonthsLitC, 2026, 6, some true, none, none, some true, some true, none, some true, some true, some false, some true, none⟩
    let euOmitEff := evalArt153CassTaxpayerAndPayerStatusForCoveredYear
      ⟨.euEeaChCitizenOver3MonthsLitC, 2026, 6, some true, none, none, some true, some true, some true, some true, none, some false, some true, none⟩
    let euContra := evalArt153CassTaxpayerAndPayerStatusForCoveredYear
      ⟨.euEeaChCitizenOver3MonthsLitC, 2026, 6, some true, none, none, some true, some true, some false, some true, some true, some false, some true, none⟩
    -- 3. P1 (`res1-0-True`, `tp-1-5-0`, `res1-1-True`): exact employer residency categories required BEFORE liability check!
    let res1_0 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.monthlyNonEuEmployeeArt169_1_b, 2026, 6, some true, .notThirdParty, .notApplicableDirectPay, .foreignEuOrTreatyEmployer,
       none, none, none, none, none, [], none⟩
    let tp1_5_0 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.thirdPartyViaRoEmployerArt169_1_1_a, 2026, 6, some true, .thirdPartyBenefit, .employmentContract, .foreignEuOrTreatyEmployer,
       none, none, none, none, none, [], none⟩
    -- 4. P1 (`back1-3`, `jobfile0-2025-8`, `jobfile1-2025-8`, `jobfile2-2025-8`): ANOFM medical leave rejected on (3^2); Aug 2025+ asks benefit kind!
    let back1_3 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.retroactivePensionOrBenefitArt169_3_2, 2026, 11, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
       none, none, none, none, some .anofmUnemploymentOrSicknessLitF4, [⟨2026, 3⟩], some .medicalLeaveOug158⟩
    let job0 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.monthlyInstitutionArt169_1_a1_Anofm, 2025, 8, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
       none, none, none, none, none, [], none⟩
    let job1 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.monthlyInstitutionArt169_1_a1_Anofm, 2025, 8, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
       none, none, none, none, none, [], some .unemploymentAllowanceLaw76⟩
    let job2 := evalArt169CassD112FilingAndDeadlineForCoveredYear
      ⟨.monthlyInstitutionArt169_1_a1_Anofm, 2025, 8, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
       none, none, none, none, none, [], some .medicalLeaveOug158⟩
    -- 5. P2 (`ip7-2`, `ip7-0`, `ip7-1`): positive pension 3,000 + IP exempts when flag omitted and rejects explicit false!
    let ip7_2 := evalArt154And155CassExemptionAndScopeForCoveredYear
      ⟨2026, 6, some true, some true, .pensionerUpTo3000LeiMonthlyLitH2, .intellectualPropertyLitC, .none, none, some 300000, none⟩
    let ip7_0 := evalArt154And155CassExemptionAndScopeForCoveredYear
      ⟨2026, 6, some true, some true, .pensionerUpTo3000LeiMonthlyLitH2, .intellectualPropertyLitC, .none, some false, some 300000, none⟩
    let ip7_1 := evalArt154And155CassExemptionAndScopeForCoveredYear
      ⟨2026, 6, some true, some true, .pensionerUpTo3000LeiMonthlyLitH2, .intellectualPropertyLitC, .none, some true, some 300000, none⟩
    f8Back2.status = .determined ∧ f8Back2.liableD112Filer = .anpisArt153f8 ∧
    f8Back2.distinctAffectedMonthsCount = some 1 ∧ f8Back2.adjustedDueDay = some (ymd 2026 12 21) ∧
    back2_2.status = .determined ∧ back2_2.liableD112Filer = .anofmUnemploymentPayerArt153f4 ∧
    back2_2.distinctAffectedMonthsCount = some 1 ∧ back2_2.adjustedDueDay = some (ymd 2026 12 21) ∧
    euOmitState.status = .excludedEuMemberStateInsuranceLitC ∧ euOmitState.isCassTaxpayerOrPayer = .no ∧
    euOmitEff.status = .needsForeignInsuranceCheckArt153_2 ∧
    euContra.status = .incompatibleForeignInsuranceInputs ∧
    res1_0.status = .incompatibleScenarioInputs ∧
    tp1_5_0.status = .incompatibleScenarioInputs ∧
    back1_3.status = .incompatibleScenarioInputs ∧
    job0.status = .needsAnofmBenefitKindCheck ∧
    job1.status = .determined ∧ job1.liableD112Filer = .anofmUnemploymentPayerArt153f4 ∧
    job2.status = .determined ∧ job2.liableD112Filer = .medicalLeavePayerArt153f4OrF5 ∧
    ip7_2.status = .exemptUnderArt154_1ForThisIncome ∧ ip7_2.cassOwedOnThisIncome = .no ∧
    ip7_0.status = .incompatibleExemptionEvidence ∧
    ip7_1.status = .exemptUnderArt154_1ForThisIncome ∧ ip7_1.cassOwedOnThisIncome = .no ∧
    -- 6. P1 (`F7Ending`, `F7Both`, `F3Both`, `F7BothDup`, `F7Jan2028Only`, `F7_2022Unmodeled` from art_153_183_ab6ae851.md):
    -- Pension arrears paid Feb 2028 for Dec 2027 and Jan 2028 cover 2 qualifying months due Mon 2028-03-27, because
    -- OUG 54/2026 Art. 69(4) keeps CASS on pensions in 2028. Jul 2025 is exempt next to Aug 2025, and alone files nothing.
    (let f7End := evalArt169CassD112FilingAndDeadlineForCoveredYear
        ⟨.retroactivePensionOrBenefitArt169_3_2, 2028, 2, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
         none, none, none, none, some .cnppOrSectoralPensionHouseLitF7, [⟨2027, 12⟩], none⟩
     let f7Both := evalArt169CassD112FilingAndDeadlineForCoveredYear
        ⟨.retroactivePensionOrBenefitArt169_3_2, 2028, 2, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
         none, none, none, none, some .cnppOrSectoralPensionHouseLitF7, [⟨2027, 12⟩, ⟨2028, 1⟩], none⟩
     let f3Both := evalArt169CassD112FilingAndDeadlineForCoveredYear
        ⟨.retroactivePensionOrBenefitArt169_3_2, 2028, 2, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
         none, none, none, none, some .otherPensionPayerLitF3, [⟨2027, 12⟩, ⟨2028, 1⟩], none⟩
     let f7Dup := evalArt169CassD112FilingAndDeadlineForCoveredYear
        ⟨.retroactivePensionOrBenefitArt169_3_2, 2028, 2, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
         none, none, none, none, some .cnppOrSectoralPensionHouseLitF7, [⟨2028, 1⟩, ⟨2027, 12⟩, ⟨2027, 12⟩], none⟩
     let f7JanOnly := evalArt169CassD112FilingAndDeadlineForCoveredYear
        ⟨.retroactivePensionOrBenefitArt169_3_2, 2028, 2, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
         none, none, none, none, some .cnppOrSectoralPensionHouseLitF7, [⟨2028, 1⟩], none⟩
     let f7Jul := evalArt169CassD112FilingAndDeadlineForCoveredYear
        ⟨.retroactivePensionOrBenefitArt169_3_2, 2028, 2, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
         none, none, none, none, some .cnppOrSectoralPensionHouseLitF7, [⟨2025, 7⟩, ⟨2025, 8⟩], none⟩
     let f7JulOnly := evalArt169CassD112FilingAndDeadlineForCoveredYear
        ⟨.retroactivePensionOrBenefitArt169_3_2, 2028, 2, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
         none, none, none, none, some .cnppOrSectoralPensionHouseLitF7, [⟨2025, 7⟩], none⟩
     let f7_2022 := evalArt169CassD112FilingAndDeadlineForCoveredYear
        ⟨.retroactivePensionOrBenefitArt169_3_2, 2028, 2, some true, .notThirdParty, .notApplicableDirectPay, .notApplicableInstitutionalPayer,
         none, none, none, none, some .cnppOrSectoralPensionHouseLitF7, [⟨2022, 6⟩, ⟨2027, 12⟩], none⟩
     f7End.status = .determined ∧ f7End.distinctAffectedMonthsCount = some 1 ∧ f7End.adjustedDueDay = some (ymd 2028 3 27) ∧
     f7Both.status = .determined ∧ f7Both.liableD112Filer = .pensionPayerArt153f3OrF7 ∧
       f7Both.distinctAffectedMonthsCount = some 2 ∧ f7Both.adjustedDueDay = some (ymd 2028 3 27) ∧
     f3Both.status = .determined ∧ f3Both.liableD112Filer = .pensionPayerArt153f3OrF7 ∧
       f3Both.distinctAffectedMonthsCount = some 2 ∧ f3Both.adjustedDueDay = some (ymd 2028 3 27) ∧
     f7Dup.status = .determined ∧ f7Dup.distinctAffectedMonthsCount = some 2 ∧ f7Dup.adjustedDueDay = some (ymd 2028 3 27) ∧
     f7JanOnly.status = .determined ∧ f7JanOnly.liableD112Filer = .pensionPayerArt153f3OrF7 ∧
       f7JanOnly.declarationMode = .regularD112InPaymentMonthArt169_3_2 ∧ f7JanOnly.distinctAffectedMonthsCount = some 1 ∧
     f7Jul.status = .determined ∧ f7Jul.distinctAffectedMonthsCount = some 1 ∧
     f7JulOnly.status = .outsideArt169ScopeNoCassDue ∧ f7JulOnly.liableD112Filer = .notApplicable ∧
       f7JulOnly.declarationMode = .notApplicable ∧ f7JulOnly.distinctAffectedMonthsCount = none ∧
     f7_2022.status = .outsideSupportedHistoricalPeriod) := by
  decide +kernel

/-!
## Public rules of the monthly CASS scope

Each rule answers a month that the stored law text covers and blocks an earlier year with
`beforeCoverage`. The record of a covered month comes from the rule's `ForCoveredYear` definition.
-/

private abbrev firstCoveredYear153 : Nat := 2025

/-- A calendar month of pension income whose CASS no stored act settles waits for one
    (`Art168.evalPensionCassApplies`), unless the pension owes none on either reading. Another month, and a
    number that names no month, passes to the rule. -/
private def evalPensionMonthSettled (year month : Nat) (owesNoneEitherWay : Bool) : Verdict Unit :=
  if month < 1 || month > 12 then .value ()
  else (evalPensionCassApplies (ymd year month 1) owesNoneEitherWay).map fun _ => ()

/-- True for the two payers of pensions of `Art. 153(1) lit. f^3), f^7)`. -/
private def Art153EntityCategory.isPensionPayer : Art153EntityCategory → Bool
  | .otherPensionPayerLitF3 | .cnppOrSectoralPensionHouseLitF7 => true
  | _ => false

/-- Public rule of `evalArt153CassTaxpayerAndPayerStatusForCoveredYear`.
    An income year before 2025, the first year of the stored law text, is blocked with
    `beforeCoverage`. The status of a pension payer waits for an act from January 2029, unless the
    coordination rules exclude it. -/

def evalArt153CassTaxpayerAndPayerStatus (f : Art153TaxpayerFacts) : Verdict Art153TaxpayerResult :=
  if f.incomeYear < firstCoveredYear153 then .blocked (.beforeCoverage (ymd firstCoveredYear153 1 1))
  else
    (if f.category.isPensionPayer then
      evalPensionMonthSettled f.incomeYear f.incomeMonth (f.roCoordinationPermitsTaxpayerStatus == some false)
    else .value ()).bind fun _ =>
    .value (evalArt153CassTaxpayerAndPayerStatusForCoveredYear f)

/-- True when a pension owes no CASS whatever holds for its month: no Romanian contribution is due, the
    recipient is exempt under `Art. 154(1) lit. a), b)`, or the pension stays within the sum of
    `Art. 154(1) lit. h^2)` and `Art. 157^6`. -/
private def Art154And155ScopeFacts.isPensionCassFree (f : Art154And155ScopeFacts) : Bool :=
  f.isArt153TaxpayerConfirmed == some false || f.roReportingAndCoordinationConfirmed == some false ||
  f.exemptionCategory == .childOrStudentUnder26OrPhdOrMilitaryLitA ||
  f.exemptionCategory == .youngUpTo26ChildProtectionLitB ||
  f.monthlyPensionGrossBaniForLitH2.any (· ≤ pensionCassDeductionBani (ymd f.incomeYear f.incomeMonth 1))

/-- Public rule of `evalArt154And155CassExemptionAndScopeForCoveredYear`.
    An income year before 2025, the first year of the stored law text, is blocked with
    `beforeCoverage`. Pension income from January 2029 waits for an act, unless it owes no CASS on either
    reading. -/
def evalArt154And155CassExemptionAndScope (f : Art154And155ScopeFacts) : Verdict Art154And155ScopeResult :=
  if f.incomeYear < firstCoveredYear153 then .blocked (.beforeCoverage (ymd firstCoveredYear153 1 1))
  else
    (if f.incomeCategory == .pensionIncomeLitA2 then
      evalPensionMonthSettled f.incomeYear f.incomeMonth f.isPensionCassFree
    else .value ()).bind fun _ =>
    .value (evalArt154And155CassExemptionAndScopeForCoveredYear f)

/-- The pension months that the D112 of a pension payer declares: the reference month of `Art. 169(1) lit. a)`, or
    the months up to the payment month for which `Art. 169(3^2)` pays arrears. -/
private def Art169FilingFacts.pensionMonths (f : Art169FilingFacts) : List Art169AffectedPeriod :=
  if !f.payerCategoryArt153.any (·.isPensionPayer) then []
  else match f.scenario with
    | .monthlyEmployerOrPayerArt169_1_a => [⟨f.referenceOrPaymentYear, f.referenceOrPaymentMonth⟩]
    | .retroactivePensionOrBenefitArt169_3_2 =>
        f.affectedPeriods.filter fun p =>
          p.refYear * 12 + p.refMonth ≤ f.referenceOrPaymentYear * 12 + f.referenceOrPaymentMonth
    | _ => []

/-- Public rule of `evalArt169CassD112FilingAndDeadlineForCoveredYear`.
    A reference or payment year before 2025, the first year of the stored law text, is blocked with
    `beforeCoverage`. A pension month from January 2029 waits for an act, unless CASS is stated not to be due. -/
def evalArt169CassD112FilingAndDeadline (f : Art169FilingFacts) : Verdict Art169FilingResult :=
  if f.referenceOrPaymentYear < firstCoveredYear153 then .blocked (.beforeCoverage (ymd firstCoveredYear153 1 1))
  else
    Core.Verdict.bind
      (f.pensionMonths.foldl (fun settled p =>
        Core.Verdict.bind settled fun _ =>
          evalPensionMonthSettled p.refYear p.refMonth (f.cassDueAndQualifyingBasisConfirmed == some false))
        (.value ())) fun _ =>
    .value (evalArt169CassD112FilingAndDeadlineForCoveredYear f)

/-- A year before 2025 is before coverage for the three rules of the monthly CASS scope. -/
theorem monthly_cass_scope_blocks_a_year_before_coverage :
    (∀ f : Art153TaxpayerFacts, f.incomeYear < 2025 →
      evalArt153CassTaxpayerAndPayerStatus f = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (∀ f : Art154And155ScopeFacts, f.incomeYear < 2025 →
      evalArt154And155CassExemptionAndScope f = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (∀ f : Art169FilingFacts, f.referenceOrPaymentYear < 2025 →
      evalArt169CassD112FilingAndDeadline f = .blocked (.beforeCoverage (ymd 2025 1 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f h
    unfold evalArt153CassTaxpayerAndPayerStatus
    simp [h]
  · intro f h
    unfold evalArt154And155CassExemptionAndScope
    simp [h]
  · intro f h
    unfold evalArt169CassD112FilingAndDeadline
    simp [h]

/-- The CASS scope of a pension and of its payer around each date of `OUG nr. 54/2026 Art. 69(3)-(4)`:
    - a pension of `3,400 lei` owes CASS in December 2027 and is exempt in January 2028
      (`Art. 154(1) lit. h^2)`, `3,500 lei`), one of `3,501 lei` owes it in January and in December 2028, and
      before `Legea nr. 141/2025` none did;
    - the pension payer keeps its status and files the D112 of January 2028 by 25 February 2028;
    - from January 2029 the larger pension, the payer status, the D112 and arrears for that month wait for an
      act, and a pension of `3,500 lei` owes none on either reading. -/
theorem pension_cass_scope_and_filing_by_month :
    let pension (year month gross : Nat) :=
      (evalArt154And155CassExemptionAndScope
        ⟨year, month, some true, some true, .noneClaimed, .pensionIncomeLitA2, .none, none, some gross, none⟩).map
        (fun r => (r.status, r.cassOwedOnThisIncome))
    let payer (year month : Nat) :=
      (evalArt153CassTaxpayerAndPayerStatus
        ⟨.cnppOrSectoralPensionHouseLitF7, year, month, some true, none, none, none, none, none, none, none, none, none,
         none⟩).map (·.isCassTaxpayerOrPayer)
    let filing (year month : Nat) (due : Option Bool) :=
      (evalArt169CassD112FilingAndDeadline
        ⟨.monthlyEmployerOrPayerArt169_1_a, year, month, due, .notThirdParty, .notApplicableDirectPay,
         .notApplicableInstitutionalPayer, none, none, none, none, some .cnppOrSectoralPensionHouseLitF7, [], none⟩).map
        (fun r => (r.liableD112Filer, r.nominalDueDay))
    let arrears (paidYear paidMonth : Nat) (months : List Art169AffectedPeriod) :=
      (evalArt169CassD112FilingAndDeadline
        ⟨.retroactivePensionOrBenefitArt169_3_2, paidYear, paidMonth, some true, .notThirdParty, .notApplicableDirectPay,
         .notApplicableInstitutionalPayer, none, none, none, none, some .otherPensionPayerLitF3, months, none⟩).map
        (·.distinctAffectedMonthsCount)
    let waits := Blocker.pendingAct "pensionCassDeduction" (ymd 2029 1 1)
    pension 2025 7 400000 = .value (.outsideStatutoryIncomeEffectiveWindow, .no) ∧
    pension 2027 12 340000 = .value (.cassDueOnThisIncome, .yes) ∧
    pension 2028 1 340000 = .value (.exemptUnderArt154_1ForThisIncome, .no) ∧
    pension 2028 1 350100 = .value (.cassDueOnThisIncome, .yes) ∧
    pension 2028 12 350100 = .value (.cassDueOnThisIncome, .yes) ∧
    pension 2029 1 350100 = .blocked waits ∧
    (pension 2029 1 350000).map (·.2) = .value .no ∧
    payer 2027 12 = .value .yes ∧
    payer 2028 1 = .value .yes ∧
    payer 2029 1 = .blocked waits ∧
    filing 2028 1 (some true) = .value (.pensionPayerArt153f3OrF7, some (ymd 2028 2 25)) ∧
    filing 2029 1 (some true) = .blocked waits ∧
    filing 2029 1 (some false) = .value (.notApplicable, none) ∧
    arrears 2029 2 [⟨2028, 11⟩, ⟨2028, 12⟩] = .value (some 2) ∧
    arrears 2029 2 [⟨2028, 12⟩, ⟨2029, 1⟩] = .blocked waits := by
  decide +kernel

theorem art153_183_missing_facts_examples :
    (evalArt153CassTaxpayerAndPayerStatus
      ⟨.euEeaChCitizenOver3MonthsLitC, 2026, 5, some true, none, none, some true, some true,
       none, none, none, none, some true, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_covers_sickness_and_maternity" [], .inputFact "f_produces_effects_in_romania" []] ∧
    (evalArt170AnnualCassBaseComposition
      ⟨2026, none, [], 500000, none, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).map (·.missingFacts) =
      .value [.inputFact "f_has_salary_or_pension_art154_1_h1" []] ∧
    (evalArt180To183OptionalCassAndDeathCessation
      ⟨.noArt155IncomeLitC, 2026, ymd 2026 3 1, none, none, some false, none, none, some false, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_realizes_art155_bto_h_in_year" [], .inputFact "f_later_exempt_under_art154_in_same_year" []] := by
  decide +kernel

/-!
## 11. Art. 156, Art. 170(1)-(4) & Art. 174 / 174^1 CASS Base Helpers, Cliff Proofs & Dividend Composition
-/

/-- Art. 156: 10% CASS rate (shared with `Art168.art168StandardCassRate`). -/
def cassRate : Rate := art168StandardCassRate

/-- PFA annual CASS base in bani (`Art. 170 alin. (1)`, `Art. 174 alin. (2), (6)-(8)`).
    - `floorExempt = true` models Art. 174 alin. (7)-(8) exceptions (e.g., employee earning >= 6 MW, student, disabled).
    - `floorExempt = false` applies the mandatory 6 MW floor for any strictly positive net income `x > 0`.
    - Capped at 72 minimum gross wages in 2026 per Art. 170 alin. (1). -/
def pfaBase (minimumWage x : Bani) (floorExempt : Bool) : Bani :=
  if x ≤ 0 then 0
  else if x ≥ 72 * minimumWage then 72 * minimumWage
  else if floorExempt then x
  else if x < 6 * minimumWage then 6 * minimumWage
  else x

/-- Universal smoothness when floor-exempt: +1 ban of net income increases PFA CASS base by 0 or 1 ban (1-Lipschitz). -/
theorem pfa_exempt_lipschitz (mw x : Bani) (hmw : 0 < mw) (hx : 0 ≤ x) :
    0 ≤ pfaBase mw (x + 1) true - pfaBase mw x true ∧
    pfaBase mw (x + 1) true - pfaBase mw x true ≤ 1 := by
  unfold pfaBase
  grind

/-- Universal cliff at zero when not floor-exempt: earning the first ban of profit triggers a 6*MW base jump. -/
theorem pfa_cliff_at_zero (mw : Bani) (hmw : 0 < mw) :
    pfaBase mw 1 false - pfaBase mw 0 false = 6 * mw := by
  unfold pfaBase
  grind

/-- 2026 statutory cap invariant: PFA CASS base never exceeds `72 * mw` (Art. 170 alin. (1)). -/
theorem pfa_capped_at_72_minimum_wage (mw x : Bani) (hmw : 0 < mw) (fe : Bool) :
    pfaBase mw x fe ≤ 72 * mw := by
  unfold pfaBase
  grind

/-- Year-aware PFA annual CASS base in bani (`Art. 170 alin. (1)`, `mw` in bani):
    - `incomeYear == 2025` (or earlier): 60 minimum gross wages cap (`60 * mw`).
    - `incomeYear ≥ 2026`: 72 minimum gross wages cap (`72 * mw`, Law 239/2025 XII.19 and XIII).
    - `hasExempt = true` models `Art. 174 alin. (7)-(8)` floor exemptions; `false` applies the 6 MW floor. -/
def pfaBaseForYear (incomeYear : Nat) (minimumWage : Nat) (netPfaBani : Bani) (hasExempt : Bool) : Bani :=
  let mwB : Bani := (minimumWage : Int)
  let capMul : Bani :=
    ((RoFiscal.Parameters.Income.cassCeilingInMinimumWages.stepOn (ymd (incomeYear : Int) 1 1)).value : Int)
  if netPfaBani ≤ 0 then 0
  else if netPfaBani ≥ capMul * mwB then capMul * mwB
  else if hasExempt then netPfaBani
  else if netPfaBani < 6 * mwB then 6 * mwB
  else netPfaBani

/-- `pfaBaseForYear` for 2026 agrees identically with `pfaBase`. -/
theorem pfaBaseForYear_2026_eq_pfaBase (mw : Nat) (x : Bani) (fe : Bool) :
    pfaBaseForYear 2026 mw x fe = pfaBase (mw : Int) x fe := by
  unfold pfaBaseForYear pfaBase
  rfl

/-- Year-cap witness (`mw = 4,050 lei`): 300,000 lei PFA net caps at 60 MW (243,000 lei) in 2025
    and at 72 MW (291,600 lei) in 2026. -/
theorem pfaBaseForYear_2025_vs_2026_cap :
    pfaBaseForYear 2025 405000 30000000 false = 24300000 ∧
    pfaBaseForYear 2026 405000 30000000 false = 29160000 := by
  decide +kernel

/-- Mandatory annual CASS band base (in bani) for qualified Art. 155(1)(c)-(h) aggregate `x` and January MW `mw`. -/
def bandBase (minimumWage x : Bani) : Bani :=
  if x < 6 * minimumWage then 0
  else if x < 12 * minimumWage then 6 * minimumWage
  else if x < 24 * minimumWage then 12 * minimumWage
  else 24 * minimumWage

/-- Independent relational specification of Art. 170 alin. (3). -/
def PermittedBand (minimumWage x b : Bani) : Prop :=
  (x < 6 * minimumWage ∧ b = 0) ∨
  (6 * minimumWage ≤ x ∧ x < 12 * minimumWage ∧ b = 6 * minimumWage) ∨
  (12 * minimumWage ≤ x ∧ x < 24 * minimumWage ∧ b = 12 * minimumWage) ∨
  (24 * minimumWage ≤ x ∧ b = 24 * minimumWage)

/-- Exact rational annual CASS charge in LEI (`bandBase / 100 * 10 / 100 = bandBase / 1000`). -/
def annualChargeLei (minimumWage x : Bani) : Rat :=
  cassRate.exactLei (bandBase minimumWage x)

/-- Exact rational annual CASS charge in BANI (`bandBase * 10 / 100`). -/
def annualChargeExactBani (minimumWage x : Bani) : Rat :=
  cassRate.exactBani (bandBase minimumWage x)

/-- Specification equivalence: proves exhaustiveness, uniqueness, and exact inclusive/exclusive endpoints. -/
theorem band_spec (mw x b : Bani) (hmw : 0 < mw) :
    PermittedBand mw x b ↔ b = bandBase mw x := by
  unfold PermittedBand bandBase
  grind

/-- Base monotonicity: higher qualifying aggregate never lowers the CASS base. -/
theorem band_monotone (mw x y : Bani) (hmw : 0 < mw) (hxy : x ≤ y) :
    bandBase mw x ≤ bandBase mw y := by
  unfold bandBase
  grind

/-- Universal one-ban base cliffs at 6, 12, and 24 MW (for all `mw > 0`). -/
theorem inv_cliffs_6_12_24 (mw : Bani) (hmw : 0 < mw) :
    (bandBase mw (6 * mw - 1) = 0 ∧ bandBase mw (6 * mw) = 6 * mw) ∧
    (bandBase mw (12 * mw - 1) = 6 * mw ∧ bandBase mw (12 * mw) = 12 * mw) ∧
    (bandBase mw (24 * mw - 1) = 12 * mw ∧ bandBase mw (24 * mw) = 24 * mw) := by
  unfold bandBase
  grind

/-- Exact rational cliff witness at MW = 4,050 lei (405,000 bani):
    +1 ban from 24,299.99 lei to 24,300.00 lei jumps annual CASS from 0 to 2,430 lei,
    reducing net post-CASS cash by exactly 2,429.99 lei. -/
theorem net_drops_at_six_exact :
    let w : Bani := 405000
    annualChargeLei w (6 * w - 1) = 0 ∧
    annualChargeLei w (6 * w) = 2430 ∧
    (((6 * w : Rat) / 100 - annualChargeLei w (6 * w)) -
     (((6 * w - 1 : Bani) : Rat) / 100 - annualChargeLei w (6 * w - 1))) = -((242999 : Rat) / 100) := by
  decide +kernel

/-- D212 multi-bucket isolation model: PFA income (Art. 155(1)(b)) is never summed into the c)-h) bucket. -/
structure D212Facts where
  januaryMinimumWage : Bani
  pfaNetBani : Bani
  ipNetBani : Bani
  dividendsNetPaidBani : Bani
  otherCHBani : Bani
  cassAlreadyWithheldLei : Rat

def groupCHAggregate (inp : D212Facts) : Bani :=
  inp.ipNetBani + inp.dividendsNetPaidBani + inp.otherCHBani

def groupCHSettlementLei (inp : D212Facts) : Rat :=
  annualChargeLei inp.januaryMinimumWage (groupCHAggregate inp) - inp.cassAlreadyWithheldLei

/-- Official ANAF AJFP Ilfov D212 Worked Example 3 (2025 income, filed in 2026; MW = 4,050 lei per Art. 135^1(3)):
    IP 50,000 lei + paid net dividends 48,000 lei = 98,000 lei in c)-h); PFA 68,000 lei sits in its separate bucket;
    base 24 * 4,050 = 97,200 lei -> annual CASS 9,720 lei -> withheld 4,860 lei -> balance due 4,860 lei. -/
theorem anaf_ex3_group_b :
    let ex3 : D212Facts :=
      { januaryMinimumWage := 405000
        pfaNetBani := 6800000
        ipNetBani := 5000000
        dividendsNetPaidBani := 4800000
        otherCHBani := 0
        cassAlreadyWithheldLei := 4860 }
    groupCHAggregate ex3 = 9800000 ∧
    bandBase ex3.januaryMinimumWage (groupCHAggregate ex3) = 9720000 ∧
    annualChargeLei ex3.januaryMinimumWage (groupCHAggregate ex3) = 9720 ∧
    groupCHSettlementLei ex3 = 4860 := by
  decide +kernel

/-- Mandatory 10% CASS band charge on net dividend (in bani, floor-model helper; exact when `mw % 10 = 0`). -/
def cassOnNetBani (minimumWage grossBani : Bani) : Bani :=
  bandBase minimumWage (RoFiscal.Articles.Art94_97.netDividendBani grossBani) * 10 / 100

/-- Cash kept after both 16% dividend withholding and mandatory CASS band charge (in bani, floor-model helper). -/
def keptBani (minimumWage grossBani : Bani) : Bani :=
  RoFiscal.Articles.Art94_97.netDividendBani grossBani - cassOnNetBani minimumWage grossBani

/-- Exact-`Rat` annual CASS due in bani (`Art. 170(2)-(4)` & `Art. 156`, `mw` in bani) on a paid dividend,
    reconciling with `AnnualReturn` exact-rational band thresholds (`6 / 12 / 24 * mw`).
    Blocked as `Art94_97.dividendNetExactRat` is for a distribution year before the first stored dividend rate. -/
def cassInvestmentDueExactRat (minimumWage : Nat) (distYear : Nat) (grossBani : Bani) : Verdict Rat :=
  Core.Verdict.bind (RoFiscal.Articles.Art94_97.dividendNetExactRat distYear grossBani) fun net =>
    let baseBani : Bani :=
      if net < ((6 * minimumWage : Nat) : Rat) then 0
      else if net < ((12 * minimumWage : Nat) : Rat) then ((6 * minimumWage : Nat) : Int)
      else if net < ((24 * minimumWage : Nat) : Rat) then ((12 * minimumWage : Nat) : Int)
      else ((24 * minimumWage : Nat) : Int)
    .value (cassRate.exactBani baseBani)

/-- Payment-status evidence evaluator for dividend CASS base (`Art. 170(4)(d)`). -/
def evalDividendCassBase (minimumWage : Bani) (grossBani : Bani) (withheldBani : Option Bani) (isPaid : Option Bool) :
    Verdict Bani :=
  match isPaid with
  | none => .blocked (.missing [.inputFact "is_paid" []])
  | some false => .value 0
  | some true =>
      match withheldBani with
      | none => .blocked (.missing [.inputFact "withheld_lei" []])
      | some w => .value (bandBase minimumWage (grossBani - w))

/-- Gross-vs-net witness (`Art. 170(4)(d)`): gross 25,000 lei, 16% withheld = 4,000 lei, paid net = 21,000 lei (< 6 MW):
    net base is 0 lei, gross would falsely hit 24,300 lei, missing payment status requests `is_paid`,
    unpaid dividend yields 0 without requesting `withheld_lei`, and paid dividend without withholding requests `withheld_lei`. -/
theorem dividend_net_not_gross :
    let mw : Bani := 405000
    let gross : Bani := 2500000
    let withheld : Bani := 400000
    RoFiscal.Articles.Art94_97.taxWithheldBani gross = withheld ∧
    evalDividendCassBase mw gross (some withheld) (some true) = .value 0 ∧
    bandBase mw gross = 2430000 ∧
    evalDividendCassBase mw gross (some withheld) none = .blocked (.missing [.inputFact "is_paid" []]) ∧
    evalDividendCassBase mw gross none (some false) = .value 0 ∧
    evalDividendCassBase mw gross none (some true) = .blocked (.missing [.inputFact "withheld_lei" []]) := by
  decide +kernel

/-- Universal non-monotonicity theorem (for all `mw ≥ 100` bani and any gross dividend `g` crossing the 6 MW net cliff):
    distributing +1 ban more gross dividend strictly lowers the cash kept by the shareholder. -/
theorem kept_drops_at_threshold (mw g : Bani) (hmw : 100 ≤ mw)
    (hbelow : RoFiscal.Articles.Art94_97.netDividendBani g < 6 * mw)
    (hat : 6 * mw ≤ RoFiscal.Articles.Art94_97.netDividendBani (g + 1)) :
    keptBani mw (g + 1) < keptBani mw g := by
  unfold keptBani cassOnNetBani bandBase RoFiscal.Articles.Art94_97.netDividendBani RoFiscal.Articles.Art94_97.taxWithheldBani at *
  grind

/-- Exact-`Rat` reconciliation on the 6 / 12 / 24 MW 16%-dividend boundary points (`mw = 405,000` bani, `distYear = 2026`),
    2025 10% rate, and pre-2025 `beforeCoverage` rejection (`OUG 156/2024 Art. LXV(4)-(5)`). -/
theorem dividend_exact_rat_reconciles_with_d212 :
    let mw : Nat := 405000
    RoFiscal.Articles.Art94_97.dividendNetExactRat 2026 2892856 = .value ((60749976 : Rat) / 25) ∧
    cassInvestmentDueExactRat mw 2026 2892856 = .value 0 ∧
    RoFiscal.Articles.Art94_97.dividendNetExactRat 2026 2892857 = .value ((60749997 : Rat) / 25) ∧
    cassInvestmentDueExactRat mw 2026 2892857 = .value 0 ∧
    cassInvestmentDueExactRat mw 2026 2892858 = .value 243000 ∧
    RoFiscal.Articles.Art94_97.dividendNetExactRat 2026 5785714 = .value ((121499994 : Rat) / 25) ∧
    cassInvestmentDueExactRat mw 2026 5785714 = .value 243000 ∧
    cassInvestmentDueExactRat mw 2026 5785715 = .value 486000 ∧
    RoFiscal.Articles.Art94_97.dividendNetExactRat 2026 11571428 = .value ((242999988 : Rat) / 25) ∧
    cassInvestmentDueExactRat mw 2026 11571428 = .value 486000 ∧
    cassInvestmentDueExactRat mw 2026 11571429 = .value 972000 ∧
    RoFiscal.Articles.Art94_97.dividendNetExactRat 2025 2800000 = .value 2520000 ∧
    cassInvestmentDueExactRat mw 2025 2800000 = .value 243000 ∧
    RoFiscal.Articles.Art94_97.dividendNetExactRat 2024 2650000 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    cassInvestmentDueExactRat mw 2024 2650000 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    RoFiscal.Articles.Art94_97.dividendNetExactRat 2017 2650000 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    cassInvestmentDueExactRat mw 2017 2650000 = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

end RoFiscal.Articles.Art153_183_Cass

namespace RoFiscal.Calculations.AnnualReturn

open RoFiscal.Core

/-- The schedule gives the cap of `Art. 170(1)` in force for income of 2025 and the cap of
    `Legea 239/2025 Art. XII pct. 19` from income of 2026, and nothing before 2025. -/
theorem cassCeiling_eval (d : Day) :
    RoFiscal.Parameters.Income.cassCeilingInMinimumWages.eval d =
      if d < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
      else if d < ymd 2026 1 1 then .value 60
      else .value 72 := by
  unfold Schedule.eval Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Income.cassCeilingInMinimumWages, List.foldl,
    Option.any_none, Bool.false_eq_true, ite_false]
  by_cases h1 : d < ymd 2025 1 1
  · simp [h1]
  · by_cases h2 : d < ymd 2026 1 1
    · have h3 : ¬ ymd 2026 1 1 ≤ d := Int.not_le.mpr h2
      simp [h1, h2, h3]
    · have h3 : ymd 2026 1 1 ≤ d := Int.not_lt.mp h2
      simp [h1, h2, h3]

/-- Art. 156: 10% CASS rate. -/
def d212CassRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- `Art. 170(2)-(3)`: strict 6 / 12 / 24 MW step bands for Bucket B c)-h) CASS. -/
def computeBucketBCassBase (minimumWage : Nat) (cumulExactBani : Rat) : Nat :=
  if cumulExactBani < ((6 * minimumWage : Nat) : Rat) then 0
  else if cumulExactBani < ((12 * minimumWage : Nat) : Rat) then 6 * minimumWage
  else if cumulExactBani < ((24 * minimumWage : Nat) : Rat) then 12 * minimumWage
  else 24 * minimumWage

/-- `Art. 135^1(3)`: the gross national minimum wage in force on 1 January of the income year, in
    bani, read from its dated schedule. A wage the user gives stands in only for a year whose wage
    act is not published. A year before the schedule starts is blocked with `beforeCoverage`. -/
def januaryMinimumWageBani (incomeYear : Nat) (givenBani : Option Nat) : Verdict Nat :=
  RoFiscal.Parameters.Payroll.minimumGrossWage.evalOr givenBani (ymd incomeYear 1 1)

end RoFiscal.Calculations.AnnualReturn
