-- ABOUTME: Implements Fiscal Code Title I General Provisions (Arts. 1, 2, 4, 5, 6, 7 pct. 36 (1)-(2), 8^1(1)-(4),(6)) and Title VI Non-Resident Tax Scope (Arts. 221, 222).
-- ABOUTME: Covers tax/contribution catalogue, treaty priority, legislative amendment 6-month/Jan 1/15-day rules, norm competence & Art. 5(5) nullity, royalty definition/exclusions, POEM procedures, Title VI gross-base scope, and universal Lean kernel proofs.

import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art1_8s1_221_222

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge

/-- A statutory date that is fixed, does not arise on the selected path, or still needs facts. -/
inductive Art4And8_1DateStatus where
  | dueOnDay (day : Day)
  | notApplicableOnThisPath
  | undeterminedNeedsFacts
  deriving Repr, DecidableEq

/-!
## 1. Articles 1 & 2 — Fiscal Code Scope, Treaty Priority, State Aid & Statutory Tax/Contribution Catalogue
Covers `Art. 1(1)-(4)`, `Art. 2(1)(a)-(j)` (incl. `a^1`), `Art. 2(2)(a)-(c)`.
-/

inductive Art2TaxOrContributionKind where
  | corporateIncomeTaxArt2_1_a
  | supplementaryTaxArt2_1_a_1
  | microEnterpriseIncomeTaxArt2_1_b
  | personalIncomeTaxArt2_1_c
  | nonResidentWithholdingTaxArt2_1_d
  | representativeOfficeTaxArt2_1_e
  | valueAddedTaxArt2_1_f
  | exciseDutiesArt2_1_g
  | localTaxesAndFeesArt2_1_h
  | constructionTaxArt2_1_i
  | specialHighValuePropertyTaxArt2_1_j
  | socialInsuranceContributionCasArt2_2_a
  | healthInsuranceContributionCassArt2_2_b
  | workInsuranceContributionCamArt2_2_c
  | outsideArt2FiscalCodeCatalogue
  | unknown
  deriving Repr, DecidableEq

structure Art1And2ScopeFacts where
  taxOrContribution : Art2TaxOrContributionKind
  conflictsWithTreatyBindingRomaniaArt1_3 : Option Bool
  constitutesStateAidMeasureArt1_4 : Option Bool
  deriving Repr, DecidableEq

inductive Art1And2FrameworkStatus where
  | governedByFiscalCodeAndCpfArt1_1_2
  | treatyProvisionPrevailsOverCodeArt1_3
  | outsideArt2FiscalCodeCatalogue
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art2DestinationBudget where
  | budgetNotAssignedByArt2SeeBudgetLawsArt1_1
  | localBudgetsArt2_1_h
  | stateSocialInsuranceBudgetCasArt2_2_a
  | singleNationalHealthFundCassArt2_2_b
  | generalConsolidatedBudgetCamArt2_2_c
  | notApplicableOutsideCode
  | undeterminedNeedsTaxKind
  deriving Repr, DecidableEq

inductive Art1_4StateAidStatus where
  | mustComplyWithStateAidLegislationArt1_4
  | standardMeasureNoSpecialStateAidRegime
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

structure Art1And2ScopeResult where
  governingFramework : Art1And2FrameworkStatus
  destinationBudget : Art2DestinationBudget
  stateAidComplianceStatus : Art1_4StateAidStatus
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- `Art. 1(1)-(4), 2(1)-(2)`: Classifies taxes and mandatory social contributions governed by
    the Fiscal Code (administered under the Fiscal Procedure Code per Art. 1(2)), enforces treaty
    priority over conflicting Fiscal Code rules (Art. 1(3)), and flags mandatory state-aid
    legislation compliance (Art. 1(4)). A destination budget is named only where the text assigns
    one: local taxes and the three contributions of Art. 2(2). Art. 1(1) lists the remaining
    budgets collectively, so the split of every other tax is left to the budget laws. -/
def evalArt1And2ScopeTreatyPriorityAndTaxCatalogue (f : Art1And2ScopeFacts) :
    Verdict Art1And2ScopeResult :=
  let aidSt : Art1_4StateAidStatus :=
    match f.constitutesStateAidMeasureArt1_4 with
    | some true => .mustComplyWithStateAidLegislationArt1_4
    | some false => .standardMeasureNoSpecialStateAidRegime
    | none => .undeterminedNeedsEvidence
  let missingAid : List FactKey :=
    if f.constitutesStateAidMeasureArt1_4.isNone then
      [.inputFact "f_constitutes_state_aid_measure_art1_4" []]
    else []
  match f.taxOrContribution with
  | .unknown =>
      .value ⟨.needsEvidence, .undeterminedNeedsTaxKind, aidSt, [.inputFact "f_tax_or_contribution" []]⟩
  | .outsideArt2FiscalCodeCatalogue =>
      .value ⟨.outsideArt2FiscalCodeCatalogue, .notApplicableOutsideCode, aidSt, missingAid⟩
  | k =>
      let budget : Art2DestinationBudget :=
        match k with
        | .localTaxesAndFeesArt2_1_h => .localBudgetsArt2_1_h
        | .socialInsuranceContributionCasArt2_2_a => .stateSocialInsuranceBudgetCasArt2_2_a
        | .healthInsuranceContributionCassArt2_2_b => .singleNationalHealthFundCassArt2_2_b
        | .workInsuranceContributionCamArt2_2_c => .generalConsolidatedBudgetCamArt2_2_c
        | _ => .budgetNotAssignedByArt2SeeBudgetLawsArt1_1
      let (fw, missingFw) : Art1And2FrameworkStatus × List FactKey :=
        match f.conflictsWithTreatyBindingRomaniaArt1_3 with
        | some true => (.treatyProvisionPrevailsOverCodeArt1_3, [])
        | some false => (.governedByFiscalCodeAndCpfArt1_1_2, [])
        | none => (.needsEvidence, [.inputFact "f_conflicts_with_treaty_binding_romania_art1_3" []])
      .value ⟨fw, budget, aidSt, missingFw ++ missingAid⟩

/-!
## 2. Article 4 — Fiscal Code Amendment, 6-Month / 1 January / 15-Day Commencement & Art. 4(4) Exceptions
Covers `Art. 4(1)-(4)`.
-/

/-- Exact civil-date check for 1 January using `RoFiscal.Core.dayToYmd`. -/
def isJanuary1Day (d : Day) : Bool :=
  let (_, month, dom) := Core.dayToYmd d
  month == 1 && dom == 1

inductive Art4InstrumentKind where
  | lawAdoptedByParliamentArt4_1
  | governmentOrdinanceArt4_3
  | otherNonStatutoryAct
  | unknown
  deriving Repr, DecidableEq

inductive Art4_4ExceptionGround where
  | noneStandardAmendment
  | internationalCommitmentsOfRomaniaArt4_4
  | extraordinaryEuExcessiveDeficitProcedureArt4_4
  | unknown
  deriving Repr, DecidableEq

structure Art4AmendmentFacts where
  instrumentKind : Art4InstrumentKind
  isTaxIncreaseNewTaxOrReliefCutArt4_2 : Option Bool
  exceptionGroundArt4_4 : Art4_4ExceptionGround
  publicationDate : Option Day
  proposedEntryIntoForceDate : Option Day
  modifiedAgainWithinSameYear : Option Bool
  deriving Repr, DecidableEq

inductive Art4CommencementStatus where
  | compliantLawAmendmentArt4_1_2
  | compliantOrdinanceAmendmentArt4_3
  | exemptFrom6MonthAndJan1UnderArt4_4
  | invalidMustAmendByLawOrOrdinanceArt4_1_3
  | breachLawBelow6MonthMinimumArt4_1
  | breachArt4_2MustStartJan1AndStayStableAllYear
  | breachOrdinanceCannotShortenArt4_2TaxIncreaseArt4_3
  | breachOrdinanceBelow15DayMinimumArt4_3
  | needsEvidence
  deriving Repr, DecidableEq

structure Art4AmendmentResult where
  commencementStatus : Art4CommencementStatus
  earliestLaw6MonthDate : Art4And8_1DateStatus
  earliestOrdinance15DayDate : Art4And8_1DateStatus
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- `Art. 4(4)`: whether the exception to Art. 4(1)-(2) is available. International commitments cover
    any amendment. The excessive-deficit ground covers exclusively the new or increased taxes and
    reduced reliefs of Art. 4(2). -/
def art4_4ExceptionApplies (f : Art4AmendmentFacts) : Option Bool :=
  match f.exceptionGroundArt4_4 with
  | .noneStandardAmendment => some false
  | .internationalCommitmentsOfRomaniaArt4_4 => some true
  | .extraordinaryEuExcessiveDeficitProcedureArt4_4 => f.isTaxIncreaseNewTaxOrReliefCutArt4_2
  | .unknown => none

/-- The minimum interval between publication and entry into force that governs an amendment. -/
inductive Art4MinimumTerm where
  | sixMonthsArt4_1
  | fifteenDaysArt4_3
  | noneUnderArt4_4
  deriving Repr, DecidableEq

/-- `Art. 4(1),(3),(4)`: selects the governing minimum term. Art. 4(4) lifts only Art. 4(1)-(2), so an
    excepted ordinance keeps the 15-day floor of Art. 4(3). An ordinance may not shorten the
    6-month term for an Art. 4(2) change. -/
def art4MinimumTerm (f : Art4AmendmentFacts) : Option Art4MinimumTerm :=
  match f.instrumentKind, art4_4ExceptionApplies f with
  | .lawAdoptedByParliamentArt4_1, some true => some .noneUnderArt4_4
  | .lawAdoptedByParliamentArt4_1, some false => some .sixMonthsArt4_1
  | .governmentOrdinanceArt4_3, some true => some .fifteenDaysArt4_3
  | .governmentOrdinanceArt4_3, some false =>
      f.isTaxIncreaseNewTaxOrReliefCutArt4_2.map fun inc =>
        if inc then .sixMonthsArt4_1 else .fifteenDaysArt4_3
  | _, _ => none

/-- `Art. 4(1)-(4)`: Validates Fiscal Code amendment commencement rules — 6-month minimum after
    Official Gazette publication (Art. 4(1)), 1 January start and full-year stability for
    new/increased taxes or reduced reliefs (Art. 4(2)), 15-day minimum for government ordinances
    (Art. 4(3)), and Art. 4(4) exceptions for international commitments and extraordinary EU
    excessive budget deficit procedures. Only the date of the governing term is reported. -/
def evalArt4FiscalCodeAmendmentCommencement (f : Art4AmendmentFacts) :
    Verdict Art4AmendmentResult :=
  let isLaw := f.instrumentKind == .lawAdoptedByParliamentArt4_1
  let earliest (term : Day → Day) : Art4And8_1DateStatus :=
    match f.publicationDate with
    | some pub => .dueOnDay (term pub)
    | none => .undeterminedNeedsFacts
  let missingDates : List FactKey :=
    (if f.publicationDate.isNone then [.inputFact "f_publication_date" []] else []) ++
    (if f.proposedEntryIntoForceDate.isNone then [.inputFact "f_proposed_entry_into_force_date" []] else [])
  if f.instrumentKind == .otherNonStatutoryAct then
    .value ⟨.invalidMustAmendByLawOrOrdinanceArt4_1_3, .notApplicableOnThisPath, .notApplicableOnThisPath, []⟩
  else
    match art4MinimumTerm f with
    | none =>
        let missingTerm : List FactKey :=
          if f.instrumentKind == .unknown then
            [.inputFact "f_instrument_kind" []]
          else if f.exceptionGroundArt4_4 == .unknown then
            [.inputFact "f_exception_ground_art4_4" []]
          else
            [.inputFact "f_is_tax_increase_new_tax_or_relief_cut_art4_2" []]
        .value ⟨.needsEvidence, .undeterminedNeedsFacts,
                if isLaw then .notApplicableOnThisPath else .undeterminedNeedsFacts, missingTerm⟩
    | some .noneUnderArt4_4 =>
        .value ⟨.exemptFrom6MonthAndJan1UnderArt4_4, .notApplicableOnThisPath, .notApplicableOnThisPath, []⟩
    | some .fifteenDaysArt4_3 =>
        let (status, missing) : Art4CommencementStatus × List FactKey :=
          match f.publicationDate, f.proposedEntryIntoForceDate with
          | some pub, some eff =>
              if eff < pub + 15 then (.breachOrdinanceBelow15DayMinimumArt4_3, [])
              else if art4_4ExceptionApplies f == some true then (.exemptFrom6MonthAndJan1UnderArt4_4, [])
              else (.compliantOrdinanceAmendmentArt4_3, [])
          | _, _ => (.needsEvidence, missingDates)
        .value ⟨status, .notApplicableOnThisPath, earliest (· + 15), missing⟩
    | some .sixMonthsArt4_1 =>
        let (status, missing) : Art4CommencementStatus × List FactKey :=
          match f.publicationDate, f.proposedEntryIntoForceDate with
          | some pub, some eff =>
              if eff < addMonthsToDay pub 6 then
                if isLaw then (.breachLawBelow6MonthMinimumArt4_1, [])
                else (.breachOrdinanceCannotShortenArt4_2TaxIncreaseArt4_3, [])
              else
                match f.isTaxIncreaseNewTaxOrReliefCutArt4_2, f.modifiedAgainWithinSameYear with
                | none, _ => (.needsEvidence, [.inputFact "f_is_tax_increase_new_tax_or_relief_cut_art4_2" []])
                | some true, some true => (.breachArt4_2MustStartJan1AndStayStableAllYear, [])
                | some true, stable =>
                    if !isJanuary1Day eff then (.breachArt4_2MustStartJan1AndStayStableAllYear, [])
                    else if stable == none then (.needsEvidence, [.inputFact "f_modified_again_within_same_year" []])
                    else if isLaw then (.compliantLawAmendmentArt4_1_2, [])
                    else (.compliantOrdinanceAmendmentArt4_3, [])
                | some false, _ => (.compliantLawAmendmentArt4_1_2, [])
          | _, _ => (.needsEvidence, missingDates)
        .value ⟨status, earliest (addMonthsToDay · 6), .notApplicableOnThisPath, missing⟩

/-!
## 3. Articles 5 & 6 — Implementing Norms Competence, Publication, Art. 5(5) Absolute Nullity & Central Fiscal Commission
Covers `Art. 5(1)-(5)`, `Art. 6`. (Note: `Art. 5(6)` annual MF publication compilation remains honestly unimplemented.)
-/

inductive Art5And6InstrumentKind where
  | methodologicalNormsByGovDecisionArt5_3
  | uniformApplicationOrderByFinanceMinisterArt5_4
  | consolidatedBudgetAdminOrderByAnafPresidentArt5_4
  | localTaxAdminJointOrderFinanceAndAdminMinistersArt5_4
  | centralFiscalCommissionDecisionArt6
  | normIssuedByOtherGovSubordinateInstitutionArt5_5
  | unknown
  deriving Repr, DecidableEq

structure Art5And6CompetenceFacts where
  instrumentKind : Art5And6InstrumentKind
  issuedByStatutorilyCompetentAuthority : Option Bool
  publishedInOfficialGazettePartI : Option Bool
  expresslyAuthorizedByFiscalCodeExceptionArt5_5 : Option Bool
  deriving Repr, DecidableEq

inductive Art5And6ValidityStatus where
  | validCompetentNormOrCommissionDecisionArt5_6
  | absoluteNullityUnauthorizedSubordinateInstitutionArt5_5
  | invalidWrongIssuingAuthorityOrUnpublishedArt5_3_4
  | needsEvidence
  deriving Repr, DecidableEq

structure Art5And6CompetenceResult where
  validityStatus : Art5And6ValidityStatus
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- `Art. 5(1)-(5), 6`: Verifies issuing authority competence and Official Gazette Part I
    publication for methodological norms (Gov. Decision), Finance Minister orders, ANAF President
    orders, joint local-tax orders, and Central Fiscal Commission uniform-application decisions,
    and enforces absolute nullity under Art. 5(5) for unauthorized norms by other government-
    subordinate public institutions. Commission decisions are approved by ministerial order and
    published under `CPF Art. 5(7)`. Art. 5(4) does not restate publication for joint orders; that
    duty comes from the general rule for normative ministerial orders, `Law 24/2000 Art. 11`. -/
def evalArt5And6ImplementingNormsAndCompetence (f : Art5And6CompetenceFacts) :
    Verdict Art5And6CompetenceResult :=
  let missingCompPub : List FactKey :=
    (if f.issuedByStatutorilyCompetentAuthority.isNone then
      [.inputFact "f_issued_by_statutorily_competent_authority" []] else []) ++
    (if f.publishedInOfficialGazettePartI.isNone then
      [.inputFact "f_published_in_official_gazette_part_i" []] else [])
  match f.instrumentKind with
  | .unknown => .value ⟨.needsEvidence, [.inputFact "f_instrument_kind" []]⟩
  | .normIssuedByOtherGovSubordinateInstitutionArt5_5 =>
      match f.expresslyAuthorizedByFiscalCodeExceptionArt5_5 with
      | some false => .value ⟨.absoluteNullityUnauthorizedSubordinateInstitutionArt5_5, []⟩
      | none => .value ⟨.needsEvidence, [.inputFact "f_expressly_authorized_by_fiscal_code_exception_art5_5" []]⟩
      | some true =>
          if f.issuedByStatutorilyCompetentAuthority == some false ||
             f.publishedInOfficialGazettePartI == some false then
            .value ⟨.invalidWrongIssuingAuthorityOrUnpublishedArt5_3_4, []⟩
          else if f.issuedByStatutorilyCompetentAuthority == some true &&
                  f.publishedInOfficialGazettePartI == some true then
            .value ⟨.validCompetentNormOrCommissionDecisionArt5_6, []⟩
          else
            .value ⟨.needsEvidence, missingCompPub⟩
  | .methodologicalNormsByGovDecisionArt5_3
  | .uniformApplicationOrderByFinanceMinisterArt5_4
  | .consolidatedBudgetAdminOrderByAnafPresidentArt5_4
  | .localTaxAdminJointOrderFinanceAndAdminMinistersArt5_4
  | .centralFiscalCommissionDecisionArt6 =>
      if f.issuedByStatutorilyCompetentAuthority == some false ||
         f.publishedInOfficialGazettePartI == some false then
        .value ⟨.invalidWrongIssuingAuthorityOrUnpublishedArt5_3_4, []⟩
      else if f.issuedByStatutorilyCompetentAuthority == some true &&
              f.publishedInOfficialGazettePartI == some true then
        .value ⟨.validCompetentNormOrCommissionDecisionArt5_6, []⟩
      else
        .value ⟨.needsEvidence, missingCompPub⟩

/-!
## 4. Article 7 pct. 36 (1)-(2) — Royalty Definition & Statutory Exclusions
Covers `Art. 7 pct. 36 (1)(a)-(f)`, `Art. 7 pct. 36 (2)(a)-(f)` + `HG 1/2016 Titlul VI pct. 2`.
-/

inductive Art7PaymentNature where
  | copyrightLiteraryArtisticScientificOrFilmRecordingArt7_1_a
  | recordingOrPublicTransmissionRightsArt7_1_b
  | patentTrademarkFranchiseFormulaOrSoftwareUseArt7_1_c
  | industrialCommercialScientificEquipmentOrCableArt7_1_d
  | knowHowArt7_1_e
  | naturalPersonNameOrImageRightsArt7_1_f
  | outrightAcquisitionOfFullOwnershipArt7_2_a
  | softwareSolelyForOperationInstallCustomUpdateArt7_2_b
  | outrightSoftwareCopyrightOrLimitedUserDistCopyArt7_2_c
  | distributionRightsWithoutReproductionArt7_2_d
  | satelliteTransponderOrPipelineAccessWithoutPossessionArt7_2_e
  | telecomRoamingRadioFrequencyOrInterOperatorCommsArt7_2_f
  | otherPaymentOutsideArt7_1
  | unknown
  deriving Repr, DecidableEq

structure Art7RoyaltyFacts where
  paymentNature : Art7PaymentNature
  coveredByAnArt7_2Exclusion : Option Bool
  arisesUnderTitleVIIOrVIII : Option Bool
  deriving Repr, DecidableEq

inductive Art7RoyaltyClassification where
  | qualifiesAsRoyaltyArt7_1
  | excludedNotRoyaltyArt7_2
  | outsideArt7_1RoyaltyScope
  | definitionNotApplicableTitlesVIIAndVIII
  | contradictoryArt7_2ExclusionFacts
  | needsEvidence
  deriving Repr, DecidableEq

structure Art7RoyaltyResult where
  royaltyClassification : Art7RoyaltyClassification
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- The payment natures that Art. 7 pct. 36 (2)(a)-(f) itself excludes from royalties. -/
def Art7PaymentNature.isArt7_2Exclusion : Art7PaymentNature → Bool
  | .outrightAcquisitionOfFullOwnershipArt7_2_a
  | .softwareSolelyForOperationInstallCustomUpdateArt7_2_b
  | .outrightSoftwareCopyrightOrLimitedUserDistCopyArt7_2_c
  | .distributionRightsWithoutReproductionArt7_2_d
  | .satelliteTransponderOrPipelineAccessWithoutPossessionArt7_2_e
  | .telecomRoamingRadioFrequencyOrInterOperatorCommsArt7_2_f => true
  | _ => false

/-- `Art. 7 pct. 36 (1)-(2)` & `HG Titlul VI pct. 2`: Classifies payments for the use or right to use
    copyright, recordings/broadcasts, patents/trademarks/franchises/software, industrial/commercial/
    scientific equipment, know-how, and personal name/image as royalties, and enforces all six
    statutory exclusions (outright acquisitions, operational software licenses, distribution without
    reproduction, transponder/cable access without possession, and telecom roaming/radio/inter-
    operator payments). The Art. 7 definitions do not govern Titles VII (VAT) and VIII (excises).
    An exclusion selected together with a denial that any exclusion applies is reported as
    contradictory. -/
def evalArt7RoyaltyDefinitionAndExclusions (f : Art7RoyaltyFacts) :
    Verdict Art7RoyaltyResult :=
  if f.arisesUnderTitleVIIOrVIII == some true then
    .value ⟨.definitionNotApplicableTitlesVIIAndVIII, []⟩
  else if f.paymentNature.isArt7_2Exclusion && f.coveredByAnArt7_2Exclusion == some false then
    .value ⟨.contradictoryArt7_2ExclusionFacts, []⟩
  else if f.arisesUnderTitleVIIOrVIII == none || f.paymentNature == .unknown then
    let missing : List FactKey :=
      (if f.arisesUnderTitleVIIOrVIII.isNone then [.inputFact "f_arises_under_title_vii_or_viii" []] else []) ++
      (if f.paymentNature == .unknown then [.inputFact "f_payment_nature" []] else [])
    .value ⟨.needsEvidence, missing⟩
  else if f.paymentNature == .otherPaymentOutsideArt7_1 then
    .value ⟨.outsideArt7_1RoyaltyScope, []⟩
  else if f.paymentNature.isArt7_2Exclusion then
    .value ⟨.excludedNotRoyaltyArt7_2, []⟩
  else
    match f.coveredByAnArt7_2Exclusion with
    | some true => .value ⟨.excludedNotRoyaltyArt7_2, []⟩
    | some false => .value ⟨.qualifiesAsRoyaltyArt7_1, []⟩
    | none => .value ⟨.needsEvidence, [.inputFact "f_covered_by_an_art7_2_exclusion" []]⟩

/-!
## 5. Article 8^1(1)-(4), (6) — Foreign Legal Entity Place of Effective Management (POEM) Procedure & Compliance
Covers `Art. 8^1(1)-(4)`, `Art. 8^1(6)` (complements `CitResidual.evalPoem`; preserves protected `8^1(5)` and interpretive `8^1(7)`).
-/

inductive Art8_1ProcedureTrack where
  | dualResidencyTreatyTieBreakArt8_1_1
      (treatyAllocatesResidenceToRomania : Option Bool)
  | residencyDossierAndAnafDeterminationArt8_1_2_3
      (art230_8QuestionnaireFiled : Option Bool)
      (allFiveAttachmentsAtoEProvided : Option Bool)
      (anafDeterminedRoPoem : Option Bool)
      (ownershipChangeDate : Option Day)
      (anafNotificationDate : Option Day)
  | postDeterminationObligationsArt8_1_4
      (anafNotificationDate : Option Day)
      (registeredWithin30DaysArt8_1_4_a : Option Bool)
      (keepsBoardAndShareholderMinutesArt8_1_4_b : Option Bool)
      (keepsRoAccountingAndFinStatementsArt8_1_4_c : Option Bool)
      (registeredForCitArt8_1_4_d : Option Bool)
      (maintainsRoResidenceAtLeast1FiscalYearArt8_1_4_e : Option Bool)
  | exOfficioRegistrationArt8_1_6
      (failedTaxRegistrationObligation : Option Bool)
      (anafExOfficioOrOtherAuthorityRequest : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art8_1ProcedureFacts where
  track : Art8_1ProcedureTrack
  deriving Repr, DecidableEq

inductive Art8_1ProcedureStatus where
  | residentInRomaniaPerTreatyTieBreakArt8_1_1
  | retainsForeignResidencePerTreatyTieBreakArt8_1_1
  | anafDeterminedRomanianPoemResidenceArt8_1_2_3
  | anafDeterminedRetainsForeignResidenceArt8_1_3
  | incompleteResidencyDossierMissingQuestionnaireOrAttachmentsArt8_1_2
  | compliantAllFiveArt8_1_4Obligations
  | breachArt8_1_4ResidencyObligations
  | subjectToExOfficioPoemRegistrationUnderCpfArt8_1_6
  | notSubjectToExOfficioRegistrationArt8_1_6
  | needsEvidence
  deriving Repr, DecidableEq

structure Art8_1ProcedureResult where
  procedureStatus : Art8_1ProcedureStatus
  registrationDeadline30Days : Art4And8_1DateStatus
  ownershipChangeNoticeDeadline45Days : Art4And8_1DateStatus
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- `CPF Art. 75` & `CPC Art. 181(1) pct. 2, (2)`: end of a term of `days` free days. Neither the day
    of the event nor the day of expiry counts, and a non-working last day rolls forward. -/
def freeDayDeadline (event : Option Day) (days : Nat) : Verdict Art4And8_1DateStatus :=
  match event with
  | none => .value .undeterminedNeedsFacts
  | some d => Core.Verdict.bind (evalNextWorkingDayVerdict (d + days + 1)) fun due => .value (.dueOnDay due)

/-- `Art. 8^1(1)-(4), (6)` & `CPF Art. 75`: Evaluates treaty tie-break residency routing
    (Art. 8^1(1)), completeness of the Art. 230(8) questionnaire and five mandatory attachments
    (a)-(e) with ANAF notification and 45-day ownership-change deadline (Art. 8^1(2)-(3)), all
    five post-determination compliance duties including 30-day registration, minutes, Romanian
    accounting, CIT registration, and 1-fiscal-year minimum (Art. 8^1(4)), and ANAF ex officio
    POEM registration under the CPF (Art. 8^1(6)). The 30-day registration term runs only for an
    entity notified as resident in Romania, and the 45-day term only once a registry extract has
    been filed with a complete dossier. -/
def evalArt8s1ForeignEntityPoemProcedureAndObligations (f : Art8_1ProcedureFacts) :
    Verdict Art8_1ProcedureResult :=
  match f.track with
  | .unknown =>
      .value ⟨.needsEvidence, .undeterminedNeedsFacts, .undeterminedNeedsFacts, [.inputFact "f_track" []]⟩
  | .dualResidencyTreatyTieBreakArt8_1_1 roOpt =>
      let (status, missing) : Art8_1ProcedureStatus × List FactKey :=
        match roOpt with
        | some true => (.residentInRomaniaPerTreatyTieBreakArt8_1_1, [])
        | some false => (.retainsForeignResidencePerTreatyTieBreakArt8_1_1, [])
        | none => (.needsEvidence, [.inputFact "f_track_dual_residency_treaty_tie_break_art8_1_1_treaty_allocates_residence_to_romania" []])
      .value ⟨status, .notApplicableOnThisPath, .notApplicableOnThisPath, missing⟩
  | .residencyDossierAndAnafDeterminationArt8_1_2_3 qOpt attOpt detOpt ownChgOpt notifOpt =>
      if qOpt == some false || attOpt == some false then
        .value ⟨.incompleteResidencyDossierMissingQuestionnaireOrAttachmentsArt8_1_2,
                .notApplicableOnThisPath, .notApplicableOnThisPath, []⟩
      else if qOpt == some true && attOpt == some true then
        let missingOwn : List FactKey :=
          if ownChgOpt.isNone then
            [.inputFact "f_track_residency_dossier_and_anaf_determination_art8_1_2_3_ownership_change_date" []]
          else []
        Core.Verdict.bind (freeDayDeadline ownChgOpt 45) fun ownDue =>
          match detOpt with
          | some true =>
              let missingNotif : List FactKey :=
                if notifOpt.isNone then
                  [.inputFact "f_track_residency_dossier_and_anaf_determination_art8_1_2_3_anaf_notification_date" []]
                else []
              Core.Verdict.bind (freeDayDeadline notifOpt 30) fun regDue =>
                .value ⟨.anafDeterminedRomanianPoemResidenceArt8_1_2_3, regDue, ownDue, missingNotif ++ missingOwn⟩
          | some false =>
              .value ⟨.anafDeterminedRetainsForeignResidenceArt8_1_3, .notApplicableOnThisPath, ownDue, missingOwn⟩
          | none =>
              .value ⟨.needsEvidence, .undeterminedNeedsFacts, ownDue,
                [.inputFact "f_track_residency_dossier_and_anaf_determination_art8_1_2_3_anaf_determined_ro_poem" []]⟩
      else
        let missingDossier : List FactKey :=
          (if qOpt.isNone then [.inputFact "f_track_residency_dossier_and_anaf_determination_art8_1_2_3_art230_8_questionnaire_filed" []] else []) ++
          (if attOpt.isNone then [.inputFact "f_track_residency_dossier_and_anaf_determination_art8_1_2_3_all_five_attachments_ato_e_provided" []] else [])
        .value ⟨.needsEvidence, .undeterminedNeedsFacts, .undeterminedNeedsFacts, missingDossier⟩
  | .postDeterminationObligationsArt8_1_4 notifOpt reg30Opt minOpt accOpt citOpt yrOpt =>
      let missingNotif : List FactKey :=
        if notifOpt.isNone then
          [.inputFact "f_track_post_determination_obligations_art8_1_4_anaf_notification_date" []]
        else []
      Core.Verdict.bind (freeDayDeadline notifOpt 30) fun regDue =>
        if reg30Opt == some false || minOpt == some false || accOpt == some false ||
           citOpt == some false || yrOpt == some false then
          .value ⟨.breachArt8_1_4ResidencyObligations, regDue, .notApplicableOnThisPath, missingNotif⟩
        else if reg30Opt == some true && minOpt == some true && accOpt == some true &&
                citOpt == some true && yrOpt == some true then
          .value ⟨.compliantAllFiveArt8_1_4Obligations, regDue, .notApplicableOnThisPath, missingNotif⟩
        else
          let missingObl : List FactKey :=
            (if reg30Opt.isNone then [.inputFact "f_track_post_determination_obligations_art8_1_4_registered_within30_days_art8_1_4_a" []] else []) ++
            (if minOpt.isNone then [.inputFact "f_track_post_determination_obligations_art8_1_4_keeps_board_and_shareholder_minutes_art8_1_4_b" []] else []) ++
            (if accOpt.isNone then [.inputFact "f_track_post_determination_obligations_art8_1_4_keeps_ro_accounting_and_fin_statements_art8_1_4_c" []] else []) ++
            (if citOpt.isNone then [.inputFact "f_track_post_determination_obligations_art8_1_4_registered_for_cit_art8_1_4_d" []] else []) ++
            (if yrOpt.isNone then [.inputFact "f_track_post_determination_obligations_art8_1_4_maintains_ro_residence_at_least1_fiscal_year_art8_1_4_e" []] else [])
          .value ⟨.needsEvidence, regDue, .notApplicableOnThisPath, missingObl⟩
  | .exOfficioRegistrationArt8_1_6 failOpt reqOpt =>
      let (status, missing) : Art8_1ProcedureStatus × List FactKey :=
        if failOpt == some false || reqOpt == some false then
          (.notSubjectToExOfficioRegistrationArt8_1_6, [])
        else if failOpt == some true && reqOpt == some true then
          (.subjectToExOfficioPoemRegistrationUnderCpfArt8_1_6, [])
        else
          let m : List FactKey :=
            (if failOpt.isNone then [.inputFact "f_track_ex_officio_registration_art8_1_6_failed_tax_registration_obligation" []] else []) ++
            (if reqOpt.isNone then [.inputFact "f_track_ex_officio_registration_art8_1_6_anaf_ex_officio_or_other_authority_request" []] else [])
          (.needsEvidence, m)
      .value ⟨status, .notApplicableOnThisPath, .notApplicableOnThisPath, missing⟩

/-!
## 6. Articles 221 & 222 — Title VI Non-Resident Taxpayer Status & Gross Taxable Income Scope
Covers `Art. 221`, `Art. 222` (complements `TitleVI.evalTitleVIRouted` and `evalTitleVIInitial`).
-/

structure Art221And222ScopeFacts where
  recipientIsNonResidentArt7 : Option Bool
  incomeIsTaxableRomanianSourceArt223 : Option Bool
  exemptUnderArt229OrTreatyZeroCap : Option Bool
  grossTaxableIncomeBani : Option Nat
  deriving Repr, DecidableEq

inductive Art221TaxpayerStatus where
  | titleVINonResidentTaxpayerLiableArt221
  | exemptFromPaymentUnderArt229OrTreaty
  | notTitleVITaxpayerResidentOrNoRoTaxableIncome
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art222GrossBaseScope where
  | taxAppliesToGrossTaxableRomanianSourceIncomeArt222
  | notApplicableOutsideTitleVILiability
  | needsEvidence
  deriving Repr, DecidableEq

structure Art221And222ScopeResult where
  taxpayerStatusArt221 : Art221TaxpayerStatus
  grossBaseScopeArt222 : Art222GrossBaseScope
  taxableGrossBaseBani : Option Nat
  missingFacts : List FactKey := []
  deriving Repr, DecidableEq

/-- `Art. 221, 222`: Establishes Title VI non-resident taxpayer status and payment duty when a
    non-resident obtains taxable Romanian-source income (Art. 221) and confirms that Title VI tax
    applies to the gross taxable Romanian-source income (Art. 222), distinguishing residents,
    non-Romanian-source income, and Art. 229/treaty exemptions. Arts. 225-227 let eligible EU/EEA
    or treaty-state residents later regularise on net profit or income, with the withheld tax as an
    advance payment; that election does not change the gross base at withholding. -/
def evalArt221And222NonResidentTaxpayerAndGrossBaseScope (f : Art221And222ScopeFacts) :
    Verdict Art221And222ScopeResult :=
  if f.recipientIsNonResidentArt7 == some false || f.incomeIsTaxableRomanianSourceArt223 == some false then
    .value ⟨.notTitleVITaxpayerResidentOrNoRoTaxableIncome, .notApplicableOutsideTitleVILiability, none, []⟩
  else if f.recipientIsNonResidentArt7 == some true && f.incomeIsTaxableRomanianSourceArt223 == some true then
    match f.exemptUnderArt229OrTreatyZeroCap with
    | some true =>
        .value ⟨.exemptFromPaymentUnderArt229OrTreaty, .notApplicableOutsideTitleVILiability, none, []⟩
    | some false =>
        let missingGross : List FactKey :=
          if f.grossTaxableIncomeBani.isNone then [.inputFact "f_gross_taxable_income_lei" []] else []
        .value ⟨.titleVINonResidentTaxpayerLiableArt221,
                .taxAppliesToGrossTaxableRomanianSourceIncomeArt222,
                f.grossTaxableIncomeBani, missingGross⟩
    | none =>
        .value ⟨.needsEvidence, .needsEvidence, none, [.inputFact "f_exempt_under_art229_or_treaty_zero_cap" []]⟩
  else
    let missingGate : List FactKey :=
      (if f.recipientIsNonResidentArt7.isNone then [.inputFact "f_recipient_is_non_resident_art7" []] else []) ++
      (if f.incomeIsTaxableRomanianSourceArt223.isNone then [.inputFact "f_income_is_taxable_romanian_source_art223" []] else [])
    .value ⟨.needsEvidence, .needsEvidence, none, missingGate⟩

/-!
## 7. Universal Lean Kernel Proofs (`∀`) & Concrete Regressions
-/

/-- **U1 (`Art. 1(3)`)**: Whenever a Fiscal Code provision conflicts with a treaty binding Romania
    for corporate income tax, the treaty provision universally prevails. -/
theorem art1_3_treaty_priority_over_code (aid : Option Bool) :
    ∃ r, evalArt1And2ScopeTreatyPriorityAndTaxCatalogue
      ⟨.corporateIncomeTaxArt2_1_a, some true, aid⟩ = .value r ∧
      r.governingFramework = .treatyProvisionPrevailsOverCodeArt1_3 := by
  refine ⟨_, rfl, rfl⟩

/-- **U2 (`Art. 4(4)`)**: International commitments universally exempt a law amendment from the
    6-month and 1 January restrictions of Art. 4(1)-(2). -/
theorem art4_4_international_commitments_exempt (inc stab : Option Bool) (pub eff : Option Day) :
    ∃ r, evalArt4FiscalCodeAmendmentCommencement
      ⟨.lawAdoptedByParliamentArt4_1, inc, .internationalCommitmentsOfRomaniaArt4_4, pub, eff, stab⟩ = .value r ∧
      r.commencementStatus = .exemptFrom6MonthAndJan1UnderArt4_4 := by
  refine ⟨_, rfl, rfl⟩

/-- **U3 (`Art. 5(5)`)**: Any Fiscal-Code-related norm issued by another government-subordinate
    public institution without an express Fiscal Code exception is universally struck by absolute nullity. -/
theorem art5_5_unauthorized_subordinate_institution_absolute_nullity (comp pub : Option Bool) :
    evalArt5And6ImplementingNormsAndCompetence
      ⟨.normIssuedByOtherGovSubordinateInstitutionArt5_5, comp, pub, some false⟩ =
      .value ⟨.absoluteNullityUnauthorizedSubordinateInstitutionArt5_5, []⟩ := by
  rfl

/-- **U4 (`Art. 7 pct. 36 (2)`)**: Operational software acquisitions under (2)(b) and distribution rights
    without reproduction under (2)(d) are never royalties, whatever the remaining facts. -/
theorem art7_2_software_and_distribution_not_royalties (ex title : Option Bool) :
    evalArt7RoyaltyDefinitionAndExclusions
      ⟨.softwareSolelyForOperationInstallCustomUpdateArt7_2_b, ex, title⟩ ≠
      .value ⟨.qualifiesAsRoyaltyArt7_1, []⟩ ∧
    evalArt7RoyaltyDefinitionAndExclusions
      ⟨.distributionRightsWithoutReproductionArt7_2_d, ex, title⟩ ≠
      .value ⟨.qualifiesAsRoyaltyArt7_1, []⟩ := by
  rcases ex with _ | _ | _ <;> rcases title with _ | _ | _ <;> decide

/-- **U5 (`Art. 8^1(2)`)**: Missing the Art. 230(8) questionnaire universally renders a foreign
    entity's Romanian POEM residency dossier incomplete, with no deadline and no calendar lookup. -/
theorem art8_1_2_missing_questionnaire_incomplete (att det : Option Bool) (own notif : Option Day) :
    evalArt8s1ForeignEntityPoemProcedureAndObligations
      ⟨.residencyDossierAndAnafDeterminationArt8_1_2_3 (some false) att det own notif⟩ =
      .value ⟨.incompleteResidencyDossierMissingQuestionnaireOrAttachmentsArt8_1_2,
              .notApplicableOnThisPath, .notApplicableOnThisPath, []⟩ := by
  rfl

/-- **U6 (`Art. 221`)**: A Romanian tax resident is universally outside Title VI non-resident
    taxpayer status under Art. 221. -/
theorem art221_resident_not_title_vi_taxpayer (roSrc exOpt : Option Bool) (gross : Option Nat) :
    evalArt221And222NonResidentTaxpayerAndGrossBaseScope ⟨some false, roSrc, exOpt, gross⟩ =
      .value ⟨.notTitleVITaxpayerResidentOrNoRoTaxableIncome, .notApplicableOutsideTitleVILiability, none, []⟩ := by
  rfl

/-- **U7 (`Art. 4(3)-(4)`)**: The Art. 4(4) exception never lowers the 15-day floor of an ordinance. -/
theorem art4_4_excepted_ordinance_keeps_15_day_floor (inc stab : Option Bool) (pub eff : Day)
    (h : eff < pub + 15) :
    evalArt4FiscalCodeAmendmentCommencement
      ⟨.governmentOrdinanceArt4_3, inc, .internationalCommitmentsOfRomaniaArt4_4, some pub, some eff, stab⟩ =
      .value ⟨.breachOrdinanceBelow15DayMinimumArt4_3, .notApplicableOnThisPath, .dueOnDay (pub + 15), []⟩ := by
  simp [evalArt4FiscalCodeAmendmentCommencement, art4MinimumTerm, art4_4ExceptionApplies, h]

/-- **U8 (`Art. 4(4)`)**: For a change outside Art. 4(2), the excessive-deficit ground has no effect. -/
theorem art4_4_excessive_deficit_exclusive_to_art4_2 (k : Art4InstrumentKind) (stab : Option Bool)
    (pub eff : Option Day) :
    evalArt4FiscalCodeAmendmentCommencement
      ⟨k, some false, .extraordinaryEuExcessiveDeficitProcedureArt4_4, pub, eff, stab⟩ =
    evalArt4FiscalCodeAmendmentCommencement
      ⟨k, some false, .noneStandardAmendment, pub, eff, stab⟩ := by
  cases k <;> rfl

/-- **U9 (`Art. 5(3)-(4)`, `CPF Art. 5(7)`)**: No implementing norm or Commission decision is certified
    as valid when it was not published in the Official Gazette, Part I. -/
theorem art5_6_unpublished_never_valid (k : Art5And6InstrumentKind) (comp auth : Option Bool) :
    evalArt5And6ImplementingNormsAndCompetence ⟨k, comp, some false, auth⟩ ≠
      .value ⟨.validCompetentNormOrCommissionDecisionArt5_6, []⟩ := by
  rcases comp with _ | _ | _ <;> rcases auth with _ | _ | _ <;> cases k <;> decide

/-- **U10 (`Art. 8^1(3)-(4)`)**: An entity notified that it keeps foreign residence never receives a
    Romanian registration deadline, whatever dates are supplied. -/
theorem art8_1_3_foreign_residence_has_no_registration_deadline (own notif : Option Day)
    (r : Art8_1ProcedureResult)
    (h : evalArt8s1ForeignEntityPoemProcedureAndObligations
      ⟨.residencyDossierAndAnafDeterminationArt8_1_2_3 (some true) (some true) (some false) own notif⟩ =
      .value r) :
    r.registrationDeadline30Days = .notApplicableOnThisPath := by
  simp only [evalArt8s1ForeignEntityPoemProcedureAndObligations] at h
  cases hv : freeDayDeadline own 45 <;> simp [hv, Core.Verdict.bind] at h
  rw [← h]

/-- **U11 (`Art. 7`)**: The Art. 7 royalty definition never classifies a payment for Title VII or VIII. -/
theorem art7_definition_excludes_titles_vii_viii (n : Art7PaymentNature) (ex : Option Bool) :
    evalArt7RoyaltyDefinitionAndExclusions ⟨n, ex, some true⟩ =
      .value ⟨.definitionNotApplicableTitlesVIIAndVIII, []⟩ := by
  rfl

/-- Kernel-checked concrete regressions across Arts. 1-2, 4, 5-6, 7, 8^1, and 221-222. -/
theorem art1_8s1_221_222_checks :
    -- 1. Art. 2(2)(b): CASS -> Single National Health Insurance Fund
    (evalArt1And2ScopeTreatyPriorityAndTaxCatalogue
      ⟨.healthInsuranceContributionCassArt2_2_b, some false, some false⟩ =
      .value ⟨.governedByFiscalCodeAndCpfArt1_1_2, .singleNationalHealthFundCassArt2_2_b,
              .standardMeasureNoSpecialStateAidRegime, []⟩) ∧
    -- 2. Art. 4(1)-(2): tax increase law published 2026-06-15 -> effective 2027-01-01 compliant; 2026-07-02 -> <6m breach
    (evalArt4FiscalCodeAmendmentCommencement
      ⟨.lawAdoptedByParliamentArt4_1, some true, .noneStandardAmendment,
       some (ymd 2026 6 15), some (ymd 2027 1 1), some false⟩ =
      .value ⟨.compliantLawAmendmentArt4_1_2, .dueOnDay (ymd 2026 12 15), .notApplicableOnThisPath, []⟩) ∧
    (evalArt4FiscalCodeAmendmentCommencement
      ⟨.lawAdoptedByParliamentArt4_1, some true, .noneStandardAmendment,
       some (ymd 2026 7 2), some (ymd 2027 1 1), some false⟩ =
      .value ⟨.breachLawBelow6MonthMinimumArt4_1, .dueOnDay (ymd 2027 1 2), .notApplicableOnThisPath, []⟩) ∧
    -- 3. Art. 4(3): ordinance cannot shorten Art. 4(2) tax increase
    (evalArt4FiscalCodeAmendmentCommencement
      ⟨.governmentOrdinanceArt4_3, some true, .noneStandardAmendment,
       some (ymd 2026 6 1), some (ymd 2026 6 20), none⟩ =
      .value ⟨.breachOrdinanceCannotShortenArt4_2TaxIncreaseArt4_3,
              .dueOnDay (ymd 2026 12 1), .notApplicableOnThisPath, []⟩) ∧
    -- an ordinance that keeps both the 6-month term and the 1 January start is compliant
    (evalArt4FiscalCodeAmendmentCommencement
      ⟨.governmentOrdinanceArt4_3, some true, .noneStandardAmendment,
       some (ymd 2026 6 1), some (ymd 2027 1 1), some false⟩ =
      .value ⟨.compliantOrdinanceAmendmentArt4_3,
              .dueOnDay (ymd 2026 12 1), .notApplicableOnThisPath, []⟩) ∧
    -- 4. Art. 7 pct. 36 (1)(e): know-how without an exclusion, outside Titles VII-VIII -> royalty
    (evalArt7RoyaltyDefinitionAndExclusions ⟨.knowHowArt7_1_e, some false, some false⟩ =
      .value ⟨.qualifiesAsRoyaltyArt7_1, []⟩) ∧
    -- an Art. 7 pct. 36 (2) exclusion that is also denied -> contradictory facts
    (evalArt7RoyaltyDefinitionAndExclusions
      ⟨.softwareSolelyForOperationInstallCustomUpdateArt7_2_b, some false, some false⟩ =
      .value ⟨.contradictoryArt7_2ExclusionFacts, []⟩) ∧
    -- 5. Art. 8^1(4): notification Tue 2026-06-02 + 30 free days -> Fri 2026-07-03
    (evalArt8s1ForeignEntityPoemProcedureAndObligations
      ⟨.postDeterminationObligationsArt8_1_4 (some (ymd 2026 6 2))
         (some true) (some true) (some true) (some true) (some true)⟩ =
      .value ⟨.compliantAllFiveArt8_1_4Obligations, .dueOnDay (ymd 2026 7 3), .notApplicableOnThisPath, []⟩) ∧
    -- Art. 8^1(2)(c): change Mon 2026-06-01 + 45 free days -> Fri 2026-07-17; Tue 2026-06-02 -> Sat 18 rolls to Mon 2026-07-20
    (evalArt8s1ForeignEntityPoemProcedureAndObligations
      ⟨.residencyDossierAndAnafDeterminationArt8_1_2_3 (some true) (some true) (some false)
         (some (ymd 2026 6 1)) (some (ymd 2026 6 2))⟩ =
      .value ⟨.anafDeterminedRetainsForeignResidenceArt8_1_3, .notApplicableOnThisPath, .dueOnDay (ymd 2026 7 17), []⟩) ∧
    (freeDayDeadline (some (ymd 2026 6 2)) 45 = .value (.dueOnDay (ymd 2026 7 20))) ∧
    -- 6. Art. 221-222: non-resident with 500_000 bani Romanian-source taxable income -> Title VI taxpayer on gross base
    (evalArt221And222NonResidentTaxpayerAndGrossBaseScope
      ⟨some true, some true, some false, some 500000⟩ =
      .value ⟨.titleVINonResidentTaxpayerLiableArt221,
              .taxAppliesToGrossTaxableRomanianSourceIncomeArt222,
              some 500000, []⟩) := by
  decide +kernel

theorem art1_8s1_221_222_missing_facts_examples :
    (evalArt1And2ScopeTreatyPriorityAndTaxCatalogue ⟨.unknown, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_tax_or_contribution" []] ∧
    (evalArt4FiscalCodeAmendmentCommencement
      ⟨.lawAdoptedByParliamentArt4_1, none, .extraordinaryEuExcessiveDeficitProcedureArt4_4, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_is_tax_increase_new_tax_or_relief_cut_art4_2" []] ∧
    (evalArt5And6ImplementingNormsAndCompetence
      ⟨.normIssuedByOtherGovSubordinateInstitutionArt5_5, none, none, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_expressly_authorized_by_fiscal_code_exception_art5_5" []] ∧
    (evalArt7RoyaltyDefinitionAndExclusions ⟨.knowHowArt7_1_e, none, some false⟩).map (·.missingFacts) =
      .value [.inputFact "f_covered_by_an_art7_2_exclusion" []] ∧
    (evalArt8s1ForeignEntityPoemProcedureAndObligations
      ⟨.residencyDossierAndAnafDeterminationArt8_1_2_3 (some true) (some true) (some false) none none⟩).map (·.missingFacts) =
      .value [.inputFact "f_track_residency_dossier_and_anaf_determination_art8_1_2_3_ownership_change_date" []] ∧
    (evalArt221And222NonResidentTaxpayerAndGrossBaseScope
      ⟨some true, some true, some false, none⟩).map (·.missingFacts) =
      .value [.inputFact "f_gross_taxable_income_lei" []] := by
  decide +kernel

end RoFiscal.Articles.Art1_8s1_221_222
