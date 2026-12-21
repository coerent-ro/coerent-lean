-- ABOUTME: Verified Fiscal Code Title VII EU-accession transitional VAT rules and pre/post-accession customs operations (Arts. 332, 333; pins Art. 334).
-- ABOUTME: Preserves all legacy VatSpecial / TitleVII / VatResidual paths verbatim and keeps pure directive catalog Art. 334 honestly unimplemented.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.CF.T08

namespace RoFiscal.Articles.Art332_334_VatTransition

open RoFiscal.Core

/-- Corpus leaf pins for Title VII VAT transitional Arts. 332, 333, and 334. -/
def art332_334CorpusPins : List RoFiscal.Corpus.ArtRec :=
  [ RoFiscal.Generated.CF.T08.a_33200
  , RoFiscal.Generated.CF.T08.a_33300
  , RoFiscal.Generated.CF.T08.a_33400 ]

/-- Romania's EU accession date: 1 January 2007. -/
def euAccessionDate : Day := ymd 2007 1 1

/-- Statutory 1 January 1999 cutoff for pre-accession transport equipment under Art. 333(3)(c). -/
def art333TransportPre1999Cutoff : Day := ymd 1999 1 1

/-- Exact strict `> 20%` test without floating-point rounding (`modVal / postVal > 1 / 5`). -/
def exceedsTwentyPercent (modernizationValBani postValExclLandBani : Nat) : Bool :=
  postValExclLandBani > 0 && modernizationValBani * 5 > postValExclLandBani

/-!
## 1. Article 332(1)–(7) — Pre-Accession Immovable Property Letting/Leasing Adjustments (Art. 292(2)(e))
-/

structure Art332LettingFacts where
  builtOrAcquiredOrModernizedBeforeAccessionArt332_1 : Option Bool
  hasPostAccessionModernizationArt332_1_d : Option Bool
  postAccessionWorkBegunBeforeAndFinishedAfterAccessionArt332_1_e : Option Bool
  modernizationValueBani : Option Nat
  postModernizationPropertyExclLandValueBani : Option Nat
  hadPriorInputVatDeductionRight : Option Bool
  electsTaxationOptionForArt292_2_eLetting : Option Bool
  deriving Repr, DecidableEq

inductive Art332LettingOutcomeStatus where
  | specialNormsAdjustmentPriorDeductionExemptLettingArt332_2
  | specialNormsPositiveAdjustmentNoPriorDeductionTaxedLettingArt332_3
  | specialNormsAdjustmentModernizationAtMost20PctExemptLettingArt332_4
  | fullArt305AdjustmentModernizationOver20PctExemptLettingArt332_5
  | specialNormsPositiveAdjustmentModernizationAtMost20PctTaxedLettingArt332_6
  | fullArt305PositiveAdjustmentModernizationOver20PctTaxedLettingArt332_7
  | noArt332LettingAdjustmentTriggered
  | workOutsideArt332_4_6
  | outsidePreAccessionArt332Scope
  | needsEvidence
  deriving Repr, DecidableEq

structure Art332LettingResult where
  outcomeStatus : Art332LettingOutcomeStatus
  modernizationExceedsTwentyPercent : Option Bool
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def optMissing {α : Type} (o : Option α) (fk : FactKey) : List FactKey :=
  if o.isNone then [fk] else []

/-- Evaluates Art. 332(1)-(7): pre-accession immovable letting/leasing adjustments under Art. 292(2)(e),
    enforcing the exact 20% threshold excluding land and the Art. 332(1)(e) pre-accession start /
    post-accession completion gate for paragraphs (4) and (6). -/
def evalArt332PreAccessionImmovableLettingAdjustment (f : Art332LettingFacts) :
    Verdict Art332LettingResult :=
  match f.builtOrAcquiredOrModernizedBeforeAccessionArt332_1 with
  | none =>
      .value ⟨.needsEvidence, none,
        [.inputFact "f_built_or_acquired_or_modernized_before_accession_art332_1" []]⟩
  | some false => .value ⟨.outsidePreAccessionArt332Scope, none, []⟩
  | some true =>
      match f.hasPostAccessionModernizationArt332_1_d, f.hadPriorInputVatDeductionRight, f.electsTaxationOptionForArt292_2_eLetting with
      | some false, some true, some false =>
          .value ⟨.specialNormsAdjustmentPriorDeductionExemptLettingArt332_2, none, []⟩
      | some false, some false, some true =>
          .value ⟨.specialNormsPositiveAdjustmentNoPriorDeductionTaxedLettingArt332_3, none, []⟩
      | _, some true, some true | _, some false, some false =>
          .value ⟨.noArt332LettingAdjustmentTriggered, none, []⟩
      | some true, some hadDed, some _ =>
          match f.modernizationValueBani, f.postModernizationPropertyExclLandValueBani with
          | some modV, some propV =>
              if propV == 0 then
                .value ⟨.needsEvidence, none,
                  [.inputFact "f_post_modernization_property_excl_land_value_lei" []]⟩
              else
                let over20 := exceedsTwentyPercent modV propV
                if over20 then
                  if hadDed then
                    .value ⟨.fullArt305AdjustmentModernizationOver20PctExemptLettingArt332_5, some true, []⟩
                  else
                    .value ⟨.fullArt305PositiveAdjustmentModernizationOver20PctTaxedLettingArt332_7, some true, []⟩
                else
                  match f.postAccessionWorkBegunBeforeAndFinishedAfterAccessionArt332_1_e with
                  | some true =>
                      if hadDed then
                        .value ⟨.specialNormsAdjustmentModernizationAtMost20PctExemptLettingArt332_4, some false, []⟩
                      else
                        .value ⟨.specialNormsPositiveAdjustmentModernizationAtMost20PctTaxedLettingArt332_6, some false, []⟩
                  | some false =>
                      .value ⟨.workOutsideArt332_4_6, some false, []⟩
                  | none =>
                      .value ⟨.needsEvidence, some false,
                        [.inputFact "f_post_accession_work_begun_before_and_finished_after_accession_art332_1_e" []]⟩
          | _, _ =>
              .value ⟨.needsEvidence, none,
                optMissing f.modernizationValueBani (.inputFact "f_modernization_value_lei" []) ++
                optMissing f.postModernizationPropertyExclLandValueBani
                  (.inputFact "f_post_modernization_property_excl_land_value_lei" [])⟩
      | _, _, _ =>
          .value ⟨.needsEvidence, none,
            optMissing f.hasPostAccessionModernizationArt332_1_d
              (.inputFact "f_has_post_accession_modernization_art332_1_d" []) ++
            optMissing f.hadPriorInputVatDeductionRight
              (.inputFact "f_had_prior_input_vat_deduction_right" []) ++
            optMissing f.electsTaxationOptionForArt292_2_eLetting
              (.inputFact "f_elects_taxation_option_for_art292_2_e_letting" [])⟩

/-!
## 2. Article 332(1), (8)–(14) — Pre-Accession Building & Land Disposal Adjustments (5-Year Cap vs Full Art. 305 & Art. 332(14) New-Building Exclusion)
-/

structure Art332SaleFacts where
  isNewBuildingUnderArt292_2_fArt332_14 : Option Bool
  builtOrAcquiredOrModernizedBeforeAccessionArt332_1 : Option Bool
  hasPostAccessionModernizationArt332_1_d : Option Bool
  postAccessionWorkBegunBeforeAndFinishedAfterAccessionArt332_1_e : Option Bool
  modernizationValueBani : Option Nat
  postModernizationBuildingExclLandValueBani : Option Nat
  hadPriorInputVatDeductionRight : Option Bool
  electsTaxationOptionForArt292_2_fSale : Option Bool
  builtOrTransformedOrModernizedBeforeAccessionArt332_12 : Option Bool
  deriving Repr, DecidableEq

inductive Art332SaleOutcomeStatus where
  | excludedNewBuildingUnderArt332_14
  | adjustDeductedVatUnderArt305CappedAt5YearsArt332_8
  | adjustUndeductedVatUnderArt305CappedAt5YearsArt332_9
  | adjustPreAndPostVatCappedAt5YearsModernizationAtMost20PctArt332_10
  | adjustPreAndPostVatFullArt305ModernizationOver20PctArt332_11
  | adjustPreAndPostUndeductedVatCappedAt5YearsAtMost20PctArt332_12
  | adjustPreAndPostUndeductedVatFullArt305Over20PctArt332_13
  | noArt332SaleAdjustmentTriggered
  | workOutsideArt332_10_12
  | acquisitionAloneInsufficientArt332_12
  | outsidePreAccessionArt332Scope
  | needsEvidence
  deriving Repr, DecidableEq

structure Art332SaleResult where
  outcomeStatus : Art332SaleOutcomeStatus
  applicableAdjustmentPeriodYears : Option Nat
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- Evaluates Art. 332(8)-(14) pre-accession building/non-buildable land sale adjustments: enforces
    Art. 332(14) new-building exclusion first, then routes to the exceptional 5-year Art. 305 cap
    (paragraphs (8), (9), (10), (12)) vs standard 20-year Art. 305 adjustment (paragraphs (11), (13)). -/
def evalArt332PreAccessionBuildingSaleAdjustment (f : Art332SaleFacts) :
    Verdict Art332SaleResult :=
  if f.isNewBuildingUnderArt292_2_fArt332_14 == some true then
    .value ⟨.excludedNewBuildingUnderArt332_14, none, []⟩
  else if f.isNewBuildingUnderArt292_2_fArt332_14.isNone then
    .value ⟨.needsEvidence, none, [.inputFact "f_is_new_building_under_art292_2_f_art332_14" []]⟩
  else
    match f.builtOrAcquiredOrModernizedBeforeAccessionArt332_1 with
    | none =>
        .value ⟨.needsEvidence, none,
          [.inputFact "f_built_or_acquired_or_modernized_before_accession_art332_1" []]⟩
    | some false => .value ⟨.outsidePreAccessionArt332Scope, none, []⟩
    | some true =>
        match f.hasPostAccessionModernizationArt332_1_d, f.hadPriorInputVatDeductionRight, f.electsTaxationOptionForArt292_2_fSale with
        | some false, some true, some false =>
            .value ⟨.adjustDeductedVatUnderArt305CappedAt5YearsArt332_8, some 5, []⟩
        | some false, some false, some true =>
            .value ⟨.adjustUndeductedVatUnderArt305CappedAt5YearsArt332_9, some 5, []⟩
        | _, some true, some true | _, some false, some false =>
            .value ⟨.noArt332SaleAdjustmentTriggered, none, []⟩
        | some true, some hadDed, some _ =>
            match f.modernizationValueBani, f.postModernizationBuildingExclLandValueBani with
            | some modV, some bldV =>
                if bldV == 0 then
                  .value ⟨.needsEvidence, none,
                    [.inputFact "f_post_modernization_building_excl_land_value_lei" []]⟩
                else if exceedsTwentyPercent modV bldV then
                  if hadDed then
                    .value ⟨.adjustPreAndPostVatFullArt305ModernizationOver20PctArt332_11, some 20, []⟩
                  else
                    .value ⟨.adjustPreAndPostUndeductedVatFullArt305Over20PctArt332_13, some 20, []⟩
                else
                  match f.postAccessionWorkBegunBeforeAndFinishedAfterAccessionArt332_1_e with
                  | some true =>
                      if hadDed then
                        .value ⟨.adjustPreAndPostVatCappedAt5YearsModernizationAtMost20PctArt332_10, some 5, []⟩
                      else
                        -- Unlike (9), (10), (11) and (13), (12) omits acquisition.
                        match f.builtOrTransformedOrModernizedBeforeAccessionArt332_12 with
                        | some true =>
                            .value ⟨.adjustPreAndPostUndeductedVatCappedAt5YearsAtMost20PctArt332_12, some 5, []⟩
                        | some false => .value ⟨.acquisitionAloneInsufficientArt332_12, none, []⟩
                        | none =>
                            .value ⟨.needsEvidence, none,
                              [.inputFact "f_built_or_transformed_or_modernized_before_accession_art332_12" []]⟩
                  | some false => .value ⟨.workOutsideArt332_10_12, none, []⟩
                  | none =>
                      .value ⟨.needsEvidence, none,
                        [.inputFact "f_post_accession_work_begun_before_and_finished_after_accession_art332_1_e" []]⟩
            | _, _ =>
                .value ⟨.needsEvidence, none,
                  optMissing f.modernizationValueBani (.inputFact "f_modernization_value_lei" []) ++
                  optMissing f.postModernizationBuildingExclLandValueBani
                    (.inputFact "f_post_modernization_building_excl_land_value_lei" [])⟩
        | _, _, _ =>
            .value ⟨.needsEvidence, none,
              optMissing f.hasPostAccessionModernizationArt332_1_d
                (.inputFact "f_has_post_accession_modernization_art332_1_d" []) ++
              optMissing f.hadPriorInputVatDeductionRight
                (.inputFact "f_had_prior_input_vat_deduction_right" []) ++
              optMissing f.electsTaxationOptionForArt292_2_fSale
                (.inputFact "f_elects_taxation_option_for_art292_2_f_sale" [])⟩

/-!
## 3. Article 332(15)–(25) — Transitional Contracts, Leasing, Exemption Certificates, Construction, JVs & 2013 Theft Cancellation
-/

inductive Art332ContractKind where
  | instalmentSaleConcludedBy2006_12_31Art332_15
  | leasingContractConcludedBy2006_12_31Art332_15
  | preAccessionImportedLeasedMovablesBoughtAfterAccessionArt332_16
  | capitalGoodCommissionedIn2006Art332_17
  | preAccessionAidExemptionCertificateArt332_18
  | sameAmountContractorCorrectionArt332_18
  | firmResearchOrMonumentContractConcludedBy2006_12_31Art332_19_20
  | constructionPerformanceGuaranteeInvoicedBy2006_12_31Art332_21
  | generalContractorPre2007DeliveryVatElectionArt332_22
  | pre2007JointVentureWithForeignTaxablePersonsArt332_23
  | otherOngoingContractPostAccessionArt332_24
  | stolenGoodsVatAdjustedIn2013Art332_25
  | unknown
  deriving Repr, DecidableEq

structure Art332TransitionalFacts where
  contractOrScenarioKind : Art332ContractKind
  relevantDateOrAddendumDate : Option Day
  isAddendumOrCertificateSupplement : Option Bool
  hasFinalJudicialJudgmentProvingTheftArt332_25 : Option Bool
  continuesAfterAccessionArt332_15 : Option Bool
  romanianLessorAndUserArt332_16 : Option Bool
  originalContractDateArt332_20 : Option Day
  ongoingAtAccessionWithoutArt332Or333Exception : Option Bool
  deriving Repr, DecidableEq

inductive Art332TransitionalOutcomeStatus where
  | instalmentVatChargeableOnContractualDueDatesArt332_15
  | leasingInterestExcludedFromVatBaseArt332_15
  | importAtLeaseCompletionOnResidualValueArt332_16
  | contractEffectiveDateLawArt332_19
  | guaranteeCreationDateLawForChargeabilityArt332_21
  | contractorElectionDateLawArt332_22
  | specialConditionsNotMet
  | capitalGoodSubjectToArt305AdjustmentRegimeArt332_17
  | preAccessionExemptionCertificateRemainsValidArt332_18
  | certificateSupplementProhibitedAfter2007_01_01Art332_18
  | supplementOutsideProhibitionArt332_18
  | taxAuthorityMayCorrectContractorsOnRequestArt332_18
  | addendumFrom2007_01_01GovernedByPostAccessionLawArt332_20
  | jvRemainsDistinctTaxablePersonUntilContractCompletionArt332_23
  | governedByTitleViiPostAccessionGeneralRuleArt332_24
  | mayCancel2013StolenGoodsVatAdjustmentOnFinalJudgmentDateArt332_25
  | cannotCancel2013AdjustmentWithoutFinalJudicialJudgmentArt332_25
  | needsEvidence
  deriving Repr, DecidableEq

structure Art332TransitionalResult where
  outcomeStatus : Art332TransitionalOutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- Evaluates Art. 332(15)-(25): pre-2007 installment sales and leasing interest exclusion, imported
    leased movables, 2006-commissioned capital goods, pre-accession exemption certificates (and ban on
    post-2007 supplements), firm R&D/monument contracts vs post-2007 addenda, pre-2007 construction
    guarantees/contractor elections/foreign JVs, general Title VII fallback, and 2013 theft cancellation. -/
def evalArt332TransitionalContractsCertificatesAnd2013Theft (f : Art332TransitionalFacts) :
    Verdict Art332TransitionalResult :=
  let datedException (outcome : Art332TransitionalOutcomeStatus) : Verdict Art332TransitionalResult :=
    match f.relevantDateOrAddendumDate with
    | none => .value ⟨.needsEvidence, [.inputFact "f_relevant_date_or_addendum_date" []]⟩
    | some d => .value ⟨if d < euAccessionDate then outcome else .specialConditionsNotMet, []⟩
  match f.contractOrScenarioKind with
  | .unknown => .value ⟨.needsEvidence, [.inputFact "f_contract_or_scenario_kind" []]⟩
  | .instalmentSaleConcludedBy2006_12_31Art332_15
  | .leasingContractConcludedBy2006_12_31Art332_15 =>
      if f.continuesAfterAccessionArt332_15 == some false ||
          f.relevantDateOrAddendumDate.any (· ≥ euAccessionDate) then
        .value ⟨.specialConditionsNotMet, []⟩
      else if f.continuesAfterAccessionArt332_15.isNone then
        .value ⟨.needsEvidence,
          optMissing f.relevantDateOrAddendumDate (.inputFact "f_relevant_date_or_addendum_date" []) ++
          [.inputFact "f_continues_after_accession_art332_15" []]⟩
      else if f.contractOrScenarioKind == .instalmentSaleConcludedBy2006_12_31Art332_15 then
        datedException .instalmentVatChargeableOnContractualDueDatesArt332_15
      else datedException .leasingInterestExcludedFromVatBaseArt332_15
  | .preAccessionImportedLeasedMovablesBoughtAfterAccessionArt332_16 =>
      match f.romanianLessorAndUserArt332_16 with
      | some true => .value ⟨.importAtLeaseCompletionOnResidualValueArt332_16, []⟩
      | some false => .value ⟨.specialConditionsNotMet, []⟩
      | none => .value ⟨.needsEvidence, [.inputFact "f_romanian_lessor_and_user_art332_16" []]⟩
  | .capitalGoodCommissionedIn2006Art332_17 =>
      -- The selected scenario already establishes the year. Check any supplied exact date.
      if f.relevantDateOrAddendumDate.any (fun d => d < ymd 2006 1 1 || d ≥ euAccessionDate) then
        .value ⟨.specialConditionsNotMet, []⟩
      else .value ⟨.capitalGoodSubjectToArt305AdjustmentRegimeArt332_17, []⟩
  | .preAccessionAidExemptionCertificateArt332_18 =>
      match f.isAddendumOrCertificateSupplement, f.relevantDateOrAddendumDate with
      | some true, some d =>
          if d > euAccessionDate then
            .value ⟨.certificateSupplementProhibitedAfter2007_01_01Art332_18, []⟩
          else .value ⟨.supplementOutsideProhibitionArt332_18, []⟩
      | some false, _ => .value ⟨.preAccessionExemptionCertificateRemainsValidArt332_18, []⟩
      | none, _ =>
          .value ⟨.needsEvidence, [.inputFact "f_is_addendum_or_certificate_supplement" []]⟩
      | some true, none =>
          .value ⟨.needsEvidence, [.inputFact "f_relevant_date_or_addendum_date" []]⟩
  | .sameAmountContractorCorrectionArt332_18 =>
      .value ⟨.taxAuthorityMayCorrectContractorsOnRequestArt332_18, []⟩
  | .firmResearchOrMonumentContractConcludedBy2006_12_31Art332_19_20 =>
      match f.isAddendumOrCertificateSupplement with
      | some false => datedException .contractEffectiveDateLawArt332_19
      | some true =>
          match f.originalContractDateArt332_20, f.relevantDateOrAddendumDate with
          | some original, some d =>
              if original ≥ euAccessionDate || d < original then .value ⟨.specialConditionsNotMet, []⟩
              else if d ≥ euAccessionDate then
                .value ⟨.addendumFrom2007_01_01GovernedByPostAccessionLawArt332_20, []⟩
              else .value ⟨.contractEffectiveDateLawArt332_19, []⟩
          | _, _ =>
              .value ⟨.needsEvidence,
                optMissing f.relevantDateOrAddendumDate (.inputFact "f_relevant_date_or_addendum_date" []) ++
                optMissing f.originalContractDateArt332_20
                  (.inputFact "f_original_contract_date_art332_20_date" [])⟩
      | none =>
          .value ⟨.needsEvidence, [.inputFact "f_is_addendum_or_certificate_supplement" []]⟩
  | .constructionPerformanceGuaranteeInvoicedBy2006_12_31Art332_21 =>
      datedException .guaranteeCreationDateLawForChargeabilityArt332_21
  | .generalContractorPre2007DeliveryVatElectionArt332_22 =>
      datedException .contractorElectionDateLawArt332_22
  | .pre2007JointVentureWithForeignTaxablePersonsArt332_23 =>
      datedException .jvRemainsDistinctTaxablePersonUntilContractCompletionArt332_23
  | .otherOngoingContractPostAccessionArt332_24 =>
      match f.ongoingAtAccessionWithoutArt332Or333Exception with
      | some true => .value ⟨.governedByTitleViiPostAccessionGeneralRuleArt332_24, []⟩
      | some false => .value ⟨.specialConditionsNotMet, []⟩
      | none =>
          .value ⟨.needsEvidence, [.inputFact "f_ongoing_at_accession_without_art332_or333_exception" []]⟩
  | .stolenGoodsVatAdjustedIn2013Art332_25 =>
      match f.hasFinalJudicialJudgmentProvingTheftArt332_25 with
      | some true => .value ⟨.mayCancel2013StolenGoodsVatAdjustmentOnFinalJudgmentDateArt332_25, []⟩
      | some false => .value ⟨.cannotCancel2013AdjustmentWithoutFinalJudicialJudgmentArt332_25, []⟩
      | none =>
          .value ⟨.needsEvidence, [.inputFact "f_has_final_judicial_judgment_proving_theft_art332_25" []]⟩

/-!
## 4. Article 333(1)–(3) — Pre/Post-Accession Suspensive Customs Regimes, Deemed Imports & Chargeable-Event Exclusions
-/

inductive Art333DeemedImportEvent where
  | exitFromPreAccessionTemporaryAdmissionArt333_2_a
  | exitFromPreAccessionSuspensiveCustomsRegimeArt333_2_b
  | completionOfPreAccessionInternalTransitOrPostalArt333_2_c
  | completionOfPreAccessionExternalTransitArt333_2_d
  | irregularityDuringInternalOrExternalTransitInRoArt333_2_e
  | postAccessionUseOfPreAccessionExemptEuOrBgGoodsArt333_2_f
  | noneQualifying
  | unknown
  deriving Repr, DecidableEq

inductive Art333Track where
  | suspensiveRegimeContinuityArt333_1
      (originatedInBulgariaOrPreAccessionEu : Option Bool)
      (enteredRoAndPlacedInSuspensiveRegimeBeforeAccession : Option Bool)
      (remainedInRegimeAtAccessionDate : Option Bool)
  | deemedImportAndChargeableEventExclusionArt333_2_3
      (eventKind : Art333DeemedImportEvent)
      (eventDate : Option Day)
      (originatedInBulgariaOrPreAccessionEu : Option Bool)
      (enteredRoAndPlacedInSuspensiveRegimeBeforeAccession : Option Bool)
      (remainedInRegimeAtAccessionDate : Option Bool)
      (qualifyingTransitArt333_2_c_d : Option Bool)
      (exemptOrLikelyExemptArt294_1_a_b : Option Bool)
      (notImportedBeforeAccessionInBulgariaOrEu : Option Bool)
      (dispatchedOutsidePostAccessionEuArt333_3_a : Option Bool)
      (isMeansOfTransport : Option Bool)
      (nonTransportGoodsReturnedToExporterMsArt333_3_b : Option Bool)
      (directReturnEvidencePoint110_3 : Option Bool)
      (acquiredOrImportedUnderNormalTaxationBeforeAccession : Option Bool)
      (noExportExemptionOrRefund : Option Bool)
      (firstUseDate : Option Day)
      (importVatBani : Option Nat)
  | unknown
  deriving Repr, DecidableEq

structure Art333Facts where
  track : Art333Track
  deriving Repr, DecidableEq

inductive Art333OutcomeStatus where
  | preAccessionSuspensiveProvisionsContinueUntilExitArt333_1
  | outsideArt333_1SuspensiveContinuity
  | deemedImportWithoutArt333_3Exclusion
  | directReturnNotProvedPoint110_3
  | deemedImportButNoChargeableEventUnderArt333_3_a_ExportOutsideEu
  | deemedImportButNoChargeableEventUnderArt333_3_b_ReturnedNonTransportGoods
  | deemedImportButNoChargeableEventUnderArt333_3_c_QualifyingTransportEquipment
  | notAnArt333_2DeemedImport
  | needsEvidence
  deriving Repr, DecidableEq

structure Art333Result where
  outcomeStatus : Art333OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

/-- Evaluates Art. 333(1)-(3): continuity of pre-accession suspensive customs provisions for Bulgarian/EU
    goods until exit (Art. 333(1)), all six Art. 333(2)(a)-(f) deemed-import events on or after 1 Jan 2007,
    and all three Art. 333(3)(a)-(c) chargeable-event exclusions. -/
def evalArt333PreAndPostAccessionCustomsAndDeemedImports (f : Art333Facts) :
    Verdict Art333Result :=
  let placement (origin entry remained : Option Bool) : Option Bool :=
    if [origin, entry, remained].contains (some false) then some false
    else if [origin, entry, remained].contains none then none
    else some true
  match f.track with
  | .unknown => .value ⟨.needsEvidence, [.inputFact "f_track" []]⟩
  | .suspensiveRegimeContinuityArt333_1 orig ent rem =>
      match placement orig ent rem with
      | some true => .value ⟨.preAccessionSuspensiveProvisionsContinueUntilExitArt333_1, []⟩
      | some false => .value ⟨.outsideArt333_1SuspensiveContinuity, []⟩
      | none =>
          .value ⟨.needsEvidence,
            optMissing orig (.inputFact "f_track_suspensive_regime_continuity_art333_1_originated_in_bulgaria_or_pre_accession_eu" []) ++
            optMissing ent (.inputFact "f_track_suspensive_regime_continuity_art333_1_entered_ro_and_placed_in_suspensive_regime_before_accession" []) ++
            optMissing rem (.inputFact "f_track_suspensive_regime_continuity_art333_1_remained_in_regime_at_accession_date" [])⟩
  | .deemedImportAndChargeableEventExclusionArt333_2_3 kind eventDate orig ent rem transit
      exempt notImported exportGoods transport returned evidence taxed noRelief firstUse vat =>
      let fkExport := FactKey.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_dispatched_outside_post_accession_eu_art333_3_a" []
      let qualifies : Option Bool :=
        match kind with
        | .unknown => none
        | .noneQualifying => some false
        | .exitFromPreAccessionTemporaryAdmissionArt333_2_a
        | .exitFromPreAccessionSuspensiveCustomsRegimeArt333_2_b => placement orig ent rem
        | .completionOfPreAccessionInternalTransitOrPostalArt333_2_c
        | .irregularityDuringInternalOrExternalTransitInRoArt333_2_e => transit
        | .completionOfPreAccessionExternalTransitArt333_2_d => some true
        | .postAccessionUseOfPreAccessionExemptEuOrBgGoodsArt333_2_f =>
            if exempt == some false || notImported == some false then some false
            else if exempt == some true && notImported == some true then some true
            else none
      if qualifies == some false || eventDate.any (· < euAccessionDate) then
        .value ⟨.notAnArt333_2DeemedImport, []⟩
      else if qualifies.isNone || eventDate.isNone then
        let mf : List FactKey :=
          match kind with
          | .unknown =>
              [.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_event_kind" []]
          | .exitFromPreAccessionTemporaryAdmissionArt333_2_a
          | .exitFromPreAccessionSuspensiveCustomsRegimeArt333_2_b =>
              optMissing eventDate (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_event_date" []) ++
              optMissing orig (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_originated_in_bulgaria_or_pre_accession_eu" []) ++
              optMissing ent (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_entered_ro_and_placed_in_suspensive_regime_before_accession" []) ++
              optMissing rem (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_remained_in_regime_at_accession_date" [])
          | .completionOfPreAccessionInternalTransitOrPostalArt333_2_c
          | .irregularityDuringInternalOrExternalTransitInRoArt333_2_e =>
              optMissing eventDate (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_event_date" []) ++
              optMissing transit (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_qualifying_transit_art333_2_c_d" [])
          | .postAccessionUseOfPreAccessionExemptEuOrBgGoodsArt333_2_f =>
              optMissing eventDate (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_event_date" []) ++
              optMissing exempt (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_exempt_or_likely_exempt_art294_1_a_b" []) ++
              optMissing notImported (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_not_imported_before_accession_in_bulgaria_or_eu" [])
          | _ =>
              optMissing eventDate (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_event_date" [])
        .value ⟨.needsEvidence, mf⟩
      else if exportGoods == some true then
        .value ⟨.deemedImportButNoChargeableEventUnderArt333_3_a_ExportOutsideEu, []⟩
      else
        let noOtherExclusion : Verdict Art333Result :=
          if exportGoods == some false then .value ⟨.deemedImportWithoutArt333_3Exclusion, []⟩
          else .value ⟨.needsEvidence, [fkExport]⟩
        if kind != .exitFromPreAccessionTemporaryAdmissionArt333_2_a then noOtherExclusion
        else
          match transport with
          | none =>
              .value ⟨.needsEvidence,
                if exportGoods.isNone then [fkExport]
                else [.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_is_means_of_transport" []]⟩
          | some false =>
              if returned == some false then noOtherExclusion
              else if returned == some true && evidence == some true then
                .value ⟨.deemedImportButNoChargeableEventUnderArt333_3_b_ReturnedNonTransportGoods, []⟩
              else if evidence == some false && exportGoods == some false then
                .value ⟨.directReturnNotProvedPoint110_3, []⟩
              else
                let mf :=
                  if exportGoods.isNone then [fkExport]
                  else if returned.isNone then
                    [.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_non_transport_goods_returned_to_exporter_ms_art333_3_b" []]
                  else
                    [.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_direct_return_evidence_point110_3" []]
                .value ⟨.needsEvidence, mf⟩
          | some true =>
              -- Point 110(4) sets a strict 1,000 lei limit only for the deemed condition.
              let deemed := firstUse.any (· < art333TransportPre1999Cutoff) && vat.any (· < 100000)
              if taxed == some true || noRelief == some true || deemed then
                .value ⟨.deemedImportButNoChargeableEventUnderArt333_3_c_QualifyingTransportEquipment, []⟩
              else if taxed == some false && noRelief == some false &&
                      (firstUse.any (· ≥ art333TransportPre1999Cutoff) || vat.any (· ≥ 100000)) then
                noOtherExclusion
              else
                let historyMissing :=
                  optMissing taxed (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_acquired_or_imported_under_normal_taxation_before_accession" []) ++
                  optMissing noRelief (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_no_export_exemption_or_refund" [])
                let mf :=
                  if exportGoods.isNone then [fkExport]
                  else if !historyMissing.isEmpty then historyMissing
                  else
                    optMissing firstUse (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_first_use_date" []) ++
                    optMissing vat (.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_import_vat_lei" [])
                .value ⟨.needsEvidence, mf⟩

/-!
## 5. Universal Lean Proofs & Kernel Regressions
-/

theorem art332_14_new_building_always_excludes_paragraphs_8_to_13
    (b m e had opt basis : Option Bool) (mv bv : Option Nat) :
    evalArt332PreAccessionBuildingSaleAdjustment ⟨some true, b, m, e, mv, bv, had, opt, basis⟩ =
    .value ⟨.excludedNewBuildingUnderArt332_14, none, []⟩ := by
  rfl

theorem art332_1_e_exact_20pct_boundary (modV propV : Nat) (hp : propV > 0) :
    exceedsTwentyPercent modV propV = decide (modV * 5 > propV) := by
  unfold exceedsTwentyPercent
  simp [hp]

theorem art332_18_supplement_after_accession_prohibited
    (d : Day) (hd : d > euAccessionDate) (t : Option Bool) :
    evalArt332TransitionalContractsCertificatesAnd2013Theft
      ⟨.preAccessionAidExemptionCertificateArt332_18, some d, some true, t, none, none, none, none⟩ =
    .value ⟨.certificateSupplementProhibitedAfter2007_01_01Art332_18, []⟩ := by
  simp [evalArt332TransitionalContractsCertificatesAnd2013Theft, hd]

theorem art332_20_addendum_from_2007_always_post_accession_law
    (d original : Day) (hd : d ≥ euAccessionDate) (ho : original < euAccessionDate) (t : Option Bool) :
    evalArt332TransitionalContractsCertificatesAnd2013Theft
      ⟨.firmResearchOrMonumentContractConcludedBy2006_12_31Art332_19_20, some d, some true, t, none, none, some original, none⟩ =
    .value ⟨.addendumFrom2007_01_01GovernedByPostAccessionLawArt332_20, []⟩ := by
  simp [evalArt332TransitionalContractsCertificatesAnd2013Theft, hd]
  exact ⟨ho, Int.le_trans (Int.le_of_lt ho) hd⟩

theorem art332_25_2013_theft_final_judgment_cancels_adjustment
    (d : Option Day) (s : Option Bool) :
    evalArt332TransitionalContractsCertificatesAnd2013Theft
      ⟨.stolenGoodsVatAdjustedIn2013Art332_25, d, s, some true, none, none, none, none⟩ =
    .value ⟨.mayCancel2013StolenGoodsVatAdjustmentOnFinalJudgmentDateArt332_25, []⟩ := by
  rfl

theorem art333_3_a_export_outside_eu_eliminates_chargeable_event
    (d : Day) (hd : ¬ d < euAccessionDate) (ret tr : Option Bool) :
    evalArt333PreAndPostAccessionCustomsAndDeemedImports
      ⟨.deemedImportAndChargeableEventExclusionArt333_2_3
        .exitFromPreAccessionSuspensiveCustomsRegimeArt333_2_b (some d)
        (some true) (some true) (some true) none none none (some true) tr ret none none none none none⟩ =
    .value ⟨.deemedImportButNoChargeableEventUnderArt333_3_a_ExportOutsideEu, []⟩ := by
  simp [evalArt333PreAndPostAccessionCustomsAndDeemedImports, hd]

-- Kernel regressions
example : exceedsTwentyPercent 20000 100000 = false := by decide +kernel
example : exceedsTwentyPercent 20001 100000 = true := by decide +kernel
example : (evalArt332PreAccessionBuildingSaleAdjustment
            ⟨some false, some true, some true, some true, some 20000, some 100000, some true, some false, none⟩) =
          .value ⟨.adjustPreAndPostVatCappedAt5YearsModernizationAtMost20PctArt332_10, some 5, []⟩ := by decide +kernel
example : (evalArt332PreAccessionBuildingSaleAdjustment
            ⟨some false, some true, some true, some true, some 20001, some 100000, some true, some false, none⟩) =
          .value ⟨.adjustPreAndPostVatFullArt305ModernizationOver20PctArt332_11, some 20, []⟩ := by decide +kernel
example : (evalArt332TransitionalContractsCertificatesAnd2013Theft
            ⟨.leasingContractConcludedBy2006_12_31Art332_15, some (ymd 2006 12 31), none, none, some true, none, none, none⟩) =
          .value ⟨.leasingInterestExcludedFromVatBaseArt332_15, []⟩ := by decide +kernel
example : (evalArt333PreAndPostAccessionCustomsAndDeemedImports
            ⟨.deemedImportAndChargeableEventExclusionArt333_2_3
              .exitFromPreAccessionTemporaryAdmissionArt333_2_a (some (ymd 2007 3 1))
              (some true) (some true) (some true) none none none (some false) (some true)
              none none (some false) (some false) (some (ymd 1998 12 31)) (some 99999)⟩) =
          .value ⟨.deemedImportButNoChargeableEventUnderArt333_3_c_QualifyingTransportEquipment, []⟩ := by decide +kernel

-- Missing-fact reporting regressions
example :
    (match evalArt332PreAccessionImmovableLettingAdjustment
        ⟨some true, some true, none, some 10000, some 100000, some true, some false⟩ with
     | .value r =>
         r.outcomeStatus == .needsEvidence &&
         r.modernizationExceedsTwentyPercent == some false &&
         r.missingFacts == [.inputFact "f_post_accession_work_begun_before_and_finished_after_accession_art332_1_e" []]
     | _ => false) = true := by decide +kernel

example :
    (match evalArt332PreAccessionBuildingSaleAdjustment
        ⟨some false, some true, some true, some true, some 10000, some 100000, some false, some true, none⟩ with
     | .value r =>
         r.outcomeStatus == .needsEvidence &&
         r.missingFacts == [.inputFact "f_built_or_transformed_or_modernized_before_accession_art332_12" []]
     | _ => false) = true := by decide +kernel

example :
    (match evalArt332TransitionalContractsCertificatesAnd2013Theft
        ⟨.firmResearchOrMonumentContractConcludedBy2006_12_31Art332_19_20, none, some true, none, none, none, none, none⟩ with
     | .value r =>
         r.outcomeStatus == .needsEvidence &&
         r.missingFacts == [.inputFact "f_relevant_date_or_addendum_date" [],
                            .inputFact "f_original_contract_date_art332_20_date" []]
     | _ => false) = true := by decide +kernel

example :
    (match evalArt333PreAndPostAccessionCustomsAndDeemedImports
        ⟨.deemedImportAndChargeableEventExclusionArt333_2_3
          .exitFromPreAccessionTemporaryAdmissionArt333_2_a (some (ymd 2007 3 1))
          (some true) (some true) (some true) none none none (some false) (some true)
          none none (some false) (some false) none none⟩ with
     | .value r =>
         r.outcomeStatus == .needsEvidence &&
         r.missingFacts == [.inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_first_use_date" [],
                            .inputFact "f_track_deemed_import_and_chargeable_event_exclusion_art333_2_3_import_vat_lei" []]
     | _ => false) = true := by decide +kernel

end RoFiscal.Articles.Art332_334_VatTransition
