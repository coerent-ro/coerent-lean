-- ABOUTME: Implements Romanian Fiscal Code Article 395 (Titlul VIII general excise exemptions) and HG 1/2016 Title VIII pts. 74-77.
-- ABOUTME: Encodes deterministic eligibility, certificate content/models, granting procedures, NATO Art. 402-407 overrides, and Art. 395(7)-(8) territorial gates.

import RoFiscal.Core.Verdict

namespace RoFiscal.Articles.Art395

open RoFiscal.Core (FactKey)

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

/-!
# Fiscal Code Article 395 — General Excise Exemptions (`Scutiri generale`)

Primary statutory source: Law 227/2015 (Fiscal Code, 10 Dec 2026 snapshot), Art. 395(1)–(8),
Arts. 336–337 (territorial definitions), Arts. 401–407, and implementing norms HG 1/2016 Title VIII pts. 74–77.

Explicit corpus boundaries:
- Art. 395(7)–(8): Council Directives 2007/74/EC and 2006/79/EC and the implementing Order of the
  Minister of Public Finance (including national option quantitative/monetary thresholds for
  third-country and Art. 337(1)-(2) third-territory travellers and small non-commercial consignments)
  are not compiled into the corpus. `evalArt395ThirdCountryImport` enforces primary Fiscal Code
  entry gates and exclusions deterministically, routes qualifying third-country and Art. 337(1)-(2)
  third-territory imports to external review, and preserves uncertainty on unknown inputs.
- Art. 395(2), (4): Operational channel guidance from HG 1/2016 Title VIII pts. 74–77 is executed
  deterministically (including pt. 74(2) legal-personality requirement, pt. 74(3)-(4) beneficiary
  location custody rules, pt. 74(10) VAT-exemption prerequisite for EU Reg. 282/2011 Annex II,
  pt. 75(7) 45-day clock triggered by complete documentation, and pt. 75(8) return of original
  documents); actual filing dates, completeness verification, payment proof, administrative quota
  approval, customs stamping, ANAF refund decisions (CPF Art. 168), and graphic form templates remain
  external to the corpus.
- Art. 395(5)–(6): Evaluates the NATO Treaty exclusion and Art. 395(6) domestic and endpoint-matched
  bilateral agreement exceptions using factual movement coverage and endpoint geography (respecting
  Art. 401(2) third-country transit); disputed agreement coverage and ordinary Art. 401–402/410
  applicability outside both special rules are referred rather than asserted unconditionally.
-/

/-! ## Shared Enums -/

/-- Buyer capacity under Art. 395(1)(c) and HG 1/2016 Title VIII pt. 74(2).
    Subordinate Ministry of National Defence structures qualify ONLY when they have legal personality. -/
inductive NatoBuyerRole where
  | armedForcesItself
  | natoSofaContractor
  | mapnOrSubordinatedEntityWithLegalPersonalityForNato
  | mapnSubordinatedEntityWithoutLegalPersonality
  | otherBuyer
  | unknown
deriving DecidableEq, Repr

/-- Qualifying armed-forces end-uses under Art. 395(1)(c) and (c^1). -/
inductive ArmedForcesEndUse where
  | forcesOwnUse
  | accompanyingCivilianStaff
  | messOrCanteenSupply
  | otherEndUse
  | unknown
deriving DecidableEq, Repr

/-- Quota-setting authority under HG 1/2016 Title VIII pt. 74(5)-(6) and pt. 75(2). -/
inductive QuotaAuthority where
  | ministryOfForeignAffairs
  | ministryOfNationalDefence
  | maeOrMapnByAgreementNature
  | notApplicable
deriving DecidableEq, Repr

/-- Required exemption certificate form under Art. 395(4) and HG 1/2016 Title VIII pt. 74(1), (1^1), (9)-(10^1), pt. 76, pt. 77.
    Identifies the required form model; does not verify physical or graphic template compliance. -/
inductive CertificateModel where
  | euReg282_2011AnnexII
  | euReg2022_1637Annex
  | omfp4146_2015Annex2UsForces
  | modelNeedsEvidence
  | notApplicable
deriving DecidableEq, Repr

/-! ## 1. Art. 395(1) — Substantive General Excise Exemption Eligibility (Single Claimed Ground) -/

/-- Claimed exemption ground under Art. 395(1)(a)-(d) with branch-specific facts. -/
inductive ExemptionClaim where
  | diplomaticOrConsular
  | internationalOrg
      (recognizedByRomania : Option Bool)
      (withinConventionOrSeatLimits : Option Bool)
  | natoArmedForces
      (beneficiaryStateIsRomania : Option Bool)
      (isNatoPartyState : Option Bool)
      (buyerRole : NatoBuyerRole)
      (endUse : ArmedForcesEndUse)
  | euCsdpArmedForces
      (beneficiaryStateIsRomania : Option Bool)
      (isEuMemberState : Option Bool)
      (participatingInEuCsdpAction : Option Bool)
      (endUse : ArmedForcesEndUse)
  | internationalAgreement
      (forConsumptionUnderAgreement : Option Bool)
      (agreementAuthorisedForVatExemption : Option Bool)
  | otherNonQualifying
  | unknown
deriving DecidableEq, Repr

structure ExemptionFacts where
  isExcisableProduct : Option Bool
  claim : ExemptionClaim
deriving DecidableEq, Repr

inductive ExemptionStatus where
  | exempt
  | notExempt
  | needsEvidence
deriving DecidableEq, Repr

inductive ExemptionReason where
  | diplomaticOrConsularUse
  | recognizedInternationalOrgUse
  | natoForcesQualifyingUse
  | euCsdpForcesQualifyingUse
  | vatAuthorisedAgreementUse
  | notExcisableProduct
  | nonQualifyingGround
  | orgNotRecognizedByRomania
  | outsideConventionOrSeatLimits
  | romanianArmedForcesExcluded
  | notNatoPartyState
  | nonQualifyingNatoBuyer
  | mapnSubordinateLacksLegalPersonality
  | notEuMemberState
  | notEuCsdpAction
  | nonQualifyingArmedForcesEndUse
  | notForAgreementConsumption
  | agreementNotVatAuthorised
  | missingRequiredEvidence
deriving DecidableEq, Repr

structure ExemptionResult where
  decision : ExemptionStatus
  reason : ExemptionReason
  quotaAuthority : QuotaAuthority
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Helper classifying whether an armed-forces end-use qualifies under Art. 395(1)(c) or (c^1). -/
def isQualifyingArmedForcesEndUse : ArmedForcesEndUse → Option Bool
  | .forcesOwnUse => some true
  | .accompanyingCivilianStaff => some true
  | .messOrCanteenSupply => some true
  | .otherEndUse => some false
  | .unknown => none

/-- Helper classifying whether a buyer role qualifies under Art. 395(1)(c) and HG 1/2016 pt. 74(2).
    Subordinate Ministry of National Defence structures without legal personality are excluded. -/
def isQualifyingNatoBuyerRole : NatoBuyerRole → Option Bool
  | .armedForcesItself => some true
  | .natoSofaContractor => some true
  | .mapnOrSubordinatedEntityWithLegalPersonalityForNato => some true
  | .mapnSubordinatedEntityWithoutLegalPersonality => some false
  | .otherBuyer => some false
  | .unknown => none

/-- Shared Art. 395(1)(c) NATO armed forces check (excluding Romania's own armed forces
    and MApN subordinate structures lacking legal personality per HG 1/2016 pt. 74(2)). -/
def checkArt395NatoEligibility
    (beneficiaryStateIsRomania : Option Bool)
    (isNatoPartyState : Option Bool)
    (buyerRole : NatoBuyerRole)
    (endUse : ArmedForcesEndUse) : ExemptionResult :=
  if beneficiaryStateIsRomania = some true then
    ⟨.notExempt, .romanianArmedForcesExcluded, .notApplicable, []⟩
  else if isNatoPartyState = some false then
    ⟨.notExempt, .notNatoPartyState, .notApplicable, []⟩
  else if buyerRole = .mapnSubordinatedEntityWithoutLegalPersonality then
    ⟨.notExempt, .mapnSubordinateLacksLegalPersonality, .notApplicable, []⟩
  else if buyerRole = .otherBuyer then
    ⟨.notExempt, .nonQualifyingNatoBuyer, .notApplicable, []⟩
  else if isQualifyingArmedForcesEndUse endUse = some false then
    ⟨.notExempt, .nonQualifyingArmedForcesEndUse, .notApplicable, []⟩
  else if beneficiaryStateIsRomania = some false ∧
          isNatoPartyState = some true ∧
          isQualifyingNatoBuyerRole buyerRole = some true ∧
          isQualifyingArmedForcesEndUse endUse = some true then
    ⟨.exempt, .natoForcesQualifyingUse, .ministryOfNationalDefence, []⟩
  else
    ⟨.needsEvidence, .missingRequiredEvidence, .ministryOfNationalDefence, []⟩

/-- Evaluates the claimed Art. 395(1) ground independently of product excisability. -/
def checkExemptionClaim : ExemptionClaim → ExemptionResult
  | .diplomaticOrConsular =>
      ⟨.exempt, .diplomaticOrConsularUse, .ministryOfForeignAffairs, []⟩
  | .internationalOrg recognized withinLimits =>
      if recognized = some false then
        ⟨.notExempt, .orgNotRecognizedByRomania, .notApplicable, []⟩
      else if withinLimits = some false then
        ⟨.notExempt, .outsideConventionOrSeatLimits, .notApplicable, []⟩
      else if recognized = some true ∧ withinLimits = some true then
        ⟨.exempt, .recognizedInternationalOrgUse, .ministryOfForeignAffairs, []⟩
      else
        ⟨.needsEvidence, .missingRequiredEvidence, .ministryOfForeignAffairs, []⟩
  | .natoArmedForces isRo isNato role endUse =>
      checkArt395NatoEligibility isRo isNato role endUse
  | .euCsdpArmedForces isRo isEu inCsdp endUse =>
      if isRo = some true then
        ⟨.notExempt, .romanianArmedForcesExcluded, .notApplicable, []⟩
      else if isEu = some false then
        ⟨.notExempt, .notEuMemberState, .notApplicable, []⟩
      else if inCsdp = some false then
        ⟨.notExempt, .notEuCsdpAction, .notApplicable, []⟩
      else if isQualifyingArmedForcesEndUse endUse = some false then
        ⟨.notExempt, .nonQualifyingArmedForcesEndUse, .notApplicable, []⟩
      else if isRo = some false ∧ isEu = some true ∧ inCsdp = some true ∧
              isQualifyingArmedForcesEndUse endUse = some true then
        ⟨.exempt, .euCsdpForcesQualifyingUse, .ministryOfNationalDefence, []⟩
      else
        ⟨.needsEvidence, .missingRequiredEvidence, .ministryOfNationalDefence, []⟩
  | .internationalAgreement forConsumption vatAuthorised =>
      if forConsumption = some false then
        ⟨.notExempt, .notForAgreementConsumption, .notApplicable, []⟩
      else if vatAuthorised = some false then
        ⟨.notExempt, .agreementNotVatAuthorised, .notApplicable, []⟩
      else if forConsumption = some true ∧ vatAuthorised = some true then
        ⟨.exempt, .vatAuthorisedAgreementUse, .maeOrMapnByAgreementNature, []⟩
      else
        ⟨.needsEvidence, .missingRequiredEvidence, .maeOrMapnByAgreementNature, []⟩
  | .otherNonQualifying =>
      ⟨.notExempt, .nonQualifyingGround, .notApplicable, []⟩
  | .unknown =>
      ⟨.needsEvidence, .missingRequiredEvidence, .notApplicable, []⟩

/-- Public evaluator for Fiscal Code Art. 395(1)(a)-(d) and HG 1/2016 Title VIII pt. 74(2),(5)-(6).
    Assesses one claimed ground at a time; a negative result on one ground does not exclude a separate ground. -/
def evalArt395Exemption (f : ExemptionFacts) : ExemptionResult :=
  let res : ExemptionResult :=
    if f.isExcisableProduct = some false then
      ⟨.notExempt, .notExcisableProduct, .notApplicable, []⟩
    else
      let claimRes := checkExemptionClaim f.claim
      match claimRes.decision with
      | .notExempt => claimRes
      | .exempt =>
          match f.isExcisableProduct with
          | some true => claimRes
          | _ => ⟨.needsEvidence, .missingRequiredEvidence, claimRes.quotaAuthority, []⟩
      | .needsEvidence => claimRes
  { res with
    missingFacts :=
      if res.decision == .needsEvidence then
        missingIfNone (.inputFact "f_is_excisable_product" []) f.isExcisableProduct ++
        match f.claim with
        | .internationalOrg recognized withinLimits =>
            missingIfNone (.inputFact "f_claim_international_org_recognized_by_romania" []) recognized ++
            missingIfNone (.inputFact "f_claim_international_org_within_convention_or_seat_limits" []) withinLimits
        | .natoArmedForces isRo isNato _ _ =>
            missingIfNone (.inputFact "f_claim_nato_armed_forces_beneficiary_state_is_romania" []) isRo ++
            missingIfNone (.inputFact "f_claim_nato_armed_forces_is_nato_party_state" []) isNato
        | .euCsdpArmedForces isRo isEu inCsdp _ =>
            missingIfNone (.inputFact "f_claim_eu_csdp_armed_forces_beneficiary_state_is_romania" []) isRo ++
            missingIfNone (.inputFact "f_claim_eu_csdp_armed_forces_is_eu_member_state" []) isEu ++
            missingIfNone (.inputFact "f_claim_eu_csdp_armed_forces_participating_in_eu_csdp_action" []) inCsdp
        | .internationalAgreement forCons vatAuth =>
            missingIfNone (.inputFact "f_claim_international_agreement_for_consumption_under_agreement" []) forCons ++
            missingIfNone (.inputFact "f_claim_international_agreement_agreement_authorised_for_vat_exemption" []) vatAuth
        | _ => []
      else [] }

/-! ## 2. Art. 395(3)-(4) — Exemption Certificate for Intra-EU Duty-Suspension Movements -/

structure CertificateFacts where
  art395_1Exempt : Option Bool
  isCrossBorderIntraEu : Option Bool
  underExciseSuspension : Option Bool
  isUsArmedForcesInRomania : Option Bool
  operationIsVatExempt : Option Bool
  usesVatExemptionCertificate : Option Bool
  certificateAccompaniesMovement : Option Bool
  indicatesProductNature : Option Bool
  indicatesProductQuantity : Option Bool
  indicatesProductValue : Option Bool
  indicatesExemptConsigneeIdentity : Option Bool
  indicatesHostMemberStateCertifying : Option Bool
  certifiedByHostAuthorityBeforeDispatch : Option Bool
deriving DecidableEq, Repr

inductive CertificateStatus where
  | compliantArt395_3Content
  | missingCertificate
  | incompleteMandatoryContent
  | missingPriorHostCertification
  | notRequiredUnderArt395_3
  | needsEvidence
deriving DecidableEq, Repr

structure CertificateResult where
  status : CertificateStatus
  requiredModel : CertificateModel
  missingMandatoryItemCount : Nat
  unverifiedMandatoryItemCount : Nat
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Selects the required exemption certificate form under Art. 395(4) and HG 1/2016 pt. 74(1),(1^1),(9)-(10^1).
    Per pt. 74(10), EU Reg. 282/2011 Annex II requires BOTH that the operation is VAT-exempt AND that
    the combined VAT/excise certificate is used; otherwise EU Reg. 2022/1637 Annex applies (pt. 74(10^1)),
    except US forces in Romania which use OMFP 4146/2015 Annex 2 (pt. 74(1^1)). -/
def selectCertificateModel
    (isUsArmedForcesInRomania : Option Bool)
    (operationIsVatExempt : Option Bool)
    (usesVatExemptionCertificate : Option Bool) : CertificateModel :=
  match isUsArmedForcesInRomania with
  | some true => .omfp4146_2015Annex2UsForces
  | some false =>
      if operationIsVatExempt = some false ∨ usesVatExemptionCertificate = some false then
        .euReg2022_1637Annex
      else if operationIsVatExempt = some true ∧ usesVatExemptionCertificate = some true then
        .euReg282_2011AnnexII
      else
        .modelNeedsEvidence
  | none => .modelNeedsEvidence

def countConfirmedMissingItems (f : CertificateFacts) : Nat :=
  (if f.indicatesProductNature = some false then 1 else 0) +
  (if f.indicatesProductQuantity = some false then 1 else 0) +
  (if f.indicatesProductValue = some false then 1 else 0) +
  (if f.indicatesExemptConsigneeIdentity = some false then 1 else 0) +
  (if f.indicatesHostMemberStateCertifying = some false then 1 else 0)

def countUnverifiedItems (f : CertificateFacts) : Nat :=
  (if f.indicatesProductNature ≠ some true then 1 else 0) +
  (if f.indicatesProductQuantity ≠ some true then 1 else 0) +
  (if f.indicatesProductValue ≠ some true then 1 else 0) +
  (if f.indicatesExemptConsigneeIdentity ≠ some true then 1 else 0) +
  (if f.indicatesHostMemberStateCertifying ≠ some true then 1 else 0)

/-- Public evaluator for Fiscal Code Art. 395(3)-(4) and HG 1/2016 Title VIII pt. 74(1),(1^1),(3),(10)-(10^1).
    Keeps Art. 395(3) content and prior host-authority endorsement distinct from Art. 395(4) required form
    selection (actual physical/graphic form verification remains external). -/
def evalArt395ExemptionCertificate (f : CertificateFacts) : CertificateResult :=
  let res : CertificateResult :=
    if f.art395_1Exempt = some false ∨
       f.isCrossBorderIntraEu = some false ∨
       f.underExciseSuspension = some false then
      ⟨.notRequiredUnderArt395_3, .notApplicable, 0, 0, []⟩
    else if f.art395_1Exempt = none ∨
            f.isCrossBorderIntraEu = none ∨
            f.underExciseSuspension = none then
      ⟨.needsEvidence, .modelNeedsEvidence, 0, 0, []⟩
    else
      let model := selectCertificateModel
        f.isUsArmedForcesInRomania f.operationIsVatExempt f.usesVatExemptionCertificate
      let confirmedMissing := countConfirmedMissingItems f
      let unverified := countUnverifiedItems f
      if f.certificateAccompaniesMovement = some false then
        ⟨.missingCertificate, model, confirmedMissing, unverified, []⟩
      else if confirmedMissing > 0 then
        ⟨.incompleteMandatoryContent, model, confirmedMissing, unverified, []⟩
      else if f.certifiedByHostAuthorityBeforeDispatch = some false then
        ⟨.missingPriorHostCertification, model, confirmedMissing, unverified, []⟩
      else if f.certificateAccompaniesMovement = some true ∧
              unverified = 0 ∧
              f.certifiedByHostAuthorityBeforeDispatch = some true then
        ⟨.compliantArt395_3Content, model, 0, 0, []⟩
      else
        ⟨.needsEvidence, model, confirmedMissing, unverified, []⟩
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        let triggers :=
          missingIfNone (.inputFact "f_art395_1_exempt" []) f.art395_1Exempt ++
          missingIfNone (.inputFact "f_is_cross_border_intra_eu" []) f.isCrossBorderIntraEu ++
          missingIfNone (.inputFact "f_under_excise_suspension" []) f.underExciseSuspension
        if !triggers.isEmpty then triggers
        else
          missingIfNone (.inputFact "f_certificate_accompanies_movement" []) f.certificateAccompaniesMovement ++
          missingIfNone (.inputFact "f_indicates_product_nature" []) f.indicatesProductNature ++
          missingIfNone (.inputFact "f_indicates_product_quantity" []) f.indicatesProductQuantity ++
          missingIfNone (.inputFact "f_indicates_product_value" []) f.indicatesProductValue ++
          missingIfNone (.inputFact "f_indicates_exempt_consignee_identity" []) f.indicatesExemptConsigneeIdentity ++
          missingIfNone (.inputFact "f_indicates_host_member_state_certifying" []) f.indicatesHostMemberStateCertifying ++
          missingIfNone (.inputFact "f_certified_by_host_authority_before_dispatch" []) f.certifiedByHostAuthorityBeforeDispatch
      else if res.status == .compliantArt395_3Content && res.requiredModel == .modelNeedsEvidence then
        missingIfNone (.inputFact "f_is_us_armed_forces_in_romania" []) f.isUsArmedForcesInRomania ++
        missingIfNone (.inputFact "f_operation_is_vat_exempt" []) f.operationIsVatExempt ++
        missingIfNone (.inputFact "f_uses_vat_exemption_certificate" []) f.usesVatExemptionCertificate
      else [] }

/-! ## 3. Art. 395(2), (4) — Granting Procedure under HG 1/2016 Title VIII pts. 74-77 -/

inductive ProcedureGround where
  | diplomaticOrConsular
  | internationalOrgOrMember
  | natoArmedForces
  | euCsdpArmedForces
  | internationalAgreementGeneral
  | internationalAgreementDefence
deriving DecidableEq, Repr

inductive SupplyChannel where
  | fiscalWarehouseOrRegisteredConsignor
  | retailFuelStation
  | directImportFromThirdCountry
  | purchaseFromDutyPaidImporter
  | electricityOrNaturalGasSupply
deriving DecidableEq, Repr

structure GrantingProcedureFacts where
  ground : ProcedureGround
  channel : SupplyChannel
  beneficiaryLocatedInRomania : Option Bool
  isUsArmedForcesInRomania : Option Bool
  operationIsVatExempt : Option Bool
  usesVatExemptionCertificate : Option Bool
deriving DecidableEq, Repr

inductive GrantingMode where
  | directExemption
  | refundToBeneficiary
  | directToBeneficiaryRefundToImporter
deriving DecidableEq, Repr

inductive EndorsingAuthority where
  | romanianTerritorialCustomsAuthority
  | hostMemberStateCompetentAuthority
  | needsBeneficiaryLocationEvidence
  | noneRefundAtFiscalAuthority
deriving DecidableEq, Repr

inductive CertificateValidity where
  | perOperation
  | oneCalendarYearFromEndorsement
  | notApplicable
deriving DecidableEq, Repr

inductive CertificateCopyCustody where
  | roBeneficiaryTwoCopiesConsignorAndTransportBeneficiary
  | otherHostMsRulesOneCopyAccompaniesIntraEuMovement
  | importTwoCopiesBeneficiaryAndRomanianEntryCustoms
  | dutyPaidImporterTwoCopiesAccompanyingBeneficiaryAndImporter
  | utilityTwoCopiesBeneficiaryAndSupplier
  | noCertificatePumpRefundUsesCertifiedFiscalReceipts
  | needsBeneficiaryLocationEvidence
deriving DecidableEq, Repr

inductive RefundFilingRule where
  | noneDirectExemption
  | beneficiaryByFollowingMonthEndCpf219
  | importerBy25thFollowingMonthCpf219
deriving DecidableEq, Repr

inductive RefundClockTrigger where
  | fortyFiveDaysFromCompleteDocumentationSubmission
  | cpfArt168AfterFiscalAuthorityAdmissionDecision
  | notApplicable
deriving DecidableEq, Repr

inductive PostResolutionDocDuty where
  | returnOriginalDocumentsToBeneficiaryPt75_8
  | fiscalAuthorityDecisionAndProcessVerbalPt76_10
  | retainCertificateAndTransportRecords
  | retainCertificateCopiesAndExciseFreeInvoicesPt77
  | notApplicable
deriving DecidableEq, Repr

/-- Typed certificate copy requirement distinguishing Romanian 2-copy rules, pump refund (0),
    foreign host Member State rules, and undetermined status when beneficiary location is unknown. -/
inductive CertificateCopyCount where
  | twoCopiesRoCustomsPt74_77
  | zeroCopiesPumpRefund
  | determinedByHostMemberState
  | undeterminedNeedsBeneficiaryLocation
deriving DecidableEq, Repr

inductive TransportDocRequirement where
  | certificateAndPrintedEadArt402AndReceiptReportArt404
  | certifiedFiscalReceiptsWithPlateAndNameMonthlyBreakdownAndAnnex27
  | certificateAndCustomsDocument
  | certificateAndExciseFreeInvoiceCustomsProofAndAnnex27ForImporter
  | certificateRetainedByUtilityAndExciseFreeInvoices
deriving DecidableEq, Repr

inductive ExternalNormDependency where
  | maeMapnQuotaCustomsEndorsementAndExternalFormTemplates
  | maeMapnPerVehiclePersonMonthlyQuotaReconciliationAndAnnex27
  | customsEndorsementAnafRefundDecisionAndExternalTemplates
  | customsEndorsementAndExternalFormTemplates
deriving DecidableEq, Repr

structure GrantingProcedureResult where
  grantingMode : GrantingMode
  quotaAuthority : QuotaAuthority
  endorsingAuthority : EndorsingAuthority
  certificateModel : CertificateModel
  certificateCopiesRequired : CertificateCopyCount
  copyCustody : CertificateCopyCustody
  certificateValidity : CertificateValidity
  refundFilingRule : RefundFilingRule
  refundSettlementDays : Option Nat
  refundClockTrigger : RefundClockTrigger
  postResolutionOriginalDocDuty : PostResolutionDocDuty
  transportAndRecordRequirement : TransportDocRequirement
  externalDependency : ExternalNormDependency
  missingFacts : List FactKey
deriving DecidableEq, Repr

def quotaAuthorityForGround : ProcedureGround → QuotaAuthority
  | .diplomaticOrConsular => .ministryOfForeignAffairs
  | .internationalOrgOrMember => .ministryOfForeignAffairs
  | .natoArmedForces => .ministryOfNationalDefence
  | .euCsdpArmedForces => .ministryOfNationalDefence
  | .internationalAgreementGeneral => .ministryOfForeignAffairs
  | .internationalAgreementDefence => .ministryOfNationalDefence

/-- Public evaluator for Fiscal Code Art. 395(2), (4) and HG 1/2016 Title VIII pts. 74-77.
    Branches pt. 74(3)-(4) customs endorsement and 2-copy custody on beneficiary location,
    enforces pt. 74(10) VAT-exemption prerequisite for EU Reg. 282/2011 Annex II, exposes
    pt. 75(7) complete-documentation trigger for the 45-day refund clock and pt. 75(8)
    original-document return duty, and keeps dates/file verification external. -/
def evalArt395GrantingProcedure (f : GrantingProcedureFacts) : GrantingProcedureResult :=
  let quota := quotaAuthorityForGround f.ground
  let model := selectCertificateModel
    f.isUsArmedForcesInRomania f.operationIsVatExempt f.usesVatExemptionCertificate
  let res : GrantingProcedureResult :=
    match f.channel with
    | .fiscalWarehouseOrRegisteredConsignor =>
        let (endorsing, copies, custody) :=
          match f.beneficiaryLocatedInRomania with
          | some true =>
              (.romanianTerritorialCustomsAuthority, .twoCopiesRoCustomsPt74_77,
               .roBeneficiaryTwoCopiesConsignorAndTransportBeneficiary)
          | some false =>
              (.hostMemberStateCompetentAuthority, .determinedByHostMemberState,
               .otherHostMsRulesOneCopyAccompaniesIntraEuMovement)
          | none =>
              (.needsBeneficiaryLocationEvidence, .undeterminedNeedsBeneficiaryLocation,
               .needsBeneficiaryLocationEvidence)
        ⟨.directExemption,
         quota,
         endorsing,
         model,
         copies,
         custody,
         .perOperation,
         .noneDirectExemption,
         none,
         .notApplicable,
         .retainCertificateAndTransportRecords,
         .certificateAndPrintedEadArt402AndReceiptReportArt404,
         .maeMapnQuotaCustomsEndorsementAndExternalFormTemplates,
         []⟩
    | .retailFuelStation =>
        ⟨.refundToBeneficiary,
         quota,
         .noneRefundAtFiscalAuthority,
         .notApplicable,
         .zeroCopiesPumpRefund,
         .noCertificatePumpRefundUsesCertifiedFiscalReceipts,
         .notApplicable,
         .beneficiaryByFollowingMonthEndCpf219,
         some 45,
         .fortyFiveDaysFromCompleteDocumentationSubmission,
         .returnOriginalDocumentsToBeneficiaryPt75_8,
         .certifiedFiscalReceiptsWithPlateAndNameMonthlyBreakdownAndAnnex27,
         .maeMapnPerVehiclePersonMonthlyQuotaReconciliationAndAnnex27,
         []⟩
    | .directImportFromThirdCountry =>
        ⟨.directExemption,
         quota,
         .romanianTerritorialCustomsAuthority,
         model,
         .twoCopiesRoCustomsPt74_77,
         .importTwoCopiesBeneficiaryAndRomanianEntryCustoms,
         .perOperation,
         .noneDirectExemption,
         none,
         .notApplicable,
         .retainCertificateAndTransportRecords,
         .certificateAndCustomsDocument,
         .customsEndorsementAndExternalFormTemplates,
         []⟩
    | .purchaseFromDutyPaidImporter =>
        ⟨.directToBeneficiaryRefundToImporter,
         quota,
         .romanianTerritorialCustomsAuthority,
         model,
         .twoCopiesRoCustomsPt74_77,
         .dutyPaidImporterTwoCopiesAccompanyingBeneficiaryAndImporter,
         .perOperation,
         .importerBy25thFollowingMonthCpf219,
         none,
         .cpfArt168AfterFiscalAuthorityAdmissionDecision,
         .fiscalAuthorityDecisionAndProcessVerbalPt76_10,
         .certificateAndExciseFreeInvoiceCustomsProofAndAnnex27ForImporter,
         .customsEndorsementAnafRefundDecisionAndExternalTemplates,
         []⟩
    | .electricityOrNaturalGasSupply =>
        ⟨.directExemption,
         quota,
         .romanianTerritorialCustomsAuthority,
         model,
         .twoCopiesRoCustomsPt74_77,
         .utilityTwoCopiesBeneficiaryAndSupplier,
         .oneCalendarYearFromEndorsement,
         .noneDirectExemption,
         none,
         .notApplicable,
         .retainCertificateCopiesAndExciseFreeInvoicesPt77,
         .certificateRetainedByUtilityAndExciseFreeInvoices,
         .customsEndorsementAndExternalFormTemplates,
         []⟩
  { res with
    missingFacts :=
      (if res.endorsingAuthority == .needsBeneficiaryLocationEvidence then
        missingIfNone (.inputFact "f_beneficiary_located_in_romania" []) f.beneficiaryLocatedInRomania
      else []) ++
      (if res.certificateModel == .modelNeedsEvidence then
        missingIfNone (.inputFact "f_is_us_armed_forces_in_romania" []) f.isUsArmedForcesInRomania ++
        missingIfNone (.inputFact "f_operation_is_vat_exempt" []) f.operationIsVatExempt ++
        missingIfNone (.inputFact "f_uses_vat_exemption_certificate" []) f.usesVatExemptionCertificate
      else []) }

/-! ## 4. Art. 395(5)-(6) — NATO Armed Forces Movements & Art. 402-407 Procedures -/

/-- Endpoint-and-transit geography respecting Art. 401(2) (which allows third-country transit for intra-EU
    movements) and Art. 395(6) (which requires exclusively national territory for the domestic exception). -/
inductive NatoMovementGeography where
  | exclusivelyOnRomanianTerritoryNoForeignTransit
  | romanianEndpointsWithForeignTransit
  | betweenRomaniaAndOtherEuMsEndpoints
  | betweenTwoOtherEuMsEndpoints
  | nonIntraEuThirdCountryEndpoint
  | unknown
deriving DecidableEq, Repr

/-- Factual coverage by a bilateral Member State agreement (separate from endpoint matching and legal effect). -/
inductive BilateralAgreementCoverage where
  | coveredByAgreement
  | noAgreementCoversMovement
  | disputedCoverage
  | unknown
deriving DecidableEq, Repr

structure NatoMovementFacts where
  isExcisableProduct : Option Bool
  underExciseSuspension : Option Bool
  beneficiaryStateIsRomania : Option Bool
  isNatoPartyState : Option Bool
  buyerRole : NatoBuyerRole
  endUse : ArmedForcesEndUse
  geography : NatoMovementGeography
  governedDirectlyByNatoTreaty : Option Bool
  agreementWithOtherMsStatus : BilateralAgreementCoverage
  agreementPartnerMatchesOtherEndpointMs : Option Bool
deriving DecidableEq, Repr

inductive Art402To407Status where
  | excludedByArt395_5NatoTreaty
  | applicableByArt395_6DomesticException
  | applicableByArt395_6BilateralAgreement
  | noArt395_5ExclusionCheckOrdinaryScope
  | disputedAgreementCoverageNeedsReview
  | domesticEndpointsWithTransitNeedsOrdinaryReview
  | outsideArt395_5_6Scope
  | needsEvidence
deriving DecidableEq, Repr

/-- Explicit applicability verdict separating affirmative, excluded, undetermined/review,
    and genuinely out-of-scope Art. 395(5)-(6) outcomes (never rendering unresolved cases as "Not applicable"). -/
inductive Art402To407Applicability where
  | applicable
  | excluded
  | undeterminedNeedsEvidenceOrReview
  | notApplicableOutsideScope
deriving DecidableEq, Repr

structure NatoMovementProcedureResult where
  art402To407Status : Art402To407Status
  art402To407Apply : Art402To407Applicability
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Public evaluator for Fiscal Code Art. 395(5)-(6).
    Directly verifies Art. 395(1)(c) NATO qualification (including HG 1/2016 pt. 74(2) legal-personality
    requirement), defines routes by endpoints and transit, separates factual bilateral-agreement coverage
    from endpoint matching and legal effect, refers disputed coverage, and distinguishes genuinely
    out-of-scope movements from undetermined/review-needed cases. -/
def evalArt395NatoMovementProcedures (f : NatoMovementFacts) : NatoMovementProcedureResult :=
  let natoCheck := checkArt395NatoEligibility f.beneficiaryStateIsRomania f.isNatoPartyState f.buyerRole f.endUse
  let res : NatoMovementProcedureResult :=
    if f.isExcisableProduct = some false ∨
       f.underExciseSuspension = some false ∨
       natoCheck.decision = .notExempt ∨
       f.geography = .nonIntraEuThirdCountryEndpoint then
      ⟨.outsideArt395_5_6Scope, .notApplicableOutsideScope, []⟩
    else if f.isExcisableProduct = none ∨
            f.underExciseSuspension = none ∨
            natoCheck.decision = .needsEvidence ∨
            f.geography = .unknown then
      ⟨.needsEvidence, .undeterminedNeedsEvidenceOrReview, []⟩
    else
      match f.geography with
      | .exclusivelyOnRomanianTerritoryNoForeignTransit =>
          ⟨.applicableByArt395_6DomesticException, .applicable, []⟩
      | .romanianEndpointsWithForeignTransit =>
          ⟨.domesticEndpointsWithTransitNeedsOrdinaryReview, .undeterminedNeedsEvidenceOrReview, []⟩
      | .betweenRomaniaAndOtherEuMsEndpoints =>
          match f.agreementWithOtherMsStatus with
          | .disputedCoverage =>
              ⟨.disputedAgreementCoverageNeedsReview, .undeterminedNeedsEvidenceOrReview, []⟩
          | .coveredByAgreement =>
              match f.agreementPartnerMatchesOtherEndpointMs with
              | some true =>
                  ⟨.applicableByArt395_6BilateralAgreement, .applicable, []⟩
              | some false =>
                  -- Agreement is with a different Member State than the endpoint (e.g. FR agreement on DE->RO):
                  -- Art. 395(6) does not trigger; evaluate Art. 395(5) directly.
                  match f.governedDirectlyByNatoTreaty with
                  | some true => ⟨.excludedByArt395_5NatoTreaty, .excluded, []⟩
                  | some false => ⟨.noArt395_5ExclusionCheckOrdinaryScope, .undeterminedNeedsEvidenceOrReview, []⟩
                  | none => ⟨.needsEvidence, .undeterminedNeedsEvidenceOrReview, []⟩
              | none =>
                  ⟨.needsEvidence, .undeterminedNeedsEvidenceOrReview, []⟩
          | .noAgreementCoversMovement =>
              match f.governedDirectlyByNatoTreaty with
              | some true => ⟨.excludedByArt395_5NatoTreaty, .excluded, []⟩
              | some false => ⟨.noArt395_5ExclusionCheckOrdinaryScope, .undeterminedNeedsEvidenceOrReview, []⟩
              | none => ⟨.needsEvidence, .undeterminedNeedsEvidenceOrReview, []⟩
          | .unknown =>
              -- Do not short-circuit to ordinary review while Art. 395(6) agreement coverage is unknown,
              -- because confirming a matching bilateral agreement changes the statutory ground to Art. 395(6).
              ⟨.needsEvidence, .undeterminedNeedsEvidenceOrReview, []⟩
      | .betweenTwoOtherEuMsEndpoints =>
          match f.governedDirectlyByNatoTreaty with
          | some true => ⟨.excludedByArt395_5NatoTreaty, .excluded, []⟩
          | some false => ⟨.noArt395_5ExclusionCheckOrdinaryScope, .undeterminedNeedsEvidenceOrReview, []⟩
          | none => ⟨.needsEvidence, .undeterminedNeedsEvidenceOrReview, []⟩
      | .nonIntraEuThirdCountryEndpoint => ⟨.outsideArt395_5_6Scope, .notApplicableOutsideScope, []⟩
      | .unknown => ⟨.needsEvidence, .undeterminedNeedsEvidenceOrReview, []⟩
  { res with
    missingFacts :=
      if res.art402To407Status == .needsEvidence then
        let prereqs :=
          missingIfNone (.inputFact "f_is_excisable_product" []) f.isExcisableProduct ++
          missingIfNone (.inputFact "f_under_excise_suspension" []) f.underExciseSuspension ++
          missingIfNone (.inputFact "f_beneficiary_state_is_romania" []) f.beneficiaryStateIsRomania ++
          missingIfNone (.inputFact "f_is_nato_party_state" []) f.isNatoPartyState
        if !prereqs.isEmpty then prereqs
        else
          match f.geography with
          | .betweenTwoOtherEuMsEndpoints =>
              missingIfNone (.inputFact "f_governed_directly_by_nato_treaty" []) f.governedDirectlyByNatoTreaty
          | .betweenRomaniaAndOtherEuMsEndpoints =>
              if f.agreementWithOtherMsStatus == .coveredByAgreement &&
                  f.agreementPartnerMatchesOtherEndpointMs.isNone then
                [.inputFact "f_agreement_partner_matches_other_endpoint_ms" []]
              else
                missingIfNone (.inputFact "f_governed_directly_by_nato_treaty" []) f.governedDirectlyByNatoTreaty
          | _ => []
      else [] }

/-! ## 5. Art. 395(7)-(8) — Definitive Imports from Third Countries & Art. 337 Third Territories -/

/-- Territory of departure (for travellers) or dispatch (for parcels) under Fiscal Code Art. 336 pts. 22, 24, 26
    and Art. 337(1)-(3) — NOT place of manufacture of the goods. -/
inductive ImportOriginTerritory where
  | thirdCountryOutsideEu
  | thirdTerritoryArt337_1_or_2
  | deemedEuMemberStateRouteArt337_3
  | ordinaryEuMemberStateTerritory
  | unknown
deriving DecidableEq, Repr

/-- Traveller physical transit status under Council Directive 2007/74/EC Arts. 1-3 and OMFP 105/2016 Art. 3(6)-(7).
    Distinguishes direct intra-EU journeys (or overflight without landing), actual physical transit through
    a third country (e.g. France -> Serbia by road -> Romania), mere transit through an Art. 337(1)-(2)
    third territory (distinct from starting in that territory), and transit with proved EU taxation and no refund. -/
inductive TravellerTransitRoute where
  | noThirdCountryTransitOrOverflightOnly
  | thirdCountryTransitTaxNotProvedOrUnverified
  | thirdTerritoryArt337TransitUnverified
  | transitWithEuTaxNoRefundProved
  | unknown
deriving DecidableEq, Repr

inductive ThirdCountryImportPathway where
  | travellerPersonalLuggage
  | smallNonCommercialConsignment
  | otherImportCategory
  | unknown
deriving DecidableEq, Repr

structure ThirdCountryImportFacts where
  isDefinitiveImport : Option Bool
  originTerritory : ImportOriginTerritory
  isNonCommercial : Option Bool
  pathway : ThirdCountryImportPathway
  travellerTransitRoute : Option TravellerTransitRoute
deriving DecidableEq, Repr

inductive ThirdCountryImportStatus where
  | requiresExternalDirectiveAndOrderCheck
  | requiresExternalTerritorialAndOrderReview
  | notExemptNotDefinitiveImport
  | notExemptIntraEuOrDeemedEuOrigin
  | notExemptCommercialCharacter
  | notExemptOutsidePathways
  | needsEvidence
deriving DecidableEq, Repr

inductive ExternalImportDirective where
  | councilDirective2007_74_EC
  | councilDirective2007_74_EC_ThirdTerritory
  | councilDirective2007_74_EC_Art2TransitReview
  | councilDirective2007_74_EC_Art2To3TerritoryTransitReview
  | councilDirective2006_79_EC
  | thirdTerritorySmallConsignmentExternalReview
  | unresolvedNeedsEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Explicit verdict for Art. 395(8) ministerial order verification, preventing unresolved cases
    from rendering as "Not applicable". -/
inductive MinisterialOrderRequirement where
  | required
  | notRequired
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure ThirdCountryImportResult where
  status : ThirdCountryImportStatus
  applicableDirective : ExternalImportDirective
  ministerialOrderArt395_8Required : MinisterialOrderRequirement
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Public evaluator for Fiscal Code Art. 395(7)-(8) read with Arts. 336-337, Directive 2007/74/EC Art. 2,
    and OMFP 105/2016 Art. 3(6)-(7).
    Rejects non-definitive, commercial, outside-pathway, and confirmed ordinary intra-EU/deemed-EU journeys
    (including parcels and overflight without landing). Refers actual third-country/third-territory traveller
    transit (e.g. EU goods via Serbia by road where normal MS taxation without refund is not proved) to
    external Directive 2007/74/EC Art. 2 and Art. 395(8) order review, and preserves uncertainty explicitly. -/
def evalArt395ThirdCountryImport (f : ThirdCountryImportFacts) : ThirdCountryImportResult :=
  let res : ThirdCountryImportResult :=
    if f.isDefinitiveImport = some false then
      ⟨.notExemptNotDefinitiveImport, .notApplicable, .notRequired, []⟩
    else if f.isNonCommercial = some false then
      ⟨.notExemptCommercialCharacter, .notApplicable, .notRequired, []⟩
    else if f.pathway = .otherImportCategory then
      ⟨.notExemptOutsidePathways, .notApplicable, .notRequired, []⟩
    else
      match f.originTerritory with
      | .ordinaryEuMemberStateTerritory | .deemedEuMemberStateRouteArt337_3 =>
          match f.pathway with
          | .smallNonCommercialConsignment =>
              -- Parcels remain strictly separate from Directive 2007/74/EC Art. 2 traveller transit.
              ⟨.notExemptIntraEuOrDeemedEuOrigin, .notApplicable, .notRequired, []⟩
          | .travellerPersonalLuggage =>
              match f.travellerTransitRoute with
              | some .noThirdCountryTransitOrOverflightOnly
              | some .transitWithEuTaxNoRefundProved =>
                  ⟨.notExemptIntraEuOrDeemedEuOrigin, .notApplicable, .notRequired, []⟩
              | some .thirdCountryTransitTaxNotProvedOrUnverified =>
                  if f.isDefinitiveImport = some true ∧ f.isNonCommercial = some true then
                    ⟨.requiresExternalDirectiveAndOrderCheck, .councilDirective2007_74_EC_Art2TransitReview, .required, []⟩
                  else
                    ⟨.needsEvidence, .unresolvedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
              | some .thirdTerritoryArt337TransitUnverified =>
                  if f.isDefinitiveImport = some true ∧ f.isNonCommercial = some true then
                    -- Directive 2007/74/EC Arts. 2-3 & OMFP 105/2016 Art. 3(6)-(7) distinguish transit through
                    -- a third country from starting in an Art. 337 territory; refer without declaring primary gates met.
                    ⟨.requiresExternalTerritorialAndOrderReview,
                     .councilDirective2007_74_EC_Art2To3TerritoryTransitReview,
                     .undeterminedNeedsEvidence, []⟩
                  else
                    ⟨.needsEvidence, .unresolvedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
              | none | some .unknown =>
                  ⟨.needsEvidence, .unresolvedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
          | .otherImportCategory =>
              ⟨.notExemptOutsidePathways, .notApplicable, .notRequired, []⟩
          | .unknown =>
              ⟨.needsEvidence, .unresolvedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
      | .thirdCountryOutsideEu =>
          if f.isDefinitiveImport = some true ∧ f.isNonCommercial = some true then
            match f.pathway with
            | .travellerPersonalLuggage =>
                ⟨.requiresExternalDirectiveAndOrderCheck, .councilDirective2007_74_EC, .required, []⟩
            | .smallNonCommercialConsignment =>
                ⟨.requiresExternalDirectiveAndOrderCheck, .councilDirective2006_79_EC, .required, []⟩
            | _ =>
                ⟨.needsEvidence, .unresolvedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
          else
            ⟨.needsEvidence, .unresolvedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
      | .thirdTerritoryArt337_1_or_2 =>
          if f.isDefinitiveImport = some true ∧ f.isNonCommercial = some true then
            match f.pathway with
            | .travellerPersonalLuggage =>
                ⟨.requiresExternalDirectiveAndOrderCheck, .councilDirective2007_74_EC_ThirdTerritory, .required, []⟩
            | .smallNonCommercialConsignment =>
                ⟨.requiresExternalDirectiveAndOrderCheck, .thirdTerritorySmallConsignmentExternalReview, .required, []⟩
            | _ =>
                ⟨.needsEvidence, .unresolvedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
          else
            ⟨.needsEvidence, .unresolvedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
      | .unknown =>
          ⟨.needsEvidence, .unresolvedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        if f.pathway == .travellerPersonalLuggage &&
           (f.originTerritory == .ordinaryEuMemberStateTerritory ||
            f.originTerritory == .deemedEuMemberStateRouteArt337_3) &&
           f.travellerTransitRoute.isNone then
          [.inputFact "f_traveller_transit_route" []]
        else
          missingIfNone (.inputFact "f_is_definitive_import" []) f.isDefinitiveImport ++
          missingIfNone (.inputFact "f_is_non_commercial" []) f.isNonCommercial
      else [] }

/-! ## Kernel-Verified Invariants & Statutory Theorems -/

/-- Non-excisable products are never exempt under Art. 395(1). -/
theorem non_excisable_never_exempt (c : ExemptionClaim) :
    evalArt395Exemption ⟨some false, c⟩ = ⟨.notExempt, .notExcisableProduct, .notApplicable, []⟩ := by
  rfl

/-- Romanian armed forces are excluded from Art. 395(1)(c) ("altul decât România"). -/
theorem romanian_forces_excluded_art395_1_c
    (exc : Option Bool) (isNato : Option Bool) (role : NatoBuyerRole) (endUse : ArmedForcesEndUse)
    (hexc : exc ≠ some false) :
    evalArt395Exemption ⟨exc, .natoArmedForces (some true) isNato role endUse⟩ =
      ⟨.notExempt, .romanianArmedForcesExcluded, .notApplicable, []⟩ := by
  cases exc with
  | none => rfl
  | some b => cases b with | false => exact absurd rfl hexc | true => rfl

/-- HG 1/2016 pt. 74(2): MApN subordinate structures WITHOUT legal personality cannot qualify under Art. 395(1)(c). -/
theorem mapn_subordinate_without_legal_personality_excluded
    (endUse : ArmedForcesEndUse) :
    evalArt395Exemption
      ⟨some true, .natoArmedForces (some false) (some true) .mapnSubordinatedEntityWithoutLegalPersonality endUse⟩ =
      ⟨.notExempt, .mapnSubordinateLacksLegalPersonality, .notApplicable, []⟩ := by
  rfl

/-- Romanian armed forces are excluded from Art. 395(1)(c^1) ("altul decât România"). -/
theorem romanian_forces_excluded_art395_1_c1
    (exc : Option Bool) (isEu : Option Bool) (inCsdp : Option Bool) (endUse : ArmedForcesEndUse)
    (hexc : exc ≠ some false) :
    evalArt395Exemption ⟨exc, .euCsdpArmedForces (some true) isEu inCsdp endUse⟩ =
      ⟨.notExempt, .romanianArmedForcesExcluded, .notApplicable, []⟩ := by
  cases exc with
  | none => rfl
  | some b => cases b with | false => exact absurd rfl hexc | true => rfl

/-- Every positive Art. 395(1) exemption requires confirmed excisable-product status. -/
theorem exempt_requires_excisable_product (f : ExemptionFacts)
    (h : (evalArt395Exemption f).decision = .exempt) :
    f.isExcisableProduct = some true := by
  cases he : f.isExcisableProduct with
  | none =>
      simp [evalArt395Exemption, he] at h
      cases hc : (checkExemptionClaim f.claim).decision <;> simp [hc] at h
  | some b =>
      cases b with
      | false => simp [evalArt395Exemption, he] at h
      | true => rfl

/-- HG 1/2016 pt. 74(10): EU Reg. 282/2011 Annex II requires BOTH a VAT-exempt transaction AND combined certificate use. -/
theorem annex_ii_requires_vat_exempt_transaction (usesVatCert : Option Bool) :
    selectCertificateModel (some false) (some false) usesVatCert = .euReg2022_1637Annex := by
  simp [selectCertificateModel]

/-- A compliant Art. 395(3) certificate always has zero missing and zero unverified mandatory items,
    and requires all five statutory elements plus prior host-authority certification. -/
theorem compliant_certificate_requires_all_five_items (f : CertificateFacts)
    (h : (evalArt395ExemptionCertificate f).status = .compliantArt395_3Content) :
    f.art395_1Exempt = some true ∧
    f.isCrossBorderIntraEu = some true ∧
    f.underExciseSuspension = some true ∧
    f.certificateAccompaniesMovement = some true ∧
    f.indicatesProductNature = some true ∧
    f.indicatesProductQuantity = some true ∧
    f.indicatesProductValue = some true ∧
    f.indicatesExemptConsigneeIdentity = some true ∧
    f.indicatesHostMemberStateCertifying = some true ∧
    f.certifiedByHostAuthorityBeforeDispatch = some true ∧
    (evalArt395ExemptionCertificate f).missingMandatoryItemCount = 0 ∧
    (evalArt395ExemptionCertificate f).unverifiedMandatoryItemCount = 0 := by
  unfold evalArt395ExemptionCertificate at h ⊢
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hnotFalse hnotNone
      have h1 : f.art395_1Exempt = some true := by
        cases h' : f.art395_1Exempt with
        | none => exact absurd (Or.inl h') hnotNone
        | some b => cases b with | false => exact absurd (Or.inl h') hnotFalse | true => rfl
      have h2 : f.isCrossBorderIntraEu = some true := by
        cases h' : f.isCrossBorderIntraEu with
        | none => exact absurd (Or.inr (Or.inl h')) hnotNone
        | some b => cases b with | false => exact absurd (Or.inr (Or.inl h')) hnotFalse | true => rfl
      have h3 : f.underExciseSuspension = some true := by
        cases h' : f.underExciseSuspension with
        | none => exact absurd (Or.inr (Or.inr h')) hnotNone
        | some b => cases b with | false => exact absurd (Or.inr (Or.inr h')) hnotFalse | true => rfl
      dsimp only at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · rename_i hacc hcm hcert hcomp
              rcases hcomp with ⟨hAccTrue, hUnvZero, hCertTrue⟩
              have hItems :
                  f.indicatesProductNature = some true ∧
                  f.indicatesProductQuantity = some true ∧
                  f.indicatesProductValue = some true ∧
                  f.indicatesExemptConsigneeIdentity = some true ∧
                  f.indicatesHostMemberStateCertifying = some true := by
                unfold countUnverifiedItems at hUnvZero
                split at hUnvZero <;> split at hUnvZero <;> split at hUnvZero <;>
                split at hUnvZero <;> split at hUnvZero <;>
                first | omega | (simp_all)
              simp [hcm, hAccTrue, hUnvZero, hCertTrue, h1, h2, h3, hItems]
            · simp at h

/-- Under HG 1/2016 pt. 75(1), (7)-(8), retail fuel station purchases are granted by refund with a
    45-day clock starting ONLY upon complete documentation and mandatory return of original documents. -/
theorem retail_fuel_refund_complete_doc_clock_and_return_originals
    (g : ProcedureGround) (loc usf vatExempt vatCert : Option Bool) :
    let r := evalArt395GrantingProcedure ⟨g, .retailFuelStation, loc, usf, vatExempt, vatCert⟩
    r.grantingMode = .refundToBeneficiary ∧
    r.certificateCopiesRequired = .zeroCopiesPumpRefund ∧
    r.refundSettlementDays = some 45 ∧
    r.refundClockTrigger = .fortyFiveDaysFromCompleteDocumentationSubmission ∧
    r.postResolutionOriginalDocDuty = .returnOriginalDocumentsToBeneficiaryPt75_8 := by
  simp [evalArt395GrantingProcedure]

/-- Under HG 1/2016 pt. 74(3)-(4), warehouse/consignor 2-copy Romanian customs rules depend on beneficiary location;
    for foreign or unknown hosts, copy count is explicitly host-determined or undetermined (never 2 or "Not applicable"). -/
theorem warehouse_other_host_ms_does_not_assert_ro_customs
    (g : ProcedureGround) (usf vatExempt vatCert : Option Bool) :
    let r := evalArt395GrantingProcedure ⟨g, .fiscalWarehouseOrRegisteredConsignor, some false, usf, vatExempt, vatCert⟩
    let rUnk := evalArt395GrantingProcedure ⟨g, .fiscalWarehouseOrRegisteredConsignor, none, usf, vatExempt, vatCert⟩
    r.endorsingAuthority = .hostMemberStateCompetentAuthority ∧
    r.certificateCopiesRequired = .determinedByHostMemberState ∧
    r.copyCustody = .otherHostMsRulesOneCopyAccompaniesIntraEuMovement ∧
    rUnk.certificateCopiesRequired = .undeterminedNeedsBeneficiaryLocation := by
  simp [evalArt395GrantingProcedure]

/-- Under HG 1/2016 pt. 77, electricity and natural gas supplies retain certificate copies and excise-free invoices,
    not physical transport documents. -/
theorem utility_supply_retains_certificate_and_excise_free_invoices_pt77
    (g : ProcedureGround) (loc usf vatExempt vatCert : Option Bool) :
    (evalArt395GrantingProcedure ⟨g, .electricityOrNaturalGasSupply, loc, usf, vatExempt, vatCert⟩).postResolutionOriginalDocDuty =
      .retainCertificateCopiesAndExciseFreeInvoicesPt77 := by
  rfl

/-- Under Art. 395(6), exclusively national movements (with NO foreign transit) for qualifying NATO forces
    apply Art. 402-407 regardless of direct NATO Treaty regime; domestic endpoints WITH foreign transit do not. -/
theorem nato_domestic_no_transit_applies_art402_407
    (role : NatoBuyerRole) (endUse : ArmedForcesEndUse)
    (natoTreaty : Option Bool) (agr : BilateralAgreementCoverage) (matchEnd : Option Bool)
    (hrole : isQualifyingNatoBuyerRole role = some true)
    (hend : isQualifyingArmedForcesEndUse endUse = some true) :
    evalArt395NatoMovementProcedures
      ⟨some true, some true, some false, some true, role, endUse,
       .exclusivelyOnRomanianTerritoryNoForeignTransit, natoTreaty, agr, matchEnd⟩ =
      ⟨.applicableByArt395_6DomesticException, .applicable, []⟩ := by
  cases role <;> cases endUse <;>
  simp_all [evalArt395NatoMovementProcedures, checkArt395NatoEligibility,
            isQualifyingNatoBuyerRole, isQualifyingArmedForcesEndUse]

/-- Counterexample regression: Romanian endpoints WITH foreign transit do NOT establish an exclusively national Art. 395(6) movement,
    and render explicitly undetermined (not "Not applicable"). -/
theorem nato_domestic_endpoints_with_foreign_transit_not_exclusively_national
    (role : NatoBuyerRole) (endUse : ArmedForcesEndUse)
    (natoTreaty : Option Bool) (agr : BilateralAgreementCoverage) (matchEnd : Option Bool)
    (hrole : isQualifyingNatoBuyerRole role = some true)
    (hend : isQualifyingArmedForcesEndUse endUse = some true) :
    evalArt395NatoMovementProcedures
      ⟨some true, some true, some false, some true, role, endUse,
       .romanianEndpointsWithForeignTransit, natoTreaty, agr, matchEnd⟩ =
      ⟨.domesticEndpointsWithTransitNeedsOrdinaryReview, .undeterminedNeedsEvidenceOrReview, []⟩ := by
  cases role <;> cases endUse <;>
  simp_all [evalArt395NatoMovementProcedures, checkArt395NatoEligibility,
            isQualifyingNatoBuyerRole, isQualifyingArmedForcesEndUse]

/-- Counterexample regression: DE->RO with an unrelated French agreement (partner match = false) under direct NATO Treaty
    triggers Art. 395(5) exclusion; with a matching German agreement (partner match = true), Art. 395(6) applies Art. 402-407. -/
theorem nato_endpoint_agreement_matching
    (role : NatoBuyerRole) (endUse : ArmedForcesEndUse)
    (hrole : isQualifyingNatoBuyerRole role = some true)
    (hend : isQualifyingArmedForcesEndUse endUse = some true) :
    evalArt395NatoMovementProcedures
      ⟨some true, some true, some false, some true, role, endUse,
       .betweenRomaniaAndOtherEuMsEndpoints, some true, .coveredByAgreement, some false⟩ =
      ⟨.excludedByArt395_5NatoTreaty, .excluded, []⟩ ∧
    evalArt395NatoMovementProcedures
      ⟨some true, some true, some false, some true, role, endUse,
       .betweenRomaniaAndOtherEuMsEndpoints, some true, .coveredByAgreement, some true⟩ =
      ⟨.applicableByArt395_6BilateralAgreement, .applicable, []⟩ := by
  cases role <;> cases endUse <;>
  simp_all [evalArt395NatoMovementProcedures, checkArt395NatoEligibility,
            isQualifyingNatoBuyerRole, isQualifyingArmedForcesEndUse]

/-- Counterexample regression: Heligoland (Art. 337(2)(a) third territory) traveller personal luggage
    routes to external Directive 2007/74/EC + Art. 395(8) ministerial order review rather than denial. -/
theorem heligoland_third_territory_traveller_routes_to_external_review :
    evalArt395ThirdCountryImport
      ⟨some true, .thirdTerritoryArt337_1_or_2, some true, .travellerPersonalLuggage, none⟩ =
      ⟨.requiresExternalDirectiveAndOrderCheck, .councilDirective2007_74_EC_ThirdTerritory, .required, []⟩ := by
  rfl

/-- Counterexample regression (Directive 2007/74/EC Art. 2 & OMFP 105/2016 Art. 3(6)-(7)):
    French goods in personal baggage transiting Serbia by road into Romania where normal MS taxation
    without refund is not established are referred for external review rather than denied, whereas
    overflight without landing is denied. -/
theorem eu_goods_via_third_country_transit_referred_not_denied :
    evalArt395ThirdCountryImport
      ⟨some true, .ordinaryEuMemberStateTerritory, some true, .travellerPersonalLuggage,
       some .thirdCountryTransitTaxNotProvedOrUnverified⟩ =
      ⟨.requiresExternalDirectiveAndOrderCheck, .councilDirective2007_74_EC_Art2TransitReview, .required, []⟩ ∧
    evalArt395ThirdCountryImport
      ⟨some true, .ordinaryEuMemberStateTerritory, some true, .travellerPersonalLuggage,
       some .thirdTerritoryArt337TransitUnverified⟩ =
      ⟨.requiresExternalTerritorialAndOrderReview,
       .councilDirective2007_74_EC_Art2To3TerritoryTransitReview,
       .undeterminedNeedsEvidence, []⟩ ∧
    evalArt395ThirdCountryImport
      ⟨some true, .ordinaryEuMemberStateTerritory, some true, .travellerPersonalLuggage,
       some .noThirdCountryTransitOrOverflightOnly⟩ =
      ⟨.notExemptIntraEuOrDeemedEuOrigin, .notApplicable, .notRequired, []⟩ := by
  decide +kernel

/-- Uncertainty preservation: when Art. 395(7) origin is unknown, neither directive inapplicability nor
    "Not applicable" is asserted — explicit undetermined status is returned. -/
theorem unknown_origin_preserves_uncertainty :
    evalArt395ThirdCountryImport ⟨some true, .unknown, some true, .travellerPersonalLuggage, none⟩ =
      ⟨.needsEvidence, .unresolvedNeedsEvidence, .undeterminedNeedsEvidence, []⟩ := by
  rfl

/-- Art. 395(7)-(8) honesty invariant: ministerialOrderArt395_8Required = .required iff
    primary gates pass and external Directive/Order limits remain required. -/
theorem third_country_import_external_order_iff (f : ThirdCountryImportFacts) :
    (evalArt395ThirdCountryImport f).ministerialOrderArt395_8Required = .required ↔
      (evalArt395ThirdCountryImport f).status = .requiresExternalDirectiveAndOrderCheck := by
  rcases f with ⟨d, o, nc, p, tr⟩
  unfold evalArt395ThirdCountryImport
  cases d with
  | none =>
      cases nc with
      | none =>
          cases o <;> cases p <;> cases tr <;> simp
          all_goals (rename_i t; cases t <;> simp)
      | some bnc =>
          cases bnc <;> cases o <;> cases p <;> cases tr <;> simp
          all_goals (rename_i t; cases t <;> simp)
  | some bd =>
      cases bd with
      | false => simp
      | true =>
          cases nc with
          | none =>
              cases o <;> cases p <;> cases tr <;> simp
              all_goals (rename_i t; cases t <;> simp)
          | some bnc =>
              cases bnc with
              | false => simp
              | true =>
                  cases o <;> cases p <;> cases tr <;> simp
                  all_goals (rename_i t; cases t <;> simp)

/-- Kernel-verified concrete examples including all astra-3 adversarial counterexamples. -/
theorem art395_examples :
    -- 1. Art. 395(1)(a) diplomatic use -> exempt
    evalArt395Exemption ⟨some true, .diplomaticOrConsular⟩ =
      ⟨.exempt, .diplomaticOrConsularUse, .ministryOfForeignAffairs, []⟩ ∧
    -- 2. HG 1/2016 pt. 74(2) MApN subordinate WITHOUT legal personality -> excluded
    evalArt395Exemption
      ⟨some true, .natoArmedForces (some false) (some true) .mapnSubordinatedEntityWithoutLegalPersonality .messOrCanteenSupply⟩ =
      ⟨.notExempt, .mapnSubordinateLacksLegalPersonality, .notApplicable, []⟩ ∧
    -- 3. HG 1/2016 pt. 74(2) MApN subordinate WITH legal personality for allied NATO -> exempt
    evalArt395Exemption
      ⟨some true, .natoArmedForces (some false) (some true) .mapnOrSubordinatedEntityWithLegalPersonalityForNato .messOrCanteenSupply⟩ =
      ⟨.exempt, .natoForcesQualifyingUse, .ministryOfNationalDefence, []⟩ ∧
    -- 4. HG 1/2016 pt. 74(10) non-VAT-exempt operation cannot select Annex II -> EU Reg. 2022/1637
    evalArt395ExemptionCertificate
      ⟨some true, some true, some true, some false, some false, some true, some true,
       some true, some true, some true, some true, some true, some true⟩ =
      ⟨.compliantArt395_3Content, .euReg2022_1637Annex, 0, 0, []⟩ ∧
    -- 5. HG 1/2016 pt. 75(7)-(8) retail fuel station -> 45 days from complete docs + return originals
    (evalArt395GrantingProcedure ⟨.diplomaticOrConsular, .retailFuelStation, some true, some false, some true, some true⟩).postResolutionOriginalDocDuty =
      .returnOriginalDocumentsToBeneficiaryPt75_8 ∧
    -- 6. HG 1/2016 pt. 77 utility supply -> certificate copies and excise-free invoices (not transport docs)
    (evalArt395GrantingProcedure ⟨.diplomaticOrConsular, .electricityOrNaturalGasSupply, some true, some false, some true, some true⟩).postResolutionOriginalDocDuty =
      .retainCertificateCopiesAndExciseFreeInvoicesPt77 ∧
    -- 7. Art. 395(5)-(6) direct treaty = false with unknown agreement -> needsEvidence + undetermined
    evalArt395NatoMovementProcedures
      ⟨some true, some true, some false, some true, .armedForcesItself, .messOrCanteenSupply,
       .betweenRomaniaAndOtherEuMsEndpoints, some false, .unknown, none⟩ =
      ⟨.needsEvidence, .undeterminedNeedsEvidenceOrReview, []⟩ ∧
    -- 8. Art. 395(5)-(6) disputed agreement coverage -> referred + undetermined (not "Not applicable")
    evalArt395NatoMovementProcedures
      ⟨some true, some true, some false, some true, .armedForcesItself, .messOrCanteenSupply,
       .betweenRomaniaAndOtherEuMsEndpoints, some true, .disputedCoverage, some true⟩ =
      ⟨.disputedAgreementCoverageNeedsReview, .undeterminedNeedsEvidenceOrReview, []⟩ ∧
    -- 9. Art. 395(5)-(6) DE->RO (incl. via Switzerland) with no agreement & no direct treaty -> ordinary-scope review
    evalArt395NatoMovementProcedures
      ⟨some true, some true, some false, some true, .armedForcesItself, .messOrCanteenSupply,
       .betweenRomaniaAndOtherEuMsEndpoints, some false, .noAgreementCoversMovement, none⟩ =
      ⟨.noArt395_5ExclusionCheckOrdinaryScope, .undeterminedNeedsEvidenceOrReview, []⟩ ∧
    -- 10. Art. 395(7) Heligoland (Art. 337(2)(a) third territory) traveller -> external review
    evalArt395ThirdCountryImport ⟨some true, .thirdTerritoryArt337_1_or_2, some true, .travellerPersonalLuggage, none⟩ =
      ⟨.requiresExternalDirectiveAndOrderCheck, .councilDirective2007_74_EC_ThirdTerritory, .required, []⟩ ∧
    -- 11. Art. 395(7) French goods via Serbia by road (Directive 2007/74 Art. 2 / OMFP 105 Art. 3(6)-(7)) -> referred
    evalArt395ThirdCountryImport
      ⟨some true, .ordinaryEuMemberStateTerritory, some true, .travellerPersonalLuggage,
       some .thirdCountryTransitTaxNotProvedOrUnverified⟩ =
      ⟨.requiresExternalDirectiveAndOrderCheck, .councilDirective2007_74_EC_Art2TransitReview, .required, []⟩ ∧
    -- 12. Art. 395(7) Mere transit through Art. 337 territory -> external territorial review without declaring primary gates met
    evalArt395ThirdCountryImport
      ⟨some true, .ordinaryEuMemberStateTerritory, some true, .travellerPersonalLuggage,
       some .thirdTerritoryArt337TransitUnverified⟩ =
      ⟨.requiresExternalTerritorialAndOrderReview,
       .councilDirective2007_74_EC_Art2To3TerritoryTransitReview,
       .undeterminedNeedsEvidence, []⟩ ∧
    -- 13. Art. 395(7) Private parcel dispatched from Serbia (Directive 2006/79/EC) -> external review
    evalArt395ThirdCountryImport
      ⟨some true, .thirdCountryOutsideEu, some true, .smallNonCommercialConsignment, none⟩ =
      ⟨.requiresExternalDirectiveAndOrderCheck, .councilDirective2006_79_EC, .required, []⟩ ∧
    -- 14. Art. 395(7) Monaco direct (Art. 337(3) deemed EU route, no third-country transit) -> rejected as intra-EU
    evalArt395ThirdCountryImport
      ⟨some true, .deemedEuMemberStateRouteArt337_3, some true, .travellerPersonalLuggage,
       some .noThirdCountryTransitOrOverflightOnly⟩ =
      ⟨.notExemptIntraEuOrDeemedEuOrigin, .notApplicable, .notRequired, []⟩ := by
  decide +kernel

theorem art395_missing_facts_checks :
    (evalArt395GrantingProcedure
      ⟨.diplomaticOrConsular, .fiscalWarehouseOrRegisteredConsignor, none, some true, none, none⟩).missingFacts =
      [.inputFact "f_beneficiary_located_in_romania" []] ∧
    (evalArt395ExemptionCertificate
      ⟨some true, some true, some true, none, some true, some true, some true,
       some true, some true, some true, some true, some true, some true⟩).missingFacts =
      [.inputFact "f_is_us_armed_forces_in_romania" []] ∧
    (evalArt395NatoMovementProcedures
      ⟨some true, some true, some false, some true, .armedForcesItself, .messOrCanteenSupply,
       .betweenRomaniaAndOtherEuMsEndpoints, none, .coveredByAgreement, none⟩).missingFacts =
      [.inputFact "f_agreement_partner_matches_other_endpoint_ms" []] ∧
    (evalArt395ThirdCountryImport
      ⟨some true, .ordinaryEuMemberStateTerritory, some true, .travellerPersonalLuggage, none⟩).missingFacts =
      [.inputFact "f_traveller_transit_route" []] := by
  decide +kernel

end RoFiscal.Articles.Art395
