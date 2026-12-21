-- ABOUTME: Verified formalization of Fiscal Code Article 319 (Title VII VAT invoicing: governing law, RO e-Factura, issuance obligations/deadlines, simplified/delegated billing, invoice elements/FX and storage).
-- ABOUTME: Covers Art. 319(1)-(37), Art. 330(1)-(2^1) and HG 1/2016 Title VII pct. 92-99 with CPF Art. 75 working-day deadlines guarded by roHolidaysFullSpan, keeping Art. 319(25) and (36) interpretive boundaries explicit.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art319

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict roHolidaysFullSpan)

/-! ## 1. Statutory Constants & Helpers (Pinned 10 Dec 2026 Snapshot) -/

/-- Inclusive EUR 100 ceiling for simplified invoices (`Art. 319(12)(a)`). -/
private def simplifiedCapEurArt319_12 : Rat := 100

/-- Strict upper bound EUR 400 for ministerial-order simplified invoices (`Art. 319(13)(a)`). -/
private def simplifiedOrderUpperEurArt319_13 : Rat := 400

/-- Maximum installed electrical power (27 kW per consumption place) for individual prosumer invoice exemption (`Art. 319(10)(d)`). -/
private def prosumerPowerCapKwArt319_10_d : Rat := 27

/-- Year and month obtained by advancing `(year, month)` by 1 calendar month (`1 ≤ month ≤ 12`). -/
private def nextMonthYM (year month : Nat) : Nat × Nat :=
  if month == 12 then (year + 1, 1) else (year, month + 1)

/-- Statutory 15th of the following calendar month (`Art. 319(3), (8), (9), (15), (16)`) and its `CPF Art. 75` effective working day. -/
private def nextMonth15thDeadlines (year month : Nat) : Verdict (Day × Day) :=
  if month < 1 || 12 < month then
    .blocked (.conflict 31916 31916)
  else
    let (ny, nm) := nextMonthYM year month
    let stat := ymd (ny : Int) nm 15
    Core.Verdict.bind (evalNextWorkingDayVerdict stat) fun eff => .value (stat, eff)

/-! ## 2. Rule 1 — Governing Invoicing Law, RO e-Factura & Document Recognition (`Art. 319(1), (1^1), (2), (4), (5), (24), (26)-(29)`, `HG pct. 98`) -/

/-- Territorial place of supply under `Art. 275` / `Art. 278` for `Art. 319(5)` conflict-of-laws selection. -/
inductive Art319PlaceOfSupply where
  | inRomania
  | otherEuMemberState
  | outsideEu
deriving DecidableEq, Repr

/-- Governing national invoicing law selected by `Art. 319(5)(a)-(d)`. -/
inductive Art319GoverningLaw where
  | romanianLawArt319
  | memberStateOfSupply
  | memberStateOfSupplierEstablishment
  | memberStateOfSpecialSchemeRegistration
  | outsideEuNotGovernedByArt319
deriving DecidableEq, Repr

/-- Technology or control method used to guarantee invoice authenticity and integrity (`Art. 319(25)-(27)`, `HG pct. 98(9)`). -/
inductive Art319AuthIntegrityMethod where
  | managementControlsAuditTrailArt319_25
  | qualifiedAdvancedESignatureArt319_26_a
  | qualifyingEdiAgreementArt319_26_b
  | otherAdequateSafeguardOutsideArt319_27Hg98_9
  | noAuthenticityOrIntegritySafeguard
deriving DecidableEq, Repr

/-- Scenario selector for Rule 1: either `Art. 319(5)` governing invoicing law OR document/electronic recognition (`Art. 319(1), (1^1), (2), (4), (24), (26)-(29)`). -/
inductive Art319RecognitionScenario where
  | governingInvoicingLawArt319_5
      (usesSpecialSchemeArt314_315_315_2 : Bool)
      (placeOfSupply : Art319PlaceOfSupply)
      (supplierEstablishedInRo : Option Bool)
      (supplierEstablishedInSupplyMs : Option Bool)
      (supplierEstablishedInEu : Option Bool)
      (customerLiableForVat : Option Bool)
      (selfBilledByCustomerArt319_18 : Bool)
  | documentAndElectronicStatusArt319_1_to_4_24_to_29
      (isAmendingDocument : Bool)
      (refersSpecificallyUnambiguouslyToOriginal : Option Bool)
      (containsRequiredArt319Info : Option Bool)
      (issuedElectronically : Bool)
      (receivedElectronically : Bool)
      (placeOfSupplyInRomania : Bool)
      (supplierEstablishedInRo : Option Bool)
      (supplierEstablishedInEu : Option Bool := none)
      (buyerEstablishedInRo : Option Bool)
      (bothPartiesTaxable : Option Bool)
      (withinOug120_2021MandatoryTransmissionScope : Option Bool := none)
      (compliesWithOug120_2021RoEFactura : Option Bool)
      (recipientAcceptedElectronicExplicitOrTacit : Option Bool)
      (supplierCountryHasMutualAssistance : Option Bool)
      (authIntegrityMethod : Option Art319AuthIntegrityMethod)
      (legibilityEnsuredFromIssueToEndOfStorageHg98_6 : Option Bool := none)
      (sentInElectronicBatchSameRecipient : Bool := false)
      (batchCommonInfoAccessiblePerInvoice : Option Bool := none)
deriving DecidableEq, Repr

/-- Result of `evalArt319GoverningLawAndRecognition`. -/
structure Art319RecognitionResult where
  governingLaw : Option Art319GoverningLaw
  storageRulesArt319_31_35Unaffected : Bool
  art319_22CrossBorderOmissionEligible : Bool
  qualifiesAsInvoiceLegalRegime : Option Bool
  treatedAsInvoiceUnderArt319_2 : Bool
  qualifiesAsElectronicInvoiceArt319_4 : Option Bool
  roEFacturaRecognitionGateAppliesArt319_1_1 : Option Bool
  electronicAcceptanceRequirementMetArt319_24 : Option Bool
  nonMutualAssistanceTechMandatoryArt319_27 : Bool
  authIntegrityMethodSatisfiesArt319_26_27 : Option Bool
  legibilityRequirementMetHg98_6 : Option Bool
  batchSingleMentionValidArt319_28 : Option Bool
  signatureAndStampMandatoryArt319_29 : Bool
deriving DecidableEq, Repr

private def mkGovLawResult (law : Art319GoverningLaw) (omission22 : Bool) : Art319RecognitionResult := {
  governingLaw := some law
  storageRulesArt319_31_35Unaffected := true
  art319_22CrossBorderOmissionEligible := omission22
  qualifiesAsInvoiceLegalRegime := none
  treatedAsInvoiceUnderArt319_2 := false
  qualifiesAsElectronicInvoiceArt319_4 := none
  roEFacturaRecognitionGateAppliesArt319_1_1 := none
  electronicAcceptanceRequirementMetArt319_24 := none
  nonMutualAssistanceTechMandatoryArt319_27 := false
  authIntegrityMethodSatisfiesArt319_26_27 := none
  legibilityRequirementMetHg98_6 := none
  batchSingleMentionValidArt319_28 := none
  signatureAndStampMandatoryArt319_29 := false
}

/-- Evaluates `Art. 319(5)` governing invoicing law AND `Art. 319(1), (1^1), (2), (4), (24), (26)-(29)` + `HG pct. 98`:
    - `319(5)`: Prioritizes `(5)(d)` special schemes (`314`/`315`/`315^2`), then `(5)(c)` extra-EU supplies by RO-established suppliers,
      then `(5)(b)` reverse-charge overrides — checking the `(5)(b)` final sentence & `Directive 2006/112/EC Art. 219a(2)(a)(i)`
      customer self-billing carve-back FIRST for both inbound (`inRomania`) and outbound (`otherEuMemberState`) supplies so self-billing
      always restores place-of-supply law without asking irrelevant establishment questions.
    - `319(1)-(4), (24), (26)-(29)`: Classifies amending documents (`(2)`), electronic invoices (`(4)` + `HG pct. 98(1)-(2)`),
      separates the `Art. 319(1^1)` recognition gate from `OUG 120/2021 Arts. 4, 10, 10^4-10^10` transmission scope (excluding foreign places
      of supply immediately), asks for the `OUG 120/2021` exception under `(24)` before failing non-accepted electronic invoices,
      scopes `(27)` exclusively to non-EU third-country suppliers (never asking Romanian or EU suppliers about mutual-assistance treaties),
      supports other adequate safeguards under `HG pct. 98(9)`, treats unspecified methods as missing evidence, and enforces independent
      human legibility under `HG pct. 98(6)` alongside unconditional non-requirement of signature/stamp (`(29)`). -/
def evalArt319GoverningLawAndRecognition (scenario : Art319RecognitionScenario) :
    Verdict Art319RecognitionResult :=
  match scenario with
  | .governingInvoicingLawArt319_5 specialScheme pos supRoOpt supSupplyMsOpt supEuOpt custLiableOpt selfBilled =>
      if specialScheme then
        .value (mkGovLawResult .memberStateOfSpecialSchemeRegistration false)
      else
        match pos with
        | .outsideEu =>
            match supRoOpt with
            | none => .blocked (.missing [.inputFact "scenario_governing_invoicing_law_art319_5_supplier_established_in_ro" []])
            | some true => .value (mkGovLawResult .romanianLawArt319 false)
            | some false => .value (mkGovLawResult .outsideEuNotGovernedByArt319 false)
        | .otherEuMemberState =>
            -- Art. 319(5)(b) final sentence + Dir. 2006/112/EC Art. 219a(2)(a)(i):
            -- customer self-billing restores place-of-supply law (no Romanian supplier omission under (22)).
            if selfBilled then
              .value (mkGovLawResult .memberStateOfSupply false)
            else
              match supRoOpt with
              | none => .blocked (.missing [.inputFact "scenario_governing_invoicing_law_art319_5_supplier_established_in_ro" []])
              | some false => .value (mkGovLawResult .memberStateOfSupply false)
              | some true =>
                  match supSupplyMsOpt, custLiableOpt with
                  | some true, _ | _, some false => .value (mkGovLawResult .memberStateOfSupply false)
                  | none, _ | _, none =>
                      let miss : List FactKey :=
                        (if supSupplyMsOpt.isNone then [.inputFact "scenario_governing_invoicing_law_art319_5_supplier_established_in_supply_ms" []] else []) ++
                        (if custLiableOpt.isNone then [.inputFact "scenario_governing_invoicing_law_art319_5_customer_liable_for_vat" []] else [])
                      .blocked (.missing miss)
                  | some false, some true => .value (mkGovLawResult .romanianLawArt319 true)
        | .inRomania =>
            -- Art. 319(5)(a) & (5)(b) final sentence: customer self-billing in Romania always settles Romanian law.
            if selfBilled then
              .value (mkGovLawResult .romanianLawArt319 false)
            else
              match supRoOpt with
              | none => .blocked (.missing [.inputFact "scenario_governing_invoicing_law_art319_5_supplier_established_in_ro" []])
              | some true => .value (mkGovLawResult .romanianLawArt319 false)
              | some false =>
                  match supEuOpt, custLiableOpt with
                  | some false, _ | _, some false => .value (mkGovLawResult .romanianLawArt319 false)
                  | none, _ | _, none =>
                      let miss : List FactKey :=
                        (if supEuOpt.isNone then [.inputFact "scenario_governing_invoicing_law_art319_5_supplier_established_in_eu" []] else []) ++
                        (if custLiableOpt.isNone then [.inputFact "scenario_governing_invoicing_law_art319_5_customer_liable_for_vat" []] else [])
                      .blocked (.missing miss)
                  | some true, some true => .value (mkGovLawResult .memberStateOfSupplierEstablishment true)
  | .documentAndElectronicStatusArt319_1_to_4_24_to_29
      isAmend refOrigOpt hasInfoOpt issuedElec recvElec posRo supRoOpt supEuOpt buyRoOpt bothTaxOpt
      withinOug120Opt comp120Opt acceptOpt mutAssistOpt authMethodOpt legibOpt inBatch batchAccessOpt =>
      let amendOkV : Verdict Bool :=
        if !isAmend then .value true
        else
          match refOrigOpt with
          | none => .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_refers_specifically_unambiguously_to_original" []])
          | some b => .value b
      Core.Verdict.bind amendOkV fun amendOk =>
        match hasInfoOpt with
        | none => .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_contains_required_art319_info" []])
        | some hasInfo =>
            -- Art. 319(1^1), (4), HG pct. 98(1)-(2) & OUG 120/2021 Arts. 2(1)(a), 4(6):
            -- An original RO e-Factura XML compliant with OUG 120/2021 MUST be issued AND received electronically.
            if comp120Opt == some true && (!issuedElec || !recvElec) then
              .blocked (.conflict 319013 319013)
            else
              -- Art. 319(4) & HG pct. 98(1)-(2): electronic invoice requires required info + issued AND received electronically
              let isElecInv := hasInfo && issuedElec && recvElec
              -- Separate Art. 319(1^1) domestic B2B party gate from OUG 120/2021 Arts. 4, 10, 10^4-10^10 scope:
              -- foreign place of supply OR known out-of-scope of OUG 120/2021 settles the gate immediately without asking party status.
              let oug120GateV : Verdict (Bool × Bool × Option Bool) :=
                if !posRo then
                  .value (false, true, comp120Opt)
                else if withinOug120Opt == some false then
                  .value (false, true, comp120Opt)
                else
                  match supRoOpt, buyRoOpt, bothTaxOpt with
                  | some false, _, _ | _, some false, _ | _, _, some false =>
                      .value (false, true, comp120Opt)
                  | some true, some true, some true =>
                      match withinOug120Opt with
                      | none => .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_within_oug120_2021_mandatory_transmission_scope" []])
                      | some false => .value (false, true, comp120Opt)
                      | some true =>
                          if !issuedElec || !recvElec then
                            -- Paper-only or non-electronic document cannot satisfy mandatory OUG 120/2021 XML transmission.
                            .value (true, false, some false)
                          else
                            match comp120Opt with
                            | none => .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_complies_with_oug120_2021_ro_e_factura" []])
                            | some c => .value (true, c, some c)
                  | _, _, _ =>
                      let miss : List FactKey :=
                        (if supRoOpt.isNone then [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_supplier_established_in_ro" []] else []) ++
                        (if buyRoOpt.isNone then [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_buyer_established_in_ro" []] else []) ++
                        (if bothTaxOpt.isNone then [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_both_parties_taxable" []] else [])
                      .blocked (.missing miss)
            Core.Verdict.bind oug120GateV fun (gateApplies, domB2BOk, isOug120Opt) =>
              let acceptOkV : Verdict Bool :=
                if !isElecInv then .value true
                else if isOug120Opt == some true then .value true  -- Art. 319(24) exception for OUG 120/2021
                else
                  match acceptOpt with
                  | some true => .value true
                  | some false =>
                      match isOug120Opt with
                      | some false => .value false
                      | some true => .value true
                      | none => .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_complies_with_oug120_2021_ro_e_factura" []])
                  | none => .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_recipient_accepted_electronic_explicit_or_tacit" []])
              Core.Verdict.bind acceptOkV fun acceptOk =>
                let techMand27V : Verdict Bool :=
                  if !isElecInv || !posRo then .value false
                  else if supRoOpt == some true || supEuOpt == some true then
                    if mutAssistOpt == some false then .blocked (.conflict 31927 31927)
                    else .value false  -- Romanian or EU supplier is inside EU Dir. 2010/24 & Reg. 904/2010
                  else
                    match mutAssistOpt with
                    | some true => .value false
                    | some false => .value true
                    | none =>
                        let miss : List FactKey :=
                          (if supEuOpt.isNone then [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_supplier_established_in_eu" []] else []) ++
                          [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_supplier_country_has_mutual_assistance" []]
                        .blocked (.missing miss)
                Core.Verdict.bind techMand27V fun techMand27 =>
                  let authOkV : Verdict Bool :=
                    match authMethodOpt with
                    | none => .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_auth_integrity_method" []])
                    | some method =>
                        if techMand27 then
                          -- Art. 319(27): non-mutual-assistance third-country electronic invoice for RO supply
                          -- requires EXCLUSIVELY Art. 319(26)(a) qualified e-signature or (26)(b) EDI.
                          .value (method == .qualifiedAdvancedESignatureArt319_26_a ||
                                  method == .qualifyingEdiAgreementArt319_26_b)
                        else
                          -- HG pct. 98(9): outside Art. 319(27), management controls, e-signature, EDI, or other adequate safeguards satisfy.
                          .value (method != .noAuthenticityOrIntegritySafeguard)
                  Core.Verdict.bind authOkV fun authOk =>
                    let legibOkV : Verdict Bool :=
                      -- HG pct. 98(6): independent human legibility required from issue to end of storage
                      -- (not satisfied by e-signature or EDI alone).
                      match legibOpt with
                      | none => .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_legibility_ensured_from_issue_to_end_of_storage_hg98_6" []])
                      | some b => .value b
                    Core.Verdict.bind legibOkV fun legibOk =>
                      let batchV : Verdict (Option Bool) :=
                        if !inBatch then .value none
                        else if !isElecInv then .value (some false)
                        else
                          match batchAccessOpt with
                          | none => .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_batch_common_info_accessible_per_invoice" []])
                          | some b => .value (some b)
                      Core.Verdict.bind batchV fun batchOkOpt =>
                        let batchOk := batchOkOpt.getD true
                        let recognized := amendOk && hasInfo && domB2BOk && acceptOk && authOk && legibOk && batchOk
                        .value {
                          governingLaw := none
                          storageRulesArt319_31_35Unaffected := true
                          art319_22CrossBorderOmissionEligible := false
                          qualifiesAsInvoiceLegalRegime := some recognized
                          treatedAsInvoiceUnderArt319_2 := isAmend && amendOk
                          qualifiesAsElectronicInvoiceArt319_4 := some isElecInv
                          roEFacturaRecognitionGateAppliesArt319_1_1 := some gateApplies
                          electronicAcceptanceRequirementMetArt319_24 := if isElecInv then some acceptOk else none
                          nonMutualAssistanceTechMandatoryArt319_27 := techMand27
                          authIntegrityMethodSatisfiesArt319_26_27 := some authOk
                          legibilityRequirementMetHg98_6 := some legibOk
                          batchSingleMentionValidArt319_28 := batchOkOpt
                          signatureAndStampMandatoryArt319_29 := false
                        }

/-! ## 3. Rule 2 — Invoicing Obligation, Exemptions, Voluntary Option & 15th-Day Deadlines (`Art. 319(3), (6)-(11), (15)-(16)`, `Art. 330(2)-(2^1)`, `HG pct. 92-95`) -/

/-- Transaction category under `Art. 319(6)(a)-(d)` and `HG pct. 95(1)`. -/
inductive Art319SupplyCategory where
  | ordinarySupplyArt319_6_a
  | distanceSaleTaxableInRoArt319_6_b (usesArt315OssScheme : Option Bool)
  | intraCommunitySupplyArt319_6_c
  | advanceForOrdinaryOrDistanceSaleArt319_6_d (linkedToArt315OssDistanceSale : Bool := false)
  | advanceForIntraCommunitySupplyHg95_1
deriving DecidableEq, Repr

/-- Potential `Art. 319(10)(a)-(d)` invoicing exemption ground (overridden by beneficiary request). -/
inductive Art319_10ExemptionKind where
  | none
  | retailFiscalReceiptOrCardVendingArt319_10_a
  | b2cApprovedDocumentNoBuyerNameArt319_10_b (buyerIsNonTaxableIndividual : Option Bool)
  | b2cAnonymousNatureArt319_10_c (buyerIsNonTaxableIndividual : Option Bool)
  | prosumerElectricityIndividualArt319_10_d
      (isOug44Entity : Bool)
      (installedPowerKw : Rat)
      (soldToContractedElectricitySupplierArt319_10_d : Option Bool := none)
deriving DecidableEq, Repr

/-- Scenario selector for `Art. 319(3), (6)-(11), (15)-(16)`. -/
inductive Art319IssuanceScenario where
  | supplyOrAdvanceArt319_6_7_10_11
      (category : Art319SupplyCategory)
      (exemptArt292_1_or_2WithoutDeduction : Option Bool)
      (exemptionArt319_10 : Art319_10ExemptionKind)
      (beneficiaryRequestsInvoice : Option Bool)
      (taxpayerOptsToIssueArt319_11 : Bool)
      (operationWithinVatScopeHg94_1 : Option Bool)
      (eventOrAdvanceYear eventOrAdvanceMonth : Nat)
      (invoiceAlreadyIssued : Bool := false)
      (optedToIssueQualifyingSimplifiedInvoicesArt319_12_aHg93 : Option Bool := none)
      (isQualifyingExpenseRechargeHg95_5 : Bool := false)
  | adjustmentSelfInvoiceArt319_3
      (art287Event_a_b_c_or_eOccurred : Option Bool)
      (isIndirectPriceDiscountArt330_2_1 : Bool := false)
      (supplierIssuedCorrectionInvoiceArt330_2 : Option Bool)
      (supplierCorrectionIssuedDay : Option Day := none)
      (eventOrDiscountBenefitYear eventOrDiscountBenefitMonth : Nat)
      (eventOrDiscountBenefitDay : Option Day := none)
      (priorSelfInvoiceIssuedAndSameAdjustmentReceivedHg92_1 : Option Bool := none)
  | selfSupplySelfInvoiceArt319_8
      (registeredArt316 : Option Bool)
      (isTaxableSelfSupplyHg92_3 : Option Bool)
      (eventYear eventMonth : Nat)
  | transferOrAssimilatedIcaSelfInvoiceArt319_9
      (isTransferToOtherMsArt270_10 : Bool)
      (isAssimilatedIcaInRoArt273_2_a : Bool)
      (registeredOrObligatedToRegisterArt316Hg92_6_7 : Option Bool)
      (hasQualifyingForeignTransferDocumentHg92_7 : Option Bool := none)
      (eventYear eventMonth : Nat)
deriving DecidableEq, Repr

/-- Legal basis for issuance duty / exemption / voluntary option under `Art. 319`. -/
inductive Art319IssuanceBasis where
  | mandatoryInvoiceArt319_6
  | mandatoryInvoiceExpenseRechargeNoArt319_16DeadlineHg95_5
  | mandatorySelfInvoiceAdjustmentArt319_3
  | mandatorySelfInvoiceAdjustmentArt319_3LateSupplierCorrectionHg92_1
  | mandatorySelfInvoiceSelfSupplyArt319_8
  | mandatorySelfInvoiceTransferOrAssimilatedIcaArt319_9
  | exemptNoObligationArt319_7ExemptWithoutDeduction
  | exemptNoObligationArt319_6_bArt315Oss
  | exemptNoObligationHg95_1AdvanceForIcs
  | exemptNoObligationArt319_10UnlessRequested
  | exemptNoObligationTimelySupplierCorrectionHg92_1
  | exemptNoObligationArt330_2_1IndirectDiscountSummaryDoc
  | exemptNoFreshSelfInvoiceForeignTransferDocQualifiesHg92_7
  | exemptNoObligationNotApplicable
  | optionalInvoiceElectedArt319_11
deriving DecidableEq, Repr

/-- Status of the `HG pct. 92(1)` final-sentence no-second-adjustment rule when a supplier correction invoice is subsequently received after a prior self-invoice. -/
inductive Art319DuplicateAdjustmentStatus where
  | notApplicable
  | noSecondAdjustmentReferencePriorSelfInvoiceHg92_1
  | notTriggeredWithoutPriorSelfInvoiceAndSameAmountReceiptHg92_1
  | unestablishedRequiresPriorSelfInvoiceAndSameAmountReceiptHg92_1
deriving DecidableEq, Repr

/-- Result of `evalArt319IssuanceObligationAndDeadlines`. -/
structure Art319IssuanceResult where
  invoiceMandatory : Bool
  selfInvoiceByBeneficiaryOrTaxpayer : Bool
  voluntaryIssuanceAllowedArt319_11 : Bool
  voluntaryInvoiceMustMeetArt319_20_21Hg94_1 : Bool
  periodicSummaryDocumentRequiredIfNoSimplifiedHg93 : Bool
  art319_16DeadlineWaivedForExpenseRechargeHg95_5 : Bool
  duplicateInputVatAdjustmentStatusHg92_1 : Art319DuplicateAdjustmentStatus
  basis : Art319IssuanceBasis
  statutoryDeadlineDay : Option Day
  effectiveDeadlineDay : Option Day
deriving DecidableEq, Repr

/-- Evaluates `Art. 319(3), (6)-(11), (15)-(16)`, `Art. 330(2)-(2^1)` and `HG pct. 92-95`:
    - Checks decisive beneficiary invoice requests (`Art. 319(10)`) BEFORE asking individual buyer status or prosumer supplier details.
    - Enforces `Art. 319(10)(d)` contracted electricity supplier premise alongside `≤ 27 kW` non-OUG-44 individual status.
    - Preserves `HG pct. 93` periodic summary document requirement unless qualifying `Art. 319(12)(a)`/`(21)` simplified invoicing is elected, rejecting contradictions with `invoiceAlreadyIssued` and asking specifically before waiving.
    - Applies `HG pct. 95(5)` expense-recharge exception to the ordinary `Art. 319(16)` 15th-day deadline.
    - Enforces `HG pct. 92(1)` lower and upper chronology bounds on supplier `Art. 330(2)` corrections (rejecting pre-event dates, requiring event-day evidence for same-month corrections, and gating the no-second-adjustment instruction on an actual prior self-invoice and later same-adjustment/same-value receipt) and separates `Art. 330(2^1)` indirect price discounts.
    - Enforces `HG pct. 92(6)-(7)` Art. 316 registration/obligation and existing qualifying foreign transfer document recognition for `Art. 319(9)`. -/
def evalArt319IssuanceObligationAndDeadlines (scenario : Art319IssuanceScenario) :
    Verdict Art319IssuanceResult :=
  match scenario with
  | .supplyOrAdvanceArt319_6_7_10_11 cat ex292Opt ex10 reqOpt opt11 inScopeOpt y m already optedSimplOpt isRecharge =>
      let makeExempt (b : Art319IssuanceBasis) (needsSummaryHG93 : Bool) : Verdict Art319IssuanceResult :=
        let summaryReqV : Verdict Bool :=
          if !needsSummaryHG93 then .value false
          else
            match optedSimplOpt with
            | some true =>
                -- HG pct. 93 + Art. 319(11) + HG pct. 94(1): opting to issue qualifying Art. 319(12)(a) simplified invoices
                -- IS a voluntary invoicing election under Art. 319(11); denying opt11 while claiming simplified opt-in is contradictory.
                if !opt11 then .blocked (.conflict 319104 319104)
                else .value false
            | some false =>
                -- Full-only or non-qualifying prior issuance does NOT waive the HG pct. 93 periodic summary document.
                .value true
            | none =>
                -- HG pct. 93: once voluntary invoicing is elected (opt11 = true), periodic summary waiver
                -- turns strictly on whether qualifying Art. 319(12)(a) simplified invoices are elected;
                -- when opt11 = false, simplified opt-in would conflict so summary document is directly required.
                if opt11 then .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_opted_to_issue_qualifying_simplified_invoices_art319_12_a_hg93" []])
                else .value true
        Core.Verdict.bind summaryReqV fun summaryReq =>
          if opt11 then
            match inScopeOpt with
            | none => .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_operation_within_vat_scope_hg94_1" []])
            | some inScope =>
                .value ⟨false, false, true, inScope, summaryReq, false, .notApplicable, .optionalInvoiceElectedArt319_11, none, none⟩
          else
            .value ⟨false, false, true, false, summaryReq, false, .notApplicable, b, none, none⟩
      let makeMandatory (allowRechargeWaiver : Bool) : Verdict Art319IssuanceResult :=
        if allowRechargeWaiver && isRecharge then
          .value ⟨true, false, false, false, false, true, .notApplicable,
                  .mandatoryInvoiceExpenseRechargeNoArt319_16DeadlineHg95_5, none, none⟩
        else if already then
          .value ⟨true, false, false, false, false, false, .notApplicable, .mandatoryInvoiceArt319_6, none, none⟩
        else
          Core.Verdict.bind (nextMonth15thDeadlines y m) fun (stat, eff) =>
            .value ⟨true, false, false, false, false, false, .notApplicable, .mandatoryInvoiceArt319_6, some stat, some eff⟩
      match cat with
      | .advanceForIntraCommunitySupplyHg95_1 =>
          makeExempt .exemptNoObligationHg95_1AdvanceForIcs false
      | .intraCommunitySupplyArt319_6_c =>
          makeMandatory false
      | .distanceSaleTaxableInRoArt319_6_b ossOpt =>
          match ossOpt with
          | none => .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_category_distance_sale_taxable_in_ro_art319_6_b_uses_art315_oss_scheme" []])
          | some true => makeExempt .exemptNoObligationArt319_6_bArt315Oss false
          | some false => makeMandatory false
      | .advanceForOrdinaryOrDistanceSaleArt319_6_d linkedOss =>
          if linkedOss then
            makeExempt .exemptNoObligationArt319_6_bArt315Oss false
          else
            match ex292Opt with
            | none => .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_exempt_art292_1_or_2_without_deduction" []])
            | some true => makeExempt .exemptNoObligationArt319_7ExemptWithoutDeduction false
            | some false => makeMandatory false
      | .ordinarySupplyArt319_6_a =>
          match ex292Opt with
          | none => .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_exempt_art292_1_or_2_without_deduction" []])
          | some true => makeExempt .exemptNoObligationArt319_7ExemptWithoutDeduction false
          | some false =>
              -- Validate negative prosumer kW input conflict before short-circuiting.
              let kwConflict : Bool :=
                match ex10 with
                | .prosumerElectricityIndividualArt319_10_d _ kw _ => decide (kw < 0)
                | _ => false
              if kwConflict then
                .blocked (.conflict 31910 31910)
              else if ex10 == .none then
                makeMandatory true
              else if reqOpt == some true then
                -- Art. 319(10): beneficiary request overrides all (a)-(d) exemptions immediately.
                makeMandatory true
              else
                let ex10StatusV : Verdict (Bool × Bool) :=
                  match ex10 with
                  | .none => .value (false, false)
                  | .retailFiscalReceiptOrCardVendingArt319_10_a => .value (true, false)
                  | .b2cApprovedDocumentNoBuyerNameArt319_10_b indivOpt =>
                      match indivOpt with
                      | none => .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_exemption_art319_10_b2c_approved_document_no_buyer_name_art319_10_b_buyer_is_non_taxable_individual" []])
                      | some b => .value (b, false)
                  | .b2cAnonymousNatureArt319_10_c indivOpt =>
                      match indivOpt with
                      | none => .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_exemption_art319_10_b2c_anonymous_nature_art319_10_c_buyer_is_non_taxable_individual" []])
                      | some b => .value (b, b)
                  | .prosumerElectricityIndividualArt319_10_d isOug44 kw contractedSupOpt =>
                      if isOug44 || decide (prosumerPowerCapKwArt319_10_d < kw) then
                        .value (false, false)
                      else
                        match contractedSupOpt with
                        | none => .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_exemption_art319_10_prosumer_electricity_individual_art319_10_d_sold_to_contracted_electricity_supplier_art319_10_d" []])
                        | some contracted => .value (contracted, false)
                Core.Verdict.bind ex10StatusV fun (qualifiesEx10, needsHG93) =>
                  if !qualifiesEx10 then
                    makeMandatory true
                  else
                    match reqOpt with
                    | none => .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_beneficiary_requests_invoice" []])
                    | some true => makeMandatory true
                    | some false => makeExempt .exemptNoObligationArt319_10UnlessRequested needsHG93
  | .adjustmentSelfInvoiceArt319_3 evOpt isIndirectDiscount supCorrOpt corrDayOpt y m eventDayOpt priorSameOpt =>
      match evOpt with
      | none => .blocked (.missing [.inputFact "scenario_adjustment_self_invoice_art319_3_art287_event_a_b_c_or_e_occurred" []])
      | some false =>
          .value ⟨false, false, false, false, false, false, .notApplicable, .exemptNoObligationNotApplicable, none, none⟩
      | some true =>
          if m < 1 || 12 < m then
            .blocked (.conflict 31916 31916)
          else
            let monthStart := ymd (y : Int) m 1
            let (ny, nm) := nextMonthYM y m
            let nextMonthStart := ymd (ny : Int) nm 1
            let evDayInMonthOk : Bool :=
              match eventDayOpt with
              | none => true
              | some evDay => decide (monthStart ≤ evDay ∧ evDay < nextMonthStart)
            if !evDayInMonthOk then
              .blocked (.conflict 319033 319033)
            else if isIndirectDiscount then
              -- Art. 330(2^1): indirect Art. 287(c) price discount uses supplier periodic summary document.
              .value ⟨false, false, false, false, false, false, .notApplicable,
                      .exemptNoObligationArt330_2_1IndirectDiscountSummaryDoc, none, none⟩
            else
              match supCorrOpt with
              | none => .blocked (.missing [.inputFact "scenario_adjustment_self_invoice_art319_3_supplier_issued_correction_invoice_art330_2" []])
              | some false =>
                  if corrDayOpt.isSome || priorSameOpt == some true then
                    .blocked (.conflict 31903 31903)
                  else
                    Core.Verdict.bind (nextMonth15thDeadlines y m) fun (stat, eff) =>
                      .value ⟨true, true, false, false, false, false, .notApplicable,
                              .mandatorySelfInvoiceAdjustmentArt319_3, some stat, some eff⟩
              | some true =>
                  match corrDayOpt with
                  | none => .blocked (.missing [.inputFact "scenario_adjustment_self_invoice_art319_3_supplier_correction_issued_date" []])  -- HG pct. 92(1): timeliness of supplier correction must be verified
                  | some corrDay =>
                      let chronoV : Verdict Unit :=
                        match eventDayOpt with
                        | some evDay =>
                            if corrDay < evDay then .blocked (.conflict 319033 319033)
                            else .value ()
                        | none =>
                            if corrDay < monthStart then
                              -- Pre-event month supplier correction cannot cure a later Art. 287 event.
                              .blocked (.conflict 319033 319033)
                            else if corrDay < nextMonthStart - 1 then
                              -- Same-month correction strictly before month-end requires exact event/discount benefit day to rule out pre-event issuance.
                              .blocked (.missing [.inputFact "scenario_adjustment_self_invoice_art319_3_event_or_discount_benefit_date" []])
                            else
                              .value ()
                      Core.Verdict.bind chronoV fun () =>
                        Core.Verdict.bind (nextMonth15thDeadlines y m) fun (stat, eff) =>
                          -- HG pct. 92(1) third sentence applies whenever a supplier correction invoice is
                          -- received after a prior beneficiary self-invoice for the same adjustment and value
                          -- (regardless of whether the supplier issued the correction timely or late).
                          let dupStatus : Art319DuplicateAdjustmentStatus :=
                            match priorSameOpt with
                            | some true => .noSecondAdjustmentReferencePriorSelfInvoiceHg92_1
                            | some false => .notTriggeredWithoutPriorSelfInvoiceAndSameAmountReceiptHg92_1
                            | none => .unestablishedRequiresPriorSelfInvoiceAndSameAmountReceiptHg92_1
                          if corrDay ≤ eff then
                            .value ⟨false, false, false, false, false, false, dupStatus,
                                    .exemptNoObligationTimelySupplierCorrectionHg92_1, some stat, some eff⟩
                          else
                            .value ⟨true, true, false, false, false, false, dupStatus,
                                    .mandatorySelfInvoiceAdjustmentArt319_3LateSupplierCorrectionHg92_1, some stat, some eff⟩
  | .selfSupplySelfInvoiceArt319_8 reg316Opt taxableOpt y m =>
      match reg316Opt, taxableOpt with
      | some false, _ | _, some false =>
          .value ⟨false, false, false, false, false, false, .notApplicable, .exemptNoObligationNotApplicable, none, none⟩
      | none, _ | _, none =>
          let miss : List FactKey :=
            (if reg316Opt.isNone then [.inputFact "scenario_self_supply_self_invoice_art319_8_registered_art316" []] else []) ++
            (if taxableOpt.isNone then [.inputFact "scenario_self_supply_self_invoice_art319_8_is_taxable_self_supply_hg92_3" []] else [])
          .blocked (.missing miss)
      | some true, some true =>
          Core.Verdict.bind (nextMonth15thDeadlines y m) fun (stat, eff) =>
            .value ⟨true, true, false, false, false, false, .notApplicable, .mandatorySelfInvoiceSelfSupplyArt319_8, some stat, some eff⟩
  | .transferOrAssimilatedIcaSelfInvoiceArt319_9 isTrans isAssim regOrObligOpt foreignDocOpt y m =>
      if !isTrans && !isAssim then
        .value ⟨false, false, false, false, false, false, .notApplicable, .exemptNoObligationNotApplicable, none, none⟩
      else
        match regOrObligOpt with
        | none => .blocked (.missing [.inputFact "scenario_transfer_or_assimilated_ica_self_invoice_art319_9_registered_or_obligated_to_register_art316_hg92_6_7" []])
        | some false =>
            -- HG pct. 92(6)-(7): applies to persons registered or obligated to register under Art. 316
            .value ⟨false, false, false, false, false, false, .notApplicable, .exemptNoObligationNotApplicable, none, none⟩
        | some true =>
            if isTrans then
              Core.Verdict.bind (nextMonth15thDeadlines y m) fun (stat, eff) =>
                .value ⟨true, true, false, false, false, false, .notApplicable,
                        .mandatorySelfInvoiceTransferOrAssimilatedIcaArt319_9, some stat, some eff⟩
            else
              -- Assimilated ICA in Romania (Art. 273(2)(a)): HG pct. 92(7) recognizes an existing qualifying
              -- foreign transfer document as the self-invoice without requiring a fresh Romanian self-invoice.
              match foreignDocOpt with
              | none => .blocked (.missing [.inputFact "scenario_transfer_or_assimilated_ica_self_invoice_art319_9_has_qualifying_foreign_transfer_document_hg92_7" []])
              | some true =>
                  .value ⟨false, false, false, false, false, false, .notApplicable,
                          .exemptNoFreshSelfInvoiceForeignTransferDocQualifiesHg92_7, none, none⟩
              | some false =>
                  Core.Verdict.bind (nextMonth15thDeadlines y m) fun (stat, eff) =>
                    .value ⟨true, true, false, false, false, false, .notApplicable,
                            .mandatorySelfInvoiceTransferOrAssimilatedIcaArt319_9, some stat, some eff⟩

/-! ## 4. Rule 3 — Simplified Invoices, Self-Billing & Third-Party Billing (`Art. 319(12)-(14), (18)-(19)`, `HG pct. 94(2), 96`) -/

/-- Scenario selector for `Art. 319(12)-(14)` simplified invoices, `Art. 319(18)` customer self-billing, and `Art. 319(19)` third-party billing. -/
inductive Art319SimplifiedOrDelegatedScenario where
  | simplifiedInvoiceEligibilityArt319_12_14
      (isDistanceSaleArt319_6_b : Bool)
      (isIntraCommunitySupplyArt319_6_c : Bool)
      (isRoSupplierOtherMsReverseChargeArt319_14 : Bool)
      (isAmendingDocumentArt319_2 : Bool)
      (appliesSmallEnterpriseExemptionArt310_or_310_2 : Bool)
      (grossInvoiceValueLei : Rat)
      (art290EurRonRate : Option Rat)
      (hasMinisterOfFinanceOrderArt319_13 : Bool := false)
      (extremeDifficultyApprovedArt319_13_b : Bool := false)
  | customerSelfBillingArt319_18
      (priorAgreementConcluded : Option Bool)
      (acceptanceProcedureForEachInvoice : Option Bool)
      (issuedInSupplierNameAndSentToSupplier : Option Bool)
      (containsArt319_20Or21Elements : Option Bool)
      (supplierRegisteredArt316 : Option Bool)
      (recordedInSupplierSalesJournal : Option Bool)
  | thirdPartyBillingArt319_19
      (isForcedExecutionBodyHg96_5 : Bool)
      (thirdPartyCountryHasMutualAssistance : Option Bool)
      (notifiedAnafRegisteredMailOneMonthPrior : Option Bool)
      (issuedInSupplierNameAndBehalf : Option Bool)
      (containsArt319_20Or21Elements : Option Bool)
      (availableToTaxAuthoritiesWithoutDelay : Option Bool)
      (hasForcedExecutionNotationAndBodyIdHg96_5_10 : Option Bool := none)
      (containsFullArt319_20ElementsHg96_10 : Option Bool := none)
deriving DecidableEq, Repr

/-- Ground / outcome classification for Rule 3. -/
inductive Art319SimplifiedOrDelegatedBasis where
  | simplifiedProhibitedArt319_14Exclusion
  | simplifiedAllowedArt319_12_aUpTo100Eur
  | simplifiedAllowedArt319_12_bAmendingDoc
  | simplifiedAllowedArt319_12_cSmallEnterpriseExemption
  | simplifiedAllowedArt319_13_aOrder100To400Eur
  | simplifiedAllowedArt319_13_bOrderExtremeDifficulty
  | simplifiedNotAllowedExceedsThresholdWithoutOrder
  | selfBillingPermittedArt319_18Hg96_1
  | selfBillingNotPermittedMissingHg96_1Conditions
  | thirdPartyBillingPermittedForcedExecutionHg96_5
  | thirdPartyBillingNotPermittedMissingForcedExecutionHg96_5_10
  | thirdPartyBillingPermittedArt319_19Hg96_4
  | thirdPartyBillingProhibitedNoMutualAssistanceArt319_19
  | thirdPartyBillingNotPermittedMissingHg96_4Conditions
deriving DecidableEq, Repr

/-- Result of `evalArt319SimplifiedAndDelegatedBilling`. -/
structure Art319SimplifiedOrDelegatedResult where
  permitted : Bool
  basis : Art319SimplifiedOrDelegatedBasis
  eur100CeilingLei : Option Rat
  eur400UpperBoundLei : Option Rat
  supplierRetainsOwnInvoicingRightHg96_2 : Bool
  forcedExecutionStatutoryInvoicingDutyHg96_5 : Bool
deriving DecidableEq, Repr

/-- Evaluates `Art. 319(12)-(14)` simplified invoice eligibility (supporting signed credit amendments under `Art. 330(1)-(2)`
    while preserving `Art. 319(14)` exclusions and dedicated `Art. 290` rate blockers), `Art. 319(18)` customer self-billing (`HG pct. 96(1)-(3)`),
    and `Art. 319(19)` third-party & forced-execution billing (`HG pct. 96(4)-(5),(10)`). -/
def evalArt319SimplifiedAndDelegatedBilling (scenario : Art319SimplifiedOrDelegatedScenario) :
    Verdict Art319SimplifiedOrDelegatedResult :=
  match scenario with
  | .simplifiedInvoiceEligibilityArt319_12_14 isDist isIcs isRoRc isAmend isSme grossLei fxOpt hasOrder extremeDiff =>
      if grossLei < 0 && !isAmend then
        .blocked (.conflict 31912 31912)
      else if isDist || isIcs || isRoRc then
        -- Art. 319(14) hard bar overrides BOTH (12) (including negative credit amendments) and (13)
        .value ⟨false, .simplifiedProhibitedArt319_14Exclusion, none, none, false, false⟩
      else if isAmend then
        -- Art. 319(12)(b) + Art. 330(1)-(2): signed (positive or negative credit) specific amending documents permitted
        .value ⟨true, .simplifiedAllowedArt319_12_bAmendingDoc, none, none, false, false⟩
      else if isSme then
        .value ⟨true, .simplifiedAllowedArt319_12_cSmallEnterpriseExemption, none, none, false, false⟩
      else if hasOrder && extremeDiff then
        .value ⟨true, .simplifiedAllowedArt319_13_bOrderExtremeDifficulty, none, none, false, false⟩
      else
        match fxOpt with
        | none => .blocked (.missing [.inputFact "scenario_simplified_invoice_eligibility_art319_12_14_art290_eur_ron_rate" []])  -- Dedicated Art. 290 EUR/RON rate blocker
        | some fx =>
            if fx ≤ 0 then
              .blocked (.conflict 31912 31912)
            else
              let cap100 := simplifiedCapEurArt319_12 * fx
              let cap400 := simplifiedOrderUpperEurArt319_13 * fx
              if grossLei ≤ cap100 then
                .value ⟨true, .simplifiedAllowedArt319_12_aUpTo100Eur, some cap100, some cap400, false, false⟩
              else if hasOrder && cap100 < grossLei && grossLei < cap400 then
                .value ⟨true, .simplifiedAllowedArt319_13_aOrder100To400Eur, some cap100, some cap400, false, false⟩
              else
                .value ⟨false, .simplifiedNotAllowedExceedsThresholdWithoutOrder, some cap100, some cap400, false, false⟩
  | .customerSelfBillingArt319_18 priorOpt accOpt nameOpt elemOpt reg316Opt journalOpt =>
      match priorOpt, accOpt, nameOpt, elemOpt with
      | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some false =>
          .value ⟨false, .selfBillingNotPermittedMissingHg96_1Conditions, none, none, true, false⟩
      | none, _, _, _ | _, none, _, _ | _, _, none, _ | _, _, _, none =>
          let miss : List FactKey :=
            (if priorOpt.isNone then [.inputFact "scenario_customer_self_billing_art319_18_prior_agreement_concluded" []] else []) ++
            (if accOpt.isNone then [.inputFact "scenario_customer_self_billing_art319_18_acceptance_procedure_for_each_invoice" []] else []) ++
            (if nameOpt.isNone then [.inputFact "scenario_customer_self_billing_art319_18_issued_in_supplier_name_and_sent_to_supplier" []] else []) ++
            (if elemOpt.isNone then [.inputFact "scenario_customer_self_billing_art319_18_contains_art319_20_or21_elements" []] else [])
          .blocked (.missing miss)
      | some true, some true, some true, some true =>
          match reg316Opt with
          | none => .blocked (.missing [.inputFact "scenario_customer_self_billing_art319_18_supplier_registered_art316" []])
          | some false =>
              -- HG pct. 96(1)(e): sales journal registration required only if supplier is registered under Art. 316
              .value ⟨true, .selfBillingPermittedArt319_18Hg96_1, none, none, true, false⟩
          | some true =>
              match journalOpt with
              | none => .blocked (.missing [.inputFact "scenario_customer_self_billing_art319_18_recorded_in_supplier_sales_journal" []])
              | some true => .value ⟨true, .selfBillingPermittedArt319_18Hg96_1, none, none, true, false⟩
              | some false => .value ⟨false, .selfBillingNotPermittedMissingHg96_1Conditions, none, none, true, false⟩
  | .thirdPartyBillingArt319_19 forcedExec mutOpt noticeOpt nameOpt elemOpt availOpt forcedNotationOpt full20Opt =>
      -- Reject contradictory element assertions (full Art. 319(20) true while (20) or (21) false).
      if full20Opt == some true && elemOpt == some false then
        .blocked (.conflict 319191 319191)
      else
        -- Art. 319(19) territorial mutual-assistance prohibition applies before any third-party permission.
        match mutOpt with
        | none => .blocked (.missing [.inputFact "scenario_third_party_billing_art319_19_third_party_country_has_mutual_assistance" []])
        | some false =>
            .value ⟨false, .thirdPartyBillingProhibitedNoMutualAssistanceArt319_19, none, none, false, forcedExec⟩
        | some true =>
            if forcedExec then
              -- HG pct. 96(5),(10): enforcement body has statutory duty to issue for debtor with FULL Art. 319(20)
              -- elements (simplified Art. 319(21) contents alone are insufficient), enforcement notation and body ID.
              if elemOpt == some false then
                .value ⟨false, .thirdPartyBillingNotPermittedMissingForcedExecutionHg96_5_10, none, none, false, true⟩
              else
                match nameOpt, full20Opt, forcedNotationOpt with
                | some false, _, _ | _, some false, _ | _, _, some false =>
                    .value ⟨false, .thirdPartyBillingNotPermittedMissingForcedExecutionHg96_5_10, none, none, false, true⟩
                | none, _, _ | _, none, _ | _, _, none =>
                    let miss : List FactKey :=
                      (if nameOpt.isNone then [.inputFact "scenario_third_party_billing_art319_19_issued_in_supplier_name_and_behalf" []] else []) ++
                      (if full20Opt.isNone then [.inputFact "scenario_third_party_billing_art319_19_contains_full_art319_20_elements_hg96_10" []] else []) ++
                      (if forcedNotationOpt.isNone then [.inputFact "scenario_third_party_billing_art319_19_has_forced_execution_notation_and_body_id_hg96_5_10" []] else [])
                    .blocked (.missing miss)
                | some true, some true, some true =>
                    .value ⟨true, .thirdPartyBillingPermittedForcedExecutionHg96_5, none, none, false, true⟩
            else
              match noticeOpt, nameOpt, elemOpt, availOpt with
              | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some false =>
                  .value ⟨false, .thirdPartyBillingNotPermittedMissingHg96_4Conditions, none, none, false, false⟩
              | none, _, _, _ | _, none, _, _ | _, _, none, _ | _, _, _, none =>
                  let miss : List FactKey :=
                    (if noticeOpt.isNone then [.inputFact "scenario_third_party_billing_art319_19_notified_anaf_registered_mail_one_month_prior" []] else []) ++
                    (if nameOpt.isNone then [.inputFact "scenario_third_party_billing_art319_19_issued_in_supplier_name_and_behalf" []] else []) ++
                    (if elemOpt.isNone then [.inputFact "scenario_third_party_billing_art319_19_contains_art319_20_or21_elements" []] else []) ++
                    (if availOpt.isNone then [.inputFact "scenario_third_party_billing_art319_19_available_to_tax_authorities_without_delay" []] else [])
                  .blocked (.missing miss)
              | some true, some true, some true, some true =>
                  .value ⟨true, .thirdPartyBillingPermittedArt319_19Hg96_4, none, none, false, false⟩

/-! ## 5. Rule 4 — Mandatory Invoice Elements, Cross-Border Omissions & Currency Conversion (`Art. 319(20)-(23), (29)`, `Arts. 310(10)(b), 311(8), 312(12), 331(3)`, `HG pct. 95(6), 97`) -/

/-- Full-invoice content checklist inputs under `Art. 319(20)(a)-(r)`, `(22)`, `HG pct. 95(6)` & `HG pct. 97(1)-(2),(6)`. -/
structure Art319FullInvoiceChecklist where
  hasUniqueSequentialNumber : Bool
  hasIssueDate : Bool
  supplyOrAdvanceStrictlyBeforeIssueDate : Bool
  isSummaryInvoiceArt319_17Hg95_6 : Bool := false
  hasSupplyOrAdvanceDate : Bool
  hasSupplierNameAddressAndTaxId : Bool
  supplierHasFiscalRep : Bool := false
  hasSupplierFiscalRepDetails : Bool := false
  hasBuyerNameAndAddress : Bool
  buyerIsTaxableOrNonTaxableLegalPerson : Bool := true
  hasBuyerVatOrTaxId : Bool := true
  buyerHasFiscalRep : Bool := false
  hasBuyerFiscalRepDetails : Bool := false
  isSupplyOfGoods : Bool := true
  hasDescriptionOfGoodsOrServices : Bool := false
  hasQuantityForGoods : Bool := false
  issuedAndPaidByQualifyingFiscalReceiptOug28_1999Hg97_1 : Bool := false
  hasFiscalReceiptRefNumberAndDateHg97_1 : Bool := false
  isMultiPageInvoiceHg97_1 : Bool := false
  hasFirstPageTotalPagesAndLineItemsCountHg97_1 : Bool := false
  isNewMeansOfTransportIcs : Bool := false
  hasArt266_3VehicleParticulars : Bool := false
  crossBorderReverseChargeArt319_5_b_1 : Bool := false
  hasSubstituteTaxableValueByQtyNatureArt319_22 : Bool := false
  hasTaxableBaseUnitPriceAndDiscounts : Bool
  hasVatRateIndicated : Bool
  hasVatCollectedInLeiShown : Bool
  hasVatCollectedShownOnRestrictedLines : Option Bool := none
  isSelfBilledByBuyer : Bool := false
  hasMentionSelfInvoice : Bool := false
  isExemptSupply : Bool := false
  isSmallEnterpriseExemptionArt310_10_b : Bool := false
  hasExemptionReference : Bool := false
  isCustomerLiableReverseCharge : Bool := false
  hasMentionReverseCharge : Bool := false
  isTravelAgencyMarginScheme : Bool := false
  hasMentionTravelAgencyMargin : Bool := false
  isArt312SecondHandArtAntiqueMarginScheme : Bool := false
  hasMentionArt312Margin : Bool := false
  includesNormallyTaxedLinesHg109_19 : Bool := false
  isCashAccountingVat : Bool := false
  hasMentionCashAccounting : Bool := false
  multipleInvoicesForSameOperation : Bool := false
  hasReferenceToPriorDocuments : Bool := false
deriving DecidableEq, Repr

/-- Simplified-invoice content checklist inputs under `Art. 319(21)(a)-(f)` (separating supplier-collected VAT from
    calculation information under `Art. 319(21)(d)`, `Art. 310(10)(b)`, `Art. 331(3)` and `HG pct. 109(1),(19)`). -/
structure Art319SimplifiedInvoiceChecklist where
  hasIssueDate : Bool
  hasSupplierIdentification : Bool
  hasGoodsOrServicesType : Bool
  hasVatCollectedShown : Bool
  hasVatCalculationInfoShown : Bool := false
  hasVatCollectedShownOnRestrictedLines : Option Bool := none
  isSmallEnterpriseExemptionArt310_10_b : Bool := false
  isCustomerLiableReverseCharge : Bool := false
  hasMentionReverseCharge : Option Bool := none
  isExemptSupply : Bool := false
  includesNormallyTaxedLinesHg109_19 : Bool := false
  isAmendingDocumentArt319_2 : Bool := false
  hasSpecificRefToOriginalAndChanges : Bool := false
  buyerIsTaxableOrNonTaxableLegalPerson : Bool := false
  hasBuyerVatOrTaxId : Bool := false
deriving DecidableEq, Repr

/-- Scenario selector for `Art. 319(20)-(23), (29)`. -/
inductive Art319ContentOrCurrencyScenario where
  | fullInvoiceArt319_20_and_22 (c : Art319FullInvoiceChecklist)
  | simplifiedInvoiceArt319_21 (c : Art319SimplifiedInvoiceChecklist)
  | currencyAndVatInLeiArt319_23
      (invoiceInForeignCurrency : Bool)
      (vatCollectedOrAdjustedInInvoiceCurrency : Rat)
      (vatExpressedInLeiOnInvoice : Bool)
      (art290ExchangeRateToRon : Option Rat)
      (isTaxableWithoutReverseChargeHg97_6 : Option Bool := none)
deriving DecidableEq, Repr

/-- Result of `evalArt319InvoiceContentAndCurrency`. -/
structure Art319ContentOrCurrencyResult where
  compliant : Bool
  art319_22OmissionApplied : Bool
  supplyDateRequiredUnderArt319_20_c : Bool
  buyerTaxIdRequired : Bool
  foreignCurrencyInvoiceAllowedArt319_23 : Bool
  vatConvertedToLeiArt319_23 : Option Rat
  signatureOrStampMandatoryArt319_29 : Bool
deriving DecidableEq, Repr

private def art319FullCoreCheck (c : Art319FullInvoiceChecklist) : Bool × Bool × Bool :=
  let hasNoTaxTreatment :=
    c.isCustomerLiableReverseCharge || c.isTravelAgencyMarginScheme ||
    c.isArt312SecondHandArtAntiqueMarginScheme || c.isSmallEnterpriseExemptionArt310_10_b || c.isExemptSupply
  let supplyDateReq := c.supplyOrAdvanceStrictlyBeforeIssueDate && !c.isSummaryInvoiceArt319_17Hg95_6
  let dateCOk := !supplyDateReq || c.hasSupplyOrAdvanceDate
  let supRepOk := !c.supplierHasFiscalRep || c.hasSupplierFiscalRepDetails
  let buyIdOk := !c.buyerIsTaxableOrNonTaxableLegalPerson || c.hasBuyerVatOrTaxId
  let buyRepOk := !c.buyerHasFiscalRep || c.hasBuyerFiscalRepDetails
  let itemDescQtyOk :=
    (c.issuedAndPaidByQualifyingFiscalReceiptOug28_1999Hg97_1 && c.hasFiscalReceiptRefNumberAndDateHg97_1) ||
    (c.hasDescriptionOfGoodsOrServices && (!c.isSupplyOfGoods || c.hasQuantityForGoods))
  let multiPageOk := !c.isMultiPageInvoiceHg97_1 || c.hasFirstPageTotalPagesAndLineItemsCountHg97_1
  let vehOk := !c.isNewMeansOfTransportIcs || c.hasArt266_3VehicleParticulars
  -- Art. 319(20)(i)-(j), Art. 319(22), HG pct. 109(19) & Arts. 331(3), 311(8), 312(12), 310(10)(b):
  -- 1) Ordinary base (20)(i): Art. 319(22) omission applies ONLY to the qualifying Art. 319(5)(b) pct. 1 supply,
  --    never substituting for missing ordinary (20)(i) base on normally taxed lines in a mixed invoice.
  -- 2) VAT rate & collected VAT:
  --    - Purely normal: rate + collected VAT required.
  --    - Purely restricted (RC / margin / SME / exempt): collected VAT prohibited (bare rate allowed).
  --    - Mixed (HG pct. 109(19)): normal lines require rate + collected VAT AND restricted lines must NOT show
  --      collected VAT (`hasVatCollectedShownOnRestrictedLines = some false`).
  let vatNormalOrPureOk :=
    if !hasNoTaxTreatment || c.includesNormallyTaxedLinesHg109_19 then
      c.hasVatRateIndicated && c.hasVatCollectedInLeiShown
    else
      !c.hasVatCollectedInLeiShown
  let useOmission22Pure :=
    !c.includesNormallyTaxedLinesHg109_19 && c.crossBorderReverseChargeArt319_5_b_1 &&
    !c.hasTaxableBaseUnitPriceAndDiscounts
  let baseOk :=
    if c.includesNormallyTaxedLinesHg109_19 then
      c.hasTaxableBaseUnitPriceAndDiscounts
    else if useOmission22Pure then
      c.hasSubstituteTaxableValueByQtyNatureArt319_22
    else
      c.hasTaxableBaseUnitPriceAndDiscounts
  let omission22Applied :=
    if c.includesNormallyTaxedLinesHg109_19 then
      c.crossBorderReverseChargeArt319_5_b_1 && c.hasTaxableBaseUnitPriceAndDiscounts &&
      c.hasSubstituteTaxableValueByQtyNatureArt319_22
    else
      useOmission22Pure && c.hasSubstituteTaxableValueByQtyNatureArt319_22
  let mentionsOk :=
    (!c.isSelfBilledByBuyer || c.hasMentionSelfInvoice) &&
    (!(c.isExemptSupply || c.isSmallEnterpriseExemptionArt310_10_b) || c.hasExemptionReference) &&
    (!c.isCustomerLiableReverseCharge || c.hasMentionReverseCharge) &&
    (!c.isTravelAgencyMarginScheme || c.hasMentionTravelAgencyMargin) &&
    (!c.isArt312SecondHandArtAntiqueMarginScheme || c.hasMentionArt312Margin) &&
    (!c.isCashAccountingVat || c.hasMentionCashAccounting) &&
    (!c.multipleInvoicesForSameOperation || c.hasReferenceToPriorDocuments)
  let otherOk :=
    c.hasUniqueSequentialNumber && c.hasIssueDate && dateCOk &&
    c.hasSupplierNameAddressAndTaxId && supRepOk &&
    c.hasBuyerNameAndAddress && buyIdOk && buyRepOk &&
    itemDescQtyOk && multiPageOk && vehOk &&
    vatNormalOrPureOk && baseOk && mentionsOk
  (otherOk, omission22Applied, supplyDateReq)

private def art319SimpBaseCheck (c : Art319SimplifiedInvoiceChecklist) : Bool :=
  let hasNoTaxTreatment :=
    c.isSmallEnterpriseExemptionArt310_10_b || c.isCustomerLiableReverseCharge || c.isExemptSupply
  -- Art. 319(21)(d), Art. 310(10)(b), Art. 331(3) & HG pct. 109(1),(19):
  -- - Ordinary or mixed normal lines: collected VAT OR calculation info required.
  -- - Reverse-charge lines (pure OR mixed): sufficient calculation information (e.g. taxable base and rate)
  --   is REQUIRED for the buyer to calculate VAT (Art. 319(21)(d), Art. 331(3), HG pct. 109(1)), while
  --   supplier-collected VAT on those lines is strictly prohibited.
  -- - Purely SME-exempt: neither collected VAT nor VAT calculation info may be mentioned (Art. 310(10)(b)).
  -- - Purely exempt (non-RC, non-SME): supplier-collected VAT is prohibited.
  let rcCalcOk := !c.isCustomerLiableReverseCharge || c.hasVatCalculationInfoShown
  let vatInfoOk :=
    rcCalcOk &&
    (if !hasNoTaxTreatment || c.includesNormallyTaxedLinesHg109_19 then
       c.hasVatCollectedShown || c.hasVatCalculationInfoShown
     else if c.isSmallEnterpriseExemptionArt310_10_b then
       !c.hasVatCollectedShown && !c.hasVatCalculationInfoShown
     else
       !c.hasVatCollectedShown)
  let amendOk := !c.isAmendingDocumentArt319_2 || c.hasSpecificRefToOriginalAndChanges
  let buyIdOk := !c.buyerIsTaxableOrNonTaxableLegalPerson || c.hasBuyerVatOrTaxId
  c.hasIssueDate && c.hasSupplierIdentification &&
    c.hasGoodsOrServicesType && vatInfoOk &&
    amendOk && buyIdOk

/-- Evaluates `Art. 319(20)` full invoice elements (with `(22)` cross-border omission restricted to the qualifying
    supply, `Arts. 310(10)(b), 311(8), 312(12), 331(3)` collected-VAT display prohibitions, `HG pct. 109(19)` mixed-treatment
    per-group checks, `HG pct. 95(6)` summary-date waiver, `HG pct. 97(1)-(2),(6)` multipage/receipt/goods-vs-services rules),
    `Art. 319(21)` simplified invoice elements (separating collected VAT from calculation information and checking
    `"taxare inversa"` under `HG pct. 109(1)` plus mixed restricted-line rules), `Art. 319(23)` & `HG pct. 97(6)` signed
    multi-currency RON VAT conversion (distinguishing confirmed non-taxable/reverse-charge zero VAT from confirmed taxable
    offsetting corrections under `Art. 330(1)(b)`), and `Art. 319(29)` non-requirement of signature/stamp. -/
def evalArt319InvoiceContentAndCurrency (scenario : Art319ContentOrCurrencyScenario) :
    Verdict Art319ContentOrCurrencyResult :=
  match scenario with
  | .fullInvoiceArt319_20_and_22 c =>
      let hasNoTaxTreatment :=
        c.isCustomerLiableReverseCharge || c.isTravelAgencyMarginScheme ||
        c.isArt312SecondHandArtAntiqueMarginScheme || c.isSmallEnterpriseExemptionArt310_10_b || c.isExemptSupply
      -- Art. 319(5)(b) pct. 1 requires customer reverse-charge liability AND excludes customer self-billing
      -- (Art. 319(5)(b) final sentence / Dir. 2006/112/EC Art. 219a(2)(a)(i) restores place-of-supply law).
      if c.crossBorderReverseChargeArt319_5_b_1 && (!c.isCustomerLiableReverseCharge || c.isSelfBilledByBuyer) then
        .blocked (.conflict 31922 31922)
      else if c.isSmallEnterpriseExemptionArt310_10_b && c.includesNormallyTaxedLinesHg109_19 then
        -- Art. 310(1) & (10)(b): a small-enterprise-exempt supplier cannot simultaneously charge normal VAT on the same invoice.
        .blocked (.conflict 31920 31920)
      else if (!hasNoTaxTreatment && c.hasVatCollectedShownOnRestrictedLines == some true) ||
              (hasNoTaxTreatment && !c.includesNormallyTaxedLinesHg109_19 &&
                c.hasVatCollectedShownOnRestrictedLines == some (!c.hasVatCollectedInLeiShown)) then
        .blocked (.conflict 319201 319201)
      else
        let isMixed := hasNoTaxTreatment && c.includesNormallyTaxedLinesHg109_19
        let (otherOk, omission22Applied, supplyDateReq) := art319FullCoreCheck c
        let mkFull (compliantVal : Bool) : Verdict Art319ContentOrCurrencyResult :=
          .value {
            compliant := compliantVal
            art319_22OmissionApplied := omission22Applied
            supplyDateRequiredUnderArt319_20_c := supplyDateReq
            buyerTaxIdRequired := c.buyerIsTaxableOrNonTaxableLegalPerson
            foreignCurrencyInvoiceAllowedArt319_23 := true
            vatConvertedToLeiArt319_23 := none
            signatureOrStampMandatoryArt319_29 := false
          }
        if !isMixed then
          mkFull otherOk
        else
          match c.hasVatCollectedShownOnRestrictedLines with
          | some false => mkFull otherOk
          | some true => mkFull false
          | none =>
              if !otherOk then mkFull false
              else .blocked (.missing [.inputFact "scenario_full_invoice_art319_20_and_22_c_has_vat_collected_shown_on_restricted_lines" []])
  | .simplifiedInvoiceArt319_21 c =>
      let hasNoTaxTreatment :=
        c.isSmallEnterpriseExemptionArt310_10_b || c.isCustomerLiableReverseCharge || c.isExemptSupply
      if c.isSmallEnterpriseExemptionArt310_10_b && c.includesNormallyTaxedLinesHg109_19 then
        .blocked (.conflict 31920 31920)
      else if (!hasNoTaxTreatment && c.hasVatCollectedShownOnRestrictedLines == some true) ||
              (hasNoTaxTreatment && !c.includesNormallyTaxedLinesHg109_19 &&
                c.hasVatCollectedShownOnRestrictedLines == some (!c.hasVatCollectedShown)) then
        .blocked (.conflict 319201 319201)
      else
        let isMixed := hasNoTaxTreatment && c.includesNormallyTaxedLinesHg109_19
        let baseChecksOk := art319SimpBaseCheck c
        let mkSimp (compliantVal : Bool) : Verdict Art319ContentOrCurrencyResult :=
          .value {
            compliant := compliantVal
            art319_22OmissionApplied := false
            supplyDateRequiredUnderArt319_20_c := false
            buyerTaxIdRequired := c.buyerIsTaxableOrNonTaxableLegalPerson
            foreignCurrencyInvoiceAllowedArt319_23 := true
            vatConvertedToLeiArt319_23 := none
            signatureOrStampMandatoryArt319_29 := false
          }
        -- Decisive failures resolve immediately before asking missing conditional flags.
        if !baseChecksOk then
          mkSimp false
        else if c.isCustomerLiableReverseCharge && c.hasMentionReverseCharge == some false then
          mkSimp false
        else if isMixed && c.hasVatCollectedShownOnRestrictedLines == some true then
          mkSimp false
        else if c.isCustomerLiableReverseCharge && c.hasMentionReverseCharge == none then
          .blocked (.missing [.inputFact "scenario_simplified_invoice_art319_21_c_has_mention_reverse_charge" []])
        else if isMixed && c.hasVatCollectedShownOnRestrictedLines == none then
          .blocked (.missing [.inputFact "scenario_simplified_invoice_art319_21_c_has_vat_collected_shown_on_restricted_lines" []])
        else
          mkSimp true
  | .currencyAndVatInLeiArt319_23 isFx vatAmt vatInLei fxOpt taxableNoRcOpt =>
      -- Art. 319(23), Art. 330(1)-(2) & HG pct. 97(6):
      -- 1) Non-zero collected/adjusted VAT contradicts `taxableNoRcOpt = some false`.
      -- 2) Invalid non-positive Art. 290 exchange rate (`fx <= 0`) on a foreign-currency invoice is always rejected.
      -- 3) Zero net VAT:
      --    - Confirmed export / ICS / exempt / SME / reverse-charge (`some false`): RON VAT display and FX rate are NOT required.
      --    - Confirmed taxable without reverse charge (`some true`, e.g., Art. 330(1)(b) offsetting rate-change correction
      --      reversing EUR 23.10 and charging EUR 23.10): RON VAT display IS required (`vatInLei`), and foreign currency
      --      requires a positive Art. 290 rate when `vatInLei = true`.
      --    - Unspecified (`none`): a zero net aggregate alone cannot distinguish exempt/reverse-charge from offsetting
      --      taxable entries, so when `vatInLei = false` (or `isFx && fxOpt = none`) it blocks on `319232` to clarify
      --      `isTaxableWithoutReverseChargeHg97_6`.
      let mkCur (compliantVal : Bool) (convVal : Option Rat) : Verdict Art319ContentOrCurrencyResult :=
        .value {
          compliant := compliantVal
          art319_22OmissionApplied := false
          supplyDateRequiredUnderArt319_20_c := false
          buyerTaxIdRequired := false
          foreignCurrencyInvoiceAllowedArt319_23 := true
          vatConvertedToLeiArt319_23 := convVal
          signatureOrStampMandatoryArt319_29 := false
        }
      if vatAmt != 0 && taxableNoRcOpt == some false then
        .blocked (.conflict 319231 319231)
      else if isFx && (match fxOpt with | some fx => fx ≤ 0 | none => false) then
        .blocked (.conflict 31923 31923)
      else if vatAmt != 0 then
        if !isFx then
          mkCur vatInLei (some vatAmt)
        else
          match fxOpt with
          | some fx => mkCur vatInLei (some (vatAmt * fx))
          | none =>
              if !vatInLei then mkCur false none
              else .blocked (.missing [.inputFact "scenario_currency_and_vat_in_lei_art319_23_art290_exchange_rate_to_ron" []])
      else
        match taxableNoRcOpt with
        | some false =>
            mkCur true (some 0)
        | some true =>
            if !vatInLei then
              mkCur false (if !isFx then some 0 else fxOpt.map (fun _ => 0))
            else if !isFx then
              mkCur true (some 0)
            else
              match fxOpt with
              | some _ => mkCur true (some 0)
              | none => .blocked (.missing [.inputFact "scenario_currency_and_vat_in_lei_art319_23_art290_exchange_rate_to_ron" []])
        | none =>
            if !vatInLei then
              .blocked (.missing [.inputFact "scenario_currency_and_vat_in_lei_art319_23_is_taxable_without_reverse_charge_hg97_6" []])
            else if !isFx then
              mkCur true (some 0)
            else
              match fxOpt with
              | some _ => mkCur true (some 0)
              | none => .blocked (.missing [.inputFact "scenario_currency_and_vat_in_lei_art319_23_is_taxable_without_reverse_charge_hg97_6" []])

/-! ## 6. Rule 5 — Invoice Storage, Territoriality, ANAF Notice & Electronic Access (`Art. 319(30)-(35), (37)`, `Art. 266(2)(c)`, `HG pct. 99`) -/

/-- Establishment status of the taxpayer storing invoices (`Art. 266(2)(c)`, `Art. 319(33)-(34), (37)`, `HG pct. 99(1)`). -/
inductive Art319StorageEstablishment where
  | businessSeatInRomania
  | fixedEstablishmentInRomania
      (roFeParticipatesInOperationHg99_1 : Bool)
      (duringRoFeExistence : Bool)
      (operationTaxableInRomania : Option Bool := none)
  | nonEstablishedInRomania (forSuppliesTaxableInRomania : Bool)
deriving DecidableEq, Repr

/-- Chosen storage medium (`Art. 319(30), (35)`, `HG pct. 99(2)`). -/
inductive Art319StorageFormat where
  | paper
  | electronicProcessingViaElectromagneticMeansArt319_30
deriving DecidableEq, Repr

/-- Inputs for `evalArt319StorageAccessAndNotification`. -/
structure Art319StorageFacts where
  establishment : Art319StorageEstablishment
  originalIssuedOrReceivedAsPaper : Bool
  storageFormat : Art319StorageFormat
  retainsAllIssuedSelfBilledThirdPartyAndReceivedArt319_31 : Option Bool
  ensuresAuthenticityIntegrityAndLegibilityThroughStorageHg99_2 : Option Bool := none
  electronicStorageIncludesAuthIntegrityDataHg99_2 : Option Bool
  storedInRomania : Bool
  storageCountryHasMutualAssistanceOrArt319_37Access : Option Bool
  availableWithoutDelayToAuthoritiesArt319_32 : Option Bool
  guaranteesOnlineAccessToAnafArt319_33_37 : Option Bool
  notifiedAnafOfForeignStorageLocationArt319_34 : Option Bool
deriving DecidableEq, Repr

/-- Result of `evalArt319StorageAccessAndNotification`. -/
structure Art319StorageResult where
  storageCompliant : Bool
  classifiedAsElectronicStorageArt319_30 : Bool
  formatConversionPermittedArt319_35 : Bool
  law135_2007MandatoryArt319_35 : Bool
  mustStoreInRomaniaUnlessOnlineElectronicAccessArt319_33 : Bool
  mustNotifyAnafOfForeignLocationArt319_34 : Bool
  anafElectronicAccessDownloadUseMandatoryArt319_37 : Bool
deriving DecidableEq, Repr

/-- Evaluates `Art. 319(30)-(35), (37)`, `Art. 266(2)(c)` and `HG pct. 99(1)-(2)`:
    - Treats non-participating or expired Romanian fixed establishments as non-established in Romania under `Art. 266(2)(c)`
      for `(33)`, `(34)`, and `(37)`, applying the second limb of `(37)` (ANAF electronic access/download/use anywhere) whenever
      an electronic archive covers Romanian-taxable operations.
    - Enforces `HG pct. 99(2)` authenticity, integrity AND legibility throughout storage (paper or electronic) plus electronic
      retention of authenticity/integrity data when stored electronically.
    - Asks for online ANAF access ONLY when `(33)` territorial exception or `(37)` access duty actually applies, and splits
      `(32)` immediate availability from foreign-jurisdiction eligibility so domestic storage never asks about foreign treaties. -/
def evalArt319StorageAccessAndNotification (inp : Art319StorageFacts) :
    Verdict Art319StorageResult :=
  let isElec := inp.storageFormat == .electronicProcessingViaElectromagneticMeansArt319_30
  let estV : Verdict (Bool × Bool × Bool) :=
    match inp.establishment with
    | .businessSeatInRomania =>
        .value (true, !inp.storedInRomania, isElec && !inp.storedInRomania)
    | .fixedEstablishmentInRomania fePart feActive taxRoOpt =>
        if fePart && feActive then
          -- Active participating Romanian FE: established in Romania under Art. 266(2)(b) & HG pct. 99(1).
          .value (true, !inp.storedInRomania, isElec && !inp.storedInRomania)
        else
          -- Non-participating or expired RO FE: treated as non-established under Art. 266(2)(c).
          -- Second limb of Art. 319(37) still applies anywhere if electronic storage covers RO-taxable supplies.
          if !isElec then
            .value (false, false, false)
          else
            match taxRoOpt with
            | none => .blocked (.missing [.inputFact "inp_establishment_fixed_establishment_in_romania_operation_taxable_in_romania" []])
            | some taxRo => .value (false, false, taxRo)
    | .nonEstablishedInRomania taxRo =>
        .value (false, false, isElec && taxRo)
  Core.Verdict.bind estV fun (roTerritorialDuty, mustNotify34, anafAccessDuty37) =>
    match inp.retainsAllIssuedSelfBilledThirdPartyAndReceivedArt319_31 with
    | none => .blocked (.missing [.inputFact "inp_retains_all_issued_self_billed_third_party_and_received_art319_31" []])
    | some retainsAll =>
        match inp.ensuresAuthenticityIntegrityAndLegibilityThroughStorageHg99_2 with
        | none => .blocked (.missing [.inputFact "inp_ensures_authenticity_integrity_and_legibility_through_storage_hg99_2" []])
        | some hg99LegibOk =>
            let elecDataOkV : Verdict Bool :=
              if !isElec then .value true
              else
                match inp.electronicStorageIncludesAuthIntegrityDataHg99_2 with
                | none => .blocked (.missing [.inputFact "inp_electronic_storage_includes_auth_integrity_data_hg99_2" []])
                | some b => .value b
            Core.Verdict.bind elecDataOkV fun elecDataOk =>
              match inp.availableWithoutDelayToAuthoritiesArt319_32 with
              | none => .blocked (.missing [.inputFact "inp_available_without_delay_to_authorities_art319_32" []])
              | some availImmediate =>
                  let onlineAccessNeeded := isElec && ((roTerritorialDuty && !inp.storedInRomania) || anafAccessDuty37)
                  let onlineAccessV : Verdict Bool :=
                    if !onlineAccessNeeded then .value true
                    else
                      match inp.guaranteesOnlineAccessToAnafArt319_33_37 with
                      | none => .blocked (.missing [.inputFact "inp_guarantees_online_access_to_anaf_art319_33_37" []])
                      | some b => .value b
                  Core.Verdict.bind onlineAccessV fun onlineAccess =>
                    let foreignCountryOkV : Verdict Bool :=
                      if inp.storedInRomania then .value true
                      else
                        match inp.storageCountryHasMutualAssistanceOrArt319_37Access with
                        | none => .blocked (.missing [.inputFact "inp_storage_country_has_mutual_assistance_or_art319_37_access" []])
                        | some b => .value b
                    Core.Verdict.bind foreignCountryOkV fun foreignCountryOk =>
                      let notifyOkV : Verdict Bool :=
                        if !mustNotify34 then .value true
                        else
                          match inp.notifiedAnafOfForeignStorageLocationArt319_34 with
                          | none => .blocked (.missing [.inputFact "inp_notified_anaf_of_foreign_storage_location_art319_34" []])
                          | some b => .value b
                      Core.Verdict.bind notifyOkV fun notifyOk =>
                        let territorialOk :=
                          if !roTerritorialDuty || inp.storedInRomania then true
                          else isElec && onlineAccess
                        let access37Ok := !anafAccessDuty37 || onlineAccess
                        let compliant :=
                          retainsAll && hg99LegibOk && elecDataOk && availImmediate &&
                          foreignCountryOk && territorialOk && notifyOk && access37Ok
                        .value {
                          storageCompliant := compliant
                          classifiedAsElectronicStorageArt319_30 := isElec
                          formatConversionPermittedArt319_35 := true
                          law135_2007MandatoryArt319_35 := false
                          mustStoreInRomaniaUnlessOnlineElectronicAccessArt319_33 := roTerritorialDuty
                          mustNotifyAnafOfForeignLocationArt319_34 := mustNotify34
                          anafElectronicAccessDownloadUseMandatoryArt319_37 := anafAccessDuty37
                        }

/-! ## 7. Universal Proofs & Kernel Regression Suite -/

/-- **U1 (`Art. 319(29)`)**: Whenever full-invoice validation returns a certified value, signature and stamp are NEVER mandatory. -/
theorem art319_29_full_invoice_no_signature_or_stamp (c : Art319FullInvoiceChecklist) (r : Art319ContentOrCurrencyResult)
    (h : evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 c) = .value r) :
    r.signatureOrStampMandatoryArt319_29 = false := by
  unfold evalArt319InvoiceContentAndCurrency at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · injection h with hEq; rw [← hEq]
        · split at h
          · injection h with hEq; rw [← hEq]
          · injection h with hEq; rw [← hEq]
          · split at h
            · injection h with hEq; rw [← hEq]
            · cases h

/-- **U6 (`Art. 319(5)(b)` final sentence & `Art. 319(22)`)**: Customer self-billing is ALWAYS inconsistent with claiming
    `Art. 319(5)(b) pct. 1` / `Art. 319(22)` cross-border omission in the full-invoice checklist. -/
theorem art319_22_self_billing_blocks_checklist (c : Art319FullInvoiceChecklist)
    (hCross : c.crossBorderReverseChargeArt319_5_b_1 = true)
    (hSelf : c.isSelfBilledByBuyer = true) :
    evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 c) = .blocked (.conflict 31922 31922) := by
  unfold evalArt319InvoiceContentAndCurrency
  simp [hCross, hSelf]

/-- **U2 (`Art. 319(29)`)**: Signature and stamp are NEVER mandatory on any valid simplified invoice. -/
theorem art319_29_simplified_invoice_no_signature_or_stamp
    (c : Art319SimplifiedInvoiceChecklist) (r : Art319ContentOrCurrencyResult)
    (h : evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 c) = .value r) :
    r.signatureOrStampMandatoryArt319_29 = false := by
  unfold evalArt319InvoiceContentAndCurrency at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · injection h with hEq; rw [← hEq]
      · split at h
        · injection h with hEq; rw [← hEq]
        · split at h
          · injection h with hEq; rw [← hEq]
          · split at h
            · cases h
            · split at h
              · cases h
              · injection h with hEq; rw [← hEq]

/-- **U3 (`Art. 319(5)(b)` final sentence & `Directive 2006/112/EC Art. 219a(2)(a)(i)`)**:
    Customer self-billing ALWAYS restores place-of-supply law and disables `Art. 319(22)` cross-border omission,
    for both outbound (`otherEuMemberState`) and inbound (`inRomania`) supplies regardless of establishment/liability inputs. -/
theorem art319_5_self_billing_restores_place_of_supply_law
    (supRoOpt supSupplyMsOpt supEuOpt custLiableOpt : Option Bool) :
    evalArt319GoverningLawAndRecognition
      (.governingInvoicingLawArt319_5 false .otherEuMemberState supRoOpt supSupplyMsOpt supEuOpt custLiableOpt true) =
      .value (mkGovLawResult .memberStateOfSupply false) ∧
    evalArt319GoverningLawAndRecognition
      (.governingInvoicingLawArt319_5 false .inRomania supRoOpt supSupplyMsOpt supEuOpt custLiableOpt true) =
      .value (mkGovLawResult .romanianLawArt319 false) := by
  constructor <;> rfl

/-- **U4 (`Art. 319(14)`)**: Whenever any `Art. 319(14)` exclusion applies (and either `0 ≤ grossLei` or `isAmend = true`),
    simplified invoicing is ALWAYS prohibited regardless of amount, SME status, amending status, or ministerial orders. -/
theorem art319_14_hard_bar_universal
    (isDist isIcs isRoRc isAmend isSme : Bool) (grossLei : Rat) (fxOpt : Option Rat) (hasOrder extremeDiff : Bool)
    (hNonNegOrAmend : ¬(grossLei < 0 && !isAmend))
    (hExcl : (isDist || isIcs || isRoRc) = true) :
    evalArt319SimplifiedAndDelegatedBilling
      (.simplifiedInvoiceEligibilityArt319_12_14 isDist isIcs isRoRc isAmend isSme grossLei fxOpt hasOrder extremeDiff) =
      .value ⟨false, .simplifiedProhibitedArt319_14Exclusion, none, none, false, false⟩ := by
  unfold evalArt319SimplifiedAndDelegatedBilling
  simp [hNonNegOrAmend, hExcl]

/-- **U5 (`Art. 319(23)` & `Art. 330(1)-(2)` & `HG pct. 97(6)`)**:
    (a) Non-zero signed RON adjustments preserve exact value and require RON display (`vatInLei`).
    (b) Confirmed export/ICS/exempt/reverse-charge zero-VAT invoices (`some false`) NEVER require RON display or FX rate.
    (c) Confirmed taxable non-reverse-charge zero-net invoices (`some true`, e.g. `Art. 330(1)(b)` offsetting entries)
        without RON VAT display (`vatInLei = false`) are ALWAYS non-compliant (whether FX rate is supplied or omitted). -/
theorem art319_23_signed_ron_vat_universal (vatAmt : Rat) (vatInLei : Bool) (fx : Rat)
    (hNz : vatAmt ≠ 0) (hFxPos : ¬(fx ≤ 0)) :
    evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 false vatAmt vatInLei none none) =
      .value {
        compliant := vatInLei
        art319_22OmissionApplied := false
        supplyDateRequiredUnderArt319_20_c := false
        buyerTaxIdRequired := false
        foreignCurrencyInvoiceAllowedArt319_23 := true
        vatConvertedToLeiArt319_23 := some vatAmt
        signatureOrStampMandatoryArt319_29 := false
      } ∧
    evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 true 0 vatInLei none (some false)) =
      .value {
        compliant := true
        art319_22OmissionApplied := false
        supplyDateRequiredUnderArt319_20_c := false
        buyerTaxIdRequired := false
        foreignCurrencyInvoiceAllowedArt319_23 := true
        vatConvertedToLeiArt319_23 := some 0
        signatureOrStampMandatoryArt319_29 := false
      } ∧
    evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 true 0 false (some fx) (some true)) =
      .value {
        compliant := false
        art319_22OmissionApplied := false
        supplyDateRequiredUnderArt319_20_c := false
        buyerTaxIdRequired := false
        foreignCurrencyInvoiceAllowedArt319_23 := true
        vatConvertedToLeiArt319_23 := some 0
        signatureOrStampMandatoryArt319_29 := false
      } ∧
    evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 true 0 false none (some true)) =
      .value {
        compliant := false
        art319_22OmissionApplied := false
        supplyDateRequiredUnderArt319_20_c := false
        buyerTaxIdRequired := false
        foreignCurrencyInvoiceAllowedArt319_23 := true
        vatConvertedToLeiArt319_23 := none
        signatureOrStampMandatoryArt319_29 := false
      } := by
  have hBne : (vatAmt != 0) = true := by simp [bne, hNz]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold evalArt319InvoiceContentAndCurrency
    simp [hBne]
  · unfold evalArt319InvoiceContentAndCurrency
    simp
  · unfold evalArt319InvoiceContentAndCurrency
    simp [hFxPos]
  · unfold evalArt319InvoiceContentAndCurrency
    simp

/-- **R1 (`Art. 319(1^1), (2), (4), (5), (24), (26)-(29)` & `HG pct. 98`)**:
    - `(5)(b)` outbound & inbound self-billing carve-back (`l-otherEuMemberState-True-True`, `law-inRomania-self`), plus `(5)(d)` OSS override.
    - `(1^1)` foreign place of supply (`abroad-ok`) is outside RO e-Factura gate; domestic B2B within OUG 120/2021 scope passes.
    - `(24)` electronic non-B2B with `accept = false`: `comp120 = true` passes (`accept-True`), `comp120 = false` fails (`accept-False`), `comp120 = none` blocks on `319241` (`accept-None`).
    - `(27)` Romanian supplier (`ro-noaid`) never asks mutual assistance; non-EU third-country without mutual assistance requires `(26)(a)`/`(b)`; `HG pct. 98(9)` other safeguard passes outside `(27)`; `HG pct. 98(6)` EDI with `legibility = false` fails; omitted method blocks on `31926`. -/
theorem art319_governing_law_and_recognition_verified :
    (match evalArt319GoverningLawAndRecognition
        (.governingInvoicingLawArt319_5 false .inRomania (some false) none (some true) (some true) false),
      evalArt319GoverningLawAndRecognition
        (.governingInvoicingLawArt319_5 false .inRomania none none none none true),
      evalArt319GoverningLawAndRecognition
        (.governingInvoicingLawArt319_5 false .otherEuMemberState (some true) (some false) none (some true) true),
      evalArt319GoverningLawAndRecognition
        (.governingInvoicingLawArt319_5 true .inRomania (some true) none none none false) with
     | .value rEu, .value rInSelf, .value rOutSelf, .value rOss =>
         rEu.governingLaw == some .memberStateOfSupplierEstablishment &&
         rEu.art319_22CrossBorderOmissionEligible == true &&
         rInSelf.governingLaw == some .romanianLawArt319 &&
         rOutSelf.governingLaw == some .memberStateOfSupply &&
         rOutSelf.art319_22CrossBorderOmissionEligible == false &&
         rOss.governingLaw == some .memberStateOfSpecialSchemeRegistration
     | _, _, _, _ => false) = true ∧
    (match evalArt319GoverningLawAndRecognition
        (.documentAndElectronicStatusArt319_1_to_4_24_to_29 false none (some true) true true false
          (some true) none (some true) (some true) none none (some true) none
          (some .managementControlsAuditTrailArt319_25) (some true)),
      evalArt319GoverningLawAndRecognition
        (.documentAndElectronicStatusArt319_1_to_4_24_to_29 false none (some true) true true true
          (some false) (some false) (some false) (some false) none (some true) (some false) (some true)
          (some .otherAdequateSafeguardOutsideArt319_27Hg98_9) (some true)),
      evalArt319GoverningLawAndRecognition
        (.documentAndElectronicStatusArt319_1_to_4_24_to_29 false none (some true) true true true
          (some false) (some false) (some false) (some false) none (some false) (some false) (some true)
          (some .managementControlsAuditTrailArt319_25) (some true)),
      evalArt319GoverningLawAndRecognition
        (.documentAndElectronicStatusArt319_1_to_4_24_to_29 false none (some true) true true true
          (some false) (some false) (some false) (some false) none none (some false) (some true)
          (some .managementControlsAuditTrailArt319_25) (some true)),
      evalArt319GoverningLawAndRecognition
        (.documentAndElectronicStatusArt319_1_to_4_24_to_29 false none (some true) true true true
          (some true) none (some false) (some false) none none (some true) none
          (some .managementControlsAuditTrailArt319_25) (some true)),
      evalArt319GoverningLawAndRecognition
        (.documentAndElectronicStatusArt319_1_to_4_24_to_29 false none (some true) true true true
          (some true) none (some false) (some false) none none (some true) none
          (some .qualifyingEdiAgreementArt319_26_b) (some false)),
      evalArt319GoverningLawAndRecognition
        (.documentAndElectronicStatusArt319_1_to_4_24_to_29 false none (some true) true true true
          (some true) none (some false) (some false) none none (some true) none
          none (some true)),
      -- PaperOug: domestic B2B claiming OUG 120/2021 compliance while non-electronic -> conflict 319013!
      evalArt319GoverningLawAndRecognition
        (.documentAndElectronicStatusArt319_1_to_4_24_to_29 false none (some true) false false true
          (some true) none (some true) (some true) (some true) (some true) (some false) none
          (some .managementControlsAuditTrailArt319_25) (some true)),
      -- AllOugUnknown: known out-of-scope of OUG 120/2021 settles without asking 31901 party questions!
      evalArt319GoverningLawAndRecognition
        (.documentAndElectronicStatusArt319_1_to_4_24_to_29 false none (some true) false false true
          none none none none (some false) none none none
          (some .managementControlsAuditTrailArt319_25) (some true)) with
     | .value rAbroad, .value rAccT, .value rAccF,
       .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_complies_with_oug120_2021_ro_e_factura" []]),
       .value rRoNoAid, .value rEdiNoLeg,
       .blocked (.missing [.inputFact "scenario_document_and_electronic_status_art319_1_to_4_24_to_29_auth_integrity_method" []]),
       .blocked (.conflict 319013 319013), .value rAllOut =>
         rAbroad.roEFacturaRecognitionGateAppliesArt319_1_1 == some false && rAbroad.qualifiesAsInvoiceLegalRegime == some true &&
         rAccT.electronicAcceptanceRequirementMetArt319_24 == some true && rAccT.qualifiesAsInvoiceLegalRegime == some true &&
         rAccF.electronicAcceptanceRequirementMetArt319_24 == some false && rAccF.qualifiesAsInvoiceLegalRegime == some false &&
         rRoNoAid.nonMutualAssistanceTechMandatoryArt319_27 == false && rRoNoAid.qualifiesAsInvoiceLegalRegime == some true &&
         rEdiNoLeg.legibilityRequirementMetHg98_6 == some false && rEdiNoLeg.qualifiesAsInvoiceLegalRegime == some false &&
         rAllOut.roEFacturaRecognitionGateAppliesArt319_1_1 == some false && rAllOut.qualifiesAsInvoiceLegalRegime == some true
     | _, _, _, _, _, _, _, _, _ => false) = true := by
  decide +kernel

/-- **R2 (`Art. 319(3), (6)-(11), (15)-(16)`, `Art. 330(2)-(2^1)`, `HG pct. 92-95` & `CPF Art. 75`)**:
    - `319(7)` & `(11)`: Exempt without deduction + voluntary option.
    - `HG pct. 95(1)`: ICS advance has no mandatory invoice.
    - `319(10)(c)` & `HG pct. 93`: `Anon-vol-True` keeps periodic summary requirement when no simplified/full invoice confirmed issued; `Anon-None-True` settles mandatory immediately on buyer request without asking individual status.
    - `319(10)(d)`: 27 kW non-contracted buyer (`kw-27-False`) is mandatory; 27 kW contracted supplier is exempt unless requested; 28 kW rolls `2026-08-15` Sat -> `2026-08-17` Mon.
    - `HG pct. 95(5)`: Qualifying expense recharge waives the `Art. 319(16)` 15th-day deadline.
    - `319(3)` & `HG pct. 92(1)` & `Art. 330(2^1)`: Late supplier correction (`2026-02-17 > 2026-02-16`) keeps beneficiary self-billing mandatory and bars duplicate adjustment; timely correction waives it; indirect discount uses `Art. 330(2^1)`.
    - `319(9)` & `HG pct. 92(6)-(7)`: Qualifying foreign transfer document removes fresh self-invoice duty on assimilated ICA. -/
theorem art319_issuance_and_deadlines_verified :
    (match evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .advanceForIntraCommunitySupplyHg95_1 none .none none false none 2026 7 false),
      -- P2-4: opt11=true, already=false, optedSimpl=none -> asks 319104; opt11=true, already=false, optedSimpl=some false -> summary required!
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) (.b2cAnonymousNatureArt319_10_c (some true)) (some false) true (some true) 2026 7 false (some false) false),
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) (.b2cAnonymousNatureArt319_10_c (some true)) (some false) true (some true) 2026 7 false none false),
      -- Nonblocking #2: opt11=false, already=true, optedSimpl=none -> resolves directly (summary required, no 319104 ask)!
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) (.b2cAnonymousNatureArt319_10_c (some true)) (some false) false none 2026 7 true none false),
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) (.b2cAnonymousNatureArt319_10_c none) (some true) false none 2026 7 false none false),
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) (.prosumerElectricityIndividualArt319_10_d false 27 (some false)) (some false) false none 2026 7 false),
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) (.prosumerElectricityIndividualArt319_10_d false 27 (some true)) (some false) false none 2026 7 false),
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) .none none false none 2026 7 false none true),
      -- SummaryFullOnly / hg93-11F: opt11=true, already=true, optedSimpl=some false -> summary STILL required (HG 93)!
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) (.b2cAnonymousNatureArt319_10_c (some true)) (some false) true (some true) 2026 7 true (some false) false),
      -- SummarySimple: opt11=true, already=true, optedSimpl=some true -> summary waived AND HG 94(1) content duty preserved!
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) (.b2cAnonymousNatureArt319_10_c (some true)) (some false) true (some true) 2026 7 true (some true) false),
      -- hg93-10T: opt11=false, already=true, optedSimpl=some true -> conflict 319104!
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) (.b2cAnonymousNatureArt319_10_c (some true)) (some false) false none 2026 7 true (some true) false),
      -- ActiveSummaryFull: opt11=true, already=true, optedSimpl=none -> asks 319104 specifically!
      evalArt319IssuanceObligationAndDeadlines
        (.supplyOrAdvanceArt319_6_7_10_11 .ordinarySupplyArt319_6_a (some false) (.b2cAnonymousNatureArt319_10_c (some true)) (some false) true (some true) 2026 7 true none false) with
     | .value rIcsAdv, .value rAnonVol,
       .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_opted_to_issue_qualifying_simplified_invoices_art319_12_a_hg93" []]),
       .value rNoOptIssued, .value rAnonReq, .value rKwOther, .value rKwSup, .value rRech,
       .value rFullOnly, .value rSimpleOk, .blocked (.conflict 319104 319104),
       .blocked (.missing [.inputFact "scenario_supply_or_advance_art319_6_7_10_11_opted_to_issue_qualifying_simplified_invoices_art319_12_a_hg93" []]) =>
         rIcsAdv.invoiceMandatory == false && rIcsAdv.basis == .exemptNoObligationHg95_1AdvanceForIcs &&
         rAnonVol.basis == .optionalInvoiceElectedArt319_11 && rAnonVol.periodicSummaryDocumentRequiredIfNoSimplifiedHg93 == true &&
         rNoOptIssued.basis == .exemptNoObligationArt319_10UnlessRequested && rNoOptIssued.periodicSummaryDocumentRequiredIfNoSimplifiedHg93 == true &&
         rAnonReq.invoiceMandatory == true && rAnonReq.effectiveDeadlineDay == some (ymd 2026 8 17) &&
         rKwOther.invoiceMandatory == true &&
         rKwSup.invoiceMandatory == false &&
         rRech.invoiceMandatory == true && rRech.art319_16DeadlineWaivedForExpenseRechargeHg95_5 == true && rRech.effectiveDeadlineDay == none &&
         rFullOnly.periodicSummaryDocumentRequiredIfNoSimplifiedHg93 == true && rFullOnly.voluntaryInvoiceMustMeetArt319_20_21Hg94_1 == true &&
         rSimpleOk.periodicSummaryDocumentRequiredIfNoSimplifiedHg93 == false && rSimpleOk.voluntaryInvoiceMustMeetArt319_20_21Hg94_1 == true
     | _, _, _, _, _, _, _, _, _, _, _, _ => false) = true ∧
    (match evalArt319IssuanceObligationAndDeadlines
        (.adjustmentSelfInvoiceArt319_3 (some true) false (some true) (some (ymd 2026 2 17)) 2026 1 none none),
      evalArt319IssuanceObligationAndDeadlines
        (.adjustmentSelfInvoiceArt319_3 (some true) false (some true) (some (ymd 2026 2 17)) 2026 1 none (some true)),
      evalArt319IssuanceObligationAndDeadlines
        (.adjustmentSelfInvoiceArt319_3 (some true) false (some true) (some (ymd 2026 2 16)) 2026 1 none none),
      -- P1-3: timely supplier correction with priorSelfInvoiceIssued=some true STILL enforces noSecondAdjustmentReferencePriorSelfInvoiceHG92_1!
      evalArt319IssuanceObligationAndDeadlines
        (.adjustmentSelfInvoiceArt319_3 (some true) false (some true) (some (ymd 2026 2 10)) 2026 1 none (some true)),
      -- Month-end Jan 31 correction cannot predate any Jan 2026 event -> timely without asking eventDay!
      evalArt319IssuanceObligationAndDeadlines
        (.adjustmentSelfInvoiceArt319_3 (some true) false (some true) (some (ymd 2026 1 31)) 2026 1 none none),
      -- Pre-event December 2025 correction for Jan 2026 event -> conflict 319033!
      evalArt319IssuanceObligationAndDeadlines
        (.adjustmentSelfInvoiceArt319_3 (some true) false (some true) (some (ymd 2025 12 31)) 2026 1 none none),
      -- Same-month Jan 15 correction without eventDay -> asks 319033!
      evalArt319IssuanceObligationAndDeadlines
        (.adjustmentSelfInvoiceArt319_3 (some true) false (some true) (some (ymd 2026 1 15)) 2026 1 none none),
      evalArt319IssuanceObligationAndDeadlines
        (.adjustmentSelfInvoiceArt319_3 (some true) true none none 2026 1),
      evalArt319IssuanceObligationAndDeadlines
        (.transferOrAssimilatedIcaSelfInvoiceArt319_9 false true (some true) (some true) 2026 7),
      evalArt319IssuanceObligationAndDeadlines
        (.transferOrAssimilatedIcaSelfInvoiceArt319_9 false true (some true) (some false) 2026 7) with
     | .value rLateUnest, .value rLateConfirmed, .value rTimely, .value rTimelyDup, .value rJan31, .blocked (.conflict 319033 319033),
       .blocked (.missing [.inputFact "scenario_adjustment_self_invoice_art319_3_event_or_discount_benefit_date" []]),
       .value rIndir, .value rForDoc, .value rAssimFresh =>
         rLateUnest.invoiceMandatory == true &&
         rLateUnest.duplicateInputVatAdjustmentStatusHg92_1 == .unestablishedRequiresPriorSelfInvoiceAndSameAmountReceiptHg92_1 &&
         rLateUnest.effectiveDeadlineDay == some (ymd 2026 2 16) &&
         rLateConfirmed.duplicateInputVatAdjustmentStatusHg92_1 == .noSecondAdjustmentReferencePriorSelfInvoiceHg92_1 &&
         rTimely.invoiceMandatory == false && rTimely.basis == .exemptNoObligationTimelySupplierCorrectionHg92_1 &&
         rTimely.duplicateInputVatAdjustmentStatusHg92_1 == .unestablishedRequiresPriorSelfInvoiceAndSameAmountReceiptHg92_1 &&
         rTimelyDup.invoiceMandatory == false && rTimelyDup.basis == .exemptNoObligationTimelySupplierCorrectionHg92_1 &&
         rTimelyDup.duplicateInputVatAdjustmentStatusHg92_1 == .noSecondAdjustmentReferencePriorSelfInvoiceHg92_1 &&
         rJan31.invoiceMandatory == false && rJan31.basis == .exemptNoObligationTimelySupplierCorrectionHg92_1 &&
         rIndir.invoiceMandatory == false && rIndir.basis == .exemptNoObligationArt330_2_1IndirectDiscountSummaryDoc &&
         rForDoc.invoiceMandatory == false && rForDoc.basis == .exemptNoFreshSelfInvoiceForeignTransferDocQualifiesHg92_7 &&
         rAssimFresh.invoiceMandatory == true && rAssimFresh.effectiveDeadlineDay == some (ymd 2026 8 17)
     | _, _, _, _, _, _, _, _, _, _ => false) = true := by
  decide +kernel

/-- **R3 (`Art. 319(12)-(14), (18)-(19), (20)-(23)` & `Arts. 310(10)(b), 311(8), 312(12), 331(3)` & `HG pct. 95(6), 96-97`)**:
    - `(12)-(14)`: Exact EUR 100 passes; negative credit amendment (`s-negative-no`) passes; `(14)` ICS bar blocks even negative amendments.
    - `(18)-(19)`: Permitted customer self-billing passes; `enforce-False-True`, `enforce-True-False`, and `forced-False` all fail!
    - `(20)+(22)+(23)`: `rc-False`, `travel-False`, `margin-False`, `exempt-False`, `sme-False` pass when collected VAT is omitted and fail when shown; `cross-falseRc` blocks with conflict `31922`; `dom-date-earlierOnly` summary invoice waives `(20)(c)`; `cur--20-5.0975` converts to `-101.95` lei; `cur-20-None` blocks on `319230`. -/
theorem art319_simplified_delegated_and_content_verified :
    (match evalArt319SimplifiedAndDelegatedBilling
        (.simplifiedInvoiceEligibilityArt319_12_14 false false false true false (-100) none false false),
      evalArt319SimplifiedAndDelegatedBilling
        (.simplifiedInvoiceEligibilityArt319_12_14 false true false true false (-100) none false false),
      evalArt319SimplifiedAndDelegatedBilling
        (.customerSelfBillingArt319_18 (some true) (some true) (some true) (some true) (some true) (some true)),
      evalArt319SimplifiedAndDelegatedBilling
        (.thirdPartyBillingArt319_19 true (some true) none (some false) (some true) none (some true) (some true)),
      evalArt319SimplifiedAndDelegatedBilling
        (.thirdPartyBillingArt319_19 true (some true) none (some true) (some false) none (some true) none),
      -- ForceContentMissing / simplified-only: elemOpt = some true, full20Opt = none -> blocks 319191; full20Opt = some false -> fails!
      evalArt319SimplifiedAndDelegatedBilling
        (.thirdPartyBillingArt319_19 true (some true) none (some true) (some true) none (some true) none),
      evalArt319SimplifiedAndDelegatedBilling
        (.thirdPartyBillingArt319_19 true (some true) none (some true) (some true) none (some true) (some false)),
      evalArt319SimplifiedAndDelegatedBilling
        (.thirdPartyBillingArt319_19 true (some true) none (some true) none none (some true) (some true)),
      evalArt319SimplifiedAndDelegatedBilling
        (.thirdPartyBillingArt319_19 true (some false) none (some true) (some true) none (some true) (some true)) with
     | .value rNegAmend, .value rNegBar, .value rSelfOk, .value rEnfF1, .value rEnfF2,
       .blocked (.missing [.inputFact "scenario_third_party_billing_art319_19_contains_full_art319_20_elements_hg96_10" []]), .value rEnfSimpOnly, .value rEnfFullOk, .value rForcedNoMut =>
         rNegAmend.permitted == true && rNegAmend.basis == .simplifiedAllowedArt319_12_bAmendingDoc &&
         rNegBar.permitted == false && rNegBar.basis == .simplifiedProhibitedArt319_14Exclusion &&
         rSelfOk.permitted == true && rSelfOk.supplierRetainsOwnInvoicingRightHg96_2 == true &&
         rEnfF1.permitted == false && rEnfF1.forcedExecutionStatutoryInvoicingDutyHg96_5 == true &&
         rEnfF2.permitted == false &&
         rEnfSimpOnly.permitted == false && rEnfSimpOnly.forcedExecutionStatutoryInvoicingDutyHg96_5 == true &&
         rEnfFullOk.permitted == true && rEnfFullOk.forcedExecutionStatutoryInvoicingDutyHg96_5 == true &&
         rForcedNoMut.permitted == false && rForcedNoMut.basis == .thirdPartyBillingProhibitedNoMutualAssistanceArt319_19
     | _, _, _, _, _, _, _, _, _ => false) = true ∧
    (let baseOk : Art319FullInvoiceChecklist := {
        hasUniqueSequentialNumber := true
        hasIssueDate := true
        supplyOrAdvanceStrictlyBeforeIssueDate := false
        hasSupplyOrAdvanceDate := false
        hasSupplierNameAddressAndTaxId := true
        hasBuyerNameAndAddress := true
        isSupplyOfGoods := false
        hasDescriptionOfGoodsOrServices := true
        hasTaxableBaseUnitPriceAndDiscounts := true
        hasVatRateIndicated := false
        hasVatCollectedInLeiShown := false
      }
     match evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isCustomerLiableReverseCharge := true, hasMentionReverseCharge := true }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isCustomerLiableReverseCharge := true, hasMentionReverseCharge := true, hasVatCollectedInLeiShown := true }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isTravelAgencyMarginScheme := true, hasMentionTravelAgencyMargin := true }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isArt312SecondHandArtAntiqueMarginScheme := true, hasMentionArt312Margin := true }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isSmallEnterpriseExemptionArt310_10_b := true, hasExemptionReference := true }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with crossBorderReverseChargeArt319_5_b_1 := true, hasSubstituteTaxableValueByQtyNatureArt319_22 := true, isCustomerLiableReverseCharge := false }),
       -- cross-selfBilled: self-billing + Art. 319(5)(b) pct. 1 -> conflict 31922!
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with crossBorderReverseChargeArt319_5_b_1 := true, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := true, isSelfBilledByBuyer := true, hasMentionSelfInvoice := true, hasSubstituteTaxableValueByQtyNatureArt319_22 := true, hasTaxableBaseUnitPriceAndDiscounts := false }),
       -- NonSelfEquivalent: non-self-billed Art. 319(5)(b) pct. 1 -> compliant + omission applied!
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with crossBorderReverseChargeArt319_5_b_1 := true, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := true, isSelfBilledByBuyer := false, hasSubstituteTaxableValueByQtyNatureArt319_22 := true, hasTaxableBaseUnitPriceAndDiscounts := false }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with supplyOrAdvanceStrictlyBeforeIssueDate := true, isSummaryInvoiceArt319_17Hg95_6 := true, hasSupplyOrAdvanceDate := false, hasVatRateIndicated := true, hasVatCollectedInLeiShown := true }),
       -- P1-1: mixed-taxableAndReverse (pass with restricted=some false), full-rc-1111 (fail with restricted=some true),
       -- omitted restricted (blocks 319201), mix22-101 (fail: Art. 319(22) cannot waive ordinary (20)(i) on normal lines!),
       -- mixed-taxableAndReverse-noTax (fail), mixed-taxableAndExempt (pass)!
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isCustomerLiableReverseCharge := true, hasMentionReverseCharge := true, includesNormallyTaxedLinesHg109_19 := true, hasVatRateIndicated := true, hasVatCollectedInLeiShown := true, hasVatCollectedShownOnRestrictedLines := some false }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isCustomerLiableReverseCharge := true, hasMentionReverseCharge := true, includesNormallyTaxedLinesHg109_19 := true, hasVatRateIndicated := true, hasVatCollectedInLeiShown := true, hasVatCollectedShownOnRestrictedLines := some true }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isCustomerLiableReverseCharge := true, hasMentionReverseCharge := true, includesNormallyTaxedLinesHg109_19 := true, hasVatRateIndicated := true, hasVatCollectedInLeiShown := true, hasVatCollectedShownOnRestrictedLines := none }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with crossBorderReverseChargeArt319_5_b_1 := true, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := true, includesNormallyTaxedLinesHg109_19 := true, hasTaxableBaseUnitPriceAndDiscounts := false, hasSubstituteTaxableValueByQtyNatureArt319_22 := true, hasVatRateIndicated := true, hasVatCollectedInLeiShown := true, hasVatCollectedShownOnRestrictedLines := some false }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isCustomerLiableReverseCharge := true, hasMentionReverseCharge := true, includesNormallyTaxedLinesHg109_19 := true, hasVatRateIndicated := false, hasVatCollectedInLeiShown := false }),
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isExemptSupply := true, hasExemptionReference := true, includesNormallyTaxedLinesHg109_19 := true, hasVatRateIndicated := true, hasVatCollectedInLeiShown := true, hasVatCollectedShownOnRestrictedLines := some false }),
       -- P2-5: rc-rateTrue-noTax passes when VAT amount is NOT shown!
       evalArt319InvoiceContentAndCurrency (.fullInvoiceArt319_20_and_22 { baseOk with isCustomerLiableReverseCharge := true, hasMentionReverseCharge := true, hasVatRateIndicated := true, hasVatCollectedInLeiShown := false }),
       -- P2 (simplified): SME (pass), sl-011x0 / simp-rc-011 (calcInfo=true, collected=false, mention=true -> pass!),
       -- sl-001x0 (pure RC with wording but NO calc info -> fail!), simp-rc-001 missing mention (fail!),
       -- omitted mention WITH calc info (blocks 319211!), omitted mention WITHOUT calc info (decisive fail!),
       -- simp-rc-111 showing collected VAT (fail!), ordinary without VAT/calc (fail!),
       -- sl-10101 (mixed RC+ordinary without RC calc info -> fail!), sl-11101 (mixed RC+ordinary with RC calc info -> pass!),
       -- simplified mixed with restricted VAT shown (fail!) & omitted restricted VAT with calc info (blocks 319212!).
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := false, isSmallEnterpriseExemptionArt310_10_b := true }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := false, hasVatCalculationInfoShown := true, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := some true, buyerIsTaxableOrNonTaxableLegalPerson := true, hasBuyerVatOrTaxId := true }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := false, hasVatCalculationInfoShown := false, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := some true, buyerIsTaxableOrNonTaxableLegalPerson := true, hasBuyerVatOrTaxId := true }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := false, hasVatCalculationInfoShown := true, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := some false, buyerIsTaxableOrNonTaxableLegalPerson := true, hasBuyerVatOrTaxId := true }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := false, hasVatCalculationInfoShown := true, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := none, buyerIsTaxableOrNonTaxableLegalPerson := true, hasBuyerVatOrTaxId := true }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := false, hasVatCalculationInfoShown := false, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := none, buyerIsTaxableOrNonTaxableLegalPerson := true, hasBuyerVatOrTaxId := true }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := true, hasVatCalculationInfoShown := true, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := some true }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := false, hasVatCalculationInfoShown := false }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := true, hasVatCalculationInfoShown := false, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := some true, includesNormallyTaxedLinesHg109_19 := true, hasVatCollectedShownOnRestrictedLines := some false }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := true, hasVatCalculationInfoShown := true, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := some true, includesNormallyTaxedLinesHg109_19 := true, hasVatCollectedShownOnRestrictedLines := some false }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := true, hasVatCalculationInfoShown := true, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := some true, includesNormallyTaxedLinesHg109_19 := true, hasVatCollectedShownOnRestrictedLines := some true }),
       evalArt319InvoiceContentAndCurrency (.simplifiedInvoiceArt319_21 { hasIssueDate := true, hasSupplierIdentification := true, hasGoodsOrServicesType := true, hasVatCollectedShown := true, hasVatCalculationInfoShown := true, isCustomerLiableReverseCharge := true, hasMentionReverseCharge := some true, includesNormallyTaxedLinesHg109_19 := true, hasVatCollectedShownOnRestrictedLines := none }),
       -- P1-2 (currency): confirmed export/RC zero VAT passes without FX/lei; money-1-0-True-0-5.03 & money-1-0-True-0-None fail;
       -- unspecified zero-net with lei=false blocks 319232; non-zero VAT with taxableNoRc=false conflicts 319231; signed credit converts!
       evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 true 0 false none (some false)),
       evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 true 0 false (some (503 / 100)) (some true)),
       evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 true 0 false none (some true)),
       evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 true 0 false (some 5) none),
       evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 true 20 true (some 5) (some false)),
       evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 true (-20) true (some (50975 / 10000)) none),
       evalArt319InvoiceContentAndCurrency (.currencyAndVatInLeiArt319_23 true 20 true none none) with
     | .value rRcOk, .value rRcBad, .value rTravOk, .value rMargOk, .value rSmeOk,
       .blocked (.conflict 31922 31922), .blocked (.conflict 31922 31922), .value rNonSelfOk,
       .value rSumDate, .value rMixRcOk, .value rMixRcBothVat,
       .blocked (.missing [.inputFact "scenario_full_invoice_art319_20_and_22_c_has_vat_collected_shown_on_restricted_lines" []]),
       .value rMix22Fail, .value rMixRcNoTax, .value rMixExOk,
       .value rRcRateNoTax, .value rSimpSme, .value rSimpRc011, .value rSl001x0, .value rSimpRcNoMention,
       .blocked (.missing [.inputFact "scenario_simplified_invoice_art319_21_c_has_mention_reverse_charge" []]),
       .value rSimpRcNoCalcDecisive, .value rSimpRc111, .value rSimpNormFail, .value rSl10101, .value rSl11101, .value rSimpMixBad,
       .blocked (.missing [.inputFact "scenario_simplified_invoice_art319_21_c_has_vat_collected_shown_on_restricted_lines" []]),
       .value rFx0Rc, .value rMoney503, .value rMoneyNone,
       .blocked (.missing [.inputFact "scenario_currency_and_vat_in_lei_art319_23_is_taxable_without_reverse_charge_hg97_6" []]),
       .blocked (.conflict 319231 319231), .value rNegFx,
       .blocked (.missing [.inputFact "scenario_currency_and_vat_in_lei_art319_23_art290_exchange_rate_to_ron" []]) =>
         rRcOk.compliant == true && rRcBad.compliant == false &&
         rTravOk.compliant == true && rMargOk.compliant == true && rSmeOk.compliant == true &&
         rNonSelfOk.compliant == true && rNonSelfOk.art319_22OmissionApplied == true &&
         rSumDate.compliant == true && rSumDate.supplyDateRequiredUnderArt319_20_c == false &&
         rMixRcOk.compliant == true && rMixRcBothVat.compliant == false &&
         rMix22Fail.compliant == false && rMix22Fail.art319_22OmissionApplied == false &&
         rMixRcNoTax.compliant == false && rMixExOk.compliant == true &&
         rRcRateNoTax.compliant == true &&
         rSimpSme.compliant == true && rSimpRc011.compliant == true &&
         rSl001x0.compliant == false && rSimpRcNoMention.compliant == false &&
         rSimpRcNoCalcDecisive.compliant == false && rSimpRc111.compliant == false &&
         rSimpNormFail.compliant == false && rSl10101.compliant == false &&
         rSl11101.compliant == true && rSimpMixBad.compliant == false &&
         rFx0Rc.compliant == true && rFx0Rc.vatConvertedToLeiArt319_23 == some 0 &&
         rMoney503.compliant == false && rMoneyNone.compliant == false && rMoneyNone.vatConvertedToLeiArt319_23 == none &&
         rNegFx.compliant == true && rNegFx.vatConvertedToLeiArt319_23 == some (-10195 / 100)
     | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false) = true := by
  decide +kernel

/-- **R4 (`Art. 319(30)-(35), (37)`, `Art. 266(2)(c)` & `HG pct. 99`)**:
    - Non-participating active RO FE with foreign electronic storage & RO-taxable supply (`feFalseTrue-noaccess`) and no online access:
      treated as non-established under `Art. 266(2)(c)` -> `mustNotify34 = false`, `anafAccessDuty37 = true`, `storageCompliant = false`!
    - Non-established & NOT taxable in Romania (`nonFalse-qaccess`) with omitted online access: succeeds without asking irrelevant access!
    - Domestic seat with omitted immediate availability (`seat-roq`): blocks specifically on `31932` (never asking foreign jurisdiction `319321`)!
    - `HG pct. 99(2)` legibility failure makes storage non-compliant. -/
theorem art319_storage_and_access_verified :
    (match evalArt319StorageAccessAndNotification {
        establishment := .fixedEstablishmentInRomania false true (some true)
        originalIssuedOrReceivedAsPaper := false
        storageFormat := .electronicProcessingViaElectromagneticMeansArt319_30
        retainsAllIssuedSelfBilledThirdPartyAndReceivedArt319_31 := some true
        ensuresAuthenticityIntegrityAndLegibilityThroughStorageHg99_2 := some true
        electronicStorageIncludesAuthIntegrityDataHg99_2 := some true
        storedInRomania := false
        storageCountryHasMutualAssistanceOrArt319_37Access := some true
        availableWithoutDelayToAuthoritiesArt319_32 := some true
        guaranteesOnlineAccessToAnafArt319_33_37 := some false
        notifiedAnafOfForeignStorageLocationArt319_34 := none
      },
      evalArt319StorageAccessAndNotification {
        establishment := .nonEstablishedInRomania false
        originalIssuedOrReceivedAsPaper := false
        storageFormat := .electronicProcessingViaElectromagneticMeansArt319_30
        retainsAllIssuedSelfBilledThirdPartyAndReceivedArt319_31 := some true
        ensuresAuthenticityIntegrityAndLegibilityThroughStorageHg99_2 := some true
        electronicStorageIncludesAuthIntegrityDataHg99_2 := some true
        storedInRomania := false
        storageCountryHasMutualAssistanceOrArt319_37Access := some true
        availableWithoutDelayToAuthoritiesArt319_32 := some true
        guaranteesOnlineAccessToAnafArt319_33_37 := none
        notifiedAnafOfForeignStorageLocationArt319_34 := none
      },
      evalArt319StorageAccessAndNotification {
        establishment := .businessSeatInRomania
        originalIssuedOrReceivedAsPaper := true
        storageFormat := .paper
        retainsAllIssuedSelfBilledThirdPartyAndReceivedArt319_31 := some true
        ensuresAuthenticityIntegrityAndLegibilityThroughStorageHg99_2 := some true
        electronicStorageIncludesAuthIntegrityDataHg99_2 := none
        storedInRomania := true
        storageCountryHasMutualAssistanceOrArt319_37Access := none
        availableWithoutDelayToAuthoritiesArt319_32 := none
        guaranteesOnlineAccessToAnafArt319_33_37 := none
        notifiedAnafOfForeignStorageLocationArt319_34 := none
      },
      evalArt319StorageAccessAndNotification {
        establishment := .businessSeatInRomania
        originalIssuedOrReceivedAsPaper := false
        storageFormat := .electronicProcessingViaElectromagneticMeansArt319_30
        retainsAllIssuedSelfBilledThirdPartyAndReceivedArt319_31 := some true
        ensuresAuthenticityIntegrityAndLegibilityThroughStorageHg99_2 := some false
        electronicStorageIncludesAuthIntegrityDataHg99_2 := some true
        storedInRomania := true
        storageCountryHasMutualAssistanceOrArt319_37Access := none
        availableWithoutDelayToAuthoritiesArt319_32 := some true
        guaranteesOnlineAccessToAnafArt319_33_37 := none
        notifiedAnafOfForeignStorageLocationArt319_34 := none
      } with
     | .value rFeNonPart, .value rNonFalse, .blocked (.missing [.inputFact "inp_available_without_delay_to_authorities_art319_32" []]), .value rNoLeg =>
         rFeNonPart.storageCompliant == false && rFeNonPart.mustNotifyAnafOfForeignLocationArt319_34 == false &&
         rFeNonPart.anafElectronicAccessDownloadUseMandatoryArt319_37 == true &&
         rNonFalse.storageCompliant == true && rNonFalse.anafElectronicAccessDownloadUseMandatoryArt319_37 == false &&
         rNoLeg.storageCompliant == false
     | _, _, _, _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art319
