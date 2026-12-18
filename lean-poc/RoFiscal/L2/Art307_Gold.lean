-- ABOUTME: Full formalization of Romanian Fiscal Code Art. 307(1)-(7) VAT person-liable rules.
-- ABOUTME: Covers Art. 266(2) establishment, Art. 310^2 reconciliation, Art. 268(8)(b) triangulation, Art. 295/HG 66 exit, OSS/IOSS, and HG 89 fiscal representation.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.L2.TitleVII_Gold
import RoFiscal.L2.VatResidual_Gold

namespace RoFiscal.L2.Art307_Gold

open RoFiscal.Core RoFiscal.L2.TitleVII_Gold RoFiscal.L2.VatResidual_Gold

/-- Maximum intrinsic value of a consignment under IOSS (`Art. 315^2(1)`): `EUR 150 = 15,000 euro-cents`. -/
def iossIntrinsicCeilingEurCents : Nat := 15000

/-- Effective date of `Art. 310^2` (OG 22/2025, MO 806/29.08.2025): `2025-09-01`. -/
private def art310s2EffectiveDay : Day := ymd 2025 9 1

/-- Supplier establishment status under `Art. 266(2)(a)-(c)`, `Art. 310^2(1)`, `Art. 314(1)(a)`,
    `Art. 315(1)(a)`, `Art. 315^2(2)`, `HG 1/2016 Titlul VII pct. 81(1)`, and `pct. 89(7)`.
    Explicitly separates:
    - Economic seat (`Romania`, `another EU Member State`, or `third country`),
    - Presence of a Romanian fixed establishment vs its participation in THIS supply
      (needed for `Art. 266(2)(b)-(c)`, `Art. 315(1)(a)`, and `HG 89(7)` relinquishment),
    - Presence of a fixed establishment in another EU Member State for non-EU-seated suppliers
      (needed for `Art. 315(1)(a)` Union OSS, `Art. 314(1)(a)` Non-Union OSS exclusion, and `Art. 315^2(2)(a)` IOSS). -/
inductive SupplierEstablishment307 where
  | seatInRomania
  | euSeatWithParticipatingRoFe
  | euSeatWithNonParticipatingRoFe
  | euSeatNoRoFe
  | nonEuSeatWithParticipatingRoFe
  | nonEuSeatWithNonParticipatingRoFe
  | nonEuSeatWithOtherEuFeNoRoFe
  | nonEuSeatNoEuFe
deriving DecidableEq, Repr

/-- Whether the supplier is considered established in Romania for THIS supply (`Art. 266(2)(a)-(c)` & `HG 81(1)`). -/
def SupplierEstablishment307.establishedInRoForSupply : SupplierEstablishment307 → Bool
  | .seatInRomania | .euSeatWithParticipatingRoFe | .nonEuSeatWithParticipatingRoFe => true
  | .euSeatWithNonParticipatingRoFe | .euSeatNoRoFe
  | .nonEuSeatWithNonParticipatingRoFe | .nonEuSeatWithOtherEuFeNoRoFe | .nonEuSeatNoEuFe => false

/-- Whether the supplier has ANY economic seat or fixed establishment in Romania,
    even if uninvolved in this supply (`Art. 315(1)(a)` & `HG 1/2016 pct. 89(7)`). -/
def SupplierEstablishment307.hasAnyRoEstablishment : SupplierEstablishment307 → Bool
  | .seatInRomania
  | .euSeatWithParticipatingRoFe | .euSeatWithNonParticipatingRoFe
  | .nonEuSeatWithParticipatingRoFe | .nonEuSeatWithNonParticipatingRoFe => true
  | .euSeatNoRoFe | .nonEuSeatWithOtherEuFeNoRoFe | .nonEuSeatNoEuFe => false

/-- Whether the supplier has a Romanian fixed establishment (participating or non-participating),
    triggering fiscal representative relinquishment under `HG 1/2016 pct. 89(7)`. -/
def SupplierEstablishment307.hasRoFixedEstablishment : SupplierEstablishment307 → Bool
  | .euSeatWithParticipatingRoFe | .euSeatWithNonParticipatingRoFe
  | .nonEuSeatWithParticipatingRoFe | .nonEuSeatWithNonParticipatingRoFe => true
  | .seatInRomania | .euSeatNoRoFe | .nonEuSeatWithOtherEuFeNoRoFe | .nonEuSeatNoEuFe => false

/-- Whether the supplier is established in the European Union via seat or fixed establishment
    (`Art. 307(7)(a)`, `Art. 314(1)(a)`, `Art. 315(1)(a)`, `Art. 315^2(2)(a)`). -/
def SupplierEstablishment307.establishedInEu : SupplierEstablishment307 → Bool
  | .nonEuSeatNoEuFe => false
  | _ => true

/-- Whether the supplier's seat of economic activity is in another EU Member State (`Art. 310^2(1)`).
    `Art. 310^2(1)` looks to the economic seat in another EU MS even if the supplier has a Romanian FE. -/
def SupplierEstablishment307.seatInOtherEuMs : SupplierEstablishment307 → Bool
  | .euSeatWithParticipatingRoFe | .euSeatWithNonParticipatingRoFe | .euSeatNoRoFe => true
  | _ => false

/-- Whether the supplier's economic seat is outside the European Union (`Art. 315^2(2)(c)`). -/
def SupplierEstablishment307.seatOutsideEu : SupplierEstablishment307 → Bool
  | .nonEuSeatWithParticipatingRoFe | .nonEuSeatWithNonParticipatingRoFe
  | .nonEuSeatWithOtherEuFeNoRoFe | .nonEuSeatNoEuFe => true
  | _ => false

/-!
## 1. Triangular Transactions (`Art. 307(4)`, `Art. 268(8)(b)`, `HG 1/2016 pct. 3(13)` & CJEU C-247/21)
-/

/-- Party arranging or performing the direct intra-EU transport (`Art. 307(4) pct. 2` & `HG 1/2016 pct. 3(13)`).
    Only transport by the initial supplier, the reseller, or a third party on behalf of either qualifies;
    transport arranged by or on behalf of the final recipient disqualifies the triangulation simplification. -/
inductive TriangulationTransportArranger where
  | initialSupplier
  | reseller
  | thirdPartyOnBehalfOfSupplier
  | thirdPartyOnBehalfOfReseller
  | finalRecipientOrThirdPartyForRecipient
deriving DecidableEq, Repr

def TriangulationTransportArranger.isPermitted : TriangulationTransportArranger → Bool
  | .initialSupplier
  | .reseller
  | .thirdPartyOnBehalfOfSupplier
  | .thirdPartyOnBehalfOfReseller => true
  | .finalRecipientOrThirdPartyForRecipient => false

/-- Three-valued determination for triangular simplification outcomes so missing evidence
    is NEVER conflated with a definite negative finding. -/
inductive TriangulationDetermination where
  | applies
  | doesNotApply
  | undeterminedMissingEvidence
deriving DecidableEq, Repr

inductive TriangulationStatus where
  | recipientLiableArt307_4
  | failedResellerEstablishedOrUnregistered
  | failedIcaNotInRomaniaArt276_1
  | failedNotForOnwardSupplyInRo
  | failedTransportNotDirectFromOtherEuMs
  | failedTransportArrangerNotPermitted
  | failedRecipientIneligibleOrUnregistered
  | failedRecipientNotDesignated
  | failedMissingReverseChargeInvoiceC247_21
  | missingRequiredFacts
deriving DecidableEq, Repr

structure TriangulationFacts307 where
  resellerIsTaxablePerson : Bool
  resellerNotEstablishedInRo : Bool
  resellerRegisteredOtherEuMs : Bool
  icaPlaceInRomaniaArt276_1 : Bool
  acquiredForOnwardSupplyInRo : Bool
  dispatchedFromDifferentEuMs : Bool
  directTransportToFinalRecipient : Bool
  transportArranger : Option TriangulationTransportArranger
  recipientType : BuyerType
  recipientRegisteredArt316Or317 : Bool
  recipientDesignatedLiable : Option Bool
  /-- Substantive invoice requirement (`Art. 319(20)(m)` & CJEU Case C-247/21, *Luxury Trust Automobil*, para. 56):
      the intermediary's invoice must expressly bear the "Reverse charge" / "Taxare inversa" mention. -/
  invoiceContainsReverseChargeMention : Option Bool
deriving DecidableEq, Repr

structure TriangulationResult307 where
  icaNonTaxableArt268_8b : TriangulationDetermination
  recipientLiableArt307_4 : TriangulationDetermination
  status : TriangulationStatus
deriving DecidableEq, Repr

/-- Independent statutory check of `Art. 268(8)(b)` (non-taxable triangular ICA in Romania)
    combined with `HG 1/2016 pct. 3(13)` transport responsibility and CJEU C-247/21 invoice designation. -/
def qualifiesArt268_8bIcaNonTaxable (f : TriangulationFacts307) : TriangulationDetermination :=
  let resellerOk :=
    f.resellerIsTaxablePerson && f.resellerNotEstablishedInRo && f.resellerRegisteredOtherEuMs
  let icaAndOnwardOk := f.icaPlaceInRomaniaArt276_1 && f.acquiredForOnwardSupplyInRo
  let dispatchOk := f.dispatchedFromDifferentEuMs && f.directTransportToFinalRecipient
  let recipientOk :=
    (f.recipientType == .taxablePerson || f.recipientType == .nonTaxableLegalPerson) &&
    f.recipientRegisteredArt316Or317
  if !(resellerOk && icaAndOnwardOk && dispatchOk && recipientOk) then
    .doesNotApply
  else
    match f.transportArranger, f.recipientDesignatedLiable, f.invoiceContainsReverseChargeMention with
    | some .finalRecipientOrThirdPartyForRecipient, _, _ => .doesNotApply
    | _, some false, _ => .doesNotApply
    | _, _, some false => .doesNotApply
    | none, _, _ | _, none, _ | _, _, none => .undeterminedMissingEvidence
    | some arr, some true, some true =>
        if arr.isPermitted then .applies else .doesNotApply

/-- Independent statutory check of `Art. 307(4)` pct. 1-3 (final recipient VAT liability on the onward supply),
    including `HG 1/2016 pct. 3(13)` transport responsibility and CJEU C-247/21 para. 56 invoice mention. -/
def qualifiesArt307_4RecipientLiable (f : TriangulationFacts307) : TriangulationDetermination :=
  let pct0RecipientOk :=
    (f.recipientType == .taxablePerson || f.recipientType == .nonTaxableLegalPerson) &&
    f.recipientRegisteredArt316Or317
  let pct1ResellerIcaOk :=
    f.resellerNotEstablishedInRo && f.resellerRegisteredOtherEuMs &&
    f.resellerIsTaxablePerson && f.icaPlaceInRomaniaArt276_1 && f.acquiredForOnwardSupplyInRo
  let pct2RouteOk := f.dispatchedFromDifferentEuMs && f.directTransportToFinalRecipient
  if !pct0RecipientOk || !pct1ResellerIcaOk || !pct2RouteOk then
    .doesNotApply
  else
    match f.transportArranger with
    | some .finalRecipientOrThirdPartyForRecipient => .doesNotApply
    | some arr =>
        if !arr.isPermitted then .doesNotApply
        else match f.recipientDesignatedLiable, f.invoiceContainsReverseChargeMention with
          | some false, _ | _, some false => .doesNotApply
          | none, _ | _, none => .undeterminedMissingEvidence
          | some true, some true => .applies
    | none =>
        match f.recipientDesignatedLiable, f.invoiceContainsReverseChargeMention with
        | some false, _ | _, some false => .doesNotApply
        | _, _ => .undeterminedMissingEvidence

/-- Evaluates all five conditions of `Art. 268(8)(b)` and all three items of `Art. 307(4)`,
    preserving uncertainty (`.undeterminedMissingEvidence`) when transport arranger, designation,
    or the mandatory CJEU C-247/21 reverse-charge invoice mention is unknown. -/
def evalArt307Triangulation (f : TriangulationFacts307) : TriangulationResult307 :=
  let ica := qualifiesArt268_8bIcaNonTaxable f
  let liable := qualifiesArt307_4RecipientLiable f
  let status : TriangulationStatus :=
    if !(f.resellerIsTaxablePerson && f.resellerNotEstablishedInRo && f.resellerRegisteredOtherEuMs) then
      .failedResellerEstablishedOrUnregistered
    else if !f.icaPlaceInRomaniaArt276_1 then
      .failedIcaNotInRomaniaArt276_1
    else if !f.acquiredForOnwardSupplyInRo then
      .failedNotForOnwardSupplyInRo
    else if !(f.dispatchedFromDifferentEuMs && f.directTransportToFinalRecipient) then
      .failedTransportNotDirectFromOtherEuMs
    else if !((f.recipientType == .taxablePerson || f.recipientType == .nonTaxableLegalPerson) &&
              f.recipientRegisteredArt316Or317) then
      .failedRecipientIneligibleOrUnregistered
    else
      match f.transportArranger, f.recipientDesignatedLiable, f.invoiceContainsReverseChargeMention with
      | some .finalRecipientOrThirdPartyForRecipient, _, _ => .failedTransportArrangerNotPermitted
      | _, some false, _ => .failedRecipientNotDesignated
      | _, _, some false => .failedMissingReverseChargeInvoiceC247_21
      | none, _, _ | _, none, _ | _, _, none => .missingRequiredFacts
      | some arr, some true, some true =>
          if arr.isPermitted then .recipientLiableArt307_4 else .failedTransportArrangerNotPermitted
  ⟨ica, liable, status⟩

/-!
## 2. Exit from Suspension Regimes (`Art. 307(5)`, `Art. 295(1)(a),(d)`, `HG 1/2016 pct. 66 & 81(2)`)
-/

/-- Regimes and situations under `Art. 295(1)(a) pct. 1-8`, `Art. 295(1)(d)`, and explicit exclusions
    under `HG 1/2016 Titlul VII pct. 66(1)-(2)`. -/
inductive Art295SuspensionRegime where
  | temporaryAdmissionFullRelief
  | temporaryAdmissionPartialReliefExcludedHg66_1
  | customsPresentationTempStorage
  | freeZone
  | customsWarehousing
  | inwardProcessingSuspensionOnly
  | inwardProcessingDrawbackExcludedHg66_1
  | processingUnderCustomsControlExcludedHg66_1
  | externalCustomsTransit
  | territorialWatersPlatformQualifyingPurpose
  | territorialWatersOtherPurposeExcluded
  | vatWarehouseQualifyingArt295_1a8
  | ordinaryWarehouseNotVatWarehouseExcluded
  | internalCustomsTransitArt295_1d
  | otherNonCoveredRegime
deriving DecidableEq, Repr

/-- Whether the regime is covered by `Art. 295(1)(a) pct. 1-8` (eligible for the `HG 81(2)` import carve-out). -/
def Art295SuspensionRegime.isCoveredArt295_1a : Art295SuspensionRegime → Bool
  | .temporaryAdmissionFullRelief
  | .customsPresentationTempStorage
  | .freeZone
  | .customsWarehousing
  | .inwardProcessingSuspensionOnly
  | .externalCustomsTransit
  | .territorialWatersPlatformQualifyingPurpose
  | .vatWarehouseQualifyingArt295_1a8 => true
  | _ => false

/-- Whether the regime is explicitly excluded by `HG 1/2016 Titlul VII pct. 66(1)`. -/
def Art295SuspensionRegime.isExcludedByHg66_1 : Art295SuspensionRegime → Bool
  | .temporaryAdmissionPartialReliefExcludedHg66_1
  | .inwardProcessingDrawbackExcludedHg66_1
  | .processingUnderCustomsControlExcludedHg66_1 => true
  | _ => false

/-- Whether the regime is covered by `Art. 295(1)(a)` or `Art. 295(1)(d)`. -/
def Art295SuspensionRegime.isCoveredArt295_1ad (r : Art295SuspensionRegime) : Bool :=
  r.isCoveredArt295_1a || r == .internalCustomsTransitArt295_1d

/-- Role of the person who caused the goods to exit the `Art. 295(1)(a)` or `(d)` regime (`Art. 307(5)`). -/
inductive ExitCauserRole where
  | goodsOwnerOrHolder
  | warehouseKeeperOrOperator
  | carrierOrCustomsDeclarant
  | buyerOrRecipient
  | supplierOrThirdParty
deriving DecidableEq, Repr

inductive RegimeExitOutcome307_5 where
  | personCausingExitLiableArt307_5
  | art307_5AppliesCauserUnidentified
  | governedByImportArt309
  | conflictingInternalTransitWithImportArt309
  | noExitEventOccurred
  | regimeExcludedByHg66_1
  | regimeNotCoveredByArt295_1ad
deriving DecidableEq, Repr

structure RegimeExitFacts307 where
  regime : Art295SuspensionRegime
  goodsExitRegime : Bool
  exitsViaImportArt309 : Bool
  exitCauser : Option ExitCauserRole
deriving DecidableEq, Repr

structure RegimeExitResult307 where
  art307_5Applies : Bool
  outcome : RegimeExitOutcome307_5
  liableCauser : Option ExitCauserRole
deriving DecidableEq, Repr

/-- Evaluates `Art. 307(5)` for goods exiting an `Art. 295(1)(a) pct. 1-8` or `Art. 295(1)(d)` regime:
    - Excludes `HG 1/2016 pct. 66(1)` regimes (partial-relief temporary admission, drawback inward processing,
      processing under customs control) and non-qualifying platform/warehouse uses.
    - Enforces `HG 1/2016 pct. 81(2)` (`Art. 309` import carve-out) specifically for `Art. 295(1)(a)` regimes,
      and flags an `internalCustomsTransitArt295_1d` + `exitsViaImportArt309` combination as conflicting.
    - Keeps `art307_5Applies = true` when a known taxable exit occurs even if `exitCauser` is not yet identified. -/
def evalArt307RegimeExit (f : RegimeExitFacts307) : RegimeExitResult307 :=
  if f.regime.isExcludedByHg66_1 then
    ⟨false, .regimeExcludedByHg66_1, none⟩
  else if !f.regime.isCoveredArt295_1ad then
    ⟨false, .regimeNotCoveredByArt295_1ad, none⟩
  else if !f.goodsExitRegime then
    ⟨false, .noExitEventOccurred, none⟩
  else if f.exitsViaImportArt309 then
    if f.regime == .internalCustomsTransitArt295_1d then
      ⟨false, .conflictingInternalTransitWithImportArt309, none⟩
    else
      ⟨false, .governedByImportArt309, none⟩
  else match f.exitCauser with
    | none => ⟨true, .art307_5AppliesCauserUnidentified, none⟩
    | some who => ⟨true, .personCausingExitLiableArt307_5, some who⟩

/-!
## 3. Fiscal Representative Exception (`Art. 307(7)(a)-(b)` & `HG 1/2016 Titlul VII pct. 89(2)-(7)`)
-/

/-- ANAF administrative decision on a fiscal representative request (`HG 1/2016 Titlul VII pct. 89(3)`). -/
inductive AnafRepDecisionPct89 where
  | pendingWithin30Days
  | approved
  | refusedReasonedDecision
deriving DecidableEq, Repr

inductive FiscalRepObligation307_7 where
  | notApplicableOtherPartyLiable
  | notNeededSupplierEstablishedInRo
  | mustRelinquishFiscalRepHasRoFePct89_7
  | optionalEuArt307_7a
  | mandatoryNonEuArt307_7b
  | specialSchemeUsedInsteadOfArt316
deriving DecidableEq, Repr

/-- Payer identity under `Art. 307(7)` kept strictly separate from regulatory compliance status. -/
inductive FiscalRepPayer307_7 where
  | notApplicableOtherPartyLiable
  | supplierArt307_1
  | fiscalRepArt307_7a
  | fiscalRepArt307_7b
  | unknownMissingEvidence
deriving DecidableEq, Repr

/-- Compliance status under `Art. 307(7)` and `HG 1/2016 Titlul VII pct. 89(2)-(7)`. -/
inductive FiscalRepCompliance307_7 where
  | notApplicable
  | compliantDirectOrSpecialScheme
  | compliantFiscalRepApproved
  | mandatoryFiscalRepMissingArt307_7b
  | pendingAnafApprovalMax30Days
  | anafRefusedMandatePct89_3
  | proposedRepIneligiblePct89
  | outsideMandateScopePct89_4
  | mandateExpiredPct89_5
  | mustRelinquishFiscalRepPct89_7
  | missingRepresentativeEvidence
deriving DecidableEq, Repr

structure FiscalRepFacts307 where
  supplierLiableUnderArt307_1 : Bool
  supplierEstablishment : SupplierEstablishment307
  coveredByOssOrIossScheme : Bool := false
  appointsFiscalRep : Option Bool
  repHasRoEconomicSeatArt266_2a : Option Bool := none
  repRegisteredArt316 : Option Bool := none
  isSingleFiscalRepForAllRoOps : Option Bool := none
  anafDecision : Option AnafRepDecisionPct89 := none
  /-- `HG 1/2016 pct. 89(4)`: whether the representative's mandate covers this operation. -/
  mandateCoversThisOperation : Option Bool := none
  /-- `HG 1/2016 pct. 89(4)-(6)`: whether the representative's mandate is active on the supply date. -/
  mandateActiveOnSupplyDay : Option Bool := none
deriving DecidableEq, Repr

structure FiscalRepResult307 where
  obligation : FiscalRepObligation307_7
  payer : FiscalRepPayer307_7
  compliance : FiscalRepCompliance307_7
  fiscalRepBecomesLiable : Bool
deriving DecidableEq, Repr

private def checkAppointedRepPct89 (obl : FiscalRepObligation307_7) (approvedPayer : FiscalRepPayer307_7)
    (hasRoSeat reg316 singleRep : Option Bool) (anafDec : Option AnafRepDecisionPct89)
    (mandateCovers mandateActive : Option Bool) : FiscalRepResult307 :=
  if hasRoSeat == some false || reg316 == some false || singleRep == some false then
    ⟨obl, .supplierArt307_1, .proposedRepIneligiblePct89, false⟩
  else match anafDec with
    | some .refusedReasonedDecision =>
        ⟨obl, .supplierArt307_1, .anafRefusedMandatePct89_3, false⟩
    | some .pendingWithin30Days =>
        ⟨obl, .supplierArt307_1, .pendingAnafApprovalMax30Days, false⟩
    | none =>
        ⟨obl, .unknownMissingEvidence, .missingRepresentativeEvidence, false⟩
    | some .approved =>
        if mandateCovers == some false then
          ⟨obl, .supplierArt307_1, .outsideMandateScopePct89_4, false⟩
        else if mandateActive == some false then
          ⟨obl, .supplierArt307_1, .mandateExpiredPct89_5, false⟩
        else match hasRoSeat, reg316, singleRep, mandateCovers, mandateActive with
          | some true, some true, some true, some true, some true =>
              ⟨obl, approvedPayer, .compliantFiscalRepApproved, true⟩
          | _, _, _, _, _ =>
              ⟨obl, .unknownMissingEvidence, .missingRepresentativeEvidence, false⟩

/-- Evaluates `Art. 307(7)(a)` (optional fiscal rep for EU-established suppliers with no RO establishment) and
    `Art. 307(7)(b)` (mandatory fiscal rep for non-EU suppliers), enforcing `HG 1/2016 Titlul VII pct. 89(2)-(7)`:
    - Preserves `unknownMissingEvidence` when `appointsFiscalRep` or ANAF/mandate facts are missing.
    - Separates ANAF `pendingWithin30Days`, `approved`, and `refusedReasonedDecision` (`pct. 89(3)`).
    - Enforces mandate scope and active duration (`pct. 89(4)-(6)`).
    - Triggers fiscal-rep relinquishment (`pct. 89(7)`) whenever the supplier has ANY Romanian fixed
      establishment, even if uninvolved in this supply.
    - Keeps payer identity strictly separate from regulatory compliance status. -/
def evalArt307FiscalRep (f : FiscalRepFacts307) : FiscalRepResult307 :=
  if !f.supplierLiableUnderArt307_1 then
    ⟨.notApplicableOtherPartyLiable, .notApplicableOtherPartyLiable, .notApplicable, false⟩
  else if f.supplierEstablishment.hasRoFixedEstablishment then
    match f.appointsFiscalRep with
    | some true =>
        ⟨.mustRelinquishFiscalRepHasRoFePct89_7, .supplierArt307_1, .mustRelinquishFiscalRepPct89_7, false⟩
    | some false =>
        ⟨.notNeededSupplierEstablishedInRo, .supplierArt307_1, .compliantDirectOrSpecialScheme, false⟩
    | none =>
        ⟨.notNeededSupplierEstablishedInRo, .supplierArt307_1, .missingRepresentativeEvidence, false⟩
  else if f.supplierEstablishment == .seatInRomania then
    if f.appointsFiscalRep == some true then
      ⟨.notNeededSupplierEstablishedInRo, .supplierArt307_1, .proposedRepIneligiblePct89, false⟩
    else
      ⟨.notNeededSupplierEstablishedInRo, .supplierArt307_1, .compliantDirectOrSpecialScheme, false⟩
  else if f.coveredByOssOrIossScheme then
    ⟨.specialSchemeUsedInsteadOfArt316, .supplierArt307_1, .compliantDirectOrSpecialScheme, false⟩
  else match f.supplierEstablishment with
    | .euSeatNoRoFe | .nonEuSeatWithOtherEuFeNoRoFe =>
        match f.appointsFiscalRep with
        | none =>
            ⟨.optionalEuArt307_7a, .unknownMissingEvidence, .missingRepresentativeEvidence, false⟩
        | some false =>
            ⟨.optionalEuArt307_7a, .supplierArt307_1, .compliantDirectOrSpecialScheme, false⟩
        | some true =>
            checkAppointedRepPct89 .optionalEuArt307_7a .fiscalRepArt307_7a
              f.repHasRoEconomicSeatArt266_2a f.repRegisteredArt316
              f.isSingleFiscalRepForAllRoOps f.anafDecision
              f.mandateCoversThisOperation f.mandateActiveOnSupplyDay
    | .nonEuSeatNoEuFe =>
        match f.appointsFiscalRep with
        | none =>
            ⟨.mandatoryNonEuArt307_7b, .unknownMissingEvidence, .missingRepresentativeEvidence, false⟩
        | some false =>
            ⟨.mandatoryNonEuArt307_7b, .supplierArt307_1, .mandatoryFiscalRepMissingArt307_7b, false⟩
        | some true =>
            checkAppointedRepPct89 .mandatoryNonEuArt307_7b .fiscalRepArt307_7b
              f.repHasRoEconomicSeatArt266_2a f.repRegisteredArt316
              f.isSingleFiscalRepForAllRoOps f.anafDecision
              f.mandateCoversThisOperation f.mandateActiveOnSupplyDay
    | _ =>
        ⟨.notNeededSupplierEstablishedInRo, .supplierArt307_1, .compliantDirectOrSpecialScheme, false⟩

/-!
## 4. Unified `Art. 307(1)-(7)` Person-Liable Evaluator (incl. `Art. 307(6)` Special Schemes & `Art. 331`)
-/

/-- Specific transaction category for routing across `Art. 307(2)`, `(3)`, `(4)`, `(6)` sentence 2, and `(1)`. -/
inductive SupplyCategory307 where
  | b2bServiceArt278_2
  | networkEnergyArt275_1ef
  | triangularOnwardSupply
  | serviceArt278_4
  | serviceArt278_5
  | intraEuDistanceSaleArt275_2
  | importedDistanceSaleOtherMsArt275_3
  | importedDistanceSaleDirectRoArt275_4
  | otherSupplyArt275Or278
deriving DecidableEq, Repr

/-- Special OSS/IOSS scheme applied by the supplier (`Art. 307(6)` sentence 2: `Arts. 314, 315, 315^2`). -/
inductive SpecialScheme307 where
  | none
  | nonUnionOssArt314
  | unionOssArt315
  | iossArt315_2
deriving DecidableEq, Repr

/-- IOSS filing and liability route under `Art. 315^2(1)(b), (2)(a)-(c), (23)`:
    - `directEuEstablishedSupplier`: supplier established in the EU filing directly (`Art. 315^2(2)(a)`).
    - `directThirdCountryMutualAssistanceArt315_2c`: non-EU supplier established in a mutual-assistance third
      country (e.g. Norway) dispatching from that country without an intermediary (`Art. 315^2(2)(c)`).
    - `euEstablishedIntermediaryArt315_2b`: EU-established intermediary designated as liable to pay VAT in the
      name and on behalf of the taxable person (`Art. 315^2(1)(b), (2)(b), (23)`). -/
inductive IossFilingRoute315_2 where
  | directEuEstablishedSupplier
  | directThirdCountryMutualAssistanceArt315_2c
  | euEstablishedIntermediaryArt315_2b
deriving DecidableEq, Repr

private inductive SpecialSchemeCheck307_6 where
  | coveredDirectSupplier
  | coveredIossIntermediary
  | notCoveredByScheme
  | missingSchemeDetails
  | invalidSchemeForSupplier
  | invalidArt275_4Premise
deriving DecidableEq, Repr

private def isDistanceSaleCategory : SupplyCategory307 → Bool
  | .intraEuDistanceSaleArt275_2
  | .importedDistanceSaleOtherMsArt275_3
  | .importedDistanceSaleDirectRoArt275_4 => true
  | _ => false

/-- Evaluates special-scheme eligibility and actual coverage under `Arts. 314, 315, 315^2`, `Art. 266(1) pct. 35-36`,
    `Art. 268(4)-(6),(8)(a)`, `Art. 275(2)-(4)`, `Art. 278(1)(b)`, `Art. 315^1(9)`, `Art. 317(10)`, and
    `HG 1/2016 pct. 90(3),(11)`:
    - Distance-sale buyer eligibility (`Art. 266(1) pct. 35(a), 36(a)` — non-taxable ICAs under `Art. 268(4)`,
      `Art. 268(8)(a)`, or `Art. 315^1(9)`, preserving services-only `Art. 317(1)(b)-(c)` under `HG 1/2016 pct. 90(3)`
      and `Art. 317(10)`) is modeled independently of `buyerRegisteredArt317` via `buyerIcaNonTaxableArt268_4`.
    - `Art. 275(4)` direct imports into Romania REQUIRE declaration via valid IOSS (`Art. 315^2`); any
      missing/other scheme, value `> EUR 150`, excise goods, ineligible buyer, or ineligible IOSS route
      invalidates the `Art. 275(4)` place-of-supply premise (`.invalidArt275_4Premise`) so it NEVER assigns buyer debt!
    - `Art. 275(3)` (imported via another EU MS) is kept separate: for an eligible buyer, place of supply stays
      in Romania even if IOSS does not cover the consignment (e.g. `> EUR 150`, excise, or no IOSS).
    - `Art. 314(2)` (Non-Union OSS) and `Art. 315(2)(c)` (Union OSS for services) cover ONLY services to
      **non-taxable** recipients (`privateConsumer` or unregistered `nonTaxableLegalPerson` per `Art. 278(1)(b)`
      & `HG 1/2016 pct. 90(11)`), NEVER B2B taxable buyers or VAT-registered non-taxable legal persons.
    - `Art. 315(1)(a)` allows a non-EU-seated supplier with a fixed establishment in another EU MS (and NO
      Romanian seat or FE) to use Union OSS for services consumed in Romania, while disqualifying any supplier
      with a Romanian FE (even non-participating).
    - `Art. 315^2(1)(b),(2),(23)` distinguishes direct IOSS liability from an EU-established IOSS intermediary
      liable on the supplier's behalf. -/
private def evalSpecialSchemeCoverage (est : SupplierEstablishment307) (cat : SupplyCategory307)
    (scheme : SpecialScheme307) (buyerType : BuyerType) (buyerReg316 : Bool) (buyerReg316Or317 : Bool)
    (buyerIcaNonTaxableArt268_4 : Option Bool)
    (iossIsExciseGoods : Option Bool) (iossIntrinsicValueEurCents : Option Nat)
    (iossFilingRoute : Option IossFilingRoute315_2) : SpecialSchemeCheck307_6 :=
  let distanceBuyerEligible : Option Bool :=
    if buyerType == .privateConsumer then some true
    else if buyerReg316 then some false
    else buyerIcaNonTaxableArt268_4
  let serviceBuyerIsNonTaxable : Bool :=
    buyerType == .privateConsumer || (buyerType == .nonTaxableLegalPerson && !buyerReg316Or317)
  let checkIoss (isDirect275_4 : Bool) : SpecialSchemeCheck307_6 :=
    let overCeiling : Bool :=
      match iossIntrinsicValueEurCents with
      | some v => decide (iossIntrinsicCeilingEurCents < v)
      | none => false
    if distanceBuyerEligible == some false || iossIsExciseGoods == some true || overCeiling then
      if isDirect275_4 then .invalidArt275_4Premise else .notCoveredByScheme
    else if (iossFilingRoute == some .directEuEstablishedSupplier && !est.establishedInEu) ||
            (iossFilingRoute == some .directThirdCountryMutualAssistanceArt315_2c && !est.seatOutsideEu) then
      if isDirect275_4 then .invalidArt275_4Premise else .invalidSchemeForSupplier
    else match distanceBuyerEligible, iossIsExciseGoods, iossIntrinsicValueEurCents, iossFilingRoute with
      | some true, some false, some _, some .euEstablishedIntermediaryArt315_2b => .coveredIossIntermediary
      | some true, some false, some _, some .directEuEstablishedSupplier => .coveredDirectSupplier
      | some true, some false, some _, some .directThirdCountryMutualAssistanceArt315_2c => .coveredDirectSupplier
      | _, _, _, _ => .missingSchemeDetails
  if cat == .importedDistanceSaleDirectRoArt275_4 then
    match scheme with
    | .iossArt315_2 => checkIoss true
    | _ => .invalidArt275_4Premise
  else
    match scheme with
    | .none => .notCoveredByScheme
    | .nonUnionOssArt314 =>
        if est.establishedInEu then .invalidSchemeForSupplier
        else match cat with
          | .serviceArt278_4 | .serviceArt278_5 =>
              if serviceBuyerIsNonTaxable then .coveredDirectSupplier else .notCoveredByScheme
          | _ => .notCoveredByScheme
    | .unionOssArt315 =>
        match cat with
        | .serviceArt278_4 | .serviceArt278_5 =>
            if !est.establishedInEu || est.hasAnyRoEstablishment then .invalidSchemeForSupplier
            else if serviceBuyerIsNonTaxable then .coveredDirectSupplier
            else .notCoveredByScheme
        | .intraEuDistanceSaleArt275_2 =>
            match distanceBuyerEligible with
            | some true => .coveredDirectSupplier
            | some false => .notCoveredByScheme
            | none => .missingSchemeDetails
        | _ => .notCoveredByScheme
    | .iossArt315_2 =>
        match cat with
        | .importedDistanceSaleOtherMsArt275_3 => checkIoss false
        | _ => .notCoveredByScheme

inductive Art307LiableParty where
  | noneExemptOrOutsideRo
  | exemptEuSmeArt310_2
  | supplierArt307_1
  | iossIntermediaryArt315_2
  | beneficiaryArt307_2
  | beneficiaryArt307_3
  | beneficiaryArt307_4
  | personCausingExitArt307_5
  | art307_5CauserUnidentified
  | governedByImportArt309
  | beneficiaryArt307_6
  | beneficiaryArt331
  | fiscalRepresentativeArt307_7a
  | fiscalRepresentativeArt307_7b
  | invalidArt275_4RequiresValidIoss
  | needsMoreEvidence
  | conflictingFacts
deriving DecidableEq, Repr

structure Art307LiabilityFacts where
  supplyDay : Day
  placeInRomania : Bool
  /-- Whether the supply is taxable in Romania BEFORE applying any `Art. 310^2` cross-border SME relief
      (i.e. not exempt under `Art. 292`, `294`, `295`, or `296`). -/
  isTaxableOp : Bool
  supplierEstablishment : SupplierEstablishment307
  supplierRegisteredArt316 : Bool
  /-- Whether the supplier holds an EFFECTIVE `Art. 310^2` exemption active in Romania (valid `EX` code)
      covering this supply — distinct from mere turnover eligibility. Incompatible with active `Art. 316`
      registration (`Art. 310^2(7)`). -/
  supplierEffectiveArt310_2Exemption : Bool := false
  supplyCategory : SupplyCategory307
  supplierSpecialScheme : SpecialScheme307 := .none
  iossIsExciseGoods : Option Bool := none
  iossIntrinsicValueEurCents : Option Nat := none
  iossFilingRoute : Option IossFilingRoute315_2 := none
  buyerType : BuyerType
  buyerEstablishedInRo : Bool
  buyerRegisteredArt316 : Bool
  buyerRegisteredArt317 : Bool := false
  /-- For non-consumer distance-sale buyers (`Art. 266(1) pct. 35(a), 36(a)`): whether the buyer's
      intra-Community acquisitions of goods are non-taxable in Romania under `Art. 268(4)` (below EUR 10,000,
      no `Art. 268(6)` option, no `Art. 317` code communicated for goods per `HG 1/2016 pct. 90(3)` and
      `Art. 317(10)`), `Art. 268(8)(a)`, or `Art. 315^1(9)`. Incompatible with normal `Art. 316` registration
      for taxable supplies. -/
  buyerIcaNonTaxableArt268_4 : Option Bool := none
  triangulation : Option TriangulationFacts307 := none
  regimeExit : Option RegimeExitFacts307 := none
  fiscalRepAppointed : Option Bool := none
  fiscalRepHasRoSeatArt266_2a : Option Bool := none
  fiscalRepRegisteredArt316 : Option Bool := none
  fiscalRepSingleForAllRoOps : Option Bool := none
  fiscalRepAnafDecision : Option AnafRepDecisionPct89 := none
  fiscalRepMandateCoversOp : Option Bool := none
  fiscalRepMandateActive : Option Bool := none
  domesticRcExigibilityDay : Option Day := none
  domesticRcCategory : Option ReverseChargeCategory := none
  domesticRcInvoiceBaseBani : Nat := 0
  domesticRcBuyerOnAnafTraderList : Option Bool := none
  domesticRcEnergyTraderRoute : EnergyTraderRoute := .annualAnafTraderList
deriving DecidableEq, Repr

structure Art307LiabilityResult where
  liableParty : Art307LiableParty
  fiscalRepObligation : FiscalRepObligation307_7
  fiscalRepCompliance : FiscalRepCompliance307_7
  icaNonTaxableArt268_8b : TriangulationDetermination
  /-- Whether the declared `Art. 314`, `315`, or `315^2` special scheme legally covers THIS transaction. -/
  specialSchemeCoversSupply : Bool
  /-- Whether `Art. 307(6)` sentence 2 ACTUALLY displaced a qualifying local unregistered recipient's
      residual liability (false whenever residual liability never attached, e.g. private consumers or
      `Art. 316`-registered suppliers). -/
  specialSchemeExceptionApplied : Bool
  exitCauser : Option ExitCauserRole
deriving DecidableEq, Repr

/-- Authoritative unified `Art. 307(1)-(7)` + `Art. 266(2)` + `Art. 268(8)(b),(9)(e)` + `Art. 275(4)` +
    `Art. 295(1)(a),(d)` + `Art. 310^2` + `Art. 314/315/315^2` + `Art. 331` + `HG 1/2016 pct. 3(13), 66, 81, 89`
    VAT person-liable evaluator.

    - `isTaxableOp` records taxability BEFORE `Art. 310^2` cross-border SME relief; `supplierEffectiveArt310_2Exemption`
      records an active effective `Art. 310^2` exemption in Romania (distinct from mere turnover eligibility),
      rejecting simultaneous active `Art. 316` registration (`Art. 310^2(7)`) and non-EU-seat suppliers (`Art. 310^2(1)`).
    - `Art. 307(3)` stays free of any separate SME veto: effective `Art. 310^2` supply exemption operates at the
      `Art. 268(9)(e)` / `Art. 307(1)` "VAT due" gate for any EU-seated supplier (even with a participating RO FE). -/
def evalArt307Liability (f : Art307LiabilityFacts) : Verdict Art307LiabilityResult :=
  let buyerReg316Or317 : Bool := f.buyerRegisteredArt316 || f.buyerRegisteredArt317
  let buyerQualifyingEntity : Bool :=
    f.buyerType == .taxablePerson || f.buyerType == .nonTaxableLegalPerson
  let triConflict : Bool :=
    match f.triangulation with
    | none => false
    | some tri =>
        f.supplyCategory != .triangularOnwardSupply ||
        tri.resellerNotEstablishedInRo != !f.supplierEstablishment.establishedInRoForSupply ||
        tri.recipientType != f.buyerType ||
        tri.recipientRegisteredArt316Or317 != buyerReg316Or317
  let hasConflict : Bool :=
    (f.buyerType == .privateConsumer && buyerReg316Or317) ||
    (f.buyerRegisteredArt316 && f.buyerIcaNonTaxableArt268_4 == some true) ||
    (f.supplierEffectiveArt310_2Exemption && !f.supplierEstablishment.seatInOtherEuMs) ||
    (f.supplierEffectiveArt310_2Exemption && f.supplierRegisteredArt316) ||
    (f.supplierEffectiveArt310_2Exemption &&
      (f.supplierSpecialScheme == .iossArt315_2 ||
       f.supplyCategory == .importedDistanceSaleDirectRoArt275_4)) ||
    triConflict
  let mkRes (party : Art307LiableParty)
      (obl : FiscalRepObligation307_7 := .notApplicableOtherPartyLiable)
      (comp : FiscalRepCompliance307_7 := .notApplicable)
      (ica : TriangulationDetermination := .doesNotApply)
      (schemeCov : Bool := false)
      (schemeExc : Bool := false)
      (causer : Option ExitCauserRole := none) : Art307LiabilityResult :=
    ⟨party, obl, comp, ica, schemeCov, schemeExc, causer⟩
  if f.supplyDay < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else if hasConflict then
    .value (mkRes .conflictingFacts)
  else if !f.placeInRomania || !f.isTaxableOp then
    .value (mkRes .noneExemptOrOutsideRo)
  else
    let regimeExitVerdict : Option Art307LiabilityResult :=
      match f.regimeExit with
      | none => none
      | some re =>
          let r := evalArt307RegimeExit re
          match r.outcome with
          | .personCausingExitLiableArt307_5 =>
              some (mkRes .personCausingExitArt307_5 (causer := r.liableCauser))
          | .art307_5AppliesCauserUnidentified =>
              some (mkRes .art307_5CauserUnidentified)
          | .governedByImportArt309 =>
              some (mkRes .governedByImportArt309)
          | .conflictingInternalTransitWithImportArt309 =>
              some (mkRes .conflictingFacts)
          | .noExitEventOccurred | .regimeExcludedByHg66_1 | .regimeNotCoveredByArt295_1ad => none
    match regimeExitVerdict with
    | some res => .value res
    | none =>
        let isDistanceSale : Bool := isDistanceSaleCategory f.supplyCategory
        let distanceBuyerEligible : Option Bool :=
          if f.buyerType == .privateConsumer then some true
          else if f.buyerRegisteredArt316 then some false
          else f.buyerIcaNonTaxableArt268_4
        let schemeCheck := evalSpecialSchemeCoverage
          f.supplierEstablishment f.supplyCategory f.supplierSpecialScheme
          f.buyerType f.buyerRegisteredArt316 buyerReg316Or317 f.buyerIcaNonTaxableArt268_4
          f.iossIsExciseGoods f.iossIntrinsicValueEurCents f.iossFilingRoute
        let schemeCovers : Bool :=
          schemeCheck == .coveredDirectSupplier || schemeCheck == .coveredIossIntermediary
        let schemeIossIntermediary : Bool := schemeCheck == .coveredIossIntermediary
        if schemeCheck == .invalidArt275_4Premise then
          .value (mkRes .invalidArt275_4RequiresValidIoss)
        else if isDistanceSale && distanceBuyerEligible == some false then
          .value (mkRes .conflictingFacts)
        else if schemeCheck == .invalidSchemeForSupplier then
          .value (mkRes .conflictingFacts)
        else if isDistanceSale && distanceBuyerEligible.isNone then
          .value (mkRes .needsMoreEvidence)
        else if f.supplierEffectiveArt310_2Exemption then
          if f.supplyDay < art310s2EffectiveDay then
            .blocked (.missing [.historicalText 31002 1])
          else
            .value (mkRes .exemptEuSmeArt310_2)
        else if schemeCheck == .missingSchemeDetails then
          .value (mkRes .needsMoreEvidence)
        else
          let fallbackSupplierOrArt331 (schemeCovers schemeExceptionApplied iossIntermediary : Bool) :
              Verdict Art307LiabilityResult :=
            if iossIntermediary then
              .value (mkRes .iossIntermediaryArt315_2
                (obl := .specialSchemeUsedInsteadOfArt316)
                (comp := .compliantDirectOrSpecialScheme)
                (schemeCov := true)
                (schemeExc := schemeExceptionApplied))
            else
              let drc : DomesticReverseChargeFacts := {
                exigibilityDay := f.domesticRcExigibilityDay.getD f.supplyDay
                placeInRomania := f.placeInRomania
                isTaxableOp := f.isTaxableOp
                supplierRegisteredArt316 := f.supplierRegisteredArt316
                buyerRegisteredArt316 := f.buyerRegisteredArt316
                category := f.domesticRcCategory
                invoiceQualifyingBaseBani := f.domesticRcInvoiceBaseBani
                buyerOnAnafTraderList := f.domesticRcBuyerOnAnafTraderList
                energyTraderRoute := f.domesticRcEnergyTraderRoute
              }
              match evalDomesticReverseCharge drc with
              | .value true =>
                  .value (mkRes .beneficiaryArt331
                    (schemeCov := schemeCovers)
                    (schemeExc := schemeExceptionApplied))
              | .blocked b => .blocked b
              | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
              | .value false =>
                  let repRes := evalArt307FiscalRep {
                    supplierLiableUnderArt307_1 := true
                    supplierEstablishment := f.supplierEstablishment
                    coveredByOssOrIossScheme := schemeCovers
                    appointsFiscalRep := f.fiscalRepAppointed
                    repHasRoEconomicSeatArt266_2a := f.fiscalRepHasRoSeatArt266_2a
                    repRegisteredArt316 := f.fiscalRepRegisteredArt316
                    isSingleFiscalRepForAllRoOps := f.fiscalRepSingleForAllRoOps
                    anafDecision := f.fiscalRepAnafDecision
                    mandateCoversThisOperation := f.fiscalRepMandateCoversOp
                    mandateActiveOnSupplyDay := f.fiscalRepMandateActive
                  }
                  let party : Art307LiableParty :=
                    match repRes.payer with
                    | .supplierArt307_1 => .supplierArt307_1
                    | .fiscalRepArt307_7a => .fiscalRepresentativeArt307_7a
                    | .fiscalRepArt307_7b => .fiscalRepresentativeArt307_7b
                    | .unknownMissingEvidence => .needsMoreEvidence
                    | .notApplicableOtherPartyLiable => .supplierArt307_1
                  .value (mkRes party
                    (obl := repRes.obligation)
                    (comp := repRes.compliance)
                    (schemeCov := schemeCovers)
                    (schemeExc := schemeExceptionApplied))
          let evalResidual307_6OrFallback : Verdict Art307LiabilityResult :=
            if !f.supplierRegisteredArt316 then
              if buyerQualifyingEntity && f.buyerEstablishedInRo then
                if !buyerReg316Or317 then
                  if schemeCovers then
                    fallbackSupplierOrArt331 true true schemeIossIntermediary
                  else
                    .value (mkRes .beneficiaryArt307_6)
                else
                  .value (mkRes .beneficiaryArt307_6 (schemeCov := schemeCovers))
              else if !f.buyerEstablishedInRo && f.buyerRegisteredArt316 then
                .value (mkRes .beneficiaryArt307_6 (schemeCov := schemeCovers))
              else
                fallbackSupplierOrArt331 schemeCovers false schemeIossIntermediary
            else
              fallbackSupplierOrArt331 schemeCovers false schemeIossIntermediary
          if !f.supplierEstablishment.establishedInRoForSupply then
            if f.supplyCategory == .b2bServiceArt278_2 &&
               (f.buyerType == .taxablePerson || (f.buyerType == .nonTaxableLegalPerson && buyerReg316Or317)) then
              .value (mkRes .beneficiaryArt307_2)
            else if f.supplyCategory == .networkEnergyArt275_1ef && buyerReg316Or317 then
              .value (mkRes .beneficiaryArt307_3)
            else if f.supplyCategory == .triangularOnwardSupply then
              match f.triangulation with
              | none =>
                  .value (mkRes .needsMoreEvidence (ica := .undeterminedMissingEvidence))
              | some tri =>
                  let triRes := evalArt307Triangulation tri
                  match triRes.recipientLiableArt307_4 with
                  | .applies =>
                      .value (mkRes .beneficiaryArt307_4 (ica := .applies))
                  | .undeterminedMissingEvidence =>
                      .value (mkRes .needsMoreEvidence (ica := .undeterminedMissingEvidence))
                  | .doesNotApply =>
                      evalResidual307_6OrFallback
            else
              evalResidual307_6OrFallback
          else
            fallbackSupplierOrArt331 schemeCovers false schemeIossIntermediary

/-!
## 5. Kernel-Verified Theorems & Cross-Rule Reconciliation Proofs
-/

/-- **Discrepancy Resolution Theorem (`Art. 307(3)` & `Art. 310^2`)**:
    Proves that `Art307_Gold.evalArt307Liability`, `TitleVII_Gold.evalPersonLiable`, and
    `VatResidual_Gold.payerForSupply307` agree across:
    1. Non-SME non-established supplier (even with RO `Art. 316(4)/(6)`) → registered buyer owes under `Art. 307(3)`;
    2. Effective `Art. 310^2` EU SME (no RO FE) on/after `2025-09-01` → exempt (`Art. 268(9)(e)`);
    3. Effective `Art. 310^2` EU SME WITH a participating RO FE (`partSME`, `Art. 317` legal buyer) → exempt across
       ALL THREE evaluators (per `Art. 310^2(1)` EU-seat test & Commission SME Explanatory Notes p. 30);
    4. Simultaneous active `Art. 316` + effective `Art. 310^2` (`Art. 310^2(7)`) → rejected as conflict on both
       dated evaluators;
    5. Pre-`2025-09-01` date with effective `Art. 310^2` → blocked on both dated evaluators (while `payerForSupply307`
       has no date parameter). -/
theorem art307_3_reconciled_across_all_three_evaluators :
    let drc316 : DomesticReverseChargeFacts := {
      exigibilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
      supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
      category := none, invoiceQualifyingBaseBani := 0, buyerOnAnafTraderList := none
    }
    let drcNo316 : DomesticReverseChargeFacts := {
      exigibilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
      supplierRegisteredArt316 := false, buyerRegisteredArt316 := false,
      category := none, invoiceQualifyingBaseBani := 0, buyerOnAnafTraderList := none
    }
    -- 1. Non-SME non-established supplier registered under Art. 316 -> recipient owes under Art. 307(3)
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplierEffectiveArt310_2Exemption := false, supplyCategory := .networkEnergyArt275_1ef,
        buyerType := .taxablePerson, buyerEstablishedInRo := true, buyerRegisteredArt316 := true
      }) = .value ⟨.beneficiaryArt307_3, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    (evalPersonLiable {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := true,
        supplierUsesArt310_2Sme := false, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        isNetworkEnergyArt275_1ef := true, domesticRC := drc316
      } = .value .beneficiaryArt307_3) ∧
    (payerForSupply307 {
        taxableHere := true, supplierOutside := true, supplier316 := true, supplierSME310_2 := false,
        recipientRO := true, recipientTaxable := true, recipientLegal := false,
        recipient316 := true, recipient317 := false, service278_2 := false, network275 := true,
        triangle := none, ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      } = .value .recipient) ∧
    -- 2. Effective Art. 310^2 EU SME (no RO FE) -> exempt across all three evaluators
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplierEffectiveArt310_2Exemption := true, supplyCategory := .networkEnergyArt275_1ef,
        buyerType := .taxablePerson, buyerEstablishedInRo := true, buyerRegisteredArt316 := true
      }) = .value ⟨.exemptEuSmeArt310_2, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    (evalPersonLiable {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2Sme := true, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        isNetworkEnergyArt275_1ef := true,
        domesticRC := { drc316 with supplierRegisteredArt316 := false }
      } = .value .exemptSmeArt310_2) ∧
    (payerForSupply307 {
        taxableHere := true, supplierOutside := true, supplier316 := false, supplierSME310_2 := true,
        recipientRO := true, recipientTaxable := true, recipientLegal := false,
        recipient316 := true, recipient317 := false, service278_2 := false, network275 := true,
        triangle := none, ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      } = .value .none) ∧
    -- 3. partSME: EU seat WITH participating RO FE + Art. 317 legal buyer + effective Art. 310^2 -> exempt on all three!
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatWithParticipatingRoFe, supplierRegisteredArt316 := false,
        supplierEffectiveArt310_2Exemption := true, supplyCategory := .networkEnergyArt275_1ef,
        buyerType := .nonTaxableLegalPerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := true
      }) = .value ⟨.exemptEuSmeArt310_2, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    (evalPersonLiable {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := true, supplierRegisteredArt316 := false,
        supplierUsesArt310_2Sme := true, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .nonTaxableLegalPerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := false, buyerRegisteredArt317 := true,
        isNetworkEnergyArt275_1ef := true, domesticRC := drcNo316
      } = .value .exemptSmeArt310_2) ∧
    (payerForSupply307 {
        taxableHere := true, supplierOutside := false, supplier316 := false, supplierSME310_2 := true,
        recipientRO := true, recipientTaxable := false, recipientLegal := true,
        recipient316 := false, recipient317 := true, service278_2 := false, network275 := true,
        triangle := none, ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      } = .value .none) ∧
    -- 4. Art. 310^2(7) conflict: simultaneous active Art. 316 + effective Art. 310^2 rejected on ALL THREE paths
    --    (both Art. 307(3) energy AND protected Art. 307(2) B2B service)!
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplierEffectiveArt310_2Exemption := true, supplyCategory := .networkEnergyArt275_1ef,
        buyerType := .taxablePerson, buyerEstablishedInRo := true, buyerRegisteredArt316 := true
      }) = .value ⟨.conflictingFacts, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    (evalPersonLiable {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := true,
        supplierUsesArt310_2Sme := true, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        isNetworkEnergyArt275_1ef := true, domesticRC := drc316
      } = .blocked (.conflict 31002 316)) ∧
    (payerForSupply307 {
        taxableHere := true, supplierOutside := true, supplier316 := true, supplierSME310_2 := true,
        recipientRO := true, recipientTaxable := true, recipientLegal := false,
        recipient316 := true, recipient317 := false, service278_2 := false, network275 := true,
        triangle := none, ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      } = .blocked (.conflict 31002 316)) ∧
    (payerForSupply307 {
        taxableHere := true, supplierOutside := true, supplier316 := true, supplierSME310_2 := true,
        recipientRO := true, recipientTaxable := true, recipientLegal := false,
        recipient316 := false, recipient317 := false, service278_2 := true, network275 := false,
        triangle := none, ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      } = .blocked (.conflict 31002 316)) ∧
    -- 5. Pre-2025-09-01 effective-date guard: both dated paths block on historical Art. 310^2 text
    ((evalArt307Liability {
        supplyDay := ymd 2025 8 31, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplierEffectiveArt310_2Exemption := true, supplyCategory := .networkEnergyArt275_1ef,
        buyerType := .taxablePerson, buyerEstablishedInRo := true, buyerRegisteredArt316 := true
      }) = .blocked (.missing [.historicalText 31002 1])) ∧
    (evalPersonLiable {
        supplyDay := ymd 2025 8 31, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2Sme := true, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        isNetworkEnergyArt275_1ef := true,
        domesticRC := { drc316 with exigibilityDay := ymd 2025 8 31, supplierRegisteredArt316 := false }
      } = .blocked (.missing [.historicalText 31002 1])) := by
  decide +kernel

/-- **Genuine Independent Coextensiveness Theorem (`Art. 268(8)(b)` ↔ `Art. 307(4)`)**:
    Proves that the two independently formulated statutory predicates `qualifiesArt268_8bIcaNonTaxable`
    and `qualifiesArt307_4RecipientLiable` agree identically across all `TriangulationFacts307` inputs
    (including `.applies`, `.doesNotApply`, and `.undeterminedMissingEvidence`). -/
theorem art307_4_independent_predicates_coextensive (f : TriangulationFacts307) :
    qualifiesArt268_8bIcaNonTaxable f = qualifiesArt307_4RecipientLiable f := by
  unfold qualifiesArt268_8bIcaNonTaxable qualifiesArt307_4RecipientLiable
  have hGuard :
      (!((f.resellerIsTaxablePerson && f.resellerNotEstablishedInRo && f.resellerRegisteredOtherEuMs) &&
        (f.icaPlaceInRomaniaArt276_1 && f.acquiredForOnwardSupplyInRo) &&
        (f.dispatchedFromDifferentEuMs && f.directTransportToFinalRecipient) &&
        ((f.recipientType == .taxablePerson || f.recipientType == .nonTaxableLegalPerson) &&
         f.recipientRegisteredArt316Or317))) =
      (!((f.recipientType == .taxablePerson || f.recipientType == .nonTaxableLegalPerson) &&
         f.recipientRegisteredArt316Or317) ||
       !(f.resellerNotEstablishedInRo && f.resellerRegisteredOtherEuMs &&
         f.resellerIsTaxablePerson && f.icaPlaceInRomaniaArt276_1 && f.acquiredForOnwardSupplyInRo) ||
       !(f.dispatchedFromDifferentEuMs && f.directTransportToFinalRecipient)) := by
    simp only [Bool.not_and, Bool.not_or, Bool.or_assoc, Bool.and_assoc]
    ac_rfl
  by_cases h :
      ((!((f.resellerIsTaxablePerson && f.resellerNotEstablishedInRo && f.resellerRegisteredOtherEuMs) &&
        (f.icaPlaceInRomaniaArt276_1 && f.acquiredForOnwardSupplyInRo) &&
        (f.dispatchedFromDifferentEuMs && f.directTransportToFinalRecipient) &&
        ((f.recipientType == .taxablePerson || f.recipientType == .nonTaxableLegalPerson) &&
         f.recipientRegisteredArt316Or317))) = true)
  · have h2 :
        ((!((f.recipientType == .taxablePerson || f.recipientType == .nonTaxableLegalPerson) &&
           f.recipientRegisteredArt316Or317) ||
         !(f.resellerNotEstablishedInRo && f.resellerRegisteredOtherEuMs &&
           f.resellerIsTaxablePerson && f.icaPlaceInRomaniaArt276_1 && f.acquiredForOnwardSupplyInRo) ||
         !(f.dispatchedFromDifferentEuMs && f.directTransportToFinalRecipient)) = true) :=
      hGuard ▸ h
    simp only [h, h2, ↓reduceIte]
  · have h2 :
        ¬((!((f.recipientType == .taxablePerson || f.recipientType == .nonTaxableLegalPerson) &&
           f.recipientRegisteredArt316Or317) ||
         !(f.resellerNotEstablishedInRo && f.resellerRegisteredOtherEuMs &&
           f.resellerIsTaxablePerson && f.icaPlaceInRomaniaArt276_1 && f.acquiredForOnwardSupplyInRo) ||
         !(f.dispatchedFromDifferentEuMs && f.directTransportToFinalRecipient)) = true) :=
      hGuard ▸ h
    simp only [h, h2]
    cases hArr : f.transportArranger with
    | none =>
        cases hD : f.recipientDesignatedLiable with
        | none => cases hI : f.invoiceContainsReverseChargeMention with | none => rfl | some b => cases b <;> rfl
        | some d => cases d <;> cases hI : f.invoiceContainsReverseChargeMention with | none => rfl | some b => cases b <;> rfl
    | some arr =>
        cases arr <;> cases hD : f.recipientDesignatedLiable with
        | none => cases hI : f.invoiceContainsReverseChargeMention with | none => rfl | some b => cases b <;> rfl
        | some d => cases d <;> cases hI : f.invoiceContainsReverseChargeMention with | none => rfl | some b => cases b <;> rfl

theorem art307_4_final_recipient_transport_disqualifies (f : TriangulationFacts307)
    (hArr : f.transportArranger = some .finalRecipientOrThirdPartyForRecipient) :
    (evalArt307Triangulation f).recipientLiableArt307_4 = .doesNotApply ∧
    (evalArt307Triangulation f).icaNonTaxableArt268_8b = .doesNotApply := by
  have hCo := art307_4_independent_predicates_coextensive f
  unfold evalArt307Triangulation
  simp only [← hCo]
  unfold qualifiesArt268_8bIcaNonTaxable
  rw [hArr]
  by_cases h :
      ((!((f.resellerIsTaxablePerson && f.resellerNotEstablishedInRo && f.resellerRegisteredOtherEuMs) &&
        (f.icaPlaceInRomaniaArt276_1 && f.acquiredForOnwardSupplyInRo) &&
        (f.dispatchedFromDifferentEuMs && f.directTransportToFinalRecipient) &&
        ((f.recipientType == .taxablePerson || f.recipientType == .nonTaxableLegalPerson) &&
         f.recipientRegisteredArt316Or317))) = true)
  · simp [h]
  · simp [h]

/-- **Universal Invariants (`Art. 307(5)`, `HG 1/2016 pct. 66(1) & 81(2)`)**:
    1. Any regime excluded by `HG 1/2016 pct. 66(1)` NEVER triggers `Art. 307(5)`.
    2. An exit via import (`Art. 309`) NEVER triggers `Art. 307(5)`.
    3. On a covered non-import exit with unknown causer, `art307_5Applies = true` while `liableCauser = none`. -/
theorem art307_5_hg66_excluded_never_triggers (f : RegimeExitFacts307)
    (hExcl : f.regime.isExcludedByHg66_1 = true) :
    (evalArt307RegimeExit f).art307_5Applies = false ∧
    (evalArt307RegimeExit f).outcome = .regimeExcludedByHg66_1 := by
  unfold evalArt307RegimeExit
  simp [hExcl]

theorem art307_5_import_exit_never_triggers_art307_5 (f : RegimeExitFacts307)
    (hImp : f.exitsViaImportArt309 = true) :
    (evalArt307RegimeExit f).art307_5Applies = false := by
  unfold evalArt307RegimeExit
  rw [hImp]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp only [↓reduceIte]
  split <;> rfl

theorem art307_5_unknown_causer_preserves_applicability (f : RegimeExitFacts307)
    (hExcl : f.regime.isExcludedByHg66_1 = false)
    (hCov : f.regime.isCoveredArt295_1ad = true)
    (hExit : f.goodsExitRegime = true)
    (hNoImp : f.exitsViaImportArt309 = false)
    (hNone : f.exitCauser = none) :
    evalArt307RegimeExit f = ⟨true, .art307_5AppliesCauserUnidentified, none⟩ := by
  unfold evalArt307RegimeExit
  simp [hExcl, hCov, hExit, hNoImp, hNone]

/-- **Universal Invariants (`Art. 307(7)` & `HG 1/2016 pct. 89(7)`)**:
    1. Never transfers liability when supplier is not liable under `Art. 307(1)`.
    2. Never transfers liability when supplier has ANY Romanian fixed establishment (even non-participating). -/
theorem art307_7_never_applies_when_not_307_1 (f : FiscalRepFacts307)
    (hNot : f.supplierLiableUnderArt307_1 = false) :
    (evalArt307FiscalRep f).fiscalRepBecomesLiable = false ∧
    (evalArt307FiscalRep f).obligation = .notApplicableOtherPartyLiable := by
  unfold evalArt307FiscalRep
  simp [hNot]

theorem art307_7_ro_fe_never_uses_fiscal_rep (f : FiscalRepFacts307)
    (hFe : f.supplierEstablishment.hasRoFixedEstablishment = true)
    (h307 : f.supplierLiableUnderArt307_1 = true) :
    (evalArt307FiscalRep f).fiscalRepBecomesLiable = false ∧
    (evalArt307FiscalRep f).payer = .supplierArt307_1 := by
  unfold evalArt307FiscalRep
  simp only [h307, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFe]
  cases f.appointsFiscalRep with
  | none => exact ⟨rfl, rfl⟩
  | some b => cases b <;> exact ⟨rfl, rfl⟩

/-- When a supplier has a Romanian fixed establishment and `appointsFiscalRep = none`,
    supplier liability is retained (`payer = .supplierArt307_1`) while compliance is
    `.missingRepresentativeEvidence` (never affirmatively certified compliant under `HG VII pct. 89(6)-(7)`). -/
theorem art307_7_ro_fe_unknown_appointment_missing_evidence (f : FiscalRepFacts307)
    (hFe : f.supplierEstablishment.hasRoFixedEstablishment = true)
    (h307 : f.supplierLiableUnderArt307_1 = true)
    (hNone : f.appointsFiscalRep = none) :
    evalArt307FiscalRep f =
      ⟨.notNeededSupplierEstablishedInRo, .supplierArt307_1, .missingRepresentativeEvidence, false⟩ := by
  unfold evalArt307FiscalRep
  simp [h307, hFe, hNone]

/-- **Comprehensive Review Counterexample & Boundary Proofs (`Art. 307(1)-(7)`)**:
    Kernel-verifies every counterexample from independent review plus all statutory boundaries:
    1. `direct-US` (EUR 150.01 / excise / no scheme under `Art. 275(4)`) → `.invalidArt275_4RequiresValidIoss`
    2. `Art. 275(4)` at EUR 150.00 via EU intermediary → `.iossIntermediaryArt315_2` (`Art. 315^2(1)(b),(2)(b),(23)`)
    3. `Art. 275(3)` kept separate: EUR 150.01 / excise → `.beneficiaryArt307_6`
    4. `OSS-B2B`: Union OSS on property service to taxable buyer → NOT covered → `.beneficiaryArt307_6`
    5. `OSS-US-EUFE`: US seat + German FE (no RO FE) + Union OSS to RO unregistered non-taxable legal person → covered & displaced
    6. `OSS-private` & `OSS-s316`: `specialSchemeCoversSupply = true`, `specialSchemeExceptionApplied = false`
    7. `rep-EU-unknown` & `supply-EU-unknown`: missing appointment preserves uncertainty (`.needsMoreEvidence`)
    8. `rep-US-refused`: reasoned ANAF refusal (`pct. 89(3)`), mandate scope (`89(4)`), expiry (`89(5)`), RO FE relinquishment (`89(7)`)
    9. `chain-wrong-category` conflict, `legacy-C` rejection in `VatResidual_Gold`, `tri-noCarrier` undetermined, C-247/21 invoice mention
    10. `exit-inwardProcessing` (drawback excluded `HG 66(1)`), `exit-unknown` (`art307_5Applies = true`), internal-transit + import conflict. -/
theorem art307_review_counterexamples_and_boundaries :
    -- 1. direct-US: Art. 275(4) + EUR 150.01 -> invalidArt275_4RequiresValidIoss (NEVER assigns buyer debt!)
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .nonEuSeatNoEuFe, supplierRegisteredArt316 := false,
        supplyCategory := .importedDistanceSaleDirectRoArt275_4,
        supplierSpecialScheme := .iossArt315_2,
        iossIsExciseGoods := some false, iossIntrinsicValueEurCents := some 15001,
        iossFilingRoute := some .euEstablishedIntermediaryArt315_2b,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false
      }) = .value ⟨.invalidArt275_4RequiresValidIoss, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    -- 2. Art. 275(4) at EUR 150.00 non-excise via EU intermediary -> iossIntermediaryArt315_2
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .nonEuSeatNoEuFe, supplierRegisteredArt316 := false,
        supplyCategory := .importedDistanceSaleDirectRoArt275_4,
        supplierSpecialScheme := .iossArt315_2,
        iossIsExciseGoods := some false, iossIntrinsicValueEurCents := some 15000,
        iossFilingRoute := some .euEstablishedIntermediaryArt315_2b,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false,
        buyerIcaNonTaxableArt268_4 := some true
      }) = .value ⟨.iossIntermediaryArt315_2, .specialSchemeUsedInsteadOfArt316, .compliantDirectOrSpecialScheme, .doesNotApply, true, true, none⟩) ∧
    -- 3. Art. 275(3) kept separate: eligible Art. 268(4) buyer with EUR 150.01 non-excise -> IOSS not applicable -> beneficiaryArt307_6
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .nonEuSeatNoEuFe, supplierRegisteredArt316 := false,
        supplyCategory := .importedDistanceSaleOtherMsArt275_3,
        supplierSpecialScheme := .iossArt315_2,
        iossIsExciseGoods := some false, iossIntrinsicValueEurCents := some 15001,
        iossFilingRoute := some .euEstablishedIntermediaryArt315_2b,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false,
        buyerIcaNonTaxableArt268_4 := some true
      }) = .value ⟨.beneficiaryArt307_6, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    -- 4. OSS-B2B: Union OSS on Art. 278(4) property service to taxable business -> NOT covered -> beneficiaryArt307_6
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplyCategory := .serviceArt278_4, supplierSpecialScheme := .unionOssArt315,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false
      }) = .value ⟨.beneficiaryArt307_6, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    -- 5. OSS-US-EUFE: US seat + German FE (no RO FE) + Union OSS to unregistered RO non-taxable legal person -> covered & displaced
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .nonEuSeatWithOtherEuFeNoRoFe, supplierRegisteredArt316 := false,
        supplyCategory := .serviceArt278_4, supplierSpecialScheme := .unionOssArt315,
        buyerType := .nonTaxableLegalPerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false
      }) = .value ⟨.supplierArt307_1, .specialSchemeUsedInsteadOfArt316, .compliantDirectOrSpecialScheme, .doesNotApply, true, true, none⟩) ∧
    -- 6. OSS-private: specialSchemeCoversSupply=true, specialSchemeExceptionApplied=false
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplyCategory := .serviceArt278_4, supplierSpecialScheme := .unionOssArt315,
        buyerType := .privateConsumer, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false
      }) = .value ⟨.supplierArt307_1, .specialSchemeUsedInsteadOfArt316, .compliantDirectOrSpecialScheme, .doesNotApply, true, false, none⟩) ∧
    -- 7. OSS-s316: supplier holds Art. 316 -> specialSchemeCoversSupply=true, specialSchemeExceptionApplied=false
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplyCategory := .serviceArt278_4, supplierSpecialScheme := .unionOssArt315,
        buyerType := .nonTaxableLegalPerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false
      }) = .value ⟨.supplierArt307_1, .specialSchemeUsedInsteadOfArt316, .compliantDirectOrSpecialScheme, .doesNotApply, true, false, none⟩) ∧
    -- 8. supply-EU-unknown: missing fiscalRepAppointed preserves needsMoreEvidence (never defaults to false!)
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplyCategory := .otherSupplyArt275Or278,
        buyerType := .privateConsumer, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false,
        fiscalRepAppointed := none
      }) = .value ⟨.needsMoreEvidence, .optionalEuArt307_7a, .missingRepresentativeEvidence, .doesNotApply, false, false, none⟩) ∧
    -- 9. rep-US-refused: reasoned ANAF refusal separates payer (supplierArt307_1) from compliance (anafRefusedMandatePct89_3)
    ((evalArt307FiscalRep {
        supplierLiableUnderArt307_1 := true, supplierEstablishment := .nonEuSeatNoEuFe,
        appointsFiscalRep := some true, repHasRoEconomicSeatArt266_2a := some true,
        repRegisteredArt316 := some true, isSingleFiscalRepForAllRoOps := some true,
        anafDecision := some .refusedReasonedDecision
      }) = ⟨.mandatoryNonEuArt307_7b, .supplierArt307_1, .anafRefusedMandatePct89_3, false⟩) ∧
    -- 10. Non-participating RO FE with fiscal rep triggers HG 89(7) relinquishment
    ((evalArt307FiscalRep {
        supplierLiableUnderArt307_1 := true, supplierEstablishment := .nonEuSeatWithNonParticipatingRoFe,
        appointsFiscalRep := some true
      }) = ⟨.mustRelinquishFiscalRepHasRoFePct89_7, .supplierArt307_1, .mustRelinquishFiscalRepPct89_7, false⟩) ∧
    -- 11. chain-wrong-category: complete triangulation facts with ordinary category -> conflictingFacts
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplyCategory := .otherSupplyArt275Or278,
        buyerType := .nonTaxableLegalPerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := true,
        triangulation := some {
          resellerIsTaxablePerson := true, resellerNotEstablishedInRo := true,
          resellerRegisteredOtherEuMs := true, icaPlaceInRomaniaArt276_1 := true,
          acquiredForOnwardSupplyInRo := true, dispatchedFromDifferentEuMs := true,
          directTransportToFinalRecipient := true, transportArranger := some .thirdPartyOnBehalfOfReseller,
          recipientType := .nonTaxableLegalPerson, recipientRegisteredArt316Or317 := true,
          recipientDesignatedLiable := some true, invoiceContainsReverseChargeMention := some true
        }
      }) = .value ⟨.conflictingFacts, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    -- 12. legacy-C in VatResidual_Gold: C arranging transport (false) disqualifies triangulation in BOTH payerForSupply307 and isIcaInScope268!
    ((payerForSupply307 {
        taxableHere := true, supplierOutside := true, supplier316 := true, supplierSME310_2 := false,
        recipientRO := true, recipientTaxable := false, recipientLegal := true,
        recipient316 := false, recipient317 := true, service278_2 := false, network275 := false,
        triangle := some ⟨true, true, true, true, false, true, true⟩,
        ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      }) = .value .supplier) ∧
    ((isIcaInScope268 {
        buyer := .ordinary, kind := .ordinary, forValueOrDeemed := true, placeRO := true,
        supplierTaxableNonSME := true, priorNetBani := 0, yearNetInclThisBani := 100000000,
        opted := true, exempt294hToN := false,
        triangle := some ⟨true, true, true, true, false, true, true⟩,
        customsEndsRO := false
      }) = true) ∧
    -- 13. tri-noCarrier: unknown transport arranger returns undeterminedMissingEvidence (NEVER doesNotApply!)
    ((evalArt307Triangulation {
        resellerIsTaxablePerson := true, resellerNotEstablishedInRo := true,
        resellerRegisteredOtherEuMs := true, icaPlaceInRomaniaArt276_1 := true,
        acquiredForOnwardSupplyInRo := true, dispatchedFromDifferentEuMs := true,
        directTransportToFinalRecipient := true, transportArranger := none,
        recipientType := .taxablePerson, recipientRegisteredArt316Or317 := true,
        recipientDesignatedLiable := some true, invoiceContainsReverseChargeMention := some true
      }) = ⟨.undeterminedMissingEvidence, .undeterminedMissingEvidence, .missingRequiredFacts⟩) ∧
    -- 14. exit-inwardProcessing drawback excluded under HG 66(1), exit-unknown keeps art307_5Applies=true, internal transit + import conflicts
    ((evalArt307RegimeExit ⟨.inwardProcessingDrawbackExcludedHg66_1, true, false, some .goodsOwnerOrHolder⟩) =
      ⟨false, .regimeExcludedByHg66_1, none⟩) ∧
    ((evalArt307RegimeExit ⟨.vatWarehouseQualifyingArt295_1a8, true, false, none⟩) =
      ⟨true, .art307_5AppliesCauserUnidentified, none⟩) ∧
    ((evalArt307RegimeExit ⟨.internalCustomsTransitArt295_1d, true, true, some .carrierOrCustomsDeclarant⟩) =
      ⟨false, .conflictingInternalTransitWithImportArt309, none⟩) ∧
    -- 15. Services-only Art. 317 (HG 90(3)): toggling buyerRegisteredArt317 never breaks 275(4), 275(3), or 275(2) coverage!
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplyCategory := .importedDistanceSaleDirectRoArt275_4,
        supplierSpecialScheme := .iossArt315_2,
        iossIsExciseGoods := some false, iossIntrinsicValueEurCents := some 15000,
        iossFilingRoute := some .euEstablishedIntermediaryArt315_2b,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := true,
        buyerIcaNonTaxableArt268_4 := some true
      }) = .value ⟨.iossIntermediaryArt315_2, .specialSchemeUsedInsteadOfArt316, .compliantDirectOrSpecialScheme, .doesNotApply, true, false, none⟩) ∧
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplyCategory := .intraEuDistanceSaleArt275_2,
        supplierSpecialScheme := .unionOssArt315,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := true,
        buyerIcaNonTaxableArt268_4 := some true
      }) = .value ⟨.supplierArt307_1, .specialSchemeUsedInsteadOfArt316, .compliantDirectOrSpecialScheme, .doesNotApply, true, false, none⟩) ∧
    -- 16. OSS-legal-317-supplierFalse vs supplierTrue agree on specialSchemeCoversSupply = false (Art. 278(1)(b))
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplyCategory := .serviceArt278_4, supplierSpecialScheme := .unionOssArt315,
        buyerType := .nonTaxableLegalPerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := true
      }) = .value ⟨.beneficiaryArt307_6, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplyCategory := .serviceArt278_4, supplierSpecialScheme := .unionOssArt315,
        buyerType := .nonTaxableLegalPerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := true,
        fiscalRepAppointed := some false
      }) = .value ⟨.supplierArt307_1, .optionalEuArt307_7a, .compliantDirectOrSpecialScheme, .doesNotApply, false, false, none⟩) ∧
    -- 17. ioss-and-SME-direct / intermediary / missing rejected as conflictingFacts, while Art. 275(3) without IOSS preserves SME!
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplierEffectiveArt310_2Exemption := true,
        supplyCategory := .importedDistanceSaleDirectRoArt275_4,
        supplierSpecialScheme := .iossArt315_2,
        iossIsExciseGoods := some false, iossIntrinsicValueEurCents := some 15000,
        iossFilingRoute := none,
        buyerType := .privateConsumer, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false
      }) = .value ⟨.conflictingFacts, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplierEffectiveArt310_2Exemption := true,
        supplyCategory := .importedDistanceSaleOtherMsArt275_3,
        supplierSpecialScheme := .none,
        buyerType := .privateConsumer, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false
      }) = .value ⟨.exemptEuSmeArt310_2, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    -- 18. supply-euSeatWithNonParticipatingRoFe-None retains supplierArt307_1 with missingRepresentativeEvidence!
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatWithNonParticipatingRoFe, supplierRegisteredArt316 := false,
        supplyCategory := .otherSupplyArt275Or278,
        buyerType := .privateConsumer, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false,
        fiscalRepAppointed := none
      }) = .value ⟨.supplierArt307_1, .notNeededSupplierEstablishedInRo, .missingRepresentativeEvidence, .doesNotApply, false, false, none⟩) ∧
    -- 19. Invalid distance-sale buyer premise rejected for ALL THREE categories (275(2), 275(3), 275(4)),
    --     both seller registrations (316 false/true), with and without OSS/IOSS scheme!
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplyCategory := .intraEuDistanceSaleArt275_2, supplierSpecialScheme := .unionOssArt315,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        buyerIcaNonTaxableArt268_4 := some false, fiscalRepAppointed := some false
      }) = .value ⟨.conflictingFacts, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplyCategory := .intraEuDistanceSaleArt275_2, supplierSpecialScheme := .none,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        buyerIcaNonTaxableArt268_4 := some false, fiscalRepAppointed := some false
      }) = .value ⟨.conflictingFacts, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplyCategory := .importedDistanceSaleOtherMsArt275_3, supplierSpecialScheme := .iossArt315_2,
        iossIsExciseGoods := some false, iossIntrinsicValueEurCents := some 15000,
        iossFilingRoute := some .euEstablishedIntermediaryArt315_2b,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        buyerIcaNonTaxableArt268_4 := some false, fiscalRepAppointed := some false
      }) = .value ⟨.conflictingFacts, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplyCategory := .importedDistanceSaleOtherMsArt275_3, supplierSpecialScheme := .none,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        buyerIcaNonTaxableArt268_4 := some false, fiscalRepAppointed := some false
      }) = .value ⟨.conflictingFacts, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplyCategory := .importedDistanceSaleOtherMsArt275_3, supplierSpecialScheme := .none,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := true,
        buyerIcaNonTaxableArt268_4 := some false, fiscalRepAppointed := some false
      }) = .value ⟨.conflictingFacts, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    ((evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplyCategory := .importedDistanceSaleOtherMsArt275_3, supplierSpecialScheme := .none,
        buyerType := .taxablePerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := false,
        buyerIcaNonTaxableArt268_4 := some true
      }) = .value ⟨.beneficiaryArt307_6, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) := by
  decide +kernel

end RoFiscal.L2.Art307_Gold
