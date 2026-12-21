-- ABOUTME: Verified Fiscal Code Title VII VAT special regimes: travel agencies (Art. 311), second-hand/art/collectibles/antiques margin scheme (Art. 312), EUR 150 FX and whole-leu rounding (Art. 315^4), and SGR commencement/scope/centralizer (Arts. 315^5, 315^6).
-- ABOUTME: Preserves all 7 protected supported rows (311(2),(3),(10) and 315^5(3)-(6)) and all legacy VATSpecial_Gold / VatResidual_Gold / TitleVII_Gold paths intact.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Generated.CF.T08
import RoFiscal.Parameters.Vat

namespace RoFiscal.L2.Art311_315s6_SpecialVat_Gold

open RoFiscal.Core

/-- Corpus leaf pins for Title VII VAT special-regime Arts. 311, 312, 315^4, 315^5, and 315^6. -/
def art311_315s6CorpusPins : List RoFiscal.Corpus.ArtRec :=
  [ RoFiscal.Generated.CF.T08.a_31100
  , RoFiscal.Generated.CF.T08.a_31200
  , RoFiscal.Generated.CF.T08.a_31504
  , RoFiscal.Generated.CF.T08.a_31505
  , RoFiscal.Generated.CF.T08.a_31506 ]

/-- Exact half-up `suta marita` VAT extraction from a signed VAT-inclusive amount in bani. -/
private def extractInsideVatBani (grossInclVatBani : Int) (vatRatePct : Nat) : Int :=
  if grossInclVatBani ≥ 0 then
    (Core.roundHalfUpDivNat (grossInclVatBani.toNat * vatRatePct) (100 + vatRatePct) : Int)
  else
    -((Core.roundHalfUpDivNat ((-grossInclVatBani).toNat * vatRatePct) (100 + vatRatePct) : Int))

/-- Exact half-up output VAT calculation on a VAT-exclusive base in bani. -/
private def computeForwardVatBani (netBaseBani : Nat) (vatRatePct : Nat) : Nat :=
  Core.roundHalfUpDivNat (netBaseBani * vatRatePct) 100

-- The caller supplies the rate applicable to the transaction. The 2025 change
-- replaced 19/9/5 with 21/11. Only standard rates apply to a taxable TOMS margin.
private def standardRate (rate : Nat) : Bool := rate == 19 || rate == 21

/-- The class of `Art. 291` rate a good bears: the standard rate of alin. (1), the reduced rate of
    alin. (2), or the second reduced rate of alin. (3) (repealed from `2025-08-01`). -/
inductive Art291RateClass where
  | standard
  | reducedArt291_2
  | secondReducedArt291_3
  deriving Repr, DecidableEq

/-- The first day of the stored VAT text, the first step of the standard rate schedule. -/
private def firstCoveredDay : Day := RoFiscal.Parameters.Vat.standardVatRate.earliest.first

/-- The rate of a class on a day, in whole percent, read from the dated schedules of `Art. 291`.
    A class with no rate on that day is blocked with `blocked`. -/
private def ratePctOn (cls : Art291RateClass) (day : Day) (blocked : Blocker) : Verdict Nat :=
  let pct := fun (rate : Rate) => rate.num * 100 / rate.den
  match cls with
  | .standard => (RoFiscal.Parameters.Vat.standardVatRate.eval day).map pct
  | .reducedArt291_2 => (RoFiscal.Parameters.Vat.reducedVatRate.eval day).map pct
  | .secondReducedArt291_3 =>
      (RoFiscal.Parameters.Vat.secondReducedVatRate.eval day).bind fun r =>
        match r with
        | some rate => .value (pct rate)
        | none => .blocked blocked

private def goodsOrComponentRate (rate : Nat) : Bool :=
  standardRate rate || rate == 11 || rate == 9 || rate == 5

/-- First Mon-Fri working day of October in `year` (Art. 315^4(1) reference day). -/
def firstWorkingDayOfOctober (year : Int) : Day :=
  let oct1 := ymd year 10 1
  let dow := Int.emod (oct1 + 3) 7
  if dow == 5 then oct1 + 2
  else if dow == 6 then oct1 + 1
  else oct1

/-- Exact Art. 315^4(2) whole-leu rounding from ten-thousandths of a leu:
    rounds up when the fractional part is `≥ 50` bani (`≥ 5000` ten-thousandths), down below 50 bani. -/
def roundArt315_4ToWholeLeu (tenThousandthsOfLeu : Nat) : Nat :=
  Core.roundHalfUpDivNat tenThousandthsOfLeu 10000

/-!
## 1. Article 311(1), (4)–(9), (11)–(12) — Travel Agency Scope, Margin/Exemptions, Input VAT Denial, Invoicing & Records
(Protected `supported` rows `311(2)`, `311(3)`, `311(10)` remain untouched on `VATSpecial_Gold.evalToms`.)
-/

inductive Art311TripGeography where
  | whollyInsideEu
  | whollyOutsideEu
  | mixedInsideAndOutsideEu
  | unknown
  deriving Repr, DecidableEq

inductive Art311Track where
  | travelAgencyDefinitionAndIntermediaryExclusionArt311_1_9
      (suppliesOrIntermediatesTravelServicesOrTourOperatorArt311_1 : Option Bool)
      (actsStrictlyAsIntermediaryUnderArt286_4_eArt311_9 : Option Bool)
  | tomsMarginExemptionInputVatAndInvoicingArt311_4_5_6_8
      (customerPaymentInclVatBani : Option Nat)
      (directThirdPartyCostsInclVatBani : Option Nat)
      (tripGeography : Art311TripGeography)
      (nonEuDirectCostsInclVatBani : Option Nat)
      (supplyDay : Option Day)
      (directCostsSupportMarginAllocationArt311_5 : Option Bool)
  | normalRegimeComponentInvoicingAndSeparateRecordsArt311_7_11_12
      (validlyAppliesNormalTaxationUnderArt311_10 : Option Bool)
      (componentCostExVatBani : Option Nat)
      (allocatedAgencyMarginBani : Option Nat)
      (componentVatRatePct : Option Nat)
      (performsBothNormalAndSpecialRegimeOperations : Option Bool)
      (keepsAdditionalTomsRecordsArt311_7 : Option Bool)
      (keepsSeparateAccountingRecordsPerRegimeArt311_12 : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art311Facts where
  track : Art311Track
  deriving Repr, DecidableEq

inductive Art311OutcomeStatus where
  | qualifiesAsTravelAgencyUnderArt311_1
  | excludedIntermediaryUnderArt286_4_eArt311_9
  | notATravelAgencyUnderArt311_1
  | tomsTaxableMarginInsideEuArt311_4
  | tomsExemptDeemedIntermediaryServiceOutsideEuArt311_5
  | tomsMixedProportionalMarginArt311_5
  | tomsNegativeMarginUnresolvedInPrimaryStatuteArt311_4
  | tomsMixedTripNeedsNonEuCostShareArt311_5
  | invalidNonEuCostShareArt311_5
  | mixedTripAllocationNotEstablishedArt311_5
  | normalRegimeComponentBaseIncludesMarginArt311_11
  | normalRegimeRecordsCompliantArt311_7_12
  | recordsNonCompliantMissingAdditionalOrSeparateBooksArt311_7_12
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art311DirectCostInputVatRule where
  | dependsOnServiceRegime
  | deductionAndRefundDeniedSubjectToArt297_4Art311_6
  | governedByNormalRegimeRules
  | notApplicableOutsideToms
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art311InvoiceDisclosureRule where
  | dependsOnServiceRegime
  | prohibitedSeparateVatDisclosureOnCustomerInvoiceArt311_8
  | mustInvoiceEachComponentSeparatelyAtItsOwnRateArt311_11
  | notApplicableOutsideToms
  | needsEvidence
  deriving Repr, DecidableEq

structure Art311Result where
  outcomeStatus : Art311OutcomeStatus
  directCostInputVatRule : Art311DirectCostInputVatRule
  invoiceDisclosureRule : Art311InvoiceDisclosureRule
  taxableBaseBani : Option Nat
  outputVatBani : Option Nat
  deriving Repr, DecidableEq

/-- Evaluates Art. 311(1) travel-agency/tour-operator definition, Art. 311(9) Art. 286(4)(e) intermediary
    exclusion, Art. 311(4)-(5) & HG 1/2016 Titlul VII pct. 85(3)-(4) VAT-inclusive traveler price margin
    extraction (`suta marita`) and wholly-outside-EU deemed-intermediary exemption (which exempts the
    service with 0 VAT even if direct costs exceed traveler payment), Art. 311(6) direct-cost VAT
    deduction/refund denial (subject to Art. 297(4)), Art. 311(8) separate VAT disclosure ban, Art. 311(11)
    normal-regime component invoicing including profit margin, and Art. 311(7)/(12) additional and
    separate books compliance (never bypassed when record flags are omitted). -/
def evalArt311TravelAgencyScopeMarginInvoicingAndRecords (f : Art311Facts) :
    Verdict Art311Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, .needsEvidence, .needsEvidence, none, none⟩
  | .travelAgencyDefinitionAndIntermediaryExclusionArt311_1_9 isAgOpt interOpt =>
      if interOpt == some true then
        .value ⟨.excludedIntermediaryUnderArt286_4_eArt311_9, .notApplicableOutsideToms, .notApplicableOutsideToms, none, none⟩
      else if isAgOpt == some false then
        .value ⟨.notATravelAgencyUnderArt311_1, .notApplicableOutsideToms, .notApplicableOutsideToms, none, none⟩
      else if isAgOpt == some true && interOpt == some false then
        -- Agency status alone does not establish a special-regime single service.
        .value ⟨.qualifiesAsTravelAgencyUnderArt311_1, .dependsOnServiceRegime, .dependsOnServiceRegime, none, none⟩
      else
        .value ⟨.needsEvidence, .needsEvidence, .needsEvidence, none, none⟩
  | .tomsMarginExemptionInputVatAndInvoicingArt311_4_5_6_8 payInclOpt costOpt geo nonEuOpt dayOpt allocationOpt =>
      let deny6 := Art311DirectCostInputVatRule.deductionAndRefundDeniedSubjectToArt297_4Art311_6
      let ban8 := Art311InvoiceDisclosureRule.prohibitedSeparateVatDisclosureOnCustomerInvoiceArt311_8
      if dayOpt.any (· < firstCoveredDay) then .blocked (.beforeCoverage firstCoveredDay)
      else match geo with
      | .whollyOutsideEu =>
          .value ⟨.tomsExemptDeemedIntermediaryServiceOutsideEuArt311_5, deny6, ban8, some 0, some 0⟩
      | .unknown =>
          .value ⟨.needsEvidence, deny6, ban8, none, none⟩
      | .whollyInsideEu | .mixedInsideAndOutsideEu =>
          let pending (status : Art311OutcomeStatus) : Verdict Art311Result :=
            .value ⟨status, deny6, ban8, none, none⟩
          -- HG nr. 1/2016 Titlul VII pct. 85(3) lit. d): the margin bears the standard rate of the supply day.
          let tax (gross : Nat) (status : Art311OutcomeStatus) : Verdict Art311Result :=
            match dayOpt with
            | none => pending .needsEvidence
            | some day =>
                (ratePctOn .standard day (.outOfScope 31191)).bind fun rate =>
                  let vat := (extractInsideVatBani (gross : Int) rate).toNat
                  .value ⟨status, deny6, ban8, some (gross - vat), some vat⟩
          if geo == .mixedInsideAndOutsideEu && allocationOpt == some false then
            pending .mixedTripAllocationNotEstablishedArt311_5
          else match payInclOpt, costOpt with
          | some payIncl, some cost =>
              if payIncl < cost then
                pending .tomsNegativeMarginUnresolvedInPrimaryStatuteArt311_4
              else if geo == .whollyInsideEu then
                tax (payIncl - cost) .tomsTaxableMarginInsideEuArt311_4
              else if cost == 0 || nonEuOpt.any (· > cost) then
                pending .invalidNonEuCostShareArt311_5
              else
                -- Art. 311(5) exempts the non-EU part without prescribing a cost ratio.
                match nonEuOpt, allocationOpt with
                | some nonEuCost, some true =>
                    let euGross := ((payIncl - cost) * (cost - nonEuCost) + cost / 2) / cost
                    tax euGross .tomsMixedProportionalMarginArt311_5
                | none, _ => pending .tomsMixedTripNeedsNonEuCostShareArt311_5
                | _, _ => pending .needsEvidence
          | _, _ => pending .needsEvidence
  | .normalRegimeComponentInvoicingAndSeparateRecordsArt311_7_11_12 normOpt compCostOpt margOpt compRateOpt bothOpt addRecOpt sepRecOpt =>
      if normOpt == some true then
        let result (status : Art311OutcomeStatus) (base vat : Option Nat) : Verdict Art311Result :=
          .value ⟨status, .governedByNormalRegimeRules, .mustInvoiceEachComponentSeparatelyAtItsOwnRateArt311_11, base, vat⟩
        let missingBooks := addRecOpt == some false || sepRecOpt == some false
        let booksKnown := missingBooks || (addRecOpt == some true && sepRecOpt == some true)
        if compRateOpt.any (fun r => r != 0 && !goodsOrComponentRate r) then
          .blocked (.outOfScope 31192)
        else if bothOpt.isNone || (bothOpt == some true && !booksKnown) then
          result .needsEvidence none none
        else
          let failed := bothOpt == some true && missingBooks
          match compCostOpt, margOpt, compRateOpt with
          | some c, some m, some rate =>
              let base := c + m
              let status := if failed then Art311OutcomeStatus.recordsNonCompliantMissingAdditionalOrSeparateBooksArt311_7_12
                else Art311OutcomeStatus.normalRegimeComponentBaseIncludesMarginArt311_11
              result status (some base) (some (computeForwardVatBani base rate))
          | none, none, none =>
              if failed then result .recordsNonCompliantMissingAdditionalOrSeparateBooksArt311_7_12 none none
              else if bothOpt == some true then result .normalRegimeRecordsCompliantArt311_7_12 none none
              else result .needsEvidence none none
          | _, _, _ => result .needsEvidence none none
      else if normOpt == some false then
        if addRecOpt == some false || (bothOpt == some true && sepRecOpt == some false) then
          .value ⟨.recordsNonCompliantMissingAdditionalOrSeparateBooksArt311_7_12, .deductionAndRefundDeniedSubjectToArt297_4Art311_6, .prohibitedSeparateVatDisclosureOnCustomerInvoiceArt311_8, none, none⟩
        else if addRecOpt == some true && (bothOpt == some false || sepRecOpt == some true) then
          .value ⟨.normalRegimeRecordsCompliantArt311_7_12, .deductionAndRefundDeniedSubjectToArt297_4Art311_6, .prohibitedSeparateVatDisclosureOnCustomerInvoiceArt311_8, none, none⟩
        else
          .value ⟨.needsEvidence, .deductionAndRefundDeniedSubjectToArt297_4Art311_6, .prohibitedSeparateVatDisclosureOnCustomerInvoiceArt311_8, none, none⟩
      else
        .value ⟨.needsEvidence, .needsEvidence, .needsEvidence, none, none⟩

/-!
## 2. Article 312(1)–(5), (11) — Second-Hand/Art/Collectibles/Antiques Qualification, Channels, Exclusions, Margin Base & Exempt Exports
-/

inductive Art312GoodsCategory where
  | workOfArtArt312_1_a
  | collectibleArt312_1_b
  | antiqueArt312_1_c
  | secondHandGoodsArt312_1_d
  | excludedPreciousStonesOrNormItem
  | unknown
  deriving Repr, DecidableEq

/-- Subtype of Art. 312(1)(a) work of art distinguishing uncapped points 1, 2, 3, 5 from the
    strict 1–8 copy cap (tapestries/copper enamels, points 4 & 6) and 1–30 copy cap (photographs, point 7). -/
inductive Art312WorkOfArtSubtype where
  | paintingPrintSculptureOrCeramicNoCopyCapArt312_1_a_1_2_3_5
  | tapestryOrCopperEnamelMax8CopiesArt312_1_a_4_6
  | artistPhotographMax30CopiesArt312_1_a_7
  | unknown
  deriving Repr, DecidableEq

inductive Art312AcquisitionChannel where
  | euNonTaxablePersonArt312_2_a
  | euExemptResaleArt292_2_gArt312_2_b
  | euSmallEnterpriseCapitalGoodsArt312_2_c
  | euAnotherMarginSchemeDealerArt312_2_d
  | directImportArtCollectibleAntiqueArt312_3_a
  | artFromAuthorOrSuccessorVatDueArt312_3_b
  | artFromNonDealerTaxablePersonArt312_3_c
  | otherIneligibleChannel
  | unknown
  deriving Repr, DecidableEq

private def requiresMarginOption : Art312AcquisitionChannel → Bool
  | .directImportArtCollectibleAntiqueArt312_3_a
  | .artFromAuthorOrSuccessorVatDueArt312_3_b
  | .artFromNonDealerTaxablePersonArt312_3_c => true
  | _ => false

inductive Art312EligibilityTrack where
  | goodsQualificationAndPriceComponentsArt312_1
      (category : Art312GoodsCategory)
      (antiqueAgeYears : Option Nat)
      (workOfArtSubtype : Option Art312WorkOfArtSubtype)
      (editionCopyCountIfTapestryEnamelPhoto : Option Nat)
      (actsAsTaxableDealerOrPublicAuctionOrganizerArt312_1_e_f : Option Bool)
      (baseConsiderationBani : Option Nat)
      (linkedSubsidiesAndIncidentalChargesBani : Option Nat)
      (priceReductionsBani : Option Nat)
  | eligibilityChannelsExclusionsAndMarginBaseArt312_2_3_4_5_11
      (channel : Art312AcquisitionChannel)
      (optionExercisedForArt312_3Channel : Option Bool)
      (acquiredFromArt293_Or_294ExemptOrRefundedSupplierArt312_11_a : Option Bool)
      (isExemptIcsOfNewMeansOfTransportArt312_11_b : Option Bool)
      (qualifiesForArt312_5ExemptionListArt294_1_a_b_h_n_p : Option Bool)
      (sellingPriceBani : Option Nat)
      (purchaseOrArt289ImportBaseBani : Option Nat)
      (importVatDueOrPaidIfArt312_3_aBani : Option Nat)
      (rateClass : Option Art291RateClass)
      (supplyDay : Option Day)
  | unknown
  deriving Repr, DecidableEq

structure Art312EligibilityFacts where
  track : Art312EligibilityTrack
  deriving Repr, DecidableEq

inductive Art312EligibilityOutcomeStatus where
  | qualifiesAsArt312EligibleGoodAndDealerArt312_1
  | notATaxableDealerArt312_1
  | disqualifiedGoodAgeCopyLimitOrExcludedItemArt312_1
  | excludedFromMarginSchemeUnderArt312_11
  | ineligibleAcquisitionChannelOrOptionNotExercisedArt312_2_3
  | marginSchemeExemptExportOrPrivilegedSupplyArt312_5
  | marginSchemeTaxablePositiveMarginArt312_4
  | marginSchemeNegativeMarginNoVatPoint86_5
  | marginSchemeZeroMarginNoVatArt312_4
  | needsEvidence
  deriving Repr, DecidableEq

structure Art312EligibilityResult where
  outcomeStatus : Art312EligibilityOutcomeStatus
  computedPriceOrEffectivePurchaseBani : Option Nat
  taxableMarginExVatBani : Option Nat
  outputVatBani : Option Nat
  deriving Repr, DecidableEq

/-- Evaluates Art. 312(1) goods/dealer/auctioneer definitions and selling/purchase price components
    (including antique `> 100` years, explicit work-of-art subtype requiring `1..8` copies for tapestries/
    enamels and `1..30` copies for artist photographs while rejecting `0` copies and impossible negative
    prices under Art. 312(1)(g)), Art. 312(11) statutory exclusions, all four Art. 312(2) mandatory
    channels and all three Art. 312(3) optional channels, Art. 312(4) margin base (including
    `art289 + importVat` for direct imports and no output VAT on a loss per point 86(5)), and Art. 312(5). -/
def evalArt312SecondHandArtEligibilityMarginAndExclusion (f : Art312EligibilityFacts) :
    Verdict Art312EligibilityResult :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none, none⟩
  | .goodsQualificationAndPriceComponentsArt312_1 cat ageOpt artSub copiesOpt dealerOpt baseOpt incOpt redOpt =>
      let invalidPrice : Bool :=
        match baseOpt, incOpt, redOpt with
        | some b, some i, some r => decide (r > b + i)
        | _, _, _ => false
      if invalidPrice then
        .blocked (.conflict 31292 31292)
      else
        let computedPrice : Option Nat :=
          match baseOpt, incOpt, redOpt with
          | some b, some i, some r => some (b + i - r)
          | _, _, _ => none
        if dealerOpt == some false then
            .value ⟨.notATaxableDealerArt312_1, computedPrice, none, none⟩
          else if computedPrice.isNone && (baseOpt.isSome || incOpt.isSome || redOpt.isSome) then
            .value ⟨.needsEvidence, none, none, none⟩
          else
            match cat with
            | .unknown => .value ⟨.needsEvidence, computedPrice, none, none⟩
            | .excludedPreciousStonesOrNormItem =>
                .value ⟨.disqualifiedGoodAgeCopyLimitOrExcludedItemArt312_1, computedPrice, none, none⟩
            | .antiqueArt312_1_c =>
                match ageOpt, dealerOpt with
                | some age, some true =>
                    if age > 100 then
                      .value ⟨.qualifiesAsArt312EligibleGoodAndDealerArt312_1, computedPrice, none, none⟩
                    else
                      .value ⟨.disqualifiedGoodAgeCopyLimitOrExcludedItemArt312_1, computedPrice, none, none⟩
                | _, _ => .value ⟨.needsEvidence, computedPrice, none, none⟩
            | .workOfArtArt312_1_a =>
                match artSub, copiesOpt, dealerOpt with
                | none, _, _ | some .unknown, _, _ =>
                    .value ⟨.needsEvidence, computedPrice, none, none⟩
                | some .paintingPrintSculptureOrCeramicNoCopyCapArt312_1_a_1_2_3_5, _, some true =>
                    .value ⟨.qualifiesAsArt312EligibleGoodAndDealerArt312_1, computedPrice, none, none⟩
                | some .tapestryOrCopperEnamelMax8CopiesArt312_1_a_4_6, some c, some true =>
                    if c == 0 then
                      .blocked (.conflict 31291 31291)
                    else if c ≤ 8 then
                      .value ⟨.qualifiesAsArt312EligibleGoodAndDealerArt312_1, computedPrice, none, none⟩
                    else
                      .value ⟨.disqualifiedGoodAgeCopyLimitOrExcludedItemArt312_1, computedPrice, none, none⟩
                | some .artistPhotographMax30CopiesArt312_1_a_7, some c, some true =>
                    if c == 0 then
                      .blocked (.conflict 31291 31291)
                    else if c ≤ 30 then
                      .value ⟨.qualifiesAsArt312EligibleGoodAndDealerArt312_1, computedPrice, none, none⟩
                    else
                      .value ⟨.disqualifiedGoodAgeCopyLimitOrExcludedItemArt312_1, computedPrice, none, none⟩
                | _, _, _ => .value ⟨.needsEvidence, computedPrice, none, none⟩
            | .collectibleArt312_1_b | .secondHandGoodsArt312_1_d =>
                if dealerOpt == some true then
                  .value ⟨.qualifiesAsArt312EligibleGoodAndDealerArt312_1, computedPrice, none, none⟩
                else
                  .value ⟨.needsEvidence, computedPrice, none, none⟩
  | .eligibilityChannelsExclusionsAndMarginBaseArt312_2_3_4_5_11 ch opt3Opt exclAOpt exclBOpt ex5Opt sellOpt buyOpt impVatOpt classOpt dayOpt =>
      if dayOpt.any (· < firstCoveredDay) then .blocked (.beforeCoverage firstCoveredDay)
      else if exclAOpt == some true || exclBOpt == some true then
        .value ⟨.excludedFromMarginSchemeUnderArt312_11, none, none, none⟩
      else if ch == .otherIneligibleChannel || (requiresMarginOption ch && opt3Opt == some false) then
        .value ⟨.ineligibleAcquisitionChannelOrOptionNotExercisedArt312_2_3, none, none, none⟩
      else if ch != .directImportArtCollectibleAntiqueArt312_3_a && (exclAOpt.isNone || exclBOpt.isNone) then
        .value ⟨.needsEvidence, none, none, none⟩
      else
        if ch == .unknown || (requiresMarginOption ch && opt3Opt.isNone) then
          .value ⟨.needsEvidence, none, none, none⟩
        else if ex5Opt == some true then
          .value ⟨.marginSchemeExemptExportOrPrivilegedSupplyArt312_5, none, some 0, some 0⟩
        else if ex5Opt.isNone then
          .value ⟨.needsEvidence, none, none, none⟩
        else
          let effBuyOpt : Option Nat :=
            match ch, buyOpt, impVatOpt with
            | .directImportArtCollectibleAntiqueArt312_3_a, some base, some impVat => some (base + impVat)
            | .directImportArtCollectibleAntiqueArt312_3_a, _, _ => none
            | _, some p, _ => some p
            | _, none, _ => none
          match sellOpt, effBuyOpt with
          | some sell, some effBuy =>
              if sell < effBuy then
                .value ⟨.marginSchemeNegativeMarginNoVatPoint86_5, some effBuy, some 0, some 0⟩
              else if sell == effBuy then
                .value ⟨.marginSchemeZeroMarginNoVatArt312_4, some effBuy, some 0, some 0⟩
              else if let (some cls, some day) := (classOpt, dayOpt) then
                -- HG nr. 1/2016 Titlul VII pct. 86 lit. c): the margin bears the rate of the good on the supply day.
                (ratePctOn cls day (.outOfScope 31293)).bind fun rate =>
                  let grossMargin := sell - effBuy
                  let vat := (extractInsideVatBani (grossMargin : Int) rate).toNat
                  let netMargin := grossMargin - vat
                  .value ⟨.marginSchemeTaxablePositiveMarginArt312_4, some effBuy, some netMargin, some vat⟩
              else
                .value ⟨.needsEvidence, effBuyOpt, none, none⟩
          | _, _ => .value ⟨.needsEvidence, effBuyOpt, none, none⟩

/-!
## 3. Article 312(6)–(10), (12)–(15) — Dealer/Buyer Deduction, Art. 312(9) Deduction Date, Invoicing, Mixed-Regime Records & Public Auctions
-/

inductive Art312ComplianceTrack where
  | dealerAndBuyerDeductionTimingAndInvoicingArt312_6_7_8_9_10_12
      (channel : Art312AcquisitionChannel)
      (dealerElectsNormalTaxationArt312_7 : Option Bool)
      (supplyIsArt312_5ExemptUnderMarginScheme : Option Bool)
      (outputVatChargeabilityDate : Option Day)
      (excludedUnderArt312_11 : Option Bool)
      (optionExercisedForArt312_3Channel : Option Bool)
  | returnPeriodRecordsMixedRegimeAndAuctionsArt312_13_14_15
      (actsAsPublicAuctionOrganizerArt312_15 : Option Bool)
      (performsBothNormalAndSpecialRegimeOperationsArt312_14 : Option Bool)
      (establishesMarginVatPerArt322_323Period : Option Bool)
      (keepsMarginSchemeRecordsArt312_13 : Option Bool)
      (keepsSeparateRecordsPerRegimeArt312_14 : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art312ComplianceFacts where
  track : Art312ComplianceTrack
  deriving Repr, DecidableEq

inductive Art312ComplianceOutcomeStatus where
  | marginSchemeAppliesDealerAndBuyerDeductionDeniedNoSeparateVatArt312_6_10_12
  | marginSchemeExemptExportBuyerDeductionDeniedNoSeparateVatArt312_5_10_12
  | normalTaxationElectedDealerDeductionAllowedOnOutputChargeabilityDateArt312_7_8_9
  | normalTaxationElectedNoArt312_8InputDeductionChannelArt312_7
  | normalTaxationWithoutMarginOptionArt312_3
  | ineligibleAcquisitionChannelNormalVatRulesApplyArt312_2_3_7
  | excludedFromMarginSchemeUnderArt312_11
  | dealerRecordsCompliantArt312_13_14
  | dealerRecordsNonCompliantArt312_13_14
  | publicAuctionOrganizerRecordsCompliantArt312_13_14_15
  | publicAuctionOrganizerRecordsNonCompliantArt312_13_14_15
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art312DealerDeductionRight where
  | deniedUnderArt312_6
  | allowedOnOutputVatChargeabilityDateArt312_8_9
  | noSpecialArt312_8DeductionGround
  | splitPerRegimeDeniedOnMarginNormalOnStandardArt312_6_14
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art312BuyerDeductionRight where
  | deniedUnderArt312_10
  | governedByNormalVatRules
  | splitPerRegimeDeniedOnMarginNormalOnStandardArt312_10_14
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art312InvoiceVatRule where
  | separateVatDisclosureProhibitedArt312_12
  | standardNormalRegimeInvoicingApplies
  | splitPerRegimeNoSeparateVatOnMarginStandardOnNormalArt312_12_14
  | needsEvidence
  deriving Repr, DecidableEq

structure Art312ComplianceResult where
  outcomeStatus : Art312ComplianceOutcomeStatus
  dealerDeductionRight : Art312DealerDeductionRight
  buyerDeductionRight : Art312BuyerDeductionRight
  invoiceVatRule : Art312InvoiceVatRule
  dealerDeductionEntitlementDateArt312_9 : Option Day
  deriving Repr, DecidableEq

/-- Evaluates Art. 312(6)-(10), (12)-(15) across ALL Art. 312(2)-(3) channels: validates channel
    eligibility before applying margin-scheme or Art. 312(7) normal-election rules, enforces dealer/buyer
    deduction bans and separate VAT disclosure ban on margin supplies, links Art. 312(8)(a)-(b) input
    deduction to output VAT chargeability date under Art. 312(9), distinguishes mixed-regime split rights
    under Art. 312(14), and distinguishes public auction organizers (Art. 312(15)) from ordinary dealers. -/
def evalArt312DeductionOptionInvoicingRecordsAndAuctions (f : Art312ComplianceFacts) :
    Verdict Art312ComplianceResult :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, .needsEvidence, .needsEvidence, .needsEvidence, none⟩
  | .dealerAndBuyerDeductionTimingAndInvoicingArt312_6_7_8_9_10_12 ch normalOpt ex5Opt chgDateOpt excludedOpt opt3Opt =>
      let pending : Verdict Art312ComplianceResult :=
        .value ⟨.needsEvidence, .needsEvidence, .needsEvidence, .needsEvidence, none⟩
      -- Art. 312(9): the deduction right arises on the chargeability day, so that day is tested first.
      if chgDateOpt.any (· < firstCoveredDay) then .blocked (.beforeCoverage firstCoveredDay)
      else if ch == .otherIneligibleChannel then
        .value ⟨.ineligibleAcquisitionChannelNormalVatRulesApplyArt312_2_3_7, .noSpecialArt312_8DeductionGround, .governedByNormalVatRules, .standardNormalRegimeInvoicingApplies, none⟩
      else if excludedOpt == some true then
        .value ⟨.excludedFromMarginSchemeUnderArt312_11, .noSpecialArt312_8DeductionGround, .governedByNormalVatRules, .standardNormalRegimeInvoicingApplies, none⟩
      -- A dealer's own direct import of art cannot be an EU purchase or a new vehicle.
      else if ch == .unknown || (ch != .directImportArtCollectibleAntiqueArt312_3_a && excludedOpt.isNone) then
        pending
      else if normalOpt == some true || (requiresMarginOption ch && opt3Opt == some false) then
        let normalStatus (elected : Art312ComplianceOutcomeStatus) :=
          if normalOpt == some true then elected else .normalTaxationWithoutMarginOptionArt312_3
        match ch with
        | .directImportArtCollectibleAntiqueArt312_3_a
        | .artFromAuthorOrSuccessorVatDueArt312_3_b =>
            let status := if chgDateOpt.isSome then
                normalStatus .normalTaxationElectedDealerDeductionAllowedOnOutputChargeabilityDateArt312_7_8_9
              else Art312ComplianceOutcomeStatus.needsEvidence
            .value ⟨status, .allowedOnOutputVatChargeabilityDateArt312_8_9, .governedByNormalVatRules, .standardNormalRegimeInvoicingApplies, chgDateOpt⟩
        | _ =>
            .value ⟨normalStatus .normalTaxationElectedNoArt312_8InputDeductionChannelArt312_7, .noSpecialArt312_8DeductionGround, .governedByNormalVatRules, .standardNormalRegimeInvoicingApplies, none⟩
      else if normalOpt.isNone || (requiresMarginOption ch && opt3Opt.isNone) then
        pending
      else
        let status := match ex5Opt with
          | none => Art312ComplianceOutcomeStatus.needsEvidence
          | some true => Art312ComplianceOutcomeStatus.marginSchemeExemptExportBuyerDeductionDeniedNoSeparateVatArt312_5_10_12
          | some false => Art312ComplianceOutcomeStatus.marginSchemeAppliesDealerAndBuyerDeductionDeniedNoSeparateVatArt312_6_10_12
        .value ⟨status, .deniedUnderArt312_6, .deniedUnderArt312_10, .separateVatDisclosureProhibitedArt312_12, none⟩
  | .returnPeriodRecordsMixedRegimeAndAuctionsArt312_13_14_15 auctOpt mixedOpt perVatOpt recOpt sepRecOpt =>
      let pending : Verdict Art312ComplianceResult :=
        .value ⟨.needsEvidence, .needsEvidence, .needsEvidence, .needsEvidence, none⟩
      match auctOpt, mixedOpt with
      | some isAuct, some mixed =>
          let checks := if mixed then [perVatOpt, recOpt, sepRecOpt] else [perVatOpt, recOpt]
          let failed := checks.contains (some false)
          if !failed && checks.contains none then pending
          else
            let status := match isAuct, failed with
              | true, true => Art312ComplianceOutcomeStatus.publicAuctionOrganizerRecordsNonCompliantArt312_13_14_15
              | true, false => Art312ComplianceOutcomeStatus.publicAuctionOrganizerRecordsCompliantArt312_13_14_15
              | false, true => Art312ComplianceOutcomeStatus.dealerRecordsNonCompliantArt312_13_14
              | false, false => Art312ComplianceOutcomeStatus.dealerRecordsCompliantArt312_13_14
            if mixed then
              .value ⟨status,
                      .splitPerRegimeDeniedOnMarginNormalOnStandardArt312_6_14,
                      .splitPerRegimeDeniedOnMarginNormalOnStandardArt312_10_14,
                      .splitPerRegimeNoSeparateVatOnMarginStandardOnNormalArt312_12_14,
                      none⟩
            else
              .value ⟨status, .deniedUnderArt312_6, .deniedUnderArt312_10, .separateVatDisclosureProhibitedArt312_12, none⟩
      | _, _ => pending

/-!
## 4. Article 315^4(1)–(2) — Annual EUR 150 Special Scheme FX Conversion & Whole-Leu Half-Up Rounding
-/

structure Art315_4FxFacts where
  applicableYear : Option Int
  rateReferenceDate : Option Day
  eurToRonRateTenThousandths : Option Nat
  consignmentIntrinsicValueBani : Option Nat
  deriving Repr, DecidableEq

inductive Art315_4OutcomeStatus where
  | validRateConvertedAndWithinEur150ThresholdArt315_4
  | validRateConvertedAndExceedsEur150ThresholdArt315_4
  | validRateConvertedCeilingComputedArt315_4
  | invalidRateDateNotFirstWorkingDayOfPrecedingOctoberArt315_4_1
  | invalidZeroExchangeRateArt315_4_1
  | needsEvidence
  deriving Repr, DecidableEq

inductive Art315_4RoundingDirection where
  | alreadyWholeLeuArt315_4_2
  | roundedUpAtOrAbove50BaniArt315_4_2
  | roundedDownBelow50BaniArt315_4_2
  | undetermined
  deriving Repr, DecidableEq

structure Art315_4FxResult where
  outcomeStatus : Art315_4OutcomeStatus
  expectedOctoberRateDay : Option Day
  roundedCeilingLei : Option Nat
  roundingDirection : Art315_4RoundingDirection
  deriving Repr, DecidableEq

/-- Evaluates Art. 315^4(1)-(2): blocks an `applicableYear` before coverage (the rate applies from
    1 January of that year), verifies that the EUR/RON exchange rate reference date is the
    first working day of October of `applicableYear - 1` and the rate is positive, converts EUR 150 for
    Art. 315^2(1) and Art. 315^3(1), applies exact whole-leu rounding (`≥ 50` bani up, `< 50` bani down),
    and optionally tests a RON consignment against the rounded whole-leu ceiling. -/
def evalArt315_4SpecialSchemeFxAndWholeLeuRounding (f : Art315_4FxFacts) :
    Verdict Art315_4FxResult :=
  match f.applicableYear with
  | none => .value ⟨.needsEvidence, none, none, .undetermined⟩
  | some yr =>
      if ymd yr 1 1 < firstCoveredDay then
        .blocked (.beforeCoverage firstCoveredDay)
      else
        let expectedDay := firstWorkingDayOfOctober (yr - 1)
        if f.rateReferenceDate.any (· != expectedDay) then
          .value ⟨.invalidRateDateNotFirstWorkingDayOfPrecedingOctoberArt315_4_1, some expectedDay, none, .undetermined⟩
        else if f.eurToRonRateTenThousandths == some 0 then
          .value ⟨.invalidZeroExchangeRateArt315_4_1, some expectedDay, none, .undetermined⟩
        else
          match f.rateReferenceDate, f.eurToRonRateTenThousandths with
          | some _, some rate4 =>
              let raw := 150 * rate4
              let roundedLei := roundArt315_4ToWholeLeu raw
              let dir :=
                if raw % 10000 == 0 then Art315_4RoundingDirection.alreadyWholeLeuArt315_4_2
                else if raw % 10000 ≥ 5000 then Art315_4RoundingDirection.roundedUpAtOrAbove50BaniArt315_4_2
                else Art315_4RoundingDirection.roundedDownBelow50BaniArt315_4_2
              let status := match f.consignmentIntrinsicValueBani with
                | none => Art315_4OutcomeStatus.validRateConvertedCeilingComputedArt315_4
                | some consBani =>
                    if consBani ≤ roundedLei * 100 then Art315_4OutcomeStatus.validRateConvertedAndWithinEur150ThresholdArt315_4
                    else Art315_4OutcomeStatus.validRateConvertedAndExceedsEur150ThresholdArt315_4
              .value ⟨status, some expectedDay, some roundedLei, dir⟩
          | _, _ => .value ⟨.needsEvidence, some expectedDay, none, .undetermined⟩

/-!
## 5. Articles 315^5(1), (2), (7) & 315^6 — SGR Commencement (1 Jan 2025), HG 1074/2021 Definitions, Chain Exclusion & Year-End Centralizing Document
(Protected `supported` rows `315^5(3)-(6)` remain untouched on `VatResidual_Gold.evalSgrAdminYearEnd315_5`.)
-/

inductive Art315_5SgrChainRole where
  | producer
  | distributor
  | retailer
  | sgrAdministratorHg1074Art18
  | otherNonSgrEntity
  | unknown
  deriving Repr, DecidableEq

inductive Art315_5Track where
  | sgrDefinitionsAndChainExclusionArt315_5_1_2
      (operationDate : Option Day)
      (actorRole : Option Art315_5SgrChainRole)
      (isHg1074SgrPackagingAndDepositArt315_5_1 : Option Bool)
      (grossAmountInclDepositBani : Option Nat)
      (sgrDepositBani : Option Nat)
  | sgrAdministratorCentralizingDocumentArt315_5_7
      (settlementYear : Option Int)
      (hasSequentialOrderNumberArt315_5_7_a : Option Bool)
      (hasChargeabilityDateArt315_5_7_b : Option Bool)
      (statesSignedDifferenceExVatArt315_5_7_c : Option Bool)
      (depositsReceivedBani : Option Nat)
      (depositsReturnedBani : Option Nat)
      (appliedVatRatePct : Option Nat)
      (statesVatRateAndSignedVatInLeiArt315_5_7_d : Option Bool)
  | unknown
  deriving Repr, DecidableEq

structure Art315_5Facts where
  track : Art315_5Track
  deriving Repr, DecidableEq

inductive Art315_5OutcomeStatus where
  | sgrDepositExcludedFromVatScopeAcrossChainArt315_5_2
  | sgrAdministratorSubjectToYearEndCentralizerArt315_5_3_to_7
  | outsideSgrScopeSubjectToGeneralVatRulesArt315_5_1
  | invalidDepositExceedsGrossAmountArt315_5_2
  | sgrCentralizingDocumentCompletePositiveVatArt315_5_7
  | sgrCentralizingDocumentCompleteZeroBalanceArt315_5_7
  | sgrCentralizingDocumentCompleteNegativeVatReductionArt315_5_7
  | sgrCentralizingDocumentIncompleteMissingMandatoryElementArt315_5_7
  | needsEvidence
  deriving Repr, DecidableEq

structure Art315_5Result where
  outcomeStatus : Art315_5OutcomeStatus
  netVatBaseOrSignedDiffExVatBani : Option Int
  signedCollectedVatBani : Option Int
  deriving Repr, DecidableEq

/-- Evaluates Art. 315^6 (1 January 2025 statutory commencement of Art. 315^5), Art. 315^5(1) HG 1074/2021
    definitions (distinguishing the SGR administrator's year-end regime from general non-SGR items),
    Art. 315^5(2) exclusion of SGR deposits from VAT consideration across producers, distributors, and
    retailers (leaving underlying product VAT `none` rather than false `0.00 lei`), and Art. 315^5(7)
    mandatory elements (a)-(d) of the SGR administrator's year-end centralizing document with distinct
    positive, zero-balance, and negative-reduction statuses. The first chargeable event is 31 December
    2025, after the 1 August 2025 change to the 21% standard rate (Art. 291). The supplied rate must be the
    standard rate in force on 31 December of the year, read from the Art. 291 schedule. -/
def evalArt315_5And315_6SgrCommencementScopeAndCentralizer (f : Art315_5Facts) :
    Verdict Art315_5Result :=
  match f.track with
  | .unknown => .value ⟨.needsEvidence, none, none⟩
  | .sgrDefinitionsAndChainExclusionArt315_5_1_2 opDateOpt role isSgrOpt grossOpt depOpt =>
      match opDateOpt with
      | none => .value ⟨.needsEvidence, none, none⟩
      | some d =>
          if d < firstCoveredDay then
            .blocked (.beforeCoverage firstCoveredDay)
          else if isSgrOpt == some false || role == some .otherNonSgrEntity then
            .value ⟨.outsideSgrScopeSubjectToGeneralVatRulesArt315_5_1, none, none⟩
          else
            match role, isSgrOpt with
            | some .producer, some true | some .distributor, some true | some .retailer, some true =>
                match grossOpt, depOpt with
                | some g, some dep =>
                    if dep > g then
                      .value ⟨.invalidDepositExceedsGrossAmountArt315_5_2, none, none⟩
                    else
                      .value ⟨.sgrDepositExcludedFromVatScopeAcrossChainArt315_5_2, some ((g - dep : Nat) : Int), none⟩
                | _, _ => .value ⟨.needsEvidence, none, none⟩
            | some .sgrAdministratorHg1074Art18, some true =>
                .value ⟨.sgrAdministratorSubjectToYearEndCentralizerArt315_5_3_to_7, none, none⟩
            | _, _ => .value ⟨.needsEvidence, none, none⟩
  | .sgrAdministratorCentralizingDocumentArt315_5_7 yrOpt ordOpt chgOpt diffOpt recOpt retOpt rateOpt dOpt =>
      match yrOpt with
      | none => .value ⟨.needsEvidence, none, none⟩
      | some yr =>
          if ymd yr 12 31 < firstCoveredDay then
            .blocked (.beforeCoverage firstCoveredDay)
          else
            (ratePctOn .standard (ymd yr 12 31) (.outOfScope 31559)).bind fun yearEndRate =>
              if rateOpt.any (· != yearEndRate) then
                .blocked (.outOfScope 31559)
              else
                let elements := [ordOpt, chgOpt, diffOpt, dOpt]
                let incomplete := elements.contains (some false)
                match recOpt, retOpt, rateOpt with
                | some recB, some retB, some rate =>
                    let grossDiff : Int := (recB : Int) - (retB : Int)
                    let vat := extractInsideVatBani grossDiff rate
                    let status :=
                      if incomplete then Art315_5OutcomeStatus.sgrCentralizingDocumentIncompleteMissingMandatoryElementArt315_5_7
                      else if elements.contains none then Art315_5OutcomeStatus.needsEvidence
                      else if grossDiff < 0 then Art315_5OutcomeStatus.sgrCentralizingDocumentCompleteNegativeVatReductionArt315_5_7
                      else if grossDiff == 0 then Art315_5OutcomeStatus.sgrCentralizingDocumentCompleteZeroBalanceArt315_5_7
                      else Art315_5OutcomeStatus.sgrCentralizingDocumentCompletePositiveVatArt315_5_7
                    .value ⟨status, some (grossDiff - vat), some vat⟩
                | _, _, _ =>
                    if incomplete then
                      .value ⟨.sgrCentralizingDocumentIncompleteMissingMandatoryElementArt315_5_7, none, none⟩
                    else .value ⟨.needsEvidence, none, none⟩

/-!
## 6. Universal Lean Proofs & Kernel Regressions
-/

theorem art311_intermediary_under_286_4_e_always_excluded (isAg : Option Bool) :
    evalArt311TravelAgencyScopeMarginInvoicingAndRecords
      ⟨.travelAgencyDefinitionAndIntermediaryExclusionArt311_1_9 isAg (some true)⟩ =
    .value ⟨.excludedIntermediaryUnderArt286_4_eArt311_9, .notApplicableOutsideToms, .notApplicableOutsideToms, none, none⟩ := by
  rfl

theorem art311_outside_eu_always_exempt_even_on_negative_margin
    (payIncl cost nonEu : Option Nat) (day : Option Day) (allocation : Option Bool)
    (hd : day.any (· < firstCoveredDay) = false) :
    evalArt311TravelAgencyScopeMarginInvoicingAndRecords
      ⟨.tomsMarginExemptionInputVatAndInvoicingArt311_4_5_6_8 payIncl cost .whollyOutsideEu nonEu day allocation⟩ =
    .value ⟨.tomsExemptDeemedIntermediaryServiceOutsideEuArt311_5,
            .deductionAndRefundDeniedSubjectToArt297_4Art311_6,
            .prohibitedSeparateVatDisclosureOnCustomerInvoiceArt311_8,
            some 0, some 0⟩ := by
  simp only [evalArt311TravelAgencyScopeMarginInvoicingAndRecords, hd]
  rfl

theorem art312_exclusion_11_a_always_blocks_margin_scheme
    (ch : Art312AcquisitionChannel) (o3 eb e5 : Option Bool) (s b iv : Option Nat)
    (r : Option Art291RateClass) (day : Option Day) (hd : day.any (· < firstCoveredDay) = false) :
    evalArt312SecondHandArtEligibilityMarginAndExclusion
      ⟨.eligibilityChannelsExclusionsAndMarginBaseArt312_2_3_4_5_11 ch o3 (some true) eb e5 s b iv r day⟩ =
    .value ⟨.excludedFromMarginSchemeUnderArt312_11, none, none, none⟩ := by
  simp only [evalArt312SecondHandArtEligibilityMarginAndExclusion, hd]
  rfl

theorem art312_import_loss_has_no_output_vat
    (sale base importVat : Nat) (rate : Option Art291RateClass) (day : Option Day)
    (hd : day.any (· < firstCoveredDay) = false) (loss : sale < base + importVat) :
    evalArt312SecondHandArtEligibilityMarginAndExclusion
      ⟨.eligibilityChannelsExclusionsAndMarginBaseArt312_2_3_4_5_11
        .directImportArtCollectibleAntiqueArt312_3_a (some true) none none (some false)
        (some sale) (some base) (some importVat) rate day⟩ =
    .value ⟨.marginSchemeNegativeMarginNoVatPoint86_5, some (base + importVat), some 0, some 0⟩ := by
  simp [evalArt312SecondHandArtEligibilityMarginAndExclusion, requiresMarginOption, hd, loss]

theorem art312_ineligible_channel_never_applies_margin_or_art312_7
    (normalOpt ex5Opt excluded optedIn : Option Bool) (chgDateOpt : Option Day)
    (hd : chgDateOpt.any (· < firstCoveredDay) = false) :
    evalArt312DeductionOptionInvoicingRecordsAndAuctions
      ⟨.dealerAndBuyerDeductionTimingAndInvoicingArt312_6_7_8_9_10_12
        .otherIneligibleChannel normalOpt ex5Opt chgDateOpt excluded optedIn⟩ =
    .value ⟨.ineligibleAcquisitionChannelNormalVatRulesApplyArt312_2_3_7,
            .noSpecialArt312_8DeductionGround,
            .governedByNormalVatRules,
            .standardNormalRegimeInvoicingApplies,
            none⟩ := by
  simp only [evalArt312DeductionOptionInvoicingRecordsAndAuctions, hd]
  rfl

theorem art312_normal_option_direct_import_links_deduction_to_output_chargeability
    (e5 : Option Bool) (d : Day) (hd : ¬ d < firstCoveredDay) :
    evalArt312DeductionOptionInvoicingRecordsAndAuctions
      ⟨.dealerAndBuyerDeductionTimingAndInvoicingArt312_6_7_8_9_10_12
        .directImportArtCollectibleAntiqueArt312_3_a (some true) e5 (some d) none none⟩ =
    .value ⟨.normalTaxationElectedDealerDeductionAllowedOnOutputChargeabilityDateArt312_7_8_9,
            .allowedOnOutputVatChargeabilityDateArt312_8_9,
            .governedByNormalVatRules,
            .standardNormalRegimeInvoicingApplies,
            some d⟩ := by
  simp [evalArt312DeductionOptionInvoicingRecordsAndAuctions, hd, requiresMarginOption]

theorem art315_4_whole_leu_rounding_half_up_exact (raw : Nat) :
    roundArt315_4ToWholeLeu raw =
      if raw % 10000 ≥ 5000 then raw / 10000 + 1 else raw / 10000 := by
  unfold roundArt315_4ToWholeLeu Core.roundHalfUpDivNat
  simp only [show (10000 : Nat) ≠ 0 by omega, ↓reduceIte]
  split <;> split <;> omega

theorem art315_6_before_coverage_is_blocked
    (d : Day) (hd : d < firstCoveredDay) (role : Option Art315_5SgrChainRole)
    (isSgr : Option Bool) (g dep : Option Nat) :
    evalArt315_5And315_6SgrCommencementScopeAndCentralizer
      ⟨.sgrDefinitionsAndChainExclusionArt315_5_1_2 (some d) role isSgr g dep⟩ =
    .blocked (.beforeCoverage firstCoveredDay) := by
  simp [evalArt315_5And315_6SgrCommencementScopeAndCentralizer, hd]

theorem art315_5_chain_exclusion_never_emits_zero_vat
    (d : Day) (hd : ¬ d < firstCoveredDay) (g dep : Nat) (hdep : ¬ dep > g) :
    evalArt315_5And315_6SgrCommencementScopeAndCentralizer
      ⟨.sgrDefinitionsAndChainExclusionArt315_5_1_2 (some d) (some .retailer) (some true) (some g) (some dep)⟩ =
    .value ⟨.sgrDepositExcludedFromVatScopeAcrossChainArt315_5_2, some ((g - dep : Nat) : Int), none⟩ := by
  simp [evalArt315_5And315_6SgrCommencementScopeAndCentralizer, hd, hdep]

-- Kernel regressions
example : firstWorkingDayOfOctober 2022 = ymd 2022 10 3 := by decide +kernel
example : firstWorkingDayOfOctober 2023 = ymd 2023 10 2 := by decide +kernel
example : firstWorkingDayOfOctober 2025 = ymd 2025 10 1 := by decide +kernel
example : roundArt315_4ToWholeLeu (150 * 49766) = 746 := by decide +kernel
example : roundArt315_4ToWholeLeu (150 * 49700) = 746 := by decide +kernel
example : roundArt315_4ToWholeLeu (150 * 49767) = 747 := by decide +kernel
example :
    evalArt311TravelAgencyScopeMarginInvoicingAndRecords
      ⟨.tomsMarginExemptionInputVatAndInvoicingArt311_4_5_6_8 (some 100000) (some 120000) .whollyOutsideEu none none none⟩ =
    .value ⟨.tomsExemptDeemedIntermediaryServiceOutsideEuArt311_5,
            .deductionAndRefundDeniedSubjectToArt297_4Art311_6,
            .prohibitedSeparateVatDisclosureOnCustomerInvoiceArt311_8,
            some 0, some 0⟩ := by decide +kernel
example :
    evalArt312SecondHandArtEligibilityMarginAndExclusion
      ⟨.goodsQualificationAndPriceComponentsArt312_1 .workOfArtArt312_1_a none (some .artistPhotographMax30CopiesArt312_1_a_7) none (some true) none none none⟩ =
    .value ⟨.needsEvidence, none, none, none⟩ := by decide +kernel
example :
    evalArt312SecondHandArtEligibilityMarginAndExclusion
      ⟨.goodsQualificationAndPriceComponentsArt312_1 .workOfArtArt312_1_a none (some .artistPhotographMax30CopiesArt312_1_a_7) (some 0) (some true) none none none⟩ =
    .blocked (.conflict 31291 31291) := by decide +kernel
example :
    evalArt315_4SpecialSchemeFxAndWholeLeuRounding ⟨some 2024, some (ymd 2023 10 2), some 47500, none⟩ =
    .blocked (.beforeCoverage (ymd 2025 1 1)) := by decide +kernel
example :
    evalArt315_4SpecialSchemeFxAndWholeLeuRounding ⟨some 2026, some (ymd 2025 10 1), some 0, none⟩ =
    .value ⟨.invalidZeroExchangeRateArt315_4_1, some (ymd 2025 10 1), none, .undetermined⟩ := by decide +kernel
example :
    evalArt315_5And315_6SgrCommencementScopeAndCentralizer
      ⟨.sgrAdministratorCentralizingDocumentArt315_5_7 (some 2025) (some true) (some true) (some true) (some 100000) (some 100000) (some 21) (some true)⟩ =
    .value ⟨.sgrCentralizingDocumentCompleteZeroBalanceArt315_5_7, some 0, some 0⟩ := by decide +kernel

/-- The TOMS margin bears the standard rate of its supply day, and an art. 312 margin the rate of its
    class on that day: 121 lei of margin with VAT holds 21 lei in 2027 and 19.32 lei only at 19% in 2025. -/
example :
    (evalArt311TravelAgencyScopeMarginInvoicingAndRecords
      ⟨.tomsMarginExemptionInputVatAndInvoicingArt311_4_5_6_8 (some 22100) (some 10000) .whollyInsideEu none
        (some (ymd 2027 3 1)) none⟩).map (·.outputVatBani) = .value (some 2100) ∧
    (evalArt311TravelAgencyScopeMarginInvoicingAndRecords
      ⟨.tomsMarginExemptionInputVatAndInvoicingArt311_4_5_6_8 (some 22100) (some 10000) .whollyInsideEu none
        (some (ymd 2025 3 1)) none⟩).map (·.outputVatBani) = .value (some 1932) ∧
    (evalArt311TravelAgencyScopeMarginInvoicingAndRecords
      ⟨.tomsMarginExemptionInputVatAndInvoicingArt311_4_5_6_8 (some 22100) (some 10000) .whollyInsideEu none
        (some (ymd 2024 12 31)) none⟩).map (·.outputVatBani) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt312SecondHandArtEligibilityMarginAndExclusion
      ⟨.eligibilityChannelsExclusionsAndMarginBaseArt312_2_3_4_5_11 .directImportArtCollectibleAntiqueArt312_3_a
        (some true) none none (some false) (some 22100) (some 10000) (some 0) (some .secondReducedArt291_3)
        (some (ymd 2026 3 1))⟩).map (·.outputVatBani) = .blocked (.outOfScope 31293) ∧
    (evalArt311TravelAgencyScopeMarginInvoicingAndRecords
      ⟨.tomsMarginExemptionInputVatAndInvoicingArt311_4_5_6_8 none none .whollyOutsideEu none
        (some (ymd 2024 12 31)) none⟩).map (·.outputVatBani) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt312SecondHandArtEligibilityMarginAndExclusion
      ⟨.eligibilityChannelsExclusionsAndMarginBaseArt312_2_3_4_5_11 .directImportArtCollectibleAntiqueArt312_3_a
        (some true) none none (some false) (some 12000) (some 10000) (some 0) none
        (some (ymd 2024 12 31))⟩).map (·.outputVatBani) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

end RoFiscal.L2.Art311_315s6_SpecialVat_Gold
