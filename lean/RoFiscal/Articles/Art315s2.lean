-- ABOUTME: Formalization of Romanian Fiscal Code Art. 315^2(1)-(27) Import One-Stop Shop (IOSS) special VAT scheme for imported distance sales.
-- ABOUTME: Covers scope, MSID selection, all-in rule and split (6)-(10) declarations, (15)-(17) removal grounds and Reg. 282/2011 Art. 58b(1)-(2) typed consequences, (21) dual-reading 29-Feb/working-day correction window, (18)-(23) per-state settled monthly returns with embedded (21) admissibility and EU MS validation, and (24)-(27) HG 74(5) VAT recovery and Art. 63c(2) records.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Articles.Art269_270s1
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.VatSpecial

open RoFiscal.Core

def iossConsignmentCapEurCents : Nat := 15000     -- EUR 150.00 (Arts. 270(15), 315^2(1), 315^3(1))
def ossCorrectionWindowYears : Nat := 3           -- Arts. 314(9), 315(11), 315^2(21)
def ossRecordRetentionYears : Nat := 10           -- Arts. 314(13), 315(15), 315^2(26), 315^3(7)

/-- `Art. 315^2(18),(18^1),(23)` monthly IOSS deadline: last calendar day of following month (incl. leap Feb 29). -/
def iossMonthlyDeadline (year : Int) (month : Nat) : Option Core.Date :=
  if month = 0 || 12 < month then none
  else if month < 12 then
    let nm := month + 1
    some { year := year, month := nm, day := daysInMonth year nm }
  else
    some { year := year + 1, month := 1, day := 31 }

/-- `Arts. 314(13), 315(15), 315^2(26), 315^3(7)` 10-year record retention end year. -/
def evalOssRecordsKeptThroughYear (operationYear : Nat) : Nat := operationYear + ossRecordRetentionYears

/-- `Art. 315^2(16)(a)`: Intermediary is deregistered after two consecutive calendar quarters of inactivity
    (oldest quarter first; `false` = did not act for any IOSS taxpayer). -/
def isIossIntermediaryRemovedForInactivity : List Bool → Bool
  | false :: false :: _ => true
  | _ :: rest => isIossIntermediaryRemovedForInactivity rest
  | [] => false

end RoFiscal.Articles.VatSpecial

namespace RoFiscal.Articles.Art315s2

open RoFiscal.Core RoFiscal.Procedure.CpfBridge

private def optDateValid315s2 : Option Core.Date → Bool
  | none => true
  | some d => d.isValid

private def bindV315s2 {α β : Type} (v : Verdict α) (f : α → Verdict β) : Verdict β :=
  match v with
  | .value a => f a
  | .ask q y n => .ask q (bindV315s2 y f) (bindV315s2 n f)
  | .blocked b => .blocked b

/-- Structured EU-27 Member State of consumption ISO codes (plus `"XI"` for Northern Ireland goods
    under the IE/NI Protocol and `"EL"`/`"GR"` for Greece). Rejects non-EU codes like `"US"` or `"ZZ"`. -/
private def isEuConsumptionMemberState (code : String) : Bool :=
  code == "AT" || code == "BE" || code == "BG" || code == "CY" || code == "CZ" ||
  code == "DE" || code == "DK" || code == "EE" || code == "EL" || code == "ES" ||
  code == "FI" || code == "FR" || code == "GR" || code == "HR" || code == "HU" ||
  code == "IE" || code == "IT" || code == "LT" || code == "LU" || code == "LV" ||
  code == "MT" || code == "NL" || code == "PL" || code == "PT" || code == "RO" ||
  code == "SE" || code == "SI" || code == "SK" || code == "XI"

/-- Canonicalizes the EU VAT alias for Greece (`"GR"` → `"EL"`) before both rate and per-state aggregation
    on sales and correction lists, while keeping Northern Ireland (`"XI"`) strictly separate. -/
private def canonicalEuConsumptionMemberState (code : String) : String :=
  if code == "GR" then "EL" else code

/-!
## 1. IOSS Scope, MSID Identification & Binding, All-In Rule, Split `(6)-(10)` Declarations & Code Exclusive Use
(`Art. 315^2(1)-(4),(6)-(10),(14)`)
-/

inductive IossEligibilityRoute315_2 where
  /-- `Art. 315^2(2)(a)`: supplier established in the EU using IOSS directly without an intermediary. -/
  | euEstablishedDirectArt315_2a
  /-- `Art. 315^2(2)(b)` & `(4)`: EU or non-EU supplier represented by exactly one EU-established intermediary. -/
  | representedBySingleEuIntermediaryArt315_2b
  /-- `Art. 315^2(2)(c)`: non-EU supplier established in a mutual-assistance third country dispatching from that same country. -/
  | thirdCountryMutualAssistanceDirectArt315_2c
deriving DecidableEq, Repr

inductive IossMsidBasis315_2 where
  /-- `Art. 315^2(1)(c) pct. 1`: non-EU supplier without EU fixed establishment choosing Romania. -/
  | directNonEuNoEuFeChoosesRoPct1
  /-- `Art. 315^2(1)(c) pct. 2`: non-EU supplier with ≥1 EU FE (including in Romania) choosing Romania (binds `choiceYear + 2`). -/
  | directNonEuWithRoFeChoosesRoPct2
  /-- `Art. 315^2(1)(c) pct. 3`: supplier with economic seat in Romania. -/
  | directEuEconomicSeatInRoPct3
  /-- `Art. 315^2(1)(c) pct. 4`: intermediary with economic seat in Romania. -/
  | intermediaryEuEconomicSeatInRoPct4
  /-- `Art. 315^2(1)(c) pct. 5`: non-EU intermediary with ≥1 EU FE (including in Romania) choosing Romania (binds `choiceYear + 2`). -/
  | intermediaryNonEuWithRoFeChoosesRoPct5
  /-- Another EU Member State is the Member State of Identification (Romanian `(7)-(10)` declarations do not apply). -/
  | otherEuMemberStateMsid
deriving DecidableEq, Repr

inductive IossSubsequentEvent315_2 where
  /-- No cessation or post-registration change requiring electronic notice under `Art. 315^2(6)/(10)`. -/
  | noChangeOrCessation
  /-- Cessation of IOSS-covered imported distance sales (`Art. 315^2(6)`). -/
  | cessationOfIossActivityArt315_2_6
  /-- Change in supplied IOSS registration particulars or activity affecting eligibility (`Art. 315^2(6)/(10)`). -/
  | changeOfDetailsOrEligibilityArt315_2_6_10
deriving DecidableEq, Repr

structure IossScopeMsid315_2Facts where
  operationDate : Core.Date
  consignmentIntrinsicValueEurCents : Option Nat := none
  isExcisableGood : Option Bool := none
  supplierRoute : IossEligibilityRoute315_2
  supplierEstablishedInEu : Option Bool := none
  /-- For `(2)(b)` & `(4)`: number of simultaneously appointed intermediaries (must be `some 1`). -/
  intermediaryCount : Option Nat := none
  /-- For `(2)(b)`: whether the appointed intermediary is established in the EU (`Art. 315^2(1)(b)`). -/
  intermediaryEstablishedInEu : Option Bool := none
  /-- For `(2)(c)`: whether the supplier is established in a third country with an EU mutual assistance agreement (e.g. Norway). -/
  establishedInSameMutualAssistanceCountry : Option Bool := none
  /-- For `(2)(c)`: whether the goods are dispatched from that same mutual-assistance third country. -/
  dispatchedFromMutualAssistanceCountry : Option Bool := none
  msidBasis : IossMsidBasis315_2
  /-- Calendar year in which Romania was chosen as MSID under `(1)(c) pct. 2` or `pct. 5` (must be in `[2021, operationDate.y]`, binds through `choiceYear + 2`). -/
  msidChoiceYear : Option Nat := none
  /-- `Art. 315^2(3)`: whether the taxpayer applies IOSS to ALL qualifying imported distance sales (`false` violates `(3)` without negating underlying eligibility). -/
  appliesToAllQualifyingSalesArt315_2_3 : Option Bool := none
  /-- `Art. 315^2(14)`: whether the allocated IOSS VAT ID is used exclusively for the IOSS special scheme (`false` violates `(14)` without negating underlying eligibility). -/
  codeUsedExclusivelyForIossArt315_2_14 : Option Bool := none
  /-- `Art. 315^2(6)`: electronic submission of pre-commencement IOSS declaration (distinct from later `(10)` updates). -/
  commencementNotificationElectronicArt315_2_6 : Option Bool := none
  /-- `Art. 315^2(7)(a)-(b)` / `(9)(a)-(b)`: taxpayer name and postal address included in pre-commencement declaration. -/
  taxpayerNameAndPostalAddressSupplied : Option Bool := none
  /-- `Art. 315^2(7)(c)` / `(9)(c)`: taxpayer electronic address AND websites included in pre-commencement declaration. -/
  taxpayerEmailAndWebsitesSupplied : Option Bool := none
  /-- Whether the taxpayer is registered for VAT under `Art. 316` (controls whether VAT ID is mandatory vs fallback national TIN under `(7)(d)/(9)(d)`). -/
  taxpayerRegisteredArt316 : Option Bool := none
  /-- `Art. 315^2(7)(d)` / `(9)(d)`: taxpayer VAT identification code supplied. -/
  taxpayerVatCodeSupplied : Option Bool := none
  /-- `Art. 315^2(7)(d)` / `(9)(d)`: fallback national tax identification number (TIN) supplied when not registered under `Art. 316`. -/
  taxpayerFallbackNationalTinSupplied : Option Bool := none
  /-- `Art. 315^2(8)(a)-(c)`: intermediary name, postal address and email supplied (when RO is MSID on intermediary route). -/
  intermediaryNamePostalEmailSuppliedArt315_2_8 : Option Bool := none
  /-- `Art. 315^2(8)(d)`: intermediary's own Romanian `Art. 316` VAT registration code supplied (fallback TIN does not suffice for an intermediary). -/
  intermediaryArt316VatCodeSuppliedArt315_2_8d : Option Bool := none
  /-- `Art. 315^2(9)(e)`: intermediary's individual registration code allocated under `Art. 315^2(12)` included in the represented client's declaration. -/
  representedClientIntermediaryCodeArt315_2_12SuppliedArt315_2_9e : Option Bool := none
  /-- `Art. 315^2(6)` & `(10)`: whether a subsequent cessation or detail/eligibility change occurred after commencement. -/
  subsequentNotificationEvent : Option IossSubsequentEvent315_2 := none
  /-- `Art. 315^2(6)` & `(10)`: whether that subsequent cessation or change was notified electronically to ANAF. -/
  subsequentEventNotifiedElectronically : Option Bool := none
deriving DecidableEq, Repr

inductive IossScopeMsid315_2Status where
  | eligibleAndCompliantRoMsid
  | eligibleRoMsidDeclarationIncomplete
  | eligibleRoMsidSubsequentNotificationMissingArt315_2_10
  | eligibleRoMsidSubsequentMissingPreCommencementUnverified
  | eligibleOtherEuMsid
  | excludedOverEur150CeilingArt315_2_1
  | excludedExcisableGoodsArt315_2_1
  | ineligibleMultipleOrMissingIntermediaryArt315_2_4
  | ineligibleRouteRequirementsNotMetArt315_2_2
  | violatesAllInRuleArt315_2_3
  | violatesCodeExclusiveUseArt315_2_14
  | conflictingScopeOrMsidFacts
  | missingScopeOrMsidEvidence
deriving DecidableEq, Repr

structure IossScopeMsid315_2Result where
  status : IossScopeMsid315_2Status
  /-- Underlying operation and route eligibility under `Art. 315^2(1)-(2),(4)`, kept distinct from `(3)/(14)` operational compliance breaches. -/
  iossEligible : Option Bool
  romaniaIsMsid : Option Bool
  /-- `Art. 315^2(1)(c) pct. 2` & `pct. 5`: year through which choosing Romania via a fixed establishment binds (`choiceYear + 2`). -/
  msidChoiceBindsThroughYear : Option Nat
  allInRuleCompliantArt315_2_3 : Option Bool
  codeExclusiveUseCompliantArt315_2_14 : Option Bool
  /-- `Art. 315^2(6)` commencement + `(7)` (direct) or `(8)` & `(9)` (intermediary), never negated by a later `(10)` event and never assumed true when particulars are omitted. -/
  preCommencementDeclarationsComplete : Option Bool
  /-- `Art. 315^2(6)` cessation / `(10)` change electronic notification compliance, evaluated separately from pre-commencement filings. -/
  subsequentNotificationCompliantArt315_2_10 : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def optMissing {α : Type} (o : Option α) (fk : FactKey) : List FactKey :=
  if o.isNone then [fk] else []

private def emptyScopeMsid315_2 (st : IossScopeMsid315_2Status) (mf : List FactKey := []) : IossScopeMsid315_2Result :=
  ⟨st, none, none, none, none, none, none, none, mf⟩

private def missingScope315_2 (f : IossScopeMsid315_2Facts) : List FactKey :=
  let isIntermediaryRoute : Bool := f.supplierRoute == .representedBySingleEuIntermediaryArt315_2b
  let isRoMsid : Bool := f.msidBasis != .otherEuMemberStateMsid
  let needsChoiceLockYear : Bool :=
    f.msidBasis == .directNonEuWithRoFeChoosesRoPct2 ||
    f.msidBasis == .intermediaryNonEuWithRoFeChoosesRoPct5
  optMissing f.isExcisableGood (.inputFact "f_is_excisable_good" []) ++
  optMissing f.consignmentIntrinsicValueEurCents (.inputFact "f_consignment_intrinsic_value_eur" []) ++
  (match f.supplierRoute with
   | .euEstablishedDirectArt315_2a =>
       optMissing f.supplierEstablishedInEu (.inputFact "f_supplier_established_in_eu" [])
   | .representedBySingleEuIntermediaryArt315_2b =>
       optMissing f.intermediaryCount (.inputFact "f_intermediary_count" []) ++
       optMissing f.intermediaryEstablishedInEu (.inputFact "f_intermediary_established_in_eu" [])
   | .thirdCountryMutualAssistanceDirectArt315_2c =>
       optMissing f.supplierEstablishedInEu (.inputFact "f_supplier_established_in_eu" []) ++
       optMissing f.establishedInSameMutualAssistanceCountry (.inputFact "f_established_in_same_mutual_assistance_country" []) ++
       optMissing f.dispatchedFromMutualAssistanceCountry (.inputFact "f_dispatched_from_mutual_assistance_country" [])) ++
  (if needsChoiceLockYear then optMissing f.msidChoiceYear (.inputFact "f_msid_choice_year" []) else []) ++
  optMissing f.appliesToAllQualifyingSalesArt315_2_3 (.inputFact "f_applies_to_all_qualifying_sales_art315_2_3" []) ++
  optMissing f.codeUsedExclusivelyForIossArt315_2_14 (.inputFact "f_code_used_exclusively_for_ioss_art315_2_14" []) ++
  (if isRoMsid then
     optMissing f.commencementNotificationElectronicArt315_2_6 (.inputFact "f_commencement_notification_electronic_art315_2_6" []) ++
     optMissing f.taxpayerNameAndPostalAddressSupplied (.inputFact "f_taxpayer_name_and_postal_address_supplied" []) ++
     optMissing f.taxpayerEmailAndWebsitesSupplied (.inputFact "f_taxpayer_email_and_websites_supplied" []) ++
     (if f.taxpayerVatCodeSupplied != some true then
        match f.taxpayerRegisteredArt316 with
        | none =>
            [.inputFact "f_taxpayer_registered_art316" []] ++
            optMissing f.taxpayerVatCodeSupplied (.inputFact "f_taxpayer_vat_code_supplied" [])
        | some true =>
            optMissing f.taxpayerVatCodeSupplied (.inputFact "f_taxpayer_vat_code_supplied" [])
        | some false =>
            optMissing f.taxpayerVatCodeSupplied (.inputFact "f_taxpayer_vat_code_supplied" []) ++
            optMissing f.taxpayerFallbackNationalTinSupplied (.inputFact "f_taxpayer_fallback_national_tin_supplied" [])
      else []) ++
     (if isIntermediaryRoute then
        optMissing f.intermediaryNamePostalEmailSuppliedArt315_2_8 (.inputFact "f_intermediary_name_postal_email_supplied_art315_2_8" []) ++
        optMissing f.intermediaryArt316VatCodeSuppliedArt315_2_8d (.inputFact "f_intermediary_art316_vat_code_supplied_art315_2_8d" []) ++
        optMissing f.representedClientIntermediaryCodeArt315_2_12SuppliedArt315_2_9e (.inputFact "f_represented_client_intermediary_code_art315_2_12_supplied_art315_2_9e" [])
      else []) ++
     optMissing f.subsequentNotificationEvent (.inputFact "f_subsequent_notification_event" []) ++
     (if f.subsequentNotificationEvent == some .cessationOfIossActivityArt315_2_6 ||
         f.subsequentNotificationEvent == some .changeOfDetailsOrEligibilityArt315_2_6_10 then
        optMissing f.subsequentEventNotifiedElectronically (.inputFact "f_subsequent_event_notified_electronically" [])
      else [])
   else [])

/-- Evaluates `Art. 315^2(7)(d)` / `(9)(d)`: VAT registration code if registered under `Art. 316`,
    or VAT code / fallback national TIN when not registered under `Art. 316`. -/
private def evalTaxpayerIdParticular315_2 (reg316 vatCode fallbackTin : Option Bool) : Option Bool :=
  match reg316 with
  | some true => vatCode
  | some false =>
      if vatCode == some true || fallbackTin == some true then some true
      else if vatCode == some false && fallbackTin == some false then some false
      else none
  | none =>
      if vatCode == some true then some true
      else if vatCode == some false && fallbackTin == some false then some false
      else none

def evalArt315s2ScopeMsidAndAllIn (f : IossScopeMsid315_2Facts) : Verdict IossScopeMsid315_2Result :=
  if !f.operationDate.isValid then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if f.operationDate.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else
    let isIntermediaryRoute : Bool := f.supplierRoute == .representedBySingleEuIntermediaryArt315_2b
    let isRoMsid : Bool := f.msidBasis != .otherEuMemberStateMsid
    let msidIsIntermediaryBasis : Bool :=
      f.msidBasis == .intermediaryEuEconomicSeatInRoPct4 ||
      f.msidBasis == .intermediaryNonEuWithRoFeChoosesRoPct5
    let msidIsDirectBasis : Bool :=
      f.msidBasis == .directNonEuNoEuFeChoosesRoPct1 ||
      f.msidBasis == .directNonEuWithRoFeChoosesRoPct2 ||
      f.msidBasis == .directEuEconomicSeatInRoPct3
    let hasPositiveIntermediaryCount : Bool :=
      match f.intermediaryCount with
      | some n => decide (0 < n)
      | none => false
    let routeMsidConflict : Bool :=
      (isIntermediaryRoute && msidIsDirectBasis) ||
      (!isIntermediaryRoute && msidIsIntermediaryBasis) ||
      (f.supplierRoute == .euEstablishedDirectArt315_2a &&
        (f.supplierEstablishedInEu == some false || hasPositiveIntermediaryCount ||
         f.msidBasis == .directNonEuNoEuFeChoosesRoPct1)) ||
      (f.supplierRoute == .thirdCountryMutualAssistanceDirectArt315_2c &&
        (f.supplierEstablishedInEu == some true || hasPositiveIntermediaryCount ||
         f.msidBasis == .directEuEconomicSeatInRoPct3 ||
         f.msidBasis == .directNonEuWithRoFeChoosesRoPct2)) ||
      (match f.msidChoiceYear with
        | some cy => decide (cy < 2021) || decide (f.operationDate.year < (cy : Int))
        | none => false)
    if routeMsidConflict then
      .value (emptyScopeMsid315_2 .conflictingScopeOrMsidFacts)
    else if f.isExcisableGood == some true then
      .value ⟨.excludedExcisableGoodsArt315_2_1, some false, some isRoMsid, none, none, none, none, none, []⟩
    else if (match f.consignmentIntrinsicValueEurCents with
              | some v => decide (RoFiscal.Articles.VatSpecial.iossConsignmentCapEurCents < v)
              | none => false) then
      .value ⟨.excludedOverEur150CeilingArt315_2_1, some false, some isRoMsid, none, none, none, none, none, []⟩
    else if isIntermediaryRoute &&
            (match f.intermediaryCount with | some n => n != 1 | none => false) then
      .value ⟨.ineligibleMultipleOrMissingIntermediaryArt315_2_4, some false, some isRoMsid, none, none, none, none, none, []⟩
    else if isIntermediaryRoute && f.intermediaryEstablishedInEu == some false then
      .value ⟨.ineligibleRouteRequirementsNotMetArt315_2_2, some false, some isRoMsid, none, none, none, none, none, []⟩
    else if f.supplierRoute == .thirdCountryMutualAssistanceDirectArt315_2c &&
            (f.establishedInSameMutualAssistanceCountry == some false ||
             f.dispatchedFromMutualAssistanceCountry == some false) then
      .value ⟨.ineligibleRouteRequirementsNotMetArt315_2_2, some false, some isRoMsid, none, none, none, none, none, []⟩
    else
      let routeFactMissing : Bool :=
        match f.supplierRoute with
        | .euEstablishedDirectArt315_2a => f.supplierEstablishedInEu.isNone
        | .representedBySingleEuIntermediaryArt315_2b =>
            f.intermediaryCount.isNone || f.intermediaryEstablishedInEu.isNone
        | .thirdCountryMutualAssistanceDirectArt315_2c =>
            f.supplierEstablishedInEu.isNone ||
            f.establishedInSameMutualAssistanceCountry.isNone ||
            f.dispatchedFromMutualAssistanceCountry.isNone
      let needsChoiceLockYear : Bool :=
        f.msidBasis == .directNonEuWithRoFeChoosesRoPct2 ||
        f.msidBasis == .intermediaryNonEuWithRoFeChoosesRoPct5
      let underlyingMissing : Bool :=
        f.isExcisableGood.isNone || f.consignmentIntrinsicValueEurCents.isNone || routeFactMissing ||
        (needsChoiceLockYear && f.msidChoiceYear.isNone)
      let underlyingEligible : Option Bool := if underlyingMissing then none else some true
      let bindsThrough : Option Nat :=
        if needsChoiceLockYear then f.msidChoiceYear.map (· + 2) else none
      let taxIdCheck : Option Bool :=
        evalTaxpayerIdParticular315_2 f.taxpayerRegisteredArt316 f.taxpayerVatCodeSupplied f.taxpayerFallbackNationalTinSupplied
      let preDeclChecks : List (Option Bool) :=
        if !isRoMsid then []
        else if isIntermediaryRoute then
          [f.commencementNotificationElectronicArt315_2_6,
           f.intermediaryNamePostalEmailSuppliedArt315_2_8,
           f.intermediaryArt316VatCodeSuppliedArt315_2_8d,
           f.taxpayerNameAndPostalAddressSupplied,
           f.taxpayerEmailAndWebsitesSupplied,
           taxIdCheck,
           f.representedClientIntermediaryCodeArt315_2_12SuppliedArt315_2_9e]
        else
          [f.commencementNotificationElectronicArt315_2_6,
           f.taxpayerNameAndPostalAddressSupplied,
           f.taxpayerEmailAndWebsitesSupplied,
           taxIdCheck]
      let preDeclComplete : Option Bool :=
        if !isRoMsid then none
        else if preDeclChecks.any (· == some false) then some false
        else if preDeclChecks.any (·.isNone) then none
        else some true
      let subNotifCompliant : Option Bool :=
        if !isRoMsid then none
        else match f.subsequentNotificationEvent with
          | none => none
          | some .noChangeOrCessation => some true
          | some .cessationOfIossActivityArt315_2_6
          | some .changeOfDetailsOrEligibilityArt315_2_6_10 =>
              f.subsequentEventNotifiedElectronically
      if f.appliesToAllQualifyingSalesArt315_2_3 == some false then
        .value ⟨.violatesAllInRuleArt315_2_3, underlyingEligible, some isRoMsid, bindsThrough,
                some false, f.codeUsedExclusivelyForIossArt315_2_14, preDeclComplete, subNotifCompliant, []⟩
      else if f.codeUsedExclusivelyForIossArt315_2_14 == some false then
        .value ⟨.violatesCodeExclusiveUseArt315_2_14, underlyingEligible, some isRoMsid, bindsThrough,
                f.appliesToAllQualifyingSalesArt315_2_3, some false, preDeclComplete, subNotifCompliant, []⟩
      else if underlyingMissing ||
              f.appliesToAllQualifyingSalesArt315_2_3.isNone ||
              f.codeUsedExclusivelyForIossArt315_2_14.isNone then
        .value ⟨.missingScopeOrMsidEvidence, underlyingEligible, some isRoMsid, bindsThrough,
                f.appliesToAllQualifyingSalesArt315_2_3, f.codeUsedExclusivelyForIossArt315_2_14,
                preDeclComplete, subNotifCompliant, missingScope315_2 f⟩
      else if !isRoMsid then
        .value ⟨.eligibleOtherEuMsid, some true, some false, none, some true, some true, none, none, []⟩
      else if preDeclComplete == some false then
        .value ⟨.eligibleRoMsidDeclarationIncomplete, some true, some true, bindsThrough,
                some true, some true, some false, subNotifCompliant, []⟩
      else if subNotifCompliant == some false then
        -- Distinct status when pre-commencement is unresolved vs verified complete (never overclaim initial completeness!).
        let st :=
          if preDeclComplete == some true then .eligibleRoMsidSubsequentNotificationMissingArt315_2_10
          else .eligibleRoMsidSubsequentMissingPreCommencementUnverified
        let mf := if st == .eligibleRoMsidSubsequentMissingPreCommencementUnverified then missingScope315_2 f else []
        .value ⟨st, some true, some true, bindsThrough,
                some true, some true, preDeclComplete, some false, mf⟩
      else if preDeclComplete.isNone || subNotifCompliant.isNone then
        .value ⟨.missingScopeOrMsidEvidence, some true, some true, bindsThrough,
                some true, some true, preDeclComplete, subNotifCompliant, missingScope315_2 f⟩
      else
        .value ⟨.eligibleAndCompliantRoMsid, some true, some true, bindsThrough,
                some true, some true, some true, some true, []⟩

/-!
## 2. IOSS Register Removal Grounds & EU Exclusion Consequences
(`Art. 315^2(15)(a)-(d), (16)(a)-(c), (17)(a)-(e)`, `Reg. (EU) 282/2011 Arts. 58(5), 58a, 58b(1)-(2)`)

Note on `Reg. (EU) 282/2011 Art. 58b` structure:
- `Art. 58b(1)` first subparagraph: personal 2-year EU cross-scheme quarantine for a persistently non-compliant taxable person;
- `Art. 58b(1)` second subparagraph: intermediary-fault exception protecting a represented taxpayer from personal cross-scheme quarantine;
- `Art. 58b(1)` third subparagraph: intermediary's 2-year restriction from acting as an IOSS intermediary;
- `Art. 58b(2)`: defines persistent failure to comply.
-/

inductive IossRegisterRole315_2 where
  | unrepresentedTaxpayerArt315_2_15
  | intermediaryArt315_2_16
  | representedTaxpayerArt315_2_17
deriving DecidableEq, Repr

/-- Typed non-Option consequence verdict separating pending missing facts from genuinely inapplicable roles/jurisdictions
    (never rendered as `"Not applicable"` when persistence or intermediary-fault evidence is pending!). -/
inductive IossExclusionConsequence315_2 where
  | appliesUponExclusion
  | doesNotApply
  | pendingMissingPersistenceOrFaultEvidence
  | pendingMissingOtherRemovalGroundEvidence
  | pendingMissingMsidJurisdictionEvidence
  | notApplicableToRoleOrJurisdiction
deriving DecidableEq, Repr

structure IossExclusion315_2Facts where
  role : IossRegisterRole315_2
  romaniaIsMsid : Option Bool := none
  /-- `(15)(a)` / `(17)(a)`: taxpayer or intermediary notified cessation of imported distance sales. -/
  notifiedCessationOfImportedSales : Option Bool := none
  /-- `(15)(b)` / `(17)(b)`: cessation of imported distance sales deduced by other means. -/
  cessationDeducedByOtherMeans : Option Bool := none
  /-- `(15)(c)` / `(16)(b)` / `(17)(c)`: no longer meets conditions for IOSS or intermediary role. -/
  lostEligibilityConditions : Option Bool := none
  /-- `(15)(d)` / `(16)(c)` / `(17)(d)`: persistent non-compliance with IOSS rules (`Reg. 282/2011 Art. 58b(2)`). -/
  persistentNonCompliance : Option Bool := none
  /-- For `(17)(d)` & `Reg. 282/2011 Art. 58b(1)` second subparagraph: whether persistent non-compliance was caused by the intermediary's fault rather than the represented taxpayer's own failure (exempts taxpayer from personal two-year EU cross-scheme quarantine). -/
  nonComplianceCausedByIntermediaryFault : Option Bool := none
  /-- `(16)(a)`: intermediary quarterly activity history (oldest first; `false` = inactive quarter; requires at least 2 quarters to certify non-inactivity). -/
  intermediaryQuarterlyActivityHistory : Option (List Bool) := none
  /-- `(17)(e)`: intermediary notified that it no longer represents this taxpayer. -/
  intermediaryNotifiedRepresentationEnded : Option Bool := none
deriving DecidableEq, Repr

inductive IossExclusion315_2Status where
  | removalGroundPersistentNonComplianceTaxpayer
  | removalGroundPersistentNonComplianceIntermediary
  | removalGroundOtherStatutoryReason
  | noStatutoryRemovalGroundRemainsEligible
  | outsideRoMsidExclusionAuthority
  | missingExclusionEvidence
deriving DecidableEq, Repr

structure IossExclusion315_2Result where
  status : IossExclusion315_2Status
  /-- Whether a statutory removal ground under `Art. 315^2(15)-(17)` is established (separate from completed ANAF administrative exclusion notice). -/
  removalGroundTriggered : Option Bool
  intermediaryTwoQuarterInactivityTriggered : Option Bool
  /-- `Reg. 282/2011 Art. 58(5)` & `Art. 315^2(17)`: upon deletion of an intermediary, its represented clients are excluded from using IOSS via that intermediary. -/
  representedClientsExcludedFromIntermediaryIoss : IossExclusionConsequence315_2
  /-- `Reg. 282/2011 Art. 58b(1)` third subparagraph: upon deletion for persistent non-compliance, intermediary is barred from acting as an IOSS intermediary for two years. -/
  intermediaryTwoYearActingRestrictionArt58b_1 : IossExclusionConsequence315_2
  /-- `Reg. 282/2011 Art. 58b(1)` first & second subparagraphs: upon exclusion for persistent non-compliance, taxpayer enters two-year EU cross-scheme quarantine unless the intermediary-fault exception applies. -/
  personalTaxpayerCrossSchemeQuarantineArt58b_1 : IossExclusionConsequence315_2
  missingFacts : List FactKey
deriving DecidableEq, Repr

def evalArt315s2DeregistrationAndExclusion (f : IossExclusion315_2Facts) : IossExclusion315_2Result :=
  match f.romaniaIsMsid with
  | some false =>
      ⟨.outsideRoMsidExclusionAuthority, none, none,
       .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction, []⟩
  | none =>
      let fkMsid := [FactKey.inputFact "f_romania_is_msid" []]
      match f.role with
      | .intermediaryArt315_2_16 =>
          ⟨.missingExclusionEvidence, none, none,
           .pendingMissingMsidJurisdictionEvidence, .pendingMissingMsidJurisdictionEvidence,
           .notApplicableToRoleOrJurisdiction, fkMsid⟩
      | .unrepresentedTaxpayerArt315_2_15 | .representedTaxpayerArt315_2_17 =>
          ⟨.missingExclusionEvidence, none, none,
           .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction,
           .pendingMissingMsidJurisdictionEvidence, fkMsid⟩
  | some true =>
      match f.role with
      | .unrepresentedTaxpayerArt315_2_15 =>
          let pncQuarantine : IossExclusionConsequence315_2 :=
            match f.persistentNonCompliance with
            | some false => .doesNotApply
            | _ => .pendingMissingPersistenceOrFaultEvidence
          if f.persistentNonCompliance == some true then
            ⟨.removalGroundPersistentNonComplianceTaxpayer, some true, none,
             .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction, .appliesUponExclusion, []⟩
          else if f.notifiedCessationOfImportedSales == some true ||
                  f.cessationDeducedByOtherMeans == some true ||
                  f.lostEligibilityConditions == some true then
            ⟨.removalGroundOtherStatutoryReason, some true, none,
             .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction, pncQuarantine,
             optMissing f.persistentNonCompliance (.inputFact "f_persistent_non_compliance" [])⟩
          else if f.notifiedCessationOfImportedSales == some false &&
                  f.cessationDeducedByOtherMeans == some false &&
                  f.lostEligibilityConditions == some false &&
                  f.persistentNonCompliance == some false then
            ⟨.noStatutoryRemovalGroundRemainsEligible, some false, none,
             .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction, .doesNotApply, []⟩
          else
            let mf :=
              optMissing f.notifiedCessationOfImportedSales (.inputFact "f_notified_cessation_of_imported_sales" []) ++
              optMissing f.cessationDeducedByOtherMeans (.inputFact "f_cessation_deduced_by_other_means" []) ++
              optMissing f.lostEligibilityConditions (.inputFact "f_lost_eligibility_conditions" []) ++
              optMissing f.persistentNonCompliance (.inputFact "f_persistent_non_compliance" [])
            ⟨.missingExclusionEvidence, none, none,
             .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction, pncQuarantine, mf⟩
      | .intermediaryArt315_2_16 =>
          let inactive2QOpt : Option Bool :=
            match f.intermediaryQuarterlyActivityHistory with
            | none => none
            | some hist =>
                if RoFiscal.Articles.VatSpecial.isIossIntermediaryRemovedForInactivity hist then some true
                else if hist.length < 2 then none
                else some false
          let actRestr : IossExclusionConsequence315_2 :=
            match f.persistentNonCompliance with
            | some false => .doesNotApply
            | _ => .pendingMissingPersistenceOrFaultEvidence
          if f.persistentNonCompliance == some true then
            ⟨.removalGroundPersistentNonComplianceIntermediary, some true, inactive2QOpt,
             .appliesUponExclusion, .appliesUponExclusion, .notApplicableToRoleOrJurisdiction, []⟩
          else if inactive2QOpt == some true || f.lostEligibilityConditions == some true then
            ⟨.removalGroundOtherStatutoryReason, some true, inactive2QOpt,
             .appliesUponExclusion, actRestr, .notApplicableToRoleOrJurisdiction,
             optMissing f.persistentNonCompliance (.inputFact "f_persistent_non_compliance" [])⟩
          else if inactive2QOpt == some false &&
                  f.lostEligibilityConditions == some false &&
                  f.persistentNonCompliance == some false then
            ⟨.noStatutoryRemovalGroundRemainsEligible, some false, some false,
             .doesNotApply, .doesNotApply, .notApplicableToRoleOrJurisdiction, []⟩
          else
            let clientsExcl : IossExclusionConsequence315_2 :=
              if inactive2QOpt == some false && f.lostEligibilityConditions == some false then
                .pendingMissingPersistenceOrFaultEvidence
              else
                .pendingMissingOtherRemovalGroundEvidence
            let mf :=
              (if inactive2QOpt.isNone then [.inputFact "f_intermediary_quarterly_activity_history" []] else []) ++
              optMissing f.lostEligibilityConditions (.inputFact "f_lost_eligibility_conditions" []) ++
              optMissing f.persistentNonCompliance (.inputFact "f_persistent_non_compliance" [])
            ⟨.missingExclusionEvidence, none, inactive2QOpt,
             clientsExcl, actRestr, .notApplicableToRoleOrJurisdiction, mf⟩
      | .representedTaxpayerArt315_2_17 =>
          let personalQuarNonPnc : IossExclusionConsequence315_2 :=
            if f.persistentNonCompliance == some false || f.nonComplianceCausedByIntermediaryFault == some true then
              .doesNotApply
            else
              .pendingMissingPersistenceOrFaultEvidence
          if f.persistentNonCompliance == some true then
            -- Reg. 282/2011 Art. 58b(1) second subparagraph: intermediary-fault exception!
            let personalQuar : IossExclusionConsequence315_2 :=
              match f.nonComplianceCausedByIntermediaryFault with
              | some true => .doesNotApply
              | some false => .appliesUponExclusion
              | none => .pendingMissingPersistenceOrFaultEvidence
            ⟨.removalGroundPersistentNonComplianceTaxpayer, some true, none,
             .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction, personalQuar,
             optMissing f.nonComplianceCausedByIntermediaryFault (.inputFact "f_non_compliance_caused_by_intermediary_fault" [])⟩
          else if f.notifiedCessationOfImportedSales == some true ||
                  f.cessationDeducedByOtherMeans == some true ||
                  f.lostEligibilityConditions == some true ||
                  f.intermediaryNotifiedRepresentationEnded == some true then
            ⟨.removalGroundOtherStatutoryReason, some true, none,
             .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction, personalQuarNonPnc,
             optMissing f.persistentNonCompliance (.inputFact "f_persistent_non_compliance" [])⟩
          else if f.notifiedCessationOfImportedSales == some false &&
                  f.cessationDeducedByOtherMeans == some false &&
                  f.lostEligibilityConditions == some false &&
                  f.persistentNonCompliance == some false &&
                  f.intermediaryNotifiedRepresentationEnded == some false then
            ⟨.noStatutoryRemovalGroundRemainsEligible, some false, none,
             .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction, .doesNotApply, []⟩
          else
            let mf :=
              optMissing f.notifiedCessationOfImportedSales (.inputFact "f_notified_cessation_of_imported_sales" []) ++
              optMissing f.cessationDeducedByOtherMeans (.inputFact "f_cessation_deduced_by_other_means" []) ++
              optMissing f.lostEligibilityConditions (.inputFact "f_lost_eligibility_conditions" []) ++
              optMissing f.persistentNonCompliance (.inputFact "f_persistent_non_compliance" []) ++
              optMissing f.intermediaryNotifiedRepresentationEnded (.inputFact "f_intermediary_notified_representation_ended" [])
            ⟨.missingExclusionEvidence, none, none,
             .notApplicableToRoleOrJurisdiction, .notApplicableToRoleOrJurisdiction, personalQuarNonPnc, mf⟩

/-!
## 3. Subsequent-Return Corrections & Open Question on 29 February / Working-Day 3-Year Boundary
(`Art. 315^2(21)`, `CPF Art. 75`, `CPC Art. 181(1) pct. 3 & (2)`, `Reg. 1182/71 Art. 3`, `Reg. 282/2011 Art. 61a`, `OPANAF 1387/2021 pts. 71-72`)

Defined before the monthly return evaluator so `evalArt315s2ReturnComputationFxAndImport` reuses the exact same
typed `Art. 315^2(21)` admissibility and `Art. 61a` gate for every prior-period correction line.
-/

inductive IossCorrectionAdmissibility315_2 where
  | allowedInSubsequentReturn
  | rejected
  | unresolvedLeapDay29FebDisputeArt315_2_21
  | unresolvedWeekendOrHolidayExtensionArt315_2_21
  | undeterminedMissingOrConflictingEvidence
deriving DecidableEq, Repr

structure IossCorrection315_2Facts where
  originalReportingYear : Int
  originalReportingMonth : Nat
  originalReturnFiledOn : Option Core.Date := none
  subsequentReportingYear : Int
  subsequentReportingMonth : Nat
  subsequentReturnSubmittedOn : Core.Date
  /-- Applied ONLY when `subsequentReturnSubmittedOn == originalReturnFiledOn`; ignored on distinct calendar dates. -/
  sameDaySubsequentAfterOriginal : Option Bool := none
  /-- `Reg. 282/2011 Art. 61a` & `OPANAF 1387/2021 pts. 71-72`: whether the correction occurs AFTER submission of the taxpayer's final IOSS return (must go directly to the consumption Member State). -/
  afterFinalIossReturnSubmitted : Option Bool := none
  /-- `Art. 315^2(21)`: subsequent return identifies the relevant Member State of consumption. -/
  identifiesConsumptionMs : Option Bool := none
  /-- `Art. 315^2(21)`: subsequent return identifies the corrected original tax period. -/
  identifiesOriginalTaxPeriod : Option Bool := none
  /-- `Art. 315^2(21)`: total VAT delta resulting from the correction in EUR cents (may be negative, zero, or positive). -/
  correctionVatDeltaEurCents : Option Int := none
deriving DecidableEq, Repr

inductive IossCorrection315_2Status where
  | correctionValidInSubsequentReturn
  | disputedLeapDay29FebExpiryArt315_2_21
  | disputedWorkingDayExtensionArt315_2_21
  | directToConsumptionMsAfterFinalReturnArt61a
  | rejectedOutsideThreeYearWindow
  | rejectedNotSubsequentPeriodOrBeforeOriginalFiling
  | rejectedMissingCorrectionParticularsArt315_2_21
  | conflictingCorrectionFacts
  | missingCorrectionEvidence
deriving DecidableEq, Repr

structure IossCorrection315_2Result where
  status : IossCorrection315_2Status
  /-- Explicit typed admissibility verdict (never rendered as `"Not applicable"` on disputed or undetermined branches). -/
  correctionAllowed : IossCorrectionAdmissibility315_2
  originalDueDate : Option Core.Date
  /-- Nominal three-year calendar anniversary date (when original deadline is not 29 February). -/
  nominalThreeYearExpiryDate : Option Core.Date
  /-- Working-day-extended three-year expiry date under `CPF Art. 75` / `CPC Art. 181(2)` / `Reg. 1182/71 Art. 3` when nominal expiry is a non-working day. -/
  extendedWorkingDayExpiryDate : Option Day
  /-- Explicit Reading A (`28 February` of `origDue.y + 3` nominal expiry) on the 29-Feb seam. -/
  reading28FebExpiryInTime : Option Bool
  /-- Explicit Reading B (`1 March` of `origDue.y + 3` nominal expiry) on the 29-Feb seam. -/
  reading1MarExpiryInTime : Option Bool
  /-- `Art. 315^2(21)`: indicates whether the submitted VAT correction delta is negative (permitted by `(21)`). -/
  isNegativeCorrectionDelta : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def mkCorrRes
    (st : IossCorrection315_2Status) (adm : IossCorrectionAdmissibility315_2)
    (origDue : Option Core.Date)
    (nomExp : Option Core.Date := none) (extExp : Option Day := none)
    (r28 r01 neg : Option Bool := none) (mf : List FactKey := []) : IossCorrection315_2Result :=
  ⟨st, adm, origDue, nomExp, extExp, r28, r01, neg, mf⟩

def evalArt315s2ReturnCorrection (f : IossCorrection315_2Facts) : Verdict IossCorrection315_2Result :=
  if !f.subsequentReturnSubmittedOn.isValid then .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  -- Art. 315^2(21): the correction is tested on its own date, the day the later return is submitted.
  else if f.subsequentReturnSubmittedOn.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else if !optDateValid315s2 f.originalReturnFiledOn then .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if f.originalReportingMonth < 1 || 12 < f.originalReportingMonth ||
          f.subsequentReportingMonth < 1 || 12 < f.subsequentReportingMonth then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidMonth)
  else
    match RoFiscal.Articles.VatSpecial.iossMonthlyDeadline f.originalReportingYear f.originalReportingMonth with
    | none => .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidMonth)
    | some origDue =>
        let origPeriodKey : Int := f.originalReportingYear * 12 + (f.originalReportingMonth : Int)
        let subPeriodKey : Int := f.subsequentReportingYear * 12 + (f.subsequentReportingMonth : Int)
        let subPeriodEnd : Day :=
          ymd f.subsequentReportingYear f.subsequentReportingMonth
            (daysInMonth f.subsequentReportingYear f.subsequentReportingMonth)
        let origPeriodEnd : Day :=
          ymd f.originalReportingYear f.originalReportingMonth
            (daysInMonth f.originalReportingYear f.originalReportingMonth)
        let dateConflict : Bool :=
          decide (f.subsequentReturnSubmittedOn.serial ≤ subPeriodEnd) ||
          (match f.originalReturnFiledOn with
            | some ofd => decide (ofd.serial ≤ origPeriodEnd)
            | none => false)
        let negDelta : Option Bool :=
          f.correctionVatDeltaEurCents.map (fun delta => decide (delta < 0))
        if dateConflict then
          .value (mkCorrRes .conflictingCorrectionFacts .undeterminedMissingOrConflictingEvidence (some origDue) none none none none negDelta)
        else if f.afterFinalIossReturnSubmitted == some true then
          .value (mkCorrRes .directToConsumptionMsAfterFinalReturnArt61a .rejected (some origDue) none none none none negDelta)
        else if subPeriodKey ≤ origPeriodKey then
          .value (mkCorrRes .rejectedNotSubsequentPeriodOrBeforeOriginalFiling .rejected (some origDue) none none none none negDelta)
        else if f.subsequentReturnSubmittedOn.serial ≤ origDue.serial then
          .value (mkCorrRes .rejectedNotSubsequentPeriodOrBeforeOriginalFiling .rejected (some origDue) none none none none negDelta)
        else
          let finishWindow (windowKind : Nat) (nomExp : Option Core.Date) (extExp : Option Day) (r28 r01 : Option Bool) :
              IossCorrection315_2Result :=
            let definiteOrderFail : Bool :=
              match f.originalReturnFiledOn with
              | some filedDt =>
                  decide (f.subsequentReturnSubmittedOn.serial < filedDt.serial) ||
                  (f.subsequentReturnSubmittedOn.serial == filedDt.serial && f.sameDaySubsequentAfterOriginal == some false)
              | none => false
            if definiteOrderFail then
              mkCorrRes .rejectedNotSubsequentPeriodOrBeforeOriginalFiling .rejected (some origDue) nomExp extExp r28 r01 negDelta
            else if f.identifiesConsumptionMs == some false || f.identifiesOriginalTaxPeriod == some false then
              mkCorrRes .rejectedMissingCorrectionParticularsArt315_2_21 .rejected (some origDue) nomExp extExp r28 r01 negDelta
            else
              let orderMissing : Bool :=
                match f.originalReturnFiledOn with
                | none => true
                | some filedDt =>
                    f.subsequentReturnSubmittedOn.serial == filedDt.serial && f.sameDaySubsequentAfterOriginal.isNone
              if orderMissing || f.afterFinalIossReturnSubmitted.isNone ||
                 f.identifiesConsumptionMs.isNone || f.identifiesOriginalTaxPeriod.isNone ||
                 f.correctionVatDeltaEurCents.isNone then
                let corrMf : List FactKey :=
                  optMissing f.originalReturnFiledOn (.inputFact "f_original_return_filed_on_date" []) ++
                  optMissing f.afterFinalIossReturnSubmitted (.inputFact "f_after_final_ioss_return_submitted" []) ++
                  (if f.originalReturnFiledOn == some f.subsequentReturnSubmittedOn then
                     optMissing f.sameDaySubsequentAfterOriginal (.inputFact "f_same_day_subsequent_after_original" [])
                   else []) ++
                  optMissing f.identifiesConsumptionMs (.inputFact "f_identifies_consumption_ms" []) ++
                  optMissing f.identifiesOriginalTaxPeriod (.inputFact "f_identifies_original_tax_period" []) ++
                  optMissing f.correctionVatDeltaEurCents (.inputFact "f_correction_vat_delta_eur" [])
                mkCorrRes .missingCorrectionEvidence .undeterminedMissingOrConflictingEvidence (some origDue) nomExp extExp r28 r01 negDelta corrMf
              else if windowKind == 1 then
                mkCorrRes .disputedLeapDay29FebExpiryArt315_2_21 .unresolvedLeapDay29FebDisputeArt315_2_21
                  (some origDue) nomExp extExp (some false) (some true) negDelta
              else if windowKind == 2 then
                mkCorrRes .disputedWorkingDayExtensionArt315_2_21 .unresolvedWeekendOrHolidayExtensionArt315_2_21
                  (some origDue) nomExp extExp r28 r01 negDelta
              else
                mkCorrRes .correctionValidInSubsequentReturn .allowedInSubsequentReturn
                  (some origDue) nomExp extExp r28 r01 negDelta
          match RoFiscal.Articles.VatSpecial.datePlusYears origDue RoFiscal.Articles.VatSpecial.ossCorrectionWindowYears with
          | none =>
              let feb28 : Core.Date := { year := origDue.year + (RoFiscal.Articles.VatSpecial.ossCorrectionWindowYears : Int), month := 2, day := 28 }
              let mar01 : Core.Date := { year := origDue.year + (RoFiscal.Articles.VatSpecial.ossCorrectionWindowYears : Int), month := 3, day := 1 }
              if f.subsequentReturnSubmittedOn.serial ≤ feb28.serial then
                .value (finishWindow 0 none none none none)
              else if f.subsequentReturnSubmittedOn.serial == mar01.serial then
                let extMar01 : Option Day :=
                  if holidayTableMinDay ≤ mar01.serial && mar01.serial ≤ holidayTableMaxDay then
                    some (nextWorkingDay mar01.serial roHolidaysFullSpan)
                  else none
                .value (finishWindow 1 none extMar01 (some false) (some true))
              else if mar01.serial + 7 < f.subsequentReturnSubmittedOn.serial then
                .value (mkCorrRes .rejectedOutsideThreeYearWindow .rejected (some origDue) none none (some false) (some false) negDelta)
              else
                bindV315s2 (evalNextWorkingDayVerdict mar01.serial) fun effMar01 =>
                  if f.subsequentReturnSubmittedOn.serial ≤ effMar01 then
                    .value (finishWindow 2 none (some effMar01) (some false) (some false))
                  else
                    .value (mkCorrRes .rejectedOutsideThreeYearWindow .rejected (some origDue) none (some effMar01) (some false) (some false) negDelta)
          | some nomLimit =>
              if f.subsequentReturnSubmittedOn.serial ≤ nomLimit.serial then
                .value (finishWindow 0 (some nomLimit) none none none)
              else if nomLimit.serial + 7 < f.subsequentReturnSubmittedOn.serial then
                .value (mkCorrRes .rejectedOutsideThreeYearWindow .rejected (some origDue) (some nomLimit) none none none negDelta)
              else
                bindV315s2 (evalNextWorkingDayVerdict nomLimit.serial) fun effLimit =>
                  if f.subsequentReturnSubmittedOn.serial ≤ effLimit then
                    .value (finishWindow 2 (some nomLimit) (some effLimit) none none)
                  else
                    .value (mkCorrRes .rejectedOutsideThreeYearWindow .rejected (some origDue) (some nomLimit) (some effLimit) none none negDelta)

/-!
## 4. Monthly IOSS Return Computation, Per-State Settlement, Embedded `(21)` Admissibility, ECB FX, EUR Payment & `Art. 315^2(19)` Import Rule
(`Art. 315^2(5),(18),(18^1),(19),(20),(21),(22),(23)`, `Art. 293(1)(d^1)`, `Reg. 282/2011 Arts. 59a, 61a`)
-/

inductive IossEcbRateTiming315_2 where
  /-- ECB rate published for the last day of the reporting period (`Art. 315^2(22)`; impossible if last day is Saturday/Sunday). -/
  | lastDayOfReportingPeriodPublished
  /-- ECB rate of the next publication day when not published on the last day (`Art. 315^2(22)`). -/
  | nextPublicationDayFallbackWhenUnpublished
  /-- Rate from another date or non-ECB source (violates `Art. 315^2(22)`). -/
  | invalidRateDateOrSource
deriving DecidableEq, Repr

structure IossReturnLine315_2 where
  /-- Two-letter EU Member State of consumption ISO code (validated against EU-27 + `"XI"`/`"EL"`). -/
  consumptionMemberState : String
  /-- Applicable VAT rate in the Member State of consumption in hundredths of a percent (e.g. `2100` = `21.00%`). -/
  vatRateHundredths : Nat
  /-- Whether payment was received in EUR (`true`) or another currency requiring `Art. 315^2(22)` ECB conversion (`false`). -/
  currencyIsEur : Bool := true
  /-- Taxable base excluding VAT in minor currency units (EUR cents if EUR; foreign currency cents/bani if non-EUR). -/
  taxableBaseMinorUnits : Nat
  /-- For non-EUR lines: ECB rate in micro-units of foreign currency per 1 EUR (e.g. `5000000` for `5.0000 RON/EUR`). -/
  ecbFxRateMicroPerEur : Option Nat := none
  /-- For non-EUR lines: confirms ECB rate timing under `Art. 315^2(22)`. -/
  ecbRateTiming : Option IossEcbRateTiming315_2 := none
deriving DecidableEq, Repr

structure IossCorrectionLine315_2 where
  /-- Two-letter EU Member State of consumption ISO code for the corrected prior period (`Art. 315^2(21)`). -/
  consumptionMemberState : String
  /-- Corrected original reporting year (`≥ 2021`). -/
  correctedReportingYear : Int
  /-- Corrected original reporting month (`1..12`), strictly prior to the current reporting period. -/
  correctedReportingMonth : Nat
  /-- Signed VAT correction delta in EUR cents (negative, zero, or positive). -/
  vatCorrectionDeltaEurCents : Int
  /-- Date on which the original IOSS return for `(correctedReportingYear, correctedReportingMonth)` was filed (`Art. 315^2(21)`). -/
  originalReturnFiledOn : Option Core.Date := none
  /-- Applied ONLY when `returnFilingDate == originalReturnFiledOn`: whether this subsequent return is submitted after the original. -/
  sameDaySubsequentAfterOriginal : Option Bool := none
deriving DecidableEq, Repr

structure IossRateBreakdown315_2 where
  consumptionMemberState : String
  vatRateHundredths : Nat
  taxableBaseEurCents : Rat
  vatDueEurCents : Rat
deriving DecidableEq, Repr

structure IossStateSummary315_2 where
  consumptionMemberState : String
  currentPeriodTaxableBaseEurCents : Rat
  currentPeriodVatDueEurCents : Rat
  priorPeriodCorrectionsEurCents : Rat
  /-- Signed net balance for THIS Member State (`> 0` payable via IOSS; `< 0` credit reimbursed directly by that Member State; never offset against another Member State!). -/
  netVatDueEurCents : Rat
deriving DecidableEq, Repr

structure IossReturn315_2Facts where
  reportingYear : Int
  reportingMonth : Nat
  romaniaIsMsid : Option Bool := none
  /-- Whether any IOSS-covered distance sales occurred in the reporting month (`false` alone does NOT prove nil unless prior-period corrections are also absent). -/
  hasTaxableIossSuppliesInPeriod : Option Bool := none
  /-- `Reg. 282/2011 Art. 59a` & `Art. 315^2(21)`: whether any prior-period corrections are included in this monthly return. -/
  hasPriorPeriodCorrectionsInReturn : Option Bool := none
  /-- `Reg. 282/2011 Art. 61a`: required when prior-period corrections are present to verify the return is not submitted after the taxpayer's final IOSS return. -/
  afterFinalIossReturnSubmitted : Option Bool := none
  /-- `Art. 315^2(20)`: declaration includes the allocated `(11)` or `(13)` special IOSS VAT ID. -/
  returnIncludesIossVatId : Option Bool := none
  /-- `Art. 315^2(18)` & `Reg. (EU) 2020/194 Annex III`: return submitted electronically in the prescribed Annex III format. -/
  electronicAnnexIiiReturnFiled : Option Bool := none
  /-- Actual filing date of the monthly IOSS return (must be after month-end and `≤ filingAndPaymentDeadline` to verify timely filing). -/
  returnFilingDate : Option Core.Date := none
  /-- `Art. 293(1)(d^1)` (SEPARATE from `Art. 315^2(19)`): whether the valid `(11)`/`(13)` IOSS ID was presented to customs on time at import. -/
  validIossIdPresentedAtCustoms : Option Bool := none
  /-- `Art. 315^2(23)`: payment made in EUR to the designated special account referencing the IOSS return (required when sum of positive consumption-state balances `> 0`). -/
  paidInEurToSpecialAccountWithRef : Option Bool := none
  /-- Actual EUR payment amount made in EUR cents (checked `≥ totalNetVatPayableEurCents` when positive-state total `> 0`). -/
  paymentAmountEurCents : Option Nat := none
  /-- Actual EUR payment date (cannot predate period-end or return submission; checked `≤ filingAndPaymentDeadline`). -/
  paymentDate : Option Core.Date := none
  lines : Option (List IossReturnLine315_2) := none
  correctionLines : Option (List IossCorrectionLine315_2) := none
deriving DecidableEq, Repr

inductive IossReturn315_2Status where
  | returnComputedAndFilingPaymentVerified
  | returnComputedArithmeticOnlyUnverifiedFilingOrPayment
  | nilReturnMandatoryArt315_2_18
  | nonCompliantReturnFilingIdOrPayment
  | correctionInadmissibleArt315_2_21
  | correctionWindowDisputedArt315_2_21
  | invalidRateOrEcbFxArt315_2_22
  | conflictingInvalidConsumptionMemberState
  | conflictingOriginalFilingAcrossCorrectionLines
  | conflictingFilingOrPaymentChronology
  | conflictingReturnFacts
  | outsideRoMsidReturnObligation
  | missingReturnOrFxEvidence
deriving DecidableEq, Repr

structure IossReturn315_2Result where
  status : IossReturn315_2Status
  nilReturnMandatory : Option Bool
  /-- `Art. 315^2(18)` & `(18^1)` & `(23)`: last calendar day of following month (even if non-working; always preserved once period is valid). -/
  filingAndPaymentDeadline : Option Core.Date
  /-- `Art. 315^2(19)` & `Directive Art. 369s`: attaches directly to the `(18)` return obligation, independent of `Art. 293(1)(d^1)` customs ID presentation. -/
  noAdditionalImportVatFormalitiesArt315_2_19 : Option Bool
  /-- `Art. 293(1)(d^1)`: separate import VAT exemption determination based on timely customs presentation of valid `(11)`/`(13)` IOSS ID. -/
  importVatExemptArt293_1d1 : Option Bool
  /-- Whether EUR payment under `Art. 315^2(23)` is required (`true` iff the whole-cent rounded positive payable `> 0`). -/
  eurPaymentRequiredArt315_2_23 : Option Bool
  /-- Whether electronic Annex III filing, timely filing date, IOSS VAT ID and (if positive balances `> 0`) timely full EUR payment are all verified. -/
  filingAndPaymentComplianceVerified : Option Bool
  /-- Total current-period taxable sales base in EUR cents (`Art. 315^2(20)` & `(22)`). -/
  totalTaxableBaseEurCents : Option Rat
  /-- Total current-period VAT due across consumption Member States in EUR cents (`Art. 315^2(20)` & `(22)`). -/
  totalCurrentPeriodVatEurCents : Option Rat
  /-- Total signed prior-period VAT corrections included in this return in EUR cents (`Art. 315^2(21)`). -/
  totalPriorPeriodCorrectionsEurCents : Option Rat
  /-- Exact total EUR payable across consumption Member States (sum of ONLY positive per-state balances; negative balances in one MS never offset VAT due in another MS!). -/
  totalNetVatPayableEurCents : Option Rat
  /-- Payable EUR amount rounded half-up once to whole EUR cents on the total positive net VAT payable (used for payment sufficiency under `Art. 315^2(23)` and headline display). -/
  totalNetVatPayableRoundedEurCents : Option Nat
  /-- Total negative per-state balances to be reimbursed directly by the respective consumption Member States (never netted against positive VAT owed to other states). -/
  totalNegativeStateCreditsForMsReimbursementEurCents : Option Rat
  /-- `Art. 315^2(20)`: current-period taxable base and VAT due broken down by consumption Member State and VAT rate. -/
  stateRateBreakdown : List IossRateBreakdown315_2
  /-- `Art. 315^2(20)` & `(21)`: per-consumption-Member-State summary combining current-period VAT and signed prior-period corrections. -/
  consumptionStateSummary : List IossStateSummary315_2
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def missingReturn315_2 (f : IossReturn315_2Facts) : List FactKey :=
  let actualLines : List IossReturnLine315_2 := f.lines.getD []
  let actualCorrectionLines : List IossCorrectionLine315_2 := f.correctionLines.getD []
  let fxMissing :=
    actualLines.zipIdx.foldl (fun acc (l, idx) =>
      if !l.currencyIsEur then
        acc ++
        optMissing l.ecbFxRateMicroPerEur (.inputFact "f_lines_ecb_fx_rate_micro_per_eur" [idx]) ++
        optMissing l.ecbRateTiming (.inputFact "f_lines_ecb_rate_timing" [idx])
      else acc) []
  let linesMissing :=
    if actualLines.isEmpty then
      match f.hasTaxableIossSuppliesInPeriod with
      | none => [.inputFact "f_has_taxable_ioss_supplies_in_period" []]
      | some true => [.inputFact "f_lines" []]
      | some false => []
    else []
  let corrMissing :=
    if actualCorrectionLines.isEmpty then
      match f.hasPriorPeriodCorrectionsInReturn with
      | none => [.inputFact "f_has_prior_period_corrections_in_return" []]
      | some true => [.inputFact "f_correction_lines" []]
      | some false => []
    else
      optMissing f.returnFilingDate (.inputFact "f_return_filing_date" []) ++
      optMissing f.afterFinalIossReturnSubmitted (.inputFact "f_after_final_ioss_return_submitted" []) ++
      actualCorrectionLines.zipIdx.foldl (fun acc (c, idx) =>
        acc ++
        optMissing c.originalReturnFiledOn (.inputFact "f_correction_lines_original_return_filed_on_date" [idx]) ++
        (if f.returnFilingDate.isSome && c.originalReturnFiledOn == f.returnFilingDate then
           optMissing c.sameDaySubsequentAfterOriginal (.inputFact "f_correction_lines_same_day_subsequent_after_original" [idx])
         else [])) []
  fxMissing ++ linesMissing ++ corrMissing

/-- Standard half-up rounding of a nonnegative exact `Rat` already expressed in EUR cents to whole EUR cents.
    Applied once on the total positive net VAT payable (`< 0.5` cent down, `≥ 0.5` cent up). -/
def roundHalfUpPosCents (q : Rat) : Nat :=
  Core.roundHalfUpNat q

private def lineBaseEurCents (periodEndIsWeekend : Bool) (l : IossReturnLine315_2) : Option Rat :=
  if l.currencyIsEur then
    some (RatUtil.clampNonneg (l.taxableBaseMinorUnits : Rat))
  else
    match l.ecbFxRateMicroPerEur, l.ecbRateTiming with
    | some fx, some .lastDayOfReportingPeriodPublished =>
        if periodEndIsWeekend || fx == 0 then none
        else some ((RatUtil.clampNonneg (l.taxableBaseMinorUnits : Rat) * (1000000 : Rat)) / (fx : Rat))
    | some fx, some .nextPublicationDayFallbackWhenUnpublished =>
        if fx == 0 then none
        else some ((RatUtil.clampNonneg (l.taxableBaseMinorUnits : Rat) * (1000000 : Rat)) / (fx : Rat))
    | _, _ => none

private def upsertRateBreakdown (acc : List IossRateBreakdown315_2)
    (msRaw : String) (rate : Nat) (base vat : Rat) : List IossRateBreakdown315_2 :=
  let ms := canonicalEuConsumptionMemberState msRaw
  match acc with
  | [] => [⟨ms, rate, base, vat⟩]
  | h :: t =>
      if h.consumptionMemberState == ms && h.vatRateHundredths == rate then
        ⟨h.consumptionMemberState, h.vatRateHundredths, h.taxableBaseEurCents + base, h.vatDueEurCents + vat⟩ :: t
      else
        h :: upsertRateBreakdown t ms rate base vat

private def upsertStateCurrent (acc : List IossStateSummary315_2)
    (msRaw : String) (base vat : Rat) : List IossStateSummary315_2 :=
  let ms := canonicalEuConsumptionMemberState msRaw
  match acc with
  | [] => [⟨ms, base, vat, 0, vat⟩]
  | h :: t =>
      if h.consumptionMemberState == ms then
        ⟨h.consumptionMemberState, h.currentPeriodTaxableBaseEurCents + base,
         h.currentPeriodVatDueEurCents + vat, h.priorPeriodCorrectionsEurCents,
         h.netVatDueEurCents + vat⟩ :: t
      else
        h :: upsertStateCurrent t ms base vat

private def upsertStateCorrection (acc : List IossStateSummary315_2)
    (msRaw : String) (delta : Rat) : List IossStateSummary315_2 :=
  let ms := canonicalEuConsumptionMemberState msRaw
  match acc with
  | [] => [⟨ms, 0, 0, delta, delta⟩]
  | h :: t =>
      if h.consumptionMemberState == ms then
        ⟨h.consumptionMemberState, h.currentPeriodTaxableBaseEurCents,
         h.currentPeriodVatDueEurCents, h.priorPeriodCorrectionsEurCents + delta,
         h.netVatDueEurCents + delta⟩ :: t
      else
        h :: upsertStateCorrection t ms delta

/-- Checks that any two correction lines targeting the same original monthly IOSS return `(year, month)`
    agree on `originalReturnFiledOn` and (whenever that original filing date equals `returnFilingDate`) on
    `sameDaySubsequentAfterOriginal`. Distinct original monthly periods remain independent. -/
private def correctionPairConflicts (filingDt : Option Core.Date)
    (c1 c2 : IossCorrectionLine315_2) : Bool :=
  if c1.correctedReportingYear != c2.correctedReportingYear ||
     c1.correctedReportingMonth != c2.correctedReportingMonth then
    false
  else
    let dateMismatch : Bool :=
      match c1.originalReturnFiledOn, c2.originalReturnFiledOn with
      | some d1, some d2 => d1.serial != d2.serial
      | _, _ => false
    let relevantSameDayMismatch : Bool :=
      match filingDt, c1.originalReturnFiledOn, c2.originalReturnFiledOn,
            c1.sameDaySubsequentAfterOriginal, c2.sameDaySubsequentAfterOriginal with
      | some fd, some d1, some d2, some b1, some b2 =>
          d1.serial == fd.serial && d2.serial == fd.serial && b1 != b2
      | some fd, some d1, none, some b1, some b2 =>
          d1.serial == fd.serial && b1 != b2
      | some fd, none, some d2, some b1, some b2 =>
          d2.serial == fd.serial && b1 != b2
      | _, _, _, _, _ => false
    dateMismatch || relevantSameDayMismatch

private def correctionBatchHasPeriodConflict (filingDt : Option Core.Date) :
    List IossCorrectionLine315_2 → Bool
  | [] => false
  | c :: rest =>
      rest.any (correctionPairConflicts filingDt c) ||
      correctionBatchHasPeriodConflict filingDt rest

/-- Evaluates `Art. 315^2(21)` admissibility across all correction lines in a monthly IOSS return.
    Precedence: blocked > conflicting > rejected (inadmissible/expired/Art. 61a) > disputed (leap/weekend) > missing evidence > all allowed. -/
private inductive BatchCorrCheck315_2 where
  | allAllowed
  | missingEvidence
  | disputedBoundary
  | rejectedInadmissible
  | conflictingFacts
deriving DecidableEq, Repr

private def mergeBatchCorr (a b : BatchCorrCheck315_2) : BatchCorrCheck315_2 :=
  match a, b with
  | .conflictingFacts, _ | _, .conflictingFacts => .conflictingFacts
  | .rejectedInadmissible, _ | _, .rejectedInadmissible => .rejectedInadmissible
  | .disputedBoundary, _ | _, .disputedBoundary => .disputedBoundary
  | .missingEvidence, _ | _, .missingEvidence => .missingEvidence
  | .allAllowed, .allAllowed => .allAllowed

private def evalCorrectionLinesBatch
    (repYear : Int) (repMonth : Nat) (periodEndDay : Day)
    (filingDt : Option Core.Date) (afterFinal : Option Bool) :
    List IossCorrectionLine315_2 → Verdict BatchCorrCheck315_2
  | [] => .value .allAllowed
  | c :: rest =>
      let curVerdict : Verdict BatchCorrCheck315_2 :=
        match filingDt with
        | some fd =>
            bindV315s2 (evalArt315s2ReturnCorrection
              { originalReportingYear := c.correctedReportingYear
                originalReportingMonth := c.correctedReportingMonth
                originalReturnFiledOn := c.originalReturnFiledOn
                subsequentReportingYear := repYear
                subsequentReportingMonth := repMonth
                subsequentReturnSubmittedOn := fd
                sameDaySubsequentAfterOriginal := c.sameDaySubsequentAfterOriginal
                afterFinalIossReturnSubmitted := afterFinal
                identifiesConsumptionMs := some true
                identifiesOriginalTaxPeriod := some true
                correctionVatDeltaEurCents := some c.vatCorrectionDeltaEurCents }) fun cr =>
              match cr.status, cr.correctionAllowed with
              | .conflictingCorrectionFacts, _ => .value .conflictingFacts
              | _, .rejected => .value .rejectedInadmissible
              | _, .unresolvedLeapDay29FebDisputeArt315_2_21
              | _, .unresolvedWeekendOrHolidayExtensionArt315_2_21 => .value .disputedBoundary
              | _, .undeterminedMissingOrConflictingEvidence => .value .missingEvidence
              | _, .allowedInSubsequentReturn => .value .allAllowed
        | none =>
            -- Without returnFilingDate, still detect definite Art. 61a / earliest-possible-submission expiry immediately!
            if afterFinal == some true then
              .value .rejectedInadmissible
            else
              match RoFiscal.Articles.VatSpecial.iossMonthlyDeadline c.correctedReportingYear c.correctedReportingMonth with
              | none => .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidMonth)
              | some origDue =>
                  let earliestSubDay : Day := periodEndDay + 1
                  let definitelyExpired : Bool :=
                    match RoFiscal.Articles.VatSpecial.datePlusYears origDue RoFiscal.Articles.VatSpecial.ossCorrectionWindowYears with
                    | some nomLimit => decide (nomLimit.serial + 7 < earliestSubDay)
                    | none =>
                        let mar01 : Core.Date := { year := origDue.year + (RoFiscal.Articles.VatSpecial.ossCorrectionWindowYears : Int), month := 3, day := 1 }
                        decide (mar01.serial + 7 < earliestSubDay)
                  if definitelyExpired then .value .rejectedInadmissible
                  else .value .missingEvidence
      bindV315s2 curVerdict fun r1 =>
        bindV315s2 (evalCorrectionLinesBatch repYear repMonth periodEndDay filingDt afterFinal rest) fun r2 =>
          .value (mergeBatchCorr r1 r2)

def evalArt315s2ReturnComputationFxAndImport (f : IossReturn315_2Facts) : Verdict IossReturn315_2Result :=
  let actualLines : List IossReturnLine315_2 := f.lines.getD []
  let actualCorrectionLines : List IossCorrectionLine315_2 := f.correctionLines.getD []
  if f.reportingMonth < 1 || 12 < f.reportingMonth then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidMonth)
  else if ymd f.reportingYear f.reportingMonth 1 < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else if !optDateValid315s2 f.returnFilingDate || !optDateValid315s2 f.paymentDate ||
     actualCorrectionLines.any (fun c => !optDateValid315s2 c.originalReturnFiledOn) then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else
    match RoFiscal.Articles.VatSpecial.iossMonthlyDeadline f.reportingYear f.reportingMonth with
    | none => .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidMonth)
    | some dl =>
        match f.romaniaIsMsid with
        | some false =>
            .value ⟨.outsideRoMsidReturnObligation, none, some dl, none, f.validIossIdPresentedAtCustoms,
                    none, none, none, none, none, none, none, none, [], [], []⟩
        | none =>
            .value ⟨.missingReturnOrFxEvidence, none, some dl, none, f.validIossIdPresentedAtCustoms,
                    none, none, none, none, none, none, none, none, [], [], [.inputFact "f_romania_is_msid" []]⟩
        | some true =>
            let periodEndDay : Day :=
              ymd f.reportingYear f.reportingMonth (daysInMonth f.reportingYear f.reportingMonth)
            let periodEndIsWeekend : Bool := isWeekend periodEndDay
            let currPeriodKey : Int := f.reportingYear * 12 + (f.reportingMonth : Int)
            -- Reject non-EU consumption state codes (e.g. GB, US, ZZ) on BOTH lines AND correctionLines!
            let badConsumptionMs : Bool :=
              actualLines.any (fun l => !isEuConsumptionMemberState l.consumptionMemberState) ||
              actualCorrectionLines.any (fun c => !isEuConsumptionMemberState c.consumptionMemberState)
            let badCorrectionPeriod : Bool := actualCorrectionLines.any (fun c =>
              c.correctedReportingMonth < 1 || 12 < c.correctedReportingMonth ||
              c.correctedReportingYear < 2021 ||
              (c.correctedReportingYear == 2021 && c.correctedReportingMonth < 7) ||
              decide (currPeriodKey ≤ c.correctedReportingYear * 12 + (c.correctedReportingMonth : Int)))
            let filingBeforePeriodEnd : Bool :=
              match f.returnFilingDate with
              | some fd => decide (fd.serial ≤ periodEndDay)
              | none => false
            -- Payment referencing this return cannot predate period-end or return submission (Art. 315^2(23))!
            let paymentChronologyConflict : Bool :=
              match f.paymentDate with
              | none => false
              | some pd =>
                  decide (pd.serial ≤ periodEndDay) ||
                  (match f.returnFilingDate with
                    | some fd => decide (pd.serial < fd.serial)
                    | none => false)
            let corrPeriodDateConflict : Bool :=
              correctionBatchHasPeriodConflict f.returnFilingDate actualCorrectionLines
            let otherReturnConflict : Bool :=
              (f.hasTaxableIossSuppliesInPeriod == some false && !actualLines.isEmpty) ||
              (f.hasPriorPeriodCorrectionsInReturn == some false && !actualCorrectionLines.isEmpty) ||
              badCorrectionPeriod
            -- Art. 315^2(19) bar on additional import VAT formalities attaches to the (18) return duty itself,
            -- completely independent of Art. 293(1)(d^1) timely customs ID presentation!
            let importBar19 : Option Bool := some true
            let importExempt293 : Option Bool := f.validIossIdPresentedAtCustoms
            if badConsumptionMs then
              .value ⟨.conflictingInvalidConsumptionMemberState, none, some dl, importBar19, importExempt293,
                      none, none, none, none, none, none, none, none, [], [], []⟩
            else if corrPeriodDateConflict then
              .value ⟨.conflictingOriginalFilingAcrossCorrectionLines, none, some dl, importBar19, importExempt293,
                      none, none, none, none, none, none, none, none, [], [], []⟩
            else if filingBeforePeriodEnd || paymentChronologyConflict then
              .value ⟨.conflictingFilingOrPaymentChronology, none, some dl, importBar19, importExempt293,
                      none, none, none, none, none, none, none, none, [], [], []⟩
            else if otherReturnConflict then
              .value ⟨.conflictingReturnFacts, none, some dl, importBar19, importExempt293,
                      none, none, none, none, none, none, none, none, [], [], []⟩
            else
              let invalidLine : Bool := actualLines.any (fun l =>
                decide (10000 < l.vatRateHundredths) ||
                (!l.currencyIsEur &&
                  (l.ecbRateTiming == some .invalidRateDateOrSource ||
                   l.ecbFxRateMicroPerEur == some 0 ||
                   (periodEndIsWeekend && l.ecbRateTiming == some .lastDayOfReportingPeriodPublished))))
              let missingFx : Bool := actualLines.any (fun l =>
                !l.currencyIsEur && (l.ecbFxRateMicroPerEur.isNone || l.ecbRateTiming.isNone))
              if invalidLine then
                .value ⟨.invalidRateOrEcbFxArt315_2_22, none, some dl, importBar19, importExempt293,
                        none, none, none, none, none, none, none, none, [], [], []⟩
              else if missingFx then
                .value ⟨.missingReturnOrFxEvidence, none, some dl, importBar19, importExempt293,
                        none, none, none, none, none, none, none, none, [], [], missingReturn315_2 f⟩
              else
                let suppliesMissing : Bool :=
                  (actualLines.isEmpty && f.hasTaxableIossSuppliesInPeriod != some false)
                let correctionsMissing : Bool :=
                  (actualCorrectionLines.isEmpty && f.hasPriorPeriodCorrectionsInReturn != some false)
                if suppliesMissing || correctionsMissing then
                  .value ⟨.missingReturnOrFxEvidence, none, some dl, importBar19, importExempt293,
                          none, none, none, none, none, none, none, none, [], [], missingReturn315_2 f⟩
                else
                  -- Enforce Art. 315^2(21) typed admissibility + Art. 61a for every correction line BEFORE certifying totals/payment!
                  bindV315s2 (evalCorrectionLinesBatch f.reportingYear f.reportingMonth periodEndDay
                                f.returnFilingDate f.afterFinalIossReturnSubmitted actualCorrectionLines) fun corrBatch =>
                    match corrBatch with
                    | .conflictingFacts =>
                        .value ⟨.conflictingReturnFacts, none, some dl, importBar19, importExempt293,
                                none, none, none, none, none, none, none, none, [], [], []⟩
                    | .rejectedInadmissible =>
                        .value ⟨.correctionInadmissibleArt315_2_21, some false, some dl, importBar19, importExempt293,
                                none, some false, none, none, none, none, none, none, [], [], []⟩
                    | .disputedBoundary =>
                        .value ⟨.correctionWindowDisputedArt315_2_21, some false, some dl, importBar19, importExempt293,
                                none, none, none, none, none, none, none, none, [], [], []⟩
                    | .missingEvidence =>
                        .value ⟨.missingReturnOrFxEvidence, some false, some dl, importBar19, importExempt293,
                                none, none, none, none, none, none, none, none, [], [], missingReturn315_2 f⟩
                    | .allAllowed =>
                        let isNil : Bool := actualLines.isEmpty && actualCorrectionLines.isEmpty
                        let (totBase, totCurrVat, rateRows, stateRows0) :=
                          actualLines.foldl (fun (accBase, accVat, accRates, accStates) l =>
                            match lineBaseEurCents periodEndIsWeekend l with
                            | some b =>
                                let v := b * ((l.vatRateHundredths : Rat) / (10000 : Rat))
                                (accBase + b, accVat + v,
                                 upsertRateBreakdown accRates l.consumptionMemberState l.vatRateHundredths b v,
                                 upsertStateCurrent accStates l.consumptionMemberState b v)
                            | none => (accBase, accVat, accRates, accStates)) ((0 : Rat), (0 : Rat), [], [])
                        let (totCorr, stateRows) :=
                          actualCorrectionLines.foldl (fun (accCorr, accStates) c =>
                            let delta : Rat := (c.vatCorrectionDeltaEurCents : Rat)
                            (accCorr + delta, upsertStateCorrection accStates c.consumptionMemberState delta))
                            ((0 : Rat), stateRows0)
                        -- Settle separately by consumption Member State (sum ONLY positive per-state balances for EUR payment;
                        -- keep negative per-state credits separately for direct reimbursement by that consumption state!).
                        let totalPayable : Rat :=
                          stateRows.foldl (fun acc s =>
                            if (0 : Rat) < s.netVatDueEurCents then acc + s.netVatDueEurCents else acc) (0 : Rat)
                        -- Apply half-up rounding to whole EUR cents ONCE on total positive payable for payment compliance & display,
                        -- while preserving exact rational intermediates in totalNetVatPayableEurCents & per-state/rate breakdowns.
                        let payableRoundedCents : Nat := roundHalfUpPosCents totalPayable
                        let totalNegCredits : Rat :=
                          stateRows.foldl (fun acc s =>
                            if s.netVatDueEurCents < (0 : Rat) then acc + (- s.netVatDueEurCents) else acc) (0 : Rat)
                        let paymentRequired : Bool := decide (0 < payableRoundedCents)
                        let filingFailed : Bool :=
                          f.returnIncludesIossVatId == some false ||
                          f.electronicAnnexIiiReturnFiled == some false ||
                          (match f.returnFilingDate with
                            | some fd => decide (dl.serial < fd.serial)
                            | none => false)
                        let paymentFailed : Bool :=
                          paymentRequired &&
                          (f.paidInEurToSpecialAccountWithRef == some false ||
                           (match f.paymentDate with
                             | some pd => decide (dl.serial < pd.serial)
                             | none => false) ||
                           (match f.paymentAmountEurCents with
                             | some amt => decide (amt < payableRoundedCents)
                             | none => false))
                        let filingVerified : Bool :=
                          f.returnIncludesIossVatId == some true &&
                          f.electronicAnnexIiiReturnFiled == some true &&
                          (match f.returnFilingDate with
                            | some fd => decide (fd.serial ≤ dl.serial)
                            | none => false)
                        let paymentVerified : Bool :=
                          !paymentRequired ||
                          (f.paidInEurToSpecialAccountWithRef == some true &&
                           (match f.paymentDate with
                             | some pd => decide (pd.serial ≤ dl.serial)
                             | none => false) &&
                           (match f.paymentAmountEurCents with
                             | some amt => decide (payableRoundedCents ≤ amt)
                             | none => false))
                        if filingFailed || paymentFailed then
                          .value ⟨.nonCompliantReturnFilingIdOrPayment, some isNil, some dl, importBar19, importExempt293,
                                  some paymentRequired, some false,
                                  some totBase, some totCurrVat, some totCorr, some totalPayable, some payableRoundedCents,
                                  some totalNegCredits, rateRows, stateRows, []⟩
                        else if isNil then
                          if filingVerified then
                            .value ⟨.nilReturnMandatoryArt315_2_18, some true, some dl, importBar19, importExempt293,
                                    some false, some true,
                                    some 0, some 0, some 0, some 0, some 0, some 0, [], [], []⟩
                          else
                            .value ⟨.nilReturnMandatoryArt315_2_18, some true, some dl, importBar19, importExempt293,
                                    some false, none,
                                    some 0, some 0, some 0, some 0, some 0, some 0, [], [], []⟩
                        else if filingVerified && paymentVerified then
                          .value ⟨.returnComputedAndFilingPaymentVerified, some false, some dl, importBar19, importExempt293,
                                  some paymentRequired, some true,
                                  some totBase, some totCurrVat, some totCorr, some totalPayable, some payableRoundedCents,
                                  some totalNegCredits, rateRows, stateRows, []⟩
                        else
                          .value ⟨.returnComputedArithmeticOnlyUnverifiedFilingOrPayment, some false, some dl,
                                  importBar19, importExempt293, some paymentRequired, none,
                                  some totBase, some totCurrVat, some totCorr, some totalPayable, some payableRoundedCents,
                                  some totalNegCredits, rateRows, stateRows, []⟩

/-!
## 5. Input VAT Recovery in Romania (`Art. 315^2(24)`, `Art. 302(1)(a)/(b)`, `HG 1/2016 Titlul VII pct. 72 & pct. 74(5)`)
& 10-Year Electronic Record Keeping (`Art. 315^2(25)-(27)`, `Reg. (EU) 282/2011 Art. 63c(2)`)
-/

inductive IossRecoveryOrRecordsMode315_2 where
  | inputVatRecoveryInRoArt315_2_24
  | recordKeepingAndProductionArt315_2_25To27
deriving DecidableEq, Repr

inductive IossRecoveryRoute315_2_24 where
  | refundArt302_1aEuSupplier
  | refundArt302_1bNonEuReciprocityAndFiscalRepWaived
  | deductionViaArt323ReturnWhenArt316Required
  | ineligibleForArt302RefundWhileArt316Registered
  | outsideArt315_2_24Scope
deriving DecidableEq, Repr

structure IossRecoveryRecords315_2Facts where
  mode : IossRecoveryOrRecordsMode315_2
  -- For (24) input VAT recovery in Romania:
  romaniaIsConsumptionMs : Option Bool := none
  supplierEstablishedInRomania : Option Bool := none
  supplierEstablishedInEu : Option Bool := none
  hasOtherRoActivitiesRequiringArt316 : Option Bool := none
  /-- `Art. 302(1)(a)/(b)` & `HG 1/2016 pct. 72/74`: whether the non-established supplier is actually registered for VAT in Romania under `Art. 316` (e.g. voluntarily). -/
  supplierActuallyRegisteredArt316InRo : Option Bool := none
  -- For (25)-(27) IOSS record keeping:
  operationYear : Option Nat := none
  isIntermediary : Option Bool := none
  maintainsIossOperationRegisterArt315_2_25 : Option Bool := none
  separateRegisterPerRepresentedTaxpayerArt315_2_25 : Option Bool := none
  /-- `Reg. 282/2011 Art. 63c(2)(a)-(g),(i)`: core supply, tax, payment and dispatch/destination particulars recorded. -/
  coreSupplyTaxPaymentAndDispatchParticularsArt63c_2 : Option Bool := none
  /-- `Reg. 282/2011 Art. 63c(2)(h)`: whether an invoice was issued for the supply. -/
  invoiceIssuedForSupply : Option Bool := none
  /-- `Reg. 282/2011 Art. 63c(2)(h)`: invoice particulars recorded (required only when `invoiceIssuedForSupply = true`). -/
  invoiceParticularsRecordedIfIssuedArt63c_2 : Option Bool := none
  /-- `Reg. 282/2011 Art. 63c(2)(j)`: whether any return of goods occurred for the operation. -/
  hasReturnedGoods : Option Bool := none
  /-- `Reg. 282/2011 Art. 63c(2)(j)`: proof of possible returns of goods recorded (required when `hasReturnedGoods = true`). -/
  returnOfGoodsEvidenceRecordedArt63c_2 : Option Bool := none
  /-- `Reg. 282/2011 Art. 63c(2)(k)`: order number or unique transaction number recorded. -/
  orderOrUniqueTransactionIdRecordedArt63c_2 : Option Bool := none
  /-- `Reg. 282/2011 Art. 63c(2)(l)`: whether the taxable person is directly involved in the delivery. -/
  directlyInvolvedInDelivery : Option Bool := none
  /-- `Reg. 282/2011 Art. 63c(2)(l)`: unique consignment number recorded (required when `directlyInvolvedInDelivery = true`). -/
  uniqueConsignmentNumberRecordedArt63c_2 : Option Bool := none
  availableElectronicallyOnRequestArt315_2_26 : Option Bool := none
  currentCheckYear : Option Nat := none
  recordsStillRetained : Option Bool := none
deriving DecidableEq, Repr

inductive IossRecoveryRecords315_2Status where
  | recoveryRouteDeterminedArt315_2_24
  | outsideArt315_2_24RecoveryScope
  | recordsCompliantArt315_2_25To27
  | recordsNonCompliantArt315_2_25To27
  | recordsPastTenYearRetentionPeriod
  | conflictingRecoveryOrRecordsFacts
  | missingRecoveryOrRecordsEvidence
deriving DecidableEq, Repr

structure IossRecoveryRecords315_2Result where
  status : IossRecoveryRecords315_2Status
  recoveryRouteArt315_2_24 : Option IossRecoveryRoute315_2_24
  /-- `Art. 315^2(24)`: reciprocity requirement explicitly waived for non-EU IOSS suppliers under `Art. 302(1)(b)`. -/
  reciprocityWaivedArt315_2_24 : Option Bool
  /-- `HG 1/2016 Titlul VII pct. 74(5)`: expressly waives the Romanian fiscal representative requirement for `Art. 315^2(24)` IOSS refund claimants (assigning the representative's obligations directly to the claimant). -/
  fiscalRepresentativeRequiredForRefundArt302_1b : Option Bool
  retainThroughYearArt315_2_26 : Option Nat
  /-- Whether historical register creation and `Reg. 282/2011 Art. 63c(2)` content complied (separated from present post-10-year disposal). -/
  historicalRegisterCompliantArt315_2_25_27 : Option Bool
  /-- Whether the 10-year retention & electronic production duty is still active in `currentCheckYear`. -/
  retentionObligationActiveInCheckYear : Option Bool
  recordsCompliant : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def emptyRecRec315_2 (st : IossRecoveryRecords315_2Status) (mf : List FactKey := []) : IossRecoveryRecords315_2Result :=
  ⟨st, none, none, none, none, none, none, none, mf⟩

private def missingRecovery315_2 (f : IossRecoveryRecords315_2Facts) : List FactKey :=
  optMissing f.romaniaIsConsumptionMs (.inputFact "f_romania_is_consumption_ms" []) ++
  optMissing f.supplierEstablishedInRomania (.inputFact "f_supplier_established_in_romania" []) ++
  optMissing f.hasOtherRoActivitiesRequiringArt316 (.inputFact "f_has_other_ro_activities_requiring_art316" []) ++
  (if f.hasOtherRoActivitiesRequiringArt316 == some false then
     optMissing f.supplierActuallyRegisteredArt316InRo (.inputFact "f_supplier_actually_registered_art316_in_ro" []) ++
     (if f.supplierActuallyRegisteredArt316InRo != some true then
        optMissing f.supplierEstablishedInEu (.inputFact "f_supplier_established_in_eu" [])
      else [])
   else [])

private def missingRecords315_2 (f : IossRecoveryRecords315_2Facts) : List FactKey :=
  let pastRetention : Bool :=
    match f.operationYear, f.currentCheckYear with
    | some opYr, some cy => decide (opYr + 10 < cy)
    | _, _ => false
  optMissing f.operationYear (.inputFact "f_operation_year" []) ++
  optMissing f.isIntermediary (.inputFact "f_is_intermediary" []) ++
  optMissing f.maintainsIossOperationRegisterArt315_2_25 (.inputFact "f_maintains_ioss_operation_register_art315_2_25" []) ++
  (if f.isIntermediary == some true then
     optMissing f.separateRegisterPerRepresentedTaxpayerArt315_2_25 (.inputFact "f_separate_register_per_represented_taxpayer_art315_2_25" [])
   else []) ++
  optMissing f.coreSupplyTaxPaymentAndDispatchParticularsArt63c_2 (.inputFact "f_core_supply_tax_payment_and_dispatch_particulars_art63c_2" []) ++
  optMissing f.invoiceIssuedForSupply (.inputFact "f_invoice_issued_for_supply" []) ++
  (if f.invoiceIssuedForSupply == some true then
     optMissing f.invoiceParticularsRecordedIfIssuedArt63c_2 (.inputFact "f_invoice_particulars_recorded_if_issued_art63c_2" [])
   else []) ++
  optMissing f.hasReturnedGoods (.inputFact "f_has_returned_goods" []) ++
  (if f.hasReturnedGoods == some true then
     optMissing f.returnOfGoodsEvidenceRecordedArt63c_2 (.inputFact "f_return_of_goods_evidence_recorded_art63c_2" [])
   else []) ++
  optMissing f.orderOrUniqueTransactionIdRecordedArt63c_2 (.inputFact "f_order_or_unique_transaction_id_recorded_art63c_2" []) ++
  optMissing f.directlyInvolvedInDelivery (.inputFact "f_directly_involved_in_delivery" []) ++
  (if f.directlyInvolvedInDelivery == some true then
     optMissing f.uniqueConsignmentNumberRecordedArt63c_2 (.inputFact "f_unique_consignment_number_recorded_art63c_2" [])
   else []) ++
  (if !pastRetention then
     optMissing f.availableElectronicallyOnRequestArt315_2_26 (.inputFact "f_available_electronically_on_request_art315_2_26" []) ++
     optMissing f.recordsStillRetained (.inputFact "f_records_still_retained" []) ++
     (if f.currentCheckYear.isNone &&
         (f.recordsStillRetained != some true || f.availableElectronicallyOnRequestArt315_2_26 != some true) then
        [.inputFact "f_current_check_year" []]
      else [])
   else [])

private def evalCondParticular (triggerFlag recordedFlag : Option Bool) : Option Bool :=
  match triggerFlag with
  | some false => some true
  | some true => recordedFlag
  | none => none

def evalArt315s2VatRecoveryAndRecords (f : IossRecoveryRecords315_2Facts) : Verdict IossRecoveryRecords315_2Result :=
  match f.mode with
  | .inputVatRecoveryInRoArt315_2_24 =>
      if f.supplierEstablishedInRomania == some true && f.supplierEstablishedInEu == some false then
        .value (emptyRecRec315_2 .conflictingRecoveryOrRecordsFacts)
      else if f.romaniaIsConsumptionMs == some false || f.supplierEstablishedInRomania == some true then
        .value ⟨.outsideArt315_2_24RecoveryScope, some .outsideArt315_2_24Scope, some false, some false,
                none, none, none, none, []⟩
      else match f.romaniaIsConsumptionMs, f.supplierEstablishedInRomania, f.hasOtherRoActivitiesRequiringArt316 with
        | some true, some false, some true =>
            .value ⟨.recoveryRouteDeterminedArt315_2_24, some .deductionViaArt323ReturnWhenArt316Required,
                    some false, some false, none, none, none, none, []⟩
        | some true, some false, some false =>
            match f.supplierActuallyRegisteredArt316InRo with
            | some true =>
                .value ⟨.recoveryRouteDeterminedArt315_2_24, some .ineligibleForArt302RefundWhileArt316Registered,
                        some false, some false, none, none, none, none, []⟩
            | none =>
                .value (emptyRecRec315_2 .missingRecoveryOrRecordsEvidence (missingRecovery315_2 f))
            | some false =>
                match f.supplierEstablishedInEu with
                | some true =>
                    .value ⟨.recoveryRouteDeterminedArt315_2_24, some .refundArt302_1aEuSupplier,
                            some false, some false, none, none, none, none, []⟩
                | some false =>
                    -- HG 1/2016 Titlul VII pct. 74(5) expressly waives the Romanian fiscal representative for Art. 315^2(24) claimants!
                    .value ⟨.recoveryRouteDeterminedArt315_2_24, some .refundArt302_1bNonEuReciprocityAndFiscalRepWaived,
                            some true, some false, none, none, none, none, []⟩
                | none =>
                    .value (emptyRecRec315_2 .missingRecoveryOrRecordsEvidence (missingRecovery315_2 f))
        | _, _, _ =>
            .value (emptyRecRec315_2 .missingRecoveryOrRecordsEvidence (missingRecovery315_2 f))
  | .recordKeepingAndProductionArt315_2_25To27 =>
      match f.operationYear with
      | none => .value (emptyRecRec315_2 .missingRecoveryOrRecordsEvidence (missingRecords315_2 f))
      | some opYr =>
          if opYr < RoFiscal.Articles.VatSpecial.firstCoveredYear then
            .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
          else
            let retainUntil := RoFiscal.Articles.VatSpecial.evalOssRecordsKeptThroughYear opYr
            let yearConflict := match f.currentCheckYear with
              | some cy => decide (cy < opYr)
              | none => false
            if yearConflict then
              .value (emptyRecRec315_2 .conflictingRecoveryOrRecordsFacts)
            else
              let invCheck := evalCondParticular f.invoiceIssuedForSupply f.invoiceParticularsRecordedIfIssuedArt63c_2
              let retCheck := evalCondParticular f.hasReturnedGoods f.returnOfGoodsEvidenceRecordedArt63c_2
              let consCheck := evalCondParticular f.directlyInvolvedInDelivery f.uniqueConsignmentNumberRecordedArt63c_2
              let sepCheck : Option Bool :=
                match f.isIntermediary with
                | some true => f.separateRegisterPerRepresentedTaxpayerArt315_2_25
                | some false => some true
                | none => none
              let histChecks : List (Option Bool) :=
                [f.maintainsIossOperationRegisterArt315_2_25,
                 sepCheck,
                 f.coreSupplyTaxPaymentAndDispatchParticularsArt63c_2,
                 invCheck,
                 retCheck,
                 f.orderOrUniqueTransactionIdRecordedArt63c_2,
                 consCheck]
              let histStatus : Option Bool :=
                if histChecks.any (· == some false) then some false
                else if histChecks.any (·.isNone) then none
                else some true
              let activeInCheckYear : Option Bool :=
                match f.currentCheckYear with
                | none => none
                | some cy => some (decide (cy ≤ retainUntil))
              if histStatus == some false then
                .value ⟨.recordsNonCompliantArt315_2_25To27, none, none, none, some retainUntil,
                        some false, activeInCheckYear, some false, []⟩
              else
                match activeInCheckYear with
                | some false =>
                    if histStatus == some true then
                      .value ⟨.recordsPastTenYearRetentionPeriod, none, none, none, some retainUntil,
                              some true, some false, none, []⟩
                    else
                      .value ⟨.missingRecoveryOrRecordsEvidence, none, none, none, some retainUntil,
                              none, some false, none, missingRecords315_2 f⟩
                | some true =>
                    if f.recordsStillRetained == some false || f.availableElectronicallyOnRequestArt315_2_26 == some false then
                      .value ⟨.recordsNonCompliantArt315_2_25To27, none, none, none, some retainUntil,
                              histStatus, some true, some false, []⟩
                    else if histStatus == some true &&
                            f.recordsStillRetained == some true &&
                            f.availableElectronicallyOnRequestArt315_2_26 == some true then
                      .value ⟨.recordsCompliantArt315_2_25To27, none, none, none, some retainUntil,
                              some true, some true, some true, []⟩
                    else
                      .value ⟨.missingRecoveryOrRecordsEvidence, none, none, none, some retainUntil,
                              histStatus, some true, none, missingRecords315_2 f⟩
                | none =>
                    if histStatus == some true &&
                       f.recordsStillRetained == some true &&
                       f.availableElectronicallyOnRequestArt315_2_26 == some true then
                      .value ⟨.recordsCompliantArt315_2_25To27, none, none, none, some retainUntil,
                              some true, none, some true, []⟩
                    else
                      .value ⟨.missingRecoveryOrRecordsEvidence, none, none, none, some retainUntil,
                              histStatus, none, none, missingRecords315_2 f⟩

/-!
## 6. Kernel-Verified Invariants for Fiscal Code `Art. 315^2`
-/

/-- **Price-Threshold `Art. 315^2(1)` Exclusion Invariant**:
    For the fixed post-July-2021 direct EU seat scenario (`2026-05-15`, non-excisable good),
    every consignment intrinsic value strictly exceeding `EUR 150` (`> 15,000 euro-cents`) is excluded from IOSS. -/
theorem art315s2_1_over_eur150_always_excluded
    (valCents : Nat) (hOver : RoFiscal.Articles.VatSpecial.iossConsignmentCapEurCents < valCents) :
    ∃ r, evalArt315s2ScopeMsidAndAllIn
      { operationDate := { year := 2026, month := 5, day := 15 }
        consignmentIntrinsicValueEurCents := some valCents
        isExcisableGood := some false
        supplierRoute := .euEstablishedDirectArt315_2a
        supplierEstablishedInEu := some true
        msidBasis := .directEuEconomicSeatInRoPct3
        appliesToAllQualifyingSalesArt315_2_3 := some true
        codeUsedExclusivelyForIossArt315_2_14 := some true } = .value r ∧
      r.status = .excludedOverEur150CeilingArt315_2_1 ∧
      r.iossEligible = some false := by
  have hVal : Core.Date.isValid { year := 2026, month := 5, day := 15 } = true := by decide
  have hDate : ¬ ({ year := 2026, month := 5, day := 15 } : Core.Date).serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay := by decide
  unfold evalArt315s2ScopeMsidAndAllIn
  simp [-Core.Date.isValid_mk, -Core.Date.serial_mk, hVal, hDate, hOver]

/-- **All-In Rule Breach vs Underlying Eligibility Separation (`Art. 315^2(3)`)**:
    For the fixed qualifying non-excisable direct EU seat scenario (`2026-05-15`) and any consignment value
    `≤ 15,000 euro-cents`, selective IOSS coverage (`appliesToAllQualifyingSalesArt315_2_3 = some false`)
    triggers `violatesAllInRuleArt315_2_3` while preserving underlying operation eligibility (`iossEligible = some true`). -/
theorem art315s2_3_all_in_rule_mandatory
    (valCents : Nat) (hWithin : valCents ≤ RoFiscal.Articles.VatSpecial.iossConsignmentCapEurCents) :
    ∃ r, evalArt315s2ScopeMsidAndAllIn
      { operationDate := { year := 2026, month := 5, day := 15 }
        consignmentIntrinsicValueEurCents := some valCents
        isExcisableGood := some false
        supplierRoute := .euEstablishedDirectArt315_2a
        supplierEstablishedInEu := some true
        msidBasis := .directEuEconomicSeatInRoPct3
        appliesToAllQualifyingSalesArt315_2_3 := some false
        codeUsedExclusivelyForIossArt315_2_14 := some true } = .value r ∧
      r.status = .violatesAllInRuleArt315_2_3 ∧
      r.iossEligible = some true ∧
      r.allInRuleCompliantArt315_2_3 = some false := by
  have hVal : Core.Date.isValid { year := 2026, month := 5, day := 15 } = true := by decide
  have hDate : ¬ ({ year := 2026, month := 5, day := 15 } : Core.Date).serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay := by decide
  have hNotOver : ¬ (RoFiscal.Articles.VatSpecial.iossConsignmentCapEurCents < valCents) := by omega
  unfold evalArt315s2ScopeMsidAndAllIn
  simp [-Core.Date.isValid_mk, -Core.Date.serial_mk, hVal, hDate, hNotOver]

/-- **`Art. 315^2(21)` Leap-Day Seam Dual-Reading Invariant (Fixed Jan 2024 → 2027-03-01 Seam, Any Signed Delta)**:
    For every signed VAT correction delta `delta : Int` on the fixed January 2024 original period
    (original deadline `2024-02-29`, filed `2024-02-20`) corrected in the February 2027 return submitted on `2027-03-01`
    (not after a final return), `evalArt315s2ReturnCorrection` explicitly surfaces BOTH competing nominal readings
    (`reading28FebExpiryInTime = some false`, `reading1MarExpiryInTime = some true`) and sets the typed admissibility
    verdict to `unresolvedLeapDay29FebDisputeArt315_2_21`. -/
theorem art315s2_21_leap_day_29feb_surfaces_both_readings (delta : Int) :
    ∃ r, evalArt315s2ReturnCorrection
      { originalReportingYear := 2024, originalReportingMonth := 1,
        originalReturnFiledOn := some { year := 2024, month := 2, day := 20 },
        subsequentReportingYear := 2027, subsequentReportingMonth := 2,
        subsequentReturnSubmittedOn := { year := 2027, month := 3, day := 1 },
        afterFinalIossReturnSubmitted := some false,
        identifiesConsumptionMs := some true,
        identifiesOriginalTaxPeriod := some true,
        correctionVatDeltaEurCents := some delta } = .value r ∧
      r.status = .disputedLeapDay29FebExpiryArt315_2_21 ∧
      r.correctionAllowed = .unresolvedLeapDay29FebDisputeArt315_2_21 ∧
      r.reading28FebExpiryInTime = some false ∧
      r.reading1MarExpiryInTime = some true := by
  have hSubV : Core.Date.isValid { year := 2027, month := 3, day := 1 } = true := by decide
  have hOrigV : Core.Date.isValid { year := 2024, month := 2, day := 20 } = true := by decide
  have hDl : RoFiscal.Articles.VatSpecial.iossMonthlyDeadline 2024 1 = some { year := 2024, month := 2, day := 29 } := by decide
  have hPlus : RoFiscal.Articles.VatSpecial.datePlusYears ({ year := 2024, month := 2, day := 29 } : Core.Date) RoFiscal.Articles.VatSpecial.ossCorrectionWindowYears = none := by decide
  have h1 : ¬ ({ year := 2027, month := 3, day := 1 } : Core.Date).serial ≤ ymd 2027 2 (daysInMonth 2027 2) := by decide
  have h2 : ¬ ({ year := 2024, month := 2, day := 20 } : Core.Date).serial ≤ ymd 2024 1 (daysInMonth 2024 1) := by decide
  have h3 : ¬ ({ year := 2027, month := 3, day := 1 } : Core.Date).serial ≤ ({ year := 2024, month := 2, day := 29 } : Core.Date).serial := by decide
  have h4 : ¬ ({ year := 2027, month := 3, day := 1 } : Core.Date).serial ≤
      ({ year := 2024 + (RoFiscal.Articles.VatSpecial.ossCorrectionWindowYears : Int), month := 2, day := 28 } : Core.Date).serial := by decide
  have h5 : (({ year := 2027, month := 3, day := 1 } : Core.Date).serial ==
      ({ year := 2024 + (RoFiscal.Articles.VatSpecial.ossCorrectionWindowYears : Int), month := 3, day := 1 } : Core.Date).serial) = true := by decide
  have h6 : ¬ ({ year := 2027, month := 3, day := 1 } : Core.Date).serial < ({ year := 2024, month := 2, day := 20 } : Core.Date).serial := by decide
  have h7 : (({ year := 2027, month := 3, day := 1 } : Core.Date).serial == ({ year := 2024, month := 2, day := 20 } : Core.Date).serial) = false := by decide
  have hCov : ¬ ({ year := 2027, month := 3, day := 1 } : Core.Date).serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay := by decide +kernel
  unfold evalArt315s2ReturnCorrection optDateValid315s2
  simp [-Core.Date.isValid_mk, -Core.Date.serial_mk, hSubV, hOrigV, hDl, hPlus, h1, h2, h3, h4, h5, h6, h7, hCov, mkCorrRes]

/-- **Universal `Art. 315^2(26)` 10-Year Retention Consistency Theorem**:
    For every covered IOSS operation year, `evalArt315s2VatRecoveryAndRecords` computes `retainThroughYearArt315_2_26`
    equal to `VatSpecial.evalOssRecordsKeptThroughYear opYr = opYr + 10`. -/
theorem art315s2_26_retention_matches_vatspecial (opYr : Nat) (hYr : RoFiscal.Articles.VatSpecial.firstCoveredYear ≤ opYr) :
    ∃ r, evalArt315s2VatRecoveryAndRecords
      { mode := .recordKeepingAndProductionArt315_2_25To27
        operationYear := some opYr
        isIntermediary := some false
        maintainsIossOperationRegisterArt315_2_25 := some true
        coreSupplyTaxPaymentAndDispatchParticularsArt63c_2 := some true
        invoiceIssuedForSupply := some false
        hasReturnedGoods := some false
        orderOrUniqueTransactionIdRecordedArt63c_2 := some true
        directlyInvolvedInDelivery := some false
        availableElectronicallyOnRequestArt315_2_26 := some true
        recordsStillRetained := some true } = .value r ∧
      r.retainThroughYearArt315_2_26 = some (RoFiscal.Articles.VatSpecial.evalOssRecordsKeptThroughYear opYr) ∧
      r.recordsCompliant = some true := by
  have hNotLt : ¬ (opYr < RoFiscal.Articles.VatSpecial.firstCoveredYear) := Nat.not_lt.mpr hYr
  unfold evalArt315s2VatRecoveryAndRecords evalCondParticular
  simp [hNotLt]

/-- **Kernel-Verified Counterexamples for Art. `315^2` Final 6 Approval Items**:
    Verifies concrete boundary cases in Lean kernel (additional variants covered in `app/tests/test_art315s2.py`):
    1. Item 1: RO `+21` + DE `-21` requires `21.00 EUR` payment (never cross-state netted to `0`);
    2. Item 2: Monthly return rejects expired Jan 2022 correction in Feb 2026 (`correctionInadmissibleArt315_2_21`) and withholds verification on Jan 2024 leap-day seam (`2027-03-01`);
    3. Item 3: Rejects non-EU consumption state `"US"` and payment predating return submission (`2026-03-02` < `2026-03-03`);
    4. Item 4: `HG pct. 74(5)` waives Romanian fiscal representative (`fiscalRepresentativeRequiredForRefundArt302_1b = some false`) while retaining reciprocity waiver;
    5. Item 5: Missing `taxpayerEmailAndWebsitesSupplied` alongside failed `(10)` notification returns `eligibleRoMsidSubsequentMissingPreCommencementUnverified`;
    6. Item 6: Omitted persistence on inactive intermediary returns `.pendingMissingPersistenceOrFaultEvidence` (never `none`/`"Not applicable"`). -/
theorem art315s2_statutory_boundaries_verified :
    -- 1. Item 1: RO +21 and DE -21 requires 21.00 EUR payment (never cross-state offset to 0!)
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some false,
        hasPriorPeriodCorrectionsInReturn := some true,
        afterFinalIossReturnSubmitted := some false,
        returnIncludesIossVatId := some true,
        electronicAnnexIiiReturnFiled := some true,
        returnFilingDate := some { year := 2026, month := 3, day := 3 },
        paidInEurToSpecialAccountWithRef := some false,
        correctionLines := some [
          { consumptionMemberState := "RO", correctedReportingYear := 2026, correctedReportingMonth := 1,
            vatCorrectionDeltaEurCents := 2100, originalReturnFiledOn := some { year := 2026, month := 2, day := 20 } },
          { consumptionMemberState := "DE", correctedReportingYear := 2026, correctedReportingMonth := 1,
            vatCorrectionDeltaEurCents := (-2100), originalReturnFiledOn := some { year := 2026, month := 2, day := 20 } }
        ] } with
     | .value r => r.status == .nonCompliantReturnFilingIdOrPayment &&
                   r.eurPaymentRequiredArt315_2_23 == some true &&
                   r.totalNetVatPayableEurCents == some (2100 : Rat) &&
                   r.totalNegativeStateCreditsForMsReimbursementEurCents == some (2100 : Rat)
     | _ => false) = true ∧
    -- 2A. Item 2: Expired Jan 2022 correction in Feb 2026 rejected in monthly path while preserving 2026-03-31 deadline
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some false,
        hasPriorPeriodCorrectionsInReturn := some true,
        afterFinalIossReturnSubmitted := some false,
        returnIncludesIossVatId := some true,
        electronicAnnexIiiReturnFiled := some true,
        returnFilingDate := some { year := 2026, month := 3, day := 3 },
        correctionLines := some [
          { consumptionMemberState := "RO", correctedReportingYear := 2022, correctedReportingMonth := 1,
            vatCorrectionDeltaEurCents := 2100, originalReturnFiledOn := some { year := 2022, month := 2, day := 20 } }
        ] } with
     | .value r => r.status == .correctionInadmissibleArt315_2_21 &&
                   r.filingAndPaymentDeadline == some { year := 2026, month := 3, day := 31 } &&
                   r.totalNetVatPayableEurCents == none
     | _ => false) = true ∧
    -- 2B. Item 2: Jan 2024 correction on 2027-03-01 leap seam withheld in monthly path
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2027, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some false,
        hasPriorPeriodCorrectionsInReturn := some true,
        afterFinalIossReturnSubmitted := some false,
        returnIncludesIossVatId := some true,
        electronicAnnexIiiReturnFiled := some true,
        returnFilingDate := some { year := 2027, month := 3, day := 1 },
        correctionLines := some [
          { consumptionMemberState := "RO", correctedReportingYear := 2024, correctedReportingMonth := 1,
            vatCorrectionDeltaEurCents := 2100, originalReturnFiledOn := some { year := 2024, month := 2, day := 20 } }
        ] } with
     | .value r => r.status == .correctionWindowDisputedArt315_2_21 &&
                   r.filingAndPaymentDeadline == some { year := 2027, month := 3, day := 31 } &&
                   r.totalNetVatPayableEurCents == none
     | _ => false) = true ∧
    -- 3A. Item 3: Non-EU consumption state "US" rejected with specific invalid-state conflict
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 3, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some true,
        hasPriorPeriodCorrectionsInReturn := some false,
        lines := some [{ consumptionMemberState := "US", vatRateHundredths := 2100, currencyIsEur := true,
                         taxableBaseMinorUnits := 10000 }] } with
     | .value r => r.status == .conflictingInvalidConsumptionMemberState &&
                   r.filingAndPaymentDeadline == some { year := 2026, month := 4, day := 30 }
     | _ => false) = true ∧
    -- 3B. Item 3: Payment dated 2026-03-02 predating return filing 2026-03-03 rejected with chronology conflict
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some true,
        hasPriorPeriodCorrectionsInReturn := some false,
        returnIncludesIossVatId := some true,
        electronicAnnexIiiReturnFiled := some true,
        returnFilingDate := some { year := 2026, month := 3, day := 3 },
        paidInEurToSpecialAccountWithRef := some true,
        paymentAmountEurCents := some 2100,
        paymentDate := some { year := 2026, month := 3, day := 2 },
        lines := some [{ consumptionMemberState := "RO", vatRateHundredths := 2100, currencyIsEur := true,
                         taxableBaseMinorUnits := 10000 }] } with
     | .value r => r.status == .conflictingFilingOrPaymentChronology &&
                   r.filingAndPaymentDeadline == some { year := 2026, month := 3, day := 31 }
     | _ => false) = true ∧
    -- 4. Item 4: HG pct. 74(5) waives fiscal representative for non-EU Art. 315^2(24) refund while keeping reciprocity waiver
    (evalArt315s2VatRecoveryAndRecords
      { mode := .inputVatRecoveryInRoArt315_2_24, romaniaIsConsumptionMs := some true,
        supplierEstablishedInRomania := some false, supplierEstablishedInEu := some false,
        hasOtherRoActivitiesRequiringArt316 := some false,
        supplierActuallyRegisteredArt316InRo := some false } =
      .value ⟨.recoveryRouteDeterminedArt315_2_24, some .refundArt302_1bNonEuReciprocityAndFiscalRepWaived,
              some true, some false, none, none, none, none, []⟩) ∧
    -- 5. Item 5: Missing taxpayerEmailAndWebsitesSupplied + failed (10) notice returns unverified-pre status
    (match evalArt315s2ScopeMsidAndAllIn
      { operationDate := { year := 2026, month := 5, day := 15 },
        consignmentIntrinsicValueEurCents := some 10000, isExcisableGood := some false,
        supplierRoute := .euEstablishedDirectArt315_2a, supplierEstablishedInEu := some true,
        msidBasis := .directEuEconomicSeatInRoPct3,
        appliesToAllQualifyingSalesArt315_2_3 := some true,
        codeUsedExclusivelyForIossArt315_2_14 := some true,
        commencementNotificationElectronicArt315_2_6 := some true,
        taxpayerNameAndPostalAddressSupplied := some true,
        taxpayerEmailAndWebsitesSupplied := none,
        taxpayerRegisteredArt316 := some true,
        taxpayerVatCodeSupplied := some true,
        subsequentNotificationEvent := some .changeOfDetailsOrEligibilityArt315_2_6_10,
        subsequentEventNotifiedElectronically := some false } with
     | .value r => r.status == .eligibleRoMsidSubsequentMissingPreCommencementUnverified &&
                   r.preCommencementDeclarationsComplete == none &&
                   r.subsequentNotificationCompliantArt315_2_10 == some false &&
                   r.missingFacts == [.inputFact "f_taxpayer_email_and_websites_supplied" []]
     | _ => false) = true ∧
    -- 6. Item 6: Omitted persistence on inactive intermediary returns pendingMissingPersistenceOrFaultEvidence
    (evalArt315s2DeregistrationAndExclusion
      { role := .intermediaryArt315_2_16, romaniaIsMsid := some true,
        intermediaryQuarterlyActivityHistory := some [true, false, false],
        lostEligibilityConditions := some false, persistentNonCompliance := none } =
      ⟨.removalGroundOtherStatutoryReason, some true, some true,
       .appliesUponExclusion, .pendingMissingPersistenceOrFaultEvidence, .notApplicableToRoleOrJurisdiction,
       [.inputFact "f_persistent_non_compliance" []]⟩) ∧
    -- 7. Final-3 Item 1: Greek aliases EL +24 and GR -24 canonicalize into ONE EL balance (0 payable, 0 credit, verified!)
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some true,
        hasPriorPeriodCorrectionsInReturn := some true,
        afterFinalIossReturnSubmitted := some false,
        returnIncludesIossVatId := some true,
        electronicAnnexIiiReturnFiled := some true,
        returnFilingDate := some { year := 2026, month := 3, day := 3 },
        paidInEurToSpecialAccountWithRef := some false,
        lines := some [{ consumptionMemberState := "EL", vatRateHundredths := 2400, currencyIsEur := true,
                         taxableBaseMinorUnits := 10000 }],
        correctionLines := some [
          { consumptionMemberState := "GR", correctedReportingYear := 2026, correctedReportingMonth := 1,
            vatCorrectionDeltaEurCents := (-2400), originalReturnFiledOn := some { year := 2026, month := 2, day := 20 } }
        ] } with
     | .value r => r.status == .returnComputedAndFilingPaymentVerified &&
                   r.eurPaymentRequiredArt315_2_23 == some false &&
                   r.totalNetVatPayableEurCents == some (0 : Rat) &&
                   r.totalNegativeStateCreditsForMsReimbursementEurCents == some (0 : Rat) &&
                   r.consumptionStateSummary.length == 1
     | _ => false) = true ∧
    -- 8. Final-3 Item 2: Conflicting originalReturnFiledOn (10 Feb vs 25 Feb) for Jan 2026 return conflicts while preserving 31 Mar deadline
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some false,
        hasPriorPeriodCorrectionsInReturn := some true,
        afterFinalIossReturnSubmitted := some false,
        returnIncludesIossVatId := some true,
        electronicAnnexIiiReturnFiled := some true,
        returnFilingDate := some { year := 2026, month := 3, day := 3 },
        paidInEurToSpecialAccountWithRef := some true,
        paymentAmountEurCents := some 2100,
        paymentDate := some { year := 2026, month := 3, day := 3 },
        correctionLines := some [
          { consumptionMemberState := "RO", correctedReportingYear := 2026, correctedReportingMonth := 1,
            vatCorrectionDeltaEurCents := 1200, originalReturnFiledOn := some { year := 2026, month := 2, day := 10 } },
          { consumptionMemberState := "RO", correctedReportingYear := 2026, correctedReportingMonth := 1,
            vatCorrectionDeltaEurCents := 900, originalReturnFiledOn := some { year := 2026, month := 2, day := 25 } }
        ] } with
     | .value r => r.status == .conflictingOriginalFilingAcrossCorrectionLines &&
                   r.filingAndPaymentDeadline == some { year := 2026, month := 3, day := 31 } &&
                   r.totalNetVatPayableEurCents == none &&
                   r.totalNetVatPayableRoundedEurCents == none
     | _ => false) = true ∧
    -- 9. Final-3 Item 3: Explicit persistentNonCompliance=false returns doesNotApply while general status stays pending; unknown MSID preserves role-inapplicable consequence
    (evalArt315s2DeregistrationAndExclusion
      { role := .intermediaryArt315_2_16, romaniaIsMsid := some true,
        persistentNonCompliance := some false } =
      ⟨.missingExclusionEvidence, none, none,
       .pendingMissingOtherRemovalGroundEvidence, .doesNotApply, .notApplicableToRoleOrJurisdiction,
       [.inputFact "f_intermediary_quarterly_activity_history" [],
        .inputFact "f_lost_eligibility_conditions" []]⟩) ∧
    (evalArt315s2DeregistrationAndExclusion
      { role := .intermediaryArt315_2_16, romaniaIsMsid := none,
        persistentNonCompliance := some true } =
      ⟨.missingExclusionEvidence, none, none,
       .pendingMissingMsidJurisdictionEvidence, .pendingMissingMsidJurisdictionEvidence,
       .notApplicableToRoleOrJurisdiction, [.inputFact "f_romania_is_msid" []]⟩) ∧
    -- 10. Opus P2-1: Whole-cent rounded payable matches real EUR cent remittance (DE 10.33@19%=1.96, DE+RO=4.13, RO 100 RON@5.0321=4.17; 4.16 fails)
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some true, hasPriorPeriodCorrectionsInReturn := some false,
        returnIncludesIossVatId := some true, electronicAnnexIiiReturnFiled := some true,
        returnFilingDate := some { year := 2026, month := 3, day := 3 },
        paidInEurToSpecialAccountWithRef := some true, paymentAmountEurCents := some 196,
        paymentDate := some { year := 2026, month := 3, day := 3 },
        lines := some [{ consumptionMemberState := "DE", vatRateHundredths := 1900, currencyIsEur := true,
                         taxableBaseMinorUnits := 1033 }] } with
     | .value r => r.status == .returnComputedAndFilingPaymentVerified &&
                   r.totalNetVatPayableRoundedEurCents == some 196
     | _ => false) = true ∧
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some true, hasPriorPeriodCorrectionsInReturn := some false,
        returnIncludesIossVatId := some true, electronicAnnexIiiReturnFiled := some true,
        returnFilingDate := some { year := 2026, month := 3, day := 3 },
        paidInEurToSpecialAccountWithRef := some true, paymentAmountEurCents := some 413,
        paymentDate := some { year := 2026, month := 3, day := 3 },
        lines := some [
          { consumptionMemberState := "DE", vatRateHundredths := 1900, currencyIsEur := true, taxableBaseMinorUnits := 1033 },
          { consumptionMemberState := "RO", vatRateHundredths := 2100, currencyIsEur := true, taxableBaseMinorUnits := 1033 }
        ] } with
     | .value r => r.status == .returnComputedAndFilingPaymentVerified &&
                   r.totalNetVatPayableRoundedEurCents == some 413
     | _ => false) = true ∧
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some true, hasPriorPeriodCorrectionsInReturn := some false,
        returnIncludesIossVatId := some true, electronicAnnexIiiReturnFiled := some true,
        returnFilingDate := some { year := 2026, month := 3, day := 3 },
        paidInEurToSpecialAccountWithRef := some true, paymentAmountEurCents := some 417,
        paymentDate := some { year := 2026, month := 3, day := 3 },
        lines := some [
          { consumptionMemberState := "RO", vatRateHundredths := 2100, currencyIsEur := false,
            taxableBaseMinorUnits := 10000, ecbFxRateMicroPerEur := some 5032100,
            ecbRateTiming := some .nextPublicationDayFallbackWhenUnpublished }
        ] } with
     | .value r => r.status == .returnComputedAndFilingPaymentVerified &&
                   r.totalNetVatPayableRoundedEurCents == some 417
     | _ => false) = true ∧
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some true, hasPriorPeriodCorrectionsInReturn := some false,
        returnIncludesIossVatId := some true, electronicAnnexIiiReturnFiled := some true,
        returnFilingDate := some { year := 2026, month := 3, day := 3 },
        paidInEurToSpecialAccountWithRef := some true, paymentAmountEurCents := some 416,
        paymentDate := some { year := 2026, month := 3, day := 3 },
        lines := some [
          { consumptionMemberState := "RO", vatRateHundredths := 2100, currencyIsEur := false,
            taxableBaseMinorUnits := 10000, ecbFxRateMicroPerEur := some 5032100,
            ecbRateTiming := some .nextPublicationDayFallbackWhenUnpublished }
        ] } with
     | .value r => r.status == .nonCompliantReturnFilingIdOrPayment &&
                   r.totalNetVatPayableRoundedEurCents == some 417
     | _ => false) = true := by
  decide +kernel

-- Missing-fact reporting regressions (row-indexed FX & correction lines + correction & records)
example :
    (match evalArt315s2ReturnComputationFxAndImport
      { reportingYear := 2026, reportingMonth := 2, romaniaIsMsid := some true,
        hasTaxableIossSuppliesInPeriod := some true,
        hasPriorPeriodCorrectionsInReturn := some true,
        lines := some [{ consumptionMemberState := "RO", vatRateHundredths := 2100,
                         currencyIsEur := false, taxableBaseMinorUnits := 10000 }],
        correctionLines := some [{ consumptionMemberState := "DE",
                                   correctedReportingYear := 2026, correctedReportingMonth := 1,
                                   vatCorrectionDeltaEurCents := 500 }] } with
     | .value r =>
         r.status == .missingReturnOrFxEvidence &&
         r.missingFacts == [.inputFact "f_lines_ecb_fx_rate_micro_per_eur" [0],
                            .inputFact "f_lines_ecb_rate_timing" [0],
                            .inputFact "f_return_filing_date" [],
                            .inputFact "f_after_final_ioss_return_submitted" [],
                            .inputFact "f_correction_lines_original_return_filed_on_date" [0]]
     | _ => false) = true := by decide +kernel

example :
    (match evalArt315s2ReturnCorrection
      { originalReportingYear := 2026, originalReportingMonth := 1,
        originalReturnFiledOn := some { year := 2026, month := 3, day := 5 },
        subsequentReportingYear := 2026, subsequentReportingMonth := 2,
        subsequentReturnSubmittedOn := { year := 2026, month := 3, day := 5 },
        afterFinalIossReturnSubmitted := some false,
        identifiesConsumptionMs := some true,
        identifiesOriginalTaxPeriod := some true,
        correctionVatDeltaEurCents := some 100 } with
     | .value r =>
         r.status == .missingCorrectionEvidence &&
         r.missingFacts == [.inputFact "f_same_day_subsequent_after_original" []]
     | _ => false) = true := by decide +kernel

example :
    (match evalArt315s2VatRecoveryAndRecords
      { mode := .recordKeepingAndProductionArt315_2_25To27,
        operationYear := some 2026,
        isIntermediary := some true,
        maintainsIossOperationRegisterArt315_2_25 := some true,
        separateRegisterPerRepresentedTaxpayerArt315_2_25 := none,
        coreSupplyTaxPaymentAndDispatchParticularsArt63c_2 := some true,
        invoiceIssuedForSupply := some false,
        hasReturnedGoods := some false,
        orderOrUniqueTransactionIdRecordedArt63c_2 := some true,
        directlyInvolvedInDelivery := some false,
        availableElectronicallyOnRequestArt315_2_26 := some true,
        recordsStillRetained := some true } with
     | .value r =>
         r.status == .missingRecoveryOrRecordsEvidence &&
         r.missingFacts == [.inputFact "f_separate_register_per_represented_taxpayer_art315_2_25" []]
     | _ => false) = true := by decide +kernel

end RoFiscal.Articles.Art315s2
