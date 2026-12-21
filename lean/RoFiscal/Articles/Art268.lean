-- ABOUTME: Full formalization of Romanian Fiscal Code Art. 268(1),(3)-(10) and HG 1/2016 Titlul VII pct. 3 VAT scope rules.
-- ABOUTME: Covers domestic scope, R&D non-transfer (268(10)), ICA scope & EUR 10,000/34,000 lei threshold (268(3)-(5)), 2-year option & Art. 317 lock-in/cancellation (268(6)), exclusions (268(8)(a)-(d)), and treatments (268(9)(a)-(f)).

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.OtherActs.VatDirectiveBridge
import RoFiscal.Articles.Art307

namespace RoFiscal.Articles.Art268

open RoFiscal.Core RoFiscal.OtherActs.VatDirectiveBridge RoFiscal.Articles.Art307

/-- Statutory `Art. 268(4)(b)` ICA threshold: `EUR 10,000` (`HG 1/2016 Titlul VII pct. 3(5)`: `34,000 lei = 3,400,000 bani`). -/
def art268IcaCeilingBani : Nat := 3400000

/-- Statutory `Art. 268(4)(b)` ICA exemption threshold in euro-cents (`EUR 10,000`). -/
def art268IcaThresholdEurCents : Nat := 1000000

/-- Effective date of `Art. 310^2` cross-border EU SME scheme (`OG 22/2025`): `2025-09-01`. -/
private def art310s2EffectiveDay268 : Day := ymd 2025 9 1

/-!
## 1. Domestic Taxable VAT Scope & R&D Non-Transfer (`Art. 268(1),(10)` & `HG 1/2016 Titlul VII pct. 3(1)-(2),(15)`)
-/

inductive DomesticScopeStatus268 where
  | inScopeArt268_1
  | outsideScopeRdNoTransferArt268_10
  | outsideScopeFailedConditionA_NoSupplyOrConsideration
  | outsideScopeFailedConditionB_OutsideRoHg3_1
  | outsideScopeFailedConditionC_NotTaxablePerson
  | outsideScopeFailedConditionD_NotEconomicActivity
  | missingRdTransferEvidenceArt268_10
  | missingScopeEvidence
deriving DecidableEq, Repr

/-- Qualified input-VAT eligibility status for R&D projects without transfer of results (`Art. 268(10)` & `HG pct. 3(15)`):
    never certifies unconditional deduction entitlement without separately checking `Arts. 297-300`
    (output allocation, `Art. 298` special limits, `Art. 299` invoice formalities, and `Art. 300` pro rata). -/
inductive RdInputDeductionEligibility268_10 where
  | potentiallyEligibleSubjectToArts297To300
  | ineligibleNotTaxableOrNonEconomic
  | missingActorOrEconomicActivityEvidence
deriving DecidableEq, Repr

structure DomesticScope268Facts where
  supplyDay : Day
  /-- `Art. 268(10)` & `HG 1/2016 pct. 3(15)`: whether the operation occurs inside an R&D and innovation project. -/
  isRdInnovationProject : Bool := false
  /-- `Art. 268(10)` & `HG 1/2016 pct. 3(15)`: when `isRdInnovationProject = true`, whether the research results
      are transferred to another person (`some false` excludes the operation from VAT scope under condition `(a)`). -/
  rdResultsTransferredToOtherPerson : Option Bool := none
  /-- `Art. 268(1)(a)` & `HG 1/2016 pct. 3(2)`: supply or deemed supply under `Arts. 270-272` for consideration
      (direct link between client advantage and consideration, including barter, dues, or third-party payment). -/
  supplyOrDeemedWithConsideration : Option Bool
  /-- `Art. 268(1)(b)` & `HG 1/2016 pct. 3(1)`: place of supply is in Romania under `Art. 275` or `Art. 278`. -/
  placeInRomaniaArt275Or278 : Option Bool
  /-- `Art. 268(1)(c)`: carried out by a taxable person (`Art. 269(1)`) acting as such. -/
  byTaxablePersonActingAsSuch : Option Bool
  /-- `Art. 268(1)(d)`: results from an economic activity under `Art. 269(2)`. -/
  fromEconomicActivity : Option Bool
deriving DecidableEq, Repr

structure DomesticScope268Result where
  /-- `some true` = within Romanian VAT scope; `some false` = outside scope; `none` = missing required evidence. -/
  inScope : Option Bool
  status : DomesticScopeStatus268
  /-- `Art. 268(10)` sentence 2 & `HG 1/2016 pct. 3(15)`: for R&D projects without transfer of results,
      qualifies potential input-VAT eligibility subject to `Arts. 297-300` without asserting unconditional deduction. -/
  rdInputDeductionEligibilityArt268_10 : Option RdInputDeductionEligibility268_10
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art268DomesticScopeMissingFacts (f : DomesticScope268Facts)
    (st : DomesticScopeStatus268) (rdElig : Option RdInputDeductionEligibility268_10) : List FactKey :=
  match st with
  | .missingRdTransferEvidenceArt268_10 =>
      if f.rdResultsTransferredToOtherPerson.isNone then [.inputFact "f_rd_results_transferred_to_other_person" []] else []
  | .outsideScopeRdNoTransferArt268_10 =>
      if rdElig == some .missingActorOrEconomicActivityEvidence then
        (if f.byTaxablePersonActingAsSuch.isNone then [.inputFact "f_by_taxable_person_acting_as_such" []] else []) ++
        (if f.fromEconomicActivity.isNone then [.inputFact "f_from_economic_activity" []] else [])
      else []
  | .missingScopeEvidence =>
      (if f.supplyOrDeemedWithConsideration.isNone then [.inputFact "f_supply_or_deemed_with_consideration" []] else []) ++
      (if f.placeInRomaniaArt275Or278.isNone then [.inputFact "f_place_in_romania_art275_or278" []] else []) ++
      (if f.byTaxablePersonActingAsSuch.isNone then [.inputFact "f_by_taxable_person_acting_as_such" []] else []) ++
      (if f.fromEconomicActivity.isNone then [.inputFact "f_from_economic_activity" []] else [])
  | _ => []

/-- Evaluates `Art. 268(1)(a)-(d)`, `Art. 268(10)`, and `HG 1/2016 Titlul VII pct. 3(1)-(2),(15)`:
    - Blocks a day before `2025-01-01` as before coverage;
    - Short-circuits on any definite condition failure (`some false`) even if other optional facts are omitted;
    - Handles R&D projects without transfer of results (`Art. 268(10)`) as outside VAT scope while qualifying
      input-VAT deduction strictly as potential eligibility subject to `Arts. 297-300` (or requesting actor facts);
    - Preserves `inScope = none` when required evidence is missing rather than emitting a false `false`. -/
def evalArt268DomesticScope (f : DomesticScope268Facts) : Verdict DomesticScope268Result :=
  if f.supplyDay < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    let rdEligibility : Option RdInputDeductionEligibility268_10 :=
      if f.isRdInnovationProject && f.rdResultsTransferredToOtherPerson == some false then
        if f.byTaxablePersonActingAsSuch == some false || f.fromEconomicActivity == some false then
          some .ineligibleNotTaxableOrNonEconomic
        else if f.byTaxablePersonActingAsSuch == some true && f.fromEconomicActivity == some true then
          some .potentiallyEligibleSubjectToArts297To300
        else
          some .missingActorOrEconomicActivityEvidence
      else
        none
    if f.isRdInnovationProject && f.rdResultsTransferredToOtherPerson == some false then
      .value ⟨some false, .outsideScopeRdNoTransferArt268_10, rdEligibility,
        art268DomesticScopeMissingFacts f .outsideScopeRdNoTransferArt268_10 rdEligibility⟩
    else if f.supplyOrDeemedWithConsideration == some false then
      .value ⟨some false, .outsideScopeFailedConditionA_NoSupplyOrConsideration, none, []⟩
    else if f.placeInRomaniaArt275Or278 == some false then
      .value ⟨some false, .outsideScopeFailedConditionB_OutsideRoHg3_1, none, []⟩
    else if f.byTaxablePersonActingAsSuch == some false then
      .value ⟨some false, .outsideScopeFailedConditionC_NotTaxablePerson, none, []⟩
    else if f.fromEconomicActivity == some false then
      .value ⟨some false, .outsideScopeFailedConditionD_NotEconomicActivity, none, []⟩
    else if f.isRdInnovationProject && f.rdResultsTransferredToOtherPerson.isNone then
      .value ⟨none, .missingRdTransferEvidenceArt268_10, none,
        art268DomesticScopeMissingFacts f .missingRdTransferEvidenceArt268_10 none⟩
    else match f.supplyOrDeemedWithConsideration, f.placeInRomaniaArt275Or278,
               f.byTaxablePersonActingAsSuch, f.fromEconomicActivity with
      | some true, some true, some true, some true =>
          .value ⟨some true, .inScopeArt268_1, none, []⟩
      | _, _, _, _ =>
          .value ⟨none, .missingScopeEvidence, none,
            art268DomesticScopeMissingFacts f .missingScopeEvidence none⟩

/-!
## 2. ICA Threshold Turnover Composition & Resolved `Art. 268(4)(b)` Two-Year Test (`Art. 268(4)-(5)`, `HG pct. 3(5)-(9)`)
-/

/-- Categories for computing the `34,000 lei` (`EUR 10,000`) ICA ceiling under `Art. 268(5)` and
    `HG 1/2016 Titlul VII pct. 3(6)-(7)`. Only the six statutory `pct. 3(7)(a)-(f)` categories are excluded;
    unclassified lines withhold the total rather than silently contributing zero. -/
inductive IcaThresholdItemKind268 where
  | ordinaryGoodsArt268_5
  | thresholdBreachingTxnArt268_5
  | postImportOtherMsByNonTaxableLegal
  | excisableGoodsExcludedHg3_7a
  | newMeansOfTransportExcludedHg3_7b
  | installedOrAssembledArt275_1bExcludedHg3_7c
  | intraEuDistanceSaleArt275_2ExcludedHg3_7d
  | marginSchemeArt312ExcludedHg3_7e
  | networkEnergyArt275_1efExcludedHg3_7f
  | unclassifiedIcaLineRequiresClassification
deriving DecidableEq, Repr

private def IcaThresholdItemKind268.countsTowardCeiling : IcaThresholdItemKind268 → Bool
  | .ordinaryGoodsArt268_5
  | .thresholdBreachingTxnArt268_5
  | .postImportOtherMsByNonTaxableLegal => true
  | _ => false

/-- One ICA line item for `Art. 268(5)` ceiling calculation, valued strictly EXCLUDING VAT due or paid
    in the dispatch Member State. -/
structure IcaThresholdLine268 where
  kind : IcaThresholdItemKind268
  netValueExclDispatchVatBani : Nat
deriving DecidableEq, Repr

inductive IcaThresholdStatus268 where
  | belowCeilingBothYears
  | exceededPriorYearOnly
  | exceededCurrentYearOnly
  | exceededBothYears
  | conflictingPostImportBuyerKind
  | missingLineClassificationHg3_6_7
deriving DecidableEq, Repr

structure IcaThresholdFacts268 where
  buyerIsNonTaxableLegalPerson : Bool
  priorYearLines : List IcaThresholdLine268
  currentYearLinesInclThisTxn : List IcaThresholdLine268
deriving DecidableEq, Repr

structure IcaThresholdResult268 where
  status : IcaThresholdStatus268
  priorYearCountedBani : Option Nat
  currentYearCountedBani : Option Nat
  priorYearExceeded : Option Bool
  currentYearExceeded : Option Bool
  /-- Resolved `Art. 268(4)(b)` two-year test (`Art. 317(1)(a),(5)` & `HG 1/2016 pct. 3(8)-(9)`):
      `some true` iff BOTH prior year AND current year (incl. this transaction) are `≤ 34,000 lei`.
      Exceeding the threshold in EITHER single year disqualifies the `Art. 268(4)` exception. -/
  exceptionThresholdMetBothYears : Option Bool
deriving DecidableEq, Repr

private def sumCountedIcaLines (xs : List IcaThresholdLine268) : Nat :=
  xs.foldl (fun acc line =>
    if line.kind.countsTowardCeiling then acc + line.netValueExclDispatchVatBani else acc) 0

/-- Evaluates `Art. 268(4)(b)`, `Art. 268(5)`, and `HG 1/2016 Titlul VII pct. 3(5)-(7)`:
    - Includes ordinary goods (including prior acquisitions non-taxable under `Art. 268(4)`), the threshold-breaching
      transaction (`pct. 3(6)(b)`), and post-import transfers from another EU MS ONLY for non-taxable legal persons (`pct. 3(6)(c)`);
    - Excludes ONLY the six statutory `pct. 3(7)(a)-(f)` categories; withholds totals on any unclassified line;
    - Applies the `34,000 lei` (`EUR 10,000`) ceiling conjunctively to BOTH prior and current calendar years
      per `HG 1/2016 pct. 3(8)-(9)` and `Art. 317(1)(a),(5)`. -/
def evalArt268IcaThresholdTurnover (f : IcaThresholdFacts268) : IcaThresholdResult268 :=
  let hasPostImportLine :=
    f.priorYearLines.any (fun l => l.kind == .postImportOtherMsByNonTaxableLegal) ||
    f.currentYearLinesInclThisTxn.any (fun l => l.kind == .postImportOtherMsByNonTaxableLegal)
  let hasUnclassifiedLine :=
    f.priorYearLines.any (fun l => l.kind == .unclassifiedIcaLineRequiresClassification) ||
    f.currentYearLinesInclThisTxn.any (fun l => l.kind == .unclassifiedIcaLineRequiresClassification)
  if !f.buyerIsNonTaxableLegalPerson && hasPostImportLine then
    ⟨.conflictingPostImportBuyerKind, none, none, none, none, none⟩
  else if hasUnclassifiedLine then
    ⟨.missingLineClassificationHg3_6_7, none, none, none, none, none⟩
  else
    let prior := sumCountedIcaLines f.priorYearLines
    let curr := sumCountedIcaLines f.currentYearLinesInclThisTxn
    let pEx : Bool := decide (art268IcaCeilingBani < prior)
    let cEx : Bool := decide (art268IcaCeilingBani < curr)
    let st : IcaThresholdStatus268 :=
      if pEx && cEx then .exceededBothYears
      else if pEx then .exceededPriorYearOnly
      else if cEx then .exceededCurrentYearOnly
      else .belowCeilingBothYears
    ⟨st, some prior, some curr, some pEx, some cEx, some (!pEx && !cEx)⟩

/-!
## 3. ICA General-Regime Option, 2-Year Lock-In, Ceiling Breach, Services ID & Cancellation
(`Art. 268(6)-(7)`, `HG pct. 3(8)-(12)`, `HG pct. 90(2),(3),(6)`, `Art. 317(1)(a),(2),(5)-(7),(9)`, `Reg. 282/2011 Art. 4`)
-/

inductive IcaBuyerStatus268 where
  | normalTaxablePerson
  | exemptOnlyNoDeductionTaxablePerson
  | nonTaxableLegalPerson
  | privateConsumer
deriving DecidableEq, Repr

private def IcaBuyerStatus268.isEligibleForArt268_4 : IcaBuyerStatus268 → Bool
  | .exemptOnlyNoDeductionTaxablePerson | .nonTaxableLegalPerson => true
  | .normalTaxablePerson | .privateConsumer => false

private def IcaBuyerStatus268.isTaxablePerson : IcaBuyerStatus268 → Bool
  | .normalTaxablePerson | .exemptOnlyNoDeductionTaxablePerson => true
  | .nonTaxableLegalPerson | .privateConsumer => false

inductive IcaRegistrationBasis268 where
  /-- Not registered under `Art. 317` at all. -/
  | notRegisteredForIca
  /-- Already holds an `Art. 317(1)(b)-(d)` special VAT ID for intra-EU services or farmer supplies (`HG pct. 90(3)`). -/
  | registeredArt317ForServicesOrFarmerOnly
  /-- Registered under `Art. 317(1)(a)` due to exceeding the `34,000 lei` ICA threshold. -/
  | mandatoryThresholdBreachArt317_1a
  /-- Registered under `Art. 317(2)` by voluntary option (`Art. 268(6)`). -/
  | voluntaryOptionArt268_6And317_2
deriving DecidableEq, Repr

inductive IcaOptionStatus268 where
  | eligibleToOptArt268_6
  | mandatoryRegistrationRequiredArt317_1a
  | thresholdExceededExistingArt317CoversIca
  | thresholdExceededNoRoArt317ApplicantNexus
  | ineligibleNoRoArt317ApplicantNexus
  | lockedInThresholdBreachHg3_8_9
  | lockedInVoluntaryOptionArt268_6
  | tacitOptionOrReExerciseArt317_7
  | eligibleToCancelArt317_5_6
  | cancelledArt317GeneralRegimeEnded
  | ineligibleBuyerOrArt316
  | missingRegistrationOrTacitUseEvidence
  | conflictingOptionFacts
deriving DecidableEq, Repr

structure IcaOptionFacts268 where
  buyerStatus : IcaBuyerStatus268
  registeredOrObligatedArt316 : Bool
  /-- `Art. 317(1)(a),(2)`: applicant has economic seat in Romania, is a Romanian non-taxable legal person,
      or applies the inbound `Art. 310^2` EX scheme (required for Romanian `Art. 317` registration/option). -/
  establishedInRomaniaOrAppliesArt310_2 : Option Bool := none
  priorYearCountedIcaBani : Nat
  currentYearCountedIcaBani : Nat
  currentCalendarYear : Nat
  registrationBasis : IcaRegistrationBasis268
  /-- Effective calendar year in which the `Art. 317(1)(a)` or `Art. 317(2)` registration took effect (`HG pct. 90(2)`). -/
  registrationYear : Option Nat := none
  /-- `HG pct. 90(3)` & `Reg. 282/2011 Art. 4`: when holding an `Art. 317(1)(b)-(d)` services/farmer VAT ID,
      whether that VAT ID was communicated to the EU goods supplier (triggering tacit `Art. 268(6)` option). -/
  communicatedServicesArt317CodeForGoodsIca : Option Bool := none
  /-- `HG pct. 3(10),(12)` & `Art. 317(7)`: after the minimum lock-in expired, whether an ICA was made using the `Art. 317` code. -/
  madeIcaUsingArt317CodeAfterLockIn : Option Bool := none
  /-- Effective calendar year of the tacit option or post-lock-in code re-exercise (fixes the 2-following-year lock-in
      at `tacitReExerciseYear + 3` regardless of query year). -/
  tacitReExerciseYear : Option Nat := none
  /-- `Art. 317(9)` & `HG pct. 90(6)`: when eligible to request cancellation, whether cancellation was actually
      requested and took effect (eligibility alone does NOT terminate the general ICA regime). -/
  cancellationRequestedAndEffectiveArt317_9 : Option Bool := none
deriving DecidableEq, Repr

structure IcaOptionResult268 where
  status : IcaOptionStatus268
  canElectOptionArt268_6 : Option Bool
  generalIcaRegimeApplies : Option Bool
  /-- Whether a NEW Romanian `Art. 317(1)(a)` registration is required (false if already registered under `Art. 317` or lacking nexus). -/
  requiresNewArt317Registration : Option Bool
  canRequestCancellationArt317 : Option Bool
  earliestCancellationYear : Option Nat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art268IcaOptionMissingFacts (f : IcaOptionFacts268) : List FactKey :=
  match f.registrationBasis with
  | .notRegisteredForIca =>
      if f.establishedInRomaniaOrAppliesArt310_2.isNone then [.inputFact "f_established_in_romania_or_applies_art310_2" []] else []
  | .registeredArt317ForServicesOrFarmerOnly =>
      if f.communicatedServicesArt317CodeForGoodsIca.isNone then
        [.inputFact "f_communicated_services_art317_code_for_goods_ica" []]
      else if f.communicatedServicesArt317CodeForGoodsIca == some true then
        if f.tacitReExerciseYear.isNone then [.inputFact "f_tacit_re_exercise_year" []] else []
      else
        if f.registrationYear.isNone then [.inputFact "f_registration_year" []] else []
  | .mandatoryThresholdBreachArt317_1a | .voluntaryOptionArt268_6And317_2 =>
      if f.registrationYear.isNone then [.inputFact "f_registration_year" []]
      else if f.madeIcaUsingArt317CodeAfterLockIn.isNone then [.inputFact "f_made_ica_using_art317_code_after_lock_in" []]
      else if f.tacitReExerciseYear.isNone then [.inputFact "f_tacit_re_exercise_year" []]
      else []

private def emptyOptionResult268 (st : IcaOptionStatus268) : IcaOptionResult268 :=
  ⟨st, none, none, none, none, none, []⟩

/-- Evaluates `Art. 268(6)` option eligibility, `Art. 317(1)(a),(2),(5)-(7),(9)` registration/lock-in/cancellation,
    `HG 1/2016 pct. 3(8)-(12)`, `HG pct. 90(2)-(3),(6)`, and `Reg. 282/2011 Art. 4`:
    - Blocks pre-2016 years (`< 2016`) for historical text;
    - Requires Romanian `Art. 317(1)(a),(2)` applicant nexus before certifying mandatory new registration;
    - Separates holding an `Art. 317(1)(b)-(d)` services/farmer ID from communicating it for goods (`HG pct. 90(3)`);
    - Fixes tacit option / re-exercise lock-in from `tacitReExerciseYear + 3` (never shifting with `currentCalendarYear`);
    - Does not backdate an unmade `Art. 317(1)(a)` registration (`earliestCancellationYear = none` when unregistered);
    - Separates cancellation eligibility (`canRequestCancellationArt317 = some true`) from actual cancellation effect
      (`Art. 317(9)` & `HG pct. 90(6)`): never asserts `generalIcaRegimeApplies = some false` without request evidence. -/
def evalArt268IcaOptionAndLockIn (f : IcaOptionFacts268) : Verdict IcaOptionResult268 :=
  if ymd f.currentCalendarYear 1 1 < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    let pEx : Bool := decide (art268IcaCeilingBani < f.priorYearCountedIcaBani)
    let cEx : Bool := decide (art268IcaCeilingBani < f.currentYearCountedIcaBani)
    let anyEx : Bool := pEx || cEx
    let regYearInvalid : Bool :=
      match f.registrationYear with
      | none => false
      | some ry => decide (f.currentCalendarYear < ry)
    let tacitYearInvalid : Bool :=
      match f.tacitReExerciseYear with
      | none => false
      | some ty => decide (f.currentCalendarYear < ty) || decide (ty < 2016)
    let lockInEndOpt : Option Nat :=
      match f.registrationBasis, f.registrationYear with
      | .mandatoryThresholdBreachArt317_1a, some ry => some (ry + 2)
      | .voluntaryOptionArt268_6And317_2, some ry => some (ry + 3)
      | _, _ => none
    let afterLockInBeforeExpiry : Bool :=
      match lockInEndOpt with
      | some endYr => decide (f.currentCalendarYear < endYr) && f.madeIcaUsingArt317CodeAfterLockIn == some true
      | none => false
    let tacitYearBeforeLockInEnd : Bool :=
      match lockInEndOpt, f.tacitReExerciseYear with
      | some endYr, some ty => decide (ty < endYr)
      | _, _ => false
    let tacitYearBeforeRegYear : Bool :=
      match f.registrationYear, f.tacitReExerciseYear with
      | some ry, some ty => decide (ty < ry)
      | _, _ => false
    let servicesBasisNonTaxableBuyer : Bool :=
      f.registrationBasis == .registeredArt317ForServicesOrFarmerOnly && !f.buyerStatus.isTaxablePerson
    let tacitYearWithoutFlag : Bool :=
      f.tacitReExerciseYear.isSome &&
      ((f.registrationBasis == .registeredArt317ForServicesOrFarmerOnly &&
          f.communicatedServicesArt317CodeForGoodsIca == some false) ||
       ((f.registrationBasis == .mandatoryThresholdBreachArt317_1a ||
         f.registrationBasis == .voluntaryOptionArt268_6And317_2) &&
          f.madeIcaUsingArt317CodeAfterLockIn == some false))
    let basisConflict : Bool :=
      regYearInvalid ||
      tacitYearInvalid ||
      tacitYearBeforeRegYear ||
      servicesBasisNonTaxableBuyer ||
      afterLockInBeforeExpiry ||
      tacitYearBeforeLockInEnd ||
      tacitYearWithoutFlag ||
      (f.registrationBasis == .notRegisteredForIca &&
        (f.registrationYear.isSome || f.madeIcaUsingArt317CodeAfterLockIn == some true ||
         f.communicatedServicesArt317CodeForGoodsIca == some true || f.tacitReExerciseYear.isSome ||
         f.cancellationRequestedAndEffectiveArt317_9 == some true)) ||
      (f.registrationBasis != .registeredArt317ForServicesOrFarmerOnly &&
        f.communicatedServicesArt317CodeForGoodsIca == some true) ||
      (f.registrationBasis != .notRegisteredForIca &&
        (f.registeredOrObligatedArt316 || !f.buyerStatus.isEligibleForArt268_4)) ||
      (f.buyerStatus == .privateConsumer && f.registeredOrObligatedArt316)
    if basisConflict then
      .value (emptyOptionResult268 .conflictingOptionFacts)
    else if f.registeredOrObligatedArt316 || !f.buyerStatus.isEligibleForArt268_4 then
      let genApplies : Bool := f.buyerStatus != .privateConsumer
      .value ⟨.ineligibleBuyerOrArt316, some false, some genApplies, some false, some false, none, []⟩
    else
      let evalPostLockCancel (firstCancel : Nat) : Verdict IcaOptionResult268 :=
        match f.cancellationRequestedAndEffectiveArt317_9 with
        | some true =>
            .value ⟨.cancelledArt317GeneralRegimeEnded, some false, some false, some false, some false, some firstCancel, []⟩
        | some false =>
            .value ⟨.eligibleToCancelArt317_5_6, some false, some true, some false, some true, some firstCancel, []⟩
        | none =>
            .value ⟨.eligibleToCancelArt317_5_6, some false, none, some false, some true, some firstCancel, []⟩
      match f.registrationBasis with
      | .notRegisteredForIca =>
          match f.establishedInRomaniaOrAppliesArt310_2 with
          | none =>
              .value ⟨.missingRegistrationOrTacitUseEvidence, none, if anyEx then some true else some false,
                      none, some false, none, art268IcaOptionMissingFacts f⟩
          | some false =>
              if anyEx then
                .value ⟨.thresholdExceededNoRoArt317ApplicantNexus, some false, some true, some false, some false, none, []⟩
              else
                .value ⟨.ineligibleNoRoArt317ApplicantNexus, some false, some false, some false, some false, none, []⟩
          | some true =>
              if anyEx then
                -- HG pct. 90(2) & Art. 317(5): do not backdate an unmade registration; earliest cancellation depends on effective registration year.
                .value ⟨.mandatoryRegistrationRequiredArt317_1a, some false, some true, some true, some false, none, []⟩
              else
                .value ⟨.eligibleToOptArt268_6, some true, some false, some false, some false,
                        some (f.currentCalendarYear + 3), []⟩
      | .registeredArt317ForServicesOrFarmerOnly =>
          -- Already holds an Art. 317(1)(b)-(d) ID: never owes a second Art. 317(1)(a) registration.
          -- Under Art. 317(8)-(9) & HG pct. 90(6), a (1)(b)-(d) code may be cancelled after its registration year (ry + 1)
          -- unless Art. 317(5)-(7) require retention (threshold breach or tacit goods communication).
          let breachCancel : Nat :=
            if cEx then f.currentCalendarYear + 2
            else if pEx then f.currentCalendarYear + 1
            else 0
          if anyEx then
            if f.cancellationRequestedAndEffectiveArt317_9 == some true then
              .value (emptyOptionResult268 .conflictingOptionFacts)
            else
              let effectiveCancelOpt : Option Nat :=
                match f.communicatedServicesArt317CodeForGoodsIca, f.tacitReExerciseYear with
                | some true, some ty =>
                    -- If prior-year excess already compelled retention throughout `currentCalendarYear`,
                    -- code use in `currentCalendarYear` is compulsory (not a fresh Art. 317(7) renewal).
                    if pEx && ty == f.currentCalendarYear then some breachCancel
                    else some (max breachCancel (ty + 3))
                | some false, _ => some breachCancel
                | _, _ => none
              .value ⟨.thresholdExceededExistingArt317CoversIca, some false, some true, some false, some false,
                      effectiveCancelOpt, []⟩
          else match f.communicatedServicesArt317CodeForGoodsIca with
            | none =>
                .value ⟨.missingRegistrationOrTacitUseEvidence, none, none, some false, none, none, art268IcaOptionMissingFacts f⟩
            | some false =>
                -- HG pct. 90(3) & Reg. 282/2011 Art. 4: holding a services ID without communicating it for goods keeps Art. 268(4) intact;
                -- keep the right to elect Art. 268(6) separate from cancellation of the current Art. 317(1)(b)-(d) code (ry + 1).
                match f.registrationYear with
                | none =>
                    if f.cancellationRequestedAndEffectiveArt317_9 == some true then
                      .value ⟨.missingRegistrationOrTacitUseEvidence, some true, some false, some false, none, none, art268IcaOptionMissingFacts f⟩
                    else
                      .value ⟨.eligibleToOptArt268_6, some true, some false, some false, none, none, []⟩
                | some ry =>
                    let firstServiceCancel := ry + 1
                    if decide (f.currentCalendarYear < firstServiceCancel) then
                      if f.cancellationRequestedAndEffectiveArt317_9 == some true then
                        .value (emptyOptionResult268 .conflictingOptionFacts)
                      else
                        .value ⟨.eligibleToOptArt268_6, some true, some false, some false, some false,
                                some firstServiceCancel, []⟩
                    else
                      match f.cancellationRequestedAndEffectiveArt317_9 with
                      | some true =>
                          .value ⟨.cancelledArt317GeneralRegimeEnded, some true, some false, some false, some false,
                                  some firstServiceCancel, []⟩
                      | some false | none =>
                          .value ⟨.eligibleToOptArt268_6, some true, some false, some false, some true,
                                  some firstServiceCancel, []⟩
            | some true =>
                match f.tacitReExerciseYear with
                | none =>
                    .value ⟨.missingRegistrationOrTacitUseEvidence, some false, some true, some false, none, none, art268IcaOptionMissingFacts f⟩
                | some ty =>
                    let tacitEnd := ty + 3
                    if decide (f.currentCalendarYear < tacitEnd) then
                      if f.cancellationRequestedAndEffectiveArt317_9 == some true then
                        .value (emptyOptionResult268 .conflictingOptionFacts)
                      else
                        .value ⟨.tacitOptionOrReExerciseArt317_7, some false, some true, some false, some false,
                                some tacitEnd, []⟩
                    else
                      evalPostLockCancel tacitEnd
      | .mandatoryThresholdBreachArt317_1a | .voluntaryOptionArt268_6And317_2 =>
          match f.registrationYear with
          | none =>
              .value ⟨.missingRegistrationOrTacitUseEvidence, none, some true, some false, none, none, art268IcaOptionMissingFacts f⟩
          | some ry =>
              let isVoluntary := f.registrationBasis == .voluntaryOptionArt268_6And317_2
              let firstCancel := if isVoluntary then ry + 3 else ry + 2
              let breachCancel : Nat :=
                if cEx then f.currentCalendarYear + 2
                else if pEx then f.currentCalendarYear + 1
                else 0
              if decide (f.currentCalendarYear < firstCancel) then
                if f.cancellationRequestedAndEffectiveArt317_9 == some true then
                  .value (emptyOptionResult268 .conflictingOptionFacts)
                else
                  let effectiveCancel := max firstCancel breachCancel
                  let lockedSt :=
                    if isVoluntary then .lockedInVoluntaryOptionArt268_6
                    else .lockedInThresholdBreachHg3_8_9
                  .value ⟨lockedSt, some false, some true, some false, some false, some effectiveCancel, []⟩
              else if f.currentCalendarYear == firstCancel && pEx then
                -- Art. 317(5),(7) & HG pct. 3(9)-(12): in the first nominal post-lock year, prior-year excess
                -- already compels retention before any purchase that year, so code use is compulsory rather than
                -- a voluntary tacit renewal (no fictitious election year required).
                if f.cancellationRequestedAndEffectiveArt317_9 == some true then
                  .value (emptyOptionResult268 .conflictingOptionFacts)
                else
                  let effectiveCancel := max firstCancel breachCancel
                  .value ⟨.lockedInThresholdBreachHg3_8_9, some false, some true, some false, some false,
                          some effectiveCancel, []⟩
              else match f.madeIcaUsingArt317CodeAfterLockIn with
                | none =>
                    if anyEx && f.cancellationRequestedAndEffectiveArt317_9 == some true then
                      .value (emptyOptionResult268 .conflictingOptionFacts)
                    else
                      -- Never publish a potentially shortened cancellation year while post-lock use history is omitted.
                      .value ⟨.missingRegistrationOrTacitUseEvidence, some false,
                              if anyEx then some true else none, some false,
                              if anyEx then some false else none, none, art268IcaOptionMissingFacts f⟩
                | some true =>
                    match f.tacitReExerciseYear with
                    | none =>
                        if anyEx && f.cancellationRequestedAndEffectiveArt317_9 == some true then
                          .value (emptyOptionResult268 .conflictingOptionFacts)
                        else
                          .value ⟨.missingRegistrationOrTacitUseEvidence, some false,
                                  if anyEx then some true else none, some false,
                                  if anyEx then some false else none, none, art268IcaOptionMissingFacts f⟩
                    | some ty =>
                        if pEx && ty == f.currentCalendarYear then
                          -- Compulsory code use in `currentCalendarYear` after prior-year excess cannot start a fresh 2-year renewal.
                          if f.cancellationRequestedAndEffectiveArt317_9 == some true then
                            .value (emptyOptionResult268 .conflictingOptionFacts)
                          else
                            let effectiveCancel := max firstCancel breachCancel
                            .value ⟨.lockedInThresholdBreachHg3_8_9, some false, some true, some false, some false,
                                    some effectiveCancel, []⟩
                        else
                          -- An established tacit renewal in `ty` binds through `ty + 2` (earliest cancel `ty + 3`);
                          -- a later excess can never shorten an already effective election (apply latest minimum year).
                          let tacitEnd := ty + 3
                          let combinedCancel := max (max firstCancel breachCancel) tacitEnd
                          if decide (f.currentCalendarYear < combinedCancel) || anyEx then
                            if f.cancellationRequestedAndEffectiveArt317_9 == some true then
                              .value (emptyOptionResult268 .conflictingOptionFacts)
                            else
                              let st :=
                                if decide (f.currentCalendarYear < tacitEnd) && (!anyEx || breachCancel ≤ tacitEnd) then
                                  .tacitOptionOrReExerciseArt317_7
                                else .lockedInThresholdBreachHg3_8_9
                              .value ⟨st, some false, some true, some false, some false, some combinedCancel, []⟩
                          else
                            evalPostLockCancel combinedCancel
                | some false =>
                    if anyEx then
                      if f.cancellationRequestedAndEffectiveArt317_9 == some true then
                        .value (emptyOptionResult268 .conflictingOptionFacts)
                      else
                        let effectiveCancel := max firstCancel breachCancel
                        let lockedSt :=
                          if isVoluntary then .lockedInVoluntaryOptionArt268_6
                          else .lockedInThresholdBreachHg3_8_9
                        .value ⟨lockedSt, some false, some true, some false, some false, some effectiveCancel, []⟩
                    else
                      evalPostLockCancel firstCancel

/-!
## 4. Authoritative Intra-Community Acquisition Scope Evaluator (`Art. 268(3),(4),(8)(a)-(d)` & `HG pct. 3(3)-(4),(13)`)
-/

inductive IcaCategory268 where
  | ordinaryGoodsArt268_3a
  /-- `Art. 273(4)` (NOT `Art. 273(2)(b)` armed forces): non-taxable legal person's own import in another EU MS followed by transport to Romania. -/
  | postImportNonTaxableLegalArt273_4
  | newMeansOfTransportArt268_3b
  | excisableGoodsArt268_3c
  | installedOrAssembledArt275_1b
  | intraEuDistanceSaleArt275_2
  | networkEnergyArt275_1ef
deriving DecidableEq, Repr

/-- Seller qualification for the `Art. 268(8)(c)` margin-scheme ICA exclusion (`Art. 312` goods). -/
inductive Art312MarginSellerRole where
  | none
  | taxableResellerDealerArt313_326
  | publicAuctionOrganizerArt333
deriving DecidableEq, Repr

inductive IcaScopeStatus268 where
  | taxableOrdinaryIcaArt268_3a
  | taxablePostImportIcaArt273_4
  | taxableNewMeansOfTransportArt268_3b
  | taxableExcisableGoodsArt268_3c
  | outsideScopeNoConsiderationOrOutsideRo
  | excludedGovernedByArt275SupplyRule
  | outsideScopePrivateConsumerNotNewVehicle
  | outsideScopeSupplierNotTaxableOrSmallEnterprise
  | excludedBelowThresholdArt268_4
  | excludedArt268_8aExempt294hToN
  | excludedArt268_8bTriangulation
  | excludedArt268_8cMarginScheme
  | excludedArt268_8dCustomsSuspensionEndsRo
  | missingIcaEvidence
  | conflictingIcaFacts
deriving DecidableEq, Repr

structure IcaScope268Facts where
  acquisitionDay : Day
  forConsiderationOrDeemedArt273 : Option Bool
  placeInRomaniaArt276 : Option Bool
  category : IcaCategory268
  buyerStatus : IcaBuyerStatus268
  buyerRegisteredOrObligatedArt316 : Bool := false
  /-- Required for `ordinaryGoodsArt268_3a`: supplier in dispatch MS is a taxable person acting as such. -/
  supplierTaxableActingAsSuch : Option Bool := none
  /-- Required for `ordinaryGoodsArt268_3a`: whether supplier applies the SME regime in dispatch MS. -/
  supplierSmallEnterpriseInDispatchMs : Option Bool := none
  /-- Prior-year counted ICA turnover in bani (`Art. 268(4)(b)` & `Art. 268(5)`). -/
  priorYearCountedIcaBani : Option Nat := none
  /-- Current-year counted ICA turnover including this transaction in bani (`Art. 268(4)(b)` & `HG pct. 3(6)(b)`). -/
  currentYearCountedIcaInclThisBani : Option Nat := none
  /-- Whether an eligible `Art. 268(4)(a)` buyer opted or remains locked into the general regime (`Art. 268(6)`). -/
  optedOrLockedInGeneralRegimeArt268_6 : Option Bool := none
  /-- `Art. 268(8)(a)`: domestic supply in Romania would be exempt under `Art. 294(1)(h)-(n)`. -/
  exemptDomesticEquivalentArt294_1hToN : Option Bool := none
  /-- `Art. 268(8)(b)`: full triangular transaction facts verified via `Art307.evalArt307Triangulation`. -/
  triangulation : Option TriangulationFacts307 := none
  /-- `Art. 268(8)(c)`: whether goods are `Art. 312` second-hand/art/collectors/antiques sold by a dealer
      or public-auction organizer acting in that capacity. -/
  art312MarginGoodsAndSeller : Art312MarginSellerRole := .none
  /-- `Art. 268(8)(c)`: whether the goods were taxed in the dispatch MS under Directive 112 Arts. 313/326 or 333. -/
  taxedUnderMarginSchemeInDispatchMs : Option Bool := none
  /-- `Art. 268(8)(d)`: whether the ICA follows a supply of goods in a customs suspension regime or internal transit. -/
  followsSupplyInCustomsSuspensionOrInternalTransit : Bool := false
  /-- `Art. 268(8)(d)`: whether that customs suspension regime or internal transit procedure ends in Romania. -/
  regimeOrInternalTransitEndsInRomania : Option Bool := none
deriving DecidableEq, Repr

structure IcaScope268Result where
  inScope : Option Bool
  status : IcaScopeStatus268
  triangulationDeterminationArt268_8b : TriangulationDetermination
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art268IcaScopeMissingFacts (f : IcaScope268Facts)
    (triDet : TriangulationDetermination) : List FactKey :=
  (if f.forConsiderationOrDeemedArt273.isNone then [.inputFact "f_for_consideration_or_deemed_art273" []] else []) ++
  (if f.placeInRomaniaArt276.isNone then [.inputFact "f_place_in_romania_art276" []] else []) ++
  (if f.exemptDomesticEquivalentArt294_1hToN.isNone then [.inputFact "f_exempt_domestic_equivalent_art294_1h_to_n" []] else []) ++
  (if f.art312MarginGoodsAndSeller != .none && f.taxedUnderMarginSchemeInDispatchMs.isNone then
     [.inputFact "f_taxed_under_margin_scheme_in_dispatch_ms" []]
   else []) ++
  (if f.followsSupplyInCustomsSuspensionOrInternalTransit && f.regimeOrInternalTransitEndsInRomania.isNone then
     [.inputFact "f_regime_or_internal_transit_ends_in_romania" []]
   else []) ++
  (if triDet == .undeterminedMissingEvidence then
     match f.triangulation with
     | some tri =>
         (if tri.transportArranger.isNone then [.inputFact "f_triangulation_transport_arranger" []] else []) ++
         (if tri.recipientDesignatedLiable.isNone then [.inputFact "f_triangulation_recipient_designated_liable" []] else []) ++
         (if tri.invoiceContainsReverseChargeMention.isNone then [.inputFact "f_triangulation_invoice_contains_reverse_charge_mention" []] else [])
     | none => []
   else []) ++
  (if f.category == .ordinaryGoodsArt268_3a then
     (if f.supplierTaxableActingAsSuch.isNone then [.inputFact "f_supplier_taxable_acting_as_such" []] else []) ++
     (if f.supplierSmallEnterpriseInDispatchMs.isNone then [.inputFact "f_supplier_small_enterprise_in_dispatch_ms" []] else [])
   else []) ++
  (if (f.category == .ordinaryGoodsArt268_3a || f.category == .postImportNonTaxableLegalArt273_4) &&
      f.buyerStatus.isEligibleForArt268_4 && !f.buyerRegisteredOrObligatedArt316 then
     let priorEx := f.priorYearCountedIcaBani.map (fun p => decide (art268IcaCeilingBani < p))
     let currEx := f.currentYearCountedIcaInclThisBani.map (fun c => decide (art268IcaCeilingBani < c))
     if f.optedOrLockedInGeneralRegimeArt268_6 != some true && priorEx != some true && currEx != some true then
       (if f.optedOrLockedInGeneralRegimeArt268_6.isNone then [.inputFact "f_opted_or_locked_in_general_regime_art268_6" []] else []) ++
       (if f.priorYearCountedIcaBani.isNone then [.inputFact "f_prior_year_counted_ica_lei" []] else []) ++
       (if f.currentYearCountedIcaInclThisBani.isNone then [.inputFact "f_current_year_counted_ica_incl_this_lei" []] else [])
     else []
   else [])

/-- Evaluates `Art. 268(3)(a)-(c)`, `Art. 268(4)`, `Art. 268(8)(a)-(d)`, and `HG 1/2016 Titlul VII pct. 3(3)-(4),(13)`:
    - Blocks a day before `2025-01-01` as before coverage;
    - Enforces `Art. 273(4)` restriction so `postImportNonTaxableLegalArt273_4` is valid ONLY for a
      `nonTaxableLegalPerson` (never bypassing the `Art. 268(3)(a)` supplier test for ordinary taxable buyers);
    - Reconciles outer buyer, place, consideration, and category facts against nested `Art307.evalArt307Triangulation`
      before publishing `Art. 268(8)(b)` triangulation relief (never certifying `.applies` on contradictions);
    - Verifies both `Art. 268(8)(c)` margin-scheme routes (dealer Arts. 313/326 & public auction Art. 333)
      and both `Art. 268(8)(d)` customs-suspension/internal-transit conditions;
    - Applies the resolved `Art. 268(4)(b)` conjunctive two-year ceiling (`≤ 34,000 lei` in BOTH years). -/
def evalArt268IcaScope (f : IcaScope268Facts) : Verdict IcaScope268Result :=
  if f.acquisitionDay < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    let triDetRaw : TriangulationDetermination :=
      match f.triangulation with
      | none => .doesNotApply
      | some tri => (evalArt307Triangulation tri).icaNonTaxableArt268_8b
    let triOuterConflict : Bool :=
      match f.triangulation with
      | none => false
      | some tri =>
          -- Art. 268(8)(b) pct. 1: acquiring reseller B MUST be a taxable person (distinct from recipient C in pct. 4).
          -- Art. 276(1) arrival in Romania implies Art. 276 place in Romania (so outer false + inner true conflicts).
          -- Art. 276(2) VAT-ID safety-net applies ONLY to Art. 268(3)(a) ordinary goods (excluding new means of
          -- transport (3)(b) and excisable goods (3)(c)): therefore outer true + inner false is compatible ONLY for
          -- `ordinaryGoodsArt268_3a` and conflicts for all other categories.
          (f.buyerStatus.isTaxablePerson != tri.resellerIsTaxablePerson) ||
          (f.placeInRomaniaArt276 == some false && tri.icaPlaceInRomaniaArt276_1) ||
          (f.category != .ordinaryGoodsArt268_3a &&
            f.placeInRomaniaArt276 == some true && !tri.icaPlaceInRomaniaArt276_1) ||
          (f.forConsiderationOrDeemedArt273 == some false &&
            (triDetRaw == .applies || tri.acquiredForOnwardSupplyInRo)) ||
          ((f.category == .installedOrAssembledArt275_1b ||
            f.category == .intraEuDistanceSaleArt275_2 ||
            f.category == .networkEnergyArt275_1ef ||
            f.category == .postImportNonTaxableLegalArt273_4) &&
            (triDetRaw == .applies || tri.icaPlaceInRomaniaArt276_1))
    -- Reconcile Art. 268(8)(b) determination once before ALL early returns (including Art. 268(8)(a),(c),(d)):
    -- never publish raw `.applies` when outer consideration or place evidence is omitted.
    let triDet : TriangulationDetermination :=
      if triDetRaw == .applies &&
         !(f.forConsiderationOrDeemedArt273 == some true && f.placeInRomaniaArt276 == some true) then
        .undeterminedMissingEvidence
      else
        triDetRaw
    let hasConflict : Bool :=
      (f.buyerStatus == .privateConsumer && f.buyerRegisteredOrObligatedArt316) ||
      (f.category == .postImportNonTaxableLegalArt273_4 && f.buyerStatus != .nonTaxableLegalPerson) ||
      (f.category == .newMeansOfTransportArt268_3b && f.art312MarginGoodsAndSeller != .none) ||
      (f.art312MarginGoodsAndSeller == .none && f.taxedUnderMarginSchemeInDispatchMs == some true) ||
      (!f.followsSupplyInCustomsSuspensionOrInternalTransit && f.regimeOrInternalTransitEndsInRomania == some true) ||
      triOuterConflict
    if hasConflict then
      .value ⟨none, .conflictingIcaFacts, .doesNotApply, []⟩
    else if f.forConsiderationOrDeemedArt273 == some false || f.placeInRomaniaArt276 == some false then
      .value ⟨some false, .outsideScopeNoConsiderationOrOutsideRo, .doesNotApply, []⟩
    else if f.category == .installedOrAssembledArt275_1b ||
            f.category == .intraEuDistanceSaleArt275_2 ||
            f.category == .networkEnergyArt275_1ef then
      .value ⟨some false, .excludedGovernedByArt275SupplyRule, .doesNotApply, []⟩
    else if f.exemptDomesticEquivalentArt294_1hToN == some true then
      .value ⟨some false, .excludedArt268_8aExempt294hToN, triDet, []⟩
    else if triDetRaw == .applies then
      if triDet == .applies then
        .value ⟨some false, .excludedArt268_8bTriangulation, .applies, []⟩
      else
        .value ⟨none, .missingIcaEvidence, .undeterminedMissingEvidence, art268IcaScopeMissingFacts f .undeterminedMissingEvidence⟩
    else if f.art312MarginGoodsAndSeller != .none && f.taxedUnderMarginSchemeInDispatchMs == some true then
      .value ⟨some false, .excludedArt268_8cMarginScheme, triDet, []⟩
    else if f.followsSupplyInCustomsSuspensionOrInternalTransit &&
            f.regimeOrInternalTransitEndsInRomania == some true then
      .value ⟨some false, .excludedArt268_8dCustomsSuspensionEndsRo, triDet, []⟩
    else
      -- Check category-specific definite exclusions BEFORE missing evidence
      let marginUndet : Bool :=
        f.art312MarginGoodsAndSeller != .none && f.taxedUnderMarginSchemeInDispatchMs.isNone
      let customsUndet : Bool :=
        f.followsSupplyInCustomsSuspensionOrInternalTransit && f.regimeOrInternalTransitEndsInRomania.isNone
      let triUndet : Bool := triDet == .undeterminedMissingEvidence
      let coreMissing : Bool :=
        f.forConsiderationOrDeemedArt273.isNone || f.placeInRomaniaArt276.isNone ||
        f.exemptDomesticEquivalentArt294_1hToN.isNone || marginUndet || customsUndet || triUndet
      match f.category with
      | .newMeansOfTransportArt268_3b =>
          if coreMissing then
            .value ⟨none, .missingIcaEvidence, triDet, art268IcaScopeMissingFacts f triDet⟩
          else
            .value ⟨some true, .taxableNewMeansOfTransportArt268_3b, triDet, []⟩
      | .excisableGoodsArt268_3c =>
          if f.buyerStatus == .privateConsumer then
            .value ⟨some false, .outsideScopePrivateConsumerNotNewVehicle, triDet, []⟩
          else if coreMissing then
            .value ⟨none, .missingIcaEvidence, triDet, art268IcaScopeMissingFacts f triDet⟩
          else
            .value ⟨some true, .taxableExcisableGoodsArt268_3c, triDet, []⟩
      | .ordinaryGoodsArt268_3a | .postImportNonTaxableLegalArt273_4 =>
          if f.buyerStatus == .privateConsumer then
            .value ⟨some false, .outsideScopePrivateConsumerNotNewVehicle, triDet, []⟩
          else if f.category == .ordinaryGoodsArt268_3a &&
                  (f.supplierTaxableActingAsSuch == some false ||
                   f.supplierSmallEnterpriseInDispatchMs == some true) then
            .value ⟨some false, .outsideScopeSupplierNotTaxableOrSmallEnterprise, triDet, []⟩
          else
            let supplierMissing : Bool :=
              f.category == .ordinaryGoodsArt268_3a &&
              (f.supplierTaxableActingAsSuch.isNone || f.supplierSmallEnterpriseInDispatchMs.isNone)
            let buyerEligible4 : Bool :=
              f.buyerStatus.isEligibleForArt268_4 && !f.buyerRegisteredOrObligatedArt316
            if !buyerEligible4 then
              if coreMissing || supplierMissing then
                .value ⟨none, .missingIcaEvidence, triDet, art268IcaScopeMissingFacts f triDet⟩
              else
                let st :=
                  if f.category == .ordinaryGoodsArt268_3a then .taxableOrdinaryIcaArt268_3a
                  else .taxablePostImportIcaArt273_4
                .value ⟨some true, st, triDet, []⟩
            else
              let priorEx : Option Bool :=
                f.priorYearCountedIcaBani.map (fun p => decide (art268IcaCeilingBani < p))
              let currEx : Option Bool :=
                f.currentYearCountedIcaInclThisBani.map (fun c => decide (art268IcaCeilingBani < c))
              if f.optedOrLockedInGeneralRegimeArt268_6 == some true ||
                 priorEx == some true || currEx == some true then
                if coreMissing || supplierMissing then
                  .value ⟨none, .missingIcaEvidence, triDet, art268IcaScopeMissingFacts f triDet⟩
                else
                  let st :=
                    if f.category == .ordinaryGoodsArt268_3a then .taxableOrdinaryIcaArt268_3a
                    else .taxablePostImportIcaArt273_4
                  .value ⟨some true, st, triDet, []⟩
              else match f.optedOrLockedInGeneralRegimeArt268_6, priorEx, currEx with
                | some false, some false, some false =>
                    .value ⟨some false, .excludedBelowThresholdArt268_4, triDet, []⟩
                | _, _, _ =>
                    .value ⟨none, .missingIcaEvidence, triDet, art268IcaScopeMissingFacts f triDet⟩
      | _ =>
          .value ⟨some false, .excludedGovernedByArt275SupplyRule, .doesNotApply, []⟩

/-!
## 5. Taxable-Operation Treatment Classifier (`Art. 268(9)(a)-(f)` & `Art. 310^2` Effective Date)
-/

inductive OperationKind268_9 where
  | domesticSupplyOrService
  | importOfGoods
  | ica
deriving DecidableEq, Repr

inductive SmallEnterpriseRegime268_9e where
  | none
  | domesticSmallEnterpriseArt310
  | crossBorderEuSmallEnterpriseArt310_2
deriving DecidableEq, Repr

inductive OperationTreatment268_9 where
  | outsideVatScope
  | taxableArt268_9a
  | exemptWithDeductionArt268_9b
  | exemptNoDeductionArt268_9c
  | exemptImportOrIcaArt268_9d
  | exemptSmallEnterpriseArt268_9e
  | specialFarmerSchemeArt268_9f
  | conflictingTreatmentFacts
deriving DecidableEq, Repr

structure OperationTreatment268Facts where
  operationDay : Day
  inScopeInRomania : Bool
  operationKind : OperationKind268_9
  /-- `Art. 268(9)(b)`: exempt with deduction right under `Art. 292^1`, `Art. 294`, `Art. 295` (including
      `Art. 295(1)(e)` designated VAT warehouse imports), or `Art. 296`. -/
  exemptWithDeductionArt292_1Or294To296 : Bool := false
  exemptNoDeductionArt292 : Bool := false
  exemptImportOrIcaArt293 : Bool := false
  smallEnterpriseRegime : SmallEnterpriseRegime268_9e := .none
  specialFarmerSchemeArt315_1 : Bool := false
deriving DecidableEq, Repr

structure OperationTreatment268Result where
  treatment : OperationTreatment268_9
  vatDue : Option Bool
  inputDeductionRight : Option Bool
deriving DecidableEq, Repr

/-- Classifies in-scope Romanian VAT operations into all six distinct `Art. 268(9)(a)-(f)` regimes:
    - Strictly separates `Art. 292` exempt-without-deduction (`(9)(c)`) from `Art. 310` / `Art. 310^2`
      small-enterprise exemptions (`(9)(e)`);
    - Permits documented `Art. 295` exempt imports (e.g., `Art. 295(1)(e)` VAT warehouse) under `(9)(b)`
      with `vatDue = some false` and `inputDeductionRight = none`, while keeping `Art. 293` `(9)(d)` distinct;
    - Enforces `2025-09-01` effective date (`OG 22/2025`) for `Art. 310^2` (`(9)(e)`);
    - Enforces `(9)(e)` precedence over `(a)-(c)` domestic supplies, while rejecting mutually exclusive combinations. -/
def evalArt268OperationTreatment (f : OperationTreatment268Facts) : Verdict OperationTreatment268Result :=
  if f.operationDay < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    let hasConflict : Bool :=
      (f.exemptImportOrIcaArt293 && f.operationKind == .domesticSupplyOrService) ||
      (f.exemptImportOrIcaArt293 && f.exemptWithDeductionArt292_1Or294To296) ||
      (f.exemptNoDeductionArt292 && f.operationKind != .domesticSupplyOrService) ||
      (f.exemptWithDeductionArt292_1Or294To296 && f.exemptNoDeductionArt292) ||
      (f.smallEnterpriseRegime != .none && f.operationKind != .domesticSupplyOrService) ||
      (f.specialFarmerSchemeArt315_1 &&
        (f.operationKind != .domesticSupplyOrService || f.smallEnterpriseRegime != .none ||
         f.exemptNoDeductionArt292))
    if hasConflict then
      .value ⟨.conflictingTreatmentFacts, none, none⟩
    else if !f.inScopeInRomania then
      .value ⟨.outsideVatScope, some false, none⟩
    else if f.exemptImportOrIcaArt293 then
      .value ⟨.exemptImportOrIcaArt268_9d, some false, none⟩
    else if f.specialFarmerSchemeArt315_1 then
      .value ⟨.specialFarmerSchemeArt268_9f, some false, some false⟩
    else if f.smallEnterpriseRegime != .none then
      if f.smallEnterpriseRegime == .crossBorderEuSmallEnterpriseArt310_2 &&
         f.operationDay < art310s2EffectiveDay268 then
        .blocked (.missing [.historicalText 31002 1])
      else
        .value ⟨.exemptSmallEnterpriseArt268_9e, some false, some false⟩
    else if f.exemptWithDeductionArt292_1Or294To296 then
      let ded := if f.operationKind == .domesticSupplyOrService then some true else none
      .value ⟨.exemptWithDeductionArt268_9b, some false, ded⟩
    else if f.exemptNoDeductionArt292 then
      .value ⟨.exemptNoDeductionArt268_9c, some false, some false⟩
    else
      let ded := if f.operationKind == .domesticSupplyOrService then some true else none
      .value ⟨.taxableArt268_9a, some true, ded⟩

/-!
## 6. Kernel-Verified Universal Theorems & Statutory Boundary Proofs
-/

/-- **Universal `Art. 268(1)` & `HG 1/2016 pct. 3(1)` Cumulative-Gate Theorem**:
    For any covered date, failing ANY one of the four statutory conditions (`a`, `b`, `c`, or `d`)
    deterministically places the operation outside Romanian VAT scope (`inScope = some false`),
    even when the remaining conditions are omitted (`none`). -/
theorem art268_1_any_failed_condition_excludes_scope (f : DomesticScope268Facts)
    (hDate : ¬ f.supplyDay < vatRateMinValidDay)
    (hFail : f.supplyOrDeemedWithConsideration = some false ∨
             f.placeInRomaniaArt275Or278 = some false ∨
             f.byTaxablePersonActingAsSuch = some false ∨
             f.fromEconomicActivity = some false) :
    ∃ r, evalArt268DomesticScope f = .value r ∧ r.inScope = some false := by
  unfold evalArt268DomesticScope
  simp only [hDate, ↓reduceIte]
  by_cases hRd : (f.isRdInnovationProject && f.rdResultsTransferredToOtherPerson == some false) = true
  · simp only [hRd]; exact ⟨_, rfl, rfl⟩
  · simp only [hRd]
    rcases hFail with hA | hB | hC | hD
    · simp only [hA, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
    · by_cases hA : (f.supplyOrDeemedWithConsideration == some false) = true
      · simp only [hA, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
      · simp only [hA, hB, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
    · by_cases hA : (f.supplyOrDeemedWithConsideration == some false) = true
      · simp only [hA, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
      · by_cases hB : (f.placeInRomaniaArt275Or278 == some false) = true
        · simp only [hA, hB, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
        · simp only [hA, hB, hC, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
    · by_cases hA : (f.supplyOrDeemedWithConsideration == some false) = true
      · simp only [hA, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
      · by_cases hB : (f.placeInRomaniaArt275Or278 == some false) = true
        · simp only [hA, hB, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
        · by_cases hC : (f.byTaxablePersonActingAsSuch == some false) = true
          · simp only [hA, hB, hC, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
          · simp only [hA, hB, hC, hD, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl⟩

/-- **Universal Resolution Theorem for the `Art. 268(4)(b)` Open Question**:
    For ANY non-conflicting, fully classified threshold-turnover input, if EITHER the prior calendar year OR
    the current calendar year strictly exceeds `34,000 lei` (`3,400,000 bani`), then
    `exceptionThresholdMetBothYears = some false` (the `Art. 268(4)` exception does NOT apply). -/
theorem art268_4b_open_question_either_year_exceeds_breaks_exception (f : IcaThresholdFacts268)
    (hNoConflict : f.buyerIsNonTaxableLegalPerson = true ∨
      (f.priorYearLines.any (fun l => l.kind == .postImportOtherMsByNonTaxableLegal) = false ∧
       f.currentYearLinesInclThisTxn.any (fun l => l.kind == .postImportOtherMsByNonTaxableLegal) = false))
    (hClassified :
      f.priorYearLines.any (fun l => l.kind == .unclassifiedIcaLineRequiresClassification) = false ∧
      f.currentYearLinesInclThisTxn.any (fun l => l.kind == .unclassifiedIcaLineRequiresClassification) = false)
    (hExceed : art268IcaCeilingBani < sumCountedIcaLines f.priorYearLines ∨
               art268IcaCeilingBani < sumCountedIcaLines f.currentYearLinesInclThisTxn) :
    (evalArt268IcaThresholdTurnover f).exceptionThresholdMetBothYears = some false := by
  unfold evalArt268IcaThresholdTurnover
  have hCond : (!f.buyerIsNonTaxableLegalPerson &&
      (f.priorYearLines.any (fun l => l.kind == .postImportOtherMsByNonTaxableLegal) ||
       f.currentYearLinesInclThisTxn.any (fun l => l.kind == .postImportOtherMsByNonTaxableLegal))) = false := by
    rcases hNoConflict with hLeg | ⟨hP, hC⟩
    · simp [hLeg]
    · simp [hP, hC]
  have hUnc : (f.priorYearLines.any (fun l => l.kind == .unclassifiedIcaLineRequiresClassification) ||
      f.currentYearLinesInclThisTxn.any (fun l => l.kind == .unclassifiedIcaLineRequiresClassification)) = false := by
    simp [hClassified.1, hClassified.2]
  simp only [hCond, hUnc, Bool.false_eq_true, ↓reduceIte]
  rcases hExceed with hP | hC
  · simp [hP]
  · simp [hC]

/-- **Universal `Art. 268(3)(b)` & `HG 1/2016 pct. 3(3)` New Means of Transport Precedence Theorem**:
    An intra-Community acquisition of a new means of transport in Romania for consideration (with no `Art. 268(8)`
    exclusion and no conflict) is ALWAYS in Romanian VAT scope (`inScope = some true`) for EVERY buyer status
    (including `privateConsumer`), regardless of `priorYearCountedIcaBani`, `currentYearCountedIcaInclThisBani`,
    or `optedOrLockedInGeneralRegimeArt268_6`. -/
theorem art268_3b_new_vehicle_always_in_scope_for_any_buyer (f : IcaScope268Facts)
    (hDate : ¬ f.acquisitionDay < vatRateMinValidDay)
    (hCat : f.category = .newMeansOfTransportArt268_3b)
    (hCons : f.forConsiderationOrDeemedArt273 = some true)
    (hPlace : f.placeInRomaniaArt276 = some true)
    (hNo316Priv : !(f.buyerStatus == .privateConsumer && f.buyerRegisteredOrObligatedArt316) = true)
    (hNoEx294 : f.exemptDomesticEquivalentArt294_1hToN = some false)
    (hNoTri : f.triangulation = none)
    (hNoMargin : f.art312MarginGoodsAndSeller = .none)
    (hNoMarginFlag : f.taxedUnderMarginSchemeInDispatchMs ≠ some true)
    (hNoCustoms : f.followsSupplyInCustomsSuspensionOrInternalTransit = false)
    (hNoCustomsFlag : f.regimeOrInternalTransitEndsInRomania ≠ some true) :
    evalArt268IcaScope f = .value ⟨some true, .taxableNewMeansOfTransportArt268_3b, .doesNotApply, []⟩ := by
  unfold evalArt268IcaScope
  have hMF : (f.taxedUnderMarginSchemeInDispatchMs == some true) = false := by
    cases h : f.taxedUnderMarginSchemeInDispatchMs with
    | none => rfl
    | some b => cases b with | false => rfl | true => exact absurd h hNoMarginFlag
  have hCF : (f.regimeOrInternalTransitEndsInRomania == some true) = false := by
    cases h : f.regimeOrInternalTransitEndsInRomania with
    | none => rfl
    | some b => cases b with | false => rfl | true => exact absurd h hNoCustomsFlag
  have hPriv : (f.buyerStatus == .privateConsumer && f.buyerRegisteredOrObligatedArt316) = false := by
    cases h : (f.buyerStatus == .privateConsumer && f.buyerRegisteredOrObligatedArt316) <;> simp_all
  simp [hDate, hCat, hCons, hPlace, hPriv, hNoEx294, hNoTri, hNoMargin, hMF, hNoCustoms, hCF]

/-- **Cross-Article Consistency Theorem (`Art. 268(8)(b)` ↔ `Art. 307(4)`)**:
    Whenever `Art307.qualifiesArt307_4RecipientLiable tri = .applies` on a covered paid in-Romania
    ordinary ICA with a **taxable acquiring reseller** (`normalTaxablePerson` or `exemptOnlyNoDeductionTaxablePerson`,
    `Art. 268(8)(b)` pct. 1) whose outer facts reconcile with `tri`, `evalArt268IcaScope` excludes the triangular ICA
    under `Art. 268(8)(b)`. -/
theorem art268_8b_consistent_with_art307_4 (f : IcaScope268Facts) (tri : TriangulationFacts307)
    (hDate : ¬ f.acquisitionDay < vatRateMinValidDay)
    (hCat : f.category = .ordinaryGoodsArt268_3a)
    (hCons : f.forConsiderationOrDeemedArt273 = some true)
    (hPlace : f.placeInRomaniaArt276 = some true)
    (hTaxableBuyer : f.buyerStatus = .normalTaxablePerson ∨
                     f.buyerStatus = .exemptOnlyNoDeductionTaxablePerson)
    (hTriConsistent : tri.resellerIsTaxablePerson = true ∧ tri.icaPlaceInRomaniaArt276_1 = true)
    (hNoEx294 : f.exemptDomesticEquivalentArt294_1hToN = some false)
    (hNoMargin : f.art312MarginGoodsAndSeller = .none)
    (hNoMarginFlag : f.taxedUnderMarginSchemeInDispatchMs ≠ some true)
    (hNoCustoms : f.followsSupplyInCustomsSuspensionOrInternalTransit = false)
    (hNoCustomsFlag : f.regimeOrInternalTransitEndsInRomania ≠ some true)
    (hTri : f.triangulation = some tri)
    (hApplies : qualifiesArt307_4RecipientLiable tri = .applies) :
    evalArt268IcaScope f = .value ⟨some false, .excludedArt268_8bTriangulation, .applies, []⟩ := by
  have hCo := art307_4_independent_predicates_coextensive tri
  have hIca : (evalArt307Triangulation tri).icaNonTaxableArt268_8b = .applies := by
    unfold evalArt307Triangulation
    simpa [hCo] using hApplies
  unfold evalArt268IcaScope
  have hMF : (f.taxedUnderMarginSchemeInDispatchMs == some true) = false := by
    cases h : f.taxedUnderMarginSchemeInDispatchMs with
    | none => rfl
    | some b => cases b with | false => rfl | true => exact absurd h hNoMarginFlag
  have hCF : (f.regimeOrInternalTransitEndsInRomania == some true) = false := by
    cases h : f.regimeOrInternalTransitEndsInRomania with
    | none => rfl
    | some b => cases b with | false => rfl | true => exact absurd h hNoCustomsFlag
  have hTax : f.buyerStatus.isTaxablePerson = true := by
    rcases hTaxableBuyer with h1 | h2
    · simp [h1, IcaBuyerStatus268.isTaxablePerson]
    · simp [h2, IcaBuyerStatus268.isTaxablePerson]
  have hNotPriv : (f.buyerStatus == .privateConsumer) = false := by
    rcases hTaxableBuyer with h1 | h2
    · simp [h1]
    · simp [h2]
  simp [hDate, hCat, hCons, hPlace, hTax, hNotPriv, hTriConsistent.1, hTriConsistent.2,
        hNoEx294, hNoMargin, hMF, hNoCustoms, hCF, hTri, hIca]

/-- **Statutory Boundary & Cross-Provision Verification (`Art. 268(1)-(10)`)**:
    Kernel-verifies every advertised boundary:
    1. `Art. 268(10)` R&D without transfer: outside scope, qualified potential eligibility subject to `Arts. 297-300`;
    2. `Art. 268(4)-(5)` exact `34,000 lei` boundary, single-year breach, all six `HG pct. 3(7)(a)-(f)` exclusions,
       `Art. 273(4)` post-import buyer-kind check, and withholding totals on unclassified lines;
    3. `Art. 268(6)` & `Art. 317`: 2026 option lock (`2029`), 2026 mandatory breach lock (`2028`), fixed-year `2029`
       tacit re-exercise (`2032` in BOTH `2029` and `2030`, including overlapping 2029 excess), `Art. 317(9)`
       eligibility vs actual cancellation, `HG pct. 90(3)` / `Art. 317(8)-(9)` services-only cancellation (`2026`),
       and rejection of non-taxable legal person services ID / pre-registration tacit use;
    4. `Art. 268(8)(b)` outer-buyer conflict rejection, `Art. 276(2)` foreign-arrival safety-net reconciliation,
       omitted consideration withholding on triangulation, `(8)(c)` dealer & public-auction margin exclusions,
       `(8)(d)` customs suspension ending in RO, and `Art. 273(4)` post-import buyer conflict;
    5. `Art. 268(9)`: `Art. 292` `(9)(c)` vs `Art. 310^2` `(9)(e)`, pre-`2025-09-01` `Art. 310^2` block, and
       documented `Art. 295` VAT-warehouse import permitted under `(9)(b)`. -/
theorem art268_statutory_boundaries_verified :
    let d2026 := ymd 2026 6 15
    -- 1. Art. 268(10) R&D without transfer -> outside scope, qualified potential eligibility subject to Arts. 297-300
    (evalArt268DomesticScope {
        supplyDay := d2026, isRdInnovationProject := true,
        rdResultsTransferredToOtherPerson := some false,
        supplyOrDeemedWithConsideration := some true,
        placeInRomaniaArt275Or278 := some true,
        byTaxablePersonActingAsSuch := some true,
        fromEconomicActivity := some true
      } = .value ⟨some false, .outsideScopeRdNoTransferArt268_10, some .potentiallyEligibleSubjectToArts297To300, []⟩) ∧
    -- 2. Art. 268(4)-(5): all 6 HG pct. 3(7)(a)-(f) exclusions, exact 34,000 lei boundary, single-year breach, unclassified withhold
    (evalArt268IcaThresholdTurnover {
        buyerIsNonTaxableLegalPerson := true,
        priorYearLines := [
          ⟨.ordinaryGoodsArt268_5, 3400000⟩,
          ⟨.excisableGoodsExcludedHg3_7a, 5000000⟩,
          ⟨.newMeansOfTransportExcludedHg3_7b, 9000000⟩,
          ⟨.installedOrAssembledArt275_1bExcludedHg3_7c, 4000000⟩
        ],
        currentYearLinesInclThisTxn := [
          ⟨.postImportOtherMsByNonTaxableLegal, 3400000⟩,
          ⟨.intraEuDistanceSaleArt275_2ExcludedHg3_7d, 4000000⟩,
          ⟨.marginSchemeArt312ExcludedHg3_7e, 4000000⟩,
          ⟨.networkEnergyArt275_1efExcludedHg3_7f, 4000000⟩
        ]
      } = ⟨.belowCeilingBothYears, some 3400000, some 3400000, some false, some false, some true⟩) ∧
    (evalArt268IcaThresholdTurnover {
        buyerIsNonTaxableLegalPerson := false,
        priorYearLines := [⟨.ordinaryGoodsArt268_5, 3400001⟩],
        currentYearLinesInclThisTxn := []
      } = ⟨.exceededPriorYearOnly, some 3400001, some 0, some true, some false, some false⟩) ∧
    (evalArt268IcaThresholdTurnover {
        buyerIsNonTaxableLegalPerson := false,
        priorYearLines := [⟨.unclassifiedIcaLineRequiresClassification, 3399900⟩],
        currentYearLinesInclThisTxn := [⟨.ordinaryGoodsArt268_5, 101⟩]
      } = ⟨.missingLineClassificationHg3_6_7, none, none, none, none, none⟩) ∧
    -- 3. Art. 268(6) & Art. 317: voluntary lock (2029), mandatory lock (2028), fixed-year tacit re-exercise (2032 in 2029 & 2030), Art. 317(9), HG 90(3)
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .nonTaxableLegalPerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 0, currentYearCountedIcaBani := 0,
        currentCalendarYear := 2028, registrationBasis := .voluntaryOptionArt268_6And317_2,
        registrationYear := some 2026
      } = .value ⟨.lockedInVoluntaryOptionArt268_6, some false, some true, some false, some false, some 2029, []⟩) ∧
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .exemptOnlyNoDeductionTaxablePerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 0, currentYearCountedIcaBani := 3500000,
        currentCalendarYear := 2026, registrationBasis := .mandatoryThresholdBreachArt317_1a,
        registrationYear := some 2026
      } = .value ⟨.lockedInThresholdBreachHg3_8_9, some false, some true, some false, some false, some 2028, []⟩) ∧
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .exemptOnlyNoDeductionTaxablePerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 0, currentYearCountedIcaBani := 3500000,
        currentCalendarYear := 2029, registrationBasis := .voluntaryOptionArt268_6And317_2,
        registrationYear := some 2026, madeIcaUsingArt317CodeAfterLockIn := some true,
        tacitReExerciseYear := some 2029, cancellationRequestedAndEffectiveArt317_9 := some false
      } = .value ⟨.tacitOptionOrReExerciseArt317_7, some false, some true, some false, some false, some 2032, []⟩) ∧
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .exemptOnlyNoDeductionTaxablePerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 3500000, currentYearCountedIcaBani := 0,
        currentCalendarYear := 2030, registrationBasis := .voluntaryOptionArt268_6And317_2,
        registrationYear := some 2026, madeIcaUsingArt317CodeAfterLockIn := some true,
        tacitReExerciseYear := some 2029, cancellationRequestedAndEffectiveArt317_9 := some false
      } = .value ⟨.tacitOptionOrReExerciseArt317_7, some false, some true, some false, some false, some 2032, []⟩) ∧
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .nonTaxableLegalPerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 0, currentYearCountedIcaBani := 0,
        currentCalendarYear := 2029, registrationBasis := .voluntaryOptionArt268_6And317_2,
        registrationYear := some 2026, madeIcaUsingArt317CodeAfterLockIn := some false,
        cancellationRequestedAndEffectiveArt317_9 := some false
      } = .value ⟨.eligibleToCancelArt317_5_6, some false, some true, some false, some true, some 2029, []⟩) ∧
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .nonTaxableLegalPerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 0, currentYearCountedIcaBani := 0,
        currentCalendarYear := 2029, registrationBasis := .voluntaryOptionArt268_6And317_2,
        registrationYear := some 2026, madeIcaUsingArt317CodeAfterLockIn := some false,
        cancellationRequestedAndEffectiveArt317_9 := some true
      } = .value ⟨.cancelledArt317GeneralRegimeEnded, some false, some false, some false, some false, some 2029, []⟩) ∧
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .exemptOnlyNoDeductionTaxablePerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 0, currentYearCountedIcaBani := 500000,
        currentCalendarYear := 2026, registrationBasis := .registeredArt317ForServicesOrFarmerOnly,
        registrationYear := some 2025, communicatedServicesArt317CodeForGoodsIca := some false,
        cancellationRequestedAndEffectiveArt317_9 := some false
      } = .value ⟨.eligibleToOptArt268_6, some true, some false, some false, some true, some 2026, []⟩) ∧
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .nonTaxableLegalPerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 0, currentYearCountedIcaBani := 0,
        currentCalendarYear := 2026, registrationBasis := .registeredArt317ForServicesOrFarmerOnly,
        registrationYear := some 2025, communicatedServicesArt317CodeForGoodsIca := some false
      } = .value ⟨.conflictingOptionFacts, none, none, none, none, none, []⟩) ∧
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .exemptOnlyNoDeductionTaxablePerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 0, currentYearCountedIcaBani := 0,
        currentCalendarYear := 2026, registrationBasis := .registeredArt317ForServicesOrFarmerOnly,
        registrationYear := some 2026, communicatedServicesArt317CodeForGoodsIca := some true,
        tacitReExerciseYear := some 2025
      } = .value ⟨.conflictingOptionFacts, none, none, none, none, none, []⟩) ∧
    -- Compulsory post-breach code use (Art. 317(5),(7) & HG pct. 3(9)-(12)): NOT a tacit renewal!
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .exemptOnlyNoDeductionTaxablePerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 3400001, currentYearCountedIcaBani := 500000,
        currentCalendarYear := 2029, registrationBasis := .voluntaryOptionArt268_6And317_2,
        registrationYear := some 2026, madeIcaUsingArt317CodeAfterLockIn := some true,
        tacitReExerciseYear := some 2029
      } = .value ⟨.lockedInThresholdBreachHg3_8_9, some false, some true, some false, some false, some 2030, []⟩) ∧
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .exemptOnlyNoDeductionTaxablePerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 3400001, currentYearCountedIcaBani := 500000,
        currentCalendarYear := 2028, registrationBasis := .mandatoryThresholdBreachArt317_1a,
        registrationYear := some 2026, madeIcaUsingArt317CodeAfterLockIn := some true,
        tacitReExerciseYear := some 2028
      } = .value ⟨.lockedInThresholdBreachHg3_8_9, some false, some true, some false, some false, some 2029, []⟩) ∧
    (evalArt268IcaOptionAndLockIn {
        buyerStatus := .exemptOnlyNoDeductionTaxablePerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 0, currentYearCountedIcaBani := 3400100,
        currentCalendarYear := 2026, registrationBasis := .registeredArt317ForServicesOrFarmerOnly
      } = .value ⟨.thresholdExceededExistingArt317CoversIca, some false, some true, some false, some false, none, []⟩) ∧
    -- 4. Art. 268(8)(b) outer-buyer conflict, Art. 276(2) safety-net restricted to (3)(a), (8)(a) reconciled with omitted consideration, (8)(c)-(d), Art. 273(4)
    (evalArt268IcaScope {
        acquisitionDay := d2026, forConsiderationOrDeemedArt273 := some true,
        placeInRomaniaArt276 := some true, category := .ordinaryGoodsArt268_3a,
        buyerStatus := .normalTaxablePerson, buyerRegisteredOrObligatedArt316 := true,
        supplierTaxableActingAsSuch := some true, supplierSmallEnterpriseInDispatchMs := some false,
        exemptDomesticEquivalentArt294_1hToN := some false,
        triangulation := some {
          resellerIsTaxablePerson := true, resellerNotEstablishedInRo := false,
          resellerRegisteredOtherEuMs := false, icaPlaceInRomaniaArt276_1 := false,
          acquiredForOnwardSupplyInRo := false, dispatchedFromDifferentEuMs := true,
          directTransportToFinalRecipient := true, transportArranger := some .reseller,
          recipientType := .taxablePerson, recipientRegisteredArt316Or317 := false,
          recipientDesignatedLiable := some false, invoiceContainsReverseChargeMention := some false
        }
      } = .value ⟨some true, .taxableOrdinaryIcaArt268_3a, .doesNotApply, []⟩) ∧
    (evalArt268IcaScope {
        acquisitionDay := d2026, forConsiderationOrDeemedArt273 := some true,
        placeInRomaniaArt276 := some true, category := .newMeansOfTransportArt268_3b,
        buyerStatus := .normalTaxablePerson, buyerRegisteredOrObligatedArt316 := true,
        exemptDomesticEquivalentArt294_1hToN := some false,
        triangulation := some {
          resellerIsTaxablePerson := true, resellerNotEstablishedInRo := false,
          resellerRegisteredOtherEuMs := false, icaPlaceInRomaniaArt276_1 := false,
          acquiredForOnwardSupplyInRo := false, dispatchedFromDifferentEuMs := true,
          directTransportToFinalRecipient := true, transportArranger := some .reseller,
          recipientType := .taxablePerson, recipientRegisteredArt316Or317 := false,
          recipientDesignatedLiable := some false, invoiceContainsReverseChargeMention := some false
        }
      } = .value ⟨none, .conflictingIcaFacts, .doesNotApply, []⟩) ∧
    (evalArt268IcaScope {
        acquisitionDay := d2026, forConsiderationOrDeemedArt273 := some true,
        placeInRomaniaArt276 := some true, category := .excisableGoodsArt268_3c,
        buyerStatus := .normalTaxablePerson, buyerRegisteredOrObligatedArt316 := true,
        exemptDomesticEquivalentArt294_1hToN := some false,
        triangulation := some {
          resellerIsTaxablePerson := true, resellerNotEstablishedInRo := false,
          resellerRegisteredOtherEuMs := false, icaPlaceInRomaniaArt276_1 := false,
          acquiredForOnwardSupplyInRo := false, dispatchedFromDifferentEuMs := true,
          directTransportToFinalRecipient := true, transportArranger := some .reseller,
          recipientType := .taxablePerson, recipientRegisteredArt316Or317 := false,
          recipientDesignatedLiable := some false, invoiceContainsReverseChargeMention := some false
        }
      } = .value ⟨none, .conflictingIcaFacts, .doesNotApply, []⟩) ∧
    (evalArt268IcaScope {
        acquisitionDay := d2026, forConsiderationOrDeemedArt273 := none,
        placeInRomaniaArt276 := some true, category := .ordinaryGoodsArt268_3a,
        buyerStatus := .normalTaxablePerson, buyerRegisteredOrObligatedArt316 := false,
        exemptDomesticEquivalentArt294_1hToN := some true,
        triangulation := some {
          resellerIsTaxablePerson := true, resellerNotEstablishedInRo := true,
          resellerRegisteredOtherEuMs := true, icaPlaceInRomaniaArt276_1 := true,
          acquiredForOnwardSupplyInRo := true, dispatchedFromDifferentEuMs := true,
          directTransportToFinalRecipient := true, transportArranger := some .reseller,
          recipientType := .taxablePerson, recipientRegisteredArt316Or317 := true,
          recipientDesignatedLiable := some true, invoiceContainsReverseChargeMention := some true
        }
      } = .value ⟨some false, .excludedArt268_8aExempt294hToN, .undeterminedMissingEvidence, []⟩) ∧
    (evalArt268IcaScope {
        acquisitionDay := d2026, forConsiderationOrDeemedArt273 := none,
        placeInRomaniaArt276 := some true, category := .ordinaryGoodsArt268_3a,
        buyerStatus := .normalTaxablePerson, buyerRegisteredOrObligatedArt316 := false,
        exemptDomesticEquivalentArt294_1hToN := some false,
        triangulation := some {
          resellerIsTaxablePerson := true, resellerNotEstablishedInRo := true,
          resellerRegisteredOtherEuMs := true, icaPlaceInRomaniaArt276_1 := true,
          acquiredForOnwardSupplyInRo := true, dispatchedFromDifferentEuMs := true,
          directTransportToFinalRecipient := true, transportArranger := some .reseller,
          recipientType := .taxablePerson, recipientRegisteredArt316Or317 := true,
          recipientDesignatedLiable := some true, invoiceContainsReverseChargeMention := some true
        }
      } = .value ⟨none, .missingIcaEvidence, .undeterminedMissingEvidence,
        [.inputFact "f_for_consideration_or_deemed_art273" [],
         .inputFact "f_supplier_taxable_acting_as_such" [],
         .inputFact "f_supplier_small_enterprise_in_dispatch_ms" []]⟩) ∧
    (evalArt268IcaScope {
        acquisitionDay := d2026, forConsiderationOrDeemedArt273 := some true,
        placeInRomaniaArt276 := some true, category := .ordinaryGoodsArt268_3a,
        buyerStatus := .nonTaxableLegalPerson, buyerRegisteredOrObligatedArt316 := false,
        exemptDomesticEquivalentArt294_1hToN := some false,
        triangulation := some {
          resellerIsTaxablePerson := true, resellerNotEstablishedInRo := true,
          resellerRegisteredOtherEuMs := true, icaPlaceInRomaniaArt276_1 := true,
          acquiredForOnwardSupplyInRo := true, dispatchedFromDifferentEuMs := true,
          directTransportToFinalRecipient := true, transportArranger := some .reseller,
          recipientType := .taxablePerson, recipientRegisteredArt316Or317 := true,
          recipientDesignatedLiable := some true, invoiceContainsReverseChargeMention := some true
        }
      } = .value ⟨none, .conflictingIcaFacts, .doesNotApply, []⟩) ∧
    (evalArt268IcaScope {
        acquisitionDay := d2026, forConsiderationOrDeemedArt273 := some true,
        placeInRomaniaArt276 := some true, category := .ordinaryGoodsArt268_3a,
        buyerStatus := .normalTaxablePerson, buyerRegisteredOrObligatedArt316 := true,
        exemptDomesticEquivalentArt294_1hToN := some false,
        art312MarginGoodsAndSeller := .taxableResellerDealerArt313_326,
        taxedUnderMarginSchemeInDispatchMs := some true
      } = .value ⟨some false, .excludedArt268_8cMarginScheme, .doesNotApply, []⟩) ∧
    (evalArt268IcaScope {
        acquisitionDay := d2026, forConsiderationOrDeemedArt273 := some true,
        placeInRomaniaArt276 := some true, category := .ordinaryGoodsArt268_3a,
        buyerStatus := .normalTaxablePerson, buyerRegisteredOrObligatedArt316 := true,
        exemptDomesticEquivalentArt294_1hToN := some false,
        art312MarginGoodsAndSeller := .publicAuctionOrganizerArt333,
        taxedUnderMarginSchemeInDispatchMs := some true
      } = .value ⟨some false, .excludedArt268_8cMarginScheme, .doesNotApply, []⟩) ∧
    (evalArt268IcaScope {
        acquisitionDay := d2026, forConsiderationOrDeemedArt273 := some true,
        placeInRomaniaArt276 := some true, category := .ordinaryGoodsArt268_3a,
        buyerStatus := .normalTaxablePerson, buyerRegisteredOrObligatedArt316 := true,
        exemptDomesticEquivalentArt294_1hToN := some false,
        followsSupplyInCustomsSuspensionOrInternalTransit := true,
        regimeOrInternalTransitEndsInRomania := some true
      } = .value ⟨some false, .excludedArt268_8dCustomsSuspensionEndsRo, .doesNotApply, []⟩) ∧
    (evalArt268IcaScope {
        acquisitionDay := d2026, forConsiderationOrDeemedArt273 := some true,
        placeInRomaniaArt276 := some true, category := .postImportNonTaxableLegalArt273_4,
        buyerStatus := .normalTaxablePerson, buyerRegisteredOrObligatedArt316 := true
      } = .value ⟨none, .conflictingIcaFacts, .doesNotApply, []⟩) ∧
    -- 5. Art. 268(9): Art. 292 vs Art. 310^2, pre-2025-09-01 block, and valid Art. 295 import under (9)(b)
    (evalArt268OperationTreatment {
        operationDay := d2026, inScopeInRomania := true,
        operationKind := .domesticSupplyOrService, exemptNoDeductionArt292 := true
      } = .value ⟨.exemptNoDeductionArt268_9c, some false, some false⟩) ∧
    (evalArt268OperationTreatment {
        operationDay := d2026, inScopeInRomania := true,
        operationKind := .domesticSupplyOrService, exemptNoDeductionArt292 := true,
        smallEnterpriseRegime := .crossBorderEuSmallEnterpriseArt310_2
      } = .value ⟨.exemptSmallEnterpriseArt268_9e, some false, some false⟩) ∧
    (evalArt268OperationTreatment {
        operationDay := ymd 2025 8 31, inScopeInRomania := true,
        operationKind := .domesticSupplyOrService,
        smallEnterpriseRegime := .crossBorderEuSmallEnterpriseArt310_2
      } = .blocked (.missing [.historicalText 31002 1])) ∧
    (evalArt268OperationTreatment {
        operationDay := d2026, inScopeInRomania := true,
        operationKind := .importOfGoods, exemptWithDeductionArt292_1Or294To296 := true
      } = .value ⟨.exemptWithDeductionArt268_9b, some false, none⟩) := by
  decide +kernel

example :
    let d2026 := ymd 2026 6 15
    (match evalArt268DomesticScope {
        supplyDay := d2026, isRdInnovationProject := true,
        rdResultsTransferredToOtherPerson := none,
        supplyOrDeemedWithConsideration := some true,
        placeInRomaniaArt275Or278 := some true,
        byTaxablePersonActingAsSuch := some true,
        fromEconomicActivity := some true
      } with
     | .value r => r.missingFacts == [.inputFact "f_rd_results_transferred_to_other_person" []]
     | _ => false) = true ∧
    (match evalArt268IcaOptionAndLockIn {
        buyerStatus := .nonTaxableLegalPerson, registeredOrObligatedArt316 := false,
        priorYearCountedIcaBani := 0, currentYearCountedIcaBani := 0,
        currentCalendarYear := 2026, registrationBasis := .notRegisteredForIca
      } with
     | .value r => r.missingFacts == [.inputFact "f_established_in_romania_or_applies_art310_2" []]
     | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art268
