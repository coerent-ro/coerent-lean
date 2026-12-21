-- ABOUTME: Level 2 Gold formalization of Fiscal Code Art. 8(1)-(9) (Titlul I — Definitia sediului permanent), HG 1/2016 Titlul I pct. 3 & Titlul II pct. 37, and Legea 213/2026.
-- ABOUTME: Enforces HG 1/2016 permanence/regularity, nonresident ownership and itemized Art. 8(4)(a)-(g) exclusions, pre-base/duplicate/overlap construction-site validation with explicit 6-month open-question boundaries, actor-separated Law 213/2026 agent rules, control-only non-PE, registration duty, and Art. 8(9) fixed-base equivalence.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T01

namespace RoFiscal.Articles.CitResidual

open RoFiscal.Core

namespace CDate

/-- True iff `c` is a non-negative-year valid Gregorian calendar date. -/
def valid (c : Core.Date) : Bool :=
  decide (0 ≤ c.year) && c.isValid

/-- `(year, month)` shifted forward by `k` calendar months. -/
def shiftMonth (y : Int) (m k : Nat) : Int × Nat :=
  let idx : Int := y * 12 + ((m - 1 : Nat) : Int) + (k : Int)
  (idx / 12, (idx % 12).toNat + 1)

/-- Same day-of-month `k` months later, or `none` if that month lacks day `c.day`. -/
def addMonths (c : Core.Date) (k : Nat) : Option Core.Date :=
  let ym := shiftMonth c.year c.month k
  if c.day ≤ daysInMonth ym.1 ym.2 then some ⟨ym.1, ym.2, c.day⟩ else none

/-- Tight civil-law anniversary bracket `(lower, upper)` `k` months after a valid date `c`:
    when the target month has day `c.day`, `lower = upper = exact`; otherwise (e.g. `31 Aug + 6m`)
    `lower` is the last day of the target month (`28 Feb`) and `upper` is the 1st of the next
    month (`1 Mar`), bounding any month-end ambiguity strictly to the 1-day seam. -/
def addMonthsBounds (c : Core.Date) (k : Nat) : Core.Date × Core.Date :=
  let ym := shiftMonth c.year c.month k
  let dim := daysInMonth ym.1 ym.2
  if c.day ≤ dim then
    let exact : Core.Date := ⟨ym.1, ym.2, c.day⟩
    (exact, exact)
  else
    let nextYm := shiftMonth ym.1 ym.2 1
    (⟨ym.1, ym.2, dim⟩, ⟨nextYm.1, nextYm.2, 1⟩)

/-- Same month & day `k` years later, or `none` for 29 Feb into a non-leap year. -/
def addYearsExactOpt (c : Core.Date) (k : Nat) : Option Core.Date :=
  let ty : Int := c.year + (k : Int)
  if c.day ≤ daysInMonth ty c.month then some ⟨ty, c.month, c.day⟩ else none

/-- Tight civil-law anniversary bracket `(lower, upper)` `k` years after a valid date `c`:
    for `29 Feb` into a non-leap year, `lower = 28 Feb` and `upper = 1 Mar`. -/
def addYearsBounds (c : Core.Date) (k : Nat) : Core.Date × Core.Date :=
  let ty : Int := c.year + (k : Int)
  let dim := daysInMonth ty c.month
  if c.day ≤ dim then
    let exact : Core.Date := ⟨ty, c.month, c.day⟩
    (exact, exact)
  else
    let nextYm := shiftMonth ty c.month 1
    (⟨ty, c.month, dim⟩, ⟨nextYm.1, nextYm.2, 1⟩)

/-- Day `dd` of the month `k` months after `(y, m)`. -/
def dayOfMonthAfter (y : Int) (m k dd : Nat) : Core.Date :=
  let ym := shiftMonth y m k
  ⟨ym.1, ym.2, dd⟩

end CDate

/-- Inclusive civil-date span `[first, last]` for `Art. 8(3),(8)` construction/assembly sites. -/
structure DateSpan where
  first : Core.Date
  last : Core.Date
deriving DecidableEq, Repr

def DateSpan.ok (s : DateSpan) : Bool :=
  CDate.valid s.first && CDate.valid s.last && decide (s.first.serial ≤ s.last.serial)

def DateSpan.days (s : DateSpan) : Int :=
  s.last.serial - s.first.serial + 1

/-- Elapsed inclusive days of span `s` on or before `evalDate` (`0` if `s` starts after `evalDate`). -/
def DateSpan.elapsedDaysAsOf (s : DateSpan) (evalDate : Core.Date) : Int :=
  if evalDate.serial < s.first.serial then 0
  else (if s.last.serial ≤ evalDate.serial then s.last.serial else evalDate.serial) - s.first.serial + 1

/-- Clip inclusive span `s` to its elapsed prefix on or before `evalDate`, returning `none` if wholly future. -/
def DateSpan.clipAsOf (s : DateSpan) (evalDate : Core.Date) : Option (Day × Day) :=
  if evalDate.serial < s.first.serial then none
  else some (s.first.serial, if s.last.serial ≤ evalDate.serial then s.last.serial else evalDate.serial)

end RoFiscal.Articles.CitResidual

namespace RoFiscal.Articles.Art8

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.CitResidual (DateSpan)

/-!
## 1. Legislative Freshness Pinning (Fiscal Code Art. 8(1)-(9), 10 Dec 2026 Snapshot)
-/

/-- All 9 active Fiscal Code Art. 8 paragraphs pinned by SHA-256 against `T01`. -/
def art8_cites : List Cite := [
  { art := 800, para := 100, textSha := 0x483469b6b742ff9abf8a5e5bf0a930bca0913e064e3e43c8af03ab15a5e98201 }, -- Art. 8(1)
  { art := 800, para := 200, textSha := 0xede271c06fedb1cee635c209e9aceff55fd412bc4523d70e5914634642fbf0f9 }, -- Art. 8(2)
  { art := 800, para := 300, textSha := 0x5ea554361a86ab9804702e7f40da7c4993203f4def13f23c84ad52509513fa3f }, -- Art. 8(3)
  { art := 800, para := 400, textSha := 0xa0d6a8c92760dac7d45276a23156ee996b29bd8e19eb84af31f7f0d0a1306cca }, -- Art. 8(4)
  { art := 800, para := 500, textSha := 0x16efb80bbbab73563eee150665a6ff5a3387a35d70d89291685599c2d1d66a55 }, -- Art. 8(5)
  { art := 800, para := 600, textSha := 0xc1322fbc0ee7a578d443223b7485b018ba3529daa24b8b2823330ad959b9ac3a }, -- Art. 8(6)
  { art := 800, para := 700, textSha := 0x0e262d4065e88a75d3a54e8e909a4d631de68e3088d5acabf533d87bd5e8ad18 }, -- Art. 8(7)
  { art := 800, para := 800, textSha := 0xa641c8d2dc3f528beb9a4c627155115c326c0d2e237ebd7bddb5404850f2ca35 }, -- Art. 8(8)
  { art := 800, para := 900, textSha := 0xacd50c9b8ade21f444d5456458d7b48b706be830cba2618ea342acfb301d98f3 }  -- Art. 8(9)
]

/-- Check that a pinned `Cite` exists, is active, and matches its SHA-256 digest in `T01.tree`. -/
def citeMatchesT01 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T01.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem art8_cites_fresh :
    art8_cites.all citeMatchesT01 = true ∧
    art8_cites.length = 9 := by
  decide +kernel

theorem art8_cites_mutation_detected :
    art8_cites.all (fun c =>
      !citeMatchesT01 { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Shared Art. 8 Types (Art. 8(9) Fixed Base & Art. 8(4)(d) 1-Month Fair-Sale Helper)
-/

/-- Nonresident taxpayer type for Art. 8(9) fixed-base equivalence. -/
inductive Art8TaxpayerKind where
  | legalEntity
  | individual
deriving DecidableEq, Repr

/-- Fiscal Code Art. 8(9) classification of a permanent establishment outcome:
    any permanent establishment of an individual is treated as a fixed base ("baza fixa"). -/
inductive Art8PermanentEstablishmentForm where
  | permanentEstablishment
  | fixedBaseIndividual
  | noPermanentEstablishment
  | unresolved
deriving DecidableEq, Repr

/-- Map taxpayer kind to the Art. 8(9) positive establishment form. -/
def permanentEstablishmentFormFor (tk : Art8TaxpayerKind) : Art8PermanentEstablishmentForm :=
  match tk with
  | .legalEntity => .permanentEstablishment
  | .individual => .fixedBaseIndividual

/-- Internal result of checking the Art. 8(4) lit. d) one-month post-fair sale deadline. -/
inductive Art8FairSaleCheck where
  | excludedWithinOneMonth
  | notExcludedExceededOneMonth
  | disputedMonthEndBoundary
  | needsDates
  | invalidDate
deriving DecidableEq, Repr

/-- Effective date of `Legea 213/2026` Art. I (`Art. II`: 1 January of the year following entry into force). -/
def law213EffDate : Core.Date := ⟨2027, 1, 1⟩

/-- Evaluate Art. 8(4) lit. d): goods belonging to the nonresident displayed at a non-permanent or
    occasional fair or exhibition sold no later than 1 month after the fair ended
    (`saleDate <= fairEnd + 1 month`), bounding month-end ambiguity when the target month lacks the
    corresponding day. -/
def checkFairSaleOneMonth (fairEndOpt fairSaleOpt : Option Core.Date) : Art8FairSaleCheck :=
  match fairEndOpt, fairSaleOpt with
  | some fairEnd, some fairSale =>
      if !RoFiscal.Articles.CitResidual.CDate.valid fairEnd || !RoFiscal.Articles.CitResidual.CDate.valid fairSale then .invalidDate
      else
        let bounds := RoFiscal.Articles.CitResidual.CDate.addMonthsBounds fairEnd 1
        if fairSale.serial ≤ bounds.1.serial then .excludedWithinOneMonth
        else if bounds.2.serial < fairSale.serial then .notExcludedExceededOneMonth
        else .disputedMonthEndBoundary
  | _, _ => .needsDates

/-- Exact Art. 8(4) lit. a)-f) activity exclusion classification (used by both Art. 8(4)(g) combinations
    and Art. 8(5) lit. a)). `litA`-`litD` require products/goods belonging to the nonresident! -/
inductive Art8AgentExclusionLitAF where
  | notLimitedToArt8s4LitAF
  | litA_storageOrDisplayFacility
  | litB_stockForStorageOrDisplay
  | litC_stockForProcessingByOther
  | litD_occasionalFairSale
  | litE_purchasingOrInformation
  | litF_preparatoryOrAuxiliary
deriving DecidableEq, Repr

/-- True iff `e` is one of Art. 8(4) lit. a)-d) requiring goods/products belonging to the nonresident
    and solely qualifying storage/display/processing/fair-exhibition purpose. -/
private def litAFNeedsOwnership (e : Art8AgentExclusionLitAF) : Bool :=
  match e with
  | .litA_storageOrDisplayFacility
  | .litB_stockForStorageOrDisplay
  | .litC_stockForProcessingByOther
  | .litD_occasionalFairSale => true
  | _ => false

/-!
## 3. Art. 8(1), 8(2), 8(4), 8(9) & HG 1/2016 I.3(6)-(7) — Enumerated Premises & Art. 33 Reorganisation Continuation
-/

/-- Enumerated premises under Art. 8(2), Art. 33 reorganisation continuation, and general Art. 8(1) place. -/
inductive Art8PremisesKind where
  | noBusinessPlace
  | placeOfManagement
  | branch
  | office
  | factory
  | shop
  | workshop
  | mine
  | oilOrGasWell
  | quarry
  | otherNaturalResourceExtractionSite
  | art33ReorganizationContinuationPlace
  | otherFixedPlaceOfBusiness
deriving DecidableEq, Repr

/-- Whether `premisesKind` is one of the ten physical premises explicitly enumerated in Art. 8(2). -/
def Art8PremisesKind.isEnumeratedPhysical : Art8PremisesKind → Bool
  | .placeOfManagement
  | .branch
  | .office
  | .factory
  | .shop
  | .workshop
  | .mine
  | .oilOrGasWell
  | .quarry
  | .otherNaturalResourceExtractionSite => true
  | _ => false

/-- Activity exclusion classification under Art. 8(4) lit. a)-g). -/
inductive Art8ActivityExclusionKind where
  | coreOrNonExcludedActivity
  | litA_storageOrDisplayFacility
  | litB_stockForStorageOrDisplay
  | litC_stockForProcessingByOther
  | litD_occasionalFairSale
  | litE_purchasingOrInformation
  | litF_preparatoryOrAuxiliary
  | litG_combinationOfLitAToF
deriving DecidableEq, Repr

/-- Decision status for Art. 8(1)-(2), 8(4), 8(9) premises & Art. 33 reorganisation evaluation. -/
inductive Art8PremisesStatus where
  | permanentEstablishmentEstablishedEnumeratedPremises
  | permanentEstablishmentEstablishedArt33ReorganizationContinuation
  | permanentEstablishmentEstablishedOtherFixedPlace
  | permanentEstablishmentEstablishedFairSaleExceededOneMonth
  | permanentEstablishmentEstablishedCombinationNotPreparatoryOrAuxiliary
  | permanentEstablishmentEstablishedCombinationHasNonQualifyingMember
  | noPermanentEstablishmentExcludedByArt8s4
  | noPermanentEstablishmentNoBusinessPlace
  | noPermanentEstablishmentNotAtDisposalInRomania
  | noPermanentEstablishmentLacksPermanenceOrRegularity
  | noPermanentEstablishmentReorganizationConditionsNotMet
  | disputedFairSaleOneMonthBoundary
  | multipleFairSalesRequirePerSaleEvaluation
  | needsPlaceDisposalCheck
  | needsPermanenceAndRegularityCheck
  | needsExclusionOwnershipAndPurposeCheck
  | needsCombinationMembersList
  | needsArt33ReorganizationDetails
  | needsFairSaleDates
  | needsCombinationCharacterCheck
  | invalidCalendarDate
deriving DecidableEq, Repr

/-- Input facts for evaluating Art. 8(2) enumerated premises, HG 1/2016 I.3(6)-(7) permanence/regularity,
    Art. 33 reorganisation continuation, itemized Art. 8(4)(a)-(g) exclusions with nonresident ownership,
    and Art. 8(9) fixed-base equivalence. -/
structure Art8PremisesFacts where
  taxpayerKind : Art8TaxpayerKind
  premisesKind : Art8PremisesKind
  placeAtDisposalInRomania : Option Bool
  hasDegreeOfPermanenceAndRegularity : Option Bool
  enteredArt33Reorganization : Option Bool
  continuesActivityWithAssetsAndLiabilities : Option Bool
  activityExclusion : Art8ActivityExclusionKind
  goodsOwnedByNonresidentAndSolelyQualifying : Option Bool
  combinationMembers : List Art8AgentExclusionLitAF
  fairEndDate : Option Core.Date
  fairSaleDate : Option Core.Date
  combinationOverallPreparatoryOrAuxiliary : Option Bool
deriving DecidableEq, Repr

/-- Structured result for `evalArt8PremisesAndReorganizationPermanentEstablishment`.
    `qualifiedUnderArt8s2` reports statutory Art. 8(2) category match separately from ultimate `permanentEstablishmentExists`! -/
structure Art8PremisesResult where
  status : Art8PremisesStatus
  permanentEstablishmentExists : Option Bool
  permanentEstablishmentForm : Art8PermanentEstablishmentForm
  qualifiedUnderArt8s2 : Option Bool
  art8s4ExclusionApplied : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Helper to finalize a positive physical-premises PE ONLY after HG 1/2016 I.3(6)-(7) permanence/regularity
    holds (while reporting `qualifiedUnderArt8s2` separately when permanence is pending or absent!). -/
private def mkPremisesResult (tk : Art8TaxpayerKind) (st : Art8PremisesStatus)
    (ex q2 excl4 : Option Bool) (missing : List FactKey := []) : Art8PremisesResult :=
  let form : Art8PermanentEstablishmentForm :=
    match ex with
    | some true => permanentEstablishmentFormFor tk
    | some false => .noPermanentEstablishment
    | none => .unresolved
  { status := st, permanentEstablishmentExists := ex, permanentEstablishmentForm := form,
    qualifiedUnderArt8s2 := q2, art8s4ExclusionApplied := excl4, missingFacts := missing }

/-- Evaluate Art. 8(1), 8(2), 8(4)(a)-(g), HG 1/2016 Titlul I pct. 3(6)-(7), and Art. 8(9):
    - Separates Art. 8(2) category match (`qualifiedUnderArt8s2`) from established PE (`permanentEstablishmentExists`) by
      requiring `hasDegreeOfPermanenceAndRegularity` on physical premises (HG 1/2016 I.3(6)-(7));
    - Requires nonresident ownership and sole qualifying purpose on Art. 8(4)(a)-(d) (and on any `litG`
      combination containing `a)-d)`);
    - Evaluates EVERY member of `combinationMembers` under `litG`, including the 1-month post-fair sale
      deadline on `litD`, BEFORE testing `combinationOverallPreparatoryOrAuxiliary`;
    - Scopes Art. 33 reorganisation continuation negatives strictly to the tested Art. 33 ground;
    - Maps any individual PE to `fixedBaseIndividual` under Art. 8(9). -/
def evalArt8PremisesAndReorganizationPermanentEstablishment (f : Art8PremisesFacts) : Art8PremisesResult :=
  let mk (st : Art8PremisesStatus) (ex q2 excl4 : Option Bool) (m : List FactKey := []) :=
    mkPremisesResult f.taxpayerKind st ex q2 excl4 m
  let missingFairDates : List FactKey :=
    (if f.fairEndDate.isNone then [.inputFact "f_fair_end_date" []] else []) ++
    (if f.fairSaleDate.isNone then [.inputFact "f_fair_sale_date" []] else [])
  let finalizePositive (posStatus : Art8PremisesStatus) (isArt8s2 : Bool) (requirePerm : Bool) :
      Art8PremisesResult :=
    if !requirePerm then
      mk posStatus (some true) (some isArt8s2) (some false)
    else
      match f.hasDegreeOfPermanenceAndRegularity with
      | some true => mk posStatus (some true) (some isArt8s2) (some false)
      | some false => mk .noPermanentEstablishmentLacksPermanenceOrRegularity (some false) (some isArt8s2) (some false)
      | none => mk .needsPermanenceAndRegularityCheck none (some isArt8s2) (some false)
          [.inputFact "f_has_degree_of_permanence_and_regularity" []]
  let applyExclusions (positiveStatus : Art8PremisesStatus) (isArt8s2 requirePerm : Bool) :
      Art8PremisesResult :=
    match f.activityExclusion with
    | .coreOrNonExcludedActivity =>
        finalizePositive positiveStatus isArt8s2 requirePerm
    | .litA_storageOrDisplayFacility
    | .litB_stockForStorageOrDisplay
    | .litC_stockForProcessingByOther =>
        match f.goodsOwnedByNonresidentAndSolelyQualifying with
        | some true => mk .noPermanentEstablishmentExcludedByArt8s4 (some false) (some isArt8s2) (some true)
        | some false => finalizePositive positiveStatus isArt8s2 requirePerm
        | none => mk .needsExclusionOwnershipAndPurposeCheck none (some isArt8s2) none
            [.inputFact "f_goods_owned_by_nonresident_and_solely_qualifying" []]
    | .litE_purchasingOrInformation
    | .litF_preparatoryOrAuxiliary =>
        mk .noPermanentEstablishmentExcludedByArt8s4 (some false) (some isArt8s2) (some true)
    | .litD_occasionalFairSale =>
        match f.goodsOwnedByNonresidentAndSolelyQualifying with
        | none => mk .needsExclusionOwnershipAndPurposeCheck none (some isArt8s2) none
            [.inputFact "f_goods_owned_by_nonresident_and_solely_qualifying" []]
        | some false => finalizePositive positiveStatus isArt8s2 requirePerm
        | some true =>
            match checkFairSaleOneMonth f.fairEndDate f.fairSaleDate with
            | .excludedWithinOneMonth =>
                mk .noPermanentEstablishmentExcludedByArt8s4 (some false) (some isArt8s2) (some true)
            | .notExcludedExceededOneMonth =>
                finalizePositive .permanentEstablishmentEstablishedFairSaleExceededOneMonth isArt8s2 requirePerm
            | .disputedMonthEndBoundary =>
                mk .disputedFairSaleOneMonthBoundary none (some isArt8s2) none
            | .needsDates =>
                mk .needsFairSaleDates none (some isArt8s2) none missingFairDates
            | .invalidDate =>
                mk .invalidCalendarDate none (some isArt8s2) none
    | .litG_combinationOfLitAToF =>
        if f.combinationMembers.isEmpty then
          mk .needsCombinationMembersList none (some isArt8s2) none [.inputFact "f_combination_members" []]
        else if f.combinationMembers.any (fun m => m == .notLimitedToArt8s4LitAF) then
          finalizePositive .permanentEstablishmentEstablishedCombinationHasNonQualifyingMember isArt8s2 requirePerm
        else if (f.combinationMembers.filter (fun m => m == .litD_occasionalFairSale)).length > 1 then
          mk .multipleFairSalesRequirePerSaleEvaluation none (some isArt8s2) none
        else
          let needsOwn : Bool := f.combinationMembers.any litAFNeedsOwnership
          let hasFair : Bool := f.combinationMembers.any (fun m => m == .litD_occasionalFairSale)
          let checkCharacter : Art8PremisesResult :=
            match f.combinationOverallPreparatoryOrAuxiliary with
            | some true =>
                mk .noPermanentEstablishmentExcludedByArt8s4 (some false) (some isArt8s2) (some true)
            | some false =>
                finalizePositive .permanentEstablishmentEstablishedCombinationNotPreparatoryOrAuxiliary isArt8s2 requirePerm
            | none =>
                mk .needsCombinationCharacterCheck none (some isArt8s2) none
                  [.inputFact "f_combination_overall_preparatory_or_auxiliary" []]
          let checkFairThenChar : Art8PremisesResult :=
            if !hasFair then checkCharacter
            else
              match checkFairSaleOneMonth f.fairEndDate f.fairSaleDate with
              | .excludedWithinOneMonth => checkCharacter
              | .notExcludedExceededOneMonth =>
                  finalizePositive .permanentEstablishmentEstablishedFairSaleExceededOneMonth isArt8s2 requirePerm
              | .disputedMonthEndBoundary =>
                  mk .disputedFairSaleOneMonthBoundary none (some isArt8s2) none
              | .needsDates =>
                  mk .needsFairSaleDates none (some isArt8s2) none missingFairDates
              | .invalidDate =>
                  mk .invalidCalendarDate none (some isArt8s2) none
          if !needsOwn then checkFairThenChar
          else
            match f.goodsOwnedByNonresidentAndSolelyQualifying with
            | some true => checkFairThenChar
            | some false => finalizePositive .permanentEstablishmentEstablishedCombinationHasNonQualifyingMember isArt8s2 requirePerm
            | none => mk .needsExclusionOwnershipAndPurposeCheck none (some isArt8s2) none
                [.inputFact "f_goods_owned_by_nonresident_and_solely_qualifying" []]
  match f.premisesKind with
  | .noBusinessPlace =>
      mk .noPermanentEstablishmentNoBusinessPlace (some false) (some false) none
  | kind =>
      match f.placeAtDisposalInRomania with
      | some false =>
          mk .noPermanentEstablishmentNotAtDisposalInRomania (some false) (some kind.isEnumeratedPhysical) none
      | none =>
          mk .needsPlaceDisposalCheck none (some kind.isEnumeratedPhysical) none
            [.inputFact "f_place_at_disposal_in_romania" []]
      | some true =>
          if kind == .art33ReorganizationContinuationPlace then
            match f.enteredArt33Reorganization, f.continuesActivityWithAssetsAndLiabilities with
            | some false, _ | _, some false =>
                mk .noPermanentEstablishmentReorganizationConditionsNotMet (some false) (some false) none
            | some true, some true =>
                applyExclusions .permanentEstablishmentEstablishedArt33ReorganizationContinuation true false
            | _, _ =>
                let missingReorg : List FactKey :=
                  (if f.enteredArt33Reorganization.isNone then [.inputFact "f_entered_art33_reorganization" []] else []) ++
                  (if f.continuesActivityWithAssetsAndLiabilities.isNone then [.inputFact "f_continues_activity_with_assets_and_liabilities" []] else [])
                mk .needsArt33ReorganizationDetails none none none missingReorg
          else if kind.isEnumeratedPhysical then
            applyExclusions .permanentEstablishmentEstablishedEnumeratedPremises true true
          else
            applyExclusions .permanentEstablishmentEstablishedOtherFixedPlace false true

/-!
## 4. Art. 8(3), 8(4), 8(8) (sentences 3-4), 8(9) — Construction Site > 6 Months & Open-Question Boundary
-/

/-- Activity category for Art. 8(3) and Art. 8(8) sentence 3. -/
inductive Art8ConstructionActivityKind where
  | constructionSite
  | constructionProject
  | assemblyOrInstallation
  | relatedSupervision
  | otherSimilarSiteActivity
  | outsideArt8s3Scope
deriving DecidableEq, Repr

/-- Evidence establishing the activity start date under Art. 8(8) sentence 3 and HG 1/2016 Titlul II pct. 37(2). -/
inductive Art8StartDateEvidence where
  | contractStartDate
  | otherActivityStartProof
  | unverifiedStartDate
deriving DecidableEq, Repr

/-- Decision status for Art. 8(3) construction-site PE, explicitly surfacing BOTH open-question seams
    AND rejecting pre-base, duplicate, or overlapping concurrent contract periods. -/
inductive Art8ConstructionStatus where
  | permanentEstablishmentEstablishedExceedsSixMonths
  | noPermanentEstablishmentDoesNotExceedSixMonths
  | noPermanentEstablishmentNotYetStartedAsOfDate
  | noPermanentEstablishmentExcludedByArt8s4
  | noPermanentEstablishmentOutsideArt8s3Scope
  | disputedSixMonthAnniversaryBoundary
  | disputedMissingTargetDayMonthEndBoundary
  | unresolvedOverlappingContractSpans
  | needsStartOrEndDateEvidence
  | invalidLinkedBeforeMainContractStart
  | invalidDuplicateContractSpans
  | invalidCalendarDateOrSpan
deriving DecidableEq, Repr

/-- Input facts for `evalArt8ConstructionSitePermanentEstablishment` (Art. 8(3), 8(4), 8(8) sentences 3-4, 8(9)). -/
structure Art8ConstructionFacts where
  taxpayerKind : Art8TaxpayerKind
  activityKind : Art8ConstructionActivityKind
  excludedByArt8s4 : Bool
  startDateEvidence : Art8StartDateEvidence
  mainStartDate : Option Core.Date
  mainEndDate : Option Core.Date
  linkedContracts : List DateSpan
  asOfDate : Option Core.Date
deriving DecidableEq, Repr

/-- Structured result for `evalArt8ConstructionSitePermanentEstablishment`. -/
structure Art8ConstructionResult where
  status : Art8ConstructionStatus
  permanentEstablishmentExists : Option Bool
  permanentEstablishmentForm : Art8PermanentEstablishmentForm
  totalDurationDays : Option Nat
  linkedContractsDays : Option Nat
  sixMonthBoundaryDate : Option Core.Date
  targetMonthLacksStartDay : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Shared Art. 8(3) six-month boundary classification for a valid start date `start` and effective end day `effEnd`.
    Compares against the CPC Art. 181(1) pct. 3 clamped anniversary (`addMonthsBounds 6 |>.1`):
    - `effEnd < clamped`: strictly below 6 months (`belowSixMonths`);
    - `effEnd = clamped`: disputed boundary (`atExactAnniversary` or `atMissingTargetDayMonthEnd`);
    - `clamped < effEnd`: strictly exceeds 6 months (`exceedsSixMonths`, including clamped + 1 such as
      2026-03-01 for 2025-08-31, 2028-03-01 for 2027-08-31, and 2026-10-01 for 2026-03-31). -/
inductive Art8SixMonthBoundaryCmp where
  | belowSixMonths
  | atExactAnniversary
  | atMissingTargetDayMonthEnd
  | exceedsSixMonths
deriving DecidableEq, Repr

/-- Compute `(clampedAnniversary, targetMonthLacksStartDay)` for `Art. 8(3)` 6-month construction threshold. -/
def art8SixMonthBoundaryInfo (start : Core.Date) : Core.Date × Bool :=
  let bounds := RoFiscal.Articles.CitResidual.CDate.addMonthsBounds start 6
  (bounds.1, decide (bounds.1 != bounds.2))

/-- Shared construction-site 6-month comparison for `Art. 8(3)` construction/assembly sites. -/
def compareArt8SixMonthBoundary (start : Core.Date) (effEnd : Day) : Art8SixMonthBoundaryCmp :=
  let (clamped, lacksDay) := art8SixMonthBoundaryInfo start
  if clamped.serial < effEnd then .exceedsSixMonths
  else if effEnd < clamped.serial then .belowSixMonths
  else if lacksDay then .atMissingTargetDayMonthEnd
  else .atExactAnniversary

/-- Compute the CPC Art. 181(1) pct. 3 six-month anniversary date (`anniv`) and whether the target month
    lacked the corresponding day of `start`. -/
def sixMonthAnniversaryInfo (start : Core.Date) : Core.Date × Bool :=
  art8SixMonthBoundaryInfo start

/-- True iff two date spans have identical start and end days. -/
def art8SpanDuplicate (a b : DateSpan) : Bool :=
  a.first.serial == b.first.serial && a.last.serial == b.last.serial

/-- True iff two inclusive date spans share at least one calendar day. -/
def art8SpanOverlaps (a b : DateSpan) : Bool :=
  a.first.serial ≤ b.last.serial && b.first.serial ≤ a.last.serial

/-- True iff any pair of spans in `xs` satisfies `p`. -/
def art8AnySpanPair (p : DateSpan → DateSpan → Bool) : List DateSpan → Bool
  | [] => false
  | h :: t => t.any (p h) || art8AnySpanPair p t

/-- True iff two inclusive day intervals share at least one calendar day. -/
private def art8DayIntervalOverlaps (a b : Day × Day) : Bool :=
  a.1 ≤ b.2 && b.1 ≤ a.2

/-- True iff any pair of nonempty elapsed spans clipped to `evalDate` overlaps. -/
def anyElapsedSpanOverlap (evalDate : Core.Date) (spans : List DateSpan) : Bool :=
  let clipped : List (Day × Day) := spans.filterMap (fun s => s.clipAsOf evalDate)
  let rec go : List (Day × Day) → Bool
    | [] => false
    | h :: t => t.any (art8DayIntervalOverlaps h) || go t
  go clipped

private def mkConstructionResult (tk : Art8TaxpayerKind) (st : Art8ConstructionStatus)
    (ex : Option Bool) (totOpt linkOpt : Option Nat) (bndOpt : Option Core.Date)
    (lacksOpt : Option Bool) (missing : List FactKey := []) : Art8ConstructionResult :=
  let form : Art8PermanentEstablishmentForm :=
    match ex with
    | some true => permanentEstablishmentFormFor tk
    | some false => .noPermanentEstablishment
    | none => .unresolved
  { status := st, permanentEstablishmentExists := ex, permanentEstablishmentForm := form,
    totalDurationDays := totOpt, linkedContractsDays := linkOpt,
    sixMonthBoundaryDate := bndOpt, targetMonthLacksStartDay := lacksOpt,
    missingFacts := missing }

/-- Evaluate Art. 8(3), 8(4), 8(8) sentences 3-4, and 8(9):
    - Rejects linked contracts starting before `mainStartDate` (`invalidLinkedBeforeMainContractStart`),
      duplicate spans (`invalidDuplicateContractSpans`), and overlapping concurrent spans
      (`unresolvedOverlappingContractSpans`);
    - In `asOfDate` mode, returns `noPermanentEstablishmentNotYetStartedAsOfDate` whenever `asOfDate < mainStartDate`;
    - Certifies PE ONLY when effective end strictly exceeds the 6-month boundary under BOTH inclusive
      counting and CPF Art. 75 / CPC Art. 181(1) pct. 3, flagging BOTH exact boundary seams as disputed;
    - Maps any individual PE to `fixedBaseIndividual` under Art. 8(9). -/
def evalArt8ConstructionSitePermanentEstablishment (f : Art8ConstructionFacts) : Art8ConstructionResult :=
  let mk (st : Art8ConstructionStatus) (ex : Option Bool) (totOpt linkOpt : Option Nat)
      (bndOpt : Option Core.Date) (lacksOpt : Option Bool) (m : List FactKey := []) :=
    mkConstructionResult f.taxpayerKind st ex totOpt linkOpt bndOpt lacksOpt m
  let missingDateEv : List FactKey :=
    (if f.startDateEvidence == .unverifiedStartDate then [.inputFact "f_start_date_evidence" []] else []) ++
    (if f.mainStartDate.isNone then [.inputFact "f_main_start_date" []] else []) ++
    (if f.mainEndDate.isNone then [.inputFact "f_main_end_date" []] else [])
  if f.activityKind == .outsideArt8s3Scope then
    mk .noPermanentEstablishmentOutsideArt8s3Scope (some false) none none none none
  else if f.excludedByArt8s4 then
    mk .noPermanentEstablishmentExcludedByArt8s4 (some false) none none none none
  else if f.startDateEvidence == .unverifiedStartDate then
    mk .needsStartOrEndDateEvidence none none none none none missingDateEv
  else
    match f.mainStartDate, f.mainEndDate with
    | none, _ | _, none =>
        mk .needsStartOrEndDateEvidence none none none none none missingDateEv
    | some sDate, some eDate =>
        let mainSpan : DateSpan := ⟨sDate, eDate⟩
        let asOfInvalid : Bool :=
          match f.asOfDate with
          | some d => !RoFiscal.Articles.CitResidual.CDate.valid d
          | none => false
        if asOfInvalid || !mainSpan.ok || f.linkedContracts.any (fun s => !s.ok) then
          mk .invalidCalendarDateOrSpan none none none none none
        else if f.linkedContracts.any (fun s => decide (s.first.serial < sDate.serial)) then
          mk .invalidLinkedBeforeMainContractStart none none none none none
        else
          let allSpans : List DateSpan := mainSpan :: f.linkedContracts
          if art8AnySpanPair art8SpanDuplicate allSpans then
            mk .invalidDuplicateContractSpans none none none none none
          else
            let (boundaryDate, lacksDay) := sixMonthAnniversaryInfo sDate
            let classifyEnd (effEnd : Day) (totNat linkNat : Nat) : Art8ConstructionResult :=
              match compareArt8SixMonthBoundary sDate effEnd with
              | .exceedsSixMonths =>
                  mk .permanentEstablishmentEstablishedExceedsSixMonths (some true) (some totNat) (some linkNat)
                    (some boundaryDate) (some lacksDay)
              | .belowSixMonths =>
                  mk .noPermanentEstablishmentDoesNotExceedSixMonths (some false) (some totNat) (some linkNat)
                    (some boundaryDate) (some lacksDay)
              | .atMissingTargetDayMonthEnd =>
                  mk .disputedMissingTargetDayMonthEndBoundary none (some totNat) (some linkNat)
                    (some boundaryDate) (some true)
              | .atExactAnniversary =>
                  mk .disputedSixMonthAnniversaryBoundary none (some totNat) (some linkNat)
                    (some boundaryDate) (some false)
            match f.asOfDate with
            | some evalD =>
                if evalD.serial < sDate.serial then
                  mk .noPermanentEstablishmentNotYetStartedAsOfDate (some false) (some 0) (some 0)
                    (some boundaryDate) (some lacksDay)
                else if anyElapsedSpanOverlap evalD allSpans then
                  mk .unresolvedOverlappingContractSpans none none none none none
                else
                  let mainDays : Int := mainSpan.elapsedDaysAsOf evalD
                  let linkDays : Int :=
                    (f.linkedContracts.map (fun s => s.elapsedDaysAsOf evalD)).foldl (· + ·) 0
                  let totalDays : Int := mainDays + linkDays
                  let effEnd : Int := sDate.serial + totalDays - 1
                  classifyEnd effEnd (Int.toNat totalDays) (Int.toNat linkDays)
            | none =>
                if art8AnySpanPair art8SpanOverlaps allSpans then
                  mk .unresolvedOverlappingContractSpans none none none none none
                else
                  let mainDays : Int := mainSpan.days
                  let linkDays : Int := (f.linkedContracts.map DateSpan.days).foldl (· + ·) 0
                  let totalDays : Int := mainDays + linkDays
                  let effEnd : Int := eDate.serial + linkDays
                  classifyEnd effEnd (Int.toNat totalDays) (Int.toNat linkDays)

/-!
## 5. Art. 8(5), 8(6), 8(4)(a)-(f), 8(9) + Legea 213/2026 — Dependent vs Independent Agent PE
-/

/-- Contract scope for Art. 8(5) lit. a) (pre-2027 in-name-of-nonresident; from 2027-01-01 scopes (i)-(iii)). -/
inductive Art8AgentContractScope where
  | noQualifyingContract
  | inNameOfNonresident
  | transferOrUseOfProperty
  | provisionOfServices
deriving DecidableEq, Repr

/-- Decision status for `evalArt8AgentPermanentEstablishment`. -/
inductive Art8AgentStatus where
  | permanentEstablishmentEstablishedContractingAuthority
  | permanentEstablishmentEstablishedPrincipalRole2027
  | permanentEstablishmentEstablishedStockDelivery
  | permanentEstablishmentEstablishedBothContractingAndStock
  | noPermanentEstablishmentDoesNotActInRomania
  | noPermanentEstablishmentIndependentAgentArt8s6
  | noPermanentEstablishmentLimitedToArt8s4LitAF
  | noPermanentEstablishmentNeitherLimbMet
  | disputedFairSaleOneMonthBoundary
  | needsIndependentStatusFacts
  | needsContractingAuthorityOrExerciseFacts
  | needsExclusionOwnershipAndPurposeCheck
  | needsStockDeliveryFacts
  | needsFairSaleDates
  | invalidCalendarDate
deriving DecidableEq, Repr

/-- Input facts for `evalArt8AgentPermanentEstablishment` covering Art. 8(5)(a)-(b), Art. 8(6), Art. 8(4)(a)-(f) with
    nonresident ownership check, Art. 8(9), and Legea 213/2026 (effective 2027-01-01).
    Note: `concludedWithoutActiveNegotiation` means lack of negotiation does not disqualify a contract
    concluded by the person in Romania; it NEVER infers local Romanian exercise from foreign head-office action! -/
structure Art8AgentFacts where
  evalDate : Core.Date
  taxpayerKind : Art8TaxpayerKind
  actsInRomaniaOnBehalfOfNonresident : Bool
  hasIndependentStatus : Option Bool
  actsInOrdinaryCourseOfBusiness : Option Bool
  actsWhollyOrAlmostWhollyForNonresident : Option Bool
  nonArmsLengthConditions : Option Bool
  isAuthorizedToConcludeContracts : Option Bool
  exercisesContractingAuthorityInRomania : Option Bool
  negotiatesAllElementsInRomaniaSignedAbroad : Bool
  concludedWithoutActiveNegotiation : Bool
  habituallyPlaysPrincipalRoleRoutineNoMod : Bool
  contractScope : Art8AgentContractScope
  contractActivityExclusion : Art8AgentExclusionLitAF
  goodsOwnedByNonresidentAndSolelyQualifying : Option Bool
  fairEndDate : Option Core.Date
  fairSaleDate : Option Core.Date
  maintainsStockInRomania : Option Bool
  deliversFromStockInRomaniaOnBehalfOfNonresident : Option Bool
deriving DecidableEq, Repr

/-- Structured result for `evalArt8AgentPermanentEstablishment`. -/
structure Art8AgentResult where
  status : Art8AgentStatus
  permanentEstablishmentExists : Option Bool
  permanentEstablishmentForm : Art8PermanentEstablishmentForm
  law213RegimeApplies : Option Bool
  independentAgentProtected : Option Bool
  limbAContractingMet : Option Bool
  limbBStockDeliveryMet : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Evaluate Art. 8(6) independent-agent protection (`some true` = protected independent agent;
    `some false` = not protected / disqualified; `none` = missing independence facts). -/
def evalArt8s6Independence (f : Art8AgentFacts) : Option Bool :=
  if f.hasIndependentStatus == some false || f.actsInOrdinaryCourseOfBusiness == some false then
    some false
  else if f.actsWhollyOrAlmostWhollyForNonresident == some true &&
      f.nonArmsLengthConditions == some true then
    some false
  else
    match f.hasIndependentStatus, f.actsInOrdinaryCourseOfBusiness with
    | some true, some true =>
        match f.actsWhollyOrAlmostWhollyForNonresident, f.nonArmsLengthConditions with
        | some false, _ | _, some false => some true
        | _, _ => none
    | _, _ => none

/-- Internal status of Art. 8(5) lit. a) contracting limb. -/
inductive Art8LimbAEval where
  | metAuthority
  | metPrincipalRole2027
  | notMetScopeOrConduct
  | excludedLitAF
  | needsAuthorityOrExercise
  | needsOwnershipAndPurpose
  | needsFairDates
  | disputedFairBoundary
  | invalidFairDate
deriving DecidableEq, Repr

/-- Evaluate Art. 8(5) lit. a) with separate authorization & exercise checks, Legea 213/2026
    `2027-01-01` temporal gate (WITHOUT inferring local exercise from `concludedWithoutActiveNegotiation`!),
    exact Art. 8(4)(a)-(f) exclusion verification including nonresident ownership and `litD` fair-sale
    short-circuiting even when authority/exercise are unknown! -/
def evalArt8s5LimbA (is2027 : Bool) (f : Art8AgentFacts) : Art8LimbAEval :=
  let scopeOk : Bool :=
    if is2027 then f.contractScope != .noQualifyingContract
    else f.contractScope == .inNameOfNonresident
  if !scopeOk then .notMetScopeOrConduct
  else
    let checkExclusion (onNotExcluded : Art8LimbAEval) : Art8LimbAEval :=
      match f.contractActivityExclusion with
      | .notLimitedToArt8s4LitAF => onNotExcluded
      | .litA_storageOrDisplayFacility
      | .litB_stockForStorageOrDisplay
      | .litC_stockForProcessingByOther =>
          match f.goodsOwnedByNonresidentAndSolelyQualifying with
          | some true => .excludedLitAF
          | some false => onNotExcluded
          | none => .needsOwnershipAndPurpose
      | .litE_purchasingOrInformation
      | .litF_preparatoryOrAuxiliary => .excludedLitAF
      | .litD_occasionalFairSale =>
          match f.goodsOwnedByNonresidentAndSolelyQualifying with
          | none => .needsOwnershipAndPurpose
          | some false => onNotExcluded
          | some true =>
              match checkFairSaleOneMonth f.fairEndDate f.fairSaleDate with
              | .excludedWithinOneMonth => .excludedLitAF
              | .notExcludedExceededOneMonth => onNotExcluded
              | .disputedMonthEndBoundary => .disputedFairBoundary
              | .needsDates => .needsFairDates
              | .invalidDate => .invalidFairDate
    -- Law 213/2026: negotiating ALL elements in Romania before foreign signature satisfies Romanian exercise;
    -- absence of negotiation alone NEVER attributes foreign head-office conclusion to Romania!
    let negotiatedAllInRo2027 : Bool :=
      is2027 && f.negotiatesAllElementsInRomaniaSignedAbroad
    let classicOpt : Option Bool :=
      match f.isAuthorizedToConcludeContracts, f.exercisesContractingAuthorityInRomania with
      | some false, _ => some false
      | some true, some true => some true
      | some true, some false => some negotiatedAllInRo2027
      | some true, none => if negotiatedAllInRo2027 then some true else none
      | none, some false => if negotiatedAllInRo2027 then none else some false
      | none, _ => none
    let principalMet : Bool := is2027 && f.habituallyPlaysPrincipalRoleRoutineNoMod
    match classicOpt with
    | some true => checkExclusion .metAuthority
    | some false =>
        if principalMet then checkExclusion .metPrincipalRole2027
        else .notMetScopeOrConduct
    | none =>
        if principalMet then checkExclusion .metPrincipalRole2027
        else
          -- Decisive Art. 8(4)(a)-(f) exclusion (including lit. d) within 1 month!) settles limb (a) immediately!
          checkExclusion .needsAuthorityOrExercise

/-- Evaluate Art. 8(5) lit. b): maintains stock in Romania AND delivers from it on behalf of nonresident. -/
def evalArt8s5LimbB (f : Art8AgentFacts) : Option Bool :=
  match f.maintainsStockInRomania, f.deliversFromStockInRomaniaOnBehalfOfNonresident with
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private def mkAgentResult (tk : Art8TaxpayerKind) (st : Art8AgentStatus)
    (ex l213 indOpt aOpt bOpt : Option Bool) (missing : List FactKey := []) : Art8AgentResult :=
  let form : Art8PermanentEstablishmentForm :=
    match ex with
    | some true => permanentEstablishmentFormFor tk
    | some false => .noPermanentEstablishment
    | none => .unresolved
  { status := st, permanentEstablishmentExists := ex, permanentEstablishmentForm := form,
    law213RegimeApplies := l213, independentAgentProtected := indOpt,
    limbAContractingMet := aOpt, limbBStockDeliveryMet := bOpt,
    missingFacts := missing }

/-- Evaluate Art. 8(5), 8(6), 8(4)(a)-(f), 8(9), and Legea 213/2026 for a person acting in Romania
    on behalf of a nonresident. -/
def evalArt8AgentPermanentEstablishment (f : Art8AgentFacts) : Art8AgentResult :=
  let mk (st : Art8AgentStatus) (ex l213 indOpt aOpt bOpt : Option Bool) (m : List FactKey := []) :=
    mkAgentResult f.taxpayerKind st ex l213 indOpt aOpt bOpt m
  if !RoFiscal.Articles.CitResidual.CDate.valid f.evalDate then
    mk .invalidCalendarDate none none none none none
  else
    let is2027 : Bool := decide (law213EffDate.serial ≤ f.evalDate.serial)
    if !f.actsInRomaniaOnBehalfOfNonresident then
      mk .noPermanentEstablishmentDoesNotActInRomania (some false) (some is2027) none (some false) (some false)
    else
      let indOpt := evalArt8s6Independence f
      let limbA := evalArt8s5LimbA is2027 f
      let limbB := evalArt8s5LimbB f
      let aBool : Option Bool :=
        match limbA with
        | .metAuthority | .metPrincipalRole2027 => some true
        | .notMetScopeOrConduct | .excludedLitAF => some false
        | _ => none
      if limbA == .invalidFairDate then
        mk .invalidCalendarDate none (some is2027) indOpt none limbB
      else if indOpt == some true then
        mk .noPermanentEstablishmentIndependentAgentArt8s6 (some false) (some is2027) (some true) aBool limbB
      else if aBool == some false && limbB == some false then
        let st := if limbA == .excludedLitAF then .noPermanentEstablishmentLimitedToArt8s4LitAF else .noPermanentEstablishmentNeitherLimbMet
        mk st (some false) (some is2027) indOpt (some false) (some false)
      else if aBool == some true || limbB == some true then
        match indOpt with
        | none =>
            let missingInd : List FactKey :=
              (if f.hasIndependentStatus.isNone then [.inputFact "f_has_independent_status" []] else []) ++
              (if f.actsInOrdinaryCourseOfBusiness.isNone then [.inputFact "f_acts_in_ordinary_course_of_business" []] else []) ++
              (if f.actsWhollyOrAlmostWhollyForNonresident != some false && f.nonArmsLengthConditions != some false then
                (if f.actsWhollyOrAlmostWhollyForNonresident.isNone then [.inputFact "f_acts_wholly_or_almost_wholly_for_nonresident" []] else []) ++
                (if f.nonArmsLengthConditions.isNone then [.inputFact "f_non_arms_length_conditions" []] else [])
               else [])
            mk .needsIndependentStatusFacts none (some is2027) none aBool limbB missingInd
        | some false =>
            let st : Art8AgentStatus :=
              if aBool == some true && limbB == some true then .permanentEstablishmentEstablishedBothContractingAndStock
              else if limbB == some true then .permanentEstablishmentEstablishedStockDelivery
              else if limbA == .metPrincipalRole2027 then .permanentEstablishmentEstablishedPrincipalRole2027
              else .permanentEstablishmentEstablishedContractingAuthority
            mk st (some true) (some is2027) (some false) aBool limbB
        | some true =>
            mk .noPermanentEstablishmentIndependentAgentArt8s6 (some false) (some is2027) (some true) aBool limbB
      else
        match limbA with
        | .disputedFairBoundary =>
            mk .disputedFairSaleOneMonthBoundary none (some is2027) indOpt none limbB
        | .needsFairDates =>
            let missingFair : List FactKey :=
              (if f.fairEndDate.isNone then [.inputFact "f_fair_end_date" []] else []) ++
              (if f.fairSaleDate.isNone then [.inputFact "f_fair_sale_date" []] else [])
            mk .needsFairSaleDates none (some is2027) indOpt none limbB missingFair
        | .needsOwnershipAndPurpose =>
            mk .needsExclusionOwnershipAndPurposeCheck none (some is2027) indOpt none limbB
              [.inputFact "f_goods_owned_by_nonresident_and_solely_qualifying" []]
        | .needsAuthorityOrExercise =>
            let missingAuth : List FactKey :=
              if is2027 && f.negotiatesAllElementsInRomaniaSignedAbroad then
                [.inputFact "f_is_authorized_to_conclude_contracts" []]
              else
                (if f.isAuthorizedToConcludeContracts.isNone then [.inputFact "f_is_authorized_to_conclude_contracts" []] else []) ++
                (if f.exercisesContractingAuthorityInRomania.isNone then [.inputFact "f_exercises_contracting_authority_in_romania" []] else [])
            mk .needsContractingAuthorityOrExerciseFacts none (some is2027) indOpt none limbB missingAuth
        | _ =>
            let missingStock : List FactKey :=
              (if f.maintainsStockInRomania.isNone then [.inputFact "f_maintains_stock_in_romania" []] else []) ++
              (if f.deliversFromStockInRomaniaOnBehalfOfNonresident.isNone then [.inputFact "f_delivers_from_stock_in_romania_on_behalf_of_nonresident" []] else [])
            mk .needsStockDeliveryFacts none (some is2027) indOpt aBool none missingStock

/-!
## 6. Art. 8(7) & Art. 8(9) — Control Relationship Alone Does Not Create a PE
-/

/-- Direction of corporate/group control under Art. 8(7). -/
inductive Art8ControlDirection where
  | noControlRelation
  | nonresidentControlsCounterparty
  | nonresidentControlledByCounterparty
  | mutualOrGroupControl
deriving DecidableEq, Repr

/-- Category of counterparty in Romania under Art. 8(7). -/
inductive Art8ControlledCounterpartyKind where
  | romanianResident
  | personOperatingInRoViaPermanentEstablishment
  | personOperatingInRoOtherwise
deriving DecidableEq, Repr

/-- Decision status for Art. 8(7) control-relationship evaluation. -/
inductive Art8ControlRelationStatus where
  | noPermanentEstablishmentControlAloneInsufficient
  | permanentEstablishmentExistsOnIndependentGround
  | controlAloneInsufficientNeedsIndependentCheck
deriving DecidableEq, Repr

/-- Input facts for `evalArt8ControlRelationPermanentEstablishment` (Art. 8(7) & Art. 8(9)).
    `hasIndependentPermanentEstablishmentGround` is a separately established caller-supplied conclusion (not derived here). -/
structure Art8ControlRelationFacts where
  taxpayerKind : Art8TaxpayerKind
  controlDirection : Art8ControlDirection
  counterpartyKind : Art8ControlledCounterpartyKind
  hasIndependentPermanentEstablishmentGround : Option Bool
deriving DecidableEq, Repr

/-- Structured result for `evalArt8ControlRelationPermanentEstablishment`. -/
structure Art8ControlRelationResult where
  status : Art8ControlRelationStatus
  controlAloneCreatesPermanentEstablishment : Bool
  permanentEstablishmentExists : Option Bool
  permanentEstablishmentForm : Art8PermanentEstablishmentForm
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Art. 8(7) & Art. 8(9): Controlling or being controlled by a Romanian resident, a person operating
    in Romania through a PE, or a person otherwise operating in Romania NEVER by itself creates a PE
    (`controlAloneCreatesPermanentEstablishment = false`). Overall `permanentEstablishmentExists` reflects the separately supplied
    `hasIndependentPermanentEstablishmentGround` conclusion. -/
def evalArt8ControlRelationPermanentEstablishment (f : Art8ControlRelationFacts) : Art8ControlRelationResult :=
  match f.hasIndependentPermanentEstablishmentGround with
  | some false =>
      { status := .noPermanentEstablishmentControlAloneInsufficient
        controlAloneCreatesPermanentEstablishment := false
        permanentEstablishmentExists := some false
        permanentEstablishmentForm := .noPermanentEstablishment }
  | some true =>
      { status := .permanentEstablishmentExistsOnIndependentGround
        controlAloneCreatesPermanentEstablishment := false
        permanentEstablishmentExists := some true
        permanentEstablishmentForm := permanentEstablishmentFormFor f.taxpayerKind }
  | none =>
      { status := .controlAloneInsufficientNeedsIndependentCheck
        controlAloneCreatesPermanentEstablishment := false
        permanentEstablishmentExists := none
        permanentEstablishmentForm := .unresolved
        missingFacts := [.inputFact "f_has_independent_permanent_establishment_ground" []] }

/-!
## 7. Art. 8(8) (sentences 1-2) & HG 1/2016 Titlul I pct. 3(20)-(21) — Contract Registration Duty
-/

/-- Service beneficiary category under Art. 8(8) sentence 1. -/
inductive Art8ServiceBeneficiaryKind where
  | romanianLegalEntity
  | romanianResidentIndividual
  | foreignLegalEntityWithRoPermanentEstablishmentOrDesignatedPermanentEstablishment
  | otherNonCoveredBeneficiary
deriving DecidableEq, Repr

/-- Service provider category under Art. 8(8) sentence 1. -/
inductive Art8ServiceProviderKind where
  | foreignLegalEntity
  | nonresidentIndividual
  | romanianResidentProvider
deriving DecidableEq, Repr

/-- Service nature under Art. 8(8) sentence 1 and HG 1/2016 Titlul I pct. 3(20). -/
inductive Art8RegisteredServiceKind where
  | constructionWorks
  | assemblyOrInstallation
  | supervision
  | consultancy
  | technicalAssistance
  | otherActivities
deriving DecidableEq, Repr

/-- Document to be registered under Art. 8(8) and HG 1/2016 Titlul I pct. 3(21). -/
inductive Art8RegistrationFilingObject where
  | writtenContract
  | justifyingServiceDocuments
  | notApplicable
  | unresolved
deriving DecidableEq, Repr

/-- Decision status for Art. 8(8) contract/document registration duty. -/
inductive Art8ContractRegistrationStatus where
  | registrationRequiredWrittenContract
  | registrationRequiredJustifyingDocuments
  | registrationRequiredDocumentFormPending
  | exemptPerformedOutsideRomania
  | notRequiredBeneficiaryOutsideScope
  | notRequiredProviderIsRomanianResident
  | notRequiredOtherActivityNoTaxableIncome
  | needsTerritoryCheck
  | needsTaxableIncomeCheckForOtherActivity
deriving DecidableEq, Repr

/-- Input facts for `evalArt8ContractRegistrationDuty` (Art. 8(8) sentences 1-2 & HG 1/2016 pct. 3(20)-(21)). -/
structure Art8ContractRegistrationFacts where
  beneficiaryKind : Art8ServiceBeneficiaryKind
  providerKind : Art8ServiceProviderKind
  serviceKind : Art8RegisteredServiceKind
  performedInRomania : Option Bool
  generatesTaxableIncomeInRo : Option Bool
  hasWrittenContract : Option Bool
deriving DecidableEq, Repr

/-- Structured result for `evalArt8ContractRegistrationDuty`. -/
structure Art8ContractRegistrationResult where
  status : Art8ContractRegistrationStatus
  registrationRequired : Option Bool
  filingObject : Art8RegistrationFilingObject
  procedureGovernedByAnafOrder : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Evaluate Art. 8(8) sentences 1-2 and HG 1/2016 Titlul I pct. 3(20)-(21). -/
def evalArt8ContractRegistrationDuty (f : Art8ContractRegistrationFacts) :
    Art8ContractRegistrationResult :=
  let noReg (st : Art8ContractRegistrationStatus) : Art8ContractRegistrationResult :=
    { status := st, registrationRequired := some false,
      filingObject := .notApplicable, procedureGovernedByAnafOrder := some false }
  let needReg : Art8ContractRegistrationResult :=
    match f.hasWrittenContract with
    | some true =>
        { status := .registrationRequiredWrittenContract
          registrationRequired := some true
          filingObject := .writtenContract
          procedureGovernedByAnafOrder := some true }
    | some false =>
        { status := .registrationRequiredJustifyingDocuments
          registrationRequired := some true
          filingObject := .justifyingServiceDocuments
          procedureGovernedByAnafOrder := some true }
    | none =>
        { status := .registrationRequiredDocumentFormPending
          registrationRequired := some true
          filingObject := .unresolved
          procedureGovernedByAnafOrder := some true
          missingFacts := [.inputFact "f_has_written_contract" []] }
  if f.beneficiaryKind == .otherNonCoveredBeneficiary then
    noReg .notRequiredBeneficiaryOutsideScope
  else if f.providerKind == .romanianResidentProvider then
    noReg .notRequiredProviderIsRomanianResident
  else
    match f.performedInRomania with
    | some false => noReg .exemptPerformedOutsideRomania
    | none =>
        { status := .needsTerritoryCheck, registrationRequired := none,
          filingObject := .unresolved, procedureGovernedByAnafOrder := none,
          missingFacts := [.inputFact "f_performed_in_romania" []] }
    | some true =>
        if f.serviceKind == .otherActivities then
          match f.generatesTaxableIncomeInRo with
          | some true => needReg
          | some false => noReg .notRequiredOtherActivityNoTaxableIncome
          | none =>
              { status := .needsTaxableIncomeCheckForOtherActivity, registrationRequired := none,
                filingObject := .unresolved, procedureGovernedByAnafOrder := none,
                missingFacts := [.inputFact "f_generates_taxable_income_in_ro" []] }
        else
          needReg

/-!
## 8. Universal Invariants & Kernel-Verified Boundary / Regression Proofs
-/

/-- Art. 8(7): Control relationship alone NEVER creates a PE for any input. -/
theorem art8_control_alone_never_creates_permanent_establishment (f : Art8ControlRelationFacts) :
    (evalArt8ControlRelationPermanentEstablishment f).controlAloneCreatesPermanentEstablishment = false := by
  unfold evalArt8ControlRelationPermanentEstablishment
  cases f.hasIndependentPermanentEstablishmentGround with
  | none => rfl
  | some b => cases b <;> rfl

/-- Art. 8(9): Whenever `evalArt8ControlRelationPermanentEstablishment` reports an existing PE for an individual,
    its form is always `fixedBaseIndividual`. -/
theorem art8_control_individual_fixed_base (f : Art8ControlRelationFacts)
    (hind : f.taxpayerKind = .individual)
    (hpe : (evalArt8ControlRelationPermanentEstablishment f).permanentEstablishmentExists = some true) :
    (evalArt8ControlRelationPermanentEstablishment f).permanentEstablishmentForm = .fixedBaseIndividual := by
  unfold evalArt8ControlRelationPermanentEstablishment at hpe ⊢
  cases h : f.hasIndependentPermanentEstablishmentGround with
  | none => simp [h] at hpe
  | some b =>
      cases b
      · simp [h] at hpe
      · simp [permanentEstablishmentFormFor, hind]

/-- Art. 8(9) helper: `mkPremisesResult` always maps `permanentEstablishmentExists = some true` for an individual to `fixedBaseIndividual`. -/
private theorem mkPremisesResult_individual (tk : Art8TaxpayerKind) (st : Art8PremisesStatus)
    (ex q2 excl4 : Option Bool) (hind : tk = .individual)
    (hpe : (mkPremisesResult tk st ex q2 excl4).permanentEstablishmentExists = some true) :
    (mkPremisesResult tk st ex q2 excl4).permanentEstablishmentForm = .fixedBaseIndividual := by
  unfold mkPremisesResult at hpe ⊢
  simp only at hpe
  rw [hpe, hind]
  rfl

private theorem mkConstructionResult_individual (tk : Art8TaxpayerKind) (st : Art8ConstructionStatus)
    (ex : Option Bool) (totOpt linkOpt : Option Nat) (bndOpt : Option Core.Date) (lacksOpt : Option Bool)
    (hind : tk = .individual)
    (hpe : (mkConstructionResult tk st ex totOpt linkOpt bndOpt lacksOpt).permanentEstablishmentExists = some true) :
    (mkConstructionResult tk st ex totOpt linkOpt bndOpt lacksOpt).permanentEstablishmentForm = .fixedBaseIndividual := by
  unfold mkConstructionResult at hpe ⊢
  simp only at hpe
  rw [hpe, hind]
  rfl

private theorem mkAgentResult_individual (tk : Art8TaxpayerKind) (st : Art8AgentStatus)
    (ex l213 indOpt aOpt bOpt : Option Bool) (hind : tk = .individual)
    (hpe : (mkAgentResult tk st ex l213 indOpt aOpt bOpt).permanentEstablishmentExists = some true) :
    (mkAgentResult tk st ex l213 indOpt aOpt bOpt).permanentEstablishmentForm = .fixedBaseIndividual := by
  unfold mkAgentResult at hpe ⊢
  simp only at hpe
  rw [hpe, hind]
  rfl

/-- Art. 8(8) sentence 2: Any service performed outside Romanian territory is exempt from registration. -/
theorem art8_contract_registration_outside_romania_exempt (f : Art8ContractRegistrationFacts)
    (hout : f.performedInRomania = some false) :
    (evalArt8ContractRegistrationDuty f).registrationRequired = some false := by
  unfold evalArt8ContractRegistrationDuty
  dsimp only
  split
  · rfl
  · split
    · rfl
    · simp [hout]

/-- Universal Law 213/2026 actor-separation invariant (Change 5): `concludedWithoutActiveNegotiation = true`
    NEVER turns an explicit denial of Romanian exercise (`exercisesContractingAuthorityInRomania = some false`)
    into a contracting-authority PE when `negotiatesAllElementsInRomaniaSignedAbroad = false` and
    `habituallyPlaysPrincipalRoleRoutineNoMod = false`! -/
theorem art8_2027_no_negotiation_never_infers_ro_exercise (f : Art8AgentFacts)
    (hex : f.exercisesContractingAuthorityInRomania = some false)
    (hneg : f.negotiatesAllElementsInRomaniaSignedAbroad = false)
    (hprinc : f.habituallyPlaysPrincipalRoleRoutineNoMod = false) :
    evalArt8s5LimbA true f = .notMetScopeOrConduct := by
  unfold evalArt8s5LimbA
  simp only [hex, hneg, hprinc, Bool.and_false, ↓reduceIte]
  by_cases hs : (!f.contractScope != Art8AgentContractScope.noQualifyingContract) = true
  · simp [hs]
  · simp only [hs]
    cases f.isAuthorizedToConcludeContracts with
    | none => simp
    | some b => cases b <;> simp

/-- Kernel-verified regressions for EVERY finding (Changes 1-7) in `Art8`. -/
theorem art8_review_checks_and_examples :
    let mkC (tk : Art8TaxpayerKind) (s e : Core.Date) (links : List DateSpan) (asOf : Option Core.Date := none) :=
      evalArt8ConstructionSitePermanentEstablishment {
        taxpayerKind := tk, activityKind := .constructionSite, excludedByArt8s4 := false,
        startDateEvidence := .contractStartDate, mainStartDate := some s, mainEndDate := some e,
        linkedContracts := links, asOfDate := asOf
      }
    -- Change 1: Start 2026-01-15, end Jul 14/15/16 -> Jul 15 is disputed boundary.
    (mkC .legalEntity ⟨2026, 1, 15⟩ ⟨2026, 7, 14⟩ []).permanentEstablishmentExists = some false ∧
    (mkC .legalEntity ⟨2026, 1, 15⟩ ⟨2026, 7, 15⟩ []).status = .disputedSixMonthAnniversaryBoundary ∧
    (mkC .legalEntity ⟨2026, 1, 15⟩ ⟨2026, 7, 15⟩ []).permanentEstablishmentExists = none ∧
    (mkC .legalEntity ⟨2026, 1, 15⟩ ⟨2026, 7, 16⟩ []).permanentEstablishmentExists = some true ∧
    -- Change 2: PreBase, Duplicate, Overlap, DoubleLink all caught!
    (mkC .legalEntity ⟨2026, 10, 1⟩ ⟨2026, 10, 15⟩ [⟨⟨2026, 1, 1⟩, ⟨2026, 8, 31⟩⟩] (some ⟨2026, 9, 1⟩)).status = .invalidLinkedBeforeMainContractStart ∧
    (mkC .legalEntity ⟨2026, 1, 1⟩ ⟨2026, 4, 15⟩ [⟨⟨2026, 1, 1⟩, ⟨2026, 4, 15⟩⟩]).status = .invalidDuplicateContractSpans ∧
    (mkC .legalEntity ⟨2026, 1, 1⟩ ⟨2026, 6, 20⟩ [⟨⟨2026, 6, 1⟩, ⟨2026, 6, 19⟩⟩]).status = .unresolvedOverlappingContractSpans ∧
    (mkC .legalEntity ⟨2026, 1, 1⟩ ⟨2026, 6, 20⟩ [⟨⟨2026, 6, 21⟩, ⟨2026, 6, 27⟩⟩, ⟨⟨2026, 6, 21⟩, ⟨2026, 6, 27⟩⟩]).status = .invalidDuplicateContractSpans ∧
    -- Change 3: Borrowed office without permanence defers (reports Art. 8(2) match separately); false permanence = No PE
    (evalArt8PremisesAndReorganizationPermanentEstablishment {
      taxpayerKind := .legalEntity, premisesKind := .office,
      placeAtDisposalInRomania := some true, hasDegreeOfPermanenceAndRegularity := none,
      enteredArt33Reorganization := none, continuesActivityWithAssetsAndLiabilities := none,
      activityExclusion := .coreOrNonExcludedActivity, goodsOwnedByNonresidentAndSolelyQualifying := none,
      combinationMembers := [], fairEndDate := none, fairSaleDate := none,
      combinationOverallPreparatoryOrAuxiliary := none
    }).status = .needsPermanenceAndRegularityCheck ∧
    (evalArt8PremisesAndReorganizationPermanentEstablishment {
      taxpayerKind := .legalEntity, premisesKind := .office,
      placeAtDisposalInRomania := some true, hasDegreeOfPermanenceAndRegularity := some false,
      enteredArt33Reorganization := none, continuesActivityWithAssetsAndLiabilities := none,
      activityExclusion := .coreOrNonExcludedActivity, goodsOwnedByNonresidentAndSolelyQualifying := none,
      combinationMembers := [], fairEndDate := none, fairSaleDate := none,
      combinationOverallPreparatoryOrAuxiliary := none
    }).status = .noPermanentEstablishmentLacksPermanenceOrRegularity ∧
    -- Change 4: Combined purchasing + fair sale (close Jan 15, 2026): Feb 15 = No, Feb 20 = Yes! Customer goods != excluded!
    (evalArt8PremisesAndReorganizationPermanentEstablishment {
      taxpayerKind := .legalEntity, premisesKind := .office,
      placeAtDisposalInRomania := some true, hasDegreeOfPermanenceAndRegularity := some true,
      enteredArt33Reorganization := none, continuesActivityWithAssetsAndLiabilities := none,
      activityExclusion := .litG_combinationOfLitAToF, goodsOwnedByNonresidentAndSolelyQualifying := some true,
      combinationMembers := [.litE_purchasingOrInformation, .litD_occasionalFairSale],
      fairEndDate := some ⟨2026, 1, 15⟩, fairSaleDate := some ⟨2026, 2, 15⟩,
      combinationOverallPreparatoryOrAuxiliary := some true
    }).permanentEstablishmentExists = some false ∧
    (evalArt8PremisesAndReorganizationPermanentEstablishment {
      taxpayerKind := .legalEntity, premisesKind := .office,
      placeAtDisposalInRomania := some true, hasDegreeOfPermanenceAndRegularity := some true,
      enteredArt33Reorganization := none, continuesActivityWithAssetsAndLiabilities := none,
      activityExclusion := .litG_combinationOfLitAToF, goodsOwnedByNonresidentAndSolelyQualifying := some true,
      combinationMembers := [.litE_purchasingOrInformation, .litD_occasionalFairSale],
      fairEndDate := some ⟨2026, 1, 15⟩, fairSaleDate := some ⟨2026, 2, 20⟩,
      combinationOverallPreparatoryOrAuxiliary := some true
    }).permanentEstablishmentExists = some true ∧
    (evalArt8PremisesAndReorganizationPermanentEstablishment {
      taxpayerKind := .legalEntity, premisesKind := .office,
      placeAtDisposalInRomania := some true, hasDegreeOfPermanenceAndRegularity := some true,
      enteredArt33Reorganization := none, continuesActivityWithAssetsAndLiabilities := none,
      activityExclusion := .litB_stockForStorageOrDisplay, goodsOwnedByNonresidentAndSolelyQualifying := some false,
      combinationMembers := [], fairEndDate := none, fairSaleDate := none,
      combinationOverallPreparatoryOrAuxiliary := none
    }).permanentEstablishmentExists = some true ∧
    -- Change 5 (PostAbroad0): 2027-01-01 authority=true, exercise=false, no negotiation=true -> No PE!
    (evalArt8AgentPermanentEstablishment {
      evalDate := ⟨2027, 1, 1⟩, taxpayerKind := .legalEntity,
      actsInRomaniaOnBehalfOfNonresident := true,
      hasIndependentStatus := some false, actsInOrdinaryCourseOfBusiness := some false,
      actsWhollyOrAlmostWhollyForNonresident := none, nonArmsLengthConditions := none,
      isAuthorizedToConcludeContracts := some true,
      exercisesContractingAuthorityInRomania := some false,
      negotiatesAllElementsInRomaniaSignedAbroad := false,
      concludedWithoutActiveNegotiation := true,
      habituallyPlaysPrincipalRoleRoutineNoMod := false,
      contractScope := .inNameOfNonresident,
      contractActivityExclusion := .notLimitedToArt8s4LitAF,
      goodsOwnedByNonresidentAndSolelyQualifying := none,
      fairEndDate := none, fairSaleDate := none,
      maintainsStockInRomania := some false,
      deliversFromStockInRomaniaOnBehalfOfNonresident := some false
    }).permanentEstablishmentExists = some false ∧
    -- Change 6 (NoAuthFair): qualifying fair sales (close Mar 15, sale Mar 20), no stock, unknown authority/exercise -> No PE immediately!
    (evalArt8AgentPermanentEstablishment {
      evalDate := ⟨2026, 4, 1⟩, taxpayerKind := .legalEntity,
      actsInRomaniaOnBehalfOfNonresident := true,
      hasIndependentStatus := some false, actsInOrdinaryCourseOfBusiness := some false,
      actsWhollyOrAlmostWhollyForNonresident := none, nonArmsLengthConditions := none,
      isAuthorizedToConcludeContracts := none,
      exercisesContractingAuthorityInRomania := none,
      negotiatesAllElementsInRomaniaSignedAbroad := false,
      concludedWithoutActiveNegotiation := false,
      habituallyPlaysPrincipalRoleRoutineNoMod := false,
      contractScope := .inNameOfNonresident,
      contractActivityExclusion := .litD_occasionalFairSale,
      goodsOwnedByNonresidentAndSolelyQualifying := some true,
      fairEndDate := some ⟨2026, 3, 15⟩, fairSaleDate := some ⟨2026, 3, 20⟩,
      maintainsStockInRomania := some false,
      deliversFromStockInRomaniaOnBehalfOfNonresident := some false
    }).status = .noPermanentEstablishmentLimitedToArt8s4LitAF ∧
    -- Final review F1: Missing-target-day anniversary +1 boundaries
    -- (2025-08-31..2026-03-01, 2027-08-31..2028-03-01, 2026-03-31..2026-10-01, clipped as-of & linked)
    (mkC .legalEntity ⟨2025, 8, 31⟩ ⟨2026, 2, 27⟩ []).permanentEstablishmentExists = some false ∧
    (mkC .legalEntity ⟨2025, 8, 31⟩ ⟨2026, 2, 28⟩ []).status = .disputedMissingTargetDayMonthEndBoundary ∧
    (mkC .legalEntity ⟨2025, 8, 31⟩ ⟨2026, 3, 1⟩ []).permanentEstablishmentExists = some true ∧
    (mkC .legalEntity ⟨2027, 8, 31⟩ ⟨2028, 3, 1⟩ []).permanentEstablishmentExists = some true ∧
    (mkC .legalEntity ⟨2026, 3, 31⟩ ⟨2026, 10, 1⟩ []).permanentEstablishmentExists = some true ∧
    (mkC .legalEntity ⟨2025, 8, 31⟩ ⟨2026, 6, 17⟩ [] (some ⟨2026, 3, 1⟩)).permanentEstablishmentExists = some true ∧
    (mkC .legalEntity ⟨2025, 8, 31⟩ ⟨2026, 2, 28⟩ [⟨⟨2026, 3, 1⟩, ⟨2026, 3, 1⟩⟩]).permanentEstablishmentExists = some true ∧
    -- Final review F2: Future-only overlaps do NOT displace determinate as-of answers; elapsed & full overlaps still defer!
    (mkC .legalEntity ⟨2026, 1, 1⟩ ⟨2026, 7, 2⟩ [⟨⟨2026, 8, 1⟩, ⟨2026, 8, 10⟩⟩, ⟨⟨2026, 8, 4⟩, ⟨2026, 8, 11⟩⟩] (some ⟨2026, 7, 2⟩)).permanentEstablishmentExists = some true ∧
    (mkC .legalEntity ⟨2026, 7, 1⟩ ⟨2027, 3, 30⟩ [⟨⟨2026, 7, 10⟩, ⟨2026, 7, 15⟩⟩] (some ⟨2026, 5, 1⟩)).status = .noPermanentEstablishmentNotYetStartedAsOfDate ∧
    (mkC .legalEntity ⟨2026, 1, 1⟩ ⟨2026, 7, 2⟩ [⟨⟨2026, 7, 1⟩, ⟨2026, 7, 10⟩⟩] (some ⟨2026, 7, 2⟩)).status = .unresolvedOverlappingContractSpans ∧
    -- Final review scope note (Change 4): two fair-sale members in combinationMembers cannot silently reuse one date pair!
    (evalArt8PremisesAndReorganizationPermanentEstablishment {
      taxpayerKind := .legalEntity, premisesKind := .office,
      placeAtDisposalInRomania := some true, hasDegreeOfPermanenceAndRegularity := some true,
      enteredArt33Reorganization := none, continuesActivityWithAssetsAndLiabilities := none,
      activityExclusion := .litG_combinationOfLitAToF, goodsOwnedByNonresidentAndSolelyQualifying := some true,
      combinationMembers := [.litE_purchasingOrInformation, .litD_occasionalFairSale, .litD_occasionalFairSale],
      fairEndDate := some ⟨2026, 1, 15⟩, fairSaleDate := some ⟨2026, 2, 15⟩,
      combinationOverallPreparatoryOrAuxiliary := some true
    }).status = .multipleFairSalesRequirePerSaleEvaluation := by
  decide +kernel

theorem art8_missing_facts_examples :
    (evalArt8PremisesAndReorganizationPermanentEstablishment {
      taxpayerKind := .legalEntity, premisesKind := .office,
      placeAtDisposalInRomania := some true, hasDegreeOfPermanenceAndRegularity := none,
      enteredArt33Reorganization := none, continuesActivityWithAssetsAndLiabilities := none,
      activityExclusion := .coreOrNonExcludedActivity, goodsOwnedByNonresidentAndSolelyQualifying := none,
      combinationMembers := [], fairEndDate := none, fairSaleDate := none,
      combinationOverallPreparatoryOrAuxiliary := none
    }).missingFacts = [.inputFact "f_has_degree_of_permanence_and_regularity" []] ∧
    (evalArt8ConstructionSitePermanentEstablishment {
      taxpayerKind := .legalEntity, activityKind := .constructionSite, excludedByArt8s4 := false,
      startDateEvidence := .unverifiedStartDate, mainStartDate := none, mainEndDate := some ⟨2026, 9, 1⟩,
      linkedContracts := [], asOfDate := none
    }).missingFacts = [.inputFact "f_start_date_evidence" [], .inputFact "f_main_start_date" []] ∧
    (evalArt8ControlRelationPermanentEstablishment
      ⟨.legalEntity, .nonresidentControlsCounterparty, .romanianResident, none⟩).missingFacts =
      [.inputFact "f_has_independent_permanent_establishment_ground" []] ∧
    (evalArt8ContractRegistrationDuty
      ⟨.romanianLegalEntity, .foreignLegalEntity, .consultancy, some true, none, none⟩).missingFacts =
      [.inputFact "f_has_written_contract" []] := by
  decide +kernel

end RoFiscal.Articles.Art8
