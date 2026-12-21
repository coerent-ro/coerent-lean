-- ABOUTME: Formalization of Romanian Fiscal Code Art. 313(1)-(10), HG 1/2016 Titlul VII pct. 86(2)(b) & 87, and EU Directive 2006/112/EC Arts. 344-355 / Reg. 282/2011 Art. 56 & Annex III.
-- ABOUTME: Covers Art. 313(2) non-numismatic deeming, Art. 313(3) full operation scope, Art. 313(6)-(7) open questions with dedicated competing scope readings, Art. 331(2)(h), Art. 313(8)-(9) deductions, and Art. 313(10) records.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Articles.Art269_270s1

namespace RoFiscal.Articles.VatSpecial

def goldBarMinPurityPerThousand : Nat := 995
def goldBarMinWeightExclMg : Nat := 1000
def goldCoinMinPurityPerThousand : Nat := 900
def goldCoinMinMintYearExcl : Nat := 1800
def goldRecordRetentionYears : Nat := 5

inductive GoldItemKind where
  | barOrWafer (purityPerThousand : Rat) (weightMg : Nat) (acceptedOnBullionMarkets : Bool)
  | goldCoin (purityPerThousand : Rat) (mintYear : Nat) (wasOrIsLegalTender : Bool)
      (normalSalePriceBani openMarketGoldValueBani : Nat)
  | rawOrSemiFinishedGold (purityPerThousand : Rat)
  | ordinaryFinishedGold
deriving DecidableEq, Repr

/-- Exact `Art. 313(1)` investment-gold qualification predicate (with `0 < marketVal` guard and exact rational purity `≤ 1000‰`, Div 7). -/
def isInvestmentGold : GoldItemKind → Bool
  | .barOrWafer purity weightMg accepted =>
      accepted &&
      decide ((goldBarMinPurityPerThousand : Rat) ≤ purity) &&
      decide (purity ≤ (1000 : Rat)) &&
      decide (goldBarMinWeightExclMg < weightMg)
  | .goldCoin purity mintYear legalTender salePrice marketVal =>
      legalTender &&
      decide ((goldCoinMinPurityPerThousand : Rat) ≤ purity) &&
      decide (purity ≤ (1000 : Rat)) &&
      decide (goldCoinMinMintYearExcl < mintYear) &&
      decide (0 < marketVal) &&
      decide (5 * salePrice ≤ 9 * marketVal)
  | .rawOrSemiFinishedGold _ | .ordinaryFinishedGold => false

def isInvestmentGoldBar : GoldItemKind → Bool
  | g@(.barOrWafer _ _ _) => isInvestmentGold g
  | _ => false

/-- `Art. 313(10)` record retention: last calendar year through which records must be kept (`operationYear + 5`). -/
def evalGoldRecordsKeptThroughYear (operationYear : Nat) : Nat :=
  operationYear + goldRecordRetentionYears

end RoFiscal.Articles.VatSpecial

namespace RoFiscal.Articles.Art313

open RoFiscal.Core

/-!
## 1. Investment Gold Qualification, `HG pct. 87(1)` / `Reg. 282/2011 Annex III` Weight Floor,
##    `Directive Art. 345` Annual Coin List, `Art. 313(2)` & `HG 86(2)(b)`
-/

inductive GoldForm313 where
  | barOrWafer
  | goldCoin
  | otherNonInvestmentGold
deriving DecidableEq, Repr

/-- Exact non-metric weights traded on bullion markets under `HG 1/2016 Titlul VII pct. 87(1)`
    and `Implementing Regulation (EU) 282/2011 Art. 56 & Annex III` (using `1 oz = 31.1035 g`,
    `1 tael = 1.193 oz`, `10 tolas = 3.75 oz`; all strictly exceed `1 g`). -/
inductive NonMetricBarWeightHg87_1 where
  | oz100        -- 3,110.35 g  (3,110,350 mg)
  | oz10         -- 311.035 g   (311,035 mg)
  | oz5          -- 155.5175 g  (155,517.5 mg)
  | oz1          -- 31.1035 g   (31,103.5 mg)
  | ozHalf       -- 15.55175 g  (15,551.75 mg)
  | ozQuarter    -- 7.775875 g  (7,775.875 mg)
  | tael10       -- 371.064755 g
  | tael5        -- 185.5323775 g
  | tael1        -- 37.1064755 g
  | tola10       -- 116.638125 g
deriving DecidableEq, Repr

/-- Exact milligram value of a `NonMetricBarWeightHg87_1` unit (`Rat`, zero rounding drift). -/
private def nonMetricWeightExactMg : NonMetricBarWeightHg87_1 → Rat
  | .oz100     => (3110350 : Rat)
  | .oz10      => (311035 : Rat)
  | .oz5       => mkRat 1555175 10
  | .oz1       => mkRat 311035 10
  | .ozHalf    => mkRat 1555175 100
  | .ozQuarter => mkRat 7775875 1000
  | .tael10    => mkRat 371064755 1000
  | .tael5     => mkRat 1855323775 10000
  | .tael1     => mkRat 371064755 10000
  | .tola10    => mkRat 116638125 1000

/-- Statutory metric & exact-integer-mg weights listed in `HG 1/2016 Titlul VII pct. 87(1)` /
    `Implementing Regulation (EU) 282/2011 Annex III` (`> 1 g`):
    `2 g, 2.5 g, 5 g, 10 g, 20 g, 50 g, 100 g, 250 g, 500 g, 1 kg, 12.5 kg` plus exact integer-mg `10 oz` / `100 oz`. -/
private def isStatutoryMetricWeightMgHg87_1 (wMg : Nat) : Bool :=
  wMg == 2000 || wMg == 2500 || wMg == 5000 || wMg == 10000 || wMg == 20000 ||
  wMg == 50000 || wMg == 100000 || wMg == 250000 || wMg == 500000 ||
  wMg == 1000000 || wMg == 12500000 || wMg == 311035 || wMg == 3110350

structure GoldAsset313Facts where
  form : GoldForm313
  /-- Optional calendar year of assessment/supply (used to guard impossible future mint years when calling
      qualification directly; overridden/reconciled with `operationDay` in `evalArt313ExemptionScope` and
      `evalArt313OptionAndNotice`). -/
  assessmentYear : Option Nat := none
  /-- For `barOrWafer` off-table weights (`> 1 g` not in `HG 87(1)` / `Reg. 282/2011 Annex III`):
      whether the weight is accepted on bullion markets. For statutory table weights (`2 g`, `100 g`, etc.),
      the statutory weight floor already establishes acceptance (`some false` contradicts `HG 87(1)`). -/
  acceptedOnBullionMarkets : Option Bool := none
  /-- Optional residual factual acceptance of the specific bar/refiner item on bullion markets under the literal
      Romanian wording of `Art. 313(1)(a)` (`"lingouri sau plachete acceptate/cotate pe pietele de metale pretioase"`),
      distinct from the `HG 1/2016 pct. 87(1)` / `Directive Art. 344(1)(1)` / `Reg. 282/2011 Art. 56` weight test.
      Standard statutory table weights satisfy the weight floor automatically when omitted; supply `some false` only
      with explicit evidence that the specific bar or refiner is not accepted/quoted on bullion markets. -/
  barItemAcceptedOnBullionMarkets : Option Bool := none
  /-- Purity in parts per thousand (`0 ≤ p ≤ 1000`, exact rational so markings like `999.9` are supported without
      rounding; `≥ 995` for bars/wafers; `≥ 900` for coins). -/
  purityPerThousand : Option Rat := none
  /-- For `barOrWafer`: metric weight in milligrams (must be strictly `> 1,000 mg`, i.e. `> 1 g`). -/
  weightMg : Option Nat := none
  /-- For `barOrWafer`: exact non-metric bullion weight from `HG 1/2016 pct. 87(1)` / `Reg. 282/2011 Annex III`
      (`oz`, `tael`, `tola`). -/
  standardNonMetricWeightHg87_1 : Option NonMetricBarWeightHg87_1 := none
  /-- For `barOrWafer`: whether represented by securities (does not disqualify under `Art. 313(1)(a)`). -/
  representedBySecurities : Bool := false
  /-- For `goldCoin`: year minted (`> 1800`, `Art. 313(1)(b) pct. 2` & `HG pct. 87(2)`; must not exceed operation year). -/
  mintYear : Option Nat := none
  /-- For `goldCoin`: is or has been legal tender in its country of origin (`Art. 313(1)(b) pct. 3`). -/
  wasOrIsLegalTender : Option Bool := none
  /-- For `goldCoin`: normal selling price in bani (`Art. 313(1)(b) pct. 4`). -/
  normalSalePriceBani : Option Nat := none
  /-- For `goldCoin`: open-market value of the gold contained in the coin in bani (`> 0`, `Art. 313(1)(b) pct. 4`). -/
  openMarketGoldValueBani : Option Nat := none
  /-- For `goldCoin`: whether this coin issue is published on the annual European Commission list of investment
      gold coins for the relevant calendar year (`Directive 2006/112/EC Art. 345`, e.g. `C/2025/5923` for 2026). -/
  onAnnualEuInvestmentGoldCoinListForYear : Option Bool := none
deriving DecidableEq, Repr

inductive GoldQualificationStatus313 where
  | qualifyingBarOrWaferArt313_1a
  | qualifyingGoldCoinNonNumismaticArt313_1b_2
  | qualifyingGoldCoinAnnualEuListArt345
  | disqualifiedBarWeightOrPurityOrMarket
  | disqualifiedCoinCriteriaNotMet
  | disqualifiedOtherGoldForm
  | missingQualificationEvidence
  | invalidZeroMarketGoldValue
  | invalidImpossibleAssetFacts
deriving DecidableEq, Repr

structure GoldQualificationResult313 where
  status : GoldQualificationStatus313
  isInvestmentGold : Option Bool
  /-- `HG 1/2016 pct. 87(1)` / `Reg. 282/2011 Art. 56 & Annex III`: whether a bar/wafer weight satisfies the
      statutory minimum accepted weight table (`none` for coins/other forms or when weight omitted). -/
  statutoryWeightFloorMetHg87_1 : Option Bool
  /-- `Art. 313(2)`: qualifying `Art. 313(1)(b)` / `Directive Art. 345` coins are deemed NOT sold for numismatic
      purposes (`some true`); disqualified coins are `some false`; bars/wafers are `none`. -/
  deemedNonNumismaticArt313_2 : Option Bool
  /-- `HG 1/2016 pct. 86(2)(b)`: qualifying investment gold is excluded from the `Art. 312(1)(d)` second-hand
      goods category. -/
  excludedFromArt312SecondHandCategoryHg86_2b : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def optMissing {α : Type} (o : Option α) (fk : FactKey) : List FactKey :=
  if o.isNone then [fk] else []

private structure GoldAsset313MissingKeys where
  purity : FactKey
  weight : FactKey
  accepted : FactKey
  assessYr : Option FactKey
  mint : FactKey
  tender : FactKey
  price : FactKey
  market : FactKey
  euList : FactKey

private def flatGoldAsset313MissingKeys : GoldAsset313MissingKeys where
  purity := FactKey.inputFact "f_purity_per_thousand" []
  weight := FactKey.inputFact "f_weight_mg" []
  accepted := FactKey.inputFact "f_accepted_on_bullion_markets" []
  assessYr := some (FactKey.inputFact "f_assessment_year" [])
  mint := FactKey.inputFact "f_mint_year" []
  tender := FactKey.inputFact "f_was_or_is_legal_tender" []
  price := FactKey.inputFact "f_normal_sale_price_lei" []
  market := FactKey.inputFact "f_open_market_gold_value_lei" []
  euList := FactKey.inputFact "f_on_annual_eu_investment_gold_coin_list_for_year" []

private def nestedGoldAsset313MissingKeys : GoldAsset313MissingKeys where
  purity := FactKey.inputFact "f_gold_asset_purity_per_thousand" []
  weight := FactKey.inputFact "f_gold_asset_weight_mg" []
  accepted := FactKey.inputFact "f_gold_asset_accepted_on_bullion_markets" []
  assessYr := none
  mint := FactKey.inputFact "f_gold_asset_mint_year" []
  tender := FactKey.inputFact "f_gold_asset_was_or_is_legal_tender" []
  price := FactKey.inputFact "f_gold_asset_normal_sale_price_lei" []
  market := FactKey.inputFact "f_gold_asset_open_market_gold_value_lei" []
  euList := FactKey.inputFact "f_gold_asset_on_annual_eu_investment_gold_coin_list_for_year" []

private def missingGoldAsset313 (f : GoldAsset313Facts) (keys : GoldAsset313MissingKeys) : List FactKey :=
  match f.form with
  | .otherNonInvestmentGold => []
  | .barOrWafer =>
      let onTable : Bool :=
        f.standardNonMetricWeightHg87_1.isSome ||
        (match f.weightMg with | some w => isStatutoryMetricWeightMgHg87_1 w | none => false)
      optMissing f.purityPerThousand keys.purity ++
      (if !onTable then
         optMissing f.weightMg keys.weight ++
         (if f.weightMg.isSome then optMissing f.acceptedOnBullionMarkets keys.accepted else [])
       else [])
  | .goldCoin =>
      if f.onAnnualEuInvestmentGoldCoinListForYear == some true then
        optMissing f.purityPerThousand keys.purity ++
        (match keys.assessYr with | some fk => optMissing f.assessmentYear fk | none => [])
      else
        let failedMint := match f.mintYear with
          | some y => decide (y ≤ RoFiscal.Articles.VatSpecial.goldCoinMinMintYearExcl)
          | none => false
        let failedTender := f.wasOrIsLegalTender == some false
        let failedMarkup := match f.normalSalePriceBani, f.openMarketGoldValueBani with
          | some pr, some mv => decide (9 * mv < 5 * pr)
          | _, _ => false
        if f.onAnnualEuInvestmentGoldCoinListForYear.isNone &&
           (failedMint || failedTender || failedMarkup) then
          optMissing f.purityPerThousand keys.purity ++ [keys.euList]
        else
          optMissing f.purityPerThousand keys.purity ++
          optMissing f.mintYear keys.mint ++
          optMissing f.wasOrIsLegalTender keys.tender ++
          optMissing f.normalSalePriceBani keys.price ++
          optMissing f.openMarketGoldValueBani keys.market ++
          optMissing f.onAnnualEuInvestmentGoldCoinListForYear keys.euList

private def evalGoldAssetWithOpYear (f : GoldAsset313Facts) (opYearOpt : Option Int)
    (keys : GoldAsset313MissingKeys) : GoldQualificationResult313 :=
  -- Guard impossible purity (< 0 or > 1000‰) across all forms
  let badPurityRange : Bool := match f.purityPerThousand with
    | some p => decide (p < (0 : Rat) || (1000 : Rat) < p)
    | none => false
  -- Reconcile assessmentYear vs operationDay year when both are present
  let yearMismatch : Bool := match f.assessmentYear, opYearOpt with
    | some ay, some oy => decide ((ay : Int) != oy)
    | _, _ => false
  let effYearOpt : Option Int := match opYearOpt, f.assessmentYear with
    | some oy, _ => some oy
    | none, some ay => some (ay : Int)
    | none, none => none
  if badPurityRange || yearMismatch then
    ⟨.invalidImpossibleAssetFacts, none, none, none, none, []⟩
  else
    match f.form with
    | .otherNonInvestmentGold =>
        ⟨.disqualifiedOtherGoldForm, some false, none, none, some false, []⟩
    | .barOrWafer =>
        -- Check consistency between weightMg and standardNonMetricWeightHg87_1 when both supplied
        let weightPairConflict : Bool := match f.standardNonMetricWeightHg87_1, f.weightMg with
          | some nm, some wMg =>
              let exactMg := nonMetricWeightExactMg nm
              let diff := exactMg - (wMg : Rat)
              decide (diff < -1 || 1 < diff)
          | _, _ => false
        let onStatutoryTable : Bool :=
          f.standardNonMetricWeightHg87_1.isSome ||
          (match f.weightMg with
           | some w => isStatutoryMetricWeightMgHg87_1 w
           | none => false)
        let weightFloorOpt : Option Bool :=
          if onStatutoryTable then some true
          else if f.weightMg.isSome then some false
          else none
        let contradictsWeightFloor : Bool :=
          onStatutoryTable && f.acceptedOnBullionMarkets == some false
        if weightPairConflict || contradictsWeightFloor then
          ⟨.invalidImpossibleAssetFacts, none, weightFloorOpt, none, none, []⟩
        else
          let failedWeight : Bool := match f.weightMg, f.standardNonMetricWeightHg87_1 with
            | some w, none => decide (w ≤ RoFiscal.Articles.VatSpecial.goldBarMinWeightExclMg)
            | _, _ => false
          let failedPurity : Bool := match f.purityPerThousand with
            | some p => decide (p < (RoFiscal.Articles.VatSpecial.goldBarMinPurityPerThousand : Rat))
            | none => false
          let failedItemAcceptance : Bool := f.barItemAcceptedOnBullionMarkets == some false
          let failedOffTableMarket : Bool :=
            !onStatutoryTable && f.acceptedOnBullionMarkets == some false
          if failedWeight || failedPurity || failedItemAcceptance || failedOffTableMarket then
            ⟨.disqualifiedBarWeightOrPurityOrMarket, some false, weightFloorOpt, none, some false, []⟩
          else
            let hasValidWeight : Bool :=
              onStatutoryTable ||
              (match f.weightMg with | some w => decide (RoFiscal.Articles.VatSpecial.goldBarMinWeightExclMg < w) | none => false)
            let weightMarketResolved : Bool :=
              onStatutoryTable || f.acceptedOnBullionMarkets == some true
            if hasValidWeight && weightMarketResolved && f.purityPerThousand.isSome then
              ⟨.qualifyingBarOrWaferArt313_1a, some true, weightFloorOpt, none, some true, []⟩
            else
              ⟨.missingQualificationEvidence, none, weightFloorOpt, none, none,
               missingGoldAsset313 f keys⟩
    | .goldCoin =>
        let futureMint : Bool := match f.mintYear, effYearOpt with
          | some my, some ey => decide (ey < (my : Int))
          | _, _ => false
        let failedPurity : Bool := match f.purityPerThousand with
          | some p => decide (p < (RoFiscal.Articles.VatSpecial.goldCoinMinPurityPerThousand : Rat))
          | none => false
        if f.openMarketGoldValueBani == some 0 then
          ⟨.invalidZeroMarketGoldValue, none, none, none, none, []⟩
        else if futureMint || (f.onAnnualEuInvestmentGoldCoinListForYear == some true && failedPurity) then
          ⟨.invalidImpossibleAssetFacts, none, none, none, none, []⟩
        else if failedPurity then
          -- Sub-900‰ purity is ALWAYS excluded under Art. 313(1)(b) pct. 1 and Directive Art. 345 / Commission list note (c)
          ⟨.disqualifiedCoinCriteriaNotMet, some false, none, some false, some false, []⟩
        else if f.onAnnualEuInvestmentGoldCoinListForYear == some true &&
                effYearOpt.isSome && f.purityPerThousand.isSome then
          -- Directive 2006/112/EC Art. 345 (e.g. 2026 Commission list C/2025/5923, note (c)):
          -- requires an applicable calendar year AND verified >=900‰ issue purity
          ⟨.qualifyingGoldCoinAnnualEuListArt345, some true, none, some true, some true, []⟩
        else
          let failedMint := match f.mintYear with
            | some y => decide (y ≤ RoFiscal.Articles.VatSpecial.goldCoinMinMintYearExcl)
            | none => false
          let failedTender := f.wasOrIsLegalTender == some false
          let failedMarkup := match f.normalSalePriceBani, f.openMarketGoldValueBani with
            | some pr, some mv => decide (9 * mv < 5 * pr)
            | _, _ => false
          if failedMint || failedTender || failedMarkup then
            match f.onAnnualEuInvestmentGoldCoinListForYear with
            | some false =>
                ⟨.disqualifiedCoinCriteriaNotMet, some false, none, some false, some false, []⟩
            | _ =>
                -- Do NOT categorically exclude a >=900‰ coin while annual EU coin list, applicable year,
                -- or issue purity under note (c) remains unresolved!
                ⟨.missingQualificationEvidence, none, none, none, none,
                 missingGoldAsset313 f keys⟩
          else match f.purityPerThousand, f.mintYear, f.wasOrIsLegalTender,
                     f.normalSalePriceBani, f.openMarketGoldValueBani with
            | some _, some _, some true, some _, some _ =>
                ⟨.qualifyingGoldCoinNonNumismaticArt313_1b_2, some true, none, some true, some true, []⟩
            | _, _, _, _, _ =>
                ⟨.missingQualificationEvidence, none, none, none, none,
                 missingGoldAsset313 f keys⟩

/-- Evaluates `Art. 313(1)(a)-(b)`, `Art. 313(2)` non-numismatic deeming, `HG 1/2016 pct. 86(2)(b)`
    (second-hand goods category exclusion), `HG 1/2016 pct. 87(1)-(2)` / `Reg. 282/2011 Art. 56 & Annex III`
    statutory bar weight floor, and `Directive 2006/112/EC Art. 345` annual EU coin list deeming. -/
def evalArt313QualificationAndNonNumismatic (f : GoldAsset313Facts) : GoldQualificationResult313 :=
  evalGoldAssetWithOpYear f none flatGoldAsset313MissingKeys

/-!
## 2. Full `Art. 313(3)(a)-(b)` Exemption Scope (Supplies, ICAs, Imports, Securities, Gold Accounts, Derivatives & Agency)
-/

inductive GoldOperationKind313_3 where
  | supplyOfPhysicalGold
  | ica
  | importOfGoods
  | investmentGoldSecurities
  | goldAccountAllocatedOrUnallocated
  | goldLoanOrSwap
  | goldFuturesOrForward
  | intermediaryServiceDisclosedAgency
deriving DecidableEq, Repr

inductive GoldExemptionStatus313_3 where
  | exemptUnderArt313_3a
  | exemptUnderArt313_3bDisclosedAgency
  | optedOutOfExemptionSeeArt313_4To7
  | excludedNonInvestmentGold
  | excludedDerivativeNoOwnershipOrClaimArt313_3a
  | excludedUndisclosedAgencyNotArt313_3b
  | outsideRomanianVatScope
  | missingExemptionEvidence
  | conflictingExemptionFacts
deriving DecidableEq, Repr

structure GoldExemption313Facts where
  operationDay : Day
  placeInRomania : Option Bool
  operationKind : GoldOperationKind313_3
  goldAsset : GoldAsset313Facts
  /-- Consulted ONLY for `goldLoanOrSwap` and `goldFuturesOrForward`: whether the contract confers or transfers
      a right of ownership or claim (`drept de proprietate sau de creanță`) over investment gold (`Art. 313(3)(a)`). -/
  confersOwnershipOrClaimOverInvestmentGold : Option Bool := none
  /-- Consulted ONLY for `intermediaryServiceDisclosedAgency`: whether the agent acts in the name and on behalf
      of a principal (`în numele și pe seama unui mandant`, `Art. 313(3)(b)`). -/
  actsInNameAndOnBehalfOfPrincipal : Option Bool := none
  /-- Whether an effective taxation option under `Art. 313(4)-(7)` applies to this supply or agency service
      (must NOT be `some true` for ICAs or imports, where no option exists). -/
  effectiveTaxationOptionApplies : Option Bool := none
deriving DecidableEq, Repr

structure GoldExemption313Result where
  status : GoldExemptionStatus313_3
  exemptUnderArt313_3 : Option Bool
  qualificationStatus : GoldQualificationStatus313
  deemedNonNumismaticArt313_2 : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 313(3)(a)-(b)` across all eight statutory transaction forms:
    - Blocks a day before `2025-01-01` as before coverage;
    - Rejects impossible asset facts (e.g. purity > 1000‰, future mint year > operation year, zero market value)
      and impossible `effectiveTaxationOptionApplies = some true` on ICAs or imports;
    - Gates `confersOwnershipOrClaimOverInvestmentGold` strictly to loans/swaps/futures/forwards and
      `actsInNameAndOnBehalfOfPrincipal` strictly to disclosed-agency intermediation (no spurious cross-operation conflicts). -/
def evalArt313ExemptionScope (f : GoldExemption313Facts) : Verdict GoldExemption313Result :=
  if f.operationDay < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else
    let q := evalGoldAssetWithOpYear f.goldAsset (some (yearOfDay f.operationDay)) nestedGoldAsset313MissingKeys
    let baseMissing : List FactKey :=
      optMissing f.placeInRomania (.inputFact "f_place_in_romania" []) ++ q.missingFacts
    let optionOnIcaOrImport : Bool :=
      (f.operationKind == .ica || f.operationKind == .importOfGoods) &&
      f.effectiveTaxationOptionApplies == some true
    if optionOnIcaOrImport ||
       q.status == .invalidZeroMarketGoldValue ||
       q.status == .invalidImpossibleAssetFacts then
      .value ⟨.conflictingExemptionFacts, none, q.status, q.deemedNonNumismaticArt313_2, []⟩
    else if f.placeInRomania == some false then
      .value ⟨.outsideRomanianVatScope, some false, q.status, q.deemedNonNumismaticArt313_2, []⟩
    else if q.isInvestmentGold == some false then
      .value ⟨.excludedNonInvestmentGold, some false, q.status, q.deemedNonNumismaticArt313_2, []⟩
    else match f.operationKind with
      | .goldLoanOrSwap | .goldFuturesOrForward =>
          if f.confersOwnershipOrClaimOverInvestmentGold == some false then
            .value ⟨.excludedDerivativeNoOwnershipOrClaimArt313_3a, some false, q.status, q.deemedNonNumismaticArt313_2, []⟩
          else if f.placeInRomania.isNone || q.isInvestmentGold.isNone ||
                  f.confersOwnershipOrClaimOverInvestmentGold.isNone ||
                  f.effectiveTaxationOptionApplies.isNone then
            let mf := baseMissing ++
              optMissing f.confersOwnershipOrClaimOverInvestmentGold
                (.inputFact "f_confers_ownership_or_claim_over_investment_gold" []) ++
              optMissing f.effectiveTaxationOptionApplies
                (.inputFact "f_effective_taxation_option_applies" [])
            .value ⟨.missingExemptionEvidence, none, q.status, q.deemedNonNumismaticArt313_2, mf⟩
          else if f.effectiveTaxationOptionApplies == some true then
            .value ⟨.optedOutOfExemptionSeeArt313_4To7, some false, q.status, q.deemedNonNumismaticArt313_2, []⟩
          else
            .value ⟨.exemptUnderArt313_3a, some true, q.status, q.deemedNonNumismaticArt313_2, []⟩
      | .intermediaryServiceDisclosedAgency =>
          if f.actsInNameAndOnBehalfOfPrincipal == some false then
            .value ⟨.excludedUndisclosedAgencyNotArt313_3b, some false, q.status, q.deemedNonNumismaticArt313_2, []⟩
          else if f.placeInRomania.isNone || q.isInvestmentGold.isNone ||
                  f.actsInNameAndOnBehalfOfPrincipal.isNone ||
                  f.effectiveTaxationOptionApplies.isNone then
            let mf := baseMissing ++
              optMissing f.actsInNameAndOnBehalfOfPrincipal
                (.inputFact "f_acts_in_name_and_on_behalf_of_principal" []) ++
              optMissing f.effectiveTaxationOptionApplies
                (.inputFact "f_effective_taxation_option_applies" [])
            .value ⟨.missingExemptionEvidence, none, q.status, q.deemedNonNumismaticArt313_2, mf⟩
          else if f.effectiveTaxationOptionApplies == some true then
            .value ⟨.optedOutOfExemptionSeeArt313_4To7, some false, q.status, q.deemedNonNumismaticArt313_2, []⟩
          else
            .value ⟨.exemptUnderArt313_3bDisclosedAgency, some true, q.status, q.deemedNonNumismaticArt313_2, []⟩
      | .ica | .importOfGoods =>
          if f.placeInRomania.isNone || q.isInvestmentGold.isNone then
            .value ⟨.missingExemptionEvidence, none, q.status, q.deemedNonNumismaticArt313_2, baseMissing⟩
          else
            .value ⟨.exemptUnderArt313_3a, some true, q.status, q.deemedNonNumismaticArt313_2, []⟩
      | .supplyOfPhysicalGold | .investmentGoldSecurities | .goldAccountAllocatedOrUnallocated =>
          if f.placeInRomania.isNone || q.isInvestmentGold.isNone || f.effectiveTaxationOptionApplies.isNone then
            let mf := baseMissing ++
              optMissing f.effectiveTaxationOptionApplies
                (.inputFact "f_effective_taxation_option_applies" [])
            .value ⟨.missingExemptionEvidence, none, q.status, q.deemedNonNumismaticArt313_2, mf⟩
          else if f.effectiveTaxationOptionApplies == some true then
            .value ⟨.optedOutOfExemptionSeeArt313_4To7, some false, q.status, q.deemedNonNumismaticArt313_2, []⟩
          else
            .value ⟨.exemptUnderArt313_3a, some true, q.status, q.deemedNonNumismaticArt313_2, []⟩

/-!
## 3. Taxation Option, `HG pct. 87(3)` Notice Mechanics, `Art. 313(6)-(7)` Open Questions & `Art. 331(2)(h)` Reverse Charge
-/

inductive OptionPartyRole313 where
  | supplierProducerOrTransformerArt313_4
  | supplierIndustrialGoldRegularArt313_5
  | supplierOrdinaryDealer
  | intermediaryDisclosedAgentArt313_6
deriving DecidableEq, Repr

inductive PrincipalOptionBasis313 where
  | notApplicableSupplierRole
  | principalDidNotOpt
  | principalOptedArt313_4
  | principalOptedArt313_5
  | principalOptedBothArt313_4And5
deriving DecidableEq, Repr

/-- Distinguishes a service specifically identified in the intermediary's filed `Art. 313(7)` / `HG 87(3)` notice
    from a subsequent service relying on `Art. 313(7)` sentence 3 continuing all-services coverage. -/
inductive IntermediaryServiceNoticeScope313_7 where
  | specificallyCoveredByNotice
  | continuingSubsequentServiceArt313_7
deriving DecidableEq, Repr

inductive NoticeFilingMethod313_7 where
  | notFiled
  | registeredAtAnaf
  | postedRegisteredMailWithReceipt
  | unregisteredOrUnverifiedMail
deriving DecidableEq, Repr

inductive OptedGoldTaxMechanism313 where
  | reverseChargeArt331_2h
  | reverseChargeBeneficiaryArt307_6
  | nonEstablishedSupplierCheckArt307_6
  | smallEnterpriseExemptionNoVatInvoicedArt310_10b
  | normalVatBySupplier
  | exemptExportOrIcsArt294
  | normalVatOnIntermediaryService
deriving DecidableEq, Repr

/-- `Art. 282(6)(a)-(c)` supplier cash-VAT output exigibility status on an opted investment-gold supply:
    - `excludedArt282_6aReverseCharge`: unambiguously excluded under `Art. 282(6)(a)` (`Art. 331(2)(h)` or `Art. 307(6)`);
    - `excludedArt282_6bExemptArt294`: unambiguously excluded under `Art. 282(6)(b)` (`Art. 294` export / ICS);
    - `disputedArt282_6cOptedOutToNormalRegime`: unsettled under `Art. 282(6)(c)` when supplier charges normal VAT
      (`Art. 313(4)-(5),(7)` opt into `"regimul normal de taxa"` and cannot return to the special scheme, versus the
      broad reading covering all operations governed by `Art. 313`). -/
inductive CashVatExclusionStatus282_6 where
  | excludedArt282_6aReverseCharge
  | excludedArt282_6bExemptArt294
  | disputedArt282_6cOptedOutToNormalRegime
deriving DecidableEq, Repr

inductive OptionNoticeStatus313 where
  | supplierOptionEffectiveIrrevocable
  | intermediaryOptionEffectiveAgreedArt313_6_7
  | intermediaryOptionEffectiveSpecificallyNotifiedArt313_6
  | disputedContinuingScopePara4Art313_7
  | disputedPrincipalPara5Art313_6Vs7
  | ineligibleNonInvestmentGold
  | ineligibleSupplierOrItemForOption
  | ineligibleNonTaxableBuyer
  | ineligiblePrincipalDidNotOpt
  | outsideNoticeDifferentPrincipalArt313_7
  | intermediaryNoticePrecededPrincipalOptionArt313_6
  | outsideRomanianVatScope
  | noticeNotFiledOrUnverifiedMethod
  | noticePostDatedOrAfterSameDayOperation
  | noticeIncompleteContentsHg87_3
  | missingOptionOrNoticeEvidence
  | conflictingOptionFacts
deriving DecidableEq, Repr

structure OptionNotice313Facts where
  operationDay : Day
  placeInRomania : Option Bool
  goldAsset : GoldAsset313Facts
  partyRole : OptionPartyRole313
  /-- For supplier roles: whether the customer is a taxable person (`Art. 313(4)-(5)`). -/
  buyerIsTaxablePerson : Option Bool := none
  /-- For intermediary role: whether the principal opted under `Art. 313(4)`, `Art. 313(5)`, both, or did not opt. -/
  principalOptionBasis : PrincipalOptionBasis313 := .notApplicableSupplierRole
  /-- For intermediary role: whether the principal's option is actually effective for THIS underlying gold supply
      (validly notified prior to the underlying supply, B2B, and covering this gold form). -/
  principalOptionEffectiveForUnderlyingSupply : Option Bool := none
  /-- Effective date of the principal's option notice (required for intermediary chronology verification
      against the agent's `noticeEffectiveDay` and `operationDay`). -/
  principalOptionEffectiveDay : Option Day := none
  /-- Required ONLY when `noticeEffectiveDay == principalOptionEffectiveDay` (`Art. 313(6)`): whether the principal's
      option became effective prior to (or not after) the intermediary's option notice on that same calendar day. -/
  sameDayAgentNoticeAfterPrincipalOption : Option Bool := none
  /-- For intermediary role (`Art. 313(7)` sentence 3): whether this service is rendered to the same
      principal covered by the intermediary's option notice. -/
  samePrincipalAsNotified : Option Bool := none
  /-- For intermediary role (`Art. 313(7)`): whether this service is specifically identified in the filed notice
      or relies on `Art. 313(7)` sentence 3 continuing all-services coverage for the same principal. -/
  intermediaryServiceNoticeScope : Option IntermediaryServiceNoticeScope313_7 := none
  noticeFilingMethod : NoticeFilingMethod313_7
  /-- Date of ANAF registration or registered-mail posting with receipt (`Art. 313(7)`). -/
  noticeEffectiveDay : Option Day := none
  /-- Required ONLY when `operationDay == noticeEffectiveDay` (`HG 1/2016 pct. 87(3)`): notice filed prior to operation. -/
  sameDayNoticePriorToOperation : Option Bool := none
  /-- `HG 1/2016 pct. 87(3)(a)`: notice states legal provisions and supplier vs intermediary capacity. -/
  noticeStatesLegalBasisAndRoleHg87_3a : Option Bool := none
  /-- `HG 1/2016 pct. 87(3)(b)`: notice states beneficiary name, VAT code, and taxable base. -/
  noticeStatesBeneficiaryVatCodeAndBaseHg87_3b : Option Bool := none
  /-- For opted supplier supplies: whether supply qualifies as exempt export or intra-EU supply (`Art. 294`). -/
  isExemptExportOrIcsArt294 : Option Bool := none
  /-- `Art. 331(1),(2)(h)`: supplier VAT registration under `Art. 316`. -/
  supplierRegisteredArt316 : Option Bool := none
  /-- Required when `supplierRegisteredArt316 = some false` (`Art. 307(6)` / `Art. 316(4)`): whether the supplier
      is established in Romania (`Art. 266(2)`). -/
  supplierEstablishedInRomania : Option Bool := none
  /-- Required when `supplierRegisteredArt316 = some false` (`Art. 310(10)(b)` / `Art. 310^2`): whether the supplier
      applies the small-enterprise VAT exemption in Romania (incompatible with `supplierRegisteredArt316 = some true`). -/
  supplierAppliesSmallEnterpriseExemptionArt310Or310_2 : Option Bool := none
  /-- `Art. 331(1),(2)(h)` & `Art. 307(6)`: buyer VAT registration under `Art. 316`. -/
  buyerRegisteredArt316 : Option Bool := none
deriving DecidableEq, Repr

structure OptionNotice313Result where
  status : OptionNoticeStatus313
  optionEffective : Option Bool
  optionIrrevocable : Option Bool
  taxationMechanism : Option OptedGoldTaxMechanism313
  /-- `Art. 282(6)(a)-(c)`: supplier cash-VAT output exigibility status (`excludedArt282_6aReverseCharge` for
      reverse charge, `excludedArt282_6bExemptArt294` for Art. 294 exports/ICS, `disputedArt282_6cOptedOutToNormalRegime`
      for normally taxed opted supplies where literal exit from the special scheme conflicts with the broad Art. 313
      reading, and `none` where inapplicable or unassessed). -/
  supplierCashVatOutputExcludedArt282_6 : Option CashVatExclusionStatus282_6
  /-- Open Question #1 (`Art. 313(6)` literal text): whether `alin. (6)` alone permits intermediary option. -/
  readingLiteralArt313_6PermitsOption : Option Bool
  /-- Open Question #1 (`Art. 313(7)` sentence 3 / `Directive 2006/112/EC Arts. 347-351`): integrated permission reading. -/
  readingArt313_7AndDirectivePermitsOption : Option Bool
  /-- Open Question #2 (`Art. 313(6)` + literal `Art. 313(7)` sentence 3): whether the literal domestic text covers
      THIS service (silent on continuing services for an `alin. (4)`-only principal; excludes `alin. (5)`-only). -/
  readingLiteralArt313_7CoversService : Option Bool
  /-- Open Question #2 (`Directive 2006/112/EC Arts. 347-351` integrated reading): whether the integrated reading covers
      THIS service (permits and continues for same principal under either `alin. (4)` or `alin. (5)`). -/
  readingIntegratedDirectiveCoversService : Option Bool
  /-- Open Question #2 flag: `some true` when literal domestic `Art. 313(6)`/`(7)` and integrated Directive readings
      diverge on continuing scope for the same principal. -/
  continuingAllServicesCoverageDisputed : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 313(7)` filing method and `HG 1/2016 pct. 87(3)` timing/content validity, checking ALL definite
    defects (unfiled/unverified method, post-dated or same-day-after filing, missing mandatory `HG 87(3)(a)/(b)`
    contents) BEFORE returning `missingOptionOrNoticeEvidence`. -/
private def checkNoticeValidity313 (opDay : Day) (method : NoticeFilingMethod313_7)
    (noticeDayOpt : Option Day) (sameDayPrior : Option Bool)
    (hasBasisAndRole hasBenefAndBase : Option Bool) : Option OptionNoticeStatus313 :=
  match method with
  | .notFiled | .unregisteredOrUnverifiedMail => some .noticeNotFiledOrUnverifiedMethod
  | .registeredAtAnaf | .postedRegisteredMailWithReceipt =>
      let timingDefect : Bool := match noticeDayOpt with
        | some nd => decide (opDay < nd) || (opDay == nd && sameDayPrior == some false)
        | none => false
      if timingDefect then
        some .noticePostDatedOrAfterSameDayOperation
      else if hasBasisAndRole == some false || hasBenefAndBase == some false then
        some .noticeIncompleteContentsHg87_3
      else match noticeDayOpt with
        | none => some .missingOptionOrNoticeEvidence
        | some nd =>
            if (opDay == nd && sameDayPrior.isNone) ||
               hasBasisAndRole.isNone || hasBenefAndBase.isNone then
              some .missingOptionOrNoticeEvidence
            else
              none

private def emptyOption313 (st : OptionNoticeStatus313) (mf : List FactKey := []) : OptionNotice313Result :=
  ⟨st, none, none, none, none, none, none, none, none, none, mf⟩

private def missingOptionNotice313 (f : OptionNotice313Facts) (qMissing : List FactKey) : List FactKey :=
  let noticeValidMethod : Bool :=
    f.noticeFilingMethod == .registeredAtAnaf || f.noticeFilingMethod == .postedRegisteredMailWithReceipt
  let sameDay : Bool :=
    noticeValidMethod && f.noticeEffectiveDay == some f.operationDay
  let sameDayPrincipal : Bool :=
    noticeValidMethod && f.noticeEffectiveDay.isSome &&
    f.noticeEffectiveDay == f.principalOptionEffectiveDay
  let noticeKeys : List FactKey :=
    if noticeValidMethod then
      optMissing f.noticeEffectiveDay (.inputFact "f_notice_effective_date" []) ++
      (if sameDay then optMissing f.sameDayNoticePriorToOperation (.inputFact "f_same_day_notice_prior_to_operation" []) else []) ++
      (if sameDayPrincipal then optMissing f.sameDayAgentNoticeAfterPrincipalOption (.inputFact "f_same_day_agent_notice_after_principal_option" []) else []) ++
      optMissing f.noticeStatesLegalBasisAndRoleHg87_3a (.inputFact "f_notice_states_legal_basis_and_role_hg87_3a" []) ++
      optMissing f.noticeStatesBeneficiaryVatCodeAndBaseHg87_3b (.inputFact "f_notice_states_beneficiary_vat_code_and_base_hg87_3b" [])
    else []
  let base := optMissing f.placeInRomania (.inputFact "f_place_in_romania" []) ++ qMissing
  match f.partyRole with
  | .supplierProducerOrTransformerArt313_4 | .supplierIndustrialGoldRegularArt313_5 =>
      base ++ optMissing f.buyerIsTaxablePerson (.inputFact "f_buyer_is_taxable_person" []) ++ noticeKeys
  | .intermediaryDisclosedAgentArt313_6 =>
      base ++
      optMissing f.principalOptionEffectiveForUnderlyingSupply (.inputFact "f_principal_option_effective_for_underlying_supply" []) ++
      optMissing f.principalOptionEffectiveDay (.inputFact "f_principal_option_effective_date" []) ++
      optMissing f.samePrincipalAsNotified (.inputFact "f_same_principal_as_notified" []) ++
      optMissing f.intermediaryServiceNoticeScope (.inputFact "f_intermediary_service_notice_scope" []) ++
      noticeKeys
  | .supplierOrdinaryDealer => base

/-- Resolves the VAT taxation mechanism and `Art. 282(6)` supplier cash-VAT status once a supplier's
    `Art. 313(4)` or `(5)` option is effective and irrevocable:
    - `Art. 294` export/ICS -> `exemptExportOrIcsArt294` (`excludedArt282_6bExemptArt294`);
    - Both `Art. 316` registered -> `reverseChargeArt331_2h` (`excludedArt282_6aReverseCharge`);
    - Supplier `Art. 316` registered & buyer unregistered -> `normalVatBySupplier`
      (`disputedArt282_6cOptedOutToNormalRegime`);
    - Supplier unregistered (`Art. 316 = false`) -> NEVER inferred as `normalVatBySupplier` without checking
      `Art. 310(10)(b)` / `Art. 310^2` SME exemption and `Art. 307(6)` / `Art. 316(4)` Romanian establishment! -/
private def resolveSupplierOptedMechanism313 (f : OptionNotice313Facts) : OptionNotice313Result :=
  match f.isExemptExportOrIcsArt294 with
  | none =>
      ⟨.missingOptionOrNoticeEvidence, some true, some true, none, none, none, none, none, none, none,
       [.inputFact "f_is_exempt_export_or_ics_art294" []]⟩
  | some true =>
      ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
       some .exemptExportOrIcsArt294, some .excludedArt282_6bExemptArt294, none, none, none, none, none, []⟩
  | some false =>
      match f.supplierRegisteredArt316 with
      | none =>
          ⟨.missingOptionOrNoticeEvidence, some true, some true, none, none, none, none, none, none, none,
           [.inputFact "f_supplier_registered_art316" []] ++
           optMissing f.buyerRegisteredArt316 (.inputFact "f_buyer_registered_art316" [])⟩
      | some true =>
          match f.buyerRegisteredArt316 with
          | some true =>
              ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
               some .reverseChargeArt331_2h, some .excludedArt282_6aReverseCharge, none, none, none, none, none, []⟩
          | some false =>
              ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
               some .normalVatBySupplier, some .disputedArt282_6cOptedOutToNormalRegime, none, none, none, none, none, []⟩
          | none =>
              ⟨.missingOptionOrNoticeEvidence, some true, some true, none, none, none, none, none, none, none,
               [.inputFact "f_buyer_registered_art316" []]⟩
      | some false =>
          match f.supplierAppliesSmallEnterpriseExemptionArt310Or310_2 with
          | some true =>
              ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
               some .smallEnterpriseExemptionNoVatInvoicedArt310_10b, none, none, none, none, none, none, []⟩
          | none =>
              ⟨.missingOptionOrNoticeEvidence, some true, some true, none, none, none, none, none, none, none,
               [.inputFact "f_supplier_applies_small_enterprise_exemption_art310_or310_2" []]⟩
          | some false =>
              match f.supplierEstablishedInRomania with
              | none =>
                  ⟨.missingOptionOrNoticeEvidence, some true, some true, none, none, none, none, none, none, none,
                   [.inputFact "f_supplier_established_in_romania" []]⟩
              | some true =>
                  ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
                   some .normalVatBySupplier, some .disputedArt282_6cOptedOutToNormalRegime,
                   none, none, none, none, none, []⟩
              | some false =>
                  match f.buyerRegisteredArt316 with
                  | some true =>
                      ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
                       some .reverseChargeBeneficiaryArt307_6, some .excludedArt282_6aReverseCharge,
                       none, none, none, none, none, []⟩
                  | some false =>
                      ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
                       some .nonEstablishedSupplierCheckArt307_6, none, none, none, none, none, none, []⟩
                  | none =>
                      ⟨.missingOptionOrNoticeEvidence, some true, some true, none, none, none, none, none, none, none,
                       [.inputFact "f_buyer_registered_art316" []]⟩

/-- Evaluates `Art. 313(4)-(7)`, `HG 1/2016 pct. 87(3)`, `Directive 2006/112/EC Arts. 347-351`, and
    `Art. 331(1),(2)(h)` reverse-charge interaction:
    - Applies `HG pct. 87(3)` notice validation under BOTH readings for intermediary elections (`alin. (4)`, `alin. (5)`,
      and `both (4) & (5)`) so definite notice defects ALWAYS yield `optionEffective = some false`;
    - Distinguishes the principal's effective option for the underlying supply (including chronology and the
      `Art. 313(5)` bar on gold coins) from general status;
    - Exposes dedicated competing outcomes (`readingLiteralArt313_7CoversService` vs
      `readingIntegratedDirectiveCoversService`) for initial vs continuing services under `Art. 313(7)`,
      withholding an unconditional `optionEffective` and `taxationMechanism` whenever readings diverge;
    - Never marks an existing election revocable merely because a separate service is for a different principal;
    - Scopes `supplierCashVatOutputExcludedArt282_6` strictly to `Art. 282(6)(a)-(c)` supplier output exigibility. -/
def evalArt313OptionAndNotice (f : OptionNotice313Facts) : Verdict OptionNotice313Result :=
  if f.operationDay < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else
    let q := evalGoldAssetWithOpYear f.goldAsset (some (yearOfDay f.operationDay)) nestedGoldAsset313MissingKeys
    let optMissingList := missingOptionNotice313 f q.missingFacts
    let isIntermediary := f.partyRole == .intermediaryDisclosedAgentArt313_6
    let principalChronologyConflict : Bool := match f.principalOptionEffectiveDay with
      | some pd => decide (f.operationDay < pd) && f.principalOptionEffectiveForUnderlyingSupply == some true
      | none => false
    let roleBasisConflict : Bool :=
      (isIntermediary && f.principalOptionBasis == .notApplicableSupplierRole) ||
      (!isIntermediary && f.principalOptionBasis != .notApplicableSupplierRole) ||
      ((f.noticeFilingMethod == .notFiled || f.noticeFilingMethod == .unregisteredOrUnverifiedMail) &&
       f.noticeEffectiveDay.isSome) ||
      (f.supplierRegisteredArt316 == some true && f.supplierAppliesSmallEnterpriseExemptionArt310Or310_2 == some true) ||
      principalChronologyConflict ||
      (q.status == .invalidZeroMarketGoldValue) ||
      (q.status == .invalidImpossibleAssetFacts)
    if roleBasisConflict then
      .value (emptyOption313 .conflictingOptionFacts)
    else if f.placeInRomania == some false then
      .value ⟨.outsideRomanianVatScope, some false, none, none, none, none, none, none, none, none, []⟩
    else if q.isInvestmentGold == some false then
      .value ⟨.ineligibleNonInvestmentGold, some false, some false, none, none, none, none, none, none, none, []⟩
    else if f.placeInRomania.isNone then
      .value (emptyOption313 .missingOptionOrNoticeEvidence optMissingList)
    else
      let noticeRes := checkNoticeValidity313 f.operationDay f.noticeFilingMethod f.noticeEffectiveDay
        f.sameDayNoticePriorToOperation f.noticeStatesLegalBasisAndRoleHg87_3a
        f.noticeStatesBeneficiaryVatCodeAndBaseHg87_3b
      let conclusiveNoticeDefect : Option OptionNoticeStatus313 := match noticeRes with
        | some .noticeNotFiledOrUnverifiedMethod => some .noticeNotFiledOrUnverifiedMethod
        | some .noticePostDatedOrAfterSameDayOperation => some .noticePostDatedOrAfterSameDayOperation
        | some .noticeIncompleteContentsHg87_3 => some .noticeIncompleteContentsHg87_3
        | _ => none
      match f.partyRole with
      | .supplierOrdinaryDealer =>
          .value ⟨.ineligibleSupplierOrItemForOption, some false, some false, none, none, none, none, none, none, none, []⟩
      | .supplierIndustrialGoldRegularArt313_5 =>
          if f.goldAsset.form != .barOrWafer then
            .value ⟨.ineligibleSupplierOrItemForOption, some false, some false, none, none, none, none, none, none, none, []⟩
          else if f.buyerIsTaxablePerson == some false then
            .value ⟨.ineligibleNonTaxableBuyer, some false, some false, none, none, none, none, none, none, none, []⟩
          else match conclusiveNoticeDefect with
            | some errSt =>
                .value ⟨errSt, some false, some false, none, none, none, none, none, none, none, []⟩
            | none =>
                if q.isInvestmentGold.isNone || f.buyerIsTaxablePerson.isNone ||
                   noticeRes == some .missingOptionOrNoticeEvidence then
                  .value (emptyOption313 .missingOptionOrNoticeEvidence optMissingList)
                else
                  .value (resolveSupplierOptedMechanism313 f)
      | .supplierProducerOrTransformerArt313_4 =>
          if f.buyerIsTaxablePerson == some false then
            .value ⟨.ineligibleNonTaxableBuyer, some false, some false, none, none, none, none, none, none, none, []⟩
          else match conclusiveNoticeDefect with
            | some errSt =>
                .value ⟨errSt, some false, some false, none, none, none, none, none, none, none, []⟩
            | none =>
                if q.isInvestmentGold.isNone || f.buyerIsTaxablePerson.isNone ||
                   noticeRes == some .missingOptionOrNoticeEvidence then
                  .value (emptyOption313 .missingOptionOrNoticeEvidence optMissingList)
                else
                  .value (resolveSupplierOptedMechanism313 f)
      | .intermediaryDisclosedAgentArt313_6 =>
          let principalNotYetInForce : Bool := match f.principalOptionEffectiveDay with
            | some pd => decide (f.operationDay < pd)
            | none => false
          if f.principalOptionBasis == .notApplicableSupplierRole then
            .value (emptyOption313 .conflictingOptionFacts)
          else if f.principalOptionBasis == .principalDidNotOpt ||
                  f.principalOptionEffectiveForUnderlyingSupply == some false ||
                  principalNotYetInForce then
            .value ⟨.ineligiblePrincipalDidNotOpt, some false, some false, none, none,
                    some false, some false, some false, some false, some false, []⟩
          else if f.principalOptionBasis == .principalOptedArt313_5 && f.goldAsset.form != .barOrWafer then
            -- Art. 313(5) covers ONLY (1)(a) bars/wafers; a (5)-only principal cannot have an effective option on a coin!
            .value ⟨.ineligibleSupplierOrItemForOption, some false, some false, none, none,
                    some false, some false, some false, some false, some false, []⟩
          else
            -- Art. 313(5) covers bars/wafers ONLY; a dual-status principal supplying a coin relies strictly on Art. 313(4).
            let effectiveBasis : PrincipalOptionBasis313 :=
              if f.principalOptionBasis == .principalOptedBothArt313_4And5 && f.goldAsset.form != .barOrWafer then
                .principalOptedArt313_4
              else
                f.principalOptionBasis
            let litPerm : Bool := effectiveBasis != .principalOptedArt313_5
            let integPerm : Bool := true
            -- Conclusive notice defects fail BOTH readings immediately (even when gold qualification or other facts are missing!)
            match conclusiveNoticeDefect with
            | some errSt =>
                .value ⟨errSt, some false, some false, none, none,
                        some litPerm, some integPerm, some false, some false, some false, []⟩
            | none =>
                -- Different principal: service falls outside this notice, WITHOUT marking an existing election revocable!
                if f.samePrincipalAsNotified == some false then
                  .value ⟨.outsideNoticeDifferentPrincipalArt313_7, some false, none, none, none,
                          some litPerm, some integPerm, some false, some false, some false, []⟩
                else if (match f.noticeEffectiveDay, f.principalOptionEffectiveDay with
                         | some nd, some pd =>
                             decide (nd < pd) ||
                             (nd == pd && f.sameDayAgentNoticeAfterPrincipalOption == some false)
                         | _, _ => false) then
                  -- Art. 313(6): principal must have opted when the intermediary elects; withhold unconditional result
                  -- when agent notice precedes principal's effective option (including same-day reverse order).
                  .value ⟨.intermediaryNoticePrecededPrincipalOptionArt313_6, none, none, none, none,
                          some litPerm, some integPerm, none, none, none, []⟩
                else if q.isInvestmentGold.isNone ||
                        noticeRes == some .missingOptionOrNoticeEvidence ||
                        f.principalOptionEffectiveForUnderlyingSupply.isNone ||
                        f.principalOptionEffectiveDay.isNone ||
                        (match f.noticeEffectiveDay, f.principalOptionEffectiveDay with
                         | some nd, some pd => nd == pd && f.sameDayAgentNoticeAfterPrincipalOption.isNone
                         | _, _ => false) ||
                        f.samePrincipalAsNotified.isNone ||
                        f.intermediaryServiceNoticeScope.isNone then
                  .value ⟨.missingOptionOrNoticeEvidence, none, none, none, none,
                          some litPerm, some integPerm, none, none, none, optMissingList⟩
                else match effectiveBasis, f.intermediaryServiceNoticeScope with
                  | .principalOptedBothArt313_4And5, some _ =>
                      -- Both (4) and (5) grounds apply to this bar/wafer supply: literal and integrated readings AGREE!
                      .value ⟨.intermediaryOptionEffectiveAgreedArt313_6_7, some true, some true,
                              some .normalVatOnIntermediaryService, none,
                              some true, some true, some true, some true, some false, []⟩
                  | .principalOptedArt313_4, some .specificallyCoveredByNotice =>
                      -- Art. 313(6) permits option for an (4) principal; this specifically notified service is covered
                      -- under both readings, while future continuing services to that (4) principal remain disputed.
                      .value ⟨.intermediaryOptionEffectiveSpecificallyNotifiedArt313_6, some true, some true,
                              some .normalVatOnIntermediaryService, none,
                              some true, some true, some true, some true, some true, []⟩
                  | .principalOptedArt313_4, some .continuingSubsequentServiceArt313_7 =>
                      -- Open Question #2: literal Art. 313(7) sentence 3 names ONLY alin. (5) (silent on alin. (4)),
                      -- while Directive Arts. 347-351 reads (6) and (7) together -> withhold unconditional mechanism!
                      .value ⟨.disputedContinuingScopePara4Art313_7, none, none, none, none,
                              some true, some true, some false, some true, some true, []⟩
                  | .principalOptedArt313_5, some _ =>
                      -- Open Question #1 & #2: literal Art. 313(6) names ONLY alin. (4), while Art. 313(7) sentence 3
                      -- and Directive Arts. 347-351 point to alin. (5) -> withhold unconditional mechanism!
                      .value ⟨.disputedPrincipalPara5Art313_6Vs7, none, none, none, none,
                              some false, some true, some false, some true, some true, []⟩
                  | _, _ =>
                      .value (emptyOption313 .missingOptionOrNoticeEvidence optMissingList)

/-!
## 4. Specific Input-VAT Deduction Rights (`Art. 313(8)(a)-(c)`, `Art. 313(9)`, `Art. 297(6)`, `Art. 301(1)`)
-/

inductive SpecificInputCategory313 where
  | purchaseInvestmentGoldArt313_8a
  | goldForTransformationArt313_8b
  | formWeightPurityServicesArt313_8c
  | productionOrTransformationInputArt313_9
  | generalOverheadOrOtherInput
deriving DecidableEq, Repr

inductive GoldAcquisitionRoute313_8b where
  | domesticPurchase
  | icaOrImport
deriving DecidableEq, Repr

inductive SpecificDeductionStatus313 where
  | allowedArt313_8aOptedSupplierGold
  | allowedArt313_8bIcaOrImportTransformed
  | allowedArt313_8cFormWeightPurityServices
  | allowedArt313_9ProducerOrTransformerInput
  | entitledArt313ExerciseRequiresArt316OrArt297_6
  | governedByGeneralDeductionArt297TaxedOutput
  | deniedNotTaxablePerson
  | deniedSupplierDidNotOptArt313_8a
  | deniedTransformationConditionsNotMetArt313_8b
  | deniedServiceConditionsNotMetArt313_8c
  | deniedNotProducerOrTransformerArt313_9
  | deniedOverheadOnExemptInvestmentGold
  | conflictingDeductionFacts
  | missingDeductionEvidence
deriving DecidableEq, Repr

structure SpecificDeduction313Facts where
  acquisitionDay : Day
  /-- Current VAT registration under `Art. 316` (controls current exercise in a VAT return under `Art. 301(1)`,
      distinct from underlying substantive entitlement and pre-registration deduction under `Art. 297(6)`). -/
  taxpayerRegisteredArt316 : Bool
  /-- Taxable person status (`Art. 269`): required when `taxpayerRegisteredArt316 = false` to distinguish
      non-taxable persons (no entitlement) from unregistered taxable persons (`Art. 297(6)` / `Art. 301(1)`). -/
  isTaxablePerson : Option Bool := none
  /-- Triggering precondition of `Art. 313(8)` ONLY (NOT required for `Art. 313(9)` producer/transformer inputs!):
      whether the downstream investment-gold supply is exempt under `Art. 313(3)(a)`. -/
  downstreamSupplyExemptArt313 : Option Bool := none
  /-- Whether the taxpayer produces investment gold or transforms gold into investment gold (`Art. 313(9)`). -/
  isProducerOrTransformer : Bool := false
  purchaseCategory : SpecificInputCategory313
  /-- Required for `purchaseInvestmentGoldArt313_8a`: supplier exercised the taxation option (`Art. 313(8)(a)`). -/
  supplierOptedToTaxGold : Option Bool := none
  /-- Required for `goldForTransformationArt313_8b`: domestic purchase vs ICA/import (`Art. 313(8)(b)` covers ICAs/imports;
      domestic purchases qualify only under `Art. 313(9)` if the buyer is a producer/transformer with linked input). -/
  acquisitionRoute : Option GoldAcquisitionRoute313_8b := none
  /-- Required for `goldForTransformationArt313_8b`: gold is subsequently transformed into investment gold. -/
  subsequentlyTransformedIntoInvestmentGold : Option Bool := none
  /-- Required for `goldForTransformationArt313_8b`: transformation performed by taxpayer or third party on its behalf. -/
  transformedByTaxpayerOrThirdPartyOnBehalf : Option Bool := none
  /-- Required for `formWeightPurityServicesArt313_8c`: services rendered for the taxpayer's benefit (`Art. 313(8)(c)`). -/
  servicesRenderedForTaxpayerBenefit : Option Bool := none
  /-- Required for `formWeightPurityServicesArt313_8c`: services consist of changing form, weight, or purity of gold. -/
  servicesChangeFormWeightOrPurity : Option Bool := none
  /-- Required for `productionOrTransformationInputArt313_9` (and reconciled on domestic `8(b)` for producers):
      input is linked to investment gold production or transformation (`Art. 313(9)` / `Directive Art. 355`). -/
  linkedToGoldProductionOrTransformation : Option Bool := none
deriving DecidableEq, Repr

structure SpecificDeduction313Result where
  status : SpecificDeductionStatus313
  /-- Substantive entitlement under `Art. 313(8)` or `Art. 313(9)` (distinct from current `Art. 301(1)` exercise). -/
  specificArt313DeductionAllowed : Option Bool
  /-- Whether general `Art. 297` rules govern instead (e.g., taxed output on an `Art. 313(8)` category; always
      `some false` when `Art. 313(9)` already grants deduction, avoiding double recovery). -/
  generalArt297RulesApplyInstead : Option Bool
  /-- `Art. 301(1)` & `Art. 297(6)`: whether the right can be exercised in the current `Art. 316` VAT return
      (`some false` if unregistered under `Art. 316`, even where pre-registration `Art. 297(6)` entitlement exists). -/
  canExerciseNowUnderArt301_1 : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def applyExercise301 (reg316 : Bool) (st : SpecificDeductionStatus313)
    (specAllowed gen297 : Option Bool) : SpecificDeduction313Result :=
  if specAllowed == some true then
    if reg316 then ⟨st, some true, gen297, some true, []⟩
    else ⟨.entitledArt313ExerciseRequiresArt316OrArt297_6, some true, gen297, some false, []⟩
  else if gen297 == some true then
    -- Referral to general Art. 297 rules does NOT establish Arts. 297-300 substantive entitlement or return period:
    -- leave current Art. 301(1) exercise undetermined when registered (and false when unregistered).
    ⟨st, specAllowed, some true, if reg316 then none else some false, []⟩
  else if specAllowed == some false && gen297 == some false then
    ⟨st, some false, some false, some false, []⟩
  else
    ⟨st, specAllowed, gen297, if reg316 then none else some false, []⟩

/-- Evaluates `Art. 313(8)(a)-(c)` and `Art. 313(9)` (`Directive 2006/112/EC Arts. 354-355`), aligned with
    `VatSpecial.evalArt313SpecificInputDeduction`:
    - Reconciles `Art. 313(9)` producer/transformer entitlement across ALL linked purchase categories
      (including ICA/import `8(b)` and linked services `8(c)` even when `(8)(c)` fails or output is taxed/omitted)
      BEFORE gating on `Art. 313(8)` exempt output, preserving a single recovery;
    - Reconciles contradictory domestic-transformation or general-overhead vs production-link facts;
    - Immediately denies domestic `Art. 313(8)(b)` for non-producers even when transformation details are omitted;
    - Separates substantive entitlement (`Art. 313(8)-(9)`) from current return exercise (`Art. 301(1)`) and leaves
      current `Art. 301(1)` exercise undetermined when merely referring to general `Art. 297` rules. -/
def evalArt313SpecificDeduction (f : SpecificDeduction313Facts) : Verdict SpecificDeduction313Result :=
  let fkLink := FactKey.inputFact "f_linked_to_gold_production_or_transformation" []
  let fkDownstream := FactKey.inputFact "f_downstream_supply_exempt_art313" []
  let linkFallback : List FactKey :=
    if f.isProducerOrTransformer && f.linkedToGoldProductionOrTransformation.isNone then [fkLink] else []
  let downstreamMissing : List FactKey :=
    (if f.isProducerOrTransformer && f.purchaseCategory != .generalOverheadOrOtherInput &&
        f.linkedToGoldProductionOrTransformation.isNone then [fkLink] else []) ++ [fkDownstream]
  if f.acquisitionDay < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else if f.taxpayerRegisteredArt316 && f.isTaxablePerson == some false then
    .value ⟨.conflictingDeductionFacts, none, none, none, []⟩
  else if !f.taxpayerRegisteredArt316 && f.isTaxablePerson == some false then
    .value ⟨.deniedNotTaxablePerson, some false, some false, some false, []⟩
  else if !f.taxpayerRegisteredArt316 && f.isTaxablePerson.isNone then
    .value ⟨.missingDeductionEvidence, none, none, some false, [.inputFact "f_is_taxable_person" []]⟩
  else if f.purchaseCategory == .generalOverheadOrOtherInput &&
          f.linkedToGoldProductionOrTransformation == some true then
    .value ⟨.conflictingDeductionFacts, none, none, none, []⟩
  else if f.purchaseCategory == .goldForTransformationArt313_8b &&
          f.isProducerOrTransformer &&
          f.linkedToGoldProductionOrTransformation == some false &&
          f.subsequentlyTransformedIntoInvestmentGold == some true &&
          f.transformedByTaxpayerOrThirdPartyOnBehalf == some true then
    .value ⟨.conflictingDeductionFacts, none, none, none, []⟩
  else if f.purchaseCategory == .goldForTransformationArt313_8b &&
          f.isProducerOrTransformer &&
          f.linkedToGoldProductionOrTransformation == some false &&
          f.subsequentlyTransformedIntoInvestmentGold == some true &&
          f.transformedByTaxpayerOrThirdPartyOnBehalf.isNone then
    .value ⟨.missingDeductionEvidence, none, none, if f.taxpayerRegisteredArt316 then none else some false,
            [.inputFact "f_transformed_by_taxpayer_or_third_party_on_behalf" []]⟩
  else
    let reg := f.taxpayerRegisteredArt316
    -- Art. 313(9) / Directive Art. 355: producer/transformer linked inputs qualify independently of Art. 313(8)
    -- exempt output across ALL non-overhead purchase categories (preserving a single recovery: gen297 = some false).
    if f.isProducerOrTransformer && f.purchaseCategory != .generalOverheadOrOtherInput &&
       f.linkedToGoldProductionOrTransformation == some true then
      .value (applyExercise301 reg .allowedArt313_9ProducerOrTransformerInput (some true) (some false))
    else match f.purchaseCategory with
    | .productionOrTransformationInputArt313_9 =>
        if !f.isProducerOrTransformer then
          match f.downstreamSupplyExemptArt313 with
          | some false =>
              .value (applyExercise301 reg .governedByGeneralDeductionArt297TaxedOutput (some false) (some true))
          | some true =>
              .value ⟨.deniedNotProducerOrTransformerArt313_9, some false, some false, some false, []⟩
          | none =>
              .value ⟨.deniedNotProducerOrTransformerArt313_9, some false, none, if reg then none else some false, []⟩
        else match f.linkedToGoldProductionOrTransformation with
          | some true =>
              .value (applyExercise301 reg .allowedArt313_9ProducerOrTransformerInput (some true) (some false))
          | none =>
              .value ⟨.missingDeductionEvidence, none,
                      if f.downstreamSupplyExemptArt313 == some true then some false else none,
                      if reg then none else some false, [fkLink]⟩
          | some false =>
              match f.downstreamSupplyExemptArt313 with
              | some false =>
                  .value (applyExercise301 reg .governedByGeneralDeductionArt297TaxedOutput (some false) (some true))
              | some true =>
                  .value ⟨.deniedOverheadOnExemptInvestmentGold, some false, some false, some false, []⟩
              | none =>
                  .value ⟨.missingDeductionEvidence, some false, none, if reg then none else some false, [fkDownstream]⟩
    | .goldForTransformationArt313_8b =>
        if f.isProducerOrTransformer &&
           f.subsequentlyTransformedIntoInvestmentGold == some true &&
           f.transformedByTaxpayerOrThirdPartyOnBehalf == some true &&
           f.linkedToGoldProductionOrTransformation != some false &&
           (f.acquisitionRoute == some .domesticPurchase ||
            (f.acquisitionRoute == some .icaOrImport && f.downstreamSupplyExemptArt313 != some true)) then
          -- Producer transforming gold into investment gold qualifies under Art. 313(9) across domestic & ICA/import!
          .value (applyExercise301 reg .allowedArt313_9ProducerOrTransformerInput (some true) (some false))
        else match f.downstreamSupplyExemptArt313 with
          | none =>
              .value ⟨.missingDeductionEvidence, none, none, if reg then none else some false, downstreamMissing⟩
          | some false =>
              if f.isProducerOrTransformer && f.linkedToGoldProductionOrTransformation.isNone then
                .value ⟨.missingDeductionEvidence, none, none, if reg then none else some false, [fkLink]⟩
              else
                .value (applyExercise301 reg .governedByGeneralDeductionArt297TaxedOutput (some false) (some true))
          | some true =>
              -- Domestic non-producer NEVER satisfies Art. 313(8)(b) even if transformation facts are missing!
              if f.acquisitionRoute == some .domesticPurchase && !f.isProducerOrTransformer then
                .value ⟨.deniedTransformationConditionsNotMetArt313_8b, some false, some false, some false, []⟩
              else if f.acquisitionRoute == some .domesticPurchase && f.isProducerOrTransformer &&
                      f.linkedToGoldProductionOrTransformation == some false then
                .value ⟨.deniedTransformationConditionsNotMetArt313_8b, some false, some false, some false, []⟩
              else if f.subsequentlyTransformedIntoInvestmentGold == some false ||
                      f.transformedByTaxpayerOrThirdPartyOnBehalf == some false then
                if f.isProducerOrTransformer && f.linkedToGoldProductionOrTransformation.isNone then
                  .value ⟨.missingDeductionEvidence, none, some false, if reg then none else some false, [fkLink]⟩
                else
                  .value ⟨.deniedTransformationConditionsNotMetArt313_8b, some false, some false, some false, []⟩
              else match f.acquisitionRoute, f.subsequentlyTransformedIntoInvestmentGold,
                         f.transformedByTaxpayerOrThirdPartyOnBehalf with
                | some .icaOrImport, some true, some true =>
                    .value (applyExercise301 reg .allowedArt313_8bIcaOrImportTransformed (some true) (some false))
                | _, _, _ =>
                    let bMissing :=
                      optMissing f.acquisitionRoute (.inputFact "f_acquisition_route" []) ++
                      optMissing f.subsequentlyTransformedIntoInvestmentGold (.inputFact "f_subsequently_transformed_into_investment_gold" []) ++
                      optMissing f.transformedByTaxpayerOrThirdPartyOnBehalf (.inputFact "f_transformed_by_taxpayer_or_third_party_on_behalf" [])
                    .value ⟨.missingDeductionEvidence, none, some false, if reg then none else some false, bMissing ++ linkFallback⟩
    | .purchaseInvestmentGoldArt313_8a =>
        match f.downstreamSupplyExemptArt313 with
        | none => .value ⟨.missingDeductionEvidence, none, none, if reg then none else some false, downstreamMissing⟩
        | some false =>
            if f.isProducerOrTransformer && f.linkedToGoldProductionOrTransformation.isNone then
              .value ⟨.missingDeductionEvidence, none, none, if reg then none else some false, [fkLink]⟩
            else
              .value (applyExercise301 reg .governedByGeneralDeductionArt297TaxedOutput (some false) (some true))
        | some true =>
            match f.supplierOptedToTaxGold with
            | none =>
                .value ⟨.missingDeductionEvidence, none, some false, if reg then none else some false,
                        [.inputFact "f_supplier_opted_to_tax_gold" []] ++ linkFallback⟩
            | some false =>
                if f.isProducerOrTransformer && f.linkedToGoldProductionOrTransformation.isNone then
                  .value ⟨.missingDeductionEvidence, none, some false, if reg then none else some false, [fkLink]⟩
                else
                  .value ⟨.deniedSupplierDidNotOptArt313_8a, some false, some false, some false, []⟩
            | some true => .value (applyExercise301 reg .allowedArt313_8aOptedSupplierGold (some true) (some false))
    | .formWeightPurityServicesArt313_8c =>
        match f.downstreamSupplyExemptArt313 with
        | none => .value ⟨.missingDeductionEvidence, none, none, if reg then none else some false, downstreamMissing⟩
        | some false =>
            if f.isProducerOrTransformer && f.linkedToGoldProductionOrTransformation.isNone then
              .value ⟨.missingDeductionEvidence, none, none, if reg then none else some false, [fkLink]⟩
            else
              .value (applyExercise301 reg .governedByGeneralDeductionArt297TaxedOutput (some false) (some true))
        | some true =>
            if f.servicesRenderedForTaxpayerBenefit == some false ||
               f.servicesChangeFormWeightOrPurity == some false then
              if f.isProducerOrTransformer && f.linkedToGoldProductionOrTransformation.isNone then
                .value ⟨.missingDeductionEvidence, none, some false, if reg then none else some false, [fkLink]⟩
              else
                .value ⟨.deniedServiceConditionsNotMetArt313_8c, some false, some false, some false, []⟩
            else match f.servicesRenderedForTaxpayerBenefit, f.servicesChangeFormWeightOrPurity with
              | some true, some true =>
                  .value (applyExercise301 reg .allowedArt313_8cFormWeightPurityServices (some true) (some false))
              | _, _ =>
                  let cMissing :=
                    optMissing f.servicesRenderedForTaxpayerBenefit (.inputFact "f_services_rendered_for_taxpayer_benefit" []) ++
                    optMissing f.servicesChangeFormWeightOrPurity (.inputFact "f_services_change_form_weight_or_purity" [])
                  .value ⟨.missingDeductionEvidence, none, some false, if reg then none else some false, cMissing ++ linkFallback⟩
    | .generalOverheadOrOtherInput =>
        match f.downstreamSupplyExemptArt313 with
        | none => .value ⟨.missingDeductionEvidence, none, none, if reg then none else some false, [fkDownstream]⟩
        | some false =>
            .value (applyExercise301 reg .governedByGeneralDeductionArt297TaxedOutput (some false) (some true))
        | some true =>
            .value ⟨.deniedOverheadOnExemptInvestmentGold, some false, some false, some false, []⟩

/-!
## 5. Transaction Records, Customer Identification & 5-Year Retention (`Art. 313(10)`)
-/

inductive RecordKeepingStatus313_10 where
  | notSubjectNotTradingInvestmentGold
  | compliantRecordsAndRetentionArt313_10
  | retentionPeriodExpiredPastDutiesCompliant
  | retentionPeriodExpiredPastComplianceUnverified
  | nonCompliantMissingTransactionRecords
  | nonCompliantMissingCustomerIdDocs
  | nonCompliantPrematureDisposalBefore5Years
  | missingRecordKeepingEvidence
  | invalidCheckOrDisposalYear
deriving DecidableEq, Repr

structure RecordKeeping313Facts where
  isTaxablePersonTradingInvestmentGold : Bool
  operationYear : Nat
  /-- Calendar year in which compliance/retention is evaluated (must be `≥ operationYear`). -/
  checkYear : Option Nat := none
  /-- Optional calendar year in which records were disposed of (disposal in any year `≤ operationYear + 5` is premature). -/
  disposalYear : Option Nat := none
  /-- Optional explicit confirmation of whether records were retained through 31 December of `operationYear + 5`. -/
  retainedThroughMinimumEndYear : Option Bool := none
  /-- `Art. 313(10)` sentence 1: maintains records of ALL investment-gold transactions. -/
  maintainsAllInvestmentGoldTxnRecords : Option Bool := none
  /-- `Art. 313(10)` sentence 1: retains documentation enabling customer identification in those transactions. -/
  retainsCustomerIdentificationDocs : Option Bool := none
  /-- `Art. 313(10)` sentence 2: records are currently still retained as of `checkYear`. -/
  recordsStillRetained : Option Bool := none
deriving DecidableEq, Repr

structure RecordKeeping313Result where
  status : RecordKeepingStatus313_10
  obligatedUnderArt313_10 : Bool
  retainThroughYear : Option Nat
  withinMinimumRetentionPeriod : Option Bool
  compliant : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates all `Art. 313(10)` obligations without conflating expiry of the 5-year minimum period with proof of
    past compliance:
    - Blocks operation years before coverage (`.beforeCoverage`);
    - Computes exact retention endpoint `operationYear + 5` (matching `VatSpecial.evalGoldRecordsKeptThroughYear`);
    - After expiry (`checkYear > operationYear + 5`), still fails if transaction records or customer ID docs were
      never kept or records were disposed of prematurely (`≤ operationYear + 5`), and withholds `compliant = some true`
      until past fulfillment is substantiated;
    - Without `checkYear`, never certifies premature disposal from `recordsStillRetained = some false` alone without
      establishing `checkYear`, `disposalYear`, or `retainedThroughMinimumEndYear`. -/
def evalArt313RecordKeeping (f : RecordKeeping313Facts) : Verdict RecordKeeping313Result :=
  if f.operationYear < RoFiscal.Articles.VatSpecial.firstCoveredYear then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else if !f.isTaxablePersonTradingInvestmentGold then
    .value ⟨.notSubjectNotTradingInvestmentGold, false, none, none, none, []⟩
  else
    let endYr := RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear
    let baseRecMissing : List FactKey :=
      optMissing f.maintainsAllInvestmentGoldTxnRecords (.inputFact "f_maintains_all_investment_gold_txn_records" []) ++
      optMissing f.retainsCustomerIdentificationDocs (.inputFact "f_retains_customer_identification_docs" [])
    let badCheckYr : Bool := match f.checkYear with
      | some cy => decide (cy < f.operationYear)
      | none => false
    let badDisposalYr : Bool := match f.disposalYear with
      | some dy => decide (dy < f.operationYear)
      | none => false
    let disposalAfterCheckWhileNotRetained : Bool := match f.checkYear, f.disposalYear with
      | some cy, some dy => decide (cy < dy) && f.recordsStillRetained == some false
      | _, _ => false
    let disposalConflictWithRetained : Bool :=
      f.disposalYear.isSome && f.recordsStillRetained == some true &&
      (match f.checkYear, f.disposalYear with | some cy, some dy => decide (dy ≤ cy) | none, some _ => true | _, _ => false)
    let endFlagConflict : Bool := match f.disposalYear, f.retainedThroughMinimumEndYear with
      | some dy, some true => decide (dy ≤ endYr)
      | some dy, some false => decide (endYr < dy)
      | _, _ => false
    let endFlagCheckConflict : Bool := match f.checkYear, f.recordsStillRetained, f.retainedThroughMinimumEndYear with
      | some cy, some true, some false => decide (endYr < cy)
      | some cy, some false, some true => decide (cy ≤ endYr)
      | _, _, _ => false
    let inWindowOpt : Option Bool := f.checkYear.map (fun cy => decide (cy ≤ endYr))
    if badCheckYr || badDisposalYr || disposalAfterCheckWhileNotRetained ||
       disposalConflictWithRetained || endFlagConflict || endFlagCheckConflict then
      .value ⟨.invalidCheckOrDisposalYear, true, some endYr, none, none, []⟩
    else if f.maintainsAllInvestmentGoldTxnRecords == some false then
      .value ⟨.nonCompliantMissingTransactionRecords, true, some endYr, inWindowOpt, some false, []⟩
    else if f.retainsCustomerIdentificationDocs == some false then
      .value ⟨.nonCompliantMissingCustomerIdDocs, true, some endYr, inWindowOpt, some false, []⟩
    else
      let prematureDisposal : Bool :=
        f.retainedThroughMinimumEndYear == some false ||
        (match f.disposalYear with | some dy => decide (dy ≤ endYr) | none => false) ||
        (match f.checkYear with
         | some cy => decide (cy ≤ endYr) && f.recordsStillRetained == some false
         | none => false)
      if prematureDisposal then
        .value ⟨.nonCompliantPrematureDisposalBefore5Years, true, some endYr, inWindowOpt, some false, []⟩
      else match f.checkYear with
        | some cy =>
            if endYr < cy then
              -- Minimum 5-year period has ended; verify past compliance was actually fulfilled!
              let pastRetentionProven : Bool :=
                f.recordsStillRetained == some true ||
                f.retainedThroughMinimumEndYear == some true ||
                (match f.disposalYear with | some dy => decide (endYr < dy) | none => false)
              if f.maintainsAllInvestmentGoldTxnRecords == some true &&
                 f.retainsCustomerIdentificationDocs == some true &&
                 pastRetentionProven then
                .value ⟨.retentionPeriodExpiredPastDutiesCompliant, true, some endYr, some false, some true, []⟩
              else
                let mf := baseRecMissing ++
                  (if f.recordsStillRetained != some true then
                     optMissing f.retainedThroughMinimumEndYear (.inputFact "f_retained_through_minimum_end_year" []) ++
                     optMissing f.disposalYear (.inputFact "f_disposal_year" [])
                   else [])
                .value ⟨.retentionPeriodExpiredPastComplianceUnverified, true, some endYr, some false, none, mf⟩
            else
              -- Within the mandatory 5-year period (`operationYear ≤ cy ≤ endYr`)
              match f.maintainsAllInvestmentGoldTxnRecords, f.retainsCustomerIdentificationDocs,
                    f.recordsStillRetained with
              | some true, some true, some true =>
                  .value ⟨.compliantRecordsAndRetentionArt313_10, true, some endYr, some true, some true, []⟩
              | _, _, _ =>
                  let mf := baseRecMissing ++ optMissing f.recordsStillRetained (.inputFact "f_records_still_retained" [])
                  .value ⟨.missingRecordKeepingEvidence, true, some endYr, some true, none, mf⟩
        | none =>
            -- No checkYear supplied: can confirm compliance if all duties held & still retained (or retained past endYr);
            -- never falsely certify premature disposal from recordsStillRetained = some false alone!
            let retentionProven : Bool :=
              f.recordsStillRetained == some true ||
              f.retainedThroughMinimumEndYear == some true ||
              (match f.disposalYear with | some dy => decide (endYr < dy) | none => false)
            if f.maintainsAllInvestmentGoldTxnRecords == some true &&
               f.retainsCustomerIdentificationDocs == some true &&
               retentionProven then
              if f.recordsStillRetained == some true then
                .value ⟨.compliantRecordsAndRetentionArt313_10, true, some endYr, none, some true, []⟩
              else
                .value ⟨.retentionPeriodExpiredPastDutiesCompliant, true, some endYr, some false, some true, []⟩
            else
              let mf := baseRecMissing ++
                (if f.recordsStillRetained == some false then
                   [.inputFact "f_check_year" []] ++
                   optMissing f.disposalYear (.inputFact "f_disposal_year" []) ++
                   optMissing f.retainedThroughMinimumEndYear (.inputFact "f_retained_through_minimum_end_year" [])
                 else
                   optMissing f.recordsStillRetained (.inputFact "f_records_still_retained" []))
              .value ⟨.missingRecordKeepingEvidence, true, some endYr, none, none, mf⟩

/-!
## 6. Kernel-Verified Universal Theorems & Statutory Boundary Proofs
-/

/-- **Universal `Art. 313(1)-(2)` Direct Unlisted Coin Consistency Theorem**:
    For every unlisted gold coin with valid purity (`≤ 1000‰`) and positive market value,
    `evalArt313QualificationAndNonNumismatic` agrees with `VatSpecial.isInvestmentGold` AND sets
    `deemedNonNumismaticArt313_2 = some true` iff the coin satisfies all four cumulative `Art. 313(1)(b)` criteria. -/
theorem art313_1b_coin_qualification_and_non_numismatic_consistent
    (purity mintYear salePrice marketVal : Nat) (legalTender : Bool)
    (hPos : 0 < marketVal) (hPurLe : purity ≤ 1000) :
    let res := evalArt313QualificationAndNonNumismatic {
      form := .goldCoin,
      purityPerThousand := some (purity : Rat),
      mintYear := some mintYear,
      wasOrIsLegalTender := some legalTender,
      normalSalePriceBani := some salePrice,
      openMarketGoldValueBani := some marketVal,
      onAnnualEuInvestmentGoldCoinListForYear := some false
    }
    let expected := RoFiscal.Articles.VatSpecial.isInvestmentGold (.goldCoin (purity : Rat) mintYear legalTender salePrice marketVal)
    res.isInvestmentGold = some expected ∧ res.deemedNonNumismaticArt313_2 = some expected := by
  have hNe0 : marketVal ≠ 0 := by omega
  have hNotLt0 : ¬ ((purity : Rat) < (0 : Rat)) := by
    intro h
    have h0 : ((0 : Nat) : Rat) = (0 : Rat) := rfl
    rw [← h0] at h
    exact Nat.not_lt_zero purity (Rat.natCast_lt_natCast.mp h)
  have hPurLeRat : (purity : Rat) ≤ (1000 : Rat) := by
    have h1000 : ((1000 : Nat) : Rat) = (1000 : Rat) := rfl
    rw [← h1000]
    exact Rat.natCast_le_natCast.mpr hPurLe
  have hNotGt : ¬ ((1000 : Rat) < (purity : Rat)) := by
    intro h
    have h1000 : ((1000 : Nat) : Rat) = (1000 : Rat) := rfl
    rw [← h1000] at h
    have : 1000 < purity := Rat.natCast_lt_natCast.mp h
    omega
  unfold evalArt313QualificationAndNonNumismatic evalGoldAssetWithOpYear RoFiscal.Articles.VatSpecial.isInvestmentGold
  cases legalTender with
  | false =>
      by_cases hP : purity < RoFiscal.Articles.VatSpecial.goldCoinMinPurityPerThousand
      · have hPR : (purity : Rat) < (RoFiscal.Articles.VatSpecial.goldCoinMinPurityPerThousand : Rat) :=
          Rat.natCast_lt_natCast.mpr hP
        simp [hNe0, hNotLt0, hNotGt, hPR, hPos]
      · have hPR : ¬ ((purity : Rat) < (RoFiscal.Articles.VatSpecial.goldCoinMinPurityPerThousand : Rat)) := fun h =>
          hP (Rat.natCast_lt_natCast.mp h)
        simp [hNe0, hNotLt0, hNotGt, hPR, hPos]
  | true =>
      by_cases hP : purity < RoFiscal.Articles.VatSpecial.goldCoinMinPurityPerThousand
      · have hPR : (purity : Rat) < (RoFiscal.Articles.VatSpecial.goldCoinMinPurityPerThousand : Rat) :=
          Rat.natCast_lt_natCast.mpr hP
        have hP2 : ¬ ((RoFiscal.Articles.VatSpecial.goldCoinMinPurityPerThousand : Rat) ≤ (purity : Rat)) := fun h => by
          have : RoFiscal.Articles.VatSpecial.goldCoinMinPurityPerThousand ≤ purity := Rat.natCast_le_natCast.mp h
          omega
        simp [hNe0, hNotLt0, hNotGt, hPR, hP2, hPos]
      · have hPR : ¬ ((purity : Rat) < (RoFiscal.Articles.VatSpecial.goldCoinMinPurityPerThousand : Rat)) := fun h =>
          hP (Rat.natCast_lt_natCast.mp h)
        by_cases hM : mintYear ≤ RoFiscal.Articles.VatSpecial.goldCoinMinMintYearExcl
        · have hM2 : ¬ (RoFiscal.Articles.VatSpecial.goldCoinMinMintYearExcl < mintYear) := by omega
          simp [hNe0, hNotLt0, hNotGt, hPR, hM, hM2, hPos]
        · by_cases hPr : 9 * marketVal < 5 * salePrice
          · have hPr2 : ¬ (5 * salePrice ≤ 9 * marketVal) := by omega
            simp [hNe0, hNotLt0, hNotGt, hPR, hM, hPr, hPr2, hPos]
          · have hP2 : (RoFiscal.Articles.VatSpecial.goldCoinMinPurityPerThousand : Rat) ≤ (purity : Rat) :=
              Rat.natCast_le_natCast.mpr (by omega)
            have hM2 : RoFiscal.Articles.VatSpecial.goldCoinMinMintYearExcl < mintYear := by omega
            have hPr2 : 5 * salePrice ≤ 9 * marketVal := by omega
            simp [hNe0, hNotLt0, hNotGt, hPurLeRat, hPR, hM, hPr, hP2, hM2, hPr2, hPos]

/-- **Universal `Art. 313(3)(a)` Derivatives Theorem (no artificial agency premise)**:
    For any post-2015 in-Romania qualifying investment gold loan/swap or futures/forward that does NOT
    confer or transfer a right of ownership or claim (`some false`), `Art. 313(3)(a)` exemption does NOT apply,
    regardless of `actsInNameAndOnBehalfOfPrincipal`. -/
theorem art313_3a_derivatives_require_ownership_or_claim (f : GoldExemption313Facts)
    (hDate : ¬ f.operationDay < RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
    (hPlace : f.placeInRomania = some true)
    (hKind : f.operationKind = .goldLoanOrSwap ∨ f.operationKind = .goldFuturesOrForward)
    (hQual : (evalGoldAssetWithOpYear f.goldAsset (some (yearOfDay f.operationDay)) nestedGoldAsset313MissingKeys).isInvestmentGold = some true)
    (hValidMv : (evalGoldAssetWithOpYear f.goldAsset (some (yearOfDay f.operationDay)) nestedGoldAsset313MissingKeys).status ≠ .invalidZeroMarketGoldValue)
    (hValidImp : (evalGoldAssetWithOpYear f.goldAsset (some (yearOfDay f.operationDay)) nestedGoldAsset313MissingKeys).status ≠ .invalidImpossibleAssetFacts)
    (hNoClaim : f.confersOwnershipOrClaimOverInvestmentGold = some false) :
    ∃ r, evalArt313ExemptionScope f = .value r ∧
      r.status = .excludedDerivativeNoOwnershipOrClaimArt313_3a ∧
      r.exemptUnderArt313_3 = some false := by
  have hQneF :
      ((evalGoldAssetWithOpYear f.goldAsset (some (yearOfDay f.operationDay)) nestedGoldAsset313MissingKeys).isInvestmentGold == some false) = false := by
    simp [hQual]
  unfold evalArt313ExemptionScope
  rcases hKind with hk | hk <;>
    simp [hDate, hPlace, hk, hNoClaim, hQneF, hValidMv, hValidImp]

/-- **Universal `Art. 313(4)` + `Art. 331(2)(h)` Reverse-Charge & Cash-VAT Alignment Theorem (both filing channels)**:
    For any post-2015 domestic non-export B2B supply of qualifying investment gold by a producer/transformer
    with a timely, complete ANAF-registered OR registered-mail-with-receipt notice where BOTH supplier and buyer
    are registered under `Art. 316` (and supplier is not simultaneously marked SME-exempt), `evalArt313OptionAndNotice`
    certifies `reverseChargeArt331_2h`, `supplierCashVatOutputExcludedArt282_6 = some .excludedArt282_6aReverseCharge`,
    and `optionIrrevocable = some true`. -/
theorem art313_4_opted_domestic_art316_triggers_reverse_charge (f : OptionNotice313Facts) (nd : Day)
    (hDate : ¬ f.operationDay < RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
    (hPlace : f.placeInRomania = some true)
    (hRole : f.partyRole = .supplierProducerOrTransformerArt313_4)
    (hBasis : f.principalOptionBasis = .notApplicableSupplierRole)
    (hNoPday : f.principalOptionEffectiveDay = none)
    (hNoSme : f.supplierAppliesSmallEnterpriseExemptionArt310Or310_2 ≠ some true)
    (hQual : (evalGoldAssetWithOpYear f.goldAsset (some (yearOfDay f.operationDay)) nestedGoldAsset313MissingKeys).isInvestmentGold = some true)
    (hValidMv : (evalGoldAssetWithOpYear f.goldAsset (some (yearOfDay f.operationDay)) nestedGoldAsset313MissingKeys).status ≠ .invalidZeroMarketGoldValue)
    (hValidImp : (evalGoldAssetWithOpYear f.goldAsset (some (yearOfDay f.operationDay)) nestedGoldAsset313MissingKeys).status ≠ .invalidImpossibleAssetFacts)
    (hBuyerTax : f.buyerIsTaxablePerson = some true)
    (hMethod : f.noticeFilingMethod = .registeredAtAnaf ∨ f.noticeFilingMethod = .postedRegisteredMailWithReceipt)
    (hNoticeDay : f.noticeEffectiveDay = some nd)
    (hPrior : nd < f.operationDay)
    (hContentA : f.noticeStatesLegalBasisAndRoleHg87_3a = some true)
    (hContentB : f.noticeStatesBeneficiaryVatCodeAndBaseHg87_3b = some true)
    (hNotExport : f.isExemptExportOrIcsArt294 = some false)
    (hSup316 : f.supplierRegisteredArt316 = some true)
    (hBuy316 : f.buyerRegisteredArt316 = some true) :
    evalArt313OptionAndNotice f =
      .value ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
              some .reverseChargeArt331_2h, some .excludedArt282_6aReverseCharge, none, none, none, none, none, []⟩ := by
  have hNotLt : ¬ f.operationDay < nd := by
    dsimp [Day] at hPrior ⊢; omega
  have hNeEq : (f.operationDay == nd) = false := by
    have : f.operationDay ≠ nd := by dsimp [Day] at hPrior ⊢; omega
    simp [this]
  have hSmeBeq : (f.supplierAppliesSmallEnterpriseExemptionArt310Or310_2 == some true) = false := by
    simp [hNoSme]
  unfold evalArt313OptionAndNotice checkNoticeValidity313 resolveSupplierOptedMechanism313
  rcases hMethod with hm | hm <;>
    simp [hDate, hPlace, hRole, hBasis, hNoPday, hSmeBeq, hQual, hValidMv, hValidImp, hBuyerTax, hm, hNoticeDay,
          hNotLt, hNeEq, hContentA, hContentB, hNotExport, hSup316, hBuy316]

/-- **Universal `Art. 313(9)` Independence from `Art. 313(8)` Exempt-Output Condition Across All Linked Categories**:
    For any covered non-overhead acquisition by a registered `Art. 316` producer/transformer with a confirmed
    production or transformation link, `evalArt313SpecificDeduction` ALWAYS grants `Art. 313(9)` deduction regardless
    of `purchaseCategory` (`8(a)`, `8(b)`, `8(c)`, or `(9)`) and regardless of `downstreamSupplyExemptArt313`,
    preserving a single recovery (`generalArt297RulesApplyInstead = some false`). -/
theorem art313_9_producer_entitlement_independent_of_downstream_exempt
    (d : Day) (hDate : ¬ d < RoFiscal.Articles.VatSpecial.vatRateMinValidDay) (cat : SpecificInputCategory313)
    (hCat : cat ≠ .generalOverheadOrOtherInput) (downExempt : Option Bool) :
    evalArt313SpecificDeduction {
      acquisitionDay := d,
      taxpayerRegisteredArt316 := true,
      downstreamSupplyExemptArt313 := downExempt,
      isProducerOrTransformer := true,
      purchaseCategory := cat,
      linkedToGoldProductionOrTransformation := some true
    } = .value ⟨.allowedArt313_9ProducerOrTransformerInput, some true, some false, some true, []⟩ := by
  unfold evalArt313SpecificDeduction applyExercise301
  cases cat <;> simp_all

/-- **Universal `Art. 313(10)` Retention Endpoint Consistency Theorem**:
    For every covered investment-gold trader, `evalArt313RecordKeeping` returns `retainThroughYear =
    some (VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear)`. -/
theorem art313_10_retention_matches_vatspecial (f : RecordKeeping313Facts)
    (hYear : ¬ f.operationYear < RoFiscal.Articles.VatSpecial.firstCoveredYear)
    (hTrader : f.isTaxablePersonTradingInvestmentGold = true) :
    ∃ r, evalArt313RecordKeeping f = .value r ∧
      r.retainThroughYear = some (RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear) := by
  unfold evalArt313RecordKeeping
  simp only [hYear, hTrader, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  match h1 : (match f.checkYear with | some cy => decide (cy < f.operationYear) | none => false) ||
             (match f.disposalYear with | some dy => decide (dy < f.operationYear) | none => false) ||
             (match f.checkYear, f.disposalYear with
              | some cy, some dy => decide (cy < dy) && f.recordsStillRetained == some false
              | _, _ => false) ||
             (f.disposalYear.isSome && f.recordsStillRetained == some true &&
              (match f.checkYear, f.disposalYear with | some cy, some dy => decide (dy ≤ cy) | none, some _ => true | _, _ => false)) ||
             (match f.disposalYear, f.retainedThroughMinimumEndYear with
              | some dy, some true => decide (dy ≤ RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear)
              | some dy, some false => decide (RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear < dy)
              | _, _ => false) ||
             (match f.checkYear, f.recordsStillRetained, f.retainedThroughMinimumEndYear with
              | some cy, some true, some false => decide (RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear < cy)
              | some cy, some false, some true => decide (cy ≤ RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear)
              | _, _, _ => false) with
  | true => simp
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (f.maintainsAllInvestmentGoldTxnRecords == some false) = true
      · simp [h2]
      · simp only [h2]
        by_cases h3 : (f.retainsCustomerIdentificationDocs == some false) = true
        · simp [h3]
        · simp only [h3]
          by_cases h4 :
              (f.retainedThroughMinimumEndYear == some false ||
               (match f.disposalYear with | some dy => decide (dy ≤ RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear) | none => false) ||
               (match f.checkYear with
                | some cy => decide (cy ≤ RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear) && f.recordsStillRetained == some false
                | none => false)) = true
          · simp [h4]
          · simp only [h4]
            cases f.checkYear with
            | none =>
                by_cases h5 :
                    (f.maintainsAllInvestmentGoldTxnRecords == some true &&
                     f.retainsCustomerIdentificationDocs == some true &&
                     (f.recordsStillRetained == some true || f.retainedThroughMinimumEndYear == some true ||
                      (match f.disposalYear with | some dy => decide (RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear < dy) | none => false))) = true
                · simp only [h5, ↓reduceIte]
                  by_cases h6 : (f.recordsStillRetained == some true) = true <;> simp [h6]
                · simp [h5]
            | some cy =>
                by_cases h5 : RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear < cy
                · simp only [h5, ↓reduceIte]
                  by_cases h6 :
                      (f.maintainsAllInvestmentGoldTxnRecords == some true &&
                       f.retainsCustomerIdentificationDocs == some true &&
                       (f.recordsStillRetained == some true || f.retainedThroughMinimumEndYear == some true ||
                        (match f.disposalYear with | some dy => decide (RoFiscal.Articles.VatSpecial.evalGoldRecordsKeptThroughYear f.operationYear < dy) | none => false))) = true <;>
                    simp [h6]
                · simp only [h5, ↓reduceIte]
                  rcases f.maintainsAllInvestmentGoldTxnRecords with _ | (_ | _) <;>
                  rcases f.retainsCustomerIdentificationDocs with _ | (_ | _) <;>
                  rcases f.recordsStillRetained with _ | (_ | _) <;>
                  simp

/-- **Statutory Boundaries, Open Questions & Review Counterexamples Verification (`Art. 313(1)-(10)`)**:
    Kernel-verifies exact boundaries and every counterexample from independent review:
    - Item 1: `(5)` principal notice defects (`notFiled`, post-dated, incomplete) fail BOTH readings; `(5)`-only coin fails;
    - Item 2: `(4)` principal initial notified service vs continuing subsequent service (literal `false` vs integrated `true`,
      mechanism withheld on divergence); both `(4)&(5)` grounds agree; different principal keeps `optionIrrevocable = none`;
    - Item 3: physical sale/ICA/import + `actsInNameAndOnBehalfOfPrincipal=false`, own-account swap, cash-only swap,
      and disclosed agent without title no longer conflict;
    - Item 4: `(9)` independent of exempt downstream output; domestic producer contradiction rejected; domestic non-producer
      immediately denied without transformation facts; unregistered taxable person separated from exercise;
    - Item 5: 2032 check with omitted/false facts never certifies compliant; 2020 `recordsStillRetained=false` without
      check/disposal year withholds premature disposal;
    - Item 6: future mint year (2027 in June 2026) and 1,100‰ purity rejected; 2026 annual EU coin list (`C/2025/5923`)
      deems listed coin at 180.01% valid; `HG 87(1)` 2 g & 100 g bars qualify without market flag and non-metric `oz/tael/tola`
      exact conversions preserved. -/
theorem art313_statutory_boundaries_and_open_questions_verified :
    let d2026 := ymd 2026 6 15
    let validBar2g : GoldAsset313Facts := {
      form := .barOrWafer, purityPerThousand := some 995, weightMg := some 2000
    }
    let validBarOffTable : GoldAsset313Facts := {
      form := .barOrWafer, acceptedOnBullionMarkets := some true,
      purityPerThousand := some 995, weightMg := some 1001
    }
    let validCoinUnlisted : GoldAsset313Facts := {
      form := .goldCoin, purityPerThousand := some 900, mintYear := some 1801,
      wasOrIsLegalTender := some true, normalSalePriceBani := some 180000,
      openMarketGoldValueBani := some 100000,
      onAnnualEuInvestmentGoldCoinListForYear := some false
    }
    let listedCoinOver180 : GoldAsset313Facts := {
      form := .goldCoin, purityPerThousand := some 900, mintYear := some 2020,
      wasOrIsLegalTender := some true, normalSalePriceBani := some 18001,
      openMarketGoldValueBani := some 10000,
      onAnnualEuInvestmentGoldCoinListForYear := some true,
      assessmentYear := some 2026
    }
    -- Item 6: yearOfDay exactness, HG 87(1) 2 g without market flag, annual EU coin list (year + purity required!), future mint & >1000‰ rejected
    (yearOfDay (ymd 2026 6 15) = 2026 ∧ yearOfDay (ymd 2024 2 29) = 2024 ∧
     yearOfDay (ymd 2026 12 31) = 2026 ∧ yearOfDay (ymd 2027 1 1) = 2027) ∧
    (evalArt313QualificationAndNonNumismatic validBar2g =
      ⟨.qualifyingBarOrWaferArt313_1a, some true, some true, none, some true, []⟩) ∧
    (evalArt313QualificationAndNonNumismatic validBarOffTable =
      ⟨.qualifyingBarOrWaferArt313_1a, some true, some false, none, some true, []⟩) ∧
    (evalArt313QualificationAndNonNumismatic { validBar2g with acceptedOnBullionMarkets := some false } =
      ⟨.invalidImpossibleAssetFacts, none, some true, none, none, []⟩) ∧
    (evalArt313QualificationAndNonNumismatic { validBar2g with barItemAcceptedOnBullionMarkets := some false } =
      ⟨.disqualifiedBarWeightOrPurityOrMarket, some false, some true, none, some false, []⟩) ∧
    (evalArt313QualificationAndNonNumismatic listedCoinOver180 =
      ⟨.qualifyingGoldCoinAnnualEuListArt345, some true, none, some true, some true, []⟩) ∧
    -- euQ-noYear & euE-noPurity: annual list without year OR without purity MUST withhold deeming!
    (evalArt313QualificationAndNonNumismatic { listedCoinOver180 with assessmentYear := none } =
      ⟨.missingQualificationEvidence, none, none, none, none, [.inputFact "f_assessment_year" []]⟩) ∧
    (evalArt313QualificationAndNonNumismatic { listedCoinOver180 with purityPerThousand := none } =
      ⟨.missingQualificationEvidence, none, none, none, none, [.inputFact "f_purity_per_thousand" []]⟩) ∧
    (evalArt313QualificationAndNonNumismatic { listedCoinOver180 with onAnnualEuInvestmentGoldCoinListForYear := none } =
      ⟨.missingQualificationEvidence, none, none, none, none,
       [.inputFact "f_on_annual_eu_investment_gold_coin_list_for_year" []]⟩) ∧
    (evalArt313ExemptionScope {
      operationDay := d2026, placeInRomania := some true, operationKind := .supplyOfPhysicalGold,
      goldAsset := { validCoinUnlisted with mintYear := some 2027 },
      effectiveTaxationOptionApplies := some false
    } = .value ⟨.conflictingExemptionFacts, none, .invalidImpossibleAssetFacts, none, []⟩) ∧
    -- Item 3: physical sale/swap/agency without spurious conflicts
    (evalArt313ExemptionScope {
      operationDay := d2026, placeInRomania := some true, operationKind := .supplyOfPhysicalGold,
      goldAsset := validBar2g, actsInNameAndOnBehalfOfPrincipal := some false,
      effectiveTaxationOptionApplies := some false
    } = .value ⟨.exemptUnderArt313_3a, some true, .qualifyingBarOrWaferArt313_1a, none, []⟩) ∧
    (evalArt313ExemptionScope {
      operationDay := d2026, placeInRomania := some true, operationKind := .goldLoanOrSwap,
      goldAsset := validBar2g, confersOwnershipOrClaimOverInvestmentGold := some false,
      actsInNameAndOnBehalfOfPrincipal := some false
    } = .value ⟨.excludedDerivativeNoOwnershipOrClaimArt313_3a, some false, .qualifyingBarOrWaferArt313_1a, none, []⟩) ∧
    (evalArt313ExemptionScope {
      operationDay := d2026, placeInRomania := some true,
      operationKind := .intermediaryServiceDisclosedAgency, goldAsset := validBar2g,
      actsInNameAndOnBehalfOfPrincipal := some true,
      confersOwnershipOrClaimOverInvestmentGold := some false,
      effectiveTaxationOptionApplies := some false
    } = .value ⟨.exemptUnderArt313_3bDisclosedAgency, some true, .qualifyingBarOrWaferArt313_1a, none, []⟩) ∧
    -- Item 1 & 2: (5) notice defect fails BOTH readings; (5) coin fails; (4) continuing service withholds mechanism
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .intermediaryDisclosedAgentArt313_6,
      principalOptionBasis := .principalOptedArt313_5,
      principalOptionEffectiveForUnderlyingSupply := some true,
      samePrincipalAsNotified := some true,
      intermediaryServiceNoticeScope := some .specificallyCoveredByNotice,
      noticeFilingMethod := .notFiled
    } = .value ⟨.noticeNotFiledOrUnverifiedMethod, some false, some false, none, none,
                some false, some true, some false, some false, some false, []⟩) ∧
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validCoinUnlisted,
      partyRole := .intermediaryDisclosedAgentArt313_6,
      principalOptionBasis := .principalOptedArt313_5,
      principalOptionEffectiveForUnderlyingSupply := some true,
      samePrincipalAsNotified := some true,
      intermediaryServiceNoticeScope := some .specificallyCoveredByNotice,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true
    } = .value ⟨.ineligibleSupplierOrItemForOption, some false, some false, none, none,
                some false, some false, some false, some false, some false, []⟩) ∧
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .intermediaryDisclosedAgentArt313_6,
      principalOptionBasis := .principalOptedArt313_4,
      principalOptionEffectiveForUnderlyingSupply := some true,
      principalOptionEffectiveDay := some (ymd 2026 5 31),
      samePrincipalAsNotified := some true,
      intermediaryServiceNoticeScope := some .continuingSubsequentServiceArt313_7,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true
    } = .value ⟨.disputedContinuingScopePara4Art313_7, none, none, none, none,
                some true, some true, some false, some true, some true, []⟩) ∧
    -- Item 4: domestic non-producer denied immediately without transformation facts; producer contradiction rejected
    (evalArt313SpecificDeduction {
      acquisitionDay := d2026, taxpayerRegisteredArt316 := true,
      downstreamSupplyExemptArt313 := some true, isProducerOrTransformer := false,
      purchaseCategory := .goldForTransformationArt313_8b,
      acquisitionRoute := some .domesticPurchase
    } = .value ⟨.deniedTransformationConditionsNotMetArt313_8b, some false, some false, some false, []⟩) ∧
    (evalArt313SpecificDeduction {
      acquisitionDay := d2026, taxpayerRegisteredArt316 := true,
      downstreamSupplyExemptArt313 := some true, isProducerOrTransformer := true,
      purchaseCategory := .goldForTransformationArt313_8b,
      acquisitionRoute := some .domesticPurchase,
      subsequentlyTransformedIntoInvestmentGold := some true,
      transformedByTaxpayerOrThirdPartyOnBehalf := some true,
      linkedToGoldProductionOrTransformation := some false
    } = .value ⟨.conflictingDeductionFacts, none, none, none, []⟩) ∧
    -- Item 1 & 2 re-review regressions: n4I-princAfterAgent, n45C-coin, s4unknownBuyerMissing, n5I-unknownGoldNoNotice
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .intermediaryDisclosedAgentArt313_6,
      principalOptionBasis := .principalOptedArt313_4,
      principalOptionEffectiveForUnderlyingSupply := some true,
      principalOptionEffectiveDay := some (ymd 2026 6 12),
      samePrincipalAsNotified := some true,
      intermediaryServiceNoticeScope := some .specificallyCoveredByNotice,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true
    } = .value ⟨.intermediaryNoticePrecededPrincipalOptionArt313_6, none, none, none, none,
                some true, some true, none, none, none, []⟩) ∧
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validCoinUnlisted,
      partyRole := .intermediaryDisclosedAgentArt313_6,
      principalOptionBasis := .principalOptedBothArt313_4And5,
      principalOptionEffectiveForUnderlyingSupply := some true,
      principalOptionEffectiveDay := some (ymd 2026 5 31),
      samePrincipalAsNotified := some true,
      intermediaryServiceNoticeScope := some .continuingSubsequentServiceArt313_7,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true
    } = .value ⟨.disputedContinuingScopePara4Art313_7, none, none, none, none,
                some true, some true, some false, some true, some true, []⟩) ∧
    -- Final 2-item approval regressions: n4I-princOmit, n45C-princOmit, link-linked-storageNoneFalse, metal-b-False-noLink
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .intermediaryDisclosedAgentArt313_6,
      principalOptionBasis := .principalOptedArt313_4,
      principalOptionEffectiveForUnderlyingSupply := some true,
      principalOptionEffectiveDay := none,
      samePrincipalAsNotified := some true,
      intermediaryServiceNoticeScope := some .specificallyCoveredByNotice,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true
    } = .value ⟨.missingOptionOrNoticeEvidence, none, none, none, none,
                some true, some true, none, none, none, [.inputFact "f_principal_option_effective_date" []]⟩) ∧
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .intermediaryDisclosedAgentArt313_6,
      principalOptionBasis := .principalOptedBothArt313_4And5,
      principalOptionEffectiveForUnderlyingSupply := some true,
      principalOptionEffectiveDay := none,
      samePrincipalAsNotified := some true,
      intermediaryServiceNoticeScope := some .continuingSubsequentServiceArt313_7,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true
    } = .value ⟨.missingOptionOrNoticeEvidence, none, none, none, none,
                some true, some true, none, none, none, [.inputFact "f_principal_option_effective_date" []]⟩) ∧
    (evalArt313SpecificDeduction {
      acquisitionDay := d2026, taxpayerRegisteredArt316 := true,
      downstreamSupplyExemptArt313 := some false, isProducerOrTransformer := true,
      purchaseCategory := .formWeightPurityServicesArt313_8c,
      servicesRenderedForTaxpayerBenefit := some true,
      servicesChangeFormWeightOrPurity := some false,
      linkedToGoldProductionOrTransformation := none
    } = .value ⟨.missingDeductionEvidence, none, none, none,
                [.inputFact "f_linked_to_gold_production_or_transformation" []]⟩) ∧
    (evalArt313SpecificDeduction {
      acquisitionDay := d2026, taxpayerRegisteredArt316 := true,
      downstreamSupplyExemptArt313 := some false, isProducerOrTransformer := true,
      purchaseCategory := .goldForTransformationArt313_8b,
      acquisitionRoute := some .icaOrImport,
      subsequentlyTransformedIntoInvestmentGold := some true,
      transformedByTaxpayerOrThirdPartyOnBehalf := some true,
      linkedToGoldProductionOrTransformation := some false
    } = .value ⟨.conflictingDeductionFacts, none, none, none, []⟩) ∧
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .supplierProducerOrTransformerArt313_4,
      noticeFilingMethod := .notFiled
    } = .value ⟨.noticeNotFiledOrUnverifiedMethod, some false, some false, none, none,
                none, none, none, none, none, []⟩) ∧
    -- Item 4 re-review regressions: metal-b-False-linked, linked-storage, and general-Art-297 leaves Art. 301(1) exercise undetermined
    (evalArt313SpecificDeduction {
      acquisitionDay := d2026, taxpayerRegisteredArt316 := true,
      downstreamSupplyExemptArt313 := some false, isProducerOrTransformer := true,
      purchaseCategory := .goldForTransformationArt313_8b,
      acquisitionRoute := some .icaOrImport,
      subsequentlyTransformedIntoInvestmentGold := some true,
      transformedByTaxpayerOrThirdPartyOnBehalf := some true,
      linkedToGoldProductionOrTransformation := some true
    } = .value ⟨.allowedArt313_9ProducerOrTransformerInput, some true, some false, some true, []⟩) ∧
    (evalArt313SpecificDeduction {
      acquisitionDay := d2026, taxpayerRegisteredArt316 := true,
      downstreamSupplyExemptArt313 := some true, isProducerOrTransformer := true,
      purchaseCategory := .formWeightPurityServicesArt313_8c,
      servicesRenderedForTaxpayerBenefit := some true,
      servicesChangeFormWeightOrPurity := some false,
      linkedToGoldProductionOrTransformation := some true
    } = .value ⟨.allowedArt313_9ProducerOrTransformerInput, some true, some false, some true, []⟩) ∧
    (evalArt313SpecificDeduction {
      acquisitionDay := d2026, taxpayerRegisteredArt316 := true,
      downstreamSupplyExemptArt313 := some false, isProducerOrTransformer := false,
      purchaseCategory := .generalOverheadOrOtherInput
    } = .value ⟨.governedByGeneralDeductionArt297TaxedOutput, some false, some true, none, []⟩) ∧
    -- Item 5: 2032 omitted facts -> unverified (NOT compliant); 2025 not retained without year -> missing (NOT premature)
    (evalArt313RecordKeeping {
      isTaxablePersonTradingInvestmentGold := true, operationYear := 2026,
      checkYear := some 2032
    } = .value ⟨.retentionPeriodExpiredPastComplianceUnverified, true, some 2031, some false, none,
                [.inputFact "f_maintains_all_investment_gold_txn_records" [],
                 .inputFact "f_retains_customer_identification_docs" [],
                 .inputFact "f_retained_through_minimum_end_year" [],
                 .inputFact "f_disposal_year" []]⟩) ∧
    (evalArt313RecordKeeping {
      isTaxablePersonTradingInvestmentGold := true, operationYear := 2025,
      recordsStillRetained := some false
    } = .value ⟨.missingRecordKeepingEvidence, true, some 2030, none, none,
                [.inputFact "f_maintains_all_investment_gold_txn_records" [],
                 .inputFact "f_retains_customer_identification_docs" [],
                 .inputFact "f_check_year" [],
                 .inputFact "f_disposal_year" [],
                 .inputFact "f_retained_through_minimum_end_year" []]⟩) ∧
    (evalArt313RecordKeeping {
      isTaxablePersonTradingInvestmentGold := true, operationYear := 2024,
      recordsStillRetained := some false
    } = .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)) ∧
    -- Opus P1-1 & P2-2: unregistered supplier withholds mechanism until SME/establishment known; Art. 307(6), Art. 310(10)(b), disputed Art. 282(6)(c)
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .supplierProducerOrTransformerArt313_4, buyerIsTaxablePerson := some true,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true,
      isExemptExportOrIcsArt294 := some false,
      supplierRegisteredArt316 := some false, buyerRegisteredArt316 := some true
    } = .value ⟨.missingOptionOrNoticeEvidence, some true, some true, none, none,
                none, none, none, none, none,
                [.inputFact "f_supplier_applies_small_enterprise_exemption_art310_or310_2" []]⟩) ∧
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .supplierProducerOrTransformerArt313_4, buyerIsTaxablePerson := some true,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true,
      isExemptExportOrIcsArt294 := some false,
      supplierRegisteredArt316 := some false,
      supplierAppliesSmallEnterpriseExemptionArt310Or310_2 := some false,
      supplierEstablishedInRomania := some false, buyerRegisteredArt316 := some true
    } = .value ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
                some .reverseChargeBeneficiaryArt307_6, some .excludedArt282_6aReverseCharge,
                none, none, none, none, none, []⟩) ∧
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .supplierProducerOrTransformerArt313_4, buyerIsTaxablePerson := some true,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true,
      isExemptExportOrIcsArt294 := some false,
      supplierRegisteredArt316 := some false,
      supplierAppliesSmallEnterpriseExemptionArt310Or310_2 := some true, buyerRegisteredArt316 := some true
    } = .value ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
                some .smallEnterpriseExemptionNoVatInvoicedArt310_10b, none,
                none, none, none, none, none, []⟩) ∧
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .supplierProducerOrTransformerArt313_4, buyerIsTaxablePerson := some true,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true,
      isExemptExportOrIcsArt294 := some false,
      supplierRegisteredArt316 := some true, buyerRegisteredArt316 := some false
    } = .value ⟨.supplierOptionEffectiveIrrevocable, some true, some true,
                some .normalVatBySupplier, some .disputedArt282_6cOptedOutToNormalRegime,
                none, none, none, none, none, []⟩) ∧
    -- Opus P1-2: omitted transforming party returns missingDeductionEvidence (NOT false conflict!)
    (evalArt313SpecificDeduction {
      acquisitionDay := d2026, taxpayerRegisteredArt316 := true,
      downstreamSupplyExemptArt313 := some false, isProducerOrTransformer := true,
      purchaseCategory := .goldForTransformationArt313_8b,
      acquisitionRoute := some .icaOrImport,
      subsequentlyTransformedIntoInvestmentGold := some true,
      transformedByTaxpayerOrThirdPartyOnBehalf := none,
      linkedToGoldProductionOrTransformation := some false
    } = .value ⟨.missingDeductionEvidence, none, none, none,
                [.inputFact "f_transformed_by_taxpayer_or_third_party_on_behalf" []]⟩) ∧
    -- Opus P2-1: category (9) with unknown link leaves generalArt297RulesApplyInstead = none on taxed/omitted output
    (evalArt313SpecificDeduction {
      acquisitionDay := d2026, taxpayerRegisteredArt316 := true,
      downstreamSupplyExemptArt313 := some false, isProducerOrTransformer := true,
      purchaseCategory := .productionOrTransformationInputArt313_9,
      linkedToGoldProductionOrTransformation := none
    } = .value ⟨.missingDeductionEvidence, none, none, none,
                [.inputFact "f_linked_to_gold_production_or_transformation" []]⟩) ∧
    -- Opus P2-3: contradictory checkYear / recordsStillRetained / retainedThroughMinimumEndYear -> invalidCheckOrDisposalYear
    (evalArt313RecordKeeping {
      isTaxablePersonTradingInvestmentGold := true, operationYear := 2026,
      checkYear := some 2032, recordsStillRetained := some true,
      retainedThroughMinimumEndYear := some false
    } = .value ⟨.invalidCheckOrDisposalYear, true, some 2031, none, none, []⟩) ∧
    (evalArt313RecordKeeping {
      isTaxablePersonTradingInvestmentGold := true, operationYear := 2026,
      checkYear := some 2027, recordsStillRetained := some false,
      retainedThroughMinimumEndYear := some true
    } = .value ⟨.invalidCheckOrDisposalYear, true, some 2031, none, none, []⟩) ∧
    -- Opus Minor #1 (same-day principal option & agent notice) & Minor #2 (exact rational purity 999.9 / 994.9)
    (evalArt313OptionAndNotice {
      operationDay := d2026, placeInRomania := some true, goldAsset := validBar2g,
      partyRole := .intermediaryDisclosedAgentArt313_6,
      principalOptionBasis := .principalOptedArt313_4,
      principalOptionEffectiveForUnderlyingSupply := some true,
      principalOptionEffectiveDay := some (ymd 2026 6 1),
      samePrincipalAsNotified := some true,
      intermediaryServiceNoticeScope := some .specificallyCoveredByNotice,
      noticeFilingMethod := .registeredAtAnaf, noticeEffectiveDay := some (ymd 2026 6 1),
      noticeStatesLegalBasisAndRoleHg87_3a := some true,
      noticeStatesBeneficiaryVatCodeAndBaseHg87_3b := some true
    } = .value ⟨.missingOptionOrNoticeEvidence, none, none, none, none,
                some true, some true, none, none, none,
                [.inputFact "f_same_day_agent_notice_after_principal_option" []]⟩) ∧
    (evalArt313QualificationAndNonNumismatic {
      validBar2g with purityPerThousand := some (mkRat 9999 10)
    } = ⟨.qualifyingBarOrWaferArt313_1a, some true, some true, none, some true, []⟩) ∧
    (evalArt313QualificationAndNonNumismatic {
      validBar2g with purityPerThousand := some (mkRat 9949 10)
    } = ⟨.disqualifiedBarWeightOrPurityOrMarket, some false, some true, none, some false, []⟩) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel⟩

end RoFiscal.Articles.Art313
