-- ABOUTME: Implements Fiscal Code Article 442 (non-harmonized excise schedule, single-charge rule, HG 170^3(28) stamp settlement-unit rules, and Art. 442(6) oral nicotine base).
-- ABOUTME: Enforces the dated Annex 2 levels, settlement-unit/sale gates, Art. 443/448^2 refund separation, >=2-component mixes, preserved pouch mass, and Art. 442(5) open question.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Parameters.Excise

namespace RoFiscal.Articles.Art442

open RoFiscal.Core RoFiscal.Parameters.Excise

/-!
# Fiscal Code Article 442 — Non-Harmonized Excise Rates, Single Charge, Stamp Deduction & Oral Nicotine Base

Primary statutory sources:
- Law 227/2015 (Fiscal Code, 10 Dec 2026 snapshot): Art. 439(2), Art. 442(1), (4), (5), (6), Art. 443(1)-(3),
  Art. 444^1(11), Art. 448^1, Art. 448^2, Annex 2 (with OUG 68/2025 Row 7 effective 15 Dec 2025, and the levels of
  OUG 54/2026 Art. 10(1) pct. 13 effective 1 Apr 2027, Art. 10(4)).
- Implementing norms: HG 1/2016 Title VIII pt. 165(6), (8) (mixed refills requiring >= 2 positive eligible
  components), pts. 166-168 (conditional Art. 443 refund procedures), and pt. 170^3(28)(a)-(c) (as amended by
  HG 39/2026 effective 2 Feb 2026: monthly settlement strictly on sold domestic quantities / received intra-EU
  quantities with chargeability in that month, or per individual marked import operation without pooling,
  on VAT-exclusive stamp prices, strictly against Art. 439(2)(a)/(g) excise).

Key guarantees:
1. HG 1/2016 pt. 170^3(28)(a)-(c) settlement-unit & qualifying-sale gates:
   - Warehouse release to own storage before a qualifying domestic sale in the month preserves `grossExciseLei`
     and defers stamp deduction (`stampDeductionDeferredNoQualifyingSaleInMonthPt170_3_28_a`).
   - Pooled multiple imports are blocked (`stampDeductionBlockedPooledImportsPt170_3_28_c`).
   - Missing settlement-unit evidence preserves `grossExciseLei` and triggers targeted clarification.
2. Art. 443 / Art. 448^2 refund separation:
   - Unsold stock and warehouse suspension dispatches return `noNewChargeUnsoldOrSuspensionStock` (`0` new duty).
   - Subsequent exports, intra-EU deliveries, and returns/withdrawals return
     `noNewChargeReferToArt443Or448_2RefundProcedure` with `none` payable/gross so no conditional refund is
     falsely certified and prior liability is never extinguished.
3. Physical substrate mass preservation (Art. 442(6)):
   - `solidSubstrateKg` always reflects the valid derived mass (`some kg`) or `none` when unproven/invalid —
     never fabricated as `0 kg` when prior charge or a non-chargeable/subsequent operation yields zero new duty.
4. Mixed-refill minimum components & stamp consistency:
   - `evalArt442MixedRefillExcise` requires at least two positive components among (a), (b), (c).
   - Positive stamps against zero eligible tobacco quantity are rejected as inconsistent evidence before the
     Art. 442(5) excess-stamp open question.
5. Art. 442(5) OPEN QUESTION preserved verbatim when VAT-exclusive stamps within a valid pt. 170^3(28)
   settlement unit exceed gross eligible tobacco excise.
-/

/-! ## Shared Types & Annex 2 Levels -/

inductive Art442Operation where
  | domesticProductionSaleInRo
  | importReleaseFreeCirculation
  | icaInRo
  | romanianWarehouseArt448_1ReleaseForConsumption
  | romanianWarehouseArt448_1SuspensionDispatch
  | producedButUnsoldStock
  | subsequentExportOutsideEuArt443
  | subsequentIntraEuDeliveryArt443
  | returnOrMarketWithdrawalArt443
deriving DecidableEq, Repr

/-- HG 1/2016 Title VIII pt. 170^3(28)(a)-(c) settlement-unit and qualifying-sale evidence for stamp deduction. -/
inductive StampSettlementUnitEvidence where
  | domesticMonthlySoldQtyWithChargeabilityPt170_3_28_a
  | intraEuMonthlyReceivedQtyWithChargeabilityPt170_3_28_b
  | singleMarkedImportOperationPt170_3_28_c
  | warehouseReleaseNotYetSoldInMonth
  | pooledMultipleImportsNotAllowedPt170_3_28_c
  | unknown
deriving DecidableEq, Repr

/-- Single-product non-harmonized categories (Annex 2 Rows 1-5 and 7; Row 6 oral nicotine has its own
    dedicated rule enforcing the Art. 442(6) solid-substrate tax base). -/
inductive SingleNonHarmonizedCategory where
  | heatedTobaccoArt439_2_a
  | liquidArt439_2_b
  | tobaccoSubstituteArt439_2_c
  | sugarBeverage5To8gArt439_2_d
  | sugarBeverageOver8gArt439_2_e
  | oralNicotinePouchesArt439_2_f
  | chewingOrNasalTobaccoArt439_2_g
deriving DecidableEq, Repr

def isChargeableArt442Operation : Art442Operation → Bool
  | .domesticProductionSaleInRo => true
  | .importReleaseFreeCirculation => true
  | .icaInRo => true
  | .romanianWarehouseArt448_1ReleaseForConsumption => true
  | _ => false

def isArt443SubsequentOperation : Art442Operation → Bool
  | .subsequentExportOutsideEuArt443 => true
  | .subsequentIntraEuDeliveryArt443 => true
  | .returnOrMarketWithdrawalArt443 => true
  | _ => false

def isWarehouseOperation : Art442Operation → Bool
  | .romanianWarehouseArt448_1ReleaseForConsumption => true
  | .romanianWarehouseArt448_1SuspensionDispatch => true
  | _ => false

def isStampEligibleCategory : SingleNonHarmonizedCategory → Bool
  | .heatedTobaccoArt439_2_a => true
  | .chewingOrNasalTobaccoArt439_2_g => true
  | _ => false

/-- Checks whether the supplied pt. 170^3(28) settlement-unit evidence matches the chargeable operation. -/
def settlementUnitMatchesOperation (op : Art442Operation) (unit : StampSettlementUnitEvidence) : Bool :=
  match op, unit with
  | .domesticProductionSaleInRo, .domesticMonthlySoldQtyWithChargeabilityPt170_3_28_a => true
  | .romanianWarehouseArt448_1ReleaseForConsumption, .domesticMonthlySoldQtyWithChargeabilityPt170_3_28_a => true
  | .icaInRo, .intraEuMonthlyReceivedQtyWithChargeabilityPt170_3_28_b => true
  | .importReleaseFreeCirculation, .singleMarkedImportOperationPt170_3_28_c => true
  | _, _ => false

def positiveComponentCount (liq tob sub : Rat) : Nat :=
  (if liq > 0 then 1 else 0) + (if tob > 0 then 1 else 0) + (if sub > 0 then 1 else 0)

/-- Art. 442(1): the Annex 2 level of a category, dated by the acts that set it. -/
def annex2Level : SingleNonHarmonizedCategory → Schedule Nat
  | .heatedTobaccoArt439_2_a => heatedTobaccoExcise
  | .liquidArt439_2_b => vapingLiquidExcise
  | .tobaccoSubstituteArt439_2_c => tobaccoSubstituteExcise
  | .sugarBeverage5To8gArt439_2_d => sugarDrinkExcise5To8Grams
  | .sugarBeverageOver8gArt439_2_e => sugarDrinkExciseOver8Grams
  | .oralNicotinePouchesArt439_2_f => nicotinePouchExcise
  | .chewingOrNasalTobaccoArt439_2_g => chewingAndNasalTobaccoExcise

/-- Annex 2 level in lei on the chargeability day; `none` before the first stored level of the category. -/
def annex2UnitRateOpt (exigDay : Day) (cat : SingleNonHarmonizedCategory) : Option Rat :=
  match (annex2Level cat).on exigDay with
  | .inForce bani _ => some ((bani : Rat) / 100)
  | .beforeCoverage _ | .pendingAct _ => none

/-! ## 1. Art. 442(1), (4), (5) — Single-Product Non-Harmonized Excise & Stamp Deduction -/

structure SingleProductArt442Facts where
  chargeabilityDay : Day
  operation : Art442Operation
  category : SingleNonHarmonizedCategory
  nonHarmonizedExciseAlreadyCharged : Option Bool
  quantity : Rat
  usedStampValueLei : Rat
  stampValueExcludesVat : Option Bool
  stampsUsedOnChargeableQty : Option Bool
  stampSettlementUnit : Option StampSettlementUnitEvidence
deriving DecidableEq, Repr

inductive SingleProductArt442Status where
  | computed
  | zeroAlreadyTaxedOnceArt442_4
  | noNewChargeUnsoldOrSuspensionStock
  | noNewChargeReferToArt443Or448_2RefundProcedure
  | useDedicatedOralNicotineRuleArt442_6
  | invalidNegativeQuantityOrStampValue
  | inconsistentPositiveStampsOnZeroQuantity
  | ineligibleWarehouseRegimeArt448_1
  | rateNotPinnedPreEffectiveDate
  | stampDeductionNotAllowedForProduct
  | stampValueMustExcludeVatPt170_3_28
  | stampsNotUsedOnChargeableQtyPt170_3_28
  | stampDeductionDeferredNoQualifyingSaleInMonthPt170_3_28_a
  | stampDeductionBlockedPooledImportsPt170_3_28_c
  | stampSettlementUnitMismatchPt170_3_28
  | needsStampSettlementUnitEvidencePt170_3_28
  | unresolvedExcessStampExceedsGrossArt442_5
  | needsEvidence
deriving DecidableEq, Repr

structure SingleProductArt442Result where
  status : SingleProductArt442Status
  unitRateLei : Option Rat
  grossExciseLei : Option Rat
  deductibleStampLei : Option Rat
  excessStampOverGrossLei : Option Rat
  netPayableExciseLei : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Public evaluator for Fiscal Code Art. 442(1), (4), (5), Art. 444^1(11), Art. 448^1, and HG 1/2016
    pt. 170^3(28)(a)-(c) on single-product non-harmonized excises. Enforces bounded Annex 2 dates,
    single-charge rule, separate Art. 443/448^2 refund referrals, pt. 170^3(28) settlement-unit and
    qualifying-sale gates (preserving gross when stamp deduction is deferred), and surfaces the
    Art. 442(5) excess-stamp open question verbatim. -/
def evalArt442SingleProductExcise (f : SingleProductArt442Facts) : SingleProductArt442Result :=
  if f.category = .oralNicotinePouchesArt439_2_f then
    ⟨.useDedicatedOralNicotineRuleArt442_6, none, none, none, none, none, []⟩
  else if f.quantity < 0 ∨ f.usedStampValueLei < 0 then
    ⟨.invalidNegativeQuantityOrStampValue, none, none, none, none, none, []⟩
  else if isWarehouseOperation f.operation ∧ !isStampEligibleCategory f.category then
    ⟨.ineligibleWarehouseRegimeArt448_1, none, none, none, none, none, []⟩
  else if isArt443SubsequentOperation f.operation then
    ⟨.noNewChargeReferToArt443Or448_2RefundProcedure, none, none, none, none, none, []⟩
  else if !isChargeableArt442Operation f.operation then
    ⟨.noNewChargeUnsoldOrSuspensionStock, none, some 0, some 0, some 0, some 0, []⟩
  else match f.nonHarmonizedExciseAlreadyCharged with
  | some true =>
      ⟨.zeroAlreadyTaxedOnceArt442_4, none, some 0, some 0, some 0, some 0, []⟩
  | none =>
      ⟨.needsEvidence, none, none, none, none, none,
       [.inputFact "f_non_harmonized_excise_already_charged" []]⟩
  | some false =>
      match annex2UnitRateOpt f.chargeabilityDay f.category with
      | none => ⟨.rateNotPinnedPreEffectiveDate, none, none, none, none, none, []⟩
      | some rate =>
          let gross := f.quantity * rate
          if f.usedStampValueLei = 0 then
            ⟨.computed, some rate, some gross, some 0, some 0, some gross, []⟩
          else if !isStampEligibleCategory f.category then
            ⟨.stampDeductionNotAllowedForProduct, some rate, some gross, none, none, none, []⟩
          else if f.quantity = 0 then
            ⟨.inconsistentPositiveStampsOnZeroQuantity, some rate, some 0, none, none, none, []⟩
          else if f.stampValueExcludesVat = some false then
            ⟨.stampValueMustExcludeVatPt170_3_28, some rate, some gross, none, none, none, []⟩
          else if f.stampsUsedOnChargeableQty = some false then
            ⟨.stampsNotUsedOnChargeableQtyPt170_3_28, some rate, some gross, none, none, none, []⟩
          else match f.stampSettlementUnit with
          | none =>
              let mf : List FactKey :=
                (if f.stampValueExcludesVat.isNone then [.inputFact "f_stamp_value_excludes_vat" []] else []) ++
                (if f.stampsUsedOnChargeableQty.isNone then [.inputFact "f_stamps_used_on_chargeable_qty" []] else []) ++
                [.inputFact "f_stamp_settlement_unit" []]
              ⟨.needsStampSettlementUnitEvidencePt170_3_28, some rate, some gross, none, none, none, mf⟩
          | some .unknown =>
              ⟨.needsStampSettlementUnitEvidencePt170_3_28, some rate, some gross, none, none, none, []⟩
          | some .warehouseReleaseNotYetSoldInMonth =>
              if f.operation = .romanianWarehouseArt448_1ReleaseForConsumption then
                ⟨.stampDeductionDeferredNoQualifyingSaleInMonthPt170_3_28_a,
                 some rate, some gross, none, none, none, []⟩
              else
                ⟨.stampSettlementUnitMismatchPt170_3_28, some rate, some gross, none, none, none, []⟩
          | some .pooledMultipleImportsNotAllowedPt170_3_28_c =>
              if f.operation = .importReleaseFreeCirculation then
                ⟨.stampDeductionBlockedPooledImportsPt170_3_28_c,
                 some rate, some gross, none, none, none, []⟩
              else
                ⟨.stampSettlementUnitMismatchPt170_3_28, some rate, some gross, none, none, none, []⟩
          | some unit =>
              if !settlementUnitMatchesOperation f.operation unit then
                ⟨.stampSettlementUnitMismatchPt170_3_28, some rate, some gross, none, none, none, []⟩
              else if f.stampValueExcludesVat = none ∨ f.stampsUsedOnChargeableQty = none then
                let mf : List FactKey :=
                  (if f.stampValueExcludesVat.isNone then [.inputFact "f_stamp_value_excludes_vat" []] else []) ++
                  (if f.stampsUsedOnChargeableQty.isNone then [.inputFact "f_stamps_used_on_chargeable_qty" []] else [])
                ⟨.needsEvidence, some rate, some gross, none, none, none, mf⟩
              else if f.usedStampValueLei > gross then
                ⟨.unresolvedExcessStampExceedsGrossArt442_5,
                 some rate,
                 some gross,
                 none,
                 some (f.usedStampValueLei - gross),
                 none, []⟩
              else
                ⟨.computed,
                 some rate,
                 some gross,
                 some f.usedStampValueLei,
                 some 0,
                 some (gross - f.usedStampValueLei), []⟩

/-! ## 2. Art. 442(1), (4), (5) & HG 1/2016 pt. 165(6), pt. 170^3(28) — Mixed Refills & Stamp Allocation -/

structure MixedRefillArt442Facts where
  chargeabilityDay : Day
  operation : Art442Operation
  nonHarmonizedExciseAlreadyCharged : Option Bool
  liquidMl : Rat
  heatedTobaccoKg : Rat
  tobaccoSubstituteKg : Rat
  usedStampValueLei : Rat
  stampValueExcludesVat : Option Bool
  stampsUsedOnChargeableQty : Option Bool
  stampSettlementUnit : Option StampSettlementUnitEvidence
deriving DecidableEq, Repr

inductive MixedRefillArt442Status where
  | computed
  | zeroAlreadyTaxedOnceArt442_4
  | noNewChargeUnsoldOrSuspensionStock
  | noNewChargeReferToArt443Or448_2RefundProcedure
  | notAMixedRefillRequiresAtLeastTwoPositiveComponents
  | invalidNegativeQuantityOrStampValue
  | ineligibleWarehouseRegimeNoHeatedTobacco
  | rateNotPinnedPreEffectiveDate
  | stampDeductionRequiresHeatedTobaccoComponent
  | stampValueMustExcludeVatPt170_3_28
  | stampsNotUsedOnChargeableQtyPt170_3_28
  | stampDeductionDeferredNoQualifyingSaleInMonthPt170_3_28_a
  | stampDeductionBlockedPooledImportsPt170_3_28_c
  | stampSettlementUnitMismatchPt170_3_28
  | needsStampSettlementUnitEvidencePt170_3_28
  | unresolvedMixedRefillExcessStampExceedsTobaccoComponent
  | needsEvidence
deriving DecidableEq, Repr

structure MixedRefillArt442Result where
  status : MixedRefillArt442Status
  liquidGrossLei : Option Rat
  heatedTobaccoGrossLei : Option Rat
  tobaccoSubstituteGrossLei : Option Rat
  totalGrossExciseLei : Option Rat
  deductibleStampLei : Option Rat
  excessStampOverHeatedTobaccoLei : Option Rat
  netPayableExciseLei : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Public evaluator for mixed vaping/inhalation refills containing at least two positive Art. 439(2)(a)-(c)
    components under Art. 442(1), (4), (5), Art. 444^1(11), HG 1/2016 pt. 165(6), (8) and pt. 170^3(28)(a)-(c).
    Rejects single-component or empty mixes, enforces pt. 170^3(28) settlement-unit and sale gates, separates
    Art. 443/448^2 refund operations, and surfaces the Art. 442(5) open question when valid stamps exceed
    the heated-tobacco component gross duty. -/
def evalArt442MixedRefillExcise (f : MixedRefillArt442Facts) : MixedRefillArt442Result :=
  if f.liquidMl < 0 ∨ f.heatedTobaccoKg < 0 ∨ f.tobaccoSubstituteKg < 0 ∨ f.usedStampValueLei < 0 then
    ⟨.invalidNegativeQuantityOrStampValue, none, none, none, none, none, none, none, []⟩
  else if positiveComponentCount f.liquidMl f.heatedTobaccoKg f.tobaccoSubstituteKg < 2 then
    ⟨.notAMixedRefillRequiresAtLeastTwoPositiveComponents, none, none, none, none, none, none, none, []⟩
  else if isWarehouseOperation f.operation ∧ f.heatedTobaccoKg = 0 then
    -- HG 1/2016 pt. 165(8): Romanian fiscal warehouse regime applies to mixed refills containing lit. a)
    ⟨.ineligibleWarehouseRegimeNoHeatedTobacco, none, none, none, none, none, none, none, []⟩
  else if isArt443SubsequentOperation f.operation then
    ⟨.noNewChargeReferToArt443Or448_2RefundProcedure, none, none, none, none, none, none, none, []⟩
  else if !isChargeableArt442Operation f.operation then
    ⟨.noNewChargeUnsoldOrSuspensionStock, some 0, some 0, some 0, some 0, some 0, some 0, some 0, []⟩
  else match f.nonHarmonizedExciseAlreadyCharged with
  | some true =>
      ⟨.zeroAlreadyTaxedOnceArt442_4, some 0, some 0, some 0, some 0, some 0, some 0, some 0, []⟩
  | none =>
      ⟨.needsEvidence, none, none, none, none, none, none, none,
       [.inputFact "f_non_harmonized_excise_already_charged" []]⟩
  | some false =>
      match annex2UnitRateOpt f.chargeabilityDay .liquidArt439_2_b,
            annex2UnitRateOpt f.chargeabilityDay .heatedTobaccoArt439_2_a,
            annex2UnitRateOpt f.chargeabilityDay .tobaccoSubstituteArt439_2_c with
      | some liqRate, some tobRate, some subRate =>
          let liqGross := f.liquidMl * liqRate
          let tobGross := f.heatedTobaccoKg * tobRate
          let subGross := f.tobaccoSubstituteKg * subRate
          let totalGross := liqGross + tobGross + subGross
          if f.usedStampValueLei = 0 then
            ⟨.computed, some liqGross, some tobGross, some subGross, some totalGross,
             some 0, some 0, some totalGross, []⟩
          else if f.heatedTobaccoKg = 0 then
            ⟨.stampDeductionRequiresHeatedTobaccoComponent,
             some liqGross, some tobGross, some subGross, some totalGross, none, none, none, []⟩
          else if f.stampValueExcludesVat = some false then
            ⟨.stampValueMustExcludeVatPt170_3_28,
             some liqGross, some tobGross, some subGross, some totalGross, none, none, none, []⟩
          else if f.stampsUsedOnChargeableQty = some false then
            ⟨.stampsNotUsedOnChargeableQtyPt170_3_28,
             some liqGross, some tobGross, some subGross, some totalGross, none, none, none, []⟩
          else match f.stampSettlementUnit with
          | none =>
              let mf : List FactKey :=
                (if f.stampValueExcludesVat.isNone then [.inputFact "f_stamp_value_excludes_vat" []] else []) ++
                (if f.stampsUsedOnChargeableQty.isNone then [.inputFact "f_stamps_used_on_chargeable_qty" []] else []) ++
                [.inputFact "f_stamp_settlement_unit" []]
              ⟨.needsStampSettlementUnitEvidencePt170_3_28,
               some liqGross, some tobGross, some subGross, some totalGross, none, none, none, mf⟩
          | some .unknown =>
              ⟨.needsStampSettlementUnitEvidencePt170_3_28,
               some liqGross, some tobGross, some subGross, some totalGross, none, none, none, []⟩
          | some .warehouseReleaseNotYetSoldInMonth =>
              if f.operation = .romanianWarehouseArt448_1ReleaseForConsumption then
                ⟨.stampDeductionDeferredNoQualifyingSaleInMonthPt170_3_28_a,
                 some liqGross, some tobGross, some subGross, some totalGross, none, none, none, []⟩
              else
                ⟨.stampSettlementUnitMismatchPt170_3_28,
                 some liqGross, some tobGross, some subGross, some totalGross, none, none, none, []⟩
          | some .pooledMultipleImportsNotAllowedPt170_3_28_c =>
              if f.operation = .importReleaseFreeCirculation then
                ⟨.stampDeductionBlockedPooledImportsPt170_3_28_c,
                 some liqGross, some tobGross, some subGross, some totalGross, none, none, none, []⟩
              else
                ⟨.stampSettlementUnitMismatchPt170_3_28,
                 some liqGross, some tobGross, some subGross, some totalGross, none, none, none, []⟩
          | some unit =>
              if !settlementUnitMatchesOperation f.operation unit then
                ⟨.stampSettlementUnitMismatchPt170_3_28,
                 some liqGross, some tobGross, some subGross, some totalGross, none, none, none, []⟩
              else if f.stampValueExcludesVat = none ∨ f.stampsUsedOnChargeableQty = none then
                let mf : List FactKey :=
                  (if f.stampValueExcludesVat.isNone then [.inputFact "f_stamp_value_excludes_vat" []] else []) ++
                  (if f.stampsUsedOnChargeableQty.isNone then [.inputFact "f_stamps_used_on_chargeable_qty" []] else [])
                ⟨.needsEvidence,
                 some liqGross, some tobGross, some subGross, some totalGross, none, none, none, mf⟩
              else if f.usedStampValueLei > tobGross then
                ⟨.unresolvedMixedRefillExcessStampExceedsTobaccoComponent,
                 some liqGross,
                 some tobGross,
                 some subGross,
                 some totalGross,
                 none,
                 some (f.usedStampValueLei - tobGross),
                 none, []⟩
              else
                ⟨.computed,
                 some liqGross,
                 some tobGross,
                 some subGross,
                 some totalGross,
                 some f.usedStampValueLei,
                 some 0,
                 some (totalGross - f.usedStampValueLei), []⟩
      | _, _, _ =>
          ⟨.rateNotPinnedPreEffectiveDate, none, none, none, none, none, none, none, []⟩

/-! ## 3. Art. 442(6) & Art. 439(2)(f) — Oral Nicotine Pouches (Solid Substrate Tax Base) -/

/-- Statutory tax base input under Art. 442(6): nicotine-containing solid substrate inside NC 2404 91 90 pouches.
    Gross retail pack weight alone (without excluding pouch fleece, tin and packaging) is rejected. -/
inductive OralNicotineSubstrateFacts where
  | directSolidSubstrateGrams (solidSubstrateGrams : Rat)
  | perPouchSolidSubstrate (pouchCount : Nat) (solidSubstrateGramsPerPouch : Rat)
  | grossPackMinusNonSubstrate (grossPackGrams : Rat) (nonSubstrateAndPackagingGrams : Rat)
  | grossPackWeightOnlyNoBreakdown
deriving DecidableEq, Repr

structure OralNicotineArt442Facts where
  chargeabilityDay : Day
  operation : Art442Operation
  nonHarmonizedExciseAlreadyCharged : Option Bool
  classifiedUnderCn2404_91_90 : Option Bool
  containsTobacco : Option Bool
  packagedInOralPouches : Option Bool
  substrate : OralNicotineSubstrateFacts
deriving DecidableEq, Repr

inductive OralNicotineArt442Status where
  | computed
  | zeroAlreadyTaxedOnceArt442_4
  | noNewChargeUnsoldOrSuspensionStock
  | noNewChargeReferToArt443Or448_2RefundProcedure
  | outsideArt439_2_fNotCn2404_91_90
  | outsideArt439_2_fContainsTobacco
  | outsideArt439_2_fNotPackagedInOralPouches
  | ineligibleWarehouseRegimeArt448_1
  | needsSolidSubstrateBreakdownArt442_6
  | invalidNegativeOrExceedingTareWeight
  | rateNotPinnedPreEffectiveDate
  | needsEvidence
deriving DecidableEq, Repr

structure OralNicotineArt442Result where
  status : OralNicotineArt442Status
  solidSubstrateKg : Option Rat
  unitRateLeiPerKg : Option Rat
  exciseDueLei : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Derives the exact solid substrate mass in kilograms under Art. 442(6), or reports invalid/missing breakdown. -/
def deriveSolidSubstrateKg : OralNicotineSubstrateFacts → Option (Option Rat)
  -- outer `none` = gross pack only (missing breakdown); `some none` = invalid negative/tare weight; `some (some kg)` = valid exact kg
  | .directSolidSubstrateGrams g =>
      if g < 0 then some none else some (some (g / 1000))
  | .perPouchSolidSubstrate pouches gPerPouch =>
      if gPerPouch < 0 then some none else some (some (((pouches : Rat) * gPerPouch) / 1000))
  | .grossPackMinusNonSubstrate grossG nonSubG =>
      if grossG < 0 ∨ nonSubG < 0 ∨ nonSubG > grossG then some none
      else some (some ((grossG - nonSubG) / 1000))
  | .grossPackWeightOnlyNoBreakdown => none

/-- Extracts the physical solid substrate mass in kg when valid and proven, or `none` otherwise
    (never fabricates `0 kg` on zero-additional-duty or refund-referral branches). -/
def preservedSubstrateKgOpt (s : OralNicotineSubstrateFacts) : Option Rat :=
  match deriveSolidSubstrateKg s with
  | some (some kg) => some kg
  | _ => none

/-- Public evaluator for Fiscal Code Art. 442(6), Art. 442(1), (4) and Art. 439(2)(f) oral nicotine pouches.
    Preserves the valid physical solid-substrate mass (or `none` when unproven/invalid) independently of
    zero-additional-duty or Art. 443 referral outcomes. -/
def evalArt442OralNicotineExcise (f : OralNicotineArt442Facts) : OralNicotineArt442Result :=
  let measuredKg := preservedSubstrateKgOpt f.substrate
  if f.classifiedUnderCn2404_91_90 = some false then
    ⟨.outsideArt439_2_fNotCn2404_91_90, measuredKg, none, none, []⟩
  else if f.containsTobacco = some true then
    ⟨.outsideArt439_2_fContainsTobacco, measuredKg, none, none, []⟩
  else if f.packagedInOralPouches = some false then
    ⟨.outsideArt439_2_fNotPackagedInOralPouches, measuredKg, none, none, []⟩
  else if isWarehouseOperation f.operation then
    ⟨.ineligibleWarehouseRegimeArt448_1, measuredKg, none, none, []⟩
  else if isArt443SubsequentOperation f.operation then
    ⟨.noNewChargeReferToArt443Or448_2RefundProcedure, measuredKg, none, none, []⟩
  else if !isChargeableArt442Operation f.operation then
    ⟨.noNewChargeUnsoldOrSuspensionStock, measuredKg, none, some 0, []⟩
  else match f.nonHarmonizedExciseAlreadyCharged with
  | some true =>
      ⟨.zeroAlreadyTaxedOnceArt442_4, measuredKg, none, some 0, []⟩
  | none =>
      ⟨.needsEvidence, measuredKg, none, none,
       [.inputFact "f_non_harmonized_excise_already_charged" []]⟩
  | some false =>
      if f.classifiedUnderCn2404_91_90 = none ∨
         f.containsTobacco = none ∨
         f.packagedInOralPouches = none then
        let mf : List FactKey :=
          (if f.classifiedUnderCn2404_91_90.isNone then [.inputFact "f_classified_under_cn2404_91_90" []] else []) ++
          (if f.containsTobacco.isNone then [.inputFact "f_contains_tobacco" []] else []) ++
          (if f.packagedInOralPouches.isNone then [.inputFact "f_packaged_in_oral_pouches" []] else [])
        ⟨.needsEvidence, measuredKg, none, none, mf⟩
      else match deriveSolidSubstrateKg f.substrate with
      | none =>
          ⟨.needsSolidSubstrateBreakdownArt442_6, none, none, none, []⟩
      | some none =>
          ⟨.invalidNegativeOrExceedingTareWeight, none, none, none, []⟩
      | some (some kg) =>
          match annex2UnitRateOpt f.chargeabilityDay .oralNicotinePouchesArt439_2_f with
          | none => ⟨.rateNotPinnedPreEffectiveDate, some kg, none, none, []⟩
          | some rate => ⟨.computed, some kg, some rate, some (kg * rate), []⟩

/-! ## Kernel-Verified Invariants & Counterexample Regressions -/

/-- Finding 1 regression: warehouse release without a qualifying monthly sale preserves gross duty
    and defers stamp deduction; pooled imports are blocked rather than consuming excess stamps;
    incompatible operation/evidence pairings return `stampSettlementUnitMismatchPt170_3_28`;
    unknown settlement unit returns `needsStampSettlementUnitEvidencePt170_3_28`. -/
theorem finding1_warehouse_no_sale_and_pooled_imports_blocked :
    evalArt442SingleProductExcise
      ⟨ymd 2026 4 1, .romanianWarehouseArt448_1ReleaseForConsumption, .heatedTobaccoArt439_2_a,
       some false, 1, 1, some true, some true, some .warehouseReleaseNotYetSoldInMonth⟩ =
      ⟨.stampDeductionDeferredNoQualifyingSaleInMonthPt170_3_28_a,
       some ((119828 : Rat) / 100), some ((119828 : Rat) / 100), none, none, none, []⟩ ∧
    evalArt442SingleProductExcise
      ⟨ymd 2026 4 1, .importReleaseFreeCirculation, .heatedTobaccoArt439_2_a,
       some false, 1, 121, some true, some true, some .pooledMultipleImportsNotAllowedPt170_3_28_c⟩ =
      ⟨.stampDeductionBlockedPooledImportsPt170_3_28_c,
       some ((119828 : Rat) / 100), some ((119828 : Rat) / 100), none, none, none, []⟩ ∧
    evalArt442SingleProductExcise
      ⟨ymd 2026 4 1, .icaInRo, .heatedTobaccoArt439_2_a,
       some false, 1, 1, some true, some true, some .warehouseReleaseNotYetSoldInMonth⟩ =
      ⟨.stampSettlementUnitMismatchPt170_3_28,
       some ((119828 : Rat) / 100), some ((119828 : Rat) / 100), none, none, none, []⟩ ∧
    evalArt442SingleProductExcise
      ⟨ymd 2026 4 1, .domesticProductionSaleInRo, .heatedTobaccoArt439_2_a,
       some false, 1, 1, some true, some true, some .pooledMultipleImportsNotAllowedPt170_3_28_c⟩ =
      ⟨.stampSettlementUnitMismatchPt170_3_28,
       some ((119828 : Rat) / 100), some ((119828 : Rat) / 100), none, none, none, []⟩ ∧
    evalArt442MixedRefillExcise
      ⟨ymd 2026 4 1, .importReleaseFreeCirculation, some false, 10, (1 : Rat) / 10, 0,
       1, some true, some true, some .warehouseReleaseNotYetSoldInMonth⟩ =
      ⟨.stampSettlementUnitMismatchPt170_3_28,
       some ((131 : Rat) / 10), some ((119828 : Rat) / 1000), some 0, some ((132928 : Rat) / 1000),
       none, none, none, []⟩ ∧
    (evalArt442SingleProductExcise
      ⟨ymd 2026 4 1, .importReleaseFreeCirculation, .heatedTobaccoArt439_2_a,
       some false, 1, 1, some true, some true, some .unknown⟩).status =
      .needsStampSettlementUnitEvidencePt170_3_28 ∧
    (evalArt442MixedRefillExcise
      ⟨ymd 2026 4 1, .domesticProductionSaleInRo, some false, 10, (1 : Rat) / 10, 0,
       1, some true, some true, some .unknown⟩).status =
      .needsStampSettlementUnitEvidencePt170_3_28 := by
  decide +kernel

/-- Finding 2 regression: subsequent exports, intra-EU deliveries, and returns/withdrawals never
    certify unconditional Art. 443 exemption or extinguish prior liability. -/
theorem finding2_art443_subsequent_ops_never_certify_unconditional_relief :
    (evalArt442SingleProductExcise
      ⟨ymd 2026 4 1, .subsequentExportOutsideEuArt443, .heatedTobaccoArt439_2_a,
       some true, 1, 0, none, none, none⟩) =
      ⟨.noNewChargeReferToArt443Or448_2RefundProcedure, none, none, none, none, none, []⟩ ∧
    (evalArt442MixedRefillExcise
      ⟨ymd 2026 4 1, .subsequentIntraEuDeliveryArt443, some true, 10, (1 : Rat) / 10, (2 : Rat) / 100,
       0, none, none, none⟩).status =
      .noNewChargeReferToArt443Or448_2RefundProcedure := by
  decide +kernel

/-- Finding 3 regression: setting prior charge to true or market withdrawal NEVER turns a measured
    0.01 kg pouch substrate into 0 kg, nor invents 0 kg on gross-only or invalid-tare inputs. -/
theorem finding3_oral_nicotine_preserves_physical_mass_and_never_invents_zero :
    evalArt442OralNicotineExcise
      ⟨ymd 2026 4 1, .icaInRo, some true, some true, some false, some true,
       .perPouchSolidSubstrate 20 ((1 : Rat) / 2)⟩ =
      ⟨.zeroAlreadyTaxedOnceArt442_4, some ((1 : Rat) / 100), none, some 0, []⟩ ∧
    evalArt442OralNicotineExcise
      ⟨ymd 2026 4 1, .returnOrMarketWithdrawalArt443, some true, some true, some false, some true,
       .perPouchSolidSubstrate 20 ((1 : Rat) / 2)⟩ =
      ⟨.noNewChargeReferToArt443Or448_2RefundProcedure, some ((1 : Rat) / 100), none, none, []⟩ ∧
    evalArt442OralNicotineExcise
      ⟨ymd 2026 4 1, .icaInRo, some true, some true, some false, some true,
       .grossPackMinusNonSubstrate 14 15⟩ =
      ⟨.zeroAlreadyTaxedOnceArt442_4, none, none, some 0, []⟩ := by
  decide +kernel

/-- Finding 4 regression: single-ingredient and empty mixes are rejected as not a mixed refill;
    legitimate (b)+(c) computes cleanly while rejecting stamps on zero heated tobacco. -/
theorem finding4_mixed_refill_requires_at_least_two_positive_components :
    (evalArt442MixedRefillExcise
      ⟨ymd 2026 4 1, .domesticProductionSaleInRo, some false, 10, 0, 0, 0, none, none, none⟩).status =
      .notAMixedRefillRequiresAtLeastTwoPositiveComponents ∧
    (evalArt442MixedRefillExcise
      ⟨ymd 2026 4 1, .domesticProductionSaleInRo, some false, 0, 0, 0, 0, none, none, none⟩).status =
      .notAMixedRefillRequiresAtLeastTwoPositiveComponents ∧
    (evalArt442MixedRefillExcise
      ⟨ymd 2026 4 1, .domesticProductionSaleInRo, some false, 10, 0, (2 : Rat) / 100, 1,
       some true, some true, some .domesticMonthlySoldQtyWithChargeabilityPt170_3_28_a⟩).status =
      .stampDeductionRequiresHeatedTobaccoComponent := by
  decide +kernel

/-- Annex 2 in the wording of OUG 54/2026 (Art. 10(1) pct. 13, (4)): every day from 1 April 2027 takes its levels,
    and never those of 1 April 2026; the two brackets of sugar drinks do not change. -/
theorem annex2_levels_in_the_wording_of_oug_54_2026 (d : Day) (hd : ymd 2027 4 1 ≤ d) :
    annex2UnitRateOpt d .liquidArt439_2_b = some 3 ∧
    annex2UnitRateOpt d .heatedTobaccoArt439_2_a = some ((148794 : Rat) / 100) ∧
    annex2UnitRateOpt d .tobaccoSubstituteArt439_2_c = some ((148794 : Rat) / 100) ∧
    annex2UnitRateOpt d .sugarBeverage5To8gArt439_2_d = some ((484 : Rat) / 10) ∧
    annex2UnitRateOpt d .sugarBeverageOver8gArt439_2_e = some ((726 : Rat) / 10) ∧
    annex2UnitRateOpt d .oralNicotinePouchesArt439_2_f = some ((1575 : Rat) / 10) ∧
    annex2UnitRateOpt d .chewingOrNasalTobaccoArt439_2_g = some ((148794 : Rat) / 100) := by
  have started (day : Day) (h : day ≤ ymd 2027 4 1) : day ≤ d := Int.le_trans h hd
  have h1 := started (ymd 2025 8 1) (by decide)
  have h2 := started (ymd 2025 12 15) (by decide)
  have h3 := started (ymd 2026 4 1) (by decide)
  simp only [annex2UnitRateOpt, annex2Level, Schedule.on, Schedule.stepOn, heatedTobaccoExcise, vapingLiquidExcise,
    tobaccoSubstituteExcise, sugarDrinkExcise5To8Grams, sugarDrinkExciseOver8Grams, nicotinePouchExcise,
    chewingAndNasalTobaccoExcise, List.foldl, Option.any_none, Int.not_lt.mpr h1, Int.not_lt.mpr h2, h3, hd,
    ↓reduceIte, Bool.false_eq_true]
  decide +kernel

/-- Levels on both sides of 1 April 2027: 10 ml of liquid owe 13.10 lei on 31 March and 30 lei on 1 April; a refill
    of 10 ml and 0.1 kg of heated tobacco 132.928 and 178.794; 10 kg of nicotine pouches 1,260 and 1,575. The level
    of chewing tobacco starts on 15 December 2025, at 1,172.45 lei per kg (OUG 68/2025 Art. I pct. 20, Art. V(1)). -/
theorem annex2_levels_start_on_their_first_day :
    let liquid (day : Day) := (evalArt442SingleProductExcise
      ⟨day, .domesticProductionSaleInRo, .liquidArt439_2_b, some false, 10, 0, none, none, none⟩).netPayableExciseLei
    let refill (day : Day) := (evalArt442MixedRefillExcise
      ⟨day, .domesticProductionSaleInRo, some false, 10, (1 : Rat) / 10, 0, 0, none, none, none⟩).netPayableExciseLei
    let pouches (day : Day) := (evalArt442OralNicotineExcise
      ⟨day, .icaInRo, some false, some true, some false, some true, .directSolidSubstrateGrams 10000⟩).exciseDueLei
    liquid (ymd 2027 3 31) = some ((131 : Rat) / 10) ∧ liquid (ymd 2027 4 1) = some 30 ∧
    refill (ymd 2027 3 31) = some ((132928 : Rat) / 1000) ∧ refill (ymd 2027 4 1) = some ((178794 : Rat) / 1000) ∧
    pouches (ymd 2027 3 31) = some 1260 ∧ pouches (ymd 2027 4 1) = some 1575 ∧
    (evalArt442SingleProductExcise ⟨ymd 2025 7 31, .domesticProductionSaleInRo, .liquidArt439_2_b, some false,
      10, 0, none, none, none⟩).status = .rateNotPinnedPreEffectiveDate ∧
    (evalArt442SingleProductExcise ⟨ymd 2025 12 14, .domesticProductionSaleInRo, .chewingOrNasalTobaccoArt439_2_g,
      some false, 1, 0, none, none, none⟩).status = .rateNotPinnedPreEffectiveDate ∧
    (evalArt442SingleProductExcise ⟨ymd 2025 12 15, .domesticProductionSaleInRo, .chewingOrNasalTobaccoArt439_2_g,
      some false, 1, 0, none, none, none⟩).netPayableExciseLei = some ((117245 : Rat) / 100) := by
  decide +kernel

/-- Art. 442(5) open-question honesty invariant: whenever `evalArt442MixedRefillExcise` returns
    `unresolvedMixedRefillExcessStampExceedsTobaccoComponent`, both `deductibleStampLei` and
    `netPayableExciseLei` are `none` (never silently offsetting other refill components). -/
theorem mixed_refill_excess_stamps_never_silently_offset
    (f : MixedRefillArt442Facts)
    (h : (evalArt442MixedRefillExcise f).status = .unresolvedMixedRefillExcessStampExceedsTobaccoComponent) :
    (evalArt442MixedRefillExcise f).deductibleStampLei = none ∧
    (evalArt442MixedRefillExcise f).netPayableExciseLei = none := by
  unfold evalArt442MixedRefillExcise at h ⊢
  by_cases hneg : f.liquidMl < 0 ∨ f.heatedTobaccoKg < 0 ∨ f.tobaccoSubstituteKg < 0 ∨ f.usedStampValueLei < 0
  · simp [hneg] at h
  · simp only [hneg, ↓reduceIte] at h ⊢
    by_cases hcnt : positiveComponentCount f.liquidMl f.heatedTobaccoKg f.tobaccoSubstituteKg < 2
    · simp [hcnt] at h
    · simp only [hcnt, ↓reduceIte] at h ⊢
      by_cases hwh : isWarehouseOperation f.operation ∧ f.heatedTobaccoKg = 0
      · simp [hwh] at h
      · simp only [hwh, ↓reduceIte] at h ⊢
        by_cases h443 : isArt443SubsequentOperation f.operation
        · simp [h443] at h
        · simp only [h443] at h ⊢
          by_cases hchg : !isChargeableArt442Operation f.operation
          · simp [hchg] at h
          · simp only [hchg] at h ⊢
            cases hprev : f.nonHarmonizedExciseAlreadyCharged with
            | none => simp [hprev] at h
            | some b =>
                cases b with
                | true => simp [hprev] at h
                | false =>
                    simp only [hprev] at h ⊢
                    cases hr1 : annex2UnitRateOpt f.chargeabilityDay .liquidArt439_2_b with
                    | none => simp [hr1] at h
                    | some liqRate =>
                        cases hr2 : annex2UnitRateOpt f.chargeabilityDay .heatedTobaccoArt439_2_a with
                        | none => simp [hr1, hr2] at h
                        | some tobRate =>
                            cases hr3 : annex2UnitRateOpt f.chargeabilityDay .tobaccoSubstituteArt439_2_c with
                            | none => simp [hr1, hr2, hr3] at h
                            | some subRate =>
                                simp only [hr1, hr2, hr3] at h ⊢
                                by_cases hz : f.usedStampValueLei = 0
                                · simp [hz] at h
                                · simp only [hz, ↓reduceIte] at h ⊢
                                  by_cases hht : f.heatedTobaccoKg = 0
                                  · simp [hht] at h
                                  · simp only [hht, ↓reduceIte] at h ⊢
                                    by_cases hvat : f.stampValueExcludesVat = some false
                                    · simp [hvat] at h
                                    · simp only [hvat, ↓reduceIte] at h ⊢
                                      by_cases hqty : f.stampsUsedOnChargeableQty = some false
                                      · simp [hqty] at h
                                      · simp only [hqty, ↓reduceIte] at h ⊢
                                        cases hsu : f.stampSettlementUnit with
                                        | none => simp [hsu] at h
                                        | some su =>
                                            cases su with
                                            | warehouseReleaseNotYetSoldInMonth =>
                                                by_cases hop : f.operation = .romanianWarehouseArt448_1ReleaseForConsumption <;>
                                                  simp [hsu, hop] at h
                                            | pooledMultipleImportsNotAllowedPt170_3_28_c =>
                                                by_cases hop : f.operation = .importReleaseFreeCirculation <;>
                                                  simp [hsu, hop] at h
                                            | unknown => simp [hsu] at h
                                            | domesticMonthlySoldQtyWithChargeabilityPt170_3_28_a
                                            | intraEuMonthlyReceivedQtyWithChargeabilityPt170_3_28_b
                                            | singleMarkedImportOperationPt170_3_28_c =>
                                                simp only [hsu, Bool.false_eq_true, ↓reduceIte] at h ⊢
                                                split at h
                                                · simp at h
                                                · rename_i hm
                                                  simp only [hm]
                                                  by_cases hmiss : f.stampValueExcludesVat = none ∨ f.stampsUsedOnChargeableQty = none
                                                  · simp [hmiss] at h
                                                  · simp only [hmiss, ↓reduceIte] at h ⊢
                                                    by_cases hex : f.usedStampValueLei > f.heatedTobaccoKg * tobRate
                                                    · simp [hex]
                                                    · simp [hex] at h

/-- Kernel-verified concrete examples covering Art. 442(1), (4), (5) open question, and (6). -/
theorem art442_examples :
    -- 1. Art. 442(1)+(5) heated tobacco sold domestically in April 2026: 10 kg * 1198.28 - 500 = 11482.80
    evalArt442SingleProductExcise
      ⟨ymd 2026 4 1, .domesticProductionSaleInRo, .heatedTobaccoArt439_2_a, some false,
       10, 500, some true, some true, some .domesticMonthlySoldQtyWithChargeabilityPt170_3_28_a⟩ =
      ⟨.computed, some ((119828 : Rat) / 100), some ((119828 : Rat) / 10),
       some 500, some 0, some ((114828 : Rat) / 10), []⟩ ∧
    -- 2. Art. 442(5) OPEN QUESTION on mixed refill within valid monthly domestic sale unit
    evalArt442MixedRefillExcise
      ⟨ymd 2026 4 1, .domesticProductionSaleInRo, some false, 100, (1 : Rat) / 10, 0,
       150, some true, some true, some .domesticMonthlySoldQtyWithChargeabilityPt170_3_28_a⟩ =
      ⟨.unresolvedMixedRefillExcessStampExceedsTobaccoComponent,
       some 131, some ((119828 : Rat) / 1000), some 0, some ((250828 : Rat) / 1000),
       none, some ((30172 : Rat) / 1000), none, []⟩ ∧
    -- 3. Art. 442(5) compliant mixed refill: 100 ml liquid (131) + 0.1 kg heated tobacco (119.828) - 100 = 150.828
    evalArt442MixedRefillExcise
      ⟨ymd 2026 4 1, .domesticProductionSaleInRo, some false, 100, (1 : Rat) / 10, 0,
       100, some true, some true, some .domesticMonthlySoldQtyWithChargeabilityPt170_3_28_a⟩ =
      ⟨.computed,
       some 131, some ((119828 : Rat) / 1000), some 0, some ((250828 : Rat) / 1000),
       some 100, some 0, some ((150828 : Rat) / 1000), []⟩ ∧
    -- 4. Art. 442(6) oral nicotine pouches: 20,000 * 0.5 g = 10 kg * 126 = 1260 lei on 2026-04-01
    evalArt442OralNicotineExcise
      ⟨ymd 2026 4 1, .icaInRo, some false, some true, some false, some true,
       .perPouchSolidSubstrate 20000 ((1 : Rat) / 2)⟩ =
      ⟨.computed, some 10, some 126, some 1260, []⟩ := by
  decide +kernel

theorem art442_missing_facts_checks :
    (evalArt442SingleProductExcise
      ⟨ymd 2026 4 1, .domesticProductionSaleInRo, .heatedTobaccoArt439_2_a, none,
       10, 0, none, none, none⟩).missingFacts =
      [.inputFact "f_non_harmonized_excise_already_charged" []] ∧
    (evalArt442SingleProductExcise
      ⟨ymd 2026 4 1, .domesticProductionSaleInRo, .heatedTobaccoArt439_2_a, some false,
       10, 500, none, some true, none⟩).missingFacts =
      [.inputFact "f_stamp_value_excludes_vat" [], .inputFact "f_stamp_settlement_unit" []] ∧
    (evalArt442OralNicotineExcise
      ⟨ymd 2026 4 1, .icaInRo, some false, none, some false, none,
       .perPouchSolidSubstrate 20000 ((1 : Rat) / 2)⟩).missingFacts =
      [.inputFact "f_classified_under_cn2404_91_90" [], .inputFact "f_packaged_in_oral_pouches" []] := by
  decide +kernel

end RoFiscal.Articles.Art442
