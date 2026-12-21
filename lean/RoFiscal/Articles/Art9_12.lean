-- ABOUTME: Implements Fiscal Code Arts. 9, 10, 11, and 12 (Titlul I general provisions: RON/EUR special-regime currency & BNR FX rules, taxable cash/in-kind valuation, Art. 11(5)/(11) direct-tax scope & CJEU case-law mandate, Art. 11(6)-(9) & HG 1/2016 Title I pct. 5^1 inactive/cancelled-VAT rules, and Art. 12(a)-(s-comma) Romanian-source rules).
-- ABOUTME: Pins all 20 active statutory leaves against RoFiscal.Generated.CF.T01.tree with explicit pendingEvidence vs notApplicable vs invalidInput outcomes, pure-delegation/interpretation boundaries (Arts. 11(1),(3),(10),(12),(13)), and universal kernel-checked Lean proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T01
import RoFiscal.Resolve.Resolve

namespace RoFiscal.Articles.Art9_12

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T01.tree`)

All 20 active leaves of Fiscal Code Arts. 9 (4), 10 (2), 11 (13), and 12 (1) from the
10 Dec 2026 snapshot pinned and kernel-verified against `RoFiscal.Generated.CF.T01.tree`.
-/

private def art9_12Cites : List Cite := [
  -- Art. 9 (4 active leaves)
  { art :=  900, para :=  100, textSha := 0x1d3e444733655192e685890c2c2624225075f96dba161df663fa6eb263932d79 }, -- Art. 9(1)
  { art :=  900, para :=  200, textSha := 0x845f91eb76e1da5d700262d7edfca5c79679250d4440f59e3f4784f248da3fbd }, -- Art. 9(2)
  { art :=  900, para :=  300, textSha := 0x59f71bff25d19992ce6d8c09541d0f529921cee76a544dd1fe16aba6966e776d }, -- Art. 9(3)
  { art :=  900, para :=  400, textSha := 0xa2505d0eddd5f9bf8f8d69b1779e10d0e1b5d84ed6b303a4273025895cc2d53a }, -- Art. 9(4)
  -- Art. 10 (2 active leaves)
  { art := 1000, para :=  100, textSha := 0xbbbc81b7e7f0908c9131f9167e2176783964c4cf3156f82fe2f14c3b30526f55 }, -- Art. 10(1)
  { art := 1000, para :=  200, textSha := 0x42ff05607c0c5626c311d191ebd673f5d8dc13e6956609eabd0bddc0d5a04333 }, -- Art. 10(2)
  -- Art. 11 (13 active leaves)
  { art := 1100, para :=  100, textSha := 0xaa479bb6bb44401409f963294afce3264c49299eb314093cea35916603d884f5 }, -- Art. 11(1)
  { art := 1100, para :=  200, textSha := 0x392adac0d8d7d272df937615f773560589c43609f35faf5210d7fb78699d1869 }, -- Art. 11(2)
  { art := 1100, para :=  300, textSha := 0xd3c1a7a1aff119f74fb01d99074f3432500d44095b7dae54d96de830c89ca7d5 }, -- Art. 11(3)
  { art := 1100, para :=  400, textSha := 0x55edb4666e980632c5bb3dd9040d1f8dee1a383cadc262f3eda4938c0f2aa36c }, -- Art. 11(4)
  { art := 1100, para :=  500, textSha := 0x95c482ade175433ca601cc6739a09cebde22400a957ef857567146d8e7381a0d }, -- Art. 11(5)
  { art := 1100, para :=  600, textSha := 0xc7916f5c4fe507bcadea8f78c1e999e6dc159c783c3f3566bff40b695b930dcc }, -- Art. 11(6)
  { art := 1100, para :=  700, textSha := 0xad25f0fa3c980856a6498db3547d9aff695ce2f9e821ac1c200b6170c79f5f1c }, -- Art. 11(7)
  { art := 1100, para :=  800, textSha := 0x6de86c7419bf6820646ffb6ff01903af7381f8250abf3ba9f307aca5c63620d2 }, -- Art. 11(8)
  { art := 1100, para :=  900, textSha := 0xa45528b8f0eaa21d5ae390446711d3ff6e400d81af8bc5f37c4739ff4a277e43 }, -- Art. 11(9)
  { art := 1100, para := 1000, textSha := 0x445911e3f2ddd9efdffd04a6bac66418479605563a7089c03be55c78dac2e0df }, -- Art. 11(10)
  { art := 1100, para := 1100, textSha := 0x3c200047886dd2ede939b3c7cff8d58826eaac1e74e1c3f3115015bae4052606 }, -- Art. 11(11)
  { art := 1100, para := 1200, textSha := 0x2d9d3c40befef53b596c7e64554d9679137ff536abb410d766ec8633859336a6 }, -- Art. 11(12)
  { art := 1100, para := 1300, textSha := 0x7c74b02c588671b786e65d3c6a4e634e1cba7b777d2f08ef80b9d2c03c5bf047 }, -- Art. 11(13)
  -- Art. 12 (single-paragraph article)
  { art := 1200, para :=    0, textSha := 0xe69c3416e9805e1aa0b171c3a8a7dc2ca2f5ee484f306df3df2d6bb8fc19b41d }  -- Art. 12
]

theorem art9_12_cites_count : art9_12Cites.length = 20 := by
  decide +kernel

theorem art9_12_cites_fresh :
    art9_12Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T01.tree) = true := by
  decide +kernel

/-!
## 2. Shared Helper Types
-/

inductive Art9BoolStatus where
  | yes
  | no
  | notApplicable
  | pendingEvidence
  | invalidInput
  deriving DecidableEq, Repr

inductive Art9AmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
  | invalidInput
  deriving DecidableEq, Repr

private def hg5s1EffectiveStartDay : Day := ymd 2017 1 1

/-!
## 3. Rule 1: Currency of Payment, Tax Declarations & BNR FX Conversion (Art. 9(1)-(4))
-/

inductive Art9CurrencyKind where
  | ronNationalCurrency
  | eurCurrency
  | otherForeignCurrency
  deriving DecidableEq, Repr

inductive Art9TaxRegimeKind where
  | generalDomesticTaxRegimeArt9_1_2
  | specialVatOssOrIossEuroRegimeArt314_315_315s2
  | otherExpressStatutoryForeignCurrencyRegime
  deriving DecidableEq, Repr

inductive Art9CurrencyComplianceStatus where
  | yes
  | no
  | referExpressSpecialRegime
  | pendingEvidence
  deriving DecidableEq, Repr

inductive Art9ConversionScenario where
  | foreignActivityWithForeignCurrencyAccountingArt9_3_a
  | generalReceiptOrPaymentDateArt9_3_b
  | expressFiscalCodeDateExceptionArt9_3_b
  deriving DecidableEq, Repr

inductive Art9ExchangeRateSource where
  | bnrCommunicatedRateArt9_4
  | expressStatutoryExceptionRateArt9_4
  | otherNonBnrRate
  deriving DecidableEq, Repr

inductive Art9FxBasis where
  | periodAverageRateArt9_3_a
  | receiptOrPaymentDateRateArt9_3_b
  | expressFiscalCodeDateExceptionArt9_3_b
  | fallbackToReceiptOrPaymentDateArt9_3_b
  | referEcbLastDayPeriodRateOssIossArt314_315_315s2
  | notApplicableNoForeignConversion
  | pendingEvidence
  | invalidInput
  deriving DecidableEq, Repr

inductive Art9RateSourceStatus where
  | bnrCommunicatedRateArt9_4
  | expressStatutoryExceptionRateArt9_4
  | referEcbRateOssIossArt314_315_315s2
  | invalidNonBnrRateSource
  | notApplicable
  | pendingEvidence
  | invalidInput
  deriving DecidableEq, Repr

structure Art9CurrencyFacts where
  taxRegimeArt9_1_2 : Option Art9TaxRegimeKind
  paymentCurrencyArt9_1 : Art9CurrencyKind
  declarationCurrencyArt9_2 : Art9CurrencyKind
  conversionScenarioArt9_3 : Option Art9ConversionScenario
  accountingInActivityStateCurrencyArt9_3_a : Option Bool
  itemEligibleForPeriodAverageArt9_3_a : Option Bool
  exchangeRateSourceArt9_4 : Option Art9ExchangeRateSource
  foreignAmount : Option Rat
  applicableExchangeRateRonPerUnit : Option Rat
  receiptOrPaymentDateFallbackRateRonPerUnit : Option Rat
  deriving DecidableEq, Repr

structure Art9CurrencyResult where
  paymentCurrencyCompliantArt9_1 : Art9CurrencyComplianceStatus
  declarationCurrencyCompliantArt9_2 : Art9CurrencyComplianceStatus
  fxConversionBasisArt9_3_4 : Art9FxBasis
  appliedRateSourceArt9_4 : Art9RateSourceStatus
  rateSourceCompliantArt9_4 : Art9BoolStatus
  convertedAmountRon : Art9AmountStatus
  missingFacts : List FactKey := []
  deriving DecidableEq, Repr

private def currencyComplianceForRegime
    (reg : Option Art9TaxRegimeKind) (cur : Art9CurrencyKind) : Art9CurrencyComplianceStatus :=
  match reg with
  | none => .pendingEvidence
  | some .generalDomesticTaxRegimeArt9_1_2 =>
      if cur == .ronNationalCurrency then .yes else .no
  | some .specialVatOssOrIossEuroRegimeArt314_315_315s2 =>
      if cur == .eurCurrency then .yes else .no
  | some .otherExpressStatutoryForeignCurrencyRegime =>
      .referExpressSpecialRegime

private def evalArt9FxBody (f : Art9CurrencyFacts) :
    Art9FxBasis × Art9RateSourceStatus × Art9BoolStatus × Art9AmountStatus :=
  let hasInvalidAmount : Bool :=
    match f.foreignAmount with
    | some amt => decide (amt < 0)
    | none => false
  let hasInvalidRate : Bool :=
    (match f.applicableExchangeRateRonPerUnit with
     | some rate => decide (rate ≤ 0)
     | none => false) ||
    (match f.receiptOrPaymentDateFallbackRateRonPerUnit with
     | some rate => decide (rate ≤ 0)
     | none => false)
  let hasForeignInputs : Bool :=
    f.foreignAmount.isSome ||
    f.applicableExchangeRateRonPerUnit.isSome ||
    f.receiptOrPaymentDateFallbackRateRonPerUnit.isSome ||
    f.exchangeRateSourceArt9_4.isSome ||
    f.accountingInActivityStateCurrencyArt9_3_a.isSome ||
    f.itemEligibleForPeriodAverageArt9_3_a.isSome
  if hasInvalidAmount || hasInvalidRate then
    (.invalidInput, .invalidInput, .invalidInput, .invalidInput)
  else if !hasForeignInputs && f.conversionScenarioArt9_3.isNone then
    (.notApplicableNoForeignConversion, .notApplicable, .notApplicable, .notApplicable)
  else if f.taxRegimeArt9_1_2.isNone then
    -- The regime determines both the currency of the return and the admissible rate.
    (.pendingEvidence, .pendingEvidence, .pendingEvidence, .pendingEvidence)
  else if f.taxRegimeArt9_1_2 == some .specialVatOssOrIossEuroRegimeArt314_315_315s2 then
    -- Arts. 314(10), 315(12), 315^2(22): OSS/IOSS returns are in EUR and foreign-currency sales
    -- are converted into EUR at the ECB exchange rate for the last day of the reporting period,
    -- NOT into RON at a BNR rate under Art. 9(3)-(4).
    let ossRateOk : Art9BoolStatus :=
      match f.exchangeRateSourceArt9_4 with
      | some .bnrCommunicatedRateArt9_4 | some .otherNonBnrRate => .no
      | _ => .notApplicable
    (.referEcbLastDayPeriodRateOssIossArt314_315_315s2, .referEcbRateOssIossArt314_315_315s2, ossRateOk, .notApplicable)
  else
    let (rateSourceOut, srcOk) : Art9RateSourceStatus × Art9BoolStatus :=
      match f.exchangeRateSourceArt9_4 with
      | some .bnrCommunicatedRateArt9_4 => (.bnrCommunicatedRateArt9_4, .yes)
      | some .expressStatutoryExceptionRateArt9_4 => (.expressStatutoryExceptionRateArt9_4, .yes)
      | some .otherNonBnrRate => (.invalidNonBnrRateSource, .no)
      | none => (.pendingEvidence, .pendingEvidence)
    match f.conversionScenarioArt9_3 with
    | none =>
        (.pendingEvidence, rateSourceOut, srcOk, if srcOk == .no then .notApplicable else .pendingEvidence)
    | some .foreignActivityWithForeignCurrencyAccountingArt9_3_a =>
        match f.accountingInActivityStateCurrencyArt9_3_a, f.itemEligibleForPeriodAverageArt9_3_a with
        | some false, _ | _, some false =>
            -- Art. 9(3)(a) conditions are not met: Art. 9(3)(b) receipt/payment date rate applies instead.
            -- Never reuse `applicableExchangeRateRonPerUnit` (period-average slot); require the
            -- dedicated `receiptOrPaymentDateFallbackRateRonPerUnit` slot before certifying a RON amount.
            let convOut : Art9AmountStatus :=
              match srcOk with
              | .no => .notApplicable
              | .yes =>
                  match f.foreignAmount, f.receiptOrPaymentDateFallbackRateRonPerUnit with
                  | some amt, some fbRate => .determined (amt * fbRate)
                  | _, _ => .pendingEvidence
              | _ => .pendingEvidence
            (.fallbackToReceiptOrPaymentDateArt9_3_b, rateSourceOut, srcOk, convOut)
        | some true, some true =>
            let convOut : Art9AmountStatus :=
              match srcOk with
              | .no => .notApplicable
              | .yes =>
                  match f.foreignAmount, f.applicableExchangeRateRonPerUnit with
                  | some amt, some rate => .determined (amt * rate)
                  | _, _ => .pendingEvidence
              | _ => .pendingEvidence
            (.periodAverageRateArt9_3_a, rateSourceOut, srcOk, convOut)
        | _, _ =>
            (.pendingEvidence, rateSourceOut, srcOk, if srcOk == .no then .notApplicable else .pendingEvidence)
    | some .generalReceiptOrPaymentDateArt9_3_b =>
        let convOut : Art9AmountStatus :=
          match srcOk with
          | .no => .notApplicable
          | .yes =>
              match f.foreignAmount, f.applicableExchangeRateRonPerUnit with
              | some amt, some rate => .determined (amt * rate)
              | _, _ => .pendingEvidence
          | _ => .pendingEvidence
        (.receiptOrPaymentDateRateArt9_3_b, rateSourceOut, srcOk, convOut)
    | some .expressFiscalCodeDateExceptionArt9_3_b =>
        let convOut : Art9AmountStatus :=
          match srcOk with
          | .no => .notApplicable
          | .yes =>
              match f.foreignAmount, f.applicableExchangeRateRonPerUnit with
              | some amt, some rate => .determined (amt * rate)
              | _, _ => .pendingEvidence
          | _ => .pendingEvidence
        (.expressFiscalCodeDateExceptionArt9_3_b, rateSourceOut, srcOk, convOut)

/--
Evaluates Fiscal Code Art. 9(1)-(4) alongside express EUR special VAT schemes (Arts. 314(10)-(11),
315(12)-(13), 315^2(22)-(23)):
- `Art. 9(1)-(2)`: under the general domestic tax regime, payment and tax declarations must be in
  RON; under special OSS/IOSS VAT schemes, EUR returns and EUR payments are required; other express
  statutory regimes are referred rather than falsely marked non-compliant.
- `Art. 9(3)`: preserves the conversion time basis separately from the Art. 9(4) rate source;
  requires confirmation of foreign-state-own-currency accounting AND eligible profit/independent net
  income/corresponding foreign tax for Art. 9(3)(a), otherwise falls back to Art. 9(3)(b) without
  reusing a period-average rate.
- `Art. 9(4)`: blocks non-positive exchange rates and negative foreign amounts as `invalidInput`,
  and requires a resolved compliant rate source before certifying a final statutory RON amount.
-/
def evalArt9CurrencyAndFxConversion (f : Art9CurrencyFacts) : Art9CurrencyResult :=
  let (basis, rateSourceOut, srcOk, convOut) := evalArt9FxBody f
  let payOk := currencyComplianceForRegime f.taxRegimeArt9_1_2 f.paymentCurrencyArt9_1
  let declOk := currencyComplianceForRegime f.taxRegimeArt9_1_2 f.declarationCurrencyArt9_2
  let missing : List FactKey :=
    if basis == .invalidInput || convOut == .invalidInput then []
    else if payOk == .pendingEvidence || declOk == .pendingEvidence then
      [.inputFact "f_tax_regime_art9_1_2" []]
    else
      let mBasis : List FactKey :=
        if basis != .pendingEvidence then []
        else match f.conversionScenarioArt9_3 with
          | none => [.inputFact "f_conversion_scenario_art9_3" []]
          | some .foreignActivityWithForeignCurrencyAccountingArt9_3_a =>
              (if f.accountingInActivityStateCurrencyArt9_3_a.isNone then
                [.inputFact "f_accounting_in_activity_state_currency_art9_3_a" []] else []) ++
              (if f.itemEligibleForPeriodAverageArt9_3_a.isNone then
                [.inputFact "f_item_eligible_for_period_average_art9_3_a" []] else [])
          | _ => []
      let mRate : List FactKey :=
        if srcOk == .pendingEvidence && f.exchangeRateSourceArt9_4.isNone then
          [.inputFact "f_exchange_rate_source_art9_4" []]
        else []
      let mConv : List FactKey :=
        if convOut != .pendingEvidence then []
        else
          (if f.foreignAmount.isNone then [.inputFact "f_foreign_amount" []] else []) ++
          (if basis == .fallbackToReceiptOrPaymentDateArt9_3_b then
            if f.receiptOrPaymentDateFallbackRateRonPerUnit.isNone then
              [.inputFact "f_receipt_or_payment_date_fallback_rate_ron_per_unit" []] else []
           else
            if f.applicableExchangeRateRonPerUnit.isNone then
              [.inputFact "f_applicable_exchange_rate_ron_per_unit" []] else [])
      mBasis ++ mRate ++ mConv
  { paymentCurrencyCompliantArt9_1 := payOk
  , declarationCurrencyCompliantArt9_2 := declOk
  , fxConversionBasisArt9_3_4 := basis
  , appliedRateSourceArt9_4 := rateSourceOut
  , rateSourceCompliantArt9_4 := srcOk
  , convertedAmountRon := convOut
  , missingFacts := missing }

/-!
## 4. Rule 2: Cash & In-Kind Taxable Income Valuation (Art. 10(1), alongside protected Art. 10(2))
-/

inductive Art10IncomeForm where
  | cashOnly
  | inKindOnly
  | cashAndInKind
  deriving DecidableEq, Repr

inductive Art10EvaluationStatus where
  | valuedTaxableIncomeArt10_1_2
  | excludedNotTaxableUnderApplicableTitle
  | pendingEvidence
  | invalidInput
  deriving DecidableEq, Repr

structure Art10TaxableIncomeFacts where
  taxabilityEstablishedUnderApplicableTitle : Option Bool
  incomeForm : Art10IncomeForm
  cashAmountLei : Option Rat
  inKindQuantity : Option Rat
  inKindMarketUnitPriceLei : Option Rat
  deriving DecidableEq, Repr

structure Art10TaxableIncomeResult where
  status : Art10EvaluationStatus
  includedInTaxableIncomeArt10_1 : Art9BoolStatus
  cashComponentLei : Art9AmountStatus
  inKindMarketValueLei : Art9AmountStatus
  totalTaxableIncomeLei : Art9AmountStatus
  missingFacts : List FactKey := []
  deriving DecidableEq, Repr

private def isNegativeOpt (x : Option Rat) : Bool :=
  match x with
  | some v => decide (v < 0)
  | none => false

private def isPositiveOpt (x : Option Rat) : Bool :=
  match x with
  | some v => decide (v > 0)
  | none => false

/--
Evaluates Fiscal Code Art. 10(1) (alongside protected Art. 10(2)):
- Receipt form (cash vs in-kind) alone NEVER establishes taxability; taxability must first be
  independently established under the applicable Fiscal Code title (excluding e.g. Art. 62 exempt
  receipts).
- Branch-specific components are optional so omitting irrelevant fields does not error, while
  supplying positive amounts for an excluded component (or any negative number) returns `invalidInput`.
-/
def evalArt10CashAndInKindIncome (f : Art10TaxableIncomeFacts) : Art10TaxableIncomeResult :=
  let hasNeg : Bool :=
    isNegativeOpt f.cashAmountLei ||
    isNegativeOpt f.inKindQuantity ||
    isNegativeOpt f.inKindMarketUnitPriceLei
  let inconsistentForm : Bool :=
    match f.incomeForm with
    | .cashOnly => isPositiveOpt f.inKindQuantity || isPositiveOpt f.inKindMarketUnitPriceLei
    | .inKindOnly => isPositiveOpt f.cashAmountLei
    | .cashAndInKind => false
  let formMissing : List FactKey :=
    match f.incomeForm with
    | .cashOnly =>
        if f.cashAmountLei.isNone then [.inputFact "f_cash_amount_lei" []] else []
    | .inKindOnly =>
        (if f.inKindQuantity.isNone then [.inputFact "f_in_kind_quantity" []] else []) ++
        (if f.inKindMarketUnitPriceLei.isNone then [.inputFact "f_in_kind_market_unit_price_lei" []] else [])
    | .cashAndInKind =>
        (if f.cashAmountLei.isNone then [.inputFact "f_cash_amount_lei" []] else []) ++
        (if f.inKindQuantity.isNone then [.inputFact "f_in_kind_quantity" []] else []) ++
        (if f.inKindMarketUnitPriceLei.isNone then [.inputFact "f_in_kind_market_unit_price_lei" []] else [])
  if hasNeg || inconsistentForm then
    { status := .invalidInput
    , includedInTaxableIncomeArt10_1 := .invalidInput
    , cashComponentLei := .invalidInput
    , inKindMarketValueLei := .invalidInput
    , totalTaxableIncomeLei := .invalidInput }
  else
    match f.taxabilityEstablishedUnderApplicableTitle with
    | some false =>
        { status := .excludedNotTaxableUnderApplicableTitle
        , includedInTaxableIncomeArt10_1 := .no
        , cashComponentLei := .notApplicable
        , inKindMarketValueLei := .notApplicable
        , totalTaxableIncomeLei := .notApplicable }
    | none =>
        { status := .pendingEvidence
        , includedInTaxableIncomeArt10_1 := .pendingEvidence
        , cashComponentLei := .pendingEvidence
        , inKindMarketValueLei := .pendingEvidence
        , totalTaxableIncomeLei := .pendingEvidence
        , missingFacts := [.inputFact "f_taxability_established_under_applicable_title" []] ++ formMissing }
    | some true =>
        match f.incomeForm with
        | .cashOnly =>
            match f.cashAmountLei with
            | some c =>
                { status := .valuedTaxableIncomeArt10_1_2
                , includedInTaxableIncomeArt10_1 := .yes
                , cashComponentLei := .determined c
                , inKindMarketValueLei := .notApplicable
                , totalTaxableIncomeLei := .determined c }
            | none =>
                { status := .pendingEvidence
                , includedInTaxableIncomeArt10_1 := .yes
                , cashComponentLei := .pendingEvidence
                , inKindMarketValueLei := .notApplicable
                , totalTaxableIncomeLei := .pendingEvidence
                , missingFacts := [.inputFact "f_cash_amount_lei" []] }
        | .inKindOnly =>
            match f.inKindQuantity, f.inKindMarketUnitPriceLei with
            | some q, some p =>
                let ik := q * p
                { status := .valuedTaxableIncomeArt10_1_2
                , includedInTaxableIncomeArt10_1 := .yes
                , cashComponentLei := .notApplicable
                , inKindMarketValueLei := .determined ik
                , totalTaxableIncomeLei := .determined ik }
            | _, _ =>
                { status := .pendingEvidence
                , includedInTaxableIncomeArt10_1 := .yes
                , cashComponentLei := .notApplicable
                , inKindMarketValueLei := .pendingEvidence
                , totalTaxableIncomeLei := .pendingEvidence
                , missingFacts := formMissing }
        | .cashAndInKind =>
            match f.cashAmountLei, f.inKindQuantity, f.inKindMarketUnitPriceLei with
            | some c, some q, some p =>
                let ik := q * p
                { status := .valuedTaxableIncomeArt10_1_2
                , includedInTaxableIncomeArt10_1 := .yes
                , cashComponentLei := .determined c
                , inKindMarketValueLei := .determined ik
                , totalTaxableIncomeLei := .determined (c + ik) }
            | oc, oq, op =>
                let cashOut := match oc with | some c => .determined c | none => .pendingEvidence
                let ikOut := match oq, op with | some q, some p => .determined (q * p) | _, _ => .pendingEvidence
                { status := .pendingEvidence
                , includedInTaxableIncomeArt10_1 := .yes
                , cashComponentLei := cashOut
                , inKindMarketValueLei := ikOut
                , totalTaxableIncomeLei := .pendingEvidence
                , missingFacts := formMissing }

/-!
## 5. Rule 3: Direct-Tax Scope of Art. 11(1)-(4) & CJEU Case-Law Duty (Art. 11(5) & (11))
-/

inductive Art11TaxDomain where
  | directTaxCitPitMicroWithholdingOrLocal
  | vatIndirectTax
  | exciseDutiesTitleVIII
  | otherTaxOutsideArt11_11Scope
  deriving DecidableEq, Repr

structure Art11ScopeAndCjeuFacts where
  taxDomain : Art11TaxDomain
  deriving DecidableEq, Repr

structure Art11ScopeAndCjeuResult where
  art11_1To4DirectTaxRulesApplyArt11_5 : Bool
  cjeuCaseLawAccountedForByTaxAndOtherNationalAuthoritiesArt11_11 : Bool
  art11_12VatAbuseProvisionInDomain : Bool
  deriving DecidableEq, Repr

/--
Evaluates Fiscal Code Art. 11(5) and Art. 11(11):
- `Art. 11(5)`: Art. 11(1)-(4) apply strictly to determining **direct taxes**.
- `Art. 11(11)`: in the field of **VAT and Title VIII excise duties (both harmonized and
  non-harmonized)**, Romanian tax authorities and other national authorities MUST take CJEU case
  law into account. A `false` output is limited strictly to Art. 11(11) scope.
- `art11_12VatAbuseProvisionInDomain`: indicates domain relevance of Art. 11(12) only, distinct
  from an abuse finding.
-/
def evalArt11DirectTaxScopeAndCjeuCaseLaw
    (f : Art11ScopeAndCjeuFacts) : Art11ScopeAndCjeuResult :=
  match f.taxDomain with
  | .directTaxCitPitMicroWithholdingOrLocal =>
      { art11_1To4DirectTaxRulesApplyArt11_5 := true
      , cjeuCaseLawAccountedForByTaxAndOtherNationalAuthoritiesArt11_11 := false
      , art11_12VatAbuseProvisionInDomain := false }
  | .vatIndirectTax =>
      { art11_1To4DirectTaxRulesApplyArt11_5 := false
      , cjeuCaseLawAccountedForByTaxAndOtherNationalAuthoritiesArt11_11 := true
      , art11_12VatAbuseProvisionInDomain := true }
  | .exciseDutiesTitleVIII =>
      { art11_1To4DirectTaxRulesApplyArt11_5 := false
      , cjeuCaseLawAccountedForByTaxAndOtherNationalAuthoritiesArt11_11 := true
      , art11_12VatAbuseProvisionInDomain := false }
  | .otherTaxOutsideArt11_11Scope =>
      { art11_1To4DirectTaxRulesApplyArt11_5 := false
      , cjeuCaseLawAccountedForByTaxAndOtherNationalAuthoritiesArt11_11 := false
      , art11_12VatAbuseProvisionInDomain := false }

/-!
## 6. Rule 4: Inactive Taxpayer & Cancelled VAT Registration Consequences
(Fiscal Code Art. 11(6), (7), (8), (9); Art. 316(11), (12), (15); CPF Art. 92(13);
 HG 1/2016 Title I pct. 5^1(1)-(6))
-/

inductive Art11InactiveRole where
  | inactiveSupplierArt11_6
  | buyerFromInactiveSupplierArt11_7
  | cancelledVatSupplierArt11_8
  | buyerFromCancelledVatSupplierArt11_9
  deriving DecidableEq, Repr

inductive Art11VatCancellationGround where
  | art316_11_a_inactiveTaxpayer
  | art316_11_c_e_or_h_qualifyingGround
  | otherNonQualifyingArt316_11Ground
  deriving DecidableEq, Repr

inductive Art11PurchaseExceptionKind where
  | ordinaryPurchase
  | goodsInForcedExecution
  | servicesInForcedExecution
  | goodsFromBankruptLaw85_2014
  | servicesFromBankruptLaw85_2014
  deriving DecidableEq, Repr

inductive Art11Hg5s1PeriodHandling where
  | collectedAndDeclaredNoInitialInvoiceHg5s1_2_a
  | collectedAndDeclaredWithInitialInvoiceHg5s1_2_b
  | notCollectedOrDeclaredWithInitialInvoiceHg5s1_2_c
  | notCollectedOrDeclaredNoInitialInvoiceHg5s1_2_d
  deriving DecidableEq, Repr

inductive Art11OutputInvoiceMode where
  | newInvoiceArt319_20NoD311Accessories
  | correctingInvoiceArt330_1_bNoD311Accessories
  | correctingInvoiceArt330_1_bPlusD311AndAccessories
  | newInvoiceArt319_20PlusD311AndAccessories
  | notSubjectToHg5s1_2Invoicing
  | notApplicable
  | pendingEvidence
  | invalidInput
  deriving DecidableEq, Repr

inductive Art11ExpenseRecoveryTiming where
  | fromQuarterOfReactivationSameYear
  | priorYearsRectifyingReturnPerYearPlusReactivationQuarter
  | notYetReactivatedFiscally
  | notApplicable
  | pendingEvidence
  | invalidInput
  deriving DecidableEq, Repr

inductive Art11ConsequenceStatus where
  | outsideRestrictionByNexusOrGround
  | outsideRestrictionByEffectiveOrRegistryDate
  | restrictionLiftedByForcedExecutionOrBankruptcyException
  | deductionsDeniedDuringPeriod
  | fiscalReactivationExpenseRestorationOnly
  | postReregistrationRecoveryAvailable
  | pendingEvidence
  | invalidInput
  deriving DecidableEq, Repr

structure Art11InactiveVatFacts where
  partyRole : Art11InactiveRole
  supplierEstablishedInRomania : Option Bool
  supplierCarriedOutTaxableOrEconomicActivityDuringPeriod : Option Bool
  vatCancellationGroundArt316_11 : Option Art11VatCancellationGround
  transactionDay : Option Day
  effectiveOrRegistryEntryDay : Option Day
  purchaseExceptionKind : Option Art11PurchaseExceptionKind
  supplierReactivatedFiscallyCpf92 : Option Bool
  fiscalReactivationDayCpf92 : Option Day
  inactivityStartFiscalYear : Option Nat
  reactivationFiscalYear : Option Nat
  supplierReregisteredForVatArt316_12 : Option Bool
  vatReregistrationDayArt316_12 : Option Day
  supplierHasArt319InvoicingObligation : Option Bool
  supplierPeriodVatHandlingHg5s1_2 : Option Art11Hg5s1PeriodHandling
  supplierIssuedDistinctVatInvoicePostReregistration : Option Bool
  vatCollectedOrDueDuringPeriodLei : Option Rat
  vatOnPostReregistrationInvoiceLei : Option Rat
  deriving DecidableEq, Repr

structure Art11InactiveVatResult where
  consequenceStatus : Art11ConsequenceStatus
  supplierOwesTaxesOrCollectedVatDuringPeriod : Art9BoolStatus
  expenseDeductionAllowedDuringPeriod : Art9BoolStatus
  vatDeductionAllowedDuringPeriod : Art9BoolStatus
  postReregistrationVatDeductionAllowedInArt323Return : Art9BoolStatus
  postReregistrationOutputInvoiceModeHg5s1 : Art11OutputInvoiceMode
  postReregistrationSupplierInvoiceExcludedFromArt323Collected : Art9BoolStatus
  art323CollectedVatDifferenceLeiHg5s1_3 : Art9AmountStatus
  expenseRestorationTimingOnReactivation : Art11ExpenseRecoveryTiming
  missingFacts : List FactKey := []
  deriving DecidableEq, Repr

private def invalidArt11Result : Art11InactiveVatResult :=
  { consequenceStatus := .invalidInput
  , supplierOwesTaxesOrCollectedVatDuringPeriod := .invalidInput
  , expenseDeductionAllowedDuringPeriod := .invalidInput
  , vatDeductionAllowedDuringPeriod := .invalidInput
  , postReregistrationVatDeductionAllowedInArt323Return := .invalidInput
  , postReregistrationOutputInvoiceModeHg5s1 := .invalidInput
  , postReregistrationSupplierInvoiceExcludedFromArt323Collected := .invalidInput
  , art323CollectedVatDifferenceLeiHg5s1_3 := .invalidInput
  , expenseRestorationTimingOnReactivation := .invalidInput }

private def evalExpenseRestoration
    (reactivated : Option Bool) (inactY reactY : Option Nat) :
    Bool × Art11ExpenseRecoveryTiming :=
  -- Reject impossible year 0 and reversed order (`reactY < inactY`); allow pre-2016 years
  -- since HG Title I pct. 5^1(4) covers inactivity/VAT cancellations under Law 571/2003.
  let badYear :=
    (match inactY with | some y => decide (y == 0) | none => false) ||
    (match reactY with | some y => decide (y == 0) | none => false) ||
    (match inactY, reactY with | some iy, some ry => decide (ry < iy) | _, _ => false)
  let badReactCombo := reactivated == some false && reactY.isSome
  if badYear || badReactCombo then
    (true, .invalidInput)
  else
    match reactivated with
    | some false => (false, .notYetReactivatedFiscally)
    | none => (false, .pendingEvidence)
    | some true =>
        match inactY, reactY with
        | some iy, some ry =>
            if iy == ry then (false, .fromQuarterOfReactivationSameYear)
            else (false, .priorYearsRectifyingReturnPerYearPlusReactivationQuarter)
        | _, _ => (false, .pendingEvidence)

private def evalSupplierHg5s1OutputInvoicing
    (rereg : Option Bool)
    (reregDay : Option Day)
    (hasArt319 : Option Bool)
    (handling : Option Art11Hg5s1PeriodHandling)
    (issuedInv : Option Bool)
    (vatColl vatInv : Option Rat) :
    Art11OutputInvoiceMode × Art9BoolStatus × Art9AmountStatus :=
  match rereg with
  | some false => (.notApplicable, .notApplicable, .notApplicable)
  | none => (.pendingEvidence, .pendingEvidence, .pendingEvidence)
  | some true =>
      match reregDay with
      | none => (.pendingEvidence, .pendingEvidence, .pendingEvidence)
      | some rd =>
          if decide (rd < hg5s1EffectiveStartDay) then
            (.notSubjectToHg5s1_2Invoicing, .notApplicable, .notApplicable)
          else
            match hasArt319 with
            | some false => (.notSubjectToHg5s1_2Invoicing, .notApplicable, .notApplicable)
            | none => (.pendingEvidence, .pendingEvidence, .pendingEvidence)
            | some true =>
                let mode : Art11OutputInvoiceMode :=
                  match handling with
                  | some .collectedAndDeclaredNoInitialInvoiceHg5s1_2_a => .newInvoiceArt319_20NoD311Accessories
                  | some .collectedAndDeclaredWithInitialInvoiceHg5s1_2_b => .correctingInvoiceArt330_1_bNoD311Accessories
                  | some .notCollectedOrDeclaredWithInitialInvoiceHg5s1_2_c => .correctingInvoiceArt330_1_bPlusD311AndAccessories
                  | some .notCollectedOrDeclaredNoInitialInvoiceHg5s1_2_d => .newInvoiceArt319_20PlusD311AndAccessories
                  | none => .pendingEvidence
                match issuedInv with
                | some false => (mode, .notApplicable, .notApplicable)
                | none => (mode, .pendingEvidence, .pendingEvidence)
                | some true =>
                    match vatColl, vatInv with
                    | some c, some iv =>
                        let diff := iv - c
                        let excl : Art9BoolStatus := if diff == 0 then .yes else .no
                        (mode, excl, .determined diff)
                    | _, _ => (mode, .pendingEvidence, .pendingEvidence)

/-- The expense restriction ends on the supplier's effective day, but only on the day
after registry entry for a buyer. A year alone cannot place a transaction within that year. -/
private def expenseDuringInactivity (f : Art11InactiveVatFacts) (tx : Day)
    (supplier : Bool) (reactivated : Option Bool) : Art9BoolStatus :=
  match f.fiscalReactivationDayCpf92 with
  | some day =>
      if (if supplier then decide (day ≤ tx) else decide (day < tx)) then .notApplicable else .no
  | none =>
      -- Art. 316(12)(a) requires the supplier's inactivity to have ceased. The VAT
      -- decision does not establish when the fiscal registry was updated for third parties.
      if supplier && f.vatReregistrationDayArt316_12.any (fun rd => decide (rd ≤ tx)) then
        .notApplicable
      else if reactivated == some false then .no
      else
        match f.reactivationFiscalYear with
        | some y =>
            if tx < ymd (y : Int) 1 1 then .no
            else if ymd ((y + 1 : Nat) : Int) 1 1 ≤ tx then .notApplicable
            else .pendingEvidence
        | none => .pendingEvidence

private def outsideArt11Period : Art11InactiveVatResult :=
  { consequenceStatus := .outsideRestrictionByEffectiveOrRegistryDate
  , supplierOwesTaxesOrCollectedVatDuringPeriod := .notApplicable
  , expenseDeductionAllowedDuringPeriod := .notApplicable
  , vatDeductionAllowedDuringPeriod := .notApplicable
  , postReregistrationVatDeductionAllowedInArt323Return := .notApplicable
  , postReregistrationOutputInvoiceModeHg5s1 := .notApplicable
  , postReregistrationSupplierInvoiceExcludedFromArt323Collected := .notApplicable
  , art323CollectedVatDifferenceLeiHg5s1_3 := .notApplicable
  , expenseRestorationTimingOnReactivation := .notApplicable }

/-- Combine only the consequences that apply to this transaction. A VAT decision after
fiscal reactivation still covers supplies made while the VAT code was cancelled. -/
private def art11Transaction (f : Art11InactiveVatFacts) (tx : Day) (supplier inactive : Bool)
    (reactivated reregistered : Option Bool) (restoration : Art11ExpenseRecoveryTiming) :
    Art11InactiveVatResult :=
  let expense := if inactive then expenseDuringInactivity f tx supplier reactivated else .notApplicable
  let vat : Art9BoolStatus :=
    match f.vatReregistrationDayArt316_12, reregistered with
    | some rd, _ => if tx < rd then .no else .notApplicable
    | none, some false => if inactive then expense else .no
    | none, _ => .pendingEvidence
  let exemptPurchase := !supplier && match f.purchaseExceptionKind with
    | some .goodsInForcedExecution | some .goodsFromBankruptLaw85_2014 => true
    | some .servicesFromBankruptLaw85_2014 => inactive
    | _ => false
  if expense == .notApplicable && vat == .notApplicable then outsideArt11Period
  else if exemptPurchase then
    { outsideArt11Period with
      consequenceStatus := .restrictionLiftedByForcedExecutionOrBankruptcyException
      expenseDeductionAllowedDuringPeriod := if expense == .notApplicable then .notApplicable else .yes
      vatDeductionAllowedDuringPeriod := if vat == .notApplicable then .notApplicable else .yes }
  else
    let needPurchase := !supplier && f.purchaseExceptionKind.isNone
    let timing : Art11ExpenseRecoveryTiming :=
      if expense == .notApplicable then .notApplicable
      else if needPurchase || expense == .pendingEvidence then .pendingEvidence
      else restoration
    let vatRecovery : Art9BoolStatus :=
      if vat == .notApplicable then .notApplicable
      else if needPurchase || vat == .pendingEvidence then .pendingEvidence
      else if reregistered == some false then .no
      else if supplier then .yes
      else match f.supplierIssuedDistinctVatInvoicePostReregistration with
        | some true => .yes
        | some false => .no
        | none => .pendingEvidence
    let (invoice, excluded, difference) :=
      if !supplier || vat == .notApplicable then
        (Art11OutputInvoiceMode.notApplicable, Art9BoolStatus.notApplicable, Art9AmountStatus.notApplicable)
      else
        evalSupplierHg5s1OutputInvoicing reregistered f.vatReregistrationDayArt316_12
          f.supplierHasArt319InvoicingObligation f.supplierPeriodVatHandlingHg5s1_2
          f.supplierIssuedDistinctVatInvoicePostReregistration
          f.vatCollectedOrDueDuringPeriodLei f.vatOnPostReregistrationInvoiceLei
    let status : Art11ConsequenceStatus :=
      if vatRecovery == .pendingEvidence || timing == .pendingEvidence then .pendingEvidence
      else if vatRecovery == .yes then .postReregistrationRecoveryAvailable
      else if timing == .fromQuarterOfReactivationSameYear ||
              timing == .priorYearsRectifyingReturnPerYearPlusReactivationQuarter then
        .fiscalReactivationExpenseRestorationOnly
      else .deductionsDeniedDuringPeriod
    let expOut := if needPurchase && expense == .no then .pendingEvidence else expense
    let anyPending : Bool :=
      status == .pendingEvidence || vatRecovery == .pendingEvidence ||
      invoice == .pendingEvidence || excluded == .pendingEvidence ||
      difference == .pendingEvidence || timing == .pendingEvidence
    let missing : List FactKey :=
      if !anyPending then []
      else if f.supplierReregisteredForVatArt316_12 == some true && f.vatReregistrationDayArt316_12.isNone then
        [.inputFact "f_vat_reregistration_day_art316_12_date" []]
      else if needPurchase then
        [.inputFact "f_purchase_exception_kind" []]
      else
        let mExp : List FactKey :=
          if !inactive || timing != .pendingEvidence then []
          else if f.supplierReactivatedFiscallyCpf92.isNone && f.fiscalReactivationDayCpf92.isNone && f.reactivationFiscalYear.isNone then
            [.inputFact "f_supplier_reactivated_fiscally_cpf92" []]
          else if expOut == .pendingEvidence && f.fiscalReactivationDayCpf92.isNone then
            [.inputFact "f_fiscal_reactivation_day_cpf92_date" []]
          else if expOut == .no then
            (if f.inactivityStartFiscalYear.isNone then [.inputFact "f_inactivity_start_fiscal_year" []] else []) ++
            (if f.reactivationFiscalYear.isNone then [.inputFact "f_reactivation_fiscal_year" []] else [])
          else []
        let mRereg : List FactKey :=
          if reregistered.isNone && vatRecovery == .pendingEvidence then
            [.inputFact "f_supplier_reregistered_for_vat_art316_12" []]
          else if reregistered == some true then
            if !supplier then
              if vatRecovery == .pendingEvidence && f.supplierIssuedDistinctVatInvoicePostReregistration.isNone then
                [.inputFact "f_supplier_issued_distinct_vat_invoice_post_reregistration" []]
              else []
            else if invoice == .pendingEvidence || excluded == .pendingEvidence || difference == .pendingEvidence then
              if f.vatReregistrationDayArt316_12.isNone then
                [.inputFact "f_vat_reregistration_day_art316_12_date" []]
              else if f.supplierHasArt319InvoicingObligation.isNone then
                [.inputFact "f_supplier_has_art319_invoicing_obligation" []]
              else if f.supplierHasArt319InvoicingObligation == some true then
                (if f.supplierPeriodVatHandlingHg5s1_2.isNone then
                  [.inputFact "f_supplier_period_vat_handling_hg5s1_2" []] else []) ++
                (if f.supplierIssuedDistinctVatInvoicePostReregistration.isNone then
                  [.inputFact "f_supplier_issued_distinct_vat_invoice_post_reregistration" []]
                 else if f.supplierIssuedDistinctVatInvoicePostReregistration == some true && difference == .pendingEvidence then
                  (if f.vatCollectedOrDueDuringPeriodLei.isNone then [.inputFact "f_vat_collected_or_due_during_period_lei" []] else []) ++
                  (if f.vatOnPostReregistrationInvoiceLei.isNone then [.inputFact "f_vat_on_post_reregistration_invoice_lei" []] else [])
                 else [])
              else []
            else []
          else []
        mExp ++ mRereg
    { consequenceStatus := status
    , supplierOwesTaxesOrCollectedVatDuringPeriod :=
        if !supplier then .notApplicable
        else if expense == .no || vat == .no then .yes else .pendingEvidence
    , expenseDeductionAllowedDuringPeriod := expOut
    , vatDeductionAllowedDuringPeriod := if needPurchase && vat == .no then .pendingEvidence else vat
    , postReregistrationVatDeductionAllowedInArt323Return := vatRecovery
    , postReregistrationOutputInvoiceModeHg5s1 := invoice
    , postReregistrationSupplierInvoiceExcludedFromArt323Collected := excluded
    , art323CollectedVatDifferenceLeiHg5s1_3 := difference
    , expenseRestorationTimingOnReactivation := timing
    , missingFacts := missing }

/--
Evaluates Fiscal Code Art. 11(6)-(9), Art. 316(11), (12), (15), CPF Art. 92(13), and HG 1/2016
Title I pct. 5^1(1)-(6):
- Separates statutory nexus (Romanian establishment, economic/taxable activity, qualifying
  Art. 316(11)(c)-(e),(h) grounds for (8)-(9)) and effective dates (supplier effective date vs
  buyer day-after public ANAF registry entry under CPF Art. 92(13) & Art. 316(15)).
- Separates fiscal reactivation (Title II expense restoration, allowing pre-2016 inactivity and ignoring
  unrelated inactivity years on pure (8)-(9) queries) from VAT re-registration under Art. 316(12).
- Implements HG 1/2016 Title I pct. 5^1(1)-(6): separates own input-VAT recovery (Art. 297-302
  limits, missing own VAT code tolerance, first/later Art. 323 return) from output invoicing gated
  on re-registration from 1 Jan 2017 and Art. 319 invoicing duty, all four (2)(a)-(d) combinations
  (new vs correcting invoice, D311 & CPF Arts. 173/181 accessories), and the pct. 5^1(3) Art. 323
  collected-VAT differential (`vatOnPostReregistrationInvoiceLei - vatCollectedOrDueDuringPeriodLei`).
-/
def evalArt11InactiveAndCancelledVatConsequences
    (f : Art11InactiveVatFacts) : Art11InactiveVatResult :=
  let isInactiveTrack : Bool :=
    f.partyRole == .inactiveSupplierArt11_6 || f.partyRole == .buyerFromInactiveSupplierArt11_7
  let isSupplier : Bool :=
    f.partyRole == .inactiveSupplierArt11_6 || f.partyRole == .cancelledVatSupplierArt11_8
  -- Reconcile contradictory VAT re-registration / fiscal reactivation / invoice / negative VAT amounts
  let badVatAmounts : Bool :=
    isNegativeOpt f.vatCollectedOrDueDuringPeriodLei ||
    isNegativeOpt f.vatOnPostReregistrationInvoiceLei
  let reregistered :=
    if f.vatReregistrationDayArt316_12.isSome then some true else f.supplierReregisteredForVatArt316_12
  let reactivated :=
    if f.fiscalReactivationDayCpf92.isSome || f.reactivationFiscalYear.isSome then some true
    else f.supplierReactivatedFiscallyCpf92
  let badReregCombo : Bool :=
    (f.supplierReregisteredForVatArt316_12 == some false &&
      (f.supplierIssuedDistinctVatInvoicePostReregistration == some true ||
       f.vatReregistrationDayArt316_12.isSome)) ||
    -- Art. 316(12)(a): VAT re-registration after cancellation for inactivity requires inactivity to have ceased.
    (isInactiveTrack &&
      f.supplierReactivatedFiscallyCpf92 == some false &&
      reregistered == some true) ||
    (isInactiveTrack &&
      f.supplierReactivatedFiscallyCpf92 == some false &&
      reactivated == some true)
  let badReregDateOrder : Bool :=
    (match f.effectiveOrRegistryEntryDay, f.vatReregistrationDayArt316_12 with
     | some eff, some rd => decide (rd < eff)
     | _, _ => false) ||
    (isInactiveTrack &&
      (match f.effectiveOrRegistryEntryDay, f.fiscalReactivationDayCpf92 with
       | some eff, some rDay => decide (rDay < eff)
       | _, _ => false)) ||
    -- A buyer supplies the registry entry, which can follow the decision (CPF 92(12)).
    (isInactiveTrack && isSupplier &&
      (match f.fiscalReactivationDayCpf92, f.vatReregistrationDayArt316_12 with
       | some rDay, some rd => decide (rd < rDay)
       | _, _ => false))
  let (badInactiveYears, expTiming) :=
    if isInactiveTrack then
      evalExpenseRestoration
        reactivated
        f.inactivityStartFiscalYear
        f.reactivationFiscalYear
    else
      (false, .notApplicable)
  if badVatAmounts || badReregCombo || badReregDateOrder || badInactiveYears then
    invalidArt11Result
  else
    -- 1. Statutory nexus checks (Romanian establishment, activity for suppliers, c-e/h ground for (8)/(9))
    let nexusFailed : Bool :=
      f.supplierEstablishedInRomania == some false ||
      (isSupplier && f.supplierCarriedOutTaxableOrEconomicActivityDuringPeriod == some false) ||
      (!isInactiveTrack &&
        (f.vatCancellationGroundArt316_11 == some .art316_11_a_inactiveTaxpayer ||
         f.vatCancellationGroundArt316_11 == some .otherNonQualifyingArt316_11Ground))
    if nexusFailed then
      { consequenceStatus := .outsideRestrictionByNexusOrGround
      , supplierOwesTaxesOrCollectedVatDuringPeriod := .notApplicable
      , expenseDeductionAllowedDuringPeriod := .notApplicable
      , vatDeductionAllowedDuringPeriod := .notApplicable
      , postReregistrationVatDeductionAllowedInArt323Return := .notApplicable
      , postReregistrationOutputInvoiceModeHg5s1 := .notApplicable
      , postReregistrationSupplierInvoiceExcludedFromArt323Collected := .notApplicable
      , art323CollectedVatDifferenceLeiHg5s1_3 := .notApplicable
      , expenseRestorationTimingOnReactivation := .notApplicable }
    else
      let missingNexus : List FactKey :=
        (if f.supplierEstablishedInRomania.isNone then [.inputFact "f_supplier_established_in_romania" []] else []) ++
        (if isSupplier && f.supplierCarriedOutTaxableOrEconomicActivityDuringPeriod.isNone then
          [.inputFact "f_supplier_carried_out_taxable_or_economic_activity_during_period" []] else []) ++
        (if !isInactiveTrack && f.vatCancellationGroundArt316_11.isNone then
          [.inputFact "f_vat_cancellation_ground_art316_11" []] else [])
      if !missingNexus.isEmpty then
        { consequenceStatus := .pendingEvidence
        , supplierOwesTaxesOrCollectedVatDuringPeriod := .pendingEvidence
        , expenseDeductionAllowedDuringPeriod := if isInactiveTrack then .pendingEvidence else .notApplicable
        , vatDeductionAllowedDuringPeriod := .pendingEvidence
        , postReregistrationVatDeductionAllowedInArt323Return := .pendingEvidence
        , postReregistrationOutputInvoiceModeHg5s1 := if isSupplier then .pendingEvidence else .notApplicable
        , postReregistrationSupplierInvoiceExcludedFromArt323Collected := if isSupplier then .pendingEvidence else .notApplicable
        , art323CollectedVatDifferenceLeiHg5s1_3 := if isSupplier then .pendingEvidence else .notApplicable
        , expenseRestorationTimingOnReactivation := if isInactiveTrack then .pendingEvidence else .notApplicable
        , missingFacts := missingNexus }
      else
        -- 2. Effective-date / public ANAF registry timing check (CPF Art. 92(13) & Art. 316(15))
        match f.transactionDay, f.effectiveOrRegistryEntryDay with
        | none, _ | _, none =>
            let missingDates : List FactKey :=
              (if f.transactionDay.isNone then [.inputFact "f_transaction_date" []] else []) ++
              (if f.effectiveOrRegistryEntryDay.isNone then [.inputFact "f_effective_or_registry_entry_date" []] else [])
            { consequenceStatus := .pendingEvidence
            , supplierOwesTaxesOrCollectedVatDuringPeriod := .pendingEvidence
            , expenseDeductionAllowedDuringPeriod := if isInactiveTrack then .pendingEvidence else .notApplicable
            , vatDeductionAllowedDuringPeriod := .pendingEvidence
            , postReregistrationVatDeductionAllowedInArt323Return := .pendingEvidence
            , postReregistrationOutputInvoiceModeHg5s1 := if isSupplier then .pendingEvidence else .notApplicable
            , postReregistrationSupplierInvoiceExcludedFromArt323Collected := if isSupplier then .pendingEvidence else .notApplicable
            , art323CollectedVatDifferenceLeiHg5s1_3 := if isSupplier then .pendingEvidence else .notApplicable
            , expenseRestorationTimingOnReactivation := if isInactiveTrack then .pendingEvidence else .notApplicable
            , missingFacts := missingDates }
        | some txDay, some effDay =>
            -- Start of restriction:
            -- Suppliers: effective on and after effective date (effDay <= txDay).
            -- Buyers: effective strictly the day AFTER registry entry (effDay < txDay, CPF Art. 92(13) & Art. 316(15)).
            let withinStart : Bool :=
              if isSupplier then decide (effDay ≤ txDay) else decide (effDay < txDay)
            if !withinStart then outsideArt11Period
            else art11Transaction f txDay isSupplier isInactiveTrack reactivated reregistered expTiming

/-!
## 7. Rule 5: Non-Resident Romanian-Source Income Classification (Art. 12(a)-(s-comma))
-/

/-- All 20 statutory Romanian-source categories under Fiscal Code Art. 12(a)-(s-comma). -/
inductive Art12IncomeCategory where
  | litA_attributableToRomanianPermanentEstablishment
  | litB_dependentWorkPerformedInRomania
  | litC_dividendsFromResident
  | litD_interestFromResident
  | litE_interestFromNonResidentWithRomanianPermanentEstablishment
  | litF_royaltiesFromResident
  | litG_royaltiesFromNonResidentWithRomanianPermanentEstablishment
  | litH_foreignCompanyRomanianRealEstateResourcesOrParticipations
  | litI_nonResidentIndividualRomanianRealEstateParticipationsOrSecurities
  | litJ_pensionsDefinedAtArt99
  | litK_servicesPerformedInRomania
  | litL_managementOrConsultancyServices
  | litM_administratorFounderOrBoardRemunerationFromResident
  | litN_commissionsFromResident
  | litO_commissionsFromNonResidentWithRomanianPermanentEstablishment
  | litP_sportsOrEntertainmentInRomania
  | litQ_prizesFromContestsOrganizedInRomania
  | litR_gamblingPracticedInRomania
  | litS_liquidationOfResident
  | litSComma_fiduciaryTransferToNonResidentBeneficiary
  deriving DecidableEq, Repr

inductive Art12SourceStatus where
  | romanianSourceArt12
  | excludedFromArt12_kIntlTransportCheckResidual
  | notCapturedBySelectedLetterReferResidualArt12
  | pendingEvidence
  | invalidInput
  deriving DecidableEq, Repr

inductive Art12MatchedBasis where
  | selectedArt12Letter
  | overlappingLitK_servicesPerformedInRomania
  | noneCheckResidualArt12
  | pendingEvidence
  | invalidInput
  deriving DecidableEq, Repr

structure Art12RomanianSourceFacts where
  incomeCategory : Art12IncomeCategory
  receivedAbroad : Bool
  isExpenseOfRomanianPermanentEstablishment : Option Bool
  payerIsRomanianResident : Option Bool
  servicesPerformedInRomania : Option Bool
  isInternationalTransportOrAncillaryArt12_k : Option Bool
  deriving DecidableEq, Repr

structure Art12RomanianSourceResult where
  isRomanianSourceIncomeArt12 : Art12SourceStatus
  matchedArt12Basis : Art12MatchedBasis
  receiptLocationIrrelevant : Bool
  missingFacts : List FactKey := []
  deriving DecidableEq, Repr

/--
Evaluates all 20 statutory letters `Art. 12(a)-(s-comma)`:
- Payment location (received in Romania vs abroad) never changes Romanian-source status.
- Reconciles contradictory facts (e.g. selecting a resident-payer letter such as `(c)`, `(d)`,
  `(f)`, `(m)`, `(n)`, `(s)` with `payerIsRomanianResident = false`, or `(e)/(g)/(o)` with
  `payerIsRomanianResident = true`, or `(k)` with `servicesPerformedInRomania = false`).
- Checks overlapping Art. 12(k) (services performed in Romania) before leaving Art. 12(l)
  management/consultancy outside Romanian source, so consulting performed in Romania for a foreign
  payer yields Romanian-source income consistently under both `(k)` and `(l)`.
- Because Art. 12 is an illustrative list ("in special"), failing a single letter refers residual
  cases (`notCapturedBySelectedLetterReferResidualArt12`) rather than issuing a global denial.
-/
def evalArt12NonResidentRomanianSource
    (f : Art12RomanianSourceFacts) : Art12RomanianSourceResult :=
  let (src, basis, missing) : Art12SourceStatus × Art12MatchedBasis × List FactKey :=
    match f.incomeCategory with
    | .litC_dividendsFromResident
    | .litD_interestFromResident
    | .litF_royaltiesFromResident
    | .litM_administratorFounderOrBoardRemunerationFromResident
    | .litN_commissionsFromResident
    | .litS_liquidationOfResident =>
        if f.payerIsRomanianResident == some false then
          (.invalidInput, .invalidInput, [])
        else
          (.romanianSourceArt12, .selectedArt12Letter, [])
    | .litA_attributableToRomanianPermanentEstablishment
    | .litB_dependentWorkPerformedInRomania
    | .litH_foreignCompanyRomanianRealEstateResourcesOrParticipations
    | .litI_nonResidentIndividualRomanianRealEstateParticipationsOrSecurities
    | .litJ_pensionsDefinedAtArt99
    | .litP_sportsOrEntertainmentInRomania
    | .litQ_prizesFromContestsOrganizedInRomania
    | .litR_gamblingPracticedInRomania
    | .litSComma_fiduciaryTransferToNonResidentBeneficiary =>
        (.romanianSourceArt12, .selectedArt12Letter, [])
    | .litE_interestFromNonResidentWithRomanianPermanentEstablishment
    | .litG_royaltiesFromNonResidentWithRomanianPermanentEstablishment
    | .litO_commissionsFromNonResidentWithRomanianPermanentEstablishment =>
        if f.payerIsRomanianResident == some true then
          (.invalidInput, .invalidInput, [])
        else
          match f.isExpenseOfRomanianPermanentEstablishment with
          | some true => (.romanianSourceArt12, .selectedArt12Letter, [])
          | some false => (.notCapturedBySelectedLetterReferResidualArt12, .noneCheckResidualArt12, [])
          | none => (.pendingEvidence, .pendingEvidence, [.inputFact "f_is_expense_of_romanian_permanent_establishment" []])
    | .litK_servicesPerformedInRomania =>
        if f.servicesPerformedInRomania == some false then
          (.invalidInput, .invalidInput, [])
        else
          match f.isInternationalTransportOrAncillaryArt12_k with
          | some true => (.excludedFromArt12_kIntlTransportCheckResidual, .noneCheckResidualArt12, [])
          | some false => (.romanianSourceArt12, .selectedArt12Letter, [])
          | none => (.pendingEvidence, .pendingEvidence, [.inputFact "f_is_international_transport_or_ancillary_art12_k" []])
    | .litL_managementOrConsultancyServices =>
        if f.payerIsRomanianResident == some true || f.isExpenseOfRomanianPermanentEstablishment == some true then
          (.romanianSourceArt12, .selectedArt12Letter, [])
        else if f.servicesPerformedInRomania == some true &&
                f.isInternationalTransportOrAncillaryArt12_k == some false then
          (.romanianSourceArt12, .overlappingLitK_servicesPerformedInRomania, [])
        else if f.payerIsRomanianResident == some false && f.isExpenseOfRomanianPermanentEstablishment == some false then
          match f.servicesPerformedInRomania with
          | none => (.pendingEvidence, .pendingEvidence, [.inputFact "f_services_performed_in_romania" []])
          | some true =>
              match f.isInternationalTransportOrAncillaryArt12_k with
              | some false => (.romanianSourceArt12, .overlappingLitK_servicesPerformedInRomania, [])
              | some true => (.excludedFromArt12_kIntlTransportCheckResidual, .noneCheckResidualArt12, [])
              | none => (.pendingEvidence, .pendingEvidence, [.inputFact "f_is_international_transport_or_ancillary_art12_k" []])
          | some false => (.notCapturedBySelectedLetterReferResidualArt12, .noneCheckResidualArt12, [])
        else
          let mL : List FactKey :=
            (if f.payerIsRomanianResident.isNone then [.inputFact "f_payer_is_romanian_resident" []] else []) ++
            (if f.isExpenseOfRomanianPermanentEstablishment.isNone then [.inputFact "f_is_expense_of_romanian_permanent_establishment" []] else [])
          (.pendingEvidence, .pendingEvidence, mL)
  { isRomanianSourceIncomeArt12 := src
  , matchedArt12Basis := basis
  , receiptLocationIrrelevant := true
  , missingFacts := missing }

/-!
## 8. Universal Kernel-Checked Lean Proofs
-/

/-- Art. 9(1)-(2): under the general domestic tax regime, non-RON payment and filing are non-compliant. -/
theorem art9_1_2_general_regime_non_ron_noncompliant
    (f : Art9CurrencyFacts)
    (hReg : f.taxRegimeArt9_1_2 = some .generalDomesticTaxRegimeArt9_1_2)
    (hPay : f.paymentCurrencyArt9_1 ≠ .ronNationalCurrency)
    (hDecl : f.declarationCurrencyArt9_2 ≠ .ronNationalCurrency) :
    (evalArt9CurrencyAndFxConversion f).paymentCurrencyCompliantArt9_1 = .no ∧
    (evalArt9CurrencyAndFxConversion f).declarationCurrencyCompliantArt9_2 = .no := by
  unfold evalArt9CurrencyAndFxConversion
  constructor
  · cases hpc : f.paymentCurrencyArt9_1 <;> simp_all [currencyComplianceForRegime]
  · cases hdc : f.declarationCurrencyArt9_2 <;> simp_all [currencyComplianceForRegime]

/-- Arts. 314(10)-(11), 315(12)-(13), 315^2(22)-(23): under special VAT OSS/IOSS regimes, EUR payment
and declaration are compliant. -/
theorem art9_1_2_oss_ioss_eur_compliant
    (f : Art9CurrencyFacts)
    (hReg : f.taxRegimeArt9_1_2 = some .specialVatOssOrIossEuroRegimeArt314_315_315s2)
    (hPay : f.paymentCurrencyArt9_1 = .eurCurrency)
    (hDecl : f.declarationCurrencyArt9_2 = .eurCurrency) :
    (evalArt9CurrencyAndFxConversion f).paymentCurrencyCompliantArt9_1 = .yes ∧
    (evalArt9CurrencyAndFxConversion f).declarationCurrencyCompliantArt9_2 = .yes := by
  simp [evalArt9CurrencyAndFxConversion, currencyComplianceForRegime, hReg, hPay, hDecl]

/-- Arts. 314(10), 315(12), 315^2(22): under the special VAT OSS/IOSS EUR regimes, the rule NEVER
certifies BNR as a compliant rate source or emits a determined RON conversion amount. -/
theorem art9_oss_ioss_never_certifies_bnr_ron_conversion
    (f : Art9CurrencyFacts)
    (hReg : f.taxRegimeArt9_1_2 = some .specialVatOssOrIossEuroRegimeArt314_315_315s2) :
    (evalArt9CurrencyAndFxConversion f).rateSourceCompliantArt9_4 ≠ .yes ∧
    (∀ x, (evalArt9CurrencyAndFxConversion f).convertedAmountRon ≠ .determined x) := by
  have hBody :
      (evalArt9FxBody f).2.2.1 ≠ .yes ∧
      (∀ x, (evalArt9FxBody f).2.2.2 ≠ .determined x) := by
    unfold evalArt9FxBody
    simp only [hReg, beq_self_eq_true, ↓reduceIte]
    cases hSrc : f.exchangeRateSourceArt9_4 with
    | none => grind
    | some s => cases s <;> grind
  simpa [evalArt9CurrencyAndFxConversion] using hBody

/-- The currency regime is a premise of any certified national-currency conversion. -/
theorem art9_missing_regime_withholds_rate_and_amount
    (f : Art9CurrencyFacts) (h : f.taxRegimeArt9_1_2 = none) :
    (evalArt9CurrencyAndFxConversion f).rateSourceCompliantArt9_4 ≠ .yes ∧
    (∀ x, (evalArt9CurrencyAndFxConversion f).convertedAmountRon ≠ .determined x) := by
  have hBody :
      (evalArt9FxBody f).2.2.1 ≠ .yes ∧
      (∀ x, (evalArt9FxBody f).2.2.2 ≠ .determined x) := by
    unfold evalArt9FxBody
    simp only [h, Option.isNone_none, ↓reduceIte]
    grind
  simpa [evalArt9CurrencyAndFxConversion] using hBody

/-- Art. 10(1): receipts independently established as non-taxable under the applicable title
(e.g. Art. 62 private cash gifts) are never converted into taxable income by Art. 10(1). -/
theorem art10_1_nontaxable_receipt_never_made_taxable
    (f : Art10TaxableIncomeFacts)
    (hNonTax : f.taxabilityEstablishedUnderApplicableTitle = some false)
    (hCash : isNegativeOpt f.cashAmountLei = false)
    (hQty : isNegativeOpt f.inKindQuantity = false)
    (hPrice : isNegativeOpt f.inKindMarketUnitPriceLei = false)
    (hCons : (match f.incomeForm with
      | .cashOnly => isPositiveOpt f.inKindQuantity || isPositiveOpt f.inKindMarketUnitPriceLei
      | .inKindOnly => isPositiveOpt f.cashAmountLei
      | .cashAndInKind => false) = false) :
    (evalArt10CashAndInKindIncome f).includedInTaxableIncomeArt10_1 = .no ∧
    (evalArt10CashAndInKindIncome f).status = .excludedNotTaxableUnderApplicableTitle := by
  simp [evalArt10CashAndInKindIncome, hNonTax, hCash, hQty, hPrice, hCons]

/-- Art. 11(5): Art. 11(1)-(4) apply strictly to direct taxes, never to indirect taxes. -/
theorem art11_5_direct_taxes_only
    (f : Art11ScopeAndCjeuFacts) :
    (evalArt11DirectTaxScopeAndCjeuCaseLaw f).art11_1To4DirectTaxRulesApplyArt11_5 =
      (f.taxDomain == .directTaxCitPitMicroWithholdingOrLocal) := by
  cases hDom : f.taxDomain <;> simp [evalArt11DirectTaxScopeAndCjeuCaseLaw, hDom]

/-- Art. 11(11): CJEU case law must be taken into account by tax and other national authorities for
VAT and all Title VIII excise duties (harmonized and non-harmonized). -/
theorem art11_11_cjeu_mandatory_for_vat_and_excises
    (f : Art11ScopeAndCjeuFacts)
    (h : f.taxDomain = .vatIndirectTax ∨ f.taxDomain = .exciseDutiesTitleVIII) :
    (evalArt11DirectTaxScopeAndCjeuCaseLaw f).cjeuCaseLawAccountedForByTaxAndOtherNationalAuthoritiesArt11_11 = true := by
  rcases h with h | h <;> simp [evalArt11DirectTaxScopeAndCjeuCaseLaw, h]

/-- Art. 11(7) vs Art. 11(9) statutory distinction: services from a bankrupt supplier are preserved
from the Art. 11(7) bar (inactive supplier) but NOT from the Art. 11(9) bar (cancelled VAT supplier). -/
theorem art11_7_vs_9_bankrupt_services_distinction :
    let mk (role : Art11InactiveRole) := evalArt11InactiveAndCancelledVatConsequences {
      partyRole := role
      supplierEstablishedInRomania := some true
      supplierCarriedOutTaxableOrEconomicActivityDuringPeriod := some true
      vatCancellationGroundArt316_11 := some .art316_11_c_e_or_h_qualifyingGround
      transactionDay := some (ymd 2026 6 11)
      effectiveOrRegistryEntryDay := some (ymd 2026 6 10)
      purchaseExceptionKind := some .servicesFromBankruptLaw85_2014
      supplierReactivatedFiscallyCpf92 := some false
      fiscalReactivationDayCpf92 := none
      inactivityStartFiscalYear := none
      reactivationFiscalYear := none
      supplierReregisteredForVatArt316_12 := some false
      vatReregistrationDayArt316_12 := none
      supplierHasArt319InvoicingObligation := none
      supplierPeriodVatHandlingHg5s1_2 := none
      supplierIssuedDistinctVatInvoicePostReregistration := none
      vatCollectedOrDueDuringPeriodLei := none
      vatOnPostReregistrationInvoiceLei := none
    }
    (mk .buyerFromInactiveSupplierArt11_7).vatDeductionAllowedDuringPeriod = .yes ∧
    (mk .buyerFromCancelledVatSupplierArt11_9).vatDeductionAllowedDuringPeriod = .no := by
  decide +kernel

/-- Art. 12: receiving income abroad never alters Romanian-source classification. -/
theorem art12_receipt_abroad_never_changes_source
    (f : Art12RomanianSourceFacts) :
    (evalArt12NonResidentRomanianSource { f with receivedAbroad := true }).isRomanianSourceIncomeArt12 =
    (evalArt12NonResidentRomanianSource { f with receivedAbroad := false }).isRomanianSourceIncomeArt12 := by
  rfl

/-!
## 9. Kernel-Checked Concrete Regressions
-/

example :
    -- F1: IOSS EUR payment & return under Art. 315^2(22)-(23) is compliant
    let r := evalArt9CurrencyAndFxConversion {
      taxRegimeArt9_1_2 := some .specialVatOssOrIossEuroRegimeArt314_315_315s2
      paymentCurrencyArt9_1 := .eurCurrency
      declarationCurrencyArt9_2 := .eurCurrency
      conversionScenarioArt9_3 := none
      accountingInActivityStateCurrencyArt9_3_a := none
      itemEligibleForPeriodAverageArt9_3_a := none
      exchangeRateSourceArt9_4 := none
      foreignAmount := none
      applicableExchangeRateRonPerUnit := none
      receiptOrPaymentDateFallbackRateRonPerUnit := none
    }
    r.paymentCurrencyCompliantArt9_1 = .yes ∧
    r.declarationCurrencyCompliantArt9_2 = .yes ∧
    r.fxConversionBasisArt9_3_4 = .notApplicableNoForeignConversion := by
  decide +kernel

example :
    -- P2-3: OSS/IOSS with BNR rate & foreign amount refers to ECB last-day rate (never certifies BNR Yes or 500 RON)
    let ossBnr := evalArt9CurrencyAndFxConversion {
      taxRegimeArt9_1_2 := some .specialVatOssOrIossEuroRegimeArt314_315_315s2
      paymentCurrencyArt9_1 := .eurCurrency
      declarationCurrencyArt9_2 := .eurCurrency
      conversionScenarioArt9_3 := some .generalReceiptOrPaymentDateArt9_3_b
      accountingInActivityStateCurrencyArt9_3_a := none
      itemEligibleForPeriodAverageArt9_3_a := none
      exchangeRateSourceArt9_4 := some .bnrCommunicatedRateArt9_4
      foreignAmount := some 100
      applicableExchangeRateRonPerUnit := some 5
      receiptOrPaymentDateFallbackRateRonPerUnit := none
    }
    -- F2 + P3-3: French operation keeping USD books -> Art. 9(3)(a) inapplicable, falls back to Art. 9(3)(b);
    -- withholds 100 * 5 = 500 period-average conversion, and computes 100 * 6 = 600 when day fallback rate is given.
    let fb := evalArt9CurrencyAndFxConversion {
      taxRegimeArt9_1_2 := some .generalDomesticTaxRegimeArt9_1_2
      paymentCurrencyArt9_1 := .ronNationalCurrency
      declarationCurrencyArt9_2 := .ronNationalCurrency
      conversionScenarioArt9_3 := some .foreignActivityWithForeignCurrencyAccountingArt9_3_a
      accountingInActivityStateCurrencyArt9_3_a := some false
      itemEligibleForPeriodAverageArt9_3_a := some true
      exchangeRateSourceArt9_4 := some .bnrCommunicatedRateArt9_4
      foreignAmount := some 100
      applicableExchangeRateRonPerUnit := some 5
      receiptOrPaymentDateFallbackRateRonPerUnit := none
    }
    let fbDay := evalArt9CurrencyAndFxConversion {
      taxRegimeArt9_1_2 := some .generalDomesticTaxRegimeArt9_1_2
      paymentCurrencyArt9_1 := .ronNationalCurrency
      declarationCurrencyArt9_2 := .ronNationalCurrency
      conversionScenarioArt9_3 := some .foreignActivityWithForeignCurrencyAccountingArt9_3_a
      accountingInActivityStateCurrencyArt9_3_a := some false
      itemEligibleForPeriodAverageArt9_3_a := some true
      exchangeRateSourceArt9_4 := some .bnrCommunicatedRateArt9_4
      foreignAmount := some 100
      applicableExchangeRateRonPerUnit := some 5
      receiptOrPaymentDateFallbackRateRonPerUnit := some 6
    }
    let zeroRate := evalArt9CurrencyAndFxConversion {
      taxRegimeArt9_1_2 := some .generalDomesticTaxRegimeArt9_1_2
      paymentCurrencyArt9_1 := .ronNationalCurrency
      declarationCurrencyArt9_2 := .ronNationalCurrency
      conversionScenarioArt9_3 := some .generalReceiptOrPaymentDateArt9_3_b
      accountingInActivityStateCurrencyArt9_3_a := none
      itemEligibleForPeriodAverageArt9_3_a := none
      exchangeRateSourceArt9_4 := some .bnrCommunicatedRateArt9_4
      foreignAmount := some 100
      applicableExchangeRateRonPerUnit := some 0
      receiptOrPaymentDateFallbackRateRonPerUnit := none
    }
    ossBnr.fxConversionBasisArt9_3_4 = .referEcbLastDayPeriodRateOssIossArt314_315_315s2 ∧
    ossBnr.appliedRateSourceArt9_4 = .referEcbRateOssIossArt314_315_315s2 ∧
    ossBnr.rateSourceCompliantArt9_4 = .no ∧
    ossBnr.convertedAmountRon = .notApplicable ∧
    fb.fxConversionBasisArt9_3_4 = .fallbackToReceiptOrPaymentDateArt9_3_b ∧
    fb.convertedAmountRon = .pendingEvidence ∧
    fbDay.fxConversionBasisArt9_3_4 = .fallbackToReceiptOrPaymentDateArt9_3_b ∧
    fbDay.convertedAmountRon = .determined 600 ∧
    zeroRate.rateSourceCompliantArt9_4 = .invalidInput ∧
    zeroRate.convertedAmountRon = .invalidInput := by
  decide +kernel

example :
    -- F3: 200 lei private cash gift (non-taxable) is excluded; contradictory 999 cash on inKindOnly -> invalidInput
    let gift := evalArt10CashAndInKindIncome {
      taxabilityEstablishedUnderApplicableTitle := some false
      incomeForm := .cashOnly
      cashAmountLei := some 200
      inKindQuantity := none
      inKindMarketUnitPriceLei := none
    }
    let bad := evalArt10CashAndInKindIncome {
      taxabilityEstablishedUnderApplicableTitle := some true
      incomeForm := .inKindOnly
      cashAmountLei := some 999
      inKindQuantity := some 4
      inKindMarketUnitPriceLei := some 250
    }
    gift.status = .excludedNotTaxableUnderApplicableTitle ∧
    gift.includedInTaxableIncomeArt10_1 = .no ∧
    bad.status = .invalidInput := by
  decide +kernel

example :
    -- F5, F6, F7: Fiscal reactivation independent of VAT re-registration; Art. 316(15) 10 Jun vs 11 Jun;
    -- HG pct. 5^1(3) 100 collected vs 109 invoiced -> 9 lei into Art. 323 collected VAT.
    let fiscOnly := evalArt11InactiveAndCancelledVatConsequences {
      partyRole := .inactiveSupplierArt11_6
      supplierEstablishedInRomania := some true
      supplierCarriedOutTaxableOrEconomicActivityDuringPeriod := some true
      vatCancellationGroundArt316_11 := none
      transactionDay := some (ymd 2026 3 15)
      effectiveOrRegistryEntryDay := some (ymd 2025 1 10)
      purchaseExceptionKind := none
      supplierReactivatedFiscallyCpf92 := some true
      fiscalReactivationDayCpf92 := some (ymd 2026 6 20)
      inactivityStartFiscalYear := some 2025
      reactivationFiscalYear := some 2026
      supplierReregisteredForVatArt316_12 := some false
      vatReregistrationDayArt316_12 := none
      supplierHasArt319InvoicingObligation := none
      supplierPeriodVatHandlingHg5s1_2 := none
      supplierIssuedDistinctVatInvoicePostReregistration := none
      vatCollectedOrDueDuringPeriodLei := none
      vatOnPostReregistrationInvoiceLei := none
    }
    let buyer10Jun := evalArt11InactiveAndCancelledVatConsequences {
      partyRole := .buyerFromCancelledVatSupplierArt11_9
      supplierEstablishedInRomania := some true
      supplierCarriedOutTaxableOrEconomicActivityDuringPeriod := none
      vatCancellationGroundArt316_11 := some .art316_11_c_e_or_h_qualifyingGround
      transactionDay := some (ymd 2026 6 10)
      effectiveOrRegistryEntryDay := some (ymd 2026 6 10)
      purchaseExceptionKind := some .ordinaryPurchase
      supplierReactivatedFiscallyCpf92 := none
      fiscalReactivationDayCpf92 := none
      inactivityStartFiscalYear := some 0
      reactivationFiscalYear := none
      supplierReregisteredForVatArt316_12 := some false
      vatReregistrationDayArt316_12 := none
      supplierHasArt319InvoicingObligation := none
      supplierPeriodVatHandlingHg5s1_2 := none
      supplierIssuedDistinctVatInvoicePostReregistration := none
      vatCollectedOrDueDuringPeriodLei := none
      vatOnPostReregistrationInvoiceLei := none
    }
    let diff9 := evalArt11InactiveAndCancelledVatConsequences {
      partyRole := .cancelledVatSupplierArt11_8
      supplierEstablishedInRomania := some true
      supplierCarriedOutTaxableOrEconomicActivityDuringPeriod := some true
      vatCancellationGroundArt316_11 := some .art316_11_c_e_or_h_qualifyingGround
      transactionDay := some (ymd 2026 6 15)
      effectiveOrRegistryEntryDay := some (ymd 2026 6 10)
      purchaseExceptionKind := none
      supplierReactivatedFiscallyCpf92 := none
      fiscalReactivationDayCpf92 := none
      inactivityStartFiscalYear := none
      reactivationFiscalYear := none
      supplierReregisteredForVatArt316_12 := some true
      vatReregistrationDayArt316_12 := some (ymd 2026 7 1)
      supplierHasArt319InvoicingObligation := some true
      supplierPeriodVatHandlingHg5s1_2 := some .collectedAndDeclaredWithInitialInvoiceHg5s1_2_b
      supplierIssuedDistinctVatInvoicePostReregistration := some true
      vatCollectedOrDueDuringPeriodLei := some 100
      vatOnPostReregistrationInvoiceLei := some 109
    }
    -- P2-1: Transaction on/after VAT re-registration (1 Aug >= 1 Jul) or after reactivation year (2026 > 2025)
    -- is outside the restriction period; P2-2: 2015 inactivity accepted; P3-1: unreactivated + VAT rereg invalid.
    let buyerAfterRereg := evalArt11InactiveAndCancelledVatConsequences {
      partyRole := .buyerFromCancelledVatSupplierArt11_9
      supplierEstablishedInRomania := some true
      supplierCarriedOutTaxableOrEconomicActivityDuringPeriod := none
      vatCancellationGroundArt316_11 := some .art316_11_c_e_or_h_qualifyingGround
      transactionDay := some (ymd 2026 8 1)
      effectiveOrRegistryEntryDay := some (ymd 2026 6 10)
      purchaseExceptionKind := some .ordinaryPurchase
      supplierReactivatedFiscallyCpf92 := none
      fiscalReactivationDayCpf92 := none
      inactivityStartFiscalYear := none
      reactivationFiscalYear := none
      supplierReregisteredForVatArt316_12 := some true
      vatReregistrationDayArt316_12 := some (ymd 2026 7 1)
      supplierHasArt319InvoicingObligation := none
      supplierPeriodVatHandlingHg5s1_2 := none
      supplierIssuedDistinctVatInvoicePostReregistration := some false
      vatCollectedOrDueDuringPeriodLei := none
      vatOnPostReregistrationInvoiceLei := none
    }
    let buyerAfterReactYr := evalArt11InactiveAndCancelledVatConsequences {
      partyRole := .buyerFromInactiveSupplierArt11_7
      supplierEstablishedInRomania := some true
      supplierCarriedOutTaxableOrEconomicActivityDuringPeriod := none
      vatCancellationGroundArt316_11 := none
      transactionDay := some (ymd 2026 6 11)
      effectiveOrRegistryEntryDay := some (ymd 2025 1 10)
      purchaseExceptionKind := some .ordinaryPurchase
      supplierReactivatedFiscallyCpf92 := some true
      fiscalReactivationDayCpf92 := none
      inactivityStartFiscalYear := some 2025
      reactivationFiscalYear := some 2025
      supplierReregisteredForVatArt316_12 := some false
      vatReregistrationDayArt316_12 := none
      supplierHasArt319InvoicingObligation := none
      supplierPeriodVatHandlingHg5s1_2 := none
      supplierIssuedDistinctVatInvoicePostReregistration := none
      vatCollectedOrDueDuringPeriodLei := none
      vatOnPostReregistrationInvoiceLei := none
    }
    let inactive2015 := evalArt11InactiveAndCancelledVatConsequences {
      partyRole := .buyerFromInactiveSupplierArt11_7
      supplierEstablishedInRomania := some true
      supplierCarriedOutTaxableOrEconomicActivityDuringPeriod := none
      vatCancellationGroundArt316_11 := none
      transactionDay := some (ymd 2026 6 11)
      effectiveOrRegistryEntryDay := some (ymd 2015 3 1)
      purchaseExceptionKind := some .ordinaryPurchase
      supplierReactivatedFiscallyCpf92 := some false
      fiscalReactivationDayCpf92 := none
      inactivityStartFiscalYear := some 2015
      reactivationFiscalYear := none
      supplierReregisteredForVatArt316_12 := some false
      vatReregistrationDayArt316_12 := none
      supplierHasArt319InvoicingObligation := none
      supplierPeriodVatHandlingHg5s1_2 := none
      supplierIssuedDistinctVatInvoicePostReregistration := none
      vatCollectedOrDueDuringPeriodLei := none
      vatOnPostReregistrationInvoiceLei := none
    }
    let contraReactRereg := evalArt11InactiveAndCancelledVatConsequences {
      partyRole := .buyerFromInactiveSupplierArt11_7
      supplierEstablishedInRomania := some true
      supplierCarriedOutTaxableOrEconomicActivityDuringPeriod := none
      vatCancellationGroundArt316_11 := none
      transactionDay := some (ymd 2026 6 11)
      effectiveOrRegistryEntryDay := some (ymd 2026 6 10)
      purchaseExceptionKind := some .ordinaryPurchase
      supplierReactivatedFiscallyCpf92 := some false
      fiscalReactivationDayCpf92 := none
      inactivityStartFiscalYear := some 2025
      reactivationFiscalYear := none
      supplierReregisteredForVatArt316_12 := some true
      vatReregistrationDayArt316_12 := some (ymd 2026 7 1)
      supplierHasArt319InvoicingObligation := none
      supplierPeriodVatHandlingHg5s1_2 := none
      supplierIssuedDistinctVatInvoicePostReregistration := some true
      vatCollectedOrDueDuringPeriodLei := none
      vatOnPostReregistrationInvoiceLei := none
    }
    fiscOnly.consequenceStatus = .fiscalReactivationExpenseRestorationOnly ∧
    fiscOnly.expenseRestorationTimingOnReactivation = .priorYearsRectifyingReturnPerYearPlusReactivationQuarter ∧
    buyer10Jun.consequenceStatus = .outsideRestrictionByEffectiveOrRegistryDate ∧
    diff9.art323CollectedVatDifferenceLeiHg5s1_3 = .determined 9 ∧
    diff9.postReregistrationSupplierInvoiceExcludedFromArt323Collected = .no ∧
    buyerAfterRereg.consequenceStatus = .outsideRestrictionByEffectiveOrRegistryDate ∧
    buyerAfterRereg.vatDeductionAllowedDuringPeriod = .notApplicable ∧
    buyerAfterReactYr.consequenceStatus = .outsideRestrictionByEffectiveOrRegistryDate ∧
    buyerAfterReactYr.expenseDeductionAllowedDuringPeriod = .notApplicable ∧
    inactive2015.consequenceStatus = .deductionsDeniedDuringPeriod ∧
    contraReactRereg.consequenceStatus = .invalidInput := by
  decide +kernel

-- A separate VAT decision leaves a period of cancelled registration after fiscal reactivation.
example :
    let supply : Art11InactiveVatFacts := {
      partyRole := .inactiveSupplierArt11_6
      supplierEstablishedInRomania := some true
      supplierCarriedOutTaxableOrEconomicActivityDuringPeriod := some true
      vatCancellationGroundArt316_11 := none
      transactionDay := some (ymd 2026 6 25)
      effectiveOrRegistryEntryDay := some (ymd 2026 6 10)
      purchaseExceptionKind := none
      supplierReactivatedFiscallyCpf92 := some true
      fiscalReactivationDayCpf92 := some (ymd 2026 6 20)
      inactivityStartFiscalYear := some 2026
      reactivationFiscalYear := some 2026
      supplierReregisteredForVatArt316_12 := some true
      vatReregistrationDayArt316_12 := some (ymd 2026 7 1)
      supplierHasArt319InvoicingObligation := some true
      supplierPeriodVatHandlingHg5s1_2 := some .collectedAndDeclaredWithInitialInvoiceHg5s1_2_b
      supplierIssuedDistinctVatInvoicePostReregistration := some true
      vatCollectedOrDueDuringPeriodLei := some 100
      vatOnPostReregistrationInvoiceLei := some 109 }
    let correction := evalArt11InactiveAndCancelledVatConsequences supply
    let unreported := evalArt11InactiveAndCancelledVatConsequences { supply with
      supplierPeriodVatHandlingHg5s1_2 := some .notCollectedOrDeclaredNoInitialInvoiceHg5s1_2_d
      vatCollectedOrDueDuringPeriodLei := some 0
      vatOnPostReregistrationInvoiceLei := some 100 }
    let purchase := { supply with
      partyRole := .buyerFromInactiveSupplierArt11_7
      purchaseExceptionKind := some .ordinaryPurchase }
    let buyer := evalArt11InactiveAndCancelledVatConsequences purchase
    let sameDay := evalArt11InactiveAndCancelledVatConsequences { purchase with
      transactionDay := some (ymd 2026 7 1), fiscalReactivationDayCpf92 := some (ymd 2026 7 1) }
    let noDate := { purchase with
      effectiveOrRegistryEntryDay := some (ymd 2025 1 15)
      transactionDay := some (ymd 2026 6 11)
      inactivityStartFiscalYear := some 2025
      fiscalReactivationDayCpf92 := none
      supplierReregisteredForVatArt316_12 := some false
      vatReregistrationDayArt316_12 := none
      supplierIssuedDistinctVatInvoicePostReregistration := none }
    let missing := evalArt11InactiveAndCancelledVatConsequences noDate
    let may := evalArt11InactiveAndCancelledVatConsequences { noDate with
      fiscalReactivationDayCpf92 := some (ymd 2026 5 1) }
    let july := evalArt11InactiveAndCancelledVatConsequences { noDate with
      fiscalReactivationDayCpf92 := some (ymd 2026 7 1) }
    correction.expenseDeductionAllowedDuringPeriod = .notApplicable ∧
    correction.postReregistrationOutputInvoiceModeHg5s1 = .correctingInvoiceArt330_1_bNoD311Accessories ∧
    correction.art323CollectedVatDifferenceLeiHg5s1_3 = .determined 9 ∧
    unreported.postReregistrationOutputInvoiceModeHg5s1 = .newInvoiceArt319_20PlusD311AndAccessories ∧
    buyer.postReregistrationVatDeductionAllowedInArt323Return = .yes ∧
    buyer.expenseRestorationTimingOnReactivation = .notApplicable ∧
    sameDay.expenseDeductionAllowedDuringPeriod = .no ∧
    sameDay.vatDeductionAllowedDuringPeriod = .notApplicable ∧
    missing.expenseDeductionAllowedDuringPeriod = .pendingEvidence ∧
    missing.expenseRestorationTimingOnReactivation = .pendingEvidence ∧
    may.expenseDeductionAllowedDuringPeriod = .notApplicable ∧
    july.expenseDeductionAllowedDuringPeriod = .no := by
  decide +kernel

example :
    -- F8: Consulting in Romania for foreign payer (no PE expense) -> Romanian-source via Art. 12(k)
    -- whether queried under (l) or (k); (d) with non-resident payer -> invalidInput.
    let asL := evalArt12NonResidentRomanianSource {
      incomeCategory := .litL_managementOrConsultancyServices
      receivedAbroad := true
      isExpenseOfRomanianPermanentEstablishment := some false
      payerIsRomanianResident := some false
      servicesPerformedInRomania := some true
      isInternationalTransportOrAncillaryArt12_k := some false
    }
    let badD := evalArt12NonResidentRomanianSource {
      incomeCategory := .litD_interestFromResident
      receivedAbroad := true
      isExpenseOfRomanianPermanentEstablishment := some false
      payerIsRomanianResident := some false
      servicesPerformedInRomania := none
      isInternationalTransportOrAncillaryArt12_k := none
    }
    asL.isRomanianSourceIncomeArt12 = .romanianSourceArt12 ∧
    asL.matchedArt12Basis = .overlappingLitK_servicesPerformedInRomania ∧
    badD.isRomanianSourceIncomeArt12 = .invalidInput := by
  decide +kernel

theorem art9_12_missing_facts_examples :
    (evalArt9CurrencyAndFxConversion {
      taxRegimeArt9_1_2 := some .generalDomesticTaxRegimeArt9_1_2
      paymentCurrencyArt9_1 := .ronNationalCurrency
      declarationCurrencyArt9_2 := .ronNationalCurrency
      conversionScenarioArt9_3 := some .foreignActivityWithForeignCurrencyAccountingArt9_3_a
      accountingInActivityStateCurrencyArt9_3_a := some false
      itemEligibleForPeriodAverageArt9_3_a := some true
      exchangeRateSourceArt9_4 := some .bnrCommunicatedRateArt9_4
      foreignAmount := some 100
      applicableExchangeRateRonPerUnit := some 5
      receiptOrPaymentDateFallbackRateRonPerUnit := none
    }).missingFacts = [.inputFact "f_receipt_or_payment_date_fallback_rate_ron_per_unit" []] ∧
    (evalArt10CashAndInKindIncome ⟨some true, .cashOnly, none, none, none⟩).missingFacts =
      [.inputFact "f_cash_amount_lei" []] ∧
    (evalArt11InactiveAndCancelledVatConsequences {
      partyRole := .buyerFromInactiveSupplierArt11_7
      supplierEstablishedInRomania := some true
      supplierCarriedOutTaxableOrEconomicActivityDuringPeriod := none
      vatCancellationGroundArt316_11 := none
      transactionDay := none
      effectiveOrRegistryEntryDay := some (ymd 2026 6 10)
      purchaseExceptionKind := none
      supplierReactivatedFiscallyCpf92 := none
      fiscalReactivationDayCpf92 := none
      inactivityStartFiscalYear := none
      reactivationFiscalYear := none
      supplierReregisteredForVatArt316_12 := none
      vatReregistrationDayArt316_12 := none
      supplierHasArt319InvoicingObligation := none
      supplierPeriodVatHandlingHg5s1_2 := none
      supplierIssuedDistinctVatInvoicePostReregistration := none
      vatCollectedOrDueDuringPeriodLei := none
      vatOnPostReregistrationInvoiceLei := none
    }).missingFacts = [.inputFact "f_transaction_date" []] ∧
    (evalArt12NonResidentRomanianSource
      ⟨.litK_servicesPerformedInRomania, false, none, none, some true, none⟩).missingFacts =
      [.inputFact "f_is_international_transport_or_ancillary_art12_k" []] := by
  decide +kernel

end RoFiscal.Articles.Art9_12
