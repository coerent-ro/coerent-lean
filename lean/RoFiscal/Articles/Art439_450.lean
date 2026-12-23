-- ABOUTME: Implements Fiscal Code Articles 439, 445, 447, 448^1, 448^3, 449, and 450 (Title VIII — Non-harmonized excise scope, obligations, payment deadlines, warehouse exception, private individuals, and excise sanctions).
-- ABOUTME: Pins every covered leaf to the official text and proves the sugar, deadline, 5-day notice, traveller, sanction and competence boundaries in the kernel.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Articles.Art435

namespace RoFiscal.Articles.Art439_450

open RoFiscal.Core
open RoFiscal.Procedure.CpfBridge

/-!
# Fiscal Code Articles 439, 445, 447, 448^1, 448^3, 449, and 450 (Titlul VIII — Accize)

Primary statutory sources:
- Law 227/2015 (Fiscal Code, 10 Dec 2026 snapshot): Arts. 439(2), (4), 445, 447(1)-(2), 448^1(1), (2),
  (4), (5), 448^3(1), (2), (5), (6), 449(1)-(5), and 450(1), (1^1), (2).
- OUG 54/2026 Art. 10(1) pct. 10, 11: Art. 449(2)(u) and (3)(a^3), in force from 18 January 2027.
- Implementing norms: HG 1/2016 Title VIII `pct. 165(1)-(3)` (non-alcoholic beverage scope, the
  three `pct. 165(2)` exclusions and the `pct. 165(3)` restaurant/catering rule) and `pct. 165(8)`
  (mixed refills made in Romanian production warehouses), plus CPF Arts. 75 and 155(2) with
  CPC Art. 181 (free-day counting, 2025-2032 working-day calendar and 21 December pullback).

All six public evaluators preserve uncertainty with explicit `undeterminedNeedsEvidence` /
`needsEvidence` constructors (never emitting false `0`, `false`, or `"Not applicable"` on unresolved
branches) and leave `TitleVIII.evalNonHarmonizedPaymentDeadline` (protected `fiscal_code:447(2)`)
and `ProcSanctions` untouched.
-/

/-! ## 0. Source pins — covered leaves and the provisions they cite (official text of 10 Dec 2026) -/

private def art439_450Cites : List RoFiscal.Corpus.Cite := [
  { art := 34000, para := 1300, textSha := 0xa218b4c2de0f728fe4365646acbe8133ae125eddfeb07655c86e3e025a87c958 }, -- Art. 340(13)
  { art := 43500, para :=  300, textSha := 0x8126501ddf4eb42749e7200b2cee398d3730604b9c31d04f5466c9d79d0de62d }, -- Art. 435(3)
  { art := 43500, para :=  400, textSha := 0xc3fd1667d1ede5977a5be9611e1fef219a673548d3df55befe327e6dc5209bef }, -- Art. 435(4)
  { art := 43500, para := 1300, textSha := 0x615dff6680da03804ec6c1cb890a7919bf7c9a4e1511af6a7d212e517abeb7e7 }, -- Art. 435(13)
  { art := 43500, para := 1400, textSha := 0xc2e5a3b55edef7b062329be29ce3c9478ae3fa55bdec26a617a58f6db9686366 }, -- Art. 435(14)
  { art := 43900, para :=  100, textSha := 0x78dd4ac65d65acb2153bb635657846fb8a2db1668b9d3abfc3159fac601b6aeb }, -- Art. 439(1)
  { art := 43900, para :=  200, textSha := 0x7d96ec183ae504d2fba470c27238e8e455f53749d149e04582e76d8293f6cca8 }, -- Art. 439(2)
  { art := 43900, para :=  300, textSha := 0x0c383e2d8272b3b734b7eb74e54aa138147bf84abd2e6baea51a1b5a64f250d3 }, -- Art. 439(3)
  { art := 43900, para :=  400, textSha := 0xf240cb1c6f40e598065685525ecf0fc50311649528fabc00910872de15e52641 }, -- Art. 439(4)
  { art := 44100, para :=    0, textSha := 0x215a8383a06a367fb48175a66e5794cb2da5a786ae8234034155e932b28349a1 }, -- Art. 441
  { art := 44400, para :=  100, textSha := 0x4a6154f906f6ae010faefd2f999b73a815e9403e59631c6465c2e67936586b77 }, -- Art. 444(1)
  { art := 44500, para :=    0, textSha := 0xd7f498bd5694420406b396f041fc34cbc5a0ac22ede33009eed3b8da87311cf7 }, -- Art. 445
  { art := 44700, para :=  100, textSha := 0xa79ee01b6f73ff9d76fe32362d206f318f8d2b66f0dcff7dd6e1ee3045ba9267 }, -- Art. 447(1)
  { art := 44700, para :=  200, textSha := 0x859357055ee992cc9ae8f3090ee574ce24a299238dd69a796bc0db4fbaf64ad3 }, -- Art. 447(2)
  { art := 44801, para :=  100, textSha := 0xec910d092ddc46465bc3445bb56335835e8055556303eedef43c78a83a2cf16e }, -- Art. 448^1(1)
  { art := 44801, para :=  200, textSha := 0x152d82b5ece904e8477ed4fdd53924ec8d055d1582ee79e3a96df7cef49a33ef }, -- Art. 448^1(2)
  { art := 44801, para :=  300, textSha := 0x42cfef9a859ee7014f829529e11f2dc468ae89e0ed787ee02c0d14a6eb81059c }, -- Art. 448^1(3)
  { art := 44801, para :=  400, textSha := 0x6926c26d217111cf661ed854bef7ebe99cfe28db7a7bd6cff5029f75072484ce }, -- Art. 448^1(4)
  { art := 44801, para :=  500, textSha := 0x2d619d89e53d71f35156f4cf549c81b0486763d98c6f7bf5b0a59e19a189e3ef }, -- Art. 448^1(5)
  { art := 44803, para :=  100, textSha := 0x25cbf7a2db97d4adc23b433dadbbdc0e8def7222f353883b683605f5bb31eeda }, -- Art. 448^3(1)
  { art := 44803, para :=  200, textSha := 0xa0f62f221dcc565d04006a231c7f2ec29a70224c4a1aeca6a9ee8a40bc94db79 }, -- Art. 448^3(2)
  { art := 44803, para :=  300, textSha := 0xd697565c574a23667b3339bf5a1bb8309a91eb38f02626be6ea277051015c58f }, -- Art. 448^3(3)
  { art := 44803, para :=  400, textSha := 0x571b964a8bb881fe8b283715f3e203044273cc11d1191a01224c726ce3b620d4 }, -- Art. 448^3(4)
  { art := 44803, para :=  500, textSha := 0x9eb06e4e17b4a983e22432ab0d7fb0e1f081fcd08a725095cf3115f11c32f79a }, -- Art. 448^3(5)
  { art := 44803, para :=  600, textSha := 0x5bee9c2cb2d3d69d845f15b3f56f98d3b076bf4548aacee7fb278057a0a53932 }, -- Art. 448^3(6)
  { art := 44900, para :=  100, textSha := 0xea08c5ffe61103342ce8dd422e2e3b25bca2f36e566e94e7bc85dc1e54baf304 }, -- Art. 449(1)
  { art := 44900, para :=  200, textSha := 0x1e617064bccdb608520f1c832298b34e4b5adf5dc693f36630c66cb10c353a44 }, -- Art. 449(2)
  { art := 44900, para :=  300, textSha := 0xd46a1f6f5a3e7d2cc9c1e8fb56404a3439ed1c3454b175f10d4c72d99799ceb6 }, -- Art. 449(3)
  { art := 44900, para :=  400, textSha := 0xf4506a83ebe14f4cb623470b16c6f58de89b756d7ab2dc7072c3cb4614b9526f }, -- Art. 449(4)
  { art := 44900, para :=  500, textSha := 0x57e0bf015b124475307077ec9771f6f6f95449012e180dc1237b85c7542be766 }, -- Art. 449(5)
  { art := 45000, para :=  100, textSha := 0x58ea93e53e38c48ff59945b3141ed02d171a17f099a0b687f29684b17d33571b }, -- Art. 450(1)
  { art := 45000, para :=  101, textSha := 0x57b25246232103a857f92f991682b3164aaf4ee94fa2982581893e035cbdcb57 }, -- Art. 450(1^1)
  { art := 45000, para :=  200, textSha := 0x6a14db482eea38720d2f7749a14a34d657e831ed3b3108e9b25ca80a507ac10f }, -- Art. 450(2)
  { art := 45200, para :=  100, textSha := 0x1bbc8549afaca7c0c315c5590f64b2f45f36bca6a70fffdac42acad5fb151827 }  -- Art. 452(1)
]

theorem art439_450_cites_fresh :
    art439_450Cites.length = 34 ∧
    art439_450Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

/-- A changed digest is detected. -/
theorem art439_450_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 43900, para := 200, textSha := 0 } = false := by
  decide +kernel

/-- Reusable three-state factual flag for Title VIII Arts. 439-450 evaluators. -/
inductive Art439TriStatus where
  | yes
  | no
  | unknown
deriving DecidableEq, Repr

/-! ## 1. Article 439 — Non-Harmonized Product Scope & Added Sugar Definition (Art. 439(2), (4), HG pct. 165) -/

/-- Candidate product category under Art. 439(2)(a)-(g) and HG 1/2016 Title VIII pct. 165(1). -/
inductive Art439ProductCandidate where
  | heatedTobaccoCn2404_11_00
  | eLiquidCn2404_12_00_or_2404_19_90
  | tobaccoSubstituteCn2404_12_00_or_2404_19_10
  | nonAlcoholicBeverageCn2202
  | lowAlcoholBeverageMax1_2ABV_Cn2204_2205_2206_2208
  | oralNicotinePouchesTobaccoFreeCn2404_91_90
  | chewingOrNasalTobaccoCn2403_99_10_00
  | otherOutsideArt439
deriving DecidableEq, Repr

/-- Verification status of the Combined Nomenclature tariff code under Art. 439(3) (1 Jan 2023 CN or correspondence). -/
inductive Art439TariffVerification where
  | verifiedCn2023OrCorrespondence
  | unverifiedOrDisputedTariffCode
deriving DecidableEq, Repr

/-- Added-sugar ingredient classification under Art. 439(4) and HG 1/2016 Title VIII pct. 165(2). -/
inductive Art439AddedSugarIngredient where
  | notApplicableNonBeverage
  | noAddedSugarOrIntrinsicOrNonSugarSweetenerOnly
  | consumerAddedAtServiceOnly
  | caneBrownSugarOrCrystallineSucrose
  | invertSugarDextroseOrMolasses
  | honeySugars
  | syrupsMaltFruitRiceCornHfcsMapleGlucose
  | monoOrDisaccharidesFructoseSucroseGlucoseLactoseGalactose
  | nectarSugarsCoconutDateAgave
  | jamSugarsAddedAsIngredient
  | unknownIngredient
deriving DecidableEq, Repr

/-- Beverage presentation / service form under HG 1/2016 Title VIII pct. 165(2) and (3). -/
inductive Art439BeverageDeliveryForm where
  | notApplicableNonBeverage
  | readyToDrinkPackagedOrMeasurable
  | concentrateSyrupOrPowderNotReadyToDrink
  | preparedOnSpotUnmeasurableSugar
  | restaurantOrCateringService
  | unknownDeliveryForm
deriving DecidableEq, Repr

structure Art439ProductFacts where
  productCandidate : Art439ProductCandidate
  tariffVerification : Art439TariffVerification
  addedSugarIngredient : Art439AddedSugarIngredient
  beverageDeliveryForm : Art439BeverageDeliveryForm
  totalSugarGramsPer100Ml : Option Rat
deriving DecidableEq, Repr

inductive Art439ScopeStatus where
  | subjectArt439_2_a_HeatedTobacco
  | subjectArt439_2_b_ELiquid
  | subjectArt439_2_c_TobaccoSubstitute
  | subjectArt439_2_d_Beverage5To8g
  | subjectArt439_2_e_BeverageOver8g
  | subjectArt439_2_f_OralNicotinePouches
  | subjectArt439_2_g_ChewingOrNasalTobacco
  | outsideArt439OtherProduct
  | outsideArt439BeverageNoStatutoryAddedSugar
  | outsideArt439BeverageExcludedUnderHgPct165_2
  | restaurantOrCateringServiceNotProductionOrSaleHgPct165_3
  | outsideArt439BeverageBelow5gSugarThreshold
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art439AddedSugarStatus where
  | statutoryAddedSugarArt439_4
  | notStatutoryAddedSugar
  | notApplicableNonBeverage
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art439TobaccoSpecialRegimeScope where
  | eligibleForArt448_1AndArt448_3
  | standardChapterIIOnly
  | outsideChapterIIScope
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art439ScopeResult where
  scopeStatus : Art439ScopeStatus
  addedSugarStatus : Art439AddedSugarStatus
  tobaccoSpecialRegimeScope : Art439TobaccoSpecialRegimeScope
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Pure classifier for Art. 439(4) statutory added-sugar ingredients. -/
def isStatutoryAddedSugarArt439_4 : Art439AddedSugarIngredient → Bool
  | .caneBrownSugarOrCrystallineSucrose
  | .invertSugarDextroseOrMolasses
  | .honeySugars
  | .syrupsMaltFruitRiceCornHfcsMapleGlucose
  | .monoOrDisaccharidesFructoseSucroseGlucoseLactoseGalactose
  | .nectarSugarsCoconutDateAgave
  | .jamSugarsAddedAsIngredient => true
  | _ => false

private def art439ScopeMissingFacts (f : Art439ProductFacts) (scope : Art439ScopeStatus) : List FactKey :=
  if scope != .undeterminedNeedsEvidence then []
  else
    let isBev :=
      f.productCandidate == .nonAlcoholicBeverageCn2202 ||
      f.productCandidate == .lowAlcoholBeverageMax1_2ABV_Cn2204_2205_2206_2208
    let excludedForm :=
      f.beverageDeliveryForm == .concentrateSyrupOrPowderNotReadyToDrink ||
      f.beverageDeliveryForm == .preparedOnSpotUnmeasurableSugar ||
      f.beverageDeliveryForm == .restaurantOrCateringService
    let excludedIng :=
      f.addedSugarIngredient == .noAddedSugarOrIntrinsicOrNonSugarSweetenerOnly ||
      f.addedSugarIngredient == .consumerAddedAtServiceOnly
    (if f.tariffVerification == .unverifiedOrDisputedTariffCode then
      [.inputFact "f_tariff_verification" []]
    else []) ++
    (if isBev && !excludedForm && !excludedIng then
      (if f.addedSugarIngredient == .unknownIngredient then
        [.inputFact "f_added_sugar_ingredient" []] else []) ++
      (if f.beverageDeliveryForm == .unknownDeliveryForm then
        [.inputFact "f_beverage_delivery_form" []] else []) ++
      (if f.totalSugarGramsPer100Ml.isNone then
        [.inputFact "f_total_sugar_grams_per100_ml" []] else [])
    else [])

private def art439Scope (f : Art439ProductFacts) (scope : Art439ScopeStatus) (sugar : Art439AddedSugarStatus)
    (regime : Art439TobaccoSpecialRegimeScope) : Verdict Art439ScopeResult :=
  .value {
    scopeStatus := scope
    addedSugarStatus := sugar
    tobaccoSpecialRegimeScope := regime
    missingFacts := art439ScopeMissingFacts f scope
  }

/-- Beverage branch of Art. 439(2)(d)-(e) with HG pct. 165(2)-(3). A beverage described with a
    non-beverage ingredient or form, or with negative sugar, is contradictory input. Restaurant and
    catering service is not production or sale under pct. 165(3), whatever the sugar content. -/
private def art439BeverageScope (f : Art439ProductFacts) : Verdict Art439ScopeResult :=
  let sugar : Art439AddedSugarStatus :=
    if isStatutoryAddedSugarArt439_4 f.addedSugarIngredient then .statutoryAddedSugarArt439_4
    else match f.addedSugarIngredient with
      | .noAddedSugarOrIntrinsicOrNonSugarSweetenerOnly
      | .consumerAddedAtServiceOnly => .notStatutoryAddedSugar
      | _ => .undeterminedNeedsEvidence
  if f.addedSugarIngredient == .notApplicableNonBeverage ||
      f.beverageDeliveryForm == .notApplicableNonBeverage then
    .blocked (.conflict 43901 43901)
  else if f.totalSugarGramsPer100Ml.any (fun s => decide (s < 0)) then
    .blocked (.conflict 43902 43902)
  else match f.beverageDeliveryForm, sugar, f.totalSugarGramsPer100Ml with
    | .restaurantOrCateringService, _, _ =>
        art439Scope f .restaurantOrCateringServiceNotProductionOrSaleHgPct165_3 sugar .outsideChapterIIScope
    | .concentrateSyrupOrPowderNotReadyToDrink, _, _ | .preparedOnSpotUnmeasurableSugar, _, _ =>
        art439Scope f .outsideArt439BeverageExcludedUnderHgPct165_2 sugar .outsideChapterIIScope
    | _, .notStatutoryAddedSugar, _ =>
        art439Scope f .outsideArt439BeverageNoStatutoryAddedSugar sugar .outsideChapterIIScope
    | .readyToDrinkPackagedOrMeasurable, .statutoryAddedSugarArt439_4, some s =>
        if s < 5 then art439Scope f .outsideArt439BeverageBelow5gSugarThreshold sugar .outsideChapterIIScope
        else if s ≤ 8 then art439Scope f .subjectArt439_2_d_Beverage5To8g sugar .standardChapterIIOnly
        else art439Scope f .subjectArt439_2_e_BeverageOver8g sugar .standardChapterIIOnly
    | _, _, _ => art439Scope f .undeterminedNeedsEvidence sugar .undeterminedNeedsEvidence

/-- Evaluates Art. 439(2) product scope, Art. 439(4) added-sugar ingredient classification, and
    HG 1/2016 Title VIII pct. 165 beverage exclusions without guessing unverified CN codes or sugar levels. -/
def evalArt439ProductScopeAndSugar (f : Art439ProductFacts) : Verdict Art439ScopeResult :=
  match f.tariffVerification with
  | .unverifiedOrDisputedTariffCode =>
      art439Scope f .undeterminedNeedsEvidence .undeterminedNeedsEvidence .undeterminedNeedsEvidence
  | .verifiedCn2023OrCorrespondence =>
      match f.productCandidate with
      | .heatedTobaccoCn2404_11_00 =>
          art439Scope f .subjectArt439_2_a_HeatedTobacco .notApplicableNonBeverage .eligibleForArt448_1AndArt448_3
      | .eLiquidCn2404_12_00_or_2404_19_90 =>
          art439Scope f .subjectArt439_2_b_ELiquid .notApplicableNonBeverage .standardChapterIIOnly
      | .tobaccoSubstituteCn2404_12_00_or_2404_19_10 =>
          art439Scope f .subjectArt439_2_c_TobaccoSubstitute .notApplicableNonBeverage .standardChapterIIOnly
      | .oralNicotinePouchesTobaccoFreeCn2404_91_90 =>
          art439Scope f .subjectArt439_2_f_OralNicotinePouches .notApplicableNonBeverage .standardChapterIIOnly
      | .chewingOrNasalTobaccoCn2403_99_10_00 =>
          art439Scope f .subjectArt439_2_g_ChewingOrNasalTobacco .notApplicableNonBeverage .eligibleForArt448_1AndArt448_3
      | .otherOutsideArt439 =>
          art439Scope f .outsideArt439OtherProduct .notApplicableNonBeverage .outsideChapterIIScope
      | .nonAlcoholicBeverageCn2202 | .lowAlcoholBeverageMax1_2ABV_Cn2204_2205_2206_2208 =>
          art439BeverageScope f

/-! ## 2. Articles 445 & 447(1) — Taxpayer Obligations, Annual Return & Payment Deadlines -/

/-- Non-harmonized excise taxpayer role and operation under Arts. 441, 444, 445, 447, and 448^1. -/
inductive Art445OperationRole where
  | domesticProducerSellingInRomaniaArt441_c
  | icaInRomaniaArt441_a
  | importReleasedForFreeCirculationArt441_b
  | romanianProductionWarehouseArt448_1
  | nonTaxableExportOrPersonalUseNotArt444
  | unknownOperation
deriving DecidableEq, Repr

structure Art445And447Facts where
  operationRole : Art445OperationRole
  chargeabilityDate : Core.Date
  hasArt319InvoicingObligation : Art439TriStatus
deriving DecidableEq, Repr

inductive Art445TaxpayerComplianceStatus where
  | chapterIITaxpayerObligationsApplyArt445
  | routedToChapterIWarehouseRegimeArt448_1
  | notArt444TaxpayerNoArt445Obligations
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art447PaymentDeadlineStatus where
  | dueOnWorkingDayArt447_1 (day : Day)
  | dueOnChargeabilityDayImportArt447_2 (day : Day)
  | routedToChapterIArt345ViaArt448_1
  | noPaymentDueNonTaxable
  | calendarOutOf2025_2032RangeNeedsVerification
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art445AnnualReturnStatus where
  | dueOnWorkingDayFollowingApril30 (day : Day)
  | routedToChapterIWarehouseRegimeArt448_1
  | notRequiredNonTaxpayer
  | calendarOutOf2025_2032RangeNeedsVerification
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art445InvoiceDisclosureStatus where
  | requiredSeparateExciseLineArt445_d
  | notRequiredNotProducerSellingInRomania
  | notRequiredNoArt319InvoiceObligation
  | routedToChapterIWarehouseRegimeArt448_1
  | notRequiredNonTaxpayer
  | undeterminedNeedsArt319Status
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art445And447Result where
  complianceStatus : Art445TaxpayerComplianceStatus
  paymentDeadline : Art447PaymentDeadlineStatus
  annualReturnDeadline : Art445AnnualReturnStatus
  invoiceDisclosureArt445_d : Art445InvoiceDisclosureStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates Art. 445(a)-(d) obligations (registration, remittance responsibility, April 30 annual return,
    and Art. 445(d) separate invoice disclosure for producer-sellers under Art. 319) together with
    Art. 447(1) monthly 25th payment deadlines adjusted by CPF Arts. 75 and 155(2) over 2025-2032.
    A chargeability date before 1 January 2025 is before coverage. -/
private abbrev firstCoveredYear439 : Nat := 2025

def evalArt445And447ObligationsAndDeadlines (f : Art445And447Facts) : Verdict Art445And447Result :=
  if f.chargeabilityDate.year < firstCoveredYear439 then .blocked (.beforeCoverage (ymd firstCoveredYear439 1 1)) else
  match f.operationRole with
  | .unknownOperation =>
      .value {
        complianceStatus := .undeterminedNeedsEvidence
        paymentDeadline := .undeterminedNeedsEvidence
        annualReturnDeadline := .undeterminedNeedsEvidence
        invoiceDisclosureArt445_d := .undeterminedNeedsEvidence
        missingFacts := [.inputFact "f_operation_role" []]
      }
  | .nonTaxableExportOrPersonalUseNotArt444 =>
      .value {
        complianceStatus := .notArt444TaxpayerNoArt445Obligations
        paymentDeadline := .noPaymentDueNonTaxable
        annualReturnDeadline := .notRequiredNonTaxpayer
        invoiceDisclosureArt445_d := .notRequiredNonTaxpayer
        missingFacts := []
      }
  | .romanianProductionWarehouseArt448_1 =>
      .value {
        complianceStatus := .routedToChapterIWarehouseRegimeArt448_1
        paymentDeadline := .routedToChapterIArt345ViaArt448_1
        annualReturnDeadline := .routedToChapterIWarehouseRegimeArt448_1
        invoiceDisclosureArt445_d := .routedToChapterIWarehouseRegimeArt448_1
        missingFacts := []
      }
  | .domesticProducerSellingInRomaniaArt441_c
  | .icaInRomaniaArt441_a
  | .importReleasedForFreeCirculationArt441_b =>
      let payOutcome : Art447PaymentDeadlineStatus :=
        match f.operationRole with
        | .importReleasedForFreeCirculationArt441_b =>
            .dueOnChargeabilityDayImportArt447_2 f.chargeabilityDate.serial
        | _ =>
            match following25WorkingDay f.chargeabilityDate.year.toNat f.chargeabilityDate.month with
            | .value d => .dueOnWorkingDayArt447_1 d
            | _ => .calendarOutOf2025_2032RangeNeedsVerification
      let retOutcome : Art445AnnualReturnStatus :=
        match evalNextWorkingDayVerdict (ymd (f.chargeabilityDate.year + 1) 4 30) with
        | .value d => .dueOnWorkingDayFollowingApril30 d
        | _ => .calendarOutOf2025_2032RangeNeedsVerification
      let invOutcome : Art445InvoiceDisclosureStatus :=
        match f.operationRole with
        | .domesticProducerSellingInRomaniaArt441_c =>
            match f.hasArt319InvoicingObligation with
            | .yes => .requiredSeparateExciseLineArt445_d
            | .no => .notRequiredNoArt319InvoiceObligation
            | .unknown => .undeterminedNeedsArt319Status
        | _ => .notRequiredNotProducerSellingInRomania
      .value {
        complianceStatus := .chapterIITaxpayerObligationsApplyArt445
        paymentDeadline := payOutcome
        annualReturnDeadline := retOutcome
        invoiceDisclosureArt445_d := invOutcome
        missingFacts :=
          if invOutcome == .undeterminedNeedsArt319Status then
            [.inputFact "f_has_art319_invoicing_obligation" []]
          else []
      }

/-! ## 3. Article 448^1 — Production Tax Warehouse Exception & 5-Day Discontinuation Notice -/

/-- Product category evaluated for the Art. 448^1 production tax warehouse exception. -/
inductive Art448_1ProductKind where
  | heatedTobaccoArt439_2_a
  | chewingOrNasalTobaccoArt439_2_g
  | mixedRefillHeatedTobaccoWithLiquidOrSubstituteHgPct165_8
  | otherArt439ProductIneligibleFor448_1
  | unknownProduct
deriving DecidableEq, Repr

/-- Activity carried out at the facility under Art. 448^1(1)-(2). -/
inductive Art448_1FacilityActivity where
  | productionOrTransformationInRomania
  | storageOrDistributionOnly
  | productionOutsideRomania
  | unknownActivity
deriving DecidableEq, Repr

structure Art448_1WarehouseFacts where
  productKind : Art448_1ProductKind
  facilityActivity : Art448_1FacilityActivity
  hasAncillaryProductionActivities : Art439TriStatus
  holdsManufacturedTobaccoWarehouseAuth : Art439TriStatus
  intendsToDiscontinueManufacturedTobacco : Art439TriStatus
  plannedDiscontinuationDay : Option Day
  customsNoticeDay : Option Day
deriving DecidableEq, Repr

inductive Art448_1WarehouseRegimeStatus where
  | chapterIProductionWarehouseExceptionApplies
  | chapterIRulesForMixedRefillHgPct165_8
  | standardChapterIIAppliesOutsideArt448_1
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art448_1AncillaryActivityStatus where
  | noAncillaryActivitiesReported
  | requiresPrincipalActivityConnectionAppraisalArt448_1_3
  | notListedForMixedRefillHgPct165_8
  | notApplicableOutsideArt448_1Warehouse
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art448_1DiscontinuationNoticeStatus where
  | timelyCustomsNoticeMin5DaysPrior (latestNoticeDay : Day)
  | lateCustomsNoticeBelow5DaysPrior (latestNoticeDay : Day)
  | noticeNotPriorToDiscontinuation (latestNoticeDay : Day)
  | customsNoticeRequiredByDay (latestNoticeDay : Day)
  | customsNoticeRequiredMin5DaysPriorNeedsDates
  | notRequiredNoDiscontinuationOrNotMixedTobaccoWarehouse
  | notListedForMixedRefillHgPct165_8
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art448_1WarehouseResult where
  warehouseRegime : Art448_1WarehouseRegimeStatus
  ancillaryActivityStatus : Art448_1AncillaryActivityStatus
  discontinuationNoticeArt448_1_5 : Art448_1DiscontinuationNoticeStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Last day on which an Art. 448^1(5) notice leaves 5 free days before the change. CPF Art. 75 sends
    the count to CPC Art. 181(1) pct. 2, which excludes both the day of the notice and the day of the
    change. The date is not moved for weekends, because a later date would leave fewer than 5 days. -/
private def latestArt448_1_5NoticeDay (changeDay : Day) : Day := changeDay - 6

/-- Evaluates Art. 448^1(1), (2), (4) production tax warehouse qualification and incorporated Chapter I
    manufactured-tobacco regime for Art. 439(2)(a) and (g) products, flags Art. 448^1(3) ancillary
    activity connection appraisal, and enforces the Art. 448^1(5) minimum 5-day prior customs notice.
    Refills mixing Art. 439(2)(a) with (b) or (c) follow the shorter HG pct. 165(8) list of Chapter I
    rules and Art. 444^1. That list does not name Art. 448^1(3) or (5). -/
def evalArt448s1WarehouseException (f : Art448_1WarehouseFacts) : Verdict Art448_1WarehouseResult :=
  let regime : Art448_1WarehouseRegimeStatus :=
    match f.productKind, f.facilityActivity with
    | .otherArt439ProductIneligibleFor448_1, _
    | _, .storageOrDistributionOnly | _, .productionOutsideRomania =>
        .standardChapterIIAppliesOutsideArt448_1
    | .heatedTobaccoArt439_2_a, .productionOrTransformationInRomania
    | .chewingOrNasalTobaccoArt439_2_g, .productionOrTransformationInRomania =>
        .chapterIProductionWarehouseExceptionApplies
    | .mixedRefillHeatedTobaccoWithLiquidOrSubstituteHgPct165_8, .productionOrTransformationInRomania =>
        .chapterIRulesForMixedRefillHgPct165_8
    | _, _ => .undeterminedNeedsEvidence
  let ancillary : Art448_1AncillaryActivityStatus :=
    match regime with
    | .standardChapterIIAppliesOutsideArt448_1 => .notApplicableOutsideArt448_1Warehouse
    | .undeterminedNeedsEvidence => .undeterminedNeedsEvidence
    | .chapterIRulesForMixedRefillHgPct165_8 => .notListedForMixedRefillHgPct165_8
    | .chapterIProductionWarehouseExceptionApplies =>
        match f.hasAncillaryProductionActivities with
        | .no => .noAncillaryActivitiesReported
        | .yes => .requiresPrincipalActivityConnectionAppraisalArt448_1_3
        | .unknown => .undeterminedNeedsEvidence
  let notice : Art448_1DiscontinuationNoticeStatus :=
    match regime, f.holdsManufacturedTobaccoWarehouseAuth, f.intendsToDiscontinueManufacturedTobacco with
    | .standardChapterIIAppliesOutsideArt448_1, _, _ | _, .no, _ | _, _, .no =>
        .notRequiredNoDiscontinuationOrNotMixedTobaccoWarehouse
    | .chapterIRulesForMixedRefillHgPct165_8, _, _ => .notListedForMixedRefillHgPct165_8
    | .chapterIProductionWarehouseExceptionApplies, .yes, .yes =>
        match f.plannedDiscontinuationDay, f.customsNoticeDay with
        | none, _ => .customsNoticeRequiredMin5DaysPriorNeedsDates
        | some changeDay, none => .customsNoticeRequiredByDay (latestArt448_1_5NoticeDay changeDay)
        | some changeDay, some noticeDay =>
            let latest := latestArt448_1_5NoticeDay changeDay
            if changeDay ≤ noticeDay then .noticeNotPriorToDiscontinuation latest
            else if noticeDay ≤ latest then .timelyCustomsNoticeMin5DaysPrior latest
            else .lateCustomsNoticeBelow5DaysPrior latest
    | _, _, _ => .undeterminedNeedsEvidence
  let mf : List FactKey :=
    if regime == .undeterminedNeedsEvidence then
      (if f.productKind == .unknownProduct then [.inputFact "f_product_kind" []] else []) ++
      (if f.facilityActivity == .unknownActivity then [.inputFact "f_facility_activity" []] else [])
    else
      (if ancillary == .undeterminedNeedsEvidence && f.hasAncillaryProductionActivities == .unknown then
        [.inputFact "f_has_ancillary_production_activities" []]
      else []) ++
      (if notice == .undeterminedNeedsEvidence then
        (if f.holdsManufacturedTobaccoWarehouseAuth == .unknown then
          [.inputFact "f_holds_manufactured_tobacco_warehouse_auth" []] else []) ++
        (if f.intendsToDiscontinueManufacturedTobacco == .unknown then
          [.inputFact "f_intends_to_discontinue_manufactured_tobacco" []] else [])
      else if notice == .customsNoticeRequiredMin5DaysPriorNeedsDates &&
          f.plannedDiscontinuationDay.isNone then
        [.inputFact "f_planned_discontinuation_date" []]
      else [])
  .value {
    warehouseRegime := regime
    ancillaryActivityStatus := ancillary
    discontinuationNoticeArt448_1_5 := notice
    missingFacts := mf
  }

/-! ## 4. Article 448^3 — Private Individuals & Intra-EU Personal Transport (Art. 448^3(1), (2), (5), (6)) -/

/-- Quantity measurement for Art. 439(2)(a) and (g) products carried by an individual under Art. 448^3(5).
    Preserves the statutory alternative ("250 g sau 800 de stickuri") for heated tobacco and flags
    split-metric cases (where grams and sticks fall on opposite sides of their caps) rather than guessing. -/
inductive Art448_3ProductQuantity where
  | heatedTobaccoByGrams (grams : Rat)
  | heatedTobaccoBySticks (sticks : Nat)
  | heatedTobaccoGramsAndSticks (grams : Rat) (sticks : Nat)
  | chewingTobaccoGrams (grams : Rat)
  | nasalTobaccoGrams (grams : Rat)
  | otherNonHarmonizedProductOutside448_3
  | unknownProductOrQuantity
deriving DecidableEq, Repr

/-- Origin of the carried goods for Art. 448^3(1) (other EU Member State vs third country/territory). -/
inductive Art448_3OriginTerritory where
  | otherEuMemberState
  | thirdCountryOrTerritory
  | unknownOrigin
deriving DecidableEq, Repr

/-- Result of factual appraisal under Art. 448^3(3) (six-factor own-use vs commercial-purpose test). -/
inductive Art448_3CommercialAppraisal where
  | consistentWithPersonalUse
  | commercialPurposeEstablished
  | unresolvedNeedsArt448_3_3Appraisal
deriving DecidableEq, Repr

structure Art448_3TravelerFacts where
  productQuantity : Art448_3ProductQuantity
  originTerritory : Art448_3OriginTerritory
  acquiredByIndividualPersonallyTransported : Art439TriStatus
  transportIsRepetitive : Art439TriStatus
  transportIsSystematic : Art439TriStatus
  commercialAppraisal : Art448_3CommercialAppraisal
  destinedForConsumptionInRomania : Art439TriStatus
deriving DecidableEq, Repr

inductive Art448_3QuantityCheckStatus where
  | withinPersonalUseLimitsArt448_3_5
  | exceedsPersonalUseLimitsArt448_3_5
  | splitHeatedTobaccoMetricsNeedsJointOrderVerification
  | outsideArt448_3ProductScope
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art448_3TaxabilityStatus where
  | chargeableOnlyInAcquisitionMsArt448_3_1
  | chargeableOnlyInAcquisitionMsDeemedOwnUseArt448_3_5
  | commercialAcquisitionExciseDueInRomaniaArt448_3_6
  | exciseDueInRomaniaExcessWhetherOrNotOccasional
  | commercialNotPersonalOrNonOccasionalExciseDueInRomania
  | commercialNotDestinedForRoConsumptionCheckTransit
  | exceedsLimitsNotDestinedForRoConsumptionCheckTransit
  | outsideArt448_3ProductScope
  | outsideArt448_3ThirdCountryUseCustomsTravellerRules
  | splitMetricNeedsJointOrderVerificationArt448_3_4
  | needsOccasionalityJointOrderCriteriaArt448_3_2_4
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art448_3TravelerResult where
  quantityStatus : Art448_3QuantityCheckStatus
  taxabilityOutcome : Art448_3TaxabilityStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Chargeability of Art. 439(2)(a)/(g) tobacco brought from another Member State. Above the alin. (5)
    limits and destined for Romania, excise is due whether the carriage is occasional (alin. (6)) or
    not (outside alin. (1)-(2)), so occasionality decides only smaller quantities. Occasional carriage
    within the limits is deemed own use by alin. (5) unless the alin. (3) elements show a commercial
    purpose. -/
private def art448_3Chargeability (f : Art448_3TravelerFacts) (quantity : Art448_3QuantityCheckStatus) :
    Art448_3TaxabilityStatus :=
  let occasional := f.transportIsRepetitive == .no && f.transportIsSystematic == .no
  let notOwnUse := f.acquiredByIndividualPersonallyTransported == .no ||
    (f.transportIsRepetitive == .yes && f.transportIsSystematic == .yes) ||
    f.commercialAppraisal == .commercialPurposeEstablished
  match quantity, f.destinedForConsumptionInRomania with
  | .outsideArt448_3ProductScope, _ => .outsideArt448_3ProductScope
  | .exceedsPersonalUseLimitsArt448_3_5, .no => .exceedsLimitsNotDestinedForRoConsumptionCheckTransit
  | .exceedsPersonalUseLimitsArt448_3_5, .unknown => .undeterminedNeedsEvidence
  | .exceedsPersonalUseLimitsArt448_3_5, .yes =>
      if f.acquiredByIndividualPersonallyTransported == .yes && occasional then
        .commercialAcquisitionExciseDueInRomaniaArt448_3_6
      else if notOwnUse then .commercialNotPersonalOrNonOccasionalExciseDueInRomania
      else .exciseDueInRomaniaExcessWhetherOrNotOccasional
  | _, destination =>
      if notOwnUse then
        match destination with
        | .yes => .commercialNotPersonalOrNonOccasionalExciseDueInRomania
        | .no => .commercialNotDestinedForRoConsumptionCheckTransit
        | .unknown => .undeterminedNeedsEvidence
      else if f.acquiredByIndividualPersonallyTransported == .unknown then .undeterminedNeedsEvidence
      else if !occasional then .needsOccasionalityJointOrderCriteriaArt448_3_2_4
      else match quantity with
        | .withinPersonalUseLimitsArt448_3_5 =>
            if f.commercialAppraisal == .consistentWithPersonalUse then .chargeableOnlyInAcquisitionMsArt448_3_1
            else .chargeableOnlyInAcquisitionMsDeemedOwnUseArt448_3_5
        | .splitHeatedTobaccoMetricsNeedsJointOrderVerification =>
            .splitMetricNeedsJointOrderVerificationArt448_3_4
        | _ => .undeterminedNeedsEvidence

/-- Evaluates Art. 448^3(1), (2), (5), and (6) for individuals transporting Art. 439(2)(a)/(g) tobacco
    products from another EU Member State into Romania, fixing the heated-tobacco alternative-limit
    model ("250 g sau 800 de stickuri") and enforcing the Art. 448^3(6) Romanian-consumption gate. -/
def evalArt448s3PrivateIndividualTobacco (f : Art448_3TravelerFacts) : Verdict Art448_3TravelerResult :=
  let qtyVerdict : Verdict Art448_3QuantityCheckStatus :=
    match f.productQuantity with
    | .otherNonHarmonizedProductOutside448_3 => .value .outsideArt448_3ProductScope
    | .unknownProductOrQuantity => .value .undeterminedNeedsEvidence
    | .heatedTobaccoByGrams g =>
        if g < 0 then .blocked (.conflict 44831 44831)
        else .value (if g ≤ 250 then .withinPersonalUseLimitsArt448_3_5 else .exceedsPersonalUseLimitsArt448_3_5)
    | .heatedTobaccoBySticks s =>
        .value (if s ≤ 800 then .withinPersonalUseLimitsArt448_3_5 else .exceedsPersonalUseLimitsArt448_3_5)
    | .heatedTobaccoGramsAndSticks g s =>
        if g < 0 then .blocked (.conflict 44831 44831)
        else if g ≤ 250 && s ≤ 800 then .value .withinPersonalUseLimitsArt448_3_5
        else if g > 250 && s > 800 then .value .exceedsPersonalUseLimitsArt448_3_5
        else .value .splitHeatedTobaccoMetricsNeedsJointOrderVerification
    | .chewingTobaccoGrams g =>
        if g < 0 then .blocked (.conflict 44831 44831)
        else .value (if g ≤ 250 then .withinPersonalUseLimitsArt448_3_5 else .exceedsPersonalUseLimitsArt448_3_5)
    | .nasalTobaccoGrams g =>
        if g < 0 then .blocked (.conflict 44831 44831)
        else .value (if g ≤ 250 then .withinPersonalUseLimitsArt448_3_5 else .exceedsPersonalUseLimitsArt448_3_5)
  Core.Verdict.bind qtyVerdict fun qtyStatus =>
    let taxOut : Art448_3TaxabilityStatus :=
      match qtyStatus, f.originTerritory with
      | .outsideArt448_3ProductScope, _ => .outsideArt448_3ProductScope
      | _, .thirdCountryOrTerritory => .outsideArt448_3ThirdCountryUseCustomsTravellerRules
      | _, .unknownOrigin => .undeterminedNeedsEvidence
      | _, .otherEuMemberState => art448_3Chargeability f qtyStatus
    let mf : List FactKey :=
      if taxOut == .undeterminedNeedsEvidence then
        (if f.productQuantity == .unknownProductOrQuantity then [.inputFact "f_product_quantity" []] else []) ++
        (if f.originTerritory == .unknownOrigin then [.inputFact "f_origin_territory" []] else []) ++
        (if f.acquiredByIndividualPersonallyTransported == .unknown then
          [.inputFact "f_acquired_by_individual_personally_transported" []] else []) ++
        (if (qtyStatus == .exceedsPersonalUseLimitsArt448_3_5 ||
             f.acquiredByIndividualPersonallyTransported == .no ||
             (f.transportIsRepetitive == .yes && f.transportIsSystematic == .yes) ||
             f.commercialAppraisal == .commercialPurposeEstablished) &&
            f.destinedForConsumptionInRomania == .unknown then
          [.inputFact "f_destined_for_consumption_in_romania" []] else [])
      else if taxOut == .needsOccasionalityJointOrderCriteriaArt448_3_2_4 then
        (if f.productQuantity == .unknownProductOrQuantity then [.inputFact "f_product_quantity" []] else []) ++
        (if f.transportIsRepetitive == .unknown then [.inputFact "f_transport_is_repetitive" []] else []) ++
        (if f.transportIsSystematic == .unknown then [.inputFact "f_transport_is_systematic" []] else [])
      else []
    .value {
      quantityStatus := qtyStatus
      taxabilityOutcome := taxOut
      missingFacts := mf
    }

/-! ## 5. Article 449 — Excise Contraventions, Fine Ranges, Ancillary & Permit Sanctions (Art. 449(1)-(5)) -/

/-- Complete statutory catalogue of Title VIII contraventions under Art. 449(1)(a)-(l) and Art. 449(2)(a)-(u).
    Letter (u), the breach of Art. 435(11), (11^1) or (11^2), covers deeds from 18 January 2027
    (`Art435.cigarettePromotionBanFirstDay`). -/
inductive Art449Offence where
  | minor_a | minor_b | minor_c | minor_d | minor_e | minor_f | minor_g
  | minor_h | minor_i | minor_j | minor_k | minor_k1 | minor_l
  | major_a | major_a1 | major_b | major_c | major_d | major_e | major_f
  | major_g | major_g1 | major_g2 | major_h | major_i | major_j | major_k
  | major_l | major_m | major_n | major_o435_3_4 | major_o435_13_14
  | major_p | major_p1 | major_q | major_r | major_s | major_sComma
  | major_t | major_tComma | major_u
deriving DecidableEq, Repr

/-- Criminal-law boundary under Art. 449(1)-(2) and Art. 452(1)(h), (m). Letters (k) and (t-comma) of
    Art. 449(2) cover quantities below the limit and Art. 452 quantities above it, so a quantity
    exactly at the limit is stated separately. -/
inductive Art449CriminalBoundary where
  | notCriminalBelowArt452Limits
  | exactlyAtArt452QuantityLimit
  | constitutesCriminalOffenceOrExceedsArt452Limit
  | unknownCriminalStatus
deriving DecidableEq, Repr

/-- Excise-difference calculation inputs for Art. 449(2)(a^1) / Art. 449(3)(a^2) (excess cigarettes over Art. 340(13)). -/
structure Art449CigaretteExcessDifference where
  priorExciseRateLeiPer1000 : Rat
  increasedExciseRateLeiPer1000 : Rat
  excessCigarettesThousands : Rat
deriving DecidableEq, Repr

/-- Authorizations (Art. 449(4)-(5)) and attestations (Art. 449(5) only). -/
inductive Art449PermitOrAttestation where
  | noListedPermitOrAttestation
  | taxWarehouseAuthorization
  | registeredConsigneeAuthorization
  | registeredConsignorAuthorization
  | authorizedImporterAuthorization
  | certifiedConsigneeAttestation
  | certifiedConsignorAttestation
  | wholesaleEnergyNoStorageAttestation
  | distributorAttestation
  | registeredExporterAttestation
  | unknownPermitOrAttestation
deriving DecidableEq, Repr

/-- `offenceDay` and `goodsGivenAwayFree` are asked for letter (u) of Art. 449(2) only. -/
structure Art449SanctionFacts where
  offence : Art449Offence
  criminalBoundary : Art449CriminalBoundary
  goodsAlreadySold : Art439TriStatus
  isWholesaleOrRetailTrader : Art439TriStatus
  isExciseProducer : Art439TriStatus
  cigaretteExcessDifference : Option Art449CigaretteExcessDifference
  heldPermitOrAttestation : Art449PermitOrAttestation
  hasControlBodyProposal : Art439TriStatus
  offenceDay : Option Day := none
  goodsGivenAwayFree : Option Bool := none
deriving DecidableEq, Repr

inductive Art449ContraventionStatus where
  | minorContraventionArt449_1
  | majorContraventionArt449_2
  | excludedCriminalOffenceNotContravention
  | undeterminedNeedsCriminalStatus
deriving DecidableEq, Repr

inductive Art449FineBandStatus where
  | lei2000To5000Art449_1
  | lei20000To100000Art449_3
  | notApplicableCriminalOffence
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art449ConfiscationStatus where
  | confiscateProducts
  | confiscateSaleProceeds
  | confiscateProductsOrProceedsIfSold
  | payMarketPriceOfGoodsGivenAwayArt449_3_a3
  | confiscateProductsOrPayMarketPriceIfGivenAwayArt449_3_a3
  | noProductOrProceedsConfiscation
  | notApplicableCriminalOffence
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art449TransportConfiscationStatus where
  | confiscateTankersContainersVehiclesArt449_3_b
  | noTransportConfiscation
  | notApplicableCriminalOffence
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art449TradingSuspensionStatus where
  | suspendTrading1To3MonthsArt449_3_c_or_e
  | noTradingSuspension
  | needsTraderStatusForArt449_3_c
  | notApplicableCriminalOffence
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art449ProductionSealStatus where
  | stopProductionBySealingInstallationArt449_3_d
  | noProductionSealing
  | needsProducerStatusForArt449_3_d
  | notApplicableCriminalOffence
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art449ExciseDifferenceStatus where
  | dueExciseDifferenceLeiArt449_3_a2 (amountLei : Rat)
  | dueExciseDifferenceNeedsRatesAndExcessQuantity
  | noExciseDifferenceSanction
  | notApplicableCriminalOffence
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art449PermitMeasureStatus where
  | competentAuthorityMaySuspendAuthorizationArt449_4
  | competentAuthorityMayRevokePermitOrAttestationArt449_5
  | eligibleNeedsControlBodyProposal
  | noPermitMeasureWithoutControlBodyProposal
  | noPermitMeasureForOffenceOrInstrument
  | needsHeldPermitOrAttestationInfo
  | notApplicableCriminalOffence
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art449SanctionResult where
  contraventionStatus : Art449ContraventionStatus
  fineBand : Art449FineBandStatus
  confiscation : Art449ConfiscationStatus
  transportConfiscation : Art449TransportConfiscationStatus
  tradingSuspension : Art449TradingSuspensionStatus
  productionSealing : Art449ProductionSealStatus
  exciseDifference : Art449ExciseDifferenceStatus
  permitMeasure : Art449PermitMeasureStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

def Art449Offence.isMinor : Art449Offence → Bool
  | .minor_a | .minor_b | .minor_c | .minor_d | .minor_e | .minor_f | .minor_g
  | .minor_h | .minor_i | .minor_j | .minor_k | .minor_k1 | .minor_l => true
  | _ => false

def Art449PermitOrAttestation.isAuthorizationArt449_4 : Art449PermitOrAttestation → Bool
  | .taxWarehouseAuthorization
  | .registeredConsigneeAuthorization
  | .registeredConsignorAuthorization
  | .authorizedImporterAuthorization => true
  | _ => false

def Art449PermitOrAttestation.isPermitOrAttestationArt449_5 : Art449PermitOrAttestation → Bool
  | .taxWarehouseAuthorization
  | .registeredConsigneeAuthorization
  | .registeredConsignorAuthorization
  | .authorizedImporterAuthorization
  | .certifiedConsigneeAttestation
  | .certifiedConsignorAttestation
  | .wholesaleEnergyNoStorageAttestation
  | .distributorAttestation
  | .registeredExporterAttestation => true
  | _ => false

private inductive Art449PermitMeasureKind where
  | suspensionArt449_4
  | revocationArt449_5
deriving DecidableEq

/-- Contraventions for which Art. 449(4) allows suspension and Art. 449(5) allows revocation. -/
private def Art449PermitMeasureKind.listsOffence : Art449PermitMeasureKind → Art449Offence → Bool
  | .suspensionArt449_4, .minor_j | .suspensionArt449_4, .major_g | .suspensionArt449_4, .major_m
  | .revocationArt449_5, .minor_b | .revocationArt449_5, .minor_d | .revocationArt449_5, .minor_e
  | .revocationArt449_5, .major_p1 => true
  | _, _ => false

private def Art449PermitMeasureKind.covers : Art449PermitMeasureKind → Art449PermitOrAttestation → Bool
  | .suspensionArt449_4, permit => permit.isAuthorizationArt449_4
  | .revocationArt449_5, permit => permit.isPermitOrAttestationArt449_5

private inductive Art449PermitMeasureGate where
  | offenceNotListed
  | permitNotCovered
  | permitUnknown
  | proposalMissing
  | proposalUnknown
  | authorityMayOrder

/-- The single Art. 449(4)-(5) test shared by the sanction (Art. 449) and competence (Art. 450) rules. -/
private def permitMeasureGate (measure : Art449PermitMeasureKind) (offence : Art449Offence)
    (permit : Art449PermitOrAttestation) (proposal : Art439TriStatus) : Art449PermitMeasureGate :=
  if !measure.listsOffence offence then .offenceNotListed
  else if permit == .unknownPermitOrAttestation then
    if proposal == .no then .proposalMissing else .permitUnknown
  else if !measure.covers permit then .permitNotCovered
  else match proposal with
    | .yes => .authorityMayOrder
    | .no => .proposalMissing
    | .unknown => .proposalUnknown

private def art449MissingFacts (f : Art449SanctionFacts) (res : Art449SanctionResult) : List FactKey :=
  (if res.contraventionStatus == .undeterminedNeedsCriminalStatus &&
      f.criminalBoundary == .unknownCriminalStatus then
    [.inputFact "f_criminal_boundary" []]
  else []) ++
  (if res.confiscation == .confiscateProductsOrProceedsIfSold && f.goodsAlreadySold == .unknown then
    [.inputFact "f_goods_already_sold" []]
  else []) ++
  (if res.confiscation == .confiscateProductsOrPayMarketPriceIfGivenAwayArt449_3_a3 then
    [.inputFact "f_goods_given_away_free" []]
  else []) ++
  (if res.tradingSuspension == .needsTraderStatusForArt449_3_c &&
      f.isWholesaleOrRetailTrader == .unknown then
    [.inputFact "f_is_wholesale_or_retail_trader" []]
  else []) ++
  (if res.productionSealing == .needsProducerStatusForArt449_3_d && f.isExciseProducer == .unknown then
    [.inputFact "f_is_excise_producer" []]
  else []) ++
  (if res.exciseDifference == .dueExciseDifferenceNeedsRatesAndExcessQuantity &&
      f.cigaretteExcessDifference.isNone then
    [.inputFact "f_cigarette_excess_difference_prior_excise_rate_lei_per1000_lei" [],
     .inputFact "f_cigarette_excess_difference_increased_excise_rate_lei_per1000_lei" [],
     .inputFact "f_cigarette_excess_difference_excess_cigarettes_thousands" []]
  else []) ++
  (if res.permitMeasure == .needsHeldPermitOrAttestationInfo ||
      res.permitMeasure == .eligibleNeedsControlBodyProposal then
    (if f.heldPermitOrAttestation == .unknownPermitOrAttestation then
      [.inputFact "f_held_permit_or_attestation" []] else []) ++
    (if f.hasControlBodyProposal == .unknown then
      [.inputFact "f_has_control_body_proposal" []] else [])
  else [])

/-- Evaluates Art. 449(1)-(5) excise contraventions, fine ranges, all Art. 449(3) ancillary sanctions
    (including exact Art. 449(3)(a^2) cigarette excise-difference arithmetic and Art. 435(3)-(4) vs
    (13)-(14) confiscation separation), and Art. 449(4)-(5) competent-authority permit measures. A breach of
    Art. 435(11) before 18 January 2027 is outside Art. 449: letter (u) did not exist. -/
def evalArt449ExciseContraventionSanction (f : Art449SanctionFacts) : Verdict Art449SanctionResult :=
  let vRes : Verdict Art449SanctionResult :=
    match f.criminalBoundary with
    | .unknownCriminalStatus =>
        .value {
          contraventionStatus := .undeterminedNeedsCriminalStatus
          fineBand := .undeterminedNeedsEvidence
          confiscation := .undeterminedNeedsEvidence
          transportConfiscation := .undeterminedNeedsEvidence
          tradingSuspension := .undeterminedNeedsEvidence
          productionSealing := .undeterminedNeedsEvidence
          exciseDifference := .undeterminedNeedsEvidence
          permitMeasure := .undeterminedNeedsEvidence
          missingFacts := []
        }
    | .constitutesCriminalOffenceOrExceedsArt452Limit =>
        .value {
          contraventionStatus := .excludedCriminalOffenceNotContravention
          fineBand := .notApplicableCriminalOffence
          confiscation := .notApplicableCriminalOffence
          transportConfiscation := .notApplicableCriminalOffence
          tradingSuspension := .notApplicableCriminalOffence
          productionSealing := .notApplicableCriminalOffence
          exciseDifference := .notApplicableCriminalOffence
          permitMeasure := .notApplicableCriminalOffence
          missingFacts := []
        }
    | .exactlyAtArt452QuantityLimit =>
        if f.offence == .major_k || f.offence == .major_tComma then .blocked (.outOfScope 44903)
        else .blocked (.conflict 44904 44904)
    | .notCriminalBelowArt452Limits =>
        if f.offence == .major_u && f.offenceDay.isNone then .blocked (.missing [.inputFact "f_offence_date" []])
        else if f.offence == .major_u && f.offenceDay.any (· < Art435.cigarettePromotionBanFirstDay) then
          .blocked (.outOfScope 44905)
        else
        let measure : Art449PermitMeasureKind :=
          if Art449PermitMeasureKind.suspensionArt449_4.listsOffence f.offence then .suspensionArt449_4
          else .revocationArt449_5
        let permitOutcome : Art449PermitMeasureStatus :=
          match permitMeasureGate measure f.offence f.heldPermitOrAttestation f.hasControlBodyProposal, measure with
          | .offenceNotListed, _ | .permitNotCovered, _ => .noPermitMeasureForOffenceOrInstrument
          | .permitUnknown, _ => .needsHeldPermitOrAttestationInfo
          | .proposalMissing, _ => .noPermitMeasureWithoutControlBodyProposal
          | .proposalUnknown, _ => .eligibleNeedsControlBodyProposal
          | .authorityMayOrder, .suspensionArt449_4 => .competentAuthorityMaySuspendAuthorizationArt449_4
          | .authorityMayOrder, .revocationArt449_5 => .competentAuthorityMayRevokePermitOrAttestationArt449_5
        if f.offence.isMinor then
          .value {
            contraventionStatus := .minorContraventionArt449_1
            fineBand := .lei2000To5000Art449_1
            confiscation := .noProductOrProceedsConfiscation
            transportConfiscation := .noTransportConfiscation
            tradingSuspension := .noTradingSuspension
            productionSealing := .noProductionSealing
            exciseDifference := .noExciseDifferenceSanction
            permitMeasure := permitOutcome
            missingFacts := []
          }
        else
          let goodsOrProceedsOffence :=
            [Art449Offence.major_b, .major_f, .major_g1, .major_h, .major_i, .major_j, .major_k,
             .major_l, .major_m, .major_n, .major_o435_3_4, .major_sComma, .major_t, .major_tComma].contains f.offence
          let confOutcome : Art449ConfiscationStatus :=
            if goodsOrProceedsOffence then
              match f.goodsAlreadySold with
              | .yes => .confiscateSaleProceeds
              | .no => .confiscateProducts
              | .unknown => .confiscateProductsOrProceedsIfSold
            else if f.offence == .major_p1 then
              .confiscateSaleProceeds
            else if f.offence == .major_u then
              -- Art. 449(3)(a^3) names the products or, for products given away, the price of the market. It has no
              -- rule on the proceeds of products already sold.
              match f.goodsGivenAwayFree with
              | some true => .payMarketPriceOfGoodsGivenAwayArt449_3_a3
              | some false => .confiscateProducts
              | none => .confiscateProductsOrPayMarketPriceIfGivenAwayArt449_3_a3
            else
              .noProductOrProceedsConfiscation
          let transportOutcome : Art449TransportConfiscationStatus :=
            if f.offence == .major_i || f.offence == .major_k then
              .confiscateTankersContainersVehiclesArt449_3_b
            else
              .noTransportConfiscation
          let tradingOutcome : Art449TradingSuspensionStatus :=
            if f.offence == .major_sComma then
              .suspendTrading1To3MonthsArt449_3_c_or_e
            else if f.offence == .major_k || f.offence == .major_o435_3_4 || f.offence == .major_o435_13_14 then
              match f.isWholesaleOrRetailTrader with
              | .yes => .suspendTrading1To3MonthsArt449_3_c_or_e
              | .no => .noTradingSuspension
              | .unknown => .needsTraderStatusForArt449_3_c
            else
              .noTradingSuspension
          let sealOutcome : Art449ProductionSealStatus :=
            if f.offence == .major_g || f.offence == .major_m || f.offence == .major_r then
              match f.isExciseProducer with
              | .yes => .stopProductionBySealingInstallationArt449_3_d
              | .no => .noProductionSealing
              | .unknown => .needsProducerStatusForArt449_3_d
            else
              .noProductionSealing
          let diffVerdict : Verdict Art449ExciseDifferenceStatus :=
            if f.offence == .major_a1 then
              match f.cigaretteExcessDifference with
              | none => .value .dueExciseDifferenceNeedsRatesAndExcessQuantity
              | some d =>
                  -- Letter (a^1) presupposes a rate increase and a release above the Art. 340(13) cap.
                  if d.priorExciseRateLeiPer1000 < 0 ||
                     d.increasedExciseRateLeiPer1000 ≤ d.priorExciseRateLeiPer1000 ||
                     d.excessCigarettesThousands ≤ 0 then
                    .blocked (.conflict 44901 44901)
                  else
                    .value (.dueExciseDifferenceLeiArt449_3_a2
                      ((d.increasedExciseRateLeiPer1000 - d.priorExciseRateLeiPer1000) * d.excessCigarettesThousands))
            else
              .value .noExciseDifferenceSanction
          Core.Verdict.bind diffVerdict fun diffOutcome =>
            .value {
              contraventionStatus := .majorContraventionArt449_2
              fineBand := .lei20000To100000Art449_3
              confiscation := confOutcome
              transportConfiscation := transportOutcome
              tradingSuspension := tradingOutcome
              productionSealing := sealOutcome
              exciseDifference := diffOutcome
              permitMeasure := permitOutcome
              missingFacts := []
            }
  Core.Verdict.bind vRes fun res => .value { res with missingFacts := art449MissingFacts f res }

/-! ## 6. Article 450 — Enforcement Competence, Personnel Categories & Sanction Addressees -/

/-- Enforcement personnel / body acting under Art. 450(1) and (1^1). -/
inductive Art450EnforcementActor where
  | avrOrSubordinateBody
  | anafOrSubordinateBody
  | competentLicensingAuthority
  | romanianPoliceOfficerOrAgent
  | borderPoliceOfficerOrAgent
  | gendarmerieOfficerOrNco
  | localPoliceOfficer
  | otherNonListedPersonnelOrBody
deriving DecidableEq, Repr

/-- Type of enforcement measure taken under Art. 450(1) and (1^1). -/
inductive Art450EnforcementMeasure where
  | ascertainOffence
  | applyFineAndAncillarySanction
  | suspendAuthorizationArt449_4
  | revokeAuthorizationOrAttestationArt449_5
deriving DecidableEq, Repr

/-- Offender legal form for Art. 450(2) sanction addressee assignment. -/
inductive Art450OffenderEntityKind where
  | naturalPerson
  | legalPerson
  | associationWithoutLegalPersonality
  | otherEntityWithoutLegalPersonality
  | unknownEntityKind
deriving DecidableEq, Repr

structure Art450EnforcementFacts where
  offence : Art449Offence
  actor : Art450EnforcementActor
  measure : Art450EnforcementMeasure
  withinStatutoryCompetence : Art439TriStatus
  heldPermitOrAttestation : Art449PermitOrAttestation
  hasControlBodyProposal : Art439TriStatus
  offenderEntityKind : Art450OffenderEntityKind
deriving DecidableEq, Repr

inductive Art450CompetenceStatus where
  | competentUnderArt450_1_GeneralControl
  | competentUnderArt450_1_LicensingAuthorityOnProposal
  | competentUnderArt449_5_CertifiedAttestationNotNamedInArt450_1
  | competentUnderArt450_1_1_ListedPersonnelForArt449_2_k
  | notCompetentPermitMeasureNotProvidedForOffence
  | notCompetentHeldPermitNotCoveredByMeasure
  | notCompetentPermitMeasureReservedToLicensingAuthorityOnProposal
  | notCompetentMissingControlBodyProposal
  | notCompetentOutsideAuthorityCompetence
  | notCompetentArt450_1_1LimitedToArt449_2_k
  | notCompetentNonListedPersonnelOrBody
  | needsCompetenceAllocationVerification
  | needsHeldPermitOrAttestationInfo
  | needsControlBodyProposalVerification
deriving DecidableEq, Repr

inductive Art450AddresseeStatus where
  | applySanctionToNaturalPersonArt450_2
  | applySanctionToLegalPersonArt450_2
  | applySanctionToEntityRepresentativeArt450_2
  | undeterminedNeedsOffenderEntityKind
deriving DecidableEq, Repr

structure Art450EnforcementResult where
  competenceOutcome : Art450CompetenceStatus
  sanctionAddressee : Art450AddresseeStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Art. 450(1) reserves suspension and revocation to the competent authority acting on a control-body
    proposal. Its list omits the certified consignee and consignor attestations, for which the same
    competence follows from Art. 449(5) alone. -/
private def permitMeasureCompetence (f : Art450EnforcementFacts) (measure : Art449PermitMeasureKind) :
    Art450CompetenceStatus :=
  match permitMeasureGate measure f.offence f.heldPermitOrAttestation f.hasControlBodyProposal, f.actor with
  | .offenceNotListed, _ => .notCompetentPermitMeasureNotProvidedForOffence
  | .permitNotCovered, .competentLicensingAuthority => .notCompetentHeldPermitNotCoveredByMeasure
  | .permitUnknown, .competentLicensingAuthority => .needsHeldPermitOrAttestationInfo
  | .proposalMissing, .competentLicensingAuthority => .notCompetentMissingControlBodyProposal
  | .proposalUnknown, .competentLicensingAuthority => .needsControlBodyProposalVerification
  | .authorityMayOrder, .competentLicensingAuthority =>
      if f.heldPermitOrAttestation == .certifiedConsigneeAttestation ||
          f.heldPermitOrAttestation == .certifiedConsignorAttestation then
        .competentUnderArt449_5_CertifiedAttestationNotNamedInArt450_1
      else .competentUnderArt450_1_LicensingAuthorityOnProposal
  | _, _ => .notCompetentPermitMeasureReservedToLicensingAuthorityOnProposal

/-- Evaluates Art. 450(1) general AVR/ANAF competence and the licensing-authority-upon-proposal carve-out
    for authorization/attestation suspension or revocation, Art. 450(1^1) listed police/border-police/
    gendarmerie/local-police ascertaining and sanctioning competence strictly for Art. 449(2)(k), and
    Art. 450(2) sanction addressee assignment (natural person, legal person, or entity representative). -/
def evalArt450CompetenceAndAddressee (f : Art450EnforcementFacts) : Verdict Art450EnforcementResult :=
  let comp : Art450CompetenceStatus :=
    match f.measure with
    | .suspendAuthorizationArt449_4 => permitMeasureCompetence f .suspensionArt449_4
    | .revokeAuthorizationOrAttestationArt449_5 => permitMeasureCompetence f .revocationArt449_5
    | .ascertainOffence | .applyFineAndAncillarySanction =>
        match f.actor with
        | .avrOrSubordinateBody | .anafOrSubordinateBody =>
            match f.withinStatutoryCompetence with
            | .yes => .competentUnderArt450_1_GeneralControl
            | .no => .notCompetentOutsideAuthorityCompetence
            | .unknown => .needsCompetenceAllocationVerification
        | .romanianPoliceOfficerOrAgent
        | .borderPoliceOfficerOrAgent
        | .gendarmerieOfficerOrNco
        | .localPoliceOfficer =>
            if f.offence == .major_k then .competentUnderArt450_1_1_ListedPersonnelForArt449_2_k
            else .notCompetentArt450_1_1LimitedToArt449_2_k
        | .competentLicensingAuthority | .otherNonListedPersonnelOrBody =>
            .notCompetentNonListedPersonnelOrBody
  let addr : Art450AddresseeStatus :=
    match f.offenderEntityKind with
    | .naturalPerson => .applySanctionToNaturalPersonArt450_2
    | .legalPerson => .applySanctionToLegalPersonArt450_2
    | .associationWithoutLegalPersonality | .otherEntityWithoutLegalPersonality =>
        .applySanctionToEntityRepresentativeArt450_2
    | .unknownEntityKind => .undeterminedNeedsOffenderEntityKind
  let mf : List FactKey :=
    (if comp == .needsCompetenceAllocationVerification && f.withinStatutoryCompetence == .unknown then
      [.inputFact "f_within_statutory_competence" []]
    else []) ++
    (if comp == .needsHeldPermitOrAttestationInfo ||
        comp == .needsControlBodyProposalVerification then
      (if f.heldPermitOrAttestation == .unknownPermitOrAttestation then
        [.inputFact "f_held_permit_or_attestation" []] else []) ++
      (if f.hasControlBodyProposal == .unknown then
        [.inputFact "f_has_control_body_proposal" []] else [])
    else []) ++
    (if addr == .undeterminedNeedsOffenderEntityKind && f.offenderEntityKind == .unknownEntityKind then
      [.inputFact "f_offender_entity_kind" []]
    else [])
  .value {
    competenceOutcome := comp
    sanctionAddressee := addr
    missingFacts := mf
  }

/-! ## 7. Universal Lean Invariants & Concrete Regression Examples -/

/-- Unverified or disputed CN tariff codes always yield `undeterminedNeedsEvidence` under Art. 439. -/
theorem art439_unverified_tariff_always_undetermined
    (p : Art439ProductCandidate) (ing : Art439AddedSugarIngredient)
    (form : Art439BeverageDeliveryForm) (s : Option Rat) :
    ∃ mf, evalArt439ProductScopeAndSugar
      { productCandidate := p
        tariffVerification := .unverifiedOrDisputedTariffCode
        addedSugarIngredient := ing
        beverageDeliveryForm := form
        totalSugarGramsPer100Ml := s } =
      .value {
        scopeStatus := .undeterminedNeedsEvidence
        addedSugarStatus := .undeterminedNeedsEvidence
        tobaccoSpecialRegimeScope := .undeterminedNeedsEvidence
        missingFacts := mf
      } := ⟨_, rfl⟩

/-- Ready-to-drink NC 2202 beverages with statutory added sugar in `[5, 8]` g/100 ml fall under Art. 439(2)(d). -/
theorem art439_beverage_brackets_exact (s : Rat) (h0 : ¬ s < 0) (h5 : ¬ s < 5) (h8 : s ≤ 8) :
    evalArt439ProductScopeAndSugar
      { productCandidate := .nonAlcoholicBeverageCn2202
        tariffVerification := .verifiedCn2023OrCorrespondence
        addedSugarIngredient := .caneBrownSugarOrCrystallineSucrose
        beverageDeliveryForm := .readyToDrinkPackagedOrMeasurable
        totalSugarGramsPer100Ml := some s } =
      .value {
        scopeStatus := .subjectArt439_2_d_Beverage5To8g
        addedSugarStatus := .statutoryAddedSugarArt439_4
        tobaccoSpecialRegimeScope := .standardChapterIIOnly
        missingFacts := []
      } := by
  simp [evalArt439ProductScopeAndSugar, art439BeverageScope, art439Scope, art439ScopeMissingFacts, isStatutoryAddedSugarArt439_4, h0, h5, h8]

/-- Strictly above `8` g/100 ml the same beverages fall under Art. 439(2)(e). -/
theorem art439_beverage_over_8g_exact (s : Rat) (h0 : ¬ s < 0) (h5 : ¬ s < 5) (h8 : ¬ s ≤ 8) :
    evalArt439ProductScopeAndSugar
      { productCandidate := .nonAlcoholicBeverageCn2202
        tariffVerification := .verifiedCn2023OrCorrespondence
        addedSugarIngredient := .caneBrownSugarOrCrystallineSucrose
        beverageDeliveryForm := .readyToDrinkPackagedOrMeasurable
        totalSugarGramsPer100Ml := some s } =
      .value {
        scopeStatus := .subjectArt439_2_e_BeverageOver8g
        addedSugarStatus := .statutoryAddedSugarArt439_4
        tobaccoSpecialRegimeScope := .standardChapterIIOnly
        missingFacts := []
      } := by
  simp [evalArt439ProductScopeAndSugar, art439BeverageScope, art439Scope, art439ScopeMissingFacts, isStatutoryAddedSugarArt439_4, h0, h5, h8]

/-- A beverage described with a non-beverage form is contradictory input for every ingredient and sugar level. -/
theorem art439_beverage_with_nonbeverage_form_blocked (ing : Art439AddedSugarIngredient) (s : Option Rat) :
    evalArt439ProductScopeAndSugar
      { productCandidate := .nonAlcoholicBeverageCn2202
        tariffVerification := .verifiedCn2023OrCorrespondence
        addedSugarIngredient := ing
        beverageDeliveryForm := .notApplicableNonBeverage
        totalSugarGramsPer100Ml := s } = .blocked (.conflict 43901 43901) := by
  cases ing <;> rfl

/-- Negative sugar is refused for every beverage form, including the excluded and restaurant forms. -/
theorem art439_negative_sugar_always_blocked (ing : Art439AddedSugarIngredient) (form : Art439BeverageDeliveryForm)
    (s : Rat) (hs : s < 0) (hi : ing ≠ .notApplicableNonBeverage) (hf : form ≠ .notApplicableNonBeverage) :
    evalArt439ProductScopeAndSugar
      { productCandidate := .nonAlcoholicBeverageCn2202
        tariffVerification := .verifiedCn2023OrCorrespondence
        addedSugarIngredient := ing
        beverageDeliveryForm := form
        totalSugarGramsPer100Ml := some s } = .blocked (.conflict 43902 43902) := by
  simp [evalArt439ProductScopeAndSugar, art439BeverageScope, hs, hi, hf]

/-- Restaurant/catering service of beverages is never production or sale under HG 1/2016 Title VIII
    pct. 165(3), regardless of ingredient and total sugar content. -/
theorem art439_restaurant_catering_excluded (ing : Art439AddedSugarIngredient)
    (hi : ing ≠ .notApplicableNonBeverage) (s : Rat) (hs : ¬ s < 0) :
    Core.Verdict.map (·.scopeStatus) (evalArt439ProductScopeAndSugar
      { productCandidate := .nonAlcoholicBeverageCn2202
        tariffVerification := .verifiedCn2023OrCorrespondence
        addedSugarIngredient := ing
        beverageDeliveryForm := .restaurantOrCateringService
        totalSugarGramsPer100Ml := some s }) =
      .value .restaurantOrCateringServiceNotProductionOrSaleHgPct165_3 := by
  simp [evalArt439ProductScopeAndSugar, art439BeverageScope, art439Scope, Core.Verdict.map, hs, hi]

/-- Art. 445(d) separate excise invoice disclosure is NEVER required for intra-EU acquirers or importers
    (only for operators that both produce and sell Art. 439 products in Romania). -/
theorem art445_d_not_required_for_intra_eu_acquirer (d : Core.Date) (h : ¬ d.year < 2025) (inv : Art439TriStatus) :
    Core.Verdict.map (·.invoiceDisclosureArt445_d) (evalArt445And447ObligationsAndDeadlines
      { operationRole := .icaInRomaniaArt441_a
        chargeabilityDate := d
        hasArt319InvoicingObligation := inv }) =
      .value .notRequiredNotProducerSellingInRomania := by
  simp [evalArt445And447ObligationsAndDeadlines, Core.Verdict.map, h]

private def mixedTobaccoWarehouse (changeDay noticeDay : Day) : Art448_1WarehouseFacts :=
  { productKind := .heatedTobaccoArt439_2_a
    facilityActivity := .productionOrTransformationInRomania
    hasAncillaryProductionActivities := .no
    holdsManufacturedTobaccoWarehouseAuth := .yes
    intendsToDiscontinueManufacturedTobacco := .yes
    plannedDiscontinuationDay := some changeDay
    customsNoticeDay := some noticeDay }

private theorem fiveFreeDays_arith (change notice : Int) :
    (change ≤ notice → ¬ 5 ≤ change - notice - 1) ∧ (notice ≤ change - 6 ↔ 5 ≤ change - notice - 1) := by
  omega

/-- Art. 448^1(5): a notice is certified timely exactly when 5 whole days lie strictly between the
    notice and the change. -/
theorem art448_1_5_timely_iff_five_free_days (changeDay noticeDay : Day) :
    Core.Verdict.map (·.discontinuationNoticeArt448_1_5)
        (evalArt448s1WarehouseException (mixedTobaccoWarehouse changeDay noticeDay)) =
      .value (.timelyCustomsNoticeMin5DaysPrior (changeDay - 6)) ↔ 5 ≤ changeDay - noticeDay - 1 := by
  simp only [evalArt448s1WarehouseException, mixedTobaccoWarehouse, latestArt448_1_5NoticeDay, Core.Verdict.map]
  have arith := fiveFreeDays_arith changeDay noticeDay
  by_cases h₁ : changeDay ≤ noticeDay
  · simp only [h₁, ite_true]
    exact ⟨fun h => by simp at h, fun h => absurd h (arith.1 h₁)⟩
  · by_cases h₂ : noticeDay ≤ changeDay - 6
    · simp only [h₁, h₂, ite_true, ite_false, true_iff]
      exact arith.2.mp h₂
    · simp only [h₁, h₂, ite_false]
      exact ⟨fun h => by simp at h, fun h => absurd (arith.2.mpr h) h₂⟩

/-- Art. 448^1(5): a notice on or after the change is reported as not prior, never as merely late. -/
theorem art448_1_5_notice_after_change (changeDay noticeDay : Day) (h : changeDay ≤ noticeDay) :
    Core.Verdict.map (·.discontinuationNoticeArt448_1_5)
        (evalArt448s1WarehouseException (mixedTobaccoWarehouse changeDay noticeDay)) =
      .value (.noticeNotPriorToDiscontinuation (changeDay - 6)) := by
  simp [evalArt448s1WarehouseException, mixedTobaccoWarehouse, latestArt448_1_5NoticeDay, Core.Verdict.map, h]

/-- Art. 448^3(5)(a): heated tobacco measured solely by sticks is within personal-use limits iff `sticks ≤ 800`. -/
theorem art448_3_heated_sticks_only_within_limit (s : Nat) (hs : s ≤ 800) :
    evalArt448s3PrivateIndividualTobacco
      { productQuantity := .heatedTobaccoBySticks s
        originTerritory := .otherEuMemberState
        acquiredByIndividualPersonallyTransported := .yes
        transportIsRepetitive := .no
        transportIsSystematic := .no
        commercialAppraisal := .consistentWithPersonalUse
        destinedForConsumptionInRomania := .yes } =
      .value {
        quantityStatus := .withinPersonalUseLimitsArt448_3_5
        taxabilityOutcome := .chargeableOnlyInAcquisitionMsArt448_3_1
        missingFacts := []
      } := by
  simp [evalArt448s3PrivateIndividualTobacco, art448_3Chargeability, Core.Verdict.bind, hs]

/-- Art. 448^3(6): excess quantities NOT destined for consumption in Romania do not trigger Romanian
    commercial chargeability under alin. (6). -/
theorem art448_3_6_excess_not_destined_ro (s : Nat) (hs : ¬ s ≤ 800) :
    evalArt448s3PrivateIndividualTobacco
      { productQuantity := .heatedTobaccoBySticks s
        originTerritory := .otherEuMemberState
        acquiredByIndividualPersonallyTransported := .yes
        transportIsRepetitive := .no
        transportIsSystematic := .no
        commercialAppraisal := .consistentWithPersonalUse
        destinedForConsumptionInRomania := .no } =
      .value {
        quantityStatus := .exceedsPersonalUseLimitsArt448_3_5
        taxabilityOutcome := .exceedsLimitsNotDestinedForRoConsumptionCheckTransit
        missingFacts := []
      } := by
  simp [evalArt448s3PrivateIndividualTobacco, art448_3Chargeability, Core.Verdict.bind, hs]

/-- Art. 448^3: a quantity within the alin. (5) limits is never described as exceeding them. -/
theorem art448_3_within_limits_never_reported_as_excess (f : Art448_3TravelerFacts) :
    art448_3Chargeability f .withinPersonalUseLimitsArt448_3_5 ≠
      .exceedsLimitsNotDestinedForRoConsumptionCheckTransit := by
  unfold art448_3Chargeability
  cases f.destinedForConsumptionInRomania <;> simp only [] <;> repeat' split
  all_goals simp_all

/-- Art. 448^3: above the limits and destined for Romania, excise is due for every answer on
    occasionality, personal carriage and commercial purpose. -/
theorem art448_3_excess_for_romania_always_due (f : Art448_3TravelerFacts)
    (h : f.destinedForConsumptionInRomania = .yes) :
    art448_3Chargeability f .exceedsPersonalUseLimitsArt448_3_5 ∈
      [.commercialAcquisitionExciseDueInRomaniaArt448_3_6,
       .commercialNotPersonalOrNonOccasionalExciseDueInRomania,
       .exciseDueInRomaniaExcessWhetherOrNotOccasional] := by
  unfold art448_3Chargeability
  rw [h]
  simp only []
  repeat' split
  all_goals simp

/-- Art. 449: criminal offences never receive contravention fine bands or ancillary sanctions. -/
theorem art449_criminal_always_excluded (f : Art449SanctionFacts)
    (hCrim : f.criminalBoundary = .constitutesCriminalOffenceOrExceedsArt452Limit) :
    evalArt449ExciseContraventionSanction f =
      .value {
        contraventionStatus := .excludedCriminalOffenceNotContravention
        fineBand := .notApplicableCriminalOffence
        confiscation := .notApplicableCriminalOffence
        transportConfiscation := .notApplicableCriminalOffence
        tradingSuspension := .notApplicableCriminalOffence
        productionSealing := .notApplicableCriminalOffence
        exciseDifference := .notApplicableCriminalOffence
        permitMeasure := .notApplicableCriminalOffence
        missingFacts := []
      } := by
  cases f
  simp [evalArt449ExciseContraventionSanction, art449MissingFacts] at hCrim ⊢
  subst hCrim
  rfl

/-- Art. 449(3)(a): Art. 449(2)(o) triggers product/proceeds confiscation ONLY for Art. 435(3)-(4),
    NEVER for Art. 435(13)-(14). -/
theorem art449_o435_13_14_no_product_confiscation (sold tr pr prop : Art439TriStatus)
    (perm : Art449PermitOrAttestation) :
    Core.Verdict.map (·.confiscation) (evalArt449ExciseContraventionSanction
      { offence := .major_o435_13_14
        criminalBoundary := .notCriminalBelowArt452Limits
        goodsAlreadySold := sold
        isWholesaleOrRetailTrader := tr
        isExciseProducer := pr
        cigaretteExcessDifference := none
        heldPermitOrAttestation := perm
        hasControlBodyProposal := prop }) =
      .value .noProductOrProceedsConfiscation := by
  cases sold <;> cases tr <;> cases pr <;> cases perm <;> cases prop <;> rfl

private def belowCriminalLimits (off : Art449Offence) (perm : Art449PermitOrAttestation) (prop : Art439TriStatus) :
    Art449SanctionFacts :=
  { offence := off
    criminalBoundary := .notCriminalBelowArt452Limits
    goodsAlreadySold := .no
    isWholesaleOrRetailTrader := .no
    isExciseProducer := .no
    cigaretteExcessDifference := none
    heldPermitOrAttestation := perm
    hasControlBodyProposal := prop }

/-- Art. 449(2)(u), (3)(a^3): the contravention exists for deeds from 18 January 2027. Products given away are paid
    at the market price, other products are confiscated, and the fact is asked for when it is not stated. An
    offence that existed before needs neither fact. -/
theorem art449_2_u_and_3_a3_start_with_the_promotion_bans :
    let sanction (day : Option Day) (givenAway : Option Bool) := evalArt449ExciseContraventionSanction
      { belowCriminalLimits .major_u .noListedPermitOrAttestation .no with
        offenceDay := day, goodsGivenAwayFree := givenAway }
    let expected (confiscation : Art449ConfiscationStatus) (missing : List FactKey) :
        Verdict Art449SanctionResult := .value {
      contraventionStatus := .majorContraventionArt449_2
      fineBand := .lei20000To100000Art449_3
      confiscation := confiscation
      transportConfiscation := .noTransportConfiscation
      tradingSuspension := .noTradingSuspension
      productionSealing := .noProductionSealing
      exciseDifference := .noExciseDifferenceSanction
      permitMeasure := .noPermitMeasureForOffenceOrInstrument
      missingFacts := missing }
    sanction none (some true) = .blocked (.missing [.inputFact "f_offence_date" []]) ∧
    sanction (some (ymd 2027 1 17)) (some true) = .blocked (.outOfScope 44905) ∧
    sanction (some (ymd 2027 1 18)) (some true) = expected .payMarketPriceOfGoodsGivenAwayArt449_3_a3 [] ∧
    sanction (some (ymd 2027 1 18)) (some false) = expected .confiscateProducts [] ∧
    sanction (some (ymd 2027 1 18)) none =
      expected .confiscateProductsOrPayMarketPriceIfGivenAwayArt449_3_a3 [.inputFact "f_goods_given_away_free" []] ∧
    (evalArt449ExciseContraventionSanction
      (belowCriminalLimits .major_b .noListedPermitOrAttestation .no)).map (·.missingFacts) = .value [] := by
  decide +kernel

private def licensingAuthorityActs (off : Art449Offence) (measure : Art450EnforcementMeasure)
    (perm : Art449PermitOrAttestation) (prop : Art439TriStatus) : Art450EnforcementFacts :=
  { offence := off
    actor := .competentLicensingAuthority
    measure := measure
    withinStatutoryCompetence := .yes
    heldPermitOrAttestation := perm
    hasControlBodyProposal := prop
    offenderEntityKind := .legalPerson }

/-- Arts. 449(4) and 450(1) agree: the licensing authority is competent to suspend exactly where the
    sanction rule allows suspension. -/
theorem art450_suspension_competence_iff_art449_4 (off : Art449Offence) (perm : Art449PermitOrAttestation)
    (prop : Art439TriStatus) :
    Core.Verdict.map (·.competenceOutcome) (evalArt450CompetenceAndAddressee
        (licensingAuthorityActs off .suspendAuthorizationArt449_4 perm prop)) =
      .value .competentUnderArt450_1_LicensingAuthorityOnProposal ↔
    Core.Verdict.map (·.permitMeasure) (evalArt449ExciseContraventionSanction (belowCriminalLimits off perm prop)) =
      .value .competentAuthorityMaySuspendAuthorizationArt449_4 := by
  cases off <;> cases perm <;> cases prop <;> decide

/-- Revocation reaches the certified consignee and consignor attestations only through Art. 449(5),
    because Art. 450(1) does not name them. -/
theorem art450_certified_attestation_basis (perm : Art449PermitOrAttestation)
    (h : perm = .certifiedConsigneeAttestation ∨ perm = .certifiedConsignorAttestation) :
    Core.Verdict.map (·.competenceOutcome) (evalArt450CompetenceAndAddressee
        (licensingAuthorityActs .major_p1 .revokeAuthorizationOrAttestationArt449_5 perm .yes)) =
      .value .competentUnderArt449_5_CertifiedAttestationNotNamedInArt450_1 := by
  rcases h with rfl | rfl <;> rfl

/-- Art. 450(1^1): listed police/border-police/gendarmerie/local-police personnel are NEVER competent
    for any Art. 449 offence other than Art. 449(2)(k). -/
theorem art450_1_1_police_limited_to_449_2_k (off : Art449Offence) (hNe : off ≠ .major_k)
    (comp prop : Art439TriStatus) (perm : Art449PermitOrAttestation) (ent : Art450OffenderEntityKind) :
    Core.Verdict.map (·.competenceOutcome) (evalArt450CompetenceAndAddressee
      { offence := off
        actor := .romanianPoliceOfficerOrAgent
        measure := .applyFineAndAncillarySanction
        withinStatutoryCompetence := comp
        heldPermitOrAttestation := perm
        hasControlBodyProposal := prop
        offenderEntityKind := ent }) =
      .value .notCompetentArt450_1_1LimitedToArt449_2_k := by
  have hBeq : (off == .major_k) = false := beq_false_of_ne hNe
  simp [evalArt450CompetenceAndAddressee, Core.Verdict.map, hBeq]

/-- Art. 450(2): associations and other entities without legal personality are always sanctioned
    through their representative. -/
theorem art450_2_non_legal_entity_representative (off : Art449Offence)
    (actor : Art450EnforcementActor) (m : Art450EnforcementMeasure) (comp prop : Art439TriStatus)
    (perm : Art449PermitOrAttestation) :
    Core.Verdict.map (·.sanctionAddressee) (evalArt450CompetenceAndAddressee
      { offence := off
        actor := actor
        measure := m
        withinStatutoryCompetence := comp
        heldPermitOrAttestation := perm
        hasControlBodyProposal := prop
        offenderEntityKind := .associationWithoutLegalPersonality }) =
      .value .applySanctionToEntityRepresentativeArt450_2 := rfl

/-- Concrete kernel regression checks covering all six evaluators and key statutory boundaries. -/
theorem art439_450_kernel_checks :
    -- 1. Art. 439(2)(d)/(e) & (4): beverage with honey sugar at 6 g/100 ml -> (d); at 9 g -> (e); intrinsic -> excluded
    (evalArt439ProductScopeAndSugar
      { productCandidate := .nonAlcoholicBeverageCn2202
        tariffVerification := .verifiedCn2023OrCorrespondence
        addedSugarIngredient := .honeySugars
        beverageDeliveryForm := .readyToDrinkPackagedOrMeasurable
        totalSugarGramsPer100Ml := some 6 } =
      .value {
        scopeStatus := .subjectArt439_2_d_Beverage5To8g
        addedSugarStatus := .statutoryAddedSugarArt439_4
        tobaccoSpecialRegimeScope := .standardChapterIIOnly
        missingFacts := []
      }) ∧
    -- 2. Art. 445 & 447(1): Nov 2025 producer sale pulls Dec 25 back to Friday 2025-12-19 (CPF Art. 155(2)),
    --    annual return due 2026-04-30, and Art. 445(d) separate invoice line required under Art. 319
    (evalArt445And447ObligationsAndDeadlines
      { operationRole := .domesticProducerSellingInRomaniaArt441_c
        chargeabilityDate := ⟨2025, 11, 10⟩
        hasArt319InvoicingObligation := .yes } =
      .value {
        complianceStatus := .chapterIITaxpayerObligationsApplyArt445
        paymentDeadline := .dueOnWorkingDayArt447_1 (ymd 2025 12 19)
        annualReturnDeadline := .dueOnWorkingDayFollowingApril30 (ymd 2026 4 30)
        invoiceDisclosureArt445_d := .requiredSeparateExciseLineArt445_d
        missingFacts := []
      }) ∧
    -- 2b. Art. 445 & 447 explicit unknown enums report exact missing input paths while preserving settled deadlines
    (Core.Verdict.map (·.missingFacts) (evalArt445And447ObligationsAndDeadlines
      { operationRole := .unknownOperation
        chargeabilityDate := ⟨2026, 6, 15⟩
        hasArt319InvoicingObligation := .unknown }) =
      .value [.inputFact "f_operation_role" []]) ∧
    (Core.Verdict.map (fun r => (r.paymentDeadline, r.missingFacts)) (evalArt445And447ObligationsAndDeadlines
      { operationRole := .domesticProducerSellingInRomaniaArt441_c
        chargeabilityDate := ⟨2025, 11, 10⟩
        hasArt319InvoicingObligation := .unknown }) =
      .value (.dueOnWorkingDayArt447_1 (ymd 2025 12 19), [.inputFact "f_has_art319_invoicing_obligation" []])) ∧
    (Core.Verdict.map (·.missingFacts) (evalArt445And447ObligationsAndDeadlines
      { operationRole := .icaInRomaniaArt441_a
        chargeabilityDate := ⟨2026, 11, 5⟩
        hasArt319InvoicingObligation := .unknown }) =
      .value []) ∧
    -- 3. Art. 448^1(5): discontinuing manufactured tobacco on 2026-06-20 with notice on 2026-06-15 (4 free days) is late
    (evalArt448s1WarehouseException
      { productKind := .heatedTobaccoArt439_2_a
        facilityActivity := .productionOrTransformationInRomania
        hasAncillaryProductionActivities := .no
        holdsManufacturedTobaccoWarehouseAuth := .yes
        intendsToDiscontinueManufacturedTobacco := .yes
        plannedDiscontinuationDay := some (ymd 2026 6 20)
        customsNoticeDay := some (ymd 2026 6 15) } =
      .value {
        warehouseRegime := .chapterIProductionWarehouseExceptionApplies
        ancillaryActivityStatus := .noAncillaryActivitiesReported
        discontinuationNoticeArt448_1_5 := .lateCustomsNoticeBelow5DaysPrior (ymd 2026 6 14)
        missingFacts := []
      }) ∧
    -- 4. Art. 448^3(5): split heated-tobacco metrics (200 g <= 250 g, 900 sticks > 800) flag joint-order verification
    (evalArt448s3PrivateIndividualTobacco
      { productQuantity := .heatedTobaccoGramsAndSticks 200 900
        originTerritory := .otherEuMemberState
        acquiredByIndividualPersonallyTransported := .yes
        transportIsRepetitive := .no
        transportIsSystematic := .no
        commercialAppraisal := .consistentWithPersonalUse
        destinedForConsumptionInRomania := .yes } =
      .value {
        quantityStatus := .splitHeatedTobaccoMetricsNeedsJointOrderVerification
        taxabilityOutcome := .splitMetricNeedsJointOrderVerificationArt448_3_4
        missingFacts := []
      }) ∧
    -- 5. Art. 449(3)(a^2): exact cigarette excise difference ((718.97 - 672.92) * 100 = 4605 lei)
    (evalArt449ExciseContraventionSanction
      { offence := .major_a1
        criminalBoundary := .notCriminalBelowArt452Limits
        goodsAlreadySold := .no
        isWholesaleOrRetailTrader := .no
        isExciseProducer := .yes
        cigaretteExcessDifference := some {
          priorExciseRateLeiPer1000 := 67292 / 100
          increasedExciseRateLeiPer1000 := 71897 / 100
          excessCigarettesThousands := 100
        }
        heldPermitOrAttestation := .taxWarehouseAuthorization
        hasControlBodyProposal := .no } =
      .value {
        contraventionStatus := .majorContraventionArt449_2
        fineBand := .lei20000To100000Art449_3
        confiscation := .noProductOrProceedsConfiscation
        transportConfiscation := .noTransportConfiscation
        tradingSuspension := .noTradingSuspension
        productionSealing := .noProductionSealing
        exciseDifference := .dueExciseDifferenceLeiArt449_3_a2 4605
        permitMeasure := .noPermitMeasureForOffenceOrInstrument
        missingFacts := []
      }) ∧
    -- 6. Art. 450(1^1) & (2): local police ascertaining Art. 449(2)(k) for association without legal personality
    (evalArt450CompetenceAndAddressee
      { offence := .major_k
        actor := .localPoliceOfficer
        measure := .ascertainOffence
        withinStatutoryCompetence := .yes
        heldPermitOrAttestation := .noListedPermitOrAttestation
        hasControlBodyProposal := .no
        offenderEntityKind := .associationWithoutLegalPersonality } =
      .value {
        competenceOutcome := .competentUnderArt450_1_1_ListedPersonnelForArt449_2_k
        sanctionAddressee := .applySanctionToEntityRepresentativeArt450_2
        missingFacts := []
      }) := by
  decide +kernel

theorem art439_450_missing_facts_checks :
    (match evalArt439ProductScopeAndSugar
      { productCandidate := .nonAlcoholicBeverageCn2202
        tariffVerification := .verifiedCn2023OrCorrespondence
        addedSugarIngredient := .unknownIngredient
        beverageDeliveryForm := .readyToDrinkPackagedOrMeasurable
        totalSugarGramsPer100Ml := none } with
    | .value r => r.missingFacts ==
        [.inputFact "f_added_sugar_ingredient" [], .inputFact "f_total_sugar_grams_per100_ml" []]
    | _ => false) = true ∧
    (match evalArt448s1WarehouseException
      { productKind := .heatedTobaccoArt439_2_a
        facilityActivity := .productionOrTransformationInRomania
        hasAncillaryProductionActivities := .unknown
        holdsManufacturedTobaccoWarehouseAuth := .yes
        intendsToDiscontinueManufacturedTobacco := .yes
        plannedDiscontinuationDay := none
        customsNoticeDay := none } with
    | .value r => r.missingFacts ==
        [.inputFact "f_has_ancillary_production_activities" [],
         .inputFact "f_planned_discontinuation_date" []]
    | _ => false) = true ∧
    (match evalArt449ExciseContraventionSanction
      { offence := .major_a1
        criminalBoundary := .notCriminalBelowArt452Limits
        goodsAlreadySold := .no
        isWholesaleOrRetailTrader := .no
        isExciseProducer := .no
        cigaretteExcessDifference := none
        heldPermitOrAttestation := .noListedPermitOrAttestation
        hasControlBodyProposal := .no } with
    | .value r => r.missingFacts ==
        [.inputFact "f_cigarette_excess_difference_prior_excise_rate_lei_per1000_lei" [],
         .inputFact "f_cigarette_excess_difference_increased_excise_rate_lei_per1000_lei" [],
         .inputFact "f_cigarette_excess_difference_excess_cigarettes_thousands" []]
    | _ => false) = true ∧
    (match evalArt450CompetenceAndAddressee
      { offence := .major_g
        actor := .competentLicensingAuthority
        measure := .suspendAuthorizationArt449_4
        withinStatutoryCompetence := .yes
        heldPermitOrAttestation := .unknownPermitOrAttestation
        hasControlBodyProposal := .unknown
        offenderEntityKind := .unknownEntityKind } with
    | .value r => r.missingFacts ==
        [.inputFact "f_held_permit_or_attestation" [],
         .inputFact "f_has_control_body_proposal" [],
         .inputFact "f_offender_entity_kind" []]
    | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art439_450
