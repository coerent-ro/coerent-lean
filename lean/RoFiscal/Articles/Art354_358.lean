-- ABOUTME: Implements Title VIII Sections 5-7 (Arts. 354-358): manufactured tobacco, energy products, on-site consumption, natural gas, coal/coke/lignite, and electricity.
-- ABOUTME: Pins all 28 active Arts. 354-358 statutory leaves against RoFiscal.Generated.CF.T09.tree with exact rational arithmetic and kernel-verified theorems.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art354_358

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (civilFromDays holidayTableMinDay holidayTableMaxDay evalNextWorkingDayVerdict)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 28 active leaves across Title VIII Sections 5–7 (`Arts. 354–358`, Legea 227/2015, 10 Dec 2026 snapshot)
pinned and kernel-verified against `RoFiscal.Generated.CF.T09.tree`.
-/

private def art354_358Cites : List Cite := [
  { art := 35400, para :=  100, textSha := 0x718753641c9b0347ed9d45f5c62df5e6bc7cc17a23ce6f25252796b95f82619d }, -- Art. 354(1)
  { art := 35400, para :=  200, textSha := 0xcaa7ad9e2a616d9915350fca1e679d29cd51eea6cf250e63ffae490e8194661e }, -- Art. 354(2)
  { art := 35400, para :=  300, textSha := 0xe548ac988f7c02c73e9cedbc97b804b1bd25b674cb60352647de19e2efaf2e10 }, -- Art. 354(3)
  { art := 35400, para :=  400, textSha := 0x496f40c859e4dc3ab0a49814882ba8c5b50e92e6495ef324a0060810070af637 }, -- Art. 354(4)
  { art := 35400, para :=  500, textSha := 0xc8f365b12af16099113de352643a7f33ecea183d1b4ed3042cc0961da1886dc9 }, -- Art. 354(5)
  { art := 35400, para :=  600, textSha := 0x2b3d2457ec7431de1050db37ad277ca48be9bfe0cb61b6bd34bd63c42dc36d2a }, -- Art. 354(6)
  { art := 35400, para :=  700, textSha := 0x17016773a708472991dbdb5f55fef436a6042f9d624d61b83a14623bb3774989 }, -- Art. 354(7)
  { art := 35400, para :=  800, textSha := 0xd4d9fc6217a027731526026911023d9ffb71d66a0ee9c0cdd49dfc57c1313b82 }, -- Art. 354(8)
  { art := 35500, para :=  100, textSha := 0xf6986060577c75daddd4d32c15aab78abe183e3316080046676f1b00f581bd94 }, -- Art. 355(1)
  { art := 35500, para :=  200, textSha := 0x9fea19de2af057426189fac74013344e9ffd4d620f5fba7163672c94ad066e0b }, -- Art. 355(2)
  { art := 35500, para :=  300, textSha := 0x1f31a4c06080f54344b03f5d4338908b6dfe492b9a6769d0f2cc55a80b2b9b4e }, -- Art. 355(3)
  { art := 35500, para :=  400, textSha := 0x6d8c60ca583eb414cec77000e520521ae060be624ce5d3715704d209ad911cf9 }, -- Art. 355(4)
  { art := 35500, para :=  500, textSha := 0xb500bdb90e3f3eddbb5920532a6501bfbbbbf56f83aeacc073132b8db5d6183b }, -- Art. 355(5)
  { art := 35500, para :=  600, textSha := 0x5b35232d4f2070535a610d9a322d8ab85f18a68674871e714b3f8d67ff2e21d5 }, -- Art. 355(6)
  { art := 35500, para :=  700, textSha := 0x52fb4c11fc742b14be62813cab8bff85fae6dcba0a3ece75304b4b1d2ea35d55 }, -- Art. 355(7)
  { art := 35500, para :=  800, textSha := 0x1b9ee63b013bfbb2c6f98d339c0785a309238375811888f0e8f3bc1018236a88 }, -- Art. 355(8)
  { art := 35600, para :=  100, textSha := 0x62977cd84a1c0de4d0f0727330fedc2b4419816875f66e202a9f918c8240c189 }, -- Art. 356(1)
  { art := 35600, para :=  101, textSha := 0xf5db3a752f4683bdcd300a626415cde64c4ee39e1af4a6fbccad4c0088851668 }, -- Art. 356(1^1)
  { art := 35600, para :=  200, textSha := 0x26fb9b382f85bd0e6ebc902354bbc8ce1e5d411d3c1836c1d8338e451fff4bfd }, -- Art. 356(2)
  { art := 35600, para :=  300, textSha := 0xfc74a914780694dba2a1e33afcb7bcaa9f4499fd1b531c89b933a9242cb987b7 }, -- Art. 356(3)
  { art := 35600, para :=  400, textSha := 0x4d419f4a84ad11d1b93c910949f1d0f96b001b6d8c0f50a97477dd6a5bcef59c }, -- Art. 356(4)
  { art := 35700, para :=    0, textSha := 0x95455f6043e5adb7f1cfc1b8aa168967874c6550b737c08a649b2626fe521644 }, -- Art. 357
  { art := 35800, para :=  100, textSha := 0xe2c970ee1bda2f96b5b39b1bcc43665e2d189a817134781c6714e92a42088238 }, -- Art. 358(1)
  { art := 35800, para :=  200, textSha := 0x8dbef65ae0c0bb72db5b977534becca529b020b7213aa27f05c6ec9de7503e33 }, -- Art. 358(2)
  { art := 35800, para :=  300, textSha := 0x4555ea34a39c396d6508126af0ce033ed49e87d830da45b08331ff6c0fc372e5 }, -- Art. 358(3)
  { art := 35800, para :=  400, textSha := 0xf95cbb4931d45cdb49bb0e8622248344eb957c5524685155b15909f140f52ede }, -- Art. 358(4)
  { art := 35800, para :=  500, textSha := 0xca0230f40901e69181b28ccf09dfa90778758eb23385f3f1112a76e5824a7402 }, -- Art. 358(5)
  { art := 35800, para :=  600, textSha := 0x2d3d83e2b560532a5b8008b4ec9d87ba8e2b9003d21cb67ce8f183253e092553 }  -- Art. 358(6)
]

theorem art354_358_cites_count : art354_358Cites.length = 28 := by
  decide +kernel

theorem art354_358_cites_fresh :
    art354_358Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art354_358_cites_catch_mutation :
    art354_358Cites.all (fun c =>
      !RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Private Calendar & Exact Rational Helpers
-/

private def outsideCalendar (day : Day) : Bool :=
  day < holidayTableMinDay || holidayTableMaxDay < day

private def nthOfFollowingMonth (y : Int) (m : Nat) (dayOfMonth : Nat) : Day :=
  if m == 12 then ymd (y + 1) 1 dayOfMonth
  else ymd y (m + 1) dayOfMonth

/-- CPF Art. 75 and CPC Art. 181(2). These are reporting or invoicing dates,
    not payment of a tax claim under CPF Art. 155(2). -/
private def workingDeadline (day : Day) : Option Day :=
  match evalNextWorkingDayVerdict day with
  | .value due => some due
  | _ => none

private def invoiceDeadline (d : Day) : Option Day :=
  let (y, m, _) := civilFromDays d
  workingDeadline (nthOfFollowingMonth y m 25)

/-- Exact rational ceiling for a strictly positive rational `r > 0`. -/
private def ratCeilPos (r : Rat) : Nat :=
  if decide (r ≤ 0) then 0
  else
    let n : Nat := r.num.toNat
    let d : Nat := r.den
    (n + d - 1) / d

/-- Exact `Art. 354(7)` cigarette-equivalent multiplier from roll length (cm, excluding filter/mouthpiece):
    `L ≤ 8` -> `1`; `8 < L ≤ 11` -> `2`; `11 < L ≤ 14` -> `3`; in general `1 + ceil((L - 8) / 3)`. -/
private def cigaretteEquivFromCm (lengthCm : Rat) : Nat :=
  if decide (lengthCm ≤ 8) then 1
  else 1 + ratCeilPos ((lengthCm - 8) / 3)

/-!
## 3. Section 5 — Manufactured Tobacco (`Art. 354(1)–(8)` + HG 1/2016 pct. 13)
-/

inductive Art354MedicalCategory where
  | noneMedical
  | medicinalPlantInternalUseLaw491
  | medicineLaw95
  | medicalDeviceOrder372
deriving DecidableEq, Repr

inductive Art354ProductForm where
  | rollSmokableAsIs
  | rollInsertableIntoCigaretteTube
  | rollWrappableInCigarettePaper
  | cutOrBrokenSmokingForm
  | retailTobaccoWasteSmokable
  | otherNonSmokableOrIndustrial
deriving DecidableEq, Repr

inductive Art354WrapperKind where
  | naturalTobaccoOuterWrapper
  | reconstitutedTobaccoCigarColorFullCover
  | otherWrapper
deriving DecidableEq, Repr

inductive Art354OperatorRole where
  | authorizedWarehousekeeper
  | registeredConsignee
  | authorizedImporter
  | nonExcisePayer
deriving DecidableEq, Repr

inductive Art354TobaccoCategory where
  | cigarettesArt354_1_a
  | cigarsOrCigarillosArt354_1_b
  | fineCutRollingTobaccoArt354_1_c_1
  | otherSmokingTobaccoArt354_1_c_2
  | excludedNonTobaccoMedicalArt354_6
  | outsideArt354
deriving DecidableEq, Repr

inductive Art354Status where
  | classified
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art354TobaccoFacts where
  containsTobacco : Bool
  medicalCategoryHgPct13 : Option Art354MedicalCategory
  exclusiveMedicalUse : Option Bool
  productForm : Art354ProductForm
  smokableWithoutIndustrialProcessing : Option Bool
  cigarPropertiesAndExpectationsMet : Option Bool
  cigarOuterWrapperKind : Option Art354WrapperKind
  hasThreshedBlendFiller : Option Bool
  unitWeightGramsExclFilter : Option Rat
  circumferenceThirdLengthMm : Option Rat
  rollLengthCmExclFilter : Option Rat
  fineCutParticlesUnder1_5MmWeightPct : Option Rat
  coarseParticles1_5MmOrMoreWeightPct : Option Rat
  soldOrIntendedForRollingCigarettes : Option Bool
  operatorRole : Option Art354OperatorRole
  releaseMonthYear : Option Nat
  releaseMonth : Option Nat
  listFiledDay : Option Day
deriving DecidableEq, Repr

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

structure Art354TobaccoResult where
  status : Art354Status
  tobaccoCategory : Option Art354TobaccoCategory
  inArt335Para2LitB : Option Bool
  cigaretteEquivalentsPerRoll : Option Nat
  monthlyReleaseListRequired : Option Bool
  monthlyReleaseListDeadline : Option Day
  monthlyReleaseListTimely : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def cigarEligible (f : Art354TobaccoFacts) : Option Bool :=
  if !f.containsTobacco then some false
  else match f.cigarOuterWrapperKind with
  | none => none
  | some .otherWrapper => some false
  | some .naturalTobaccoOuterWrapper => f.cigarPropertiesAndExpectationsMet
  | some .reconstitutedTobaccoCigarColorFullCover =>
      if f.hasThreshedBlendFiller == some false ||
          f.unitWeightGramsExclFilter.any (fun w => w < (23 : Rat) / 10 || 10 < w) ||
          f.circumferenceThirdLengthMm.any (· < 34) ||
          f.cigarPropertiesAndExpectationsMet == some false then some false
      else if f.hasThreshedBlendFiller.isSome && f.unitWeightGramsExclFilter.isSome &&
          f.circumferenceThirdLengthMm.isSome then f.cigarPropertiesAndExpectationsMet
      else none

/-- Art. 354(6) and HG pt. 13(4) take precedence over substitute products.
    The two particle widths partition the measured weight exactly. -/
private def tobaccoCategory (f : Art354TobaccoFacts) : Option Art354TobaccoCategory := do
  if !f.containsTobacco then
    if ← f.exclusiveMedicalUse then
      if (← f.medicalCategoryHgPct13) != .noneMedical then
        return .excludedNonTobaccoMedicalArt354_6
  match f.productForm with
  | .otherNonSmokableOrIndustrial => return .outsideArt354
  | .rollInsertableIntoCigaretteTube | .rollWrappableInCigarettePaper =>
      return .cigarettesArt354_1_a
  | .rollSmokableAsIs =>
      if ← cigarEligible f then return .cigarsOrCigarillosArt354_1_b
      return .cigarettesArt354_1_a
  | .cutOrBrokenSmokingForm | .retailTobaccoWasteSmokable =>
      if !(← f.smokableWithoutIndustrialProcessing) then return .outsideArt354
      let fine ← f.fineCutParticlesUnder1_5MmWeightPct <|>
        f.coarseParticles1_5MmOrMoreWeightPct.map (100 - ·)
      if 25 < fine then return .fineCutRollingTobaccoArt354_1_c_1
      -- At most 25% fine implies at least 75% coarse, so only rolling intent remains.
      if ← f.soldOrIntendedForRollingCigarettes then return .fineCutRollingTobaccoArt354_1_c_1
      return .otherSmokingTobaccoArt354_1_c_2

/-- Art. 354(1)-(8): classification, cigarette equivalents and the HG pt. 13(1)
    online list for releases in the month before the reporting month. -/
private def art354MissingFacts (f : Art354TobaccoFacts) (inScope : Option Bool)
    (cat : Option Art354TobaccoCategory) (listReq : Option Bool) : List FactKey :=
  if !f.containsTobacco && f.exclusiveMedicalUse.isNone then
    [.inputFact "f_exclusive_medical_use" []]
  else if !f.containsTobacco && f.exclusiveMedicalUse == some true && f.medicalCategoryHgPct13.isNone then
    [.inputFact "f_medical_category_hg_pct13" []]
  else if inScope == some true then
    (if cat == some .cigarettesArt354_1_a then
      missingIfNone (.inputFact "f_roll_length_cm_excl_filter" []) f.rollLengthCmExclFilter
    else []) ++
    (if listReq == some true then
      missingIfNone (.inputFact "f_release_month_year" []) f.releaseMonthYear ++
      missingIfNone (.inputFact "f_release_month" []) f.releaseMonth
    else if f.releaseMonthYear.isSome || f.releaseMonth.isSome || f.listFiledDay.isSome then
      missingIfNone (.inputFact "f_operator_role" []) f.operatorRole
    else [])
  else if f.productForm == .rollSmokableAsIs then
    match f.cigarOuterWrapperKind with
    | some .reconstitutedTobaccoCigarColorFullCover =>
        missingIfNone (.inputFact "f_has_threshed_blend_filler" []) f.hasThreshedBlendFiller ++
        missingIfNone (.inputFact "f_unit_weight_grams_excl_filter" []) f.unitWeightGramsExclFilter ++
        missingIfNone (.inputFact "f_circumference_third_length_mm" []) f.circumferenceThirdLengthMm ++
        missingIfNone (.inputFact "f_cigar_properties_and_expectations_met" []) f.cigarPropertiesAndExpectationsMet
    | some .naturalTobaccoOuterWrapper =>
        missingIfNone (.inputFact "f_cigar_properties_and_expectations_met" []) f.cigarPropertiesAndExpectationsMet
    | _ =>
        missingIfNone (.inputFact "f_cigar_outer_wrapper_kind" []) f.cigarOuterWrapperKind
  else if f.smokableWithoutIndustrialProcessing.isNone then
    [.inputFact "f_smokable_without_industrial_processing" []]
  else if f.fineCutParticlesUnder1_5MmWeightPct.isNone && f.coarseParticles1_5MmOrMoreWeightPct.isNone then
    [.inputFact "f_fine_cut_particles_under1_5_mm_weight_pct" []]
  else
    missingIfNone (.inputFact "f_sold_or_intended_for_rolling_cigarettes" []) f.soldOrIntendedForRollingCigarettes

def evalArt354ManufacturedTobacco (f : Art354TobaccoFacts) : Art354TobaccoResult :=
  let empty (status : Art354Status) (mf : List FactKey := []) : Art354TobaccoResult :=
    ⟨status, none, none, none, none, none, none, mf⟩
  let fine := f.fineCutParticlesUnder1_5MmWeightPct
  let coarse := f.coarseParticles1_5MmOrMoreWeightPct
  if f.unitWeightGramsExclFilter.any (· ≤ 0) || f.circumferenceThirdLengthMm.any (· ≤ 0) ||
      f.rollLengthCmExclFilter.any (· ≤ 0) ||
      fine.any (fun p => p < 0 || p > 100 || coarse.any (fun q => p + q != 100)) ||
      coarse.any (fun q => q < 0 || q > 100) ||
      (f.productForm == .rollSmokableAsIs && f.smokableWithoutIndustrialProcessing == some false) ||
      f.releaseMonth.any (fun m => m < 1 || m > 12) ||
      f.releaseMonthYear.any (fun y => outsideCalendar (ymd y 1 1)) ||
      f.listFiledDay.any outsideCalendar then empty .invalidInput
  else match tobaccoCategory f with
  | none => empty .needsEvidence (art354MissingFacts f none none none)
  | some cat =>
      let inScope := cat != .excludedNonTobaccoMedicalArt354_6 && cat != .outsideArt354
      let cigarette := cat == .cigarettesArt354_1_a
      let required := if inScope then f.operatorRole.map (· != .nonExcisePayer) else some false
      let reporting := f.releaseMonthYear.isSome || f.releaseMonth.isSome || f.listFiledDay.isSome
      let first := do
        guard (required == some true)
        let y ← f.releaseMonthYear
        let m ← f.releaseMonth
        return nthOfFollowingMonth y m 1
      let due := first.bind fun d => workingDeadline (d + 14)
      if first.any (fun d => due.isNone || f.listFiledDay.any (· < d)) then empty .invalidInput
      else
        let missing := (cigarette && f.rollLengthCmExclFilter.isNone) ||
          (required == some true && first.isNone) || (reporting && required.isNone)
        { status := if missing then .needsEvidence else .classified
          tobaccoCategory := some cat
          inArt335Para2LitB := some inScope
          cigaretteEquivalentsPerRoll := if cigarette then f.rollLengthCmExclFilter.map cigaretteEquivFromCm else none
          monthlyReleaseListRequired := required
          monthlyReleaseListDeadline := due
          monthlyReleaseListTimely := due.bind fun d => f.listFiledDay.map (fun day => decide (day ≤ d))
          missingFacts := if missing then art354MissingFacts f (some inScope) (some cat) required else [] }

/-!
## 4. Section 6 — Energy Products Scope, Sections 9/16 & Equivalent-Fuel Taxation (`Art. 355(1)–(7)` + HG 1/2016 pct. 14(1)–(6))
-/

inductive Art355CnBucket where
  | cn1507To1518
  | cn2701_2702_2704CoalCoke
  | cn2707_10_20_30_50
  | cn2710_11_31_51_59LeadedPetrol
  | cn2710_11_31_41_45_49UnleadedPetrol
  | cn2710_11_21_25Or19_29Special
  | cn2710_19_21_25Kerosene
  | cn2710_19_41To49Diesel
  | cn2710_19_61To69HeavyFuelOil
  | cn2710OtherIn11To19_69
  | cn2710LubricatingOilAbove19_69
  | cn2711_11Or21NaturalGas
  | cn2711_29OtherGaseous
  | cn2711_12_11To19_00Lpg
  | cn2705To2715Other
  | cn2901_10
  | cn2901Other
  | cn2902_20_30_41To44
  | cn2902Other
  | cn2905_11_00Methanol
  | cn3403Lubricants
  | cn3811_11_10_90_19_90
  | cn3811Other
  | cn3817Alkylbenzenes
  | cn3824_90_99
  | otherHydrocarbonNonPeat
  | peatCn2703
  | otherNonHydrocarbonProduct
deriving DecidableEq, Repr

inductive Art355UseIntent where
  | motorFuel
  | motorFuelAdditiveOrVolumeExtender
  | heatingFuel
  | navigationMotorFuel
  | twoStrokeEngineLubricantMix
  | nonFuelOtherUse
deriving DecidableEq, Repr

inductive Art355BulkMode where
  | integralTankOrTanker
  | isoCertifiedTank
  | containerOver210Litres
  | retailOrUpTo210Litres
deriving DecidableEq, Repr

inductive Art355ExciseBasis where
  | listedArt355_3
  | unlistedEnergyEquivalentArt355_4
  | heavyFuelMotorDieselRateArt355_5
  | heavyFuelNavigationExceptionArt355_5
  | otherMotorFuelOrAdditiveArt355_6
  | otherHeatingHydrocarbonArt355_7
  | peatExcludedArt355_7
  | twoStrokeLubricantNotTaxedHg14_6
  | notExcisableNonFuelUse
deriving DecidableEq, Repr

inductive Art355RateReference where
  | listedProductOwnRate
  | dieselRateArt355_5
  | equivalentFuelRate
  | defaultUnleadedPetrolNoOpinionHg14_5_a
  | defaultDieselNoOpinionHg14_5_b
  | noneNotTaxable
deriving DecidableEq, Repr

inductive Art355EvalStatus where
  | evaluated
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art355EnergyFacts where
  cnBucket : Art355CnBucket
  isSyntheticOrigin : Option Bool
  useIntent : Art355UseIntent
  assimilatedToHeavyFuelOilArt355_5 : Option Bool
  bulkMovementMode : Option Art355BulkMode
  hasOfficialAssimilationOpinion : Option Bool
  equivalentExciseRateLei : Option Rat
deriving DecidableEq, Repr

structure Art355EnergyResult where
  status : Art355EvalStatus
  isEnergyProductArt355_1 : Option Bool
  subjectToSection9Warehousing : Option Bool
  subjectToSection16Movement : Option Bool
  exciseDue : Option Bool
  exciseBasis : Option Art355ExciseBasis
  applicableRateReference : Option Art355RateReference
  resolvedUnitExciseRateLei : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def isFuelUse : Art355UseIntent → Bool
  | .motorFuel | .heatingFuel | .navigationMotorFuel => true
  | _ => false

private def isMotorOrAdditiveUse : Art355UseIntent → Bool
  | .motorFuel | .motorFuelAdditiveOrVolumeExtender | .navigationMotorFuel => true
  | _ => false

private def isListedArt355_3 : Art355CnBucket → Bool
  | .cn2710_11_31_51_59LeadedPetrol
  | .cn2710_11_31_41_45_49UnleadedPetrol
  | .cn2710_19_41To49Diesel
  | .cn2710_19_21_25Kerosene
  | .cn2711_12_11To19_00Lpg
  | .cn2711_11Or21NaturalGas
  | .cn2710_19_61To69HeavyFuelOil
  | .cn2701_2702_2704CoalCoke => true
  | _ => false

private def isBulkCommercial : Art355BulkMode → Bool
  | .integralTankOrTanker | .isoCertifiedTank | .containerOver210Litres => true
  | .retailOrUpTo210Litres => false

/-- Evaluates `Art. 355(1)–(7)` and HG 1/2016 pct. 14(1)–(6):
    - Classifies `Art. 355(1)` energy products across all CN groups `(a)–(h)`, including fuel-use and non-synthetic origin conditions.
    - Determines `Art. 355(2)` Section 9 warehousing & Section 16 movement applicability, enforcing the commercial bulk restriction
      (`> 210 L` / tanker / ISO tank per HG pct. 14(1)) for NC `2710 11 21`, `2710 11 25`, `2710 19 29`.
    - Determines excise chargeability and rate basis across `Art. 355(3)` listed fuels, `Art. 355(4)` unlisted energy products,
      `Art. 355(5)` heavy fuel oil & assimilated motor use (diesel rate + navigation carve-out), `Art. 355(6)` other motor fuels/additives/
      extenders (with HG pct. 14(6) 2-stroke lubricant carve-out), `Art. 355(7)` heating hydrocarbons (excluding peat), and HG pct. 14(5)
      default rates when official assimilation opinion is absent. -/
def evalArt355EnergyProductScopeAndExcise (f : Art355EnergyFacts) : Art355EnergyResult :=
  let badRate := match f.equivalentExciseRateLei with | some r => decide (r < 0) | none => false
  let listed := isListedArt355_3 f.cnBucket
  let heavy := f.cnBucket == .cn2710_19_61To69HeavyFuelOil
  let motor := f.useIntent == .motorFuel || f.useIntent == .navigationMotorFuel
  let incompatibleMix := f.useIntent == .twoStrokeEngineLubricantMix &&
    f.cnBucket != .cn3403Lubricants && f.cnBucket != .cn2710LubricatingOilAbove19_69
  if badRate || incompatibleMix ||
      (f.assimilatedToHeavyFuelOilArt355_5 == some true &&
        (listed || f.hasOfficialAssimilationOpinion == some false)) then
    { status := .invalidInput
      isEnergyProductArt355_1 := none
      subjectToSection9Warehousing := none
      subjectToSection16Movement := none
      exciseDue := none
      exciseBasis := none
      applicableRateReference := none
      resolvedUnitExciseRateLei := none
      missingFacts := [] }
  else
    let fuelIntended := isFuelUse f.useIntent
    let energyOpt : Option Bool :=
      match f.cnBucket with
      | .cn1507To1518 | .cn3824_90_99 => some fuelIntended
      | .cn2905_11_00Methanol =>
          if !fuelIntended then some false
          else f.isSyntheticOrigin.map (!·)
      | .otherHydrocarbonNonPeat | .peatCn2703 | .otherNonHydrocarbonProduct => some false
      | _ => some true
    let sec9Opt : Option Bool :=
      match f.cnBucket with
      | .cn1507To1518 | .cn3824_90_99 | .cn2905_11_00Methanol => energyOpt
      | .cn2707_10_20_30_50
      | .cn2710_11_31_51_59LeadedPetrol
      | .cn2710_11_31_41_45_49UnleadedPetrol
      | .cn2710_11_21_25Or19_29Special
      | .cn2710_19_21_25Kerosene
      | .cn2710_19_41To49Diesel
      | .cn2710_19_61To69HeavyFuelOil
      | .cn2710OtherIn11To19_69
      | .cn2711_12_11To19_00Lpg
      | .cn2901_10
      | .cn2902_20_30_41To44
      | .cn3811_11_10_90_19_90 => some true
      | _ => some false
    let sec16Opt : Option Bool :=
      if f.cnBucket == .cn2710_11_21_25Or19_29Special then
        f.bulkMovementMode.map isBulkCommercial
      else
        sec9Opt
    let energyMissing : List FactKey :=
      if f.cnBucket == .cn2905_11_00Methanol && f.isSyntheticOrigin.isNone then
        [.inputFact "f_is_synthetic_origin" []]
      else if f.cnBucket == .cn2710_11_21_25Or19_29Special && f.bulkMovementMode.isNone then
        [.inputFact "f_bulk_movement_mode" []]
      else if motor && f.assimilatedToHeavyFuelOilArt355_5.isNone then
        [.inputFact "f_assimilated_to_heavy_fuel_oil_art355_5" []]
      else
        missingIfNone (.inputFact "f_has_official_assimilation_opinion" []) f.hasOfficialAssimilationOpinion
    let missing : Art355EnergyResult :=
      { status := .needsEvidence
        isEnergyProductArt355_1 := energyOpt
        subjectToSection9Warehousing := sec9Opt
        subjectToSection16Movement := sec16Opt
        exciseDue := none
        exciseBasis := none
        applicableRateReference := none
        resolvedUnitExciseRateLei := none
        missingFacts := energyMissing }
    let finish (due : Bool) (basis : Art355ExciseBasis) (ref : Art355RateReference) :=
      { missing with
        status := .evaluated
        exciseDue := some due
        exciseBasis := some basis
        applicableRateReference := some ref
        -- Only an evidenced equivalent fuel can carry the supplied unit rate.
        -- Annex 1 and default references require separate pricing by date and unit.
        resolvedUnitExciseRateLei := if ref == .equivalentFuelRate then f.equivalentExciseRateLei else none
        missingFacts := [] }
    let equivalent (basis : Art355ExciseBasis) :=
      match f.hasOfficialAssimilationOpinion with
      | none => missing
      | some true => finish true basis .equivalentFuelRate
      | some false =>
          finish true basis (if f.useIntent == .heatingFuel then .defaultDieselNoOpinionHg14_5_b
            else .defaultUnleadedPetrolNoOpinionHg14_5_a)
    if energyOpt.isNone || sec9Opt.isNone || sec16Opt.isNone then missing
    else if motor && !listed &&
        (f.assimilatedToHeavyFuelOilArt355_5.isNone || f.hasOfficialAssimilationOpinion.isNone) then missing
    else if motor && (heavy || f.assimilatedToHeavyFuelOilArt355_5 == some true) then
      if f.useIntent == .motorFuel then finish true .heavyFuelMotorDieselRateArt355_5 .dieselRateArt355_5
      else if heavy then finish true .heavyFuelNavigationExceptionArt355_5 .listedProductOwnRate
      else equivalent .heavyFuelNavigationExceptionArt355_5
    else if listed then finish true .listedArt355_3 .listedProductOwnRate
    else if f.useIntent == .twoStrokeEngineLubricantMix then
      finish false .twoStrokeLubricantNotTaxedHg14_6 .noneNotTaxable
    else if energyOpt == some true && fuelIntended then equivalent .unlistedEnergyEquivalentArt355_4
    else if isMotorOrAdditiveUse f.useIntent then equivalent .otherMotorFuelOrAdditiveArt355_6
    else if f.cnBucket == .peatCn2703 && f.useIntent == .heatingFuel then
      finish false .peatExcludedArt355_7 .noneNotTaxable
    else if f.cnBucket == .otherHydrocarbonNonPeat && f.useIntent == .heatingFuel then
      equivalent .otherHeatingHydrocarbonArt355_7
    else finish false .notExcisableNonFuelUse .noneNotTaxable

/-!
## 5. Section 6 — On-Site Consumption at Energy Production Site (`Art. 355(8)` + HG 1/2016 pct. 14(7), 15(5), 16(4))
-/

inductive Art355_8ProductKind where
  | nonWarehousedArt355_1
  | warehousedArt355_2
  | naturalGasArt355_3_f
  | coalOrCokeArt355_3_h
deriving DecidableEq, Repr

inductive Art355_8Purpose where
  | energyProductionProcess
  | vehiclePropulsion
  | otherNonProductionPurpose
deriving DecidableEq, Repr

inductive Art355_8SiteScope where
  | actualProductionPlaceHg14_7_a
  | productionTaxWarehouseHg14_7_b
  | allOperatorProductionUnitsHg14_7_c
deriving DecidableEq, Repr

inductive Art355_8Status where
  | notChargeableOnsiteProductionUse
  | chargeableEvent
  | outsideArt355_8
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art355_8Facts where
  productKind : Art355_8ProductKind
  producedAtSameProductionSite : Option Bool
  consumedInsideProductionSite : Option Bool
  consumptionPurpose : Art355_8Purpose
  consumptionDay : Option Day
deriving DecidableEq, Repr

structure Art355_8Result where
  status : Art355_8Status
  isChargeableEvent : Option Bool
  siteScopeHg14_7 : Art355_8SiteScope
  selfInvoiceRequiredHg : Option Bool
  selfInvoiceDeadline : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def siteScopeForKind : Art355_8ProductKind → Art355_8SiteScope
  | .nonWarehousedArt355_1 => .actualProductionPlaceHg14_7_a
  | .warehousedArt355_2 => .productionTaxWarehouseHg14_7_b
  | .naturalGasArt355_3_f | .coalOrCokeArt355_3_h => .allOperatorProductionUnitsHg14_7_c

/-- Art. 355(8) applies only to own output consumed on site. External supply,
    ICA or import must be assessed separately under Arts. 356-357. -/
def evalArt355Para8OnsiteEnergyConsumption (f : Art355_8Facts) : Art355_8Result :=
  let scope := siteScopeForKind f.productKind
  let unresolved (status : Art355_8Status) (mf : List FactKey := []) : Art355_8Result :=
    ⟨status, none, scope, none, none, mf⟩
  if f.consumptionDay.any outsideCalendar then unresolved .invalidInput
  else match f.producedAtSameProductionSite, f.consumedInsideProductionSite with
  | some false, _ | _, some false => unresolved .outsideArt355_8
  | some true, some true =>
      if f.consumptionPurpose == .energyProductionProcess then
        ⟨.notChargeableOnsiteProductionUse, some false, scope, some false, none, []⟩
      else if f.productKind == .naturalGasArt355_3_f || f.productKind == .coalOrCokeArt355_3_h then
        match f.consumptionDay with
        | none => ⟨.needsEvidence, some true, scope, some true, none, [.inputFact "f_consumption_date" []]⟩
        | some day =>
            match invoiceDeadline day with
            | none => unresolved .invalidInput
            | some due => ⟨.chargeableEvent, some true, scope, some true, some due, []⟩
      else ⟨.chargeableEvent, some true, scope, some false, none, []⟩
  | _, _ =>
      unresolved .needsEvidence
        (missingIfNone (.inputFact "f_produced_at_same_production_site" []) f.producedAtSameProductionSite ++
         missingIfNone (.inputFact "f_consumed_inside_production_site" []) f.consumedInsideProductionSite)

/-!
## 6. Sections 6–7 — Natural Gas (`Art. 356`), Coal/Coke/Lignite (`Art. 357`) & Electricity (`Art. 358`) + HG 1/2016 pct. 15–17
-/

inductive Arts356_358EnergyKind where
  | naturalGasArt356
  | coalCokeLigniteArt357
  | electricityArt358
deriving DecidableEq, Repr

inductive Arts356_358OperationKind where
  | supplyOrDeliveryToFinalConsumerInRO
  | supplyByForeignDistributorInRO
  | selfProductionForOwnUse
  | icaOrImportForOwnUse
  | gridOrCapacityMaintenanceConsumption
  | supplyOutsideROOrNonFinalWholesale
deriving DecidableEq, Repr

inductive Arts356_358ActorRole where
  | authorizedGasDistributorOrRedistributor
  | coalCokeProducerIcaOrImporter
  | authorizedElectricitySupplierOrProducer
  | foreignDistributorWithDesignatedRoCompany
  | selfProducer
  | networkOrGenerationOperator
  | transportOrDistributionOperator
  | icaOrImportOperator
  | unauthorizedActor
deriving DecidableEq, Repr

inductive Arts356_358ChargeabilityMoment where
  | uponSupplyToFinalConsumer
  | uponDeliveryInRomania
  | uponOwnConsumption
  | notChargeable
deriving DecidableEq, Repr

inductive Arts356_358Payer where
  | authorizedSupplierOrProducer
  | designatedRoCompany
  | selfProducerDeemedFinalConsumer
  | coalProducerIcaOrImporter
  | icaOrImportOwnConsumer
  | networkOperatorOnExcessOverLimit
  | noneNoTaxDue
deriving DecidableEq, Repr

inductive Arts356_358Status where
  | chargeable
  | notChargeableCapacityMaintenanceWithinLimit
  | chargeableExcessOverMaintenanceLimit
  | notChargeableOutsideScope
  | outsideArt358NotCn2716
  | requiresSeparateAssessment
  | notChargeableOnsiteProductionUse
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Arts356_358Facts where
  energyKind : Arts356_358EnergyKind
  cnCodeIsCn2716 : Option Bool
  operationKind : Arts356_358OperationKind
  actorRole : Option Arts356_358ActorRole
  registeredBeforeActivityStart : Option Bool
  designatedCompanyRegisteredInRO : Option Bool
  distributorHasFixedEstablishmentInRO : Option Bool := none
  distributorFromOtherMemberState : Option Bool := none
  distributorRegisteredInRO : Option Bool := none
  deliveryInRomania : Option Bool := none
  consumptionPurpose : Option Art355_8Purpose := none
  consumedInsideProductionSite : Option Bool := none
  maintenanceConsumptionQty : Option Rat
  regulatorApprovedLimitQty : Option Rat
  eventDay : Option Day
deriving DecidableEq, Repr

structure Arts356_358Result where
  status : Arts356_358Status
  isChargeableEvent : Option Bool := none
  chargeabilityMoment : Option Arts356_358ChargeabilityMoment := none
  excisePayer : Option Arts356_358Payer := none
  deemedBothProducerAndFinalConsumer : Option Bool := none
  priorRegistrationRequired : Option Bool := none
  priorRegistrationCompliant : Option Bool := none
  designatedCompanyCompliant : Option Bool := none
  taxableExcessOverLimitQty : Option Rat := none
  selfInvoiceDeadline : Option Day := none
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def supplierRole : Arts356_358EnergyKind → Arts356_358ActorRole
  | .naturalGasArt356 => .authorizedGasDistributorOrRedistributor
  | .coalCokeLigniteArt357 => .coalCokeProducerIcaOrImporter
  | .electricityArt358 => .authorizedElectricitySupplierOrProducer

/-- Art. 356(3) tests fixed establishment. Art. 358(6) instead requires
    a distributor from another Member State without Romanian registration. -/
private def designatedCompanyApplies (f : Arts356_358Facts) : Option Bool :=
  if f.energyKind == .naturalGasArt356 then f.distributorHasFixedEstablishmentInRO.map (!·)
  else if f.distributorFromOtherMemberState == some false || f.distributorRegisteredInRO == some true then
    some false
  else f.distributorFromOtherMemberState.bind fun eu => f.distributorRegisteredInRO.map (eu && !·)

/-- Exceeding the ANRE limit (or the operator's technological norm in its absence)
    creates own consumption only for the excess under HG pts. 15(4^1) and 17(3). -/
private def maintenanceExcess (qty limit : Rat) : Rat := RatUtil.clampNonneg (qty - limit)

/-- Arts. 356-358 and HG pts. 15-17. Establish the taxable operation separately
    from registration compliance. An irregular supply requires separate assessment. -/
private def evalArts356_358NetworkAndSolidFuelsCore (f : Arts356_358Facts) : Arts356_358Result :=
  let coal := f.energyKind == .coalCokeLigniteArt357
  let electricity := f.energyKind == .electricityArt358
  let supplier := f.actorRole == some (supplierRole f.energyKind)
  let invalid : Arts356_358Result := { status := .invalidInput, missingFacts := [] }
  let missing : Arts356_358Result := { status := .needsEvidence, missingFacts := [] }
  let separate : Arts356_358Result := { status := .requiresSeparateAssessment, missingFacts := [] }
  let noEvent : Arts356_358Result :=
    { status := .notChargeableOutsideScope
      isChargeableEvent := some false
      chargeabilityMoment := some .notChargeable
      excisePayer := some .noneNoTaxDue
      deemedBothProducerAndFinalConsumer := some false
      missingFacts := [] }
  let registration (required : Bool) (r : Arts356_358Result) :=
    if !required then r
    else { r with
      status := if f.registeredBeforeActivityStart.isNone then .needsEvidence else r.status
      priorRegistrationRequired := some true
      priorRegistrationCompliant := f.registeredBeforeActivityStart }
  let supply : Arts356_358Result :=
    { status := .chargeable
      isChargeableEvent := some true
      chargeabilityMoment := some (if coal then .uponDeliveryInRomania else .uponSupplyToFinalConsumer)
      excisePayer := some (if coal then .coalProducerIcaOrImporter else .authorizedSupplierOrProducer)
      deemedBothProducerAndFinalConsumer := some false
      missingFacts := [] }
  let own (payer : Arts356_358Payer) (dual : Bool) (excess : Option Rat := none) : Arts356_358Result :=
    let due := f.eventDay.bind invoiceDeadline
    if f.eventDay.isSome && due.isNone then invalid
    else registration (coal || supplier)
      { status := if due.isNone then .needsEvidence
                  else if excess.isSome then .chargeableExcessOverMaintenanceLimit else .chargeable
        isChargeableEvent := some true
        chargeabilityMoment := some .uponOwnConsumption
        excisePayer := some payer
        deemedBothProducerAndFinalConsumer := some dual
        taxableExcessOverLimitQty := excess
        selfInvoiceDeadline := due
        missingFacts := [] }
  if f.maintenanceConsumptionQty.any (· < 0) || f.regulatorApprovedLimitQty.any (· < 0) ||
      f.eventDay.any outsideCalendar ||
      (coal && (f.operationKind == .supplyByForeignDistributorInRO ||
        f.operationKind == .gridOrCapacityMaintenanceConsumption)) ||
      (electricity && f.operationKind == .icaOrImportForOwnUse) then invalid
  else if electricity && f.cnCodeIsCn2716.isNone then missing
  else if electricity && f.cnCodeIsCn2716 == some false then
    { noEvent with status := .outsideArt358NotCn2716, priorRegistrationRequired := some false }
  else if f.actorRole == some .unauthorizedActor then separate
  else match f.operationKind with
  | .supplyOutsideROOrNonFinalWholesale =>
      if !coal then registration supplier noEvent
      -- Art. 357 requires delivery in Romania, including wholesale delivery.
      else if f.actorRole.isNone || f.deliveryInRomania.isNone then missing
      else if !supplier then separate
      else registration true (if f.deliveryInRomania == some true then supply else noEvent)
  | .supplyOrDeliveryToFinalConsumerInRO =>
      if f.actorRole.isNone then missing
      else if !supplier then separate
      else if f.deliveryInRomania == some false then invalid
      else registration true supply
  | .supplyByForeignDistributorInRO =>
      if f.actorRole.isNone then missing
      else if f.actorRole != some .foreignDistributorWithDesignatedRoCompany then separate
      else match designatedCompanyApplies f with
      | none => missing
      | some false => separate
      | some true =>
          { supply with
            status := if f.designatedCompanyRegisteredInRO.isSome then .chargeable else .needsEvidence
            excisePayer := some .designatedRoCompany
            designatedCompanyCompliant := f.designatedCompanyRegisteredInRO }
  | .selfProductionForOwnUse =>
      if f.actorRole.isSome && !supplier && f.actorRole != some .selfProducer then invalid
      else if electricity then own .selfProducerDeemedFinalConsumer true
      else
        -- Prior registration for coal and dual status for gas do not depend on use.
        let producer (r : Arts356_358Result) :=
          registration (coal || supplier) { r with deemedBothProducerAndFinalConsumer := some (!coal) }
        match f.consumptionPurpose with
        | none => producer missing
        | some .energyProductionProcess =>
            -- HG pt. 14(7)(c) includes all the operator's units without legal personality.
            match f.consumedInsideProductionSite with
            | none => producer missing
            | some false => producer separate
            | some true => producer { noEvent with status := .notChargeableOnsiteProductionUse }
        | some .vehiclePropulsion | some .otherNonProductionPurpose =>
            own (if coal then .coalProducerIcaOrImporter else .selfProducerDeemedFinalConsumer) (!coal)
  | .icaOrImportForOwnUse =>
      -- HG pts. 15(4) and 16(3) expressly include production use.
      if f.actorRole.isSome && !supplier && f.actorRole != some .icaOrImportOperator then invalid
      else own .icaOrImportOwnConsumer false
  | .gridOrCapacityMaintenanceConsumption =>
      if f.actorRole.isNone then missing
      else if f.actorRole != some .transportOrDistributionOperator &&
          !(electricity && f.actorRole == some .networkOrGenerationOperator) then invalid
      else match f.maintenanceConsumptionQty, f.regulatorApprovedLimitQty with
      | some qty, some lim =>
          let excess := maintenanceExcess qty lim
          if excess == 0 then
            { noEvent with status := .notChargeableCapacityMaintenanceWithinLimit
                           taxableExcessOverLimitQty := some 0 }
          else own .networkOperatorOnExcessOverLimit false (some excess)
      | _, _ => missing

def evalArts356_358NetworkAndSolidFuels (f : Arts356_358Facts) : Arts356_358Result :=
  let res := evalArts356_358NetworkAndSolidFuelsCore f
  if res.status != .needsEvidence then res
  else
    let mf : List FactKey :=
      if f.energyKind == .electricityArt358 && f.cnCodeIsCn2716.isNone then
        [.inputFact "f_cn_code_is_cn2716" []]
      else
        let primary :=
          (if res.priorRegistrationRequired == some true then
            missingIfNone (.inputFact "f_registered_before_activity_start" []) f.registeredBeforeActivityStart
          else []) ++
          (if res.chargeabilityMoment == some .uponOwnConsumption then
            missingIfNone (.inputFact "f_event_date" []) f.eventDay
          else []) ++
          (if f.operationKind == .selfProductionForOwnUse && f.energyKind != .electricityArt358 then
            missingIfNone (.inputFact "f_consumption_purpose" []) f.consumptionPurpose ++
            (if f.consumptionPurpose == some .energyProductionProcess then
              missingIfNone (.inputFact "f_consumed_inside_production_site" []) f.consumedInsideProductionSite
            else [])
          else [])
        if !primary.isEmpty then primary
        else if f.operationKind == .supplyOutsideROOrNonFinalWholesale then
          missingIfNone (.inputFact "f_actor_role" []) f.actorRole ++
          missingIfNone (.inputFact "f_delivery_in_romania" []) f.deliveryInRomania
        else if f.actorRole.isNone then
          [.inputFact "f_actor_role" []]
        else if f.operationKind == .supplyByForeignDistributorInRO then
          if res.excisePayer == some .designatedRoCompany then
            missingIfNone (.inputFact "f_designated_company_registered_in_ro" []) f.designatedCompanyRegisteredInRO
          else if f.energyKind == .naturalGasArt356 then
            missingIfNone (.inputFact "f_distributor_has_fixed_establishment_in_ro" [])
              f.distributorHasFixedEstablishmentInRO
          else
            missingIfNone (.inputFact "f_distributor_from_other_member_state" [])
              f.distributorFromOtherMemberState ++
            missingIfNone (.inputFact "f_distributor_registered_in_ro" []) f.distributorRegisteredInRO
        else
          missingIfNone (.inputFact "f_maintenance_consumption_qty" []) f.maintenanceConsumptionQty ++
          missingIfNone (.inputFact "f_regulator_approved_limit_qty" []) f.regulatorApprovedLimitQty
    { res with missingFacts := mf }

/-!
## 7. Kernel-Verified Boundary Theorems
-/

theorem art354_7_positive_multiplier (lengthCm : Rat) :
    1 ≤ cigaretteEquivFromCm lengthCm := by
  unfold cigaretteEquivFromCm
  split <;> omega

theorem maintenance_excess_zero_iff (qty limit : Rat) :
    maintenanceExcess qty limit = 0 ↔ qty ≤ limit := by
  unfold maintenanceExcess RatUtil.clampNonneg
  split <;> grind

theorem art354_7_fractional_cm_boundaries :
    cigaretteEquivFromCm 8 = 1 ∧
    cigaretteEquivFromCm ((81 : Rat) / 10) = 2 ∧
    cigaretteEquivFromCm 11 = 2 ∧
    cigaretteEquivFromCm ((111 : Rat) / 10) = 3 ∧
    cigaretteEquivFromCm 14 = 3 ∧
    cigaretteEquivFromCm ((141 : Rat) / 10) = 4 := by
  decide +kernel

theorem art354_6_medical_excludes_non_tobacco_roll :
    (evalArt354ManufacturedTobacco {
      containsTobacco := false
      medicalCategoryHgPct13 := some .medicinalPlantInternalUseLaw491
      exclusiveMedicalUse := some true
      productForm := .rollSmokableAsIs
      smokableWithoutIndustrialProcessing := some true
      cigarPropertiesAndExpectationsMet := none
      cigarOuterWrapperKind := none
      hasThreshedBlendFiller := none
      unitWeightGramsExclFilter := none
      circumferenceThirdLengthMm := none
      rollLengthCmExclFilter := some 8
      fineCutParticlesUnder1_5MmWeightPct := none
      coarseParticles1_5MmOrMoreWeightPct := none
      soldOrIntendedForRollingCigarettes := none
      operatorRole := none
      releaseMonthYear := none
      releaseMonth := none
      listFiledDay := none
    }).tobaccoCategory = some .excludedNonTobaccoMedicalArt354_6 := by
  rfl

theorem art355_2_special_cn2710_bulk_vs_retail :
    (evalArt355EnergyProductScopeAndExcise {
      cnBucket := .cn2710_11_21_25Or19_29Special
      isSyntheticOrigin := none
      useIntent := .nonFuelOtherUse
      assimilatedToHeavyFuelOilArt355_5 := none
      bulkMovementMode := some .containerOver210Litres
      hasOfficialAssimilationOpinion := none
      equivalentExciseRateLei := none
    }).subjectToSection16Movement = some true ∧
    (evalArt355EnergyProductScopeAndExcise {
      cnBucket := .cn2710_11_21_25Or19_29Special
      isSyntheticOrigin := none
      useIntent := .nonFuelOtherUse
      assimilatedToHeavyFuelOilArt355_5 := none
      bulkMovementMode := some .retailOrUpTo210Litres
      hasOfficialAssimilationOpinion := none
      equivalentExciseRateLei := none
    }).subjectToSection16Movement = some false := by
  decide

theorem art355_5_heavy_fuel_motor_vs_navigation :
    (evalArt355EnergyProductScopeAndExcise {
      cnBucket := .cn2710_19_61To69HeavyFuelOil
      isSyntheticOrigin := none
      useIntent := .motorFuel
      assimilatedToHeavyFuelOilArt355_5 := none
      bulkMovementMode := none
      hasOfficialAssimilationOpinion := none
      equivalentExciseRateLei := none
    }).applicableRateReference = some .dieselRateArt355_5 ∧
    (evalArt355EnergyProductScopeAndExcise {
      cnBucket := .cn2710_19_61To69HeavyFuelOil
      isSyntheticOrigin := none
      useIntent := .navigationMotorFuel
      assimilatedToHeavyFuelOilArt355_5 := none
      bulkMovementMode := none
      hasOfficialAssimilationOpinion := none
      equivalentExciseRateLei := none
    }).applicableRateReference = some .listedProductOwnRate := by
  decide

theorem art355_8_onsite_production_vs_vehicle_propulsion :
    (evalArt355Para8OnsiteEnergyConsumption {
      productKind := .warehousedArt355_2
      producedAtSameProductionSite := some true
      consumedInsideProductionSite := some true
      consumptionPurpose := .energyProductionProcess
      consumptionDay := none
    }).isChargeableEvent = some false ∧
    (evalArt355Para8OnsiteEnergyConsumption {
      productKind := .warehousedArt355_2
      producedAtSameProductionSite := some true
      consumedInsideProductionSite := some true
      consumptionPurpose := .vehiclePropulsion
      consumptionDay := none
    }).isChargeableEvent = some true := by
  decide

theorem art358_1_non_cn2716_excluded_and_356_4_excess_taxed :
    (evalArts356_358NetworkAndSolidFuels {
      energyKind := .electricityArt358
      cnCodeIsCn2716 := some false
      operationKind := .supplyOrDeliveryToFinalConsumerInRO
      actorRole := some .authorizedElectricitySupplierOrProducer
      registeredBeforeActivityStart := some true
      designatedCompanyRegisteredInRO := none
      maintenanceConsumptionQty := none
      regulatorApprovedLimitQty := none
      eventDay := none
    }).status = .outsideArt358NotCn2716 ∧
    (evalArts356_358NetworkAndSolidFuels {
      energyKind := .naturalGasArt356
      cnCodeIsCn2716 := none
      operationKind := .gridOrCapacityMaintenanceConsumption
      actorRole := some .transportOrDistributionOperator
      registeredBeforeActivityStart := none
      designatedCompanyRegisteredInRO := none
      maintenanceConsumptionQty := some 125
      regulatorApprovedLimitQty := some 100
      eventDay := some (ymd 2026 3 20)
    }).taxableExcessOverLimitQty = some 25 := by
  decide +kernel

theorem art354_358_missing_facts_branches :
    (evalArt355Para8OnsiteEnergyConsumption {
      productKind := .naturalGasArt355_3_f
      producedAtSameProductionSite := some true
      consumedInsideProductionSite := some true
      consumptionPurpose := .vehiclePropulsion
      consumptionDay := none
    }).missingFacts = [.inputFact "f_consumption_date" []] := by
  decide +kernel

end RoFiscal.Articles.Art354_358
