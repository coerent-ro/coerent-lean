-- ABOUTME: Implements Title VIII payment deadlines, advance-payment & fuel density rules, declarations, fiscal documents, and guarantees (Arts. 345-348).
-- ABOUTME: Pins all 34 active statutory leaves against RoFiscal.Generated.CF.T09.tree with CPF Art. 75/155(2) Dec 21 pullback and exact rational math.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.TitleVIII

/-- Production-warehouse minimum guarantee categories (`Art. 348(4)` & `HG 1/2016 pct. 8(9)`). -/
inductive ProductionGuaranteeCategory where
  | beerStandard
  | beerSmallBrewery
  | beerMicroBreweryMax5kHl
  | wineMax5kHl
  | wine5kTo10kHl
  | wineOver10kHl
  | fermentedMax1kHl
  | fermented1kTo5kHl
  | fermentedOver5kHl
  | intermediateMax5kHl
  | intermediateOver5kHl
  | spiritsMax100HlPure
  | spirits101To1kHlPure
  | spirits1kTo5kHlPure
  | spiritsOver5kHlPure
  | smallDistillery
  | manufacturedTobacco
  | energyNonLpgMax10kTonnes
  | energyNonLpg10kTo40kTonnes
  | energyNonLpgOver40kTonnes
  | lpgProduction
  | biofuelsExclusive
deriving DecidableEq, Repr

def minProductionGuaranteeLei : ProductionGuaranteeCategory → Rat
  | .beerStandard => 473801
  | .beerSmallBrewery => 236901
  | .beerMicroBreweryMax5kHl => 9476
  | .wineMax5kHl => 11845
  | .wine5kTo10kHl => 23690
  | .wineOver10kHl => 47380
  | .fermentedMax1kHl => 18952
  | .fermented1kTo5kHl => 94760
  | .fermentedOver5kHl => 236901
  | .intermediateMax5kHl => 118450
  | .intermediateOver5kHl => 355351
  | .spiritsMax100HlPure => 23690
  | .spirits101To1kHlPure => 118450
  | .spirits1kTo5kHlPure => 473801
  | .spiritsOver5kHlPure => 1184503
  | .smallDistillery => 1185
  | .manufacturedTobacco => 4738014
  | .energyNonLpgMax10kTonnes => 1184503
  | .energyNonLpg10kTo40kTonnes => 4738014
  | .energyNonLpgOver40kTonnes => 9476027
  | .lpgProduction => 47380
  | .biofuelsExclusive => 23690

def maxWarehouseGuaranteeLei : ProductionGuaranteeCategory → Rat
  | .manufacturedTobacco => 47380137
  | .energyNonLpgMax10kTonnes | .energyNonLpg10kTo40kTonnes
  | .energyNonLpgOver40kTonnes | .lpgProduction | .biofuelsExclusive => 71070206
  | _ => 9476027

def guaranteeComplianceMultiplier (cleanConsecutiveMonths : Nat) : Rat :=
  if 36 ≤ cleanConsecutiveMonths then (1 : Rat) / 4
  else if 24 ≤ cleanConsecutiveMonths then (1 : Rat) / 2
  else 1

end RoFiscal.Articles.TitleVIII

namespace RoFiscal.Articles.Art345_348

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict evalPrevWorkingDayVerdict)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 34 active leaves across `Arts. 345–348` (Legea 227/2015, 10 Dec 2026 snapshot) pinned and
kernel-verified against `RoFiscal.Generated.CF.T09.tree`.
-/

private def art345_348Cites : List Cite := [
  { art := 34500, para :=  100, textSha := 0x1f8e5f370d9bae8adf64a5ebfd488c5f2962a56310234b622d76a0eb49df9510 }, -- Art. 345(1)
  { art := 34500, para :=  200, textSha := 0x41f06fda05a88c024540a5b6d04315c135766049e086b8c539b7b9f57e04f6e6 }, -- Art. 345(2)
  { art := 34500, para :=  300, textSha := 0x84fdcad72586887090655109b57f1ecc87adf4a72aef6ab7ad26316936444bad }, -- Art. 345(3)
  { art := 34500, para :=  301, textSha := 0x873dd534a9c53e0c8170c161b7bef13315f68130dd14039b16ffd689e7b46767 }, -- Art. 345(3^1)
  { art := 34500, para :=  302, textSha := 0xf8b2f9677e70d575bfbaa2aa9e35c66e3ad2a2a901f45e0d4c4d12e29adafa85 }, -- Art. 345(3^2)
  { art := 34500, para :=  303, textSha := 0xb12bd2d95ffadeb8d1eb09ef8451c517fb92d594354379de6486f2cbb73a1f8f }, -- Art. 345(3^3)
  { art := 34500, para :=  304, textSha := 0xf67025bf8c38640e8985aa3c04a5fd802a785e24ec3b51b720320e69b9079c93 }, -- Art. 345(3^4)
  { art := 34500, para :=  305, textSha := 0xae6784a2f75519d304671c5991a8a784353837bcaa477485abb7544d19597eb0 }, -- Art. 345(3^5)
  { art := 34500, para :=  400, textSha := 0x7f16a2c0549df88e0d332a1d5f54f59d81c5d955fc2ac42ca6d7e1de63d3b826 }, -- Art. 345(4)
  { art := 34500, para :=  500, textSha := 0xc5fd5e07c47f1758408ace3fe040262cc6462728882e3fb9e40a85f17f8caaf8 }, -- Art. 345(5)
  { art := 34500, para :=  600, textSha := 0x2180292e9d939a73a158d98be7694ed659a42ad562fa04590cf28fb849dd4b84 }, -- Art. 345(6)
  { art := 34500, para :=  700, textSha := 0xfb880d55b399bea6e7569df3b8b69e11c9e57a0842be96bdbce24aba657139c9 }, -- Art. 345(7)
  { art := 34500, para :=  800, textSha := 0xf0020ef61313b84a59be1ab35dda1e1dd4448012db263f133687f81fe725d03c }, -- Art. 345(8)
  { art := 34500, para :=  900, textSha := 0xb6e781af77fe6fd7d8a7fdcbbb78887daf0b73b1b1de4b7abb9fe320d270d42b }, -- Art. 345(9)
  { art := 34500, para := 1000, textSha := 0xb9bfb409022c1422c3054b6b80bfc1d9ceeb0a8786b09e0b3662e05816b4e6ef }, -- Art. 345(10)
  { art := 34600, para :=  100, textSha := 0x497539874451ac7811a8f881b4fb0f43234649ed10b1532877a336611a7a3c2d }, -- Art. 346(1)
  { art := 34600, para :=  200, textSha := 0x7d4a4d70bf30ff30e7db76370b5a27664ae5d3ef9ff7314429b565229da4ed6f }, -- Art. 346(2)
  { art := 34600, para :=  300, textSha := 0x506d77f919df9f3e8d1f0705233fa05bd93fd5f4ef1d47bcacaa4211e2b39cf1 }, -- Art. 346(3)
  { art := 34600, para :=  400, textSha := 0xc827d0965b2a3e24f0e2ec1792dc0d44858b2504e515526497c3e7c8591637ff }, -- Art. 346(4)
  { art := 34700, para :=    0, textSha := 0x572ea573955f39148a53f08b93cb800776a177b8ecc4a67ecea67f112b9d4b8f }, -- Art. 347
  { art := 34800, para :=  100, textSha := 0x54d26faf9ae12c62005f2210682f58169adad839ee6ba94ea1ad65039069470c }, -- Art. 348(1)
  { art := 34800, para :=  101, textSha := 0x80e4095e77378244dea7c7089ee4fecc1ec2b754ebb2325a637e2ce8e0b9e449 }, -- Art. 348(1^1)
  { art := 34800, para :=  102, textSha := 0x1dc07906a12f0fb5d80d3d973ae660f7d51eb967c34173f98cacf44ffea43551 }, -- Art. 348(1^2)
  { art := 34800, para :=  103, textSha := 0xa7b17bae5f8e46a3463f62f6ff793f9ca826e6a94ec7b8d4d7e3ca3878228d12 }, -- Art. 348(1^3)
  { art := 34800, para :=  104, textSha := 0x104aa9d1e7efeb5a7bccf74c54a95c9c2e11943ddceb9645c96befe81c0715ad }, -- Art. 348(1^4)
  { art := 34800, para :=  105, textSha := 0x2da7f5c5f8b62dfd814807e8208b7c0a35ebc17b157848da3d020f3e2868ddd5 }, -- Art. 348(1^5)
  { art := 34800, para :=  106, textSha := 0x56eacc8d957ca7630683d1dd5e5ddeb4bdc37b9550061f5c409a61f3f26b4e8a }, -- Art. 348(1^6)
  { art := 34800, para :=  200, textSha := 0x711204bdc365cec3b658b1d2cfe85b7c3c223ae0c50b001875aa754252942af4 }, -- Art. 348(2)
  { art := 34800, para :=  300, textSha := 0x4370832241b6a42983175217270a72d30aad4e01aa5e43fa233901c47cc312d0 }, -- Art. 348(3)
  { art := 34800, para :=  400, textSha := 0x935001986115ebdb379e2093dcfa213a82fa2b8f8853f78aabb1f4a8c29c84dc }, -- Art. 348(4)
  { art := 34800, para :=  500, textSha := 0xa91de406fc0fb2d7504ca82f9919b34a2c6c9d3c6983cf0afbde48942f531ef0 }, -- Art. 348(5)
  { art := 34800, para :=  600, textSha := 0xc973aee73a0cf79646ca262c5ba5a907c450fda57fa40239263fe5024f930955 }, -- Art. 348(6)
  { art := 34800, para :=  700, textSha := 0xd99de30248de2fe8b8bc14cba67ef62ba2814428414974201ac2873abf19afbb }, -- Art. 348(7)
  { art := 34800, para :=  800, textSha := 0x0f3f82fef2aff968e9638b3f67f6bd490e42c102d0e78100df237710a0f11f31 }  -- Art. 348(8)
]

theorem art345_348_cites_count : art345_348Cites.length = 34 := by
  decide +kernel

theorem art345_348_cites_fresh :
    art345_348Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art345_348_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 34500, para := 100, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Private Calendar, Evidence & Exact 36-Month Helpers
-/

/-- Exact calendar-month addition (`Art. 345(3^5)` 36 calendar months from first authorization).
    Clamps Feb 29 -> Feb 28 when the target year is non-leap. -/
private def addCalendarMonths (d : Day) (months : Nat) : Day :=
  let (y, m, dom) := Core.dayToYmd d
  let totalMonths : Nat := (m - 1) + months
  let y' : Int := y + (totalMonths / 12 : Int)
  let m' : Nat := (totalMonths % 12) + 1
  let dom' : Nat := Nat.min dom (daysInMonth y' m')
  ymd y' m' dom'

private def unwrapVerdictDay : Verdict Day → Option Day
  | .value d => some d
  | _ => none

private def isDec25Day (d : Day) : Bool :=
  let (_, m, dom) := Core.dayToYmd d
  m == 12 && dom == 25

/-- 25th of the month following the month that contains `d` (`Arts. 345(1)`, `346(2)`), before adjustment. -/
private def nominal25OfFollowingMonth (d : Day) : Day :=
  let (y, m, _) := Core.dayToYmd d
  if m == 12 then ymd (y + 1) 1 25 else ymd y (m + 1) 25

/-- Adjusts a nominal deadline. A deadline that falls on 25 December moves back to 21 December or the
    preceding working day (`CPF Art. 155(2)`). Any other non-working day moves forward (`CPF Art. 75`,
    `CPC Art. 181(2)`). Returns `none` outside the 2025-2032 holiday calendar. -/
private def cpfAdjustedDeadline (nominal : Day) : Option Day :=
  if isDec25Day nominal then unwrapVerdictDay (evalPrevWorkingDayVerdict (nominal - 4))
  else unwrapVerdictDay (evalNextWorkingDayVerdict nominal)

/-- Conjunction over supplied evidence. One failed requirement decides the result. Otherwise a
    requirement that was not supplied leaves it open. -/
def allRequirementsMet (checks : List (Option Bool)) : Option Bool :=
  if checks.contains (some false) then some false
  else if checks.contains none then none
  else some true

/-!
## 3. Rule 1 — Payment & Declaration Deadlines with CPF Art. 75 & Art. 155(2) (`Arts. 345(1)–(2), 346(1)–(4)`)
-/

inductive Art345_346PayerRole where
  | authorizedWarehousekeeper
  | registeredConsignee
  | authorizedImporter
  | authorizedGasOrElectricitySupplier
  | selfProducerGasOrElectricity
  | otherExcisePayer
deriving DecidableEq, Repr

inductive Art345_346Situation where
  | ordinaryMonthlyReleaseArt345_1
  | zeroExciseMonthArt346_1
  | gasOrElectricityInvoicingArt345_2_a
  | gasOrElectricityOwnUseArt345_2_a
  | importOutsideSuspensionArt345_2_b
  | releaseArt340_4_to_7Art345_2_c
  | holdingOrProductionArt340_1_bcArt345_2_d
  | distanceSaleReceiptArt417_2Art345_2_e
deriving DecidableEq, Repr

inductive Art345_346Status where
  | computed
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | outsideTemporalScope
  | invalidInput
deriving DecidableEq, Repr

structure Art345_346Facts where
  payerRole : Art345_346PayerRole
  situation : Art345_346Situation
  triggerDay : Day
  returnFiledDay : Option Day
  paymentDay : Option Day
deriving DecidableEq, Repr

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

structure Art345_346Result where
  status : Art345_346Status
  paymentDeadline : Option Day
  paymentTimely : Option Bool
  monthlyDeclarationRequiredArt346_1 : Bool
  declarationDeadline : Option Day
  declarationClearDaysDeadlineArt346_3 : Option Day
  declarationTimely : Option Bool
  annualSettlementDeadlineArt346_4 : Option Day
  cpfArt155_2Dec21PullbackApplied : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Entry into force of Law 227/2015 (`Art. 501`). -/
private def fiscalCodeInForceDay : Day := ymd 2016 1 1

/-- Evaluates `Art. 345(1)–(2)` payment deadlines and `Art. 346(1)–(4)` declaration deadlines. Every nominal
    deadline passes through `CPF Art. 75` and `CPF Art. 155(2)`:
    - Monthly 25th (`345(1)`, `345(2)(a)`, `346(2)`). For November it falls on 25 December and moves to 21 December.
    - Import outside suspension (`345(2)(b)`): due when the import customs declaration is registered (`triggerDay`).
    - `Art. 340(4)–(7)` (`345(2)(c)`): payment within 5 clear days.
    - `Art. 340(1)(b)–(c)` (`345(2)(d)`): payment on the working day after the return is filed.
    - `Art. 417(2)` (`345(2)(e)`): payment on the first working day after receipt.
    - `Art. 346(3)`: return within 5 calendar days of release. The clear-day count of `CPC Art. 181(1)` pt. 2 ends
      one day later, so a return filed only within that later date leaves timeliness open.
    - `Art. 346(1)`: monthly return even for a zero month, except for an authorized importer.
    - `Art. 346(4)`: annual settlement return due 30 April of the following year.
    `computed` means that every applicable deadline was established. -/
def evalArt345PaymentAndArt346DeclarationDeadlines (f : Art345_346Facts) : Art345_346Result :=
  let (y, m, _) := Core.dayToYmd f.triggerDay
  let within5Days : Bool :=
    f.situation == .releaseArt340_4_to_7Art345_2_c ||
    f.situation == .holdingOrProductionArt340_1_bcArt345_2_d
  let monthlyReq : Bool := !within5Days && f.payerRole != .authorizedImporter
  let monthly25 : Day := nominal25OfFollowingMonth f.triggerDay
  let undetermined (st : Art345_346Status) : Art345_346Result :=
    { status := st
      paymentDeadline := none
      paymentTimely := none
      monthlyDeclarationRequiredArt346_1 := monthlyReq
      declarationDeadline := none
      declarationClearDaysDeadlineArt346_3 := none
      declarationTimely := none
      annualSettlementDeadlineArt346_4 := none
      cpfArt155_2Dec21PullbackApplied := false
      missingFacts := [] }
  -- A zero month is identified by any day within it. Every other trigger is a dated event.
  let earliestAct : Day := if f.situation == .zeroExciseMonthArt346_1 then ymd y m 1 else f.triggerDay
  let precedesEvent (d : Option Day) : Bool := d.any (fun x => decide (x < earliestAct))
  if f.triggerDay < fiscalCodeInForceDay then undetermined .outsideTemporalScope
  else if precedesEvent f.returnFiledDay || precedesEvent f.paymentDay then undetermined .invalidInput
  else
    let payable : Bool := f.situation != .zeroExciseMonthArt346_1
    let paymentNominal : Option Day :=
      match f.situation with
      | .ordinaryMonthlyReleaseArt345_1 | .gasOrElectricityInvoicingArt345_2_a
      | .gasOrElectricityOwnUseArt345_2_a => some monthly25
      | .releaseArt340_4_to_7Art345_2_c => some (f.triggerDay + 6)
      | _ => none
    let payDue : Option Day :=
      match f.situation with
      | .zeroExciseMonthArt346_1 => none
      | .importOutsideSuspensionArt345_2_b => some f.triggerDay
      | .holdingOrProductionArt340_1_bcArt345_2_d =>
          f.returnFiledDay.bind fun filed => unwrapVerdictDay (evalNextWorkingDayVerdict (filed + 1))
      | .distanceSaleReceiptArt417_2Art345_2_e => unwrapVerdictDay (evalNextWorkingDayVerdict (f.triggerDay + 1))
      | _ => paymentNominal.bind cpfAdjustedDeadline
    let declNominal : Option Day :=
      if within5Days then some (f.triggerDay + 5) else if monthlyReq then some monthly25 else none
    let declDue : Option Day := declNominal.bind cpfAdjustedDeadline
    let clearDue : Option Day := if within5Days then cpfAdjustedDeadline (f.triggerDay + 6) else none
    let annualDue : Option Day := cpfAdjustedDeadline (ymd (y + 1) 4 30)
    let declTimely : Option Bool :=
      match declDue, f.returnFiledDay with
      | some due, some filed =>
          if filed ≤ due then some true
          else if clearDue.any (fun clear => decide (filed ≤ clear)) then none
          else some false
      | _, _ => none
    let st : Art345_346Status :=
      if f.situation == .holdingOrProductionArt340_1_bcArt345_2_d && f.returnFiledDay.isNone then .needsEvidence
      else if (payable && payDue.isNone) || (declNominal.isSome && declDue.isNone) || annualDue.isNone then
        .outsideHolidayCalendar2025_2032
      else .computed
    { status := st
      paymentDeadline := payDue
      paymentTimely := match payDue, f.paymentDay with | some due, some paid => some (decide (paid ≤ due)) | _, _ => none
      monthlyDeclarationRequiredArt346_1 := monthlyReq
      declarationDeadline := declDue
      declarationClearDaysDeadlineArt346_3 := clearDue
      declarationTimely := declTimely
      annualSettlementDeadlineArt346_4 := annualDue
      cpfArt155_2Dec21PullbackApplied := paymentNominal.any isDec25Day || declNominal.any isDec25Day
      missingFacts :=
        if st == .needsEvidence then
          missingIfNone (.inputFact "f_return_filed_date" []) f.returnFiledDay
        else [] }

/-!
## 4. Rule 2 — Advance Payment Before Dispatch, Orders, Calibrated Vessels & +15°C Fuel Density (`Art. 345(3)–(10)`)
-/

inductive Art345ProductBucket where
  | sparklingWineArt350_1_b
  | otherFermentedExclAnnex1Specials
  | ciderMeadForestFruitExcludedArt345_3
  | intermediateProductsArt352
  | ethylAlcoholArt353_1
  | manufacturedTobaccoArt354_1
  | motorFuelsArt355_3_a_e
  | householdLpgCylinderZeroRated
  | beerOrStillWineOrOtherExcluded
deriving DecidableEq, Repr

inductive Art345DispatchKind where
  | saleDeliveryToBuyer
  | transferToOwnOtherStorageWithoutSale
deriving DecidableEq, Repr

inductive Art345SiteKind where
  | fiscalWarehouse
  | registeredConsigneeLocation
  | otherLocation
deriving DecidableEq, Repr

inductive Art345PayerIdentity where
  | supplierItself
  | buyerInSupplierName
deriving DecidableEq, Repr

inductive Art345AdvanceStatus where
  | dispatchPermitted
  | dispatchConditionsMetInvoiceNonCompliantArt345_9
  | dispatchBlockedMissingAdvanceRequirements
  | advancePaymentNotRequired
  | needsEvidence
  | outsideTemporalScope
  | invalidInput
deriving DecidableEq, Repr

structure Art345AdvanceFacts where
  productBucket : Art345ProductBucket
  siteKind : Art345SiteKind
  dispatchKind : Art345DispatchKind
  dispatchDay : Day
  warehouseFirstAuthorizationDay : Option Day
  warehouseCurrentAuthorizationDay : Option Day
  payerIdentity : Option Art345PayerIdentity
  buyerPaidIntoSupplierTreasuryAccount : Option Bool
  supplierHoldsPaymentProofBeforeDispatch : Option Bool
  buyerOrderExists : Option Bool
  orderUsesAnnex1Unit : Option Bool
  calibratedVesselDelivery : Option Bool
  orderMatchesCalibratedVesselCapacity : Option Bool
  supplierDocHasProductQtyExcise : Option Bool
  supplierDocHasSupplierIdCifTreasuryAccount : Option Bool
  transferNoteHasExcisePaidEndorsement : Option Bool
  exciseShownSeparatelyOnBuyerInvoice : Option Bool
  fuelQuantityExpressedInLitres : Option Bool
  orderedQtyOrActualTempLitres : Option Rat
  orderDensityCorrectionTo15C : Option Rat
  deliveredQtyOrActualTempLitres : Option Rat
  deliveryDensityCorrectionTo15C : Option Rat
  unitExciseRatePerUnitLei : Option Rat
  prepaidDutyAmountLei : Option Rat
deriving DecidableEq, Repr

structure Art345AdvanceResult where
  status : Art345AdvanceStatus
  advancePaymentRequired : Option Bool
  within36CalendarMonthsArt345_3_5 : Option Bool
  orderedNormalizedQtyAt15C : Option Rat
  deliveredNormalizedQtyAt15C : Option Rat
  orderDocumentDutyLei : Option Rat
  actualDeliveredDutyLei : Option Rat
  monthlyReconciliationDiffLei : Option Rat
  reconciliationDeadline : Option Day
  reconciliationDeadlineOutsideHolidayCalendar : Bool
  payerAndTreasuryRuleCompliantArt345_4 : Option Bool
  orderAndDocumentRulesCompliantArt345_5_to_7 : Option Bool
  transferNoteEndorsementCompliantArt345_3_4 : Option Bool
  invoiceSeparateExciseCompliantArt345_9 : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def undeterminedAdvance (st : Art345AdvanceStatus) : Art345AdvanceResult :=
  { status := st
    advancePaymentRequired := none
    within36CalendarMonthsArt345_3_5 := none
    orderedNormalizedQtyAt15C := none
    deliveredNormalizedQtyAt15C := none
    orderDocumentDutyLei := none
    actualDeliveredDutyLei := none
    monthlyReconciliationDiffLei := none
    reconciliationDeadline := none
    reconciliationDeadlineOutsideHolidayCalendar := false
    payerAndTreasuryRuleCompliantArt345_4 := none
    orderAndDocumentRulesCompliantArt345_5_to_7 := none
    transferNoteEndorsementCompliantArt345_3_4 := none
    invoiceSeparateExciseCompliantArt345_9 := none
    missingFacts := [] }

/-- Entry into force of `OUG 123/2024`, which set the wording of `Art. 345(3^4)`, `(4)`, `(5)` and introduced `(3^5)`. -/
private def oug123_2024InForceDay : Day := ymd 2024 10 24

/-- Entry into force of `OUG 13/2026 Art. III` pt. 1, which counts the 36 months from the first authorization. -/
private def oug13_2026InForceDay : Day := ymd 2026 3 31

/-- Last-day-exclusive test of the `Art. 345(3^5)` cohort window. For a warehouse authorized from 1 January 2024
    until `OUG 123/2024` entered into force, the 36 months run from that entry into force (`OUG 123/2024 Art. II`). -/
private def within36MonthsOfAuthorization (authorized dispatch : Day) : Bool :=
  let start := if authorized < oug123_2024InForceDay then oug123_2024InForceDay else authorized
  decide (ymd 2024 1 1 ≤ authorized) && decide (dispatch < addCalendarMonths start 36)

/-- Evaluates `Art. 345(3)–(10)`:
    - Product scope with the Annex 1 exclusions (`3.1.1, 3.1.2, 3.1.3, 3.2.1`) and zero-rated household LPG,
      tobacco at registered consignees (`345(3^2),(3^3)`) and at recently authorized warehouses (`345(3^5)`).
      Before 31 March 2026 the 36 months use the authorization in force; from that date, the first authorization.
    - Sales need payment proof covering the order duty, a permitted payer (`345(4)`), and the order, supplier
      document, unit and vessel conditions (`345(5)–(7)`).
    - Transfers without sale need payment proof and the `"accize platite"` endorsement (`345(3^1),(3^3),(3^4)`).
    - Fuel expressed in litres is corrected to +15°C (`345(8)–(9)`). Fuel ordered in tonnes has no such correction.
    - Once delivered quantities are known, the buyer invoice must show the recalculated excise separately (`345(9)`).
    - Covered sales are reconciled with the monthly return (`345(3),(3^2),(3^5),(10)`). -/
def evalArt345AdvancePaymentAndFuelDensity (f : Art345AdvanceFacts) : Art345AdvanceResult :=
  let negative (v : Option Rat) : Bool := v.any (fun x => decide (x < 0))
  let notPositive (v : Option Rat) : Bool := v.any (fun x => decide (x ≤ 0))
  let afterDispatch (d : Option Day) : Bool := d.any (fun x => decide (f.dispatchDay < x))
  let authorizationsReversed : Bool :=
    match f.warehouseFirstAuthorizationDay, f.warehouseCurrentAuthorizationDay with
    | some first, some current => decide (current < first)
    | _, _ => false
  if f.dispatchDay < oug123_2024InForceDay then undeterminedAdvance .outsideTemporalScope
  else if negative f.orderedQtyOrActualTempLitres || negative f.deliveredQtyOrActualTempLitres ||
      negative f.unitExciseRatePerUnitLei || negative f.prepaidDutyAmountLei ||
      notPositive f.orderDensityCorrectionTo15C || notPositive f.deliveryDensityCorrectionTo15C ||
      afterDispatch f.warehouseFirstAuthorizationDay || afterDispatch f.warehouseCurrentAuthorizationDay ||
      authorizationsReversed then
    undeterminedAdvance .invalidInput
  else
    let isFuel := f.productBucket == .motorFuelsArt355_3_a_e
    let isTobacco := f.productBucket == .manufacturedTobaccoArt354_1
    let isSale := f.dispatchKind == .saleDeliveryToBuyer
    let is345_3Prod : Bool :=
      match f.productBucket with
      | .sparklingWineArt350_1_b | .otherFermentedExclAnnex1Specials
      | .intermediateProductsArt352 | .ethylAlcoholArt353_1 | .motorFuelsArt355_3_a_e => true
      | _ => false
    let within36Opt : Option Bool :=
      if f.siteKind == .fiscalWarehouse && isTobacco then
        (if f.dispatchDay < oug13_2026InForceDay then f.warehouseCurrentAuthorizationDay
         else f.warehouseFirstAuthorizationDay).map (within36MonthsOfAuthorization · f.dispatchDay)
      else none
    let reqAdvOpt : Option Bool :=
      match f.siteKind with
      | .otherLocation => some false
      | .registeredConsigneeLocation => some (is345_3Prod || isTobacco)
      | .fiscalWarehouse => if is345_3Prod then some true else if isTobacco then within36Opt else some false
    let covered := reqAdvOpt == some true
    let normalized (qty density : Option Rat) : Option Rat :=
      if !isFuel then qty
      else match f.fuelQuantityExpressedInLitres with
      | none => none
      | some false => qty
      | some true => match qty, density with | some q, some d => some (q * d) | _, _ => none
    let dutyOn (qty : Option Rat) : Option Rat :=
      match qty, f.unitExciseRatePerUnitLei with | some q, some r => some (q * r) | _, _ => none
    let ordNormOpt := normalized f.orderedQtyOrActualTempLitres f.orderDensityCorrectionTo15C
    let delNormOpt := normalized f.deliveredQtyOrActualTempLitres f.deliveryDensityCorrectionTo15C
    let ordDutyOpt := dutyOn ordNormOpt
    let delDutyOpt := dutyOn delNormOpt
    let paymentCoversDuty : Option Bool :=
      if ordDutyOpt == some 0 then some true
      else allRequirementsMet [
        f.supplierHoldsPaymentProofBeforeDispatch,
        match f.prepaidDutyAmountLei, ordDutyOpt with | some pre, some due => some (decide (due ≤ pre)) | _, _ => none]
    let buyerPays := f.payerIdentity == some .buyerInSupplierName
    let payer4Ok : Option Bool :=
      f.payerIdentity.bind fun
        | .supplierItself => some true
        | .buyerInSupplierName => f.buyerPaidIntoSupplierTreasuryAccount
    let vesselOk : Option Bool :=
      f.calibratedVesselDelivery.bind fun calibrated =>
        if calibrated then f.orderMatchesCalibratedVesselCapacity else some true
    let orderDocOk : Option Bool := allRequirementsMet [
      f.buyerOrderExists, f.orderUsesAnnex1Unit, vesselOk, f.supplierDocHasProductQtyExcise,
      if buyerPays then f.supplierDocHasSupplierIdCifTreasuryAccount else some true]
    let invoiceDue := covered && isFuel && isSale
    let st : Art345AdvanceStatus :=
      match reqAdvOpt with
      | none => .needsEvidence
      | some false => .advancePaymentNotRequired
      | some true =>
          let conditions :=
            if isSale then [paymentCoversDuty, payer4Ok, orderDocOk]
            else [paymentCoversDuty, f.transferNoteHasExcisePaidEndorsement]
          match allRequirementsMet conditions with
          | none => .needsEvidence
          | some false => .dispatchBlockedMissingAdvanceRequirements
          | some true =>
              if !invoiceDue then .dispatchPermitted
              else match f.exciseShownSeparatelyOnBuyerInvoice with
              | some false => .dispatchConditionsMetInvoiceNonCompliantArt345_9
              | some true => .dispatchPermitted
              | none => if f.deliveredQtyOrActualTempLitres.isSome then .needsEvidence else .dispatchPermitted
    let reconciled := covered && isSale
    let reconDue := if reconciled then cpfAdjustedDeadline (nominal25OfFollowingMonth f.dispatchDay) else none
    let missingFacts : List FactKey :=
      if st != .needsEvidence then []
      else if reqAdvOpt.isNone then
        if f.dispatchDay < oug13_2026InForceDay then
          missingIfNone (.inputFact "f_warehouse_current_authorization_date" []) f.warehouseCurrentAuthorizationDay
        else
          missingIfNone (.inputFact "f_warehouse_first_authorization_date" []) f.warehouseFirstAuthorizationDay
      else
        let fuelLitres :=
          if isFuel then
            missingIfNone (.inputFact "f_fuel_quantity_expressed_in_litres" []) f.fuelQuantityExpressedInLitres
          else []
        let orderDutyMissing :=
          if ordDutyOpt.isNone then
            missingIfNone (.inputFact "f_ordered_qty_or_actual_temp_litres" []) f.orderedQtyOrActualTempLitres ++
            missingIfNone (.inputFact "f_unit_excise_rate_per_unit_lei" []) f.unitExciseRatePerUnitLei ++
            (if isFuel && f.fuelQuantityExpressedInLitres != some false then
              missingIfNone (.inputFact "f_order_density_correction_to15_c" []) f.orderDensityCorrectionTo15C
            else [])
          else []
        let prepaidMissing :=
          if ordDutyOpt != some 0 then
            missingIfNone (.inputFact "f_supplier_holds_payment_proof_before_dispatch" [])
              f.supplierHoldsPaymentProofBeforeDispatch ++
            missingIfNone (.inputFact "f_prepaid_duty_amount_lei" []) f.prepaidDutyAmountLei
          else []
        let dispatchMissing :=
          if !isSale then
            missingIfNone (.inputFact "f_transfer_note_has_excise_paid_endorsement" [])
              f.transferNoteHasExcisePaidEndorsement
          else
            missingIfNone (.inputFact "f_payer_identity" []) f.payerIdentity ++
            missingIfNone (.inputFact "f_buyer_order_exists" []) f.buyerOrderExists ++
            missingIfNone (.inputFact "f_order_uses_annex1_unit" []) f.orderUsesAnnex1Unit ++
            missingIfNone (.inputFact "f_calibrated_vessel_delivery" []) f.calibratedVesselDelivery ++
            (if f.payerIdentity != some .supplierItself then
              missingIfNone (.inputFact "f_buyer_paid_into_supplier_treasury_account" [])
                f.buyerPaidIntoSupplierTreasuryAccount ++
              missingIfNone (.inputFact "f_supplier_doc_has_supplier_id_cif_treasury_account" [])
                f.supplierDocHasSupplierIdCifTreasuryAccount
            else []) ++
            (if f.calibratedVesselDelivery == some true then
              missingIfNone (.inputFact "f_order_matches_calibrated_vessel_capacity" [])
                f.orderMatchesCalibratedVesselCapacity
            else []) ++
            missingIfNone (.inputFact "f_supplier_doc_has_product_qty_excise" [])
              f.supplierDocHasProductQtyExcise ++
            (if isFuel && f.deliveredQtyOrActualTempLitres.isSome then
              missingIfNone (.inputFact "f_excise_shown_separately_on_buyer_invoice" [])
                f.exciseShownSeparatelyOnBuyerInvoice
            else [])
        (fuelLitres ++ orderDutyMissing ++ prepaidMissing ++ dispatchMissing).eraseDups
    { status := st
      advancePaymentRequired := reqAdvOpt
      within36CalendarMonthsArt345_3_5 := within36Opt
      orderedNormalizedQtyAt15C := ordNormOpt
      deliveredNormalizedQtyAt15C := delNormOpt
      orderDocumentDutyLei := ordDutyOpt
      actualDeliveredDutyLei := delDutyOpt
      monthlyReconciliationDiffLei :=
        match reconciled, delDutyOpt, f.prepaidDutyAmountLei with
        | true, some actual, some prepaid => some (actual - prepaid)
        | _, _, _ => none
      reconciliationDeadline := reconDue
      reconciliationDeadlineOutsideHolidayCalendar := reconciled && reconDue.isNone
      payerAndTreasuryRuleCompliantArt345_4 := if covered && isSale then payer4Ok else none
      orderAndDocumentRulesCompliantArt345_5_to_7 := if covered && isSale then orderDocOk else none
      transferNoteEndorsementCompliantArt345_3_4 :=
        if covered && !isSale then f.transferNoteHasExcisePaidEndorsement else none
      invoiceSeparateExciseCompliantArt345_9 := if invoiceDue then f.exciseShownSeparatelyOnBuyerInvoice else none
      missingFacts := missingFacts }

/-!
## 5. Rule 3 — Fiscal Provenance & Transport Documents Outside Tax Warehouse (`Art. 347` + HG 1/2016 pct. 7)
-/

inductive Art347Scenario where
  | warehouseReleaseToClient
  | warehouseTransferToOwnStorage
  | registeredConsigneeDeliveryToClient
  | registeredConsigneeTransferToOwnStorage
  | dutySuspendedMovementFromRO
  | dutyPaidIntraEuCommercialMovement
deriving DecidableEq, Repr

inductive Art347InvoiceExciseStatement where
  | distinctExcisePerProduct
  | exemptOrExceptedMention
  | exciseChargedMention
  | noExciseStatement
deriving DecidableEq, Repr

inductive Art347RequiredDocKind where
  | invoiceWithExciseCodeAndExciseStatementPlusDeliveryNoteWithExciseValue
  | deliveryNoteWithExciseValueAndLaterInvoiceExciseCharged
  | invoiceWithExciseCodePlusDeliveryNoteExciseCharged
  | deliveryNoteExciseCharged
  | printedEadOrArcCode
  | invoiceAndSimplifiedEsad
deriving DecidableEq, Repr

inductive Art347Status where
  | compliant
  | nonCompliantMissingDocumentOrEndorsement
  | needsEvidence
deriving DecidableEq, Repr

structure Art347Facts where
  scenario : Art347Scenario
  goodsAreCigarettes : Option Bool
  hasTransportDocWithMandatoryEndorsement : Option Bool
  laterClientInvoiceIssued : Option Bool
  hasArt319Invoice : Option Bool
  invoiceHasExciseCode : Option Bool
  invoiceExciseStatement : Option Art347InvoiceExciseStatement
  invoiceHasCigaretteDeclaredPrice : Option Bool
deriving DecidableEq, Repr

structure Art347Result where
  status : Art347Status
  requiredDocKind : Art347RequiredDocKind
  provenanceCompliant : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 347` & `HG 1/2016 pct. 7` provenance documents for excisable goods transported or held
    outside a tax warehouse:
    - Warehouse release to a client (`7(1)–(4)(b),(6)`): invoice with excise code and either the distinct excise,
      the exempt mention or `"accize percepute"`, plus a delivery note showing the excise value.
    - Warehouse transfer to own premises (`7(4)(a),(6)`): delivery note showing the excise value. An invoice issued
      later to a client must carry `"accize percepute"`.
    - Registered consignee delivery to a client (`7(1),(5)(b)`): invoice with excise code plus the endorsed delivery note.
    - Registered consignee transfer to own storage (`7(5)(a)`): the endorsed delivery note only.
    - Cigarette invoices on release for consumption also state the declared retail price (`7(3)`). -/
def evalArt347FiscalProvenanceDocuments (f : Art347Facts) : Art347Result :=
  let transport := f.hasTransportDocWithMandatoryEndorsement
  let declaredPrice : Option Bool :=
    f.goodsAreCigarettes.bind fun cigarettes => if cigarettes then f.invoiceHasCigaretteDeclaredPrice else some true
  let codedInvoice := [f.hasArt319Invoice, f.invoiceHasExciseCode, declaredPrice]
  let (required, checks) : Art347RequiredDocKind × List (Option Bool) :=
    match f.scenario with
    | .warehouseReleaseToClient =>
        (.invoiceWithExciseCodeAndExciseStatementPlusDeliveryNoteWithExciseValue,
          transport :: f.invoiceExciseStatement.map (· != .noExciseStatement) :: codedInvoice)
    | .warehouseTransferToOwnStorage =>
        (.deliveryNoteWithExciseValueAndLaterInvoiceExciseCharged,
          match f.laterClientInvoiceIssued with
          | none => [transport, none]
          | some false => [transport]
          | some true => transport :: f.invoiceExciseStatement.map (· == .exciseChargedMention) :: codedInvoice)
    | .registeredConsigneeDeliveryToClient =>
        (.invoiceWithExciseCodePlusDeliveryNoteExciseCharged, transport :: codedInvoice)
    | .registeredConsigneeTransferToOwnStorage => (.deliveryNoteExciseCharged, [transport])
    | .dutySuspendedMovementFromRO => (.printedEadOrArcCode, [transport])
    | .dutyPaidIntraEuCommercialMovement => (.invoiceAndSimplifiedEsad, [transport, f.hasArt319Invoice])
  let ok := allRequirementsMet checks
  let st : Art347Status := match ok with
    | some true => .compliant
    | some false => .nonCompliantMissingDocumentOrEndorsement
    | none => .needsEvidence
  let missingFacts : List FactKey :=
    if st != .needsEvidence then []
    else
      let codedMissing :=
        missingIfNone (.inputFact "f_has_art319_invoice" []) f.hasArt319Invoice ++
        missingIfNone (.inputFact "f_invoice_has_excise_code" []) f.invoiceHasExciseCode ++
        missingIfNone (.inputFact "f_goods_are_cigarettes" []) f.goodsAreCigarettes ++
        (if f.goodsAreCigarettes == some true then
          missingIfNone (.inputFact "f_invoice_has_cigarette_declared_price" []) f.invoiceHasCigaretteDeclaredPrice
        else [])
      let scenMissing :=
        match f.scenario with
        | .warehouseReleaseToClient =>
            codedMissing ++ missingIfNone (.inputFact "f_invoice_excise_statement" []) f.invoiceExciseStatement
        | .warehouseTransferToOwnStorage =>
            missingIfNone (.inputFact "f_later_client_invoice_issued" []) f.laterClientInvoiceIssued ++
            (if f.laterClientInvoiceIssued == some true then
              codedMissing ++ missingIfNone (.inputFact "f_invoice_excise_statement" []) f.invoiceExciseStatement
            else [])
        | .registeredConsigneeDeliveryToClient => codedMissing
        | .dutyPaidIntraEuCommercialMovement =>
            missingIfNone (.inputFact "f_has_art319_invoice" []) f.hasArt319Invoice
        | _ => []
      (scenMissing ++
        missingIfNone (.inputFact "f_has_transport_doc_with_mandatory_endorsement" [])
          f.hasTransportDocWithMandatoryEndorsement).eraseDups
  { status := st
    requiredDocKind := required
    provenanceCompliant := ok
    missingFacts := missingFacts }

/-!
## 6. Rule 4 — Excise Guarantees, High-Risk 120% & 5-Day/30-Day Extension, Owner/Dual Roles & Annual Review (`Art. 348(1)–(8)` + HG pct. 8)
-/

inductive Art348OperatorRole where
  | fiscalWarehouseProduction
  | fiscalWarehouseStorage
  | warehousekeeperAlsoRegisteredConsignor
  | registeredConsigneeRegular
  | registeredConsigneeOccasional
  | registeredConsignor
  | authorizedImporter
deriving DecidableEq, Repr

inductive Art348ProductGroupCap where
  | alcoholAndBeveragesCap9_476M
  | manufacturedTobaccoCap47_380M
  | energyProductsCap71_070M
deriving DecidableEq, Repr

inductive Art348GuaranteeForm where
  | treasuryCashDepositArt348_1_a
  | euEeaBankOrInsurerAuthorizedInROArt348_1_b
  | nonQualifyingFormOrIssuer
deriving DecidableEq, Repr

inductive Art348GuaranteeProvider where
  | operatorItselfArt348_1
  | goodsOwnerAloneArt348_3
  | jointOwnerAndOperatorArt348_3
deriving DecidableEq, Repr

inductive Art348Status where
  | evaluated
  | invalidGuaranteeFormOrIssuer
  | providerNotAcceptedArt348_3
  | needsEvidence
  | outsideTemporalScope
  | invalidInput
deriving DecidableEq, Repr

inductive Art348HighRiskRelease where
  | notHighRiskRegime
  | permittedAfterAnafVerification
  | notPermittedObligationsUnmet
  | anafVerificationNotSupplied
deriving DecidableEq, Repr

structure Art348GuaranteeFacts where
  asOfDay : Day
  operatorRole : Art348OperatorRole
  productGroupCap : Art348ProductGroupCap
  guaranteeForm : Art348GuaranteeForm
  guaranteeProvider : Art348GuaranteeProvider
  ownerProviderAcceptedUnderNorms : Option Bool
  isHighFiscalRisk : Bool
  annualOrMovementExciseBaseLei : Option Rat
  nonOwnWarehouseSuspendedExciseLei : Option Rat
  productionFloorCategory : Option RoFiscal.Articles.TitleVIII.ProductionGuaranteeCategory
  storageAnnualizedQuarterlyLimitExciseLei : Option Rat
  cleanConsecutiveMonths : Option Nat
  reductionDecisionInForce : Option Bool
  intendedReceiptOrShipmentExciseLei : Option Rat
  criminalIndicationsFound : Option Bool
  evaluatedPrejudiceLei : Option Rat
  anafAllObligationsVerifiedForRelease : Option Bool
  anafTaxArrearsDaysOverdue : Option Nat
  businessVolumeOrExciseChanged : Option Bool
  annualReviewDeclarationFiledDay : Option Day
deriving DecidableEq, Repr

structure Art348GuaranteeResult where
  status : Art348Status
  guaranteeFormValidArt348_1 : Bool
  providerAcceptedArt348_1_or_3 : Option Bool
  validThroughoutEuArt348_5 : Option Bool
  highRiskRegimeActive : Bool
  requiredGuaranteeLei : Option Rat
  statutoryMinimumLei : Option Rat
  dualConsignorAddOnLei : Option Rat
  highRiskReleaseArt348_1_2_or_1_5 : Art348HighRiskRelease
  autoExtendsOverAnafArrears : Option Bool
  arrearsThresholdDays : Nat
  annualReviewDeadlineHgPct8_30 : Option Day
  annualReviewDeadlineOutsideHolidayCalendar : Bool
  annualReviewDeclarationTimely : Option Bool
  annualReviewUpdateRequiredArt348_8 : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Maximum warehousekeeper guarantee by product group (`HG 1/2016 pct. 8(14)`). -/
private def maxCapForGroup : Art348ProductGroupCap → Rat
  | .alcoholAndBeveragesCap9_476M => 9476027
  | .manufacturedTobaccoCap47_380M => 47380137
  | .energyProductsCap71_070M => 71070206

/-- Latest change to the calculation rules of `HG 1/2016 pct. 8` (`HG 451/2024`). Later amendments only
    reassign the competent authority. -/
private def guaranteeNormsInForceDay : Day := ymd 2024 4 30

/-- Applies the 50% or 75% reduction only where the reduction decision of `HG 1/2016 pct. 8(39)–(40)` is in force. -/
private def approvedReductionMultiplier (cleanMonths : Option Nat) (decision : Option Bool) : Option Rat :=
  cleanMonths.bind fun months =>
    if months < 24 then some 1
    else decision.map fun approved => if approved then RoFiscal.Articles.TitleVIII.guaranteeComplianceMultiplier months else 1

/-- Statutory minimum of a warehousekeeper's guarantee. Production uses the `HG 1/2016 pct. 8(9)` category and
    storage uses 6% of the excise on the annualized quarterly limits (`8(11)`). Holding both adds the two minimums
    within the maximum (`8(13)`). The minimum of the operator's own role must be supplied. -/
private def warehouseMinimum (role : Art348OperatorRole) (cap : Rat)
    (production : Option RoFiscal.Articles.TitleVIII.ProductionGuaranteeCategory) (storageLimitExcise : Option Rat) : Option Rat :=
  let productionMin := production.map RoFiscal.Articles.TitleVIII.minProductionGuaranteeLei
  let storageMin := storageLimitExcise.map (· * ((6 : Rat) / 100))
  let ownRoleSupplied : Bool :=
    match role with
    | .fiscalWarehouseProduction => productionMin.isSome
    | .fiscalWarehouseStorage => storageMin.isSome
    | _ => productionMin.isSome || storageMin.isSome
  if ownRoleSupplied then some (RatUtil.minRat (productionMin.getD 0 + storageMin.getD 0) cap) else none

/-- Warehousekeeper guarantee: the computed amount, never below the statutory minimum (`HG 1/2016 pct. 8(9),(11),(39^1)`). -/
def warehouseGuaranteeWithMinimum (amount minimum : Rat) : Rat := RatUtil.maxRat amount minimum

/-- Evaluates `Art. 348(1)–(8)` and `HG 1/2016 pct. 8`:
    - Security form and issuer (`348(1)(a)–(b)`), owner or joint provider (`348(3)`) and EU-wide validity (`348(5)`).
    - Standard 6% guarantee, capped (`8(14)`), reduced only under a decision in force (`8(39)–(40)`) and never below the
      warehouse minimum (`8(9),(11),(39^1)`). An occasional consignee guarantees the full excise of the movement (`8(21)`).
    - A warehousekeeper who is also a registered consignor adds 6% for suspended shipments to locations other than its
      own warehouses (`348(7)`, `8(19)`).
    - High fiscal risk: 120% of the intended quantity, topped up to the evaluated prejudice (`348(1^1),(1^4)`). The
      warehouse minimum and the consignor part continue to apply. Active from 1 February 2025 for consignees and from
      31 March 2026 for warehousekeepers.
    - Release of a high-risk guarantee only after ANAF verification (`348(1^2),(1^5)`).
    - Automatic extension above 5 or 30 overdue days (`348(1^3),(1^6),(2)`).
    - Review declaration for the activity year of `asOfDay`, due 15 January of the next year (`348(8)`, `8(30)`). -/
def evalArt348ExciseGuarantees (f : Art348GuaranteeFacts) : Art348GuaranteeResult :=
  let negative (v : Option Rat) : Bool := v.any (fun x => decide (x < 0))
  let (y, _, _) := Core.dayToYmd f.asOfDay
  let isWhRole :=
    f.operatorRole == .fiscalWarehouseProduction ||
    f.operatorRole == .fiscalWarehouseStorage ||
    f.operatorRole == .warehousekeeperAlsoRegisteredConsignor
  let isConsigneeRole :=
    f.operatorRole == .registeredConsigneeRegular || f.operatorRole == .registeredConsigneeOccasional
  let isDual := f.operatorRole == .warehousekeeperAlsoRegisteredConsignor
  let highRiskActive : Bool :=
    f.isHighFiscalRisk && (
      (isConsigneeRole && decide (ymd 2025 2 1 ≤ f.asOfDay)) ||
      (isWhRole && decide (ymd 2026 3 31 ≤ f.asOfDay)))
  let threshDays : Nat := if highRiskActive then 5 else 30
  let release : Art348HighRiskRelease :=
    if !highRiskActive then .notHighRiskRegime
    else match f.anafAllObligationsVerifiedForRelease with
    | none => .anafVerificationNotSupplied
    | some true => .permittedAfterAnafVerification
    | some false => .notPermittedObligationsUnmet
  let undetermined (st : Art348Status) : Art348GuaranteeResult :=
    { status := st
      guaranteeFormValidArt348_1 := f.guaranteeForm != .nonQualifyingFormOrIssuer
      providerAcceptedArt348_1_or_3 := none
      validThroughoutEuArt348_5 := none
      highRiskRegimeActive := highRiskActive
      requiredGuaranteeLei := none
      statutoryMinimumLei := none
      dualConsignorAddOnLei := none
      highRiskReleaseArt348_1_2_or_1_5 := release
      autoExtendsOverAnafArrears := none
      arrearsThresholdDays := threshDays
      annualReviewDeadlineHgPct8_30 := none
      annualReviewDeadlineOutsideHolidayCalendar := false
      annualReviewDeclarationTimely := none
      annualReviewUpdateRequiredArt348_8 := none
      missingFacts := [] }
  let cap := maxCapForGroup f.productGroupCap
  let categoryOutsideGroup : Bool := f.productionFloorCategory.any (fun c => RoFiscal.Articles.TitleVIII.maxWarehouseGuaranteeLei c != cap)
  let reviewFiledTooEarly : Bool := f.annualReviewDeclarationFiledDay.any (fun d => decide (d < ymd (y + 1) 1 1))
  if f.asOfDay < guaranteeNormsInForceDay then undetermined .outsideTemporalScope
  else if negative f.annualOrMovementExciseBaseLei || negative f.nonOwnWarehouseSuspendedExciseLei ||
      negative f.storageAnnualizedQuarterlyLimitExciseLei || negative f.intendedReceiptOrShipmentExciseLei ||
      negative f.evaluatedPrejudiceLei || categoryOutsideGroup || reviewFiledTooEarly then
    undetermined .invalidInput
  else
    let formOk := f.guaranteeForm != .nonQualifyingFormOrIssuer
    let providerOk : Option Bool :=
      if f.guaranteeProvider == .operatorItselfArt348_1 then some true else f.ownerProviderAcceptedUnderNorms
    let mult := approvedReductionMultiplier f.cleanConsecutiveMonths f.reductionDecisionInForce
    let sixPct (base : Option Rat) : Option Rat := base.map (· * ((6 : Rat) / 100))
    let reduced (amount : Option Rat) : Option Rat :=
      match amount, mult with | some a, some r => some (a * r) | _, _ => none
    let minimum : Option Rat :=
      if isWhRole then
        warehouseMinimum f.operatorRole cap f.productionFloorCategory f.storageAnnualizedQuarterlyLimitExciseLei
      else none
    let addOn : Option Rat := if isDual then reduced (sixPct f.nonOwnWarehouseSuspendedExciseLei) else none
    -- The warehouse minimum and the registered-consignor part apply to every warehousekeeper guarantee.
    let asWarehousekeeper (amount : Option Rat) : Option Rat :=
      match amount, minimum, (if isDual then addOn else some 0) with
      | some a, some low, some extra => some (warehouseGuaranteeWithMinimum a low + extra)
      | _, _, _ => none
    let required : Option Rat :=
      if highRiskActive then
        let plan120 := f.intendedReceiptOrShipmentExciseLei.map (· * ((120 : Rat) / 100))
        match (if isWhRole then asWarehousekeeper plan120 else plan120), f.criminalIndicationsFound with
        | some amount, some true => f.evaluatedPrejudiceLei.map (RatUtil.maxRat amount)
        | some amount, some false => some amount
        | _, _ => none
      else match f.operatorRole with
      | .registeredConsigneeOccasional => f.annualOrMovementExciseBaseLei
      | .registeredConsigneeRegular | .registeredConsignor | .authorizedImporter =>
          reduced (sixPct f.annualOrMovementExciseBaseLei)
      | _ => asWarehousekeeper (reduced ((sixPct f.annualOrMovementExciseBaseLei).map (RatUtil.minRat · cap)))
    let reviewDue := cpfAdjustedDeadline (ymd (y + 1) 1 15)
    let st : Art348Status :=
      if !formOk then .invalidGuaranteeFormOrIssuer
      else match providerOk, required with
      | some false, _ => .providerNotAcceptedArt348_3
      | some true, some _ => .evaluated
      | _, _ => .needsEvidence
    let missingFacts : List FactKey :=
      if st != .needsEvidence then []
      else
        let provMissing :=
          if f.guaranteeProvider != .operatorItselfArt348_1 then
            missingIfNone (.inputFact "f_owner_provider_accepted_under_norms" []) f.ownerProviderAcceptedUnderNorms
          else []
        let reqMissing :=
          if required.isNone then
            let baseMissing :=
              if highRiskActive then
                missingIfNone (.inputFact "f_intended_receipt_or_shipment_excise_lei" [])
                  f.intendedReceiptOrShipmentExciseLei ++
                missingIfNone (.inputFact "f_criminal_indications_found" []) f.criminalIndicationsFound ++
                (if f.criminalIndicationsFound == some true then
                  missingIfNone (.inputFact "f_evaluated_prejudice_lei" []) f.evaluatedPrejudiceLei
                else [])
              else
                missingIfNone (.inputFact "f_annual_or_movement_excise_base_lei" []) f.annualOrMovementExciseBaseLei
            let minMissing :=
              if isWhRole && minimum.isNone then
                (if f.operatorRole != .fiscalWarehouseStorage then
                  missingIfNone (.inputFact "f_production_floor_category" []) f.productionFloorCategory
                else []) ++
                (if f.operatorRole != .fiscalWarehouseProduction then
                  missingIfNone (.inputFact "f_storage_annualized_quarterly_limit_excise_lei" [])
                    f.storageAnnualizedQuarterlyLimitExciseLei
                else [])
              else []
            let dualMissing :=
              if isDual then
                missingIfNone (.inputFact "f_non_own_warehouse_suspended_excise_lei" [])
                  f.nonOwnWarehouseSuspendedExciseLei
              else []
            let cleanMissing :=
              if isDual || (!highRiskActive && f.operatorRole != .registeredConsigneeOccasional) then
                missingIfNone (.inputFact "f_clean_consecutive_months" []) f.cleanConsecutiveMonths ++
                (if f.cleanConsecutiveMonths.getD 0 ≥ 24 then
                  missingIfNone (.inputFact "f_reduction_decision_in_force" []) f.reductionDecisionInForce
                else [])
              else []
            baseMissing ++ minMissing ++ dualMissing ++ cleanMissing
          else []
        (provMissing ++ reqMissing).eraseDups
    { status := st
      guaranteeFormValidArt348_1 := formOk
      providerAcceptedArt348_1_or_3 := providerOk
      validThroughoutEuArt348_5 := allRequirementsMet [some formOk, providerOk]
      highRiskRegimeActive := highRiskActive
      requiredGuaranteeLei := required
      statutoryMinimumLei := minimum
      dualConsignorAddOnLei := addOn
      highRiskReleaseArt348_1_2_or_1_5 := release
      autoExtendsOverAnafArrears := f.anafTaxArrearsDaysOverdue.map (fun d => decide (threshDays < d))
      arrearsThresholdDays := threshDays
      annualReviewDeadlineHgPct8_30 := reviewDue
      annualReviewDeadlineOutsideHolidayCalendar := reviewDue.isNone
      annualReviewDeclarationTimely :=
        match f.annualReviewDeclarationFiledDay, reviewDue with
        | some filed, some due => some (decide (filed ≤ due))
        | _, _ => none
      annualReviewUpdateRequiredArt348_8 := f.businessVolumeOrExciseChanged
      missingFacts := missingFacts }

/-!
## 7. Kernel-Verified Universal and Boundary Theorems
-/

/-- A failed requirement is never masked by the other evidence, supplied or not. -/
theorem allRequirementsMet_failed (checks : List (Option Bool)) (h : some false ∈ checks) :
    allRequirementsMet checks = some false := by
  simp [allRequirementsMet, h]

/-- A positive answer requires every requirement to have been supplied. -/
theorem allRequirementsMet_complete (checks : List (Option Bool)) (h : allRequirementsMet checks = some true) :
    none ∉ checks := by
  unfold allRequirementsMet at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simpa using ‹¬checks.contains none = true›

/-- The warehousekeeper guarantee is never below its statutory minimum, whatever the approved reduction. -/
theorem warehouseGuarantee_ge_minimum (amount minimum : Rat) :
    minimum ≤ warehouseGuaranteeWithMinimum amount minimum := by
  unfold warehouseGuaranteeWithMinimum RatUtil.maxRat
  split
  · exact Rat.le_refl
  · grind

theorem art345_1_november_2026_pulls_back_to_dec_21 :
    let r := evalArt345PaymentAndArt346DeclarationDeadlines {
      payerRole := .authorizedWarehousekeeper
      situation := .ordinaryMonthlyReleaseArt345_1
      triggerDay := ymd 2026 11 10
      returnFiledDay := none
      paymentDay := none }
    r.paymentDeadline = some (ymd 2026 12 21) ∧ r.cpfArt155_2Dec21PullbackApplied = true := by
  decide +kernel

/-- `Art. 346(4)`: 30 April 2028 is a Sunday followed by the 1 May holiday. -/
theorem art346_4_settlement_rolls_over_weekend_and_labour_day :
    (evalArt345PaymentAndArt346DeclarationDeadlines {
      payerRole := .authorizedWarehousekeeper
      situation := .ordinaryMonthlyReleaseArt345_1
      triggerDay := ymd 2027 5 10
      returnFiledDay := none
      paymentDay := none
    }).annualSettlementDeadlineArt346_4 = some (ymd 2028 5 2) := by
  decide +kernel

theorem art345_3_5_exact_36_calendar_months :
    addCalendarMonths (ymd 2024 1 15) 36 = ymd 2027 1 15 ∧
    addCalendarMonths (ymd 2024 2 29) 36 = ymd 2027 2 28 := by
  decide +kernel

/-- `OUG 123/2024 Art. II`: the clock of a warehouse authorized in January 2024 starts on 24 October 2024. -/
theorem art345_3_5_transitional_cohort_boundary :
    within36MonthsOfAuthorization (ymd 2024 1 15) (ymd 2027 10 23) = true ∧
    within36MonthsOfAuthorization (ymd 2024 1 15) (ymd 2027 10 24) = false ∧
    within36MonthsOfAuthorization (ymd 2024 12 10) (ymd 2027 12 9) = true ∧
    within36MonthsOfAuthorization (ymd 2024 12 10) (ymd 2027 12 10) = false ∧
    within36MonthsOfAuthorization (ymd 2023 12 31) (ymd 2026 6 1) = false := by
  decide +kernel

theorem art348_high_risk_warehouse_keeps_statutory_minimum_and_5_day_threshold :
    let r := evalArt348ExciseGuarantees {
      asOfDay := ymd 2026 5 1
      operatorRole := .fiscalWarehouseProduction
      productGroupCap := .energyProductsCap71_070M
      guaranteeForm := .treasuryCashDepositArt348_1_a
      guaranteeProvider := .operatorItselfArt348_1
      ownerProviderAcceptedUnderNorms := none
      isHighFiscalRisk := true
      annualOrMovementExciseBaseLei := none
      nonOwnWarehouseSuspendedExciseLei := none
      productionFloorCategory := some .energyNonLpgOver40kTonnes
      storageAnnualizedQuarterlyLimitExciseLei := none
      cleanConsecutiveMonths := none
      reductionDecisionInForce := none
      intendedReceiptOrShipmentExciseLei := some 100000
      criminalIndicationsFound := some false
      evaluatedPrejudiceLei := none
      anafAllObligationsVerifiedForRelease := some false
      anafTaxArrearsDaysOverdue := some 6
      businessVolumeOrExciseChanged := none
      annualReviewDeclarationFiledDay := none }
    r.requiredGuaranteeLei = some 9476027 ∧ r.autoExtendsOverAnafArrears = some true ∧
      r.highRiskReleaseArt348_1_2_or_1_5 = .notPermittedObligationsUnmet := by
  decide +kernel

theorem art345_348_missing_facts_branches :
    (evalArt345PaymentAndArt346DeclarationDeadlines {
      payerRole := .otherExcisePayer
      situation := .holdingOrProductionArt340_1_bcArt345_2_d
      triggerDay := ymd 2026 5 10
      returnFiledDay := none
      paymentDay := none
    }).missingFacts = [.inputFact "f_return_filed_date" []] ∧
    (evalArt347FiscalProvenanceDocuments {
      scenario := .dutyPaidIntraEuCommercialMovement
      goodsAreCigarettes := none
      hasTransportDocWithMandatoryEndorsement := none
      laterClientInvoiceIssued := none
      hasArt319Invoice := none
      invoiceHasExciseCode := none
      invoiceExciseStatement := none
      invoiceHasCigaretteDeclaredPrice := none
    }).missingFacts = [
      .inputFact "f_has_art319_invoice" [],
      .inputFact "f_has_transport_doc_with_mandatory_endorsement" []
    ] := by
  decide +kernel

end RoFiscal.Articles.Art345_348
