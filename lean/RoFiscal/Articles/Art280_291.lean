-- ABOUTME: Verified formalization of Fiscal Code Title VII Chapters VI-VIII (Arts. 280-282, 284, 286-291: VAT chargeable event, exigibility, cash accounting, taxable base, adjustments, FX, and 21%/11% rates).
-- ABOUTME: Pins all 56 active T08 corpus leaves from the 10 Dec 2026 snapshot, integrates CPF Arts. 75 & 155(2) deadlines and HG 1/2016 Title VII pct. 23-39, and proves core statutory invariants in Lean 4's kernel.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T08
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Vat

namespace RoFiscal.Articles.Art280_291

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict evalPrevWorkingDayVerdict roHolidaysFullSpan)

/-! ## 1. Corpus Source Pins (10 Dec 2026 Snapshot — All 56 Active Leaves of Arts. 280–282, 284, 286–291) -/

private def art280_291SourcePins : List Cite := [
  { art := 28000, para := 100,  textSha := 0xcaac077c7667c27ab8a1babd202eb3f8d9230e951b3570b37efee621cc3f5e48 }, -- 280(1)
  { art := 28000, para := 200,  textSha := 0x2f2e0153788436da78f458c2b0ab47044866a97da29943f614435bbf5d8254e1 }, -- 280(2)
  { art := 28000, para := 300,  textSha := 0x582110cb03b6bb31d4361170199bdd1f9d75d58aa14ca382ee22edcebee1bf1e }, -- 280(3)
  { art := 28000, para := 400,  textSha := 0x6b6c9b201e7e7c135bf85f629f9d93dc264bb3a13aa0592f2612e8cda7be3894 }, -- 280(4)
  { art := 28000, para := 500,  textSha := 0x5c60ea8c4642beb4eb22f5a4c6a839daf4c923ef4e878062043aae31d8e87f82 }, -- 280(5)
  { art := 28000, para := 600,  textSha := 0xf3fdddbf3c7590ae8f8180b7a31c0ad05d72d615863c8ed843106bad3112a9a8 }, -- 280(6)
  { art := 28000, para := 700,  textSha := 0x77607ffbed7c29cddcc4b7084c619be095f66aa811d0e8b608ef397df9cb6541 }, -- 280(7)
  { art := 28100, para := 100,  textSha := 0x3c389406b00bcfb3a1b9042d0a53f87da1c0a52029cc88da82984cb37af90743 }, -- 281(1)
  { art := 28100, para := 200,  textSha := 0xf9724ed5156bea16ffc054f274ab510f81856d455673a5496c8be8cea0df9728 }, -- 281(2)
  { art := 28100, para := 300,  textSha := 0x93d44707db83c05ea174bbf10dafe21c4b90c7ebe2646d82960aa2c775627718 }, -- 281(3)
  { art := 28100, para := 400,  textSha := 0x8449210dc8f3a3f676e542e21e683be9da9b92bdb31bc6d6e97e96cdb1ff46b2 }, -- 281(4)
  { art := 28100, para := 500,  textSha := 0xc1464d0c446c3acc7af0e60b82b2ec93d5797a64a09b94ff68c16973f1272df4 }, -- 281(5)
  { art := 28100, para := 600,  textSha := 0x1b7fbd118fd56a425f703e16862f51f89c11c0cfd56779c201f86214729318c4 }, -- 281(6)
  { art := 28100, para := 700,  textSha := 0xdac09a2b41e2efa63f83de92b645cc2ca07e6e22c725b06cd6de5b25906c34d0 }, -- 281(7)
  { art := 28100, para := 800,  textSha := 0x7afbf3680471b4b329c03d3bef5449367c938c927a9bece32dce3a9bc53058e2 }, -- 281(8)
  { art := 28100, para := 1000, textSha := 0xdf2e34f145a5c5c31447788674838510327aba6e7be7d8fe4ff2a995f88e2bb8 }, -- 281(10)
  { art := 28100, para := 1100, textSha := 0x81191dd77a63b2c4d938c3f4b9bfe02996f5ffe5005fa5e54ada7048e3ee8fee }, -- 281(11)
  { art := 28100, para := 1200, textSha := 0x8e5813955e2e5176557daafaca1af832fbfd09cf189c543d878500a9198eef90 }, -- 281(12)
  { art := 28200, para := 100,  textSha := 0x3a8b1aaae09cc8bdca8732802305a1799b125a4d94537f95928f7ab59ce90697 }, -- 282(1)
  { art := 28200, para := 200,  textSha := 0x52bca0996e40568e912d6becfabfb9fd99b8ad4a9bff0e6a1a6a140abb12e7ed }, -- 282(2)
  { art := 28200, para := 300,  textSha := 0x2f61e382785aaa607a1369902f61d7fefd92ecebfbceae2eade67f51e828134f }, -- 282(3)
  { art := 28200, para := 301,  textSha := 0x24a236cc74860ad7d0b3a3dfc846b827ce5adfba2b3d7d4a09a63f5c5e19cb60 }, -- 282(3^1)
  { art := 28200, para := 400,  textSha := 0x4309bd6b1902d6ee8294d12b8002bec1632fa44181519efdedba2cff50b0813f }, -- 282(4)
  { art := 28200, para := 500,  textSha := 0xaef322ed7279de4343019044ea1c2e795007c0f187f1a2158079c42c15f41807 }, -- 282(5)
  { art := 28200, para := 600,  textSha := 0x8ba7522081a1822302237dc8c65bb89d7c7768b52292659700972a023c802ac5 }, -- 282(6)
  { art := 28200, para := 700,  textSha := 0x6ba960309eb64de59e652aa0a9491069a9b69daa2f46751a94ca5288e5682250 }, -- 282(7)
  { art := 28200, para := 800,  textSha := 0x2da5893d46bf0af88039b106b28fad1808ae366d73ade7787bfed51a023b3b59 }, -- 282(8)
  { art := 28200, para := 900,  textSha := 0x3c8cc6479cc2a38c02c23508ea7a20a2c6feb7f47bc619fcd767931d72e830c6 }, -- 282(9)
  { art := 28200, para := 1000, textSha := 0x69f5d9e29f0a61ea9d274fe58942897cfeb1b230627344bc2478152908f58cc5 }, -- 282(10)
  { art := 28200, para := 1100, textSha := 0x641b6e413de3f57e69e59c741a7e33da8a412cee583e80110202cb94327d54a8 }, -- 282(11)
  { art := 28400, para := 100,  textSha := 0x87e967362f670783f6ac7f4673aad9aff395ad81c312d06ce5672280602415a2 }, -- 284(1)
  { art := 28400, para := 200,  textSha := 0x984fe612b80e65896296c241515b2b67c90120ae7d9c816df5e9d7eeaa5415de }, -- 284(2)
  { art := 28600, para := 100,  textSha := 0x4ea7eaf60dc30690c1d23fe1f2a5cef00fa9f5a702deb9eda7466bafccdc89a8 }, -- 286(1)
  { art := 28600, para := 200,  textSha := 0x3b535c0fcbd523b4fecd2895eeba973cfc2362973f073ce96a224d0bb82a1b1c }, -- 286(2)
  { art := 28600, para := 300,  textSha := 0xf2109b1c5156b2478f36c83991fcb88ee8b8bf39ebac0f0d22d4d8e35442be16 }, -- 286(3)
  { art := 28600, para := 400,  textSha := 0x26bf87654ae5a461b655077126b50e316c40c792dbb835d093123073d5cfe758 }, -- 286(4)
  { art := 28700, para := 0,    textSha := 0xf795d39941f15c5c3096a2506a5da39f2b1de3b354b216f4e5415718accff77b }, -- 287
  { art := 28800, para := 100,  textSha := 0xa287a4c88edfebddae07b8a25c942beb10fff0ddb72ddfbd8b92a6ed69e35462 }, -- 288(1)
  { art := 28800, para := 200,  textSha := 0xd94891be32aac5cb5519fe5d07e22f922d54513e02eefe77831fb706caf5c599 }, -- 288(2)
  { art := 28900, para := 100,  textSha := 0xb5d6784771f9f9321f0314ec7ae7ebf48d1174686e22ea664489e232c0d92b7f }, -- 289(1)
  { art := 28900, para := 200,  textSha := 0x3ee174a3aa2109ad3abac0fb980136510ce5dcbc5115ce57e6a0989cdd9a005c }, -- 289(2)
  { art := 28900, para := 300,  textSha := 0x87f0f98c95d1da5e5667a14f71b82077115c05979e4b35cd00c0db449366c008 }, -- 289(3)
  { art := 29000, para := 100,  textSha := 0xf5ff34e78380feb3e63ca37fb1df029d7c532da091b8a75bc9613094634629cb }, -- 290(1)
  { art := 29000, para := 200,  textSha := 0x23c4aca900ade5095beba92b1b0ef4ee6c1d2bfe0e221917d7a50722208a269b }, -- 290(2)
  { art := 29100, para := 100,  textSha := 0x5fa4dc1742015689e2cf33e1fa07c156ade55aeaf0ae64af0db72236df69824c }, -- 291(1)
  { art := 29100, para := 200,  textSha := 0xf384848802492ad866e77e68397b3165be9c07d4c6988f3eacd34a7cfdff69fe }, -- 291(2)
  { art := 29100, para := 302,  textSha := 0xcaeecaaefcc4ee746a05d2d8dad3a894479882f3106ae1ad65f6a0fd75095c42 }, -- 291(3^2)
  { art := 29100, para := 303,  textSha := 0x1f75e079c85a9509d8d303b9e63a03e144bbeb89a2da09b77e4c136a24501f6d }, -- 291(3^3)
  { art := 29100, para := 304,  textSha := 0xd10e217ed27b5da10a251554631667fbecca1e52614e84413a85ce791c02e501 }, -- 291(3^4)
  { art := 29100, para := 305,  textSha := 0xa7aee51e84f2a92fec51d35a950fb6031a6c5b111711bbb85cc1214a4f56d04a }, -- 291(3^5)
  { art := 29100, para := 308,  textSha := 0xb5e2dee06a3b3ec142b7ff0674fdd072aaf2b8049987c7d93355281b876bae90 }, -- 291(3^8)
  { art := 29100, para := 400,  textSha := 0xd5dc832fd9a6fa8d93a88aecae01270f8dbf487945673ddc03ca0a9f722a5722 }, -- 291(4)
  { art := 29100, para := 500,  textSha := 0x4268e53d98a853f416bd51f0373e214249fc1bee3620e378513c3975d1217d0b }, -- 291(5)
  { art := 29100, para := 600,  textSha := 0x1963debadb64bda6dbb163ad505734ea8e0eb907eaf37f63e0435bd5fd0734df }, -- 291(6)
  { art := 29100, para := 700,  textSha := 0x29f68de7abd2f2dea7cec546ee7069b01ffd3d14e2f2b01a18a6f79fce6a9a23 }, -- 291(7)
  { art := 29100, para := 800,  textSha := 0xdb5cdc754242b01109e6ae394d4fe1fe88b66a5fcdd54210a2f89e5633b45591 }  -- 291(8)
]

private def pinMatchesT08 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T08.tree.find c.art with
  | none => false
  | some a =>
      if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
      | none => false
      | some p => p.textSha == c.textSha

theorem art280_291_source_pins_verified :
    art280_291SourcePins.all pinMatchesT08 = true := by
  decide +kernel

/-! ## 2. Shared Calendar, CPF Arts. 75 & 155(2) Deadline & Exact Arithmetic Helpers -/

private def nextMonthYM (y : Int) (m : Nat) : Int × Nat :=
  if m == 12 then (y + 1, 1) else (y, m + 1)

private def quarterEndMonth (m : Nat) : Nat :=
  if m ≤ 3 then 3 else if m ≤ 6 then 6 else if m ≤ 9 then 9 else 12

private def firstDayOfNextMonth (y : Int) (m : Nat) : Day :=
  let (ny, nm) := nextMonthYM y m
  ymd ny nm 1

private def firstDayOfNextQuarter (y : Int) (m : Nat) : Day :=
  let qm := quarterEndMonth m
  firstDayOfNextMonth y qm

private def lastDayOfMonth (y : Int) (m : Nat) : Day :=
  ymd y m (daysInMonth y m)

private def addOneYearClamped (y : Int) (m d : Nat) : Day :=
  let ny := y + 1
  let maxD := daysInMonth ny m
  ymd ny m (min d maxD)

/-- Maps a 25 December statutory date within 2025–2032 to 21 December per `CPF Art. 155(2)`. -/
private def dec25ToDec21? (d : Day) : Option Day :=
  if d == ymd 2025 12 25 then some (ymd 2025 12 21)
  else if d == ymd 2026 12 25 then some (ymd 2026 12 21)
  else if d == ymd 2027 12 25 then some (ymd 2027 12 21)
  else if d == ymd 2028 12 25 then some (ymd 2028 12 21)
  else if d == ymd 2029 12 25 then some (ymd 2029 12 21)
  else if d == ymd 2030 12 25 then some (ymd 2030 12 21)
  else if d == ymd 2031 12 25 then some (ymd 2031 12 21)
  else if d == ymd 2032 12 25 then some (ymd 2032 12 21)
  else none

/-- Central ANAF payment/filing due date (`CPF Art. 75` + `CPF Art. 155(2)`). -/
private def centralDueDay (stat : Day) : Verdict Day :=
  match dec25ToDec21? stat with
  | some dec21 => evalPrevWorkingDayVerdict dec21
  | none => evalNextWorkingDayVerdict stat

/-- `Art. 280(3)` + `Art. 322` + `Art. 324(1)` + `Art. 326(1)` VAT return / fiscal-period regime. -/
inductive Art280FiscalPeriod where
  | monthly
  | quarterly
  | specialReturnD301Art324_1
deriving DecidableEq, Repr

/-- Identifies which return & statutory fiscal-period basis produced the payment exigibility deadline. -/
inductive Art280PaymentPeriodBasis where
  | monthlyD300Art322_1
  | quarterlyD300Art322_2
  | icaSwitchMonth1MonthlyArt322_7a
  | icaSwitchMonth2TwoMonthPeriodArt322_7b
  | icaSwitchMonth3QuarterlyThenMonthlyArt322_7c
  | specialReturnD301Art324_1
  | exemptIntraEuNoVatPaymentArt283
  | deferredPendingCashCollectionArt282_3
  | outsideSpecialRuleNoDeadline
deriving DecidableEq, Repr

private def paymentChargeabilityForChargeDay (chargeDay : Day) (period : Art280FiscalPeriod) :
    Verdict (Day × Day × Art280PaymentPeriodBasis) :=
  let (cy, cm, _) := Core.dayToYmd chargeDay
  let (endM, basis) := match period with
    | .monthly => (cm, Art280PaymentPeriodBasis.monthlyD300Art322_1)
    | .quarterly => (quarterEndMonth cm, Art280PaymentPeriodBasis.quarterlyD300Art322_2)
    | .specialReturnD301Art324_1 => (cm, Art280PaymentPeriodBasis.specialReturnD301Art324_1)
  let (ny, nm) := nextMonthYM cy endM
  let stat := ymd ny nm 25
  Core.Verdict.bind (centralDueDay stat) fun eff => .value (stat, eff, basis)

/-- Payment exigibility for a taxable Romanian ICA (`Art. 284(2)` + `Art. 322(7)` / `Art. 324(1)` / `Art. 326(1)`). -/
private def paymentChargeabilityForTaxableIca (chargeDay : Day) (period : Art280FiscalPeriod) :
    Verdict (Day × Day × Art280PaymentPeriodBasis) :=
  let (cy, cm, _) := Core.dayToYmd chargeDay
  let (ny, nm) := nextMonthYM cy cm
  let stat := ymd ny nm 25
  let basis : Art280PaymentPeriodBasis :=
    match period with
    | .monthly => .monthlyD300Art322_1
    | .specialReturnD301Art324_1 => .specialReturnD301Art324_1
    | .quarterly =>
        let monthInQ := ((cm - 1) % 3) + 1
        if monthInQ == 1 then .icaSwitchMonth1MonthlyArt322_7a
        else if monthInQ == 2 then .icaSwitchMonth2TwoMonthPeriodArt322_7b
        else .icaSwitchMonth3QuarterlyThenMonthlyArt322_7c
  Core.Verdict.bind (centralDueDay stat) fun eff => .value (stat, eff, basis)

private def minOptDay (a : Day) (b : Option Day) : Day :=
  match b with
  | none => a
  | some x => min a x

private def earlierOptDay (a b : Option Day) : Option Day :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

/-- The first day the stored text of Title VII governs. -/
private def firstCoveredDay : Day := RoFiscal.Parameters.Vat.standardVatRate.earliest.first

private def intMax0 (x : Int) : Int :=
  if x < 0 then 0 else x

/-- Exact `Rat` VAT from net base at `pct%`. -/
def exactVatFromNet (net : Rat) (pct : Nat) : Rat :=
  net * (pct : Rat) / 100

/-- Exact `Rat` VAT extracted from a VAT-inclusive gross amount (`suta marita`, `HG pct. 36`). -/
def exactVatFromGross (gross : Rat) (pct : Nat) : Rat :=
  gross * (pct : Rat) / ((100 + pct : Nat) : Rat)

/-- Exact `Rat` net base extracted from a VAT-inclusive gross amount (`gross * 100 / (100 + pct)`). -/
def exactNetFromGross (gross : Rat) (pct : Nat) : Rat :=
  gross * 100 / ((100 + pct : Nat) : Rat)

/-! ## 3. Rule 1 — Chargeable Event, Exigibility, Taxation Regime & Payment Exigibility
    (`Arts. 280(3)–(7)`, `281(1)–(4),(6)–(8),(10)–(12)`, `282(1)–(2)`, `284(1)–(2)`) -/

/-- Supply classification determining the chargeable event date under `Art. 281` or `Art. 284(1)`. -/
inductive Art281SupplyKind where
  | tangibleGoodsArt281_6
      (transferOfOwnershipDay : Day)
      (handoverDay : Option Day)
      (installmentsOrTitleAtFinalPayment : Bool)
      (isLeasingContract : Bool)
  | consignmentArt281_2 (consigneeSaleToCustomerDay : Day)
  | testingOrConformityArt281_3 (beneficiaryAcceptanceDay : Day)
  | callOffStockArt281_4 (customerWithdrawalDay : Day)
  | successiveSettlementServicesArt281_7
      (workReportIssueDay : Day)
      (contractRequiresAcceptance : Option Bool)
      (beneficiaryAcceptanceDay : Option Day)
  | continuousSuppliesArt281_8
      (periodStartYear : Int)
      (periodStartMonth : Nat)
      (periodStartDay : Nat)
      (contractualPaymentDay : Option Day)
      (invoiceIssueDay : Option Day)
  | continuousReverseChargeServicesArt281_10
      (isCustomerLiableArt307_2 : Option Bool)
      (durationExceedsOneYear : Option Bool)
      (hasInterimSettlementsOrPayments : Option Bool)
      (calendarYear : Int)
      (cessationDay : Option Day)
  | continuousExemptIntraEuGoodsArt281_11
      (isExcludedGasElecHeatArt275_1ef : Option Bool)
      (durationExceedsOneMonth : Option Bool)
      (dispatchedExemptArt294_2 : Option Bool)
      (calendarYear : Int)
      (calendarMonth : Nat)
      (cessationDay : Option Day)
      (invoiceOrSelfInvoiceDayArt283 : Option Day := none)
  | residualServicesArt281_12
      (outsideParagraphs7To10 : Option Bool)
      (completionDay : Day)
  | icaArt284_1_2
      (equivalentDomesticEventYear : Int)
      (equivalentDomesticEventMonth : Nat)
      (equivalentDomesticEventDay : Nat)
      (supplierInvoiceOrSelfInvoiceDay : Option Day)
deriving DecidableEq, Repr

/-- Which statutory trigger determined initial VAT chargeability (`Art. 282(1)-(3)`, `Art. 283(1)`, `Art. 284(2)`). -/
inductive Art282ChargeabilityTrigger where
  | generalChargeableEventArt282_1
  | earlyInvoiceArt282_2a
  | advancePaymentArt282_2b
  | vendingCashExtractionArt282_2c
  | cashCollectionArt282_3
  | pendingCashCollectionArt282_3
  | advanceImmediateRemainderPendingCashArt282_2b_3
  | advanceImmediateRemainderCollectedCashArt282_2b_3
  | icsInvoiceOrSelfInvoiceArt283_1
  | icsFifteenthNextMonthArt283_1
  | icaInvoiceOrSelfInvoiceArt284_2
  | icaFifteenthNextMonthArt284_2
  | outsideSpecialArt281RuleFallback
deriving DecidableEq, Repr

/-- Whether taxation-regime regularization to the delivery/supply regime is required (`Art. 280(6)-(7)`). -/
inductive Art280RegimeRegularizationStatus where
  | notNeededNoRegimeChange
  | notNeededFullEarlyInvoiceOrAdvance
  | requiredPartialEarlyTriggerArt280_6
  | requiredSmallEnterpriseExemptionTransitionArt280_6
  | governedByCashTransitionArt282_7
  | governedByRateRegularizationArt291_4_6
  | notApplicableReverseChargeArt331
  | notApplicableIcaOrFallback
deriving DecidableEq, Repr

structure Art280_281Result where
  chargeableEventDay : Option Day
  taxChargeabilityDay : Option Day
  chargeabilityTrigger : Art282ChargeabilityTrigger
  initialRegimeReferenceDay : Option Day
  finalRegimeReferenceDay : Option Day
  regimeRegularization : Art280RegimeRegularizationStatus
  paymentChargeabilityStatutoryDay : Option Day
  paymentChargeabilityEffectiveDay : Option Day
  remainderCashChargeabilityDay : Option Day
  remainderPaymentEffectiveDay : Option Day
  paymentPeriodBasis : Art280PaymentPeriodBasis
  appliesSpecialRule : Bool
deriving DecidableEq, Repr

private def evalArt281Event (kind : Art281SupplyKind) (earlyInvoiceDay : Option Day) :
    Verdict (Option Day × Option Day × Bool × Bool × Bool × Option Day) :=
  -- returns (eventDayOpt, crossBorderChargeDayOpt, isIca, isIcsArt283, specialRuleApplies, crossBorderInvOpt)
  match kind with
  | .tangibleGoodsArt281_6 transfer handoverOpt instOrFinalTitle isLease =>
      if instOrFinalTitle && !isLease then
        match handoverOpt with
        | none => .blocked (.missing [.inputFact "supply_kind_tangible_goods_art281_6_handover_date" []])
        | some h => .value (some h, none, false, false, true, none)
      else
        .value (some transfer, none, false, false, true, none)
  | .consignmentArt281_2 d => .value (some d, none, false, false, true, none)
  | .testingOrConformityArt281_3 d => .value (some d, none, false, false, true, none)
  | .callOffStockArt281_4 d => .value (some d, none, false, false, true, none)
  | .successiveSettlementServicesArt281_7 rep reqAccOpt accOpt =>
      match reqAccOpt with
      | none => .blocked (.missing [.inputFact "supply_kind_successive_settlement_services_art281_7_contract_requires_acceptance" []])
      | some false => .value (some rep, none, false, false, true, none)
      | some true =>
          match accOpt with
          | none => .blocked (.missing [.inputFact "supply_kind_successive_settlement_services_art281_7_beneficiary_acceptance_date" []])
          | some acc =>
              if acc < rep then .blocked (.conflict 281103 281103)
              else .value (some acc, none, false, false, true, none)
  | .continuousSuppliesArt281_8 sy sm sd payOpt invOpt =>
      if !validDate sy sm sd then .blocked (.conflict 281104 281104)
      else
        let startDay := ymd sy sm sd
        let capDay := addOneYearClamped sy sm sd
        match payOpt, invOpt with
        | none, none =>
            .blocked (.missing [
              .inputFact "supply_kind_continuous_supplies_art281_8_contractual_payment_date" [],
              .inputFact "supply_kind_continuous_supplies_art281_8_invoice_issue_date" []
            ])
        | some p, _ =>
            if p < startDay then .blocked (.conflict 281104 281104)
            else .value (some (min capDay p), none, false, false, true, none)
        | none, some inv =>
            if inv < startDay then .blocked (.conflict 281104 281104)
            else .value (some (min capDay inv), none, false, false, true, none)
  | .continuousReverseChargeServicesArt281_10 liabOpt durOpt interimOpt cy cessOpt =>
      -- Check decisive exclusions BEFORE asking for missing facts
      if liabOpt == some false || durOpt == some false || interimOpt == some true then
        .value (none, none, false, false, false, none)
      else match liabOpt, durOpt, interimOpt with
        | some true, some true, some false =>
            let yrStart := ymd cy 1 1
            let yrEnd := ymd cy 12 31
            match cessOpt with
            | none => .value (some yrEnd, none, false, false, true, none)
            | some c =>
                if c < yrStart || yrEnd < c then .blocked (.conflict 281105 281105)
                else .value (some c, none, false, false, true, none)
        | _, _, _ =>
            let miss : List FactKey :=
              (if liabOpt.isNone then [.inputFact "supply_kind_continuous_reverse_charge_services_art281_10_is_customer_liable_art307_2" []] else []) ++
              (if durOpt.isNone then [.inputFact "supply_kind_continuous_reverse_charge_services_art281_10_duration_exceeds_one_year" []] else []) ++
              (if interimOpt.isNone then [.inputFact "supply_kind_continuous_reverse_charge_services_art281_10_has_interim_settlements_or_payments" []] else [])
            .blocked (.missing miss)
  | .continuousExemptIntraEuGoodsArt281_11 exclOpt durOpt exemptOpt cy cm cessOpt inv283Opt =>
      if exclOpt == some true || durOpt == some false || exemptOpt == some false then
        .value (none, none, false, false, false, none)
      else if cm < 1 || 12 < cm then
        .blocked (.conflict 281106 281106)
      else match exclOpt, durOpt, exemptOpt with
        | some false, some true, some true =>
            let mStart := ymd cy cm 1
            let mEnd := lastDayOfMonth cy cm
            match cessOpt with
            | none => .value (some mEnd, none, false, true, true, inv283Opt)
            | some c =>
                if c < mStart || mEnd < c then .blocked (.conflict 281106 281106)
                else .value (some c, none, false, true, true, inv283Opt)
        | _, _, _ =>
            let miss : List FactKey :=
              (if exclOpt.isNone then [.inputFact "supply_kind_continuous_exempt_intra_eu_goods_art281_11_is_excluded_gas_elec_heat_art275_1ef" []] else []) ++
              (if durOpt.isNone then [.inputFact "supply_kind_continuous_exempt_intra_eu_goods_art281_11_duration_exceeds_one_month" []] else []) ++
              (if exemptOpt.isNone then [.inputFact "supply_kind_continuous_exempt_intra_eu_goods_art281_11_dispatched_exempt_art294_2" []] else [])
            .blocked (.missing miss)
  | .residualServicesArt281_12 outOpt comp =>
      match outOpt with
      | none => .blocked (.missing [.inputFact "supply_kind_residual_services_art281_12_outside_paragraphs7_to10" []])
      | some false => .value (none, none, false, false, false, none)
      | some true => .value (some comp, none, false, false, true, none)
  | .icaArt284_1_2 ey em ed invOpt =>
      if !validDate ey em ed then .blocked (.conflict 284101 284101)
      else
        let ev := ymd ey em ed
        let (ny, nm) := nextMonthYM ey em
        let cap15 := ymd ny nm 15
        -- HG 28(2)-(3): an earlier supplier invoice also controls after self-invoicing.
        let invoice := earlierOptDay invOpt earlyInvoiceDay
        .value (some ev, some (minOptDay cap15 invoice), true, false, true, invoice)

/-- `Art. 283 alin. (1)-(2)`: chargeability date and trigger for an exempt intra-Community supply
    (date of invoice/self-invoice issued on or before the 15th of the month following the chargeable event,
    otherwise that 15th day; advances under `Art. 282(2)(b)` do not trigger chargeability). -/
def icsChargeabilityArt283 (evDay : Day) (crossInvOpt earlyInvoiceDay : Option Day) :
    Day × Art282ChargeabilityTrigger :=
  let (ey, em, _) := Core.dayToYmd evDay
  let (ny, nm) := nextMonthYM ey em
  let cap15 := ymd ny nm 15
  let qualInvOpt := earlierOptDay crossInvOpt earlyInvoiceDay
  match qualInvOpt with
  | some invD =>
      if invD ≤ cap15 then (invD, .icsInvoiceOrSelfInvoiceArt283_1)
      else (cap15, .icsFifteenthNextMonthArt283_1)
  | none => (cap15, .icsFifteenthNextMonthArt283_1)

/-- **Rule 1 (`Arts. 280(3)–(7)`, `281(1)–(4),(6)–(8),(10)–(12)`, `282(1)–(3),(6)`, `283(1)–(2)`, `284(1)–(2)`, `322(7)`, `324(1)`)**:
    Determines the VAT chargeable event, tax chargeability date & trigger (including `Art. 283(1)-(2)` exempt ICS
    15th-of-following-month chargeability and advance exclusion, `Art. 284(2)` ICA invoice/15th trigger,
    `Art. 282(3)` cash accounting preserving `Art. 282(2)(b)` advances and `Art. 282(6)(a)-(b)` exclusions),
    applicable taxation-regime reference dates (`Art. 280(4)-(7)`), and `Art. 280(3)`/`Art. 322(7)`/`Art. 324(1)`/`Art. 326(1)`
    payment exigibility dates (with `CPF Arts. 75 & 155(2)`). -/
def evalArt280And281ChargeableEventAndRegime
    (supplyKind : Art281SupplyKind)
    (earlyInvoiceDay : Option Day)
    (earlyInvoiceIsPartial : Option Bool)
    (advancePaymentDay : Option Day)
    (advanceQualifiesAsConsideration : Option Bool)
    (advanceIsPartial : Option Bool)
    (isVendingMachineSale : Bool)
    (vendingCashExtractionDay : Option Day)
    (usesCashAccountingArt282_3 : Bool)
    (cashCollectionDay : Option Day)
    (isReverseChargeArt331 : Bool)
    (regimeChangedBeforeSupply : Option Bool)
    (transitionFromSmallEnterpriseExemption : Bool)
    (isRateChangeOnly : Bool)
    (fiscalPeriod : Art280FiscalPeriod) : Verdict Art280_281Result :=
  Core.Verdict.bind (evalArt281Event supplyKind earlyInvoiceDay) fun (evOpt, icaChargeOpt, isIca, isIcsArt283, appliesSpecial, crossInvOpt) =>
    -- `Art. 282(1)-(2)`: the chargeable event or an earlier invoice makes the tax chargeable, and the law
    -- of that day governs. An advance governs only under `Art. 282(2)(b)`, which is tested where it applies.
    if (evOpt.toList ++ earlyInvoiceDay.toList ++ crossInvOpt.toList).any (· < firstCoveredDay) then
      .blocked (.beforeCoverage firstCoveredDay)
    else if transitionFromSmallEnterpriseExemption && (regimeChangedBeforeSupply == some false || isRateChangeOnly) then
      .blocked (.conflict 280104 280104)
    else if fiscalPeriod == .specialReturnD301Art324_1 && (usesCashAccountingArt282_3 || isReverseChargeArt331) then
      .blocked (.conflict 280105 280105)
    else if !appliesSpecial then
      .value {
        chargeableEventDay := none
        taxChargeabilityDay := none
        chargeabilityTrigger := .outsideSpecialArt281RuleFallback
        initialRegimeReferenceDay := none
        finalRegimeReferenceDay := none
        regimeRegularization := .notApplicableIcaOrFallback
        paymentChargeabilityStatutoryDay := none
        paymentChargeabilityEffectiveDay := none
        remainderCashChargeabilityDay := none
        remainderPaymentEffectiveDay := none
        paymentPeriodBasis := .outsideSpecialRuleNoDeadline
        appliesSpecialRule := false
      }
    else match evOpt with
    | none => .blocked (.conflict 281107 281107)
    | some evDay =>
        if isIcsArt283 then
          -- Art. 283(1)-(2): exempt Art. 294(2) ICS overrides Art. 282; Art. 282(2)(b) advances do NOT trigger chargeability;
          -- Art. 282(6)(b) excludes exempt supplies from cash accounting!
          if usesCashAccountingArt282_3 || isVendingMachineSale then
            .blocked (.conflict 282110 282110)
          else
            let (chDay, trig) := icsChargeabilityArt283 evDay crossInvOpt earlyInvoiceDay
            .value {
              chargeableEventDay := some evDay
              taxChargeabilityDay := some chDay
              chargeabilityTrigger := trig
              initialRegimeReferenceDay := some chDay
              finalRegimeReferenceDay := some chDay
              regimeRegularization := .notApplicableIcaOrFallback
              paymentChargeabilityStatutoryDay := none
              paymentChargeabilityEffectiveDay := none
              remainderCashChargeabilityDay := none
              remainderPaymentEffectiveDay := none
              paymentPeriodBasis := .exemptIntraEuNoVatPaymentArt283
              appliesSpecialRule := true
            }
        else if isIca then
          if usesCashAccountingArt282_3 || isVendingMachineSale then
            .blocked (.conflict 282110 282110)
          else
            match icaChargeOpt with
            | none => .blocked (.conflict 284101 284101)
            | some chDay =>
                let (ey, em, _) := Core.dayToYmd evDay
                let (ny, nm) := nextMonthYM ey em
                let cap15 := ymd ny nm 15
                -- Invoice issued on or before the 15th (including the 15th itself!) retains the invoice trigger
                let trig :=
                  match crossInvOpt with
                  | some invD =>
                      if invD ≤ cap15 then Art282ChargeabilityTrigger.icaInvoiceOrSelfInvoiceArt284_2
                      else Art282ChargeabilityTrigger.icaFifteenthNextMonthArt284_2
                  | none => Art282ChargeabilityTrigger.icaFifteenthNextMonthArt284_2
                Core.Verdict.bind (paymentChargeabilityForTaxableIca chDay fiscalPeriod) fun (pStat, pEff, pBasis) =>
                  .value {
                    chargeableEventDay := some evDay
                    taxChargeabilityDay := some chDay
                    chargeabilityTrigger := trig
                    initialRegimeReferenceDay := some chDay
                    finalRegimeReferenceDay := some chDay
                    regimeRegularization := .notApplicableIcaOrFallback
                    paymentChargeabilityStatutoryDay := some pStat
                    paymentChargeabilityEffectiveDay := some pEff
                    remainderCashChargeabilityDay := none
                    remainderPaymentEffectiveDay := none
                    paymentPeriodBasis := pBasis
                    appliesSpecialRule := true
                  }
        else if isVendingMachineSale then
          if usesCashAccountingArt282_3 then
            .blocked (.conflict 282110 282110)
          else
            match vendingCashExtractionDay with
            | none => .blocked (.missing [.inputFact "vending_cash_extraction_date" []])
            | some extDay =>
                if extDay < evDay then .blocked (.conflict 282101 282101)
                else
                  Core.Verdict.bind (paymentChargeabilityForChargeDay extDay fiscalPeriod) fun (pStat, pEff, pBasis) =>
                    .value {
                      chargeableEventDay := some evDay
                      taxChargeabilityDay := some extDay
                      chargeabilityTrigger := .vendingCashExtractionArt282_2c
                      initialRegimeReferenceDay := some extDay
                      finalRegimeReferenceDay := some extDay
                      regimeRegularization :=
                        if isRateChangeOnly then .governedByRateRegularizationArt291_4_6
                        else if isReverseChargeArt331 then .notApplicableReverseChargeArt331
                        else .notNeededNoRegimeChange
                      paymentChargeabilityStatutoryDay := some pStat
                      paymentChargeabilityEffectiveDay := some pEff
                      remainderCashChargeabilityDay := none
                      remainderPaymentEffectiveDay := none
                      paymentPeriodBasis := pBasis
                      appliesSpecialRule := true
                    }
        else
          -- Art. 282(6)(a): cash accounting is excluded for BOTH Art. 331 AND Art. 307(2) reverse-charge supplies!
          let isArt307_2CustomerLiable : Bool :=
            match supplyKind with
            | .continuousReverseChargeServicesArt281_10 (some true) _ _ _ _ => true
            | _ => false
          let effectiveCashAccounting : Bool :=
            usesCashAccountingArt282_3 && !isReverseChargeArt331 && !isArt307_2CustomerLiable
          -- Validate advance payment qualification under Art. 282(2)(b)
          let validAdvanceRes : Verdict (Option Day) :=
            match advancePaymentDay with
            | none => .value none
            | some ad =>
                if effectiveCashAccounting && cashCollectionDay == some ad && ad < evDay &&
                    advanceQualifiesAsConsideration == some false then .blocked (.conflict 282112 282112)
                else if ad < evDay then
                  match advanceQualifiesAsConsideration with
                  | none => .blocked (.missing [.inputFact "advance_qualifies_as_consideration" []])
                  | some false => .value none
                  | some true => .value (some ad)
                else .value none
          Core.Verdict.bind validAdvanceRes fun statedAdvance =>
            -- A pre-supply receipt of consideration is itself an advance (Art. 282(2)(b)).
            -- Count a receipt supplied only as cashCollectionDay once, not as its own remainder.
            let (qualAdvOpt, collectionOpt) :=
              match effectiveCashAccounting, statedAdvance, cashCollectionDay with
              | true, none, some day =>
                  if day < evDay then (some day, none) else (none, some day)
              | _, _, _ => (statedAdvance, cashCollectionDay)
            let earlyInvOpt : Option Day :=
              match earlyInvoiceDay with
              | some d => if d < evDay then some d else none
              | none => none
            -- Determine earliest Art. 282(2)(a)/(b) trigger before chargeable event
            let (accrualChargeDay, accrualTrig, isEarlyTrigger) : Day × Art282ChargeabilityTrigger × Bool :=
              match earlyInvOpt, qualAdvOpt with
              | none, none => (evDay, .generalChargeableEventArt282_1, false)
              | some invD, none => (invD, .earlyInvoiceArt282_2a, true)
              | none, some advD => (advD, .advancePaymentArt282_2b, true)
              | some invD, some advD =>
                  if invD ≤ advD then (invD, .earlyInvoiceArt282_2a, true)
                  else (advD, .advancePaymentArt282_2b, true)
            -- An advance received before the event makes the tax chargeable that day, and the law of that day governs.
            if accrualChargeDay < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay) else
            -- Art. 280(4) & (5): initial regime reference day
            let initRegimeDay : Day := accrualChargeDay
            -- Art. 280(6) & (7): regime regularization decision
            let regRes : Verdict (Day × Art280RegimeRegularizationStatus) :=
              if isRateChangeOnly then
                .value (evDay, .governedByRateRegularizationArt291_4_6)
              else if isReverseChargeArt331 then
                .value (accrualChargeDay, .notApplicableReverseChargeArt331)
              else if !isEarlyTrigger then
                .value (evDay, .notNeededNoRegimeChange)
              else if transitionFromSmallEnterpriseExemption then
                .value (evDay, .requiredSmallEnterpriseExemptionTransitionArt280_6)
              else if effectiveCashAccounting then
                -- Art. 280(6) carve-out for cash accounting -> Art. 282(7)
                .value (initRegimeDay, .governedByCashTransitionArt282_7)
              else
                match regimeChangedBeforeSupply with
                | some false => .value (initRegimeDay, .notNeededNoRegimeChange)
                | none => .blocked (.missing [.inputFact "regime_changed_before_supply" []])
                | some true =>
                    match accrualTrig with
                    | .earlyInvoiceArt282_2a =>
                        match earlyInvoiceIsPartial with
                        | none => .blocked (.missing [.inputFact "early_invoice_is_partial" []])
                        | some true => .value (evDay, .requiredPartialEarlyTriggerArt280_6)
                        | some false => .value (initRegimeDay, .notNeededFullEarlyInvoiceOrAdvance)
                    | .advancePaymentArt282_2b =>
                        match advanceIsPartial with
                        | none => .blocked (.missing [.inputFact "advance_is_partial" []])
                        | some true => .value (evDay, .requiredPartialEarlyTriggerArt280_6)
                        | some false => .value (initRegimeDay, .notNeededFullEarlyInvoiceOrAdvance)
                    | _ => .value (initRegimeDay, .notNeededFullEarlyInvoiceOrAdvance)
            Core.Verdict.bind regRes fun (finalRegimeDay, regStatus) =>
              -- Art. 282(3) derogates ONLY from Art. 282(1) and (2)(a), leaving Art. 282(2)(b) advances intact!
              if effectiveCashAccounting then
                match qualAdvOpt with
                | some advD =>
                    match advanceIsPartial with
                    | none => .blocked (.missing [.inputFact "advance_is_partial" []])
                    | some partialAdvance =>
                        let remaining := if partialAdvance then collectionOpt else none
                        let inconsistent := match collectionOpt with
                          | some day => if partialAdvance then decide (day ≤ advD) else day != advD
                          | none => false
                        if inconsistent then .blocked (.conflict 282111 282111)
                        else
                          Core.Verdict.bind (paymentChargeabilityForChargeDay advD fiscalPeriod) fun (pStat, pEff, pBasis) =>
                            let remainderDue : Verdict (Option Day) :=
                              match remaining with
                              | none => .value none
                              | some day =>
                                  Core.Verdict.bind (paymentChargeabilityForChargeDay day fiscalPeriod) fun (_, due, _) =>
                                    .value (some due)
                            Core.Verdict.bind remainderDue fun remEff =>
                              .value {
                                chargeableEventDay := some evDay
                                taxChargeabilityDay := some advD
                                chargeabilityTrigger :=
                                  if !partialAdvance then .advancePaymentArt282_2b
                                  else if remaining.isSome then .advanceImmediateRemainderCollectedCashArt282_2b_3
                                  else .advanceImmediateRemainderPendingCashArt282_2b_3
                                initialRegimeReferenceDay := some initRegimeDay
                                finalRegimeReferenceDay := some finalRegimeDay
                                regimeRegularization := regStatus
                                paymentChargeabilityStatutoryDay := some pStat
                                paymentChargeabilityEffectiveDay := some pEff
                                remainderCashChargeabilityDay := remaining
                                remainderPaymentEffectiveDay := remEff
                                paymentPeriodBasis := pBasis
                                appliesSpecialRule := true
                              }
                | none =>
                    match collectionOpt with
                    | none =>
                        .value {
                          chargeableEventDay := some evDay
                          taxChargeabilityDay := none
                          chargeabilityTrigger := .pendingCashCollectionArt282_3
                          initialRegimeReferenceDay := some initRegimeDay
                          finalRegimeReferenceDay := some finalRegimeDay
                          regimeRegularization := regStatus
                          paymentChargeabilityStatutoryDay := none
                          paymentChargeabilityEffectiveDay := none
                          remainderCashChargeabilityDay := none
                          remainderPaymentEffectiveDay := none
                          paymentPeriodBasis := .deferredPendingCashCollectionArt282_3
                          appliesSpecialRule := true
                        }
                    | some collDay =>
                        Core.Verdict.bind (paymentChargeabilityForChargeDay collDay fiscalPeriod) fun (pStat, pEff, pBasis) =>
                          .value {
                            chargeableEventDay := some evDay
                            taxChargeabilityDay := some collDay
                            chargeabilityTrigger := .cashCollectionArt282_3
                            initialRegimeReferenceDay := some initRegimeDay
                            finalRegimeReferenceDay := some finalRegimeDay
                            regimeRegularization := regStatus
                            paymentChargeabilityStatutoryDay := some pStat
                            paymentChargeabilityEffectiveDay := some pEff
                            remainderCashChargeabilityDay := none
                            remainderPaymentEffectiveDay := none
                            paymentPeriodBasis := pBasis
                            appliesSpecialRule := true
                          }
              else
                Core.Verdict.bind (paymentChargeabilityForChargeDay accrualChargeDay fiscalPeriod) fun (pStat, pEff, pBasis) =>
                  .value {
                    chargeableEventDay := some evDay
                    taxChargeabilityDay := some accrualChargeDay
                    chargeabilityTrigger := accrualTrig
                    initialRegimeReferenceDay := some initRegimeDay
                    finalRegimeReferenceDay := some finalRegimeDay
                    regimeRegularization := regStatus
                    paymentChargeabilityStatutoryDay := some pStat
                    paymentChargeabilityEffectiveDay := some pEff
                    remainderCashChargeabilityDay := none
                    remainderPaymentEffectiveDay := none
                    paymentPeriodBasis := pBasis
                    appliesSpecialRule := true
                  }

/-! ## 4. Rule 2 — Cash Accounting Lifecycle, Entry/Exit Tranches, Art. 287 Adjustments & Platforms
    (`Arts. 282(3), (3^1), (4), (5), (7), (9), (10), (11)`) -/

inductive Art282ApplicantKind where
  | existingRegistrantArt282_3s1a
  | inYearNewRegistrantAtRegArt282_3s1b
  | inYearNewRegistrantLaterArt282_3s1b
  | alreadyApplyingCashAccounting
deriving DecidableEq, Repr

inductive Art282_7TransitionDirection where
  | enteringCashAccounting
  | exitingCashAccounting
deriving DecidableEq, Repr

inductive Art287EventKind where
  | cancelBeforeSupplyArt287_a
  | refusalOrPostCancelArt287_b
  | postSupplyDiscountArt287_c
  | insolvencyOrBadDebtArt287_d
  | returnedPackagingArt287_e
  | unpaidIndividualArt287_f
deriving DecidableEq, Repr

inductive Art282Scenario where
  | eligibilityAndExitArt282_3_to_5
      (evalYear : Int)
      (evalMonth : Nat)
      (evalDay : Nat)
      (applicantKind : Art282ApplicantKind)
      (establishedInRomania : Bool)
      (registeredArt316 : Bool)
      (inSingleVatGroup : Bool)
      (priorYearTurnoverBani : Nat)
      (currentYearTurnoverDuringValidVatCodeBani : Nat)
      (fiscalPeriod : Art280FiscalPeriod)
      (isFirstYearOfApplication : Option Bool)
      (ceilingCrossingYear : Option Int)
      (ceilingCrossingMonth : Option Nat)
      (voluntaryWithdrawalNoticeDayOfMonth : Option Nat)
      (electionNoticeFiledByDay20Art324_12 : Option Bool := none)
      (electionNoticeFiledAtRegistrationArt324_12 : Option Bool := none)
  | transitionPreInvoicedTrancheArt282_7
      (direction : Art282_7TransitionDirection)
      (invoiceCoversFullValue : Bool)
      (totalSupplyGrossBani : Int)
      (preTransitionInvoicedGrossBani : Int)
  | adjustmentEventArt282_9_10
      (eventKind : Art287EventKind)
      (eventYear : Int)
      (eventMonth : Nat)
      (eventDay : Nat)
      (isTotalCancellation : Option Bool)
      (usesCashAccounting : Bool)
      (originalRegimeRefDay : Day)
      (originalVatRatePct : Nat)
      (originalFxRateRon : Option Rat)
      (deferredVatBeforeAdjustmentBani : Int)
      (adjustmentVatReductionBani : Int)
  | platformDeemedSuppliesArt282_11
      (isDeemedPlatformSupplyArt270_15_16 : Option Bool)
      (paymentConfirmationDay : Option Day)
      (paymentAuthorizationDay : Option Day)
      (paymentCommitmentDay : Option Day)
deriving DecidableEq, Repr

inductive Art282LifecycleStatus where
  | eligibleEffectiveAtRegistrationDate
  | noEntryAtRegistrationWithoutNoticeArt324_12
  | eligibleEffectiveNextFiscalPeriod
  | eligiblePendingTimelyNoticeByDay20Art324_12
  | eligibleDisputedPriorYearExactCeilingArt282_3s1a_vs_324_12
  | activeContinuing
  | activeUntilMandatoryExitAfterFollowingPeriod
  | voluntaryWithdrawalEffectiveNextFiscalPeriod
  | voluntaryWithdrawalBlockedFirstYearLockIn
  | voluntaryWithdrawalBlockedOutsideDays1To20
  | ineligibleStatutoryExclusionOrCapExceeded
  | trancheTransitionSplitAllocated
  | accrualAdjustmentAtEventPreservingBaseParams
  | cashAdjustmentDeferredAndExcessAllocated
  | platformBothDeemedSuppliesAtPaymentAcceptance
  | platformRuleNotApplicable
deriving DecidableEq, Repr

structure Art282Result where
  decision : Art282LifecycleStatus
  effectiveOrEventDay : Option Day
  applicableCeilingBani : Option Nat
  accrualTrancheGrossBani : Option Int
  cashAccountingTrancheGrossBani : Option Int
  cancelledDeferredVatBani : Option Int
  remainingDeferredVatBani : Option Int
  immediateChargeableAdjustmentVatBani : Option Int
  preservesOriginalBaseParameters : Option Bool
  preservedVatRatePct : Option Nat
  preservedFxRateRon : Option Rat
deriving DecidableEq, Repr

/-- Scheduled ceiling of `Art. 282(3)` in bani on a day, or `none` on a day without one. -/
private def scheduledCashCeilingBani (d : Day) : Option Nat :=
  match RoFiscal.Parameters.Vat.cashAccountingVatCeiling.eval d with
  | .value bani => some bani
  | _ => none

/-- `Art. 282(3)` ceiling in bani on a day, read from its dated schedule: `4,500,000 lei` in the text in force
    until `2026-02-28`, then the ceilings of `OUG nr. 8/2026` art. 6 pct. 38. `none` before coverage. -/
def cashCeilingArt282_3Bani (d : Day) : Option Nat :=
  scheduledCashCeilingBani d

/-- The ceiling the prior year's turnover is held against on day `d`. Until `2026-02-28` the text of
    `Art. 282(3)` lit. a) names it ("nu a depășit plafonul de 4.500.000 lei"), so it is the ceiling of `d`.
    From `2026-03-01` alin. (3^1) lit. a) takes "plafonul ... prevăzut pentru anul respectiv": the scheduled
    ceiling on the last day of the prior year. -/
private def priorYearCashCeilingBani (d : Day) : Option Nat :=
  if d < ymd 2026 3 1 then scheduledCashCeilingBani d
  else scheduledCashCeilingBani (ymd ((RoFiscal.Core.dayToYmd d).1 - 1) 12 31)

/-- OUG 8/2026 Art. 9(1)–(2) prevents removal for January and February crossings from
    publication on 25 February. The new ceiling takes effect on 1 March under OUG 8/2026 Art. 10(1).
    Art. 324(14) still requires notice for a January crossing. -/
private def cashExitProtectedArt9 (d : Day) (turnover : Nat)
    (crossYear : Option Int) (crossMonth : Option Nat) : Bool :=
  if d < ymd 2026 2 25 || ymd 2027 1 1 ≤ d then false
  else
    let crossedInJanOrFeb :=
      match crossYear, crossMonth with
      | some y, some m => y == 2026 && (m == 1 || m == 2) -- statutory-date: OUG nr. 8/2026 Art. 9(1)-(2)
      | none, none => d < ymd 2026 3 1
      | _, _ => false
    crossedInJanOrFeb && (scheduledCashCeilingBani (ymd 2026 2 28)).any (· < turnover) &&
      (scheduledCashCeilingBani (ymd 2026 3 1)).any (turnover ≤ ·)

private def endOfFollowingPeriodDay (cy : Int) (cm : Nat) (period : Art280FiscalPeriod) : Day :=
  match period with
  | .monthly | .specialReturnD301Art324_1 =>
      let (ny, nm) := nextMonthYM cy cm
      lastDayOfMonth ny nm
  | .quarterly =>
      let qm := quarterEndMonth cm
      let (ny, nm) := nextMonthYM cy qm
      let nextQm := quarterEndMonth nm
      lastDayOfMonth ny nextQm

private def firstDayOfFollowingPeriod (y : Int) (m : Nat) (period : Art280FiscalPeriod) : Day :=
  match period with
  | .monthly | .specialReturnD301Art324_1 => firstDayOfNextMonth y m
  | .quarterly => firstDayOfNextQuarter y m

/-- **Rule 2 (`Arts. 282(3), (3^1), (4), (5), (7), (9), (10), (11)`, `Art. 324(12),(14)`)**:
    Covers cash-accounting entry/exit lifecycle (including valid-VAT-code turnover under `Art. 282(4)(d)`,
    pending prior-year mandatory exit across the `OUG 8/2026` ceiling change, timely `Art. 324(12)` day-20
    election evidence, strict prior-year equality disclosure under `Art. 282(3^1)(a)` vs `Art. 324(12)`, and
    first-year lock-in + 1–20 notice window under `Art. 282(5)`), pre-invoiced entry/exit tranche splits
    (`Art. 282(7)`), `Art. 287` adjustment chargeability & original-parameter lock (`Art. 282(9)-(10)` for `(a)-(e)`),
    and deemed platform supply clocks under `Art. 282(11)` & `EU Reg. 282/2011 Art. 41a`. -/
def evalArt282CashAccountingLifecycleAndAdjustments (sc : Art282Scenario) : Verdict Art282Result :=
  match sc with
  | .eligibilityAndExitArt282_3_to_5 ey em ed kind estRo reg316 grouped priorBani curValidCodeBani period firstYrOpt crossYOpt crossMOpt noticeDayOpt electBy20Opt atRegOpt =>
      if !validDate ey em ed then .blocked (.conflict 282103 282103)
      else if ymd ey em ed < RoFiscal.Parameters.Vat.cashAccountingVatCeiling.earliest.first then
        .blocked (.beforeCoverage RoFiscal.Parameters.Vat.cashAccountingVatCeiling.earliest.first)
      else if period == .specialReturnD301Art324_1 then .blocked (.conflict 282103 282103)
      else
        let evalDay := ymd ey em ed
        match cashCeilingArt282_3Bani evalDay, priorYearCashCeilingBani evalDay with
        | none, _ | _, none => .blocked (.missing [.historicalText 282 3])
        | some curCap, some priorCap =>
            if !estRo || !reg316 || grouped then
              .value {
                decision := .ineligibleStatutoryExclusionOrCapExceeded
                effectiveOrEventDay := none
                applicableCeilingBani := some curCap
                accrualTrancheGrossBani := none
                cashAccountingTrancheGrossBani := none
                cancelledDeferredVatBani := none
                remainingDeferredVatBani := none
                immediateChargeableAdjustmentVatBani := none
                preservesOriginalBaseParameters := none
                preservedVatRatePct := none
                preservedFxRateRon := none
              }
            else match kind with
            | .alreadyApplyingCashAccounting =>
                let protectedExit := cashExitProtectedArt9 evalDay curValidCodeBani crossYOpt crossMOpt
                if priorBani > priorCap then
                  -- Prior calendar year ceiling exceeded (Art. 282(4)(c), (5) & Art. 324(14)):
                  -- retain pending mandatory exit into the new year across OUG 8/2026 ceiling changes!
                  match crossYOpt, crossMOpt with
                  | some cy, some cm =>
                      if cy != ey - 1 || cm < 1 || 12 < cm then
                        .blocked (.conflict 282104 282104)
                      else
                        let exitDay := endOfFollowingPeriodDay cy cm period + 1
                        let dec :=
                          if evalDay < exitDay then
                            Art282LifecycleStatus.activeUntilMandatoryExitAfterFollowingPeriod
                          else
                            Art282LifecycleStatus.ineligibleStatutoryExclusionOrCapExceeded
                        .value {
                          decision := dec
                          effectiveOrEventDay := some exitDay
                          applicableCeilingBani := some priorCap
                          accrualTrancheGrossBani := none
                          cashAccountingTrancheGrossBani := none
                          cancelledDeferredVatBani := none
                          remainingDeferredVatBani := none
                          immediateChargeableAdjustmentVatBani := none
                          preservesOriginalBaseParameters := none
                          preservedVatRatePct := none
                          preservedFxRateRon := none
                        }
                  | _, _ =>
                      let miss : List FactKey :=
                        (if crossYOpt.isNone then [.inputFact "sc_eligibility_and_exit_art282_3_to_5_ceiling_crossing_year" []] else []) ++
                        (if crossMOpt.isNone then [.inputFact "sc_eligibility_and_exit_art282_3_to_5_ceiling_crossing_month" []] else [])
                      .blocked (.missing miss)
                else if curValidCodeBani > curCap && !protectedExit then
                  match crossYOpt, crossMOpt with
                  | some cy, some cm =>
                      -- Current-year breach MUST occur in the current calendar year ey and not after em!
                      if cy != ey || cm < 1 || 12 < cm || cm > em then
                        .blocked (.conflict 282104 282104)
                      else
                        let exitDay := endOfFollowingPeriodDay cy cm period + 1
                        let dec :=
                          if evalDay < exitDay then
                            Art282LifecycleStatus.activeUntilMandatoryExitAfterFollowingPeriod
                          else
                            Art282LifecycleStatus.ineligibleStatutoryExclusionOrCapExceeded
                        .value {
                          decision := dec
                          effectiveOrEventDay := some exitDay
                          applicableCeilingBani := some curCap
                          accrualTrancheGrossBani := none
                          cashAccountingTrancheGrossBani := none
                          cancelledDeferredVatBani := none
                          remainingDeferredVatBani := none
                          immediateChargeableAdjustmentVatBani := none
                          preservesOriginalBaseParameters := none
                          preservedVatRatePct := none
                          preservedFxRateRon := none
                        }
                  | _, _ =>
                      let miss : List FactKey :=
                        (if crossYOpt.isNone then [.inputFact "sc_eligibility_and_exit_art282_3_to_5_ceiling_crossing_year" []] else []) ++
                        (if crossMOpt.isNone then [.inputFact "sc_eligibility_and_exit_art282_3_to_5_ceiling_crossing_month" []] else [])
                      .blocked (.missing miss)
                else if !protectedExit && (crossYOpt.isSome || crossMOpt.isSome) then
                  .blocked (.conflict 282104 282104)
                else
                  match noticeDayOpt with
                  | none =>
                      .value {
                        decision := .activeContinuing
                        effectiveOrEventDay := none
                        applicableCeilingBani := some curCap
                        accrualTrancheGrossBani := none
                        cashAccountingTrancheGrossBani := none
                        cancelledDeferredVatBani := none
                        remainingDeferredVatBani := none
                        immediateChargeableAdjustmentVatBani := none
                        preservesOriginalBaseParameters := none
                        preservedVatRatePct := none
                        preservedFxRateRon := none
                      }
                  | some nd =>
                      if nd < 1 || nd > ed then .blocked (.conflict 282105 282105)
                      else match firstYrOpt with
                      | none => .blocked (.missing [.inputFact "sc_eligibility_and_exit_art282_3_to_5_is_first_year_of_application" []])
                      | some true =>
                          .value {
                            decision := .voluntaryWithdrawalBlockedFirstYearLockIn
                            effectiveOrEventDay := none
                            applicableCeilingBani := some curCap
                            accrualTrancheGrossBani := none
                            cashAccountingTrancheGrossBani := none
                            cancelledDeferredVatBani := none
                            remainingDeferredVatBani := none
                            immediateChargeableAdjustmentVatBani := none
                            preservesOriginalBaseParameters := none
                            preservedVatRatePct := none
                            preservedFxRateRon := none
                          }
                      | some false =>
                          if 1 ≤ nd && nd ≤ 20 then
                            .value {
                              decision := .voluntaryWithdrawalEffectiveNextFiscalPeriod
                              effectiveOrEventDay := some (firstDayOfFollowingPeriod ey em period)
                              applicableCeilingBani := some curCap
                              accrualTrancheGrossBani := none
                              cashAccountingTrancheGrossBani := none
                              cancelledDeferredVatBani := none
                              remainingDeferredVatBani := none
                              immediateChargeableAdjustmentVatBani := none
                              preservesOriginalBaseParameters := none
                              preservedVatRatePct := none
                              preservedFxRateRon := none
                            }
                          else
                            .value {
                              decision := .voluntaryWithdrawalBlockedOutsideDays1To20
                              effectiveOrEventDay := none
                              applicableCeilingBani := some curCap
                              accrualTrancheGrossBani := none
                              cashAccountingTrancheGrossBani := none
                              cancelledDeferredVatBani := none
                              remainingDeferredVatBani := none
                              immediateChargeableAdjustmentVatBani := none
                              preservesOriginalBaseParameters := none
                              preservedVatRatePct := none
                              preservedFxRateRon := none
                            }
            | .existingRegistrantArt282_3s1a =>
                if curValidCodeBani > curCap || priorBani > priorCap then
                  .value {
                    decision := .ineligibleStatutoryExclusionOrCapExceeded
                    effectiveOrEventDay := none
                    applicableCeilingBani := some curCap
                    accrualTrancheGrossBani := none
                    cashAccountingTrancheGrossBani := none
                    cancelledDeferredVatBani := none
                    remainingDeferredVatBani := none
                    immediateChargeableAdjustmentVatBani := none
                    preservesOriginalBaseParameters := none
                    preservedVatRatePct := none
                    preservedFxRateRon := none
                  }
                else if priorBani == priorCap then
                  -- Art. 282(3^1)(a) sentence 2 says strictly "inferior" (<) while (3^1)(a) sentence 1,
                  -- Art. 282(4)(c) and Art. 324(12) say "not exceeding" (<=): surface statutory tension explicitly!
                  .value {
                    decision := .eligibleDisputedPriorYearExactCeilingArt282_3s1a_vs_324_12
                    effectiveOrEventDay := none
                    applicableCeilingBani := some priorCap
                    accrualTrancheGrossBani := none
                    cashAccountingTrancheGrossBani := none
                    cancelledDeferredVatBani := none
                    remainingDeferredVatBani := none
                    immediateChargeableAdjustmentVatBani := none
                    preservesOriginalBaseParameters := none
                    preservedVatRatePct := none
                    preservedFxRateRon := none
                  }
                else
                  match electBy20Opt with
                  | none => .blocked (.missing [.inputFact "sc_eligibility_and_exit_art282_3_to_5_election_notice_filed_by_day20_art324_12" []])
                  | some false =>
                      .value {
                        decision := .eligiblePendingTimelyNoticeByDay20Art324_12
                        effectiveOrEventDay := none
                        applicableCeilingBani := some curCap
                        accrualTrancheGrossBani := none
                        cashAccountingTrancheGrossBani := none
                        cancelledDeferredVatBani := none
                        remainingDeferredVatBani := none
                        immediateChargeableAdjustmentVatBani := none
                        preservesOriginalBaseParameters := none
                        preservedVatRatePct := none
                        preservedFxRateRon := none
                      }
                  | some true =>
                      .value {
                        decision := .eligibleEffectiveNextFiscalPeriod
                        effectiveOrEventDay := some (firstDayOfFollowingPeriod ey em period)
                        applicableCeilingBani := some curCap
                        accrualTrancheGrossBani := none
                        cashAccountingTrancheGrossBani := none
                        cancelledDeferredVatBani := none
                        remainingDeferredVatBani := none
                        immediateChargeableAdjustmentVatBani := none
                        preservesOriginalBaseParameters := none
                        preservedVatRatePct := none
                        preservedFxRateRon := none
                      }
            | .inYearNewRegistrantAtRegArt282_3s1b | .inYearNewRegistrantLaterArt282_3s1b =>
                -- Art. 282(4)(d): current-year turnover strictly during valid Art. 316 VAT code
                if curValidCodeBani > curCap || priorBani > priorCap then
                  .value {
                    decision := .ineligibleStatutoryExclusionOrCapExceeded
                    effectiveOrEventDay := none
                    applicableCeilingBani := some curCap
                    accrualTrancheGrossBani := none
                    cashAccountingTrancheGrossBani := none
                    cancelledDeferredVatBani := none
                    remainingDeferredVatBani := none
                    immediateChargeableAdjustmentVatBani := none
                    preservesOriginalBaseParameters := none
                    preservedVatRatePct := none
                    preservedFxRateRon := none
                  }
                else if kind == .inYearNewRegistrantAtRegArt282_3s1b then
                  -- The registration-date notification is separate from the day-20 election.
                  match atRegOpt with
                  | none => .blocked (.missing [.inputFact "sc_eligibility_and_exit_art282_3_to_5_election_notice_filed_at_registration_art324_12" []])
                  | some filed => .value {
                    decision := if filed then .eligibleEffectiveAtRegistrationDate
                                else .noEntryAtRegistrationWithoutNoticeArt324_12
                    effectiveOrEventDay := if filed then some evalDay else none
                    applicableCeilingBani := some curCap
                    accrualTrancheGrossBani := none
                    cashAccountingTrancheGrossBani := none
                    cancelledDeferredVatBani := none
                    remainingDeferredVatBani := none
                    immediateChargeableAdjustmentVatBani := none
                    preservesOriginalBaseParameters := none
                    preservedVatRatePct := none
                    preservedFxRateRon := none
                  }
                else
                  match electBy20Opt with
                  | none => .blocked (.missing [.inputFact "sc_eligibility_and_exit_art282_3_to_5_election_notice_filed_by_day20_art324_12" []])
                  | some false =>
                      .value {
                        decision := .eligiblePendingTimelyNoticeByDay20Art324_12
                        effectiveOrEventDay := none
                        applicableCeilingBani := some curCap
                        accrualTrancheGrossBani := none
                        cashAccountingTrancheGrossBani := none
                        cancelledDeferredVatBani := none
                        remainingDeferredVatBani := none
                        immediateChargeableAdjustmentVatBani := none
                        preservesOriginalBaseParameters := none
                        preservedVatRatePct := none
                        preservedFxRateRon := none
                      }
                  | some true =>
                      .value {
                        decision := .eligibleEffectiveNextFiscalPeriod
                        effectiveOrEventDay := some (firstDayOfFollowingPeriod ey em period)
                        applicableCeilingBani := some curCap
                        accrualTrancheGrossBani := none
                        cashAccountingTrancheGrossBani := none
                        cancelledDeferredVatBani := none
                        remainingDeferredVatBani := none
                        immediateChargeableAdjustmentVatBani := none
                        preservesOriginalBaseParameters := none
                        preservedVatRatePct := none
                        preservedFxRateRon := none
                      }
  | .transitionPreInvoicedTrancheArt282_7 dir coversFull totalGross preGross =>
      if totalGross < 0 || preGross < 0 || preGross > totalGross then
        .blocked (.conflict 282106 282106)
      else if coversFull && preGross != totalGross then
        .blocked (.conflict 282106 282106)
      else if !coversFull && preGross == totalGross then
        .blocked (.conflict 282106 282106)
      else
        let postDiff := totalGross - preGross
        let (accrualTranche, cashTranche) :=
          match dir with
          | .enteringCashAccounting =>
              if coversFull then (totalGross, 0) else (preGross, postDiff)
          | .exitingCashAccounting =>
              if coversFull then (0, totalGross) else (postDiff, preGross)
        .value {
          decision := .trancheTransitionSplitAllocated
          effectiveOrEventDay := none
          applicableCeilingBani := none
          accrualTrancheGrossBani := some accrualTranche
          cashAccountingTrancheGrossBani := some cashTranche
          cancelledDeferredVatBani := none
          remainingDeferredVatBani := none
          immediateChargeableAdjustmentVatBani := none
          preservesOriginalBaseParameters := none
          preservedVatRatePct := none
          preservedFxRateRon := none
        }
  | .adjustmentEventArt282_9_10 evKind ey em ed isTotalOpt usesCash origRegDay origPct origFxOpt deferredBani redBani =>
      -- `Art. 282(9)`: the tax of an adjustment is chargeable on the day of the event.
      if !validDate ey em ed then .blocked (.conflict 282107 282107)
      else if ymd ey em ed < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
      else if deferredBani < 0 || redBani < 0 then
        .blocked (.conflict 282107 282107)
      else
        let evDay := ymd ey em ed
        if evDay < origRegDay then .blocked (.conflict 282107 282107)
        else if !usesCash then
          -- Accrual accounting has no Art. 282(3) deferred cash-accounting VAT balance!
          if deferredBani > 0 then .blocked (.conflict 282109 282109)
          else
            -- Art. 282(9): chargeability at Art. 287 event date, preserving original regime, rate & FX
            .value {
              decision := .accrualAdjustmentAtEventPreservingBaseParams
              effectiveOrEventDay := some evDay
              applicableCeilingBani := none
              accrualTrancheGrossBani := none
              cashAccountingTrancheGrossBani := none
              cancelledDeferredVatBani := some 0
              remainingDeferredVatBani := some 0
              immediateChargeableAdjustmentVatBani := some redBani
              preservesOriginalBaseParameters := some true
              preservedVatRatePct := some origPct
              preservedFxRateRon := origFxOpt
            }
        else if evKind == .unpaidIndividualArt287_f then
          -- Art. 282(10) expressly enumerates ONLY Art. 287(a)-(e); no statutory cash-accounting allocation for (f)!
          .blocked (.outOfScope 282199)
        else
          -- Art. 282(10)(a)-(e): cash accounting adjustment preserving original regime, rate & FX
          let needsTotalFlag :=
            evKind == .cancelBeforeSupplyArt287_a ||
            evKind == .refusalOrPostCancelArt287_b ||
            evKind == .returnedPackagingArt287_e
          if needsTotalFlag && isTotalOpt.isNone then
            .blocked (.missing [.inputFact "sc_adjustment_event_art282_9_10_is_total_cancellation" []])
          else if needsTotalFlag && isTotalOpt == some true && redBani < deferredBani then
            -- Total (a),(b),(e) cancellation must cancel the ENTIRE deferred VAT balance (remaining = 0)!
            .blocked (.conflict 282108 282108)
          else
            let cancelled := min deferredBani redBani
            let remaining := intMax0 (deferredBani - redBani)
            let immediate :=
              if evKind == .insolvencyOrBadDebtArt287_d then 0
              else intMax0 (redBani - deferredBani)
            .value {
              decision := .cashAdjustmentDeferredAndExcessAllocated
              effectiveOrEventDay := some evDay
              applicableCeilingBani := none
              accrualTrancheGrossBani := none
              cashAccountingTrancheGrossBani := none
              cancelledDeferredVatBani := some cancelled
              remainingDeferredVatBani := some remaining
              immediateChargeableAdjustmentVatBani := some immediate
              preservesOriginalBaseParameters := some true
              preservedVatRatePct := some origPct
              preservedFxRateRon := origFxOpt
            }
  | .platformDeemedSuppliesArt282_11 isPlatOpt confOpt authOpt commOpt =>
      -- `Art. 282(11)`: the tax is chargeable when the payment is accepted.
      if (earlierOptDay (earlierOptDay confOpt authOpt) commOpt).any (· < firstCoveredDay) then
        .blocked (.beforeCoverage firstCoveredDay)
      else match isPlatOpt with
      | none => .blocked (.missing [.inputFact "sc_platform_deemed_supplies_art282_11_is_deemed_platform_supply_art270_15_16" []])
      | some false =>
          .value {
            decision := .platformRuleNotApplicable
            effectiveOrEventDay := none
            applicableCeilingBani := none
            accrualTrancheGrossBani := none
            cashAccountingTrancheGrossBani := none
            cancelledDeferredVatBani := none
            remainingDeferredVatBani := none
            immediateChargeableAdjustmentVatBani := none
            preservesOriginalBaseParameters := none
            preservedVatRatePct := none
            preservedFxRateRon := none
          }
      | some true =>
          match earlierOptDay (earlierOptDay confOpt authOpt) commOpt with
          | none =>
              .blocked (.missing [
                .inputFact "sc_platform_deemed_supplies_art282_11_payment_confirmation_date" [],
                .inputFact "sc_platform_deemed_supplies_art282_11_payment_authorization_date" [],
                .inputFact "sc_platform_deemed_supplies_art282_11_payment_commitment_date" []
              ])
          | some acceptDay =>
              .value {
                decision := .platformBothDeemedSuppliesAtPaymentAcceptance
                effectiveOrEventDay := some acceptDay
                applicableCeilingBani := none
                accrualTrancheGrossBani := none
                cashAccountingTrancheGrossBani := none
                cancelledDeferredVatBani := none
                remainingDeferredVatBani := none
                immediateChargeableAdjustmentVatBani := none
                preservesOriginalBaseParameters := none
                preservedVatRatePct := none
                preservedFxRateRon := none
              }

/-! ## 5. Rule 3 — Taxable Base (Domestic, ICA, Import) & Art. 287 Adjustments
    (`Arts. 286(1)–(4)`, `287`, `288(1)–(2)`, `289(1)–(3)`) -/

inductive Art286ValuationBasis where
  | standardConsiderationArt286_1a (considerationBani : Int) (priceSubsidyBani : Int)
  | compulsoryCompensationArt286_1b (compensationBani : Int)
  | selfSupplyOrTransferGoodsArt286_1c
      (purchasePriceOrSimilarBani : Option Int)
      (costPriceAtSupplyBani : Option Int)
      (isTangibleFixedAssetNorms : Bool)
      (fixedAssetBookValueBani : Option Int := none)
      (fixedAssetAccountingDepreciationBani : Option Int := none)
  | deemedFreeServicesArt286_1d (serviceExpensesBani : Int)
  | multiPurposeVoucherArt286_1f
      (voucherAmountPaidBani : Option Int)
      (voucherFaceValueBani : Option Int)
      (additionalNetConsiderationBani : Int)
      (applicableVatRatePct : Nat)
deriving DecidableEq, Repr

structure Art286_2MarketValueFacts where
  isAffiliatedArt7Pct26 : Bool
  isSupplyOfGoods : Bool
  comparableIndependentPriceBani : Option Int
  goodsPurchasePriceBani : Option Int
  goodsCostPriceBani : Option Int
  serviceFullCostBani : Option Int
  buyerHasFullDeductionRight : Option Bool
  supplierHasFullDeductionRight : Option Bool
  supplyIsExemptArt292 : Option Bool
deriving DecidableEq, Repr

structure Art286InclusionsAndExclusions where
  taxesAndDutiesExclVatBani : Int
  taxesExcludedBySpecialLaw : Bool
  incidentalExpensesBani : Int
  separateContractLinkedExpensesBani : Int
  discountAmountBani : Int
  discountGrantedAtChargeability : Bool
  damagesOrPenaltyBani : Int
  damagesAboveNegotiatedPrice : Bool
  lateInterestBani : Int
  lateInterestAfterSupply : Bool
  returnablePackagingBani : Int
  packagingCirculatesWithoutInvoicing : Bool
  passThroughPaidOrCollectedOnBehalfBani : Int
  passThroughStrictNameAndAccount : Bool
deriving DecidableEq, Repr

inductive Art286_289Scenario where
  | domesticSupplyBaseArt286
      (basis : Art286ValuationBasis)
      (adjustments : Art286InclusionsAndExclusions)
      (affiliated : Option Art286_2MarketValueFacts)
  | icaBaseArt288
      (isDeemedTransferArt273_2a : Bool)
      (basis : Art286ValuationBasis)
      (adjustments : Art286InclusionsAndExclusions)
      (romanianExciseDueOrPaidBani : Int)
      (dispatchMsRefundedExciseBani : Int)
      (ancillaryExpensesBorneBySellerHg33 : Option Bool := none)
      (affiliated : Option Art286_2MarketValueFacts := none)
  | importBaseArt289
      (customsValueBani : Int)
      (taxesAbroadAndAtImportExclVatBani : Int)
      (ancillaryToFirstDestBani : Int)
      (onwardEuTransportBani : Int)
      (onwardEuDestKnownAtImport : Bool)
      (alreadyIncludedInCustomsValueBani : Int)
      (discountBani : Int)
      (discountAtChargeability : Bool)
      (damagesBani : Int)
      (damagesAbovePrice : Bool)
      (lateInterestBani : Int)
      (lateInterestAfterSupply : Bool)
      (returnablePackagingBani : Int)
      (packagingWithoutInvoicing : Bool)
      (exclusionsKnownAtImportChargeabilityHg34 : Option Bool := none)
      (exclusionsAlreadyNettedInCustomsValue : Option Bool := none)
  | baseAdjustmentArt287
      (eventKind : Art287EventKind)
      (adjustmentYear : Int)
      (adjustmentMonth : Nat)
      (adjustmentDay : Nat)
      (referenceYear : Option Int)
      (referenceMonth : Option Nat)
      (referenceDay : Option Nat)
      (isBankruptcyBefore2019Unclosed : Option Bool)
      (isAffiliatedArt7Pct26 : Option Bool)
      (claimValueBani : Nat)
      (hasCommercialRecoveryMeasures : Option Bool)
      (hasActiveJudicialProceedings : Option Bool)
      (priorAdjustedBaseBani : Int)
      (subsequentCollectedBani : Int)
      (abandonedJudicialBeforeFinalRuling : Option Bool)
      (bankruptcyOrConfirmedPlanAffectingClaimArt287_d : Option Bool := none)
      (subsequentCollectionIncludesVat : Option Bool := none)
      (originalInvoiceVatRatePct : Option Nat := none)
deriving DecidableEq, Repr

structure Art286_289Result where
  taxableBaseRatBani : Option Rat
  marketValueOverrideApplied : Bool
  marketValueFloorUsedArt286_2 : Option Int
  excludedAmountsTotalBani : Option Int
  adjustmentEligibleArt287 : Option Bool
  reopensSubsequentVerification : Bool
  reversalRequiredBaseBani : Option Rat
  requiresFixedAssetNormsProcedure : Bool
deriving DecidableEq, Repr

private def evalArt286BaseElements (isIca : Bool) (basis : Art286ValuationBasis)
    (adj : Art286InclusionsAndExclusions) : Verdict (Rat × Int × Bool) :=
  -- returns (baseRatBani, verifiedExclusionsBani, requiresFixedAssetNorms)
  if adj.taxesAndDutiesExclVatBani < 0 || adj.incidentalExpensesBani < 0 ||
     adj.separateContractLinkedExpensesBani < 0 || adj.discountAmountBani < 0 ||
     adj.damagesOrPenaltyBani < 0 || adj.lateInterestBani < 0 ||
     adj.returnablePackagingBani < 0 || adj.passThroughPaidOrCollectedOnBehalfBani < 0 then
    .blocked (.conflict 286101 286101)
  else
    let coreRes : Verdict (Rat × Bool) :=
      match basis with
      | .standardConsiderationArt286_1a c s =>
          if c < 0 || s < 0 then .blocked (.conflict 286101 286101)
          else .value (((c + s : Int) : Rat), false)
      | .compulsoryCompensationArt286_1b comp =>
          if comp < 0 then .blocked (.conflict 286101 286101)
          else .value ((comp : Rat), false)
      | .selfSupplyOrTransferGoodsArt286_1c purchOpt costOpt isFixed bookOpt depOpt =>
          if isFixed then
            -- HG 1/2016 Title VII pct. 30(3): for Art. 270(4)-(5) tangible fixed assets,
            -- taxable base is book entry value minus accounting depreciation (0 if fully depreciated)!
            match bookOpt, depOpt with
            | some book, some dep =>
                if book < 0 || dep < 0 || dep > book then .blocked (.conflict 286101 286101)
                else .value (((book - dep : Int) : Rat), true)
            | _, _ =>
                let miss : List FactKey :=
                  (if bookOpt.isNone then
                    [if isIca then .inputFact "sc_ica_base_art288_basis_self_supply_or_transfer_goods_art286_1c_fixed_asset_book_value_lei" []
                     else .inputFact "sc_domestic_supply_base_art286_basis_self_supply_or_transfer_goods_art286_1c_fixed_asset_book_value_lei" []]
                   else []) ++
                  (if depOpt.isNone then
                    [if isIca then .inputFact "sc_ica_base_art288_basis_self_supply_or_transfer_goods_art286_1c_fixed_asset_accounting_depreciation_lei" []
                     else .inputFact "sc_domestic_supply_base_art286_basis_self_supply_or_transfer_goods_art286_1c_fixed_asset_accounting_depreciation_lei" []]
                   else [])
                .blocked (.missing miss)
          else
            match purchOpt, costOpt with
            | some p, _ =>
                if p < 0 then .blocked (.conflict 286101 286101)
                else .value ((p : Rat), false)
            | none, some c =>
                if c < 0 then .blocked (.conflict 286101 286101)
                else .value ((c : Rat), false)
            | none, none =>
                .blocked (.missing [
                  if isIca then .inputFact "sc_ica_base_art288_basis_self_supply_or_transfer_goods_art286_1c_purchase_price_or_similar_lei" []
                  else .inputFact "sc_domestic_supply_base_art286_basis_self_supply_or_transfer_goods_art286_1c_purchase_price_or_similar_lei" [],
                  if isIca then .inputFact "sc_ica_base_art288_basis_self_supply_or_transfer_goods_art286_1c_cost_price_at_supply_lei" []
                  else .inputFact "sc_domestic_supply_base_art286_basis_self_supply_or_transfer_goods_art286_1c_cost_price_at_supply_lei" []
                ])
      | .deemedFreeServicesArt286_1d exp =>
          if exp < 0 then .blocked (.conflict 286101 286101)
          else .value ((exp : Rat), false)
      | .multiPurposeVoucherArt286_1f paidOpt faceOpt addNet pct =>
          if addNet < 0 then .blocked (.conflict 286102 286102)
          else match paidOpt, faceOpt with
          | some p, _ =>
              if p < 0 then .blocked (.conflict 286102 286102)
              else .value (exactNetFromGross (p : Rat) pct + (addNet : Rat), false)
          | none, some f =>
              if f < 0 then .blocked (.conflict 286102 286102)
              else .value (exactNetFromGross (f : Rat) pct + (addNet : Rat), false)
          | none, none =>
              .blocked (.missing [
                if isIca then .inputFact "sc_ica_base_art288_basis_multi_purpose_voucher_art286_1f_voucher_amount_paid_lei" []
                else .inputFact "sc_domestic_supply_base_art286_basis_multi_purpose_voucher_art286_1f_voucher_amount_paid_lei" [],
                if isIca then .inputFact "sc_ica_base_art288_basis_multi_purpose_voucher_art286_1f_voucher_face_value_lei" []
                else .inputFact "sc_domestic_supply_base_art286_basis_multi_purpose_voucher_art286_1f_voucher_face_value_lei" []
              ])
    Core.Verdict.bind coreRes fun (coreBase, isFixed) =>
      let incTaxes : Int := if adj.taxesExcludedBySpecialLaw then 0 else adj.taxesAndDutiesExclVatBani
      let incTotal : Int := incTaxes + adj.incidentalExpensesBani + adj.separateContractLinkedExpensesBani
      -- Art. 286(4)(a)-(e): only subtract/exclude when statutory qualifying condition holds!
      let discountDeducted : Int := if adj.discountGrantedAtChargeability then adj.discountAmountBani else 0
      let damagesAddedIfPartOfPrice : Int := if adj.damagesAboveNegotiatedPrice then 0 else adj.damagesOrPenaltyBani
      let interestAddedIfPreSupply : Int := if adj.lateInterestAfterSupply then 0 else adj.lateInterestBani
      let packagingAddedIfInvoiced : Int := if adj.packagingCirculatesWithoutInvoicing then 0 else adj.returnablePackagingBani
      let passThroughAddedIfOwnAccount : Int := if adj.passThroughStrictNameAndAccount then 0 else adj.passThroughPaidOrCollectedOnBehalfBani
      let verifiedExcluded : Int :=
        discountDeducted +
        (if adj.damagesAboveNegotiatedPrice then adj.damagesOrPenaltyBani else 0) +
        (if adj.lateInterestAfterSupply then adj.lateInterestBani else 0) +
        (if adj.packagingCirculatesWithoutInvoicing then adj.returnablePackagingBani else 0) +
        (if adj.passThroughStrictNameAndAccount then adj.passThroughPaidOrCollectedOnBehalfBani else 0)
      let rawBase : Rat :=
        coreBase + (incTotal : Rat) - (discountDeducted : Rat) +
        ((damagesAddedIfPartOfPrice + interestAddedIfPreSupply +
          packagingAddedIfInvoiced + passThroughAddedIfOwnAccount : Int) : Rat)
      -- Reconcile inputs: never silently clamp a discount exceeding the gross base to 0!
      if rawBase < 0 then .blocked (.conflict 286104 286104)
      else .value (rawBase, verifiedExcluded, isFixed)

private def evalArt286_2AffiliatedOverride (isIca : Bool) (rawBase : Rat)
    (affOpt : Option Art286_2MarketValueFacts) : Verdict (Rat × Bool × Option Int) :=
  match affOpt with
  | none => .value (rawBase, false, none)
  | some aff =>
      if !aff.isAffiliatedArt7Pct26 then
        .value (rawBase, false, none)
      else
        let mvRes : Verdict (Int × Option Int) :=
          match aff.comparableIndependentPriceBani with
          | some cmp =>
              if cmp < 0 then .blocked (.conflict 286103 286103)
              else .value (cmp, none)
          | none =>
              if aff.isSupplyOfGoods then
                match aff.goodsPurchasePriceBani, aff.goodsCostPriceBani with
                | some p, _ =>
                    if p < 0 then .blocked (.conflict 286103 286103)
                    else .value (p, some p)
                | none, some c =>
                    if c < 0 then .blocked (.conflict 286103 286103)
                    else .value (c, some c)
                | none, none =>
                    .blocked (.missing [
                      if isIca then .inputFact "sc_ica_base_art288_affiliated_comparable_independent_price_lei" []
                      else .inputFact "sc_domestic_supply_base_art286_affiliated_comparable_independent_price_lei" [],
                      if isIca then .inputFact "sc_ica_base_art288_affiliated_goods_purchase_price_lei" []
                      else .inputFact "sc_domestic_supply_base_art286_affiliated_goods_purchase_price_lei" [],
                      if isIca then .inputFact "sc_ica_base_art288_affiliated_goods_cost_price_lei" []
                      else .inputFact "sc_domestic_supply_base_art286_affiliated_goods_cost_price_lei" []
                    ])
              else
                match aff.serviceFullCostBani with
                | some scost =>
                    if scost < 0 then .blocked (.conflict 286103 286103)
                    else .value (scost, some scost)
                | none =>
                    .blocked (.missing [
                      if isIca then .inputFact "sc_ica_base_art288_affiliated_comparable_independent_price_lei" []
                      else .inputFact "sc_domestic_supply_base_art286_affiliated_comparable_independent_price_lei" [],
                      if isIca then .inputFact "sc_ica_base_art288_affiliated_service_full_cost_lei" []
                      else .inputFact "sc_domestic_supply_base_art286_affiliated_service_full_cost_lei" []
                    ])
        Core.Verdict.bind mvRes fun (mvBani, floorUsed) =>
          let mvRat : Rat := (mvBani : Rat)
          if mvRat < rawBase then
            -- Overvaluation (Art. 286(2)(c)): ONLY supplierHasFullDeductionRight is decisive!
            match aff.supplierHasFullDeductionRight with
            | none =>
                .blocked (.missing [
                  if isIca then .inputFact "sc_ica_base_art288_affiliated_supplier_has_full_deduction_right" []
                  else .inputFact "sc_domestic_supply_base_art286_affiliated_supplier_has_full_deduction_right" []
                ])
            | some false => .value (mvRat, true, floorUsed)
            | some true => .value (rawBase, false, floorUsed)
          else if rawBase < mvRat then
            -- Undervaluation (Art. 286(2)(a)-(b)): check decisive branches first, then ask ONLY the next decisive fact!
            if aff.buyerHasFullDeductionRight == some false then
              .value (mvRat, true, floorUsed)
            else if aff.supplierHasFullDeductionRight == some false && aff.supplyIsExemptArt292 == some true then
              .value (mvRat, true, floorUsed)
            else if aff.buyerHasFullDeductionRight == some true &&
                    (aff.supplierHasFullDeductionRight == some true || aff.supplyIsExemptArt292 == some false) then
              .value (rawBase, false, floorUsed)
            else if aff.buyerHasFullDeductionRight.isNone then
              .blocked (.missing [
                if isIca then .inputFact "sc_ica_base_art288_affiliated_buyer_has_full_deduction_right" []
                else .inputFact "sc_domestic_supply_base_art286_affiliated_buyer_has_full_deduction_right" []
              ])
            else if aff.supplyIsExemptArt292.isNone then
              .blocked (.missing [
                if isIca then .inputFact "sc_ica_base_art288_affiliated_supply_is_exempt_art292" []
                else .inputFact "sc_domestic_supply_base_art286_affiliated_supply_is_exempt_art292" []
              ])
            else
              .blocked (.missing [
                if isIca then .inputFact "sc_ica_base_art288_affiliated_supplier_has_full_deduction_right" []
                else .inputFact "sc_domestic_supply_base_art286_affiliated_supplier_has_full_deduction_right" []
              ])
          else
            .value (rawBase, false, floorUsed)

private def evalNetRecoveryReversalArt287 (priorAdjBani subCollBani : Int)
    (incVatOpt : Option Bool) (origPctOpt : Option Nat) : Verdict Rat :=
  if priorAdjBani == 0 || subCollBani == 0 then
    .value 0
  else
    match incVatOpt with
    | none => .blocked (.missing [.inputFact "sc_base_adjustment_art287_subsequent_collection_includes_vat" []])
    | some false => .value (min (priorAdjBani : Rat) (subCollBani : Rat))
    | some true =>
        match origPctOpt with
        | none => .blocked (.missing [.inputFact "sc_base_adjustment_art287_original_invoice_vat_rate_pct" []])
        | some pct =>
            let netRec := exactNetFromGross (subCollBani : Rat) pct
            .value (min (priorAdjBani : Rat) netRec)

/-- **Rule 3 (`Arts. 286(1)–(4)`, `287`, `288(1)–(2)`, `289(1)–(3)`, `HG pct. 30–34`, `CPF Art. 75`, `CPC Art. 181`)**:
    Computes domestic (`Art. 286` incl. `HG pct. 30(3)` depreciated fixed assets & `Art. 286(2)` market value floors),
    ICA (`Art. 288` incl. `HG pct. 33` seller-borne freight & `Art. 286(2)` affiliated valuation), and import
    (`Art. 289` incl. overlap cap and `HG pct. 34` known-at-chargeability & no-double-netting exclusions) VAT taxable bases,
    and evaluates `Art. 287(a)-(f)` adjustments including bankruptcy/reorganization-plan verification, `CPC Art. 181(1)(3)`
    + `CPF Art. 75` 12-month anniversaries, and gross-vs-net subsequent collection reversals. -/
def evalArt286To289TaxableBaseAndAdjustments (sc : Art286_289Scenario) : Verdict Art286_289Result :=
  match sc with
  | .domesticSupplyBaseArt286 basis adj affOpt =>
      Core.Verdict.bind (evalArt286BaseElements false basis adj) fun (rawBase, exclTotal, isFixed) =>
        Core.Verdict.bind (evalArt286_2AffiliatedOverride false rawBase affOpt) fun (finalBase, mvApplied, floorUsed) =>
          .value {
            taxableBaseRatBani := some finalBase
            marketValueOverrideApplied := mvApplied
            marketValueFloorUsedArt286_2 := floorUsed
            excludedAmountsTotalBani := some exclTotal
            adjustmentEligibleArt287 := none
            reopensSubsequentVerification := false
            reversalRequiredBaseBani := none
            requiresFixedAssetNormsProcedure := isFixed
          }
  | .icaBaseArt288 isDeemed273_2a basis adj roExcise refExcise sellerBorneHg33Opt affOpt =>
      if (basis matches .deemedFreeServicesArt286_1d _) ||
          affOpt.any (fun facts => facts.isAffiliatedArt7Pct26 && !facts.isSupplyOfGoods) then
        .blocked (.conflict 288102 288102)
      else if roExcise < 0 || refExcise < 0 then .blocked (.conflict 288101 288101)
      else
        -- HG pct. 33: transport/insurance/packaging ancillary expenses enter ICA base ONLY if borne by seller!
        let hasAncillary : Bool := decide (adj.incidentalExpensesBani > 0 || adj.separateContractLinkedExpensesBani > 0)
        let adjRes : Verdict Art286InclusionsAndExclusions :=
          if !hasAncillary then .value adj
          else match sellerBorneHg33Opt with
          | none => .blocked (.missing [.inputFact "sc_ica_base_art288_ancillary_expenses_borne_by_seller_hg33" []])
          | some true => .value adj
          | some false =>
              .value { adj with incidentalExpensesBani := 0, separateContractLinkedExpensesBani := 0 }
        Core.Verdict.bind adjRes fun effAdj =>
          if isDeemed273_2a then
            -- Art. 288(1) sentence 2: Art. 273(2)(a) transfer uses Art. 286(1)(c) + Art. 286(3)
            match basis with
            | .selfSupplyOrTransferGoodsArt286_1c _ _ _ _ _ =>
                Core.Verdict.bind (evalArt286BaseElements true basis effAdj) fun (base286, exclTotal, isFixed) =>
                  let icaBase := base286 + (roExcise : Rat) - (refExcise : Rat)
                  if icaBase < 0 then .blocked (.conflict 288101 288101)
                  else
                    .value {
                      taxableBaseRatBani := some icaBase
                      marketValueOverrideApplied := false
                      marketValueFloorUsedArt286_2 := none
                      excludedAmountsTotalBani := some exclTotal
                      adjustmentEligibleArt287 := none
                      reopensSubsequentVerification := false
                      reversalRequiredBaseBani := none
                      requiresFixedAssetNormsProcedure := isFixed
                    }
            | _ => .blocked (.conflict 288101 288101)
          else
            Core.Verdict.bind (evalArt286BaseElements true basis effAdj) fun (base286, exclTotal, isFixed) =>
              Core.Verdict.bind (evalArt286_2AffiliatedOverride true base286 affOpt) fun (mvBase, mvApplied, floorUsed) =>
                let icaBase := mvBase + (roExcise : Rat) - (refExcise : Rat)
                if icaBase < 0 then .blocked (.conflict 288101 288101)
                else
                  .value {
                    taxableBaseRatBani := some icaBase
                    marketValueOverrideApplied := mvApplied
                    marketValueFloorUsedArt286_2 := floorUsed
                    excludedAmountsTotalBani := some exclTotal
                    adjustmentEligibleArt287 := none
                    reopensSubsequentVerification := false
                    reversalRequiredBaseBani := none
                    requiresFixedAssetNormsProcedure := isFixed
                  }
  | .importBaseArt289 custVal taxesAbroad toFirst onwardEu knownAtImp alreadyIn disc discAtExig dam damAbove intAmt intAfter pack packNoInv knownHg34Opt alreadyNettedOpt =>
      if custVal < 0 || taxesAbroad < 0 || toFirst < 0 || onwardEu < 0 ||
         alreadyIn < 0 || disc < 0 || dam < 0 || intAmt < 0 || pack < 0 then
        .blocked (.conflict 289101 289101)
      else
        let ancillary := toFirst + (if knownAtImp then onwardEu else 0)
        -- Only ancillary costs included in customs value overlap. Duties under (1) are distinct.
        if alreadyIn > min ancillary custVal then
          .blocked (.conflict 289101 289101)
        else
          let grossBase : Int := custVal + taxesAbroad + ancillary - alreadyIn
          let candExcl286abcd : Int :=
            (if discAtExig then disc else 0) +
            (if damAbove then dam else 0) +
            (if intAfter then intAmt else 0) +
            (if packNoInv then pack else 0)
          if candExcl286abcd == 0 then
            .value {
              taxableBaseRatBani := some (grossBase : Rat)
              marketValueOverrideApplied := false
              marketValueFloorUsedArt286_2 := none
              excludedAmountsTotalBani := some 0
              adjustmentEligibleArt287 := none
              reopensSubsequentVerification := false
              reversalRequiredBaseBani := none
              requiresFixedAssetNormsProcedure := false
            }
          else
            -- HG pct. 34(1)-(2): Art. 286(4)(a)-(d) excluded ONLY if known at import chargeability (Art. 285),
            -- and never subtracted twice if already netted out of customs value!
            match knownHg34Opt with
            | none => .blocked (.missing [.inputFact "sc_import_base_art289_exclusions_known_at_import_chargeability_hg34" []])
            | some false =>
                .value {
                  taxableBaseRatBani := some (grossBase : Rat)
                  marketValueOverrideApplied := false
                  marketValueFloorUsedArt286_2 := none
                  excludedAmountsTotalBani := some 0
                  adjustmentEligibleArt287 := none
                  reopensSubsequentVerification := false
                  reversalRequiredBaseBani := none
                  requiresFixedAssetNormsProcedure := false
                }
            | some true =>
                match alreadyNettedOpt with
                | none => .blocked (.missing [.inputFact "sc_import_base_art289_exclusions_already_netted_in_customs_value" []])
                | some true =>
                    .value {
                      taxableBaseRatBani := some (grossBase : Rat)
                      marketValueOverrideApplied := false
                      marketValueFloorUsedArt286_2 := none
                      excludedAmountsTotalBani := some candExcl286abcd
                      adjustmentEligibleArt287 := none
                      reopensSubsequentVerification := false
                      reversalRequiredBaseBani := none
                      requiresFixedAssetNormsProcedure := false
                    }
                | some false =>
                    if candExcl286abcd > grossBase then
                      .blocked (.conflict 289101 289101)
                    else
                      .value {
                        taxableBaseRatBani := some ((grossBase - candExcl286abcd : Int) : Rat)
                        marketValueOverrideApplied := false
                        marketValueFloorUsedArt286_2 := none
                        excludedAmountsTotalBani := some candExcl286abcd
                        adjustmentEligibleArt287 := none
                        reopensSubsequentVerification := false
                        reversalRequiredBaseBani := none
                        requiresFixedAssetNormsProcedure := false
                      }
  | .baseAdjustmentArt287 evKind ay am ad ryOpt rmOpt rdOpt pre2019UnclosedOpt affOpt claimBani commOpt judOpt priorAdjBani subCollBani abandJudOpt bankOrPlanOpt collIncVatOpt origVatPctOpt =>
      if !validDate ay am ad then .blocked (.conflict 287101 287101)
      else if ymd ay am ad < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
      else if priorAdjBani < 0 || subCollBani < 0 then
        .blocked (.conflict 287101 287101)
      else
        let adjDay := ymd ay am ad
        match evKind with
        | .cancelBeforeSupplyArt287_a | .refusalOrPostCancelArt287_b
        | .postSupplyDiscountArt287_c | .returnedPackagingArt287_e =>
            .value {
              taxableBaseRatBani := none
              marketValueOverrideApplied := false
              marketValueFloorUsedArt286_2 := none
              excludedAmountsTotalBani := none
              adjustmentEligibleArt287 := some true
              reopensSubsequentVerification := false
              reversalRequiredBaseBani := some 0
              requiresFixedAssetNormsProcedure := false
            }
        | .insolvencyOrBadDebtArt287_d =>
            Core.Verdict.bind (evalNetRecoveryReversalArt287 priorAdjBani subCollBani collIncVatOpt origVatPctOpt) fun revRat =>
              match bankOrPlanOpt with
              | none => .blocked (.missing [.inputFact "sc_base_adjustment_art287_bankruptcy_or_confirmed_plan_affecting_claim_art287_d" []])
              | some false =>
                  .value {
                    taxableBaseRatBani := none
                    marketValueOverrideApplied := false
                    marketValueFloorUsedArt286_2 := none
                    excludedAmountsTotalBani := none
                    adjustmentEligibleArt287 := some false
                    reopensSubsequentVerification := false
                    reversalRequiredBaseBani := some revRat
                    requiresFixedAssetNormsProcedure := false
                  }
              | some true =>
                  match ryOpt, rmOpt, rdOpt with
                  | some ry, some rm, some rd =>
                      if !validDate ry rm rd then .blocked (.conflict 287101 287101)
                      else
                        let jDay := ymd ry rm rd
                        let opened := decide (jDay ≤ adjDay)
                        let normalEnd := ymd (ry + 6) 1 1
                        let specialEnd := ymd 2024 1 1
                        let eligRes : Verdict Bool :=
                          if jDay < ymd 2019 1 1 then
                            match pre2019UnclosedOpt with
                            | none => .blocked (.missing [.inputFact "sc_base_adjustment_art287_is_bankruptcy_before2019_unclosed" []])
                            | some true => .value (opened && decide (adjDay < specialEnd))
                            | some false => .value (opened && decide (adjDay < normalEnd))
                          else .value (opened && decide (adjDay < normalEnd))
                        Core.Verdict.bind eligRes fun elig =>
                          .value {
                            taxableBaseRatBani := none
                            marketValueOverrideApplied := false
                            marketValueFloorUsedArt286_2 := none
                            excludedAmountsTotalBani := none
                            adjustmentEligibleArt287 := some elig
                            reopensSubsequentVerification := elig
                            reversalRequiredBaseBani := some revRat
                            requiresFixedAssetNormsProcedure := false
                          }
                  | _, _, _ =>
                      let miss : List FactKey :=
                        (if ryOpt.isNone then [.inputFact "sc_base_adjustment_art287_reference_year" []] else []) ++
                        (if rmOpt.isNone then [.inputFact "sc_base_adjustment_art287_reference_month" []] else []) ++
                        (if rdOpt.isNone then [.inputFact "sc_base_adjustment_art287_reference_day" []] else [])
                      .blocked (.missing miss)
        | .unpaidIndividualArt287_f =>
            -- Art. 287(f) requires a strictly positive unpaid claim balance!
            if claimBani == 0 then .blocked (.conflict 287101 287101)
            else match ryOpt, rmOpt, rdOpt with
            | some ry, some rm, some rd =>
                if !validDate ry rm rd then .blocked (.conflict 287101 287101)
                else
                  -- CPC Art. 181(1)(3): 12 months from Feb 29 ends on Feb 28 of next year;
                  -- CPF Art. 75 / CPC Art. 181(2): if end date is non-working, rolls to next working day!
                  let annivRaw := addOneYearClamped ry rm rd
                  let annivDayRes : Verdict Day :=
                    if annivRaw + 7 < adjDay || adjDay ≤ annivRaw then .value annivRaw
                    else evalNextWorkingDayVerdict annivRaw
                  Core.Verdict.bind annivDayRes fun annivDay =>
                    let fiveYrEnd := ymd (ry + 6) 1 1
                    let timingOk := decide (annivDay < adjDay && adjDay < fiveYrEnd)
                    -- Reversal check: > 1,000 lei judicial abandonment reverses the ENTIRE prior adjustment;
                    -- otherwise convert gross collection to net recovered base!
                    let revRes : Verdict Rat :=
                      if claimBani > 100000 && priorAdjBani > 0 then
                        match abandJudOpt with
                        | none => .blocked (.missing [.inputFact "sc_base_adjustment_art287_abandoned_judicial_before_final_ruling" []])
                        | some true => .value (priorAdjBani : Rat)
                        | some false =>
                            evalNetRecoveryReversalArt287 priorAdjBani subCollBani collIncVatOpt origVatPctOpt
                      else
                        evalNetRecoveryReversalArt287 priorAdjBani subCollBani collIncVatOpt origVatPctOpt
                    Core.Verdict.bind revRes fun revRat =>
                      let proofOpt := if claimBani ≤ 100000 then commOpt else judOpt
                      -- Abandonment cancels relief even when the proceedings were initially proved.
                      let abandoned := claimBani > 100000 && abandJudOpt == some true
                      if abandoned || !timingOk || affOpt == some true || proofOpt == some false then
                        .value {
                          taxableBaseRatBani := none
                          marketValueOverrideApplied := false
                          marketValueFloorUsedArt286_2 := none
                          excludedAmountsTotalBani := none
                          adjustmentEligibleArt287 := some false
                          reopensSubsequentVerification := false
                          reversalRequiredBaseBani := some revRat
                          requiresFixedAssetNormsProcedure := false
                        }
                      else if affOpt.isNone then
                        .blocked (.missing [.inputFact "sc_base_adjustment_art287_is_affiliated_art7_pct26" []])
                      else if proofOpt.isNone then
                        if claimBani ≤ 100000 then
                          .blocked (.missing [.inputFact "sc_base_adjustment_art287_has_commercial_recovery_measures" []])
                        else
                          .blocked (.missing [.inputFact "sc_base_adjustment_art287_has_active_judicial_proceedings" []])
                      else
                        .value {
                          taxableBaseRatBani := none
                          marketValueOverrideApplied := false
                          marketValueFloorUsedArt286_2 := none
                          excludedAmountsTotalBani := none
                          adjustmentEligibleArt287 := some true
                          reopensSubsequentVerification := true
                          reversalRequiredBaseBani := some revRat
                          requiresFixedAssetNormsProcedure := false
                        }
            | _, _, _ =>
                let miss : List FactKey :=
                  (if ryOpt.isNone then [.inputFact "sc_base_adjustment_art287_reference_year" []] else []) ++
                  (if rmOpt.isNone then [.inputFact "sc_base_adjustment_art287_reference_month" []] else []) ++
                  (if rdOpt.isNone then [.inputFact "sc_base_adjustment_art287_reference_day" []] else [])
                .blocked (.missing miss)

/-! ## 6. Rule 4 — Foreign Currency Conversion (`Art. 290(1)–(2)`, `HG pct. 35`) -/

inductive Art290FxSource where
  | customsValuationRateArt290_1
  | bnrOfficialRate
  | ecbOfficialRate
  | commercialSettlementBankRate
deriving DecidableEq, Repr

inductive Art290FallbackFxSource where
  | bnrOfficialRate
  | ecbOfficialRate
deriving DecidableEq, Repr

inductive Art290OperationKind where
  | importOfGoodsArt290_1
  | accrualDomesticOrIcaArt290_2
  | cashAccountingArt290_2
  | baseAdjustmentArt287LockArt282_9_10
  | multiTrancheAdvanceAndDeliveryHg35
deriving DecidableEq, Repr

structure Art290Result where
  effectiveSource : Art290FxSource
  referenceRateDay : Day
  effectiveRateRonPerUnit : Rat
  convertedBaseRon : Rat
  usesHypotheticalGeneralChargeDate : Bool
  fallbackFromUnstipulatedBankRate : Bool
  locksOriginalBaseFxRate : Bool
deriving DecidableEq, Repr

/-- **Rule 4 (`Art. 290(1)–(2)`, `HG pct. 35`)**:
    Selects the permitted FX source and reference date (customs valuation rate for imports;
    BNR, ECB with mandatory EUR cross-conversion for non-EUR currencies, or contractually stipulated
    settlement bank with typed BNR/ECB fallback when unstipulated; hypothetical general chargeability
    date under cash accounting; original FX lock with chronology check under `Art. 287`; and
    enforced `HG pct. 35` advance FX lock whenever a positive advance amount is supplied). -/
def evalArt290ForeignCurrencyConversion
    (opKind : Art290OperationKind)
    (chosenSource : Art290FxSource)
    (bankRateSpecifiedInContract : Option Bool)
    (generalChargeabilityDay : Day)
    (originalBaseChargeDay : Option Day)
    (totalForeignAmount : Rat)
    (advanceForeignAmount : Rat)
    (isNonEurForeignCurrency : Bool)
    (primaryRateRonPerUnit : Rat)
    (advanceRateRonPerUnit : Option Rat)
    (ecbRonPerEur : Option Rat)
    (ecbForeignPerEur : Option Rat)
    (fallbackBnrOrEcbRate : Option Rat)
    (fallbackSourceIfBankNotInContract : Option Art290FallbackFxSource := none) : Verdict Art290Result :=
  -- `Art. 290(2)`: the rate "valabil la data la care intervine exigibilitatea taxei".
  if generalChargeabilityDay < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else if totalForeignAmount < 0 || advanceForeignAmount < 0 || advanceForeignAmount > totalForeignAmount then
    .blocked (.conflict 290101 290101)
  else match opKind with
  | .importOfGoodsArt290_1 =>
      if advanceForeignAmount > 0 then .blocked (.conflict 290101 290101)
      else if chosenSource != .customsValuationRateArt290_1 then
        .blocked (.conflict 290102 290102)
      else if primaryRateRonPerUnit ≤ 0 then
        .blocked (.conflict 290103 290103)
      else
        .value {
          effectiveSource := .customsValuationRateArt290_1
          referenceRateDay := generalChargeabilityDay
          effectiveRateRonPerUnit := primaryRateRonPerUnit
          convertedBaseRon := totalForeignAmount * primaryRateRonPerUnit
          usesHypotheticalGeneralChargeDate := false
          fallbackFromUnstipulatedBankRate := false
          locksOriginalBaseFxRate := false
        }
  | _ =>
      if chosenSource == .customsValuationRateArt290_1 then
        .blocked (.conflict 290102 290102)
      else
        -- Resolve reference date (reject original base date later than adjustment date!)
        let refDayRes : Verdict (Day × Bool × Bool) :=
          match opKind with
          | .cashAccountingArt290_2 => .value (generalChargeabilityDay, true, false)
          | .baseAdjustmentArt287LockArt282_9_10 =>
              match originalBaseChargeDay with
              | none => .blocked (.missing [.inputFact "original_base_charge_date" []])
              | some od =>
                  if od > generalChargeabilityDay then .blocked (.conflict 290105 290105)
                  else .value (od, false, true)
          | _ => .value (generalChargeabilityDay, false, false)
        Core.Verdict.bind refDayRes fun (refDay, usesHypo, locksOrig) =>
          -- Resolve effective FX source and rate
          let srcRateRes : Verdict (Art290FxSource × Rat × Bool) :=
            match chosenSource with
            | .bnrOfficialRate =>
                if primaryRateRonPerUnit ≤ 0 then .blocked (.conflict 290103 290103)
                else .value (.bnrOfficialRate, primaryRateRonPerUnit, false)
            | .ecbOfficialRate =>
                if isNonEurForeignCurrency then
                  match ecbRonPerEur, ecbForeignPerEur with
                  | some ronEur, some forEur =>
                      if ronEur ≤ 0 || forEur ≤ 0 then .blocked (.conflict 290104 290104)
                      else .value (.ecbOfficialRate, ronEur / forEur, false)
                  | _, _ =>
                      let miss : List FactKey :=
                        (if ecbRonPerEur.isNone then [.inputFact "ecb_ron_per_eur" []] else []) ++
                        (if ecbForeignPerEur.isNone then [.inputFact "ecb_foreign_per_eur" []] else [])
                      .blocked (.missing miss)
                else
                  if primaryRateRonPerUnit ≤ 0 then .blocked (.conflict 290103 290103)
                  else .value (.ecbOfficialRate, primaryRateRonPerUnit, false)
            | .commercialSettlementBankRate =>
                match bankRateSpecifiedInContract with
                | none => .blocked (.missing [.inputFact "bank_rate_specified_in_contract" []])
                | some true =>
                    if primaryRateRonPerUnit ≤ 0 then .blocked (.conflict 290103 290103)
                    else .value (.commercialSettlementBankRate, primaryRateRonPerUnit, false)
                | some false =>
                    -- Art. 290(2) last sentence: if bank rate not stated in contract, require typed BNR or ECB fallback
                    -- and apply the ECB EUR cross-conversion rule when ECB + non-EUR is selected!
                    match fallbackSourceIfBankNotInContract with
                    | none => .blocked (.missing [.inputFact "fallback_source_if_bank_not_in_contract" []])
                    | some .bnrOfficialRate =>
                        match fallbackBnrOrEcbRate with
                        | none => .blocked (.missing [.inputFact "fallback_bnr_or_ecb_rate" []])
                        | some fb =>
                            if fb ≤ 0 then .blocked (.conflict 290103 290103)
                            else .value (.bnrOfficialRate, fb, true)
                    | some .ecbOfficialRate =>
                        if isNonEurForeignCurrency then
                          match ecbRonPerEur, ecbForeignPerEur with
                          | some ronEur, some forEur =>
                              if ronEur ≤ 0 || forEur ≤ 0 then .blocked (.conflict 290104 290104)
                              else .value (.ecbOfficialRate, ronEur / forEur, true)
                          | _, _ =>
                              let miss : List FactKey :=
                                (if ecbRonPerEur.isNone then [.inputFact "ecb_ron_per_eur" []] else []) ++
                                (if ecbForeignPerEur.isNone then [.inputFact "ecb_foreign_per_eur" []] else [])
                              .blocked (.missing miss)
                        else
                          match fallbackBnrOrEcbRate with
                          | none => .blocked (.missing [.inputFact "fallback_bnr_or_ecb_rate" []])
                          | some fb =>
                              if fb ≤ 0 then .blocked (.conflict 290103 290103)
                              else .value (.ecbOfficialRate, fb, true)
            | .customsValuationRateArt290_1 => .blocked (.conflict 290102 290102)
          Core.Verdict.bind srcRateRes fun (effSrc, effRate, fellBack) =>
            -- Enforce HG pct. 35 advance FX lock across ALL non-import routes whenever advanceForeignAmount > 0!
            if opKind == .multiTrancheAdvanceAndDeliveryHg35 || advanceForeignAmount > 0 then
              match advanceRateRonPerUnit with
              | none => .blocked (.missing [.inputFact "advance_rate_ron_per_unit" []])
              | some advRate =>
                  if advRate ≤ 0 then .blocked (.conflict 290103 290103)
                  else
                    let baseRon :=
                      advanceForeignAmount * advRate +
                      (totalForeignAmount - advanceForeignAmount) * effRate
                    .value {
                      effectiveSource := effSrc
                      referenceRateDay := refDay
                      effectiveRateRonPerUnit := effRate
                      convertedBaseRon := baseRon
                      usesHypotheticalGeneralChargeDate := usesHypo
                      fallbackFromUnstipulatedBankRate := fellBack
                      locksOriginalBaseFxRate := locksOrig
                    }
            else
              .value {
                effectiveSource := effSrc
                referenceRateDay := refDay
                effectiveRateRonPerUnit := effRate
                convertedBaseRon := totalForeignAmount * effRate
                usesHypotheticalGeneralChargeDate := usesHypo
                fallbackFromUnstipulatedBankRate := fellBack
                locksOriginalBaseFxRate := locksOrig
              }

/-! ## 7. Rule 5 — VAT Rates (21% / 11%), Cash-Accounting Rate Selection, Rate Regularization,
    Import/ICA Rate Linkage & Notarial Housing Register Gate
    (`Arts. 291(1)–(2), (3^2)–(3^5), (3^8), (4)–(8)`, `HG pct. 36–39`) -/

inductive Art291ItemCategory where
  | standardGoodsOrServices
  | humanMedicinesArt291_2a
  | foodOrLiveAnimalsArt291_2b
      (listedCnCode : Bool)
      (isAlcoholic : Bool)
      (isNonAlcoholicCn2202 : Bool)
      (hasAddedSugar : Bool)
      (totalSugarMgPer100g : Nat)
      (isInfantFormula : Bool)
      (isFoodSupplementLaw56_2021 : Bool)
      (isHg37_5DualUseCnCode : Option Bool := none)
      (hasHg37_6To8FoodUseOrAnnex4Proof : Option Bool := none)
  | waterAndSewerageArt291_2c
  | irrigationWaterArt291_2d
  | nonChemicalAgriculturalInputsOrServicesArt291_2e
  | chemicalFertilizersPesticidesArt291_2f
  | booksNewspapersMagazinesArt291_2g
      (predominantlyVideoOrMusicAudio : Bool)
      (adsContentExceedsHalfHg38 : Bool)
      (hasIsbnIsmnOrIssnHg38 : Option Bool := none)
  | culturalSitesZoosBotanicalArt291_2h
  | firewoodOrWoodPelletsArt291_2ij
      (isLooseSawdustOrWoodWaste : Bool)
      (buyerIsFinalHeatingUserWithDeclaration : Bool)
  | districtHeatingArt291_2k (qualifyingConsumerCategory1To4 : Bool)
  | socialHousingElderlyOrChildrenArt291_2l
      (hasNotarizedSocialUseDeclarationHg37_20 : Option Bool := none)
  | hotelAccommodationOrCampingArt291_2m
  | restaurantOrCateringArt291_2n (isAlcoholic : Bool) (isNonAlcoholicCn2202 : Bool)
  | beeFeedProteinOrSugarMixArt291_2o (totalSugarMgPer100g : Nat)
deriving DecidableEq, Repr

inductive Art291NotaryRegisterStatus where
  | passedSingleDwellingRegisterCheckSubjectToSubstantiveEligibility
  | failedRegisterSingleDwellingCheckMustApplyApplicableStandardRate
  | exceeded600kCeilingMustApplyApplicableStandardRate
deriving DecidableEq, Repr

inductive Art291TransactionRoute where
  | domesticAccrualArt291_4
      (earlyTriggerKind : Art282ChargeabilityTrigger)
      (chargeableEventYear : Int)
      (chargeableEventMonth : Nat)
      (chargeableEventDay : Nat)
      (earlyChargeYear : Option Int)
      (earlyChargeMonth : Option Nat)
      (earlyChargeDay : Option Nat)
  | domesticCashAccountingArt291_5
      (chargeableEventYear : Int)
      (chargeableEventMonth : Nat)
      (chargeableEventDay : Nat)
      (earlyInvoiceOrAdvanceYear : Option Int)
      (earlyInvoiceOrAdvanceMonth : Option Nat)
      (earlyInvoiceOrAdvanceDay : Option Nat)
      (cashCollectionDay : Option Day)
  | importOfGoodsArt291_7
      (importChargeYear : Int)
      (importChargeMonth : Nat)
      (importChargeDay : Nat)
  | icaArt291_8
      (icaChargeYear : Int)
      (icaChargeMonth : Nat)
      (icaChargeDay : Nat)
      (hadEarlyInvoiceBeforeDelivery : Bool)
  | notaryHousingRegisterGateArt291_3s5_3s8
      (is2024UnifiedRegisterArt291_3s8 : Bool)
      (dwellingValueExclVatLei : Rat)
      (registerConfirmsSingleReducedDwelling : Option Bool)
      (historicalReducedRatePct : Nat)
deriving DecidableEq, Repr

structure Art291Result where
  initialRateReferenceDay : Option Day
  deliveryOrFinalRateReferenceDay : Option Day
  initialRatePct : Option Nat
  finalRatePct : Option Nat
  requiresRateRegularizationArt291_6 : Bool
  initialNetBaseRon : Option Rat
  netBaseRon : Option Rat
  initialVatRon : Option Rat
  finalVatRon : Option Rat
  regularizationDeltaVatRon : Option Rat
  notaryMustApplyStandardRateFallback : Bool
  notaryRegisterDecision : Option Art291NotaryRegisterStatus
deriving DecidableEq, Repr

/-- Pure services and local Romanian immovable buildings cannot be imported (`Art. 291(7)`) or acquired as ICAs (`Art. 291(8)`). -/
private def isServiceOrLocalImmovableOnlyArt291 : Art291ItemCategory → Bool
  | .hotelAccommodationOrCampingArt291_2m => true
  | .restaurantOrCateringArt291_2n _ _ => true
  | .culturalSitesZoosBotanicalArt291_2h => true
  | .socialHousingElderlyOrChildrenArt291_2l _ => true
  | _ => false

/-- Live post-`2025-08-01` (Law 141/2025) reduced-rate eligibility (`11%` vs `21%`), including
    `Law 199/2026` effective `2026-10-18` for `Art. 291(2)(o)` bee feed, `HG pct. 37(5)-(9)` dual-use
    food/Annex 4 proof, `HG pct. 38` ISBN/ISMN/ISSN identifiers, and `HG pct. 37(20)` notarized social-use declaration. -/
def isReduced11Art291 (year : Int) (month day : Nat) : Art291ItemCategory → Verdict Bool
  | .standardGoodsOrServices => .value false
  | .humanMedicinesArt291_2a => .value true
  | .foodOrLiveAnimalsArt291_2b listed alc nc2202 addedSug sugarMg infant supp isDualUseOpt hasProofOpt =>
      if !listed || alc || nc2202 || supp || (addedSug && !decide (sugarMg < 10000) && !infant) then
        .value false
      else match isDualUseOpt with
      | none => .blocked (.missing [.inputFact "item_category_food_or_live_animals_art291_2b_is_hg37_5_dual_use_cn_code" []])
      | some false => .value true
      | some true =>
          match hasProofOpt with
          | none => .blocked (.missing [.inputFact "item_category_food_or_live_animals_art291_2b_has_hg37_6_to8_food_use_or_annex4_proof" []])
          | some false => .value false
          | some true => .value true
  | .waterAndSewerageArt291_2c => .value true
  | .irrigationWaterArt291_2d => .value true
  | .nonChemicalAgriculturalInputsOrServicesArt291_2e => .value true
  | .chemicalFertilizersPesticidesArt291_2f => .value (decide (year ≤ 2031)) -- statutory-date: Codul fiscal Art. 291(3^3) (Legea nr. 141/2025)
  | .booksNewspapersMagazinesArt291_2g vidMus adsHalf hasIdOpt =>
      if vidMus || adsHalf then .value false
      else match hasIdOpt with
      | none => .blocked (.missing [.inputFact "item_category_books_newspapers_magazines_art291_2g_has_isbn_ismn_or_issn_hg38" []])
      | some false => .value false
      | some true => .value true
  | .culturalSitesZoosBotanicalArt291_2h => .value true
  | .firewoodOrWoodPelletsArt291_2ij loose finalDecl =>
      .value (decide (year ≤ 2029) && (!loose || finalDecl)) -- statutory-date: Codul fiscal Art. 291(3^4) (Legea nr. 141/2025)
  | .districtHeatingArt291_2k qual => .value (qual && (decide (month ≥ 11) || decide (month ≤ 3)))
  | .socialHousingElderlyOrChildrenArt291_2l hasNotarizedOpt =>
      match hasNotarizedOpt with
      | none => .blocked (.missing [.inputFact "item_category_social_housing_elderly_or_children_art291_2l_has_notarized_social_use_declaration_hg37_20" []])
      | some false => .value false
      | some true => .value true
  | .hotelAccommodationOrCampingArt291_2m => .value true
  | .restaurantOrCateringArt291_2n alc nc2202 => .value (!alc && !nc2202)
  | .beeFeedProteinOrSugarMixArt291_2o sugarMg =>
      -- Law 199/2026 added Art. 291(2)(o) effective 18 October 2026!
      .value (decide (ymd year month day ≥ ymd 2026 10 18) && decide (10000 < sugarMg))

/-- A scheduled rate in whole percent. -/
private def ratePct (rate : Rate) : Nat := rate.num * 100 / rate.den

/-- The rate class of an item under the list of `Art. 291(2)-(3)` in force until `2025-07-31`
    (`Legea nr. 227/2015` as amended by `Legea nr. 254/2024`): `some false` for the `9%` rate of alin. (2),
    `some true` for the `5%` rate of alin. (3), `none` for the standard rate.
    - Food supplements fall under alin. (2) lit. e) "produse utilizate pentru a completa sau înlocui
      alimentele", and bee feed under "hrana pentru albine".
    - A high-sugar food with added sugar is blocked on `disputed 291108`: lit. e) pct. 3 keeps the `9%`
      rate for "cozonacul, biscuiții", and the category does not say whether it is one of them.
    - Where the answer turns on `HG nr. 1/2016` Titlul VII pct. 37(5)-(9), 37(20) or 38, whose wording
      before `HG nr. 602/2025` (in force `2025-08-01`) is not stored, the day is blocked on the missing text. -/
private def earlierRateClassArt291 (year : Int) (month : Nat) : Art291ItemCategory → Verdict (Option Bool)
  | .standardGoodsOrServices => .value none
  | .humanMedicinesArt291_2a => .value (some false)
  | .foodOrLiveAnimalsArt291_2b listed alc nc2202 addedSug sugarMg infant _ isDualUseOpt _ =>
      if !listed || alc || nc2202 then .value none
      else if addedSug && !decide (sugarMg < 10000) && !infant then .blocked (.disputed 291108)
      else if isDualUseOpt == some false then .value (some false)
      else .blocked (.missing [.historicalText 291 100])
  | .waterAndSewerageArt291_2c => .value (some false)
  | .irrigationWaterArt291_2d => .value (some false)
  | .nonChemicalAgriculturalInputsOrServicesArt291_2e => .value (some false)
  | .chemicalFertilizersPesticidesArt291_2f => .value (if year ≤ 2031 then some false else none) -- statutory-date: Codul fiscal Art. 291(3^3) (Legea nr. 141/2025)
  | .booksNewspapersMagazinesArt291_2g vidMus adsHalf _ =>
      if vidMus || adsHalf then .value none else .blocked (.missing [.historicalText 291 100])
  | .culturalSitesZoosBotanicalArt291_2h => .value (some true)
  | .firewoodOrWoodPelletsArt291_2ij loose finalDecl =>
      .value (if year ≤ 2029 && (!loose || finalDecl) then some true else none) -- statutory-date: Codul fiscal Art. 291(3^4) (Legea nr. 141/2025)
  | .districtHeatingArt291_2k qual =>
      .value (if qual && (month ≥ 11 || month ≤ 3) then some true else none)
  | .socialHousingElderlyOrChildrenArt291_2l _ => .blocked (.missing [.historicalText 291 100])
  | .hotelAccommodationOrCampingArt291_2m => .value (some false)
  | .restaurantOrCateringArt291_2n alc nc2202 => .value (if !alc && !nc2202 then some false else none)
  | .beeFeedProteinOrSugarMixArt291_2o _ => .value (some false)

/-- The rate of an item category on a day, read from the dated schedules of `Art. 291`:
    - a day before the first day the stored text governs is blocked as before coverage;
    - on a covered day before `2025-08-01` the item list in force then (`earlierRateClassArt291`);
    - from `2025-08-01` (`Legea nr. 141/2025` art. II pct. 42) the reduced rate of alin. (2) for a listed
      item and the standard rate otherwise. -/
private def evalRateOnYMD (y : Int) (m d : Nat) (cat : Art291ItemCategory) : Verdict (Day × Nat) :=
  if !validDate y m d then .blocked (.conflict 291101 291101)
  else
    let day := ymd y m d
    if day < RoFiscal.Parameters.Vat.standardVatRate.earliest.first then
      .blocked (.beforeCoverage RoFiscal.Parameters.Vat.standardVatRate.earliest.first)
    else if day < ymd 2025 8 1 then
      Core.Verdict.bind (earlierRateClassArt291 y m cat) fun cls =>
        match cls with
        | none => (RoFiscal.Parameters.Vat.standardVatRate.eval day).map fun rate => (day, ratePct rate)
        | some false => (RoFiscal.Parameters.Vat.reducedVatRate.eval day).map fun rate => (day, ratePct rate)
        | some true =>
            Core.Verdict.bind (RoFiscal.Parameters.Vat.secondReducedVatRate.eval day) fun r =>
              match r with
              | some rate => .value (day, ratePct rate)
              | none => .blocked (.missing [.historicalText 291 3])
    else
      Core.Verdict.bind (isReduced11Art291 y m d cat) fun isRed =>
        ((if isRed then RoFiscal.Parameters.Vat.reducedVatRate
          else RoFiscal.Parameters.Vat.standardVatRate).eval day).map fun rate => (day, ratePct rate)

private def computeTwoStageAmounts (amountRon : Rat) (incVat : Bool) (initPct finalPct : Nat)
    (hasEarly : Bool) : Rat × Rat × Rat × Rat × Rat × Bool :=
  let initNet := if incVat then exactNetFromGross amountRon initPct else amountRon
  let finalNet := if incVat then exactNetFromGross amountRon finalPct else amountRon
  let initVat := if incVat then exactVatFromGross amountRon initPct else exactVatFromNet amountRon initPct
  let finalVat := if incVat then exactVatFromGross amountRon finalPct else exactVatFromNet amountRon finalPct
  let regNeeded := hasEarly && (initPct != finalPct)
  let delta := if regNeeded then finalVat - initVat else 0
  (initNet, finalNet, initVat, finalVat, delta, regNeeded)

/-- The days whose rate `Art. 291(4)-(8)` applies on a route: the chargeable event, an import or acquisition
    day, and an earlier invoice or advance. The notary register route carries no day. -/
private def art291RouteDays : Art291TransactionRoute → List (Int × Nat × Nat)
  | .domesticAccrualArt291_4 _ y m d cy cm cd | .domesticCashAccountingArt291_5 y m d cy cm cd _ =>
      (y, m, d) :: match cy, cm, cd with
        | some a, some b, some c => [(a, b, c)]
        | _, _, _ => []
  | .importOfGoodsArt291_7 y m d | .icaArt291_8 y m d _ => [(y, m, d)]
  | .notaryHousingRegisterGateArt291_3s5_3s8 _ _ _ _ => []

/-- **Rule 5 (`Arts. 291(1)–(2), (3^2)–(3^5), (3^8), (4)–(8)`, `HG pct. 36–39`, `Law 199/2026`)**:
    Computes the applicable VAT rate (`21%` standard / `11%` reduced from 1 Aug 2025 under Law 141/2025,
    with `Law 199/2026` effective 18 Oct 2026 for `(2)(o)` bee feed, `HG pct. 37(5)-(9)` dual-use/Annex 4
    checks, `HG pct. 38` ISBN/ISMN/ISSN checks, and `HG pct. 37(20)` notarized social-use declaration),
    selects rate-reference dates for accrual (`Art. 291(4)`), cash accounting (`Art. 291(5)` — invariant to
    collection date!), imports (`Art. 291(7)`, goods only), and ICAs (`Art. 291(8)`, goods only, zero
    regularization per `HG pct. 39(1)`), computes two-stage `HG pct. 36`/`pct. 39(2)` gross-price-preserving
    `Art. 291(6)` rate regularization, and evaluates the `Art. 291(3^5)/(3^8)` notarial housing register gate
    without fabricating historical rates or bypassing `Law 141/2025 Art. III` substantive transition rules. -/
def evalArt291VatRateAndRegularization
    (route : Art291TransactionRoute)
    (itemCategory : Art291ItemCategory)
    (amountRon : Rat)
    (amountIncludesVatHg36 : Bool) : Verdict Art291Result :=
  if (art291RouteDays route).any (fun (y, m, d) => validDate y m d && ymd y m d < firstCoveredDay) then
    .blocked (.beforeCoverage firstCoveredDay)
  else if amountRon < 0 then .blocked (.conflict 291103 291103)
  else match route with
  | .domesticAccrualArt291_4 trig ey em ed cyOpt cmOpt cdOpt =>
      Core.Verdict.bind (evalRateOnYMD ey em ed itemCategory) fun (evDay, finalPct) =>
        let initRes : Verdict (Day × Nat × Bool) :=
          match trig with
          | .earlyInvoiceArt282_2a | .advancePaymentArt282_2b | .vendingCashExtractionArt282_2c =>
              match cyOpt, cmOpt, cdOpt with
              | some cy, some cm, some cd =>
                  Core.Verdict.bind (evalRateOnYMD cy cm cd itemCategory) fun (chDay, initPct) =>
                    if trig == .vendingCashExtractionArt282_2c then
                      if chDay < evDay then .blocked (.conflict 291104 291104)
                      else .value (chDay, initPct, true)
                    else
                      if chDay > evDay then .blocked (.conflict 291104 291104)
                      else .value (chDay, initPct, true)
              | _, _, _ =>
                  let miss : List FactKey :=
                    (if cyOpt.isNone then [.inputFact "route_domestic_accrual_art291_4_early_charge_year" []] else []) ++
                    (if cmOpt.isNone then [.inputFact "route_domestic_accrual_art291_4_early_charge_month" []] else []) ++
                    (if cdOpt.isNone then [.inputFact "route_domestic_accrual_art291_4_early_charge_day" []] else [])
                  .blocked (.missing miss)
          | .generalChargeableEventArt282_1 =>
              match cyOpt, cmOpt, cdOpt with
              | none, none, none => .value (evDay, finalPct, false)
              | some cy, some cm, some cd =>
                  if cy == ey && cm == em && cd == ed then .value (evDay, finalPct, false)
                  else .blocked (.conflict 291107 291107)
              | _, _, _ => .blocked (.conflict 291107 291107)
          | _ => .blocked (.conflict 291107 291107)
        Core.Verdict.bind initRes fun (initDay, initPct, hasEarly) =>
          let (initNet, finalNet, initVat, finalVat, delta, regNeeded) :=
            computeTwoStageAmounts amountRon amountIncludesVatHg36 initPct finalPct hasEarly
          .value {
            initialRateReferenceDay := some initDay
            deliveryOrFinalRateReferenceDay := some evDay
            initialRatePct := some initPct
            finalRatePct := some finalPct
            requiresRateRegularizationArt291_6 := regNeeded
            initialNetBaseRon := some initNet
            netBaseRon := some finalNet
            initialVatRon := some initVat
            finalVatRon := some finalVat
            regularizationDeltaVatRon := some delta
            notaryMustApplyStandardRateFallback := false
            notaryRegisterDecision := none
          }
  | .domesticCashAccountingArt291_5 ey em ed earlyYOpt earlyMOpt earlyDOpt _collDayOpt =>
      -- Art. 291(5): rate at chargeable event, OR at earlier pre-supply invoice/advance — NEVER collection date!
      Core.Verdict.bind (evalRateOnYMD ey em ed itemCategory) fun (evDay, finalPct) =>
        let initRes : Verdict (Day × Nat × Bool) :=
          match earlyYOpt, earlyMOpt, earlyDOpt with
          | none, none, none => .value (evDay, finalPct, false)
          | some cy, some cm, some cd =>
              Core.Verdict.bind (evalRateOnYMD cy cm cd itemCategory) fun (earlyDay, initPct) =>
                if earlyDay < evDay then .value (earlyDay, initPct, true)
                else .value (evDay, finalPct, false)
          | _, _, _ => .blocked (.conflict 291101 291101)
        Core.Verdict.bind initRes fun (initDay, initPct, hasEarly) =>
          let (initNet, finalNet, initVat, finalVat, delta, regNeeded) :=
            computeTwoStageAmounts amountRon amountIncludesVatHg36 initPct finalPct hasEarly
          .value {
            initialRateReferenceDay := some initDay
            deliveryOrFinalRateReferenceDay := some evDay
            initialRatePct := some initPct
            finalRatePct := some finalPct
            requiresRateRegularizationArt291_6 := regNeeded
            initialNetBaseRon := some initNet
            netBaseRon := some finalNet
            initialVatRon := some initVat
            finalVatRon := some finalVat
            regularizationDeltaVatRon := some delta
            notaryMustApplyStandardRateFallback := false
            notaryRegisterDecision := none
          }
  | .importOfGoodsArt291_7 iy im id =>
      if isServiceOrLocalImmovableOnlyArt291 itemCategory then
        .blocked (.conflict 291106 291106)
      else
        -- Art. 291(7): import bears the Romanian domestic supply rate for the identical good!
        Core.Verdict.bind (evalRateOnYMD iy im id itemCategory) fun (impDay, pct) =>
          let netBase := if amountIncludesVatHg36 then exactNetFromGross amountRon pct else amountRon
          let vatAmt := if amountIncludesVatHg36 then exactVatFromGross amountRon pct else exactVatFromNet amountRon pct
          .value {
            initialRateReferenceDay := some impDay
            deliveryOrFinalRateReferenceDay := some impDay
            initialRatePct := some pct
            finalRatePct := some pct
            requiresRateRegularizationArt291_6 := false
            initialNetBaseRon := some netBase
            netBaseRon := some netBase
            initialVatRon := some vatAmt
            finalVatRon := some vatAmt
            regularizationDeltaVatRon := some 0
            notaryMustApplyStandardRateFallback := false
            notaryRegisterDecision := none
          }
  | .icaArt291_8 cy cm cd _hadEarly =>
      if isServiceOrLocalImmovableOnlyArt291 itemCategory then
        .blocked (.conflict 291106 291106)
      else
        -- Art. 291(8) + HG pct. 39(1): Romanian domestic rate at ICA chargeability date; NO rate regularization!
        Core.Verdict.bind (evalRateOnYMD cy cm cd itemCategory) fun (chDay, pct) =>
          let netBase := if amountIncludesVatHg36 then exactNetFromGross amountRon pct else amountRon
          let vatAmt := if amountIncludesVatHg36 then exactVatFromGross amountRon pct else exactVatFromNet amountRon pct
          .value {
            initialRateReferenceDay := some chDay
            deliveryOrFinalRateReferenceDay := some chDay
            initialRatePct := some pct
            finalRatePct := some pct
            requiresRateRegularizationArt291_6 := false
            initialNetBaseRon := some netBase
            netBaseRon := some netBase
            initialVatRon := some vatAmt
            finalVatRon := some vatAmt
            regularizationDeltaVatRon := some 0
            notaryMustApplyStandardRateFallback := false
            notaryRegisterDecision := none
          }
  | .notaryHousingRegisterGateArt291_3s5_3s8 is2024Reg dwellingValLei regConfirmsOpt histRedPct =>
      -- Returns ONLY the Art. 291(3^5)/(3^8) notarial register gate decision (never fabricates 21% on 2023 deeds
      -- or certifies 5%/9% from the register alone without supply-date and Law 141/2025 Art. III transition proof)!
      if dwellingValLei < 0 then .blocked (.conflict 291103 291103)
      else if histRedPct != 5 && histRedPct != 9 then .blocked (.conflict 291105 291105)
      else if !is2024Reg && histRedPct != 5 then .blocked (.conflict 291105 291105)
      else if dwellingValLei > 600000 then
        .value {
          initialRateReferenceDay := none
          deliveryOrFinalRateReferenceDay := none
          initialRatePct := none
          finalRatePct := none
          requiresRateRegularizationArt291_6 := false
          initialNetBaseRon := none
          netBaseRon := none
          initialVatRon := none
          finalVatRon := none
          regularizationDeltaVatRon := none
          notaryMustApplyStandardRateFallback := true
          notaryRegisterDecision := some .exceeded600kCeilingMustApplyApplicableStandardRate
        }
      else match regConfirmsOpt with
      | none => .blocked (.missing [.inputFact "route_notary_housing_register_gate_art291_3s5_3s8_register_confirms_single_reduced_dwelling" []])
      | some false =>
          .value {
            initialRateReferenceDay := none
            deliveryOrFinalRateReferenceDay := none
            initialRatePct := none
            finalRatePct := none
            requiresRateRegularizationArt291_6 := false
            initialNetBaseRon := none
            netBaseRon := none
            initialVatRon := none
            finalVatRon := none
            regularizationDeltaVatRon := none
            notaryMustApplyStandardRateFallback := true
            notaryRegisterDecision := some .failedRegisterSingleDwellingCheckMustApplyApplicableStandardRate
          }
      | some true =>
          .value {
            initialRateReferenceDay := none
            deliveryOrFinalRateReferenceDay := none
            initialRatePct := none
            finalRatePct := none
            requiresRateRegularizationArt291_6 := false
            initialNetBaseRon := none
            netBaseRon := none
            initialVatRon := none
            finalVatRon := none
            regularizationDeltaVatRon := none
            notaryMustApplyStandardRateFallback := false
            notaryRegisterDecision := some .passedSingleDwellingRegisterCheckSubjectToSubstantiveEligibility
          }

/-! ## 8. Universal Lean 4 Theorems & Kernel Regression Suite -/

/-- **T1 (`Art. 282(7)` Tranche Conservation)**:
    For every valid pre-transition invoice split (entering or exiting cash accounting, full or partial),
    the accrual-governed and cash-accounting-governed tranches sum identically to `totalSupplyGrossBani`. -/
theorem art282_7_tranche_split_conserves_total
    (dir : Art282_7TransitionDirection) (coversFull : Bool) (total pre : Int)
    (out : Art282Result)
    (h : evalArt282CashAccountingLifecycleAndAdjustments
           (.transitionPreInvoicedTrancheArt282_7 dir coversFull total pre) = .value out) :
    ∃ a c, out.accrualTrancheGrossBani = some a ∧
           out.cashAccountingTrancheGrossBani = some c ∧
           a + c = total := by
  dsimp only [evalArt282CashAccountingLifecycleAndAdjustments] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        cases dir <;> cases coversFull
        · exact ⟨pre, total - pre, rfl, rfl, by omega⟩
        · exact ⟨total, 0, rfl, rfl, by omega⟩
        · exact ⟨total - pre, pre, rfl, rfl, by omega⟩
        · exact ⟨0, total, rfl, rfl, by omega⟩

/-- **T2 (`Art. 282(10)(a)-(e)` Cash-Accounting Adjustment Conservation & Total-Cancellation Zero-Deferred)**:
    Restricted to the enumerated `Art. 287(a)-(e)` events (`evKind ≠ .unpaidIndividualArt287_f`):
    - preserves original base parameters,
    - `Art. 287(d)` bad debt NEVER creates an immediate chargeable reduction (`immediate = 0`),
    - `Art. 287(a),(b),(c),(e)` conserve `cancelledDeferred + immediateChargeable = reduction`,
    - total `(a),(b),(e)` cancellations (`isTotalOpt = some true`) cancel the ENTIRE deferred balance (`remaining = 0`). -/
theorem art282_10_cash_adjustment_conservation
    (evKind : Art287EventKind) (ey : Int) (em ed : Nat) (isTotalOpt : Option Bool)
    (origRegDay : Day) (origPct : Nat) (origFxOpt : Option Rat) (defBani redBani : Int)
    (out : Art282Result)
    (h : evalArt282CashAccountingLifecycleAndAdjustments
           (.adjustmentEventArt282_9_10 evKind ey em ed isTotalOpt true origRegDay origPct origFxOpt defBani redBani) =
           .value out) :
    evKind ≠ .unpaidIndividualArt287_f ∧
    out.preservesOriginalBaseParameters = some true ∧
    (evKind = .insolvencyOrBadDebtArt287_d → out.immediateChargeableAdjustmentVatBani = some 0) ∧
    (evKind ≠ .insolvencyOrBadDebtArt287_d →
      ∃ c i, out.cancelledDeferredVatBani = some c ∧
             out.immediateChargeableAdjustmentVatBani = some i ∧
             c + i = redBani) ∧
    ((evKind = .cancelBeforeSupplyArt287_a ∨ evKind = .refusalOrPostCancelArt287_b ∨
      evKind = .returnedPackagingArt287_e) → isTotalOpt = some true →
      out.remainingDeferredVatBani = some 0) := by
  dsimp only [evalArt282CashAccountingLifecycleAndAdjustments] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · cases h
          · rename_i hNotF
            have hNeF : evKind ≠ .unpaidIndividualArt287_f := by
              intro hEq; subst hEq; simp at hNotF
            split at h
            · cases h
            · split at h
              · cases h
              · rename_i hNotUnrec
                cases h
                refine ⟨hNeF, rfl, ?_, ?_, ?_⟩
                · intro hEq; subst hEq; simp
                · intro hNe
                  have hBeq : (evKind == Art287EventKind.insolvencyOrBadDebtArt287_d) = false := by
                    cases hB : (evKind == Art287EventKind.insolvencyOrBadDebtArt287_d)
                    · rfl
                    · exact absurd (beq_iff_eq.mp hB) hNe
                  refine ⟨min defBani redBani, intMax0 (redBani - defBani), rfl, by simp [hBeq], ?_⟩
                  unfold intMax0
                  omega
                · intro hNeed hTot
                  have hNeedTrue : (evKind == Art287EventKind.cancelBeforeSupplyArt287_a ||
                                    evKind == Art287EventKind.refusalOrPostCancelArt287_b ||
                                    evKind == Art287EventKind.returnedPackagingArt287_e) = true := by
                    rcases hNeed with rfl | rfl | rfl <;> rfl
                  have hGe : ¬ (redBani < defBani) := by
                    intro hLt
                    apply hNotUnrec
                    simp [hNeedTrue, hTot, hLt]
                  have hLe : defBani - redBani ≤ 0 := by omega
                  unfold intMax0
                  by_cases hLt : defBani - redBani < 0
                  · simp [hLt]
                  · have hEq0 : defBani - redBani = 0 := by omega
                    simp [hEq0]

/-- **T3 (`HG pct. 36` Gross-to-Net *Suta Marita* Identity)**:
    For every gross amount and every integer VAT rate `pct : Nat`,
    `exactNetFromGross gross pct + exactVatFromGross gross pct = gross`. -/
theorem art291_hg36_net_plus_vat_equals_gross (gross : Rat) (pct : Nat) :
    exactNetFromGross gross pct + exactVatFromGross gross pct = gross := by
  unfold exactNetFromGross exactVatFromGross
  have hGe : (0 : Rat) ≤ (pct : Rat) := Rat.natCast_nonneg
  have hDen : (((100 + pct : Nat) : Rat)) = (100 : Rat) + (pct : Rat) := by
    rw [Rat.natCast_add]; rfl
  have hPos : (0 : Rat) < (100 : Rat) + (pct : Rat) := by grind
  have hNe : (100 : Rat) + (pct : Rat) ≠ 0 := by
    intro h0; rw [h0] at hPos; exact absurd hPos (by decide +kernel)
  rw [hDen]; grind

/-- **T3b (`HG pct. 36` & `pct. 39(2)` Two-Stage Gross-Price Conservation)**:
    Under fixed VAT-inclusive pricing (`incVat = true`), BOTH the initial stage (`initNet + initVat`)
    AND the regularized final stage (`finalNet + finalVat`) conserve the unchanged gross price identically. -/
theorem art291_gross_regularization_conserves_both_stages
    (gross : Rat) (initPct finalPct : Nat) (hasEarly : Bool) :
    let (initNet, finalNet, initVat, finalVat, _, _) :=
      computeTwoStageAmounts gross true initPct finalPct hasEarly
    initNet + initVat = gross ∧ finalNet + finalVat = gross := by
  dsimp only [computeTwoStageAmounts]
  exact ⟨art291_hg36_net_plus_vat_equals_gross gross initPct,
         art291_hg36_net_plus_vat_equals_gross gross finalPct⟩

/-- **T4 (`Art. 291(5)` Cash Accounting Rate Independence from Collection Date)**:
    For any cash-accounting supply, changing the cash collection date NEVER alters the VAT rate
    or regularization outcome under `Art. 291(5)`! -/
theorem art291_5_collection_date_invariant
    (ey : Int) (em ed : Nat) (eY : Option Int) (eM eD : Option Nat) (c1 c2 : Option Day)
    (cat : Art291ItemCategory) (amt : Rat) (incVat : Bool) :
    evalArt291VatRateAndRegularization
      (.domesticCashAccountingArt291_5 ey em ed eY eM eD c1) cat amt incVat =
    evalArt291VatRateAndRegularization
      (.domesticCashAccountingArt291_5 ey em ed eY eM eD c2) cat amt incVat := by
  rfl

/-- **T5 (`Art. 291(7)` Import = Domestic Supply Rate Equivalence for Goods)**:
    For every date and every importable goods `Art291ItemCategory`, importing a good on `(y, m, d)`
    always produces the exact same VAT rate and VAT amount as a domestic accrual supply of that good. -/
theorem art291_7_import_matches_domestic_rate
    (y : Int) (m d : Nat) (cat : Art291ItemCategory) (amt : Rat) (incVat : Bool)
    (outImp outDom : Art291Result)
    (hImp : evalArt291VatRateAndRegularization (.importOfGoodsArt291_7 y m d) cat amt incVat = .value outImp)
    (hDom : evalArt291VatRateAndRegularization (.domesticAccrualArt291_4 .generalChargeableEventArt282_1 y m d none none none) cat amt incVat = .value outDom) :
    outImp.finalRatePct = outDom.finalRatePct ∧ outImp.finalVatRon = outDom.finalVatRon := by
  have hsame : art291RouteDays (.domesticAccrualArt291_4 .generalChargeableEventArt282_1 y m d none none none) =
      art291RouteDays (.importOfGoodsArt291_7 y m d) := by simp [art291RouteDays]
  dsimp only [evalArt291VatRateAndRegularization] at hImp hDom
  rw [hsame] at hDom
  split at hImp
  · cases hImp
  · simp only [*] at hDom
    split at hImp
    · cases hImp
    · simp only [*, ↓reduceIte] at hDom
      split at hImp
      · cases hImp
      · cases hR : evalRateOnYMD y m d cat with
        | blocked b => simp [hR, Core.Verdict.bind] at hImp
        | ask q y1 n1 => simp [hR, Core.Verdict.bind] at hImp
        | value v =>
            rcases v with ⟨day, pct⟩
            simp [hR, Core.Verdict.bind, computeTwoStageAmounts] at hImp hDom
            cases hImp; cases hDom
            exact ⟨rfl, rfl⟩

/-- **T6 (`Art. 291(8)` & `HG pct. 39(1)` ICA Never Regularizes Rates)**:
    Intra-Community acquisitions ALWAYS have `requiresRateRegularizationArt291_6 = false` and
    `regularizationDeltaVatRon = some 0`. -/
theorem art291_8_ica_never_regularizes_rate
    (y : Int) (m d : Nat) (hadEarly : Bool) (cat : Art291ItemCategory) (amt : Rat)
    (incVat : Bool) (out : Art291Result)
    (h : evalArt291VatRateAndRegularization (.icaArt291_8 y m d hadEarly) cat amt incVat = .value out) :
    out.requiresRateRegularizationArt291_6 = false ∧ out.regularizationDeltaVatRon = some 0 := by
  dsimp only [evalArt291VatRateAndRegularization] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases hR : evalRateOnYMD y m d cat with
        | blocked b => simp [hR, Core.Verdict.bind] at h
        | ask q y1 n1 => simp [hR, Core.Verdict.bind] at h
        | value v =>
            rcases v with ⟨day, pct⟩
            simp [hR, Core.Verdict.bind] at h
            cases h
            exact ⟨rfl, rfl⟩

/-- **T7 (Concrete Kernel Regression Suite Across All 5 Evaluators & All 10 Review Findings)**. -/
theorem art280_291_kernel_checks :
    -- 1. Finding 1: Art. 281(11) + Art. 283(1)-(2) Nov 2026 ICS -> Nov 30 event, Dec 15 chargeability (even with Oct 25 advance!);
    --    and quarterly ICA Jan 18 + Jan 21 inv -> Feb 25 (322(7)(a)), no inv Feb 15 -> Mar 25 (322(7)(b)), inv on 15th -> invoice trigger!
    (match evalArt280And281ChargeableEventAndRegime
        (.continuousExemptIntraEuGoodsArt281_11 (some false) (some true) (some true) 2026 11 none none)
        none none (some (ymd 2026 10 25)) (some true) (some false)
        false none false none false (some false) false false .monthly with
      | .value o => o.chargeableEventDay == some (ymd 2026 11 30) &&
                    o.taxChargeabilityDay == some (ymd 2026 12 15) &&
                    o.chargeabilityTrigger == .icsFifteenthNextMonthArt283_1 &&
                    o.paymentChargeabilityEffectiveDay == none
      | _ => false) = true ∧
    (match evalArt280And281ChargeableEventAndRegime
        (.icaArt284_1_2 2026 1 18 (some (ymd 2026 1 21)))
        none none none none none false none false none false none false false .quarterly,
      evalArt280And281ChargeableEventAndRegime
        (.icaArt284_1_2 2026 1 18 none)
        none none none none none false none false none false none false false .quarterly,
      evalArt280And281ChargeableEventAndRegime
        (.icaArt284_1_2 2026 1 18 (some (ymd 2026 2 15)))
        none none none none none false none false none false none false false .quarterly with
      | .value o1, .value o2, .value o3 =>
          o1.paymentChargeabilityEffectiveDay == some (ymd 2026 2 25) &&
          o1.paymentPeriodBasis == .icaSwitchMonth1MonthlyArt322_7a &&
          o2.taxChargeabilityDay == some (ymd 2026 2 15) &&
          o2.paymentChargeabilityEffectiveDay == some (ymd 2026 3 25) &&
          o2.paymentPeriodBasis == .icaSwitchMonth2TwoMonthPeriodArt322_7b &&
          o3.chargeabilityTrigger == .icaInvoiceOrSelfInvoiceArt284_2
      | _, _, _ => false) = true ∧
    -- 2. Finding 2: Cash accounting leaves Art. 282(2)(b) advance intact (Oct 12 -> Nov 25, conflicting Nov 25 rejected),
    --    Art. 281(10) with Art. 307(2) excluded from cash pending, SME=true + regimeChanged=false rejected!
    (match evalArt280And281ChargeableEventAndRegime
        (.tangibleGoodsArt281_6 (ymd 2026 11 10) none false false)
        none none (some (ymd 2026 10 12)) (some true) (some false)
        false none true none false (some false) false false .monthly,
      evalArt280And281ChargeableEventAndRegime
        (.tangibleGoodsArt281_6 (ymd 2026 11 10) none false false)
        none none (some (ymd 2026 10 12)) (some true) (some false)
        false none true (some (ymd 2026 11 25)) false (some false) false false .monthly,
      evalArt280And281ChargeableEventAndRegime
        (.continuousReverseChargeServicesArt281_10 (some true) (some true) (some false) 2026 none)
        none none none none none false none true none false (some false) false false .monthly,
      evalArt280And281ChargeableEventAndRegime
        (.tangibleGoodsArt281_6 (ymd 2026 5 10) none false false)
        none none (some (ymd 2026 4 15)) (some true) (some false)
        false none false none false (some false) true false .monthly with
      | .value oAdv, .blocked (.conflict 282111 282111), .value oRc, .blocked (.conflict 280104 280104) =>
          oAdv.taxChargeabilityDay == some (ymd 2026 10 12) &&
          oAdv.paymentChargeabilityEffectiveDay == some (ymd 2026 11 25) &&
          oRc.chargeabilityTrigger == .generalChargeableEventArt282_1
      | _, _, _, _ => false) = true ∧
    -- 3. Finding 3: Dec 2026 5M+0.01 breach evaluated Jan 12, 2027 -> Feb 1 exit; stale 2020 crossing rejected;
    --    March 27 election without timely notice asks 282110; exact prior cap surfaces statutory tension!
    (match evalArt282CashAccountingLifecycleAndAdjustments
        (.eligibilityAndExitArt282_3_to_5 2027 1 12 .alreadyApplyingCashAccounting
          true true false 500000001 300000 .monthly none (some 2026) (some 12) none none),
      evalArt282CashAccountingLifecycleAndAdjustments
        (.eligibilityAndExitArt282_3_to_5 2026 3 15 .alreadyApplyingCashAccounting
          true true false 100000000 510000000 .monthly none (some 2020) (some 2) none none),
      evalArt282CashAccountingLifecycleAndAdjustments
        (.eligibilityAndExitArt282_3_to_5 2026 3 27 .existingRegistrantArt282_3s1a
          true true false 200000000 100000000 .monthly none none none none none),
      evalArt282CashAccountingLifecycleAndAdjustments
        (.eligibilityAndExitArt282_3_to_5 2026 3 15 .existingRegistrantArt282_3s1a
          true true false 450000000 100000000 .monthly none none none none (some true)) with
      | .value oDec, .blocked (.conflict 282104 282104),
        .blocked (.missing [.inputFact "sc_eligibility_and_exit_art282_3_to_5_election_notice_filed_by_day20_art324_12" []]),
        .value oEq =>
          oDec.decision == .activeUntilMandatoryExitAfterFollowingPeriod &&
          oDec.effectiveOrEventDay == some (ymd 2027 2 1) &&
          oEq.decision == .eligibleDisputedPriorYearExactCeilingArt282_3s1a_vs_324_12
      | _, _, _, _ => false) = true ∧
    -- 4. Finding 4: Total (a) cancellation 100 def / 50 red rejected (282108); (f) cash blocked (282199); accrual def=100 rejected (282109)
    (match evalArt282CashAccountingLifecycleAndAdjustments
        (.adjustmentEventArt282_9_10 .cancelBeforeSupplyArt287_a 2026 6 1 (some true) true (ymd 2026 5 1) 21 none 10000 5000),
      evalArt282CashAccountingLifecycleAndAdjustments
        (.adjustmentEventArt282_9_10 .unpaidIndividualArt287_f 2026 6 1 none true (ymd 2025 1 1) 21 none 10000 15000),
      evalArt282CashAccountingLifecycleAndAdjustments
        (.adjustmentEventArt282_9_10 .cancelBeforeSupplyArt287_a 2026 6 1 (some true) false (ymd 2026 5 1) 21 none 10000 5000) with
      | .blocked (.conflict 282108 282108), .blocked (.outOfScope 282199), .blocked (.conflict 282109 282109) => true
      | _, _, _ => false) = true ∧
    -- 5. Finding 5: Fixed asset 10k-8k=2k (HG 30(3)); import overlap 2000>600 rejected; 600 disc on 500 rejected!
    (match evalArt286To289TaxableBaseAndAdjustments
        (.domesticSupplyBaseArt286
          (.selfSupplyOrTransferGoodsArt286_1c (some 1000000) none true (some 1000000) (some 800000))
          ⟨0, false, 0, 0, 0, true, 0, true, 0, true, 0, true, 0, true⟩ none),
      evalArt286To289TaxableBaseAndAdjustments
        (.importBaseArt289 1000000 50000 10000 0 false 200000 0 false 0 false 0 false 0 false none none),
      evalArt286To289TaxableBaseAndAdjustments
        (.domesticSupplyBaseArt286
          (.standardConsiderationArt286_1a 50000 0)
          ⟨0, false, 0, 0, 60000, true, 0, true, 0, true, 0, true, 0, true⟩ none) with
      | .value oFa, .blocked (.conflict 289101 289101), .blocked (.conflict 286104 286104) =>
          oFa.taxableBaseRatBani == some 200000
      | _, _, _ => false) = true ∧
    -- 6. Finding 6: Art. 287(f) zero claim rejected; Feb 29, 2024 -> Feb 28, 2025 eligible on Jul 8, 2026;
    --    605 gross @ 21% on 1,000 adjusted base reverses exact 500 net!
    (match evalArt286To289TaxableBaseAndAdjustments
        (.baseAdjustmentArt287 .unpaidIndividualArt287_f 2026 7 8 (some 2024) (some 2) (some 29)
          none (some false) 0 (some true) none 0 0 none none none none),
      evalArt286To289TaxableBaseAndAdjustments
        (.baseAdjustmentArt287 .unpaidIndividualArt287_f 2026 7 8 (some 2024) (some 2) (some 29)
          none (some false) 121000 none (some true) 100000 60500 (some false) none (some true) (some 21)) with
      | .blocked (.conflict 287101 287101), .value o287 =>
          o287.adjustmentEligibleArt287 == some true &&
          o287.reversalRequiredBaseBani == some 50000
      | _, _ => false) = true ∧
    -- 7. Finding 7: Unstipulated bank + ECB fallback non-EUR uses 5/1.25 = 4 (4,000); cash route enforces 1k@4.5+4k@4.4=22,100;
    --    July 2027 original date on June 2026 adjustment rejected!
    (match evalArt290ForeignCurrencyConversion
        .accrualDomesticOrIcaArt290_2 .commercialSettlementBankRate (some false) (ymd 2026 6 1) none
        1000 0 true 0 none (some 5) (some (5 / 4)) (some (47 / 10)) (some .ecbOfficialRate),
      evalArt290ForeignCurrencyConversion
        .cashAccountingArt290_2 .bnrOfficialRate none (ymd 2026 6 1) none
        5000 1000 false (44 / 10) (some (45 / 10)) none none none none,
      evalArt290ForeignCurrencyConversion
        .baseAdjustmentArt287LockArt282_9_10 .bnrOfficialRate none (ymd 2026 6 1) (some (ymd 2027 7 1))
        1000 0 false 5 none none none none none with
      | .value oFb, .value oAdv, .blocked (.conflict 290105 290105) =>
          oFb.effectiveSource == .ecbOfficialRate && oFb.convertedBaseRon == 4000 &&
          oAdv.convertedBaseRon == 22100
      | _, _, _ => false) = true ∧
    -- 8. Findings 8 & 9: Fixed gross 14,399 (Jul 31 19% -> Aug 2 21%): initVat=2,299, finalVat=2,499, delta=+200;
    --    vending extraction before sale rejected; bee feed Oct 17 -> 21%, Oct 18 -> 11%; import hotel rejected; notary returns register gate only!
    (match evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .earlyInvoiceArt282_2a 2025 8 2 (some 2025) (some 7) (some 31))
        .standardGoodsOrServices 14399 true,
      evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .vendingCashExtractionArt282_2c 2026 6 10 (some 2026) (some 6) (some 5))
        .standardGoodsOrServices 1000 false,
      evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .generalChargeableEventArt282_1 2026 10 17 none none none)
        (.beeFeedProteinOrSugarMixArt291_2o 10001) 1000 false,
      evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .generalChargeableEventArt282_1 2026 10 18 none none none)
        (.beeFeedProteinOrSugarMixArt291_2o 10001) 1000 false,
      evalArt291VatRateAndRegularization
        (.importOfGoodsArt291_7 2026 6 1) .hotelAccommodationOrCampingArt291_2m 1000 false,
      evalArt291VatRateAndRegularization
        (.notaryHousingRegisterGateArt291_3s5_3s8 false 500000 (some false) 5)
        .standardGoodsOrServices 500000 false with
      | .value oGr, .blocked (.conflict 291104 291104), .value oBee17, .value oBee18,
        .blocked (.conflict 291106 291106), .value oNot =>
          oGr.initialVatRon == some 2299 && oGr.finalVatRon == some 2499 &&
          oGr.regularizationDeltaVatRon == some 200 &&
          oBee17.finalRatePct == some 21 && oBee18.finalRatePct == some 11 &&
          oNot.notaryMustApplyStandardRateFallback == true && oNot.finalRatePct == none
      | _, _, _, _, _, _ => false) = true := by
  decide +kernel

/-- On a day before `2025-08-01` the rate comes from the item list in force then, never from the caller:
    a standard supply of 1,000 lei net on 15 March 2025 bears 190 lei, a listed food that is not a dual-use
    good 9%, a museum ticket 5%. A book is blocked on the missing wording of `HG nr. 1/2016` pct. 37 before
    `2025-08-01`, and a high-sugar food on the cozonac dispute. -/
theorem art291_earlier_item_list :
    (match evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .generalChargeableEventArt282_1 2025 3 15 none none none)
        .standardGoodsOrServices 1000 false,
      evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .generalChargeableEventArt282_1 2025 3 15 none none none)
        (.booksNewspapersMagazinesArt291_2g false false (some true)) 1000 false,
      evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .generalChargeableEventArt282_1 2025 7 31 none none none)
        (.foodOrLiveAnimalsArt291_2b true false false false 0 false false (some false) none) 1000 false,
      evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .generalChargeableEventArt282_1 2025 7 31 none none none)
        (.culturalSitesZoosBotanicalArt291_2h) 1000 false,
      evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .generalChargeableEventArt282_1 2025 7 31 none none none)
        (.foodOrLiveAnimalsArt291_2b true false false true 12000 false false (some false) none) 1000 false with
     | .value oStd, .blocked (.missing [.historicalText 291 100]), .value oFood, .value oSite,
       .blocked (.disputed 291108) =>
         oStd.finalRatePct == some 19 && oStd.finalVatRon == some 190 &&
         oFood.finalRatePct == some 9 && oSite.finalRatePct == some 5
     | _, _, _, _, _ => false) = true := by
  decide +kernel

/-- A supplier invoice predating the self-invoice fixes both the charge and the monthly switch.
    A later collection of a partial advance's balance has its own payment deadline. -/
theorem art280_284_invoice_and_advance_dates :
    (match evalArt280And281ChargeableEventAndRegime
        (.icaArt284_1_2 2026 1 18 (some (ymd 2026 2 15)))
        (some (ymd 2026 1 10)) none none none none false none false none false none false false .quarterly with
     | .value out => out.taxChargeabilityDay == some (ymd 2026 1 10) &&
                     out.paymentChargeabilityEffectiveDay == some (ymd 2026 2 25)
     | _ => false) = true ∧
    (let sale := fun day => evalArt280And281ChargeableEventAndRegime
        (.tangibleGoodsArt281_6 (ymd 2026 11 10) none false false)
        none none (some (ymd 2026 10 12)) (some true) (some true)
        false none true (some day) false none false false .monthly
     match sale (ymd 2026 10 11), sale (ymd 2026 11 25) with
     | .blocked (.conflict 282111 282111), .value out =>
       out.paymentChargeabilityEffectiveDay == some (ymd 2026 11 25) &&
       out.remainderPaymentEffectiveDay == some (ymd 2026 12 21)
     | _, _ => false) = true := by
  decide +kernel

/-- Registration-date elections require a separate notice under Art. 324(12). -/
theorem art282_registration_notice :
    (let apply := fun notice => evalArt282CashAccountingLifecycleAndAdjustments
       (.eligibilityAndExitArt282_3_to_5 2026 3 27 .inYearNewRegistrantAtRegArt282_3s1b
         true true false 0 0 .monthly none none none none none notice)
     match apply none, apply (some false), apply (some true) with
     | .blocked (.missing [.inputFact "sc_eligibility_and_exit_art282_3_to_5_election_notice_filed_at_registration_art324_12" []]), .value denied, .value granted =>
       denied.effectiveOrEventDay.isNone && granted.effectiveOrEventDay == some (ymd 2026 3 27)
     | _, _, _ => false) = true := by
  decide +kernel

/-- OUG 8/2026 Art. 9 preserves the ordinary ceiling and applies to both crossing months
    from publication, including a reported crossing assessed after the ceiling changes. -/
example :
    (let assess := fun m d turnover crossing =>
       evalArt282CashAccountingLifecycleAndAdjustments
         (.eligibilityAndExitArt282_3_to_5 2026 m d .alreadyApplyingCashAccounting
           true true false 0 turnover .monthly none (some 2026) (some crossing) none)
     match assess 2 24 450000001 1, assess 2 25 450000001 1, assess 2 28 500000000 2,
           assess 3 1 500000000 2, assess 2 28 500000001 2, assess 3 1 500000000 3 with
     | .value before, .value jan, .value feb, .value march, .value over, .blocked (.conflict 282104 282104) =>
       before.effectiveOrEventDay == some (ymd 2026 3 1) &&
       jan.decision == .activeContinuing && jan.effectiveOrEventDay.isNone &&
       feb.decision == .activeContinuing && feb.applicableCeilingBani == some 450000000 &&
       march.decision == .activeContinuing && march.applicableCeilingBani == some 500000000 &&
       over.effectiveOrEventDay == some (ymd 2026 4 1)
     | _, _, _, _, _, _ => false) = true := by
  decide +kernel

/-- An abandoned claim cannot reopen verification. A duty cannot absorb ancillary expenses,
    and an exempt supply cannot use the domestic accrual rate. -/
theorem art287_291_scope_boundaries :
    (match evalArt286To289TaxableBaseAndAdjustments
        (.baseAdjustmentArt287 .unpaidIndividualArt287_f 2026 7 8 (some 2025) (some 4) (some 10)
          none (some false) 121000 none (some true) 100000 0 (some true)),
      evalArt286To289TaxableBaseAndAdjustments
        (.importBaseArt289 1000000 50000 10000 0 false 10001 0 false 0 false 0 false 0 false),
      evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .icsInvoiceOrSelfInvoiceArt283_1 2026 8 2 none none none)
        .standardGoodsOrServices 1000 false with
     | .value out, .blocked (.conflict 289101 289101), .blocked (.conflict 291107 291107) =>
       out.adjustmentEligibleArt287 == some false && !out.reopensSubsequentVerification &&
       out.reversalRequiredBaseBani == some 100000
     | _, _, _ => false) = true := by
  decide +kernel

/-- A day before coverage is refused before any amount or category is read: an art. 287 adjustment of
    1 June 2024, an import converted on 1 June 2024, an import of a service category in 2024, and a
    negative amount on 31 December 2024. -/
example :
    (match evalArt286To289TaxableBaseAndAdjustments
        (.baseAdjustmentArt287 .postSupplyDiscountArt287_c 2024 6 1 none none none
          none none 0 none none (-1) 0 none none none none) with
      | .blocked (.beforeCoverage d) => d == ymd 2025 1 1
      | _ => false) = true ∧
    (match evalArt290ForeignCurrencyConversion
        .importOfGoodsArt290_1 .customsValuationRateArt290_1 none (ymd 2024 6 1) none
        1000 0 false 5 none none none none none with
      | .blocked (.beforeCoverage d) => d == ymd 2025 1 1
      | _ => false) = true ∧
    (match evalArt291VatRateAndRegularization (.importOfGoodsArt291_7 2024 6 1)
        .hotelAccommodationOrCampingArt291_2m 1000 false,
      evalArt291VatRateAndRegularization
        (.domesticAccrualArt291_4 .generalChargeableEventArt282_1 2024 12 31 none none none)
        .standardGoodsOrServices (-1) false with
      | .blocked (.beforeCoverage d1), .blocked (.beforeCoverage d2) => d1 == ymd 2025 1 1 && d2 == ymd 2025 1 1
      | _, _ => false) = true := by
  decide +kernel

/-- An advance of 2024 governs only where it makes the tax chargeable. The exempt intra-community supply of
    January 2025 is chargeable on 15 February 2025 (`Art. 283(1)-(2)`), a receipt that is no payment of the price
    leaves the supply day, and a payment of the price before the supply blocks before coverage. -/
example :
    (let supply := fun (advanceIsPrice : Option Bool) =>
       evalArt280And281ChargeableEventAndRegime (.tangibleGoodsArt281_6 (ymd 2025 1 10) none false false)
         none none (some (ymd 2024 12 20)) advanceIsPrice none false none false none false (some false)
         false false .monthly
     match evalArt280And281ChargeableEventAndRegime
         (.continuousExemptIntraEuGoodsArt281_11 (some false) (some true) (some true) 2025 1 none none)
         none none (some (ymd 2024 12 31)) none none false none false none false none false false .monthly,
       supply (some false), supply (some true) with
     | .value ics, .value receipt, .blocked (.beforeCoverage d) =>
       ics.taxChargeabilityDay == some (ymd 2025 2 15) &&
       receipt.taxChargeabilityDay == some (ymd 2025 1 10) && d == ymd 2025 1 1
     | _, _, _ => false) = true := by
  decide +kernel

/-- Mixed-year intra-Community supply (`Art. 283`) and acquisition (`Art. 284`): a 2025 delivery
    with a pre-coverage 2024 invoice (`2024-12-31`) must block as `beforeCoverage`, matching
    `Examples/Hg111Examples.evalIcChargeability`. -/
example :
    (match evalArt280And281ChargeableEventAndRegime
        (.continuousExemptIntraEuGoodsArt281_11 (some false) (some true) (some true) 2025 1 none (some (ymd 2024 12 31)))
        none none none none none false none false none false none false false .monthly,
      evalArt280And281ChargeableEventAndRegime
        (.icaArt284_1_2 2025 1 1 (some (ymd 2024 12 31)))
        none none none none none false none false none false none false false .monthly with
     | .blocked (.beforeCoverage d1), .blocked (.beforeCoverage d2) =>
       d1 == ymd 2025 1 1 && d2 == ymd 2025 1 1
     | _, _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art280_291
