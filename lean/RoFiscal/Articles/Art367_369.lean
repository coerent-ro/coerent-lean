-- ABOUTME: Implements Fiscal Code Arts. 367 and 369 (Titlul VIII Section 9: warehousekeeper obligations, high fiscal risk, share/asset disposals, small-producer excess, and authorization annulment, revocation, suspension, re-authorization, and stock liquidation).
-- ABOUTME: Pins all 27 active statutory nodes against RoFiscal.Generated.CF.T09.tree with CPF Art. 75 holiday-adjusted deadlines, pending-vs-inapplicable outcomes, and universal kernel-checked Lean proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Articles.Art349_353
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art367_369

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 27 active leaves of Fiscal Code Arts. 367 (14 leaves) and 369 (13 leaves) from the 10 Dec 2026
snapshot pinned and kernel-verified against `RoFiscal.Generated.CF.T09.tree`.
-/

private def art367_369Cites : List Cite := [
  -- Art. 367 (14 active leaves)
  { art := 36700, para :=  100, textSha := 0xe4579c1aa3255a929ff087999de75879c6c0c7d898dbd849ac04eb925610b759 }, -- Art. 367(1)
  { art := 36700, para :=  101, textSha := 0x2802f3ed5b58e624f1d4c3db71589abf51e142c2ee67181ebeee87ba5a387dcf }, -- Art. 367(1^1)
  { art := 36700, para :=  102, textSha := 0x8d64e4bb2c6286d1d3aa3e7e12db51c365650411c2d3fa41675814f3883961bd }, -- Art. 367(1^2)
  { art := 36700, para :=  103, textSha := 0x3b029cb6fb4c7a5657d6aaf9eec729f0afeda33494cc6f897adcbd0d9229d1dc }, -- Art. 367(1^3)
  { art := 36700, para :=  104, textSha := 0x6a15603f0c723f59fea05a5f5163e7f47bcadbf78efd2d57d9a654a099eb90e5 }, -- Art. 367(1^4)
  { art := 36700, para :=  105, textSha := 0xfaa89b71b8b962ae75346251b3af11e6e66f3c6e6b40daabe47ebf4b047798e0 }, -- Art. 367(1^5)
  { art := 36700, para :=  106, textSha := 0x11a77f0cd91927e8df68cb5c510da4517a360aee4f07f77fb2e917482d3a5c80 }, -- Art. 367(1^6)
  { art := 36700, para :=  200, textSha := 0xc5b324285ce455efaee8eecd9104208c7fb9a63626e5a67d49bb2fde7ac716ba }, -- Art. 367(2)
  { art := 36700, para :=  300, textSha := 0xe7d53044de966f6c1b9feba1b786c5103e9f9119870a9257b5d1de993b0ecc3b }, -- Art. 367(3)
  { art := 36700, para :=  400, textSha := 0xa0b701cbc0608c51c782be5049142ee5e2997a93ed13784c6ef8c2befba7b05b }, -- Art. 367(4)
  { art := 36700, para :=  500, textSha := 0xaab0fbd71ddc46f9b7376a3342ae3a64a0ee4bc6c4a2ebdf04402613b6117234 }, -- Art. 367(5)
  { art := 36700, para :=  600, textSha := 0x6e8e161a8646ae6699b45afc9fc72302ba8f3f0f91e4144f06c899fe3f78b003 }, -- Art. 367(6)
  { art := 36700, para :=  700, textSha := 0x1ec6ab1e510b2d8795cd9a8702ea708c9913a5294f60f20070ada557701bea46 }, -- Art. 367(7)
  { art := 36700, para :=  800, textSha := 0x1d31e14b5ab3122672cb603461daf7f6fb79816c6a4d0bc82ce4b2e665be11a4 }, -- Art. 367(8)
  -- Art. 369 (13 active leaves)
  { art := 36900, para :=  100, textSha := 0x7b8c4144436ac614dd2e5e0e882e6750f1f51f9801acdbf1fa23099912db6075 }, -- Art. 369(1)
  { art := 36900, para :=  200, textSha := 0x438779b6dab7943682148678493c37417341ea41bac2f892f8b11bcea6cf0812 }, -- Art. 369(2)
  { art := 36900, para :=  300, textSha := 0xf26b1fde8ad210a3e7b1a5810f25b30346f1b9b64c2bcdc0676d8d5994402023 }, -- Art. 369(3)
  { art := 36900, para :=  400, textSha := 0xaf6b2256146a559a1113ff030bcdbe09b06e886127e602e3fd23fddb383f6eb9 }, -- Art. 369(4)
  { art := 36900, para :=  401, textSha := 0xc1b77bc1034fd7d72fc098c6f04f1245d7ddf2d683a5e42b79b564e18925d62a }, -- Art. 369(4^1)
  { art := 36900, para :=  500, textSha := 0x94a9adc425eb68b854f4b391c5431a3ce2fe74c2878621a9c3f1879aa8eb8795 }, -- Art. 369(5)
  { art := 36900, para :=  600, textSha := 0x3ef34a60e463acbcf9bc4470efb41a59a6cacd9ad7b9c002640714e9d31dd88f }, -- Art. 369(6)
  { art := 36900, para :=  700, textSha := 0x1440958d0b131d76853bbe66e255cc0f4cda55669cd879a7ea7e38355d2805ee }, -- Art. 369(7)
  { art := 36900, para :=  800, textSha := 0xbf558b47e1035b6108ea2058082792cac1247768b8aa499906aaa19feb3d6c59 }, -- Art. 369(8)
  { art := 36900, para :=  900, textSha := 0xaa6ecb586727d9a1477c396851f5a78d2cc2f250ac558e5b5b189beda340c588 }, -- Art. 369(9)
  { art := 36900, para := 1000, textSha := 0x919da61a0935e3c1ea1a58e65ad035dc1bee7889e9c3b760da27d9f7d0379375 }, -- Art. 369(10)
  { art := 36900, para := 1100, textSha := 0x4a667b7a531e84642c5db8da3f7e7885f82cfb0b5ff271229dacdc96a43c2729 }, -- Art. 369(11)
  { art := 36900, para := 1200, textSha := 0x7cb09dc547d48a95738d5acd2840578bf801802c24289bd77a4f1f156d5e97db }  -- Art. 369(12)
]

theorem art367_369_cites_count : art367_369Cites.length = 27 := by
  decide +kernel

theorem art367_369_cites_fresh :
    art367_369Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art367_369_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 36900, para := 700, textSha := 0x1440958d0b131d76853bbe66e255cc0f4cda55669cd879a7ea7e38355d2805ef } = false := by
  decide +kernel

/-!
## 2. Shared Outcomes (Separating Pending Evidence from Inapplicable) & Calendar Helpers
-/

/-- Four-state boolean outcome separating unresolved missing facts (`pendingEvidence`) from
    genuinely inapplicable conditions (`notApplicable`). -/
inductive Art367BoolStatus where
  | yes
  | no
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact lei amount outcome separating determined figures from pending evidence and inapplicable rows. -/
inductive Art367AmountLeiStatus where
  | determined (amountLei : Rat)
  | requiresDutyBasisReview
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact physical quantity outcome separating determined values from pending evidence and inapplicable rows. -/
inductive Art367QuantityStatus where
  | determined (quantity : Rat)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact calendar date outcome separating determined dates from pending evidence and inapplicable rows. -/
inductive Art367DateStatus where
  | determined (day : Day)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact whole-number count outcome separating determined values from pending evidence and inapplicable rows. -/
inductive Art367NatStatus where
  | determined (count : Nat)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

private def toBoolOut : Option Bool → Art367BoolStatus
  | some true => .yes
  | some false => .no
  | none => .pendingEvidence

private def optAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private def optOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Adds exact calendar months to `d`, clamping month-end days (e.g. Feb 29 -> Feb 28 in non-leap years). -/
private def addMonths (d : Day) (months : Nat) : Day :=
  let (y, m, dom) := Core.dayToYmd d
  let totalM := (m - 1) + months
  let newY := y + ((totalM / 12 : Nat) : Int)
  let newM := (totalM % 12) + 1
  let maxDom := daysInMonth newY newM
  let newDom := if dom ≤ maxDom then dom else maxDom
  ymd newY newM newDom

private def addYears (d : Day) (years : Nat) : Day :=
  addMonths d (years * 12)

private def unwrapVerdictDay : Verdict Day → Option Day
  | .value d => some d
  | _ => none

/-!
## 3. Core Warehousekeeper Obligations, Reserve Exemption & Reporting Deadlines (`Art. 367(1), (2)` + `HG pct. 37, 39`)
-/

inductive Art367WarehouseActivityKind where
  | standardProductionOrStorage
  | smallIndependentProducerOrSmallDistillery
  | exclusiveEmergencyOrStateReserveArt367_2
  | smallIntermediateProducer
  | art364_4ExemptReportingWarehouse
deriving DecidableEq, Repr

inductive Art367CoreCheckKind where
  | monthlyReportingArt367_1_l
  | annualSmallProducerReportingArt367_1_l1
  | authorizationChangeNoticeArt367_1_j
  | operationalObligationsComplianceArt367_1
deriving DecidableEq, Repr

inductive Art367CoreStatus where
  | compliant
  | annualReportNotRequired
  | exemptUnderArt367_2Or364_4
  | nonCompliant
  | needsEvidence
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art367CoreObligationsFacts where
  warehouseKind : Art367WarehouseActivityKind
  checkKind : Art367CoreCheckKind
  -- Reporting period (month/year for Art. 367(1)(l); year for Art. 367(1)(l^1))
  reportingYear : Option Nat
  reportingMonth : Option Nat
  reportSubmittedDay : Option Day
  -- Authorization data change notice (Art. 367(1)(j) & HG pct. 39(1))
  intendedChangeDay : Option Day
  advanceNoticeDay : Option Day
  changeRegisteredAtTradeRegister : Option Bool
  tradeRegisterEffectiveDay : Option Day
  postRegistrationNoticeDay : Option Day
  -- Operational obligations checklist (Art. 367(1)(a)-(k),(m) & HG pct. 39(3^2))
  guaranteeConstitutedArt367_1_a : Option Bool
  securityAndMeasuringMaintainedArt367_1_bc : Option Bool
  supervisedSealsMaintainedArt367_1_c : Option Bool
  lossesInvestigatedAndReportedArt367_1_i : Option Bool
  accurateRecordsAndStockSystemArt367_1_de : Option Bool
  authorityAccessInspectionAndOfficeArt367_1_fgh : Option Bool
  art364ConditionsMaintainedArt367_1_k : Option Bool
  fireSafetyAuthorizedHg39_3_2 : Option Bool
  isHighFiscalRisk : Option Bool
deriving DecidableEq, Repr

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

structure Art367CoreObligationsResult where
  status : Art367CoreStatus
  exemptFromGuaranteeArt367_1_a : Art367BoolStatus
  separateHighRiskGuaranteeRequired : Art367BoolStatus
  exemptFromSecurityDevicesArt367_1_b : Art367BoolStatus
  exemptFromMonthlyReportArt367_1_l : Art367BoolStatus
  statutoryDeadline : Art367DateStatus
  postRegistrationDeadlineHg39_1 : Art367DateStatus
  submissionTimely : Art367BoolStatus
  postRegistrationTimely : Art367BoolStatus
  breachExcludedFromArt369_2_cRevocation : Art367BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 367(1)` operational/reporting obligations and `Art. 367(2)` reserve-warehouse exemptions:
    - `Art. 367(2)`: warehouses authorized exclusively for emergency stocks (Law 85/2018), state reserve,
      or mobilization reserve are exempt from `(1)(a)` (ordinary guarantee; high-risk `(1^1)` remains
      separate), `(1)(b)` (locks/seals/measuring devices), and `(1)(l)` (monthly reporting).
    - `Art. 367(1)(l)` & `HG pct. 39(2)-(3)`: monthly report due 15th of following month (CPF Art. 75
      adjusted via 2025–2032 holiday calendar); expressly excluded from `Art. 369(2)(c)` revocation grounds.
    - `Art. 367(1)(l^1)`: small beer, wine and other fermented beverage producers and small distilleries file by 5 January
      of the following year (CPF Art. 75 adjusted).
    - `Art. 367(1)(j)` & `HG pct. 39(1)`: advance notice at least 5 clear days before the change,
      plus 15 clear days from the actual change (CPF Art. 75 adjusted) for Trade Register changes. -/
private def evalArt367CoreObligationsAndReportingCore (f : Art367CoreObligationsFacts) : Art367CoreObligationsResult :=
  let isReserve := f.warehouseKind == .exclusiveEmergencyOrStateReserveArt367_2
  let isArt364_4 := f.warehouseKind == .art364_4ExemptReportingWarehouse
  -- Paragraph (2) exempts the ordinary guarantee only. Paragraph (1^1) is independent.
  let exA : Art367BoolStatus := if isReserve then .yes else .no
  let exB : Art367BoolStatus := if isReserve then .yes else .no
  let exL : Art367BoolStatus := if isReserve || isArt364_4 then .yes else .no
  let base : Art367CoreObligationsResult :=
    { status := .needsEvidence
      exemptFromGuaranteeArt367_1_a := exA
      separateHighRiskGuaranteeRequired := toBoolOut f.isHighFiscalRisk
      exemptFromSecurityDevicesArt367_1_b := exB
      exemptFromMonthlyReportArt367_1_l := exL
      statutoryDeadline := .notApplicable
      postRegistrationDeadlineHg39_1 := .notApplicable
      submissionTimely := .notApplicable
      postRegistrationTimely := .notApplicable
      breachExcludedFromArt369_2_cRevocation := .no
      missingFacts := [] }
  let report (isMonthly : Bool) :=
    let r := { base with
      breachExcludedFromArt369_2_cRevocation := if isMonthly then .yes else .no }
    let mo := if isMonthly then f.reportingMonth else some 12
    if mo.any (fun m => m < 1 || m > 12) || f.reportingYear.any (· < 2016) then
      { r with status := .invalidInput }
    else match f.reportingYear, mo with
    | some year, some month =>
        let y : Int := if month == 12 then (year : Int) + 1 else year
        let m := if month == 12 then 1 else month + 1
        let due := ymd y m (if isMonthly then 15 else 5)
        if f.reportSubmittedDay.any (· < ymd y m 1) then { r with status := .invalidInput }
        else match unwrapVerdictDay (evalNextWorkingDayVerdict due) with
        | none => { r with status := .outsideHolidayCalendar2025_2032 }
        | some day =>
            let timely := f.reportSubmittedDay.map (fun d => decide (d ≤ day))
            { r with
              status := match timely with
                | some true => .compliant
                | some false => .nonCompliant
                | none => .needsEvidence
              statutoryDeadline := .determined day
              submissionTimely := toBoolOut timely }
    | _, _ => { r with statutoryDeadline := .pendingEvidence, submissionTimely := .pendingEvidence }
  match f.checkKind with
  | .monthlyReportingArt367_1_l =>
      if isReserve || isArt364_4 then
        { base with status := .exemptUnderArt367_2Or364_4
                    breachExcludedFromArt369_2_cRevocation := .notApplicable }
      else report true
  | .annualSmallProducerReportingArt367_1_l1 =>
      if f.warehouseKind == .smallIndependentProducerOrSmallDistillery then report false
      else { base with status := .annualReportNotRequired
                       breachExcludedFromArt369_2_cRevocation := .notApplicable }
  | .authorizationChangeNoticeArt367_1_j =>
      -- CPF Art. 75 / CPC Art. 181 exclude both endpoints of a day-counted term.
      let change := f.tradeRegisterEffectiveDay.orElse (fun _ => f.intendedChangeDay)
      let advDue := change.map (· - 6)
      let advOk := advDue.bind fun d => f.advanceNoticeDay.map (fun n => decide (n ≤ d))
      let advance := { base with
        statutoryDeadline := match advDue with | some d => .determined d | none => .pendingEvidence
        submissionTimely := toBoolOut advOk }
      let finish (r : Art367CoreObligationsResult) (ok : Option Bool) :=
        { r with status := match ok with
          | some true => .compliant
          | some false => .nonCompliant
          | none => .needsEvidence }
      match f.changeRegisteredAtTradeRegister, f.tradeRegisterEffectiveDay with
      | some false, _ => finish advance advOk
      | some true, some actual =>
          match unwrapVerdictDay (evalNextWorkingDayVerdict (actual + 16)) with
          | none => { advance with status := .outsideHolidayCalendar2025_2032 }
          | some due =>
              let postOk := f.postRegistrationNoticeDay.map (fun d => decide (actual ≤ d && d ≤ due))
              finish { advance with postRegistrationDeadlineHg39_1 := .determined due
                                    postRegistrationTimely := toBoolOut postOk } (optAnd advOk postOk)
      | _, _ =>
          finish { advance with postRegistrationDeadlineHg39_1 := .pendingEvidence
                                postRegistrationTimely := .pendingEvidence } (optAnd advOk none)
  | .operationalObligationsComplianceArt367_1 =>
      -- The Art. 367(2) exception for (b) does not extend to supervised seals under (c).
      let duties := [
        if isReserve then some true else f.guaranteeConstitutedArt367_1_a,
        if isReserve then some true else f.securityAndMeasuringMaintainedArt367_1_bc,
        f.supervisedSealsMaintainedArt367_1_c,
        f.accurateRecordsAndStockSystemArt367_1_de,
        f.authorityAccessInspectionAndOfficeArt367_1_fgh,
        f.lossesInvestigatedAndReportedArt367_1_i,
        f.art364ConditionsMaintainedArt367_1_k,
        f.fireSafetyAuthorizedHg39_3_2 ]
      { base with status := match duties.foldl optAnd (some true) with
          | some true => .compliant
          | some false => .nonCompliant
          | none => .needsEvidence }

def evalArt367CoreObligationsAndReporting (f : Art367CoreObligationsFacts) : Art367CoreObligationsResult :=
  let res := evalArt367CoreObligationsAndReportingCore f
  if res.status != .needsEvidence then res
  else
    let isReserve := f.warehouseKind == .exclusiveEmergencyOrStateReserveArt367_2
    let mf : List FactKey :=
      match f.checkKind with
      | .monthlyReportingArt367_1_l =>
          missingIfNone (.inputFact "f_reporting_year" []) f.reportingYear ++
          missingIfNone (.inputFact "f_reporting_month" []) f.reportingMonth ++
          missingIfNone (.inputFact "f_report_submitted_date" []) f.reportSubmittedDay
      | .annualSmallProducerReportingArt367_1_l1 =>
          missingIfNone (.inputFact "f_reporting_year" []) f.reportingYear ++
          missingIfNone (.inputFact "f_report_submitted_date" []) f.reportSubmittedDay
      | .authorizationChangeNoticeArt367_1_j =>
          missingIfNone (.inputFact "f_advance_notice_date" []) f.advanceNoticeDay ++
          missingIfNone (.inputFact "f_change_registered_at_trade_register" []) f.changeRegisteredAtTradeRegister ++
          (if f.changeRegisteredAtTradeRegister == some true then
            missingIfNone (.inputFact "f_trade_register_effective_date" []) f.tradeRegisterEffectiveDay ++
            missingIfNone (.inputFact "f_post_registration_notice_date" []) f.postRegistrationNoticeDay
          else if f.tradeRegisterEffectiveDay.isNone then
            missingIfNone (.inputFact "f_intended_change_date" []) f.intendedChangeDay
          else [])
      | .operationalObligationsComplianceArt367_1 =>
          (if isReserve then [] else
            missingIfNone (.inputFact "f_guarantee_constituted_art367_1_a" []) f.guaranteeConstitutedArt367_1_a ++
            missingIfNone (.inputFact "f_security_and_measuring_maintained_art367_1_bc" [])
              f.securityAndMeasuringMaintainedArt367_1_bc) ++
          missingIfNone (.inputFact "f_supervised_seals_maintained_art367_1_c" []) f.supervisedSealsMaintainedArt367_1_c ++
          missingIfNone (.inputFact "f_accurate_records_and_stock_system_art367_1_de" [])
            f.accurateRecordsAndStockSystemArt367_1_de ++
          missingIfNone (.inputFact "f_authority_access_inspection_and_office_art367_1_fgh" [])
            f.authorityAccessInspectionAndOfficeArt367_1_fgh ++
          missingIfNone (.inputFact "f_losses_investigated_and_reported_art367_1_i" [])
            f.lossesInvestigatedAndReportedArt367_1_i ++
          missingIfNone (.inputFact "f_art364_conditions_maintained_art367_1_k" [])
            f.art364ConditionsMaintainedArt367_1_k ++
          missingIfNone (.inputFact "f_fire_safety_authorized_hg39_3_2" []) f.fireSafetyAuthorizedHg39_3_2
    { res with missingFacts := mf }

/-!
## 4. High Fiscal Risk Classification, Notification Authority, 3-Day Exhaustion Notice & 36-Month Cessation (`Art. 367(1^1)-(1^5)`)
-/

inductive Art367OperatorProfileForAuthority where
  | wineOnlyNonLargeNonMediumTaxpayer
  | smallDistilleryArt353
  | smallIndependentBreweryArt349
  | otherAuthorizedWarehousekeeper
deriving DecidableEq, Repr

inductive Art367RiskAuthority where
  | notApplicable
  | territorialCustomsAuthority
  | authorizationCommission
deriving DecidableEq, Repr

inductive Art367HighRiskStatus where
  | beforeHighRiskRegime
  | highRiskActiveCompliant
  | highRiskActiveNonCompliant
  | highRiskCeasedAfter36Months
  | notHighFiscalRisk
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art367HighRiskFacts where
  operatorProfile : Art367OperatorProfileForAuthority
  asOfDay : Day
  -- Art. 367(1^3) criteria (pct. 1-4, 6, 7(a)-(f); pct. 5 repealed)
  newlyEstablishedOrShareTransferLast12M : Option Bool
  noEconomicActivityLast12M : Option Bool
  inactiveAndReactivatedLast12M : Option Bool
  fiscalDomicileAtLawFirm : Option Bool
  noExciseActivityLast36M : Option Bool
  anafArrearsGuaranteeExecutedLast5Y : Option Bool
  maxTaxReturnDelayDaysLast12M : Option Nat
  instalmentOrRestructuringDefaultLast5Y : Option Bool
  majorityOwnerOrAdminRevokedExciseCompanyLast10Y : Option Bool
  refundRequestedLei : Option Rat
  refundDisallowedByAuditLei : Option Rat
  availableFundsLei : Option Rat
  monthlyExciseAcquisitionsLei : Option Rat
  -- Art. 367(1^1)-(1^2) high-risk declaration & 3-day exhaustion notice
  swornQuantityDeclarationFiledArt367_1_1 : Option Bool
  art348_1_4GuaranteeConstituted : Option Bool
  exhaustionExpectedArt367_1_2 : Option Bool
  declaredQuantityExhaustionDay : Option Day
  exhaustionNoticeToCustomsDay : Option Day
  -- Art. 367(1^5) 36-consecutive-month cessation from first sworn declaration
  firstSwornDeclarationDay : Option Day
  anafArrearsGuaranteeExecAndEnforcementDuring36M : Option Bool
deriving DecidableEq, Repr

structure Art367HighRiskResult where
  status : Art367HighRiskStatus
  anyArt367_1_3CriterionTriggered : Art367BoolStatus
  notifyingAuthorityArt367_1_4 : Art367RiskAuthority
  exhaustionNoticeLatestDayArt367_1_2 : Art367DateStatus
  exhaustionNoticeTimelyArt367_1_2 : Art367BoolStatus
  cessationEligibleFromDayArt367_1_5 : Art367DateStatus
  highRiskCeasedArt367_1_5 : Art367BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def riskAuthorityFor : Art367OperatorProfileForAuthority → Art367RiskAuthority
  | .wineOnlyNonLargeNonMediumTaxpayer
  | .smallDistilleryArt353
  | .smallIndependentBreweryArt349 => .territorialCustomsAuthority
  | .otherAuthorizedWarehousekeeper => .authorizationCommission

/-- Evaluates `Art. 367(1^1)-(1^5)`:
    - Screens all 11 active `Art. 367(1^3)` high-fiscal-risk criteria including exact `> 15` days late filing
      (pct. 7(b)), exact `≥ 25%` disallowed refund ratio (`4 * disallowed ≥ requested`, pct. 7(e)), and
      funds `<` monthly excise acquisitions (pct. 7(f)).
    - Allocates `Art. 367(1^4)` notification authority between territorial customs authority (non-large/medium
      exclusive wine producers, Art. 353 small distilleries, Art. 349 small breweries) and the Commission.
    - Checks `Art. 367(1^1)` sworn quantity declaration + `Art. 348(1^4)` guarantee and `Art. 367(1^2)`
      at-least-3-calendar-days advance exhaustion notice (`noticeDay + 3 ≤ exhaustionDay`).
    - Checks `Art. 367(1^5)` cessation after 36 consecutive months from `firstSwornDeclarationDay` with no
      CPF Art. 157 ANAF arrears triggering guarantee execution and forced enforcement. -/
def evalArt367HighRiskAndCessation (f : Art367HighRiskFacts) : Art367HighRiskResult :=
  let auth := riskAuthorityFor f.operatorProfile
  let negOpt (o : Option Rat) : Bool := match o with | some v => decide (v < 0) | none => false
  let badRefund : Bool :=
    match f.refundRequestedLei, f.refundDisallowedByAuditLei with
    | some req, some dis => decide (req < 0 || dis < 0 || dis > req)
    | some req, none => decide (req < 0)
    | none, some dis => decide (dis < 0)
    | none, none => false
  let badFirstDecl : Bool :=
    match f.firstSwornDeclarationDay with
    | some fd => decide (f.asOfDay < fd)
    | none => false
  let beforeRegime := decide (f.asOfDay < ymd 2026 3 31)
  let impossibleDates := f.firstSwornDeclarationDay.any (· < ymd 2026 3 31) ||
    (f.swornQuantityDeclarationFiledArt367_1_1 == some false &&
      (f.firstSwornDeclarationDay.isSome || f.declaredQuantityExhaustionDay.isSome ||
       f.exhaustionNoticeToCustomsDay.isSome)) ||
    f.declaredQuantityExhaustionDay.any (· < ymd 2026 3 31) ||
    f.exhaustionNoticeToCustomsDay.any (· < ymd 2026 3 31) ||
    (f.exhaustionExpectedArt367_1_2 == some false &&
      (f.declaredQuantityExhaustionDay.isSome || f.exhaustionNoticeToCustomsDay.isSome)) ||
    f.firstSwornDeclarationDay.any (fun d =>
      f.declaredQuantityExhaustionDay.any (· < d) || f.exhaustionNoticeToCustomsDay.any (· < d))
  if beforeRegime || impossibleDates || badRefund || negOpt f.availableFundsLei ||
      negOpt f.monthlyExciseAcquisitionsLei || badFirstDecl then
    { status := if beforeRegime then .beforeHighRiskRegime else .invalidInput
      anyArt367_1_3CriterionTriggered := .notApplicable
      notifyingAuthorityArt367_1_4 := .notApplicable
      exhaustionNoticeLatestDayArt367_1_2 := .notApplicable
      exhaustionNoticeTimelyArt367_1_2 := .notApplicable
      cessationEligibleFromDayArt367_1_5 := .notApplicable
      highRiskCeasedArt367_1_5 := .notApplicable
      missingFacts := [] }
  else
    let c7b : Option Bool := f.maxTaxReturnDelayDaysLast12M.map (fun d => decide (15 < d))
    let c7e : Option Bool :=
      match f.refundRequestedLei, f.refundDisallowedByAuditLei with
      | some req, dis => if req == 0 then some false else dis.map (fun d => decide (req ≤ 4 * d))
      | none, some dis => if dis == 0 then some false else none
      | _, _ => none
    let c7f : Option Bool :=
      match f.availableFundsLei, f.monthlyExciseAcquisitionsLei with
      | some av, some acq => some (decide (av < acq))
      | none, some acq => if acq == 0 then some false else none
      | _, _ => none
    let criteria : List (Option Bool) := [
      f.newlyEstablishedOrShareTransferLast12M,
      f.noEconomicActivityLast12M,
      f.inactiveAndReactivatedLast12M,
      f.fiscalDomicileAtLawFirm,
      f.noExciseActivityLast36M,
      f.anafArrearsGuaranteeExecutedLast5Y,
      c7b,
      f.instalmentOrRestructuringDefaultLast5Y,
      f.majorityOwnerOrAdminRevokedExciseCompanyLast10Y,
      c7e,
      c7f
    ]
    let riskTriggeredOpt : Option Bool := criteria.foldl optOr (some false)
    -- Art. 367(1^5): 36 consecutive months from first sworn declaration.
    let cessDayOpt : Option Day := f.firstSwornDeclarationDay.map (fun fd => addMonths fd 36)
    let cessOpt : Option Bool :=
      match cessDayOpt with
      | none =>
          if f.asOfDay < ymd 2029 3 31 || f.swornQuantityDeclarationFiledArt367_1_1 == some false
          then some false else none
      | some cDay =>
          if f.asOfDay < cDay then some false
          else f.anafArrearsGuaranteeExecAndEnforcementDuring36M.map (fun bad => !bad)
    let exhLatestOpt : Option Day := f.declaredQuantityExhaustionDay.map (fun ed => ed - 3)
    let exhTimelyOpt : Option Bool :=
      match f.declaredQuantityExhaustionDay, f.exhaustionNoticeToCustomsDay with
      | some ed, some nd => some (decide (nd + 3 ≤ ed))
      | _, _ => none
    -- A first declaration establishes a prior high-risk period even if the
    -- current criteria are incomplete. Keep the criteria result independent.
    let prior := f.firstSwornDeclarationDay.isSome
    match (if prior then some true else riskTriggeredOpt) with
    | some false =>
        { status := .notHighFiscalRisk
          anyArt367_1_3CriterionTriggered := .no
          notifyingAuthorityArt367_1_4 := auth
          exhaustionNoticeLatestDayArt367_1_2 := .notApplicable
          exhaustionNoticeTimelyArt367_1_2 := .notApplicable
          cessationEligibleFromDayArt367_1_5 := .notApplicable
          highRiskCeasedArt367_1_5 := .notApplicable
          missingFacts := [] }
    | none =>
        { status := .needsEvidence
          anyArt367_1_3CriterionTriggered := .pendingEvidence
          notifyingAuthorityArt367_1_4 := auth
          exhaustionNoticeLatestDayArt367_1_2 := .pendingEvidence
          exhaustionNoticeTimelyArt367_1_2 := .pendingEvidence
          cessationEligibleFromDayArt367_1_5 := .pendingEvidence
          highRiskCeasedArt367_1_5 := .pendingEvidence
          missingFacts :=
            missingIfNone (.inputFact "f_newly_established_or_share_transfer_last12_m" [])
              f.newlyEstablishedOrShareTransferLast12M ++
            missingIfNone (.inputFact "f_no_economic_activity_last12_m" []) f.noEconomicActivityLast12M ++
            missingIfNone (.inputFact "f_inactive_and_reactivated_last12_m" []) f.inactiveAndReactivatedLast12M ++
            missingIfNone (.inputFact "f_fiscal_domicile_at_law_firm" []) f.fiscalDomicileAtLawFirm ++
            missingIfNone (.inputFact "f_no_excise_activity_last36_m" []) f.noExciseActivityLast36M ++
            missingIfNone (.inputFact "f_anaf_arrears_guarantee_executed_last5_y" [])
              f.anafArrearsGuaranteeExecutedLast5Y ++
            missingIfNone (.inputFact "f_max_tax_return_delay_days_last12_m" []) f.maxTaxReturnDelayDaysLast12M ++
            missingIfNone (.inputFact "f_instalment_or_restructuring_default_last5_y" [])
              f.instalmentOrRestructuringDefaultLast5Y ++
            missingIfNone (.inputFact "f_majority_owner_or_admin_revoked_excise_company_last10_y" [])
              f.majorityOwnerOrAdminRevokedExciseCompanyLast10Y ++
            (if f.refundDisallowedByAuditLei != some 0 then
              missingIfNone (.inputFact "f_refund_requested_lei" []) f.refundRequestedLei
            else []) ++
            (if f.refundRequestedLei != some 0 then
              missingIfNone (.inputFact "f_refund_disallowed_by_audit_lei" []) f.refundDisallowedByAuditLei
            else []) ++
            (if f.monthlyExciseAcquisitionsLei != some 0 then
              missingIfNone (.inputFact "f_available_funds_lei" []) f.availableFundsLei
            else []) ++
            missingIfNone (.inputFact "f_monthly_excise_acquisitions_lei" []) f.monthlyExciseAcquisitionsLei }
    | some true =>
        let cessDayOut : Art367DateStatus :=
          match cessDayOpt with
          | some d => .determined d
          | none => if f.swornQuantityDeclarationFiledArt367_1_1 == some false then .notApplicable else .pendingEvidence
        let exhLatestOut : Art367DateStatus :=
          match exhLatestOpt with | some d => .determined d | none => .pendingEvidence
        if cessOpt == some true then
          { status := .highRiskCeasedAfter36Months
            anyArt367_1_3CriterionTriggered := toBoolOut riskTriggeredOpt
            notifyingAuthorityArt367_1_4 := .notApplicable
            exhaustionNoticeLatestDayArt367_1_2 := .notApplicable
            exhaustionNoticeTimelyArt367_1_2 := .notApplicable
            cessationEligibleFromDayArt367_1_5 := cessDayOut
            highRiskCeasedArt367_1_5 := .yes
            missingFacts := [] }
        else
          let filed := if f.firstSwornDeclarationDay.isSome then some true else f.swornQuantityDeclarationFiledArt367_1_1
          let declAndGuar := optAnd filed f.art348_1_4GuaranteeConstituted
          let noExhaustion := f.exhaustionExpectedArt367_1_2 == some false ||
            (f.swornQuantityDeclarationFiledArt367_1_1 == some false &&
             f.declaredQuantityExhaustionDay.isNone && f.exhaustionNoticeToCustomsDay.isNone)
          let activeComp := if cessOpt.isNone then none
            else if noExhaustion then declAndGuar else optAnd declAndGuar exhTimelyOpt
          let st : Art367HighRiskStatus :=
            match activeComp with
            | some true => .highRiskActiveCompliant
            | some false => .highRiskActiveNonCompliant
            | none => .needsEvidence
          let exhTimelyOut := if noExhaustion then Art367BoolStatus.notApplicable else toBoolOut exhTimelyOpt
          let ceasedOut := match cessOpt with | some false => Art367BoolStatus.no | some true => .yes | none => .pendingEvidence
          let highRiskMf : List FactKey :=
            if st != .needsEvidence then []
            else if ceasedOut == .pendingEvidence then
              if f.firstSwornDeclarationDay.isNone then
                [.inputFact "f_first_sworn_declaration_date" []]
              else
                missingIfNone (.inputFact "f_anaf_arrears_guarantee_exec_and_enforcement_during36_m" [])
                  f.anafArrearsGuaranteeExecAndEnforcementDuring36M
            else
              (if f.firstSwornDeclarationDay.isNone then
                missingIfNone (.inputFact "f_sworn_quantity_declaration_filed_art367_1_1" [])
                  f.swornQuantityDeclarationFiledArt367_1_1
              else []) ++
              missingIfNone (.inputFact "f_art348_1_4_guarantee_constituted" []) f.art348_1_4GuaranteeConstituted ++
              (if exhTimelyOut == .pendingEvidence then
                if f.declaredQuantityExhaustionDay.isSome then
                  missingIfNone (.inputFact "f_exhaustion_notice_to_customs_date" []) f.exhaustionNoticeToCustomsDay
                else if f.exhaustionExpectedArt367_1_2 == some true || f.exhaustionNoticeToCustomsDay.isSome then
                  missingIfNone (.inputFact "f_declared_quantity_exhaustion_date" []) f.declaredQuantityExhaustionDay
                else if f.firstSwornDeclarationDay.isSome || f.swornQuantityDeclarationFiledArt367_1_1 == some true then
                  missingIfNone (.inputFact "f_exhaustion_expected_art367_1_2" []) f.exhaustionExpectedArt367_1_2
                else []
              else [])
          { status := st
            anyArt367_1_3CriterionTriggered := toBoolOut riskTriggeredOpt
            notifyingAuthorityArt367_1_4 := auth
            exhaustionNoticeLatestDayArt367_1_2 :=
              if noExhaustion then .notApplicable else exhLatestOut
            exhaustionNoticeTimelyArt367_1_2 := exhTimelyOut
            cessationEligibleFromDayArt367_1_5 := cessDayOut
            highRiskCeasedArt367_1_5 := ceasedOut
            missingFacts := highRiskMf }

/-!
## 5. Share / Equity Transfers, Direct Fixed-Asset Disposals & Voidability (`Art. 367(4), (5), (6)`)
-/

inductive Art367AuthorizationHistoryStatus where
  | activeAuthorizedWarehousekeeper
  | annulledAuthorization
  | revokedAuthorization
  | suspendedAuthorization
  | expiredAuthorization
  | neverAuthorizedWarehousekeeper
deriving DecidableEq, Repr

inductive Art367DisposalTransactionKind where
  | shareOrEquityTransferArt367_4
  | directExciseFixedAssetDisposalArt367_5
deriving DecidableEq, Repr

inductive Art367DisposalStatus where
  | permittedCompliant
  | exemptCapitalMarketArt367_4
  | outsideArt367_4_6Scope
  | breachVoidableAtTaxAuthorityRequestArt367_6
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art367DisposalFacts where
  authorizationStatus : Art367AuthorizationHistoryStatus
  transactionKind : Art367DisposalTransactionKind
  -- Art. 367(4) share/equity transfer
  isCapitalMarketTransaction : Option Bool
  transactionDay : Option Day
  authorityNotificationDay : Option Day
  -- Art. 367(5) fixed-asset disposal
  assetDirectlyContributesToExciseProdOrStorage : Option Bool
  outstandingFiscalObligationsLei : Option Rat
  acquirerAssumedDebtByPaymentUndertaking : Option Bool
  acquirerAssumedDebtByAuthenticAct : Option Bool
  bankGuaranteeLetterLei : Option Rat
deriving DecidableEq, Repr

structure Art367DisposalResult where
  status : Art367DisposalStatus
  coveredByArt367_4_5 : Art367BoolStatus
  latestNotificationDayArt367_4 : Art367DateStatus
  notificationTimelyArt367_4 : Art367BoolStatus
  disposalConditionMetArt367_5 : Art367BoolStatus
  voidableAtTaxAuthorityRequestArt367_6 : Art367BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 367(4), (5), (6)`:
    - Covers active warehousekeepers AND former/suspended warehousekeepers (annulled, revoked, suspended, expired).
    - `(4)`: share/equity transfers require notification to the competent authority at least 60 clear days
      before the transaction (`notificationDay + 61 ≤ transactionDay`), except capital-market transactions.
    - `(5)`: disposal of tangible fixed assets directly contributing to excise production/storage is permitted
      only after paying all state-budget fiscal obligations (`outstanding == 0`) OR after the acquirer assumes
      the overdue payment by a payment undertaking or another authentic deed backed by a bank guarantee letter `≥ outstanding`.
    - `(6)`: transactions breaching `(4)` or `(5)` are voidable at the request of the tax authority. -/
def evalArt367CorporateAndAssetDisposal (f : Art367DisposalFacts) : Art367DisposalResult :=
  let negOpt (o : Option Rat) : Bool := match o with | some v => decide (v < 0) | none => false
  if f.transactionKind == .directExciseFixedAssetDisposalArt367_5 &&
      (negOpt f.outstandingFiscalObligationsLei || negOpt f.bankGuaranteeLetterLei) then
    { status := .invalidInput
      coveredByArt367_4_5 := .notApplicable
      latestNotificationDayArt367_4 := .notApplicable
      notificationTimelyArt367_4 := .notApplicable
      disposalConditionMetArt367_5 := .notApplicable
      voidableAtTaxAuthorityRequestArt367_6 := .notApplicable
      missingFacts := [] }
  else if f.authorizationStatus == .neverAuthorizedWarehousekeeper then
    { status := .outsideArt367_4_6Scope
      coveredByArt367_4_5 := .no
      latestNotificationDayArt367_4 := .notApplicable
      notificationTimelyArt367_4 := .notApplicable
      disposalConditionMetArt367_5 := .notApplicable
      voidableAtTaxAuthorityRequestArt367_6 := .no
      missingFacts := [] }
  else match f.transactionKind with
  | .shareOrEquityTransferArt367_4 =>
      match f.isCapitalMarketTransaction with
      | some true =>
          { status := .exemptCapitalMarketArt367_4
            coveredByArt367_4_5 := .no
            latestNotificationDayArt367_4 := .notApplicable
            notificationTimelyArt367_4 := .notApplicable
            disposalConditionMetArt367_5 := .notApplicable
            voidableAtTaxAuthorityRequestArt367_6 := .no
            missingFacts := [] }
      | none =>
          { status := .needsEvidence
            coveredByArt367_4_5 := .pendingEvidence
            latestNotificationDayArt367_4 := .pendingEvidence
            notificationTimelyArt367_4 := .pendingEvidence
            disposalConditionMetArt367_5 := .notApplicable
            voidableAtTaxAuthorityRequestArt367_6 := .pendingEvidence
            missingFacts := [.inputFact "f_is_capital_market_transaction" []] }
      | some false =>
          match f.transactionDay with
          | none =>
              { status := .needsEvidence
                coveredByArt367_4_5 := .yes
                latestNotificationDayArt367_4 := .pendingEvidence
                notificationTimelyArt367_4 := .pendingEvidence
                disposalConditionMetArt367_5 := .notApplicable
                voidableAtTaxAuthorityRequestArt367_6 := .pendingEvidence
                missingFacts :=
                  [.inputFact "f_transaction_date" []] ++
                  missingIfNone (.inputFact "f_authority_notification_date" []) f.authorityNotificationDay }
          | some txDay =>
              let latestNotice := txDay - 61
              match f.authorityNotificationDay with
              | none =>
                  { status := .needsEvidence
                    coveredByArt367_4_5 := .yes
                    latestNotificationDayArt367_4 := .determined latestNotice
                    notificationTimelyArt367_4 := .pendingEvidence
                    disposalConditionMetArt367_5 := .notApplicable
                    voidableAtTaxAuthorityRequestArt367_6 := .pendingEvidence
                    missingFacts := [.inputFact "f_authority_notification_date" []] }
              | some nDay =>
                  if nDay + 61 ≤ txDay then
                    { status := .permittedCompliant
                      coveredByArt367_4_5 := .yes
                      latestNotificationDayArt367_4 := .determined latestNotice
                      notificationTimelyArt367_4 := .yes
                      disposalConditionMetArt367_5 := .notApplicable
                      voidableAtTaxAuthorityRequestArt367_6 := .no
                      missingFacts := [] }
                  else
                    { status := .breachVoidableAtTaxAuthorityRequestArt367_6
                      coveredByArt367_4_5 := .yes
                      latestNotificationDayArt367_4 := .determined latestNotice
                      notificationTimelyArt367_4 := .no
                      disposalConditionMetArt367_5 := .notApplicable
                      voidableAtTaxAuthorityRequestArt367_6 := .yes
                      missingFacts := [] }
  | .directExciseFixedAssetDisposalArt367_5 =>
      match f.assetDirectlyContributesToExciseProdOrStorage with
      | some false =>
          { status := .outsideArt367_4_6Scope
            coveredByArt367_4_5 := .no
            latestNotificationDayArt367_4 := .notApplicable
            notificationTimelyArt367_4 := .notApplicable
            disposalConditionMetArt367_5 := .notApplicable
            voidableAtTaxAuthorityRequestArt367_6 := .no
            missingFacts := [] }
      | none =>
          { status := .needsEvidence
            coveredByArt367_4_5 := .pendingEvidence
            latestNotificationDayArt367_4 := .notApplicable
            notificationTimelyArt367_4 := .notApplicable
            disposalConditionMetArt367_5 := .pendingEvidence
            voidableAtTaxAuthorityRequestArt367_6 := .pendingEvidence
            missingFacts := [.inputFact "f_asset_directly_contributes_to_excise_prod_or_storage" []] }
      | some true =>
          match f.outstandingFiscalObligationsLei with
          | none =>
              { status := .needsEvidence
                coveredByArt367_4_5 := .yes
                latestNotificationDayArt367_4 := .notApplicable
                notificationTimelyArt367_4 := .notApplicable
                disposalConditionMetArt367_5 := .pendingEvidence
                voidableAtTaxAuthorityRequestArt367_6 := .pendingEvidence
                missingFacts := [.inputFact "f_outstanding_fiscal_obligations_lei" []] }
          | some owed =>
              if owed == 0 then
                { status := .permittedCompliant
                  coveredByArt367_4_5 := .yes
                  latestNotificationDayArt367_4 := .notApplicable
                  notificationTimelyArt367_4 := .notApplicable
                  disposalConditionMetArt367_5 := .yes
                  voidableAtTaxAuthorityRequestArt367_6 := .no
                  missingFacts := [] }
              else
                let guarOk : Option Bool := f.bankGuaranteeLetterLei.map (fun g => decide (owed ≤ g))
                let assumed := optOr f.acquirerAssumedDebtByPaymentUndertaking f.acquirerAssumedDebtByAuthenticAct
                let condOk := optAnd assumed guarOk
                match condOk with
                | some true =>
                    { status := .permittedCompliant
                      coveredByArt367_4_5 := .yes
                      latestNotificationDayArt367_4 := .notApplicable
                      notificationTimelyArt367_4 := .notApplicable
                      disposalConditionMetArt367_5 := .yes
                      voidableAtTaxAuthorityRequestArt367_6 := .no
                      missingFacts := [] }
                | some false =>
                    { status := .breachVoidableAtTaxAuthorityRequestArt367_6
                      coveredByArt367_4_5 := .yes
                      latestNotificationDayArt367_4 := .notApplicable
                      notificationTimelyArt367_4 := .notApplicable
                      disposalConditionMetArt367_5 := .no
                      voidableAtTaxAuthorityRequestArt367_6 := .yes
                      missingFacts := [] }
                | none =>
                    { status := .needsEvidence
                      coveredByArt367_4_5 := .yes
                      latestNotificationDayArt367_4 := .notApplicable
                      notificationTimelyArt367_4 := .notApplicable
                      disposalConditionMetArt367_5 := .pendingEvidence
                      voidableAtTaxAuthorityRequestArt367_6 := .pendingEvidence
                      missingFacts :=
                        missingIfNone (.inputFact "f_bank_guarantee_letter_lei" []) f.bankGuaranteeLetterLei ++
                        (if f.acquirerAssumedDebtByAuthenticAct != some true &&
                            f.acquirerAssumedDebtByPaymentUndertaking != some true then
                          missingIfNone (.inputFact "f_acquirer_assumed_debt_by_payment_undertaking" [])
                            f.acquirerAssumedDebtByPaymentUndertaking ++
                          missingIfNone (.inputFact "f_acquirer_assumed_debt_by_authentic_act" [])
                            f.acquirerAssumedDebtByAuthenticAct
                        else []) }

/-!
## 6. Small Independent Producer & Small Distillery Excess Notification & Standard Duty (`Art. 367(7), (8)`)
-/

inductive Art367SmallProducerExcessKind where
  | smallIndependentBeerArt367_7
  | smallIndependentWineArt367_7
  | smallIndependentFermentedArt367_7
  | smallIndependentIntermediateArt367_7
  | smallDistilleryArt367_8
deriving DecidableEq, Repr

inductive Art367ExcessStatus where
  | withinStatutoryCeiling
  | excessCompliantNotificationAndDutyComputed
  | excessLateNotificationDutyComputed
  | excessNeedsNotificationOrRate
  | excessDutyBasisReview
  | needsWineYears
  | outsideHolidayCalendar2025_2032
  | invalidInput
deriving DecidableEq, Repr

structure Art367SmallProducerExcessFacts where
  producerKind : Art367SmallProducerExcessKind
  actualProductionHl : Rat
  precedingWineYearHl : Option Rat
  secondPrecedingWineYearHl : Option Rat
  distilleryProductionYear : Option Nat
  excessDiscoveryDay : Option Day
  notificationSubmittedDay : Option Day
  declarationBreachedArt353_6 : Option Bool
  standardEthylAlcoholExcisePerHlLei : Option Rat
deriving DecidableEq, Repr

structure Art367SmallProducerExcessResult where
  status : Art367ExcessStatus
  statutoryCeilingHl : Rat
  excessQuantityHl : Art367QuantityStatus
  notificationDeadline60Days : Art367DateStatus
  notificationTimely : Art367BoolStatus
  standardExciseOnExcessLei : Art367AmountLeiStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def excessCeilingFor : Art367SmallProducerExcessKind → Rat
  | .smallIndependentBeerArt367_7 => 200000
  | .smallIndependentWineArt367_7 => 1000
  | .smallIndependentFermentedArt367_7 => 15000
  | .smallIndependentIntermediateArt367_7 => 250
  | .smallDistilleryArt367_8 => 10

/-- Article 353(8) assesses at 31 December, at the Annex 1 ethyl alcohol level in force that day.
    A year that ends before the stored annex has no rate. -/
private def distilleryRate (year : Nat) : Option Rat :=
  match RoFiscal.Articles.TitleVIII.standardAlcoholUnitRate (ymd year 12 31) (.ethylAlcohol 100) with
  | .value rate => some rate
  | _ => none

/-- Art. 342(1^2) uses product hl over 12 consecutive operating months, with
    wine averaged over three August-July years under HG 4(3) and 5(1^1). Art. 353(2)
    uses annual pure alcohol hl net of eligible per-person service quantities. Art. 367(7)
    mentions the ethyl alcohol rate but supplies no conversion from product volume to a
    pure-alcohol tax base. Only Art. 353(6) supplies that excess base here. -/
def evalArt367SmallProducerExcessObligations (f : Art367SmallProducerExcessFacts) : Art367SmallProducerExcessResult :=
  let cap := excessCeilingFor f.producerKind
  let base : Art367SmallProducerExcessResult :=
    { status := .invalidInput
      statutoryCeilingHl := cap
      excessQuantityHl := .notApplicable
      notificationDeadline60Days := .notApplicable
      notificationTimely := .notApplicable
      standardExciseOnExcessLei := .notApplicable
      missingFacts := [] }
  let distillery := f.producerKind == .smallDistilleryArt367_8
  let wine := f.producerKind == .smallIndependentWineArt367_7
  let production := if !wine then some f.actualProductionHl
    else do
      let previous ← f.precedingWineYearHl
      let prior ← f.secondPrecedingWineYearHl
      return (f.actualProductionHl + previous + prior) / 3
  if f.actualProductionHl < 0 || (wine && (f.precedingWineYearHl.any (· < 0) ||
      f.secondPrecedingWineYearHl.any (· < 0))) then base
  else match production with
  | none =>
      { base with
        status := .needsWineYears
        excessQuantityHl := .pendingEvidence
        notificationDeadline60Days := .pendingEvidence
        notificationTimely := .pendingEvidence
        standardExciseOnExcessLei := .pendingEvidence
        missingFacts :=
          missingIfNone (.inputFact "f_preceding_wine_year_hl" []) f.precedingWineYearHl ++
          missingIfNone (.inputFact "f_second_preceding_wine_year_hl" []) f.secondPrecedingWineYearHl }
  | some volume =>
    if volume ≤ cap then
      { base with status := .withinStatutoryCeiling, excessQuantityHl := .determined 0,
                  standardExciseOnExcessLei := .determined 0 }
    else
      let rate := f.distilleryProductionYear.bind distilleryRate
      let rateConflict := rate.any (fun r => f.standardEthylAlcoholExcisePerHlLei.any (· != r))
      let badYear := f.distilleryProductionYear.any (fun y =>
        y < 2022 || f.excessDiscoveryDay.any (· < ymd y 1 1))
      if f.excessDiscoveryDay.any (fun d => f.notificationSubmittedDay.any (· < d)) ||
          (distillery && (badYear || (f.declarationBreachedArt353_6 == some true && rateConflict))) then base
      else
        let excess := volume - cap
        let duty : Art367AmountLeiStatus :=
          if !distillery || f.declarationBreachedArt353_6 == some false then .requiresDutyBasisReview
          else if f.declarationBreachedArt353_6.isNone || f.distilleryProductionYear.isNone then .pendingEvidence
          else match rate with
            | some r => .determined (excess * r)
            | none => .requiresDutyBasisReview
        let result := { base with
          status := .excessNeedsNotificationOrRate
          excessQuantityHl := .determined excess
          standardExciseOnExcessLei := duty }
        let excessMf : List FactKey :=
          missingIfNone (.inputFact "f_excess_discovery_date" []) f.excessDiscoveryDay ++
          missingIfNone (.inputFact "f_notification_submitted_date" []) f.notificationSubmittedDay ++
          (if distillery then
            missingIfNone (.inputFact "f_declaration_breached_art353_6" []) f.declarationBreachedArt353_6 ++
            (if f.declarationBreachedArt353_6 == some true then
              missingIfNone (.inputFact "f_distillery_production_year" []) f.distilleryProductionYear
            else [])
          else [])
        match f.excessDiscoveryDay with
        | none =>
            { result with notificationDeadline60Days := .pendingEvidence, notificationTimely := .pendingEvidence,
                          missingFacts := excessMf }
        | some dd =>
            -- CPF Art. 75 and CPC Art. 181(1) pt. 2 exclude the discovery and expiry days.
            match unwrapVerdictDay (evalNextWorkingDayVerdict (dd + 61)) with
            | none => { result with status := .outsideHolidayCalendar2025_2032 }
            | some due =>
                let timely := f.notificationSubmittedDay.map (fun d => decide (d ≤ due))
                let status : Art367ExcessStatus := match timely, duty with
                  | none, _ | _, .pendingEvidence => .excessNeedsNotificationOrRate
                  | _, .requiresDutyBasisReview => .excessDutyBasisReview
                  | some true, _ => .excessCompliantNotificationAndDutyComputed
                  | some false, _ => .excessLateNotificationDutyComputed
                { result with status := status
                              notificationDeadline60Days := .determined due
                              notificationTimely := toBoolOut timely
                              missingFacts := if status == .excessNeedsNotificationOrRate then excessMf else [] }

/-!
## 7. Grounds for annulment, revocation and suspension, service, effects and appeals (Art. 369(1)-(7) and HG 40)
-/

inductive Art369SanctionMeasure where
  | annulmentArt369_1
  | revocationArt369_2
  | suspensionArt369_3
  | notApplicable
  | concurrentGrounds
  | pendingEvidence
  | noMeasureEstablished
deriving DecidableEq, Repr

inductive Art369DecisionKind where
  | annulment
  | revocation
  | suspension
deriving DecidableEq, Repr

inductive Art369SuspensionBasis where
  | contraventionArt369_3_a
  | art452OffenceArt369_3_b
  | criminalActionArt364_1_dArt369_3_c
  | none
deriving DecidableEq, Repr

inductive Art369IssuingAuthority where
  | authorizationCommissionArt369_4
  | territorialCustomsAuthorityArt369_4_1
deriving DecidableEq, Repr

inductive Art369CommunicationChannel where
  | spvElectronicPlatform
  | fiscalDomicileDelivery
  | fiscalDomicileDoorNoticePosting
deriving DecidableEq, Repr

inductive Art369AppealForum where
  | mfCentralAppealsStructureArt369_5
deriving DecidableEq, Repr

inductive Art369SanctionStatus where
  | sanctionGroundEstablished
  | invalidCommunication
  | noStatutoryGroundTriggered
  | curedWithin10WorkingDaysHg40_4
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art369SanctionFacts where
  -- Art. 369(1) annulment ground
  annulmentInaccurateOrIncompleteInfo : Option Bool
  -- Art. 369(2) revocation grounds
  naturalPersonDeathOrInsolvencyOrConvictionArt369_2_a : Option Bool
  legalPersonInsolvencyOrAdminConvictionArt369_2_b : Option Bool
  art367BreachOtherThan1_lArt369_2_c : Option Bool
  art367_1_lMonthlyReportingBreachOnly : Option Bool
  warehousePremisesSaleArt369_2_d : Option Bool
  voluntarySurrenderRequestArt369_2_e : Option Bool
  anafArrearsOverdueDaysArt369_2_f : Option Nat
  storageWarehouseLowOutflowContinuousMonthsArt369_2_g : Option Nat
  -- Art. 369(3) suspension grounds + HG pct. 40(4) safe harbor
  suspensionBasis : Art369SuspensionBasis
  proposedByControlBodyArt369_3 : Option Bool
  nonFiscalDeficiencyCuredIn10WorkdaysHg40_4 : Option Bool
  -- Communication & effective date (Art. 369(4), (4^1), (6))
  decisionMeasure : Option Art369DecisionKind
  issuingAuthority : Art369IssuingAuthority
  refusedOrAbsentAtFiscalDomicile : Option Bool
  communicationChannel : Option Art369CommunicationChannel
  communicationOrPostingDay : Option Day
  authorizationIssueDay : Option Day
  specifiedLaterEffectiveDay : Option Day
  -- Administrative appeal (Art. 369(5), (7))
  administrativeAppealFiled : Option Bool
deriving DecidableEq, Repr

structure Art369SanctionResult where
  status : Art369SanctionStatus
  applicableMeasure : Art369SanctionMeasure
  annulmentGround : Art367BoolStatus
  revocationGround : Art367BoolStatus
  suspensionGround : Art367BoolStatus
  proposalUnnecessaryForCuredDeficienciesHg40_4 : Art367BoolStatus
  suspensionMinMonthsArt369_3 : Art367NatStatus
  suspensionMaxMonthsArt369_3 : Art367NatStatus
  suspensionUntilCriminalFinalArt369_3_c : Art367BoolStatus
  communicationChannelValid : Art367BoolStatus
  effectiveFromDayArt369_6 : Art367DateStatus
  retroactiveToIssueDayArt369_6 : Art367BoolStatus
  appealForumArt369_5 : Art369AppealForum
  appealSuspendsEffectsArt369_7 : Art367BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def prospectiveEffect (channel : Option Bool) (communicated later : Option Day) :
    Art367DateStatus :=
  match channel, communicated with
  | some true, some cd => .determined (later.getD cd)
  | some false, _ => .notApplicable
  | _, _ => .pendingEvidence

/-- Article 369(1)-(3) permits separate discretionary measures. Concurrent grounds
    require the actual decision to resolve its effects. HG 40(4) addresses transmission
    of a proposal for a cured deficiency, without cancelling another ground or decision. -/
def evalArt369SanctionGroundsAndEffects (f : Art369SanctionFacts) : Art369SanctionResult :=
  let ann := f.annulmentInaccurateOrIncompleteInfo
  let monthlyOnly := f.art367_1_lMonthlyReportingBreachOnly == some true
  let breach := if monthlyOnly then some false else f.art367BreachOtherThan1_lArt369_2_c
  let otherRev := [
    f.naturalPersonDeathOrInsolvencyOrConvictionArt369_2_a,
    f.legalPersonInsolvencyOrAdminConvictionArt369_2_b,
    f.warehousePremisesSaleArt369_2_d,
    f.voluntarySurrenderRequestArt369_2_e,
    f.anafArrearsOverdueDaysArt369_2_f.map (fun d => decide (60 < d)),
    f.storageWarehouseLowOutflowContinuousMonthsArt369_2_g.map (fun m => decide (6 ≤ m))
  ].foldl optOr (some false)
  let rev := optOr breach otherRev
  let susp := if f.suspensionBasis == .none then some false else f.proposedByControlBodyArt369_3
  let curable := breach == some true || f.suspensionBasis == .contraventionArt369_3_a
  let cure := curable && f.nonFiscalDeficiencyCuredIn10WorkdaysHg40_4 == some true
  let grounds : List Art369SanctionMeasure :=
    (if ann == some true then [.annulmentArt369_1] else []) ++
    (if rev == some true then [.revocationArt369_2] else []) ++
    (if susp == some true then [.suspensionArt369_3] else [])
  let (measure, selected) : Art369SanctionMeasure × Option Bool :=
    match f.decisionMeasure with
    | some .annulment => (.annulmentArt369_1, ann)
    | some .revocation => (.revocationArt369_2, rev)
    | some .suspension => (.suspensionArt369_3, susp)
    | none =>
        match grounds with
        | [] => if (optOr ann (optOr rev susp)).isNone then (.pendingEvidence, none)
                else (.noMeasureEstablished, some false)
        | [m] => (m, some true)
        | _ => (.concurrentGrounds, none)
  let invalid := (monthlyOnly && f.art367BreachOtherThan1_lArt369_2_c == some true) ||
    (f.decisionMeasure.isSome && selected == some false)
  let established := selected == some true && !invalid
  let annul := measure == .annulmentArt369_1
  let suspended := measure == .suspensionArt369_3
  let channel := match f.communicationChannel with
    | none => none
    | some .spvElectronicPlatform => some (f.issuingAuthority == .authorizationCommissionArt369_4)
    | some .fiscalDomicileDelivery => some true
    | some .fiscalDomicileDoorNoticePosting => f.refusedOrAbsentAtFiscalDomicile
  let badDate := f.communicationOrPostingDay.any (fun cd =>
    f.authorizationIssueDay.any (· > cd) ||
    (!annul && channel == some true && f.specifiedLaterEffectiveDay.any (· ≤ cd)))
  let effect : Art367DateStatus :=
    if invalid || measure == .noMeasureEstablished || (established && badDate) then .notApplicable
    else if !established then .pendingEvidence
    else if annul then match f.authorizationIssueDay with
      | some issued => .determined issued
      | none => .pendingEvidence
    else prospectiveEffect channel f.communicationOrPostingDay f.specifiedLaterEffectiveDay
  let (minM, maxM, untilCrim) : Art367NatStatus × Art367NatStatus × Art367BoolStatus :=
    if !suspended || invalid then (.notApplicable, .notApplicable, .notApplicable)
    else match f.suspensionBasis with
      | .contraventionArt369_3_a => (.determined 1, .determined 6, .no)
      | .art452OffenceArt369_3_b => (.determined 1, .determined 12, .no)
      | .criminalActionArt364_1_dArt369_3_c => (.notApplicable, .notApplicable, .yes)
      | .none => (.notApplicable, .notApplicable, .notApplicable)
  let status : Art369SanctionStatus :=
    if invalid || (established && badDate) then .invalidInput
    else if selected.isNone then .needsEvidence
    else if cure && f.decisionMeasure.isNone && f.communicationChannel.isNone &&
        ann == some false && otherRev == some false &&
        (f.suspensionBasis == .none || f.suspensionBasis == .contraventionArt369_3_a) then
      .curedWithin10WorkingDaysHg40_4
    else if !established then .noStatutoryGroundTriggered
    else if channel == some false then .invalidCommunication
    else if channel.isNone || effect == .pendingEvidence then .needsEvidence
    else .sanctionGroundEstablished
  let appMeasure := if invalid then Art369SanctionMeasure.notApplicable else measure
  let commValid := if established then toBoolOut channel else Art367BoolStatus.notApplicable
  let sanctionMf : List FactKey :=
    if status != .needsEvidence then []
    else if appMeasure == .concurrentGrounds then
      missingIfNone (.inputFact "f_decision_measure" []) f.decisionMeasure
    else if commValid != .notApplicable then
      missingIfNone (.inputFact "f_communication_channel" []) f.communicationChannel ++
      (if f.communicationChannel == some .fiscalDomicileDoorNoticePosting then
        missingIfNone (.inputFact "f_refused_or_absent_at_fiscal_domicile" []) f.refusedOrAbsentAtFiscalDomicile
      else []) ++
      (if appMeasure == .annulmentArt369_1 then
        missingIfNone (.inputFact "f_authorization_issue_date" []) f.authorizationIssueDay
      else
        missingIfNone (.inputFact "f_communication_or_posting_date" []) f.communicationOrPostingDay)
    else
      (if appMeasure == .pendingEvidence || appMeasure == .annulmentArt369_1 then
        missingIfNone (.inputFact "f_annulment_inaccurate_or_incomplete_info" []) f.annulmentInaccurateOrIncompleteInfo
      else []) ++
      (if appMeasure == .pendingEvidence || appMeasure == .revocationArt369_2 then
        missingIfNone (.inputFact "f_natural_person_death_or_insolvency_or_conviction_art369_2_a" [])
          f.naturalPersonDeathOrInsolvencyOrConvictionArt369_2_a ++
        missingIfNone (.inputFact "f_legal_person_insolvency_or_admin_conviction_art369_2_b" [])
          f.legalPersonInsolvencyOrAdminConvictionArt369_2_b ++
        missingIfNone (.inputFact "f_warehouse_premises_sale_art369_2_d" []) f.warehousePremisesSaleArt369_2_d ++
        missingIfNone (.inputFact "f_voluntary_surrender_request_art369_2_e" []) f.voluntarySurrenderRequestArt369_2_e ++
        missingIfNone (.inputFact "f_anaf_arrears_overdue_days_art369_2_f" []) f.anafArrearsOverdueDaysArt369_2_f ++
        missingIfNone (.inputFact "f_storage_warehouse_low_outflow_continuous_months_art369_2_g" [])
          f.storageWarehouseLowOutflowContinuousMonthsArt369_2_g ++
        (if f.art367_1_lMonthlyReportingBreachOnly != some true then
          missingIfNone (.inputFact "f_art367_breach_other_than1_l_art369_2_c" [])
            f.art367BreachOtherThan1_lArt369_2_c
        else [])
      else []) ++
      (if (appMeasure == .pendingEvidence || appMeasure == .suspensionArt369_3) && f.suspensionBasis != .none then
        missingIfNone (.inputFact "f_proposed_by_control_body_art369_3" []) f.proposedByControlBodyArt369_3
      else [])
  { status := status
    applicableMeasure := appMeasure
    annulmentGround := toBoolOut ann
    revocationGround := if invalid && monthlyOnly then .notApplicable else toBoolOut rev
    suspensionGround := toBoolOut susp
    proposalUnnecessaryForCuredDeficienciesHg40_4 :=
      if curable then toBoolOut f.nonFiscalDeficiencyCuredIn10WorkdaysHg40_4 else .notApplicable
    suspensionMinMonthsArt369_3 := minM
    suspensionMaxMonthsArt369_3 := maxM
    suspensionUntilCriminalFinalArt369_3_c := untilCrim
    communicationChannelValid := commValid
    effectiveFromDayArt369_6 := effect
    retroactiveToIssueDayArt369_6 := if established then toBoolOut (some annul) else .notApplicable
    appealForumArt369_5 := .mfCentralAppealsStructureArt369_5
    appealSuspendsEffectsArt369_7 := .no
    missingFacts := sanctionMf }

/-!
## 8. Surrender, new issue and stock disposal under Art. 369(8)-(12) and HG 40(3), (7)-(13)
-/

inductive Art369PostAuthOperationKind where
  | voluntarySurrenderNoticeArt369_8
  | reauthorizationAfterAnnulmentArt369_9
  | reauthorizationAfterRevocationArt369_10_11
  | postTerminationStockActionArt369_12
deriving DecidableEq, Repr

inductive Art369TerminationEventKind where
  | expiry
  | suspension
  | revocation
  | annulment
deriving DecidableEq, Repr

inductive Art369StockActionKind where
  | saleOrCommercialRealisationHg40_7
  | transferToProductionWarehouseForProcessingHg40_8_9
deriving DecidableEq, Repr

inductive Art369StockItemKind where
  | rawMaterials
  | semifinishedProducts
  | finishedProducts
deriving DecidableEq, Repr

inductive Art369PostAuthStatus where
  | permittedCompliant
  | barredWaitingPeriodActive
  | blockedPendingContestedSanctionHg40_13
  | nonCompliantNoticeOrConditions
  | stockSaleOutsideHg40_7
  | actionNotPermittedForEventOrItem
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art369PostAuthFacts where
  operationKind : Art369PostAuthOperationKind
  -- Ordinary surrender under Art. 369(8) and HG 40(13)
  surrenderNoticeDay : Option Day
  intendedSurrenderEffectiveDay : Option Day
  pendingContestedRevocationOrAnnulmentHg40_13 : Option Bool
  -- Art. 369(9)-(11) re-authorization waiting periods + HG pct. 40(10), (12)
  priorMeasureEffectiveDay : Option Day
  newAuthorizationApplicationDay : Option Day
  stayedExecutionDaysDuringChallengeArt369_10 : Option Nat
  revokedDueToChangedConditionsArt369_11 : Option Bool
  allChangedConditionsNowMetArt369_11 : Option Bool
  conditionsMetDayArt369_11 : Option Day
  priorRevocationWasVoluntarySurrenderHg40_12 : Option Bool
  compliedWithExciseLawPriorToSurrenderHg40_12 : Option Bool
  -- Art. 369(12) post-termination stock disposal/transfer + HG pct. 40(3), (7)-(9)
  terminationEvent : Option Art369TerminationEventKind
  stockAction : Option Art369StockActionKind
  stockItem : Option Art369StockItemKind
  notifiedCustomsInWritingOfExcisePaymentHg40_7 : Option Bool
  underTerritorialCustomsSupervisionHg40_8 : Option Bool
  dualCustomsCertifiedCommercialDocHg40_9 : Option Bool
deriving DecidableEq, Repr

structure Art369PostAuthResult where
  status : Art369PostAuthStatus
  earliestPermittedDay : Art367DateStatus
  latestSurrenderNoticeDayArt369_8 : Art367DateStatus
  effectiveRevocationDaysElapsedArt369_10 : Art367NatStatus
  waitingPeriodWaivedArt369_11OrHg40_12 : Art367BoolStatus
  reauthorizationOrActionPermitted : Art367BoolStatus
  customsStockCheckWithin48HoursHg40_3 : Art367BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- New authorization dates are proposed issue dates. Article 369(9) runs from
    annulment itself, independently of its retrospective effects. Article 369(10)
    counts only days when revocation actually produced effects. -/
def evalArt369SurrenderReauthorizationAndStock (f : Art369PostAuthFacts) : Art369PostAuthResult :=
  let res : Art369PostAuthResult :=
    let base : Art369PostAuthResult :=
    { status := .needsEvidence
      earliestPermittedDay := .notApplicable
      latestSurrenderNoticeDayArt369_8 := .notApplicable
      effectiveRevocationDaysElapsedArt369_10 := .notApplicable
      waitingPeriodWaivedArt369_11OrHg40_12 := .notApplicable
      reauthorizationOrActionPermitted := .pendingEvidence
      customsStockCheckWithin48HoursHg40_3 := .notApplicable
      missingFacts := [] }
  let invalid := { base with status := .invalidInput, reauthorizationOrActionPermitted := .notApplicable }
  let dateOut (day : Option Day) : Art367DateStatus :=
    match day with | some d => .determined d | none => .pendingEvidence
  let check (r : Art369PostAuthResult) (ok : Option Bool) :=
    { r with
      status := match ok with
        | some true => .permittedCompliant
        | some false => .nonCompliantNoticeOrConditions
        | none => .needsEvidence
      reauthorizationOrActionPermitted := toBoolOut ok }
  let proposed := f.newAuthorizationApplicationDay
  let reversed := f.priorMeasureEffectiveDay.any (fun d => proposed.any (· < d))
  let waitUntil (earliest : Option Day) (elapsed : Art367NatStatus) :=
    let ok := earliest.bind (fun d => proposed.map (fun issue => decide (d ≤ issue)))
    { base with
      status := match ok with
        | some true => .permittedCompliant
        | some false => .barredWaitingPeriodActive
        | none => .needsEvidence
      earliestPermittedDay := dateOut earliest
      waitingPeriodWaivedArt369_11OrHg40_12 := .no
      effectiveRevocationDaysElapsedArt369_10 := elapsed
      reauthorizationOrActionPermitted := toBoolOut ok }
  match f.operationKind with
  | .voluntarySurrenderNoticeArt369_8 =>
      -- 60 full intervening days under CPF Art. 75 and CPC Art. 181(1) pt. 2.
      let earliest := f.surrenderNoticeDay.map (· + 61)
      let latest := f.intendedSurrenderEffectiveDay.map (· - 61)
      let dates := { base with earliestPermittedDay := dateOut earliest
                               latestSurrenderNoticeDayArt369_8 := dateOut latest }
      if f.pendingContestedRevocationOrAnnulmentHg40_13 == some true then
        { base with status := .blockedPendingContestedSanctionHg40_13, reauthorizationOrActionPermitted := .no }
      else if f.surrenderNoticeDay.any (fun d => f.intendedSurrenderEffectiveDay.any (· < d)) then invalid
      else
        let timely := f.surrenderNoticeDay.bind (fun d => latest.map (fun due => decide (d ≤ due)))
        check dates (optAnd timely (f.pendingContestedRevocationOrAnnulmentHg40_13.map (!·)))
  | .reauthorizationAfterAnnulmentArt369_9 =>
      if reversed then invalid
      else waitUntil (f.priorMeasureEffectiveDay.map (fun d => addYears d 5)) .notApplicable
  | .reauthorizationAfterRevocationArt369_10_11 =>
      let changed := f.revokedDueToChangedConditionsArt369_11
      let voluntary := f.priorRevocationWasVoluntarySurrenderHg40_12
      let compliant := f.compliedWithExciseLawPriorToSurrenderHg40_12
      let pending := { base with earliestPermittedDay := .pendingEvidence
                                 waitingPeriodWaivedArt369_11OrHg40_12 := .pendingEvidence }
      if reversed || (changed == some true && voluntary == some true) then invalid
      else if changed == some true then
        let met := f.allChangedConditionsNowMetArt369_11
        let day := f.conditionsMetDayArt369_11
        if day.any (fun d => f.priorMeasureEffectiveDay.any (· > d)) ||
            (met == some true && day.any (fun d => proposed.any (· < d))) then invalid
        else
          check { base with
            earliestPermittedDay := if met == some false then .notApplicable else dateOut day
            waitingPeriodWaivedArt369_11OrHg40_12 := .yes } met
      else if voluntary == some true && compliant == some true then
        check { base with waitingPeriodWaivedArt369_11OrHg40_12 := .yes } (some true)
      else if (changed.isNone && voluntary != some true) || voluntary.isNone ||
          (voluntary == some true && compliant.isNone) then pending
      else
        match f.priorMeasureEffectiveDay, f.stayedExecutionDaysDuringChallengeArt369_10 with
        | some eff, some stayed =>
            let span := proposed.map (· - eff)
            if span.any (· < (stayed : Int)) then invalid
            else
              let elapsed := match span with
                | some n => Art367NatStatus.determined (n - (stayed : Int)).toNat
                | none => .pendingEvidence
              waitUntil (some (eff + 180 + (stayed : Int))) elapsed
        | _, _ => waitUntil none .pendingEvidence
  | .postTerminationStockActionArt369_12 =>
      let stock := { base with customsStockCheckWithin48HoursHg40_3 :=
        match f.terminationEvent with
        | none => .pendingEvidence
        | some .expiry => .no
        | some _ => .yes }
      match f.terminationEvent, f.stockAction with
      | some ev, some .saleOrCommercialRealisationHg40_7 =>
          -- Art. 369(12) also covers expiry and suspension. HG 40(7) supplies
          -- a written notice condition only for revocation and annulment.
          if ev == .expiry || ev == .suspension then
            { stock with status := .stockSaleOutsideHg40_7, reauthorizationOrActionPermitted := .notApplicable }
          else check stock f.notifiedCustomsInWritingOfExcisePaymentHg40_7
      | some ev, some .transferToProductionWarehouseForProcessingHg40_8_9 =>
          if (ev != .suspension && ev != .revocation) || f.stockItem == some .finishedProducts then
            { stock with status := .actionNotPermittedForEventOrItem, reauthorizationOrActionPermitted := .no }
          else if f.stockItem.isNone then stock
          else check stock (optAnd f.underTerritorialCustomsSupervisionHg40_8 f.dualCustomsCertifiedCommercialDocHg40_9)
      | _, _ => stock
  { res with
    missingFacts :=
      if res.status != .needsEvidence then []
      else
        match f.operationKind with
        | .voluntarySurrenderNoticeArt369_8 =>
            missingIfNone (.inputFact "f_pending_contested_revocation_or_annulment_hg40_13" [])
              f.pendingContestedRevocationOrAnnulmentHg40_13 ++
            missingIfNone (.inputFact "f_surrender_notice_date" []) f.surrenderNoticeDay ++
            missingIfNone (.inputFact "f_intended_surrender_effective_date" []) f.intendedSurrenderEffectiveDay
        | .reauthorizationAfterAnnulmentArt369_9 =>
            missingIfNone (.inputFact "f_prior_measure_effective_date" []) f.priorMeasureEffectiveDay ++
            missingIfNone (.inputFact "f_new_authorization_application_date" []) f.newAuthorizationApplicationDay
        | .reauthorizationAfterRevocationArt369_10_11 =>
            if f.revokedDueToChangedConditionsArt369_11 == some true then
              missingIfNone (.inputFact "f_all_changed_conditions_now_met_art369_11" [])
                f.allChangedConditionsNowMetArt369_11
            else if f.priorRevocationWasVoluntarySurrenderHg40_12 == some true &&
                f.compliedWithExciseLawPriorToSurrenderHg40_12.isNone then
              [.inputFact "f_complied_with_excise_law_prior_to_surrender_hg40_12" []]
            else if f.priorRevocationWasVoluntarySurrenderHg40_12 != some true &&
                (f.revokedDueToChangedConditionsArt369_11.isNone ||
                 f.priorRevocationWasVoluntarySurrenderHg40_12.isNone) then
              missingIfNone (.inputFact "f_revoked_due_to_changed_conditions_art369_11" [])
                f.revokedDueToChangedConditionsArt369_11 ++
              missingIfNone (.inputFact "f_prior_revocation_was_voluntary_surrender_hg40_12" [])
                f.priorRevocationWasVoluntarySurrenderHg40_12
            else
              missingIfNone (.inputFact "f_prior_measure_effective_date" []) f.priorMeasureEffectiveDay ++
              missingIfNone (.inputFact "f_stayed_execution_days_during_challenge_art369_10" [])
                f.stayedExecutionDaysDuringChallengeArt369_10 ++
              missingIfNone (.inputFact "f_new_authorization_application_date" []) f.newAuthorizationApplicationDay
        | .postTerminationStockActionArt369_12 =>
            if f.terminationEvent.isNone || f.stockAction.isNone then
              missingIfNone (.inputFact "f_termination_event" []) f.terminationEvent ++
              missingIfNone (.inputFact "f_stock_action" []) f.stockAction
            else if f.stockAction == some .saleOrCommercialRealisationHg40_7 then
              missingIfNone (.inputFact "f_notified_customs_in_writing_of_excise_payment_hg40_7" [])
                f.notifiedCustomsInWritingOfExcisePaymentHg40_7
            else if f.stockItem.isNone then
              [.inputFact "f_stock_item" []]
            else
              missingIfNone (.inputFact "f_under_territorial_customs_supervision_hg40_8" [])
                f.underTerritorialCustomsSupervisionHg40_8 ++
              missingIfNone (.inputFact "f_dual_customs_certified_commercial_doc_hg40_9" [])
                f.dualCustomsCertifiedCommercialDocHg40_9 }

/-!
## 9. Universal Kernel-Checked Statutory Invariants & Boundary Proofs
-/

/-- An administrative appeal by itself never stays the effects of any Art. 369 decision. -/
theorem art369_7_appeal_never_suspends_effects (f : Art369SanctionFacts) :
    (evalArt369SanctionGroundsAndEffects f).appealSuspendsEffectsArt369_7 = .no := by
  rfl

/-- An invalid service channel cannot establish a prospective effective date. -/
theorem art369_invalid_service_no_effective_date (communicated later : Option Day) :
    prospectiveEffect (some false) communicated later = .notApplicable := by
  rfl

/-- **Universal Theorem (`Art. 369(9)` 5-year annulment waiting bar)**: For ANY annulment date and
    proposed issue date between `annulmentDay` and `addYears annulmentDay 5`, re-authorization is barred. -/
theorem art369_9_annulment_five_year_bar (annDay appDay : Day)
    (hAfter : annDay ≤ appDay) (hBefore5Y : appDay < addYears annDay 5) :
    let res := evalArt369SurrenderReauthorizationAndStock {
      operationKind := .reauthorizationAfterAnnulmentArt369_9
      surrenderNoticeDay := none
      intendedSurrenderEffectiveDay := none
      pendingContestedRevocationOrAnnulmentHg40_13 := none
      priorMeasureEffectiveDay := some annDay
      newAuthorizationApplicationDay := some appDay
      stayedExecutionDaysDuringChallengeArt369_10 := none
      revokedDueToChangedConditionsArt369_11 := none
      allChangedConditionsNowMetArt369_11 := none
      conditionsMetDayArt369_11 := none
      priorRevocationWasVoluntarySurrenderHg40_12 := none
      compliedWithExciseLawPriorToSurrenderHg40_12 := none
      terminationEvent := none
      stockAction := none
      stockItem := none
      notifiedCustomsInWritingOfExcisePaymentHg40_7 := none
      underTerritorialCustomsSupervisionHg40_8 := none
      dualCustomsCertifiedCommercialDocHg40_9 := none
    }
    res.status = .barredWaitingPeriodActive ∧ res.reauthorizationOrActionPermitted = .no := by
  have hNotLt : ¬ (appDay < annDay) := Int.not_lt.mpr hAfter
  have hNotGe : ¬ (addYears annDay 5 ≤ appDay) := Int.not_le.mpr hBefore5Y
  simp [evalArt369SurrenderReauthorizationAndStock, hNotLt, hNotGe, Option.any, toBoolOut]

/-- **Universal Theorem (`Art. 367(4)` + `(6)` share-transfer voidability)**: For ANY non-capital-market
    share transfer by an active authorized warehousekeeper notified fewer than 60 clear days in advance,
    the transaction is voidable at the tax authority's request under `Art. 367(6)`. -/
theorem art367_6_share_transfer_breach_voidable (txDay noticeDay : Day)
    (hLate : ¬ (noticeDay + 61 ≤ txDay)) :
    let res := evalArt367CorporateAndAssetDisposal {
      authorizationStatus := .activeAuthorizedWarehousekeeper
      transactionKind := .shareOrEquityTransferArt367_4
      isCapitalMarketTransaction := some false
      transactionDay := some txDay
      authorityNotificationDay := some noticeDay
      assetDirectlyContributesToExciseProdOrStorage := none
      outstandingFiscalObligationsLei := none
      acquirerAssumedDebtByPaymentUndertaking := none
      acquirerAssumedDebtByAuthenticAct := none
      bankGuaranteeLetterLei := none
    }
    res.status = .breachVoidableAtTaxAuthorityRequestArt367_6 ∧
    res.voidableAtTaxAuthorityRequestArt367_6 = .yes := by
  simp [evalArt367CorporateAndAssetDisposal, hLate]

/-- **Boundary Proofs (`Art. 367(1)(l),(l^1),(j)`, `(2)`, `(1^3)`, `(1^5)`, `(7)`, `(8)`)**:
    - CPF Art. 75 rollover on monthly 15th (e.g. Feb 2026 -> 2026-03-15 Sun -> 2026-03-16 Mon) and Jan 5.
    - `Art. 367(1^3)` exact boundaries: `15` vs `16` days late filing, `24.99%` vs `25%` refund disallowance.
    - `Art. 367(1^5)` exact 36-month cessation and `Art. 367(8)` 10 hl small distillery excess. -/
theorem art367_core_risk_and_excess_boundaries :
    let feb2026Report := evalArt367CoreObligationsAndReporting {
      warehouseKind := .standardProductionOrStorage
      checkKind := .monthlyReportingArt367_1_l
      reportingYear := some 2026
      reportingMonth := some 2
      reportSubmittedDay := some (ymd 2026 3 16)
      intendedChangeDay := none
      advanceNoticeDay := none
      changeRegisteredAtTradeRegister := none
      tradeRegisterEffectiveDay := none
      postRegistrationNoticeDay := none
      guaranteeConstitutedArt367_1_a := none
      securityAndMeasuringMaintainedArt367_1_bc := none
      supervisedSealsMaintainedArt367_1_c := none
      lossesInvestigatedAndReportedArt367_1_i := none
      accurateRecordsAndStockSystemArt367_1_de := none
      authorityAccessInspectionAndOfficeArt367_1_fgh := none
      art364ConditionsMaintainedArt367_1_k := none
      fireSafetyAuthorizedHg39_3_2 := none
      isHighFiscalRisk := some false
    }
    let risk15Days := evalArt367HighRiskAndCessation {
      operatorProfile := .smallIndependentBreweryArt349
      asOfDay := ymd 2026 6 1
      newlyEstablishedOrShareTransferLast12M := some false
      noEconomicActivityLast12M := some false
      inactiveAndReactivatedLast12M := some false
      fiscalDomicileAtLawFirm := some false
      noExciseActivityLast36M := some false
      anafArrearsGuaranteeExecutedLast5Y := some false
      maxTaxReturnDelayDaysLast12M := some 15
      instalmentOrRestructuringDefaultLast5Y := some false
      majorityOwnerOrAdminRevokedExciseCompanyLast10Y := some false
      refundRequestedLei := some 1000
      refundDisallowedByAuditLei := some 249
      availableFundsLei := some 50000
      monthlyExciseAcquisitionsLei := some 50000
      swornQuantityDeclarationFiledArt367_1_1 := none
      art348_1_4GuaranteeConstituted := none
      exhaustionExpectedArt367_1_2 := none
      declaredQuantityExhaustionDay := none
      exhaustionNoticeToCustomsDay := none
      firstSwornDeclarationDay := none
      anafArrearsGuaranteeExecAndEnforcementDuring36M := none
    }
    let risk25Pct := evalArt367HighRiskAndCessation {
      operatorProfile := .otherAuthorizedWarehousekeeper
      asOfDay := ymd 2026 6 1
      newlyEstablishedOrShareTransferLast12M := some false
      noEconomicActivityLast12M := some false
      inactiveAndReactivatedLast12M := some false
      fiscalDomicileAtLawFirm := some false
      noExciseActivityLast36M := some false
      anafArrearsGuaranteeExecutedLast5Y := some false
      maxTaxReturnDelayDaysLast12M := some 0
      instalmentOrRestructuringDefaultLast5Y := some false
      majorityOwnerOrAdminRevokedExciseCompanyLast10Y := some false
      refundRequestedLei := some 1000
      refundDisallowedByAuditLei := some 250
      availableFundsLei := some 50000
      monthlyExciseAcquisitionsLei := some 50000
      swornQuantityDeclarationFiledArt367_1_1 := some true
      art348_1_4GuaranteeConstituted := some true
      exhaustionExpectedArt367_1_2 := none
      declaredQuantityExhaustionDay := some (ymd 2026 6 20)
      exhaustionNoticeToCustomsDay := some (ymd 2026 6 17)
      firstSwornDeclarationDay := some (ymd 2026 4 1)
      anafArrearsGuaranteeExecAndEnforcementDuring36M := some false
    }
    let distilleryExcess := evalArt367SmallProducerExcessObligations {
      producerKind := .smallDistilleryArt367_8
      actualProductionHl := 12
      precedingWineYearHl := none
      secondPrecedingWineYearHl := none
      distilleryProductionYear := some 2026
      excessDiscoveryDay := some (ymd 2026 5 1)
      notificationSubmittedDay := some (ymd 2026 6 30)
      declarationBreachedArt353_6 := some true
      standardEthylAlcoholExcisePerHlLei := none
    }
    feb2026Report.status = .compliant ∧
    feb2026Report.statutoryDeadline = .determined (ymd 2026 3 16) ∧
    feb2026Report.breachExcludedFromArt369_2_cRevocation = .yes ∧
    risk15Days.status = .notHighFiscalRisk ∧
    risk15Days.notifyingAuthorityArt367_1_4 = .territorialCustomsAuthority ∧
    risk25Pct.status = .highRiskActiveCompliant ∧
    risk25Pct.notifyingAuthorityArt367_1_4 = .authorizationCommission ∧
    risk25Pct.exhaustionNoticeTimelyArt367_1_2 = .yes ∧
    distilleryExcess.status = .excessCompliantNotificationAndDutyComputed ∧
    distilleryExcess.excessQuantityHl = .determined 2 ∧
    distilleryExcess.standardExciseOnExcessLei = .determined (1169698 / 100) := by
  decide +kernel

/-- **Boundary Proofs (`Art. 369(2)(c),(f)`, `(3)`, `(4^1)`, `(10)`, `(11)`, `(12)` + `HG pct. 40`)**:
    - `Art. 367(1)(l)` monthly reporting breach alone does NOT trigger `Art. 369(2)(c)` revocation; `60` days
      arrears does not trigger `(2)(f)`, `61` days does.
    - `Art. 369(10)` contested stay extends 180-day period; `(11)` waives 180 days on meeting changed conditions.
    - `Art. 369(12)` + `HG pct. 40(8)-(9)`: raw materials transfer on revocation allowed; finished goods blocked. -/
theorem art369_sanction_reauth_and_stock_boundaries :
    let monthlyOnly := evalArt369SanctionGroundsAndEffects {
      annulmentInaccurateOrIncompleteInfo := some false
      naturalPersonDeathOrInsolvencyOrConvictionArt369_2_a := some false
      legalPersonInsolvencyOrAdminConvictionArt369_2_b := some false
      art367BreachOtherThan1_lArt369_2_c := some false
      art367_1_lMonthlyReportingBreachOnly := some true
      warehousePremisesSaleArt369_2_d := some false
      voluntarySurrenderRequestArt369_2_e := some false
      anafArrearsOverdueDaysArt369_2_f := some 60
      storageWarehouseLowOutflowContinuousMonthsArt369_2_g := some 5
      suspensionBasis := .none
      proposedByControlBodyArt369_3 := some false
      nonFiscalDeficiencyCuredIn10WorkdaysHg40_4 := none
      decisionMeasure := none
      refusedOrAbsentAtFiscalDomicile := none
      issuingAuthority := .authorizationCommissionArt369_4
      communicationChannel := some .spvElectronicPlatform
      communicationOrPostingDay := some (ymd 2026 5 1)
      authorizationIssueDay := none
      specifiedLaterEffectiveDay := none
      administrativeAppealFiled := some true
    }
    let revStayed := evalArt369SurrenderReauthorizationAndStock {
      operationKind := .reauthorizationAfterRevocationArt369_10_11
      surrenderNoticeDay := none
      intendedSurrenderEffectiveDay := none
      pendingContestedRevocationOrAnnulmentHg40_13 := none
      priorMeasureEffectiveDay := some (ymd 2026 1 1)
      newAuthorizationApplicationDay := some (ymd 2026 7 15) -- 195 raw days - 30 stayed = 165 < 180
      stayedExecutionDaysDuringChallengeArt369_10 := some 30
      revokedDueToChangedConditionsArt369_11 := some false
      allChangedConditionsNowMetArt369_11 := none
      conditionsMetDayArt369_11 := none
      priorRevocationWasVoluntarySurrenderHg40_12 := some false
      compliedWithExciseLawPriorToSurrenderHg40_12 := none
      terminationEvent := none
      stockAction := none
      stockItem := none
      notifiedCustomsInWritingOfExcisePaymentHg40_7 := none
      underTerritorialCustomsSupervisionHg40_8 := none
      dualCustomsCertifiedCommercialDocHg40_9 := none
    }
    let stockRawOk := evalArt369SurrenderReauthorizationAndStock {
      operationKind := .postTerminationStockActionArt369_12
      surrenderNoticeDay := none
      intendedSurrenderEffectiveDay := none
      pendingContestedRevocationOrAnnulmentHg40_13 := none
      priorMeasureEffectiveDay := none
      newAuthorizationApplicationDay := none
      stayedExecutionDaysDuringChallengeArt369_10 := none
      revokedDueToChangedConditionsArt369_11 := none
      allChangedConditionsNowMetArt369_11 := none
      conditionsMetDayArt369_11 := none
      priorRevocationWasVoluntarySurrenderHg40_12 := none
      compliedWithExciseLawPriorToSurrenderHg40_12 := none
      terminationEvent := some .revocation
      stockAction := some .transferToProductionWarehouseForProcessingHg40_8_9
      stockItem := some .rawMaterials
      notifiedCustomsInWritingOfExcisePaymentHg40_7 := none
      underTerritorialCustomsSupervisionHg40_8 := some true
      dualCustomsCertifiedCommercialDocHg40_9 := some true
    }
    let stockFinBlocked := evalArt369SurrenderReauthorizationAndStock {
      operationKind := .postTerminationStockActionArt369_12
      surrenderNoticeDay := none
      intendedSurrenderEffectiveDay := none
      pendingContestedRevocationOrAnnulmentHg40_13 := none
      priorMeasureEffectiveDay := none
      newAuthorizationApplicationDay := none
      stayedExecutionDaysDuringChallengeArt369_10 := none
      revokedDueToChangedConditionsArt369_11 := none
      allChangedConditionsNowMetArt369_11 := none
      conditionsMetDayArt369_11 := none
      priorRevocationWasVoluntarySurrenderHg40_12 := none
      compliedWithExciseLawPriorToSurrenderHg40_12 := none
      terminationEvent := some .revocation
      stockAction := some .transferToProductionWarehouseForProcessingHg40_8_9
      stockItem := some .finishedProducts
      notifiedCustomsInWritingOfExcisePaymentHg40_7 := none
      underTerritorialCustomsSupervisionHg40_8 := some true
      dualCustomsCertifiedCommercialDocHg40_9 := some true
    }
    monthlyOnly.status = .noStatutoryGroundTriggered ∧
    monthlyOnly.applicableMeasure = .noMeasureEstablished ∧
    revStayed.status = .barredWaitingPeriodActive ∧
    revStayed.effectiveRevocationDaysElapsedArt369_10 = .determined 165 ∧
    stockRawOk.status = .permittedCompliant ∧
    stockRawOk.customsStockCheckWithin48HoursHg40_3 = .yes ∧
    stockFinBlocked.status = .actionNotPermittedForEventOrItem := by
  decide +kernel

theorem art367_369_missing_facts_branches :
    (evalArt367SmallProducerExcessObligations {
      producerKind := .smallIndependentWineArt367_7
      actualProductionHl := 1200
      precedingWineYearHl := none
      secondPrecedingWineYearHl := some 900
      distilleryProductionYear := none
      excessDiscoveryDay := none
      notificationSubmittedDay := none
      declarationBreachedArt353_6 := none
      standardEthylAlcoholExcisePerHlLei := none
    }).missingFacts = [.inputFact "f_preceding_wine_year_hl" []] := by
  decide +kernel

end RoFiscal.Articles.Art367_369
