-- ABOUTME: Formalization of Romanian Fiscal Code Art. 315^1(1)-(18) and HG 1/2016 Titlul VII pct. 87^1(1)-(15) special flat-rate scheme for farmers.
-- ABOUTME: Covers strict farmer eligibility and Art. 310 separation, flat-rate compensation, supply-vs-invoice listing, Art. 315^1(9) dual-reading ICA threshold and Art. 317 retention, and CPF-aligned exit/re-entry/deregistration timelines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Articles.Art269_270s1
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Vat

namespace RoFiscal.Articles.VatResidual

inductive SpecialRegBasis317 where
  | threshold
  | electedIca
  | servicesOrFarm
  | scheme315
deriving DecidableEq, Repr

def firstExitYear317 (startYear : Int) : SpecialRegBasis317 → Option Int
  | .threshold => some (startYear + 2)
  | .electedIca => some (startYear + 3)
  | .servicesOrFarm => some (startYear + 1)
  | .scheme315 => none

end RoFiscal.Articles.VatResidual

namespace RoFiscal.Articles.VatSpecial

open RoFiscal.Core

namespace BlockId
def termFrom29February : Nat := 31409 -- Arts. 314(9), 315(11), 315^1(15), 315^2(21): 2/3-yr term from 29 Feb
end BlockId

def fkArt315_1BuyerRecovery : FactKey := .transitionalAct 315017

/-- Deduplicate `FactKey` lists preserving first occurrence. -/
def dedupKeysFrom (seen : List FactKey) : List FactKey → List FactKey
  | [] => []
  | k :: ks => if seen.contains k then dedupKeysFrom seen ks else k :: dedupKeysFrom (k :: seen) ks

def dedupKeys (ks : List FactKey) : List FactKey := dedupKeysFrom [] ks

/-- Cumulative tri-state conjunction with honest missing-fact aggregation and immediate `false` short-circuit. -/
def allOfFacts (cs : List (Option Bool × FactKey)) : Verdict Bool :=
  if cs.any (fun c => c.1 == some false) then .value false
  else
    let unknown := cs.filter (fun c => c.1 == none)
    if unknown.isEmpty then .value true
    else .blocked (.missing (dedupKeys (unknown.map Prod.snd)))

def farmerIcaThresholdRoBani : Nat := 3400000      -- 34,000.00 lei (Arts. 268(4), 315^1(9)-(11), HG VII pct. 87^1(6)-(8))
def evalFarmerIcaThresholdEurCents : Nat := 1000000   -- EUR 10,000.00 statutory headline reference (Art. 315^1(9))
def farmerOptNormalLockInYears : Nat := 2         -- Art. 315^1(15)

inductive FarmerLegalForm where
  | naturalPerson
  | pfa
  | individualEnterprise
  | familyEnterprise
  | corporateEntitySrlSa
deriving DecidableEq, Repr

def FarmerLegalForm.isEligibleArt315_1 : FarmerLegalForm → Bool
  | .naturalPerson | .pfa | .individualEnterprise | .familyEnterprise => true
  | .corporateEntitySrlSa => false

def farmerFlatRatePct (year : Int) : Option Nat :=
  if year < 2017 then none
  else if year = 2017 then some 1
  else if year = 2018 then some 4
  else some 8

/-- F5 (`Art. 315^1(9)-(11)`, `Art. 268(4)`, `HG VII pct. 87^1(6)-(8)`): Farmer intra-Community acquisitions:
    - Opted for general rules or BOTH years strictly exceed `34,000 lei` (`3,400,000 bani`) -> `.value true`;
    - Not opted and BOTH years `≤ 34,000 lei` -> `.value false`;
    - Not opted and ONLY ONE year exceeds `34,000 lei` -> `.blocked (.disputed 3150109)` (literal disjunctive
      `"sau"` exception vs EU Directive 2006/112 Art. 3(2) & HG pct. 87^1(7)-(8)). -/
def evalFarmerIcaTaxable (optedGeneral : Bool) (priorYearIcaBani currentYearIcaBani : Nat) : Verdict Bool :=
  if optedGeneral then .value true
  else
    let pOver := decide (farmerIcaThresholdRoBani < priorYearIcaBani)
    let cOver := decide (farmerIcaThresholdRoBani < currentYearIcaBani)
    if pOver && cOver then .value true
    else if !pOver && !cOver then .value false
    else .blocked (.disputed 3150109)

/-- `Art. 315^1(15)`: After opting into normal VAT regime, farmer cannot return for at least 2 years
    from VAT registration date (blocks on 29 Feb registration day, Div 9). -/
def evalFarmerMayRejoin (registrationDay requestDay : Core.Date) : Verdict Bool :=
  if !requestDay.isValid then .blocked (.outOfScope BlockId.invalidDate)
  else if requestDay.serial < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else if !registrationDay.isValid then .blocked (.outOfScope BlockId.invalidDate)
  else
    match datePlusYears registrationDay farmerOptNormalLockInYears with
    | none =>
        -- 29 Feb registration -> candidate 2-yr anniversaries are 28 Feb and 1 Mar of year+2.
        -- Only 28 Feb sits on the seam (true under 28 Feb, false under 1 Mar).
        let feb28 : Core.Date := { year := registrationDay.year + (farmerOptNormalLockInYears : Int), month := 2, day := 28 }
        let mar01 : Core.Date := { year := registrationDay.year + (farmerOptNormalLockInYears : Int), month := 3, day := 1 }
        if requestDay.serial < feb28.serial then .value false
        else if mar01.serial ≤ requestDay.serial then .value true
        else .blocked (.unresolvedRef BlockId.termFrom29February)
    | some limit => .value (decide (limit.serial ≤ requestDay.serial))

/-- `Art. 315^1(1)(d)-(e),(3)(a)-(b)`: Agricultural products qualify under both `(3)(a)` and `(3)(b)`;
    agricultural services qualify under `(3)(a)` only. -/
inductive FarmerSupplyKind where
  | agriculturalProducts
  | agriculturalServices
deriving DecidableEq, Repr

/-- `Art. 315^1(3)(a)-(b)` buyer classification (B5). -/
inductive FarmerBuyerKind where
  | otherTaxablePersonNotRoFlatRateFarmer             -- Art. 315^1(3)(a)
  | roFlatRateFarmer                                  -- excluded from Art. 315^1(3)(a)
  | nonTaxableLegalPersonOwingArrivalIcaVatArt294_2   -- Art. 315^1(3)(b) (products under Art. 294(2))
  | otherNonTaxablePerson                             -- excluded
deriving DecidableEq, Repr

/-- `Art. 315^1(17)-(18)` buyer recovery route (strictly independent of seller's right to `8%` compensation, B5). -/
inductive FarmerBuyerRecovery where
  | none
  | deductionArt315_1_17   -- Art. 316-registered buyer + paid + Art. 297-301 deduction right
  | refundArt315_1_18      -- Non-established, non-Art. 316 taxable buyer + paid + deduction right
deriving DecidableEq, Repr

def FarmerBuyerRecovery.isArt315s1Para17Deductible : FarmerBuyerRecovery → Bool
  | .deductionArt315_1_17 => true
  | _ => false

/-- Standalone `Art. 315^1(17)-(18)` buyer recovery evaluator (B5). -/
def evalFarmerBuyerRecovery (buyerKind : FarmerBuyerKind)
    (buyerRegisteredArt316 buyerEstablishedInRomania invoicePaid buyerHasDeductionRight : Option Bool) :
    Verdict FarmerBuyerRecovery :=
  match buyerKind with
  | .otherTaxablePersonNotRoFlatRateFarmer =>
      -- Unpaid invoice or lacking Art. 297-301 deduction right immediately bars both (17) deduction and (18) refund!
      if invoicePaid == some false || buyerHasDeductionRight == some false then
        .value .none
      else if buyerRegisteredArt316 == some false && buyerEstablishedInRomania == some true then
        -- Domestic taxable buyer outside Art. 316 has neither (17) deduction nor (18) non-established refund!
        .value .none
      else
        match buyerRegisteredArt316 with
        | some true =>
            match allOfFacts [(invoicePaid, fkArt315_1BuyerRecovery),
                              (buyerHasDeductionRight, fkArt315_1BuyerRecovery)] with
            | .blocked b => .blocked b
            | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
            | .value false => .value .none
            | .value true => .value .deductionArt315_1_17
        | some false =>
            let nonEstRO : Option Bool := buyerEstablishedInRomania.map (!·)
            match allOfFacts [(nonEstRO, fkArt315_1BuyerRecovery),
                              (invoicePaid, fkArt315_1BuyerRecovery),
                              (buyerHasDeductionRight, fkArt315_1BuyerRecovery)] with
            | .blocked b => .blocked b
            | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
            | .value false => .value .none
            | .value true => .value .refundArt315_1_18
        | none => .blocked (.missing [fkArt315_1BuyerRecovery])
  | .nonTaxableLegalPersonOwingArrivalIcaVatArt294_2 =>
      -- Non-taxable legal person has no Art. 315^1(17)/(18) taxable-person deduction/refund right
      .value .none
  | .roFlatRateFarmer | .otherNonTaxablePerson => .value .none

/-- Universal `Art. 315^1(17)` invariant (B5): buyer deduction is granted ONLY when the buyer is
    registered under `Art. 316`, has paid the invoice, and holds deduction entitlement under `Arts. 297-301`. -/
theorem farmer_buyer_deduction_requires_all_three
    (bk : FarmerBuyerKind) (reg est paid right : Option Bool)
    (h : evalFarmerBuyerRecovery bk reg est paid right = .value .deductionArt315_1_17) :
    bk = .otherTaxablePersonNotRoFlatRateFarmer ∧
    reg = some true ∧ paid = some true ∧ right = some true := by
  cases bk <;>
  rcases reg with _ | (_ | _) <;>
  rcases est with _ | (_ | _) <;>
  rcases paid with _ | (_ | _) <;>
  rcases right with _ | (_ | _) <;>
  simp [evalFarmerBuyerRecovery, allOfFacts, dedupKeys, dedupKeysFrom] at h ⊢

end RoFiscal.Articles.VatSpecial

namespace RoFiscal.Articles.Art315s1

open RoFiscal.Core RoFiscal.Procedure.CpfBridge

/-- `OG 22/2025` effective date for the `395,000 lei` `Art. 310` domestic SME exemption ceiling. -/
private def art310Ceiling395kEffectiveDay : Day := ymd 2025 9 1

/-- `Art. 310(1)` domestic SME ceiling effective `2025-09-01` (`OG nr. 22/2025`, `395,000 lei = 39,500,000 bani`), read from `Parameters.Vat`. -/
def art310SmallEnterpriseCeilingBani : Nat :=
  (RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.stepOn art310Ceiling395kEffectiveDay).value

private def firstOfNextMonthCivil (d : Core.Date) : Core.Date :=
  if d.month == 12 then { year := d.year + 1, month := 1, day := 1 }
  else { year := d.year, month := d.month + 1, day := 1 }

private def firstOfNextMonthDay (d : Core.Date) : Day :=
  (firstOfNextMonthCivil d).serial

private def lastDayOfMonthDay (d : Core.Date) : Day :=
  ymd d.year d.month (daysInMonth d.year d.month)

private def twentyFifthOfNextMonthDay (d : Core.Date) : Day :=
  if d.month == 12 then ymd (d.year + 1) 1 25
  else ymd d.year (d.month + 1) 25

/-- `CPF Art. 75` & `CPC Art. 181(2)` effective day 1-10 filing window check (`Art. 315^1(15)-(16)`):
    days 1-10 are unconditionally inside the nominal window; days 11-15 test `evalNextWorkingDayVerdict`
    of the 10th (e.g., Sunday 10 May 2026 -> Monday 11 May 2026 valid, Tuesday 12 May 2026 invalid);
    days > 15 are always outside the window. -/
def isWithinDay1To10Cpf75Window (d : Core.Date) : Verdict Bool :=
  if !d.isValid then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if 1 ≤ d.day && d.day ≤ 10 then
    .value true
  else if 15 < d.day then
    .value false
  else
    Core.Verdict.bind (evalNextWorkingDayVerdict (ymd d.year d.month 10)) fun effCutoff =>
      .value (decide (d.serial ≤ effCutoff))

/-- `CPF Art. 75` & `Art. 155(2)` effective due date for an `Art. 315^1(16)` final D300 return
    following `comm` (communication of Art. 316 cancellation decision):
    - When `comm` falls in November, the nominal `25 December` deadline pulls back to `21 December`
      (`CPF Art. 155(2)`) rolled backward to the previous working day if non-working;
    - Otherwise, `25`th of the following month rolled forward to the next working day;
    - Blocks with `.missing [.historicalText 139 1]` outside the `2025..2032` holiday calendar. -/
def effectiveFinalD300DueDateVerdict (comm : Core.Date) : Verdict Day :=
  if !comm.isValid then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if comm.month == 11 then
    evalPrevWorkingDayVerdict (ymd comm.year 12 21)
  else
    evalNextWorkingDayVerdict (twentyFifthOfNextMonthDay comm)

/-!
## 1. Eligibility, Dual Activity (`Art. 310` Turnover Separation), Register Enrolment & VAT Exemptions
(`Art. 315^1(1),(4),(5),(7),(13)`, `HG 1/2016 Titlul VII pct. 87^1(1)-(5)`)
-/

structure Art315s1EligibilityFacts where
  evalDate : Core.Date
  legalForm : RoFiscal.Articles.VatSpecial.FarmerLegalForm
  establishedInRomania : Option Bool := none
  /-- Performs agricultural production (`HG pct. 87^1(1)-(2)`) or agricultural services (`HG pct. 87^1(3)`). -/
  performsQualifyingAgriculturalActivity : Option Bool := none
  /-- `HG pct. 87^1(2)`: industrial transformation beyond normal farm equipment does not qualify as agricultural production. -/
  industrialTransformationOnly : Bool := false
  /-- Already registered under `Art. 316` or barred by the `Art. 315^1(15)` 2-year re-entry lock-in. -/
  alreadyRegisteredArt316OrInTwoYearLockIn : Option Bool := none
  /-- Annual turnover from qualifying agricultural activities in bani (`Art. 315^1(4)(c)` excludes this from `Art. 310`). -/
  agriculturalTurnoverBani : Nat := 0
  /-- `Art. 315^1(13)`: whether the farmer also performs non-agricultural economic activities. -/
  hasOtherEconomicActivities : Option Bool := none
  /-- Annual turnover from non-agricultural economic activities in bani (`Art. 310` ceiling applies here only). -/
  otherActivitiesTurnoverBani : Option Nat := none
  /-- `Art. 310(3)` second sentence: other activities exclusively exempt without right under `Art. 292`. -/
  otherActivitiesExclusivelyExemptArt292 : Bool := false
  /-- Indicates the non-agricultural activity was started recently (does NOT by itself prove `Art. 310(4)` newly established taxable person status, commencement estimate or normal-regime election). -/
  newlyEstablishedOtherActivity : Bool := false
  /-- `Art. 315^1(5)` & `HG pct. 87^1(5)`: whether ANAF notification for the Register of Farmers was filed. -/
  notifiedAnafForFarmerRegister : Option Bool := none
  /-- Date of ANAF notification (`Art. 315^1(5)` enrolment deadline = 1st of the following month). -/
  notificationDate : Option Core.Date := none
  /-- Whether the farmer is already listed in the public ANAF Register of Farmers on `evalDate`. -/
  enrolledInFarmerRegisterOnEvalDate : Option Bool := none
deriving DecidableEq, Repr

inductive Art315s1EligibilityStatus where
  | eligibleAndRegisteredMayInvoiceCompensation
  | eligibleSchemeAppliesCannotInvoiceUntilRegistered
  | eligiblePendingRegisterEnrolmentConfirmation
  | ineligibleLegalFormCorporate
  | ineligibleNotEstablishedInRomania
  | ineligibleNoQualifyingAgriculturalActivity
  | ineligibleRegisteredArt316OrLockedOut
  | ineligibleFarmerCeilingAtExact395kArt315_1b
  | ineligibleOtherActivitiesExceededArt310
  | missingEligibilityEvidence
  | conflictingEligibilityFacts
deriving DecidableEq, Repr

structure Art315s1EligibilityResult where
  status : Art315s1EligibilityStatus
  schemeApplies : Option Bool
  mayInvoiceFlatRateCompensation : Option Bool
  flatRatePct : Option Nat
  /-- `Art. 315^1(4)(c)` & `(13)`: turnover counted toward the `Art. 310` SME ceiling (strictly excludes agricultural turnover). -/
  art310RelevantTurnoverBani : Option Nat
  otherActivitiesEligibleArt310 : Option Bool
  mustRegisterNormalArt316 : Option Bool
  /-- `Art. 315^1(4)(a)-(b)`: no VAT collection on agricultural outputs and no input VAT deduction. -/
  exemptFromArt316VatCollectionAndDeduction : Option Bool
  /-- `Art. 315^1(7)(a)-(c)`: exempt from `Art. 321` VAT records, `Art. 323` D300 returns, and `Art. 316` obligations. -/
  exemptFromArt321RecordsAndArt323Returns : Option Bool
  /-- `Art. 315^1(5)`: deadline for ANAF enrolment in the Register of Farmers (1st of month following notification). -/
  anafRegisterEnrolmentDeadline : Option Day
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def optMissing {α : Type} (o : Option α) (fk : FactKey) : List FactKey :=
  if o.isNone then [fk] else []

private def emptyEligibilityResult (st : Art315s1EligibilityStatus) (mf : List FactKey := []) : Art315s1EligibilityResult :=
  ⟨st, none, none, none, none, none, none, none, none, none, mf⟩

def evalArt315s1EligibilityAndDualActivity (f : Art315s1EligibilityFacts) :
    Verdict Art315s1EligibilityResult :=
  if !f.evalDate.isValid then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if f.evalDate.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else if match f.notificationDate with | some nd => !nd.isValid | none => false then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else
    -- Reject contradictory fact combinations before certifying any eligibility result.
    let conflictOtherTurnover : Bool :=
      f.hasOtherEconomicActivities == some false &&
      (f.otherActivitiesExclusivelyExemptArt292 ||
       (match f.otherActivitiesTurnoverBani with | some t => decide (0 < t) | none => false))
    let conflictIndustrial : Bool :=
      f.industrialTransformationOnly && f.performsQualifyingAgriculturalActivity == some true
    let conflictNotif : Bool :=
      (f.notifiedAnafForFarmerRegister == some false &&
        (f.enrolledInFarmerRegisterOnEvalDate == some true || f.notificationDate.isSome)) ||
      (match f.notificationDate with
        | some nd => decide (f.evalDate.serial < nd.serial)
        | none => false)
    if conflictOtherTurnover || conflictIndustrial || conflictNotif then
      .value (emptyEligibilityResult .conflictingEligibilityFacts)
    else if !f.legalForm.isEligibleArt315_1 then
      .value ⟨.ineligibleLegalFormCorporate, some false, some false, none, none, none, none, some false, some false, none, []⟩
    else if f.establishedInRomania == some false then
      .value ⟨.ineligibleNotEstablishedInRomania, some false, some false, none, none, none, none, some false, some false, none, []⟩
    else if f.industrialTransformationOnly || f.performsQualifyingAgriculturalActivity == some false then
      .value ⟨.ineligibleNoQualifyingAgriculturalActivity, some false, some false, none, none, none, none, some false, some false, none, []⟩
    else if f.alreadyRegisteredArt316OrInTwoYearLockIn == some true then
      .value ⟨.ineligibleRegisteredArt316OrLockedOut, some false, some false, none, none, none, none, some false, some false, none, []⟩
    else if f.hasOtherEconomicActivities == some true && f.evalDate.serial < art310Ceiling395kEffectiveDay then
      -- Pre-2025-09-01 Art. 310 ceilings (220k / 300k / Aug 2025 transition) require historical Art. 310(1) text.
      .blocked (.missing [.historicalText 310 1])
    else
      match f.establishedInRomania, f.performsQualifyingAgriculturalActivity,
            f.alreadyRegisteredArt316OrInTwoYearLockIn, f.hasOtherEconomicActivities with
      | some true, some true, some false, some hasOther =>
          let pendingEnrolMissing : List FactKey :=
            [.inputFact "f_enrolled_in_farmer_register_on_eval_date" []] ++
            optMissing f.notifiedAnafForFarmerRegister (.inputFact "f_notified_anaf_for_farmer_register" [])
          if hasOther then
            -- Art. 315^1(1)(b) & HG pct. 87^1(14): farmer eligibility requires other-activity turnover STRICTLY < 395,000 lei,
            -- evaluated separately from Art. 310(1) equality SME relief and Art. 310(3) exclusively-Art.-292 exemption!
            match f.otherActivitiesTurnoverBani with
            | none =>
                .value (emptyEligibilityResult .missingEligibilityEvidence
                  [.inputFact "f_other_activities_turnover_lei" []])
            | some otherT =>
                if art310SmallEnterpriseCeilingBani < otherT then
                  -- Strictly > 395,000 lei: farmer ineligible; if other activities are exclusively Art. 292 exempt,
                  -- Art. 310(2)/(3) SME status depends on Art. 292(2) sub-letter & incidentality -> leave undetermined.
                  let otherElig : Option Bool := if f.otherActivitiesExclusivelyExemptArt292 then none else some false
                  let mustReg : Option Bool := if f.otherActivitiesExclusivelyExemptArt292 then none else some true
                  .value ⟨.ineligibleOtherActivitiesExceededArt310, some false, some false, none,
                          some otherT, otherElig, mustReg, some false, some false, none, []⟩
                else if otherT == art310SmallEnterpriseCeilingBani then
                  -- Exact 395,000.00 lei: FAILS strict < 395,000 farmer ceiling (Art. 315^1(1)(b)).
                  -- Continuing person under Art. 310(1) still allows equality for SME relief;
                  -- when newlyEstablishedOtherActivity = true, starting a second activity does not prove Art. 310(4)
                  -- newly-established-person status, commencement estimate or normal-regime choice -> withhold separate SME result!
                  let otherElig : Option Bool :=
                    if f.newlyEstablishedOtherActivity then none else some true
                  let mustReg : Option Bool :=
                    if f.newlyEstablishedOtherActivity then none else some false
                  .value ⟨.ineligibleFarmerCeilingAtExact395kArt315_1b, some false, some false, none,
                          some otherT, otherElig, mustReg, some false, some false, none, []⟩
                else
                  let pct := RoFiscal.Articles.VatSpecial.farmerFlatRatePct f.evalDate.year
                  let enrolDeadline : Option Day := f.notificationDate.map firstOfNextMonthDay
                  -- Strict < 395,000 lei farmer ceiling passes, while separate Art. 310(4) startup SME
                  -- eligibility is withheld throughout <= 395,000 when newlyEstablishedOtherActivity = true.
                  let otherElig : Option Bool :=
                    if f.newlyEstablishedOtherActivity then none else some true
                  let mustReg : Option Bool :=
                    if f.newlyEstablishedOtherActivity then none else some false
                  match f.enrolledInFarmerRegisterOnEvalDate, f.notifiedAnafForFarmerRegister with
                  | some true, _ =>
                      .value ⟨.eligibleAndRegisteredMayInvoiceCompensation, some true, some true, pct,
                              some otherT, otherElig, mustReg, some true, some true, enrolDeadline, []⟩
                  | some false, _ =>
                      .value ⟨.eligibleSchemeAppliesCannotInvoiceUntilRegistered, some true, some false, pct,
                              some otherT, otherElig, mustReg, some true, some true, enrolDeadline, []⟩
                  | none, some false =>
                      .value ⟨.eligibleSchemeAppliesCannotInvoiceUntilRegistered, some true, some false, pct,
                              some otherT, otherElig, mustReg, some true, some true, enrolDeadline, []⟩
                  | none, _ =>
                      .value ⟨.eligiblePendingRegisterEnrolmentConfirmation, some true, none, pct,
                              some otherT, otherElig, mustReg, some true, some true, enrolDeadline, pendingEnrolMissing⟩
          else
            let pct := RoFiscal.Articles.VatSpecial.farmerFlatRatePct f.evalDate.year
            let enrolDeadline : Option Day := f.notificationDate.map firstOfNextMonthDay
            match f.enrolledInFarmerRegisterOnEvalDate, f.notifiedAnafForFarmerRegister with
            | some true, _ =>
                .value ⟨.eligibleAndRegisteredMayInvoiceCompensation, some true, some true, pct,
                        some 0, none, some false, some true, some true, enrolDeadline, []⟩
            | some false, _ =>
                .value ⟨.eligibleSchemeAppliesCannotInvoiceUntilRegistered, some true, some false, pct,
                        some 0, none, some false, some true, some true, enrolDeadline, []⟩
            | none, some false =>
                .value ⟨.eligibleSchemeAppliesCannotInvoiceUntilRegistered, some true, some false, pct,
                        some 0, none, some false, some true, some true, enrolDeadline, []⟩
            | none, _ =>
                .value ⟨.eligiblePendingRegisterEnrolmentConfirmation, some true, none, pct,
                        some 0, none, some false, some true, some true, enrolDeadline, pendingEnrolMissing⟩
      | _, _, _, _ =>
          let mf :=
            optMissing f.establishedInRomania (.inputFact "f_established_in_romania" []) ++
            optMissing f.performsQualifyingAgriculturalActivity (.inputFact "f_performs_qualifying_agricultural_activity" []) ++
            optMissing f.alreadyRegisteredArt316OrInTwoYearLockIn (.inputFact "f_already_registered_art316_or_in_two_year_lock_in" []) ++
            optMissing f.hasOtherEconomicActivities (.inputFact "f_has_other_economic_activities" []) ++
            (if f.hasOtherEconomicActivities == some true then
               optMissing f.otherActivitiesTurnoverBani (.inputFact "f_other_activities_turnover_lei" [])
             else [])
          .value (emptyEligibilityResult .missingEligibilityEvidence mf)

/-!
## 2. Flat-Rate Compensation, Mandatory Invoices (`Art. 315^1(8)`), Buyer Separate Records (`(6)`) & Recovery (`(17)-(18)`)
(`Art. 315^1(1)(h),(2)-(3),(6),(8),(17)-(18)`, `HG 1/2016 Titlul VII pct. 87^1(4)-(5),(15)`)
-/

inductive Art315s1OperationKind where
  /-- `Art. 315^1(8)(a)` + `(3)`: domestic qualifying supply of agricultural products/services. -/
  | qualifyingAgriculturalSupplyArt315_1_3
  /-- `Art. 315^1(8)(b)`: distance sale (`Art. 266(1) pct. 35`) with place of supply in Romania. -/
  | distanceSaleRoPlaceArt315_1_8b
  /-- `Art. 315^1(8)(c)`: intra-EU goods supply to buyer providing a valid other-MS VAT ID. -/
  | intraEuGoodsSupplyValidBuyerVatArt315_1_8c
  /-- `Art. 315^1(8)(d)`: `Art. 270(10)` deemed intra-EU transfer of own agricultural goods. -/
  | deemedIntraEuTransferArt315_1_8d
  /-- `Art. 315^1(8)(e)`: `Art. 278(2)` intra-EU B2B agricultural service with reverse charge in recipient's MS. -/
  | intraEuB2bServiceArt315_1_8e
  /-- Domestic supply outside `(3)` and `(8)(b)-(e)` (e.g. direct retail to consumer or another RO flat-rate farmer). -/
  | otherNonQualifyingDomesticSupply
deriving DecidableEq, Repr

structure Art315s1TransactionFacts where
  supplyDate : Core.Date
  farmerAppliesSpecialScheme : Option Bool := none
  /-- `Art. 315^1(5)` & `HG pct. 87^1(15)`: farmer listed in ANAF Register of Farmers on `supplyDate` (governs buyer recovery & separate records). -/
  farmerEnrolledInRegisterOnSupplyDate : Option Bool := none
  /-- `HG pct. 87^1(5)`: farmer listed in ANAF Register of Farmers on the invoice issue date (governs right to include flat-rate compensation on invoice). -/
  farmerEnrolledInRegisterOnInvoiceDate : Option Bool := none
  operationKind : Art315s1OperationKind
  supplyKind : RoFiscal.Articles.VatSpecial.FarmerSupplyKind
  buyerKind : Option RoFiscal.Articles.VatSpecial.FarmerBuyerKind := none
  /-- `HG pct. 87^1(4)`: price/tariff excluding non-deductible input VAT paid by the farmer. -/
  priceExcludingNonDeductibleInputVatBani : Option Nat := none
  /-- Set `true` if the supplied price base still embeds non-deductible input VAT (violates `HG pct. 87^1(4)`). -/
  priceIncludesNonDeductibleInputVat : Bool := false
  /-- `Art. 315^1(8)`: invoice contains `Art. 319(20)` details, farmer-scheme mention, flat-rate %, and compensation. -/
  invoiceHasArt319_20AndFarmerMentions : Option Bool := none
  buyerEstablishedInRomania : Option Bool := none
  buyerRegisteredArt316 : Option Bool := none
  /-- `Art. 315^1(17)-(18)`: `"achitata agricultorului"` (compensation actually paid to the farmer). -/
  compensationPaidToFarmer : Option Bool := none
  /-- `Art. 315^1(17)-(18)`: buyer holds input-VAT deduction entitlement under `Arts. 297-301`. -/
  buyerHasArt297_301DeductionRight : Option Bool := none
deriving DecidableEq, Repr

inductive Art315s1TransactionStatus where
  | compensationAndBuyerRecoveryDetermined
  | compensationInvoicedPostListingBuyerRecoveryBarredHg87_1_15
  | compensationApplicableMissingBuyerOrInvoiceEvidence
  | compensationBlockedFarmerNotRegisteredInRegister
  | invoiceMandatoryNoFlatRateCompensation
  | noCompensationNoMandatoryInvoice
  | notUnderFarmerScheme
  | invalidBaseIncludesNonDeductibleInputVat
  | conflictingTransactionFacts
  | missingTransactionEvidence
deriving DecidableEq, Repr

structure Art315s1TransactionResult where
  status : Art315s1TransactionStatus
  qualifiesForCompensationArt315_1_3 : Option Bool
  compensationAllowed : Option Bool
  flatRatePct : Option Nat
  compensationBani : Option Rat
  invoiceMandatoryArt315_1_8 : Option Bool
  invoiceCompliantArt315_1_8 : Option Bool
  /-- `Art. 315^1(6)`: taxable buyer established in RO or registered under `Art. 316` buying from a registered farmer. -/
  buyerSeparateRecordsRequiredArt315_1_6 : Option Bool
  /-- `Art. 315^1(17)-(18)` & `HG pct. 87^1(15)`: deduction `(17)` or refund `(18)` when farmer was registered on supply day. -/
  buyerRecovery : Option RoFiscal.Articles.VatSpecial.FarmerBuyerRecovery
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def emptyTransactionResult (st : Art315s1TransactionStatus) (mf : List FactKey := []) : Art315s1TransactionResult :=
  ⟨st, none, none, none, none, none, none, none, none, mf⟩

private def buyerQualifiesForCompensation315_1_3 (sk : RoFiscal.Articles.VatSpecial.FarmerSupplyKind) (bk : RoFiscal.Articles.VatSpecial.FarmerBuyerKind) : Bool :=
  match bk, sk with
  | .otherTaxablePersonNotRoFlatRateFarmer, _ => true
  | .nonTaxableLegalPersonOwingArrivalIcaVatArt294_2, .agriculturalProducts => true
  | _, _ => false

private def evalBuyerSeparateRecordsArt315_1_6
    (enrolled : Option Bool) (op : Art315s1OperationKind) (bk : Option RoFiscal.Articles.VatSpecial.FarmerBuyerKind)
    (buyerEstRO buyerReg316 : Option Bool) : Option Bool :=
  match op with
  | .deemedIntraEuTransferArt315_1_8d => some false
  | _ =>
      -- Evaluate independent buyer-side exclusion (`Art. 315^1(6)`) BEFORE requiring supply-day listing:
      -- non-taxable buyers and foreign non-Art. 316 buyers never owe Romanian separate records even when listing is omitted!
      let buyerExcluded : Bool :=
        match bk with
        | some .otherNonTaxablePerson | some .nonTaxableLegalPersonOwingArrivalIcaVatArt294_2 => true
        | some .otherTaxablePersonNotRoFlatRateFarmer =>
            buyerEstRO == some false && buyerReg316 == some false
        | _ => false
      if buyerExcluded || enrolled == some false then
        some false
      else match enrolled with
      | none => none
      | some false => some false
      | some true =>
          match bk with
          | none => none
          | some .otherNonTaxablePerson | some .nonTaxableLegalPersonOwingArrivalIcaVatArt294_2 =>
              some false
          | some .roFlatRateFarmer =>
              -- Another RO flat-rate farmer is a taxable person established in Romania (`Art. 315^1(6)`).
              some true
          | some .otherTaxablePersonNotRoFlatRateFarmer =>
              if buyerEstRO == some true || buyerReg316 == some true then some true
              else none

def evalArt315s1CompensationInvoiceAndBuyer (f : Art315s1TransactionFacts) :
    Verdict Art315s1TransactionResult :=
  if !f.supplyDate.isValid then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else if f.supplyDate.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else if f.priceIncludesNonDeductibleInputVat then
    .value (emptyTransactionResult .invalidBaseIncludesNonDeductibleInputVat)
  else
    -- Reject impossible combinations of operation kind, supply kind, and buyer kind.
    let kindMismatch : Bool :=
      match f.operationKind, f.supplyKind with
      | .intraEuB2bServiceArt315_1_8e, .agriculturalProducts => true
      | .intraEuGoodsSupplyValidBuyerVatArt315_1_8c, .agriculturalServices => true
      | .deemedIntraEuTransferArt315_1_8d, .agriculturalServices => true
      | .distanceSaleRoPlaceArt315_1_8b, .agriculturalServices => true
      | _, _ => false
    let roFarmerNotEstConflict : Bool :=
      f.buyerKind == some .roFlatRateFarmer && f.buyerEstablishedInRomania == some false
    let euB2bNonTaxableConflict : Bool :=
      match f.operationKind, f.buyerKind with
      | .intraEuB2bServiceArt315_1_8e, some .otherNonTaxablePerson => true
      | .intraEuB2bServiceArt315_1_8e, some .roFlatRateFarmer => true
      | .intraEuGoodsSupplyValidBuyerVatArt315_1_8c, some .otherNonTaxablePerson => true
      | .intraEuGoodsSupplyValidBuyerVatArt315_1_8c, some .roFlatRateFarmer => true
      | .distanceSaleRoPlaceArt315_1_8b, some .nonTaxableLegalPersonOwingArrivalIcaVatArt294_2 => true
      | .qualifyingAgriculturalSupplyArt315_1_3, some .nonTaxableLegalPersonOwingArrivalIcaVatArt294_2 => true
      | .otherNonQualifyingDomesticSupply, some bk => buyerQualifiesForCompensation315_1_3 f.supplyKind bk
      | _, _ => false
    if kindMismatch || roFarmerNotEstConflict || euB2bNonTaxableConflict then
      .value (emptyTransactionResult .conflictingTransactionFacts)
    else match f.farmerAppliesSpecialScheme with
    | some false =>
        .value ⟨.notUnderFarmerScheme, some false, some false, none, none, none, none, some false, some .none, []⟩
    | none =>
        .value (emptyTransactionResult .missingTransactionEvidence [.inputFact "f_farmer_applies_special_scheme" []])
    | some true =>
        let pct := RoFiscal.Articles.VatSpecial.farmerFlatRatePct f.supplyDate.year
        let buyerRecords := evalBuyerSeparateRecordsArt315_1_6
          f.farmerEnrolledInRegisterOnSupplyDate f.operationKind f.buyerKind
          f.buyerEstablishedInRomania f.buyerRegisteredArt316
        -- Determine whether the operation falls under Art. 315^1(3) compensation and Art. 315^1(8) mandatory invoicing.
        let qualComp : Option Bool :=
          match f.operationKind with
          | .deemedIntraEuTransferArt315_1_8d => some false
          | .otherNonQualifyingDomesticSupply => some false
          | .distanceSaleRoPlaceArt315_1_8b =>
              match f.buyerKind with
              | none => none
              | some bk => some (buyerQualifiesForCompensation315_1_3 f.supplyKind bk)
          | .qualifyingAgriculturalSupplyArt315_1_3
          | .intraEuGoodsSupplyValidBuyerVatArt315_1_8c
          | .intraEuB2bServiceArt315_1_8e =>
              match f.buyerKind with
              | none => none
              | some bk => some (buyerQualifiesForCompensation315_1_3 f.supplyKind bk)
        let invMandatory : Option Bool :=
          match f.operationKind with
          | .distanceSaleRoPlaceArt315_1_8b
          | .intraEuGoodsSupplyValidBuyerVatArt315_1_8c
          | .deemedIntraEuTransferArt315_1_8d
          | .intraEuB2bServiceArt315_1_8e => some true
          | .otherNonQualifyingDomesticSupply => some false
          | .qualifyingAgriculturalSupplyArt315_1_3 => qualComp
        let invCompliant : Option Bool :=
          match invMandatory with
          | some false => none
          | some true => f.invoiceHasArt319_20AndFarmerMentions
          | none => none
        match qualComp with
        | none =>
            .value ⟨.missingTransactionEvidence, none, none, pct, none, invMandatory, invCompliant, buyerRecords, none,
              [.inputFact "f_buyer_kind" []]⟩
        | some false =>
            if buyerRecords.isNone then
              let mf :=
                if f.operationKind != .deemedIntraEuTransferArt315_1_8d && f.buyerKind.isNone then
                  [.inputFact "f_buyer_kind" []]
                else if f.farmerEnrolledInRegisterOnSupplyDate.isNone then
                  [.inputFact "f_farmer_enrolled_in_register_on_supply_date" []]
                else if f.buyerKind == some .otherTaxablePersonNotRoFlatRateFarmer then
                  optMissing f.buyerEstablishedInRomania (.inputFact "f_buyer_established_in_romania" []) ++
                  optMissing f.buyerRegisteredArt316 (.inputFact "f_buyer_registered_art316" [])
                else []
              .value ⟨.missingTransactionEvidence, some false, some false, pct, none, invMandatory, invCompliant, none, some .none, mf⟩
            else
              let st :=
                if invMandatory == some true then .invoiceMandatoryNoFlatRateCompensation
                else .noCompensationNoMandatoryInvoice
              .value ⟨st, some false, some false, pct, none, invMandatory, invCompliant, buyerRecords, some .none, []⟩
        | some true =>
            -- Evaluate HG pct. 87^1(5) invoice-day listing independently of supply-day listing:
            -- unlisted on invoice day bars compensation inclusion (invalidating an invoice claiming it);
            -- unknown invoice-day listing withholds invoiceCompliant rather than certifying it prematurely!
            let hg87_1_5InvCompliant : Option Bool :=
              match f.farmerEnrolledInRegisterOnInvoiceDate, f.invoiceHasArt319_20AndFarmerMentions with
              | some false, some true => some false
              | some false, some false => some false
              | some false, none => none
              | some true, m => m
              | none, some false => some false
              | none, _ => none
            let invEnrolled : Option Bool := f.farmerEnrolledInRegisterOnInvoiceDate
            match f.farmerEnrolledInRegisterOnSupplyDate, invEnrolled with
            | _, some false =>
                -- HG pct. 87^1(5): unlisted on invoice date bars flat-rate compensation inclusion regardless of supply-day listing!
                let effBuyerRec : Option Bool :=
                  if f.farmerEnrolledInRegisterOnSupplyDate == some false then some false
                  else buyerRecords
                let blockedMf : List FactKey :=
                  if f.operationKind != .deemedIntraEuTransferArt315_1_8d &&
                     (f.buyerKind == some .otherTaxablePersonNotRoFlatRateFarmer ||
                      f.buyerKind == some .roFlatRateFarmer) then
                    match f.farmerEnrolledInRegisterOnSupplyDate with
                    | none =>
                        if f.buyerKind == some .roFlatRateFarmer ||
                           !(f.buyerEstablishedInRomania == some false && f.buyerRegisteredArt316 == some false) then
                          [.inputFact "f_farmer_enrolled_in_register_on_supply_date" []]
                        else []
                    | some true =>
                        if f.buyerKind == some .otherTaxablePersonNotRoFlatRateFarmer &&
                           f.buyerEstablishedInRomania != some true && f.buyerRegisteredArt316 != some true then
                          optMissing f.buyerEstablishedInRomania (.inputFact "f_buyer_established_in_romania" []) ++
                          optMissing f.buyerRegisteredArt316 (.inputFact "f_buyer_registered_art316" [])
                        else []
                    | some false => []
                  else []
                .value ⟨.compensationBlockedFarmerNotRegisteredInRegister, some true, some false, pct, none,
                        invMandatory, hg87_1_5InvCompliant, effBuyerRec, some .none, blockedMf⟩
            | some false, some true =>
                -- Supply preceded listing (e.g. Jan 31 supply, Feb 1 listing, Feb 2 invoicing):
                -- HG pct. 87^1(5) permits including compensation on the post-listing invoice,
                -- while HG pct. 87^1(15) strictly bars buyer recovery because farmer was not listed on supply day!
                let compBani : Option Rat :=
                  match pct, f.priceExcludingNonDeductibleInputVatBani with
                  | some p, some net => some (RatUtil.clampNonneg (net : Rat) * ((p : Rat) / (100 : Rat)))
                  | _, _ => none
                let st :=
                  if compBani.isSome then .compensationInvoicedPostListingBuyerRecoveryBarredHg87_1_15
                  else .compensationApplicableMissingBuyerOrInvoiceEvidence
                let mf :=
                  if compBani.isNone then [.inputFact "f_price_excluding_non_deductible_input_vat_lei" []]
                  else []
                .value ⟨st, some true, some true, pct, compBani, invMandatory, hg87_1_5InvCompliant, some false, some .none, mf⟩
            | some false, none =>
                -- Buyer recovery is already barred by supply-day non-listing (HG pct. 87^1(15)),
                -- while invoice-day listing is still needed to decide HG pct. 87^1(5) invoice inclusion & compliance!
                .value ⟨.missingTransactionEvidence, some true, none, pct, none, invMandatory, hg87_1_5InvCompliant, some false, some .none,
                        [.inputFact "f_farmer_enrolled_in_register_on_invoice_date" []]⟩
            | none, some true =>
                -- Listed on invoice day (HG pct. 87^1(5) settled): preserve compensation amount (invariant across
                -- supply-day listing!) and preserve buyerRecovery = some .none whenever recovery is already barred
                -- independently of supply-day listing (e.g. unpaid, missing invoice mentions, or no deduction right)!
                let compBani : Option Rat :=
                  match pct, f.priceExcludingNonDeductibleInputVatBani with
                  | some p, some net => some (RatUtil.clampNonneg (net : Rat) * ((p : Rat) / (100 : Rat)))
                  | _, _ => none
                let effectiveDeductionRight : Option Bool :=
                  match f.invoiceHasArt319_20AndFarmerMentions, f.buyerHasArt297_301DeductionRight with
                  | some false, _ | _, some false => some false
                  | some true, some true => some true
                  | _, _ => none
                let knownDenialRecovery : Option RoFiscal.Articles.VatSpecial.FarmerBuyerRecovery :=
                  match f.buyerKind with
                  | none => none
                  | some bk =>
                      match RoFiscal.Articles.VatSpecial.evalFarmerBuyerRecovery bk f.buyerRegisteredArt316 f.buyerEstablishedInRomania
                              f.compensationPaidToFarmer effectiveDeductionRight with
                      | .value .none => some .none
                      | _ => none
                let st :=
                  if compBani.isSome && hg87_1_5InvCompliant.isSome &&
                     buyerRecords.isSome && knownDenialRecovery.isSome then
                    .compensationAndBuyerRecoveryDetermined
                  else
                    .missingTransactionEvidence
                let mf :=
                  if st == .missingTransactionEvidence then
                    [.inputFact "f_farmer_enrolled_in_register_on_supply_date" []]
                  else []
                .value ⟨st, some true, some true, pct, compBani, invMandatory,
                        hg87_1_5InvCompliant, buyerRecords, knownDenialRecovery, mf⟩
            | none, none =>
                -- Invoice-day listing unknown -> withhold both compensationAllowed and invoiceCompliant!
                .value ⟨.missingTransactionEvidence, some true, none, pct, none, invMandatory, hg87_1_5InvCompliant, buyerRecords, none,
                        [.inputFact "f_farmer_enrolled_in_register_on_supply_date" []]⟩
            | some true, none =>
                .value ⟨.missingTransactionEvidence, some true, none, pct, none, invMandatory, hg87_1_5InvCompliant, buyerRecords, none,
                        [.inputFact "f_farmer_enrolled_in_register_on_invoice_date" []]⟩
            | some true, some true =>
                let compBani : Option Rat :=
                  match pct, f.priceExcludingNonDeductibleInputVatBani with
                  | some p, some net => some (RatUtil.clampNonneg (net : Rat) * ((p : Rat) / (100 : Rat)))
                  | _, _ => none
                -- Material Art. 299 / Art. 315^1(8) compliant invoice evidence is required before certifying buyer recovery!
                let effectiveDeductionRight : Option Bool :=
                  match f.invoiceHasArt319_20AndFarmerMentions, f.buyerHasArt297_301DeductionRight with
                  | some false, _ | _, some false => some false
                  | some true, some true => some true
                  | _, _ => none
                let recoveryOpt : Option RoFiscal.Articles.VatSpecial.FarmerBuyerRecovery :=
                  match f.buyerKind with
                  | none => none
                  | some bk =>
                      match RoFiscal.Articles.VatSpecial.evalFarmerBuyerRecovery bk f.buyerRegisteredArt316 f.buyerEstablishedInRomania
                              f.compensationPaidToFarmer effectiveDeductionRight with
                      | .value r => some r
                      | _ => none
                let st :=
                  if compBani.isSome && recoveryOpt.isSome && buyerRecords.isSome then
                    .compensationAndBuyerRecoveryDetermined
                  else
                    .compensationApplicableMissingBuyerOrInvoiceEvidence
                let mf :=
                  if st == .compensationApplicableMissingBuyerOrInvoiceEvidence then
                    optMissing f.priceExcludingNonDeductibleInputVatBani
                      (.inputFact "f_price_excluding_non_deductible_input_vat_lei" []) ++
                    (if f.buyerKind == some .otherTaxablePersonNotRoFlatRateFarmer then
                       optMissing f.buyerRegisteredArt316 (.inputFact "f_buyer_registered_art316" []) ++
                       (if f.buyerRegisteredArt316 != some true then
                          optMissing f.buyerEstablishedInRomania (.inputFact "f_buyer_established_in_romania" [])
                        else []) ++
                       (if (f.buyerRegisteredArt316 == some true || f.buyerEstablishedInRomania == some false) &&
                           f.compensationPaidToFarmer != some false &&
                           f.invoiceHasArt319_20AndFarmerMentions != some false &&
                           f.buyerHasArt297_301DeductionRight != some false then
                          optMissing f.compensationPaidToFarmer (.inputFact "f_compensation_paid_to_farmer" []) ++
                          optMissing f.invoiceHasArt319_20AndFarmerMentions (.inputFact "f_invoice_has_art319_20_and_farmer_mentions" []) ++
                          optMissing f.buyerHasArt297_301DeductionRight (.inputFact "f_buyer_has_art297_301_deduction_right" [])
                        else [])
                     else [])
                  else []
                .value ⟨st, some true, some true, pct, compBani, invMandatory, invCompliant, buyerRecords, recoveryOpt, mf⟩

/-!
## 3. Open-Question Dual-Reading `Art. 315^1(9)` ICA Threshold, `Art. 315^1(10)` Option & `Art. 315^1(12)` Cross-Border Duties
(`Art. 315^1(9)-(12)`, `HG 1/2016 Titlul VII pct. 87^1(6)-(11)`, `Arts. 268(3)-(5), 317(1)-(2), 324(1), 325(1)`)

**Open Question (`fiscal_code:315^1(9)`)**:
The literal Romanian text of `Art. 315^1(9)` links the two non-exceedances with disjunctive `"sau"` (meaning the
exception holds if EITHER year `≤ 34,000 lei`), whereas `Directive 2006/112/EC Art. 3(1)(b),(2)` and `HG pct. 87^1(7)-(8)`
require BOTH years `≤ 34,000 lei`. On asymmetric totals (only one year `> 34,000 lei`, no voluntary option/lock-in),
this evaluator preserves the open statutory conflict, withholds unconditional taxability/D301/D390 from the ICA itself,
and returns BOTH readings explicitly while keeping independently established `Art. 317(1)(b)-(d)` duties separate.
-/

inductive Art315s1Art317Basis where
  | noneNotRegistered
  | thresholdBreachArt317_1a
  | voluntaryOptionArt315_1_10
  | servicesOrFarmerIntraEuSupplyArt317_1bcd
deriving DecidableEq, Repr

structure Art315s1CrossBorderFacts where
  evalYear : Int
  farmerAppliesSpecialScheme : Option Bool := none
  /-- Whether the farmer actually performs an intra-Community acquisition of goods in `evalYear`. -/
  performsIntraEuGoodsAcquisition : Bool := true
  /-- `Art. 268(3)(b)-(c)`: ICAs of new means of transport or excisable goods are NEVER covered by the `Art. 315^1(9)` exception. -/
  isNewMeansOfTransportOrExcisableGoods : Bool := false
  /-- Prior calendar-year qualifying ICA total in bani determined per `Art. 268(5)` (only qualifying operations enter turnover; excludes new means of transport and excisable goods; `≤ 3,400,000` bani required for exception). -/
  priorYearIcaBani : Option Nat := none
  /-- Current calendar-year qualifying ICA total in bani determined per `Art. 268(5)` (only qualifying operations enter turnover; excludes new means of transport and excisable goods; `≤ 3,400,000` bani required for exception). -/
  currentYearIcaBani : Option Nat := none
  /-- `Art. 315^1(10)` & `Art. 317(2)`: farmer voluntarily opted for the general ICA regime (2 following calendar years lock-in). -/
  optedForGeneralIcaRegimeArt315_1_10 : Option Bool := none
  /-- Existing `Art. 317` registration basis (if already registered under `Art. 317`). -/
  existingArt317Basis : Art315s1Art317Basis := .noneNotRegistered
  /-- Calendar year when the existing `Art. 317` registration took effect (`≥ 2007`, `≤ evalYear`). -/
  art317RegistrationYear : Option Int := none
  /-- Optional calendar year of the most recent `> 34,000 lei` ICA threshold breach (`≥ 2007`, `≤ evalYear`) for `HG pct. 87^1(7)-(8)` retention. -/
  lastThresholdBreachYear : Option Int := none
  /-- `HG pct. 87^1(11)`: farmer continued communicating their `Art. 317` VAT ID on an ICA after lock-in expiry (tacit renewal). -/
  tacitReexerciseByUsingArt317Code : Bool := false
  /-- Effective calendar year in which the farmer tacitly renewed an expired `Art. 317` election by using the code (`≥ 2007`, `≤ evalYear`). -/
  tacitRenewalYear : Option Int := none
  /-- `Art. 315^1(12)` + `Art. 317(1)(d)` + `Art. 325(1)(f)`: farmer performs `Art. 315^1(8)(c)` or `(d)` intra-EU goods supplies. -/
  makesIntraEuGoodsSuppliesArt315_1_8cd : Bool := false
  /-- `Art. 315^1(12)` + `Art. 317(1)(b)` + `Art. 325(1)(c)`: farmer supplies `Art. 278(2)` EU B2B services with recipient liability. -/
  providesIntraEuB2bServicesArt278_2 : Bool := false
  /-- `Art. 315^1(12)` + `Art. 317(1)(c)` + `Art. 324(1)` + `Art. 325(1)(e)`: farmer receives `Art. 278(2)` EU B2B services (`Art. 307(2)`). -/
  receivesIntraEuB2bServicesArt278_2 : Bool := false
deriving DecidableEq, Repr

inductive Art315s1CrossBorderStatus where
  | icaExemptUnderArt315_1_9
  | disputedAsymmetricSingleYearThresholdArt315_1_9
  | icaTaxableBothYearsThresholdExceeded
  | icaTaxableOptedOrLockedInArt315_1_10
  | icaTaxableNewVehicleOrExcisableArt268_3bc
  | noIcaOnlyOtherCrossBorderEvaluated
  | notUnderFarmerScheme
  | conflictingCrossBorderFacts
  | missingCrossBorderEvidence
deriving DecidableEq, Repr

structure Art315s1CrossBorderResult where
  status : Art315s1CrossBorderStatus
  icaExceptionArt315_1_9Applies : Option Bool
  icaTaxableInRomania : Option Bool
  /-- Open Question (`fiscal_code:315^1(9)`): taxability under the literal disjunctive `"sau"` domestic wording. -/
  readingLiteralDisjunctiveArt315_1_9Taxable : Option Bool
  /-- Open Question (`fiscal_code:315^1(9)`): taxability under `Directive 2006/112 Art. 3(2)` and `HG pct. 87^1(7)-(8)`. -/
  readingDirectiveAndHg87_1Taxable : Option Bool
  icaThresholdRoBani : Nat
  /-- `Art. 315^1(12)(a)` & `Art. 317(1)-(2)`: special VAT registration required (or already held). -/
  requiresArt317SpecialVatId : Option Bool
  /-- `Art. 315^1(12)(b)` & `Art. 324(1)`: D301 special VAT return required. -/
  requiresD301SpecialReturnArt324 : Option Bool
  /-- `Art. 315^1(12)(c)` & `Art. 325(1)`: D390 recapitulative statement required. -/
  requiresD390RecapitulativeArt325 : Option Bool
  /-- Earliest calendar year in which `Art. 317` registration may be cancelled (`HG pct. 87^1(7)-(11)`, `Art. 317(5)-(7)`). -/
  earliestArt317CancellationYear : Option Int
  /-- Whether `Art. 317` registration may be cancelled in `evalYear` (if currently registered and retention elapsed). -/
  mayCancelArt317InEvalYear : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def toVatResidualBasis317 : Art315s1Art317Basis → Option RoFiscal.Articles.VatResidual.SpecialRegBasis317
  | .noneNotRegistered => none
  | .thresholdBreachArt317_1a => some .threshold
  | .voluntaryOptionArt315_1_10 => some .electedIca
  | .servicesOrFarmerIntraEuSupplyArt317_1bcd => some .servicesOrFarm

private def earliestCancelYearForBasis (regYear : Int) (b : Art315s1Art317Basis) : Option Int :=
  match toVatResidualBasis317 b with
  | none => none
  | some rb => RoFiscal.Articles.VatResidual.firstExitYear317 regYear rb

private def optMaxInt (a b : Option Int) : Option Int :=
  match a, b with
  | some x, some y => some (max x y)
  | some x, none => some x
  | none, some y => some y
  | none, none => none

private def emptyCrossBorderResult (st : Art315s1CrossBorderStatus) (mf : List FactKey := []) : Art315s1CrossBorderResult :=
  ⟨st, none, none, none, none, RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani, none, none, none, none, none, mf⟩

def evalArt315s1IcaThresholdOptionAndCrossBorder (f : Art315s1CrossBorderFacts) :
    Verdict Art315s1CrossBorderResult :=
  if f.evalYear < (RoFiscal.Articles.VatSpecial.firstCoveredYear : Int) then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else
    let priorBreach : Option Bool := f.priorYearIcaBani.map (fun v => decide (RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani < v))
    let currentBreach : Option Bool := f.currentYearIcaBani.map (fun v => decide (RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani < v))
    let badRegYear : Bool := match f.art317RegistrationYear with
      | some ry => decide (ry < 2007) || decide (f.evalYear < ry)
      | none => false
    let badBreachYear : Bool := match f.lastThresholdBreachYear with
      | some byr =>
          decide (byr < 2007) || decide (f.evalYear < byr) ||
          (byr == f.evalYear - 1 && priorBreach == some false) ||
          (byr == f.evalYear && currentBreach == some false)
      | none => false
    let badRenewalYear : Bool := match f.tacitRenewalYear with
      | some reny =>
          decide (reny < 2007) || decide (f.evalYear < reny) ||
          (match f.art317RegistrationYear with
            | some ry => decide (reny < ry)
            | none => false)
      | none => false
    let hasTacitFlagOrYear : Bool := f.tacitReexerciseByUsingArt317Code || f.tacitRenewalYear.isSome
    let baseRegExit : Option Int := match f.art317RegistrationYear with
      | some ry => earliestCancelYearForBasis ry f.existingArt317Basis
      | none => none
    -- Reconcile prior/current breach flags with explicit lastThresholdBreachYear once consistency is checked below.
    let effPriorBreach : Option Bool :=
      if f.lastThresholdBreachYear == some (f.evalYear - 1) then some true else priorBreach
    let effCurrentBreach : Option Bool :=
      if f.lastThresholdBreachYear == some f.evalYear then some true else currentBreach
    let currentYearBreachConfirmed : Bool := effCurrentBreach == some true
    -- Compute mandatory retention floor across ALL branches (registration breach + prior/current/historical breach)!
    let mandatoryFloor : Option Int :=
      let fromReg : Option Int :=
        if f.existingArt317Basis == .thresholdBreachArt317_1a then baseRegExit else none
      let fromLastBreach : Option Int := f.lastThresholdBreachYear.map (· + 2)
      let fromPrior : Option Int := if effPriorBreach == some true then some (f.evalYear + 1) else none
      let fromCurr : Option Int := if effCurrentBreach == some true then some (f.evalYear + 2) else none
      optMaxInt (optMaxInt fromReg fromLastBreach) (optMaxInt fromPrior fromCurr)
    -- Under HG pct. 87^1(8)-(9), test mandatory retention and initial voluntary lock-in AS OF the supplied renewal year
    -- ONLY (never substitute evalYear when tacitRenewalYear is omitted!).
    let renewalDuringMandatoryOrLockIn : Bool :=
      match f.tacitRenewalYear with
      | none => false
      | some checkYear =>
          let mandAtCheck : Option Int :=
            let fromRegAt : Option Int :=
              if f.existingArt317Basis == .thresholdBreachArt317_1a then
                f.art317RegistrationYear.bind (fun ry => if ry ≤ checkYear then some (ry + 2) else none)
              else none
            let fromLastAt : Option Int :=
              f.lastThresholdBreachYear.bind (fun byr => if byr ≤ checkYear then some (byr + 2) else none)
            let fromPriorAt : Option Int :=
              if effPriorBreach == some true && f.evalYear - 1 ≤ checkYear then some (f.evalYear + 1) else none
            let fromCurrAt : Option Int :=
              if effCurrentBreach == some true && f.evalYear ≤ checkYear then some (f.evalYear + 2) else none
            optMaxInt (optMaxInt fromRegAt fromLastAt) (optMaxInt fromPriorAt fromCurrAt)
          let inMand : Bool := match mandAtCheck with
            | some mf => decide (checkYear < mf)
            | none => false
          let inInitVol : Bool :=
            f.existingArt317Basis == .voluntaryOptionArt315_1_10 &&
            (match baseRegExit with | some ve => decide (checkYear < ve) | none => false)
          inMand || inInitVol
    let basisYearConflict : Bool :=
      (f.existingArt317Basis == .noneNotRegistered && (f.art317RegistrationYear.isSome || hasTacitFlagOrYear)) ||
      badRegYear || badBreachYear || badRenewalYear || renewalDuringMandatoryOrLockIn
    if basisYearConflict then
      .value (emptyCrossBorderResult .conflictingCrossBorderFacts)
    else match f.farmerAppliesSpecialScheme with
    | some false =>
        .value ⟨.notUnderFarmerScheme, none, none, none, none, RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani, none, none, none, none, none, []⟩
    | none =>
        .value (emptyCrossBorderResult .missingCrossBorderEvidence [.inputFact "f_farmer_applies_special_scheme" []])
    | some true =>
        let otherArt317Trigger : Bool :=
          f.makesIntraEuGoodsSuppliesArt315_1_8cd ||
          f.providesIntraEuB2bServicesArt278_2 ||
          f.receivesIntraEuB2bServicesArt278_2
        let alreadyHasArt317 : Bool := f.existingArt317Basis != .noneNotRegistered
        let vehicleOrExciseIca : Bool := f.performsIntraEuGoodsAcquisition && f.isNewMeansOfTransportOrExcisableGoods
        let missingTacitHistory : Bool :=
          (f.tacitReexerciseByUsingArt317Code && f.tacitRenewalYear.isNone) ||
          (hasTacitFlagOrYear && f.art317RegistrationYear.isNone)
        let volRenewalExit : Option Int := f.tacitRenewalYear.map (· + 3)
        -- Existing voluntary option is anchored to art317RegistrationYear / tacitRenewalYear (do NOT add evalYear + 3 on every query!).
        let volNewOptExit : Option Int :=
          if f.existingArt317Basis != .voluntaryOptionArt315_1_10 &&
             f.tacitRenewalYear.isNone &&
             f.optedForGeneralIcaRegimeArt315_1_10 == some true then
            some (f.evalYear + 3)
          else none
        let volBaseExit : Option Int :=
          if f.existingArt317Basis == .voluntaryOptionArt315_1_10 then baseRegExit else none
        let voluntaryLockInExit : Option Int := optMaxInt (optMaxInt volBaseExit volRenewalExit) volNewOptExit
        let earliestCancel : Option Int :=
          optMaxInt (optMaxInt baseRegExit mandatoryFloor) voluntaryLockInExit
        let inActiveVoluntaryLockIn : Option Bool :=
          if missingTacitHistory then none
          else match f.existingArt317Basis with
            | .voluntaryOptionArt315_1_10 =>
                match voluntaryLockInExit with
                | some ve => some (decide (f.evalYear < ve))
                | none => none -- needs art317RegistrationYear
            | .noneNotRegistered | .thresholdBreachArt317_1a | .servicesOrFarmerIntraEuSupplyArt317_1bcd =>
                match voluntaryLockInExit with
                | some ve => some (decide (f.evalYear < ve))
                | none => some false
        -- Independent Art. 315^1(10) / Art. 317(2) voluntary election applies across BOTH ordinary AND vehicle/excise routes!
        let activeVoluntaryElection : Option Bool :=
          if f.optedForGeneralIcaRegimeArt315_1_10 == some true || inActiveVoluntaryLockIn == some true then
            some true
          else if f.optedForGeneralIcaRegimeArt315_1_10 == some false && inActiveVoluntaryLockIn == some false then
            some false
          else
            none
        -- Independently settled ICA taxability (holds regardless of any missing tacit renewal / initial registration year!):
        let settledTaxableIca : Bool :=
          f.performsIntraEuGoodsAcquisition &&
          (f.isNewMeansOfTransportOrExcisableGoods ||
           activeVoluntaryElection == some true ||
           (effPriorBreach == some true && effCurrentBreach == some true))
        let settledOrdinaryTaxableIca : Bool :=
          f.performsIntraEuGoodsAcquisition &&
          !f.isNewMeansOfTransportOrExcisableGoods &&
          (activeVoluntaryElection == some true ||
           (effPriorBreach == some true && effCurrentBreach == some true))
        -- Annual >34,000 lei Art. 268(5) qualifying-ICA duties AND independent Art. 315^1(10) voluntary elections
        -- on the vehicle/excise route remain Option Bool whenever either qualifying current-year turnover/breach
        -- or an active voluntary election is undetermined (never collapse unknown to false!).
        let vehicleReq317 : Option Bool :=
          if otherArt317Trigger || effCurrentBreach == some true || activeVoluntaryElection == some true then
            some true
          else if effCurrentBreach == some false && activeVoluntaryElection == some false then
            some false
          else none
        let vehicleReqD390 : Option Bool :=
          if alreadyHasArt317 || otherArt317Trigger || effCurrentBreach == some true ||
             activeVoluntaryElection == some true then
            some true
          else if effCurrentBreach == some false && activeVoluntaryElection == some false then
            some false
          else none
        -- Independently established cross-border duties computed ONCE and preserved on ALL routes and missing-history branches!
        let estabReq317 : Option Bool :=
          if otherArt317Trigger || currentYearBreachConfirmed || settledOrdinaryTaxableIca ||
             activeVoluntaryElection == some true then
            some true
          else if vehicleOrExciseIca then
            vehicleReq317
          else if !f.performsIntraEuGoodsAcquisition && effCurrentBreach == some false &&
                  activeVoluntaryElection == some false then
            some false
          else none
        let estabReqD301 : Option Bool :=
          if f.receivesIntraEuB2bServicesArt278_2 || settledTaxableIca then some true
          else if !f.performsIntraEuGoodsAcquisition then some false
          else none
        let estabReqD390 : Option Bool :=
          if otherArt317Trigger || settledOrdinaryTaxableIca ||
             (f.performsIntraEuGoodsAcquisition && activeVoluntaryElection == some true) then
            some true
          else if vehicleOrExciseIca then
            vehicleReqD390
          else if !f.performsIntraEuGoodsAcquisition then
            some false
          else none
        -- Require BOTH tacitRenewalYear and existing art317RegistrationYear BEFORE testing renewal/hold,
        -- while carrying ALL independently settled ICA taxability & Art. 317/D301/D390 duties through!
        if missingTacitHistory then
          let icaExc : Option Bool := if settledTaxableIca then some false else none
          let icaTax : Option Bool := if settledTaxableIca then some true else none
          let tacitMf : List FactKey :=
            if f.tacitReexerciseByUsingArt317Code && f.tacitRenewalYear.isNone then
              [.inputFact "f_tacit_renewal_year" []] ++
              (if alreadyHasArt317 then optMissing f.art317RegistrationYear (.inputFact "f_art317_registration_year" []) else [])
            else
              [.inputFact "f_art317_registration_year" []]
          .value ⟨.missingCrossBorderEvidence, icaExc, icaTax, icaTax, icaTax, RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani,
                  estabReq317, estabReqD301, estabReqD390, none, none, tacitMf⟩
        else
          -- Shared Art. 317 cancellation test across ALL branches (excluded vehicle/excise does NOT create ordinary retention!).
          let sharedMayCancel : Option Bool :=
            if !alreadyHasArt317 then none
            else match earliestCancel, f.priorYearIcaBani, f.currentYearIcaBani with
              | some firstExit, some py, some cy =>
                  some (decide (firstExit ≤ f.evalYear) &&
                        decide (py ≤ RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani) &&
                        decide (cy ≤ RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani) &&
                        !otherArt317Trigger)
              | _, _, _ => none
          let ordinaryIcaMissing : List FactKey :=
            (if effPriorBreach.isNone then [.inputFact "f_prior_year_ica_lei" []] else []) ++
            (if effCurrentBreach.isNone then [.inputFact "f_current_year_ica_lei" []] else []) ++
            optMissing f.optedForGeneralIcaRegimeArt315_1_10 (.inputFact "f_opted_for_general_ica_regime_art315_1_10" []) ++
            (if f.existingArt317Basis == .voluntaryOptionArt315_1_10 then
               optMissing f.art317RegistrationYear (.inputFact "f_art317_registration_year" [])
             else [])
          if !f.performsIntraEuGoodsAcquisition then
            let req317 :=
              otherArt317Trigger || currentYearBreachConfirmed || activeVoluntaryElection == some true
            let reqD301 := f.receivesIntraEuB2bServicesArt278_2
            let reqD390 := otherArt317Trigger
            .value ⟨.noIcaOnlyOtherCrossBorderEvaluated, none, none, none, none, RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani,
                    some req317, some reqD301, some reqD390, earliestCancel, sharedMayCancel, []⟩
          else if f.isNewMeansOfTransportOrExcisableGoods then
            -- Art. 268(3)(b)-(c) & Art. 324(1)(b)-(c): vehicle/excise itself is excluded from Art. 268(5),
            -- while any independent annual >34,000 lei qualifying-ICA excess OR active Art. 315^1(10) election
            -- preserves HG 87^1(7),(10) Art. 317/D390 duties, and unresolved turnover/election stays undetermined (none)!
            let vehicleMf : List FactKey :=
              if vehicleReq317.isSome && vehicleReqD390.isSome then []
              else
                (if effCurrentBreach.isNone then [.inputFact "f_current_year_ica_lei" []] else []) ++
                (if activeVoluntaryElection.isNone then
                   optMissing f.optedForGeneralIcaRegimeArt315_1_10 (.inputFact "f_opted_for_general_ica_regime_art315_1_10" []) ++
                   (if f.existingArt317Basis == .voluntaryOptionArt315_1_10 then
                      optMissing f.art317RegistrationYear (.inputFact "f_art317_registration_year" [])
                    else [])
                 else [])
            .value ⟨.icaTaxableNewVehicleOrExcisableArt268_3bc, some false, some true, some true, some true,
                    RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani, vehicleReq317, some true, vehicleReqD390, earliestCancel, sharedMayCancel, vehicleMf⟩
          else if activeVoluntaryElection == some true then
            .value ⟨.icaTaxableOptedOrLockedInArt315_1_10, some false, some true, some true, some true,
                    RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani, some true, some true, some true, earliestCancel, sharedMayCancel, []⟩
          else
            match effPriorBreach, effCurrentBreach with
            | some true, some true =>
                -- Both years exceed 34,000 lei -> taxable under BOTH readings!
                .value ⟨.icaTaxableBothYearsThresholdExceeded, some false, some true, some true, some true,
                        RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani, some true, some true, some true, earliestCancel, sharedMayCancel, []⟩
            | some true, some false | some false, some true =>
                -- Asymmetric single-year threshold breach: if option/voluntary lock-in is unknown, ask first;
                -- once non-option is confirmed, surface BOTH competing readings explicitly while preserving HG 87^1(7) current-year Art. 317 duty!
                match f.optedForGeneralIcaRegimeArt315_1_10, inActiveVoluntaryLockIn with
                | some false, some false =>
                    .value ⟨.disputedAsymmetricSingleYearThresholdArt315_1_9, none, none,
                            some false, some true, RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani,
                            estabReq317, estabReqD301, estabReqD390, earliestCancel, sharedMayCancel, []⟩
                | _, _ =>
                    .value ⟨.missingCrossBorderEvidence, none, none, none, none, RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani,
                            estabReq317, estabReqD301, estabReqD390, earliestCancel, none, ordinaryIcaMissing⟩
            | some false, some false =>
                match f.optedForGeneralIcaRegimeArt315_1_10, inActiveVoluntaryLockIn with
                | some false, some false =>
                    let req317 := otherArt317Trigger
                    let reqD301 := f.receivesIntraEuB2bServicesArt278_2
                    let reqD390 := otherArt317Trigger
                    .value ⟨.icaExemptUnderArt315_1_9, some true, some false, some false, some false,
                            RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani, some req317, some reqD301, some reqD390, earliestCancel, sharedMayCancel, []⟩
                | _, _ =>
                    .value ⟨.missingCrossBorderEvidence, none, none, none, none, RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani,
                            estabReq317, estabReqD301, estabReqD390, earliestCancel, none, ordinaryIcaMissing⟩
            | _, _ =>
                -- At least one year is unknown: preserve independently established duties (Art. 317/D301/D390) while asking for unknown total!
                .value ⟨.missingCrossBorderEvidence, none, none, none, none, RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani,
                        estabReq317, estabReqD301, estabReqD390, earliestCancel, none, ordinaryIcaMissing⟩

/-!
## 4. Exit, Cessation on Dual-Activity `Art. 316` Registration, 2-Year Re-Entry Ban & Deregistration
(`Art. 315^1(14)-(16)`, `HG 1/2016 Titlul VII pct. 87^1(12)-(14)`, `Art. 310(6)`, `CPF Arts. 75, 155(2)`)
-/

inductive Art315s1TransitionKind where
  /-- `Art. 315^1(14)` & `HG pct. 87^1(12)-(13)`: dual-activity farmer registers under `Art. 316` (option or `Art. 310` breach). -/
  | art316RegistrationFromDualActivityArt315_1_14
  /-- `Art. 315^1(15)` & `HG pct. 87^1(14)`: farmer opts voluntarily into the normal VAT regime (day 1-10 window + 2-year lock-in). -/
  | voluntaryExitToNormalRegimeArt315_1_15
  /-- `Art. 315^1(16)`: `Art. 316` taxpayer switches/re-enters the farmer scheme (day 1-10 window + final D300 + adjustments). -/
  | reentryOrSwitchToFarmerSchemeArt315_1_16
deriving DecidableEq, Repr

structure Art315s1TransitionFacts where
  transitionKind : Art315s1TransitionKind
  /-- For `(14)`: date `Art. 316` registration takes effect (or deemed effective date under `Art. 310(6)`). -/
  art316EffectiveOrDeemedDate : Option Core.Date := none
  /-- For `(14)`: whether the farmer failed to apply or applied late under `Art. 310(6)` (retroactive VAT incl. agricultural ops). -/
  lateOrUnfiledArt310_6Registration : Option Bool := none
  /-- For `(15)`: date the opt-out notification and `Art. 316` application are filed (`HG pct. 87^1(14)`: day 1-10). -/
  voluntaryExitNotificationDate : Option Core.Date := none
  /-- For `(15)` or `(16)`: prior `Art. 316` registration date following an `Art. 315^1(15)` opt-out (2-year ban anchor). -/
  priorOptNormalArt316RegistrationDate : Option Core.Date := none
  /-- For `(15)`: optional date on which re-entry eligibility after the 2-year ban is tested. -/
  rejoinCheckDate : Option Core.Date := none
  /-- For `(16)`: whether the taxpayer previously opted out of the farmer scheme under `Art. 315^1(15)`. -/
  previouslyOptedOutUnderArt315_1_15 : Option Bool := none
  /-- For `(16)`: date of the `Art. 316` deregistration request (must fall on day 1-10 of month following fiscal period). -/
  deregistrationRequestDate : Option Core.Date := none
  /-- For `(16)`: whether `deregistrationRequestDate`'s month immediately follows the taxpayer's `Art. 322` fiscal period. -/
  isMonthFollowingTaxpayerFiscalPeriod : Option Bool := none
  /-- For `(16)`: date ANAF communicates the `Art. 316` cancellation decision (anchor for cessation & final D300). -/
  cancellationDecisionCommunicationDate : Option Core.Date := none
deriving DecidableEq, Repr

inductive Art315s1TransitionStatus where
  | dualActivityCessationOnTimeArt315_1_14
  | dualActivityCessationLateRetroactiveArt310_6
  | voluntaryExitValidArt315_1_15
  | voluntaryExitWindowInvalidOutsideDays1To10
  | reentryLockInCheckOnlyEvaluated
  | reentryBlockedByTwoYearLockInArt315_1_15
  | reentryOrSwitchWindowInvalidArt315_1_16
  | reentryOrSwitchValidAwaitingCommunication
  | reentryOrSwitchApprovedWithFinalD300Schedule
  | conflictingTransitionFacts
  | missingTransitionEvidence
deriving DecidableEq, Repr

structure Art315s1TransitionResult where
  status : Art315s1TransitionStatus
  filingWindowValid : Option Bool
  farmerSchemeEndsOnDate : Option Day
  anafRegisterRemovalOrResolutionDeadline : Option Day
  /-- `CPF Art. 75` & `CPC Art. 181(1)(2),(2)`: effective working-day ANAF removal/resolution deadline. -/
  effectiveAnafResolutionDeadline : Option Day
  art316EffectiveOrCancellationDate : Option Day
  /-- `Art. 315^1(14)` + `HG pct. 87^1(12)`: late/unfiled `Art. 310(6)` triggers retroactive VAT including agricultural ops. -/
  retroactiveArt310_6VatIncludesAgriculturalOps : Option Bool
  /-- `Art. 315^1(14)` + `HG pct. 87^1(13)`: `HG pct. 83(11)` input-VAT adjustments apply exclusively to non-agricultural assets. -/
  adjustmentsRestrictedToNonAgriculturalAssetsHg87_1_13 : Option Bool
  /-- `Art. 315^1(15)`: whether the 2-year re-entry ban from `Art. 316` registration has elapsed on the tested date. -/
  mayRejoinFarmerSchemeAfterTwoYears : Option Bool
  /-- `Art. 315^1(16)`: `Art. 316` rights and obligations continue until communication of cancellation decision. -/
  art316ObligationsContinueUntilCommunication : Option Bool
  /-- `Art. 315^1(16)`: nominal `25`th of the month following communication (`VatResidual.evalArt316FinalReturnDue`). -/
  nominalFinalD300DueDate : Option Day
  /-- `Art. 315^1(16)` + `CPF Art. 75` / `Art. 155(2)`: effective working-day deadline for the final D300 return. -/
  effectiveFinalD300DueDate : Option Day
  /-- `Art. 315^1(16)`: final D300 must include all input-VAT adjustments for goods/services allocated to farmer scheme. -/
  finalD300MustIncludeAllAdjustments : Option Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def emptyTransitionResult (st : Art315s1TransitionStatus) (mf : List FactKey := []) : Art315s1TransitionResult :=
  ⟨st, none, none, none, none, none, none, none, none, none, none, none, none, mf⟩

private def optDateValid : Option Core.Date → Bool
  | none => true
  | some d => d.isValid

private def optDateBeforeCoverage : Option Core.Date → Bool
  | none => false
  | some d => d.isValid && decide (d.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay)

def evalArt315s1ExitReentryAndDeregistration (f : Art315s1TransitionFacts) :
    Verdict Art315s1TransitionResult :=
  if optDateBeforeCoverage f.art316EffectiveOrDeemedDate ||
     optDateBeforeCoverage f.voluntaryExitNotificationDate ||
     optDateBeforeCoverage f.rejoinCheckDate ||
     optDateBeforeCoverage f.deregistrationRequestDate ||
     optDateBeforeCoverage f.cancellationDecisionCommunicationDate then
    .blocked (.beforeCoverage RoFiscal.Articles.VatSpecial.vatRateMinValidDay)
  else if !(optDateValid f.art316EffectiveOrDeemedDate &&
       optDateValid f.voluntaryExitNotificationDate &&
       optDateValid f.priorOptNormalArt316RegistrationDate &&
       optDateValid f.rejoinCheckDate &&
       optDateValid f.deregistrationRequestDate &&
       optDateValid f.cancellationDecisionCommunicationDate) then
    .blocked (.outOfScope RoFiscal.Articles.VatSpecial.BlockId.invalidDate)
  else
    match f.transitionKind with
    | .art316RegistrationFromDualActivityArt315_1_14 =>
        match f.art316EffectiveOrDeemedDate, f.lateOrUnfiledArt310_6Registration with
        | some effD, some isLate =>
            -- CPF Art. 75 & CPC Art. 181(1)(2),(2): 3 clear days exclude both endpoints (+4) and extend non-working final day.
            let nomRemoval := effD.serial + 4
            Core.Verdict.bind (evalNextWorkingDayVerdict nomRemoval) fun effRemoval =>
              let st :=
                if isLate then .dualActivityCessationLateRetroactiveArt310_6
                else .dualActivityCessationOnTimeArt315_1_14
              .value ⟨st, none, some effD.serial, some nomRemoval, some effRemoval, some effD.serial,
                      some isLate, some true, none, none, none, none, none, []⟩
        | _, _ =>
            let mf :=
              optMissing f.art316EffectiveOrDeemedDate (.inputFact "f_art316_effective_or_deemed_date" []) ++
              optMissing f.lateOrUnfiledArt310_6Registration (.inputFact "f_late_or_unfiled_art310_6_registration" [])
            .value (emptyTransitionResult .missingTransitionEvidence mf)

    | .voluntaryExitToNormalRegimeArt315_1_15 =>
        match f.voluntaryExitNotificationDate with
        | some nd =>
            Core.Verdict.bind (isWithinDay1To10Cpf75Window nd) fun inWindow =>
              if !inWindow then
                .value ⟨.voluntaryExitWindowInvalidOutsideDays1To10, some false, none, none, none, none,
                        none, none, none, none, none, none, none, []⟩
              else
                -- HG pct. 87^1(14): ANAF removes from Register BY the 1st of the following month.
                -- OG 22/2025 pct. 19 (Art. 316(1^1)(c), from 2025-09-01): voluntary Art. 316(1)(c) registration takes
                -- effect on the request date `nd`; pre-2025-09-01 (HG pct. 88(1)(c)) effective date = communication date.
                let removalDeadlineDay := firstOfNextMonthDay nd
                let postOg22 : Bool := decide (art310Ceiling395kEffectiveDay ≤ nd.serial)
                match f.priorOptNormalArt316RegistrationDate with
                | some suppliedReg =>
                    -- Post-OG 22/2025 (from 2025-09-01, Art. 316(1^1)(c)): voluntary registration effective date IS strictly
                    -- the request date `nd`; reject a later administrative/removal date rather than overriding `nd`!
                    if (postOg22 && suppliedReg.serial != nd.serial) ||
                       suppliedReg.serial < nd.serial || removalDeadlineDay < suppliedReg.serial then
                      .value (emptyTransitionResult .conflictingTransitionFacts)
                    else
                      match f.rejoinCheckDate with
                      | none =>
                          .value ⟨.voluntaryExitValidArt315_1_15, some true, some suppliedReg.serial,
                                  some removalDeadlineDay, none, some suppliedReg.serial,
                                  none, none, none, none, none, none, none, []⟩
                      | some rc =>
                          if rc.serial < suppliedReg.serial then
                            .value (emptyTransitionResult .conflictingTransitionFacts)
                          else
                            Core.Verdict.bind (RoFiscal.Articles.VatSpecial.evalFarmerMayRejoin suppliedReg rc) fun mayRejoin =>
                              .value ⟨.voluntaryExitValidArt315_1_15, some true, some suppliedReg.serial,
                                      some removalDeadlineDay, none, some suppliedReg.serial,
                                      none, none, some mayRejoin, none, none, none, none, []⟩
                | none =>
                    if postOg22 then
                      -- From 2025-09-01 (Art. 316(1^1)(c) via OG 22/2025): effective Art. 316 registration date = request date `nd`!
                      match f.rejoinCheckDate with
                      | none =>
                          .value ⟨.voluntaryExitValidArt315_1_15, some true, some nd.serial,
                                  some removalDeadlineDay, none, some nd.serial,
                                  none, none, none, none, none, none, none, []⟩
                      | some rc =>
                          if rc.serial < nd.serial then
                            .value (emptyTransitionResult .conflictingTransitionFacts)
                          else
                            Core.Verdict.bind (RoFiscal.Articles.VatSpecial.evalFarmerMayRejoin nd rc) fun mayRejoin =>
                              .value ⟨.voluntaryExitValidArt315_1_15, some true, some nd.serial,
                                      some removalDeadlineDay, none, some nd.serial,
                                      none, none, some mayRejoin, none, none, none, none, []⟩
                    else
                      -- Pre-2025-09-01 (older HG pct. 88(1)(c)): effective date is communication date (defer when unproven!).
                      match f.rejoinCheckDate with
                      | none =>
                          .value ⟨.voluntaryExitValidArt315_1_15, some true, none,
                                  some removalDeadlineDay, none, none,
                                  none, none, none, none, none, none, none, []⟩
                      | some _ =>
                          .value (emptyTransitionResult .missingTransitionEvidence
                            [.inputFact "f_prior_opt_normal_art316_registration_date" []])
        | none =>
            -- Standalone 2-year lock-in check when prior Art. 316 registration date and rejoin check date are supplied.
            match f.priorOptNormalArt316RegistrationDate, f.rejoinCheckDate with
            | some regD, some rc =>
                if rc.serial < regD.serial then
                  .value (emptyTransitionResult .conflictingTransitionFacts)
                else
                  Core.Verdict.bind (RoFiscal.Articles.VatSpecial.evalFarmerMayRejoin regD rc) fun mayRejoin =>
                    .value ⟨.reentryLockInCheckOnlyEvaluated, none, none, none, none, some regD.serial,
                            none, none, some mayRejoin, none, none, none, none, []⟩
            | some _, none =>
                .value (emptyTransitionResult .missingTransitionEvidence [.inputFact "f_rejoin_check_date" []])
            | none, _ =>
                let mf :=
                  [.inputFact "f_voluntary_exit_notification_date" [],
                   .inputFact "f_prior_opt_normal_art316_registration_date" []] ++
                  optMissing f.rejoinCheckDate (.inputFact "f_rejoin_check_date" [])
                .value (emptyTransitionResult .missingTransitionEvidence mf)

    | .reentryOrSwitchToFarmerSchemeArt315_1_16 =>
        let reentryMissing : List FactKey :=
          optMissing f.previouslyOptedOutUnderArt315_1_15 (.inputFact "f_previously_opted_out_under_art315_1_15" []) ++
          (if f.previouslyOptedOutUnderArt315_1_15 == some true then
             optMissing f.priorOptNormalArt316RegistrationDate (.inputFact "f_prior_opt_normal_art316_registration_date" [])
           else []) ++
          optMissing f.deregistrationRequestDate (.inputFact "f_deregistration_request_date" []) ++
          optMissing f.isMonthFollowingTaxpayerFiscalPeriod (.inputFact "f_is_month_following_taxpayer_fiscal_period" [])
        -- Check fact consistency first.
        let conflictOptFlag : Bool :=
          f.previouslyOptedOutUnderArt315_1_15 == some false && f.priorOptNormalArt316RegistrationDate.isSome
        let conflictCommOrder : Bool :=
          match f.deregistrationRequestDate, f.cancellationDecisionCommunicationDate with
          | some req, some comm => decide (comm.serial < req.serial)
          | _, _ => false
        let conflictPriorOrder : Bool :=
          match f.priorOptNormalArt316RegistrationDate, f.deregistrationRequestDate with
          | some prior, some req => decide (req.serial < prior.serial)
          | _, _ => false
        if conflictOptFlag || conflictCommOrder || conflictPriorOrder then
          .value (emptyTransitionResult .conflictingTransitionFacts)
        else
          -- Step 1: Resolve 2-year re-entry lock-in if previously opted out under Art. 315^1(15).
          let checkLockIn : Verdict (Option Bool) :=
            match f.previouslyOptedOutUnderArt315_1_15 with
            | none => .value none
            | some false => .value (some true)
            | some true =>
                match f.priorOptNormalArt316RegistrationDate, f.deregistrationRequestDate with
                | some priorReg, some reqD =>
                    Core.Verdict.map some (RoFiscal.Articles.VatSpecial.evalFarmerMayRejoin priorReg reqD)
                | _, _ => .value none
          Core.Verdict.bind checkLockIn fun lockInResult =>
            match lockInResult with
            | some false =>
                .value ⟨.reentryBlockedByTwoYearLockInArt315_1_15, none, none, none, none, none,
                        none, none, some false, some true, none, none, none, []⟩
            | none =>
                .value (emptyTransitionResult .missingTransitionEvidence reentryMissing)
            | some true =>
                match f.deregistrationRequestDate, f.isMonthFollowingTaxpayerFiscalPeriod with
                | some reqD, some isPostPeriod =>
                    Core.Verdict.bind (isWithinDay1To10Cpf75Window reqD) fun inWindow =>
                      if !inWindow || !isPostPeriod then
                        .value ⟨.reentryOrSwitchWindowInvalidArt315_1_16, some false, none, none, none, none,
                                none, none, some true, some true, none, none, none, []⟩
                      else
                        let nomResDeadline := lastDayOfMonthDay reqD
                        Core.Verdict.bind (evalNextWorkingDayVerdict nomResDeadline) fun effResDeadline =>
                          match f.cancellationDecisionCommunicationDate with
                          | none =>
                              .value ⟨.reentryOrSwitchValidAwaitingCommunication, some true, none,
                                      some nomResDeadline, some effResDeadline, none, none, none,
                                      some true, some true, none, none, some true, []⟩
                          | some commD =>
                              let nominalDue := twentyFifthOfNextMonthDay commD
                              Core.Verdict.bind (effectiveFinalD300DueDateVerdict commD) fun effDue =>
                                .value ⟨.reentryOrSwitchApprovedWithFinalD300Schedule, some true, none,
                                        some nomResDeadline, some effResDeadline, some commD.serial, none, none,
                                        some true, some true, some nominalDue, some effDue, some true, []⟩
                | _, _ =>
                    .value (emptyTransitionResult .missingTransitionEvidence reentryMissing)

/-!
## 5. Universal Kernel-Verified Invariants for Fiscal Code `Art. 315^1`
-/

/-- **Open Question Dual-Reading Theorem (`Art. 315^1(9)`, `Directive 2006/112 Art. 3(2)`, `HG pct. 87^1(7)-(8)`)**:
    For any covered year `≥ 2025` and any asymmetric single-year threshold breach (one year `> 34,000 lei`, the other
    `≤ 34,000 lei`) with no voluntary option, `evalArt315s1IcaThresholdOptionAndCrossBorder` preserves the open
    statutory conflict: it withholds unconditional `icaTaxableInRomania = none` and surfaces BOTH competing readings
    (`readingLiteralDisjunctiveArt315_1_9Taxable = some false` vs `readingDirectiveAndHg87_1Taxable = some true`). -/
theorem art315s1_9_open_question_asymmetric_totals_expose_both_readings
    (y : Int) (hy : 2025 ≤ y) (priorVal currVal : Nat)
    (hAsym : (RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani < priorVal ∧ currVal ≤ RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani) ∨
             (priorVal ≤ RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani ∧ RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani < currVal)) :
    ∃ r, evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := y
        farmerAppliesSpecialScheme := some true
        performsIntraEuGoodsAcquisition := true
        isNewMeansOfTransportOrExcisableGoods := false
        priorYearIcaBani := some priorVal
        currentYearIcaBani := some currVal
        optedForGeneralIcaRegimeArt315_1_10 := some false } = .value r ∧
      r.status = .disputedAsymmetricSingleYearThresholdArt315_1_9 ∧
      r.icaTaxableInRomania = none ∧
      r.readingLiteralDisjunctiveArt315_1_9Taxable = some false ∧
      r.readingDirectiveAndHg87_1Taxable = some true := by
  have hyNotLt : ¬ (y < (RoFiscal.Articles.VatSpecial.firstCoveredYear : Int)) := by simp [RoFiscal.Articles.VatSpecial.firstCoveredYear]; omega
  rcases hAsym with ⟨hP, hC⟩ | ⟨hP, hC⟩
  · have hCNot : ¬ (RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani < currVal) := by omega
    unfold evalArt315s1IcaThresholdOptionAndCrossBorder
    simp [optMaxInt, hyNotLt, hP, hCNot]
  · have hPNot : ¬ (RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani < priorVal) := by omega
    unfold evalArt315s1IcaThresholdOptionAndCrossBorder
    simp [optMaxInt, hyNotLt, hPNot, hC]

/-- **Universal `Art. 315^1(4)(c)` & `(13)` Invariant (Strict `< 395,000 lei` Farmer Ceiling)**:
    Agricultural turnover of ANY magnitude NEVER disqualifies a dual-activity farmer from the `Art. 310` SME ceiling
    or the farmer scheme when non-agricultural turnover is strictly `< 395,000 lei` on/after `2025-09-01`. -/
theorem art315s1_4c_agricultural_turnover_excluded_from_art310
    (agriTurnover otherTurnover : Nat) (hOther : otherTurnover < art310SmallEnterpriseCeilingBani) :
    ∃ r, evalArt315s1EligibilityAndDualActivity
      { evalDate := { year := 2026, month := 5, day := 15 }
        legalForm := .pfa
        establishedInRomania := some true
        performsQualifyingAgriculturalActivity := some true
        alreadyRegisteredArt316OrInTwoYearLockIn := some false
        agriculturalTurnoverBani := agriTurnover
        hasOtherEconomicActivities := some true
        otherActivitiesTurnoverBani := some otherTurnover
        newlyEstablishedOtherActivity := false
        notifiedAnafForFarmerRegister := some true
        enrolledInFarmerRegisterOnEvalDate := some true } = .value r ∧
      r.schemeApplies = some true ∧
      r.otherActivitiesEligibleArt310 = some true ∧
      r.art310RelevantTurnoverBani = some otherTurnover ∧
      r.mustRegisterNormalArt316 = some false := by
  have hVal : validDate 2026 5 15 = true := by decide
  have hNotGt : ¬ (art310SmallEnterpriseCeilingBani < otherTurnover) := by omega
  have hNe : (otherTurnover == art310SmallEnterpriseCeilingBani) = false := by
    have : otherTurnover ≠ art310SmallEnterpriseCeilingBani := by omega
    simp [this]
  unfold evalArt315s1EligibilityAndDualActivity
  simp [Core.Date.isValid, hVal, RoFiscal.Articles.VatSpecial.FarmerLegalForm.isEligibleArt315_1, art310Ceiling395kEffectiveDay,
        Core.Date.serial, ymd, hNotGt, hNe, RoFiscal.Articles.VatSpecial.farmerFlatRatePct, RoFiscal.Articles.VatSpecial.vatRateMinValidDay,
        RoFiscal.Parameters.Vat.standardVatRate]

/-- **Universal `HG pct. 87^1(15)` Supply-Day Buyer-Recovery Gate Invariant**:
    Whenever a farmer is NOT enrolled in the public ANAF Register of Farmers on the supply date,
    buyer recovery under `Art. 315^1(17)-(18)` is ALWAYS `.none`, regardless of invoice-day listing,
    net price, or buyer status. -/
theorem art315s1_17_18_requires_register_enrolment_on_supply_day
    (netBani : Nat) (invListed est reg paid right : Option Bool) :
    ∃ r, evalArt315s1CompensationInvoiceAndBuyer
      { supplyDate := { year := 2026, month := 6, day := 10 }
        farmerAppliesSpecialScheme := some true
        farmerEnrolledInRegisterOnSupplyDate := some false
        farmerEnrolledInRegisterOnInvoiceDate := invListed
        operationKind := .qualifyingAgriculturalSupplyArt315_1_3
        supplyKind := .agriculturalProducts
        buyerKind := some .otherTaxablePersonNotRoFlatRateFarmer
        priceExcludingNonDeductibleInputVatBani := some netBani
        buyerEstablishedInRomania := est
        buyerRegisteredArt316 := reg
        compensationPaidToFarmer := paid
        buyerHasArt297_301DeductionRight := right } = .value r ∧
      r.buyerRecovery = some .none := by
  have hVal : validDate 2026 6 10 = true := by decide
  unfold evalArt315s1CompensationInvoiceAndBuyer buyerQualifiesForCompensation315_1_3
    evalBuyerSeparateRecordsArt315_1_6
  have hCov : ¬ (ymd 2026 6 10 < RoFiscal.Articles.VatSpecial.vatRateMinValidDay) := by decide +kernel
  cases invListed with
  | none => simp [Core.Date.isValid, hVal, hCov, RoFiscal.Articles.VatSpecial.farmerFlatRatePct]
  | some b => cases b <;> simp [Core.Date.isValid, hVal, hCov, RoFiscal.Articles.VatSpecial.farmerFlatRatePct]

/-- **Universal `Art. 315^1(15)` Re-Entry Consistency with `VatSpecial.evalFarmerMayRejoin`**:
    On standalone 2-year re-entry checks on any covered check day `rc ≥ regD`,
    `evalArt315s1ExitReentryAndDeregistration` matches `VatSpecial.evalFarmerMayRejoin` exactly
    (including blocking with `termFrom29February` on the 29-Feb leap-day seam). -/
theorem art315s1_15_rejoin_consistent_with_vatspecial
    (regD rc : Core.Date) (hRegV : regD.isValid = true) (hRcV : rc.isValid = true)
    (hRc : ¬ rc.serial < RoFiscal.Articles.VatSpecial.vatRateMinValidDay) (hOrd : regD.serial ≤ rc.serial) :
    evalArt315s1ExitReentryAndDeregistration
      { transitionKind := .voluntaryExitToNormalRegimeArt315_1_15
        priorOptNormalArt316RegistrationDate := some regD
        rejoinCheckDate := some rc } =
    Core.Verdict.bind (RoFiscal.Articles.VatSpecial.evalFarmerMayRejoin regD rc) (fun mayRejoin =>
      .value ⟨.reentryLockInCheckOnlyEvaluated, none, none, none, none, some regD.serial,
              none, none, some mayRejoin, none, none, none, none, []⟩) := by
  have hNotLt : ¬ (rc.serial < regD.serial) := Int.not_lt.mpr hOrd
  unfold evalArt315s1ExitReentryAndDeregistration optDateValid optDateBeforeCoverage
  simp [hRegV, hRcV, hRc, hNotLt]

/-- **Statutory Boundary Verification (`Art. 315^1(1)-(18)`, `HG pct. 87^1`, `CPF 75 / 155(2)`, `OG 22/2025`)**:
    Verifies exact `34,000 lei` ICA boundary vs asymmetric single-year dispute vs both-over taxable,
    strict `< 395,000 lei` farmer ceiling vs continuing Art. 310 equality, Art. 317 event-anchored retention
    (`2024 reg + 2025 breach -> exit 2027`), `Art. 315^1(14)` 3-clear-day `CPC 181` removal (`2026-06-02 -> 2026-06-08`),
    `Art. 315^1(15)` Monday `2026-05-11` ANAF rollover & `OG 22/2025` request-date `2026-06-10` effective registration,
    29-Feb leap-day blocker, and `Art. 315^1(16)` November communication → `CPF Art. 155(2)` December 21 pullback. -/
theorem art315s1_statutory_boundaries_verified :
    -- 1. Exact 34,000.00 lei in both years stays exempt under Art. 315^1(9)
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        priorYearIcaBani := some 3400000, currentYearIcaBani := some 3400000,
        optedForGeneralIcaRegimeArt315_1_10 := some false } with
     | .value r => r.status == .icaExemptUnderArt315_1_9 && r.icaTaxableInRomania == some false
     | _ => false) = true ∧
    -- 2. Asymmetric single-year breach (34,000.01 vs 34,000.00) exposes BOTH competing readings
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        priorYearIcaBani := some 3400001, currentYearIcaBani := some 3400000,
        optedForGeneralIcaRegimeArt315_1_10 := some false } with
     | .value r => r.status == .disputedAsymmetricSingleYearThresholdArt315_1_9 &&
                   r.icaTaxableInRomania == none &&
                   r.readingLiteralDisjunctiveArt315_1_9Taxable == some false &&
                   r.readingDirectiveAndHg87_1Taxable == some true
     | _ => false) = true ∧
    -- 3. Strict < 395,000 lei farmer ceiling: exact 395,000 fails farmer scheme while keeping continuing Art. 310 SME relief
    (match evalArt315s1EligibilityAndDualActivity
      { evalDate := { year := 2026, month := 5, day := 15 }, legalForm := .pfa,
        establishedInRomania := some true, performsQualifyingAgriculturalActivity := some true,
        alreadyRegisteredArt316OrInTwoYearLockIn := some false,
        agriculturalTurnoverBani := 50000000, hasOtherEconomicActivities := some true,
        otherActivitiesTurnoverBani := some 39500000, newlyEstablishedOtherActivity := false } with
     | .value r => r.status == .ineligibleFarmerCeilingAtExact395kArt315_1b &&
                   r.schemeApplies == some false && r.otherActivitiesEligibleArt310 == some true &&
                   r.mustRegisterNormalArt316 == some false
     | _ => false) = true ∧
    -- 4. Art. 317 retention anchored to 2025 repeat breach even without 2026 ICA -> earliest exit 2027
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        performsIntraEuGoodsAcquisition := false,
        priorYearIcaBani := some 3400001, currentYearIcaBani := some 0,
        existingArt317Basis := .thresholdBreachArt317_1a, art317RegistrationYear := some 2024 } with
     | .value r => r.earliestArt317CancellationYear == some 2027 && r.mayCancelArt317InEvalYear == some false
     | _ => false) = true ∧
    -- 5. Art. 315^1(14): June 2, 2026 + 3 clear days (CPC 181) = Saturday June 6 -> Monday June 8, 2026!
    (match evalArt315s1ExitReentryAndDeregistration
      { transitionKind := .art316RegistrationFromDualActivityArt315_1_14,
        art316EffectiveOrDeemedDate := some { year := 2026, month := 6, day := 2 },
        lateOrUnfiledArt310_6Registration := some false } with
     | .value r => r.anafRegisterRemovalOrResolutionDeadline == some (ymd 2026 6 6) &&
                   r.effectiveAnafResolutionDeadline == some (ymd 2026 6 8)
     | _ => false) = true ∧
    -- 6. Art. 315^1(15): Monday May 11, 2026 valid (May 10 Sunday), May 12 invalid; June 10 -> effective June 10, removal by July 1
    (match evalArt315s1ExitReentryAndDeregistration
      { transitionKind := .voluntaryExitToNormalRegimeArt315_1_15,
        voluntaryExitNotificationDate := some { year := 2026, month := 5, day := 11 } } with
     | .value r => r.status == .voluntaryExitValidArt315_1_15 && r.filingWindowValid == some true
     | _ => false) = true ∧
    (match evalArt315s1ExitReentryAndDeregistration
      { transitionKind := .voluntaryExitToNormalRegimeArt315_1_15,
        voluntaryExitNotificationDate := some { year := 2026, month := 6, day := 10 } } with
     | .value r => r.status == .voluntaryExitValidArt315_1_15 &&
                   r.art316EffectiveOrCancellationDate == some (ymd 2026 6 10) &&
                   r.anafRegisterRemovalOrResolutionDeadline == some (ymd 2026 7 1)
     | _ => false) = true ∧
    -- 7. Art. 315^1(15): 29 Feb 2024 registration checked on 28 Feb 2026 blocks on termFrom29February
    evalArt315s1ExitReentryAndDeregistration
      { transitionKind := .voluntaryExitToNormalRegimeArt315_1_15,
        priorOptNormalArt316RegistrationDate := some { year := 2024, month := 2, day := 29 },
        rejoinCheckDate := some { year := 2026, month := 2, day := 28 } } =
      .blocked (.unresolvedRef RoFiscal.Articles.VatSpecial.BlockId.termFrom29February) ∧
    -- 8. Art. 315^1(16): November 2026 communication -> nominal 2026-12-25, CPF Art. 155(2) effective 2026-12-21 (Mon)
    (match evalArt315s1ExitReentryAndDeregistration
      { transitionKind := .reentryOrSwitchToFarmerSchemeArt315_1_16,
        previouslyOptedOutUnderArt315_1_15 := some false,
        deregistrationRequestDate := some { year := 2026, month := 11, day := 5 },
        isMonthFollowingTaxpayerFiscalPeriod := some true,
        cancellationDecisionCommunicationDate := some { year := 2026, month := 11, day := 12 } } with
     | .value r => r.status == .reentryOrSwitchApprovedWithFinalD300Schedule &&
                   r.anafRegisterRemovalOrResolutionDeadline == some (ymd 2026 11 30) &&
                   r.effectiveAnafResolutionDeadline == some (ymd 2026 12 2) &&
                   r.nominalFinalD300DueDate == some (ymd 2026 12 25) &&
                   r.effectiveFinalD300DueDate == some (ymd 2026 12 21)
     | _ => false) = true ∧
    -- 9. Final 5-item approval kernel regressions: NowHigh, steady2027True, afterRenew2027TrueFalse, listNoneFalseTrue, exit2026-06-10-3
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        priorYearIcaBani := some 3400000, currentYearIcaBani := some 3400001,
        optedForGeneralIcaRegimeArt315_1_10 := some false } with
     | .value r => r.status == .disputedAsymmetricSingleYearThresholdArt315_1_9 &&
                   r.requiresArt317SpecialVatId == some true
     | _ => false) = true ∧
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2027, farmerAppliesSpecialScheme := some true,
        priorYearIcaBani := some 500000, currentYearIcaBani := some 500000,
        optedForGeneralIcaRegimeArt315_1_10 := some true,
        existingArt317Basis := .voluntaryOptionArt315_1_10,
        art317RegistrationYear := some 2023, tacitRenewalYear := some 2026 } with
     | .value r => r.earliestArt317CancellationYear == some 2029
     | _ => false) = true ∧
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2027, farmerAppliesSpecialScheme := some true,
        priorYearIcaBani := some 500000, currentYearIcaBani := some 3500000,
        optedForGeneralIcaRegimeArt315_1_10 := some false,
        existingArt317Basis := .voluntaryOptionArt315_1_10,
        art317RegistrationYear := some 2023, tacitRenewalYear := some 2026 } with
     | .value r => r.status == .icaTaxableOptedOrLockedInArt315_1_10 &&
                   r.earliestArt317CancellationYear == some 2029
     | _ => false) = true ∧
    (match evalArt315s1CompensationInvoiceAndBuyer
      { supplyDate := { year := 2026, month := 6, day := 10 }, farmerAppliesSpecialScheme := some true,
        farmerEnrolledInRegisterOnSupplyDate := none,
        farmerEnrolledInRegisterOnInvoiceDate := some false,
        operationKind := .qualifyingAgriculturalSupplyArt315_1_3,
        supplyKind := .agriculturalProducts,
        buyerKind := some .otherTaxablePersonNotRoFlatRateFarmer,
        invoiceHasArt319_20AndFarmerMentions := some true } with
     | .value r => r.status == .compensationBlockedFarmerNotRegisteredInRegister &&
                   r.invoiceCompliantArt315_1_8 == some false &&
                   r.buyerRecovery == some .none
     | _ => false) = true ∧
    (match evalArt315s1ExitReentryAndDeregistration
      { transitionKind := .voluntaryExitToNormalRegimeArt315_1_15,
        voluntaryExitNotificationDate := some { year := 2026, month := 6, day := 10 },
        priorOptNormalArt316RegistrationDate := some { year := 2026, month := 7, day := 1 } } with
     | .value r => r.status == .conflictingTransitionFacts
     | _ => false) = true ∧
    -- 10. Final 5-item approval kernel regressions (art_315s1_60981bba.md):
    -- 10A. gapCrossNone, gapServiceNone, missRegNone
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2027, farmerAppliesSpecialScheme := some true,
        priorYearIcaBani := some 500000, currentYearIcaBani := some 3500000,
        existingArt317Basis := .voluntaryOptionArt315_1_10, art317RegistrationYear := some 2023,
        tacitReexerciseByUsingArt317Code := true, tacitRenewalYear := none,
        receivesIntraEuB2bServicesArt278_2 := true } with
     | .value r => r.status == .missingCrossBorderEvidence &&
                   r.requiresArt317SpecialVatId == some true &&
                   r.requiresD301SpecialReturnArt324 == some true &&
                   r.requiresD390RecapitulativeArt325 == some true &&
                   r.earliestArt317CancellationYear == none
     | _ => false) = true ∧
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2027, farmerAppliesSpecialScheme := some true,
        priorYearIcaBani := some 500000, currentYearIcaBani := some 10000,
        existingArt317Basis := .voluntaryOptionArt315_1_10, art317RegistrationYear := some 2023,
        tacitReexerciseByUsingArt317Code := true, tacitRenewalYear := none,
        receivesIntraEuB2bServicesArt278_2 := true } with
     | .value r => r.status == .missingCrossBorderEvidence &&
                   r.requiresArt317SpecialVatId == some true &&
                   r.requiresD301SpecialReturnArt324 == some true &&
                   r.requiresD390RecapitulativeArt325 == some true
     | _ => false) = true ∧
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2027, farmerAppliesSpecialScheme := some true,
        priorYearIcaBani := some 500000, currentYearIcaBani := some 500000,
        existingArt317Basis := .voluntaryOptionArt315_1_10, art317RegistrationYear := none,
        tacitRenewalYear := some 2026 } with
     | .value r => r.status == .missingCrossBorderEvidence &&
                   r.earliestArt317CancellationYear == none
     | _ => false) = true ∧
    -- 10B. Vehicle route preserves independent annual >34,000 lei HG 87^1(7) duty (and explicit 2026 breach with omitted amount)
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        isNewMeansOfTransportOrExcisableGoods := true,
        priorYearIcaBani := some 3400000, currentYearIcaBani := some 3400001,
        lastThresholdBreachYear := some 2026 } with
     | .value r => r.status == .icaTaxableNewVehicleOrExcisableArt268_3bc &&
                   r.requiresArt317SpecialVatId == some true &&
                   r.earliestArt317CancellationYear == some 2028
     | _ => false) = true ∧
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        isNewMeansOfTransportOrExcisableGoods := false,
        lastThresholdBreachYear := some 2026 } with
     | .value r => r.status == .missingCrossBorderEvidence &&
                   r.requiresArt317SpecialVatId == some true &&
                   r.earliestArt317CancellationYear == some 2028
     | _ => false) = true ∧
    -- 10C. Startup SME withheld across <395,000 range when newlyEstablishedOtherActivity = true
    (match evalArt315s1EligibilityAndDualActivity
      { evalDate := { year := 2026, month := 5, day := 15 }, legalForm := .pfa,
        establishedInRomania := some true, performsQualifyingAgriculturalActivity := some true,
        alreadyRegisteredArt316OrInTwoYearLockIn := some false,
        hasOtherEconomicActivities := some true, otherActivitiesTurnoverBani := some 39499999,
        newlyEstablishedOtherActivity := true, enrolledInFarmerRegisterOnEvalDate := some true } with
     | .value r => r.status == .eligibleAndRegisteredMayInvoiceCompensation &&
                   r.schemeApplies == some true &&
                   r.otherActivitiesEligibleArt310 == none &&
                   r.mustRegisterNormalArt316 == none
     | _ => false) = true ∧
    -- 10D. Invoice listed + supply unknown preserves 8.0008 compensation & known unpaid denial!
    (match evalArt315s1CompensationInvoiceAndBuyer
      { supplyDate := { year := 2026, month := 6, day := 10 }, farmerAppliesSpecialScheme := some true,
        farmerEnrolledInRegisterOnSupplyDate := none,
        farmerEnrolledInRegisterOnInvoiceDate := some true,
        operationKind := .qualifyingAgriculturalSupplyArt315_1_3,
        supplyKind := .agriculturalProducts,
        buyerKind := some .otherTaxablePersonNotRoFlatRateFarmer,
        priceExcludingNonDeductibleInputVatBani := some 10001,
        buyerRegisteredArt316 := some true,
        compensationPaidToFarmer := some false } with
     | .value r => r.status == .missingTransactionEvidence &&
                   r.compensationBani == some (mkRat 10001 100 * 8) &&
                   r.buyerRecovery == some .none
     | _ => false) = true ∧
    -- 11. Final 3-item approval kernel regressions (art_315s1_ba2223b8.md):
    -- 11A. BothTrueNone: missing renewal year still carries settled 2-year taxability, both readings, Art. 317, D301 & D390!
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2027, farmerAppliesSpecialScheme := some true,
        priorYearIcaBani := some 3400001, currentYearIcaBani := some 3500000,
        lastThresholdBreachYear := some 2027,
        existingArt317Basis := .voluntaryOptionArt315_1_10, art317RegistrationYear := some 2021,
        tacitReexerciseByUsingArt317Code := true, tacitRenewalYear := none } with
     | .value r => r.status == .missingCrossBorderEvidence &&
                   r.icaExceptionArt315_1_9Applies == some false &&
                   r.icaTaxableInRomania == some true &&
                   r.readingLiteralDisjunctiveArt315_1_9Taxable == some true &&
                   r.readingDirectiveAndHg87_1Taxable == some true &&
                   r.requiresArt317SpecialVatId == some true &&
                   r.requiresD301SpecialReturnArt324 == some true &&
                   r.requiresD390RecapitulativeArt325 == some true &&
                   r.earliestArt317CancellationYear == none
     | _ => false) = true ∧
    -- 11B. Auto34000_None_None: vehicle route with omitted current qualifying total keeps Art. 317 & D390 undetermined (none),
    -- while 34,000 gives false/false and 34,000.01 gives true/true with 2028 floor!
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        isNewMeansOfTransportOrExcisableGoods := true,
        priorYearIcaBani := some 3400000, currentYearIcaBani := none,
        lastThresholdBreachYear := none, existingArt317Basis := .noneNotRegistered } with
     | .value r => r.status == .icaTaxableNewVehicleOrExcisableArt268_3bc &&
                   r.icaTaxableInRomania == some true &&
                   r.requiresD301SpecialReturnArt324 == some true &&
                   r.requiresArt317SpecialVatId == none &&
                   r.requiresD390RecapitulativeArt325 == none
     | _ => false) = true ∧
    -- 11C. ChkFalseFalseNone: buyer excluded (not RO-established & not Art. 316) settles buyerSeparateRecords=false even with omitted supply listing, keeping invoiceCompliant=false!
    (match evalArt315s1CompensationInvoiceAndBuyer
      { supplyDate := { year := 2026, month := 1, day := 31 }, farmerAppliesSpecialScheme := some true,
        farmerEnrolledInRegisterOnSupplyDate := none,
        farmerEnrolledInRegisterOnInvoiceDate := some false,
        operationKind := .qualifyingAgriculturalSupplyArt315_1_3,
        supplyKind := .agriculturalProducts,
        buyerKind := some .otherTaxablePersonNotRoFlatRateFarmer,
        buyerEstablishedInRomania := some false,
        buyerRegisteredArt316 := some false,
        priceExcludingNonDeductibleInputVatBani := some 10001,
        invoiceHasArt319_20AndFarmerMentions := some true } with
     | .value r => r.status == .compensationBlockedFarmerNotRegisteredInRegister &&
                   r.invoiceCompliantArt315_1_8 == some false &&
                   r.buyerSeparateRecordsRequiredArt315_1_6 == some false &&
                   r.buyerRecovery == some .none
     | _ => false) = true ∧
    -- 12. Final 1-item approval kernel regressions (art_315s1_0dcfdc68.md):
    -- 12A. elect100 & elect101: independent Art. 315^1(10) election sets Art. 317=true, D390=true, 2029 hold on vehicle route!
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        isNewMeansOfTransportOrExcisableGoods := true,
        priorYearIcaBani := some 0, currentYearIcaBani := some 10000,
        optedForGeneralIcaRegimeArt315_1_10 := some true } with
     | .value r => r.status == .icaTaxableNewVehicleOrExcisableArt268_3bc &&
                   r.requiresArt317SpecialVatId == some true &&
                   r.requiresD301SpecialReturnArt324 == some true &&
                   r.requiresD390RecapitulativeArt325 == some true &&
                   r.earliestArt317CancellationYear == some 2029
     | _ => false) = true ∧
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        isNewMeansOfTransportOrExcisableGoods := true,
        priorYearIcaBani := some 0, currentYearIcaBani := none,
        optedForGeneralIcaRegimeArt315_1_10 := some true } with
     | .value r => r.status == .icaTaxableNewVehicleOrExcisableArt268_3bc &&
                   r.requiresArt317SpecialVatId == some true &&
                   r.requiresD301SpecialReturnArt324 == some true &&
                   r.requiresD390RecapitulativeArt325 == some true &&
                   r.earliestArt317CancellationYear == some 2029
     | _ => false) = true ∧
    -- 12B. VehicleHold: 2023 voluntary reg + reuse + missing renewal year keeps Art. 317=none (never false!) on vehicle route
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        isNewMeansOfTransportOrExcisableGoods := true,
        priorYearIcaBani := some 0, currentYearIcaBani := some 10000,
        optedForGeneralIcaRegimeArt315_1_10 := some false,
        existingArt317Basis := .voluntaryOptionArt315_1_10, art317RegistrationYear := some 2023,
        tacitReexerciseByUsingArt317Code := true, tacitRenewalYear := none } with
     | .value r => r.status == .missingCrossBorderEvidence &&
                   r.icaTaxableInRomania == some true &&
                   r.requiresArt317SpecialVatId == none &&
                   r.requiresD301SpecialReturnArt324 == some true &&
                   r.requiresD390RecapitulativeArt325 == some true
     | _ => false) = true ∧
    -- 12C. xBuyer1200: invoice listed, foreign non-316 unpaid buyer settles all material outputs without requiring supply-day listing!
    (match evalArt315s1CompensationInvoiceAndBuyer
      { supplyDate := { year := 2026, month := 1, day := 31 }, farmerAppliesSpecialScheme := some true,
        farmerEnrolledInRegisterOnSupplyDate := none,
        farmerEnrolledInRegisterOnInvoiceDate := some true,
        operationKind := .qualifyingAgriculturalSupplyArt315_1_3,
        supplyKind := .agriculturalProducts,
        buyerKind := some .otherTaxablePersonNotRoFlatRateFarmer,
        buyerEstablishedInRomania := some false,
        buyerRegisteredArt316 := some false,
        priceExcludingNonDeductibleInputVatBani := some 10001,
        invoiceHasArt319_20AndFarmerMentions := some true,
        compensationPaidToFarmer := some false } with
     | .value r => r.status == .compensationAndBuyerRecoveryDetermined &&
                   r.compensationBani == some (mkRat 10001 100 * 8) &&
                   r.invoiceCompliantArt315_1_8 == some true &&
                   r.buyerSeparateRecordsRequiredArt315_1_6 == some false &&
                   r.buyerRecovery == some .none
     | _ => false) = true ∧
    -- 12D. Reuse2027 & Reuse2028: supplying tacitRenewalYear=2026 preserves Art. 317=true during mandatory hold through 2028 while keeping D301/D390=false!
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2027, farmerAppliesSpecialScheme := some true,
        performsIntraEuGoodsAcquisition := false,
        priorYearIcaBani := some 500000, currentYearIcaBani := some 0,
        optedForGeneralIcaRegimeArt315_1_10 := some true,
        existingArt317Basis := .voluntaryOptionArt315_1_10, art317RegistrationYear := some 2023,
        tacitReexerciseByUsingArt317Code := true, tacitRenewalYear := some 2026 } with
     | .value r => r.status == .noIcaOnlyOtherCrossBorderEvaluated &&
                   r.requiresArt317SpecialVatId == some true &&
                   r.requiresD301SpecialReturnArt324 == some false &&
                   r.requiresD390RecapitulativeArt325 == some false &&
                   r.earliestArt317CancellationYear == some 2029 &&
                   r.mayCancelArt317InEvalYear == some false
     | _ => false) = true ∧
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2028, farmerAppliesSpecialScheme := some true,
        performsIntraEuGoodsAcquisition := false,
        priorYearIcaBani := some 0, currentYearIcaBani := some 0,
        optedForGeneralIcaRegimeArt315_1_10 := some true,
        existingArt317Basis := .voluntaryOptionArt315_1_10, art317RegistrationYear := some 2023,
        tacitReexerciseByUsingArt317Code := true, tacitRenewalYear := some 2026 } with
     | .value r => r.status == .noIcaOnlyOtherCrossBorderEvaluated &&
                   r.requiresArt317SpecialVatId == some true &&
                   r.requiresD301SpecialReturnArt324 == some false &&
                   r.requiresD390RecapitulativeArt325 == some false &&
                   r.earliestArt317CancellationYear == some 2029 &&
                   r.mayCancelArt317InEvalYear == some false
     | _ => false) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel⟩

-- Missing-fact reporting regressions
example :
    (match evalArt315s1EligibilityAndDualActivity
      { evalDate := { year := 2026, month := 5, day := 15 }, legalForm := .pfa,
        establishedInRomania := some true, performsQualifyingAgriculturalActivity := some true,
        alreadyRegisteredArt316OrInTwoYearLockIn := some false,
        hasOtherEconomicActivities := some false } with
     | .value r =>
         r.status == .eligiblePendingRegisterEnrolmentConfirmation &&
         r.missingFacts == [.inputFact "f_enrolled_in_farmer_register_on_eval_date" [],
                            .inputFact "f_notified_anaf_for_farmer_register" []]
     | _ => false) = true := by decide +kernel

example :
    (match evalArt315s1CompensationInvoiceAndBuyer
      { supplyDate := { year := 2026, month := 6, day := 10 }, farmerAppliesSpecialScheme := some true,
        farmerEnrolledInRegisterOnSupplyDate := none,
        farmerEnrolledInRegisterOnInvoiceDate := some false,
        operationKind := .qualifyingAgriculturalSupplyArt315_1_3,
        supplyKind := .agriculturalProducts,
        buyerKind := some .otherTaxablePersonNotRoFlatRateFarmer } with
     | .value r =>
         r.status == .compensationBlockedFarmerNotRegisteredInRegister &&
         r.missingFacts == [.inputFact "f_farmer_enrolled_in_register_on_supply_date" []]
     | _ => false) = true := by decide +kernel

example :
    (match evalArt315s1IcaThresholdOptionAndCrossBorder
      { evalYear := 2026, farmerAppliesSpecialScheme := some true,
        isNewMeansOfTransportOrExcisableGoods := true,
        priorYearIcaBani := some 3400000, currentYearIcaBani := none } with
     | .value r =>
         r.status == .icaTaxableNewVehicleOrExcisableArt268_3bc &&
         r.missingFacts == [.inputFact "f_current_year_ica_lei" [],
                            .inputFact "f_opted_for_general_ica_regime_art315_1_10" []]
     | _ => false) = true := by decide +kernel

example :
    (match evalArt315s1ExitReentryAndDeregistration
      { transitionKind := .reentryOrSwitchToFarmerSchemeArt315_1_16,
        previouslyOptedOutUnderArt315_1_15 := some true } with
     | .value r =>
         r.status == .missingTransitionEvidence &&
         r.missingFacts == [.inputFact "f_prior_opt_normal_art316_registration_date" [],
                            .inputFact "f_deregistration_request_date" [],
                            .inputFact "f_is_month_following_taxpayer_fiscal_period" []]
     | _ => false) = true := by decide +kernel

end RoFiscal.Articles.Art315s1
