-- ABOUTME: Independent executable relations for selected Title II and III Fiscal Code computations.
-- ABOUTME: Ten kernel-checked boundary cases exercise the contracts against the December 2026 text.
import RoFiscal.Core.Money
import RoFiscal.Core.Time

namespace RoFiscal.Blind.TitleIIIII
open RoFiscal.Core

/- Source boundary: fiscal_code_official.json, Arts. 16, 18^1, 19, 31, 47, 48, 51, 52, 53.
   Amounts are exact rational bani, percentages below are in percentage points unless noted.
   Inputs referring to other instruments or articles are classified facts. No assumed profit-tax
   rate, rounding rule, statutory wage, FX fixing or transitive ownership algorithm is supplied.
   Contracts describe a unique admissible output on their stated input domain. -/

abbrev Amount := Rat
abbrev EntityId := Nat

structure Holding where
  holder : EntityId
  /-- Maximum effective participation-value, count or voting percentage (direct/indirect). -/
  percent : Rat
  appointOrRemove : Bool := false
  deriving DecidableEq

def Holding.controls (h : Holding) : Bool := h.percent > 25 || h.appointOrRemove

inductive Business where
  | romanianCompany (accountingTurnover : Amount) (owners : List Holding)
  | actualPfa (operatorId : EntityId) (recordedReceipts : Amount)
  | normPfa (operatorId : EntityId) (adjustedAnnualNorm : Amount)
    (priorRecognizedQuartersAmount : Amount)
  deriving DecidableEq

structure Candidate where
  id : EntityId
  business : Business
  deriving DecidableEq

inductive RevenueTest where | entry | exitYtd
  deriving DecidableEq

structure RevenueFacts where
  subject : EntityId
  owners : List Holding
  /-- Art. 47 accounting turnover for the preceding period. -/
  ownAccountingTurnover : Amount
  /-- Own cumulative revenue on the applicable Art. 52/54 basis, externally classified. -/
  ownExitMeasureYtd : Amount
  /-- Complete identity-resolved population, one row per other business, receipts period-matched. -/
  candidates : List Candidate
  deriving DecidableEq

def corporateLink (f : RevenueFacts) (other : EntityId) (owners : List Holding) : Bool :=
  owners.any (fun h => h.holder == f.subject && h.controls) ||
  f.owners.any (fun h => h.holder == other && h.controls) ||
  f.owners.any (fun h => h.controls && owners.any (fun k => k.holder == h.holder && k.controls))

/-- In Art. 47(1^1)(d), appointment rights alone cannot link a shareholder's PFA. -/
def operatorLink (f : RevenueFacts) (id : EntityId) : Bool :=
  f.owners.any (fun h => h.holder == id && h.percent > 25)

def linkedAmount (mode : RevenueTest) (f : RevenueFacts) (c : Candidate) : Amount :=
  match c.business with
  | .romanianCompany turnover owners => if corporateLink f c.id owners then turnover else 0
  | .actualPfa id receipts => if operatorLink f id then receipts else 0
  | .normPfa id annual prior =>
    if operatorLink f id then
      match mode with
      | .entry => annual
      | .exitYtd => prior + annual / 4
    else 0

/-- Arts. 47(1^1), 52(5)-(5^2). At an in-year quarter test, 'prior' is the qualifying norm
    already accrued at earlier quarters. The current quarter contributes one fourth only. -/
abbrev PermittedLinkedRevenue (mode : RevenueTest) (f : RevenueFacts) (total : Amount) : Prop :=
  (f.candidates.map Candidate.id).Nodup ∧ f.subject ∉ f.candidates.map Candidate.id ∧
  total = (match mode with | .entry => f.ownAccountingTurnover | .exitYtd => f.ownExitMeasureYtd)
    + (f.candidates.map (linkedAmount mode f)).sum

structure Staffing where
  fullTimeCount : Nat
  /-- Fractions of normal working time from eligible part-time employment contracts. -/
  partTime : List Rat
  mandateRemunerations : List Amount
  minimumWage : Amount
  deriving DecidableEq

def Staffing.meets (s : Staffing) : Bool :=
  s.fullTimeCount > 0 || s.partTime.sum ≥ 1 ||
  s.mandateRemunerations.any (fun pay => pay ≥ s.minimumWage)

inductive EmployeeEvidence where
  | current (staff : Staffing)
  | ordinarySuspension (days : Nat) (firstThisYear : Bool)
  | certifiedSickness (cumulativeDays : Nat)
  deriving DecidableEq

def EmployeeEvidence.meets : EmployeeEvidence → Bool
  | .current s => s.meets
  | .ordinarySuspension days first => first && days < 30
  | .certifiedSickness days => days ≤ 30

/-- Art. 47(3). A secondary insurance intermediary's receipts at exactly 15% are within the
    exception. Accounting classification and status as a secondary intermediary are input facts. -/
inductive MicroSector where
  | ordinary
  | excludedFundOrTransparentEntity
  | bankingGamblingOrOilAndGas
  | insuranceCapitalMarketsOrIntermediation
  | secondaryInsuranceIntermediary (distributionRevenue totalRevenue : Amount)

def MicroSector.excluded : MicroSector → Bool
  | .ordinary => false
  | .secondaryInsuranceIntermediary dist total => 100 * dist > 15 * total
  | _ => true

/-- Art. 47(1)(h),(4). One row per shareholder. The designation input records the legally
    effective selection by the deadline; it is needed where a holder has competing companies.
    A holder at exactly 25% in either company does not trigger the two-company choice. -/
structure ShareholderChoice where
  percentHere : Rat
  largestPercentInOtherQualifyingCompany : Rat
  soleDesignationIsThisCompany : Bool

def designationMet (rows : List ShareholderChoice) : Bool :=
  rows.all fun r => r.percentHere ≤ 25 || r.largestPercentInOtherQualifyingCompany ≤ 25 ||
    r.soleDesignationIsThisCompany

inductive EntryRoute where
  | annual (year : Nat) (asOfDec31 : RevenueFacts) (closeFX : BnrRate)
    (registeredDissolvingIntoLiquidation : Bool) (staff : EmployeeEvidence)
    (filingRequired filedOnTime : Bool) (filedDay : Option Day)
    (legacyArt48_2_2ConditionSatisfied : Bool)
  | incorporation (staffReachedOnDay : Option Nat)
  | resumeActivity (filingConditionMet : Bool) (staffReachedOnDay : Option Nat)

structure MicroEntry where
  romanianLegalPerson : Bool
  sector : MicroSector
  /-- Measured at the route's reference date: prior Dec 31, registration or resumption. -/
  nonPublicCapital : Bool
  shareholderChoices : List ShareholderChoice
  route : EntryRoute

def byDay (limit : Nat) (elapsed : Option Nat) : Bool :=
  elapsed.any fun days => days ≤ limit

/-- Ex-post qualification to use the optional regime. Election is a separate taxpayer act.
    New and resumed entities take the special staffing clocks in 48(3),(3^2).
    Registered temporary inactivity of an existing micro is continuation, handled by the exit rule.
    The route facts presuppose valid contracts, positive wage and lawful financial periods. -/
abbrev PermittedMicroEligibility (f : MicroEntry) (allowed : Bool) : Prop :=
  let common := f.romanianLegalPerson && !f.sector.excluded && f.nonPublicCapital &&
    designationMet f.shareholderChoices
  match f.route with
  | .annual y amounts fx dissolving staff required onTime filed legacy =>
    let total := amounts.ownAccountingTurnover + (amounts.candidates.map (linkedAmount .entry amounts)).sum
    PermittedLinkedRevenue .entry amounts total ∧
    allowed = (common && !dissolving && staff.meets && legacy &&
      (!required || onTime || (y == 2026 && filed.any (fun d => d ≤ ymd 2026 3 31))) &&
      decide (total ≤ (eur100kInBani fx : Rat)))
  | .incorporation days => allowed = (common && byDay 90 days)
  | .resumeActivity filed days => allowed = (common && filed && byDay 30 days)

instance (f : MicroEntry) (allowed : Bool) : Decidable (PermittedMicroEligibility f allowed) := by
  obtain ⟨ro, excluded, capital, designated, route⟩ := f
  cases route <;> unfold PermittedMicroEligibility <;> dsimp only <;> infer_instance

/-- Period inputs classified under Art. 53. 'otherAdditions' includes 609 and qualifying reserves.
    Favorable annual FX is included here only at Q4 or the final quarter on cessation. At a
    switch to profit tax the Art. 53(2)(b) amount belongs on the Title II side subject to its Q1 exception. -/
structure MicroBase where
  allRevenue : Amount
  art53Exclusions : Amount
  otherAdditions : Amount
  ytdFxGains : Amount
  ytdFxCosts : Amount
  microYearEndOrCessation : Bool

def microBase (p : MicroBase) : Amount :=
  p.allRevenue - p.art53Exclusions + p.otherAdditions +
    (if p.microYearEndOrCessation then max 0 (p.ytdFxGains - p.ytdFxCosts) else 0)

/-- Art. 51(1), exact charge on a nonnegative classified Art. 53 base, before filing rounding. -/
def microTax (p : MicroBase) : Amount := microBase p / 100

inductive ReplacementTerm where | indefinite | months (count : Nat)
  deriving DecidableEq

structure Replacement where
  daysAfterTermination : Nat
  term : ReplacementTerm
  deriving DecidableEq

def validReplacement (r : Replacement) : Bool :=
  r.daysAfterTermination ≤ 30 && match r.term with
    | .indefinite => true
    | .months n => n ≥ 12

structure QuarterEvents where
  /-- Consecutive fiscal quarter ordinal, so Q4+1 is the next year's Q1. -/
  quarter : Nat
  temporarilyInactiveOnRegister : Bool
  ytdRevenue : RevenueFacts
  previousCloseFX : BnrRate
  accountsRequiredAndLate : Bool
  beganArt47_3_f_to_i : Bool
  selectedToExitUnder52_7 : Bool
  lostStaffCondition : Bool
  wasSingleEmployee : Bool
  replacement : Option Replacement
  newEntity90DayDeadlineMissed : Bool

/-- Earliest profit-tax quarter from events in this quarter, evaluated after any cure period.
    'none' means no exit caused by these events. A past effective exit is never reversed here. -/
abbrev PermittedMicroExit (f : QuarterEvents) (first : Option Nat) : Prop :=
  let total := f.ytdRevenue.ownExitMeasureYtd +
    (f.ytdRevenue.candidates.map (linkedAmount .exitYtd f.ytdRevenue)).sum
  PermittedLinkedRevenue .exitYtd f.ytdRevenue total ∧
  first = (if f.temporarilyInactiveOnRegister then none
    else if total > (eur100kInBani f.previousCloseFX : Rat) || f.accountsRequiredAndLate ||
      f.beganArt47_3_f_to_i || f.selectedToExitUnder52_7 then some f.quarter
    else if f.newEntity90DayDeadlineMissed ||
      (f.lostStaffCondition && !(f.wasSingleEmployee && f.replacement.any validReplacement))
      then some (f.quarter + 1)
    else none)

structure ProfitLedger where
  revenue : Amount
  expenses : Amount
  exemptRevenue : Amount
  fiscalDeductions : Amount
  nondeductibleExpenses : Amount
  similarRevenue : Amount
  similarExpenses : Amount

/-- Art. 19(1)-(3). Signed cumulative ledger for the correct fiscal period. Prior-year
    retained-earnings corrections amend that period; P&L corrections belong in the current one. -/
def beforeLoss (p : ProfitLedger) : Amount :=
  p.revenue + p.similarRevenue - p.expenses - p.similarExpenses -
    p.exemptRevenue - p.fiscalDeductions + p.nondeductibleExpenses

structure LossVintage where
  /-- Sequential fiscal-period number. A liquidation period under 31(6) counts once. -/
  originPeriod : Nat
  originFYStartYear : Nat
  /-- Declared, attributable opening balance; pre-2024 vintages are surviving legacy losses. -/
  balance : Amount
  deriving DecidableEq

/-- Draws per vintage, including zero on expired/current vintages. Old and new losses share one
    budget. Facts are measured from the opening of the current fiscal year for this YTD test.
    Statutory ownership after mergers and permanent-establishment attribution are input facts. -/
def drawOldest (nowPeriod : Nat) (budget : Amount) : List LossVintage → List Amount
  | [] => []
  | v :: rest =>
    let years := if v.originFYStartYear < 2024 then 7 else 5
    let available := v.originPeriod < nowPeriod && nowPeriod ≤ v.originPeriod + years
    let draw := if available then min v.balance budget else 0
    draw :: drawOldest nowPeriod (budget - draw) rest

structure RecoveryPeriod where
  serial : Nat
  startYear : Nat

abbrev PermittedLossCarryforward70 (period : RecoveryPeriod) (profit : Amount)
    (vintages : List LossVintage) (draws : List Amount) : Prop :=
  2024 ≤ period.startYear ∧ vintages.Pairwise (fun a b => a.originPeriod < b.originPeriod) ∧
  vintages.all (fun v => decide (0 ≤ v.balance)) = true ∧
  draws = drawOldest period.serial (max 0 profit * 7 / 10) vintages

abbrev PermittedFiscalResult (ledger : ProfitLedger) (period : RecoveryPeriod) (vintages : List LossVintage)
    (draws : List Amount) (result : Amount) : Prop :=
  PermittedLossCarryforward70 period (beforeLoss ledger) vintages draws ∧
  result = beforeLoss ledger - draws.sum

structure ImcaMember where
  previousVT : Amount
  previousVs : Amount
  currentVT : Amount
  currentVs : Amount
  qualifyingInvestment : Amount
  qualifyingDepreciationOutsideI : Amount
  deriving DecidableEq

inductive ProfitComparator where
  | ordinary (profitTaxBeforeCredits eligibleSponsorship otherAllowedSubtractions : Amount)
  | cumulativeAdvances (q1ThroughCurrent : Amount)
  | noComparisonThisTerm
  deriving DecidableEq

inductive ImcaOutcome where
  | outside
  | ordinaryApplies (calculatedFloor : Amount)
  | minimumBinds (calculatedFloor : Amount)
  deriving DecidableEq

structure ImcaFacts where
  fy : FiscalYear
  /-- Day in the fiscal period assessed; independent of filing or payment day. -/
  periodDay : Day
  closeFX : BnrRate
  excludedArt15 : Bool
  /-- For a licensed taxpayer: qualifying energy receipts in the preceding year.
      A group supplies in-scope member ledgers after per-member scope adjudication. -/
  regulatedEnergyReceipts : Option Amount
  members : List ImcaMember
  comparator : ProfitComparator

def periodRate (fy : FiscalYear) (day : Day) : Option Rat :=
  if day < fy.startDay || day ≥ fy.endDayExcl || fy.startYear < 2024 then none
  else if (!fy.isModified && fy.startYear > 2026) ||
    (fy.isModified && fy.endDayExcl > ymd 2028 1 1) then none
  else if fy.startYear == 2026 then some (1 / 200)
  else some (1 / 100)

def imcaComparison (tax floor : Amount) : ImcaOutcome :=
  if tax < floor then .minimumBinds floor else .ordinaryApplies floor

/-- Arts. 16 and 18^1(1)-(8),(13)-(17). Formula and binding-floor decision before (9)-(11^1)
    settlement/credits. VT, Vs, I and A are already classified; amounts for the floor are
    cumulative, and each member clamps its own negative formula to zero before group addition.
    Select the comparison term per (5)-(7); no regular profit rate is inferred from these articles.
    The nonempty member list is one ledger for a standalone taxpayer or distinct group members.
    FY start and stop describe the legal assessment period supplied under Art. 16, including stubs. -/
abbrev PermittedIMCA (f : ImcaFacts) (result : ImcaOutcome) : Prop :=
  f.members ≠ [] ∧ (f.regulatedEnergyReceipts.isSome = true → f.members.length = 1) ∧
  let turnover := (f.members.map (fun m => m.previousVT - m.previousVs)).sum
  let threshold := (f.closeFX.ron4 : Rat) * 500000
  let excludedEnergy := f.regulatedEnergyReceipts.any (fun e => 100 * e > 95 * turnover)
  result = (match periodRate f.fy f.periodDay with
    | none => .outside
    | some rate =>
      if f.excludedArt15 || excludedEnergy || turnover ≤ threshold then .outside
      else
        let floor := (f.members.map (fun m => rate * max 0
          (m.currentVT - m.currentVs - m.qualifyingInvestment - m.qualifyingDepreciationOutsideI))).sum
        match f.comparator with
        | .noComparisonThisTerm => .outside
        | .ordinary gross sponsorship other => imcaComparison (gross - sponsorship - other) floor
        | .cumulativeAdvances amount => imcaComparison amount floor)

/- Adversarial vectors. Expected outputs are independently specified in each proposition.
   Currency fixtures below are in bani; the illustrative quote is exactly 5 RON/EUR. -/
private def fx : BnrRate := ⟨50000, by decide⟩
private def bare : RevenueFacts := ⟨1, [], 50000000, 50000000, []⟩
private def twoHalves : Staffing := ⟨0, [1/2, 1/2], [], 400000⟩
private def annual (s : EmployeeEvidence) (f : RevenueFacts := bare) : MicroEntry :=
  ⟨true, .ordinary, true, [⟨100, 0, true⟩],
    .annual 2026 f fx false s true false (some (ymd 2026 3 31)) true⟩
private def events : QuarterEvents :=
  ⟨4, false, bare, fx, false, false, false, true, true, some ⟨30, .months 12⟩, false⟩

/-- 1. Exactly 25% cannot link a PFA even with appointment rights; one basis point and a
    common controller link separate enterprises. Multiple qualifying paths count a company once. -/
theorem vector01_link_control :
    let other : Candidate := ⟨2, .romanianCompany 50 [⟨1, 0, true⟩, ⟨8, 0, true⟩]⟩
    let linked : RevenueFacts := ⟨1, [⟨9, 25, true⟩, ⟨8, 26, false⟩], 100, 100,
      [other, ⟨3, .actualPfa 9 20⟩, ⟨8, .romanianCompany 10 []⟩]⟩
    PermittedLinkedRevenue .entry linked 160 ∧
    PermittedLinkedRevenue .entry { linked with owners := [⟨9, 2501/100, true⟩, ⟨8, 26, false⟩] } 180 ∧
    PermittedLinkedRevenue .entry
      { linked with candidates := [⟨2, .romanianCompany 50 [⟨9, 26, false⟩]⟩,
                                    ⟨8, .romanianCompany 10 []⟩] } 160 ∧
    ¬ PermittedLinkedRevenue .entry { linked with candidates := [other, other] } 200 ∧
    designationMet [⟨26, 25, false⟩] = true ∧ designationMet [⟨26, 2501/100, false⟩] = false := by
  decide +kernel

/-- 2. A qualifying 400,001-ban norm contributes 100,000.25 in Q1 and the full norm at entry. -/
theorem vector02_annual_norm_vs_quarter :
    let f : RevenueFacts := ⟨1, [⟨7, 26, false⟩], 1000000, 900000,
      [⟨2, .normPfa 7 400001 0⟩]⟩
    PermittedLinkedRevenue .entry f 1400001 ∧ PermittedLinkedRevenue .exitYtd f (4000001/4) := by
  decide +kernel

/-- 3. Two half-time contracts qualify at the ceiling. One hundredth less fails. Two small
    mandates do not qualify; one at the minimum does. The 2026 filing concession is inclusive. -/
theorem vector03_staff_and_filing :
    PermittedMicroEligibility (annual (.current twoHalves)) true ∧
    PermittedMicroEligibility (annual (.current { twoHalves with partTime := [1/2, 49/100] })) false ∧
    PermittedMicroEligibility (annual (.current ⟨0, [], [200000, 200000], 400000⟩)) false ∧
    PermittedMicroEligibility (annual (.current ⟨0, [], [400000], 400000⟩)) true ∧
    PermittedMicroEligibility
      ⟨true, .ordinary, true, [⟨100, 0, true⟩], .annual 2026 bare fx false (.current twoHalves)
        true false (some (ymd 2026 4 1)) true⟩ false := by decide +kernel

/-- 4. Art. 53's 1% tax base and prior-period Art. 47 turnover are independent quantities. -/
theorem vector04_base_vs_turnover :
    let p : MicroBase := ⟨50200000, 400000, 100000, 80000, 20000, false⟩
    microBase p = 49900000 ∧ microTax p = 499000 ∧
    microBase { p with microYearEndOrCessation := true } = 49960000 ∧
    PermittedMicroEligibility (annual (.current twoHalves)
      { bare with ownAccountingTurnover := 50000001 }) false := by decide +kernel

/-- 5. Loss of sole employee can be cured on day 30 for a 12-month contract. Eleven months
    triggers next quarter. A simultaneous turnover excess takes precedence in the current one. -/
theorem vector05_exit_quarter :
    PermittedMicroExit events none ∧
    PermittedMicroExit { events with replacement := some ⟨30, .months 11⟩ } (some 5) ∧
    PermittedMicroExit { events with replacement := some ⟨31, .indefinite⟩ } (some 5) ∧
    PermittedMicroExit { events with
      replacement := none
      ytdRevenue := { bare with ownExitMeasureYtd := 50000001 } } (some 4) ∧
    PermittedMicroExit { events with
      temporarilyInactiveOnRegister := true
      accountsRequiredAndLate := true } none := by decide +kernel

/-- 6. Incorporation, ordinary suspension and sick leave have different endpoints. -/
theorem vector06_staff_clocks :
    PermittedMicroEligibility
      ⟨true, .ordinary, true, [⟨100, 0, true⟩], .incorporation (some 90)⟩ true ∧
    PermittedMicroEligibility
      ⟨true, .ordinary, true, [⟨100, 0, true⟩], .incorporation (some 91)⟩ false ∧
    PermittedMicroEligibility (annual (.ordinarySuspension 30 true)) false ∧
    PermittedMicroEligibility (annual (.ordinarySuspension 29 false)) false ∧
    PermittedMicroEligibility (annual (.certifiedSickness 30)) true ∧
    PermittedMicroEligibility (annual (.certifiedSickness 31)) false := by decide +kernel

/-- 7. Both vintages share one 70% cap, oldest first; signs of fiscal adjustments and sub-ban
    deductions are visible in the final result. 101 of pre-loss profit leaves 30.3. -/
theorem vector07_shared_loss_cap :
    let l : ProfitLedger := ⟨155, 50, 20, 10, 25, 4, 3⟩
    let v : List LossVintage := [⟨2023, 2023, 40⟩, ⟨2024, 2024, 80⟩]
    beforeLoss l = 101 ∧
    PermittedFiscalResult l ⟨2026, 2026⟩ v [40, 307/10] (303/10) ∧
    ¬ PermittedLossCarryforward70 ⟨2026, 2026⟩ 101 v [0, 707/10] := by decide +kernel

/-- 8. Last eligible year counts; current-year loss cannot be used against itself. -/
theorem vector08_loss_expiry :
    let v : List LossVintage := [⟨2022, 2022, 10⟩, ⟨2024, 2024, 20⟩, ⟨2029, 2029, 30⟩]
    PermittedLossCarryforward70 ⟨2029, 2029⟩ 100 v [10, 20, 0] ∧
    PermittedLossCarryforward70 ⟨2030, 2030⟩ 100 v [0, 0, 30] ∧
    PermittedLossCarryforward70 ⟨2030, 2030⟩ (-100) v [0, 0, 0] := by decide +kernel

private def imca : ImcaFacts :=
  ⟨modifiedFY 2026 7 1 2027 7 1, ymd 2027 6 30, fx, false, none,
    [⟨25000000001, 0, 2000000, 300000, 500000, 200000⟩], .ordinary 6000 1100 0⟩

/-- 9. Strict EUR ceiling, exact 95% licensed-energy boundary and per-member positive part. -/
theorem vector09_imca_thresholds :
    PermittedIMCA { imca with members := [⟨25000000001, 1, 10000, 0, 0, 0⟩] } .outside ∧
    PermittedIMCA { imca with regulatedEnergyReceipts := some (25000000001 * 95 / 100) }
      (.minimumBinds 5000) ∧
    PermittedIMCA { imca with regulatedEnergyReceipts := some (25000000001 * 95 / 100 + 1) }
      .outside ∧
    PermittedIMCA { imca with members := [⟨15000000000, 0, 2000000, 0, 0, 0⟩,
      ⟨10000000001, 0, 100000, 0, 1100000, 0⟩] } (.minimumBinds 10000) := by decide +kernel

/-- 10. A 2026-start modified FY keeps 0.5% on its final day in 2027. Period membership is
    half-open. Calendar 2027 is outside; 2025-start modified FY closes in 2026 at 1%. -/
theorem vector10_imca_modified_year :
    PermittedIMCA imca (.minimumBinds 5000) ∧
    PermittedIMCA { imca with comparator := .cumulativeAdvances 5000 } (.ordinaryApplies 5000) ∧
    PermittedIMCA { imca with periodDay := ymd 2027 7 1 } .outside ∧
    PermittedIMCA { imca with fy := calendarFY 2027 } .outside ∧
    PermittedIMCA { imca with
      fy := modifiedFY 2025 7 1 2026 7 1
      periodDay := ymd 2026 6 30 } (.minimumBinds 10000) := by decide +kernel

end RoFiscal.Blind.TitleIIIII
