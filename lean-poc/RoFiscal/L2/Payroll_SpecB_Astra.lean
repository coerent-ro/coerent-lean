-- ABOUTME: Computes ordinary Romanian employment payroll for income months in 2025 and 2026.
-- ABOUTME: Tests employee withholding, employer liabilities, dated reliefs and evidence-dependent deductions.
import RoFiscal.BatchB.Provenance

namespace RoFiscal.BlindPayrollAstra

open RoFiscal.Core
open RoFiscal.BatchB.Provenance

/- Amounts ending in Bani are minor units. Inputs to the ordinary domestic payroll calculation
are monthly totals for one employee, employer and contract. The model accepts ordinary employees
covered by the Romanian social systems. Special insurance schemes, sick pay, international
coordination and non-employment assimilated income need separate assessments. Gross includes
benefits in kind. The result is a tax assessment, not a bank-transfer amount. -/

inductive Year | y2025 | y2026 deriving DecidableEq, Repr
structure Period where
  year : Year
  monthIndex : Fin 12
  deriving DecidableEq, Repr

def Period.month (p : Period) : Nat := p.monthIndex.val + 1
def Period.afterWageRise (p : Period) : Bool := p.year == .y2026 && p.month ≥ 7
def Period.afterPensionReform (p : Period) : Bool := p.year == .y2026 && p.month ≥ 3

def lei (n : Nat) : Nat := n * 100
def pct (n : Nat) (base : Rat) : Rat := base * n / 100
inductive Sector | ordinary | informationTechnology | construction | agricultureFood
  deriving DecidableEq, Repr
def nationalMinimumBani (p : Period) := lei (if p.afterWageRise then 4325 else 4050)

/-- OUG 156/2024 LXIX-LXX, HG 1506/2024, HG 146/2026. OUG 29/2026 Art. II repeals LXX
on July 1. This last primary-source dependency is outside the supplied Batch B payroll pins.
ANAF, April 2026 legislative bulletin, p. 8:
https://static.anaf.ro/static/10/Brasov/Brasov/MO_APR_2026.pdf#page=8 -/
def sectorMinimumBani (p : Period) : Sector → Nat
  | .construction => lei 4582
  | .agricultureFood => if p.afterWageRise then nationalMinimumBani p else lei 4050
  | _ => nationalMinimumBani p

/-- Art. 77 and Art. 135^1(2) use the nationwide (lowest) minimum in these months. -/
def sliceBani (p : Period) := lei (if p.afterWageRise then 200 else 300)
def sliceGrossLimitBani (p : Period) := lei (if p.afterWageRise then 4600 else 4300)
def reducedFloorBani (p : Period) := nationalMinimumBani p - sliceBani p
/-- October 2025 uses the Batch B carry-forward reading. OMF 484 names September as its last
explicit extension, and Legea 201 first applies to November entitlements. -/
def mealVoucherCapBani (p : Period) : Nat :=
  match p.year with
  | .y2025 => if p.month ≤ 3 then mealVoucherCapOmf4679Bani
              else if p.month ≤ 10 then mealVoucherCapOmf484Bani else mealVoucherCapLegea201Bani
  | .y2026 => if p.month ≤ 9 then mealVoucherCapLegea201Bani else mealVoucherCapOmf1254Bani

inductive Issue
  | workingTime | voucherNominal | giftTotalRepeated | childRepeated | undocumentedClaim
  | annualLedger | exchangeRate | securitiesEvidence | floorEvidence | grossBracketInBani
  | invalidWithholdings | invalidGross | employerBenefitRepeated | contractBelowMinimum
  deriving DecidableEq, Repr
abbrev Assessment := Except Issue

inductive Employment | fullTimeCIM | partTimeCIM | fullTimePublicService | partTimePublicService
  deriving DecidableEq, Repr
def Employment.fullTime : Employment → Bool
  | .fullTimeCIM | .fullTimePublicService => true
  | _ => false
def Employment.isCIM : Employment → Bool
  | .fullTimeCIM | .partTimeCIM => true
  | _ => false

structure WorkingMonth where
  workingDays : Nat
  activeWorkingDays : Nat
  /-- Certified fraction of the income month at the contractual minimum, accounting for hiring,
  termination and time actually remunerated. May differ from the active-day floor fraction. -/
  fractionAtMinimum : Rat
  deriving Repr
def WorkingMonth.valid (w : WorkingMonth) : Bool :=
  w.workingDays > 0 && w.activeWorkingDays ≤ w.workingDays &&
    0 ≤ w.fractionAtMinimum && w.fractionAtMinimum ≤ 1 &&
    (w.activeWorkingDays > 0 || w.fractionAtMinimum == 0)

structure Job where
  sector : Sector
  employment : Employment
  mainJob : Bool
  basicSalaryBani : Nat
  /-- Payroll history over the anti-diminution window in LXVI(2) / III(2). -/
  noBaseReduction : Bool
  time : WorkingMonth
  deriving Repr

/-- LXVI(1)(a) in 2025 identifies the HG wage. III(1)(a) in 2026 says the wage set by
an enactment, so the sector-specific minimum is tested against the same gross ceiling. -/
def wageSlice (p : Period) (job : Job) (capGrossBani : Rat) : Rat :=
  let minimum := if p.year == .y2025 then nationalMinimumBani p else sectorMinimumBani p job.sector
  if job.mainJob && job.employment.fullTime && job.noBaseReduction &&
      job.basicSalaryBani == minimum && capGrossBani ≤ (sliceGrossLimitBani p : Rat)
  then min capGrossBani ((sliceBani p : Rat) * job.time.fractionAtMinimum)
  else 0

/-- Art. 146(5^7)-(5^8). The verified evidence flag means documents required by a/c/d or
the multiple-CIM declaration under the applicable MF procedure. A special-service or concurrent
non-integrated pension excludes the pension exception only. See 168(6^1) for CASS. -/
structure FloorFacts where
  age : Nat
  enrolled : Bool := false
  apprentice : Bool := false
  disabilityOrStatutoryShortDay : Bool := false
  publicOldAgePension : Bool := false
  serviceOrConcurrentNonintegratedPension : Bool := false
  contractCount : Nat := 1
  cumulativeContributionBaseBani : Nat := 0
  evidencedStudent : Bool := false
  evidencedShortDay : Bool := false
  evidencedPension : Bool := false
  evidencedMultiple : Bool := false
  deriving Repr

def floorExempt (p : Period) (f : FloorFacts) : Assessment Bool := do
  let student := f.age < 26 && f.enrolled
  let pension := f.publicOldAgePension && !f.serviceOrConcurrentNonintegratedPension
  let multiple := f.contractCount ≥ 2 && f.cumulativeContributionBaseBani ≥ reducedFloorBani p
  if (f.apprentice && f.age < 18) || (student && f.evidencedStudent) ||
      (pension && f.evidencedPension) || (f.disabilityOrStatutoryShortDay && f.evidencedShortDay) ||
      (multiple && f.evidencedMultiple) then return true
  if student || pension || f.disabilityOrStatutoryShortDay || multiple then throw .floorEvidence
  return false

inductive Occasion | easter | christmas | equivalentReligiousHoliday (id : Nat) | march8 | june1 | other
  deriving DecidableEq, Repr
inductive Recipient | employee | child (id age : Nat) deriving DecidableEq, Repr
structure Gift where
  occasion : Occasion
  recipient : Recipient
  /-- Combine cash, goods and tickets by occasion and beneficiary. -/
  amountBani : Nat
  eligibleEmployerTerms : Bool
  /-- Exemption already used by this person for this occasion in earlier payrolls. -/
  previouslyExemptBani : Nat
  deriving Repr

def Gift.key (g : Gift) : Occasion × Option Nat :=
  (g.occasion, match g.recipient with | .employee => none | .child id _ => some id)
def Gift.exemptBani (g : Gift) (femaleEmployee : Bool) : Nat :=
  let qualifies := match g.occasion, g.recipient with
    | .march8, .employee => femaleEmployee
    | .june1, .child _ age => decide (age < 18)
    | .easter, .employee | .christmas, .employee | .equivalentReligiousHoliday _, .employee => true
    | .easter, .child _ age | .christmas, .child _ age | .equivalentReligiousHoliday _, .child _ age =>
      decide (age < 18)
    | _, _ => false
  if qualifies && g.eligibleEmployerTerms then min g.amountBani (lei 300 - g.previouslyExemptBani) else 0

structure AnnualClaim where
  /-- Monthly paid amount. The securities adapter removes fees before applying the ceiling. -/
  paidBani : Nat := 0
  /-- EUR already allowed for this person and category in this calendar year, including prior
  employers when the law requires their statements. A missing ledger is distinct from zero. -/
  priorUsedEUR : Option Rat := none
  /-- Bani per EUR, exact. For securities use the BNR rate in force on the last payroll-month day. -/
  baniPerEUR : Option Rat := none
  qualifyingDocumentation : Bool := false
  deriving Repr, Inhabited

def annualAllowance (limitEUR : Nat) (claim : AnnualClaim) : Assessment Rat := do
  if claim.paidBani == 0 then return 0
  unless claim.qualifyingDocumentation do throw .undocumentedClaim
  let some prior := claim.priorUsedEUR | throw .annualLedger
  let some fx := claim.baniPerEUR | throw .exchangeRate
  unless 0 ≤ prior && prior ≤ (limitEUR : Rat) do throw .annualLedger
  unless 0 < fx do throw .exchangeRate
  return min (claim.paidBani : Rat) (((limitEUR : Rat) - prior) * fx)

inductive BenefitKind
  | mobility | meals | lodging | tourism | voluntaryPension | occupationalPension
  | medical | sport | earlyEducation | preferentialInterest
  deriving DecidableEq, Repr
structure EducationPayment where
  childId : Nat
  paidBani : Nat
  employerLimitBani : Nat
  documentedSingleParentAndEmployer : Bool
  deriving Repr
/-- Each constructor denotes the month's aggregate for one Art. 76(4^1) letter.
Documents and eligibility concern the particular kind, e.g. contract and locality for lodging.
Use separate medical/sport/pension ledgers for employer-paid and employee-paid amounts. -/
inductive Benefit
  | mobility (paidBani publicAllowanceForDaysBani : Nat)
  | meals (eligibleDailyCostBani : List Nat) (otherCostBani : Nat)
  | lodging (paidBani : Nat) (conditionsMet : Bool)
  | tourism (paidBani remainingAnnualAverageWageLimitBani : Nat)
  | voluntaryPension (claim : AnnualClaim)
  | occupationalPension (claim : AnnualClaim)
  | medical (claim : AnnualClaim)
  | sport (claim : AnnualClaim)
  | earlyEducation (children : List EducationPayment)
  | preferentialInterest (differenceBani : Nat)
  deriving Repr
def Benefit.kind : Benefit → BenefitKind
  | .mobility .. => .mobility | .meals .. => .meals | .lodging .. => .lodging
  | .tourism .. => .tourism | .voluntaryPension .. => .voluntaryPension
  | .occupationalPension .. => .occupationalPension | .medical .. => .medical
  | .sport .. => .sport | .earlyEducation .. => .earlyEducation
  | .preferentialInterest .. => .preferentialInterest

def Benefit.amountAndAdmissible (p : Period) (mealTickets holidayTickets : Bool) :
    Benefit → Assessment (Nat × Rat)
  | .mobility x allowance => pure (x, min x ((allowance : Rat) * 5 / 2))
  | .meals daily other =>
    let allowed := (daily.map (min (mealVoucherCapBani p))).sum
    pure (daily.sum + other, if mealTickets then 0 else allowed)
  | .lodging x ok => pure (x, if ok then min x (pct 20 (nationalMinimumBani p)) else 0)
  | .tourism x remaining => pure (x, if holidayTickets then 0 else min x remaining)
  | .voluntaryPension c | .medical c => do return (c.paidBani, ← annualAllowance 400 c)
  | .occupationalPension c => do
    if !p.afterPensionReform then return (c.paidBani, 0)
    return (c.paidBani, ← annualAllowance 400 c)
  | .sport c => do return (c.paidBani, ← annualAllowance 100 c)
  | .earlyEducation children => do
    unless (children.map (·.childId)).Nodup do throw .childRepeated
    let allowed := children.map fun x => if x.documentedSingleParentAndEmployer then
      min x.paidBani (min (lei 1500) x.employerLimitBani) else 0
    return ((children.map (·.paidBani)).sum, allowed.sum)
  | .preferentialInterest x => pure (x, x)

structure AllocatedBenefit where
  kind : BenefitKind
  grossBani : Nat
  exemptBani : Rat
  deriving Repr
/-- Art. 76(4^2). Allocation order is selected by the employer. Both individual and joint
limits bind. A repeated category cannot independently consume the same annual sublimit. -/
def allocateBenefits (p : Period) (base : Nat) (mealTickets holidayTickets : Bool)
    (ordered : List Benefit) : Assessment (List AllocatedBenefit) := do
  unless (ordered.map Benefit.kind).Nodup do throw .employerBenefitRepeated
  let mut remaining := pct 33 base
  let mut result := []
  for b in ordered do
    let (gross, admissible) ← b.amountAndAdmissible p mealTickets holidayTickets
    let allowed := min remaining admissible
    result := ⟨b.kind, gross, allowed⟩ :: result
    remaining := remaining - allowed
  return result.reverse

/-- Art. 77(4). The percentages in row zero are for zero through four-or-more dependants.
Every successive 50-leu row removes 50 basis points. The last row still awards 25% for four. -/
def personalRateBps (row dependants : Nat) : Nat :=
  let initial := match dependants with
    | 0 => 2000 | 1 => 2500 | 2 => 3000 | 3 => 3500 | _ => 4500
  if row ≤ 40 then initial - 50 * row else 0

/-- Gross is exact bani. The printed ranges start at +1, +51, ... lei. The corpus gives no
whole-leu conversion for an exact gross strictly between adjacent printed ranges. Report that
case explicitly instead of manufacturing a filing convention. -/
def personalRow (minimumBani : Nat) (grossBani : Rat) : Assessment (Option Nat) := do
  let excess := grossBani - minimumBani
  if excess ≤ 0 then return some 0
  if excess > lei 2000 then return none
  let row := ((excess / lei 50).ceil).toNat
  if excess < ((row - 1) * lei 50 + lei 1 : Nat) then throw .grossBracketInBani
  return some row

structure SchoolChild where
  id : Nat
  age : Nat
  enrolled : Bool
  /-- Beneficiary is the qualifying parent with enrolment evidence and required declarations. -/
  designatedHere : Bool
  deriving Repr
/-- Art. 77(5)-(9). The income input excludes the expressly disregarded income, survivor
pensions and Art. 58 disability benefits. A supported minor child can count for both parents
for the basic deduction. Education and designation are separately tested for the supplement. -/
structure Dependant where
  id : Nat
  ownMinorChild : Bool
  spouseOrKinThroughSecondDegree : Bool
  supportedDuringMonth : Bool
  allocatedHere : Bool
  countableMonthlyIncomeBani : Nat
  hillOrPlainAgriculturalForestM2 : Nat
  mountainAgriculturalForestM2 : Nat
  deriving Repr

def basicDependant (p : Period) (d : Dependant) : Bool :=
  d.supportedDuringMonth && d.hillOrPlainAgriculturalForestM2 ≤ 10000 &&
    d.mountainAgriculturalForestM2 ≤ 20000 &&
    (d.ownMinorChild || (d.spouseOrKinThroughSecondDegree && d.allocatedHere &&
      5 * d.countableMonthlyIncomeBani ≤ nationalMinimumBani p))

def countBasicDependants (p : Period) (ds : List Dependant) : Assessment Nat := do
  unless (ds.map (·.id)).Nodup do throw .undocumentedClaim
  return (ds.filter (basicDependant p)).length

structure PersonalFacts where
  residentEligibleArt59 : Bool
  permanentMissionAbroad : Bool := false
  /-- Number of qualifying dependants after applying Art. 77(5)-(9), independently of
  the Art. 77(10)(b) schoolchild count. -/
  verifiedDependants : Nat := 0
  children : List SchoolChild := []
  deriving Repr

def personalAllowance (p : Period) (main : Bool) (age : Nat) (f : PersonalFacts)
    (gross taxableNet : Rat) : Assessment Rat := do
  if !main || !f.residentEligibleArt59 || f.permanentMissionAbroad || taxableNet ≤ 0 then return 0
  unless (f.children.map (·.id)).Nodup do throw .childRepeated
  let mw := nationalMinimumBani p
  let base ← match ← personalRow mw gross with
    | none => pure 0
    | some row => pure ((mw : Rat) * personalRateBps row f.verifiedDependants / 10000)
  let youth := if age < 26 && gross ≤ (mw + lei 2000 : Nat) then pct 15 mw else 0
  let children := f.children.filter fun c => c.age < 18 && c.enrolled && c.designatedHere
  return min taxableNet (base + youth + lei (100 * children.length))

structure SecuritiesPurchase where
  /-- The ledger's paid amount is the total debited, including the separately recorded fees. -/
  debit : AnnualClaim
  feesBani : Nat
  paymentPeriod : Period
  settlementPeriod : Period
  intermediaryArt96_1 : Bool
  /-- Covers identity, settlement date, eligible instruments and acquisition value. -/
  statementComplete : Bool
  deriving Repr
structure EmployeeDeductions where
  unionPaidBani : Nat := 0
  voluntaryPension : AnnualClaim := {}
  /-- All monthly contributions in these two fields must be paid in the income month. -/
  occupationalPension : AnnualClaim := {}
  pepp : AnnualClaim := {}
  medical : AnnualClaim := {}
  sport : AnnualClaim := {}
  /-- Consolidated across all qualifying intermediaries and eligible stocks, bonds and ETFs.
  Debits with different payment dates may be aggregated only if all pass the transition. -/
  securities : Option SecuritiesPurchase := none
  deriving Repr, Inhabited

def securitiesAllowance (p : Period) (s : SecuritiesPurchase) : Assessment Rat := do
  if !p.afterPensionReform || !s.paymentPeriod.afterPensionReform || s.settlementPeriod != p then
    return 0
  if s.paymentPeriod.month > p.month && s.paymentPeriod.year == p.year then throw .securitiesEvidence
  unless s.feesBani ≤ s.debit.paidBani do throw .securitiesEvidence
  unless s.intermediaryArt96_1 && s.statementComplete do throw .securitiesEvidence
  annualAllowance 400 { s.debit with paidBani := s.debit.paidBani - s.feesBani }

def employeeAllowance (p : Period) (main : Bool) (d : EmployeeDeductions) : Assessment Rat := do
  if !main then return 0
  let voluntary ← annualAllowance 400 d.voluntaryPension
  let medical ← annualAllowance 400 d.medical
  let sport ← annualAllowance 100 d.sport
  let occupational ← if p.afterPensionReform then annualAllowance 400 d.occupationalPension else pure 0
  let pepp ← if p.afterPensionReform then annualAllowance 400 d.pepp else pure 0
  let securities ← match d.securities with | none => pure 0 | some s => securitiesAllowance p s
  return d.unionPaidBani + voluntary + medical + sport + occupational + pepp + securities

inductive Conditions | normal | deosebite | specialeOrOther deriving DecidableEq, Repr
def employerCasPercent : Conditions → Nat
  | .normal => 0 | .deosebite => 4 | .specialeOrOther => 8

structure GrossPay where
  /-- Ordinary taxable salary actually earned, including extras; excludes every amount
  itemised below. The contractual monthly basic salary lives in Job. -/
  salaryAndExtrasBani : Nat
  taxableFoodIndemnityBani : Nat := 0
  /-- One actual nominal amount per lawful voucher for an eligible day in the income month. -/
  mealVouchersBani : List Nat := []
  holidayVouchersBani : Nat := 0
  /-- Art. 76(4^1)(b)/(d) incompatibility can hold even if no voucher was booked this month. -/
  receivesMealVouchers : Bool := false
  receivesHolidayVouchers : Bool := false
  gifts : List Gift := []
  femaleEmployee : Bool := false
  employerBenefits : List Benefit := []
  deriving Repr
structure GrossBases where
  /-- Ordinary common CAS/CAM base before the wage slice. -/
  common : Rat
  /-- Lawful meal and holiday vouchers enter CASS and PIT, not CAS/CAM. -/
  vouchers : Nat
  /-- Art. 76 taxable gross before the slice. -/
  taxableGross : Rat
  /-- Excludes vouchers and food indemnity, as required by LXVI(1)(b) / III(1)(b). -/
  sliceTestGross : Rat
  deriving DecidableEq, Repr

def classifyGross (p : Period) (job : Job) (g : GrossPay) : Assessment GrossBases := do
  unless g.mealVouchersBani.all (fun v => v ≤ mealVoucherCapBani p) do throw .voucherNominal
  unless (g.gifts.map Gift.key).Nodup do throw .giftTotalRepeated
  unless g.gifts.all (fun gift => gift.previouslyExemptBani ≤ lei 300) do throw .invalidGross
  let gifts := (g.gifts.map fun x => x.amountBani - x.exemptBani g.femaleEmployee).sum
  let vouchers := g.mealVouchersBani.sum + g.holidayVouchersBani
  let benefits ← allocateBenefits p job.basicSalaryBani
    (g.receivesMealVouchers || g.mealVouchersBani.sum > 0)
    (g.receivesHolidayVouchers || g.holidayVouchersBani > 0) g.employerBenefits
  let excess := (benefits.map fun b => (b.grossBani : Rat) - b.exemptBani).sum
  let counted := (g.salaryAndExtrasBani : Rat) + gifts + excess
  let common := counted + g.taxableFoodIndemnityBani
  return ⟨common, vouchers, common + vouchers, counted⟩

structure Social where
  casEmployee : Rat
  cassEmployee : Rat
  /-- Employer-funded differences under Art. 146(5^9) and 168(6^1). -/
  casFloorDifference : Rat
  cassFloorDifference : Rat
  casWorkingConditions : Rat
  cam : Rat
  deriving DecidableEq, Repr

def socialContributions (p : Period) (job : Job) (facts : FloorFacts) (conditions : Conditions)
    (common : Rat) (vouchers : Nat) : Assessment Social := do
  unless job.time.valid do throw .workingTime
  unless 0 ≤ common do throw .invalidGross
  let health := common + vouchers
  let floor := (reducedFloorBani p : Rat) * job.time.activeWorkingDays / job.time.workingDays
  let applies ← if job.employment.isCIM && common < floor then do
    let exempt ← floorExempt p facts
    pure (!exempt)
    else pure false
  return {
    casEmployee := pct 25 common
    cassEmployee := pct 10 health
    casFloorDifference := if applies then pct 25 (max 0 (floor - common)) else 0
    cassFloorDifference := if applies then pct 10 (max 0 (floor - health)) else 0
    casWorkingConditions := pct (employerCasPercent conditions) common
    cam := common * 225 / 10000
  }

/-- Financial intermediates are exact. Use posted social amounts for a filed payslip if their
separately applicable reporting convention rounds to whole lei. Art. 66 is used at the PIT
output only. The optional pair is employee CAS and CASS, both in whole lei. -/
structure PayrollInput where
  job : Job
  gross : GrossPay
  floorFacts : FloorFacts
  conditions : Conditions := .normal
  personal : PersonalFacts
  employeeDeductions : EmployeeDeductions := {}
  postedEmployeeSocialLei : Option (Nat × Nat) := none
  /-- Separately established surviving PIT exemption, e.g. Art. 60(1) severe disability.
  No IT, construction or agri-food sector exemption survives January 2025. -/
  independentlyExemptPIT : Bool := false
  deriving Repr

def compatiblePosted (wholeLei : Nat) (exactBani : Rat) : Bool :=
  let q := exactBani / 100
  (wholeLei : Int) == q.floor || (wholeLei : Int) == q.ceil

structure Payslip where
  gross : GrossBases
  wageExemptBani : Rat
  social : Social
  employeeSocialForPitBani : Rat
  personalAllowanceBani : Rat
  employeeAllowanceUsedBani : Rat
  pitBaseBani : Rat
  pitBani : Int
  deriving DecidableEq, Repr

def payroll (p : Period) (i : PayrollInput) : Assessment Payslip := do
  if i.job.employment.fullTime && i.job.basicSalaryBani < sectorMinimumBani p i.job.sector then
    throw .contractBelowMinimum
  let gross ← classifyGross p i.job i.gross
  let slice := wageSlice p i.job gross.sliceTestGross
  let social ← socialContributions p i.job i.floorFacts i.conditions (gross.common - slice) gross.vouchers
  let withheld ← match i.postedEmployeeSocialLei with
    | none => pure (social.casEmployee + social.cassEmployee)
    | some (cas, cass) => do
      unless compatiblePosted cas social.casEmployee && compatiblePosted cass social.cassEmployee do
        throw .invalidWithholdings
      pure ((lei cas + lei cass : Nat) : Rat)
  if i.independentlyExemptPIT then return ⟨gross, slice, social, withheld, 0, 0, 0, 0⟩
  let net := max 0 (gross.taxableGross - slice - withheld)
  let personal ← personalAllowance p i.job.mainJob i.floorFacts.age i.personal gross.taxableGross net
  let allowance ← employeeAllowance p i.job.mainJob i.employeeDeductions
  let used := min (net - personal) allowance
  let base := net - personal - used
  return ⟨gross, slice, social, withheld, personal, used, base, roundArt66HalfDownRat (pct 10 base)⟩

/-- Art. 80 nominal remittance date. Quarterly eligibility, an election to pay monthly, and
the procedural calendar (including the special December deadline) are settled by the caller. -/
def nominalPitDue (p : Period) (quarterly : Bool) : Nat × Nat × Nat :=
  let year := match p.year with | .y2025 => 2025 | .y2026 => 2026
  let last := if quarterly then ((p.month - 1) / 3 + 1) * 3 else p.month
  if last == 12 then (year + 1, 1, 25) else (year, last + 1, 25)


/-- Art. 81-82. These nominal dates assume the income is taxable in Romania. The third-party
and diplomatic routes below carry their own election requirements. Cross-border social
insurance and the applicable treaty stay outside the domestic payroll calculation. -/
inductive FilingFacts
  | domestic (quarterly : Bool)
  | foreignSalaryForWorkInRomania
  | foreignThirdPartyBenefit (residentEmployerElects : Bool)
  | missionOrRepresentation (withholdingElectionCommunicated : Bool)
  | treatyStayExtended (monthThresholdReached : Period)
  deriving Repr
inductive Filer | payer | individual deriving DecidableEq, Repr
structure Filing where
  liable : Filer
  nominalDue : Nat × Nat × Nat
  /-- Art. 82(3) reaches the whole Romanian activity period. -/
  wholeActivityPeriod : Bool := false
  deriving DecidableEq, Repr
def salaryFiling (income : Period) : FilingFacts → Filing
  | .domestic q => ⟨.payer, nominalPitDue income q, false⟩
  | .foreignSalaryForWorkInRomania => ⟨.individual, nominalPitDue income false, false⟩
  | .foreignThirdPartyBenefit elects | .missionOrRepresentation elects =>
    ⟨if elects then .payer else .individual, nominalPitDue income false, false⟩
  | .treatyStayExtended threshold => ⟨.individual, nominalPitDue threshold false, true⟩

/-- Art. 77(4), all 205 cells transcribed from the official corpus in basis points.
The table is an independent witness for the compact production formula. -/
private def printedRates : List (List Nat) := [
  [2000, 2500, 3000, 3500, 4500],
  [1950, 2450, 2950, 3450, 4450],
  [1900, 2400, 2900, 3400, 4400],
  [1850, 2350, 2850, 3350, 4350],
  [1800, 2300, 2800, 3300, 4300],
  [1750, 2250, 2750, 3250, 4250],
  [1700, 2200, 2700, 3200, 4200],
  [1650, 2150, 2650, 3150, 4150],
  [1600, 2100, 2600, 3100, 4100],
  [1550, 2050, 2550, 3050, 4050],
  [1500, 2000, 2500, 3000, 4000],
  [1450, 1950, 2450, 2950, 3950],
  [1400, 1900, 2400, 2900, 3900],
  [1350, 1850, 2350, 2850, 3850],
  [1300, 1800, 2300, 2800, 3800],
  [1250, 1750, 2250, 2750, 3750],
  [1200, 1700, 2200, 2700, 3700],
  [1150, 1650, 2150, 2650, 3650],
  [1100, 1600, 2100, 2600, 3600],
  [1050, 1550, 2050, 2550, 3550],
  [1000, 1500, 2000, 2500, 3500],
  [950, 1450, 1950, 2450, 3450],
  [900, 1400, 1900, 2400, 3400],
  [850, 1350, 1850, 2350, 3350],
  [800, 1300, 1800, 2300, 3300],
  [750, 1250, 1750, 2250, 3250],
  [700, 1200, 1700, 2200, 3200],
  [650, 1150, 1650, 2150, 3150],
  [600, 1100, 1600, 2100, 3100],
  [550, 1050, 1550, 2050, 3050],
  [500, 1000, 1500, 2000, 3000],
  [450, 950, 1450, 1950, 2950],
  [400, 900, 1400, 1900, 2900],
  [350, 850, 1350, 1850, 2850],
  [300, 800, 1300, 1800, 2800],
  [250, 750, 1250, 1750, 2750],
  [200, 700, 1200, 1700, 2700],
  [150, 650, 1150, 1650, 2650],
  [100, 600, 1100, 1600, 2600],
  [50, 550, 1050, 1550, 2550],
  [0, 500, 1000, 1500, 2500]
]

theorem allPrintedPersonalRates :
    (List.range 41).map (fun row => (List.range 5).map (personalRateBps row)) = printedRates := by
  decide +kernel

theorem dependantsBeyondFour (row n : Nat) :
    personalRateBps row (n + 4) = personalRateBps row 4 := by rfl

theorem sectorWageAndVoucherDates :
    sectorMinimumBani ⟨.y2025, 0⟩ .construction = 458200 ∧
    sectorMinimumBani ⟨.y2026, 5⟩ .agricultureFood = 405000 ∧
    sectorMinimumBani ⟨.y2026, 6⟩ .agricultureFood = 432500 ∧
    sectorMinimumBani ⟨.y2026, 6⟩ .construction = 458200 ∧
    mealVoucherCapBani ⟨.y2025, 2⟩ = 4004 ∧ mealVoucherCapBani ⟨.y2025, 3⟩ = 4018 ∧
    mealVoucherCapBani ⟨.y2025, 9⟩ = 4018 ∧ mealVoucherCapBani ⟨.y2025, 10⟩ = 4500 ∧
    mealVoucherCapBani ⟨.y2026, 8⟩ = 4500 ∧ mealVoucherCapBani ⟨.y2026, 9⟩ = 4500 := by
  decide +kernel

theorem floorsAcrossAllMonths (m : Fin 12) :
    reducedFloorBani ⟨.y2025, m⟩ = 375000 ∧
    reducedFloorBani ⟨.y2026, m⟩ = (if m.val < 6 then 375000 else 412500) := by
  exact (by decide +kernel : ∀ i : Fin 12, reducedFloorBani ⟨.y2025, i⟩ = 375000 ∧
    reducedFloorBani ⟨.y2026, i⟩ = (if i.val < 6 then 375000 else 412500)) m

theorem noSliceAtSecondaryJob (p : Period) (job : Job) (gross : Rat)
    (h : job.mainJob = false) : wageSlice p job gross = 0 := by simp [wageSlice, h]

theorem noEmployeeDeductionsAtSecondaryJob (p : Period) (d : EmployeeDeductions) :
    (employeeAllowance p false d).toOption = some 0 := by rfl

theorem pitRoundsHalfDownAndDistinguishesFractionAbove :
    roundArt66HalfDownRat (pct 10 100500) = 10000 ∧
    roundArt66HalfDownRat (pct 10 100501) = 10100 ∧
    roundArt66HalfDownRat (pct 10 100499) = 10000 := by decide +kernel

private def june : Period := ⟨.y2026, 5⟩
private def july : Period := ⟨.y2026, 6⟩
private def feb : Period := ⟨.y2026, 1⟩
private def march : Period := ⟨.y2026, 2⟩
private def atMinimum (p : Period) : Job :=
  ⟨.ordinary, .fullTimeCIM, true, nationalMinimumBani p, true, ⟨20, 20, 1⟩⟩
private def regular (p : Period) : PayrollInput :=
  { job := atMinimum p, gross := { salaryAndExtrasBani := nationalMinimumBani p },
    floorFacts := { age := 35 }, personal := { residentEligibleArt59 := true } }

theorem sliceEdgesAndProration :
    wageSlice june (atMinimum june) 430000 = 30000 ∧
    wageSlice june (atMinimum june) 430001 = 0 ∧
    wageSlice july (atMinimum july) 460000 = 20000 ∧
    wageSlice july (atMinimum july) 460001 = 0 ∧
    wageSlice july { atMinimum july with time := ⟨20, 10, 1/2⟩ } 216250 = 10000 ∧
    wageSlice july { atMinimum july with noBaseReduction := false } 432500 = 0 ∧
    wageSlice july { atMinimum july with employment := .partTimeCIM } 432500 = 0 ∧
    wageSlice july { atMinimum july with employment := .fullTimePublicService } 432500 = 20000 ∧
    wageSlice july { atMinimum july with sector := .construction, basicSalaryBani := 458200 }
      458200 = 20000 := by decide +kernel

private def slipAmounts (p : Period) (i : PayrollInput) : Option (Rat × Rat × Rat × Rat × Rat × Int) :=
  (payroll p i).toOption.map fun s => (s.wageExemptBani, s.social.casEmployee,
    s.social.cassEmployee, s.social.cam, s.personalAllowanceBani, s.pitBani)

/-- Full payslips use the whole-leu social amounts posted by the employer. Both income-month
changes reach the PIT result. The exact liabilities remain available for independent checking. -/
theorem fullPayslipsJuneAndJuly :
    slipAmounts june { regular june with postedEmployeeSocialLei := some (938, 375) } =
      some (30000, 93750, 37500, 16875/2, 81000, 16300) ∧
    slipAmounts july { regular july with postedEmployeeSocialLei := some (1031, 413) } =
      some (20000, 103125, 41250, 37125/4, 86500, 18200) := by
  constructor <;> decide +kernel

theorem vouchersAndFoodExcludedOnlyWhereRequired :
    let g : GrossPay := {
      salaryAndExtrasBani := 430000
      mealVouchersBani := [4500], holidayVouchersBani := 10000, taxableFoodIndemnityBani := 20000 }
    let i := { regular june with gross := g }
    (payroll june i).toOption.map (fun s => (s.gross.sliceTestGross, s.gross.taxableGross,
      s.wageExemptBani, s.social.casEmployee, s.social.cassEmployee, s.social.cam)) =
      some (430000, 464500, 30000, 105000, 43450, 9450) := by decide +kernel

private def pt : Job := { atMinimum june with employment := .partTimeCIM, basicSalaryBani := 150000 }
private def floorCharges (p : Period) (j : Job) (f : FloorFacts) (vouchers : Nat := 0) :=
  (socialContributions p j f .normal 150000 vouchers).toOption.map fun s =>
    (s.casEmployee, s.cassEmployee, s.casFloorDifference, s.cassFloorDifference)

theorem partTimeFloorIsEmployerFunded :
    floorCharges june pt { age := 30 } = some (37500, 15000, 56250, 22500) ∧
    floorCharges july pt { age := 30 } = some (37500, 15000, 65625, 26250) ∧
    floorCharges june pt { age := 30 } 20000 = some (37500, 17000, 56250, 20500) ∧
    floorCharges june { pt with time := ⟨20, 10, 0⟩ } { age := 30 } =
      some (37500, 15000, 9375, 3750) ∧
    floorCharges june pt { age := 25, enrolled := true, evidencedStudent := true } =
      some (37500, 15000, 0, 0) := by decide +kernel

/-- Each exclusion is tested on its own. An unsupported claim carries an explicit evidence error. -/
theorem contributionFloorExceptions :
    (floorExempt june { age := 26, enrolled := true, evidencedStudent := true }).toOption = some false ∧
    (floorExempt june { age := 17, apprentice := true }).toOption = some true ∧
    (floorExempt june { age := 18, apprentice := true }).toOption = some false ∧
    (floorExempt june {
      age := 35, disabilityOrStatutoryShortDay := true
      evidencedShortDay := true }).toOption = some true ∧
    (floorExempt june { age := 67, publicOldAgePension := true, evidencedPension := true }).toOption =
      some true ∧
    (floorExempt june {
      age := 67, publicOldAgePension := true, evidencedPension := true
      serviceOrConcurrentNonintegratedPension := true }).toOption = some false ∧
    (floorExempt june {
      age := 35, contractCount := 2, cumulativeContributionBaseBani := 375000,
      evidencedMultiple := true }).toOption = some true ∧
    (floorExempt june {
      age := 35, contractCount := 2, cumulativeContributionBaseBani := 374999,
      evidencedMultiple := true }).toOption = some false ∧
    (match floorExempt june { age := 25, enrolled := true } with
      | .error .floorEvidence => true | _ => false) = true := by decide +kernel

theorem employerRatesOnActualBase :
    ((socialContributions june pt {age := 35} .deosebite 150000 0).toOption.map
      (·.casWorkingConditions)) = some 6000 ∧
    ((socialContributions june pt {age := 35} .specialeOrOther 150000 0).toOption.map
      (·.casWorkingConditions)) = some 12000 ∧
    ((socialContributions june pt {age := 35} .normal 150000 0).toOption.map
      (·.cam)) = some 3375 := by decide +kernel

private def sectorTaxes (s : Sector) : Option (Rat × Rat × Int) :=
  let i := regular june
  let j := { i.job with sector := s, basicSalaryBani := 700000 }
  (payroll june { i with job := j, gross := { salaryAndExtrasBani := 700000 } }).toOption.map
    fun x => (x.social.casEmployee, x.social.cassEmployee, x.pitBani)

theorem sectorReliefRepealed (s : Sector) : sectorTaxes s = some (175000, 70000, 45500) := by
  cases s <;> decide +kernel


private def isIssue (x : Assessment α) (expected : Issue) : Bool :=
  match x with | .error actual => actual == expected | .ok _ => false

private def childAndAdult : PersonalFacts := {
  residentEligibleArt59 := true
  children := [⟨1, 17, true, true⟩, ⟨2, 18, true, true⟩, ⟨3, 10, true, false⟩]
}

theorem personalUpperBoundAgeAndParent :
    (personalAllowance june true 25 childAndAdult 605000 400000).toOption = some 70750 ∧
    (personalAllowance june true 26 childAndAdult 605000 400000).toOption = some 10000 ∧
    (personalAllowance june true 25 childAndAdult 605001 400000).toOption = some 10000 ∧
    (personalAllowance june true 25 childAndAdult 405000 4000).toOption = some 4000 ∧
    (personalAllowance june false 25 childAndAdult 405000 400000).toOption = some 0 ∧
    isIssue (personalRow 405000 405001) .grossBracketInBani ∧
    (personalRow 405000 405100).toOption = some (some 1) ∧
    (personalRow 405000 410000).toOption = some (some 1) ∧
    (personalRow 405000 410100).toOption = some (some 2) := by decide +kernel

theorem occasionalGiftsArePerPersonPerOccasion :
    Gift.exemptBani ⟨.christmas, .employee, 30001, true, 0⟩ false = 30000 ∧
    Gift.exemptBani ⟨.christmas, .employee, 20000, true, 25000⟩ false = 5000 ∧
    Gift.exemptBani ⟨.christmas, .employee, 30000, false, 0⟩ false = 0 ∧
    Gift.exemptBani ⟨.june1, .employee, 30000, true, 0⟩ true = 0 ∧
    Gift.exemptBani ⟨.june1, .child 4 17, 35000, true, 0⟩ false = 30000 ∧
    Gift.exemptBani ⟨.june1, .child 4 18, 35000, true, 0⟩ false = 0 ∧
    Gift.exemptBani ⟨.march8, .employee, 30000, true, 0⟩ false = 0 ∧
    Gift.exemptBani ⟨.march8, .employee, 30000, true, 0⟩ true = 30000 ∧
    (classifyGross june (atMinimum june) { salaryAndExtrasBani := 400000, gifts :=
      [⟨.easter, .employee, 30001, true, 0⟩, ⟨.easter, .child 4 17, 35000, true, 0⟩] }).toOption.map
      (·.taxableGross) = some 405001 ∧
    isIssue (classifyGross june (atMinimum june) { salaryAndExtrasBani := 400000, gifts :=
      [⟨.june1, .child 4 17, 30000, true, 0⟩, ⟨.june1, .child 4 16, 30000, true, 0⟩] }) .giftTotalRepeated := by
  decide +kernel

private def allowedByKind (ordered : List Benefit) : Option (List Rat) :=
  (allocateBenefits july 100000 false false ordered).toOption.map (List.map (·.exemptBani))

theorem employerOrderAndComponentLimits :
    allowedByKind [.preferentialInterest 30000, .mobility 10000 2000] = some [30000, 3000] ∧
    allowedByKind [.mobility 10000 2000, .preferentialInterest 30000] = some [5000, 28000] ∧
    (Benefit.amountAndAdmissible july false false (.meals [9000, 0] 4500)).toOption =
      some (13500, 4500) ∧
    (Benefit.amountAndAdmissible july true false (.meals [9000, 0] 4500)).toOption =
      some (13500, 0) ∧
    (Benefit.amountAndAdmissible july false true (.tourism 30000 20000)).toOption =
      some (30000, 0) ∧
    (Benefit.amountAndAdmissible july false false (.lodging 100000 true)).toOption =
      some (100000, 86500) ∧
    isIssue (allocateBenefits july 500000 false false [.sport {}, .sport {}])
      .employerBenefitRepeated := by decide +kernel

theorem excessiveVoucherAndPostedEmployerDifferenceRejected :
    isIssue (payroll june { regular june with gross := {
      salaryAndExtrasBani := 405000, mealVouchersBani := [4501] } }) .voucherNominal ∧
    isIssue (payroll june { regular june with
      job := pt, gross := { salaryAndExtrasBani := 150000 }
      postedEmployeeSocialLei := some (938, 375) }) .invalidWithholdings := by decide +kernel

private def documented (paid : Nat) (priorEUR : Rat := 0) : AnnualClaim :=
  ⟨paid, some priorEUR, some 500, true⟩
private def purchase (payment settlement : Period) : SecuritiesPurchase := {
  debit := documented 250000 100
  feesBani := 10000
  paymentPeriod := payment
  settlementPeriod := settlement
  intermediaryArt96_1 := true
  statementComplete := true
}
private def newDeductions : EmployeeDeductions := {
  unionPaidBani := 5000
  voluntaryPension := documented 200000 390
  medical := documented 200000 390
  sport := documented 100000 90
  occupationalPension := documented 300000
  pepp := documented 300000
  securities := some (purchase march march)
}

theorem separateAnnualBudgetsAndMarchGate :
    (employeeAllowance feb true newDeductions).toOption = some 20000 ∧
    (employeeAllowance march true newDeductions).toOption = some 570000 ∧
    (securitiesAllowance march (purchase feb march)).toOption = some 0 ∧
    (securitiesAllowance march (purchase march july)).toOption = some 0 ∧
    (securitiesAllowance march { purchase march march with
      debit := documented 210000
      feesBani := 20000 }).toOption = some 190000 ∧
    isIssue (securitiesAllowance march { purchase march march with intermediaryArt96_1 := false })
      .securitiesEvidence ∧
    isIssue (annualAllowance 400 { documented 200000 with priorUsedEUR := none }) .annualLedger ∧
    isIssue (annualAllowance 400 { documented 200000 with baniPerEUR := some 0 }) .exchangeRate ∧
    (annualAllowance 400 (documented 100000 400)).toOption = some 0 := by decide +kernel

private def PrintedEndpoints (mw : Nat) (k : Fin 40) : Prop :=
  (personalRow mw (mw + k.val * 5000 + 100 : Nat)).toOption = some (some (k.val + 1)) ∧
  (personalRow mw (mw + (k.val + 1) * 5000 : Nat)).toOption = some (some (k.val + 1))

/-- The lower and upper printed endpoints of every positive-income band, for every month. -/
theorem personalBandsAtBothEndpoints (y : Year) (m : Fin 12) (k : Fin 40) :
    let mw := nationalMinimumBani ⟨y, m⟩
    (personalRow mw (mw + k.val * 5000 + 100 : Nat)).toOption = some (some (k.val + 1)) ∧
    (personalRow mw (mw + (k.val + 1) * 5000 : Nat)).toOption = some (some (k.val + 1)) := by
  change PrintedEndpoints (nationalMinimumBani ⟨y, m⟩) k
  unfold nationalMinimumBani
  cases Period.afterWageRise ⟨y, m⟩ with
  | false =>
    exact (by unfold PrintedEndpoints; decide +kernel : ∀ i, PrintedEndpoints (lei 4050) i) k
  | true =>
    exact (by unfold PrintedEndpoints; decide +kernel : ∀ i, PrintedEndpoints (lei 4325) i) k

theorem decemberNominalDueCrossesYear :
    nominalPitDue ⟨.y2025, 11⟩ false = (2026,1,25) ∧
    nominalPitDue ⟨.y2026, 9⟩ true = (2027,1,25) := by decide +kernel

theorem basicDependantIncomeAndLandBoundaries :
    let d : Dependant := ⟨1, false, true, true, true, 81000, 10000, 20000⟩
    basicDependant june d = true ∧
    basicDependant june { d with countableMonthlyIncomeBani := 81001 } = false ∧
    basicDependant june { d with hillOrPlainAgriculturalForestM2 := 10001 } = false ∧
    basicDependant june { d with mountainAgriculturalForestM2 := 20001 } = false ∧
    basicDependant june { d with ownMinorChild := true, allocatedHere := false } = true := by
  decide +kernel

theorem filingElectionsAndTreatyStay :
    salaryFiling june (.foreignThirdPartyBenefit false) = ⟨.individual,(2026,7,25),false⟩ ∧
    salaryFiling june (.missionOrRepresentation true) = ⟨.payer,(2026,7,25),false⟩ ∧
    salaryFiling june (.treatyStayExtended july) = ⟨.individual,(2026,8,25),true⟩ := by
  decide +kernel

end RoFiscal.BlindPayrollAstra
