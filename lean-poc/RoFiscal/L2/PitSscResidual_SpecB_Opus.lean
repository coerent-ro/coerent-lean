-- ABOUTME: Blind SpecB (Opus) of the residual Fiscal Code Title IV income tax nodes (Arts. 59-131) and Title V CAS, CASS and cross-border nodes (Arts. 136-220^8).
-- ABOUTME: Adds the Legea 202/2026 CEI-S/CEI-D accounts gated to 2027-01-01, SHA-256 pinned citations checked against T05/T06, boundary tests and general theorems.
import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T05
import RoFiscal.Generated.CF.T06
import RoFiscal.BatchC.Provenance

namespace RoFiscal.L2.PitSscResidual_SpecB_Opus

open RoFiscal.Core
open RoFiscal.Corpus

/-!
# Lane P: residual personal income tax and social contributions

Sources, and nothing else:
- `data/processed/fiscal_code_official.json`: consolidated Legea 227/2015, snapshot 2026-12-10.
- `data/raw/batch_c/legea_202_2026_315218.html` (pinned in `batch_c_acts.json` and in `BatchC.Provenance`):
  Legea 202/2026, Art. 1-20.

Conventions:
- Amounts are exact `Rat` lei. No intermediate value is rounded.
- Days come from `Core.Time` (`ymd`). Income years are `Int`.
- `mwJan1` is the gross minimum wage in force on 1 January of the income year (Art. 135^1 alin. (3)).
  It is always an input, because the Fiscal Code does not state its value.
- A missing or conflicting fact gives `.blocked`, never a guessed value.
- Blocker ids reuse the cited designation, e.g. `.conflict 14802 14802` for Art. 148 alin. (2).
  `2022026` stands for Legea 202/2026 and `20205xx` for its Art. 5.
-/

/-! ## 0. Money helpers and statutory rates -/

abbrev Lei := Rat

def rmin (a b : Lei) : Lei := if a ≤ b then a else b
def rmax (a b : Lei) : Lei := if a ≤ b then b else a

def lsum : List Lei → Lei
  | [] => 0
  | x :: xs => x + lsum xs

/-- Art. 64 alin. (1): 10% income tax rate. -/
def pit10 (base : Lei) : Lei := base / 10
/-- 40% flat expense quota (Art. 72 alin. (2), Art. 72^1 alin. (1)). -/
def net40 (gross : Lei) : Lei := gross * 6 / 10
/-- 30% flat expense quota (Art. 68^3 alin. (2), Art. 85 alin. (2)). -/
def net30 (gross : Lei) : Lei := gross * 7 / 10
/-- 20% flat expense quota (Art. 84 alin. (3), (7), Art. 84^1 alin. (3), (8)). -/
def net20 (gross : Lei) : Lei := gross * 8 / 10
/-- Art. 138 lit. a): 25% CAS rate. -/
def cas25 (base : Lei) : Lei := base / 4
/-- Art. 156: 10% CASS rate. -/
def cass10 (base : Lei) : Lei := base / 10

def vmap (f : α → β) : Verdict α → Verdict β
  | .value x => .value (f x)
  | .ask q y n => .ask q (vmap f y) (vmap f n)
  | .blocked b => .blocked b

/-- Last day for amounts withheld in month `m` of year `y`: the 25th of the next month
    (Arts. 68^1 alin. (4), 68^2 alin. (4), 72 alin. (5), 84 alin. (9), 84^1 alin. (6), 96^2 as added by Legea 202/2026).
    This is the nominal statutory date; rolling a weekend or holiday is CPF Art. 75 and outside this lane. -/
def due25NextMonth (y : Int) (m : Nat) : Day :=
  if 12 ≤ m then ymd (y + 1) 1 25 else ymd y (m + 1) 25

/-! ## 1. Art. 59: who the income tax reaches -/

/-- How a non-resident meets residency under art. 7 pct. 28. -/
inductive ResidencyCondition where
  | vitalInterests (declaredDay : Day)   -- lit. b): centre of vital interests, from the declared day
  | presence183 (arrivalDay : Day)       -- lit. c): over 183 days, from the day of arrival
deriving DecidableEq, Repr

/-- Art. 59 alin. (2), (2^1), (3): first day of worldwide taxation. The treaty exception of alin. (3)
    covers alin. (2) only, so it never removes the alin. (2^1) presence test. -/
def worldwideFrom (c : ResidencyCondition) (provesTreatyResidenceAbroad : Bool) : Option Day :=
  match c with
  | .vitalInterests d => if provesTreatyResidenceAbroad then none else some d
  | .presence183 d => some d

inductive TaxpayerStatus where
  | residentDomiciled                 -- alin. (1) lit. a)
  | residentFrom (firstDay : Day)     -- alin. (1) lit. b)
  | nonresidentWithPE                 -- alin. (1) lit. c)
  | nonresidentDependentInRomania     -- alin. (1) lit. d)
  | nonresidentOther                  -- alin. (1) lit. e)
deriving DecidableEq, Repr

inductive IncomeOrigin where
  | romania
  | abroad
deriving DecidableEq, Repr

/-- Art. 59 alin. (1): does the income tax reach income of this origin earned on day `d`? -/
def art59Reaches (s : TaxpayerStatus) (origin : IncomeOrigin) (d : Day)
    (attributableToRoPE isRoDependentSalary isArt58dCategory : Bool) : Bool :=
  match s with
  | .residentDomiciled => true
  | .residentFrom first => decide (first ≤ d) || origin == .romania
  | .nonresidentWithPE => origin == .romania && attributableToRoPE
  | .nonresidentDependentInRomania => origin == .romania && isRoDependentSalary
  | .nonresidentOther => origin == .romania && isArt58dCategory

/-- A resident with Romanian domicile who proves a change of residence. -/
structure ResidenceChange where
  changeDay : Day
  changeYear : Int
  newStateHasTreaty : Bool
deriving DecidableEq, Repr

/-- Art. 59 alin. (5) and (7): worldwide taxation after emigrating. To a treaty state it stops on the day of
    change; to a non-treaty state it lasts for the year of change and the next 3 calendar years. -/
def worldwideAfterEmigration (c : ResidenceChange) (incomeDay : Day) (incomeYear : Int) : Bool :=
  if c.newStateHasTreaty then decide (incomeDay < c.changeDay)
  else decide (incomeYear ≤ c.changeYear + 3)

/-- Art. 59 alin. (4), (5), (7): the departure form is filed 30 days before leaving. -/
def departureFormDue (departureDay : Day) : Day := departureDay - 30

/-- Art. 130 alin. (1): foreign income is taxed for alin. (1) lit. a) residents and for the persons of alin. (2), (2^1). -/
def art130TaxesForeignIncome (s : TaxpayerStatus) (d : Day) : Bool :=
  match s with
  | .residentDomiciled => true
  | .residentFrom first => decide (first ≤ d)
  | _ => false

/-! ## 2. Art. 62: non-taxable income (letters a) to z), 29 lettered items) -/

inductive Art62Letter where
  | a | b | c | d | e | f | g | h | i | j | k | l | m | n | o | o1 | p | q | r | s | s1 | t | t1
  | u | v | w | x | y | z
deriving DecidableEq, Repr

def art62Letters : List Art62Letter :=
  [.a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k, .l, .m, .n, .o, .o1, .p, .q, .r, .s, .s1, .t, .t1,
   .u, .v, .w, .x, .y, .z]

/-- The facts on which the conditional letters of Art. 62 turn. -/
structure Art62Facts where
  recipientEarnsSalary : Bool                 -- lit. b): only persons without salary income
  ferrousOrNonFerrousWaste : Bool             -- lit. f): metals are excluded
  insuranceAmortizationDrawGain : Bool        -- lit. g): amortization-draw gains are excluded
  specialCategoryPension : Bool               -- lit. k): war invalids, missions, service invalidity
  pensionFromContributionsPrivateOrBudget : Bool -- lit. k): the other pensions are taxable
  securitiesGoldOrRealEstateTransfer : Bool   -- lit. m): Cap. V and Cap. IX are excluded
  realEstateInheritanceOrDonation : Bool      -- lit. p): real estate goes to Art. 111 alin. (2), (3)
  reciprocity : Bool                          -- lit. q), t)
  maeConfirmed : Bool                         -- lit. s), t)
deriving DecidableEq, Repr

/-- Art. 62: is the item non-taxable under its letter, given the facts? -/
def art62NonTaxable (letter : Art62Letter) (f : Art62Facts) : Bool :=
  match letter with
  | .b => !f.recipientEarnsSalary
  | .f => !f.ferrousOrNonFerrousWaste
  | .g => !f.insuranceAmortizationDrawGain
  | .k => f.specialCategoryPension || !f.pensionFromContributionsPrivateOrBudget
  | .m => !f.securitiesGoldOrRealEstateTransfer
  | .p => !f.realEstateInheritanceOrDonation
  | .q => f.reciprocity
  | .s => f.maeConfirmed
  | .t => f.reciprocity && f.maeConfirmed
  | _ => true

/-! ## 3. Art. 63: fiducie -/

inductive FiducieEvent where
  | settlorToFiduciary                                 -- alin. (1)
  | fiduciaryRemuneration (notaryOrLawyer : Bool)      -- alin. (2)
  | administrationIncome                               -- alin. (3)
  | transferToBeneficiary (beneficiaryIsSettlor : Bool) -- alin. (4)
deriving DecidableEq, Repr

inductive FiducieTreatment where
  | notTaxable
  | adjacentIndependentIncome
  | ownCategoryRules
  | otherSourcesIncome
deriving DecidableEq, Repr

def art63Treatment : FiducieEvent → Verdict FiducieTreatment
  | .settlorToFiduciary => .value .notTaxable
  | .fiduciaryRemuneration true => .value .adjacentIndependentIncome
  | .fiduciaryRemuneration false => .blocked (.outOfScope 6302)
  | .administrationIncome => .value .ownCategoryRules
  | .transferToBeneficiary true => .value .notTaxable
  | .transferToBeneficiary false => .value .otherSourcesIncome

/-- Art. 63 alin. (3), (4): fiducie losses are definitive and never reduce taxable income. -/
def art63LossDeductible : Bool := false

/-! ## 4. Art. 64 and Art. 65: rate and taxable period -/

/-- Art. 65: the calendar year, or 1 January to the day of death when the taxpayer dies in the year. -/
def taxPeriod (year : Int) (deathDay : Option Day) : Verdict (Day × Day) :=
  match deathDay with
  | none => .value (ymd year 1 1, ymd year 12 31)
  | some dd =>
      if ymd year 1 1 ≤ dd ∧ dd ≤ ymd year 12 31 then .value (ymd year 1 1, dd)
      else .blocked (.conflict 6501 6502)

/-! ## 5. Art. 68: independent income in the real system -/

structure IndependentRealInput where
  incomeYear : Int
  grossIncome : Lei                    -- alin. (2); alin. (3) items already left out
  ordinaryDeductible : Lei             -- alin. (4), (4^1), (4^2)
  privateScholarships : Lei            -- alin. (5) lit. a): 5% of the alin. (6) base
  protocol : Lei                       -- alin. (5) lit. b): 2% of the alin. (6) base
  socialExpenses : Lei                 -- alin. (5) lit. c): 5% of the salary fund
  salaryFund : Lei
  voluntaryPension : Lei               -- alin. (5) lit. g): EUR 400
  occupationalPension : Lei            -- alin. (5) lit. g^1): EUR 400
  peppContributions : Lei              -- alin. (5) lit. g^2): EUR 400
  healthInsurance : Lei                -- alin. (5) lit. h): EUR 400
  professionalAssociationDues : Lei    -- alin. (5) lit. p): EUR 4,000
  professionalBodyContributions : Lei  -- alin. (5) lit. q): 5% of gross income
  sportSubscriptions : Lei             -- alin. (5) lit. r): EUR 100
  etfPurchases : Lei                   -- alin. (5) lit. s): EUR 400
  nonBankLoanInterestLei : Lei         -- alin. (5) lit. n), lei loans
  bnrReferenceInterestCap : Lei        -- the BNR reference-rate limit for those lei loans
  nonBankLoanInterestFx : Lei          -- alin. (5) lit. n), FX loans: limit cites repealed art. 27 alin. (7) lit. b)
  mixedUseVehicleCosts : Lei           -- alin. (7) lit. k): 50% not deductible
  ceiDContributions : Lei              -- alin. (4^3) added by Legea 202/2026 Art. 19 pct. 2
  eurRon : Lei                         -- exchange rate for the EUR limits
deriving DecidableEq, Repr

def eurCap (eur eurRon : Lei) : Lei := eur * eurRon

/-- Legea 202/2026 Art. 18 and Art. 20: the CEI rules apply from 1 January 2027. -/
def ceiEffectiveDay : Day := ymd 2027 1 1
def ceiEffectiveYear : Int := 2027

/-- Art. 68 alin. (6): deductible expenses other than private scholarships and protocol. -/
def art68OtherDeductible (i : IndependentRealInput) : Lei :=
  i.ordinaryDeductible
  + rmin i.socialExpenses (i.salaryFund * 5 / 100)
  + rmin i.voluntaryPension (eurCap 400 i.eurRon)
  + rmin i.occupationalPension (eurCap 400 i.eurRon)
  + rmin i.peppContributions (eurCap 400 i.eurRon)
  + rmin i.healthInsurance (eurCap 400 i.eurRon)
  + rmin i.professionalAssociationDues (eurCap 4000 i.eurRon)
  + rmin i.professionalBodyContributions (i.grossIncome * 5 / 100)
  + rmin i.sportSubscriptions (eurCap 100 i.eurRon)
  + rmin i.etfPurchases (eurCap 400 i.eurRon)
  + rmin i.nonBankLoanInterestLei i.bnrReferenceInterestCap
  + i.mixedUseVehicleCosts / 2
  + i.ceiDContributions

/-- Art. 68 alin. (6): the base for the scholarship and protocol limits. -/
def art68CalcBase (i : IndependentRealInput) : Lei := i.grossIncome - art68OtherDeductible i

/-- Art. 68 alin. (1): net income = gross income minus deductible expenses. -/
def art68NetIncome (i : IndependentRealInput) : Verdict Lei :=
  if 0 < i.nonBankLoanInterestFx then .blocked (.unresolvedRef 680514)
  else if 0 < i.ceiDContributions ∧ i.incomeYear < ceiEffectiveYear then .blocked (.outOfScope 2022026)
  else
    let base := art68CalcBase i
    let positiveBase := rmax base 0
    let scholarships := rmin i.privateScholarships (positiveBase * 5 / 100)
    let protocolDed := rmin i.protocol (positiveBase * 2 / 100)
    .value (base - scholarships - protocolDed)

/-! ## 6. Art. 69, 69^1, 69^2 and 73: income norms and the opt-in to the real system -/

/-- Art. 69 alin. (3): a norm may not be below 12 minimum wages in force on 1 January. -/
def normFloorOk (norm mwJan1 : Lei) : Bool := decide (12 * mwJan1 ≤ norm)

/-- Art. 69 alin. (5): the norm is reduced in proportion to the part of the year with activity. -/
def proratedNorm (norm : Lei) (activeDays yearDays : Nat) : Lei :=
  norm * (activeDays : Rat) / (yearDays : Rat)

/-- Art. 69 alin. (6): two or more norm activities add up. -/
def summedNorms (norms : List Lei) : Lei := lsum norms

/-- Art. 69 alin. (9): gross income above EUR 25,000 (annual average BNR rate) in the previous year
    moves the taxpayer to the real system from the next year. "Mai mare decat" is strict. -/
def art69_9ForcesReal (prevYearGross prevYearAvgEurRon : Lei) : Bool :=
  decide (25000 * prevYearAvgEurRon < prevYearGross)

/-- Art. 69^1 alin. (2)-(3) and Art. 73 alin. (2)-(3): the option binds for 2 consecutive years and renews
    itself, so a return to the previous system is possible only for the first year of a new 2-year period. -/
def revertYearValid (optYear revertYear : Int) : Bool :=
  decide (optYear + 2 ≤ revertYear) && decide ((revertYear - optYear) % 2 = 0)

/-- Is the real system in force in `year` because of an option exercised for `optYear`? -/
def realSystemByOption (optYear : Int) (revertYear : Option Int) (year : Int) : Verdict Bool :=
  match revertYear with
  | none => .value (decide (optYear ≤ year))
  | some r =>
      if revertYearValid optYear r then .value (decide (optYear ≤ year) && decide (year < r))
      else .blocked (.conflict 6901 6901)

inductive NetRegime where
  | incomeNorm
  | realSystem
deriving DecidableEq, Repr

structure NormRegimeInput where
  year : Int
  liberalProfession : Bool            -- Art. 69 alin. (1): norms never apply
  alsoNonNomenclatorActivity : Bool   -- Art. 69 alin. (7)
  prevYearGross : Lei
  prevYearAvgEurRon : Lei
  optedRealYear : Option Int
  revertYear : Option Int
deriving DecidableEq, Repr

def art69Regime (i : NormRegimeInput) : Verdict NetRegime :=
  if i.liberalProfession || i.alsoNonNomenclatorActivity
      || art69_9ForcesReal i.prevYearGross i.prevYearAvgEurRon then .value .realSystem
  else
    match i.optedRealYear with
    | none => .value .incomeNorm
    | some o => vmap (fun real => if real then NetRegime.realSystem else .incomeNorm)
        (realSystemByOption o i.revertYear i.year)

/-- Art. 69^2 alin. (1): 10% of the adjusted norm. -/
def art69_2Tax (adjustedNorm : Lei) : Lei := pit10 adjustedNorm

/-! ## 7. Art. 68^1 and Art. 151: sports contracts -/

/-- Art. 174 alin. (5): CASS on each payment, on the gross amount, while the year's base stays within 72 minimum wages. -/
def sportsCassBase (gross ytdBaseBefore mwJan1 : Lei) : Lei :=
  rmax 0 (rmin gross (72 * mwJan1 - ytdBaseBefore))

/-- Art. 68^1 alin. (3), (4): 10% of gross minus the CASS withheld, final. Returns (CASS, income tax). -/
def sportsWithholding (gross ytdBaseBefore mwJan1 : Lei) : Lei × Lei :=
  let cass := cass10 (sportsCassBase gross ytdBaseBefore mwJan1)
  (cass, pit10 (gross - cass))

/-- Art. 151 alin. (6): a single payer withholds CAS when the year's estimated income from it is at least 12 minimum wages. -/
def payerWithholdsCas (estimatedFromSinglePayer mwJan1 : Lei) : Bool :=
  decide (12 * mwJan1 ≤ estimatedFromSinglePayer)

/-! ## 8. Art. 68^2 and Art. 123 alin. (8): ANRP advances -/

/-- Art. 68^2 alin. (3): CEC Bank withholds 10% of gross on each payment. -/
def anrpAdvance (grossPayment : Lei) : Lei := pit10 grossPayment

/-- Art. 123 alin. (8): advances are credited against the annual tax; a negative result is a refund. -/
def annualBalanceAfterAdvances (annualTax : Lei) (advances : List Lei) : Lei := annualTax - lsum advances

/-! ## 9. Art. 68^3: accommodation services -/

/-- Art. 68^3 alin. (2), (3), (6): gross excludes the platform commission; net is 70% of gross; tax 10%, final. -/
def accommodationTax (bookedAmount platformCommission : Lei) : Lei :=
  pit10 (net30 (bookedAmount - platformCommission))

/-! ## 10. Art. 72, 72^1 and 73: intellectual property -/

inductive IpIncomeKind where
  | standard
  | heirsResaleOrPrivateCopy (collectiveManagementShare : Lei)   -- Art. 72 alin. (3), Art. 72^1 alin. (2)
deriving DecidableEq, Repr

/-- Net IP income: 60% of gross under the 40% flat quota, or gross minus the collective-management share. -/
def ipNet (k : IpIncomeKind) (gross : Lei) : Lei :=
  match k with
  | .standard => net40 gross
  | .heirsResaleOrPrivateCopy share => gross - share

/-- Art. 72 alin. (4)-(6): a payer keeping accounts withholds 10% of the net, final, unless it pays an
    association or an entity whose members pay their own tax. -/
def art72Withholding (k : IpIncomeKind) (gross : Lei) (payeeIsAssociationOrEntity : Bool) : Lei :=
  if payeeIsAssociationOrEntity then 0 else pit10 (ipNet k gross)

/-- Art. 72^1 with Art. 123 alin. (2): IP income from other payers, 10% of the net in the annual return. -/
def art72_1AnnualTax (k : IpIncomeKind) (gross : Lei) : Lei := pit10 (ipNet k gross)

/-! ## 11. Art. 84, 84^1 and 85: use of goods and short-term rooms -/

structure PrivateRentalInput where
  contractRentForYear : Lei            -- Art. 84 alin. (1), (2): the contract rent, collected or not
  landlordExpensesBorneByTenant : Lei  -- Art. 84 alin. (1), last sentence
deriving DecidableEq, Repr

def privateRentalNet (i : PrivateRentalInput) : Lei :=
  net20 (i.contractRentForYear + i.landlordExpensesBorneByTenant)

/-- Art. 84 alin. (3) with Art. 123 alin. (2). -/
def privateRentalTax (i : PrivateRentalInput) : Lei := pit10 (privateRentalNet i)

/-- Art. 84 alin. (7), (8): arenda is taxed at each payment, 10% of 80%, final. -/
def arendaWithholding (grossPayment : Lei) : Lei := pit10 (net20 grossPayment)

inductive LegalPersonRentPayment where
  | money
  | inKindOnly
  | guaranteeUsedForRent
deriving DecidableEq, Repr

/-- Art. 84^1 alin. (3)-(6), (8): a legal-person payer withholds 10% of 80% of each money payment, final;
    rent paid only in kind, or out of a guarantee, is declared by the owner (`none`). -/
def art84_1Withholding (p : LegalPersonRentPayment) (grossPayment : Lei) : Option Lei :=
  match p with
  | .money => some (pit10 (net20 grossPayment))
  | _ => none

/-- Art. 85: 1 to 7 rooms, not an Art. 68^3 operator; net is 70% of gross without the platform
    commission; tax 10%, final. -/
def art85ShortTermTax (rooms : Nat) (isArt68_3Operator : Bool) (bookedAmount platformCommission : Lei) :
    Verdict Lei :=
  if isArt68_3Operator then .blocked (.outOfScope 6803)
  else if rooms < 1 ∨ 7 < rooms then .blocked (.outOfScope 8501)
  else .value (pit10 (net30 (bookedAmount - platformCommission)))

/-! ## 12. Art. 118: annual taxable income and loss carry-forward -/

structure LossVintage where
  originYear : Int
  amount : Lei
deriving DecidableEq, Repr

/-- Art. 118 alin. (4), (5): losses are set off oldest first, only within the 5 following years, and
    together for at most `cap`. Returns the amount used and the vintages left. -/
def compensate (year : Int) (cap : Lei) : List LossVintage → Lei × List LossVintage
  | [] => (0, [])
  | v :: rest =>
      if year - 5 ≤ v.originYear ∧ v.originYear < year then
        let use := rmin v.amount cap
        let r := compensate year (cap - use) rest
        (use + r.1, ⟨v.originYear, v.amount - use⟩ :: r.2)
      else
        let r := compensate year cap rest
        (r.1, v :: r.2)

/-- Art. 118 alin. (4): the yearly cap is 70% of the same source's net income. -/
def lossCap (netIncome : Lei) : Lei := rmax 0 (netIncome * 7 / 10)

def netAfterLosses (year : Int) (netIncome : Lei) (losses : List LossVintage) : Lei :=
  netIncome - (compensate year (lossCap netIncome) losses).1

/-- Art. 118 alin. (5) lit. c): a vintage older than 5 years is a definitive loss. -/
def lossExpired (year : Int) (v : LossVintage) : Bool := decide (v.originYear < year - 5)

/-- Art. 118 alin. (2) lit. b), (2^4): CAS and CASS reduce the recalculated net, but never below zero. -/
def deductibleContributions (cas cass recalculatedNet : Lei) : Lei :=
  rmin (cas + cass) (rmax recalculatedNet 0)

def art118Taxable (recalculatedNet cas cass : Lei) : Lei :=
  recalculatedNet - deductibleContributions cas cass recalculatedNet

/-- Art. 118 alin. (6): no carry-forward for income norms in agriculture or final-tax categories. -/
def lossCarryForwardAllowed (finalTaxCategory agricultureNorm : Bool) : Bool :=
  !finalTaxCategory && !agricultureNorm

/-! ## 13. Art. 121 to Art. 123^1: bonus, return, annual tax and redirection -/

/-- Art. 121 alin. (1): from 2021, a bonus of at most 10% of the annual tax, at the rate the budget law sets. -/
def art121Bonus (year : Int) (annualTax : Lei) (budgetRateBp : Nat) : Verdict Lei :=
  if year < 2021 then .blocked (.outOfScope 12100)
  else if 1000 < budgetRateBp then .blocked (.conflict 12100 12100)
  else .value (annualTax * (budgetRateBp : Rat) / 10000)

/-- Art. 122 alin. (3): the single return is due by 25 May of the following year. -/
def d212Due (incomeYear : Int) : Day := ymd (incomeYear + 1) 5 25

/-- Art. 122 alin. (6): who need not file for income tax purposes. -/
inductive D212Exemption where
  | finalWithholding | salaries | pensions | realEstateTransfer | prizesOrGambling | exemptProsumer
deriving DecidableEq, Repr

/-- Art. 122 alin. (7): a final-withholding earner who owes CAS or CASS still files. -/
def mustFileD212 (exemptions : List D212Exemption) (hasOtherIncome owesSocialContributions : Bool) : Bool :=
  hasOtherIncome || exemptions.isEmpty || owesSocialContributions

/-- Art. 123 alin. (1): 10% of the Art. 118 net taxable income. -/
def art123AnnualTax (netTaxable : Lei) : Lei := pit10 (rmax netTaxable 0)

/-- Art. 123^1 alin. (1): up to 3.5% of the tax, given here in per mille (35 = 3.5%). -/
def ngoRedirect (tax : Lei) (permille : Nat) : Verdict Lei :=
  if 35 < permille then .blocked (.conflict 12301 12301)
  else .value (tax * (permille : Rat) / 1000)

/-- Art. 123^1 alin. (2), (9), (10): paid only to a beneficiary in the register at the payment date. -/
def ngoPaymentAllowed (inRegisterAtPayment : Bool) : Bool := inRegisterAtPayment

/-- Art. 123^1 alin. (3), (7): a request or option covers at most 2 years. -/
def ngoPeriodValid (years : Nat) : Bool := decide (1 ≤ years ∧ years ≤ 2)

/-! ## 14. Art. 124 and Art. 125: co-ownership and associations -/

/-- Art. 124: by the recorded shares, or equally when they are unknown. -/
def coOwnerShare (net : Lei) (recordedShare : Option Lei) (ownerCount : Nat) : Verdict Lei :=
  match recordedShare with
  | some s => .value (net * s)
  | none => if ownerCount = 0 then .blocked (.conflict 12400 12400) else .value (net / (ownerCount : Rat))

/-- Art. 125 alin. (4): the association return is due by the last day of February of the next year. -/
def associationReturnDue (incomeYear : Int) : Day := ymd (incomeYear + 1) 3 1 - 1

inductive AssociationPartner where
  | individualsOnly
  | withCitPayer        -- alin. (8)
  | withMicroPayer      -- alin. (9)
deriving DecidableEq, Repr

/-- Art. 125 alin. (1) lit. c), (8)-(10): when the income is distributed to the members under Title IV. -/
def distributedUnderTitleIV (p : AssociationPartner) (normOrForfeitMembers : Bool) : Bool :=
  match p with
  | .individualsOnly => !normOrForfeitMembers
  | _ => false

/-- Art. 125 alin. (5): by the contractual participation share. -/
def associationShare (net share : Lei) : Lei := net * share

/-- Art. 125 alin. (8), (9): losses of an association with a CIT or micro payer never carry forward. -/
def associationLossCarries (p : AssociationPartner) : Bool := p == .individualsOnly

/-! ## 15. Art. 126, 128, 129: non-residents -/

/-- Art. 126: a PE is taxed on the attributable income less the attributable expenses. -/
def peNetIncome (attributableIncome attributableExpenses : Lei) : Lei :=
  attributableIncome - attributableExpenses

/-- Art. 128: an EU/EEA resident gets the resident deductions with documents and when not deducted at home;
    an EEA state without an information-exchange instrument is excluded (alin. (3)). -/
def art128DeductionsAllowed (euMember eeaOnly eeaInfoExchange documents notDeductedAtHome : Bool) : Bool :=
  (euMember || (eeaOnly && eeaInfoExchange)) && documents && notDeductedAtHome

/-- Art. 129 alin. (2): other non-resident income is taxed per source, final. -/
def art129Final : Bool := true

/-! ## 16. Art. 130 and Art. 131: foreign income and relief -/

inductive TreatyMethod where
  | credit
  | exemption
deriving DecidableEq, Repr

structure ForeignIncomeItem where
  country : Nat
  incomeKind : Nat
  roTaxOnItem : Lei
  foreignTaxPaid : Lei
  treatyApplies : Bool
  paymentProven : Bool
  art61Category : Bool
  method : TreatyMethod
deriving DecidableEq, Repr

/-- Art. 131 alin. (3): all three conditions together. -/
def reliefConditions (x : ForeignIncomeItem) : Bool := x.treatyApplies && x.paymentProven && x.art61Category

/-- Art. 131 alin. (1), (4): the credit is the foreign tax paid, capped at the Romanian tax on the item. -/
def foreignTaxCredit (x : ForeignIncomeItem) : Lei :=
  if reliefConditions x && x.method == .credit then rmin x.foreignTaxPaid x.roTaxOnItem else 0

/-- Romanian tax left on one item: exemption method removes it, credit method reduces it. -/
def roTaxAfterRelief (x : ForeignIncomeItem) : Lei :=
  if reliefConditions x && x.method == .exemption then 0 else x.roTaxOnItem - foreignTaxCredit x

def keyOf (x : ForeignIncomeItem) : Nat × Nat := (x.country, x.incomeKind)

/-- Art. 131 alin. (4): the credit is computed per country and per kind of income, so each pair appears once. -/
def totalRoTaxAfterRelief (xs : List ForeignIncomeItem) : Verdict Lei :=
  let keys := xs.map keyOf
  if keys.eraseDups.length = keys.length then .value (lsum (xs.map roTaxAfterRelief))
  else .blocked (.conflict 13104 13104)

/-- Art. 130 alin. (2^1): a foreign pension is taxed at 10% on gross less the monthly non-taxable amount
    and CASS, never below zero. The monthly amount (Art. 100 alin. (1)) is an input. -/
def foreignPensionTax (annualGross monthlyNonTaxable : Lei) (months : Nat) (cass : Lei) : Lei :=
  pit10 (rmax 0 (annualGross - monthlyNonTaxable * (months : Rat) - cass))

/-! ## 17. Art. 136, 137, 150: CAS contributors and income -/

/-- Art. 136 lit. a), b): residents, and non-residents under EU coordination, except a digital nomad
    present at most 183 days in any 12 months. -/
def art136CasContributor (domicileOrResidenceInRo euCoordinationAppliesRo digitalNomad : Bool)
    (daysInRo12m : Nat) : Bool :=
  domicileOrResidenceInRo || (euCoordinationAppliesRo && !(digitalNomad && decide (daysInRo12m ≤ 183)))

inductive CasIncome where
  | salary
  | independent (prosumerUpTo27kW : Bool)
  | intellectualProperty (art72_3Kind : Bool)
  | unemploymentBenefit
  | healthIndemnity
deriving DecidableEq, Repr

/-- Art. 137 alin. (1). -/
def art137Covered : CasIncome → Bool
  | .independent prosumer => !prosumer
  | .intellectualProperty heirs => !heirs
  | _ => true

/-- Art. 150: pensioners and own-system insured are excepted for lit. b) and b^1); salary earners for lit. b^1). -/
def art150Excepted (income : CasIncome) (ownSystemOrPensioner earnsSalary : Bool) : Bool :=
  match income with
  | .independent _ => ownSystemOrPensioner
  | .intellectualProperty _ => ownSystemOrPensioner || earnsSalary
  | _ => false

/-! ## 18. Art. 148 and Art. 151: CAS on independent and IP income -/

/-- Art. 148 alin. (1)-(3): the minimum chosen base, by cumulated income. -/
def casFloor (cumulated mwJan1 : Lei) : Option Lei :=
  if cumulated < 12 * mwJan1 then none
  else if cumulated < 24 * mwJan1 then some (12 * mwJan1)
  else some (24 * mwJan1)

/-- Art. 148 alin. (2), (4) with Art. 151 alin. (1): CAS on the chosen base. Below 12 minimum wages nothing
    is due unless the taxpayer opts, and then the chosen base must reach 12 minimum wages. -/
def casAnnual (cumulated chosenBase mwJan1 : Lei) (optsBelowThreshold : Bool) : Verdict Lei :=
  match casFloor cumulated mwJan1 with
  | none =>
      if !optsBelowThreshold then .value 0
      else if chosenBase < 12 * mwJan1 then .blocked (.conflict 14804 14802)
      else .value (cas25 chosenBase)
  | some fl => if chosenBase < fl then .blocked (.conflict 14802 14802) else .value (cas25 chosenBase)

/-- Art. 151 alin. (3): the year an exception starts, the floor is one minimum wage per month up to the event,
    and nothing is due when the income for those months is below it. -/
def art151_3Due (monthsUntilEvent : Nat) (incomeForThoseMonths chosenBase mwJan1 : Lei) : Verdict Lei :=
  let fl := mwJan1 * (monthsUntilEvent : Rat)
  if incomeForThoseMonths < fl then .value 0
  else if chosenBase < fl then .blocked (.conflict 15103 15103)
  else .value (cas25 chosenBase)

/-- Art. 151 alin. (9): a payer withheld on less than 24 minimum wages, but the year reached 24; the return tops up. -/
def art151_9TopUp (withheldCas chosenBase mwJan1 : Lei) : Verdict Lei :=
  if chosenBase < 24 * mwJan1 then .blocked (.conflict 15109 15109)
  else .value (cas25 chosenBase - withheldCas)

/-! ## 19. Art. 153, 170, 174, 174^1: CASS -/

/-- Art. 153 alin. (2): a person insured for sickness and maternity in another EU/EEA/CH state, or a
    bilateral-agreement state, with proof, is not a CASS contributor. -/
def art153Contributor (inAlin1LitAtoD insuredAbroadWithProof : Bool) : Bool :=
  inAlin1LitAtoD && !insuredAbroadWithProof

structure CassIndependentInput where
  netCumulated : Lei               -- Art. 170 alin. (1): losses are not netted
  salaryIncome : Lei               -- Art. 174 alin. (7) lit. a)
  otherCategoriesCassBase : Lei    -- Art. 174 alin. (7) lit. b)
  hasPensionIncome : Bool          -- Art. 174 alin. (7) lit. c)
  prevYearExceptedOrOpted : Bool   -- Art. 174 alin. (8)
  mwJan1 : Lei
deriving DecidableEq, Repr

/-- Art. 174 alin. (7), (8): when the 6-minimum-wage top-up is not owed. -/
def art174TopUpWaived (i : CassIndependentInput) : Bool :=
  decide (6 * i.mwJan1 ≤ i.salaryIncome) || decide (6 * i.mwJan1 ≤ i.otherCategoriesCassBase)
    || i.hasPensionIncome || i.prevYearExceptedOrOpted

/-- Art. 170 alin. (1) and Art. 174 alin. (2), (6): no base for a loss or zero net; otherwise the net,
    capped at 72 minimum wages, raised to 6 minimum wages unless the top-up is waived. -/
def art174Base (i : CassIndependentInput) : Lei :=
  if i.netCumulated ≤ 0 then 0
  else
    let capped := rmin i.netCumulated (72 * i.mwJan1)
    if decide (capped < 6 * i.mwJan1) && !art174TopUpWaived i then 6 * i.mwJan1 else capped

def art174Cass (i : CassIndependentInput) : Lei := cass10 (art174Base i)

/-- Art. 174 alin. (9): with an Art. 180 option in the same year, the year's total is the larger of the
    Art. 170 base and 6 minimum wages. -/
def art174CassWithOption (i : CassIndependentInput) : Lei := cass10 (rmax (art174Base i) (6 * i.mwJan1))

/-- Art. 170 alin. (3): lit. c)-h) income, bands of 6, 12 and 24 minimum wages. -/
def art170_3Base (cumulated mwJan1 : Lei) : Lei :=
  if cumulated < 6 * mwJan1 then 0
  else if cumulated < 12 * mwJan1 then 6 * mwJan1
  else if cumulated < 24 * mwJan1 then 12 * mwJan1
  else 24 * mwJan1

/-- Art. 174^1 alin. (1). -/
def art174_1Cass (cumulated mwJan1 : Lei) : Lei := cass10 (art170_3Base cumulated mwJan1)

/-- Art. 174^1 alin. (3): a single payer withholds CASS when its estimated net is at least 6 minimum wages. -/
def payerWithholdsCass (estimatedNet mwJan1 : Lei) : Bool := decide (6 * mwJan1 ≤ estimatedNet)

/-! ## 20. Art. 180 and Art. 182^1: optional CASS -/

inductive Art180Category where
  | startsIndependentOrPriorLoss (sportsContract : Bool)   -- alin. (1) lit. a)
  | earnsCtoH                                               -- lit. b)
  | noIncomeNotExcepted (excepted154 : Bool)                -- lit. c)
  | incomeWithoutCass                                       -- lit. d)
deriving DecidableEq, Repr

def art180Eligible : Art180Category → Bool
  | .startsIndependentOrPriorLoss sports => !sports
  | .earnsCtoH => true
  | .noIncomeNotExcepted excepted => !excepted
  | .incomeWithoutCass => true

/-- Art. 180 alin. (2): 10% of 6 minimum wages in force on 1 January. -/
def art180Contribution (mwJan1 : Lei) : Lei := cass10 (6 * mwJan1)

/-- Art. 182^1 alin. (2): the same amount for each dependant. -/
def dependantsCass (dependants : Nat) (mwJan1 : Lei) : Lei := (dependants : Rat) * art180Contribution mwJan1

/-- Art. 182^1 alin. (4): 25% on filing, 75% by 25 May of the next year. -/
def dependantsInstalments (dependants : Nat) (mwJan1 : Lei) : Lei × Lei :=
  let due := dependantsCass dependants mwJan1
  (due / 4, due * 3 / 4)

def dependantsSecondInstalmentDue (optionYear : Int) : Day := ymd (optionYear + 1) 5 25

/-! ## 21. Art. 216 and Art. 218: EU/EEA/CH cross-border income -/

inductive SscKind where
  | cas
  | cass
  | cam
deriving DecidableEq, Repr

inductive CrossBorderCase where
  | salaryRoAndAbroad            -- alin. (2)
  | independentRoAndAbroad       -- alin. (3)
  | salaryRoIndependentAbroad    -- alin. (4)
deriving DecidableEq, Repr

/-- Art. 216 with Art. 2 alin. (2): the contributions owed on the income earned abroad, when the competent
    authorities find that Romanian legislation applies. -/
def art216ForeignContributions (romanianLegislationApplies : Bool) (c : CrossBorderCase) : List SscKind :=
  if !romanianLegislationApplies then []
  else match c with
    | .salaryRoAndAbroad => [.cas, .cass, .cam]
    | _ => [.cas, .cass]

inductive Art218BaseRules where
  | salaryRules139_157_220_4
  | independentRules148_170
deriving DecidableEq, Repr

/-- Art. 218: the base follows the rules for the kind of income earned abroad. -/
def art218Base : CrossBorderCase → Art218BaseRules
  | .salaryRoAndAbroad => .salaryRules139_157_220_4
  | _ => .independentRules148_170

/-! ## 22. Art. 220^8: transitional rules -/

/-- Art. 220^8 alin. (4): pensioners owe no CASS on pension income earned from 1 January 2028. -/
def pensionCassExempt (incomeDay : Day) : Bool := decide (ymd 2028 1 1 ≤ incomeDay)

/-- Art. 220^8 alin. (2), (3): payment term of an Art. 180 option. 2024 options keep the 2024 rules
    (not in the corpus); options up to 31 July 2025 pay by 25 May 2026; later ones are outside this rule. -/
def art180OptionPaymentDue (optionDay : Day) : Verdict (Option Day) :=
  if optionDay < ymd 2025 1 1 then .blocked (.missing [.historicalText 180 2])
  else if optionDay ≤ ymd 2025 7 31 then .value (some (ymd 2026 5 25))
  else .value none

/-- Art. 220^8 alin. (1), (5)-(7): which years keep the rules in force when the income was earned. -/
def realizationRulesApply (incomeYear : Int) (touristRentalOrIndependentCass : Bool) : Bool :=
  incomeYear == 2024 || (incomeYear == 2025 && touristRentalOrIndependentCass)

/-! ## 23. Legea 202/2026: CEI-S and CEI-D accounts, from 1 January 2027 -/

inductive CeiType where
  | exemptS       -- Art. 3 alin. (1) lit. a)
  | deductibleD   -- Art. 3 alin. (1) lit. b)
deriving DecidableEq, Repr

structure CeiWithdrawal where
  accountType : CeiType
  withdrawalDay : Day
  amount : Lei
  pensionOpenedOrAge65 : Bool          -- Art. 5 alin. (3)
  administratorRoResidentOrPE : Bool   -- Fiscal Code Art. 92 lit. c) and Art. 130 alin. (3^2), as added
deriving DecidableEq, Repr

/-- Tax on a CEI withdrawal. CEI-S: exempt (Art. 60 pct. 6^1). CEI-D: 10%, final, withheld (Art. 96^2).
    Through an administrator without residence or a PE in Romania the withdrawal is exempt (Art. 130 alin. (3^2)).
    Before 2027-01-01 the regime does not exist; before a pension opens or age 65, withdrawal is not allowed. -/
def ceiWithdrawalTax (w : CeiWithdrawal) : Verdict Lei :=
  if w.withdrawalDay < ceiEffectiveDay then .blocked (.outOfScope 2022026)
  else if !w.pensionOpenedOrAge65 then .blocked (.conflict 2020503 2020503)
  else if !w.administratorRoResidentOrPE then .value 0
  else
    match w.accountType with
    | .exemptS => .value 0
    | .deductibleD => .value (pit10 w.amount)

/-- Legea 202/2026 Art. 3 alin. (1) lit. a) and Art. 19 pct. 17 (Art. 155 alin. (1) lit. g) now reads
    Art. 91 lit. a)-e)): no CEI withdrawal enters the CASS base. -/
def ceiWithdrawalInCassBase (d : Day) : Verdict Bool :=
  if d < ceiEffectiveDay then .blocked (.outOfScope 2022026) else .value false

/-- Art. 93 alin. (1) lit. e) and alin. (2) lit. n), as added: income during holding and transfers between
    same-type accounts are not taxed, except through a foreign administrator without a Romanian PE (Art. 130 alin. (3^2)). -/
def ceiHoldingIncomeTaxed (d : Day) (administratorRoResidentOrPE : Bool) : Verdict Bool :=
  if d < ceiEffectiveDay then .blocked (.outOfScope 2022026) else .value (!administratorRoResidentOrPE)

inductive CeiContributor where
  | holderSelfEmployedRealSystem   -- Art. 8 alin. (1) lit. a), Fiscal Code Art. 68 alin. (4^3)
  | holderFromBaseSalary           -- lit. b), Fiscal Code Art. 78 alin. (2) lit. a) pct. (vii)
  | employerAtBaseFunction         -- lit. c), Fiscal Code Art. 76 alin. (4^1) lit. k)
deriving DecidableEq, Repr

/-- Legea 202/2026 Art. 3, 5 alin. (2), 8 alin. (1): a contribution is allowed from 2027, only before a
    pension opens or age 65; an employer may pay only into CEI-D. -/
def ceiContributionAllowed (t : CeiType) (c : CeiContributor) (d : Day) (pensionOpenedOrAge65 : Bool) :
    Verdict Bool :=
  if d < ceiEffectiveDay then .blocked (.outOfScope 2022026)
  else if pensionOpenedOrAge65 then .value false
  else match t, c with
    | .exemptS, .employerAtBaseFunction => .value false
    | _, _ => .value true

/-- Art. 68 alin. (4^3): self-employed CEI-D contributions are deductible in full (no limit is stated). -/
def ceiDDeductibleForSelfEmployed (contribution : Lei) (incomeYear : Int) : Verdict Lei :=
  if incomeYear < ceiEffectiveYear then .blocked (.outOfScope 2022026) else .value contribution

/-! ## 24. Boundary and worked-example tests (minimum wage 4,050 lei as a test input) -/

def mwTest : Lei := 4050

theorem emigration_non_treaty_three_more_years :
    worldwideAfterEmigration ⟨ymd 2026 3 1, 2026, false⟩ (ymd 2029 12 31) 2029 = true ∧
    worldwideAfterEmigration ⟨ymd 2026 3 1, 2026, false⟩ (ymd 2030 1 1) 2030 = false ∧
    worldwideAfterEmigration ⟨ymd 2026 3 1, 2026, true⟩ (ymd 2026 2 28) 2026 = true ∧
    worldwideAfterEmigration ⟨ymd 2026 3 1, 2026, true⟩ (ymd 2026 3 1) 2026 = false ∧
    departureFormDue (ymd 2026 3 1) = ymd 2026 1 30 := by decide +kernel

theorem residency_start_treaty_exception_only_for_vital_interests :
    worldwideFrom (.vitalInterests (ymd 2026 5 4)) true = none ∧
    worldwideFrom (.vitalInterests (ymd 2026 5 4)) false = some (ymd 2026 5 4) ∧
    worldwideFrom (.presence183 (ymd 2026 1 10)) true = some (ymd 2026 1 10) ∧
    art59Reaches (.residentFrom (ymd 2026 7 1)) .abroad (ymd 2026 6 30) false false false = false ∧
    art59Reaches (.residentFrom (ymd 2026 7 1)) .abroad (ymd 2026 7 1) false false false = true ∧
    art59Reaches .nonresidentWithPE .romania (ymd 2026 7 1) false false false = false ∧
    art130TaxesForeignIncome .nonresidentOther (ymd 2026 7 1) = false := by decide +kernel

def factsAllClear : Art62Facts := ⟨false, false, false, false, false, false, false, true, true⟩

theorem art62_catalogue :
    art62Letters.length = 29 ∧
    art62Letters.all (fun letter => art62NonTaxable letter factsAllClear) = true ∧
    art62NonTaxable .b { factsAllClear with recipientEarnsSalary := true } = false ∧
    art62NonTaxable .k { factsAllClear with pensionFromContributionsPrivateOrBudget := true } = false ∧
    art62NonTaxable .k { factsAllClear with pensionFromContributionsPrivateOrBudget := true,
                                            specialCategoryPension := true } = true ∧
    art62NonTaxable .p { factsAllClear with realEstateInheritanceOrDonation := true } = false ∧
    art62NonTaxable .t { factsAllClear with maeConfirmed := false } = false := by decide +kernel

theorem fiducie_and_period :
    art63Treatment (.transferToBeneficiary true) = .value .notTaxable ∧
    art63Treatment (.transferToBeneficiary false) = .value .otherSourcesIncome ∧
    art63Treatment (.fiduciaryRemuneration false) = .blocked (.outOfScope 6302) ∧
    art63LossDeductible = false ∧
    taxPeriod 2026 (some (ymd 2026 4 10)) = .value (ymd 2026 1 1, ymd 2026 4 10) ∧
    taxPeriod 2026 (some (ymd 2027 1 1)) = .blocked (.conflict 6501 6502) ∧
    taxPeriod 2026 none = .value (ymd 2026 1 1, ymd 2026 12 31) := by decide +kernel

/-- PFA, 2026: 200,000 gross, 60,000 ordinary expenses, 3,000 scholarships, 5,000 protocol,
    3,000 voluntary pension (cap 400 EUR at 5 = 2,000), 10,000 mixed-use vehicle costs (5,000 deductible).
    Other deductible 67,000; base 133,000; scholarships cap 6,650 (all 3,000); protocol cap 2,660; net 127,340. -/
def pfa2026 : IndependentRealInput :=
  ⟨2026, 200000, 60000, 3000, 5000, 0, 0, 3000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000, 0, 5⟩

theorem art68_worked_example :
    art68CalcBase pfa2026 = 133000 ∧
    art68NetIncome pfa2026 = .value 127340 ∧
    art68NetIncome { pfa2026 with nonBankLoanInterestFx := 1 } = .blocked (.unresolvedRef 680514) ∧
    art68NetIncome { pfa2026 with ceiDContributions := 1000 } = .blocked (.outOfScope 2022026) ∧
    art68NetIncome { pfa2026 with incomeYear := 2027, ceiDContributions := 1000 } = .value 126360 := by
  decide +kernel

theorem norms_floor_and_25k_switch :
    normFloorOk 48600 mwTest = true ∧
    normFloorOk ((4859999 : Rat) / 100) mwTest = false ∧
    proratedNorm 48600 73 365 = 9720 ∧
    art69_9ForcesReal 122500 ((49 : Rat) / 10) = false ∧
    art69_9ForcesReal ((12250001 : Rat) / 100) ((49 : Rat) / 10) = true ∧
    art69_2Tax 48600 = 4860 := by decide +kernel

def normInput (opt : Option Int) (rev : Option Int) (year : Int) : NormRegimeInput :=
  ⟨year, false, false, 0, 5, opt, rev⟩

theorem opt_in_two_year_lock :
    realSystemByOption 2025 (some 2026) 2026 = .blocked (.conflict 6901 6901) ∧
    realSystemByOption 2025 (some 2027) 2026 = .value true ∧
    realSystemByOption 2025 (some 2027) 2027 = .value false ∧
    realSystemByOption 2025 (some 2028) 2028 = .blocked (.conflict 6901 6901) ∧
    realSystemByOption 2025 (some 2029) 2028 = .value true ∧
    art69Regime (normInput (some 2025) none 2024) = .value .incomeNorm ∧
    art69Regime (normInput (some 2025) none 2031) = .value .realSystem ∧
    art69Regime { normInput none none 2026 with liberalProfession := true } = .value .realSystem := by
  decide +kernel

theorem sports_and_anrp :
    sportsWithholding 10000 0 mwTest = (1000, 900) ∧
    sportsWithholding 10000 291000 mwTest = (60, (9940 : Rat) / 10) ∧
    sportsWithholding 10000 291600 mwTest = (0, 1000) ∧
    payerWithholdsCas 48600 mwTest = true ∧
    payerWithholdsCas ((4859999 : Rat) / 100) mwTest = false ∧
    due25NextMonth 2026 12 = ymd 2027 1 25 ∧
    anrpAdvance 50000 = 5000 ∧
    annualBalanceAfterAdvances 4000 [5000] = -1000 := by decide +kernel

theorem accommodation_ip_rental :
    accommodationTax 10000 1500 = 595 ∧
    art72Withholding .standard 10000 false = 600 ∧
    art72Withholding (.heirsResaleOrPrivateCopy 2000) 10000 false = 800 ∧
    art72Withholding .standard 10000 true = 0 ∧
    art72_1AnnualTax .standard 10000 = 600 ∧
    privateRentalTax ⟨12000, 500⟩ = 1000 ∧
    arendaWithholding 5000 = 400 ∧
    art84_1Withholding .money 5000 = some 400 ∧
    art84_1Withholding .inKindOnly 5000 = none ∧
    art85ShortTermTax 7 false 20000 2000 = .value 1260 ∧
    art85ShortTermTax 8 false 20000 2000 = .blocked (.outOfScope 8501) ∧
    art85ShortTermTax 0 false 20000 2000 = .blocked (.outOfScope 8501) ∧
    art85ShortTermTax 3 true 20000 2000 = .blocked (.outOfScope 6803) := by decide +kernel

def vintages : List LossVintage := [⟨2020, 5000⟩, ⟨2021, 4000⟩, ⟨2023, 6000⟩]

theorem loss_carry_forward :
    compensate 2026 7000 vintages = (7000, [⟨2020, 5000⟩, ⟨2021, 0⟩, ⟨2023, 3000⟩]) ∧
    netAfterLosses 2026 10000 vintages = 3000 ∧
    netAfterLosses 2026 (-500) vintages = -500 ∧
    lossExpired 2026 ⟨2020, 5000⟩ = true ∧
    lossExpired 2026 ⟨2021, 5000⟩ = false ∧
    art118Taxable 10000 12150 2430 = 0 ∧
    art118Taxable 100000 12150 2430 = 85420 ∧
    lossCarryForwardAllowed true false = false := by decide +kernel

theorem annual_tax_bonus_redirection :
    art121Bonus 2020 1000 500 = .blocked (.outOfScope 12100) ∧
    art121Bonus 2026 1000 1000 = .value 100 ∧
    art121Bonus 2026 1000 1001 = .blocked (.conflict 12100 12100) ∧
    d212Due 2026 = ymd 2027 5 25 ∧
    mustFileD212 [.finalWithholding] false true = true ∧
    mustFileD212 [.finalWithholding] false false = false ∧
    art123AnnualTax 85420 = 8542 ∧
    ngoRedirect 10000 35 = .value 350 ∧
    ngoRedirect 10000 36 = .blocked (.conflict 12301 12301) ∧
    ngoPeriodValid 3 = false := by decide +kernel

theorem coownership_associations_nonresidents :
    coOwnerShare 9000 (some ((1 : Rat) / 4)) 3 = .value 2250 ∧
    coOwnerShare 9000 none 3 = .value 3000 ∧
    coOwnerShare 9000 none 0 = .blocked (.conflict 12400 12400) ∧
    associationReturnDue 2027 = ymd 2028 2 29 ∧
    associationReturnDue 2026 = ymd 2027 2 28 ∧
    distributedUnderTitleIV .individualsOnly true = false ∧
    distributedUnderTitleIV .withCitPayer false = false ∧
    associationLossCarries .withMicroPayer = false ∧
    art128DeductionsAllowed false true false true true = false ∧
    art128DeductionsAllowed true false false true true = true ∧
    art128DeductionsAllowed true false false true false = false := by decide +kernel

def itemCredit : ForeignIncomeItem := ⟨1, 1, 1000, 1500, true, true, true, .credit⟩

theorem foreign_relief :
    foreignTaxCredit itemCredit = 1000 ∧
    roTaxAfterRelief itemCredit = 0 ∧
    roTaxAfterRelief { itemCredit with foreignTaxPaid := 300 } = 700 ∧
    roTaxAfterRelief { itemCredit with paymentProven := false } = 1000 ∧
    roTaxAfterRelief { itemCredit with method := .exemption } = 0 ∧
    totalRoTaxAfterRelief [itemCredit, { itemCredit with country := 2, foreignTaxPaid := 200 }] = .value 800 ∧
    totalRoTaxAfterRelief [itemCredit, itemCredit] = .blocked (.conflict 13104 13104) ∧
    foreignPensionTax 60000 3000 12 0 = 2400 ∧
    foreignPensionTax 30000 3000 12 0 = 0 := by decide +kernel

theorem cas_contributors_and_exceptions :
    art136CasContributor false true true 183 = false ∧
    art136CasContributor false true true 184 = true ∧
    art137Covered (.independent true) = false ∧
    art137Covered (.intellectualProperty true) = false ∧
    art150Excepted (.intellectualProperty false) false true = true ∧
    art150Excepted (.independent false) false true = false := by decide +kernel

theorem cas_thresholds :
    casFloor ((4859999 : Rat) / 100) mwTest = none ∧
    casFloor 48600 mwTest = some 48600 ∧
    casFloor ((9719999 : Rat) / 100) mwTest = some 48600 ∧
    casFloor 97200 mwTest = some 97200 ∧
    casAnnual 60000 48600 mwTest false = .value 12150 ∧
    casAnnual 100000 48600 mwTest false = .blocked (.conflict 14802 14802) ∧
    casAnnual 100000 97200 mwTest false = .value 24300 ∧
    casAnnual 30000 0 mwTest false = .value 0 ∧
    casAnnual 30000 40000 mwTest true = .blocked (.conflict 14804 14802) ∧
    art151_3Due 5 15000 20250 mwTest = .value 0 ∧
    art151_3Due 5 30000 20250 mwTest = .value ((20250 : Rat) / 4) ∧
    art151_9TopUp 12150 97200 mwTest = .value 12150 := by decide +kernel

def cassBase (net : Lei) : CassIndependentInput := ⟨net, 0, 0, false, false, mwTest⟩

theorem cass_independent :
    art174Cass (cassBase 10000) = 2430 ∧
    art174Cass { cassBase 10000 with salaryIncome := 24300 } = 1000 ∧
    art174Cass { cassBase 10000 with hasPensionIncome := true } = 1000 ∧
    art174Cass (cassBase 300000) = 29160 ∧
    art174Cass (cassBase 0) = 0 ∧
    art174Cass (cassBase (-5000)) = 0 ∧
    art174CassWithOption (cassBase 0) = 2430 ∧
    art174CassWithOption (cassBase 50000) = 5000 ∧
    art174_1Cass ((2429999 : Rat) / 100) mwTest = 0 ∧
    art174_1Cass 24300 mwTest = 2430 ∧
    art174_1Cass 48600 mwTest = 4860 ∧
    art174_1Cass 97200 mwTest = 9720 ∧
    payerWithholdsCass 24300 mwTest = true := by decide +kernel

theorem optional_and_dependants :
    art180Contribution mwTest = 2430 ∧
    art180Eligible (.startsIndependentOrPriorLoss true) = false ∧
    art180Eligible (.noIncomeNotExcepted true) = false ∧
    dependantsCass 2 mwTest = 4860 ∧
    dependantsInstalments 2 mwTest = (1215, 3645) ∧
    dependantsSecondInstalmentDue 2026 = ymd 2027 5 25 := by decide +kernel

theorem cross_border_and_transitional :
    art216ForeignContributions true .salaryRoAndAbroad = [.cas, .cass, .cam] ∧
    art216ForeignContributions true .salaryRoIndependentAbroad = [.cas, .cass] ∧
    art216ForeignContributions false .salaryRoAndAbroad = [] ∧
    art218Base .independentRoAndAbroad = .independentRules148_170 ∧
    pensionCassExempt (ymd 2027 12 31) = false ∧
    pensionCassExempt (ymd 2028 1 1) = true ∧
    art180OptionPaymentDue (ymd 2025 7 31) = .value (some (ymd 2026 5 25)) ∧
    art180OptionPaymentDue (ymd 2025 8 1) = .value none ∧
    art180OptionPaymentDue (ymd 2024 6 1) = .blocked (.missing [.historicalText 180 2]) ∧
    realizationRulesApply 2025 true = true ∧
    realizationRulesApply 2026 true = false := by decide +kernel

def ceiD : CeiWithdrawal := ⟨.deductibleD, ymd 2027 1 1, 10000, true, true⟩

theorem cei_accounts_gated_to_2027 :
    ceiWithdrawalTax { ceiD with withdrawalDay := ymd 2026 12 31 } = .blocked (.outOfScope 2022026) ∧
    ceiWithdrawalTax ceiD = .value 1000 ∧
    ceiWithdrawalTax { ceiD with accountType := .exemptS } = .value 0 ∧
    ceiWithdrawalTax { ceiD with pensionOpenedOrAge65 := false } = .blocked (.conflict 2020503 2020503) ∧
    ceiWithdrawalTax { ceiD with administratorRoResidentOrPE := false } = .value 0 ∧
    ceiWithdrawalInCassBase (ymd 2027 1 1) = .value false ∧
    ceiWithdrawalInCassBase (ymd 2026 12 31) = .blocked (.outOfScope 2022026) ∧
    ceiHoldingIncomeTaxed (ymd 2027 6 1) false = .value true ∧
    ceiContributionAllowed .exemptS .employerAtBaseFunction (ymd 2027 2 1) false = .value false ∧
    ceiContributionAllowed .deductibleD .employerAtBaseFunction (ymd 2027 2 1) false = .value true ∧
    ceiContributionAllowed .deductibleD .holderFromBaseSalary (ymd 2027 2 1) true = .value false ∧
    ceiDDeductibleForSelfEmployed 5000 2026 = .blocked (.outOfScope 2022026) := by decide +kernel

/-! ## 25. General theorems -/

theorem pit10_le (x : Lei) (h : 0 ≤ x) : pit10 x ≤ x := by unfold pit10; grind

theorem forfeit_nets_le_gross (g : Lei) (h : 0 ≤ g) :
    net20 g ≤ g ∧ net30 g ≤ g ∧ net40 g ≤ g ∧ net40 g ≤ net30 g ∧ net30 g ≤ net20 g := by
  unfold net20 net30 net40; grind

theorem rmin_le_right (a b : Lei) : rmin a b ≤ b := by unfold rmin; split <;> grind
theorem rmin_le_left (a b : Lei) : rmin a b ≤ a := by unfold rmin; split <;> grind

/-- Art. 118 alin. (4): the losses used in a year never exceed the cap. -/
theorem compensate_used_le_cap (year : Int) (vs : List LossVintage) :
    ∀ cap : Lei, 0 ≤ cap → (compensate year cap vs).1 ≤ cap := by
  induction vs with
  | nil => intro cap h; simp [compensate]; exact h
  | cons v rest ih =>
      intro cap h
      simp only [compensate]
      split
      · have hu : rmin v.amount cap ≤ cap := rmin_le_right _ _
        have hr := ih (cap - rmin v.amount cap) (by grind)
        grind
      · exact ih cap h

/-- Art. 131 alin. (4): a credit never exceeds the Romanian tax on the item. -/
theorem credit_le_ro_tax (x : ForeignIncomeItem) (h : 0 ≤ x.roTaxOnItem) : foreignTaxCredit x ≤ x.roTaxOnItem := by
  unfold foreignTaxCredit
  split
  · exact rmin_le_right _ _
  · exact h

/-- Art. 131: relief never raises the Romanian tax on an item. -/
theorem relief_le_ro_tax (x : ForeignIncomeItem) (h : 0 ≤ x.foreignTaxPaid) (h2 : 0 ≤ x.roTaxOnItem) :
    roTaxAfterRelief x ≤ x.roTaxOnItem := by
  unfold roTaxAfterRelief foreignTaxCredit rmin
  split
  · exact h2
  · split
    · split <;> grind
    · grind

/-- Art. 170 alin. (1): the independent-income CASS base never exceeds 72 minimum wages. -/
theorem art174Base_le_72 (i : CassIndependentInput) (h : 0 ≤ i.mwJan1) : art174Base i ≤ 72 * i.mwJan1 := by
  unfold art174Base
  split
  · grind
  · have hc := rmin_le_right i.netCumulated (72 * i.mwJan1)
    dsimp only
    split <;> grind

/-- Art. 174 alin. (2): a loss or zero net income gives no CASS base. -/
theorem art174Base_nonpositive (i : CassIndependentInput) (h : i.netCumulated ≤ 0) : art174Base i = 0 := by
  unfold art174Base
  simp [h]

/-- Art. 123^1 alin. (1): the redirected amount never exceeds 3.5% of the tax. -/
theorem ngoRedirect_le (tax : Lei) (permille : Nat) (h : 0 ≤ tax) (v : Lei)
    (hv : ngoRedirect tax permille = .value v) : v ≤ tax * 35 / 1000 := by
  unfold ngoRedirect at hv
  split at hv
  · cases hv
  · have hp : permille ≤ 35 := by omega
    have hq : (permille : Rat) ≤ 35 := by exact_mod_cast hp
    cases hv
    have hm : tax * (permille : Rat) ≤ tax * 35 := Rat.mul_le_mul_of_nonneg_left hq h
    grind

/-- Art. 85 alin. (1): more than 7 rooms is never taxed under Art. 85. -/
theorem art85_rooms_gate (rooms : Nat) (h : 7 < rooms) (b c : Lei) :
    art85ShortTermTax rooms false b c = .blocked (.outOfScope 8501) := by
  unfold art85ShortTermTax
  simp [h]

/-- Art. 69^1 alin. (2): a valid return never cuts into the first 2 years. -/
theorem option_binds_two_years (o r : Int) (h : revertYearValid o r = true) :
    realSystemByOption o (some r) o = .value true ∧ realSystemByOption o (some r) (o + 1) = .value true := by
  have hr : o + 2 ≤ r := by
    simp only [revertYearValid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  simp only [realSystemByOption, h, ↓reduceIte]
  constructor
  · simp only [Verdict.value.injEq, Bool.and_eq_true, decide_eq_true_eq]; omega
  · simp only [Verdict.value.injEq, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- Art. 59 alin. (7): emigration to a non-treaty state keeps exactly the year of change and the next 3. -/
theorem non_treaty_emigration_window (d x : Day) (y : Int) :
    worldwideAfterEmigration ⟨d, y, false⟩ x (y + 3) = true ∧
    worldwideAfterEmigration ⟨d, y, false⟩ x (y + 4) = false := by
  simp only [worldwideAfterEmigration]
  constructor <;> simp <;> omega

/-- Legea 202/2026 Art. 20: no CEI withdrawal has a tax result before 1 January 2027. -/
theorem cei_blocked_before_2027 (w : CeiWithdrawal) (h : w.withdrawalDay < ceiEffectiveDay) :
    ceiWithdrawalTax w = .blocked (.outOfScope 2022026) := by
  unfold ceiWithdrawalTax
  simp [h]

/-- Art. 148 alin. (1): below 12 minimum wages there is no mandatory CAS floor. -/
theorem casFloor_none_below (c mw : Lei) (h : c < 12 * mw) : casFloor c mw = none := by
  unfold casFloor
  simp [h]

/-! ## 26. Provenance: SHA-256 citations against the generated corpus -/

/-- A cite is fresh when its article (and paragraph, if any) is in force and its normalized-text digest matches. -/
def fresh (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      !a.repealed &&
        (if c.para == 0 then a.textSha == c.textSha
         else
           match a.paras.find c.para with
           | none => false
           | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha)

/-- Title IV lane provisions (Arts. 59-131), one cite per in-force paragraph. -/
def laneT05 : List Cite := [
  ⟨5900, 100, 0xc86c7ac11db2cfb7e3b68ea36b7ddf84de0d8d3e8496011b60ee44ca507bef29⟩,
  ⟨5900, 200, 0xdfd1700d9a93cb581a86ab59b9e38a0d13f1ab7d779de76320d9b59a772970fa⟩,
  ⟨5900, 201, 0x173bc54a27733caed2f550db76b02c23328b69ba5b8ed3d1a12b83e50f3c9a53⟩,
  ⟨5900, 300, 0xeea3de68d176e32e3ae41dc3bb2ad446eed3776fd1403628738cd1f4489b1dee⟩,
  ⟨5900, 400, 0x3486ff0b1012eb7d197fcfd778a58e90400128996dad7ab936c6c558f3b82851⟩,
  ⟨5900, 500, 0x17de3780eec044d20647e6906a18b7fb4eeff739a660d81f807b5ac5ae42d7c8⟩,
  ⟨5900, 600, 0x7381e68f9a08a14ec2a9fad5e5febd60373defad139d7ea3795e6dec53f449c8⟩,
  ⟨5900, 700, 0x9a0974306103958a1598576dd8601e9f86553305a04793079376d1516d684f03⟩,
  ⟨6200, 0, 0xae736f539bd8e83ddec9e701feb1a52dd131fdb575d91dfd7410a460091dc37d⟩,
  ⟨6300, 100, 0x5f2899d71d955c91fac11585cb23f9c90100c80d6b6faa9f67c8edb622d57121⟩,
  ⟨6300, 200, 0xe27643974964934096ddbf691445b137732b6ab52af62f49a102c5cc7e6601c1⟩,
  ⟨6300, 300, 0x82c88de734d630c999f85dace6c7166f94c2e4e5529984ba186aa6c6c838f019⟩,
  ⟨6300, 400, 0x07ea0c7c7f32e1db206bb41afee4e010a802cccef4c74fc3a04d6259b607e4f4⟩,
  ⟨6400, 100, 0xc608a857bd46fcf2688c272affcbb390ca997a4db1c384f1414ff89e023b9bde⟩,
  ⟨6400, 200, 0x76902e36c8cc8fb70e4754beb799b67fd6853a52b5165e8d5b022e9a5f055230⟩,
  ⟨6500, 100, 0xae188086594d31e9aa7bc0198a5d912d3dfd71036edabd07d261a14d1132edc2⟩,
  ⟨6500, 200, 0x089ad592863aa858ef2d5eb39837c4632ef70752085e41b85d507b60fbdc81d5⟩,
  ⟨6800, 100, 0x7dc12a92f9460237a78c5ad310c974c0e46b5ab84fb3f940976d2af27a59efb7⟩,
  ⟨6800, 200, 0x37cf175c04f8defc315412a14c106b0325afc34526366121fa36b3359fdc87d0⟩,
  ⟨6800, 300, 0xaf9920c15d64416bd11151a612b343411b0fc5fafe7b00a4e5056fe1d79454fc⟩,
  ⟨6800, 400, 0x86a58c18d746a45760fee1757b8aeb2be4001784cc3cf7902d6f11c82d95b4bd⟩,
  ⟨6800, 401, 0xf58921464414eed07ba45ad4260f7f49bf67a921940608762245304e732348c9⟩,
  ⟨6800, 402, 0x74f1d205ffa477d3d57b5e3145374386fb820ac0da3da1ac9307ca9ee0ba69e1⟩,
  ⟨6800, 500, 0x80e5c7594160c5b4c7c97c2eb8956e736fd7d63e8ec429e702a6662310ed99a3⟩,
  ⟨6800, 600, 0x2d43aaba61f5d6e09d822ad07294e40d0708ffea3240160d832a3b7b6e4d7384⟩,
  ⟨6800, 700, 0x8bb478632a1c7fb7c9fcc782644c629353cc5d2f5025549a4b204e68de44dc30⟩,
  ⟨6800, 701, 0xe5bb308c2c044963af07d4ad39d96ac595bf56a3b170cbd0fe747544dc5a2611⟩,
  ⟨6800, 800, 0xa428bf0c179677a26e3d123e8c9de2771371554c4728dcc9dc6f6672edb4cf5c⟩,
  ⟨6800, 900, 0x11a30c90bc189704793058d3cbd5716e72afc687cffb0b7b8620745e8865b3a6⟩,
  ⟨6801, 100, 0xb5e7982054062f2398d43e82aeff35de0557d451f7fb85c05be5cd04c23532fd⟩,
  ⟨6801, 200, 0x7f60d05f0521916746aeb59c850e6506ed4c832fa2877a2fee5db89cfddfccf9⟩,
  ⟨6801, 300, 0x0a71abd99744ad5233e510fba2089a60fe5a6d2c6bf21323cdeaa7816e8c0f87⟩,
  ⟨6801, 400, 0x2938f262de5b561ec6f393e903830c642a5ab4cb0052ece945009d1e35756f4c⟩,
  ⟨6801, 500, 0x9193f401abf5ab0c37283ca5291701c2a7094bec203d91184e3b221d8da779f5⟩,
  ⟨6801, 600, 0xfa321eca9be90c209f253f01081199b4b7e236c87fd13c8c1b6b5938ed7140df⟩,
  ⟨6802, 100, 0x12d7e2c5091afb5aa46e498e2feea96b8024eef6d4f96feff823435426edde25⟩,
  ⟨6802, 200, 0x3601240372833b14251aef52b444dec9cdeb702ae6ff4db3288429dfc559f7ec⟩,
  ⟨6802, 300, 0xf4cf3c09ba8536b2ef636136869a49df3a485fe1195a37fcd53ca39b6e48eed3⟩,
  ⟨6802, 400, 0xc61ef0f8cdbc6059ee00abd2ee76270359afc173b61d8258f624191874a4073d⟩,
  ⟨6802, 500, 0x74a29740623dada5f1f0955866fd93f4599aeb3cdda6730b7dad2b2317f7288c⟩,
  ⟨6803, 100, 0xa239a2ef575cc284284a755b528a4f5547a96b257b3df663b7f0f24c7e082df6⟩,
  ⟨6803, 200, 0xcafc3ad6cb584726bf754ca4542dd75ba685db86dd20db8ca1107275eba03132⟩,
  ⟨6803, 300, 0x997dca44a2a3914dae04076314776e082d516414c0b92c578b92d7c18937969f⟩,
  ⟨6803, 400, 0x5b96b74fc047bf38da7fc70bd0741fd2907a8dac8d86317a98908be4c1c2fec4⟩,
  ⟨6803, 500, 0xf3f30e3e8c978438bf38306c31fe3675e796f528d7a24062549893860683313e⟩,
  ⟨6803, 600, 0x96e0fedca01a1350498b852ef4b7e4080974cb52191a601a13b1c5f143ab9bbe⟩,
  ⟨6803, 700, 0xd6567264abf23a9f36bf70eb57bf70317774e8c3c117bd10371ccd6f2b84198a⟩,
  ⟨6803, 800, 0x4717703248ac80205a5b5222b95f165bf278cc7cae13f487c95c13dfe1c72709⟩,
  ⟨6803, 900, 0xd3bff705b2c9bb1112ae4f0f1ca88019735ae700426c5151662cace71383836e⟩,
  ⟨6803, 1000, 0xdfe18e88a69c4ceec0d5c73bac23dfe8494cb28ede782eaccf3e6233e602bb84⟩,
  ⟨6803, 1100, 0x7f3951d7cce02c85b893af3ae10a8d19d38b2c468201261d86cb17470680e1f0⟩,
  ⟨6803, 1200, 0xcdfd9122892f184c4596019f4133cfa8f8bec84ac174751e736beb31ef8ef002⟩,
  ⟨6900, 100, 0x85224978b6d41f3a1385420e9b583d04b13b8d781ee055c79977f8ce7a9d81fc⟩,
  ⟨6900, 200, 0x649ff7c54e6a314382189f5aa16f518d7034e83774f59fb802a3fa9f47607ac7⟩,
  ⟨6900, 300, 0xdd52b607f8918911c26843e4f2dc30cc2612865ba5542127a3e8572ea3f62101⟩,
  ⟨6900, 400, 0x5bb8bdffad00ccbb6e4181109c04c594c72b558c4446619d6ed2463688d97e4d⟩,
  ⟨6900, 500, 0xd1ac4e9a544ab4f7685b337e458d1a70e30e50cb8f3652205765bc70c6a5680b⟩,
  ⟨6900, 600, 0xedd4703308ac99696353ea3d07b2a7e56c5f78a151220d5b7b202637a68ac8e5⟩,
  ⟨6900, 700, 0xda3104589f266774013d2ab9bac724720aced53296d5f1b2f667fa72473b8b2e⟩,
  ⟨6900, 800, 0x51bf774bae1ab6fbb0b84874002fb2aa926eb240d681b3f4c7b814a2ee0554d8⟩,
  ⟨6900, 900, 0xd8eb47574cee1cf6056bee82efe75f0e7446dd4ea6980816950c8d186087624e⟩,
  ⟨6900, 1000, 0xf57cd28909d64c37336bc013d9c052efd13571b894aaaa81e070e82608ffd6bc⟩,
  ⟨6900, 1100, 0x5eec4d496e6cda1c887ac962ea5454037a9a70df529c94fc413cdbd69b8e51e7⟩,
  ⟨6901, 100, 0xfa6f39e42c0d8c41de2985aa3e497a2c0895ddb30112127ef859f0452ce44e2e⟩,
  ⟨6901, 200, 0xa099a68419c50cfd67d08f68ca7963741a1b920aabc1756f429961ba334797b4⟩,
  ⟨6901, 300, 0xbc5ed3072987c1d030951084ad22ca0457f62ed1e322d0213c596bb6921b9e7c⟩,
  ⟨6902, 100, 0x3148d016ec713b576096142ab91fc397eff9164d6fd60171814242790f3195a9⟩,
  ⟨6902, 200, 0x5fdbb0c925a762fcc7434d3dad28cfdf7ca08aaf91f56c3ca53b8db836152d5b⟩,
  ⟨7200, 100, 0xd46c2b0a47d5fe8b62d41f8f7465c3fba39bf87ee8adff3be313c844aa65f472⟩,
  ⟨7200, 200, 0xa5f4af2bf446edc8cdfeb2d749b06171453dde5d2b02319477f3dfa6d26a94dd⟩,
  ⟨7200, 300, 0x573c9c732ad3e024047793535aa855ffe7c0f900ee0f0801cbd05ad4125931cb⟩,
  ⟨7200, 400, 0x718073689d3d4737f98efbe88741ce018fcbea226c153e6addd8e7fee67e636e⟩,
  ⟨7200, 500, 0x2938f262de5b561ec6f393e903830c642a5ab4cb0052ece945009d1e35756f4c⟩,
  ⟨7200, 600, 0x9193f401abf5ab0c37283ca5291701c2a7094bec203d91184e3b221d8da779f5⟩,
  ⟨7200, 700, 0xfa321eca9be90c209f253f01081199b4b7e236c87fd13c8c1b6b5938ed7140df⟩,
  ⟨7201, 100, 0x50cf32c70d9d72fab525ed7adf19b68995f97f2200631a90c9f213b0b87549e2⟩,
  ⟨7201, 200, 0xca9f53e33f9048800b7f8cb776e77555627986ed6727b9c5769f7bf0addd98c4⟩,
  ⟨7201, 300, 0xd095fe6971c6d99b808de97eb499467e70bad9221c40bad1d3af523d34ce05bb⟩,
  ⟨7201, 400, 0x1a0c2487974c39291151068e5249033ebce840cf73e355ef1e76e17d6a0997cc⟩,
  ⟨7300, 100, 0x126e9041dfc1bc12826bb7871b906fb9094d1783551c6642cb08a21b22b6b829⟩,
  ⟨7300, 200, 0xa099a68419c50cfd67d08f68ca7963741a1b920aabc1756f429961ba334797b4⟩,
  ⟨7300, 300, 0xfff9e19ea4e8d314a721e4a5120081327af6034d9300af5c6986cbb11fef6b07⟩,
  ⟨7300, 400, 0x784981cc568994c703b5861601edc17e98928f55dafc9ab55cc9e6f469a38ac1⟩,
  ⟨8400, 100, 0x8c90143fd66170a8fb120520f09b6f84ec9f98f59ac171257cd115533d04df3f⟩,
  ⟨8400, 200, 0x49fad4433dca93eb47750eeb084a020970c0b894e8fc49140edb594eaee70342⟩,
  ⟨8400, 300, 0x1fd74c8b1cc6dc83c7cc9f748c6808c24912642286282ff713f7ae08398b88c9⟩,
  ⟨8400, 301, 0xe815167571d21709919b666989fd5292ae7fa12849e552c57dedf351a6b5251a⟩,
  ⟨8400, 400, 0xc5bfcf4267b042a17451d0feeb2dc51b9f0a9ac3d18df09d846c0f01c7397777⟩,
  ⟨8400, 500, 0xd4a1d09c5454464e203f6431293f34fa88dac2589f6dd84f801405852cb9cdfe⟩,
  ⟨8400, 600, 0x9e0d05895a152ba1d4aacd6f7ce1ed93b7a4d9ddc2d3cc6bdb0401d6fa327e15⟩,
  ⟨8400, 700, 0x8efeed185aa3895bca546a94e70fec42fea26b58d5a8d5b11a83c9a10ffd0cc1⟩,
  ⟨8400, 800, 0x783fc2e56f89fe9e3d2b51d2992c2e10f38c11fb1b3e94742dc53669be895fc8⟩,
  ⟨8400, 900, 0x72686a9baed59ee9b8bac916955b9b281c217783f816cb62171e8ba247f2ed25⟩,
  ⟨8400, 1000, 0xade6965bba6811d82107a9f4ed92b82f305afd05dfae3a31eeba744b504289ef⟩,
  ⟨8401, 100, 0xbb19f9706d5fd4802144cc2e05cb2425021e8ec333318c3dd9eeb4b5c2761559⟩,
  ⟨8401, 200, 0x6394c9f7e49f3f3f17d00cbcceab6da35b77b80f33c757146ab8edca9dfbd781⟩,
  ⟨8401, 300, 0xec8878862786ed7f50e7178ef8ac9b4263a262d06907eba21f000a9668ff39b6⟩,
  ⟨8401, 400, 0xb37bf06c96ad24ea6fd8225e16a3369a4b217b0bf298edeb70cf70cdd970c259⟩,
  ⟨8401, 500, 0x1f835980faa04782a7a3cd494d3acdee77523e534a91411392b5cbe7f6b48ae0⟩,
  ⟨8401, 600, 0x2938f262de5b561ec6f393e903830c642a5ab4cb0052ece945009d1e35756f4c⟩,
  ⟨8401, 700, 0xfa321eca9be90c209f253f01081199b4b7e236c87fd13c8c1b6b5938ed7140df⟩,
  ⟨8401, 800, 0x204a7f418f5c0d0b53667e56c532e6cc940fdc4c8f19a700507944f08bb243ea⟩,
  ⟨8401, 900, 0xcf27ea3d3d0d00281301adeaff84cc949e2342533cf6dec40745fc4a332c8556⟩,
  ⟨8500, 100, 0x154fceaa4407933d019298d2e23da21100735f8db88c719464cb1e318f287403⟩,
  ⟨8500, 200, 0x157da73a20f23f04944b7ddf053f9bb8833c187b8274830dfbc329365193a169⟩,
  ⟨8500, 300, 0x997dca44a2a3914dae04076314776e082d516414c0b92c578b92d7c18937969f⟩,
  ⟨8500, 400, 0x5b96b74fc047bf38da7fc70bd0741fd2907a8dac8d86317a98908be4c1c2fec4⟩,
  ⟨8500, 500, 0x646b6f087f93a061e751021ead3121a1ac4fe80df8d2ef7d7c6ea4734811fcf7⟩,
  ⟨8500, 600, 0x96e0fedca01a1350498b852ef4b7e4080974cb52191a601a13b1c5f143ab9bbe⟩,
  ⟨8500, 700, 0x45804da624e4928f4b06efaf52d0a30c47a7573bd4287b38654a3c6ce783e6a4⟩,
  ⟨8500, 800, 0x8388e02f0a0cbc7d8a2e6880aed42a5abedb56bc9693c1ac8c537bf8357421a9⟩,
  ⟨8500, 900, 0x97d4809440a1dd904c4bd3dbd8b39f4979470ec10913315c7053657feefe76a2⟩,
  ⟨8500, 1000, 0xd3bff705b2c9bb1112ae4f0f1ca88019735ae700426c5151662cace71383836e⟩,
  ⟨8500, 1100, 0xc0889ad545320e13828a67a862991074cc1b6ad5b9e5fd8f65dac3bdee1484a1⟩,
  ⟨11800, 100, 0xd05b2634deb415c20bea3bf35a16a636bafda160e733c213bb4689eb689df7c9⟩,
  ⟨11800, 200, 0x837e799f76f7442a2863782e30b40f33f7541dc8afda2efab43770ee4c4b811c⟩,
  ⟨11800, 201, 0x09bfe31e5c5d5fd74fd7a79dc0dd4dc836459e84490237daa46113e1fbd285de⟩,
  ⟨11800, 202, 0xfdfd7a4d52d88ac4b4fdf27bc776d4f8c701699a70e21894d5efda3cff1e2826⟩,
  ⟨11800, 203, 0x2100b5ee7a3f1a1c5a823a45a8345e9788d5062fbf1cee2481ef193705845d38⟩,
  ⟨11800, 204, 0x65dcc74d304f8092bd3d431df4c1e27d898c306d7257e322db7cf010dba127af⟩,
  ⟨11800, 300, 0xeecb83edd1727d6b37aff29def8197dc94effb29d31e8f081fb122c1203621b8⟩,
  ⟨11800, 400, 0x16e472580d8449031fe07b2487cc9bf0595b874d86ba9fb84014671b09b234b0⟩,
  ⟨11800, 500, 0x5082da2692bbe85eeb5eb08880081fb1ba2b526a8fb92eabcd571211787d15ea⟩,
  ⟨11800, 600, 0x4a62ae55b77df4f7d5b0973a47098700a79440a63cdddf5925ec22546701c8d7⟩,
  ⟨11800, 700, 0xbbf80927e1109a1f05c58ce5f026b46f31d5b9a56d71c9dfc2139c49b3128238⟩,
  ⟨12100, 100, 0x1f4bea5bdbfa0acc2c31c461658cf79d048ece73857379b298b1ee2a516a271c⟩,
  ⟨12100, 200, 0xb06de7295b8081ab27f0c1ef04990a012c4211ded8cc9d9dd8c5a29caad9da7d⟩,
  ⟨12200, 100, 0x29b8bd1cceab0130a6fdfab74769cf807cb75c03a7537e81f5a4b0e584984f76⟩,
  ⟨12200, 200, 0xd4e2b07c25a45ea63d30a4ce309ce7d52462873b3d69d2626d3a994a7e49f90f⟩,
  ⟨12200, 300, 0x031b5a1e77d43b2c754a4213b80c97709400a0453d26cf233bdc46b57c96eaf3⟩,
  ⟨12200, 400, 0xc7225fa20ad5aab466f53673417d1a7af473c12fc6b794857a4657fa31b806ce⟩,
  ⟨12200, 500, 0x2b85a07c79b004096b683a6d7b3f49fd28b90a79e8aae6cf890132656f0db959⟩,
  ⟨12200, 600, 0x5a445cd4d312fac09e31c4cce91f650f2be771d1e041bafb4a2f618870bb3f5f⟩,
  ⟨12200, 700, 0xac01527567a303ab61cc33bb8fc5c5359d8bba8c5ff511d49e22c5b96596decc⟩,
  ⟨12200, 800, 0x48a15d6b12c2b4cab7944247a8d3b938d49c9497ed8679cc1c0217f5b11fde80⟩,
  ⟨12200, 900, 0x145e2f78464ffb5b562a969024723084ab25db3158cd038c8c0f0d373fc32b45⟩,
  ⟨12300, 100, 0x36d4a0a1371e5aece21a2950781cf2d452cfc9892453330aa50c7bfe47d21568⟩,
  ⟨12300, 102, 0x2adaca86d8d486316fc4f27b6e0c711286fea11a26eaebfa4a168c107dd2d39c⟩,
  ⟨12300, 200, 0xb713928eb84f64f2ebba5dd840f35cf45ac604e83de0f5da67d0d78df92283cc⟩,
  ⟨12300, 700, 0x422256a5a406f1676ef401cad71780955dd1ace5931138526bd2a11c7ae87a52⟩,
  ⟨12300, 800, 0x518e0c5ed95119825f80dbcb9ece98d0e7072b505713f811724d3d177230a36d⟩,
  ⟨12301, 100, 0xe3c4cf1b807d2857a40817b575d479142bd49bb98f84195c307dfb9207f9b263⟩,
  ⟨12301, 200, 0xcfc1c03d57fd2c6d1ec24730fcc6b590571973ecdb0b5172c912db0420729ad9⟩,
  ⟨12301, 300, 0x1307d05fef599d6080e5b644442965ae1fe8f7d71f6cbdb581e97977f1b68a9b⟩,
  ⟨12301, 301, 0xbce76fa104d60dfd68dab1ad3f542a6be576b325bfba74628970f24a8badef6f⟩,
  ⟨12301, 500, 0x780788e8970df629051f87fbfd31da06abf28aedf44ba845978a51c628ef23ab⟩,
  ⟨12301, 600, 0x8503d977c4f8ba47cb89ee8aab2cdf82c745653145fc558e25504e8155e76aa6⟩,
  ⟨12301, 700, 0x8c13a9c329abf0d12edff0fffaa543f9c82f8e6874804cbc2dfee134c7b41069⟩,
  ⟨12301, 800, 0xf602aa835b5848bcd3b32f48c03529a25f29e25f3f4de8b8f68e6272fa72602c⟩,
  ⟨12301, 900, 0xc110a6f8646f29373ed8cfa066e9badd23d2c2b3ff3263ba0d5e21e3c7366e6c⟩,
  ⟨12301, 1000, 0x576ec6be34b873b4aec17dc80428f9d7017a3bf43d7945520b59a511c3166579⟩,
  ⟨12400, 0, 0x321f8c6c4989d9c6cb4380b20ebdaea6b274e7058b9af3d57e1eb4157ca06534⟩,
  ⟨12500, 100, 0x2d7f763496ecac4533ebfe946257cb50e6944edd2e956cd69ee68177ed36e026⟩,
  ⟨12500, 200, 0xb9c1243409eae83b7d407a1f2000c91d68fdd731246392d84737e8d35aa7a1e6⟩,
  ⟨12500, 300, 0xd2010d2d5c5f1a77f9573825b95be772de907a01e252a52219ce5905cf0a5c49⟩,
  ⟨12500, 400, 0xaac912bb2a8aa4df669a65be9e83bac3f4d92758b962f12ed68ab75664f27f8c⟩,
  ⟨12500, 500, 0x9000e55b65c9f7f59684223c6172eab7da729f361891324b175bdabc3c1703bc⟩,
  ⟨12500, 600, 0xe798b986530a04807e358c27bbb7851b0163ab9808724209d749848febf28e0a⟩,
  ⟨12500, 700, 0xb1559a086b33fc2e8b981960e1a8e7b87aee1f965b2db8a23d2958ea0f8db33a⟩,
  ⟨12500, 800, 0xc1c0a6b4ed605ed7ecd15bc048712fecce3e2da52f195b0025e91153e782946e⟩,
  ⟨12500, 900, 0x1fc8b1b717273495f8bf2063919fb7092918c632225dbf15d7869e3f4eed1e5d⟩,
  ⟨12500, 1000, 0xf4e02410c3a8855d930898b9b5763975cd7365113f50fadd1dcebc4edd2e8f43⟩,
  ⟨12600, 100, 0x7d6e5a8097675dd42c195989ab8b7cf9490ce222a87716e53bb133332f184dc7⟩,
  ⟨12600, 200, 0xa1b72ca1596196f2eb148e47b062779ecdbf8d84dc9651ff8cea21a76e2f6c10⟩,
  ⟨12800, 100, 0xdb8c6b83ff9aceff3cceea246aaa49b0176bc2d8a3c9e2006cde9e48460a96e0⟩,
  ⟨12800, 200, 0x26bdff03203cd488186a805e2b50e2435246c87af95412028d746b898b1cdf46⟩,
  ⟨12800, 300, 0x9ddaee33b8f6a3598a8a26c6a3daa9f64c1c1b73338a6a718ee30f73a8fddfba⟩,
  ⟨12900, 100, 0xe57140c647dec9d1c7d49c40908a7455ce23cba6ba512685026c4e4fab89d850⟩,
  ⟨12900, 200, 0x83a834470f7d1b45f4651a74650543a09f682e0350aef1e972e9cb42b0ff0031⟩,
  ⟨12900, 300, 0x66614389d1038c593ff9956723bb74cb78e630dc218ed18371ed03ef03c67ac1⟩,
  ⟨13000, 100, 0x34db06a07e79754f85dd5037a9ccc7e0684953fc4f4dcce87916ffe0bb366412⟩,
  ⟨13000, 200, 0xdec77a87a499f67435b371176e8915ee308d7ab48c5d8ff8e177181477cb0d7d⟩,
  ⟨13000, 201, 0xa8e867782bea0bdac9ec31e4c3553ee53dae195afc45343e65c334a8d855eae5⟩,
  ⟨13000, 202, 0x4a7e931e3f2dc6857066951d9644b97680ecd2047b18f2d6c0686511edb01ccc⟩,
  ⟨13000, 300, 0x4dc20cad5874da11b8b4c730d3feae058d387c1e3f55f52b7ed6da50c35e2c4c⟩,
  ⟨13000, 301, 0x0de7005d043fb96522fa9f382b0a8d2b1cc0a47d5a102ec57b73fc237745228c⟩,
  ⟨13000, 400, 0xbdbe92a70ee7de68653b7ee22496a9c9a7313be27a064932d4ec0de0589c7241⟩,
  ⟨13100, 100, 0x48654ab3d73cc6b3bb29deabf4316f337aaf228d4be284948b86469dcba241e8⟩,
  ⟨13100, 200, 0xa3f7e15428ba5ec7b6f2d957e07652b5aa4ccb892840b80e443564744e9a26e5⟩,
  ⟨13100, 300, 0xf2c6d6310d73f3ffacfb8355c6604897bd49d263fa7d92322f6efc52ba1b66c8⟩,
  ⟨13100, 400, 0x7a7a92410f79c6b137411b9dfebb7efad7e21f4aed207907bc72cad39349a013⟩,
  ⟨13100, 600, 0xd85928b5e1ea51cd9dbd98771292b551d9ae14e06c9ac810ee7bd7ce15be97ef⟩
]

/-- Title V lane provisions (Arts. 136-220^8), one cite per in-force paragraph. -/
def laneT06 : List Cite := [
  ⟨13600, 0, 0xdf6017c4e5a3229c15debbf657975c0f9b0053aeb96851ef997719e595418d49⟩,
  ⟨13700, 100, 0xe09244d51ed79cb4436dd199747611dfec0f7f55b9fe02ddd61b5042a5b35d4d⟩,
  ⟨13700, 200, 0xfab26534e3426bfebf4828b4d18ca1210619c8cd92c2ec44ff9d186e12e4e56f⟩,
  ⟨15000, 100, 0x95c8087ffc644ce70b9a11f190cf6e2449eb1dca77a3a715008bc0345aa69cc8⟩,
  ⟨15000, 200, 0x59fe03cb8b8cd4c5838622a7422211d5a23dbc27839a13cc2fe9e7a2eac8b16b⟩,
  ⟨15100, 100, 0x88c7d7d8e71abbdfb17a13fb194b51b051c69720223bb7b4d59b32ec0ecf6e58⟩,
  ⟨15100, 200, 0x78c46a94438dbb33f577add2f3c5c439ab2e3a0151fd37a57dabefd57056dc46⟩,
  ⟨15100, 300, 0x40056159286662d8f63c4f7cfc9733c7d22dd59fe7bc2eaf7950e615dd7f6431⟩,
  ⟨15100, 400, 0x632df09b5d9003f29ae7b67a9edf8763a2c0d8b262c614f1ff25e603c1a5cbb2⟩,
  ⟨15100, 500, 0xc6f6642223bb3be84bb829029348efa8bc06086dfde24838f0cb3759a734fb45⟩,
  ⟨15100, 600, 0x1f15874582e652926dd4442d32f1a220672185d09ba1d645c01021fe1b238a6b⟩,
  ⟨15100, 700, 0xd5b31585b54a2dbcb565f083ed4fe11207f261acd076241a43037e19c6e859f1⟩,
  ⟨15100, 800, 0xc045fa32c41ac4676e6dd9c8dea0213d3dbcfe53a3eafd803f5fbd69c2289578⟩,
  ⟨15100, 900, 0xf6cdc1c7b71dce3074b8946d400870e8c5689384f03bcff43cb6cd9744d5e1de⟩,
  ⟨15100, 1000, 0x312e7354ef6dd6831c7e3b953f25067a3cd5b0069344988fc1f7bbff1d704f12⟩,
  ⟨15100, 1100, 0x0801ae39e9b69353dd3a806be2fe3176ab55d26ae0ded7ae4aab49d603152d0c⟩,
  ⟨15100, 1200, 0x9a6a5b8251e88e7534611a00987bedfec0601fe2ebf8532d420e8cb05ca5738f⟩,
  ⟨15100, 1300, 0xdcd640cfb92878368673d0792284e611f1391519424e520a19f700d849b38ad5⟩,
  ⟨15100, 1400, 0x7e22b0824e3a87e33c05b4a4fc278be6daf2c01f217ab1670eae0c3628538e4f⟩,
  ⟨15100, 1500, 0x5a22c4229398c6103536f1bedd65d4a202d2f5e9fbf2e6cf1e1eb2a21317b7c6⟩,
  ⟨15100, 1600, 0x23d19205e715451b519ee39a6d30e9bf313beaa4beebec9afbbdcff3187cae9e⟩,
  ⟨15300, 100, 0xf97cc35e50acf9fa42a5eb2827a92ce855c7f08868b04d817aa8e3310b263b05⟩,
  ⟨15300, 200, 0x4e7cf36ca4703ce8edb249b3c087bb629d3ed28488891e32ba7c38412beac516⟩,
  ⟨17400, 100, 0xe0f0a160f53bf6c9a8c56b57df7490f20a5fd0d10c9ed7185b6d4a669035be19⟩,
  ⟨17400, 200, 0x935462cf4a7a6c1cdf2baa3f241afcb9f5100df8fe0b3584f7310fe73033b4da⟩,
  ⟨17400, 300, 0x0bb2ed0c88da14218f7c2407bb1440ff144ffa32d12b274ca85dce33e886b308⟩,
  ⟨17400, 400, 0x56826f24a055dc3c5c61a43ce17f66a9d2c90170dab4add7975d11bad64a3bcc⟩,
  ⟨17400, 500, 0x1a837621786e29d80b913ec2c549c77c72d70021072d775520ab7472978ce7fd⟩,
  ⟨17400, 600, 0x3d8d5a5ac5a16224d26a25f869533e465b108c82a8a53828e9dabad101ef6770⟩,
  ⟨17400, 700, 0xc75dec8489ad28b489f8caa4736d51416786b9c278888374b7065a256eca4625⟩,
  ⟨17400, 800, 0x263bb1cad307df3d334e3a0bd0deaf582e3748beef4dd581347ad1a8e00638d1⟩,
  ⟨17400, 900, 0x55c8ac040978f6974d3d894c1f4d8bd512a2b3d9bdc6cfad89634e8dddc4e9eb⟩,
  ⟨17400, 1000, 0x45f0fee7c2d04ce14a65f0cbc0be2df4d961a698bd3d775112ea24c2e135e728⟩,
  ⟨17400, 1100, 0xbf864b3592f0ff2f8036e4a383cf7f3a89fb72dbedc84b39c02c4bec06c3c951⟩,
  ⟨17400, 1200, 0x4211bcb565d17d419fd1a05caaa2818981d616606877b9c562d9f16cf228e95d⟩,
  ⟨17400, 1300, 0x00c6581aa2234b5a026c1a1cd614645ff6666ed1d90f9197ec5e900ed9aae27d⟩,
  ⟨17400, 1400, 0x9a6a5b8251e88e7534611a00987bedfec0601fe2ebf8532d420e8cb05ca5738f⟩,
  ⟨17400, 1500, 0xc811eac72fc934b81a7b9f37ce2e970409985978a064bab785550d2986b2a7a1⟩,
  ⟨17400, 1600, 0x5236746a12e5b7d64de5feb571065ec551c077d30f23165bd713434525684943⟩,
  ⟨17400, 1700, 0x3b3a9fdce7a55f94e604dfa288a79e63d8be1340ae4d07d48ef8fb9b2b5fe441⟩,
  ⟨17400, 1800, 0x1b9db50b0f07678e3b81b75fb6cf30ac6cd30e9cad60cbfccac04301310763c9⟩,
  ⟨17401, 100, 0xc591409863badec77d35fc7b40e5fe63029037a5aed89787a93bbb2cffcec8df⟩,
  ⟨17401, 200, 0x07841bdc0c8133880be41e160aa82d95e66a91eb13d2d03400cfa0bbe8ed9166⟩,
  ⟨17401, 300, 0x02a00216e415e4917e00b07f5583eebfa8e9058edc9c9131c98145d8435510c5⟩,
  ⟨17401, 400, 0x0864474523e9eb1ffe3afc799c974b2466b2ac3b4125ad5703bf6b744e286076⟩,
  ⟨17401, 500, 0xc2b267fa8f494d7abf3bde235c2aec2804c8a75f72225dfc0e7e82c09b1e17da⟩,
  ⟨17401, 600, 0x8b48e60e96f44d64e54664bcdc9ca9f3a2d01072b5a0463eb287a4283f108b9a⟩,
  ⟨17401, 700, 0xf6fb6c57cf8debfcb79b2729837939d5bb854dcaca691f20f9e91e42cf961191⟩,
  ⟨17401, 800, 0x4479245468ab4c1483d94b1fd87acaba120e873d2d103e2ba143a02800fef9fe⟩,
  ⟨17401, 900, 0x4fb1b79d7c5111cd1fe4db7defc6111bd383b931ad39707a52340d095ffabc54⟩,
  ⟨17401, 1000, 0x339804b50b4b1615e40d8482f52d5ba378943a3051fca98bc4721298bb858adc⟩,
  ⟨17401, 1100, 0x20f80b0098fd27f7e30a0977dc7a5dbb044baa43cc4880944e555088e34d749a⟩,
  ⟨17401, 1200, 0x8c2729c352b078d248b1b9f97538766931ac85c43d00ce85db4333edac943b20⟩,
  ⟨18000, 100, 0x97e7af120b7df029701f0efd52883a506336842dbb98292c99f0b4a01081eb72⟩,
  ⟨18000, 200, 0xa4a5616fb5dbb763022f6455b81aa87fbbbf4d90beb63c73a11bd44c88e4fdc0⟩,
  ⟨18000, 300, 0x897958431c5ff20bf73d10b8795e86e880cbca932dbbededf0ff27dc4ad768c0⟩,
  ⟨18000, 400, 0x2f81a4e67d7c725d92fbeacc63b7fa55451450ae38aed06869b9f7b2b1ba8a8f⟩,
  ⟨18000, 500, 0xe8dbfad951951adf4e89f9287c57fb2401dd5840d132e14d1b56fca7864ca476⟩,
  ⟨18201, 100, 0xc7f2726cab9fbb3ba948d364101260efab5463e4fb1d8f1d2ea1916f937130f3⟩,
  ⟨18201, 200, 0x0e911a4a9b8789062ce02b610e7e6317bdc6d08fe26daa72f8002cf507cf0bf3⟩,
  ⟨18201, 300, 0xcc5b926c752b95f1103435b22af21b639a0af25213bd50260cfd05c0e2d1ccce⟩,
  ⟨18201, 400, 0xef4598becb4408d1f10d6ce6f38ee5bcc2edf67d6c3f3261109758e20fde1f83⟩,
  ⟨21600, 100, 0xa438c5abdcdf2fa713a8738f22c56488a7fdfd3dca169dedeb5d00a68c87680a⟩,
  ⟨21600, 200, 0xd0e89b398e4444d3371f620395892805a8773c85c7f536fa9dd35d074d63304b⟩,
  ⟨21600, 300, 0xc4add817a70c521b85ac742fb80deca55f91d248d93126d74c0db3732aa93d8f⟩,
  ⟨21600, 400, 0x523560b31024d73604c0fc6e9a7e5819f7bb95580ace9f393b14f983be0778f7⟩,
  ⟨21800, 0, 0xf536d29b8e0d13713c5df691e24bd4ebbe03a1e0c8ac900898359789fc3da89b⟩,
  ⟨22008, 100, 0xc7910005b7493cf2ee86b03f9ec9bab2d9ea0a4a4c4e8830c8dd03493f20ff6e⟩,
  ⟨22008, 200, 0x29e51cc5abfa269821e7fe0b538600ff8d81dd44157f42cefea411650d0f4619⟩,
  ⟨22008, 300, 0x8fe37ca2d112f316405df99b5d5b996bf379d1f5a78f4cad127e43d3ad08ff8c⟩,
  ⟨22008, 400, 0xf5e42678c05206ad64ed3a20b2eba0321945f3dbfe23dbeff7f2c6c7a4906250⟩,
  ⟨22008, 500, 0xfd8f21308614d34a8402413bbdc476c74f6edd8bcc8392bc0c05ef84c801e5e0⟩,
  ⟨22008, 600, 0xac19dda5d5d9b8cba34ce8c02d4487c819a35ebfa706d8eb8d6649ca4ba27215⟩,
  ⟨22008, 700, 0x6e61a3e67d1bba0ee03057fec4e80300a08ea03bb8c1c107e1119e501847c831⟩
]

/-- Title V provisions the lane computations rely on (Arts. 135^1, 138, 148, 156, 170). -/
def supportT06 : List Cite := [
  ⟨13501, 100, 0x96751257627e02378f72bca770c1d8fe4a5c5e522cff289da9e5d56f03e12a67⟩,
  ⟨13501, 200, 0xe9daea07b63fd0a30c776e86af3877b3c66820dc31a974dd59ea30701d890ca7⟩,
  ⟨13501, 300, 0xebd4f9fb0b2ad0f7537f293e9fbf33300490463bc651f8ca399110f5593f7ee2⟩,
  ⟨13800, 0, 0xc50ccfa322b72cc2c1405ebc2183a0d0576db99919b34907025ebb5e59e4bf4b⟩,
  ⟨14800, 100, 0x3ae2db3fd80b833396e5414a42913d79a87074352b55ce85f5438f1e5a59bb95⟩,
  ⟨14800, 200, 0x8cbf942f8f36837af0e689576763cb64e95d708594c990f837926853afda35ee⟩,
  ⟨14800, 300, 0x7e4f2e880837307edde8b618e9fc960d759da8986be92fc08d40747524beccb3⟩,
  ⟨14800, 400, 0x5e30e03e1e5c4ea0663c4d713ea65e841e00e1bba549046746327b0f82b56cc7⟩,
  ⟨15600, 0, 0xbbd241c913805fa045e475ec3165630e96a1ab8ad7df796c886ec8296ad097ca⟩,
  ⟨17000, 100, 0xe3b770c1e730e0da164861bcdb4d5219fa628c8e88c34a6a635e88639a5b71ff⟩,
  ⟨17000, 200, 0xde3b53c72f0d5ef532361a696e5d3511bbfd31ca04ea07fd697537fde531573b⟩,
  ⟨17000, 300, 0x7c495d76e96e09f8373a0464535ac2b1665db9a37d2a060f2f323866fd0e6401⟩,
  ⟨17000, 400, 0x7311c48064ae1a68833fd2bed3da9d68eb7dc9a83e4a4c4a42da606f13e83ea2⟩,
  ⟨17000, 500, 0xf250ffca9fe2b1bdd4269801409907868fd1720aa41d8b307dd3ad9c3e44509b⟩
]

theorem lane_cites_fresh :
    laneT05.all (fresh RoFiscal.Generated.CF.T05.tree) = true ∧
    laneT06.all (fresh RoFiscal.Generated.CF.T06.tree) = true ∧
    supportT06.all (fresh RoFiscal.Generated.CF.T06.tree) = true := by decide +kernel

theorem lane_cites_mutation_detected :
    laneT05.all (fun c => !fresh RoFiscal.Generated.CF.T05.tree ⟨c.art, c.para, c.textSha ^^^ 1⟩) = true ∧
    laneT06.all (fun c => !fresh RoFiscal.Generated.CF.T06.tree ⟨c.art, c.para, c.textSha ^^^ 1⟩) = true ∧
    supportT06.all (fun c => !fresh RoFiscal.Generated.CF.T06.tree ⟨c.art, c.para, c.textSha ^^^ 1⟩) = true := by
  decide +kernel

theorem lane_cite_counts : laneT05.length = 182 ∧ laneT06.length = 74 ∧ supportT06.length = 14 := by
  decide +kernel

/-- The Legea 202/2026 raw text this file reads is the one pinned in Batch C. -/
theorem legea202_pinned :
    (RoFiscal.BatchC.Provenance.findBatchCSuppActPin "legea_202_2026").map (·.rawSha256) =
      some 0x05ac5e90e5d9259a1cf27c6d9da1ec0591c411eba601c3b1409f6d07f19ff2e9 := by decide +kernel

end RoFiscal.L2.PitSscResidual_SpecB_Opus
