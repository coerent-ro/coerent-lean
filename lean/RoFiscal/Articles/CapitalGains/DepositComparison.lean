-- ABOUTME: Compares Romanian bank deposit and public debt interest for a resident individual.
-- ABOUTME: Uses the credited return, dated withholding and separate annual CASS bases for the two alternatives.

import RoFiscal.Articles.CapitalGains
import RoFiscal.Articles.Art153_183_Cass

namespace RoFiscal.Articles.CapitalGains.DepositComparison

open RoFiscal.Core
open RoFiscal.Articles.Art153_183_Cass
open RoFiscal.Calculations.AnnualReturn

/-- A single gross return credited in the specified year. The rate covers the actual period
    of this credit. An annual advertised rate alone does not determine it. -/
structure DepositVsStateSecuritiesFacts where
  incomeYear : Nat
  principalBani : Nat
  creditedRate : Rate
  /-- All other Art. 170(4) qualifying income after exclusions. Missing means illustration only. -/
  otherQualifyingIncomeBani : Option Nat
deriving DecidableEq

/-- Annual investment-group CASS before credits for a resident subject to ordinary CASS.
    State coupons are exempt at every yield. No return or yield comparison is made. -/
structure DepositVsStateSecuritiesResult where
  illustrationOnly : Bool
  grossInterestBani : Nat
  depositTaxExactBani : Rat
  depositNetInterestExactBani : Rat
  stateInterestTaxBani : Nat
  firstThresholdBani : Nat
  annualCassWithDepositExactBani : Rat
  annualCassWithStateSecuritiesExactBani : Rat
deriving DecidableEq, Repr

/-- Art. 97(2): use a schedule lookup on January 1 for the year's single deposit credit.
    The equivalence below ensures this never selects a different covered deposit rate. -/
def evalDepositInterest (incomeYear grossBani : Nat) : Verdict InterestTaxResult :=
  let jan := ymd incomeYear 1 1
  evalInterest ⟨jan, jan, .sightOrTermDeposit, grossBani, Art93Exemption.none,
    Option.none, Option.none⟩

/-- Every actual covered credit day, issuer payment day and unrelated bond account status
    produce exactly the same deposit withholding, net amount and collection method. -/
theorem depositInterest_agreesWithCredit (incomeYear grossBani : Nat) (paid credited : Day)
    (cei admin : Option Bool)
    (hYear : RoFiscal.Parameters.Investment.interestIncomeTaxRate.earliest.first ≤ ymd incomeYear 1 1)
    (hCredit : RoFiscal.Parameters.Investment.interestIncomeTaxRate.earliest.first ≤ credited) :
    evalDepositInterest incomeYear grossBani =
      evalInterest {
        issuerPaymentDay := paid, accountCreditDay := credited, kind := .sightOrTermDeposit
        grossInterestBani := grossBani, exemption := .none
        ceiIncomeDuringHolding := cei, ceiAdministratorInRomania := admin } := by
  have hj := eval_covered RoFiscal.Parameters.Investment.interestIncomeTaxRate _ hYear
    (by intro stop h; cases h)
  have hc := eval_covered RoFiscal.Parameters.Investment.interestIncomeTaxRate _ hCredit
    (by intro stop h; cases h)
  simp only [evalDepositInterest, evalInterest, interestTaxEventDay, hj, hc]
  rfl

/-- Art. 93(1)(a) and Art. 170(5): the public debt alternative has zero interest tax,
    and any coupon amount leaves the full annual CASS calculation unchanged. -/
theorem stateSecurities_couponIndependent (interest : InterestFacts)
    (hPay : ymd 2025 1 1 ≤ interest.issuerPaymentDay) (hCredit : ymd 2025 1 1 ≤ interest.accountCreditDay)
    (f : Art170BaseCompositionFacts) (coupon wage cap : Nat) :
    (evalInterest { interest with exemption := .publicDebtInstrument }).map
        (fun r => r.taxExactBani) = .value 0 ∧
    (evalArt170AnnualCassBaseCompositionAtJanuaryWage wage cap
      { f with art93NonTaxableInvestmentBani := coupon }).bucketBAnnualCassExactBani =
    (evalArt170AnnualCassBaseCompositionAtJanuaryWage wage cap f).bucketBAnnualCassExactBani := by
  constructor
  · rw [evalInterest_public_debt_exempt interest hPay hCredit]
    rfl
  · unfold evalArt170AnnualCassBaseCompositionAtJanuaryWage
    dsimp only
    split
    · rfl
    · split <;> rfl

/-- Art. 156 and Art. 170(2)-(4): the same exact band charge as the annual return. -/
def investmentCassExactBani (wage : Nat) (qualifyingExactBani : Rat) : Rat :=
  d212CassRate.exactBani (computeBucketBCassBase wage qualifyingExactBani)

/-- For every qualifying aggregate, the exact-rational threshold engine agrees with
    Art. 170's whole-bani 6/12/24 wage selection, including equality at a threshold. -/
theorem investmentCass_agreesWithBands (wage qualifying : Nat) :
    let band := if 24 * wage ≤ qualifying then 24 else if 12 * wage ≤ qualifying then 12
      else if 6 * wage ≤ qualifying then 6 else 0
    investmentCassExactBani wage qualifying =
      RoFiscal.Articles.Art168.art168StandardCassRate.exactBani ((band * wage : Nat) : Int) := by
  simp only [investmentCassExactBani, computeBucketBCassBase, Rat.natCast_lt_natCast]
  have bands :
      (if qualifying < 6 * wage then 0 else if qualifying < 12 * wage then 6 * wage
       else if qualifying < 24 * wage then 12 * wage else 24 * wage) =
      (if 24 * wage ≤ qualifying then 24 else if 12 * wage ≤ qualifying then 12
       else if 6 * wage ≤ qualifying then 6 else 0) * wage := by
    repeat' first | omega | split
  rw [bands]
  rfl

/-- Every breakdown of the other qualifying income, including the state alternative,
    yields the same annual contribution when the full Art. 170 operation returns that aggregate. -/
theorem investmentCass_agreesWithComposition (wage cap qualifying : Nat) (f : Art170BaseCompositionFacts)
    (h : (evalArt170AnnualCassBaseCompositionAtJanuaryWage wage cap f).bucketBQualifyingCumulatedBani =
      some qualifying) :
    (evalArt170AnnualCassBaseCompositionAtJanuaryWage wage cap f).bucketBAnnualCassExactBani =
      some (investmentCassExactBani wage qualifying) := by
  unfold evalArt170AnnualCassBaseCompositionAtJanuaryWage at h ⊢
  dsimp only at h ⊢
  split
  · simp_all
  · split
    · simp_all
    · simp_all [investmentCass_agreesWithBands]

/-- Art. 93, Art. 97, Art. 156 and Art. 170. The annual CASS figures are alternatives
    for an ordinary non-exempt resident, not a balance after payments. Missing other income
    yields only the explicitly marked illustration. A fractional credit or a band sensitive
    to withholding rounding requires the actual bank statement instead of a projection. -/
def evalDepositVsStateSecurities (facts : DepositVsStateSecuritiesFacts) :
    Verdict DepositVsStateSecuritiesResult :=
  let product := facts.principalBani * facts.creditedRate.num
  if product % facts.creditedRate.den != 0 then .blocked (.outOfScope 970201)
  else
    let gross := product / facts.creditedRate.den
    (evalDepositInterest facts.incomeYear gross).bind fun interest =>
    (januaryMinimumWageBani facts.incomeYear Option.none).bind fun wage =>
    let other : Rat := facts.otherQualifyingIncomeBani.getD 0
    let depositCass := investmentCassExactBani wage (other + interest.netExactBani)
    let roundedCass := fun (tax : Bani) => investmentCassExactBani wage (other + gross - tax)
    if depositCass != roundedCass interest.taxArt66RoundedBani ||
        depositCass != roundedCass (roundHalfUpRat interest.taxExactBani) then
      .blocked (.outOfScope 970202)
    else .value {
      illustrationOnly := facts.otherQualifyingIncomeBani.isNone
      grossInterestBani := gross
      depositTaxExactBani := interest.taxExactBani
      depositNetInterestExactBani := interest.netExactBani
      stateInterestTaxBani := 0
      firstThresholdBani := 6 * wage
      annualCassWithDepositExactBani := depositCass
      annualCassWithStateSecuritiesExactBani := investmentCassExactBani wage other }

/-- Both alternatives use the same known income. A missing aggregate stays distinguishable
    from a caller-confirmed zero. The in-year minimum wage change cannot affect January. -/
theorem depositVsStateSecurities_examples :
    evalDepositVsStateSecurities ⟨2026, 50000000, ⟨6, 100, by decide⟩, none⟩ =
      .value ⟨true, 3000000, 300000, 2700000, 0, 2430000, 243000, 0⟩ ∧
    evalDepositVsStateSecurities ⟨2026, 50000000, ⟨6, 100, by decide⟩, some 2430000⟩ =
      .value ⟨false, 3000000, 300000, 2700000, 0, 2430000, 486000, 243000⟩ ∧
    evalDepositVsStateSecurities ⟨2026, 27000000, ⟨1, 10, by decide⟩, some 0⟩ =
      .value ⟨false, 2700000, 270000, 2430000, 0, 2430000, 243000, 0⟩ ∧
    evalDepositVsStateSecurities ⟨2026, 54000000, ⟨1, 10, by decide⟩, some 0⟩ =
      .value ⟨false, 5400000, 540000, 4860000, 0, 2430000, 486000, 0⟩ ∧
    evalDepositVsStateSecurities ⟨2026, 108000000, ⟨1, 10, by decide⟩, some 0⟩ =
      .value ⟨false, 10800000, 1080000, 9720000, 0, 2430000, 972000, 0⟩ ∧
    evalDepositVsStateSecurities ⟨2026, 1, ⟨1, 100, by decide⟩, none⟩ =
      .blocked (.outOfScope 970201) ∧
    evalDepositVsStateSecurities ⟨2026, 269999000, ⟨1, 100, by decide⟩, some 9⟩ =
      .blocked (.outOfScope 970202) := by
  decide +kernel

end RoFiscal.Articles.CapitalGains.DepositComparison
