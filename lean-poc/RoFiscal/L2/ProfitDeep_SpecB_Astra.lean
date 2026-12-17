-- ABOUTME: Specifies Romanian Title II profit-tax deductions, reorganizations and ATAD rules.
-- ABOUTME: Checks the December 2026 corpus against executable cases and general invariants.
import Init

/-!
Sources: data/processed/tier1_article_manifest.json (lane_c_profit_deep),
data/processed/fiscal_code_official.json (2026-12-10), and the corresponding lane
in data/processed/batch_b_norme_tier1.json (HG 1/2016). References below identify
the operative paragraphs. Art. 33^1 is absent from both the manifest and the Code.

Amounts are exact rational lei before reporting-rounding. Expenditure, receipts,
balances, exchange rates and shares are economic inputs (nonnegative, rates of
exchange positive, ownership percentages between 0 and 100). Profit, tax EBITDA
and gains can be negative. Dates are valid civil dates encoded as YYYYMMDD.
Evidence such as a final finding of fraud is an input to a legal test.
-/

namespace BlindProfitDeep

abbrev Lei := Rat

/-- Art. 25(3)(a). Booked protocol includes the applicable collected gift VAT. -/
def protocolDeduction (accountingProfit citExpense protocol : Lei) : Lei :=
  min protocol (max 0 (accountingProfit + citExpense + protocol) * 2 / 100)

/-- Art. 25(3)(b) point 3^1 and (13). Each entry aggregates eligible spend for one
    child-month (Art. 76 conditions met) or one private scholarship. -/
def socialDeduction (salaryExpense otherEligible : Lei)
    (earlyEducation scholarships : List Lei) : Lei :=
  let individuallyCapped (xs : List Lei) := (xs.map (min 1500)).sum
  min (otherEligible + individuallyCapped earlyEducation + individuallyCapped scholarships)
    (salaryExpense * 5 / 100)

theorem protocol_within_limits (p t e : Lei) :
    protocolDeduction p t e ≤ e ∧
    protocolDeduction p t e ≤ max 0 (p + t + e) * 2 / 100 := by
  exact ⟨Std.min_le_left, Std.min_le_right⟩

theorem social_within_payroll_cap (p e : Lei) (c s : List Lei) :
    socialDeduction p e c s ≤ p * 5 / 100 := Std.min_le_right

theorem protocol_adjusted_base :
    protocolDeduction 75000 15000 10000 = 2000 ∧ protocolDeduction (-3000) 500 1000 = 0 := by
  decide +kernel

theorem education_and_scholarships_share_one_cap :
    socialDeduction 100000 200 [2300, 100] [3000, 300] = 3600 ∧
    socialDeduction 60000 200 [2300, 100] [3000, 300] = 3000 := by decide +kernel

/-- Activities named in 25(3)(l) and 28(14). Emergency/security/courier is exclusive.
    Ordinary exclusive business use is a separate fact for the operating expense rule. -/
inductive VehicleUse where
  | ordinary | emergencySecurityCourier | salesOrPurchasingAgent | paidPassengers
  | paidServiceRentalOrDrivingSchool | commercialStock | testDriveOrDemonstration
  | operatingLeaseToCustomer
  deriving DecidableEq

def VehicleUse.fullOperatingExpense : VehicleUse → Bool
  | .emergencySecurityCourier | .salesOrPurchasingAgent | .paidPassengers
  | .paidServiceRentalOrDrivingSchool | .commercialStock | .operatingLeaseToCustomer => true
  | .ordinary | .testDriveOrDemonstration => false

def VehicleUse.uncappedDepreciation : VehicleUse → Bool
  | .emergencySecurityCourier | .salesOrPurchasingAgent | .paidPassengers
  | .paidServiceRentalOrDrivingSchool | .testDriveOrDemonstration | .operatingLeaseToCustomer => true
  | .ordinary | .commercialStock => false

/-- Otherwise deductible running costs of a vehicle owned/used by the taxpayer.
    HG pct. 16 includes unrecovered VAT in the input and excludes depreciation.
    Seats include the driver. Purely personal costs have no business deduction. -/
def vehicleExpense (eligibleCost : Lei) (kg seats : Nat) (exclusiveBusiness : Bool)
    (activity : VehicleUse) : Lei :=
  if kg ≤ 3500 ∧ seats ≤ 9 ∧ !exclusiveBusiness ∧ !activity.fullOperatingExpense
  then eligibleCost / 2 else eligibleCost

/-- Art. 28(14). Each calculation is for one passenger vehicle for one month. -/
def monthlyVehicleDepreciation (scheduled : Lei) (m1 : Bool) (seats : Nat)
    (activity : VehicleUse) : Lei :=
  if m1 && decide (seats ≤ 9) && !activity.uncappedDepreciation
  then min scheduled 1500 else scheduled

theorem ordinary_m1_monthly_cap (scheduled : Lei) (seats : Nat) (h : seats ≤ 9) :
    monthlyVehicleDepreciation scheduled true seats .ordinary ≤ 1500 := by
  simpa [monthlyVehicleDepreciation, VehicleUse.uncappedDepreciation, h] using
    (Std.min_le_right : min scheduled 1500 ≤ 1500)

theorem mixed_car_and_exempt_uses :
    vehicleExpense 4000 3500 9 false .ordinary = 2000 ∧
    vehicleExpense 4000 3500 9 true .ordinary = 4000 ∧
    vehicleExpense 4000 3500 9 false .paidPassengers = 4000 ∧
    monthlyVehicleDepreciation 4000 true 9 .ordinary = 1500 ∧
    monthlyVehicleDepreciation 4000 true 9 .testDriveOrDemonstration = 4000 := by decide +kernel

inductive ListingExpense where
  | admission | maintenance (fiscalYearsAfterAdmission : Nat)
  deriving DecidableEq

/-- Art. 25(14). Additional deduction only. Maintenance qualifies in the first
    fiscal (including modified fiscal) year after admission. -/
def extraListingDeduction (booked : Lei) (regulatedMarketOrMtf roOrInfoExchangeState : Bool)
    (kind : ListingExpense) : Lei :=
  if regulatedMarketOrMtf && roOrInfoExchangeState &&
    (kind == .admission || kind == .maintenance 1) then booked / 2 else 0

theorem listing_window :
    extraListingDeduction 10000 true true .admission = 5000 ∧
    extraListingDeduction 10000 true true (.maintenance 1) = 5000 ∧
    extraListingDeduction 10000 true true (.maintenance 2) = 0 ∧
    extraListingDeduction 10000 true false .admission = 0 := by decide +kernel

/-- Art. 25(4)(a),(b),(i). Ordinary business expenses are already substantiated.
    Public-authority contractual charges enter under the normal expense rules. -/
inductive ExpenseKind where
  | qualifyingBusiness | ownCorporateTax | statutoryAuthorityFine | sponsorship

def deductibleExpense (amount : Lei) : ExpenseKind → Lei
  | .qualifyingBusiness => amount
  | .ownCorporateTax | .statutoryAuthorityFine | .sponsorship => 0

theorem fines_cit_sponsorship_addback (amount : Lei) :
    deductibleExpense amount .statutoryAuthorityFine = 0 ∧
    deductibleExpense amount .ownCorporateTax = 0 ∧ deductibleExpense amount .sponsorship = 0 :=
  ⟨rfl, rfl, rfl⟩

structure SponsorshipRelief where
  taxCredit : Lei
  carryforward : Lei
  deriving DecidableEq

/-- For current eligible sponsorship/patronage. A nonprofit or religious beneficiary
    must appear in the register on the contract date. The ordinary turnover rule
    uses the statutory 0.75%, superseding the HG pct. 18(2) worked example. -/
def sponsorship (paid turnover citDue : Lei) (requiresRegistry registeredAtContract : Bool) :
    SponsorshipRelief :=
  let cap := min (turnover * 75 / 10000) (citDue * 20 / 100)
  ⟨if requiresRegistry && !registeredAtContract then 0 else min paid cap, 0⟩

theorem sponsorship_limits (paid turnover cit : Lei) (requiresRegistry registered : Bool) (h : 0 ≤ paid)
    (ht : 0 ≤ turnover * 75 / 10000) (hc : 0 ≤ cit * 20 / 100) :
    let relief := sponsorship paid turnover cit requiresRegistry registered
    relief.taxCredit ≤ paid ∧ relief.taxCredit ≤ turnover * 75 / 10000 ∧
    relief.taxCredit ≤ cit * 20 / 100 ∧ relief.carryforward = 0 := by
  cases requiresRegistry <;> cases registered <;> simp [sponsorship] <;> grind

theorem sponsorship_three_ceiling_cases :
    sponsorship 10000 1000000 60000 true true = ⟨7500, 0⟩ ∧
    sponsorship 10000 1000000 20000 false false = ⟨4000, 0⟩ ∧
    sponsorship 1000 1000000 60000 true true = ⟨1000, 0⟩ ∧
    sponsorship 1000 1000000 60000 true false = ⟨0, 0⟩ := by decide +kernel

/-- Art. 26(1)(a), HG pct. 19(1). YTD deduction on YTD additions; openingReserve
    is the balance already constituted before these additions. -/
def legalReserveDeduction (profit citExpense bookedAddition openingReserve paidInCapital : Lei) : Lei :=
  min bookedAddition (min (max 0 (profit + citExpense) * 5 / 100)
    (max 0 (paidInCapital / 5 - openingReserve)))

theorem reserve_within_limits (p t addition opening capital : Lei) :
    legalReserveDeduction p t addition opening capital ≤ max 0 (p + t) * 5 / 100 ∧
    legalReserveDeduction p t addition opening capital ≤ max 0 (capital / 5 - opening) := by
  unfold legalReserveDeduction
  grind

theorem reserve_headroom :
    legalReserveDeduction 95000 5000 7000 15000 100000 = 5000 ∧
    legalReserveDeduction 95000 5000 7000 18500 100000 = 1500 ∧
    legalReserveDeduction 95000 5000 7000 21000 100000 = 0 := by decide +kernel

inductive DebtorProceeding where
  | ordinary | companyBankruptcyByCourt | individualInsolvencyPlan
  | individualLiquidation | individualSimplifiedInsolvency
  deriving DecidableEq

/-- Art. 26(1)(c),(j),(11),(12). Ordinary trade receivables, outside the sectoral
    categories (d)-(f),(h),(i). The 30% applies to the booked adjustment. For the
    100% limb, cap the booked adjustment at the face value. An ordinary pre-2024
    claim needs its applicable historical regime (none). -/
def receivableImpairment (booked face : Lei) (registered daysPastDue : Nat)
    (thirdPartyGuaranteed affiliated : Bool) (proceeding : DebtorProceeding) : Option Lei :=
  if thirdPartyGuaranteed || affiliated then some 0
  else if proceeding != .ordinary then some (min booked face)
  else if registered < 20240101 then none
  else some (if 270 < daysPastDue then booked * 30 / 100 else 0)

theorem guaranteed_impairment_zero (b f : Lei) (d age : Nat) (a : Bool) (p : DebtorProceeding) :
    receivableImpairment b f d age true a p = some 0 := rfl

theorem impairment_age_and_proceeding :
    receivableImpairment 600 1000 20240101 270 false false .ordinary = some 0 ∧
    receivableImpairment 600 1000 20240101 271 false false .ordinary = some 180 ∧
    receivableImpairment 1000 1000 20240101 0 false false .companyBankruptcyByCourt = some 1000 ∧
    receivableImpairment 1000 1000 20240101 300 false true .companyBankruptcyByCourt = some 0 := by
  decide +kernel

/-- Art. 28(2)(b), OUG 8/2026, 25 February 2026. Thresholds for the two regimes
    in this snapshot. Any subsequent indexation needs its government decision. -/
def entryThreshold (entryDate : Nat) : Lei :=
  if entryDate < 20260225 then 2500 else 5000

/-- Ordinary tangible property, already outside the exclusions in 28(4). Under
    28(21) and HG pct. 31 below-threshold property may separately elect depreciation. -/
def ordinaryFixedAsset (entryDate : Nat) (entryValue : Lei) (qualifiedBusinessUse : Bool)
    (lifeMonths : Nat) : Bool :=
  qualifiedBusinessUse && decide (12 < lifeMonths ∧ entryThreshold entryDate ≤ entryValue)

structure Recovery where
  balance : Lei
  monthsRemaining : Nat
  deriving DecidableEq

/-- Art. 45(21^3). Calendar-year taxpayers use 31 December 2025. A modified
    year uses its actual last day in 2026. Disposal dates are the first day
    outside the estate. The carried balance retains its remaining normal life. -/
inductive InventoryYear where
  | calendar | modified (lastDay : Nat)

def InventoryYear.transitionDate : InventoryYear → Option Nat
  | .calendar => some 20251231
  | .modified last => if 20260101 ≤ last ∧ last ≤ 20261231 then some last else none

def transitionalRecovery (year : InventoryYear) (entryDay : Nat) (disposalDay : Option Nat)
    (entryValue : Lei) (r : Recovery) : Option Recovery := do
  let cutoff ← year.transitionDate
  let retained := disposalDay.all (cutoff < ·)
  if entryDay ≤ cutoff ∧ retained ∧ 2500 ≤ entryValue ∧ entryValue ≤ 5000 ∧ 0 < r.monthsRemaining
  then some r else none

theorem threshold_switch_and_recovery :
    ordinaryFixedAsset 20260224 2500 true 13 = true ∧
    ordinaryFixedAsset 20260225 4999 true 60 = false ∧
    ordinaryFixedAsset 20260225 5000 true 60 = true ∧
    ordinaryFixedAsset 20260225 5000 true 12 = false ∧
    transitionalRecovery .calendar 20251231 none 4000 ⟨2100, 30⟩ = some ⟨2100, 30⟩ ∧
    transitionalRecovery .calendar 20260101 none 4000 ⟨2100, 30⟩ = none ∧
    transitionalRecovery (.modified 20260331) 20260101 none 4000 ⟨2000, 25⟩ = some ⟨2000, 25⟩ ∧
    transitionalRecovery (.modified 20260331) 20260101 (some 20260331) 4000 ⟨2000, 25⟩ = none := by decide +kernel

inductive AssetKind where
  | construction | technologyOrComputers | other
  deriving DecidableEq

inductive DepMethod where
  | straightLine | declining | accelerated
  deriving DecidableEq

/-- Ordinary elections in Art. 28(5). The distinct optional 2026 superaccelerated
    regime in 28(8^1)-(8^3) falls outside these three methods. -/
def methodAllowed (asset : AssetKind) (method : DepMethod) : Bool :=
  match asset with
  | .construction => method == .straightLine
  | .technologyOrComputers => true
  | .other => method != .accelerated

def decliningFactor (normalYears : Nat) : Rat :=
  if normalYears ≤ 5 then 3 / 2 else if normalYears ≤ 10 then 2 else 5 / 2

/-- Art. 28(6)-(8), per complete use year. Art. 28(12)(a) starts ordinary monthly
    recovery the month after commissioning. HG pct. 25 switches to residual
    straight-line once that amount equals/exceeds declining-balance depreciation. -/
def annualDepreciation (asset : AssetKind) (method : DepMethod) (entry remaining electedFirst : Lei)
    (normalYears yearsLeft : Nat) : Option Lei :=
  if !methodAllowed asset method ∨ normalYears < 2 ∨ yearsLeft = 0 ∨ normalYears < yearsLeft
  then none
  else some (min remaining (match method with
    | .straightLine => entry / normalYears
    | .declining => max (remaining * decliningFactor normalYears / normalYears) (remaining / yearsLeft)
    | .accelerated => if normalYears = yearsLeft then min electedFirst (entry / 2)
                      else remaining / yearsLeft))

theorem ordinary_construction_only_linear (m : DepMethod) :
    methodAllowed .construction m = true ↔ m = .straightLine := by cases m <;> decide +kernel

theorem depreciation_examples :
    annualDepreciation .construction .straightLine 350000 350000 0 10 10 = some 35000 ∧
    annualDepreciation .construction .accelerated 350000 350000 100000 10 10 = none ∧
    decliningFactor 5 = 3/2 ∧ decliningFactor 6 = 2 ∧ decliningFactor 10 = 2 ∧
    decliningFactor 11 = 5/2 ∧
    annualDepreciation .other .declining 350000 350000 0 10 10 = some 70000 ∧
    annualDepreciation .other .declining 350000 114688 0 10 5 = some (114688/5) ∧
    annualDepreciation .technologyOrComputers .accelerated 10000 10000 8000 5 5 = some 5000 ∧
    annualDepreciation .technologyOrComputers .accelerated 10000 6000 0 5 4 = some 1500 := by
  decide +kernel

/-! ## Arts. 32 and 33. Asset-level relief and shareholder relief have different tests. -/

/-- Art. 33(1),(2) point 12. The company tests must hold for every participant. -/
structure MemberCompanies where
  includesRomanianCompany : Bool
  memberStateCount : Nat
  allAnnexThreeForms : Bool
  allEuTaxResidentIncludingTreaties : Bool
  allSubjectToListedOrEquivalentTaxWithoutElectionOrExemption : Bool
  deriving DecidableEq

inductive ReorgScope where
  | domestic (allRomanianLegalPersons : Bool)
  | crossBorder (companies : MemberCompanies)
  deriving DecidableEq

structure ReorgExclusions where
  legallyEstablishedTaxFraudOrEvasion : Bool
  losesExistingEmployeeRepresentation : Bool
  equivalentEuRepresentationRulesApply : Bool
  deriving DecidableEq

/-- Art. 32(1),(7) and Art. 33(1),(12) for mergers, divisions, asset and share deals. -/
def reorgAvailable (scope : ReorgScope) (x : ReorgExclusions) : Bool :=
  !x.legallyEstablishedTaxFraudOrEvasion && (match scope with
    | .domestic residents => residents
    | .crossBorder c =>
      c.includesRomanianCompany && decide (2 ≤ c.memberStateCount) && c.allAnnexThreeForms &&
      c.allEuTaxResidentIncludingTreaties && c.allSubjectToListedOrEquivalentTaxWithoutElectionOrExemption &&
      (!x.losesExistingEmployeeRepresentation || x.equivalentEuRepresentationRulesApply))

/-- The basis for the cash ceiling is the nominal or equivalent accounting par
    value of shares issued. It is independent of market value and fiscal basis. -/
def withinCashBoot (cash nominal : Lei) : Bool := decide (10 * cash ≤ nominal)

/-- The merger and full division constructors denote transfers of all assets and
    liabilities upon dissolution without liquidation, for the statutory shares.
    Share issues in EU divisions are proportional. An independent branch is
    assessed at the transferor under HG pct. 34-35. -/
inductive AssetDeal where
  | merger (cash nominal : Lei)
  | absorptionBySoleOwner
  | fullDivision (cash nominal : Lei)
  | partialDivision (independentBranchTransferred branchRetained : Bool) (cash nominal : Lei)
  | assetContribution (wholeBusinessOrIndependentBranch sharesOnly : Bool)
  deriving DecidableEq

def AssetDeal.qualifies : AssetDeal → Bool
  | .merger c n | .fullDivision c n => withinCashBoot c n
  | .absorptionBySoleOwner => true
  | .partialDivision transferred retained c n => transferred && retained && withinCashBoot c n
  | .assetContribution branch equity => branch && equity

structure FiscalPosition where
  basis : Lei
  remainingMonths : Nat
  depreciationMethod : DepMethod
  deriving DecidableEq

structure Rollover where
  gainRecognizedNow : Lei
  receivingPosition : FiscalPosition
  deriving DecidableEq

/-- Arts. 32(2),(3),(6), 33(2) point 4, (3),(4),(9). A successful transfer
    preserves the fiscal ledger. The EU PE must be in the transferor's state and
    contribute to its tax base. A failed test leaves ordinary tax treatment open. -/
def assetRollover (scope : ReorgScope) (x : ReorgExclusions) (deal : AssetDeal)
    (contributesToTaxBase integratedIntoTransferorStatePE continuesDepreciationAndGains : Bool)
    (old : FiscalPosition) : Option Rollover :=
  let peOk := match scope with
    | .domestic _ => true
    | .crossBorder _ => integratedIntoTransferorStatePE
  if reorgAvailable scope x && deal.qualifies && contributesToTaxBase &&
      peOk && continuesDepreciationAndGains then some ⟨0, old⟩ else none

/-- Arts. 32(1)(e),(4),(6)(c) and 33(2) point 6,(8). Consideration consists of
    newly issued shares and permitted cash. Ownership includes retaining an existing
    majority while acquiring a further stake. There is no PE condition on a share swap. -/
def shareExchangeNeutral (scope : ReorgScope) (x : ReorgExclusions)
    (obtainsOrIncreasesMajority : Bool) (cash nominal oldBasis newBasis : Lei) : Bool :=
  reorgAvailable scope x && obtainsOrIncreasesMajority && withinCashBoot cash nominal &&
    (match scope with
    | .domestic _ => decide (newBasis = oldBasis)
    | .crossBorder _ => decide (newBasis ≤ oldBasis))

/-- Art. 33(11)(a),(b). SE/SCE moves its registered office from Romania to
    another member state without liquidation or forming a new company. -/
def registeredOfficeRollover (qualifyingOfficeMove inRomanianPE contributesToRomanianTaxBase
    continuesDepreciationAndGains : Bool) (old : FiscalPosition) : Option Rollover :=
  if qualifyingOfficeMove && inRomanianPE && contributesToRomanianTaxBase &&
    continuesDepreciationAndGains then some ⟨0, old⟩ else none

theorem rollover_preserves_position (s : ReorgScope) (x : ReorgExclusions) (d : AssetDeal)
    (b pe cont : Bool) (old : FiscalPosition) (r : Rollover)
    (h : assetRollover s x d b pe cont old = some r) :
    r.gainRecognizedNow = 0 ∧ r.receivingPosition = old := by
  unfold assetRollover at h
  split at h <;> simp_all <;> grind

theorem cross_border_assets_need_pe (c : MemberCompanies) (x : ReorgExclusions)
    (d : AssetDeal) (base cont : Bool) (p : FiscalPosition) :
    assetRollover (.crossBorder c) x d base false cont p = none := by simp [assetRollover]

theorem established_fraud_excludes_relief (s : ReorgScope) (employee eqv : Bool) :
    reorgAvailable s ⟨true, employee, eqv⟩ = false := rfl

theorem reorganization_boundaries :
    let eu := ReorgScope.crossBorder ⟨true, 2, true, true, true⟩
    let clear : ReorgExclusions := ⟨false, false, false⟩
    let old : FiscalPosition := ⟨75000, 48, .declining⟩
    assetRollover eu clear (.merger 1000 10000) true true true old = some ⟨0, old⟩ ∧
    assetRollover eu clear (.merger 1001 10000) true true true old = none ∧
    assetRollover eu clear (.partialDivision true false 0 10000) true true true old = none ∧
    assetRollover eu clear .absorptionBySoleOwner true true false old = none ∧
    reorgAvailable eu ⟨false, true, false⟩ = false ∧
    reorgAvailable eu ⟨false, true, true⟩ = true ∧
    shareExchangeNeutral eu clear true 0 10000 8000 7000 = true ∧
    shareExchangeNeutral (.domestic true) clear true 0 10000 8000 7000 = false ∧
    registeredOfficeRollover true false true true old = none := by decide +kernel

/-! ## Arts. 40^1 and 40^2. Exceeding borrowing costs and their indefinite carryforward. -/

/-- Art. 40^1 point 2. Inputs include economically equivalent interest items.
    Remove both income and costs of qualifying EU public infrastructure (40^2(6))
    before computing the excess subject to limitation. -/
def exceedingBorrowingCosts (borrowingCosts interestIncome : Lei) : Lei :=
  max 0 (borrowingCosts - interestIncome)

/-- Art. 40^2(2). The excess in this addback belongs to the current period. -/
def taxEBITDA (bookProfit exemptIncome citExpense currentExcess taxDepreciation : Lei) : Lei :=
  bookProfit - exemptIncome + citExpense + currentExcess + taxDepreciation

/-- Direct and indirect rights in the same entity, expressed as percentages. -/
structure ControlRights where
  votesPct : Rat
  capitalPct : Rat
  profitsPct : Rat
  deriving DecidableEq

/-- Art. 40^1 point 4. At least 25% of any of the three rights. -/
def ControlRights.associatedStake (r : ControlRights) : Bool :=
  decide (25 ≤ r.votesPct ∨ 25 ≤ r.capitalPct ∨ 25 ≤ r.profitsPct)

inductive AssociationLink where
  | eitherDirection (rights : ControlRights)
  | commonHolder (inTaxpayer inOtherEntity : ControlRights)
  deriving DecidableEq

def AssociationLink.associated : AssociationLink → Bool
  | .eitherDirection r => r.associatedStake
  | .commonHolder t o => t.associatedStake && o.associatedStake

structure Borrower where
  inConsolidatedGroup : Bool
  enterpriseLinks : List AssociationLink
  hasPermanentEstablishment : Bool
  exemptFinancialInstitutionFromAffiliateSublimit : Bool
  deriving DecidableEq

def Borrower.standalone (b : Borrower) : Bool :=
  !(b.inConsolidatedGroup || b.enterpriseLinks.any AssociationLink.associated || b.hasPermanentEstablishment)

/-- Period-close BNR rate in lei per EUR. The EUR 500,000 sublimit sits inside
    the EUR 1,000,000 ceiling. The two buckets contain already allocated net costs. -/
structure CostBuckets where
  affiliatedNonAsset : Lei
  other : Lei
  deriving DecidableEq

def CostBuckets.total (c : CostBuckets) : Lei := c.affiliatedNonAsset + c.other

def CostBuckets.plus (a b : CostBuckets) : CostBuckets :=
  ⟨a.affiliatedNonAsset + b.affiliatedNonAsset, a.other + b.other⟩

def affiliateAllowance (b : Borrower) (rate : Rat) (c : CostBuckets) : Lei :=
  if b.exemptFinancialInstitutionFromAffiliateSublimit then c.affiliatedNonAsset
  else min c.affiliatedNonAsset (500000 * rate)

def safeHarbour (b : Borrower) (rate : Rat) (c : CostBuckets) : Lei :=
  min (1000000 * rate) (c.other + affiliateAllowance b rate c)

structure BorrowingAssessment where
  deductible : Lei
  carried : Lei
  deriving DecidableEq

/-- Art. 40^2(1)-(5),(7). Opening carry joins the current buckets. Negative
    EBITDA adds no capacity. Carry has no expiry and faces the limits again. -/
def assessBorrowing (b : Borrower) (rate ebitda : Rat) (opening current : CostBuckets) :
    BorrowingAssessment :=
  let pool := opening.plus current
  let allowed := if b.standalone then pool.total
    else min pool.total (safeHarbour b rate pool + max 0 ebitda * 30 / 100)
  ⟨allowed, pool.total - allowed⟩

/-- Art. 40^2(7^1). Attribute the unpaid balance in proportion to each excess
    *before* applying the 30% limit. The caller supplies the actual affiliated
    share of the joint safe harbour. Check that the allocation fits both buckets
    and both ceilings. This avoids assuming a priority between categories. -/
def nextCarry (b : Borrower) (rate ebitda : Rat) (opening current : CostBuckets)
    (affiliatedSheltered : Lei) : Option CostBuckets :=
  let pool := opening.plus current
  let safe := safeHarbour b rate pool
  let carried := (assessBorrowing b rate ebitda opening current).carried
  if carried = 0 then some ⟨0, 0⟩
  else if 0 ≤ affiliatedSheltered ∧ affiliatedSheltered ≤ affiliateAllowance b rate pool ∧
      0 ≤ safe - affiliatedSheltered ∧ safe - affiliatedSheltered ≤ pool.other then
    let affiliated := carried * (pool.affiliatedNonAsset - affiliatedSheltered) / (pool.total - safe)
    some ⟨affiliated, carried - affiliated⟩
  else none

theorem safe_harbour_joint_cap (b : Borrower) (fx : Rat) (c : CostBuckets) :
    safeHarbour b fx c ≤ 1000000 * fx := Std.min_le_left

theorem borrowing_costs_conserved (b : Borrower) (fx e : Rat) (a c : CostBuckets) :
    let r := assessBorrowing b fx e a c
    r.deductible + r.carried = (a.plus c).total := by
  simp only [assessBorrowing]
  grind

theorem standalone_full_deduction (b : Borrower) (h : b.standalone = true)
    (fx e : Rat) (a c : CostBuckets) :
    assessBorrowing b fx e a c = ⟨(a.plus c).total, 0⟩ := by
  simp [assessBorrowing, h, Rat.sub_self]

theorem carry_allocation_preserves_total (b : Borrower) (fx e : Rat) (a c next : CostBuckets)
    (allocated : Lei) (h : nextCarry b fx e a c allocated = some next) :
    next.total = (assessBorrowing b fx e a c).carried := by
  dsimp only [nextCarry] at h
  split at h <;> (try split at h) <;> simp_all [CostBuckets.total] <;> grind

theorem association_and_standalone_boundaries :
    Borrower.standalone ⟨false, [.eitherDirection ⟨0, 0, 24⟩], false, false⟩ = true ∧
    Borrower.standalone ⟨false, [.eitherDirection ⟨25, 0, 0⟩], false, false⟩ = false ∧
    Borrower.standalone ⟨false, [.commonHolder ⟨0, 25, 0⟩ ⟨0, 0, 25⟩], false, false⟩ = false ∧
    Borrower.standalone ⟨false, [], true, false⟩ = false ∧
    Borrower.standalone ⟨true, [], false, false⟩ = false := by decide +kernel

theorem borrowing_thresholds_and_reuse :
    let group : Borrower := ⟨true, [.eitherDirection ⟨0, 25, 0⟩], false, false⟩
    let zero : CostBuckets := ⟨0, 0⟩
    let fx := (5 : Rat)
    exceedingBorrowingCosts 100 150 = 0 ∧ taxEBITDA (-100) 50 10 200 40 = 100 ∧
    assessBorrowing group fx (-10) zero ⟨3000000, 0⟩ = ⟨2500000, 500000⟩ ∧
    assessBorrowing group fx 1000000 zero ⟨3000000, 3000000⟩ = ⟨5300000, 700000⟩ ∧
    nextCarry group fx 1000000 zero ⟨3000000, 3000000⟩ 2500000 = some ⟨350000, 350000⟩ ∧
    assessBorrowing group fx 0 ⟨350000, 350000⟩ zero = ⟨700000, 0⟩ ∧
    assessBorrowing { group with exemptFinancialInstitutionFromAffiliateSublimit := true }
      fx 0 zero ⟨6000000, 0⟩ = ⟨5000000, 1000000⟩ ∧
    assessBorrowing ⟨false, [], false, false⟩ fx 0 zero ⟨0, 6000000⟩ = ⟨6000000, 0⟩ := by
  decide +kernel

/-! ## Art. 40^3. Assess the gain before determining how the tax may be paid. -/

inductive Destination where
  | eu | thirdEEA (equivalentRecoveryAssistance : Bool) | otherThirdState
  deriving DecidableEq

def Destination.inEUorEEA : Destination → Bool
  | .eu | .thirdEEA _ => true
  | .otherThirdState => false

def Destination.eligibleForExitInstalments : Destination → Bool
  | .eu => true
  | .thirdEEA agreement => agreement
  | .otherThirdState => false

/-- Art. 40^3(11). Only the listed financing, collateral, prudential capital or
    liquidity transfers can use the evidenced return-to-Romania window. -/
inductive AssetMovement where
  | ordinary
  | listedTemporaryPurpose (establishedReturnInMonths : Option Nat)
  deriving DecidableEq

def AssetMovement.temporaryExemption : AssetMovement → Bool
  | .listedTemporaryPurpose (some months) => decide (months ≤ 12)
  | _ => false

/-- Arts. 40^1 points 8-10 and 40^3(3). All routes go from Romania to a foreign
    destination. An internal asset transfer retains legal or economic ownership. -/
inductive ExitRoute where
  | headOfficeToForeignPE (losesRomanianTaxRight : Bool) (move : AssetMovement)
  | romanianPEToForeignOfficeOrPE (losesRomanianTaxRight : Bool) (move : AssetMovement)
  | residenceAbroad (assetStillLinkedToRomanianPE : Bool)
  | romanianPEBusinessAbroad (losesRomanianTaxRight : Bool)
  deriving DecidableEq

def ExitRoute.taxable : ExitRoute → Bool
  | .headOfficeToForeignPE loses m | .romanianPEToForeignOfficeOrPE loses m =>
    loses && !m.temporaryExemption
  | .residenceAbroad retained => !retained
  | .romanianPEBusinessAbroad loses => loses

structure ExitAssessment where
  tax : Lei
  recoverableSameNatureLoss : Lei
  deriving DecidableEq

/-- Art. 40^3(1), Art. 17. Inputs aggregate the in-scope assets of the period.
    A negative difference is recoverable against like gains under Art. 31. -/
def assessExit (route : ExitRoute) (market fiscal : Lei) : ExitAssessment :=
  if route.taxable then ⟨max 0 (market - fiscal) * 16 / 100, max 0 (fiscal - market)⟩
  else ⟨0, 0⟩

structure ExitProcedure where
  bankruptOrLiquidating : Bool
  oldestArrearsInDays : Nat
  arrearsIncludingExitTax : Lei
  jointLiabilityArt42_10 : Bool
  guaranteeProvidedWithinTenDays : Bool
  deriving DecidableEq

/-- Art. 40^3(4)-(5). Payment principal only. Offset under Art. 167 of the
    procedure code is removed before scheduling. Interest under (4^3) is separate. -/
structure ExitPayments where
  offset : Lei
  dueNow : Lei
  annualPrincipal : Lei
  instalments : Nat
  deriving DecidableEq

def exitPayments (tax offsettable : Lei) (d : Destination) (procedure : ExitProcedure)
    (electInstalments : Bool) : ExitPayments :=
  let offset := min tax offsettable
  let balance := tax - offset
  let risk := 90 < procedure.oldestArrearsInDays ∨ 20000 < procedure.arrearsIncludingExitTax
  let secured := !decide risk || procedure.jointLiabilityArt42_10 || procedure.guaranteeProvidedWithinTenDays
  if 0 < balance ∧ electInstalments ∧ d.eligibleForExitInstalments ∧
    !procedure.bankruptOrLiquidating ∧ secured then ⟨offset, 0, balance / 5, 5⟩
  else ⟨offset, balance, 0, 0⟩

theorem retained_romanian_pe_excludes_exit (market fiscal : Lei) :
    assessExit (.residenceAbroad true) market fiscal = ⟨0, 0⟩ := rfl

theorem exit_instalments_preserve_principal (tax offset : Lei) (d : Destination)
    (p : ExitProcedure) (elect : Bool) :
    let plan := exitPayments tax offset d p elect
    plan.offset + plan.dueNow + plan.instalments * plan.annualPrincipal = tax := by
  dsimp only [exitPayments]
  split <;> dsimp <;> grind

theorem exit_assessment_and_payment :
    let p : ExitProcedure := ⟨false, 0, 0, false, false⟩
    let route := ExitRoute.headOfficeToForeignPE true .ordinary
    assessExit route 250000 150000 = ⟨16000, 0⟩ ∧
    assessExit route 90000 100000 = ⟨0, 10000⟩ ∧
    assessExit (.headOfficeToForeignPE true (.listedTemporaryPurpose (some 12)))
      250000 150000 = ⟨0, 0⟩ ∧
    assessExit (.headOfficeToForeignPE true (.listedTemporaryPurpose (some 13)))
      250000 150000 = ⟨16000, 0⟩ ∧
    exitPayments 16000 0 .eu p true = ⟨0, 0, 3200, 5⟩ ∧
    exitPayments 16000 1000 (.thirdEEA true) p true = ⟨1000, 0, 3000, 5⟩ ∧
    exitPayments 16000 0 (.thirdEEA false) p true = ⟨0, 16000, 0, 0⟩ ∧
    exitPayments 16000 0 .eu { p with oldestArrearsInDays := 91 } true = ⟨0, 16000, 0, 0⟩ := by
  decide +kernel

/-! ## Art. 40^4. All facts and circumstances are evaluated for each arrangement or part. -/

structure Arrangement where
  taxAdvantageAMainPurpose : Bool
  advantageDefeatsTaxProvisionPurpose : Bool
  validCommercialReasonsReflectingEconomicReality : Bool
  deriving DecidableEq

def disregard (a : Arrangement) : Bool :=
  a.taxAdvantageAMainPurpose && a.advantageDefeatsTaxProvisionPurpose &&
    !a.validCommercialReasonsReflectingEconomicReality

/-- Para. (3) uses the Title II calculation after disregarding the abusive part. -/
def liabilityUnderGAAR (a : Arrangement) (asStructured underTitleIIWithoutArrangement : Lei) : Lei :=
  if disregard a then underTitleIIWithoutArrangement else asStructured

theorem gaar_requires_all_three (a : Arrangement) :
    disregard a = true ↔ a.taxAdvantageAMainPurpose = true ∧
      a.advantageDefeatsTaxProvisionPurpose = true ∧
      a.validCommercialReasonsReflectingEconomicReality = false := by
  obtain ⟨p, d, g⟩ := a
  cases p <;> cases d <;> cases g <;> decide +kernel

theorem gaar_liability_examples :
    liabilityUnderGAAR ⟨true, true, false⟩ 1000 5500 = 5500 ∧
    liabilityUnderGAAR ⟨true, true, true⟩ 1000 5500 = 1000 ∧
    liabilityUnderGAAR ⟨true, false, false⟩ 1000 5500 = 1000 := by decide +kernel

/-! ## Art. 40^5. Status, exceptions to status, and exceptions to inclusion. -/

/-- Art. 40^5(1)(a). Aggregate the taxpayer and associated enterprises' rights.
    Any one right strictly above 50% suffices. -/
def ControlRights.majority (r : ControlRights) : Bool :=
  decide (50 < r.votesPct ∨ 50 < r.capitalPct ∨ 50 < r.profitsPct)

/-- Para. (1)(b). Exclude a PE exempt or untaxed by the CFC jurisdiction when
    preparing the comparison. Doubling actual tax avoids rounding half the notional tax. -/
def lowForeignTax (actual notionalRomanianCIT : Lei) : Bool :=
  decide (2 * actual < notionalRomanianCIT)

theorem low_tax_equivalent_to_statute (paid ro : Lei) :
    lowForeignTax paid ro = true ↔ paid < ro - paid := by
  simp only [lowForeignTax, decide_eq_true_eq]
  grind

/-- Para. (2) also reaches a Romanian CIT payer's own foreign PE whose profits
    are exempt or outside tax in Romania. Its own income is fully attributable. -/
inductive ForeignSubject where
  | company (groupRights : ControlRights) (taxpayerParticipationPct : Rat)
  | ownForeignPE (profitsExemptOrUntaxedInRomania : Bool)
  deriving DecidableEq

def ForeignSubject.controlled : ForeignSubject → Bool
  | .company group _ => group.majority
  | .ownForeignPE exempt => exempt

def ForeignSubject.attributionPct : ForeignSubject → Rat
  | .company _ share => share
  | .ownForeignPE _ => 100

/-- Art. 40^5(3)(a)-(f). Last category is invoicing on associated-enterprise
    purchases and resales that add little or no economic value. Aggregate each
    income stream once. -/
structure ListedIncome where
  financialAssetIncome : Lei
  intellectualPropertyIncome : Lei
  dividendsAndShareDisposals : Lei
  financeLeasing : Lei
  insuranceBankingOtherFinancial : Lei
  lowValueAssociatedInvoicing : Lei
  deriving DecidableEq

def ListedIncome.total (i : ListedIncome) : Lei :=
  i.financialAssetIncome + i.intellectualPropertyIncome + i.dividendsAndShareDisposals +
  i.financeLeasing + i.insuranceBankingOtherFinancial + i.lowValueAssociatedInvoicing

structure CFCPeriod where
  subject : ForeignSubject
  foreignTaxPaid : Lei
  notionalRomanianCIT : Lei
  totalRevenue : Lei
  listedRevenue : ListedIncome
  financialUndertaking : Bool
  listedRevenueFromTaxpayerAndAssociates : Lei
  location : Destination
  substantialActivityEvidencedByPeopleEquipmentAssetsPremises : Bool
  undistributedListedIncome : ListedIncome
  deriving DecidableEq

/-- Paras. (1),(2),(5). Both one-third tests use total period revenue as denominator.
    The general test includes distributed revenue in the numerator if listed. -/
def isCFC (c : CFCPeriod) : Bool :=
  c.subject.controlled && lowForeignTax c.foreignTaxPaid c.notionalRomanianCIT &&
    decide (c.totalRevenue < 3 * c.listedRevenue.total) &&
    (!c.financialUndertaking || decide (c.totalRevenue < 3 * c.listedRevenueFromTaxpayerAndAssociates))

/-- Paras. (3),(4),(6),(7). Use the Romanian tax period containing the foreign
    year end. The EU/EEA substance exception suppresses inclusion while preserving
    status. Only the taxpayer's own participation attributes the undistributed income. -/
def cfcInclusion (c : CFCPeriod) : Lei :=
  let activeEEA := c.location.inEUorEEA && c.substantialActivityEvidencedByPeopleEquipmentAssetsPremises
  if isCFC c && !activeEEA then c.undistributedListedIncome.total * c.subject.attributionPct / 100
  else 0

theorem cfc_one_third_excluded (c : CFCPeriod) (h : 3 * c.listedRevenue.total ≤ c.totalRevenue) :
    isCFC c = false := by
  have hn : ¬ c.totalRevenue < 3 * c.listedRevenue.total := by grind
  simp [isCFC, hn]

theorem cfc_eea_activity_no_inclusion (c : CFCPeriod) (he : c.location.inEUorEEA = true)
    (ha : c.substantialActivityEvidencedByPeopleEquipmentAssetsPremises = true) :
    cfcInclusion c = 0 := by simp [cfcInclusion, he, ha]

theorem cfc_thresholds_and_carveouts :
    let c : CFCPeriod :=
      { subject := .company ⟨45, 50, 51⟩ 40, foreignTaxPaid := 7999, notionalRomanianCIT := 16000,
        totalRevenue := 30000, listedRevenue := ⟨3000, 9000, 0, 0, 0, 0⟩,
        financialUndertaking := false, listedRevenueFromTaxpayerAndAssociates := 10000,
        location := .otherThirdState, substantialActivityEvidencedByPeopleEquipmentAssetsPremises := true,
        undistributedListedIncome := ⟨1000, 4000, 0, 0, 0, 0⟩ }
    isCFC c = true ∧ cfcInclusion c = 2000 ∧
    isCFC { c with subject := .company ⟨50, 50, 50⟩ 40 } = false ∧
    isCFC { c with foreignTaxPaid := 8000 } = false ∧
    isCFC { c with listedRevenue := ⟨10000, 0, 0, 0, 0, 0⟩ } = false ∧
    isCFC { c with financialUndertaking := true } = false ∧
    isCFC { c with location := .thirdEEA false } = true ∧
    cfcInclusion { c with location := .thirdEEA false } = 0 ∧
    cfcInclusion { c with
      location := .eu
      substantialActivityEvidencedByPeopleEquipmentAssetsPremises := false } = 2000 ∧
    cfcInclusion { c with subject := .ownForeignPE true } = 5000 := by decide +kernel

end BlindProfitDeep
