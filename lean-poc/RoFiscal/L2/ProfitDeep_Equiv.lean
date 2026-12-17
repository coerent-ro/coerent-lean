-- ABOUTME: Blind Equivalence Arbiter comparing Title II Profit Deep SpecA and SpecB (Astra).
-- ABOUTME: Proves 17 universal shared-domain equivalences and 16 kernel-verified separating divergence witnesses adjudicated against fiscal_code_official.json.

import RoFiscal.L2.ProfitDeep_SpecA
import RoFiscal.L2.ProfitDeep_SpecB_Astra

namespace RoFiscal.L2.ProfitDeep_Equiv

open RoFiscal.Core
open RoFiscal.L2.ProfitDeep_SpecA
open BlindProfitDeep

/-!
## 0. Canonical Algebraic & Type Bridges (Core Lean 4.36.0, Zero Mathlib)
-/

private theorem ratMin_eq_min (a b : Rat) : ratMin a b = min a b := by
  unfold ratMin
  change (if a ≤ b then a else b) = (if a ≤ b then a else b)
  rfl

private theorem ratMax_eq_max (a b : Rat) : ratMax a b = max a b := by
  unfold ratMax
  change (if a ≤ b then b else a) = (if a ≤ b then b else a)
  rfl

private theorem ratNonNeg_eq_max (a : Rat) : ratNonNeg a = max 0 a := by
  unfold ratNonNeg
  exact ratMax_eq_max 0 a

private theorem min_comm_rat (a b : Rat) : min a b = min b a := by
  change (if a ≤ b then a else b) = (if b ≤ a then b else a)
  grind

private theorem mul_div_assoc_rat (a b c : Rat) : (b / c) * a = a * b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_comm, Rat.mul_assoc]

private theorem cappedItemsSum_eq_map_min_sum (cap : Rat) :
    ∀ xs : List Rat, (∀ x ∈ xs, 0 ≤ x) →
      cappedItemsSum cap xs = (xs.map (min cap)).sum
  | [], _ => rfl
  | x :: rest, h => by
      have hx : 0 ≤ x := h x (by simp)
      have hrest : ∀ y ∈ rest, 0 ≤ y := fun y hy => h y (by simp [hy])
      unfold cappedItemsSum
      rw [ratNonNeg_of_nonneg x hx, ratMin_eq_min, min_comm_rat x cap,
          cappedItemsSum_eq_map_min_sum cap rest hrest]
      rfl

/-- Canonical bridge from shared `Art. 25(3) lit. l)` vehicle uses (excluding the
    `testDriveOrDemonstration` / `operatingLeaseToCustomer` divergence D1). -/
def vehicleUseToSpecA : VehicleUse → Option VehicleExemptUse
  | .ordinary => none
  | .emergencySecurityCourier => some .emergencySecurityCourier
  | .salesOrPurchasingAgent => some .salesPurchasingAgents
  | .paidPassengers => some .paidPassengerOrTaxi
  | .paidServiceRentalOrDrivingSchool => some .paidServicesRentalDrivingSchool
  | .commercialStock => some .commercialGoods
  | .testDriveOrDemonstration => none
  | .operatingLeaseToCustomer => some .paidServicesRentalDrivingSchool

/-- Canonical bridge from shared `Art. 28(14)` M1 car depreciation uses. -/
def m1UseToSpecA : VehicleUse → Option M1CarExemptCategory
  | .ordinary => none
  | .emergencySecurityCourier => some .emergencySecurityCourier
  | .salesOrPurchasingAgent => some .salesPurchasingTestDriveDemo
  | .testDriveOrDemonstration => some .salesPurchasingTestDriveDemo
  | .paidPassengers => some .paidPassengerOrTaxi
  | .paidServiceRentalOrDrivingSchool => some .paidServicesRentalOpLeaseDrivingSchool
  | .operatingLeaseToCustomer => some .paidServicesRentalOpLeaseDrivingSchool
  | .commercialStock => none

/-- Canonical bridge from SpecB `AssetKind` to SpecA `DepreciationAssetCategory`. -/
def assetKindToSpecA : AssetKind → DepreciationAssetCategory
  | .construction => .building
  | .technologyOrComputers => .techEquipmentSub21
  | .other => .otherTangible

/-- Canonical bridge from SpecB `DepMethod` to SpecA `DepreciationMethod`. -/
def depMethodToSpecA : DepMethod → DepreciationMethod
  | .straightLine => .linear
  | .declining => .decliningBalance
  | .accelerated => .accelerated

/-- Canonical bridge from SpecB `ExitDestination` (`Destination`) to SpecA `ExitDestination`. -/
def destToSpecA : Destination → ExitDestination
  | .eu => .euMemberState
  | .thirdEEA true => .eeaWithMutualAssistance
  | .thirdEEA false => .eeaWithoutMutualAssistance
  | .otherThirdState => .thirdCountry

/-!
## 1. Universal Shared-Domain Equivalence Theorems (E1–E17)
-/

/-- E1 (`Art. 25(3) lit. a)`): Universal protocol deductibility equivalence for all non-negative protocol outlays. -/
theorem equiv_E1_protocol (accountingProfit citExpense protocol : Rat) (hp : 0 ≤ protocol) :
    protocolDeductible accountingProfit citExpense protocol =
    protocolDeduction accountingProfit citExpense protocol := by
  unfold protocolDeductible protocolCap protocolBase protocolDeduction
  rw [ratNonNeg_of_nonneg protocol hp, ratMin_eq_min, ratNonNeg_eq_max, mul_div_assoc_rat]

/-- E2 (`Art. 25(3) lit. b) pct. 3^1`, `Art. 25(13)`): Universal social expense, early education
    (`<= 1,500 lei/mo/child`), and private scholarship (`<= 1,500 lei/scholarship`) equivalence. -/
theorem equiv_E2_social (salary other : Rat) (edu sch : List Rat)
    (hSal : 0 ≤ salary) (hOth : 0 ≤ other)
    (hEdu : ∀ x ∈ edu, 0 ≤ x) (hSch : ∀ x ∈ sch, 0 ≤ x) :
    (evalSocialExpenses ⟨salary, other, edu, sch⟩).deductible =
    socialDeduction salary other edu sch := by
  unfold evalSocialExpenses socialDeduction socialExpenseCap
    earlyEducationChildMonthCapLei privateScholarshipCapLei
  dsimp only
  rw [ratNonNeg_of_nonneg salary hSal, ratNonNeg_of_nonneg other hOth,
      cappedItemsSum_eq_map_min_sum 1500 edu hEdu,
      cappedItemsSum_eq_map_min_sum 1500 sch hSch,
      ratMin_eq_min, mul_div_assoc_rat]

/-- E3 (`Art. 25(3) lit. l)`): Universal vehicle operating expense equivalence (`50%` mixed-use vs `100%`
    exempt/heavy/exclusive) across all non-extra-management vehicles with known business-use status. -/
theorem equiv_E3_vehicle_operating (vid kg seats : Nat) (cost : Rat)
    (hCost : 0 ≤ cost) (excl : Bool) (u : VehicleUse) :
    evalVehicleExpense {
      vehicleId := vid, maxAuthorizedMassKg := kg, passengerSeatsInclDriver := seats,
      exemptUse := vehicleUseToSpecA u, exclusiveBusinessUse := some excl,
      isExtraManagementCar := false, baseOperatingExpense := cost,
      nonDeductibleVat := 0, leasingFxExpense := 0, leasingFxIncome := 0 } =
    .value {
      applicableBase := cost,
      deductible := vehicleExpense cost kg seats excl u,
      nonDeductible := cost - vehicleExpense cost kg seats excl u,
      rateApplied := if kg ≤ 3500 ∧ seats ≤ 9 ∧ !excl ∧ !u.fullOperatingExpense then 1 / 2 else 1 } := by
  have hBase : vehicleApplicableBase {
      vehicleId := vid, maxAuthorizedMassKg := kg, passengerSeatsInclDriver := seats,
      exemptUse := vehicleUseToSpecA u, exclusiveBusinessUse := some excl,
      isExtraManagementCar := false, baseOperatingExpense := cost,
      nonDeductibleVat := 0, leasingFxExpense := 0, leasingFxIncome := 0 } = cost := by
    unfold vehicleApplicableBase
    rw [ratNonNeg_of_nonneg cost hCost]
    have h0 : ratNonNeg 0 = 0 := by decide +kernel
    have hs : (0 : Rat) - 0 = 0 := by decide +kernel
    rw [hs, h0, Rat.add_zero, Rat.add_zero]
  have hHalf : cost * (1 / 2 : Rat) = cost / 2 := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  unfold evalVehicleExpense inVehicle50PctScope vehicleExpense
  rw [hBase]
  cases u <;> cases excl <;> by_cases hkg : kg ≤ 3500 <;> by_cases hst : seats ≤ 9 <;>
    simp only [vehicleUseToSpecA, VehicleUse.fullOperatingExpense, hkg, hst,
               Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
               and_false, false_and, true_and, Option.isSome_none, Option.isSome_some] <;>
    (first
      | (change Verdict.value (VehicleExpenseResult.mk cost (cost * (1 / 2)) (cost - cost * (1 / 2)) (1 / 2)) = _
         rw [hHalf])
      | (change Verdict.value (VehicleExpenseResult.mk cost (cost * 1) (cost - cost * 1) 1) = _
         rw [Rat.mul_one]))

/-- E4 (`Art. 28(14)`): Universal M1 passenger car `1,500 lei/month` tax depreciation cap equivalence. -/
theorem equiv_E4_m1_depreciation (scheduled : Rat) (hSched : 0 ≤ scheduled)
    (m1 : Bool) (seats : Nat) (hSeats : m1 = true → seats ≤ 9) (u : VehicleUse) :
    m1CarMonthlyTaxDepreciation scheduled m1 (m1UseToSpecA u) =
    monthlyVehicleDepreciation scheduled m1 seats u := by
  unfold m1CarMonthlyTaxDepreciation monthlyVehicleDepreciation m1CarMonthlyCapLei
  rw [ratNonNeg_of_nonneg scheduled hSched, ratMin_eq_min]
  cases m1 with
  | false => simp
  | true =>
      have hs : seats ≤ 9 := hSeats rfl
      cases u <;> simp [m1UseToSpecA, VehicleUse.uncappedDepreciation, hs]

/-- E5 (`Art. 25(14)`): Universal IPO admission `+50%` extra deduction equivalence. -/
theorem equiv_E5_ipo_admission (booked : Rat) (hBooked : 0 ≤ booked)
    (regMkt infoExch : Bool) :
    ipoExtraDeduction booked (regMkt && infoExch) =
    extraListingDeduction booked regMkt infoExch .admission := by
  unfold ipoExtraDeduction extraListingDeduction
  rw [ratNonNeg_of_nonneg booked hBooked]
  cases regMkt <;> cases infoExch <;> simp
  have h50 : (50 / 100 : Rat) = (1 / 2 : Rat) := by decide +kernel
  rw [h50, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]

/-- E6 (`Art. 25(4) lit. a), b), i)`): Universal `0%` expense deductibility equivalence for
    own CIT, statutory authority fines, and sponsorship expenses. -/
theorem equiv_E6_nondeductible_expenses (amount : Rat) :
    art25_4DeductibleFraction .ownOrForeignCit * amount = deductibleExpense amount .ownCorporateTax ∧
    art25_4DeductibleFraction (.authorityFinesPenalties false) * amount =
      deductibleExpense amount .statutoryAuthorityFine ∧
    art25_4DeductibleFraction .sponsorshipOrMecenat * amount = deductibleExpense amount .sponsorship := by
  simp [art25_4DeductibleFraction, deductibleExpense, Rat.zero_mul]

/-- E7 (`Art. 25(4) lit. i)`): Universal live 2026 sponsorship tax credit equivalence
    (`min(paid, min(0.75% * turnover, 20% * CIT))`, `0` carryforward) for NGO/cult beneficiaries. -/
theorem equiv_E7_sponsorship_ngo (paid turnover cit : Rat)
    (hPaid : 0 ≤ paid) (hTurn : 0 ≤ turnover) (hCit : 0 ≤ cit) (reg : Bool) :
    let resA := evalSponsorship2026 {
      sponsorshipAmount := paid, turnover := turnover, citBeforeCredit := cit,
      beneficiaryInAnafRegister := reg, isUnicefOrSpecialIntlOrg := false }
    let resB := sponsorship paid turnover cit true reg
    resA.taxCredit = resB.taxCredit ∧ resA.carryforward7Yr = resB.carryforward := by
  dsimp only
  unfold evalSponsorship2026 sponsorship
  dsimp only
  rw [ratNonNeg_of_nonneg paid hPaid, ratNonNeg_of_nonneg turnover hTurn,
      ratNonNeg_of_nonneg cit hCit, ratMin_eq_min, ratMin_eq_min,
      mul_div_assoc_rat, mul_div_assoc_rat]
  cases reg <;> simp

/-- E8 (`Art. 26(1) lit. a)`): Universal legal reserve equivalence (`5%` annual / `20%` paid-in capital)
    when the taxpayer books at least the statutory allowance (`bookedAddition ≥ legalReserveDeductible`). -/
theorem equiv_E8_legal_reserve (profit cit capital opening bookedAddition : Rat)
    (hCap : 0 ≤ capital) (hOpen : 0 ≤ opening)
    (hBooked : legalReserveDeductible profit cit capital opening ≤ bookedAddition) :
    legalReserveDeductible profit cit capital opening =
    legalReserveDeduction profit cit bookedAddition opening capital := by
  have hCap20 : (20 / 100 : Rat) * capital = capital / 5 := by
    have h20 : (20 / 100 : Rat) = (1 / 5 : Rat) := by decide +kernel
    rw [h20, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
  have hEq : legalReserveDeductible profit cit capital opening =
      min (max 0 (profit + cit) * 5 / 100) (max 0 (capital / 5 - opening)) := by
    unfold legalReserveDeductible legalReserveAnnualCap legalReserveRoom legalReserveCeiling
    rw [ratNonNeg_of_nonneg capital hCap, ratNonNeg_of_nonneg opening hOpen,
        ratMin_eq_min, ratNonNeg_eq_max, ratNonNeg_eq_max, mul_div_assoc_rat, hCap20]
  unfold legalReserveDeduction
  rw [← hEq]
  change legalReserveDeductible profit cit capital opening =
    if bookedAddition ≤ legalReserveDeductible profit cit capital opening
    then bookedAddition else legalReserveDeductible profit cit capital opening
  grind

/-- E9 (`Art. 26(1) lit. c), j), (12)`): Universal post-2024 receivable impairment deductibility
    equivalence (`30%` at `> 270` days, `100%` in court bankruptcy / individual insolvency, `0` if
    guaranteed or affiliated) for valid accounting adjustments `0 ≤ booked ≤ face`. -/
theorem equiv_E9_receivable_impairment (booked face : Rat) (registered days : Nat)
    (hReg : 20240101 ≤ registered) (hBooked : 0 ≤ booked) (hLe : booked ≤ face)
    (guar aff : Bool) (proc : DebtorProceeding) :
    some (receivableImpairmentDeductible {
      receivableGrossInclVat := face, recordedAdjustment := booked, daysOverdue := days,
      isGuaranteedByThirdParty := guar, isAffiliatedDebtor := aff,
      debtorInBankruptcyOrInsolvency := proc != .ordinary }) =
    receivableImpairment booked face registered days guar aff proc := by
  have hFace : 0 ≤ face := Rat.le_trans hBooked hLe
  have hMinBF : ratMin booked face = booked := by
    rw [ratMin_eq_min]; change (if booked ≤ face then booked else face) = booked; simp [hLe]
  have hMinBF' : min booked face = booked := by
    change (if booked ≤ face then booked else face) = booked; simp [hLe]
  have hNotPre : ¬(registered < 20240101) := Nat.not_lt.mpr hReg
  unfold receivableImpairmentDeductible receivableImpairment
  rw [ratNonNeg_of_nonneg booked hBooked, ratNonNeg_of_nonneg face hFace, hMinBF, hMinBF']
  cases guar <;> cases aff <;> cases proc <;>
    simp [hNotPre, mul_div_assoc_rat]

/-- E10 (`Art. 28(2) lit. b)`, `OUG 8/2026`): Universal fixed-asset threshold transition equivalence
    (`2,500 lei` before `2026-02-25` -> `5,000 lei` from `2026-02-25`). -/
theorem equiv_E10_depreciation_threshold (val : Rat) (used : Bool) (months : Nat)
    (dA : Day) (dB : Nat)
    (hSync : (dA < oug8_2026_EffectiveDay) ↔ (dB < 20260225)) :
    fixedAssetEntryThresholdLei dA = entryThreshold dB ∧
    isDepreciableFixedAsset used val months dA = ordinaryFixedAsset dB val used months := by
  have hThr : fixedAssetEntryThresholdLei dA = entryThreshold dB := by
    unfold fixedAssetEntryThresholdLei entryThreshold
    by_cases h : dA < oug8_2026_EffectiveDay
    · have hB : dB < 20260225 := hSync.mp h
      simp [h, hB]
    · have hB : ¬(dB < 20260225) := fun hb => h (hSync.mpr hb)
      simp [h, hB]
  refine ⟨hThr, ?_⟩
  unfold isDepreciableFixedAsset ordinaryFixedAsset
  rw [hThr]
  cases used <;> by_cases hm : 12 < months <;> by_cases hv : entryThreshold dB ≤ val <;>
    simp [hm, hv]

/-- E11 (`Art. 28(5)-(8)`): Universal depreciation method eligibility, declining-balance coefficients
    (`1.5 / 2.0 / 2.5`), straight-line annual amount, and accelerated Year 1 amount equivalences. -/
theorem equiv_E11_depreciation_methods_and_rates :
    (∀ (a : AssetKind) (m : DepMethod),
      depreciationMethodPermitted (assetKindToSpecA a) (depMethodToSpecA m) false = methodAllowed a m) ∧
    (∀ (n : Nat), 2 ≤ n → decliningCoeff n = some (decliningFactor n)) ∧
    (∀ (entry remaining : Rat) (n yearsLeft : Nat),
      0 ≤ entry → 2 ≤ n → 1 ≤ yearsLeft → yearsLeft ≤ n → entry / (n : Rat) ≤ remaining →
      some (linearAnnualDepreciation entry n) =
        annualDepreciation .construction .straightLine entry remaining 0 n yearsLeft) ∧
    (∀ (entry rate remaining : Rat) (n : Nat),
      0 ≤ entry → 0 ≤ rate → 2 ≤ n → entry * min rate (50 / 100 : Rat) ≤ remaining →
      some (acceleratedYear1 entry rate) =
        annualDepreciation .technologyOrComputers .accelerated entry remaining (entry * rate) n n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a m; cases a <;> cases m <;> rfl
  · intro n hn
    unfold decliningCoeff decliningFactor
    by_cases h5 : n ≤ 5
    · simp [hn, h5]
    · by_cases h10 : n ≤ 10
      · have h6 : 6 ≤ n := by omega
        simp [hn, h5, h6, h10]
      · have hgt : 10 < n := by omega
        simp [hn, h5, h10, hgt]
  · intro entry remaining n yearsLeft hE hn hYL hLe hRem
    have hNe0 : n ≠ 0 := by omega
    have hNotLt2 : ¬(n < 2) := by omega
    have hYLNe0 : yearsLeft ≠ 0 := by omega
    have hNotLtYL : ¬(n < yearsLeft) := by omega
    unfold linearAnnualDepreciation annualDepreciation methodAllowed
    simp only [hNe0, ↓reduceIte, beq_self_eq_true, Bool.not_true, hNotLt2, hYLNe0, hNotLtYL,
               or_self, ratNonNeg_of_nonneg entry hE]
    congr 1
    change entry / (n : Rat) = if remaining ≤ entry / (n : Rat) then remaining else entry / (n : Rat)
    grind
  · intro entry rate remaining n hE hR hn hRem
    have hNotLt2 : ¬(n < 2) := by omega
    have hNe0 : n ≠ 0 := by omega
    have hNotLt : ¬(n < n) := by omega
    have h50 : entry * (50 / 100 : Rat) = entry / 2 := by
      have hh : (50 / 100 : Rat) = (1 / 2 : Rat) := by decide +kernel
      rw [hh, Rat.div_def, Rat.div_def, Rat.one_mul]
    have hMulMin : entry * min rate (50 / 100 : Rat) = min (entry * rate) (entry / 2) := by
      rw [← h50]
      change entry * (if rate ≤ 50 / 100 then rate else 50 / 100) =
             if entry * rate ≤ entry * (50 / 100) then entry * rate else entry * (50 / 100)
      by_cases hle : rate ≤ 50 / 100
      · have hm : entry * rate ≤ entry * (50 / 100) := Rat.mul_le_mul_of_nonneg_left hle hE
        simp [hle, hm]
      · have hlt : (50 / 100 : Rat) < rate := Rat.not_le.mp hle
        by_cases hE0 : entry = 0
        · simp [hE0]
        · have hEpos : 0 < entry := Rat.lt_of_le_of_ne hE (Ne.symm hE0)
          have hgt : entry * (50 / 100) < entry * rate := Rat.mul_lt_mul_of_pos_left hlt hEpos
          have hnot : ¬(entry * rate ≤ entry * (50 / 100)) := Rat.not_le.mpr hgt
          simp [hle, hnot]
    unfold acceleratedYear1 annualDepreciation methodAllowed
    simp only [Bool.not_true, hNotLt2, hNe0, hNotLt, or_self, ↓reduceIte,
               ratNonNeg_of_nonneg entry hE, ratNonNeg_of_nonneg rate hR, ratMin_eq_min]
    rw [hMulMin] at hRem ⊢
    congr 1
    change min (entry * rate) (entry / 2) =
      if remaining ≤ min (entry * rate) (entry / 2) then remaining else min (entry * rate) (entry / 2)
    grind

/-- E12 (`Arts. 32–33`): Universal reorganization neutrality equivalence on qualifying domestic/EU
    mergers (`cash ≤ 10% nominal`, no fraud, tax continuity, EU PE & member criteria satisfied),
    plus universal fraud revocation equivalence. -/
theorem equiv_E12_reorganization_merger_and_fraud :
    (∀ (txnId : Nat) (cash nominal marketVal taxVal : Rat) (remMo : Nat) (dm : DepMethod),
      0 < nominal → 10 * cash ≤ nominal →
      let resA := evalReorganization {
        txnId := txnId, opKind := .merger, jurisdiction := .domesticRO,
        cashBootRatio := cash / nominal, assetsRemainInRoPE := true, taxValueContinuity := true,
        isFraudOrTaxEvasion := some false, marketValue := marketVal, taxValue := taxVal,
        transferredAssetRatio := 1, cedentTaxLoss := 0 }
      let resB := assetRollover (.domestic true) ⟨false, false, false⟩
        (.merger cash nominal) true true true ⟨taxVal, remMo, dm⟩
      ∃ rA rB, resA = .value rA ∧ resB = some rB ∧
        rA.taxableCapitalGainNow = rB.gainRecognizedNow ∧
        rA.beneficiaryTaxValue = rB.receivingPosition.basis) ∧
    (∀ (s : ReorgScope) (emp eqv : Bool) (inp : ReorgInput),
      inp.isFraudOrTaxEvasion = some true →
      (match evalReorganization inp with | .value r => r.isTaxNeutral | _ => true) = false ∧
      reorgAvailable s ⟨true, emp, eqv⟩ = false) := by
  constructor
  · intro txnId cash nominal marketVal taxVal remMo dm hNomPos hBoot
    have hRatio : cash / nominal ≤ (10 / 100 : Rat) := by
      have h10 : (10 / 100 : Rat) = (10 : Rat)⁻¹ := by decide +kernel
      rw [h10, Rat.div_def]
      have h10pos : (0 : Rat) < 10 := by decide +kernel
      have h1 : cash * nominal⁻¹ * (10 * nominal) ≤ (10 : Rat)⁻¹ * (10 * nominal) := by
        have hL : cash * nominal⁻¹ * (10 * nominal) = 10 * cash := by
          have hne : nominal ≠ 0 := fun h0 => by rw [h0] at hNomPos; exact absurd hNomPos (by decide +kernel)
          calc cash * nominal⁻¹ * (10 * nominal)
              = 10 * cash * (nominal⁻¹ * nominal) := by grind
            _ = 10 * cash * 1 := by rw [Rat.mul_comm nominal⁻¹, Rat.mul_inv_cancel _ hne]
            _ = 10 * cash := Rat.mul_one _
        have hR : (10 : Rat)⁻¹ * (10 * nominal) = nominal := by
          have h10ne : (10 : Rat) ≠ 0 := by decide +kernel
          rw [← Rat.mul_assoc, Rat.mul_comm (10 : Rat)⁻¹, Rat.mul_inv_cancel _ h10ne, Rat.one_mul]
        rw [hL, hR]; exact hBoot
      exact Rat.le_of_mul_le_mul_right h1 (Rat.mul_pos h10pos hNomPos)
    dsimp only
    let inp : ReorgInput := {
      txnId := txnId, opKind := .merger, jurisdiction := .domesticRO,
      cashBootRatio := cash / nominal, assetsRemainInRoPE := true, taxValueContinuity := true,
      isFraudOrTaxEvasion := some false, marketValue := marketVal, taxValue := taxVal,
      transferredAssetRatio := 1, cedentTaxLoss := 0 }
    let rA : ReorgResult := {
      isTaxNeutral := true, taxableCapitalGainNow := 0, beneficiaryTaxValue := taxVal,
      lossTransferredToBeneficiary := ratNonNeg 0 * ratMin (ratNonNeg 1) 1,
      lossRetainedByCedent := 0,
      cancellationGainExempt := true && decide ((10 / 100 : Rat) < 0) }
    refine ⟨rA, ⟨0, ⟨taxVal, remMo, dm⟩⟩, ?_, ?_, rfl, rfl⟩
    · show evalReorganization inp = .value rA
      unfold evalReorganization
      change (if !(decide (cash / nominal ≤ (10 / 100 : Rat)) && true && true) then _ else Verdict.value rA) = Verdict.value rA
      simp [hRatio]
    · unfold assetRollover reorgAvailable AssetDeal.qualifies withinCashBoot
      simp [hBoot]
  · intro s emp eqv inp hFraud
    constructor
    · have h := (reorg_fraud_revokes_neutrality inp hFraud).1
      rw [h]; rfl
    · rfl

/-- E13 (`Art. 40^1 pct. 2`, `Art. 40^2(2)`): Universal exceeding borrowing costs and tax EBITDA equivalence. -/
theorem equiv_E13_atad_ebc_and_ebitda (cost inc rev exp nonTax cit ebc dep : Rat) :
    ProfitDeep_SpecA.exceedingBorrowingCosts cost inc =
      BlindProfitDeep.exceedingBorrowingCosts cost inc ∧
    atadTaxEbitda rev exp nonTax cit ebc dep =
      taxEBITDA (rev - exp) nonTax cit ebc dep := by
  exact ⟨ratNonNeg_eq_max _, rfl⟩

/-- E14 (`Art. 40^1 pct. 4`, `Art. 40^2(1)-(7)`): Universal ATAD associated-enterprise `25%` test,
    safe harbor (`EUR 1M` / `EUR 500k`), total deductible, and total carryforward equivalence on
    current-period EBC (zero opening carryforward). -/
theorem equiv_E14_atad_borrowing_and_association :
    (∀ v c p : Rat,
      isAssociatedEnterprise v c p = ControlRights.associatedStake ⟨100 * v, 100 * c, 100 * p⟩) ∧
    (∀ (b : Borrower) (bnr : BnrRate) (aff oth rev exp nonTax cit dep : Rat),
      0 ≤ aff → 0 ≤ oth →
      let fx : Rat := (bnr.ron4 : Rat) / 10000
      let ebitda := atadTaxEbitda rev exp nonTax cit (aff + oth) dep
      let resA := evalAtadBorrowing {
        isStandaloneEntity := b.standalone,
        isEuPublicInfraProject := false,
        isFinancialInstExemptAffilSubCap := b.exemptFinancialInstitutionFromAffiliateSublimit,
        bnrRateOpt := some bnr,
        ebcAffiliatedNonAsset := aff,
        ebcOther := oth,
        accountingRev := rev, accountingExp := exp, nonTaxableRev := nonTax,
        citExpense := cit, taxDepreciation := dep }
      let resB := assessBorrowing b fx ebitda ⟨0, 0⟩ ⟨aff, oth⟩
      ∃ rA, resA = .value rA ∧
        (b.standalone = false → rA.safeHarborDeductible = safeHarbour b fx ⟨aff, oth⟩) ∧
        rA.totalDeductible = resB.deductible ∧
        rA.carryforwardTotal = resB.carried) := by
  constructor
  · intro v c p
    unfold isAssociatedEnterprise ControlRights.associatedStake
    have h25 : ∀ x : Rat, ((25 / 100 : Rat) ≤ x) ↔ (25 ≤ 100 * x) := by
      intro x
      have h100 : (0 : Rat) < 100 := by decide +kernel
      have hMul : (100 : Rat) * (25 / 100 : Rat) = 25 := by decide +kernel
      constructor
      · intro hx; have := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt h100); rwa [hMul] at this
      · intro hx; rw [← hMul] at hx; exact Rat.le_of_mul_le_mul_left hx h100
    simp [h25]
  · intro b bnr aff oth rev exp nonTax cit dep hAff hOth
    dsimp only
    unfold evalAtadBorrowing assessBorrowing CostBuckets.plus CostBuckets.total
    simp only [Bool.or_false, ratNonNeg_of_nonneg aff hAff, ratNonNeg_of_nonneg oth hOth,
               Rat.zero_add]
    cases hStand : b.standalone with
    | true =>
        simp only [↓reduceIte]
        refine ⟨_, rfl, fun h => by contradiction, rfl, ?_⟩
        exact Rat.sub_self.symm
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let fx : Rat := (bnr.ron4 : Rat) / 10000
        have h1M : eurToLei atadGeneralSafeHarborEur bnr = 1000000 * fx := rfl
        have h500 : eurToLei atadAffiliatedSubCapEur bnr = 500000 * fx := rfl
        have hFxPos : (0 : Rat) < fx := by
          have hnum : (0 : Rat) < (bnr.ron4 : Rat) := Rat.natCast_lt_natCast.mpr bnr.pos
          have hden : (0 : Rat) < (10000 : Rat)⁻¹ := by decide +kernel
          rw [show fx = (bnr.ron4 : Rat) * (10000 : Rat)⁻¹ from Rat.div_def _ _]
          exact Rat.mul_pos hnum hden
        have h500Le1M : 500000 * fx ≤ 1000000 * fx := by
          exact Rat.mul_le_mul_of_nonneg_right (by decide +kernel) (Rat.le_of_lt hFxPos)
        have hSafeEq :
            (if b.exemptFinancialInstitutionFromAffiliateSublimit then
              ratMin aff (eurToLei atadGeneralSafeHarborEur bnr) +
              ratMin oth (eurToLei atadGeneralSafeHarborEur bnr -
                ratMin aff (eurToLei atadGeneralSafeHarborEur bnr))
            else
              ratMin aff (eurToLei atadAffiliatedSubCapEur bnr) +
              ratMin oth (eurToLei atadGeneralSafeHarborEur bnr -
                ratMin aff (eurToLei atadAffiliatedSubCapEur bnr))) =
            safeHarbour b fx ⟨aff, oth⟩ := by
          unfold safeHarbour affiliateAllowance
          rw [h1M, h500, ratMin_eq_min, ratMin_eq_min, ratMin_eq_min, ratMin_eq_min]
          cases b.exemptFinancialInstitutionFromAffiliateSublimit <;> simp only [↓reduceIte, Bool.false_eq_true]
          · change (if aff ≤ 500000 * fx then aff else 500000 * fx) +
                   (if oth ≤ 1000000 * fx - (if aff ≤ 500000 * fx then aff else 500000 * fx)
                    then oth else 1000000 * fx - (if aff ≤ 500000 * fx then aff else 500000 * fx)) =
                   if 1000000 * fx ≤ oth + (if aff ≤ 500000 * fx then aff else 500000 * fx)
                   then 1000000 * fx else oth + (if aff ≤ 500000 * fx then aff else 500000 * fx)
            grind
          · change (if aff ≤ 1000000 * fx then aff else 1000000 * fx) +
                   (if oth ≤ 1000000 * fx - (if aff ≤ 1000000 * fx then aff else 1000000 * fx)
                    then oth else 1000000 * fx - (if aff ≤ 1000000 * fx then aff else 1000000 * fx)) =
                   if 1000000 * fx ≤ oth + aff then 1000000 * fx else oth + aff
            grind
        let ebitda := atadTaxEbitda rev exp nonTax cit (aff + oth) dep
        have hEbitdaEq :
            (if ebitda ≤ 0 then (0 : Rat) else atadEbitdaRate * ebitda) =
            max 0 ebitda * 30 / 100 := by
          unfold atadEbitdaRate
          rw [mul_div_assoc_rat]
          change (if ebitda ≤ 0 then 0 else ebitda * 30 / 100) =
                 (if 0 ≤ ebitda then ebitda else 0) * 30 / 100
          by_cases h0 : ebitda ≤ 0
          · by_cases h0' : 0 ≤ ebitda
            · have heq : ebitda = 0 := Rat.le_antisymm h0 h0'
              simp only [heq, Rat.le_refl, ↓reduceIte, Rat.zero_mul]; decide +kernel
            · simp only [h0, h0', ↓reduceIte, Rat.zero_mul]; decide +kernel
          · have h0' : 0 ≤ ebitda := Rat.le_of_lt (Rat.not_le.mp h0)
            simp [h0, h0']
        refine ⟨_, rfl, fun _ => ?_, ?_, ?_⟩
        · by_cases hFin : b.exemptFinancialInstitutionFromAffiliateSublimit = true
          · simpa [hFin] using hSafeEq
          · simpa [hFin] using hSafeEq
        · let affS := if b.exemptFinancialInstitutionFromAffiliateSublimit then
                        ratMin aff (eurToLei atadGeneralSafeHarborEur bnr)
                      else ratMin aff (eurToLei atadAffiliatedSubCapEur bnr)
          let othS := if b.exemptFinancialInstitutionFromAffiliateSublimit then
                        ratMin oth (eurToLei atadGeneralSafeHarborEur bnr -
                          ratMin aff (eurToLei atadGeneralSafeHarborEur bnr))
                      else ratMin oth (eurToLei atadGeneralSafeHarborEur bnr -
                          ratMin aff (eurToLei atadAffiliatedSubCapEur bnr))
          have hS : affS + othS = safeHarbour b fx ⟨aff, oth⟩ := by
            by_cases hFin : b.exemptFinancialInstitutionFromAffiliateSublimit = true <;>
              simpa [affS, othS, hFin] using hSafeEq
          have hGoal :
              (affS + othS) + ratMin ((aff - affS) + (oth - othS))
                (if ebitda ≤ 0 then 0 else atadEbitdaRate * ebitda) =
              min (aff + oth) (safeHarbour b fx ⟨aff, oth⟩ + max 0 ebitda * 30 / 100) := by
            rw [hEbitdaEq, ratMin_eq_min, ← hS]
            change (affS + othS) + (if (aff - affS) + (oth - othS) ≤ max 0 ebitda * 30 / 100
                     then (aff - affS) + (oth - othS) else max 0 ebitda * 30 / 100) =
                   if aff + oth ≤ (affS + othS) + max 0 ebitda * 30 / 100
                     then aff + oth else (affS + othS) + max 0 ebitda * 30 / 100
            grind
          by_cases hFin : b.exemptFinancialInstitutionFromAffiliateSublimit = true <;>
            simpa [affS, othS, hFin] using hGoal
        · let affS := if b.exemptFinancialInstitutionFromAffiliateSublimit then
                        ratMin aff (eurToLei atadGeneralSafeHarborEur bnr)
                      else ratMin aff (eurToLei atadAffiliatedSubCapEur bnr)
          let othS := if b.exemptFinancialInstitutionFromAffiliateSublimit then
                        ratMin oth (eurToLei atadGeneralSafeHarborEur bnr -
                          ratMin aff (eurToLei atadGeneralSafeHarborEur bnr))
                      else ratMin oth (eurToLei atadGeneralSafeHarborEur bnr -
                          ratMin aff (eurToLei atadAffiliatedSubCapEur bnr))
          have hS : affS + othS = safeHarbour b fx ⟨aff, oth⟩ := by
            by_cases hFin : b.exemptFinancialInstitutionFromAffiliateSublimit = true <;>
              simpa [affS, othS, hFin] using hSafeEq
          have hGoal :
              ((aff - affS) + (oth - othS)) - ratMin ((aff - affS) + (oth - othS))
                (if ebitda ≤ 0 then 0 else atadEbitdaRate * ebitda) =
              (aff + oth) - min (aff + oth) (safeHarbour b fx ⟨aff, oth⟩ + max 0 ebitda * 30 / 100) := by
            rw [hEbitdaEq, ratMin_eq_min, ← hS]
            change ((aff - affS) + (oth - othS)) -
                     (if (aff - affS) + (oth - othS) ≤ max 0 ebitda * 30 / 100
                       then (aff - affS) + (oth - othS) else max 0 ebitda * 30 / 100) =
                   (aff + oth) -
                     (if aff + oth ≤ (affS + othS) + max 0 ebitda * 30 / 100
                       then aff + oth else (affS + othS) + max 0 ebitda * 30 / 100)
            grind
          by_cases hFin : b.exemptFinancialInstitutionFromAffiliateSublimit = true <;>
            simpa [affS, othS, hFin] using hGoal

/-- E15 (`Art. 40^3(1)-(5)`): Universal ATAD exit tax (`16%` gain, `Art. 31` loss, and EU/EEA
    5-year equal instalment schedule) equivalence when `losesRomanianTaxRight = true`, `offset = 0`,
    and no arrears risk. -/
theorem equiv_E15_exit_tax (dest : Destination) (market fiscal : Rat) (bankrupt : Bool) :
    let resA := evalExitTax {
      transferKind := .assetsHeadOfficeToForeignPE,
      destination := destToSpecA dest,
      marketValue := market, taxValue := fiscal,
      remainsEffectivelyInRoPE := false,
      isTemporaryFinanceCollateralUnder12Mo := false,
      inBankruptcyOrLiquidation := bankrupt,
      hasTaxArrearsOver90dOr20k := false,
      hasJointLiabilityArt42_10 := false }
    let resB := assessExit (.headOfficeToForeignPE true .ordinary) market fiscal
    let payB := exitPayments resB.tax 0 dest ⟨bankrupt, 0, 0, false, false⟩ true
    resA.exitTaxDue = resB.tax ∧
    resA.exitLossRecoverableArt31 = resB.recoverableSameNatureLoss ∧
    resA.instalment5YrEligible = (payB.instalments == 5) ∧
    (resA.instalment5YrEligible = true → resA.instalmentSchedule = List.replicate 5 payB.annualPrincipal) := by
  dsimp only
  unfold evalExitTax assessExit exitPayments ExitRoute.taxable AssetMovement.temporaryExemption citRate
  dsimp only
  have hTaxEq : (16 / 100 : Rat) * ratNonNeg (market - fiscal) = max 0 (market - fiscal) * 16 / 100 := by
    rw [ratNonNeg_eq_max, mul_div_assoc_rat]
  have hLossEq : ratNonNeg (-(market - fiscal)) = max 0 (fiscal - market) := by
    rw [ratNonNeg_eq_max]
    have hNeg : -(market - fiscal) = fiscal - market := by grind
    rw [hNeg]
  have hTaxNonneg : 0 ≤ max 0 (market - fiscal) * 16 / 100 := by
    rw [← hTaxEq]
    exact Rat.mul_nonneg (by decide +kernel) (ratNonNeg_nonneg _)
  have hMin0 : min (max 0 (market - fiscal) * 16 / 100) 0 = 0 := by
    change (if max 0 (market - fiscal) * 16 / 100 ≤ 0 then max 0 (market - fiscal) * 16 / 100 else 0) = 0
    grind
  have hSub0 : max 0 (market - fiscal) * 16 / 100 - 0 = max 0 (market - fiscal) * 16 / 100 := by
    grind
  simp only [Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
             Bool.not_false, Bool.true_and]
  rw [hTaxEq, hLossEq, hMin0, hSub0]
  have hNot20k : ¬((20000 : Rat) < 0) := by decide +kernel
  refine ⟨rfl, rfl, ?_, ?_⟩
  · cases dest with
    | eu =>
        cases bankrupt <;> by_cases hp : 0 < max 0 (market - fiscal) * 16 / 100 <;>
          simp [destToSpecA, Destination.eligibleForExitInstalments, hp, hNot20k]
    | thirdEEA agree =>
        cases agree <;> cases bankrupt <;> by_cases hp : 0 < max 0 (market - fiscal) * 16 / 100 <;>
          simp [destToSpecA, Destination.eligibleForExitInstalments, hp, hNot20k]
    | otherThirdState =>
        cases bankrupt <;> by_cases hp : 0 < max 0 (market - fiscal) * 16 / 100 <;>
          simp [destToSpecA, Destination.eligibleForExitInstalments, hp, hNot20k]
  · intro hElig
    cases dest with
    | eu =>
        cases bankrupt <;> by_cases hp : 0 < max 0 (market - fiscal) * 16 / 100 <;>
          simp_all [destToSpecA, Destination.eligibleForExitInstalments]
    | thirdEEA agree =>
        cases agree <;> cases bankrupt <;> by_cases hp : 0 < max 0 (market - fiscal) * 16 / 100 <;>
          simp_all [destToSpecA, Destination.eligibleForExitInstalments]
    | otherThirdState =>
        simp [destToSpecA] at hElig

/-- E16 (`Art. 40^4`): Universal ATAD GAAR equivalence when arrangement genuineness is resolved via
    the 3-prong statutory test `disregard a`. -/
theorem equiv_E16_atad_gaar (id : Nat) (a : Arrangement) (tWith tWithout : Rat) :
    evalAtadGaar id (some (disregard a)) tWith tWithout =
    .value (liabilityUnderGAAR a tWith tWithout) := by
  unfold evalAtadGaar liabilityUnderGAAR
  cases disregard a <;> rfl

/-- E17 (`Art. 40^5`): Universal ATAD CFC control (`> 50%`), low-tax (`actual < notional - actual`
    <-> `2 * actual < notional`), and non-financial subsidiary inclusion-base equivalence. -/
theorem equiv_E17_cfc :
    (∀ v c p : Rat,
      cfcControlTest v c p = ControlRights.majority ⟨100 * v, 100 * c, 100 * p⟩) ∧
    (∀ actual notional : Rat,
      cfcLowTaxTest actual notional = lowForeignTax actual notional) ∧
    (∀ (entityId : Nat) (v c p share actual notional totalRev passive : Rat)
      (dest : Destination) (subst : Bool),
      0 ≤ totalRev → 0 ≤ passive → 0 ≤ share → share ≤ 1 →
      let inpA : CfcInput := {
        entityId := entityId,
        directIndirectVotingPct := v, directIndirectCapitalPct := c, directIndirectProfitPct := p,
        participationShareForInclusion := share,
        foreignActualCitPaid := actual, notionalRomanianCit := notional,
        totalEntityRevenues := totalRev, passiveNonDistributedIncome := passive,
        isFinancialUndertaking := false, passiveFromRoTaxpayerOrAssoc := 0,
        isEuOrEeaResident := dest.inEUorEEA,
        hasSubstantiveEconomicActivity := some subst }
      let inpB : CFCPeriod := {
        subject := .company ⟨100 * v, 100 * c, 100 * p⟩ (100 * share),
        foreignTaxPaid := actual, notionalRomanianCIT := notional,
        totalRevenue := totalRev, listedRevenue := ⟨passive, 0, 0, 0, 0, 0⟩,
        financialUndertaking := false, listedRevenueFromTaxpayerAndAssociates := 0,
        location := dest,
        substantialActivityEvidencedByPeopleEquipmentAssetsPremises := subst,
        undistributedListedIncome := ⟨passive, 0, 0, 0, 0, 0⟩ }
      ∃ rA, evalCfc inpA = .value rA ∧ rA.includedPassiveBase = cfcInclusion inpB) := by
  have hCtrl : ∀ v c p : Rat,
      cfcControlTest v c p = ControlRights.majority ⟨100 * v, 100 * c, 100 * p⟩ := by
    intro v c p
    unfold cfcControlTest ControlRights.majority
    have h50 : ∀ x : Rat, ((1 / 2 : Rat) < x) ↔ (50 < 100 * x) := by
      intro x
      have h100 : (0 : Rat) < 100 := by decide +kernel
      have hMul : (100 : Rat) * (1 / 2 : Rat) = 50 := by decide +kernel
      constructor
      · intro hx; have := Rat.mul_lt_mul_of_pos_left hx h100; rwa [hMul] at this
      · intro hx; rw [← hMul] at hx; exact Rat.lt_of_mul_lt_mul_left hx (Rat.le_of_lt h100)
    simp [h50]
  have hLow : ∀ actual notional : Rat,
      cfcLowTaxTest actual notional = lowForeignTax actual notional := by
    intro actual notional
    unfold cfcLowTaxTest lowForeignTax
    have hIff : (actual < notional - actual) ↔ (2 * actual < notional) := by grind
    simp [hIff]
  refine ⟨hCtrl, hLow, ?_⟩
  intro entityId v c p share actual notional totalRev passive dest subst hTot hPass hSh0 hSh1
  dsimp only
  have hListed : ListedIncome.total ⟨passive, 0, 0, 0, 0, 0⟩ = passive := by
    unfold ListedIncome.total; grind
  have hOneThird :
      cfcOneThirdCarveOut {
        entityId := entityId,
        directIndirectVotingPct := v, directIndirectCapitalPct := c, directIndirectProfitPct := p,
        participationShareForInclusion := share,
        foreignActualCitPaid := actual, notionalRomanianCit := notional,
        totalEntityRevenues := totalRev, passiveNonDistributedIncome := passive,
        isFinancialUndertaking := false, passiveFromRoTaxpayerOrAssoc := 0,
        isEuOrEeaResident := dest.inEUorEEA,
        hasSubstantiveEconomicActivity := some subst } =
      !decide (totalRev < 3 * passive) := by
    unfold cfcOneThirdCarveOut
    simp only [Bool.false_eq_true, ↓reduceIte, ratNonNeg_of_nonneg totalRev hTot,
               ratNonNeg_of_nonneg passive hPass]
    by_cases h : 3 * passive ≤ totalRev
    · have hnot : ¬(totalRev < 3 * passive) := Rat.not_lt.mpr h
      simp [h, hnot]
    · have hlt : totalRev < 3 * passive := Rat.not_le.mp h
      simp [h, hlt]
  have hShareMin : ratMin (ratNonNeg share) 1 = share := by
    rw [ratNonNeg_of_nonneg share hSh0, ratMin_eq_min]
    change (if share ≤ 1 then share else 1) = share
    simp [hSh1]
  have hProd : passive * share = passive * (100 * share) / 100 := by
    have h100 : (100 : Rat) ≠ 0 := by decide +kernel
    rw [Rat.div_def]
    calc passive * share
        = passive * share * 1 := (Rat.mul_one _).symm
      _ = passive * share * (100 * (100 : Rat)⁻¹) := by rw [Rat.mul_inv_cancel _ h100]
      _ = passive * (100 * share) * (100 : Rat)⁻¹ := by grind
  unfold evalCfc cfcInclusion isCFC ForeignSubject.controlled ForeignSubject.attributionPct
  dsimp only
  simp only [hListed, ← hCtrl v c p, ← hLow actual notional, hOneThird]
  generalize cfcControlTest v c p = bCtrl
  generalize cfcLowTaxTest actual notional = bLow
  generalize decide (totalRev < 3 * passive) = bPass
  cases bCtrl <;> cases bLow <;> cases bPass <;> cases dest.inEUorEEA <;> cases subst <;>
    simp only [Bool.and_false, Bool.and_true,
               Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
               Bool.true_or] <;>
    (refine ⟨_, rfl, ?_⟩
     first
     | rfl
     | (change ratNonNeg passive * ratMin (ratNonNeg share) 1 = passive * (100 * share) / 100
        rw [ratNonNeg_of_nonneg passive hPass, hShareMin, hProd]))

/-!
## 2. Exhaustive Concrete Divergences (D1–D16), Witnessed by `decide +kernel` & Adjudicated

Every single divergence between `ProfitDeep_SpecA` and `ProfitDeep_SpecB_Astra` is formally
separated below via a kernel-checked witness and adjudicated directly against verbatim
`data/processed/fiscal_code_official.json` (2026-12-10 consolidated snapshot).
-/

/-- **D1 (`Art. 25(3) lit. l)-m)` vs `Art. 28(14)` Vehicle Extra Management Car & Asymmetric Exempt Uses)**
    - Witness A (`Art. 25(3) lit. m)`): A second management car (`isExtraManagementCar = true`, cost `4,000`)
      is `0%` deductible in SpecA (`deductible = 0`), while SpecB omits `lit. m)` and allows `50%` (`2,000`).
    - Witness B (`Art. 25(3) lit. l)` vs `Art. 28(14)`): `testDriveOrDemonstration` is explicitly exempt
      from the `1,500 lei/mo` depreciation cap under `Art. 28(14) lit. b)`, yet is NOT listed in
      `Art. 25(3) lit. l) pct. 1-5` for operating expenses (`50%` when mixed-use); conversely
      `commercialStock` is listed in `Art. 25(3) lit. l) pct. 5` (`100%` operating) and NOT in `Art. 28(14)`.
    - **Adjudication (Hybrid Gold)**: Keep SpecA's `Art. 25(3) lit. m)` `0%` disallowance + leasing net FX
      base + `Verdict.ask`, AND keep SpecB's verbatim `Art. 25(3) lit. l)` vs `Art. 28(14)` asymmetry. -/
theorem div_D1_vehicle_mgmt_car_and_asymmetry :
    let specA_extraMgmt := evalVehicleExpense {
      vehicleId := 10, maxAuthorizedMassKg := 1900, passengerSeatsInclDriver := 5,
      exemptUse := none, exclusiveBusinessUse := some false, isExtraManagementCar := true,
      baseOperatingExpense := 4000, nonDeductibleVat := 0 }
    let specB_ordinary := vehicleExpense 4000 1900 5 false .ordinary
    specA_extraMgmt = .value { applicableBase := 4000, deductible := 0, nonDeductible := 4000, rateApplied := 0 } ∧
    specB_ordinary = 2000 ∧
    (0 : Rat) ≠ specB_ordinary ∧
    vehicleExpense 4000 1900 5 false .testDriveOrDemonstration = 2000 ∧
    monthlyVehicleDepreciation 4000 true 5 .testDriveOrDemonstration = 4000 := by
  decide +kernel

/-- **D2 (`Art. 25(14)` IPO Maintenance Expense Temporal Window: Year 1 vs Year 2+)**
    - Witness: Maintenance expense of `10,000 lei` incurred in fiscal year 2 after IPO admission:
      SpecB returns `0` (`extraListingDeduction 10000 true true (.maintenance 2) = 0`), while SpecA's
      undifferentiated `ipoExtraDeduction 10000 true = 5000`.
    - **Adjudication (SpecB wins)**: Verbatim `Art. 25(14)` grants `+50%` ONLY for admission costs and
      maintenance costs registered in the **first fiscal/modified fiscal year** after admission (`= 1`). -/
theorem div_D2_ipo_maintenance_year2 :
    let specA_yr2 := ipoExtraDeduction 10000 true
    let specB_yr2 := extraListingDeduction 10000 true true (.maintenance 2)
    specA_yr2 = 5000 ∧ specB_yr2 = 0 ∧ specA_yr2 ≠ specB_yr2 := by
  decide +kernel

/-- **D3 (`Art. 25(4) lit. i)` & `lit. ț)` Sponsorship ANAF Register Scope for Non-NGO Beneficiaries)**
    - Witness: Sponsorship of `10,000 lei` (`turnover = 1,000,000`, `CIT = 20,000`) to a public school /
      hospital / library (`requiresRegistry = false`, not in ANAF NGO/cult register, not UNICEF):
      SpecB grants `4,000 lei` credit, whereas SpecA grants `0` because SpecA only exempted `isUnicefOrSpecialIntlOrg`.
    - **Adjudication (SpecB wins)**: Verbatim `Art. 25(4) lit. i)` restricts the ANAF Register condition
      exclusively to "entități persoane juridice fără scop lucrativ, inclusiv unități de cult". -/
theorem div_D3_sponsorship_non_ngo_registry :
    let specA := (evalSponsorship2026 {
      sponsorshipAmount := 10000, turnover := 1000000, citBeforeCredit := 20000,
      beneficiaryInAnafRegister := false, isUnicefOrSpecialIntlOrg := false }).taxCredit
    let specB := (sponsorship 10000 1000000 20000 false false).taxCredit
    specA = 0 ∧ specB = 4000 ∧ specA ≠ specB := by
  decide +kernel

/-- **D4 (`Art. 26(1) lit. a)` Legal Reserve `bookedAddition` Cap)**
    - Witness: `profit = 95,000`, `cit = 5,000`, `capital = 100,000`, `opening = 10,000`, actual booked
      legal reserve addition = `2,000`: SpecB deducts `2,000`, whereas SpecA returns the statutory ceiling `5,000`.
    - **Adjudication (SpecB wins)**: Verbatim `Art. 26(1) lit. a)` & `HG 1/2016 pct. 19(1)` only allow
      deduction of legal reserve actually constituted/booked up to `min(5% * grossProfit, max(0, 20% * capital - opening))`. -/
theorem div_D4_legal_reserve_booked_cap :
    let specA := legalReserveDeductible 95000 5000 100000 10000
    let specB := legalReserveDeduction 95000 5000 2000 10000 100000
    specA = 5000 ∧ specB = 2000 ∧ specA ≠ specB := by
  decide +kernel

/-- **D5 (`Art. 26(12)` Pre-2024 Trade Receivable Regime & `Art. 26(1) lit. c)` Face-Value Cap)**
    - Witness A (Pre-2024 trade claim registered `2023-06-15`, `300` days overdue): SpecB returns `none`
      (requiring historical 2022–2023 `50%` regime), while SpecA silently applies `30%` (`180`).
    - Witness B (Over-booked adjustment `booked = 1,200 > face = 1,000`, post-2024, `300` days):
      SpecA caps at `face` (`30% * 1,000 = 300`), while SpecB returns `30% * 1,200 = 360`.
    - **Adjudication (Hybrid Gold)**: Adopt SpecB's `Art. 26(12)` pre-2024 gating (`Verdict.blocked` on
      `registered < 20240101` so pre-2024 receivables are never silently taxed at 30%) AND SpecB's typed
      `DebtorProceeding` enum (`Art. 26(1) lit. j)`), AND adopt SpecA's face-value cap (`HG pct. 19(3)`). -/
theorem div_D5_receivable_pre2024_and_face_cap :
    let specA_pre2024 := receivableImpairmentDeductible {
      receivableGrossInclVat := 1000, recordedAdjustment := 600, daysOverdue := 300,
      isGuaranteedByThirdParty := false, isAffiliatedDebtor := false,
      debtorInBankruptcyOrInsolvency := false }
    let specB_pre2024 := receivableImpairment 600 1000 20230615 300 false false .ordinary
    let specA_over := receivableImpairmentDeductible {
      receivableGrossInclVat := 1000, recordedAdjustment := 1200, daysOverdue := 300,
      isGuaranteedByThirdParty := false, isAffiliatedDebtor := false,
      debtorInBankruptcyOrInsolvency := false }
    let specB_over := receivableImpairment 1200 1000 20240615 300 false false .ordinary
    some specA_pre2024 = some 180 ∧ specB_pre2024 = none ∧ some specA_pre2024 ≠ specB_pre2024 ∧
    some specA_over = some 300 ∧ specB_over = some 360 ∧ some specA_over ≠ specB_over := by
  decide +kernel

/-- **D6 (`Art. 45(21^3)` Transitional Fixed-Asset Boundary at Exact `5,000 lei` & Modified FY)**
    - Witness: Existing asset at `2025-12-31` with exact `entryValue = 5,000 lei`: SpecB includes `5,000`
      (`transitionalRecovery .calendar 20251231 none 5000 ⟨2000, 24⟩ = some ⟨2000, 24⟩`), while SpecA
      excludes `5,000` (`art45_21_3TransitionalApplies 5000 true = false`).
    - **Adjudication (SpecB wins)**: Verbatim `Art. 45(21^3)` says "cuprinsă între 2.500 lei și 5.000 lei"
      (inclusive `[2500, 5000]`) and explicitly supports modified fiscal years ending in 2026. -/
theorem div_D6_art45_21_3_boundary_5000 :
    let specA := art45_21_3TransitionalApplies 5000 true
    let specB := (transitionalRecovery .calendar 20251231 none 5000 ⟨2000, 24⟩).isSome
    specA = false ∧ specB = true ∧ specA ≠ specB := by
  decide +kernel

/-- **D7 (`Art. 28(8^1)-(8^3)` 2026 Super-Accelerated Depreciation `<= 65%` Year 1)**
    - Witness: New 2026 sub. 2.1 technological equipment (`entryValue = 100,000`, `life = 5`, elected `65%`):
      SpecA models `Art. 28(8^1)` giving `65,000` Year 1, whereas SpecB caps accelerated at `50%` (`50,000`)
      and leaves `Art. 28(8^1)-(8^3)` outside its three methods.
    - **Adjudication (SpecA wins)**: `Art. 28(8^1)-(8^3)` is live enacted 2026 law; Gold supports all 4
      methods (`linear`, `decliningBalance`, `accelerated <= 50%`, `superAccelerated2026 <= 65%` for new
      2026 sub. 2.1 / 2.4 assets), plus `Art. 28(12)` next-month start and `HG pct. 27` M1 disposal cap. -/
theorem div_D7_super_accelerated_2026 :
    let specA := some (superAccelerated2026Year1 100000 (65 / 100))
    let specB := annualDepreciation .technologyOrComputers .accelerated 100000 100000 65000 5 5
    specA = some 65000 ∧ specB = some 50000 ∧ specA ≠ specB := by
  decide +kernel

/-- **D8 (`Art. 32(1) lit. c)-d)` & `Art. 33(2) pct. 3, 5` Reorg Structural Preconditions)**
    - Witness A (Partial division with `branchRetained = false`): SpecB rejects (`none`), while SpecA accepts.
    - Witness B (Transfer of assets with cash boot / `sharesOnly = false`): SpecB rejects (`none`), while SpecA accepts.
    - **Adjudication (SpecB wins)**: Verbatim `Art. 32(1) lit. c)` / `Art. 33(2) pct. 3` require retaining
      at least one branch in the transferor, and `Art. 32(1) lit. d)` / `Art. 33(2) pct. 5` permit ONLY
      equity shares (zero cash boot) on a transfer of assets. -/
theorem div_D8_reorg_partial_div_and_asset_transfer :
    let old : FiscalPosition := ⟨200000, 36, .straightLine⟩
    let specA_pdiv := evalReorganization {
      txnId := 1, opKind := .partialDivision, jurisdiction := .domesticRO,
      cashBootRatio := 0, assetsRemainInRoPE := true, taxValueContinuity := true,
      isFraudOrTaxEvasion := some false, marketValue := 500000, taxValue := 200000,
      transferredAssetRatio := 1, cedentTaxLoss := 0 }
    let specB_pdiv := assetRollover (.domestic true) ⟨false, false, false⟩
      (.partialDivision true false 0 10000) true true true old
    let specA_xfr := evalReorganization {
      txnId := 2, opKind := .transferOfAssets, jurisdiction := .domesticRO,
      cashBootRatio := 5 / 100, assetsRemainInRoPE := true, taxValueContinuity := true,
      isFraudOrTaxEvasion := some false, marketValue := 500000, taxValue := 200000,
      transferredAssetRatio := 1, cedentTaxLoss := 0 }
    let specB_xfr := assetRollover (.domestic true) ⟨false, false, false⟩
      (.assetContribution true false) true true true old
    (match specA_pdiv with | .value r => r.isTaxNeutral | _ => false) = true ∧
    specB_pdiv = none ∧
    (match specA_xfr with | .value r => r.isTaxNeutral | _ => false) = true ∧
    specB_xfr = none := by
  decide +kernel

/-- **D9 (`Art. 32(6) lit. c)` vs `Art. 33(8) lit. c)` Share Exchange Basis & Majority Rule + `Art. 33(12) lit. b)`)**
    - Witness: Cross-border EU share exchange where `newBasis = 7,000 < oldBasis = 8,000` is neutral under
      `Art. 33(8) lit. c)` (`newBasis ≤ oldBasis`), whereas domestic `Art. 32(6) lit. c)` requires exact
      equality `newBasis = oldBasis`; AND losing employee representation is cured if equivalent EU rules apply.
    - **Adjudication (Hybrid Gold)**: Adopt SpecB's explicit share-exchange majority + domestic/EU basis
      continuity + 5-prong `MemberCompanies` + `Art. 33(12) lit. b)` equivalent-EU carve-out, AND retain
      SpecA's `Art. 31(2)` loss transfer, `Art. 32(5)`/`33(7)` `>10%` cancellation exemption, and `Verdict.ask`. -/
theorem div_D9_share_exchange_basis_and_employee_rep :
    let eu := ReorgScope.crossBorder ⟨true, 2, true, true, true⟩
    let clear : ReorgExclusions := ⟨false, false, false⟩
    shareExchangeNeutral eu clear true 0 10000 8000 7000 = true ∧
    shareExchangeNeutral (.domestic true) clear true 0 10000 8000 7000 = false ∧
    shareExchangeNeutral eu clear false 0 10000 8000 8000 = false ∧
    reorgAvailable eu ⟨false, true, true⟩ = true ∧
    reorgAvailable eu ⟨false, true, false⟩ = false := by
  decide +kernel

/-- **D10 (`Art. 40^2(2)` & `(7)` ATAD Opening Carryforward Exclusion from Current-Period `taxEBITDA`)**
    - Witness: Taxpayer with `opening = ⟨0, 1,000,000⟩`, `current = ⟨0, 0⟩`, `bookProfit = 0`, `exempt = 0`,
      `cit = 0`, `taxDep = 0`, `fx = 5`: SpecB computes `taxEBITDA = 0` (adding back only `current = 0`),
      whereas passing combined `opening + current = 1,000,000` into SpecA adds `1,000,000` into `taxEbitda`!
    - **Adjudication (SpecB wins)**: Verbatim `Art. 40^2(2)` adds back only current-period exceeding
      borrowing costs incurred in the reference period, not prior-period carryforwards. -/
theorem div_D10_atad_opening_carryforward_ebitda :
    let bnr5 : BnrRate := { ron4 := 50000, pos := by decide +kernel }
    let specA_ebitda := match evalAtadBorrowing {
      bnrRateOpt := some bnr5, ebcAffiliatedNonAsset := 0, ebcOther := 1000000,
      accountingRev := 0, accountingExp := 0, nonTaxableRev := 0, citExpense := 0, taxDepreciation := 0 } with
      | .value r => r.taxEbitda | _ => -1
    let specB_ebitda := taxEBITDA 0 0 0 0 0
    specA_ebitda = 1000000 ∧ specB_ebitda = 0 ∧ specA_ebitda ≠ specB_ebitda := by
  decide +kernel

/-- **D11 (`Art. 40^2(4)` & `(7^1)` ATAD Safe-Harbor Priority & Carryforward Split Attribution)**
    - Witness: `fx = 5` (`500k EUR = 2.5M`, `1M EUR = 5M`), `aff = 3,000,000`, `oth = 4,000,000`, `ebitda = 0`:
      Both specs agree total safe harbor = `5,000,000` and total carryforward = `2,000,000`,
      but SpecA hardcodes affiliated-first (`cfAff = 500,000, cfOth = 1,500,000`), whereas SpecB allows
      any statutorily admissible `affiliatedSheltered ∈ [1,000,000, 2,500,000]` (e.g. `1,000,000` gives
      `cfAff = 2,000,000, cfOth = 0`).
    - **Adjudication (SpecB wins on statutory fidelity + SpecA Verdict discipline)**: Verbatim `Art. 40^2(4)`
      & `(7^1)` do not prescribe an affiliated-first priority when `min(aff, 500k) + oth > 1M`. Gold computes
      the unique split automatically whenever the admissible interval collapses to a point, accepts an explicit
      admissible choice otherwise, and blocks with `Verdict.blocked (.disputed 40020701)` if left unspecified
      when non-unique! -/
theorem div_D11_atad_safe_harbor_priority_split :
    let bnr5 : BnrRate := { ron4 := 50000, pos := by decide +kernel }
    let grp : Borrower := ⟨true, [], false, false⟩
    let specA := evalAtadBorrowing {
      bnrRateOpt := some bnr5, ebcAffiliatedNonAsset := 3000000, ebcOther := 4000000,
      accountingRev := -7000000, accountingExp := 0, nonTaxableRev := 0, citExpense := 0, taxDepreciation := 0 }
    let specB_affFirst := nextCarry grp 5 0 ⟨0, 0⟩ ⟨3000000, 4000000⟩ 2500000
    let specB_othFirst := nextCarry grp 5 0 ⟨0, 0⟩ ⟨3000000, 4000000⟩ 1000000
    (match specA with | .value r => (r.carryforwardAffiliated, r.carryforwardOther) | _ => (-1, -1)) =
      (500000, 1500000) ∧
    specB_affFirst = some ⟨500000, 1500000⟩ ∧
    specB_othFirst = some ⟨2000000, 0⟩ ∧
    specB_affFirst ≠ specB_othFirst := by
  decide +kernel

/-- **D12 (`Art. 40^3(3)` Loss-of-Tax-Right Gate & `Art. 40^3(11)` 12-Month Temporary Exemption Scope)**
    - Witness A (`Art. 40^3(3) lit. a)`): Transfer from RO head office to foreign PE where Romania retains
      taxing rights (`losesRomanianTaxRight = false`): SpecB yields `0` tax, SpecA yields `16,000`.
    - Witness B (`Art. 40^3(11)`): `taxResidenceShift` with `isTemporaryFinanceCollateralUnder12Mo = true`:
      SpecA exempts (`0`), whereas SpecB restricts `Art. 40^3(11)` strictly to asset transfers (not residence shift).
    - **Adjudication (SpecB wins)**: Verbatim `Art. 40^3(3) lit. a), b), d)` explicitly condition exit tax
      on Romania losing its taxing right, and verbatim `Art. 40^3(11)` applies ONLY to "transferurilor de active". -/
theorem div_D12_exit_tax_right_and_temp_scope :
    let specA_retain := (evalExitTax {
      transferKind := .assetsHeadOfficeToForeignPE, destination := .euMemberState,
      marketValue := 200000, taxValue := 100000 }).exitTaxDue
    let specB_retain := (assessExit (.headOfficeToForeignPE false .ordinary) 200000 100000).tax
    let specA_resTemp := (evalExitTax {
      transferKind := .taxResidenceShift, destination := .euMemberState,
      marketValue := 200000, taxValue := 100000,
      isTemporaryFinanceCollateralUnder12Mo := true }).exitTaxDue
    let specB_res := (assessExit (.residenceAbroad false) 200000 100000).tax
    specA_retain = 16000 ∧ specB_retain = 0 ∧ specA_retain ≠ specB_retain ∧
    specA_resTemp = 0 ∧ specB_res = 16000 ∧ specA_resTemp ≠ specB_res := by
  decide +kernel

/-- **D13 (`Art. 40^3(4^1)-(4^4)` CPF Art. 167 Offset & Guarantee Condition Precedent for Instalments)**
    - Witness: EU exit tax `16,000`, `offsettable = 1,000`, `oldestArrearsInDays = 91` (`> 90` days risk!),
      `jointLiability = false`, `guaranteeProvided = false`:
      SpecB offsets `1,000` (`Art. 40^3(4^4) lit. b)`) and DENIES 5-year instalments (`dueNow = 15,000, instalments = 0`),
      while SpecA ignores offset and still returns `instalment5YrEligible = true` with `[3200; 5]`.
    - **Adjudication (SpecB wins)**: Verbatim `Art. 40^3(4^1)` makes guarantee constitution a condition
      precedent ("se acordă cu condiția constituirii garanției"), and verbatim `Art. 40^3(4^4) lit. b)`
      removes CPF `Art. 167` offsettable amounts before scheduling. -/
theorem div_D13_exit_offset_and_guarantee_gate :
    let specA := evalExitTax {
      transferKind := .assetsHeadOfficeToForeignPE, destination := .euMemberState,
      marketValue := 200000, taxValue := 100000,
      hasTaxArrearsOver90dOr20k := true, hasJointLiabilityArt42_10 := false }
    let specB := exitPayments 16000 1000 .eu ⟨false, 91, 16000, false, false⟩ true
    specA.instalment5YrEligible = true ∧ specA.guaranteeRequired = true ∧
    specB = ⟨1000, 15000, 0, 0⟩ ∧ specA.instalment5YrEligible ≠ (specB.instalments == 5) := by
  decide +kernel

/-- **D14 (`Art. 40^4` ATAD GAAR Explicit 3-Prong Statutory Decomposition vs Collapsed `Option Bool`)**
    - Witness: Arrangement with `taxAdvantageAMainPurpose = true`, `advantageDefeatsTaxProvisionPurpose = false`,
      `validCommercialReasons = false`: SpecB explicitly tests all 3 statutory prongs and keeps `asStructured = 1,000`,
      while SpecA takes a single `Option Bool` and provides `Verdict.ask (.artificialTransaction id)` when open.
    - **Adjudication (Hybrid Gold)**: Gold decomposes all 3 cumulative `Art. 40^4(1)-(2)` prongs as `Option Bool`,
      short-circuiting to `asStructured` whenever any known prong defeats abuse and returning `Verdict.ask`
      when unresolved prongs remain (collapsing when `taxWith = taxWithout`). -/
theorem div_D14_gaar_3prong_and_verdict :
    let specB_noDefeat := liabilityUnderGAAR ⟨true, false, false⟩ 1000 5500
    let specA_open := evalAtadGaar 42 none 1000 5500
    specB_noDefeat = 1000 ∧
    specA_open = Verdict.ask (.artificialTransaction 42) (.value 5500) (.value 1000) := by
  decide +kernel

/-- **D15 (`Art. 40^5(2),(3),(5)` CFC Own Foreign PE, Listed-vs-Undistributed Numerator, & Financial Undertaking Gate)**
    - Witness A (`Art. 40^5(2)`): Exempt foreign PE (`ownForeignPE true`): SpecB includes `100%` (`5,000`);
      SpecA only models foreign subsidiaries.
    - Witness B (`Art. 40^5(5) lit. a)` vs `(3)`): Entity with `totalRevenue = 30,000`, total `listedRevenue = 12,000`
      (`40% > 1/3`), of which `4,000` distributed and `8,000` undistributed (`26.7% ≤ 1/3`):
      SpecB classifies as CFC (`isCFC = true`, `cfcInclusion = 8,000 * 80% = 6,400`), whereas SpecA using
      only `passiveNonDistributedIncome = 8,000` falsely triggers the `≤ 1/3` carve-out (`includedPassiveBase = 0`)!
    - Witness C (`Art. 40^5(5) lit. a)` & `lit. b)` financial undertaking): `totalRevenue = 30,000`,
      total `listedRevenue = 9,000` (`≤ 1/3`), `passiveFromRoTaxpayerOrAssoc = 12,000`: SpecB exempts via
      `lit. a)` (`isCFC = false`), while SpecA only tested `lit. b)` (`cfcOneThirdCarveOut = false`)!
    - **Adjudication (Hybrid Gold)**: Adopt SpecB's `Art. 40^5(2)` own foreign PE, separate `totalListedRevenue`
      vs `undistributedListedIncome`, and independent `lit. a)`/`lit. b)` `≤ 1/3` carve-outs, AND retain
      SpecA's `Art. 40^5(11)`/`Art. 39` foreign tax credit, `Art. 40^5(9)-(10)` double-tax relief, and
      `Verdict.ask (.businessPurpose entityId)` for unknown EU/EEA substance (`Art. 40^5(4)`). -/
theorem div_D15_cfc_pe_numerator_and_financial :
    let specB_pe := cfcInclusion {
      subject := .ownForeignPE true, foreignTaxPaid := 0, notionalRomanianCIT := 16000,
      totalRevenue := 30000, listedRevenue := ⟨12000, 0, 0, 0, 0, 0⟩,
      financialUndertaking := false, listedRevenueFromTaxpayerAndAssociates := 0,
      location := .otherThirdState,
      substantialActivityEvidencedByPeopleEquipmentAssetsPremises := false,
      undistributedListedIncome := ⟨5000, 0, 0, 0, 0, 0⟩ }
    let specA_dist := evalCfc {
      entityId := 9, directIndirectVotingPct := 80 / 100, directIndirectCapitalPct := 80 / 100,
      directIndirectProfitPct := 80 / 100, participationShareForInclusion := 80 / 100,
      foreignActualCitPaid := 0, notionalRomanianCit := 16000,
      totalEntityRevenues := 30000, passiveNonDistributedIncome := 8000,
      isEuOrEeaResident := false, hasSubstantiveEconomicActivity := some false }
    let specB_dist := cfcInclusion {
      subject := .company ⟨80, 80, 80⟩ 80, foreignTaxPaid := 0, notionalRomanianCIT := 16000,
      totalRevenue := 30000, listedRevenue := ⟨12000, 0, 0, 0, 0, 0⟩,
      financialUndertaking := false, listedRevenueFromTaxpayerAndAssociates := 0,
      location := .otherThirdState,
      substantialActivityEvidencedByPeopleEquipmentAssetsPremises := false,
      undistributedListedIncome := ⟨8000, 0, 0, 0, 0, 0⟩ }
    let specA_fin := cfcOneThirdCarveOut {
      entityId := 10, directIndirectVotingPct := 80 / 100, directIndirectCapitalPct := 80 / 100,
      directIndirectProfitPct := 80 / 100, participationShareForInclusion := 80 / 100,
      foreignActualCitPaid := 0, notionalRomanianCit := 16000,
      totalEntityRevenues := 30000, passiveNonDistributedIncome := 9000,
      isFinancialUndertaking := true, passiveFromRoTaxpayerOrAssoc := 12000,
      isEuOrEeaResident := false, hasSubstantiveEconomicActivity := some false }
    let specB_fin := isCFC {
      subject := .company ⟨80, 80, 80⟩ 80, foreignTaxPaid := 0, notionalRomanianCIT := 16000,
      totalRevenue := 30000, listedRevenue := ⟨9000, 0, 0, 0, 0, 0⟩,
      financialUndertaking := true, listedRevenueFromTaxpayerAndAssociates := 12000,
      location := .otherThirdState,
      substantialActivityEvidencedByPeopleEquipmentAssetsPremises := false,
      undistributedListedIncome := ⟨9000, 0, 0, 0, 0, 0⟩ }
    specB_pe = 5000 ∧
    (match specA_dist with | .value r => r.includedPassiveBase | _ => -1) = 0 ∧
    specB_dist = 6400 ∧
    specA_fin = false ∧ specB_fin = false := by
  decide +kernel

/-- **D16 (Zero Fact-Asserting Defaults: `Verdict.ask` & `Verdict.blocked` Discipline)**
    - Witness: When `exclusiveBusinessUse = none`, `bnrRateOpt = none`, `isFraudOrTaxEvasion = none`,
      or EU/EEA `hasSubstantiveEconomicActivity = none`, SpecA returns `Verdict.ask` / `Verdict.blocked`
      (refusing to invent facts), whereas SpecB takes total plain `Bool`/`Rat` inputs.
    - **Adjudication (SpecA wins on Verdict discipline)**: Gold enforces strict `Verdict` uncertainty
      across all open-textured legal judgments, missing BNR fixings, pre-2024 historical receivable regimes,
      and non-unique `Art. 40^2(7^1)` safe-harbor splits, with short-circuiting on independent disqualifiers. -/
theorem div_D16_verdict_discipline_no_silent_defaults :
    (evalVehicleExpense {
      vehicleId := 3, maxAuthorizedMassKg := 1800, passengerSeatsInclDriver := 5,
      exemptUse := none, exclusiveBusinessUse := none,
      baseOperatingExpense := 2000, nonDeductibleVat := 0 }).questions = [.exclusiveBusinessUse 3] ∧
    evalAtadBorrowing {
      bnrRateOpt := none, ebcAffiliatedNonAsset := 1000000, ebcOther := 0,
      accountingRev := 10000000, accountingExp := 8000000, nonTaxableRev := 0,
      citExpense := 320000, taxDepreciation := 100000 } =
      .blocked (.missing [.bnrFixingCloseFY]) ∧
    (evalReorganization {
      txnId := 5, opKind := .merger, jurisdiction := .domesticRO,
      cashBootRatio := 0, assetsRemainInRoPE := true, taxValueContinuity := true,
      isFraudOrTaxEvasion := none, marketValue := 500000, taxValue := 200000,
      transferredAssetRatio := 1, cedentTaxLoss := 0 }).questions = [.artificialTransaction 5] ∧
    (evalCfc {
      entityId := 8, directIndirectVotingPct := 80 / 100, directIndirectCapitalPct := 80 / 100,
      directIndirectProfitPct := 80 / 100, participationShareForInclusion := 80 / 100,
      foreignActualCitPaid := 0, notionalRomanianCit := 16000,
      totalEntityRevenues := 30000, passiveNonDistributedIncome := 20000,
      isEuOrEeaResident := true, hasSubstantiveEconomicActivity := none }).questions =
      [.businessPurpose 8] := by
  decide +kernel

end RoFiscal.L2.ProfitDeep_Equiv
