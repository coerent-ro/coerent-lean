-- ABOUTME: Kernel-verified Gold evaluators for Legea 227/2015 Articles 28 and 29 (Titlul II - Fiscal Depreciation and Leasing).
-- ABOUTME: Covers Art. 28(1)-(26) including 2026 superaccelerated 65%, intangibles, special/M1/conservation/natural-resource rules, and Art. 29(1)-(5) leasing.

import RoFiscal.Core.Dated
import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02

namespace RoFiscal.Articles.ProfitDeep

/-- Unified statutory vehicle activity categories preserving the exact verbatim asymmetry between
    `Art. 25(3) lit. l) pct. 1–5` (operating expenses) and `Art. 28(14) lit. a)–d)` (M1 depreciation cap):
    - `testDriveOrDemonstration`: uncapped under `Art. 28(14) lit. b)`, NOT exempt in `Art. 25(3) lit. l)`.
    - `commercialStock`: 100% exempt under `Art. 25(3) lit. l) pct. 5`, NOT listed in `Art. 28(14)`. -/
inductive VehicleActivity where
  | ordinary
  | emergencySecurityCourier
  | salesOrPurchasingAgent
  | paidPassengersOrTaxi
  | paidServicesRentalDrivingSchool
  | operatingLeaseToCustomer
  | commercialStock
  | testDriveOrDemonstration
deriving DecidableEq, Repr

/-- `Art. 25(3) lit. l) pct. 2–5`: activity exceptions that grant 100% operating-expense deductibility
    without requiring exclusive business use.
    Note: `Art. 25(3) lit. l) pct. 1` (`emergencySecurityCourier`) explicitly requires exclusive use
    (*"vehiculele utilizate exclusiv pentru servicii de urgență, servicii de pază și protecție și servicii de curierat"*),
    so non-exclusive / private use reverts to the 50% limit (HG 1/2016 Title II pct. 16(1), Title VII pct. 68(4)-(5)). -/
def VehicleActivity.fullOperatingExpense : VehicleActivity → Bool
  | .salesOrPurchasingAgent | .paidPassengersOrTaxi
  | .paidServicesRentalDrivingSchool | .operatingLeaseToCustomer | .commercialStock => true
  | .ordinary | .emergencySecurityCourier | .testDriveOrDemonstration => false

/-- `Art. 28(14) lit. b)–d)`: M1 depreciation exceptions that apply without requiring exclusive business use
    (`HG 1/2016 Titlul II pct. 16, 27`, `Titlul VII pct. 68(4)-(6)`).
    Note: `Art. 28(14) lit. a)` (`.emergencySecurityCourier`) expressly requires exclusive use
    (*"utilizate exclusiv"*), so mixed/private use reverts to the `1,500 lei/month` cap (`B5`). -/
def VehicleActivity.uncappedM1DepreciationWithoutExclusivity : VehicleActivity → Bool
  | .salesOrPurchasingAgent | .paidPassengersOrTaxi
  | .paidServicesRentalDrivingSchool | .operatingLeaseToCustomer | .testDriveOrDemonstration => true
  | .ordinary | .emergencySecurityCourier | .commercialStock => false

def VehicleActivity.isUncappedM1Depreciation : VehicleActivity → Bool
  | .emergencySecurityCourier | .salesOrPurchasingAgent | .paidPassengersOrTaxi
  | .paidServicesRentalDrivingSchool | .operatingLeaseToCustomer | .testDriveOrDemonstration => true
  | .ordinary | .commercialStock => false

inductive DepreciationMethod where
  | linear
  | decliningBalance
  | accelerated
  | superAccelerated2026 -- Art. 28(8^1)-(8^3): up to 65% Year 1 for new 2026 sub. 2.1 / 2.4 assets
deriving DecidableEq, Repr

end RoFiscal.Articles.ProfitDeep

namespace RoFiscal.Articles.Art28_29

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.ProfitDeep (VehicleActivity DepreciationMethod)

/-! ## 1. Provenance Pinning for All 34 Active Paragraphs of Articles 28 & 29 -/

private def art28_29_cites : List Cite := [
  { art := 2800, para :=  100, textSha := 0x53be4965750a96122b932ff082c9fb3dd1da0e40cdd085d7c1b7231676874533 }, -- Art. 28(1)
  { art := 2800, para :=  200, textSha := 0x12d9e164d4745275b8f5b1878c9b636dfa078211f4cbd5862d42c5a093009232 }, -- Art. 28(2)
  { art := 2800, para :=  300, textSha := 0x7a8e3f3ff34fdc0bed93dc4f7681659c4d101243d8b47dba4863155ac632cc84 }, -- Art. 28(3)
  { art := 2800, para :=  400, textSha := 0x4a85bd8b618df4402c16f77bc386719ecd9fd23003d9d51bc590d45029b817db }, -- Art. 28(4)
  { art := 2800, para :=  500, textSha := 0xc140bb537c1bc9d43ce6af7cbc310b3d7c8019aca3997efbcf5d9dbeeef890fc }, -- Art. 28(5)
  { art := 2800, para :=  600, textSha := 0x2082e5888277bb22b3f8fe5d1dfe619c33cd58f5c8c16a88ee4d9a5148068478 }, -- Art. 28(6)
  { art := 2800, para :=  700, textSha := 0x8bddcb0ddca83ee204365935f2cf0ce223e64f8fd8ee0087d9f9cb2c6b367aef }, -- Art. 28(7)
  { art := 2800, para :=  800, textSha := 0xa6ca7a93bc4d2cca97ba1be7e6b08314a8fa5c3a424ba11e4759f8a6007e6e6a }, -- Art. 28(8)
  { art := 2800, para :=  801, textSha := 0x3895ef731cff6cc33695d08ea5769c28d017668bcba3f2394589f057611a703c }, -- Art. 28(8^1)
  { art := 2800, para :=  802, textSha := 0x8de316c19917be88e27c85adb7c99eacd5c10d286bfe3d6f3d6885b2511725cd }, -- Art. 28(8^2)
  { art := 2800, para :=  803, textSha := 0xe13cfde8762ebbb4d2f42937ff07af2bbe4f908a0f9770ee4d58ce0c2937cf8e }, -- Art. 28(8^3)
  { art := 2800, para :=  900, textSha := 0x489eb8a76678451393035dbf6959aeb7db00eb4a00aa3127c84f64d0ae8c22bc }, -- Art. 28(9)
  { art := 2800, para := 1000, textSha := 0x41d17da9218dd19d3739f87afe398fbbdf14e05014ce4e1de6da58a33b205c75 }, -- Art. 28(10)
  { art := 2800, para := 1100, textSha := 0xa8bf16fc14b0a440e0a11483793c3e75e58a7cdc895450ac267dcec5d0bf92cd }, -- Art. 28(11)
  { art := 2800, para := 1200, textSha := 0x419092efdb428277b24b5d9a0c942e2f9e55b070ec0ac490af2684ef922780ed }, -- Art. 28(12)
  { art := 2800, para := 1300, textSha := 0xa7865c8bc6fda6e1b4678162018bbcc5df9a10a9477bf501832f7c16db403db4 }, -- Art. 28(13)
  { art := 2800, para := 1400, textSha := 0xbaa80cec540e63e1be622570318230fc66e62ee05dd1228d9fd3005c3320107b }, -- Art. 28(14)
  { art := 2800, para := 1500, textSha := 0xae930dfecceed8e173054c37dda5538f9f68b61505464626ac7b77483a7bba2a }, -- Art. 28(15)
  { art := 2800, para := 1600, textSha := 0x33e6d97315462886766353e2205d8a7073e368b464eb257bb9cd25ef84e6d27c }, -- Art. 28(16)
  { art := 2800, para := 1700, textSha := 0x0f89722441e1027265a3abf636a794cedf2f03ddbc3e126192bb055ac794e04d }, -- Art. 28(17)
  { art := 2800, para := 1800, textSha := 0xeae2aaf99756cfa11bc39b9b641bb5a7dac4414283d259c1b2091a1965a9d595 }, -- Art. 28(18)
  { art := 2800, para := 1900, textSha := 0x170e3768ec7e22e5bfb13fe26b22fccdc4c649d60f181a5423eca76500ea188f }, -- Art. 28(19)
  { art := 2800, para := 2000, textSha := 0x46a246eda860db6ad1842efed7188e419ac24e4f96aacbd8b2cb2d87c9014e6a }, -- Art. 28(20)
  { art := 2800, para := 2100, textSha := 0xeb17cecd03468545af2f9938b0ab9afb9603bcaaebc646ab3f93ff9a84e37ef5 }, -- Art. 28(21)
  { art := 2800, para := 2200, textSha := 0x58459df425e0931d4e9ebd935ea0916b057e285fd1f165474e60e7a19b211319 }, -- Art. 28(22)
  { art := 2800, para := 2300, textSha := 0x63391f94ecd525f0c0618c0da6bcb3dd9a1516dab7a788062ddd57963da0d317 }, -- Art. 28(23)
  { art := 2800, para := 2400, textSha := 0x9216c56de5ec6e4a91079752be45d684e29eb8f1bdfb1252dd0ca366d530c439 }, -- Art. 28(24)
  { art := 2800, para := 2500, textSha := 0x4d1834ebb69e9deb5c2742a1dc85b564949ed0ff0b18b066d6524494cf1cef5f }, -- Art. 28(25)
  { art := 2800, para := 2600, textSha := 0x0732eb9fc7d4cd32af78144b607eee472a020e52c47a318fe46b5369425fd7e1 }, -- Art. 28(26)
  { art := 2900, para :=  100, textSha := 0xd733e64686ff19bc9fabfa77ca4dc1ed6b3a626c450d1f311f9fb05f78afe441 }, -- Art. 29(1)
  { art := 2900, para :=  200, textSha := 0xa12bc3b472dc087d2f7df1ec545cc5d0346618d1f6854c0bda6c0d79d845f590 }, -- Art. 29(2)
  { art := 2900, para :=  300, textSha := 0x3c1a9339601b1457ce82280ba9f28fb67f0c0fa0ab63f3dc59ae4ffd68971333 }, -- Art. 29(3)
  { art := 2900, para :=  400, textSha := 0xcf27964e8b03200c09ad4651b27cae98f0240f51f7bae14613444512b02e24e0 }, -- Art. 29(4)
  { art := 2900, para :=  500, textSha := 0xc6458a392f2f5aea55fe26ad004fef598a3b26689ac994cdea7d189d582cc577 }  -- Art. 29(5)
]

private def citeMatchesT02 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T02.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem art28_29_cites_fresh :
    art28_29_cites.all citeMatchesT02 = true := by
  decide +kernel

/-! ## 1b. Core Art. 28 Depreciation Primitives & M1 Passenger Car Caps -/

private theorem clampNonneg_of_nonneg (a : Rat) (ha : 0 ≤ a) : RatUtil.clampNonneg a = a := by
  simp [RatUtil.clampNonneg, ha]

inductive DepreciationAssetCategory where
  | building
  | techEquipmentSub21
  | computersPeripherals
  | animalsPlantationsSub24
  | patent
  | software
  | otherTangible
  | otherIntangible
  | nonDepreciable
deriving DecidableEq, Repr

def isDepreciationMethodPermitted (cat : DepreciationAssetCategory) (m : DepreciationMethod)
    (isNewCommissionedIn2026 : Bool) : Bool :=
  match cat, m with
  | .nonDepreciable, _ => false
  | .building, .linear => true
  | .building, _ => false
  | .techEquipmentSub21, .superAccelerated2026 => isNewCommissionedIn2026
  | .techEquipmentSub21, _ => true
  | .computersPeripherals, .superAccelerated2026 => false
  | .computersPeripherals, _ => true
  | .animalsPlantationsSub24, .linear => true
  | .animalsPlantationsSub24, .decliningBalance => true
  | .animalsPlantationsSub24, .accelerated => false
  | .animalsPlantationsSub24, .superAccelerated2026 => isNewCommissionedIn2026
  | .patent, .superAccelerated2026 => false
  | .patent, _ => true
  | .software, .linear => true
  | .software, .decliningBalance => true
  | .software, _ => false
  | .otherTangible, .linear => true
  | .otherTangible, .decliningBalance => true
  | .otherTangible, _ => false
  | .otherIntangible, .linear => true
  | .otherIntangible, _ => false

def decliningBalanceCoeff (lifeYears : Nat) : Option Rat :=
  if 2 ≤ lifeYears ∧ lifeYears ≤ 5 then some (3 / 2)
  else if 6 ≤ lifeYears ∧ lifeYears ≤ 10 then some 2
  else if 10 < lifeYears then some (5 / 2)
  else none

def decliningScheduleAux (declarationRate : Rat) : Nat → Rat → List Rat
  | 0, _ => []
  | 1, remVal => [remVal]
  | n + 2, remVal =>
      let remYears : Nat := n + 2
      let declAmt := remVal * declarationRate
      let linAmt := remVal / (remYears : Rat)
      if declAmt ≤ linAmt then List.replicate remYears linAmt
      else declAmt :: decliningScheduleAux declarationRate (n + 1) (remVal - declAmt)

def decliningSchedule (entryValue : Rat) (lifeYears : Nat) : List Rat :=
  match decliningBalanceCoeff lifeYears with
  | none => []
  | some k => decliningScheduleAux (k / (lifeYears : Rat)) lifeYears (RatUtil.clampNonneg entryValue)

def acceleratedYear1Depreciation (entryValue electedY1Rate : Rat) : Rat :=
  RatUtil.clampNonneg entryValue * RatUtil.minRat (RatUtil.clampNonneg electedY1Rate) (50 / 100 : Rat)

def acceleratedSubsequentAnnual (entryValue electedY1Rate : Rat) (lifeYears : Nat) : Rat :=
  if lifeYears ≤ 1 then 0
  else (RatUtil.clampNonneg entryValue - acceleratedYear1Depreciation entryValue electedY1Rate) / ((lifeYears - 1 : Nat) : Rat)

def superAcceleratedYear1Depreciation (entryValue electedY1Rate : Rat) : Rat :=
  RatUtil.clampNonneg entryValue * RatUtil.minRat (RatUtil.clampNonneg electedY1Rate) (65 / 100 : Rat)

def superAcceleratedSubsequentAnnual (entryValue electedY1Rate : Rat) (lifeYears : Nat) : Rat :=
  if lifeYears ≤ 1 then 0
  else (RatUtil.clampNonneg entryValue - superAcceleratedYear1Depreciation entryValue electedY1Rate) / ((lifeYears - 1 : Nat) : Rat)

theorem accelerated_full_recovery (entryValue electedY1Rate : Rat) (lifeYears : Nat)
    (hVal : 0 ≤ entryValue) (hLife : 2 ≤ lifeYears) :
    acceleratedYear1Depreciation entryValue electedY1Rate +
    ((lifeYears - 1 : Nat) : Rat) * acceleratedSubsequentAnnual entryValue electedY1Rate lifeYears =
    entryValue := by
  have hNotLe : ¬(lifeYears ≤ 1) := by omega
  have hRemPos : 0 < lifeYears - 1 := by omega
  have hRemNe : (((lifeYears - 1 : Nat) : Rat)) ≠ 0 := by
    intro h0
    have hlt : (0 : Rat) < ((lifeYears - 1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hRemPos
    rw [h0] at hlt; exact absurd hlt (by decide +kernel)
  unfold acceleratedSubsequentAnnual
  simp only [hNotLe, ↓reduceIte]
  rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (((lifeYears - 1 : Nat) : Rat)),
      Rat.mul_assoc, Rat.mul_inv_cancel _ hRemNe, Rat.mul_one, clampNonneg_of_nonneg entryValue hVal]
  grind

theorem superAccelerated2026_full_recovery (entryValue electedY1Rate : Rat) (lifeYears : Nat)
    (hVal : 0 ≤ entryValue) (hLife : 2 ≤ lifeYears) :
    superAcceleratedYear1Depreciation entryValue electedY1Rate +
    ((lifeYears - 1 : Nat) : Rat) * superAcceleratedSubsequentAnnual entryValue electedY1Rate lifeYears =
    entryValue := by
  have hNotLe : ¬(lifeYears ≤ 1) := by omega
  have hRemPos : 0 < lifeYears - 1 := by omega
  have hRemNe : (((lifeYears - 1 : Nat) : Rat)) ≠ 0 := by
    intro h0
    have hlt : (0 : Rat) < ((lifeYears - 1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hRemPos
    rw [h0] at hlt; exact absurd hlt (by decide +kernel)
  unfold superAcceleratedSubsequentAnnual
  simp only [hNotLe, ↓reduceIte]
  rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (((lifeYears - 1 : Nat) : Rat)),
      Rat.mul_assoc, Rat.mul_inv_cancel _ hRemNe, Rat.mul_one, clampNonneg_of_nonneg entryValue hVal]
  grind

/-- `Art. 28(12) lit. a)` & `lit. l)`: Depreciation starts the month after commissioning (same month on reorg). -/
def depreciationStartYearMonth (commYear : Int) (commMonth : Nat)
    (isReorganizationContinuation : Bool) : Int × Nat :=
  if isReorganizationContinuation then (commYear, commMonth)
  else if commMonth < 12 then (commYear, commMonth + 1)
  else (commYear + 1, 1)

def m1CarMonthlyCapLei : Rat := 1500

structure M1DepResult where
  deductible : Rat
  nonDeductible : Rat
deriving DecidableEq, Repr

/-- `Art. 28(12) lit. j)` & `Art. 28(14)` M1 passenger car monthly depreciation evaluator:
    - Under `Art. 28(12) lit. j)`, an extra management/administration car (`isExtraManagementCar = true`,
      exceeding 1 car per manager per `Art. 25(3) lit. m)`) gets `0` deductible tax depreciation.
    - Non-M1 or `> 9` seats, and `Art. 28(14) lit. b)–d)` activities are uncapped.
    - `Art. 28(14) lit. a)` (`.emergencySecurityCourier`) requires `exclusiveBusinessUse = some true`
      to uncap: `some false` reverts to `1,500 lei/month`, and `none` blocks on `.missing [.historicalText 28 14]`.
    - All other M1 cars (`<= 9` seats, e.g. `.ordinary`, `.commercialStock`) are capped at `1,500 lei/month`. -/
def evalM1CarDepreciation (rawMonthlyDep : Rat) (isM1 : Bool) (seats : Nat)
    (activity : VehicleActivity) (isExtraManagementCar : Bool)
    (exclusiveBusinessUse : Option Bool) : Verdict M1DepResult :=
  let raw := RatUtil.clampNonneg rawMonthlyDep
  if isExtraManagementCar then
    .value { deductible := 0, nonDeductible := raw }
  else if !(isM1 && decide (seats ≤ 9)) || activity.uncappedM1DepreciationWithoutExclusivity then
    .value { deductible := raw, nonDeductible := 0 }
  else if activity == .emergencySecurityCourier then
    match exclusiveBusinessUse with
    | some true => .value { deductible := raw, nonDeductible := 0 }
    | some false =>
        let ded := RatUtil.minRat raw m1CarMonthlyCapLei
        .value { deductible := ded, nonDeductible := raw - ded }
    | none => .blocked (.missing [.historicalText 28 14])
  else
    let ded := RatUtil.minRat raw m1CarMonthlyCapLei
    .value { deductible := ded, nonDeductible := raw - ded }

/-- `Art. 28(12) lit. j)`, `Art. 28(14)`, & `HG 1/2016 Titlul II pct. 27`: Upon disposal of an M1 car,
    an extra management car (`isExtraManagementCar = true`) has `0` deductible remaining tax value;
    `.emergencySecurityCourier` requires `exclusiveBusinessUse = some true` to uncap (`some false` caps at
    `1,500 lei * remainingMonths`, `none` blocks on `.missing [.historicalText 28 14]`);
    other capped M1 cars are deductible up to `1,500 lei * remainingMonths`. -/
def m1CarDisposalDeductible (remainingUnamortized : Rat) (remainingMonths : Nat)
    (isM1 : Bool) (seats : Nat) (activity : VehicleActivity) (isExtraManagementCar : Bool)
    (exclusiveBusinessUse : Option Bool) : Verdict Rat :=
  let rem := RatUtil.clampNonneg remainingUnamortized
  if isExtraManagementCar then .value 0
  else if !(isM1 && decide (seats ≤ 9)) || activity.uncappedM1DepreciationWithoutExclusivity then
    .value rem
  else if activity == .emergencySecurityCourier then
    match exclusiveBusinessUse with
    | some true => .value rem
    | some false => .value (RatUtil.minRat rem (m1CarMonthlyCapLei * (remainingMonths : Rat)))
    | none => .blocked (.missing [.historicalText 28 14])
  else
    .value (RatUtil.minRat rem (m1CarMonthlyCapLei * (remainingMonths : Rat)))

theorem m1Car_cap_and_conservation (raw : Rat) (seats : Nat) (hs : seats ≤ 9)
    (excl : Option Bool) :
    (∃ r, evalM1CarDepreciation raw true seats .ordinary false excl = .value r ∧
      r.deductible ≤ 1500 ∧ r.deductible + r.nonDeductible = RatUtil.clampNonneg raw) ∧
    evalM1CarDepreciation raw true seats .ordinary true excl =
      .value { deductible := 0, nonDeductible := RatUtil.clampNonneg raw } := by
  have hne : (VehicleActivity.ordinary == VehicleActivity.emergencySecurityCourier) = false := rfl
  dsimp only [evalM1CarDepreciation, m1CarMonthlyCapLei,
    VehicleActivity.uncappedM1DepreciationWithoutExclusivity]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.or_false, Bool.not_true, hs,
    decide_true, hne]
  exact ⟨⟨_, rfl, RatUtil.minRat_le_right _ _, by grind⟩, trivial⟩

/-! ## Shared Helpers -/

private def credibleYear28 (y : Nat) : Bool :=
  decide (1990 ≤ y ∧ y ≤ 2100)

private def credibleDay28 (d : Day) : Bool :=
  decide (ymd 1990 1 1 ≤ d ∧ d ≤ ymd 2100 12 31)

private def nextMonthYm (y : Int) (m : Nat) : Int × Nat :=
  if m < 12 then (y, m + 1) else (y + 1, 1)

private def sumRatList : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRatList xs

/-! ## 2. Asset Qualification, Deemed Assets, Exclusions, Grants & Elections (`Art. 28(1)-(4)`, `(13)`, `(20)`, `(21)`, `(25)`) -/

inductive Art28DeemedAssetKind where
  | litA_leasedConcessionOrAssociationInvestment
  | litB_partialCommissioningActualCosts
  | litC_miningOverburdenAndExtractionOpening
  | litD_subsequentTechUpgradeFutureBenefits
  | litE_ownFundsPublicDomainAssetOrUpgrade
  | litF_landImprovements
  | litG_biologicalAssetsAccounted
  | litH_dualOrVocationalEducationFixedAsset
  | litI_dualOrVocationalEducationInvestment
deriving DecidableEq, Repr

inductive Art28ExclusionKind where
  | litA_landIncludingForested
  | litB_paintingsAndArtworks
  | litC_goodwill
  | litD_lakesPondsAndMarshes
  | litE_budgetFundedPublicDomainAsset
  | litF_noValueLossByUsePerNorms
  | litG_restHomesProtocolYachtsAircraft
  | litH_indefiniteUsefulLifeIntangible
deriving DecidableEq, Repr

inductive Art28AssetQualificationScenario where
  | para2_and_21_ordinaryTangible
      (applicableFiscalYearStartYear : Nat)
      (isPreExistingAssetCarriedFromPriorFiscalYearArt45s21s3 : Bool)
      (usedForBusinessOrAdmin : Option Bool)
      (grossEntryValueLei : Rat)
      (nonDeductibleVatIncludedLei : Rat)
      (governmentGrantDeductedFromCarryingLei : Rat)
      (usefulLifeMonths : Nat)
      (electsDepreciationBelowThreshold : Option Bool)
      (post2026IndexedThresholdLei : Option Rat)
  | para3_deemedDepreciableAsset
      (deemedKind : Art28DeemedAssetKind)
      (fiscalBasisLei : Rat)
      (meetsStatutoryCategoryConditions : Option Bool)
  | para4_exclusionCheck
      (exclusionKind : Art28ExclusionKind)
      (resultOfInvestmentOrEconomicUse : Option Bool)
  | para20_safetyOrMedicalOfficeElection
      (isSafetyOrMedicalOfficeInvestment : Option Bool)
      (fiscalValueLei : Rat)
      (electsImmediateDeductionAtCommissioning : Option Bool)
  | para25_law15_1994Applicability
      (invokesLaw15Art8Exception : Option Bool)
deriving DecidableEq, Repr

inductive Art28QualificationStatus where
  | depreciableFixedAsset
  | continuingPreExistingBalanceUnderArt45s21s3
  | deemedDepreciableUnderArt28s3
  | notDeemedUnderArt28s3VerifyArt28s2
  | notExcludedByArt28s4VerifyArt28s2Qualification
  | art28s20ImmediateDeductionNotAppliedVerifyArt28s2
  | immediateDeductionAtCommissioning
  | electiveDepreciationBelowThresholdArt28s21
  | nonDepreciableExcludedUnderArt28s4
  | nonDepreciableOutsideArt28s2
  | unsupportedHistoricalThresholdPeriod
  | law15ExcludedExceptArt8
  | law15Art8ExceptionApplicable
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art28QualificationResult where
  status : Art28QualificationStatus
  isDepreciableAsset : Option Bool
  effectiveFiscalBasisLei : Option Rat
  applicableEntryThresholdLei : Option Rat
  immediateDeductionAllowedLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 28(1)`, `(2)`, `(3)(a)-(i)`, `(4)(a)-(h)`, `(13)`, `(20)`, `(21)`, `(25)`,
    `Art. 45(21^3)`, `OUG 8/2026 Arts. 6 & 10(2)` + `HG pct. 28, 31`:
    - Computes fiscal entry basis = `grossEntryValueLei + nonDeductibleVatIncludedLei - governmentGrantDeductedFromCarryingLei`
      (`Art. 28(13)` & `HG pct. 28(b)`).
    - Uses the taxpayer's applicable fiscal-year start year (`applicableFiscalYearStartYear` — calendar year,
      or modified FY starting year under `Art. 16(5)` & `OUG 8/2026 Art. 10(2)`): `2,500 lei` for `2016..2025`
      (`Legea 227/2015` + `HG 276/2013`), `5,000 lei` for `2026`, explicit `post2026IndexedThresholdLei` for `> 2026`,
      and flags pre-2016 years as `.unsupportedHistoricalThresholdPeriod` rather than applying `2,500 lei` before
      `HG 276/2013` took effect (`1 July 2013`).
    - Preserves pre-existing balances carried from prior fiscal years under `Art. 45(21^3)` without retroactive
      reclassification to the `5,000 lei` threshold.
    - Separates `Art. 28(2)` qualification from expense recovery (`lifeM ≤ 12` fails `(2)(c)` with
      `immediateDeductionAllowedLei = none`; `Art. 28(4)` carve-outs and non-applied `Art. 28(20)` elections
      return only the exclusion/election outcome with `isDepreciableAsset = none` pending `(2)` tests). -/
private def fixedAssetEntryThresholdSchedule28 : Core.Schedule Rat :=
  { name := "fixedAssetEntryThreshold"
    earliest := { first := Core.ymd 2025 1 1, value := 2500, source := ⟨"Legea nr. 227/2015", "art. 28 alin. (2) lit. b); HG nr. 276/2013"⟩ }
    later := [
      { first := Core.ymd 2026 1 1, value := 5000, source := ⟨"OUG nr. 8/2026", "art. 6 pct. 7, art. 10 alin. (2)"⟩ }
    ]
    publishedBefore := some (Core.ymd 2027 1 1) }

def evalArt28AssetQualificationAndBasis (c : Art28AssetQualificationScenario) :
    Art28QualificationResult :=
  match c with
  | .para2_and_21_ordinaryTangible fyStartY isPreExisting45s21s3 bizUse grossV ndVat grantDed lifeM electBelow idxThr =>
      let basis := grossV + ndVat - grantDed
      if !credibleYear28 fyStartY || grossV ≤ 0 || ndVat < 0 || grantDed < 0 ||
         basis ≤ 0 || lifeM == 0 then
        ⟨.invalidInput, none, none, none, none, []⟩
      else
        let badIdx : Bool :=
          (match fixedAssetEntryThresholdSchedule28.on (ymd (fyStartY : Int) 1 1) with | .pendingAct _ => true | _ => false) &&
          match idxThr with | some t => decide (t ≤ 0) | none => false
        if badIdx then
          ⟨.invalidInput, none, none, none, none, []⟩
        else if isPreExisting45s21s3 then
          -- OUG 8/2026 Art. 6 / Art. 45(21^3): applies ONLY from FY 2026 onward to existing qualifying
          -- depreciable fixed assets (business use + original useful life > 12 months) whose net entry
          -- value fell in the 2,500..5,000 lei band before the 2026 threshold increase.
          if fyStartY < 2026 || basis < 2500 || 5000 ≤ basis || lifeM ≤ 12 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 14, Art. 10(2) (Art. 45(21^3))
            ⟨.invalidInput, none, none, none, none, []⟩
          else match bizUse with
            | none =>
                ⟨.needsEvidence, none, some basis, none, none,
                  [.inputFact "c_para2_and_21_ordinary_tangible_used_for_business_or_admin" []]⟩
            | some false => ⟨.invalidInput, none, none, none, none, []⟩
            | some true =>
                ⟨.continuingPreExistingBalanceUnderArt45s21s3, some true, some basis, none, some 0, []⟩
        else if fyStartY < 2016 then
          -- Pre-Law 227/2015 / pre-HG 276/2013 historical threshold windows (e.g. 1,800 lei before 1 July 2013)
          -- are outside this Law 227/2015 + OUG 8/2026 threshold schedule.
          ⟨.unsupportedHistoricalThresholdPeriod, none, some basis, none, none, []⟩
        else
          let thrOpt : Option Rat :=
            match fixedAssetEntryThresholdSchedule28.on (Core.ymd (fyStartY : Int) 1 1) with
            | .beforeCoverage _ => some 2500
            | .inForce scheduled _ => some scheduled
            | .pendingAct _ =>
                match idxThr with
                | some t => if 0 < t then some t else none
                | none => none
          match bizUse with
          | none =>
              ⟨.needsEvidence, none, some basis, thrOpt, none,
                [.inputFact "c_para2_and_21_ordinary_tangible_used_for_business_or_admin" []]⟩
          | some false => ⟨.nonDepreciableOutsideArt28s2, some false, some basis, thrOpt, some 0, []⟩
          | some true =>
              if lifeM ≤ 12 then
                -- Art. 28(2)(c) requires normal useful life strictly > 1 year (> 12 months).
                -- Fails Art. 28(2) qualification; expense recovery is governed outside Art. 28(2).
                ⟨.nonDepreciableOutsideArt28s2, some false, some basis, thrOpt, none, []⟩
              else match thrOpt with
                | none =>
                    ⟨.needsEvidence, none, some basis, none, none,
                      [.inputFact "c_para2_and_21_ordinary_tangible_post2026_indexed_threshold_lei" []]⟩
                | some thr =>
                    if thr ≤ basis then
                      ⟨.depreciableFixedAsset, some true, some basis, some thr, some 0, []⟩
                    else match electBelow with
                      | none =>
                          ⟨.needsEvidence, none, some basis, some thr, none,
                            [.inputFact "c_para2_and_21_ordinary_tangible_elects_depreciation_below_threshold" []]⟩
                      | some true =>
                          ⟨.electiveDepreciationBelowThresholdArt28s21, some true, some basis, some thr, some 0, []⟩
                      | some false =>
                          ⟨.immediateDeductionAtCommissioning, some false, some basis, some thr, some basis, []⟩
  | .para3_deemedDepreciableAsset _ basis meets =>
      if basis ≤ 0 then ⟨.invalidInput, none, none, none, none, []⟩
      else match meets with
        | none =>
            ⟨.needsEvidence, none, some basis, none, none,
              [.inputFact "c_para3_deemed_depreciable_asset_meets_statutory_category_conditions" []]⟩
        | some false => ⟨.notDeemedUnderArt28s3VerifyArt28s2, none, some basis, none, none, []⟩
        | some true => ⟨.deemedDepreciableUnderArt28s3, some true, some basis, none, some 0, []⟩
  | .para4_exclusionCheck kind invOrBiz =>
      match kind with
      | .litD_lakesPondsAndMarshes | .litG_restHomesProtocolYachtsAircraft =>
          match invOrBiz with
          | none =>
              ⟨.needsEvidence, none, none, none, none,
                [.inputFact "c_para4_exclusion_check_result_of_investment_or_economic_use" []]⟩
          | some true =>
              -- Lakes built via investment (lit. d) or vessels/aircraft/rest homes used in economic activity (lit. g)
              -- are NOT excluded by Art. 28(4), but Art. 28(2) value/life/business-use tests remain separate.
              ⟨.notExcludedByArt28s4VerifyArt28s2Qualification, none, none, none, none, []⟩
          | some false =>
              ⟨.nonDepreciableExcludedUnderArt28s4, some false, none, none, none, []⟩
      | _ =>
          ⟨.nonDepreciableExcludedUnderArt28s4, some false, none, none, none, []⟩
  | .para20_safetyOrMedicalOfficeElection qualifies val electImm =>
      if val ≤ 0 then ⟨.invalidInput, none, none, none, none, []⟩
      else match qualifies with
        | none =>
            ⟨.needsEvidence, none, some val, none, none,
              [.inputFact "c_para20_safety_or_medical_office_election_is_safety_or_medical_office_investment" []]⟩
        | some false => ⟨.art28s20ImmediateDeductionNotAppliedVerifyArt28s2, none, some val, none, none, []⟩
        | some true =>
            match electImm with
            | none =>
                ⟨.needsEvidence, none, some val, none, none,
                  [.inputFact "c_para20_safety_or_medical_office_election_elects_immediate_deduction_at_commissioning" []]⟩
            | some true => ⟨.immediateDeductionAtCommissioning, some false, some val, none, some val, []⟩
            | some false => ⟨.art28s20ImmediateDeductionNotAppliedVerifyArt28s2, none, some val, none, none, []⟩
  | .para25_law15_1994Applicability art8 =>
      match art8 with
      | none =>
          ⟨.needsEvidence, none, none, none, none,
            [.inputFact "c_para25_law15_1994_applicability_invokes_law15_art8_exception" []]⟩
      | some true => ⟨.law15Art8ExceptionApplicable, none, none, none, none, []⟩
      | some false => ⟨.law15ExcludedExceptArt8, none, none, none, none, []⟩

/-! ## 3. Depreciation Methods & 2026 Superaccelerated 65% with WIP & Modified FY (`Art. 28(5)-(8^3)` & `HG pct. 25`) -/

inductive Art28MethodAssetGroup where
  | buildingArt28s5a
  | techEquipmentSub21Art28s5b
  | computersPeripheralsArt28s5b
  | animalsPlantationsSub24Art28s8s1
  | otherTangibleArt28s5c
deriving DecidableEq, Repr

inductive Art28TaxpayerFiscalYearRegime where
  | calendarYear2026
  | existingModifiedFiscalYearStarting2026 (modFiscalYearStartDay modFiscalYearEndDay : Day)
  | enteringFirstModifiedFiscalYearIn2026Art28s8s3a (modFiscalYearStartDay modFiscalYearEndDay : Day)
  | revertingToCalendarIn2026Art28s8s3b
deriving DecidableEq, Repr

inductive Art28MethodScenario where
  | para5_to_8_standardMethod
      (assetGroup : Art28MethodAssetGroup)
      (method : DepreciationMethod)
      (fiscalBasisLei : Rat)
      (usefulLifeYears : Nat)
      (electedYear1Pct : Option Rat)
  | para8s1_to_8s3_superAccelerated2026
      (assetGroup : Art28MethodAssetGroup)
      (fiscalYearRegime : Art28TaxpayerFiscalYearRegime)
      (isNewAsset : Option Bool)
      (claimsArt22ReinvestedProfitRelief : Option Bool)
      (isWipStartedBeforeWindowArt28s8s2 : Bool)
      (acquisitionOrWipStartDay : Day)
      (commissioningDay : Day)
      (fiscalBasisLei : Rat)
      (usefulLifeYears : Nat)
      (electedYear1Pct : Rat)
deriving DecidableEq, Repr

inductive Art28MethodStatus where
  | scheduleCalculated
  | methodNotPermittedForAssetGroup
  | superAcceleratedIneligibleOutsideWindowOrAsset
  | superAcceleratedIneligibleArt22s9ReliefConflict
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art28MethodResult where
  status : Art28MethodStatus
  year1DepreciationLei : Option Rat
  subsequentAnnualLinearLei : Option Rat
  monthlyLinearEquivalentLei : Option Rat
  degressiveCoefficient : Option Rat
  degressiveSwitchToLinearYear : Option Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Exact nominal 12-month modified fiscal year starting on the 1st of month `m ∈ 2..12` in 2026
    and ending on the last day of month `m - 1` in 2027 (`Law 82/1991 Art. 27(2)` & `Art. 16(5)`). -/
private def isValidNominal12MonthModFiscalYear (s e : Day) : Bool :=
  (List.range 11).any fun idx =>
    let m := idx + 2
    s == ymd 2026 m 1 && e == ymd 2027 m 1 - 1

private def degressiveSwitchYearAux (declarationRate : Rat) (curYear : Nat) : Nat → Rat → Nat
  | 0, _ => curYear
  | 1, _ => curYear
  | n + 2, remVal =>
      let remYears : Nat := n + 2
      let declAmt := remVal * declarationRate
      let linAmt := remVal / (remYears : Rat)
      if declAmt ≤ linAmt then curYear
      else degressiveSwitchYearAux declarationRate (curYear + 1) (n + 1) (remVal - declAmt)

private def toProfitDeepCat : Art28MethodAssetGroup → DepreciationAssetCategory
  | .buildingArt28s5a => .building
  | .techEquipmentSub21Art28s5b => .techEquipmentSub21
  | .computersPeripheralsArt28s5b => .computersPeripherals
  | .animalsPlantationsSub24Art28s8s1 => .animalsPlantationsSub24
  | .otherTangibleArt28s5c => .otherTangible

/-- `Art. 28(5)`, `(6)`, `(7)`, `(8)`, `(8^1)`, `(8^2)`, `(8^3)`, `Art. 22(9)` & `HG pct. 25`:
    - Strictly aligned with protected `ProfitDeep.isDepreciationMethodPermitted` and
      `decliningBalanceCoeff` (`1.5` for `2..5y`, `2.0` for `6..10y`, `2.5` for `> 10y`), and requires
      `usefulLifeYears ≥ 2` across all standard methods (`Art. 28(2)(c)`).
    - Rejects accelerated Year-1 percentages outside `(0, 50]` and superaccelerated outside `(0, 65]`.
    - Validates exact nominal 12-month modified FY cycles starting in 2026 (`Law 82/1991 Art. 27(2)`),
      excludes the pre-modified calendar stub under `Art. 28(8^3)(a)`, and requires evidence excluding
      `Art. 22(9)` reinvested-profit relief before certifying 65% superaccelerated depreciation
      (its 2026 exception allows at most ordinary acceleration on the specified classes). -/
def evalArt28MethodsAndSuperAccelerated (c : Art28MethodScenario) : Art28MethodResult :=
  match c with
  | .para5_to_8_standardMethod grp method basis lifeY electedY1Opt =>
      if basis ≤ 0 || lifeY < 2 then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else if method == .superAccelerated2026 then
        ⟨.methodNotPermittedForAssetGroup, none, none, none, none, none, []⟩
      else if !isDepreciationMethodPermitted (toProfitDeepCat grp) method false then
        ⟨.methodNotPermittedForAssetGroup, none, none, none, none, none, []⟩
      else match method with
        | .linear =>
            let ann := basis / (lifeY : Rat)
            let mon := basis / ((lifeY * 12 : Nat) : Rat)
            ⟨.scheduleCalculated, some ann, some ann, some mon, none, none, []⟩
        | .decliningBalance =>
            match decliningBalanceCoeff lifeY with
            | none => ⟨.invalidInput, none, none, none, none, none, []⟩
            | some k =>
                let declRate := k / (lifeY : Rat)
                let y1 := basis * declRate
                let swYr := degressiveSwitchYearAux declRate 1 lifeY basis
                let sched := decliningSchedule basis lifeY
                let lastLin := sched.getLast?
                ⟨.scheduleCalculated, some y1, lastLin, none, some k, some swYr, []⟩
        | .accelerated =>
            match electedY1Opt with
            | none =>
                ⟨.needsEvidence, none, none, none, none, none,
                  [.inputFact "c_para5_to_8_standard_method_elected_year1_pct" []]⟩
            | some pct =>
                if pct ≤ 0 || 50 < pct then
                  ⟨.invalidInput, none, none, none, none, none, []⟩
                else
                  let y1 := basis * (pct / 100)
                  let subAnn := (basis - y1) / ((lifeY - 1 : Nat) : Rat)
                  ⟨.scheduleCalculated, some y1, some subAnn, some (subAnn / 12), none, none, []⟩
        | .superAccelerated2026 =>
            ⟨.methodNotPermittedForAssetGroup, none, none, none, none, none, []⟩
  | .para8s1_to_8s3_superAccelerated2026 grp reg isNew claimsArt22 isWip acqOrWipStart commDay basis lifeY pct =>
      let badRegime : Bool := match reg with
        | .existingModifiedFiscalYearStarting2026 s e | .enteringFirstModifiedFiscalYearIn2026Art28s8s3a s e =>
            !isValidNominal12MonthModFiscalYear s e
        | _ => false
      if basis ≤ 0 || lifeY < 2 || pct ≤ 0 || 65 < pct ||
         !credibleDay28 acqOrWipStart || !credibleDay28 commDay || commDay < acqOrWipStart ||
         badRegime then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else if grp != .techEquipmentSub21Art28s5b && grp != .animalsPlantationsSub24Art28s8s1 then
        ⟨.superAcceleratedIneligibleOutsideWindowOrAsset, none, none, none, none, none, []⟩
      else match isNew with
        | none =>
            ⟨.needsEvidence, none, none, none, none, none,
              [.inputFact "c_para8s1_to_8s3_super_accelerated2026_is_new_asset" []]⟩
        | some false =>
            ⟨.superAcceleratedIneligibleOutsideWindowOrAsset, none, none, none, none, none, []⟩
        | some true =>
            let (winStart, winEnd, wipMaxStart) : Day × Day × Day := match reg with
              | .calendarYear2026 | .revertingToCalendarIn2026Art28s8s3b =>
                  (ymd 2026 1 1, ymd 2026 12 31, ymd 2025 12 31)
              | .existingModifiedFiscalYearStarting2026 s e | .enteringFirstModifiedFiscalYearIn2026Art28s8s3a s e =>
                  (s, e, s - 1)
            let commInWin : Bool := decide (winStart ≤ commDay ∧ commDay ≤ winEnd)
            let startOk : Bool :=
              if isWip then decide (acqOrWipStart ≤ wipMaxStart)
              else decide (winStart ≤ acqOrWipStart ∧ acqOrWipStart ≤ winEnd)
            if !commInWin || !startOk then
              ⟨.superAcceleratedIneligibleOutsideWindowOrAsset, none, none, none, none, none, []⟩
            else match claimsArt22 with
              | none =>
                  ⟨.needsEvidence, none, none, none, none, none,
                    [.inputFact "c_para8s1_to_8s3_super_accelerated2026_claims_art22_reinvested_profit_relief" []]⟩
              | some true =>
                  -- Art. 22(9): taxpayers applying reinvested-profit relief cannot use 65% superaccelerated
                  -- depreciation (the 2026 exception allows ordinary acceleration only on specified classes).
                  ⟨.superAcceleratedIneligibleArt22s9ReliefConflict, none, none, none, none, none, []⟩
              | some false =>
                  let y1 := basis * (pct / 100)
                  let subAnn := (basis - y1) / ((lifeY - 1 : Nat) : Rat)
                  ⟨.scheduleCalculated, some y1, some subAnn, some (subAnn / 12), none, none, []⟩

/-- Kernel verification of the official `HG 1/2016 Titlul II pct. 25` degressive example
    (`350,000 lei`, `10 years`, coeff `2.0`, switch to linear in year 6 at `22,937.60 lei/yr`). -/
theorem art28_7_hg_pct25_exact_schedule :
    decliningSchedule 350000 10 =
      [70000, 56000, 44800, 35840, 28672,
       114688 / 5, 114688 / 5, 114688 / 5, 114688 / 5, 114688 / 5] ∧
    sumRatList (decliningSchedule 350000 10) = 350000 ∧
    (evalArt28MethodsAndSuperAccelerated
      (.para5_to_8_standardMethod .techEquipmentSub21Art28s5b .decliningBalance 350000 10 none)) =
      ⟨.scheduleCalculated, some 70000, some (114688 / 5), none, some 2, some 6, []⟩ := by
  decide +kernel

/-! ## 4. Intangibles, Subsequent Intangible Costs & Formation Expenses (`Art. 28(9)`, `(10)`, `(11)`) -/

inductive Art28IntangibleKind where
  | generalRecognizedIntangibleOrDevelopment
  | softwareAcquiredOrProduced3Years
  | inventionPatent
  | acquiredCustomerContracts
  | goodwillOrIndefiniteLifeExcluded
deriving DecidableEq, Repr

inductive Art28IntangibleScenario where
  | para9_intangibleAmortization
      (kind : Art28IntangibleKind)
      (recognizedInAccounting : Option Bool)
      (method : DepreciationMethod)
      (fiscalBasisLei : Rat)
      (contractOrUsefulLifeMonths : Nat)
      (electedPatentAccelY1Pct : Option Rat)
  | para10_subsequentIntangibleCost
      (recognizedInCarryingValue : Option Bool)
      (subsequentCostLei : Rat)
      (originalLifeExpired : Bool)
      (remainingContractOrLifeMonths : Option Nat)
      (technicalAppraisalLifeMonths : Option Nat)
  | para11_formationExpenses
      (recordedAsIntangibleInAccounting : Option Bool)
      (formationCostLei : Rat)
      (electedRecoveryMonths : Nat)
deriving DecidableEq, Repr

inductive Art28IntangibleStatus where
  | amortizationCalculated
  | excludedFromTaxAmortization
  | methodNotPermittedForIntangible
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art28IntangibleResult where
  status : Art28IntangibleStatus
  recoveryMonths : Option Nat
  monthlyAmortizationLei : Option Rat
  year1AmortizationLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 28(9)`, `(10)`, and `(11)`:
    - `(9)`: general intangibles & capitalized development & customer contracts -> linear;
      software -> linear or degressive (`1.5x`) over fixed `36` months;
      patents -> linear, degressive, or accelerated (`≤ 50%` Year 1);
      goodwill & indefinite-life intangibles excluded.
    - `(10)`: subsequent capitalized intangible expenditure recovered linearly over remaining
      contract/useful life, or over technical commission / independent expert useful life if expired.
    - `(11)`: formation expenses recorded as intangible recovered linearly over `1..60` months (max 5y). -/
def evalArt28IntangiblesAndFormation (c : Art28IntangibleScenario) : Art28IntangibleResult :=
  match c with
  | .para9_intangibleAmortization kind recOpt method basis lifeM patPctOpt =>
      if basis ≤ 0 then
        ⟨.invalidInput, none, none, none, []⟩
      else if kind == .goodwillOrIndefiniteLifeExcluded then
        ⟨.excludedFromTaxAmortization, none, some 0, some 0, []⟩
      else match recOpt with
        | none =>
            ⟨.needsEvidence, none, none, none,
              [.inputFact "c_para9_intangible_amortization_recognized_in_accounting" []]⟩
        | some false => ⟨.excludedFromTaxAmortization, none, some 0, some 0, []⟩
        | some true =>
            if method == .superAccelerated2026 then
              ⟨.methodNotPermittedForIntangible, none, none, none, []⟩
            else match kind with
              | .softwareAcquiredOrProduced3Years =>
                  match method with
                  | .linear =>
                      ⟨.amortizationCalculated, some 36, some (basis / 36), some (basis / 3), []⟩
                  | .decliningBalance =>
                      -- 3-year software: coeff 1.5 -> 50% Year 1 (1.5 / 3 = 1/2), remaining 50% over years 2-3.
                      ⟨.amortizationCalculated, some 36, none, some (basis / 2), []⟩
                  | _ => ⟨.methodNotPermittedForIntangible, none, none, none, []⟩
              | .inventionPatent =>
                  if lifeM == 0 then ⟨.invalidInput, none, none, none, []⟩
                  else match method with
                    | .linear =>
                        let mon := basis / (lifeM : Rat)
                        let y1 := if lifeM < 12 then basis else mon * 12
                        ⟨.amortizationCalculated, some lifeM, some mon, some y1, []⟩
                    | .decliningBalance =>
                        if lifeM < 24 || lifeM % 12 != 0 then ⟨.invalidInput, none, none, none, []⟩
                        else
                          let lifeY := lifeM / 12
                          match decliningBalanceCoeff lifeY with
                          | none => ⟨.invalidInput, none, none, none, []⟩
                          | some k =>
                              ⟨.amortizationCalculated, some lifeM, none, some (basis * (k / (lifeY : Rat))), []⟩
                    | .accelerated =>
                        if lifeM < 24 then ⟨.invalidInput, none, none, none, []⟩
                        else match patPctOpt with
                          | none =>
                              ⟨.needsEvidence, some lifeM, none, none,
                                [.inputFact "c_para9_intangible_amortization_elected_patent_accel_y1_pct" []]⟩
                          | some pct =>
                              if pct ≤ 0 || 50 < pct then ⟨.invalidInput, none, none, none, []⟩
                              else ⟨.amortizationCalculated, some lifeM, none, some (basis * (pct / 100)), []⟩
                    | .superAccelerated2026 => ⟨.methodNotPermittedForIntangible, none, none, none, []⟩
              | .generalRecognizedIntangibleOrDevelopment | .acquiredCustomerContracts =>
                  if lifeM == 0 then ⟨.invalidInput, none, none, none, []⟩
                  else if method != .linear then ⟨.methodNotPermittedForIntangible, none, none, none, []⟩
                  else
                    let mon := basis / (lifeM : Rat)
                    let y1 := if lifeM < 12 then basis else mon * 12
                    ⟨.amortizationCalculated, some lifeM, some mon, some y1, []⟩
              | .goodwillOrIndefiniteLifeExcluded =>
                  ⟨.excludedFromTaxAmortization, none, some 0, some 0, []⟩
  | .para10_subsequentIntangibleCost recOpt cost expired remOpt techOpt =>
      if cost ≤ 0 then ⟨.invalidInput, none, none, none, []⟩
      else match recOpt with
        | none =>
            ⟨.needsEvidence, none, none, none,
              [.inputFact "c_para10_subsequent_intangible_cost_recognized_in_carrying_value" []]⟩
        | some false => ⟨.excludedFromTaxAmortization, none, some 0, some 0, []⟩
        | some true =>
            if !expired then
              match remOpt with
              | none =>
                  ⟨.needsEvidence, none, none, none,
                    [.inputFact "c_para10_subsequent_intangible_cost_remaining_contract_or_life_months" []]⟩
              | some remM =>
                  if remM == 0 then ⟨.invalidInput, none, none, none, []⟩
                  else
                    let mon := cost / (remM : Rat)
                    ⟨.amortizationCalculated, some remM, some mon, some (if remM < 12 then cost else mon * 12), []⟩
            else
              match techOpt with
              | none =>
                  ⟨.needsEvidence, none, none, none,
                    [.inputFact "c_para10_subsequent_intangible_cost_technical_appraisal_life_months" []]⟩
              | some techM =>
                  if techM == 0 then ⟨.invalidInput, none, none, none, []⟩
                  else
                    let mon := cost / (techM : Rat)
                    ⟨.amortizationCalculated, some techM, some mon, some (if techM < 12 then cost else mon * 12), []⟩
  | .para11_formationExpenses recOpt cost months =>
      if cost ≤ 0 || months == 0 || 60 < months then
        ⟨.invalidInput, none, none, none, []⟩
      else match recOpt with
        | none =>
            ⟨.needsEvidence, none, none, none,
              [.inputFact "c_para11_formation_expenses_recorded_as_intangible_in_accounting" []]⟩
        | some false => ⟨.excludedFromTaxAmortization, none, some 0, some 0, []⟩
        | some true =>
            let mon := cost / (months : Rat)
            ⟨.amortizationCalculated, some months, some mon, some (if months < 12 then cost else mon * 12), []⟩

/-! ## 5. Special Depreciation Rules, Start Month, Conservation, Housing/Office & Containers (`Art. 28(12)(a)-(n)`, `(22)`) -/

inductive Art28LeaseInvestmentPeriodRule where
  | initialContractPeriodHgPct26a (remainingInitialContractMonths : Nat)
  | extendedContractPeriodHgPct26b (remainingExtendedContractMonths : Nat)
  | catalogUsefulLifeOptionHgPct26c (catalogUsefulLifeMonths : Nat)
deriving DecidableEq, Repr

inductive Art28ExtractiveFacilityKind where
  | mineQuarryOilOrOverburden5YrMaxRecalc
  | saltMineSolution10YrMaxRecalc
deriving DecidableEq, Repr

inductive Art28ResidentialOfficeUse where
  | exclusiveBusinessUse
  | mixedBusinessAndResidentialUse
  | personalUseByShareholdersOrAssociates
deriving DecidableEq, Repr

inductive Art28SpecialRuleScenario where
  | litA_and_L_startMonth
      (eventYear : Int)
      (eventMonth : Nat)
      (isArt32Or33ReorganizationContinuation : Bool)
  | litB_and_C_publicOrLeasedInvestment
      (investmentBasisLei : Rat)
      (periodRule : Art28LeaseInvestmentPeriodRule)
  | litD_subsequentTangibleUpgrade
      (remainingAssetFiscalValueLei : Rat)
      (upgradeInvestmentLei : Rat)
      (originalLifeExpired : Bool)
      (remainingUsefulLifeMonths : Option Nat)
      (technicalAppraisalLifeMonths : Option Nat)
      (applicableDepreciationMethod : Option DepreciationMethod)
  | litE_landImprovements10YrLinear
      (landImprovementCostLei : Rat)
  | litF_extractiveUnitOfProduction
      (facilityKind : Art28ExtractiveFacilityKind)
      (fiscalBasisLei : Rat)
      (extractedUnitsInPeriod : Rat)
      (totalExploitableReservesUnits : Rat)
      (yearsSinceLastRecalculation : Nat)
  | litG_ifrsExtractiveScrappedOrRestated
      (appliesIfrsExtractivePolicy : Option Bool)
      (remainingFiscalValueLei : Rat)
      (remainingUsefulLifeMonths : Nat)
      (priorDepreciationMethod : Option DepreciationMethod)
  | litH_transportKmOrHours
      (isM1PassengerCarMax9Seats : Bool)
      (fiscalBasisLei : Rat)
      (periodUsageKmOrHours : Rat)
      (technicalBookTotalKmOrHours : Rat)
  | litI_serviceHousingLaw114Cap
      (monthlyDepreciationLei : Rat)
      (actualBuiltAreaSqm : Rat)
      (law114MaxBuiltAreaSqm : Rat)
  | litI1_residentialRegisteredOffice
      (monthlyDepreciationLei : Rat)
      (officeUse : Art28ResidentialOfficeUse)
  | litK_conservationRecalculation
      (remainingFiscalValueAtConservationLei : Rat)
      (remainingUsefulLifeMonths : Nat)
      (exitConservationYear : Int)
      (exitConservationMonth : Nat)
      (priorDepreciationMethod : Option DepreciationMethod)
  | litM_and_N_lotOrComponentLinear
      (basisLei : Rat)
      (usefulLifeMonths : Nat)
  | para22_circulatingContainersLinear
      (taxpayerRetainsOwnership : Option Bool)
      (containerBasisLei : Rat)
      (taxpayerEstablishedLifeMonths : Nat)
deriving DecidableEq, Repr

inductive Art28SpecialRuleStatus where
  | calculated
  | requiresPriorNonLinearMethodSchedule
  | recalculationIntervalExceededMustRecalculate
  | methodProhibitedForM1PassengerCarArt28s14
  | excludedOutsideRuleScope
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art28SpecialRuleResult where
  status : Art28SpecialRuleStatus
  deductibleDepreciationLei : Option Rat
  nonDeductibleDepreciationLei : Option Rat
  adjustedFiscalBasisLei : Option Rat
  startOrRestartYear : Option Int
  startOrRestartMonth : Option Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 28(12)(a)-(i^1),(k)-(n)`, `Art. 28(22)` & `HG pct. 26`:
    covers start/reorg month, leased/public-domain investments, subsequent tangible upgrades,
    10-year linear land improvements, extractive unit-of-production + 5y/10y recalculation cap,
    IFRS extractive scrapping continuation, transport km/hours (with M1 prohibition), Law 114/1996
    service housing area cap, residential registered-office 100%/50%/0% rule, conservation restart,
    lot/component depreciation, and circulating containers. -/
def evalArt28SpecialRulesAndConservation (c : Art28SpecialRuleScenario) : Art28SpecialRuleResult :=
  match c with
  | .litA_and_L_startMonth y m isReorg =>
      if y < 1990 || 2100 < y || m < 1 || 12 < m then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else
        let (sy, sm) := depreciationStartYearMonth y m isReorg
        ⟨.calculated, none, none, none, some sy, some sm, []⟩
  | .litB_and_C_publicOrLeasedInvestment basis rule =>
      let months : Nat := match rule with
        | .initialContractPeriodHgPct26a m => m
        | .extendedContractPeriodHgPct26b m => m
        | .catalogUsefulLifeOptionHgPct26c m => m
      if basis ≤ 0 || months == 0 then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else
        ⟨.calculated, some (basis / (months : Rat)), some 0, some basis, none, none, []⟩
  | .litD_subsequentTangibleUpgrade remVal upg expired remOpt techOpt methodOpt =>
      if remVal < 0 || upg ≤ 0 || (expired && 0 < remVal) then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else
        let newBasis := remVal + upg
        let lifeOpt := if expired then techOpt else remOpt
        match lifeOpt with
        | none =>
            let key :=
              if expired then "c_lit_d_subsequent_tangible_upgrade_technical_appraisal_life_months"
              else "c_lit_d_subsequent_tangible_upgrade_remaining_useful_life_months"
            ⟨.needsEvidence, none, none, some newBasis, none, none, [.inputFact key []]⟩
        | some m =>
            if m == 0 then ⟨.invalidInput, none, none, none, none, none, []⟩
            else match methodOpt with
              | none =>
                  ⟨.needsEvidence, none, none, some newBasis, none, none,
                    [.inputFact "c_lit_d_subsequent_tangible_upgrade_applicable_depreciation_method" []]⟩
              | some .linear =>
                  ⟨.calculated, some (newBasis / (m : Rat)), some 0, some newBasis, none, none, []⟩
              | some _ =>
                  -- Art. 28(12)(d): unexpired upgrades continue the prior method, and expired upgrades
                  -- use the method appropriate to the improved asset (never defaulting to straight-line).
                  ⟨.requiresPriorNonLinearMethodSchedule, none, none, some newBasis, none, none, []⟩
  | .litE_landImprovements10YrLinear cost =>
      if cost ≤ 0 then ⟨.invalidInput, none, none, none, none, none, []⟩
      else ⟨.calculated, some (cost / 120), some 0, some cost, none, none, []⟩
  | .litF_extractiveUnitOfProduction fac basis extracted reserves yrsSince =>
      if basis ≤ 0 || extracted < 0 || reserves ≤ 0 || reserves < extracted then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else
        let maxYrs : Nat := match fac with
          | .mineQuarryOilOrOverburden5YrMaxRecalc => 5
          | .saltMineSolution10YrMaxRecalc => 10
        if maxYrs < yrsSince then
          -- Withhold deductible amount until reserves are recalculated within the statutory 5/10-year limit.
          ⟨.recalculationIntervalExceededMustRecalculate, none, none, some basis, none, none, []⟩
        else
          let dep := basis * (extracted / reserves)
          ⟨.calculated, some dep, some 0, some basis, none, none, []⟩
  | .litG_ifrsExtractiveScrappedOrRestated ifrsOpt remVal remM priorMethodOpt =>
      if remVal < 0 || remM == 0 then ⟨.invalidInput, none, none, none, none, none, []⟩
      else match ifrsOpt with
        | none =>
            ⟨.needsEvidence, none, none, some remVal, none, none,
              [.inputFact "c_lit_g_ifrs_extractive_scrapped_or_restated_applies_ifrs_extractive_policy" []]⟩
        | some false => ⟨.excludedOutsideRuleScope, none, none, some remVal, none, none, []⟩
        | some true =>
            match priorMethodOpt with
            | none =>
                ⟨.needsEvidence, none, none, some remVal, none, none,
                  [.inputFact "c_lit_g_ifrs_extractive_scrapped_or_restated_prior_depreciation_method" []]⟩
            | some .linear =>
                ⟨.calculated, some (remVal / (remM : Rat)), some 0, some remVal, none, none, []⟩
            | some _ =>
                -- Art. 28(12)(g): continues the prior depreciation method over the remaining useful life.
                ⟨.requiresPriorNonLinearMethodSchedule, none, none, some remVal, none, none, []⟩
  | .litH_transportKmOrHours isM1 basis used total =>
      if basis ≤ 0 || used < 0 || total ≤ 0 || total < used then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else if isM1 then
        -- Art. 28(14): lit. h) km/hours method does NOT apply to M1 passenger cars (<= 9 seats)!
        ⟨.methodProhibitedForM1PassengerCarArt28s14, none, none, some basis, none, none, []⟩
      else
        ⟨.calculated, some (basis * (used / total)), some 0, some basis, none, none, []⟩
  | .litI_serviceHousingLaw114Cap rawDep actualSqm maxSqm =>
      if rawDep < 0 || actualSqm ≤ 0 || maxSqm ≤ 0 then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else
        let ded := rawDep * (RatUtil.minRat actualSqm maxSqm / actualSqm)
        ⟨.calculated, some ded, some (rawDep - ded), none, none, none, []⟩
  | .litI1_residentialRegisteredOffice rawDep useKind =>
      if rawDep < 0 then ⟨.invalidInput, none, none, none, none, none, []⟩
      else match useKind with
        | .exclusiveBusinessUse => ⟨.calculated, some rawDep, some 0, none, none, none, []⟩
        | .mixedBusinessAndResidentialUse =>
            let half := rawDep / 2
            ⟨.calculated, some half, some (rawDep - half), none, none, none, []⟩
        | .personalUseByShareholdersOrAssociates =>
            ⟨.calculated, some 0, some rawDep, none, none, none, []⟩
  | .litK_conservationRecalculation remVal remM exitY exitM priorMethodOpt =>
      if remVal < 0 || remM == 0 || exitY < 1990 || 2100 < exitY || exitM < 1 || 12 < exitM then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else
        let (sy, sm) := nextMonthYm exitY exitM
        match priorMethodOpt with
        | none =>
            ⟨.needsEvidence, none, none, some remVal, some sy, some sm,
              [.inputFact "c_lit_k_conservation_recalculation_prior_depreciation_method" []]⟩
        | some .linear =>
            ⟨.calculated, some (remVal / (remM : Rat)), some 0, some remVal, some sy, some sm, []⟩
        | some _ =>
            ⟨.requiresPriorNonLinearMethodSchedule, none, none, some remVal, some sy, some sm, []⟩
  | .litM_and_N_lotOrComponentLinear basis lifeM =>
      if basis ≤ 0 || lifeM == 0 then ⟨.invalidInput, none, none, none, none, none, []⟩
      else ⟨.calculated, some (basis / (lifeM : Rat)), some 0, some basis, none, none, []⟩
  | .para22_circulatingContainersLinear ownsOpt basis lifeM =>
      if basis ≤ 0 || lifeM == 0 then ⟨.invalidInput, none, none, none, none, none, []⟩
      else match ownsOpt with
        | none =>
            ⟨.needsEvidence, none, none, some basis, none, none,
              [.inputFact "c_para22_circulating_containers_linear_taxpayer_retains_ownership" []]⟩
        | some false => ⟨.excludedOutsideRuleScope, none, none, some basis, none, none, []⟩
        | some true => ⟨.calculated, some (basis / (lifeM : Rat)), some 0, some basis, none, none, []⟩

/-! ## 6. M1 Cars, Disposals/Scrapping, Component Replacement & IFRS Held-for-Sale Return (`Art. 28(12)(j)`, `(14)`, `(17)`, `(18)`, `(26)`) -/

inductive Art28DisposalEventKind where
  | ordinarySaleOrDecommissioning
  | m1CarDisposalArt28s14And17
      (seats : Nat)
      (activity : VehicleActivity)
      (isExtraManagementCar : Bool)
      (exclusiveBusinessUse : Option Bool)
      (remainingUsefulLifeMonths : Nat)
  | scrappingWithDismantlingHgPct29 (dismantledAndComponentsValorized : Option Bool)
  | abortedWipOrEarlyLeaseTerminationHgPct30 (valorizedBySaleOrScrapping : Option Bool)
deriving DecidableEq, Repr

inductive Art28DisposalAndIfrsScenario where
  | para14_m1MonthlyCapAndKmProhibition
      (rawMonthlyDepLei : Rat)
      (isM1 : Bool)
      (seats : Nat)
      (usesKmOrHoursMethodArt28s12h : Bool)
      (activity : VehicleActivity)
      (isExtraManagementCar : Bool)
      (exclusiveBusinessUse : Option Bool)
  | para17_disposalScrappingOrWipWriteOff
      (event : Art28DisposalEventKind)
      (entryFiscalValueLei : Rat)
      (cumulativeFiscalDepreciationLei : Rat)
      (saleProceedsLei : Rat)
  | para18_componentReplacementWithinLife
      (assetRemainingFiscalValueLei : Rat)
      (replacedComponentRemainingFiscalValueLei : Rat)
      (newComponentFiscalValueLei : Rat)
      (remainingUsefulLifeMonths : Nat)
  | para26_ifrsHeldForSaleReturnToOwnUse
      (appliesIfrs : Option Bool)
      (preHfsRemainingFiscalValueLei : Rat)
      (initialUsefulLifeMonths : Nat)
      (usedMonthsBeforeHfs : Nat)
      (monthsClassifiedAsHfs : Nat)
      (reclassificationYear : Int)
      (reclassificationMonth : Nat)
deriving DecidableEq, Repr

inductive Art28DisposalAndIfrsStatus where
  | calculated
  | methodProhibitedForM1PassengerCarArt28s14
  | nonDeductibleUnderHgPct29
  | nonDeductibleUnderHgPct30
  | usefulLifeExhaustedDuringHfs
  | excludedNotIfrs
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art28DisposalAndIfrsResult where
  status : Art28DisposalAndIfrsStatus
  deductibleAmountLei : Option Rat
  nonDeductibleAmountLei : Option Rat
  fiscalGainOrLossLei : Option Rat
  recalculatedBasisLei : Option Rat
  remainingUsefulLifeMonths : Option Nat
  restartYear : Option Int
  restartMonth : Option Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 28(12)(j)`, `(14)`, `(17)`, `(18)`, `(26)` & `HG pct. 27, 29, 30`:
    - Aligns M1 monthly cap (`1,500 lei/month`) and M1 disposal cap (`1,500 * remainingMonths`)
      with `ProfitDeep.evalM1CarDepreciation` and `m1CarDisposalDeductible`, while
      also blocking `Art. 28(12)(h)` km/hours on M1 (`≤ 9` seats).
    - Computes general disposal fiscal gain/loss (`proceeds - remainingFiscalValue`, ignoring
      accounting depreciation), scrapping (`HG pct. 29`), and aborted WIP/early lease termination (`HG pct. 30`).
    - Computes `Art. 28(18)` replaced-component deduction and adjusted basis over remaining life.
    - Computes `Art. 28(26)` IFRS held-for-sale basis restoration, reduced remaining life, and
      next-month restart (with explicit handling if useful life expired during HFS). -/
def evalArt28M1CarDisposalComponentsAndIfrs (c : Art28DisposalAndIfrsScenario) :
    Art28DisposalAndIfrsResult :=
  match c with
  | .para14_m1MonthlyCapAndKmProhibition rawDep isM1 seats usesKm act extraMgr exclOpt =>
      if rawDep < 0 || seats == 0 then
        ⟨.invalidInput, none, none, none, none, none, none, none, []⟩
      else if isM1 && seats ≤ 9 && usesKm then
        ⟨.methodProhibitedForM1PassengerCarArt28s14, none, none, none, none, none, none, none, []⟩
      else
        match evalM1CarDepreciation rawDep isM1 seats act extraMgr exclOpt with
        | .value r =>
            ⟨.calculated, some r.deductible, some r.nonDeductible, none, none, none, none, none, []⟩
        | _ =>
            ⟨.needsEvidence, none, none, none, none, none, none, none,
              [.inputFact "c_para14_m1_monthly_cap_and_km_prohibition_exclusive_business_use" []]⟩
  | .para17_disposalScrappingOrWipWriteOff ev entryV cumFiscalDep proceeds =>
      if entryV < 0 || cumFiscalDep < 0 || entryV < cumFiscalDep || proceeds < 0 then
        ⟨.invalidInput, none, none, none, none, none, none, none, []⟩
      else
        let remFiscal := entryV - cumFiscalDep
        match ev with
        | .ordinarySaleOrDecommissioning =>
            ⟨.calculated, some remFiscal, some 0, some (proceeds - remFiscal), some 0, none, none, none, []⟩
        | .m1CarDisposalArt28s14And17 seats act extraMgr exclOpt remM =>
            if seats == 0 then
              ⟨.invalidInput, none, none, none, none, none, none, none, []⟩
            else match m1CarDisposalDeductible remFiscal remM true seats act extraMgr exclOpt with
            | .value ded =>
                let nonDed := remFiscal - ded
                -- Fiscal gain/loss incorporates only the deductible portion of remaining fiscal value!
                ⟨.calculated, some ded, some nonDed, some (proceeds - ded), some 0, some remM, none, none, []⟩
            | _ =>
                ⟨.needsEvidence, none, none, none, none, some remM, none, none,
                  [.inputFact "c_para17_disposal_scrapping_or_wip_write_off_event_m1_car_disposal_art28s14_and17_exclusive_business_use" []]⟩
        | .scrappingWithDismantlingHgPct29 dismantledOpt =>
            match dismantledOpt with
            | none =>
                ⟨.needsEvidence, none, none, none, some remFiscal, none, none, none,
                  [.inputFact "c_para17_disposal_scrapping_or_wip_write_off_event_scrapping_with_dismantling_hg_pct29_dismantled_and_components_valorized" []]⟩
            | some true =>
                ⟨.calculated, some remFiscal, some 0, some (proceeds - remFiscal), some 0, none, none, none, []⟩
            | some false =>
                ⟨.nonDeductibleUnderHgPct29, some 0, some remFiscal, some proceeds, some 0, none, none, none, []⟩
        | .abortedWipOrEarlyLeaseTerminationHgPct30 valOpt =>
            match valOpt with
            | none =>
                ⟨.needsEvidence, none, none, none, some remFiscal, none, none, none,
                  [.inputFact "c_para17_disposal_scrapping_or_wip_write_off_event_aborted_wip_or_early_lease_termination_hg_pct30_valorized_by_sale_or_scrapping" []]⟩
            | some true =>
                ⟨.calculated, some remFiscal, some 0, some (proceeds - remFiscal), some 0, none, none, none, []⟩
            | some false =>
                ⟨.nonDeductibleUnderHgPct30, some 0, some remFiscal, some proceeds, some 0, none, none, none, []⟩
  | .para18_componentReplacementWithinLife assetRem replRem newComp remM =>
      if assetRem < 0 || replRem < 0 || newComp < 0 || assetRem < replRem || remM == 0 then
        ⟨.invalidInput, none, none, none, none, none, none, none, []⟩
      else
        let newBasis := assetRem - replRem + newComp
        ⟨.calculated, some replRem, some 0, none, some newBasis, some remM, none, none, []⟩
  | .para26_ifrsHeldForSaleReturnToOwnUse ifrsOpt preHfsVal initM usedM hfsM recY recM =>
      if preHfsVal < 0 || initM == 0 || initM < usedM ||
         recY < 1990 || 2100 < recY || recM < 1 || 12 < recM then
        ⟨.invalidInput, none, none, none, none, none, none, none, []⟩
      else match ifrsOpt with
        | none =>
            ⟨.needsEvidence, none, none, none, some preHfsVal, none, none, none,
              [.inputFact "c_para26_ifrs_held_for_sale_return_to_own_use_applies_ifrs" []]⟩
        | some false => ⟨.excludedNotIfrs, none, none, none, none, none, none, none, []⟩
        | some true =>
            let (sy, sm) := nextMonthYm recY recM
            if initM ≤ usedM + hfsM then
              ⟨.usefulLifeExhaustedDuringHfs, some 0, some 0, none, some preHfsVal, some 0, some sy, some sm, []⟩
            else
              let remM := initM - usedM - hfsM
              ⟨.calculated, some (preHfsVal / (remM : Rat)), some 0, none, some preHfsVal, some remM, some sy, some sm, []⟩

/-! ## 7. Natural Resources & Deep-Water Offshore Petroleum (`Art. 28(15)`, `(16)`, `(24)`) -/

inductive Art28PrepCostAccountingMode where
  | expensedDirectlyInPnl
  | capitalizedResourcesExploited
  | capitalizedNoResourcesOrAbandonedWell
deriving DecidableEq, Repr

inductive Art28NaturalResourceScenario where
  | para15_preparatoryExplorationCosts
      (mode : Art28PrepCostAccountingMode)
      (costLei : Rat)
      (incurredYear : Int)
      (incurredMonth : Nat)
      (recoveredResourceValueLei : Option Rat)
      (totalEstimatedResourceValueLei : Option Rat)
  | para16_exploitationRightsAcquisition
      (acquisitionCostLei : Rat)
      (recoveredResourceValueLei : Rat)
      (totalEstimatedResourceValueLei : Rat)
  | para24_deepWaterOffshorePetroleum
      (isHolderOrSubcontractor : Option Bool)
      (isCommissionedReserveLimitedAssetWithinAgreementPeriod : Option Bool)
      (waterDepthMeters : Rat)
      (recordedEurCost : Rat)
      (priorRecordedLei : Rat)
      (bnrYearEndEurRateLei : Rat)
      (extractedUnitsInPeriod : Option Rat)
      (totalExploitableReservesUnits : Option Rat)
deriving DecidableEq, Repr

inductive Art28NaturalResourceStatus where
  | calculated
  | offshoreRevaluationOnlyNoUopDepreciation
  | outsideDeepWaterOffshoreScope
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art28NaturalResourceResult where
  status : Art28NaturalResourceStatus
  periodRecoveryLei : Option Rat
  revaluedBasisLei : Option Rat
  revaluationDeltaLei : Option Rat
  startYear : Option Int
  startMonth : Option Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 28(15)`, `(16)`, and `(24)`:
    - `(15)`: expensed directly in P&L -> 60 equal monthly installments starting in the SAME month incurred;
      capitalized exploited -> proportional to `recovered / totalEstimated`;
      capitalized dry hole / abandoned exploration well -> 60 equal monthly installments (5 years).
    - `(16)`: acquired exploitation rights -> proportional to `recovered / totalEstimated`.
    - `(24)`: deep-water (> 100m) offshore petroleum holders/subcontractors -> unit-of-production
      at 100% utilization + annual EUR-to-RON year-end revaluation at BNR last-day rate! -/
def evalArt28NaturalResourcesAndDeepWater (c : Art28NaturalResourceScenario) :
    Art28NaturalResourceResult :=
  match c with
  | .para15_preparatoryExplorationCosts mode cost y m recOpt totOpt =>
      if cost ≤ 0 || y < 1990 || 2100 < y || m < 1 || 12 < m then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else match mode with
        | .expensedDirectlyInPnl =>
            -- Art. 28(15): equal installments over 5 years (60 months) starting IN THE MONTH incurred!
            ⟨.calculated, some (cost / 60), some cost, none, some y, some m, []⟩
        | .capitalizedNoResourcesOrAbandonedWell =>
            ⟨.calculated, some (cost / 60), some cost, none, none, none, []⟩
        | .capitalizedResourcesExploited =>
            match recOpt, totOpt with
            | some recV, some totV =>
                if recV < 0 || totV ≤ 0 || totV < recV then
                  ⟨.invalidInput, none, none, none, none, none, []⟩
                else
                  ⟨.calculated, some (cost * (recV / totV)), some cost, none, none, none, []⟩
            | _, _ =>
                let missing : List FactKey :=
                  (if recOpt.isNone then [.inputFact "c_para15_preparatory_exploration_costs_recovered_resource_value_lei" []] else []) ++
                  (if totOpt.isNone then [.inputFact "c_para15_preparatory_exploration_costs_total_estimated_resource_value_lei" []] else [])
                ⟨.needsEvidence, none, some cost, none, none, none, missing⟩
  | .para16_exploitationRightsAcquisition cost recV totV =>
      if cost ≤ 0 || recV < 0 || totV ≤ 0 || totV < recV then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else
        ⟨.calculated, some (cost * (recV / totV)), some cost, none, none, none, []⟩
  | .para24_deepWaterOffshorePetroleum holderOpt commResOpt depth eurCost priorLei bnrRate extractedOpt reservesOpt =>
      if depth < 0 || eurCost ≤ 0 || priorLei < 0 || bnrRate ≤ 0 then
        ⟨.invalidInput, none, none, none, none, none, []⟩
      else match holderOpt with
        | none =>
            ⟨.needsEvidence, none, none, none, none, none,
              [.inputFact "c_para24_deep_water_offshore_petroleum_is_holder_or_subcontractor" []]⟩
        | some false => ⟨.outsideDeepWaterOffshoreScope, none, none, none, none, none, []⟩
        | some true =>
            if depth ≤ 100 then
              -- Art. 28(24) requires marine perimeter including zones with water depth strictly > 100 m!
              ⟨.outsideDeepWaterOffshoreScope, none, none, none, none, none, []⟩
            else
              let revaluedLei := eurCost * bnrRate
              let deltaLei := revaluedLei - priorLei
              match commResOpt with
              | none =>
                  -- Revaluation applies to EUR-recorded offshore investments (including WIP), while UoP
                  -- depreciation requires commissioned reserve-limited asset and agreement-period evidence.
                  ⟨.needsEvidence, none, some revaluedLei, some deltaLei, none, none,
                    [.inputFact "c_para24_deep_water_offshore_petroleum_is_commissioned_reserve_limited_asset_within_agreement_period" []]⟩
              | some false =>
                  -- Art. 28(24) second sentence: WIP or non-reserve-limited assets get EUR-to-RON revaluation
                  -- without requiring production or reserve volumes!
                  ⟨.offshoreRevaluationOnlyNoUopDepreciation, none, some revaluedLei, some deltaLei, none, none, []⟩
              | some true =>
                  match extractedOpt, reservesOpt with
                  | some extracted, some reserves =>
                      if extracted < 0 || reserves ≤ 0 || reserves < extracted then
                        ⟨.invalidInput, none, none, none, none, none, []⟩
                      else
                        let uopDep := revaluedLei * (extracted / reserves)
                        ⟨.calculated, some uopDep, some revaluedLei, some deltaLei, none, none, []⟩
                  | _, _ =>
                      let missing : List FactKey :=
                        (if extractedOpt.isNone then [.inputFact "c_para24_deep_water_offshore_petroleum_extracted_units_in_period" []] else []) ++
                        (if reservesOpt.isNone then [.inputFact "c_para24_deep_water_offshore_petroleum_total_exploitable_reserves_units" []] else [])
                      ⟨.needsEvidence, none, some revaluedLei, some deltaLei, none, none, missing⟩

/-! ## 8. Financial, Operational & IFRS 16 Leasing Tax Treatment (`Art. 29(1)-(5)` & `Art. 45(5)`) -/

inductive Art29LeaseKind where
  | nonIfrsFinancialLeasing
  | nonIfrsOperatingLeasing
  | ifrsTransferOrPurchaseOptionArt29s4a
  | ifrsNonTransferLeaseTermAmortArt29s4b1
  | ifrsNonTransferUnderlyingLifeAmortArt29s4b2
  | ifrsShortTermOrLowValueNonRecognitionArt29s5
deriving DecidableEq, Repr

inductive Art29FiscalOwner where
  | lesseeFinancialOwner
  | lessorOperatingOwner
  | ifrsLesseeRouAssetNoArt7Classification
  | ifrsLesseeNoRouAssetRecognizedArt29s5
deriving DecidableEq, Repr

inductive Art29DepreciationBaseRule where
  | art28UnderlyingLifeAndConditions
  | leaseContractDuration
  | lesseeRentOverLeaseTermLessorArt28Depreciation
  | directLeaseExpenseArt29s5
deriving DecidableEq, Repr

inductive Art29FxRule where
  | generalArt40s2BorrowingCostRule
  | motorVehicleArt25s3LitLRule
deriving DecidableEq, Repr

structure Art29LeasingFacts where
  leaseType : Art29LeaseKind
  contractConcludedDay : Option Day
  confirmedLaw296ArtVIIEffectiveDay : Option Day
  isUnderlyingArt28s4ExcludedNonGoodwill : Option Bool
  isUnderlyingArt22s1ReinvestedAsset : Option Bool
  isMotorVehicleArt25s3LitL : Option Bool
  isMotorVehicleMixedUseArt25s3LitL : Option Bool
  isM1CarSubjectToArt28s14Cap : Option Bool
  monthlyDepreciationOrRentLei : Rat
  monthlyInterestLei : Rat
deriving DecidableEq, Repr

inductive Art29LeasingStatus where
  | nonIfrsFinancialLesseeOwner
  | nonIfrsOperatingLessorOwner
  | ifrsArt29s4And5Calculated
  | underlyingAssetExcludedUnderArt28s4NoDepreciation
  | ifrsRouMotorVehicleArt29s4eVsArt25s3LitLDeferred
  | ifrsExcludedPreLaw296UseNonIfrsRules
  | ifrsDisputedArt45s5Window2020Dec24To31
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure Art29LeasingResult where
  status : Art29LeasingStatus
  fiscalOwner : Option Art29FiscalOwner
  depreciationBaseRule : Option Art29DepreciationBaseRule
  deductibleMonthlyDepOrRentLei : Option Rat
  nonDeductibleMonthlyDepOrRentLei : Option Rat
  interestSubjectToArt40s2Lei : Option Rat
  fxRule : Option Art29FxRule
  art22ReinvestedProfitOnRouEligible : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 29(1)-(5)` aligned with protected `CitResidual.evalLeasing` and `Art. 45(5)`:
    - Non-IFRS financial (`(1)-(3)`): lessee is fiscal owner, requires underlying asset not excluded
      under `Art. 28(4)`, applies `Art. 28(14)` M1 `1,500 lei/month` cap, routes FX to `Art. 25(3)(l)`
      for any motor vehicle regardless of 50% mixed use, and does NOT grant `Art. 29(4)(d)` IFRS ROU relief.
    - Non-IFRS operational (`(1)-(3)`): lessor is fiscal owner and depreciates under `Art. 28`;
      lessee deducts rent over lease contract duration subject to `Art. 25(3)(l)` 50% mixed-use cap.
    - IFRS 16 (`(4)(a)-(h)`, `(5)`): enforces exact `Art. 45(5)` contract date cutoff (preserving the
      open `2020-12-24..2020-12-31` dispute unless `2020-12-24` or `2021-01-01` is confirmed); checks
      `Art. 28(4)` exclusion on `lit. a)` owning/transfer leases; preserves `lit. b)(2)` lease-term fallback
      for non-goodwill `Art. 28(4)` assets; routes motor-vehicle FX to `Art. 25(3)(l)` under `lit. h)`
      independently of mixed use; defers mixed-use ROU depreciation under `lit. b)` (`lit. e)` "dupa caz"
      vs `Art. 25(3)(l)` depreciation exclusion); and marks `Art. 29(5)` non-recognition with no ROU asset. -/
def evalArt29LeasingFullTaxTreatment (f : Art29LeasingFacts) : Art29LeasingResult :=
  let badEffDay : Bool := match f.confirmedLaw296ArtVIIEffectiveDay with
    | none => false
    | some d => !(d == ymd 2020 12 24 || d == ymd 2021 1 1)
  let badContractDay : Bool := match f.contractConcludedDay with
    | none => false
    | some d => !credibleDay28 d
  let badVehicleCombo : Bool :=
    f.isMotorVehicleArt25s3LitL == some false &&
    (f.isMotorVehicleMixedUseArt25s3LitL == some true || f.isM1CarSubjectToArt28s14Cap == some true)
  if f.monthlyDepreciationOrRentLei < 0 || f.monthlyInterestLei < 0 || badEffDay || badContractDay || badVehicleCombo then
    ⟨.invalidInput, none, none, none, none, none, none, none, []⟩
  else match f.leaseType with
  | .nonIfrsFinancialLeasing =>
      match f.isUnderlyingArt28s4ExcludedNonGoodwill with
      | none =>
          ⟨.needsEvidence, some .lesseeFinancialOwner, some .art28UnderlyingLifeAndConditions, none, none, none, none, none,
            [.inputFact "f_is_underlying_art28s4_excluded_non_goodwill" []]⟩
      | some true =>
          let fxOpt : Option Art29FxRule := match f.isMotorVehicleArt25s3LitL with
            | some true => some .motorVehicleArt25s3LitLRule
            | some false => some .generalArt40s2BorrowingCostRule
            | none => none
          ⟨.underlyingAssetExcludedUnderArt28s4NoDepreciation, some .lesseeFinancialOwner,
            some .art28UnderlyingLifeAndConditions, some 0, some f.monthlyDepreciationOrRentLei,
            some f.monthlyInterestLei, fxOpt, none, []⟩
      | some false =>
          match f.isMotorVehicleArt25s3LitL with
          | none =>
              ⟨.needsEvidence, some .lesseeFinancialOwner, some .art28UnderlyingLifeAndConditions, none, none, none, none, none,
                [.inputFact "f_is_motor_vehicle_art25s3_lit_l" []]⟩
          | some false =>
              ⟨.nonIfrsFinancialLesseeOwner, some .lesseeFinancialOwner, some .art28UnderlyingLifeAndConditions,
                some f.monthlyDepreciationOrRentLei, some 0, some f.monthlyInterestLei,
                some .generalArt40s2BorrowingCostRule, none, []⟩
          | some true =>
              match f.isM1CarSubjectToArt28s14Cap with
              | none =>
                  ⟨.needsEvidence, some .lesseeFinancialOwner, some .art28UnderlyingLifeAndConditions,
                    none, none, some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, none,
                    [.inputFact "f_is_m1_car_subject_to_art28s14_cap" []]⟩
              | some isM1Cap =>
                  let ded := if isM1Cap then RatUtil.minRat f.monthlyDepreciationOrRentLei m1CarMonthlyCapLei else f.monthlyDepreciationOrRentLei
                  let nonDed := f.monthlyDepreciationOrRentLei - ded
                  ⟨.nonIfrsFinancialLesseeOwner, some .lesseeFinancialOwner, some .art28UnderlyingLifeAndConditions,
                    some ded, some nonDed, some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, none, []⟩
  | .nonIfrsOperatingLeasing =>
      match f.isMotorVehicleArt25s3LitL with
      | none =>
          ⟨.needsEvidence, some .lessorOperatingOwner, some .lesseeRentOverLeaseTermLessorArt28Depreciation,
            none, none, none, none, none,
            [.inputFact "f_is_motor_vehicle_art25s3_lit_l" []]⟩
      | some false =>
          ⟨.nonIfrsOperatingLessorOwner, some .lessorOperatingOwner, some .lesseeRentOverLeaseTermLessorArt28Depreciation,
            some f.monthlyDepreciationOrRentLei, some 0, some 0, some .generalArt40s2BorrowingCostRule, none, []⟩
      | some true =>
          match f.isMotorVehicleMixedUseArt25s3LitL with
          | none =>
              ⟨.needsEvidence, some .lessorOperatingOwner, some .lesseeRentOverLeaseTermLessorArt28Depreciation,
                none, none, some 0, some .motorVehicleArt25s3LitLRule, none,
                [.inputFact "f_is_motor_vehicle_mixed_use_art25s3_lit_l" []]⟩
          | some mixedVeh =>
              let ded := if mixedVeh then f.monthlyDepreciationOrRentLei / 2 else f.monthlyDepreciationOrRentLei
              let nonDed := f.monthlyDepreciationOrRentLei - ded
              ⟨.nonIfrsOperatingLessorOwner, some .lessorOperatingOwner, some .lesseeRentOverLeaseTermLessorArt28Depreciation,
                some ded, some nonDed, some 0, some .motorVehicleArt25s3LitLRule, none, []⟩
  | .ifrsTransferOrPurchaseOptionArt29s4a | .ifrsNonTransferLeaseTermAmortArt29s4b1 |
    .ifrsNonTransferUnderlyingLifeAmortArt29s4b2 | .ifrsShortTermOrLowValueNonRecognitionArt29s5 =>
      match f.contractConcludedDay with
      | none =>
          ⟨.needsEvidence, none, none, none, none, none, none, none,
            [.inputFact "f_contract_concluded_date" []]⟩
      | some cd =>
          if cd < ymd 2020 12 24 then
            ⟨.ifrsExcludedPreLaw296UseNonIfrsRules, none, none, none, none, none, none, none, []⟩
          else
            let inWindow := decide (cd < ymd 2021 1 1)
            let effApplies : Option Bool :=
              if !inWindow then some true
              else match f.confirmedLaw296ArtVIIEffectiveDay with
                | none => none
                | some effD => some (decide (effD ≤ cd))
            match effApplies with
            | none => ⟨.ifrsDisputedArt45s5Window2020Dec24To31, none, none, none, none, none, none, none, []⟩
            | some false => ⟨.ifrsExcludedPreLaw296UseNonIfrsRules, none, none, none, none, none, none, none, []⟩
            | some true =>
                match f.leaseType with
                | .ifrsTransferOrPurchaseOptionArt29s4a =>
                    match f.isUnderlyingArt28s4ExcludedNonGoodwill with
                    | none =>
                        ⟨.needsEvidence, some .ifrsLesseeRouAssetNoArt7Classification,
                          some .art28UnderlyingLifeAndConditions, none, none, none, none, none,
                          [.inputFact "f_is_underlying_art28s4_excluded_non_goodwill" []]⟩
                    | some true =>
                        let fxOpt : Option Art29FxRule := match f.isMotorVehicleArt25s3LitL with
                          | some true => some .motorVehicleArt25s3LitLRule
                          | some false => some .generalArt40s2BorrowingCostRule
                          | none => none
                        ⟨.underlyingAssetExcludedUnderArt28s4NoDepreciation, some .ifrsLesseeRouAssetNoArt7Classification,
                          some .art28UnderlyingLifeAndConditions, some 0, some f.monthlyDepreciationOrRentLei,
                          some f.monthlyInterestLei, fxOpt, some false, []⟩
                    | some false =>
                        match f.isMotorVehicleArt25s3LitL with
                        | none =>
                            ⟨.needsEvidence, some .ifrsLesseeRouAssetNoArt7Classification,
                              some .art28UnderlyingLifeAndConditions, none, none, none, none, none,
                              [.inputFact "f_is_motor_vehicle_art25s3_lit_l" []]⟩
                        | some false =>
                            ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeRouAssetNoArt7Classification,
                              some .art28UnderlyingLifeAndConditions, some f.monthlyDepreciationOrRentLei, some 0,
                              some f.monthlyInterestLei, some .generalArt40s2BorrowingCostRule,
                              f.isUnderlyingArt22s1ReinvestedAsset, []⟩
                        | some true =>
                            match f.isM1CarSubjectToArt28s14Cap with
                            | none =>
                                ⟨.needsEvidence, some .ifrsLesseeRouAssetNoArt7Classification,
                                  some .art28UnderlyingLifeAndConditions, none, none,
                                  some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, none,
                                  [.inputFact "f_is_m1_car_subject_to_art28s14_cap" []]⟩
                            | some isM1Cap =>
                                let ded := if isM1Cap then RatUtil.minRat f.monthlyDepreciationOrRentLei m1CarMonthlyCapLei else f.monthlyDepreciationOrRentLei
                                let nonDed := f.monthlyDepreciationOrRentLei - ded
                                ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeRouAssetNoArt7Classification,
                                  some .art28UnderlyingLifeAndConditions, some ded, some nonDed,
                                  some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule,
                                  f.isUnderlyingArt22s1ReinvestedAsset, []⟩
                | .ifrsNonTransferLeaseTermAmortArt29s4b1 =>
                    match f.isMotorVehicleArt25s3LitL with
                    | none =>
                        ⟨.needsEvidence, some .ifrsLesseeRouAssetNoArt7Classification,
                          some .leaseContractDuration, none, none, none, none, none,
                          [.inputFact "f_is_motor_vehicle_art25s3_lit_l" []]⟩
                    | some false =>
                        ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeRouAssetNoArt7Classification,
                          some .leaseContractDuration, some f.monthlyDepreciationOrRentLei, some 0,
                          some f.monthlyInterestLei, some .generalArt40s2BorrowingCostRule, some false, []⟩
                    | some true =>
                        match f.isMotorVehicleMixedUseArt25s3LitL with
                        | none =>
                            ⟨.needsEvidence, some .ifrsLesseeRouAssetNoArt7Classification,
                              some .leaseContractDuration, none, none,
                              some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, some false,
                              [.inputFact "f_is_motor_vehicle_mixed_use_art25s3_lit_l" []]⟩
                        | some true =>
                            -- Defer ROU depreciation deduction under Art. 29(4)(e) ("as applicable") vs
                            -- Art. 25(3)(l) express depreciation exclusion rather than automatically halving.
                            ⟨.ifrsRouMotorVehicleArt29s4eVsArt25s3LitLDeferred, some .ifrsLesseeRouAssetNoArt7Classification,
                              some .leaseContractDuration, none, none,
                              some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, some false, []⟩
                        | some false =>
                            match f.isM1CarSubjectToArt28s14Cap with
                            | none =>
                                ⟨.needsEvidence, some .ifrsLesseeRouAssetNoArt7Classification,
                                  some .leaseContractDuration, none, none,
                                  some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, some false,
                                  [.inputFact "f_is_m1_car_subject_to_art28s14_cap" []]⟩
                            | some isM1Cap =>
                                let ded := if isM1Cap then RatUtil.minRat f.monthlyDepreciationOrRentLei m1CarMonthlyCapLei else f.monthlyDepreciationOrRentLei
                                let nonDed := f.monthlyDepreciationOrRentLei - ded
                                ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeRouAssetNoArt7Classification,
                                  some .leaseContractDuration, some ded, some nonDed,
                                  some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, some false, []⟩
                | .ifrsNonTransferUnderlyingLifeAmortArt29s4b2 =>
                    match f.isUnderlyingArt28s4ExcludedNonGoodwill with
                    | none =>
                        ⟨.needsEvidence, some .ifrsLesseeRouAssetNoArt7Classification, none, none, none, none, none, none,
                          [.inputFact "f_is_underlying_art28s4_excluded_non_goodwill" []]⟩
                    | some isExcl =>
                        let baseRule := if isExcl then Art29DepreciationBaseRule.leaseContractDuration
                                        else Art29DepreciationBaseRule.art28UnderlyingLifeAndConditions
                        match f.isMotorVehicleArt25s3LitL with
                        | none =>
                            ⟨.needsEvidence, some .ifrsLesseeRouAssetNoArt7Classification,
                              some baseRule, none, none, none, none, none,
                              [.inputFact "f_is_motor_vehicle_art25s3_lit_l" []]⟩
                        | some false =>
                            ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeRouAssetNoArt7Classification,
                              some baseRule, some f.monthlyDepreciationOrRentLei, some 0,
                              some f.monthlyInterestLei, some .generalArt40s2BorrowingCostRule, some false, []⟩
                        | some true =>
                            match f.isMotorVehicleMixedUseArt25s3LitL with
                            | none =>
                                ⟨.needsEvidence, some .ifrsLesseeRouAssetNoArt7Classification,
                                  some baseRule, none, none,
                                  some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, some false,
                                  [.inputFact "f_is_motor_vehicle_mixed_use_art25s3_lit_l" []]⟩
                            | some true =>
                                ⟨.ifrsRouMotorVehicleArt29s4eVsArt25s3LitLDeferred, some .ifrsLesseeRouAssetNoArt7Classification,
                                  some baseRule, none, none,
                                  some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, some false, []⟩
                            | some false =>
                                match f.isM1CarSubjectToArt28s14Cap with
                                | none =>
                                    ⟨.needsEvidence, some .ifrsLesseeRouAssetNoArt7Classification,
                                      some baseRule, none, none,
                                      some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, some false,
                                      [.inputFact "f_is_m1_car_subject_to_art28s14_cap" []]⟩
                                | some isM1Cap =>
                                    let ded := if isM1Cap then RatUtil.minRat f.monthlyDepreciationOrRentLei m1CarMonthlyCapLei else f.monthlyDepreciationOrRentLei
                                    let nonDed := f.monthlyDepreciationOrRentLei - ded
                                    ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeRouAssetNoArt7Classification,
                                      some baseRule, some ded, some nonDed,
                                      some f.monthlyInterestLei, some .motorVehicleArt25s3LitLRule, some false, []⟩
                | .ifrsShortTermOrLowValueNonRecognitionArt29s5 =>
                    match f.isMotorVehicleArt25s3LitL with
                    | none =>
                        ⟨.needsEvidence, some .ifrsLesseeNoRouAssetRecognizedArt29s5,
                          some .directLeaseExpenseArt29s5, none, none, none, none, some false,
                          [.inputFact "f_is_motor_vehicle_art25s3_lit_l" []]⟩
                    | some false =>
                        ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeNoRouAssetRecognizedArt29s5,
                          some .directLeaseExpenseArt29s5, some f.monthlyDepreciationOrRentLei, some 0,
                          some 0, some .generalArt40s2BorrowingCostRule, some false, []⟩
                    | some true =>
                        match f.isMotorVehicleMixedUseArt25s3LitL with
                        | none =>
                            ⟨.needsEvidence, some .ifrsLesseeNoRouAssetRecognizedArt29s5,
                              some .directLeaseExpenseArt29s5, none, none,
                              some 0, some .motorVehicleArt25s3LitLRule, some false,
                              [.inputFact "f_is_motor_vehicle_mixed_use_art25s3_lit_l" []]⟩
                        | some mixedVeh =>
                            let ded := if mixedVeh then f.monthlyDepreciationOrRentLei / 2 else f.monthlyDepreciationOrRentLei
                            let nonDed := f.monthlyDepreciationOrRentLei - ded
                            ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeNoRouAssetRecognizedArt29s5,
                              some .directLeaseExpenseArt29s5, some ded, some nonDed,
                              some 0, some .motorVehicleArt25s3LitLRule, some false, []⟩
                | _ => ⟨.invalidInput, none, none, none, none, none, none, none, []⟩

/-! ## 9. Universal Invariants & Kernel-Verified Worked Examples -/

/-- Universal `Art. 28(14)` invariant: M1 passenger cars (`1..9` seats) are always prohibited from
    using `Art. 28(12)(h)` km/hours depreciation. -/
theorem art28_14_prohibits_km_hours_for_m1 (rawDep : Rat) (hNonNeg : 0 ≤ rawDep)
    (seats : Nat) (hSeatsPos : 0 < seats) (hSeats : seats ≤ 9) (act : VehicleActivity) (extraMgr : Bool)
    (excl : Option Bool) :
    (evalArt28M1CarDisposalComponentsAndIfrs
      (.para14_m1MonthlyCapAndKmProhibition rawDep true seats true act extraMgr excl)).status =
      .methodProhibitedForM1PassengerCarArt28s14 := by
  unfold evalArt28M1CarDisposalComponentsAndIfrs
  have hNotLt : ¬ rawDep < 0 := Rat.not_lt.mpr hNonNeg
  have hSeatsNe : (seats == 0) = false := beq_false_of_ne (Nat.ne_of_gt hSeatsPos)
  simp [hNotLt, hSeatsNe, hSeats]

/-- Universal `Art. 29(4)` + `Art. 45(5)` invariant: any IFRS contract concluded in the disputed
    `2020-12-24..2020-12-31` window with no confirmed Law 296/2020 effective date surfaces the
    explicit dispute status rather than guessing a cutoff. -/
theorem art29_4_ifrs_disputes_2020_dec24_to_31_when_unconfirmed
    (lt : Art29LeaseKind)
    (hIfrs : lt = .ifrsTransferOrPurchaseOptionArt29s4a ∨
             lt = .ifrsNonTransferLeaseTermAmortArt29s4b1 ∨
             lt = .ifrsNonTransferUnderlyingLifeAmortArt29s4b2 ∨
             lt = .ifrsShortTermOrLowValueNonRecognitionArt29s5)
    (cd : Day) (hLo : ymd 2020 12 24 ≤ cd) (hHi : cd < ymd 2021 1 1)
    (exclOpt reinfOpt vehOpt mixedOpt m1Opt : Option Bool)
    (hVehConsistent : ¬(vehOpt = some false ∧ (mixedOpt = some true ∨ m1Opt = some true)))
    (dep intAmt : Rat) (hDep : 0 ≤ dep) (hInt : 0 ≤ intAmt) :
    (evalArt29LeasingFullTaxTreatment {
      leaseType := lt
      contractConcludedDay := some cd
      confirmedLaw296ArtVIIEffectiveDay := none
      isUnderlyingArt28s4ExcludedNonGoodwill := exclOpt
      isUnderlyingArt22s1ReinvestedAsset := reinfOpt
      isMotorVehicleArt25s3LitL := vehOpt
      isMotorVehicleMixedUseArt25s3LitL := mixedOpt
      isM1CarSubjectToArt28s14Cap := m1Opt
      monthlyDepreciationOrRentLei := dep
      monthlyInterestLei := intAmt
    }).status = .ifrsDisputedArt45s5Window2020Dec24To31 := by
  have hCred : credibleDay28 cd = true := by
    unfold credibleDay28
    have h1 : ymd 1990 1 1 ≤ ymd 2020 12 24 := by decide
    have h2 : ymd 2021 1 1 ≤ ymd 2100 12 31 := by decide
    exact decide_eq_true ⟨Int.le_trans h1 hLo, Int.le_trans (Int.le_of_lt hHi) h2⟩
  have hNotLtDep : ¬ dep < 0 := Rat.not_lt.mpr hDep
  have hNotLtInt : ¬ intAmt < 0 := Rat.not_lt.mpr hInt
  have hNotLtCd : ¬ cd < ymd 2020 12 24 := Int.not_lt.mpr hLo
  have hBadVeh :
      (vehOpt == some false && (mixedOpt == some true || m1Opt == some true)) = false := by
    cases vehOpt with
    | none => rfl
    | some v =>
        cases v with
        | true => rfl
        | false =>
            cases mixedOpt with
            | none =>
                cases m1Opt with
                | none => rfl
                | some m =>
                    cases m with
                    | false => rfl
                    | true => exact False.elim (hVehConsistent ⟨rfl, Or.inr rfl⟩)
            | some mx =>
                cases mx with
                | true => exact False.elim (hVehConsistent ⟨rfl, Or.inl rfl⟩)
                | false =>
                    cases m1Opt with
                    | none => rfl
                    | some m =>
                        cases m with
                        | false => rfl
                        | true => exact False.elim (hVehConsistent ⟨rfl, Or.inr rfl⟩)
  rcases hIfrs with rfl | rfl | rfl | rfl <;>
    simp [evalArt29LeasingFullTaxTreatment, hCred, hNotLtDep, hNotLtInt, hNotLtCd, hHi, hBadVeh]

/-- Universal `Art. 28(18)` invariant: component replacement conserves fiscal basis
    (`deductibleReplaced + recalculatedBasis = assetRemaining + newComponent`). -/
theorem art28_18_component_replacement_conserves_basis
    (assetRem replRem newComp : Rat) (remM : Nat)
    (h1 : 0 ≤ assetRem) (h2 : 0 ≤ replRem) (h3 : 0 ≤ newComp)
    (hLe : replRem ≤ assetRem) (hM : remM ≠ 0) :
    let res := evalArt28M1CarDisposalComponentsAndIfrs
      (.para18_componentReplacementWithinLife assetRem replRem newComp remM)
    res.status = .calculated ∧
    res.deductibleAmountLei = some replRem ∧
    res.recalculatedBasisLei = some (assetRem - replRem + newComp) := by
  unfold evalArt28M1CarDisposalComponentsAndIfrs
  have hn1 : ¬ assetRem < 0 := Rat.not_lt.mpr h1
  have hn2 : ¬ replRem < 0 := Rat.not_lt.mpr h2
  have hn3 : ¬ newComp < 0 := Rat.not_lt.mpr h3
  have hn4 : ¬ assetRem < replRem := Rat.not_lt.mpr hLe
  have hmB : (remM == 0) = false := beq_false_of_ne hM
  simp [hn1, hn2, hn3, hn4, hmB]

theorem art28_29_worked_examples :
    -- 1. Art. 28(2), (13) & OUG 8/2026 Art. 10(2): 2026 asset 6,000 + 1,000 VAT - 2,000 grant = 5,000 -> depreciable;
    --    CurrentMod (FY starting 2025): 3,000 basis / 36m -> 2,500 threshold -> depreciable;
    --    Early (2012): unsupported historical threshold period; BigShort (12m): no immediate deduction certified!
    (evalArt28AssetQualificationAndBasis
      (.para2_and_21_ordinaryTangible 2026 false (some true) 6000 1000 2000 36 none none)) =
      ⟨.depreciableFixedAsset, some true, some 5000, some 5000, some 0, []⟩ ∧
    (evalArt28AssetQualificationAndBasis
      (.para2_and_21_ordinaryTangible 2025 false (some true) 3000 0 0 36 none none)) =
      ⟨.depreciableFixedAsset, some true, some 3000, some 2500, some 0, []⟩ ∧
    (evalArt28AssetQualificationAndBasis
      (.para2_and_21_ordinaryTangible 2012 false (some true) 3000 0 0 36 none none)).status =
      .unsupportedHistoricalThresholdPeriod ∧
    (evalArt28AssetQualificationAndBasis
      (.para2_and_21_ordinaryTangible 2026 false (some true) 9000 0 0 12 none none)) =
      ⟨.nonDepreciableOutsideArt28s2, some false, some 9000, some 5000, none, []⟩ ∧
    -- 1b. Excl3True, SafetyFalse, OldMatch: carve-out/election outcomes stay separate; 1-year standard linear rejected.
    (evalArt28AssetQualificationAndBasis
      (.para4_exclusionCheck .litD_lakesPondsAndMarshes (some true))) =
      ⟨.notExcludedByArt28s4VerifyArt28s2Qualification, none, none, none, none, []⟩ ∧
    (evalArt28AssetQualificationAndBasis
      (.para20_safetyOrMedicalOfficeElection (some false) 300 none)) =
      ⟨.art28s20ImmediateDeductionNotAppliedVerifyArt28s2, none, some 300, none, none, []⟩ ∧
    (evalArt28MethodsAndSuperAccelerated
      (.para5_to_8_standardMethod .techEquipmentSub21Art28s5b .linear 350000 1 none)).status =
      .invalidInput ∧
    -- 1c. Art. 45(21^3) carry limits: valid 3,000 in FY 2026 passes; Carry2012True, CarryAt2499.99, CarryAt65000, CarryShort rejected!
    (evalArt28AssetQualificationAndBasis
      (.para2_and_21_ordinaryTangible 2026 true (some true) 3000 0 0 36 none none)) =
      ⟨.continuingPreExistingBalanceUnderArt45s21s3, some true, some 3000, none, some 0, []⟩ ∧
    (evalArt28AssetQualificationAndBasis
      (.para2_and_21_ordinaryTangible 2012 true (some true) 3000 0 0 36 none none)).status = .invalidInput ∧
    (evalArt28AssetQualificationAndBasis
      (.para2_and_21_ordinaryTangible 2026 true (some true) (249999 / 100) 0 0 36 none none)).status = .invalidInput ∧
    (evalArt28AssetQualificationAndBasis
      (.para2_and_21_ordinaryTangible 2026 true (some true) 65000 0 0 36 none none)).status = .invalidInput ∧
    (evalArt28AssetQualificationAndBasis
      (.para2_and_21_ordinaryTangible 2026 true (some false) 3000 0 0 6 none none)).status = .invalidInput ∧
    -- 2. Art. 28(8^1)-(8^3) & Art. 22(9): nominal 12-month modified FY required (Long & Tiny rejected);
    --    Art. 22(9) relief conflicts with 65%; entering 2026-07-01..2027-06-30 admits WIP at 65% when Art. 22 = false.
    (evalArt28MethodsAndSuperAccelerated
      (.para8s1_to_8s3_superAccelerated2026 .techEquipmentSub21Art28s5b
        (.existingModifiedFiscalYearStarting2026 (ymd 2026 7 1) (ymd 2027 12 30))
        (some true) (some false) false (ymd 2026 7 1) (ymd 2027 7 1) 100000 5 65)).status =
      .invalidInput ∧
    (evalArt28MethodsAndSuperAccelerated
      (.para8s1_to_8s3_superAccelerated2026 .techEquipmentSub21Art28s5b
        (.enteringFirstModifiedFiscalYearIn2026Art28s8s3a (ymd 2026 7 1) (ymd 2026 7 2))
        (some true) (some false) false (ymd 2026 7 1) (ymd 2026 7 2) 100000 5 65)).status =
      .invalidInput ∧
    (evalArt28MethodsAndSuperAccelerated
      (.para8s1_to_8s3_superAccelerated2026 .techEquipmentSub21Art28s5b
        .calendarYear2026 (some true) (some true) false (ymd 2026 2 1) (ymd 2026 3 1) 100000 5 65)).status =
      .superAcceleratedIneligibleArt22s9ReliefConflict ∧
    (evalArt28MethodsAndSuperAccelerated
      (.para8s1_to_8s3_superAccelerated2026 .techEquipmentSub21Art28s5b
        (.enteringFirstModifiedFiscalYearIn2026Art28s8s3a (ymd 2026 7 1) (ymd 2027 6 30))
        (some true) (some false) false (ymd 2026 3 1) (ymd 2026 3 15) 100000 5 65)).status =
      .superAcceleratedIneligibleOutsideWindowOrAsset ∧
    (evalArt28MethodsAndSuperAccelerated
      (.para8s1_to_8s3_superAccelerated2026 .techEquipmentSub21Art28s5b
        (.enteringFirstModifiedFiscalYearIn2026Art28s8s3a (ymd 2026 7 1) (ymd 2027 6 30))
        (some true) (some false) true (ymd 2026 6 30) (ymd 2026 9 1) 100000 5 65)) =
      ⟨.scheduleCalculated, some 65000, some 8750, some (8750 / 12), none, none, []⟩ ∧
    -- 3. Art. 28(9)-(11): 3y software linear = 1,000/yr; formation > 60m invalid; 60m valid!
    (evalArt28IntangiblesAndFormation
      (.para9_intangibleAmortization .softwareAcquiredOrProduced3Years (some true) .linear 3000 99 none)) =
      ⟨.amortizationCalculated, some 36, some (3000 / 36), some 1000, []⟩ ∧
    (evalArt28IntangiblesAndFormation
      (.para11_formationExpenses (some true) 6000 61)).status = .invalidInput ∧
    -- 4. Art. 28(12)(d),(e),(f),(g),(i^1),(k): non-linear Upgrade/Oil/ExpiredDeclining preserve method; ExpiredDefault asks; Mine6 withholds stale amount
    (evalArt28SpecialRulesAndConservation
      (.litD_subsequentTangibleUpgrade 280000 20000 false (some 108) none (some .decliningBalance))) =
      ⟨.requiresPriorNonLinearMethodSchedule, none, none, some 300000, none, none, []⟩ ∧
    (evalArt28SpecialRulesAndConservation
      (.litD_subsequentTangibleUpgrade 0 120000 true none (some 120) none)) =
      ⟨.needsEvidence, none, none, some 120000, none, none,
        [.inputFact "c_lit_d_subsequent_tangible_upgrade_applicable_depreciation_method" []]⟩ ∧
    (evalArt28SpecialRulesAndConservation
      (.litD_subsequentTangibleUpgrade 0 120000 true none (some 120) (some .decliningBalance))) =
      ⟨.requiresPriorNonLinearMethodSchedule, none, none, some 120000, none, none, []⟩ ∧
    (evalArt28SpecialRulesAndConservation
      (.litD_subsequentTangibleUpgrade 0 120000 true none (some 120) (some .linear))) =
      ⟨.calculated, some 1000, some 0, some 120000, none, none, []⟩ ∧
    (evalArt28SpecialRulesAndConservation
      (.litG_ifrsExtractiveScrappedOrRestated (some true) 280000 108 (some .decliningBalance))) =
      ⟨.requiresPriorNonLinearMethodSchedule, none, none, some 280000, none, none, []⟩ ∧
    (evalArt28SpecialRulesAndConservation
      (.litF_extractiveUnitOfProduction .mineQuarryOilOrOverburden5YrMaxRecalc 60000 10 100 6)) =
      ⟨.recalculationIntervalExceededMustRecalculate, none, none, some 60000, none, none, []⟩ ∧
    (evalArt28SpecialRulesAndConservation (.litE_landImprovements10YrLinear 120000)) =
      ⟨.calculated, some 1000, some 0, some 120000, none, none, []⟩ ∧
    (evalArt28SpecialRulesAndConservation (.litI1_residentialRegisteredOffice 2000 .mixedBusinessAndResidentialUse)) =
      ⟨.calculated, some 1000, some 1000, none, none, none, []⟩ ∧
    -- 5. Art. 28(17), (18) & (26): failed scrapping uses HG pct. 29; component replacement & IFRS HFS return
    (evalArt28M1CarDisposalComponentsAndIfrs
      (.para17_disposalScrappingOrWipWriteOff (.scrappingWithDismantlingHgPct29 (some false)) 10000 4000 0)).status =
      .nonDeductibleUnderHgPct29 ∧
    (evalArt28M1CarDisposalComponentsAndIfrs (.para18_componentReplacementWithinLife 50000 10000 15000 24)) =
      ⟨.calculated, some 10000, some 0, none, some 55000, some 24, none, none, []⟩ ∧
    (evalArt28M1CarDisposalComponentsAndIfrs (.para26_ifrsHeldForSaleReturnToOwnUse (some true) 36000 60 12 12 2026 12)) =
      ⟨.calculated, some 1000, some 0, none, some 36000, some 36, some 2027, some 1, []⟩ ∧
    -- 6. Art. 28(24): deep-water >100m petroleum WIP revalues without volumes (WipNoQuant & WipNoRes); eligible asset gives 510
    (evalArt28NaturalResourcesAndDeepWater
      (.para24_deepWaterOffshorePetroleum (some true) (some false) (201 / 2) 1000 5200 (51 / 10) none none)) =
      ⟨.offshoreRevaluationOnlyNoUopDepreciation, none, some 5100, some (-100), none, none, []⟩ ∧
    (evalArt28NaturalResourcesAndDeepWater
      (.para24_deepWaterOffshorePetroleum (some true) (some false) (201 / 2) 1000 5200 (51 / 10) (some 0) (some 0))) =
      ⟨.offshoreRevaluationOnlyNoUopDepreciation, none, some 5100, some (-100), none, none, []⟩ ∧
    (evalArt28NaturalResourcesAndDeepWater
      (.para24_deepWaterOffshorePetroleum (some true) (some true) (201 / 2) 1000 5200 (51 / 10) (some 10) (some 100))) =
      ⟨.calculated, some 510, some 5100, some (-100), none, none, []⟩ ∧
    -- 7. Art. 29: LandFinance/LandBuy denied; ExclusiveM1 routes FX to 25(3)(l); Motor3 deferred; Plain5 no ROU;
    --    (4)(b)(2) Art. 28(4) fallback preserved; Dec 28 2020 disputed!
    (evalArt29LeasingFullTaxTreatment {
      leaseType := .nonIfrsFinancialLeasing
      contractConcludedDay := none
      confirmedLaw296ArtVIIEffectiveDay := none
      isUnderlyingArt28s4ExcludedNonGoodwill := some true
      isUnderlyingArt22s1ReinvestedAsset := some true
      isMotorVehicleArt25s3LitL := some false
      isMotorVehicleMixedUseArt25s3LitL := none
      isM1CarSubjectToArt28s14Cap := some false
      monthlyDepreciationOrRentLei := 4000
      monthlyInterestLei := 500
    }) = ⟨.underlyingAssetExcludedUnderArt28s4NoDepreciation, some .lesseeFinancialOwner,
          some .art28UnderlyingLifeAndConditions, some 0, some 4000, some 500,
          some .generalArt40s2BorrowingCostRule, none, []⟩ ∧
    (evalArt29LeasingFullTaxTreatment {
      leaseType := .ifrsTransferOrPurchaseOptionArt29s4a
      contractConcludedDay := some (ymd 2026 3 1)
      confirmedLaw296ArtVIIEffectiveDay := none
      isUnderlyingArt28s4ExcludedNonGoodwill := some false
      isUnderlyingArt22s1ReinvestedAsset := none
      isMotorVehicleArt25s3LitL := some true
      isMotorVehicleMixedUseArt25s3LitL := some false
      isM1CarSubjectToArt28s14Cap := some true
      monthlyDepreciationOrRentLei := 4000
      monthlyInterestLei := 500
    }) = ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeRouAssetNoArt7Classification,
          some .art28UnderlyingLifeAndConditions, some 1500, some 2500, some 500,
          some .motorVehicleArt25s3LitLRule, none, []⟩ ∧
    (evalArt29LeasingFullTaxTreatment {
      leaseType := .ifrsNonTransferLeaseTermAmortArt29s4b1
      contractConcludedDay := some (ymd 2026 3 1)
      confirmedLaw296ArtVIIEffectiveDay := none
      isUnderlyingArt28s4ExcludedNonGoodwill := none
      isUnderlyingArt22s1ReinvestedAsset := none
      isMotorVehicleArt25s3LitL := some true
      isMotorVehicleMixedUseArt25s3LitL := some true
      isM1CarSubjectToArt28s14Cap := none
      monthlyDepreciationOrRentLei := 4000
      monthlyInterestLei := 500
    }) = ⟨.ifrsRouMotorVehicleArt29s4eVsArt25s3LitLDeferred, some .ifrsLesseeRouAssetNoArt7Classification,
          some .leaseContractDuration, none, none, some 500,
          some .motorVehicleArt25s3LitLRule, some false, []⟩ ∧
    (evalArt29LeasingFullTaxTreatment {
      leaseType := .ifrsShortTermOrLowValueNonRecognitionArt29s5
      contractConcludedDay := some (ymd 2026 3 1)
      confirmedLaw296ArtVIIEffectiveDay := none
      isUnderlyingArt28s4ExcludedNonGoodwill := none
      isUnderlyingArt22s1ReinvestedAsset := none
      isMotorVehicleArt25s3LitL := some false
      isMotorVehicleMixedUseArt25s3LitL := none
      isM1CarSubjectToArt28s14Cap := none
      monthlyDepreciationOrRentLei := 4000
      monthlyInterestLei := 0
    }) = ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeNoRouAssetRecognizedArt29s5,
          some .directLeaseExpenseArt29s5, some 4000, some 0, some 0,
          some .generalArt40s2BorrowingCostRule, some false, []⟩ ∧
    (evalArt29LeasingFullTaxTreatment {
      leaseType := .ifrsNonTransferUnderlyingLifeAmortArt29s4b2
      contractConcludedDay := some (ymd 2026 3 1)
      confirmedLaw296ArtVIIEffectiveDay := none
      isUnderlyingArt28s4ExcludedNonGoodwill := some true
      isUnderlyingArt22s1ReinvestedAsset := none
      isMotorVehicleArt25s3LitL := some false
      isMotorVehicleMixedUseArt25s3LitL := none
      isM1CarSubjectToArt28s14Cap := none
      monthlyDepreciationOrRentLei := 4000
      monthlyInterestLei := 500
    }) = ⟨.ifrsArt29s4And5Calculated, some .ifrsLesseeRouAssetNoArt7Classification,
          some .leaseContractDuration, some 4000, some 0, some 500, some .generalArt40s2BorrowingCostRule, some false, []⟩ ∧
    (evalArt29LeasingFullTaxTreatment {
      leaseType := .ifrsTransferOrPurchaseOptionArt29s4a
      contractConcludedDay := some (ymd 2020 12 28)
      confirmedLaw296ArtVIIEffectiveDay := none
      isUnderlyingArt28s4ExcludedNonGoodwill := none
      isUnderlyingArt22s1ReinvestedAsset := none
      isMotorVehicleArt25s3LitL := some false
      isMotorVehicleMixedUseArt25s3LitL := none
      isM1CarSubjectToArt28s14Cap := none
      monthlyDepreciationOrRentLei := 4000
      monthlyInterestLei := 500
    }).status = .ifrsDisputedArt45s5Window2020Dec24To31 ∧
    -- 8. Missing-fact reporting checks across Art. 28 & Art. 29
    (evalArt28AssetQualificationAndBasis
      (.para2_and_21_ordinaryTangible 2027 false (some true) 4000 0 0 36 none none)).missingFacts =
      [.inputFact "c_para2_and_21_ordinary_tangible_post2026_indexed_threshold_lei" []] ∧
    (evalArt29LeasingFullTaxTreatment {
      leaseType := .ifrsTransferOrPurchaseOptionArt29s4a
      contractConcludedDay := none
      confirmedLaw296ArtVIIEffectiveDay := none
      isUnderlyingArt28s4ExcludedNonGoodwill := none
      isUnderlyingArt22s1ReinvestedAsset := none
      isMotorVehicleArt25s3LitL := none
      isMotorVehicleMixedUseArt25s3LitL := none
      isM1CarSubjectToArt28s14Cap := none
      monthlyDepreciationOrRentLei := 4000
      monthlyInterestLei := 500
    }).missingFacts = [.inputFact "f_contract_concluded_date" []] := by
  decide +kernel

end RoFiscal.Articles.Art28_29
