-- ABOUTME: Blind Equivalence Arbiter comparing Lane G (Title II CIT Remaining & Pillar 2 Legea 431/2023) SpecA and SpecB (Astra).
-- ABOUTME: Proves 19 universal shared-domain equivalences and 17 kernel-verified separating divergence witnesses adjudicated against primary statutes.

import RoFiscal.L2.CitIntlPillar2_SpecA
import RoFiscal.L2.CitIntlPillar2_SpecB_Astra

namespace RoFiscal.L2.CitIntlPillar2_Equiv

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.BatchC.Provenance

/-!
## 0. Canonical Algebraic & Type Bridges (Core Lean 4.36.0, Zero Mathlib)
-/

/-- Canonical mapping from SpecB `Asset` (`Art. 22(1)`) to SpecA `ReinvestedAssetKind`. -/
def assetBToA : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Asset →
    RoFiscal.L2.CitIntlPillar2_SpecA.ReinvestedAssetKind
  | .technological2_1 => .techEquipmentSubgroup21
  | .computerOrPeripheral => .computersPeripheralsClass229
  | .cashControlOrBilling2_2_9 => .cashControlBillingMachinesClass229
  | .qualifyingProductionProcessing => .productionProcessingAssetOMF
  | .qualifyingRetooling => .retoolingAssetOMF
  | .software => .softwareProgram
  | .softwareUseRight => .softwareUsageLicense
  | .patent => .generalPatentOrNonSoftwareLicense
  | .otherLicence => .generalPatentOrNonSoftwareLicense
  | .other => .otherIneligibleAsset

/-- Canonical mapping from SpecB `Disposal` (`Art. 22(8)`) to SpecA `DisposalExceptionArt22_8`. -/
def disposalBToA : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Disposal →
    RoFiscal.L2.CitIntlPillar2_SpecA.DisposalExceptionArt22_8
  | .ordinary => .none
  | .lawfulReorganization => .reorganizationTransfer
  | .liquidationOrBankruptcy => .liquidationOrBankruptcy
  | .documentedDestructionLoss => .destroyedLostStolenOrReplaced
  | .theftWithJudicialEvidence => .destroyedLostStolenOrReplaced
  | .defectiveAndReplacedWithEvidence => .destroyedLostStolenOrReplaced
  | .statutoryRemoval => .legalObligationRemoval

private theorem natCast_sub_rat {a b : Nat} (h : b ≤ a) :
    ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have hadd : ((a - b + b : Nat) : Rat) = ((a - b : Nat) : Rat) + (b : Rat) := Rat.natCast_add _ _
  rw [Nat.sub_add_cancel h] at hadd
  grind

private theorem mul_16_div_100_eq_cit (k : Nat) :
    (((k * 100) * 16 / 100 : Nat) : Rat) =
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.cit ((k * 100 : Nat) : Rat) := by
  have h1 : (k * 100) * 16 / 100 = k * 16 := by omega
  rw [h1]
  unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.cit
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.citRate
  have hnonneg : (0 : Rat) ≤ ((k * 100 : Nat) : Rat) := Rat.natCast_nonneg
  change ((k * 16 : Nat) : Rat) = max (0 : Rat) ((k * 100 : Nat) : Rat) * (16 / 100 : Rat)
  have hmax : max (0 : Rat) ((k * 100 : Nat) : Rat) = ((k * 100 : Nat) : Rat) := by grind
  rw [hmax, Rat.natCast_mul, Rat.natCast_mul]
  grind

/-!
## 1. Universal Shared-Domain Equivalence Theorems (E1–E19)
-/

/-- E1 (`Art. 31(1),(7)`): Universal loss carryforward window equivalence (`7` years for pre-2024
    vintages, `5` years for `2024+` vintages) and live-vintage recoverability predicate equivalence. -/
theorem equiv_E1_art31_loss_window (origin current : Nat) :
    RoFiscal.L2.CitIntlPillar2_SpecA.art31LossWindowYears origin =
      (if origin < 2024 then 7 else 5) ∧
    (origin < current →
      RoFiscal.L2.CitIntlPillar2_SpecA.lossStillRecoverable origin current =
        decide (current ≤ origin + (if origin < 2024 then 7 else 5))) := by
  constructor
  · rfl
  · intro hlt
    unfold RoFiscal.L2.CitIntlPillar2_SpecA.lossStillRecoverable
      RoFiscal.L2.CitIntlPillar2_SpecA.art31LossWindowYears
    by_cases hpre : origin < 2024
    · simp only [hpre, ↓reduceIte]
      by_cases hle : current ≤ origin + 7 <;> simp [hlt, hle] <;> omega
    · simp only [hpre, ↓reduceIte]
      by_cases hle : current ≤ origin + 5 <;> simp [hlt, hle] <;> omega

/-- E2 (`Art. 31(1),(7)`, `Art. 42^7(1),(2^1)`): Universal non-positive profit loss-offset equivalence —
    on any non-positive fiscal result `g ≤ 0`, BOTH SpecA and SpecB utilize `0` prior loss! -/
theorem equiv_E2_art31_loss_offset_nonpos (year origin : Nat) (g : Int) (l : Nat)
    (hy : 2024 ≤ year) (ho : origin < year) (hg : g ≤ 0) :
    (RoFiscal.L2.CitIntlPillar2_SpecA.applyArt31LossOffset g l).2 = 0 ∧
    (match RoFiscal.L2.CitIntlPillar2_SpecB_Astra.recover year (g : Rat) [{ origin := origin, amount := (l : Rat) }] with
     | .value recov => recov.used = 0
     | _ => False) := by
  constructor
  · simp [RoFiscal.L2.CitIntlPillar2_SpecA.applyArt31LossOffset, hg]
  · have hnoty : ¬ (year < 2024) := by omega
    have hnotge : ¬ (origin ≥ year) := by omega
    have hlnonneg : ¬ ((l : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
    have hg_rat : (g : Rat) ≤ 0 := by
      have h0 : ((0 : Int) : Rat) = 0 := rfl
      rw [← h0]
      exact Rat.intCast_le_intCast.mpr hg
    have hpos0 : max (0 : Rat) (g : Rat) = 0 := by grind
    have hcap0 : max (0 : Rat) (g : Rat) * 7 / 10 = 0 := by
      rw [hpos0]; decide +kernel
    have hmin0 : min (0 : Rat) (l : Rat) = 0 := by
      have h0l : (0 : Rat) ≤ (l : Rat) := Rat.natCast_nonneg
      grind
    unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.recover
    simp only [hnoty, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
               hlnonneg, hnotge]
    by_cases hlive : year ≤ origin + (if origin < 2024 then 7 else 5)
    · simp only [List.filter_cons, decide_eq_true_eq, hlive, ↓reduceIte, List.filter_nil, List.foldr]
      change (min (max (0 : Rat) (g : Rat) * 7 / 10) (l : Rat) + 0) = 0
      rw [hcap0, hmin0, Rat.add_zero]
    · simp only [List.filter_cons, decide_eq_true_eq, hlive, ↓reduceIte, List.filter_nil, List.foldr]
      rfl

/-- E3 (`Art. 42^5(4^2)(b)`): Universal pro-rata allocation of group `Art. 22` relief across a 2-member
    group: SpecA's `allocateGroupArt22ShareRat` matches SpecB's `allocateGroupReinvestedRelief`
    on every member share! -/
theorem equiv_E3_fiscal_group_art22_allocation (used c1 c2 : Nat) (hle : used ≤ c1 + c2) :
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.allocateGroupReinvestedRelief [(c1 : Rat), (c2 : Rat)] (used : Rat) =
    .value [
      RoFiscal.L2.CitIntlPillar2_SpecA.allocateGroupArt22ShareRat used c1 (c1 + c2),
      RoFiscal.L2.CitIntlPillar2_SpecA.allocateGroupArt22ShareRat used c2 (c1 + c2)
    ] := by
  have hc1 : ¬ ((c1 : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
  have hc2 : ¬ ((c2 : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
  have hu : ¬ ((used : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
  have hsum : ([(c1 : Rat), (c2 : Rat)]).sum = ((c1 + c2 : Nat) : Rat) := by
    simp only [List.sum_cons, List.sum_nil, Rat.add_zero, Rat.natCast_add]
  have hnotlt : ¬ (((c1 + c2 : Nat) : Rat) < (used : Rat)) :=
    Rat.not_lt.mpr (Rat.natCast_le_natCast.mpr hle)
  unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.allocateGroupReinvestedRelief
    RoFiscal.L2.CitIntlPillar2_SpecA.allocateGroupArt22ShareRat
  simp only [List.any_cons, List.any_nil, Bool.or_false, hc1, hc2, hu, hsum, hnotlt,
             decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : c1 + c2 = 0
  · simp [hz]
  · have hposNat : 0 < c1 + c2 := by omega
    have hne : ((c1 + c2 : Nat) : Rat) ≠ 0 := by
      intro heq
      have hlt : (0 : Rat) < ((c1 + c2 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hposNat
      rw [heq] at hlt
      exact absurd hlt (by decide +kernel)
    have hzr : (((c1 + c2 : Nat) : Rat) == 0) = false := beq_false_of_ne hne
    have hzn : (c1 + c2 == 0) = false := beq_false_of_ne hz
    simp only [hzr, hzn, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]

/-- E4 (`Art. 42^8(3)` & expiry): Universal fiscal-group exit safe-harbour equivalence —
    legal dissolution, `Art. 32/33` reorganization, and sale strictly `< 25%` trigger
    ZERO retroactive clawback in BOTH SpecA and SpecB. -/
theorem equiv_E4_fiscal_group_exit_safe_harbours (yrs remMembers sCit gCit : Nat)
    (remBps : Nat) (hremLt : remBps < 2500) :
    ((RoFiscal.L2.CitIntlPillar2_SpecA.evaluateFiscalGroupExit yrs .legalDissolutionOfMember sCit gCit).triggersClawback = false ∧
     (RoFiscal.L2.CitIntlPillar2_SpecB_Astra.exitEffect yrs remMembers .statutoryDissolution) =
       .value ⟨.none, false, false⟩) ∧
    ((RoFiscal.L2.CitIntlPillar2_SpecA.evaluateFiscalGroupExit yrs .reorganizationArt32Or33 sCit gCit).triggersClawback = false ∧
     (RoFiscal.L2.CitIntlPillar2_SpecB_Astra.exitEffect yrs remMembers .qualifyingReorganization) =
       .value ⟨.none, false, false⟩) ∧
    ((RoFiscal.L2.CitIntlPillar2_SpecA.evaluateFiscalGroupExit yrs (.shareSaleBelow25Pct remBps) sCit gCit).triggersClawback = false ∧
     (RoFiscal.L2.CitIntlPillar2_SpecB_Astra.exitEffect yrs remMembers (.sale ((remBps : Rat) / 100))) =
       .value ⟨.none, false, false⟩) := by
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨?_, ?_⟩⟩
  · exact (RoFiscal.L2.CitIntlPillar2_SpecA.art42_8_3_dissolution_reorg_no_clawback yrs sCit gCit).1
  · exact (RoFiscal.L2.CitIntlPillar2_SpecA.art42_8_3_dissolution_reorg_no_clawback yrs sCit gCit).2
  · exact (RoFiscal.L2.CitIntlPillar2_SpecA.art42_8_3_safe_sale_no_clawback yrs remBps sCit gCit hremLt).1
  · unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.exitEffect
    have h0 : (0 : Rat) ≤ (remBps : Rat) := Rat.natCast_nonneg
    have hlt2500 : (remBps : Rat) < (2500 : Rat) := Rat.natCast_lt_natCast.mpr hremLt
    have hnonneg : (0 : Rat) ≤ (remBps : Rat) / 100 := by grind
    have hlt25 : (remBps : Rat) / 100 < (25 : Rat) := by grind
    have hle100 : (remBps : Rat) / 100 ≤ (100 : Rat) := by grind
    have hnotlt0 : ¬ ((remBps : Rat) / 100 < 0) := Rat.not_lt.mpr hnonneg
    have hnotgt100 : ¬ ((remBps : Rat) / 100 > 100) := Rat.not_lt.mpr hle100
    simp [hnotlt0, hnotgt100, hlt25]

/-- E5 (`Art. 42^8(5)`): Universal early voluntary dissolution equivalence — before 5 completed FYs,
    BOTH SpecA and SpecB agree on retroactive clawback, CPF accessories, rectifying returns,
    and effective timing starting the next fiscal year. -/
theorem equiv_E5_fiscal_group_voluntary_early_exit (yrs remMembers sCit gCit : Nat) (h5 : yrs < 5) :
    let vA := RoFiscal.L2.CitIntlPillar2_SpecA.evaluateFiscalGroupExit yrs .voluntaryDissolutionBefore5Years sCit gCit
    let vB := RoFiscal.L2.CitIntlPillar2_SpecB_Astra.exitEffect yrs remMembers .voluntaryEnd
    vA.triggersClawback = true ∧
    vA.requiresCpfAccessories = true ∧
    vA.requiresRectifyingReturn = true ∧
    vA.effectiveTiming = .nextFiscalYear ∧
    vB = .value ⟨.allAndResponsible, true, true⟩ := by
  have hnot5 : ¬ (RoFiscal.L2.CitIntlPillar2_SpecA.fiscalGroupPeriodYears ≤ yrs) := by
    unfold RoFiscal.L2.CitIntlPillar2_SpecA.fiscalGroupPeriodYears; omega
  simp [RoFiscal.L2.CitIntlPillar2_SpecA.evaluateFiscalGroupExit,
        RoFiscal.L2.CitIntlPillar2_SpecB_Astra.exitEffect, hnot5, h5]

/-- E6 (`Art. 36(2)-(3)`): Universal single Romanian PE fiscal result equivalence (`rev - exp + adj`). -/
theorem equiv_E6_single_pe_fiscal_result (owner peId : Nat) (rev exp adj : Int) (wht months : Nat)
    (dtt : Option Nat) :
    (RoFiscal.L2.CitIntlPillar2_SpecA.singlePeFiscalResultBani
      ⟨peId, rev, exp, adj, wht, months, dtt⟩ : Rat) =
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.peResult
      ⟨owner, peId, (rev : Rat), (exp : Rat), (adj : Rat)⟩ := by
  unfold RoFiscal.L2.CitIntlPillar2_SpecA.singlePeFiscalResultBani
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.peResult
  simp [Rat.intCast_sub, Rat.intCast_add]

/-- E7 (`Art. 37(1)-(4)` + `Art. 36(4)`): Universal single-site designated Romanian PE net CIT equivalence
    for any exact 100-multiple non-negative profit and pre-registration Title VI WHT. -/
theorem equiv_E7_designated_pe_net_cit (owner peId k wht months : Nat) (dtt : Option Nat) :
    let rev : Int := (k * 100 : Nat)
    let peA : RoFiscal.L2.CitIntlPillar2_SpecA.RoPeInput := ⟨peId, rev, 0, 0, wht, months, dtt⟩
    let peB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.PE := ⟨owner, peId, (rev : Rat), 0, 0⟩
    (RoFiscal.L2.CitIntlPillar2_SpecA.designatedPeNetCitDueBani [peA] : Rat) =
      match RoFiscal.L2.CitIntlPillar2_SpecB_Astra.romanianPE owner peId [peB] (wht : Rat) with
      | .value x => x
      | _ => -1 := by
  dsimp only
  unfold RoFiscal.L2.CitIntlPillar2_SpecA.designatedPeNetCitDueBani
    RoFiscal.L2.CitIntlPillar2_SpecA.designatedPeAggregatedResultBani
    RoFiscal.L2.CitIntlPillar2_SpecA.singlePeFiscalResultBani
    RoFiscal.L2.CitIntlPillar2_SpecA.sumInts
    RoFiscal.L2.CitIntlPillar2_SpecA.sumNats
    RoFiscal.L2.CitIntlPillar2_SpecA.posPartNat
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.romanianPE
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.peResult
  have hrevNonneg : ¬ (((k * 100 : Nat) : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
  have hwhtNonneg : ¬ ((wht : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
  have h0Nonneg : ¬ ((0 : Rat) < 0) := by decide +kernel
  have hcast : (((k * 100 : Nat) : Int) : Rat) = ((k * 100 : Nat) : Rat) := rfl
  have hsub0 : ∀ x : Rat, x - 0 = x := fun x => by grind
  simp only [hcast, hsub0, List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
             List.nodup_nil, and_self, decide_true, Bool.not_true,
             List.any_cons, List.any_nil, beq_self_eq_true, bne_self_eq_false, Bool.or_false,
             hwhtNonneg, hrevNonneg, h0Nonneg, decide_false,
             Bool.false_eq_true, ↓reduceIte, Int.sub_zero, Int.add_zero, Nat.add_zero,
             Rat.add_zero, List.sum_cons, List.sum_nil,
             RoFiscal.L2.CitIntlPillar2_SpecA.sumInts, RoFiscal.L2.CitIntlPillar2_SpecA.sumNats]
  have hcit : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.cit ((k * 100 : Nat) : Rat) = ((k * 16 : Nat) : Rat) := by
    have h := (mul_16_div_100_eq_cit k).symm
    have hd : (k * 100) * 16 / 100 = k * 16 := by omega
    rw [hd] at h
    exact h
  by_cases hk0 : k = 0
  · subst hk0
    have hcit0 : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.cit ((0 : Nat) : Rat) = 0 := by decide +kernel
    have hw : (0 : Rat) ≤ (wht : Rat) := Rat.natCast_nonneg
    have hlhs : ((if (0 : Int) ≤ 0 then 0 else Int.toNat 0) * 16 / 100 -
        wht.min ((if (0 : Int) ≤ 0 then 0 else Int.toNat 0) * 16 / 100)) = 0 := by
      simp [Nat.min]
    simp only [Nat.zero_mul, Int.natCast_zero, hcit0, hlhs]
    change ((0 : Nat) : Rat) = max (0 : Rat) (0 - (wht : Rat))
    grind
  · have hpos : ¬ (((k * 100 : Nat) : Int) ≤ 0) := by omega
    simp only [hpos, ↓reduceIte, Int.toNat_natCast]
    have hd : (k * 100) * 16 / 100 = k * 16 := by omega
    rw [hd, hcit]
    by_cases hle : wht ≤ k * 16
    · have hmin : wht.min (k * 16) = wht := by simp [Nat.min, hle]
      rw [hmin, natCast_sub_rat hle]
      have hratle : (wht : Rat) ≤ ((k * 16 : Nat) : Rat) := Rat.natCast_le_natCast.mpr hle
      change ((k * 16 : Nat) : Rat) - (wht : Rat) = max (0 : Rat) (((k * 16 : Nat) : Rat) - (wht : Rat))
      grind
    · have hge : k * 16 ≤ wht := by omega
      have hmin : wht.min (k * 16) = k * 16 := by simp [Nat.min, hge]
      rw [hmin, Nat.sub_self]
      have hratge : ((k * 16 : Nat) : Rat) ≤ (wht : Rat) := Rat.natCast_le_natCast.mpr hge
      change ((0 : Nat) : Rat) = max (0 : Rat) (((k * 16 : Nat) : Rat) - (wht : Rat))
      grind

/-- E8 (`Art. 38(1)(a),(c)`): Universal Romanian real estate and natural resources taxability equivalence. -/
theorem equiv_E8_art38_real_estate_and_resources :
    RoFiscal.L2.CitIntlPillar2_SpecA.art38TaxableInRomania .roRealEstateTransferOrRental = true ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.taxableArt38 .propertyOrAssociatedRight = .value true ∧
    RoFiscal.L2.CitIntlPillar2_SpecA.art38TaxableInRomania .roNaturalResourcesExploitation = true ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.taxableArt38 .naturalResources = .value true := by
  decide +kernel

/-- E9 (`Art. 39(2),(6)`): Universal ordinary foreign tax credit cap equivalence (`min(paid, 16% * profit)`)
    when payment proof is confirmed and treaty credit method applies. -/
theorem equiv_E9_art39_ordinary_credit_cap (k paid : Nat) :
    let cA : RoFiscal.L2.CitIntlPillar2_SpecA.ForeignCountryIncome :=
      ⟨"DE", true, .creditMethod, false, false, true, ((k * 100 : Nat) : Int), paid⟩
    ((RoFiscal.L2.CitIntlPillar2_SpecA.computeCountryForeignTaxCredit cA).allowedCreditBani : Rat) =
      RoFiscal.L2.CitIntlPillar2_SpecB_Astra.ordinaryCredit ((k * 100 : Nat) : Rat) (paid : Rat) := by
  dsimp only
  unfold RoFiscal.L2.CitIntlPillar2_SpecA.computeCountryForeignTaxCredit
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.ordinaryCredit
  have hcit : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.cit ((k * 100 : Nat) : Rat) = ((k * 16 : Nat) : Rat) := by
    have h := (mul_16_div_100_eq_cit k).symm
    have hd : (k * 100) * 16 / 100 = k * 16 := by omega
    rw [hd] at h
    exact h
  have hp0 : (0 : Rat) ≤ (paid : Rat) := Rat.natCast_nonneg
  have hpaidPos : max (0 : Rat) (paid : Rat) = (paid : Rat) := by grind
  have hneq : (RoFiscal.L2.CitIntlPillar2_SpecA.DttReliefMethod.creditMethod ==
      RoFiscal.L2.CitIntlPillar2_SpecA.DttReliefMethod.exemptionMethod) = false := rfl
  change _ = min (max (0 : Rat) (paid : Rat)) (RoFiscal.L2.CitIntlPillar2_SpecB_Astra.cit ((k * 100 : Nat) : Rat))
  rw [hcit, hpaidPos]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [hneq, Nat.zero_mul, Int.natCast_zero, beq_self_eq_true, Bool.true_or, Bool.and_true,
               Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have h0le : ((0 : Int) ≤ 0) := by omega
    simp only [h0le, decide_true, ↓reduceIte]
    change (0 : Rat) = min (paid : Rat) 0
    grind
  · have hpos : ¬ (((k * 100 : Nat) : Int) ≤ 0) := by omega
    simp only [hneq, Bool.true_and, beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.not_true,
               Bool.false_or, Bool.false_eq_true, hpos, decide_false, ↓reduceIte, Int.toNat_natCast]
    have hd : (k * 100) * 16 / 100 = k * 16 := by omega
    rw [hd]
    by_cases hle : paid ≤ k * 16
    · have hmin : paid.min (k * 16) = paid := by simp [Nat.min, hle]
      rw [hmin]
      have hrat : (paid : Rat) ≤ ((k * 16 : Nat) : Rat) := Rat.natCast_le_natCast.mpr hle
      grind
    · have hge : k * 16 ≤ paid := by omega
      have hmin : paid.min (k * 16) = k * 16 := by simp [Nat.min, hge]
      rw [hmin]
      have hrat : ((k * 16 : Nat) : Rat) ≤ (paid : Rat) := Rat.natCast_le_natCast.mpr hge
      grind

/-- E10 (`Art. 39(7)`): Universal DTT exemption-method foreign PE equivalence — profit is exempt in Romania
    and allowed foreign tax credit is `0`. -/
theorem equiv_E10_art39_exemption_method_pe (year country : Nat) (profit paid : Nat) :
    let cA : RoFiscal.L2.CitIntlPillar2_SpecA.ForeignCountryIncome :=
      ⟨"FR", true, .exemptionMethod, false, false, true, (profit : Int), paid⟩
    (RoFiscal.L2.CitIntlPillar2_SpecA.computeCountryForeignTaxCredit cA).allowedCreditBani = 0 ∧
    (RoFiscal.L2.CitIntlPillar2_SpecA.computeCountryForeignTaxCredit cA).exemptForeignPeProfitBani = profit ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.outwardPE year country (some .exemptTreatyPE)
      (profit : Rat) (paid : Rat) (some true) = .value 0 := by
  dsimp only
  unfold RoFiscal.L2.CitIntlPillar2_SpecA.computeCountryForeignTaxCredit
    RoFiscal.L2.CitIntlPillar2_SpecA.posPartNat
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.outwardPE
  refine ⟨rfl, ?_, rfl⟩
  by_cases hp : profit = 0
  · subst hp; simp
  · simp [hp]

/-- E11 (`Art. 22(1)`): Universal asset eligibility equivalence across all 10 `Art. 22(1)` asset categories
    (incl. software use rights = eligible; generic patents & non-software licenses = ineligible). -/
theorem equiv_E11_art22_asset_eligibility (a : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Asset) :
    RoFiscal.L2.CitIntlPillar2_SpecA.isEligibleAssetKindArt22 (assetBToA a) = a.qualifies := by
  cases a <;> rfl

/-- E12 (`Art. 22(8)`): Universal retention clawback exception equivalence — all 4 statutory disposal
    exceptions (`lit. a)-d)`) yield ZERO recapture regardless of holding period. -/
theorem equiv_E12_art22_retention_clawback_exceptions (useful held exemptCit : Nat) (hlife : 0 < useful)
    (d : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Disposal) (hd : d ≠ .ordinary) :
    (RoFiscal.L2.CitIntlPillar2_SpecA.evaluateArt22RetentionClawback useful held (disposalBToA d) exemptCit).clawbackCitBani = 0 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.art22Recapture (useful : Rat) (held : Rat) (exemptCit : Rat) d = .value 0 := by
  have hlifePos : (0 : Rat) < (useful : Rat) := Rat.natCast_lt_natCast.mpr hlife
  have hlifeR : ¬ ((useful : Rat) ≤ 0) := Rat.not_le.mpr hlifePos
  have hheldR : ¬ ((held : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
  have hexR : ¬ ((exemptCit : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
  cases d with
  | ordinary => exact absurd rfl hd
  | lawfulReorganization | liquidationOrBankruptcy | documentedDestructionLoss
  | theftWithJudicialEvidence | defectiveAndReplacedWithEvidence | statutoryRemoval =>
      simp [RoFiscal.L2.CitIntlPillar2_SpecA.evaluateArt22RetentionClawback,
            RoFiscal.L2.CitIntlPillar2_SpecB_Astra.art22Recapture,
            disposalBToA, hlifeR, hheldR, hexR]

/-- E13 (`Art. 22(5)`): Universal year-end accounting loss reserve equivalence — when year-end accounting
    profit `≤ 0`, reserve allocation is `0` and no clawback is triggered. -/
theorem equiv_E13_art22_yearEnd_loss_reserve (inp : RoFiscal.L2.CitIntlPillar2_SpecA.ReinvestedProfitInput)
    (relieved legal : Rat) (hrel : 0 ≤ relieved) (hleg : 0 ≤ legal) (hle : legal ≤ relieved)
    (hloss : inp.yearEndAccountingProfitBani ≤ 0) :
    (RoFiscal.L2.CitIntlPillar2_SpecA.computeArt22Exemption inp).taxExemptReserveTransferBani = 0 ∧
    (RoFiscal.L2.CitIntlPillar2_SpecA.computeArt22Exemption inp).yearEndLossNoClawback = true ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.art22YearEndReserve relieved legal (inp.yearEndAccountingProfitBani : Rat) = .value 0 := by
  refine ⟨(RoFiscal.L2.CitIntlPillar2_SpecA.art22_yearEndLoss_zero_reserve_no_clawback inp hloss).1,
          (RoFiscal.L2.CitIntlPillar2_SpecA.art22_yearEndLoss_zero_reserve_no_clawback inp hloss).2, ?_⟩
  unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.art22YearEndReserve
  have h1 : ¬ (relieved < 0) := Rat.not_lt.mpr hrel
  have h2 : ¬ (legal < 0) := Rat.not_lt.mpr hleg
  have h3 : ¬ (legal > relieved) := Rat.not_lt.mpr hle
  have hy : (inp.yearEndAccountingProfitBani : Rat) ≤ 0 := by
    have h0 : ((0 : Int) : Rat) = 0 := rfl
    rw [← h0]; exact Rat.intCast_le_intCast.mpr hloss
  simp only [h1, h2, h3, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  congr 1
  change min (relieved - legal) (max (0 : Rat) (inp.yearEndAccountingProfitBani : Rat)) = 0
  grind

/-- E14 (`Art. 7 pct. 26`): Universal affiliation equivalence on valid shareholding percentages (`0..100%`)
    for direct/indirect entity ties and effective control. -/
theorem equiv_E14_art7_pct26_affiliation (bps : Nat) (hbps : bps ≤ 10000) (ctrl : Bool) :
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.affiliated
      ⟨false, ⟨(bps : Rat) / 100, 0, ctrl⟩, ⟨0, 0, false⟩, ⟨0, 0, false⟩⟩ =
    .value (RoFiscal.L2.CitIntlPillar2_SpecA.isAffiliatedArt7Pct26 (.legalEntityAndLegalEntity bps ctrl)) := by
  have hb0 : (0 : Rat) ≤ (bps : Rat) := Rat.natCast_nonneg
  have hb10000 : (bps : Rat) ≤ (10000 : Rat) := Rat.natCast_le_natCast.mpr hbps
  have h0 : (0 : Rat) ≤ (bps : Rat) / 100 := by grind
  have h100 : (bps : Rat) / 100 ≤ 100 := by grind
  have hvalid : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Interest.valid ⟨(bps : Rat) / 100, 0, ctrl⟩ = true := by
    unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Interest.valid
    have h0100 : (0 : Rat) ≤ 100 := by decide +kernel
    simp [h0, h100, h0100]
  have hvalid0 : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Interest.valid ⟨0, 0, false⟩ = true := by
    decide +kernel
  unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.affiliated
    RoFiscal.L2.CitIntlPillar2_SpecA.isAffiliatedArt7Pct26
    RoFiscal.L2.CitIntlPillar2_SpecA.affiliationMinBps
  simp only [List.all_cons, List.all_nil, hvalid, hvalid0, Bool.and_true, Bool.not_true,
             Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  have hctrl0 : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Interest.controls ⟨0, 0, false⟩ = false := by
    decide +kernel
  simp only [hctrl0, Bool.and_false, Bool.or_false]
  congr 1
  unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Interest.controls
  cases ctrl
  · simp only [Bool.false_or, Bool.or_false]
    have hmax : max ((bps : Rat) / 100) 0 = (bps : Rat) / 100 := by grind
    rw [hmax]
    by_cases hge : 2500 ≤ bps
    · have h1 : (2500 : Rat) ≤ (bps : Rat) := Rat.natCast_le_natCast.mpr hge
      have hr : (25 : Rat) ≤ (bps : Rat) / 100 := by grind
      simp [hge, hr]
    · have hltNat : bps < 2500 := by omega
      have h1 : (bps : Rat) < (2500 : Rat) := Rat.natCast_lt_natCast.mpr hltNat
      have hnot : ¬ ((bps : Rat) / 100 ≥ (25 : Rat)) := by grind
      simp [hge, hnot]
  · simp

/-- E15 (`Art. 11(4)`): Universal seller-side transfer pricing IQR median adjustment & domestic
    corresponding adjustment equivalence for all affiliated transactions with valid IQR benchmark. -/
theorem equiv_E15_art11_4_tp_seller_iqr_and_corresponding
    (q1 med q3 obs : Int) (hord : q1 ≤ med ∧ med ≤ q3) (hasFile : Bool) :
    let affA : RoFiscal.L2.CitIntlPillar2_SpecA.AffiliationRelation := .legalEntityAndLegalEntity 5000 false
    let affB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Affiliation :=
      ⟨false, ⟨50, 0, false⟩, ⟨0, 0, false⟩, ⟨0, 0, false⟩⟩
    let inpA : RoFiscal.L2.CitIntlPillar2_SpecA.TpAdjustmentInput :=
      ⟨affA, .cup, obs, ⟨q1, med, q3, hord⟩, hasFile, true, true, false⟩
    let rA := RoFiscal.L2.CitIntlPillar2_SpecA.computeTransferPricingAdjustment inpA
    let modeB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.TPDecision :=
      if hasFile then .adjustOutsideRange else .estimateMissingDocumentation
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.transferPrice affB (obs : Rat) modeB
      (some ⟨(q1 : Rat), (med : Rat), (q3 : Rat)⟩) true =
    .value ⟨(rA.primaryTaxBaseAdjBani : Rat), some (rA.correspondingCounterpartyAdjBani : Rat)⟩ := by
  dsimp only
  have haffA : RoFiscal.L2.CitIntlPillar2_SpecA.isAffiliatedArt7Pct26 (.legalEntityAndLegalEntity 5000 false) = true := by
    decide +kernel
  have haffB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.affiliated ⟨false, ⟨50, 0, false⟩, ⟨0, 0, false⟩, ⟨0, 0, false⟩⟩ = .value true := by
    decide +kernel
  have h1 : ¬ ((med : Rat) < (q1 : Rat)) := Rat.not_lt.mpr (Rat.intCast_le_intCast.mpr hord.1)
  have h2 : ¬ ((q3 : Rat) < (med : Rat)) := Rat.not_lt.mpr (Rat.intCast_le_intCast.mpr hord.2)
  unfold RoFiscal.L2.CitIntlPillar2_SpecA.computeTransferPricingAdjustment
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.transferPrice
  simp only [haffA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [haffB]
  cases hasFile
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_or]
    change (if ((med : Rat) < (q1 : Rat) || (q3 : Rat) < (med : Rat)) = true then _ else
      Verdict.value (RoFiscal.L2.CitIntlPillar2_SpecB_Astra.domesticCorresponding
        (if (true || (obs : Rat) < (q1 : Rat) || (q3 : Rat) < (obs : Rat)) = true
         then (med : Rat) - (obs : Rat) else 0))) = _
    simp [h1, h2, RoFiscal.L2.CitIntlPillar2_SpecB_Astra.domesticCorresponding,
          Rat.intCast_sub, Rat.intCast_neg]
  · simp only [Bool.true_and, Bool.true_or, ↓reduceIte]
    change (if ((med : Rat) < (q1 : Rat) || (q3 : Rat) < (med : Rat)) = true then _ else
      Verdict.value (RoFiscal.L2.CitIntlPillar2_SpecB_Astra.domesticCorresponding
        (if (false || (obs : Rat) < (q1 : Rat) || (q3 : Rat) < (obs : Rat)) = true
         then (med : Rat) - (obs : Rat) else 0))) = _
    by_cases hlo : q1 ≤ obs
    · by_cases hhi : obs ≤ q3
      · have hnotlt : ¬ ((obs : Rat) < (q1 : Rat)) := Rat.not_lt.mpr (Rat.intCast_le_intCast.mpr hlo)
        have hnotgt : ¬ ((q3 : Rat) < (obs : Rat)) := Rat.not_lt.mpr (Rat.intCast_le_intCast.mpr hhi)
        simp [hlo, hhi, h1, h2, hnotlt, hnotgt, RoFiscal.L2.CitIntlPillar2_SpecB_Astra.domesticCorresponding]
      · have hgt : (q3 : Rat) < (obs : Rat) := Rat.intCast_lt_intCast.mpr (by omega)
        simp [hlo, hhi, h1, h2, hgt, RoFiscal.L2.CitIntlPillar2_SpecB_Astra.domesticCorresponding,
              Rat.intCast_sub, Rat.intCast_neg]
    · have hlt : (obs : Rat) < (q1 : Rat) := Rat.intCast_lt_intCast.mpr (by omega)
      simp [hlo, h1, h2, hlt, RoFiscal.L2.CitIntlPillar2_SpecB_Astra.domesticCorresponding,
            Rat.intCast_sub, Rat.intCast_neg]

/-- E16 (`Legea 431/2023 Art. 52(1)-(2)` & `Art. 32(4)-(5)`): Universal SBIE transitional & permanent
    carve-out schedule equivalence across ALL calendar years `y : Nat` (10-year 2023–2032 ramp + 5% floor). -/
theorem equiv_E16_pillar2_sbie_table_all_years (y : Nat) :
    (RoFiscal.L2.CitIntlPillar2_SpecA.sbiePayrollPermille y * 10,
     RoFiscal.L2.CitIntlPillar2_SpecA.sbieTangiblePermille y * 10) =
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.tableRates y := by
  match y with
  | 2023 | 2024 | 2025 | 2026 | 2027 | 2028 | 2029 | 2030 | 2031 | 2032 => decide +kernel
  | y =>
      unfold RoFiscal.L2.CitIntlPillar2_SpecA.sbiePayrollPermille
        RoFiscal.L2.CitIntlPillar2_SpecA.sbieTangiblePermille
        RoFiscal.L2.CitIntlPillar2_SpecB_Astra.tableRates
      split <;> split <;> first | rfl | contradiction

/-- E17 (`Legea 431/2023 Arts. 30–31`): Universal Pillar 2 ETR, Top-Up Tax %, Excess Profit, and
    Gross Jurisdictional Top-Up Tax equivalence for all positive jurisdictional net qualifying income. -/
theorem equiv_E17_pillar2_etr_topup_excess_gross
    (taxes income sbie additional : Rat) (hinc : 0 < income) :
    let j : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Jurisdiction := ⟨taxes, income, sbie, additional⟩
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.effectiveRate j =
      some (RoFiscal.L2.CitIntlPillar2_SpecA.jurisdictionalEtr taxes income) ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.percentage
      (RoFiscal.L2.CitIntlPillar2_SpecA.jurisdictionalEtr taxes income) =
      RoFiscal.L2.CitIntlPillar2_SpecA.pillar2TopUpPct
        (RoFiscal.L2.CitIntlPillar2_SpecA.jurisdictionalEtr taxes income) ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.excessProfit income sbie =
      RoFiscal.L2.CitIntlPillar2_SpecA.pillar2ExcessProfit income sbie ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.grossTopUp j =
      RoFiscal.L2.CitIntlPillar2_SpecA.maxRat 0
        (RoFiscal.L2.CitIntlPillar2_SpecA.pillar2TopUpPct
          (RoFiscal.L2.CitIntlPillar2_SpecA.jurisdictionalEtr taxes income) *
         RoFiscal.L2.CitIntlPillar2_SpecA.pillar2ExcessProfit income sbie + additional) := by
  dsimp only
  have hnotle : ¬ (income ≤ 0) := Rat.not_le.mpr hinc
  have h15 : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.minRate =
      RoFiscal.L2.CitIntlPillar2_SpecA.pillar2MinEtrRat := by decide +kernel
  have hEtr : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.effectiveRate ⟨taxes, income, sbie, additional⟩ =
      some (RoFiscal.L2.CitIntlPillar2_SpecA.jurisdictionalEtr taxes income) := by
    simp [RoFiscal.L2.CitIntlPillar2_SpecB_Astra.effectiveRate,
          RoFiscal.L2.CitIntlPillar2_SpecA.jurisdictionalEtr, hinc, hnotle]
  have hPct : ∀ e : Rat, RoFiscal.L2.CitIntlPillar2_SpecB_Astra.percentage e =
      RoFiscal.L2.CitIntlPillar2_SpecA.pillar2TopUpPct e := by
    intro e
    unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.percentage
      RoFiscal.L2.CitIntlPillar2_SpecA.pillar2TopUpPct
    rw [h15]
    change max (0 : Rat) (RoFiscal.L2.CitIntlPillar2_SpecA.pillar2MinEtrRat - e) = _
    grind
  have hExc : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.excessProfit income sbie =
      RoFiscal.L2.CitIntlPillar2_SpecA.pillar2ExcessProfit income sbie := by
    unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.excessProfit
      RoFiscal.L2.CitIntlPillar2_SpecA.pillar2ExcessProfit
    change max (0 : Rat) (income - sbie) = _
    grind
  refine ⟨hEtr, hPct _, hExc, ?_⟩
  unfold RoFiscal.L2.CitIntlPillar2_SpecB_Astra.grossTopUp
    RoFiscal.L2.CitIntlPillar2_SpecA.maxRat
  rw [hEtr]
  dsimp only
  rw [hPct, hExc]
  change max (0 : Rat) _ = if (0 : Rat) ≤ _ then _ else 0
  grind

/-- E18 (`Legea 431/2023 Art. 36(9)` & `Art. 16(5)`): Universal Transitional CbCR simplified ETR hurdle
    (`15%/16%/17%`) and 50/50 UTPR allocation weight equivalence for all positive denominators. -/
theorem equiv_E18_pillar2_cbcr_rates_and_utpr_weight (fyStartYear : Nat)
    (re te ra ta : Nat) (hte : 0 < te) (hta : 0 < ta) :
    RoFiscal.L2.CitIntlPillar2_SpecA.cbcrTransitionalRate fyStartYear =
      (if fyStartYear < 2025 then (15 / 100 : Rat)
       else if fyStartYear == 2025 then (16 / 100 : Rat)
       else (17 / 100 : Rat)) ∧
    RoFiscal.L2.CitIntlPillar2_SpecA.utprAllocationPct re te ra ta false =
      RoFiscal.L2.CitIntlPillar2_SpecB_Astra.utprWeight (re : Rat) (te : Rat) (ra : Rat) (ta : Rat) := by
  constructor
  · rfl
  · have hte0 : (te == 0) = false := beq_false_of_ne (by omega)
    have hta0 : (ta == 0) = false := beq_false_of_ne (by omega)
    simp [RoFiscal.L2.CitIntlPillar2_SpecA.utprAllocationPct,
          RoFiscal.L2.CitIntlPillar2_SpecB_Astra.utprWeight, hte0, hta0]

/-- E19 (`Provenance`): Both blind specs independently pinned the EXACT SAME 84 Fiscal Code `Cite`
    digests (`14 T01 + 70 T02`) and the exact same `legea_431_2023_pillar2` doc `277951` SHA-256 pins! -/
theorem equiv_E19_pillar2_provenance_pins_identical :
    RoFiscal.L2.CitIntlPillar2_SpecA.citesT01.length = 14 ∧
    RoFiscal.L2.CitIntlPillar2_SpecA.citesT02.length = 70 ∧
    (RoFiscal.L2.CitIntlPillar2_SpecB_Astra.laneTitle1.length +
     RoFiscal.L2.CitIntlPillar2_SpecB_Astra.supportTitle1.length) = 14 ∧
    (RoFiscal.L2.CitIntlPillar2_SpecB_Astra.laneTitle2.length +
     RoFiscal.L2.CitIntlPillar2_SpecB_Astra.supportTitle2.length) = 70 ∧
    RoFiscal.L2.CitIntlPillar2_SpecA.citesT01.all
      (fun c => (RoFiscal.L2.CitIntlPillar2_SpecB_Astra.laneTitle1 ++
                 RoFiscal.L2.CitIntlPillar2_SpecB_Astra.supportTitle1).contains c) = true ∧
    RoFiscal.L2.CitIntlPillar2_SpecA.citesT02.all
      (fun c => (RoFiscal.L2.CitIntlPillar2_SpecB_Astra.laneTitle2 ++
                 RoFiscal.L2.CitIntlPillar2_SpecB_Astra.supportTitle2).contains c) = true := by
  decide +kernel

/-!
## 2. Adjudicated Divergences (`Div 1..17`) with Kernel-Verified Separating Witnesses

Every divergence between SpecA and SpecB is separated by a concrete kernel-checked witness (`decide +kernel`)
and adjudicated strictly against the verbatim consolidated statutory texts (`fiscal_code_official.json`
2026-12-10 snapshot & `Legea nr. 431/2023` incl. `OG nr. 21/2025`).
-/

/-- **Div 1 (`Art. 42^2 pct. 1–2`) — Fiscal Group Topology, Parent/PE Anchor Exemption & PE Barred as Responsible Legal Person**:
    - **SpecA** tests `ownershipBps ≥ 7500` uniformly on ALL members and permits ANY member (including a PE) to be
      `isResponsibleLegalPerson`.
    - **SpecB** enforces the 4 statutory routes (`Art. 42^2 pct. 1 (i)-(iv)`), exempts `.parent`/`.designatedPE`
      anchors from holding shares in themselves, tests `max(participationPct, votesPct) ≥ 75`, and bars a
      `.designatedPE` from serving as responsible legal person (`Art. 42^2 pct. 2`: `"persoana juridică română/
      cu sediul social în România înființată potrivit legislației europene"`).
    - **Adjudication**: **SpecB wins.** Gold adopts SpecB's 4-route topology, alternative capital/votes `≥ 75%`,
      anchor exemption, and PE-as-responsible-person bar. -/
theorem div_01_fiscal_group_topology_and_pe_responsible :
    let fy := calendarFY 2025
    let subA : RoFiscal.L2.CitIntlPillar2_SpecA.GroupMemberEligibility :=
      ⟨1, 10000, 400, true, .quarterly, fy, false, false, false, false, false⟩
    let peA : RoFiscal.L2.CitIntlPillar2_SpecA.GroupMemberEligibility :=
      ⟨2, 10000, 400, true, .quarterly, fy, false, false, false, false, true⟩
    let appA : RoFiscal.L2.CitIntlPillar2_SpecA.FiscalGroupApplication :=
      ⟨.foreignParentSubAndRoPE, true, 65, 5, false, [subA, peA]⟩
    let subB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Member :=
      ⟨1, .subsidiary, true, some ⟨99, 100, 100, ⟨2025, 1, 1⟩⟩, true, 1, 1, false, false, false, false⟩
    let peB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Member :=
      ⟨2, .designatedPE, true, none, true, 1, 1, false, false, false, false⟩
    let appB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Election :=
      ⟨.foreignCompanyWithPE, 99, true, 2, true, false, ⟨2025, 10, 28⟩, fy, ⟨2026, 1, 1⟩, [subB, peB]⟩
    RoFiscal.L2.CitIntlPillar2_SpecA.fiscalGroupEligible appA = true ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.electGroup appB = .value false := by
  decide +kernel

/-- **Div 2 (`Art. 42^3(1),(2)(a)`) — Calendar 1-Year Prior Holding on Leap Years, Joint Signature & Missing Holding Evidence**:
    - **SpecA** uses `365 ≤ continuousHoldingDaysBeforeStart`, so holding from `2024-01-02` to `2025-01-01`
      (`365` days in leap year 2024) passes SpecA despite being strictly less than 1 uninterrupted calendar year!
      SpecA also lacks `Option Holding` blocking and `signedJointApplication`.
    - **SpecB** tests exact civil-date 12-month continuity `(continuousFrom.monthsLater 12).serial ≤ nextFYStart.serial`,
      requires `signedJointApplication`, and blocks (`.missing [.historicalText 4202 1]`) when holding evidence is `none`.
    - **Adjudication**: **SpecB wins** (`Art. 42^3(2)(a)`: `"o perioadă neîntreruptă de un an"`). -/
theorem div_02_fiscal_group_leap_year_holding_and_missing_evidence :
    let fy2024 := calendarFY 2024
    let daysHeld : Nat := (ymd 2025 1 1 - ymd 2024 1 2).toNat
    let pA : RoFiscal.L2.CitIntlPillar2_SpecA.GroupMemberEligibility :=
      ⟨1, 10000, daysHeld, true, .quarterly, fy2024, false, false, false, false, true⟩
    let sA : RoFiscal.L2.CitIntlPillar2_SpecA.GroupMemberEligibility :=
      ⟨2, 8000, daysHeld, true, .quarterly, fy2024, false, false, false, false, false⟩
    let pB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Member :=
      ⟨1, .parent, true, none, true, 1, 1, false, false, false, false⟩
    let sB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Member :=
      ⟨2, .subsidiary, true, some ⟨1, 80, 80, ⟨2024, 1, 2⟩⟩, true, 1, 1, false, false, false, false⟩
    let sBMissing : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Member :=
      { sB with holding := none }
    daysHeld = 365 ∧
    RoFiscal.L2.CitIntlPillar2_SpecA.fiscalGroupEligible ⟨.roParentAndSubs, false, 65, 5, false, [pA, sA]⟩ = true ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.electGroup
      ⟨.domesticParent, 1, true, 1, true, false, ⟨2024, 10, 28⟩, fy2024, ⟨2025, 1, 1⟩, [pB, sB]⟩ = .value false ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.electGroup
      ⟨.domesticParent, 1, true, 1, true, false, ⟨2024, 10, 28⟩, fy2024, ⟨2025, 1, 1⟩, [pB, sBMissing]⟩ =
      .blocked (.missing [.historicalText 4202 1]) := by
  decide +kernel

/-- **Div 3 (`Art. 31(1),(7),(8)` & `Art. 42^7(1),(2^1)`) — Multi-Vintage FIFO Loss Ledger & Exact `Rat` 70% Cap vs Truncated `Nat` Floor**:
    - **SpecA** aggregates losses into a single `Nat` and floors `(profit * 70) / 100` in integer bani.
    - **SpecB** maintains vintage-tagged `List Loss` sorted ascending (`"în ordinea înregistrării acestora"`),
      filters expired vintages (`origin < 2024 ? 7 : 5`), and computes exact `Rat` 70% recovery + closing ledger.
    - **Adjudication**: **SpecB wins.** Gold uses exact `Rat` multi-vintage FIFO ledgers. -/
theorem div_03_fifo_loss_ledger_and_exact_70pct :
    (RoFiscal.L2.CitIntlPillar2_SpecA.applyArt31LossOffset 105 100).2 = 73 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.recover 2026 105 [⟨2024, 50⟩, ⟨2021, 40⟩] =
      .value ⟨(147 : Rat) / 2, [⟨2024, (33 : Rat) / 2⟩]⟩ := by
  decide +kernel

/-- **Div 4 (`Art. 42^4(3)` & `Art. 42^8(1)-(5)`) — Early-Exit Scope (`remaining < 2`), Retained Share `≥ 75%`, Signed Difference, Tax Inspection & Mid-Year Reorg**:
    - **SpecA** captures `Art. 42^8(4)` mandatory tax inspection and `Art. 42^4(3)` mid-year reorganization timing,
      BOTH omitted by SpecB; BUT SpecA misclassifies sale with `remBps ≥ 7500` as triggering clawback, ignores
      `remaining < 2` (`Art. 42^8(2)`), and truncates signed clawback decreases via `Nat` subtraction.
    - **SpecB** correctly distinguishes `p ≥ 75` (no exit), `p < 25` (safe harbour), `25 ≤ p < 75` (clawback),
      `remaining ≥ 2` vs `< 2`, and signed `correctiveDifference`, BUT omits `Art. 42^8(4)` tax inspection and
      `Art. 42^4(3)` mid-year timing.
    - **Adjudication**: **Synthesis!** Gold combines SpecB's reassessment scope, `≥ 75%` no-exit rule, and signed
      corrective difference with SpecA's `Art. 42^8(4)` mandatory inspection and `Art. 42^4(3)` mid-year timing. -/
theorem div_04_fiscal_group_exit_synthesis :
    (RoFiscal.L2.CitIntlPillar2_SpecA.evaluateFiscalGroupExit 3 (.shareSaleBelow25Pct 8000) 500 300).triggersClawback = true ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.exitEffect 3 2 (.sale 80) = .value ⟨.none, false, false⟩ ∧
    (RoFiscal.L2.CitIntlPillar2_SpecA.evaluateFiscalGroupExit 3 (.shareSaleBelow25Pct 2000) 500 300).requiresTaxInspection = true ∧
    (RoFiscal.L2.CitIntlPillar2_SpecA.evaluateFiscalGroupExit 3 .conditionBreachBefore5Years 300 500).clawbackCitDiffBani = 0 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.correctiveDifference 300 500 = -200 := by
  decide +kernel

/-- **Div 5 (`Art. 38(1)(b)` & `Art. 23 lit. i)`) — Non-Resident Share Sale Missing Treaty Taxing-Right Blocking**:
    - **SpecA** requires a concrete `Bool` `dttGrantsRoTaxingRight` and cannot represent an unknown treaty allocation.
    - **SpecB** separates `art23i` from cases `1–3` (`treatyResidenceProved`, `applicableTreaty`, `romaniaMayTax : Option Bool`)
      and returns `.blocked (.missing [.historicalText 38 1])` when the treaty taxing right is not supplied.
    - **Adjudication**: **SpecB wins.** Gold uses `Option Bool` and blocks honestly when treaty taxing right is missing. -/
theorem div_05_art38_share_sale_missing_treaty_right :
    RoFiscal.L2.CitIntlPillar2_SpecA.art38TaxableInRomania (.roShareSale false true false) = false ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.taxableArt38 (.shares false true true none) =
      .blocked (.missing [.historicalText 38 1]) := by
  decide +kernel

/-- **Div 6 (`Art. 39(3)-(7)`) — Foreign Tax Credit Missing Payment Proof, Year Match, EU/EEA Conditions & Exempt PE Surplus**:
    - **SpecA** lacks `Option Bool` for unknown payment proof and lacks `paidFY == year` check (`Art. 39(6)`);
      HOWEVER SpecA rightly sets `excessUnrelievedTaxBani = 0` and floors `exemptForeignPeProfitBani` at `0`
      for `Art. 39(7)` exempt foreign PEs (whereas SpecB includes exempt-PE tax inside `foreignTaxUnused` and
      allows negative `exemptPEProfit` on a loss-making exempt PE!).
    - **SpecB** enforces `paymentDocument : Option Bool` (`.blocked` when `none`), `paidFY == year`, and explicit
      `bothEEASourceAndResidence && doubleTaxed && exchangeInstrumentIfNeeded` (`Art. 39(3)-(5)`).
    - **Adjudication**: **Synthesis!** Gold takes SpecB's `Option Bool` proof blocking, `paidFY == year`, and
      EU/EEA checks, plus SpecA's non-negative `Art. 39(7)` exempt PE profit and clean separation of exempt-PE tax
      from unrelieved credit-basket tax. -/
theorem div_06_art39_ftc_missing_proof_and_exempt_pe :
    let exemptLossA : RoFiscal.L2.CitIntlPillar2_SpecA.ForeignCountryIncome :=
      ⟨"FR", true, .exemptionMethod, false, false, true, -500, 100⟩
    let exemptLossB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.ForeignBucket :=
      ⟨1, 1, .exemptTreatyPE, -500, 100, 2026, some true⟩
    let missingProofB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.ForeignBucket :=
      ⟨1, 1, .treatyCredit, 1000, 100, 2026, none⟩
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.foreignCredits 2026 500 [missingProofB] false =
      .blocked (.missing [.historicalText 39 6]) ∧
    (RoFiscal.L2.CitIntlPillar2_SpecA.computeCountryForeignTaxCredit exemptLossA).exemptForeignPeProfitBani = 0 ∧
    (RoFiscal.L2.CitIntlPillar2_SpecA.computeCountryForeignTaxCredit exemptLossA).excessUnrelievedTaxBani = 0 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.foreignCredits 2026 500 [exemptLossB] false =
      .value ⟨0, 100, -500⟩ := by
  decide +kernel

/-- **Div 7 (`Art. 36(4)` & `Art. 37(1)-(4)`) — Designated PE Validation & 3-Way Pending-at-Year-End Deferral**:
    - **SpecA** sums PE lists without validating `ownerId`, `Nodup`, or `designated` membership, and reduces
      `Art. 36(4)` to a single boolean `peDurationExceeded`.
    - **SpecB** rejects cross-owner or missing-designated PE lists (`.blocked (.conflict 3602 3701)`) and models
      the 3-way `Art. 36(4)` deferral (`pendingAtYearEnd → awaitNextYear`, `durationNotExceeded → outsidePE`,
      `exceeded → assessFromStart`).
    - **Adjudication**: **SpecB wins.** Gold validates PE ownership/designated-site integrity and exposes both
      exact threshold comparison and 3-way `Art. 36(4)` deferral. -/
theorem div_07_designated_pe_validation_and_deferral :
    let pe1A : RoFiscal.L2.CitIntlPillar2_SpecA.RoPeInput := ⟨1, 1000, 200, 0, 0, 8, none⟩
    let pe2A : RoFiscal.L2.CitIntlPillar2_SpecA.RoPeInput := ⟨2, 1000, 200, 0, 0, 8, none⟩
    let pe1B : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.PE := ⟨10, 1, 1000, 200, 0⟩
    let pe2B : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.PE := ⟨20, 2, 1000, 200, 0⟩
    RoFiscal.L2.CitIntlPillar2_SpecA.designatedPeAggregatedResultBani [pe1A, pe2A] = 1600 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.romanianPE 10 1 [pe1B, pe2B] 0 =
      .blocked (.conflict 3602 3701) ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.delayedPE .pendingAtYearEnd 10 1 [pe1B] 0 =
      .value .awaitNextYear := by
  decide +kernel

/-- **Div 8 (`Art. 22(1),(1^1),(2),(9)`) — `Art. 22(9)` Enforcement, Prior-Exemption Deduction & `Art. 22(1^1)` Dual Education**:
    - **SpecA** bundles `dualVocationalEducation` (`Art. 22(1^1)`) into `Art. 22(1)` assets, omits subtracting
      `priorExemptionUsed` from cumulative CIT due, and does not enforce `Art. 22(9)` depreciation restrictions
      inside `computeArt22Exemption`.
    - **SpecB** enforces `Art. 22(9)` directly inside `reinvest` (blocking `.conflict 22 9` on forbidden
      accelerated/super-accelerated depreciation) and deducts `priorExemptionUsed`, BUT omits an evaluator for
      `Art. 22(1^1)` dual education and omits `Art. 22(9)(a)-(b)` 2026 modified-FY transition rules.
    - **Adjudication**: **Synthesis!** Gold enforces `Art. 22(9)` (incl. `lit. a)-b)` 2026 modified FY) and
      `priorExemptionUsed` in `evalArt22ReinvestedProfit`, PLUS adds a dedicated `evalArt22DualEducation` evaluator. -/
theorem div_08_art22_depreciation_conflict_and_prior_exemption :
    let inpA : RoFiscal.L2.CitIntlPillar2_SpecA.ReinvestedProfitInput :=
      ⟨.techEquipmentSubgroup21, true, true, true, 10000, 20000, 0, 3200, 20000, 100000, 0, 2026⟩
    let inpB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Investment :=
      ⟨.technological2_1, true, true, true, 10000, 20000, 0, 3200, 0, .superaccelerated, true⟩
    (RoFiscal.L2.CitIntlPillar2_SpecA.computeArt22Exemption inpA).citExemptionBani = 1600 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.reinvest inpB = .blocked (.conflict 22 9) := by
  decide +kernel

/-- **Div 9 (`Art. 22(5),(8)` & `Art. 26(1)(a)`) — Exact `Rat` Qualifying Base & Retention Half-Life vs `Nat` Integer Floor**:
    - **SpecA** floors `exemptedProfitBase = (citExemption * 100) / 16` and `requiredRetentionMonthsArt22 = life / 2`
      in `Nat` (so `15` months floors to `7` instead of `7.5`).
    - **SpecB** computes exact `Rat` `qualifyingBase = tax / (16/100)`, exact `Rat` `min(life/2, 60)`,
      and `Art. 26(1)(a)` `legalReserveCeiling` on `bookProfit + CIT`, while SpecA retains `Art. 22(8)` procedural
      flags (`requiresCpfAccessories`, `requiresRectifyingReturn`).
    - **Adjudication**: **Synthesis!** Gold uses exact `Rat` for qualifying base, `Art. 26(1)(a)` legal reserve
      ceiling, and `Art. 22(8)` retention half-life, while preserving `Art. 22(8)` procedural flags. -/
theorem div_09_art22_exact_rat_base_and_retention :
    (RoFiscal.L2.CitIntlPillar2_SpecA.evaluateArt22RetentionClawback 15 7 .none 100).triggersClawback = false ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.art22Recapture 15 7 100 .ordinary = .value 100 := by
  decide +kernel

/-- **Div 10 (`Art. 7 pct. 26` & `Art. 11(1)-(4)`) — Separate Capital/Votes %, Missing Benchmark Blocking & Buyer-Side Adjustment**:
    - **SpecA** merges capital % and voting rights % into one `Nat` and requires a non-optional benchmark, BUT
      supports BOTH seller-side and buyer-side (`observed - median`) adjustments, 6 statutory methods (`lit. a)-f)`),
      `economicDoubleTaxationRisk`, and `Art. 11(1)-(3)` `Verdict.ask (.artificialTransaction txnId)`.
    - **SpecB** separates `participationPct` and `votePct` (`max ≥ 25`, `0..100` validated), blocks on missing
      benchmark (`Option Benchmark`), and returns `Option Rat := none` when no corresponding decision exists,
      BUT only models seller-side orientation (`median - observed`).
    - **Adjudication**: **Synthesis!** Gold integrates SpecB's `Interest` + `Option Benchmark` + `Option Rat`
      corresponding delta with SpecA's buyer/seller side, 6 TP methods, double-taxation risk flag, and
      `Art. 11(1)-(3)` `Verdict.ask`. -/
theorem div_10_tp_votes_missing_benchmark_and_buyer_side :
    let affB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Affiliation :=
      ⟨false, ⟨10, 30, false⟩, ⟨0, 0, false⟩, ⟨0, 0, false⟩⟩
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.affiliated affB = .value true ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.transferPrice affB 80 .adjustOutsideRange none false =
      .blocked (.missing [.historicalText 11 4]) ∧
    let benchA : RoFiscal.L2.CitIntlPillar2_SpecA.IqrBenchmark := ⟨100, 120, 140, by omega⟩
    let buyerA : RoFiscal.L2.CitIntlPillar2_SpecA.TpAdjustmentInput :=
      ⟨.legalEntityAndLegalEntity 5000 false, .cup, 160, benchA, true, false, true, false⟩
    (RoFiscal.L2.CitIntlPillar2_SpecA.computeTransferPricingAdjustment buyerA).primaryTaxBaseAdjBani = 40 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.transferPrice affB 160 .adjustOutsideRange
      (some ⟨100, 120, 140⟩) true = .value ⟨-40, some 40⟩ := by
  decide +kernel

/-- **Div 11 (`Legea 431/2023 Art. 2(2)-(5)`) — 12-Month Leap FY Threshold, 4-Decimal Pro-Rata Rounding & Elect-In Excluded Entities**:
    - Verbatim `Art. 2(2)`: adjustment applies ONLY to periods longer/shorter than 12 months, multiplying `750,000,000`
      by `days / 365` **rounded to 4 decimal places**. A 12-month leap FY (366 days) keeps `750,000,000 EUR`.
    - **SpecA** multiplies unrounded `fyDays / 365` even for 12-month leap FYs (`366` days -> `752.05M`), omits
      4-decimal rounding (`182/365 -> 0.4986 * 750M = 373,950,000` vs SpecA's `373,972,602.74`), omits `Art. 2(3)`
      December ECB average FX rate, and omits `Art. 2(4)-(5)` 95%/85% elect-in distinction.
    - **SpecB** faithfully implements all 4 statutory rules!
    - **Adjudication**: **SpecB wins 100%.** -/
theorem div_11_pillar2_scope_leap_fy_and_4dec_rounding :
    let leapA : RoFiscal.L2.CitIntlPillar2_SpecA.PriorFyRevenueEur := ⟨2024, 750000000, 366, by omega⟩
    let leapB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.PriorFY := ⟨true, 366, 750000000⟩
    let shortA : RoFiscal.L2.CitIntlPillar2_SpecA.PriorFyRevenueEur := ⟨2024, 373950000, 182, by omega⟩
    let shortB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.PriorFY := ⟨false, 182, 373950000⟩
    RoFiscal.L2.CitIntlPillar2_SpecA.priorFyMeetsPillar2Threshold leapA = false ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.scopeThreshold leapB = 750000000 ∧
    RoFiscal.L2.CitIntlPillar2_SpecA.priorFyMeetsPillar2Threshold shortA = false ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.scopeThreshold shortB = 373950000 := by
  decide +kernel

/-- **Div 12 (`Legea 431/2023 Art. 52(1)-(2)` & `Art. 32(6)`) — `Art. 52` `"care începe la data de 31 decembrie"` Ambiguity & Opening/Closing Asset Average**:
    - Verbatim `Art. 52(1)-(2)` states `"pentru fiecare exercițiu financiar care începe la data de 31 decembrie, din anii
      calendaristici următori"`. And `Art. 32(6)` defines carrying value as the average of opening and closing values.
    - **SpecA** silently indexes by calendar year without flagging the statutory date ambiguity and takes a single asset scalar.
    - **SpecB** returns `.blocked (.disputed 5201)` for non-Dec-31 starts in 2024–2032 unless an explicit `Art52Reading`
      (`.literalDecember31` vs `.annualRow`) is provided, and averages `(opening + closing) / 2` per `Art. 32(6)`.
    - **Adjudication**: **SpecB wins.** Gold preserves explicit `Art52Reading` dispute handling and opening/closing averaging. -/
theorem div_12_pillar2_art52_date_ambiguity :
    RoFiscal.L2.CitIntlPillar2_SpecA.computeSbieEur 2026 false 100 100 = (168 : Rat) / 10 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.substanceExclusion ⟨2026, 1, 1⟩ none false ⟨100, 100, 100⟩ =
      .blocked (.disputed 5201) ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.substanceExclusion ⟨2026, 1, 1⟩ (some .annualRow) false ⟨100, 100, 100⟩ =
      .value ((168 : Rat) / 10) ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.substanceExclusion ⟨2026, 1, 1⟩ (some .literalDecember31) false ⟨100, 100, 100⟩ =
      .value 10 := by
  decide +kernel

/-- **Div 13 (`Legea 431/2023 Art. 30(1)`) — `effectiveRate` Undefined (`Option Rat := none`) When Net Qualifying Income `≤ 0`**:
    - Verbatim `Art. 30(1)`: `"cu condiția să existe un profit net calificat în jurisdicție"`.
    - **SpecA** returns `0` (`Rat`) when `netQualifyingIncome ≤ 0`, conflating "no net qualifying income" with `0%` ETR.
    - **SpecB** returns `effectiveRate = none`, cleanly separating non-positive income from a `0%` ETR.
    - **Adjudication**: **SpecB wins.** Gold types `effectiveTaxRate` as `Option Rat`. -/
theorem div_13_pillar2_etr_undefined_on_loss :
    RoFiscal.L2.CitIntlPillar2_SpecA.jurisdictionalEtr 100 (-500) = 0 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.effectiveRate ⟨100, -500, 0, 0⟩ = none := by
  decide +kernel

/-- **Div 14 (`Legea 431/2023 Arts. 17(3),(5),(6) & 18(2),(5),(7)`) — Separate QDMTT Pool, `Art. 17(5)` `Art. 33` Exception & `Art. 17(6)` 4-Year Reversal**:
    - **SpecA** forces `qdmtt = grossTopUp` from the same pool, zeroes `residualAfterQdmtt` unconditionally under
      QDMTT Safe Harbour (missing `Art. 17(5)`'s express carve-out for uncollected `Art. 33` additional top-up tax!),
      and omits `Art. 17(3)` local-GAAP basis, `Art. 18(2)` transparent/investment exclusion, and `Art. 17(6)` 4-year reversal.
    - **SpecB** keeps domestic QDMTT pool separate, preserves `uncollectedAdditionalArt33` under QDMTT Safe Harbour
      (`Art. 17(5)`), and models `Art. 17(3)`, `Art. 18(2)`, and `Art. 17(6)`.
    - **Adjudication**: **SpecB wins.** -/
theorem div_14_pillar2_qdmtt_safeharbour_art33_and_reversal :
    let noDm : RoFiscal.L2.CitIntlPillar2_SpecA.Pillar2DeMinimisInput := ⟨false, false, 3, 50000000, 10000000⟩
    let noCbcr : RoFiscal.L2.CitIntlPillar2_SpecA.TransitionalCbcrInput :=
      ⟨false, false, ymd 2026 1 1, ymd 2026 12 31, 2026, 2026, false, false, 50000000, 10000000, 1000000, 0, 0⟩
    let inpA : RoFiscal.L2.CitIntlPillar2_SpecA.Pillar2JurisdictionInput :=
      ⟨2026, true, 1000, 100, 0, 0, 250, noDm, noCbcr, true, true, true, 1, 0, 10, 10, 10, 10, false⟩
    let jB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Jurisdiction := ⟨100, 1000, 0, 250⟩
    (RoFiscal.L2.CitIntlPillar2_SpecA.computePillar2Waterfall inpA).residualAfterQdmttEur = 0 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.chargeOrder ⟨2026, 1, 1⟩ jB 50 true 250 1 false true =
      .value ⟨50, 250, 0, 0⟩ := by
  decide +kernel

/-- **Div 15 (`Legea 431/2023 Arts. 8–16, 36(24), 53, 57(2)`) — `Art. 16(3)` UPE-IIR UTPR Elimination, `Art. 57(2)` UTPR Start Gate, `Art. 16(8)-(9)` Multi-Jurisdiction UTPR & `Art. 36(24)`/`Art. 53` Exclusions**:
    - **SpecA** sweeps minority residual into UTPR even when `Art. 16(3)` applies (all UPE interest under qualified IIR),
      does not gate UTPR on `start ≥ 2024-12-31` (`Art. 57(2)`), silently returns `0` on zero UTPR denominators, and
      omits `Art. 16(9)` all-suspended restoration; HOWEVER SpecA models `Art. 36(24)` Transitional UTPR Safe Harbour
      and `Art. 53` Initial Phase Exclusion (`≤ 6` jurisdictions, `≤ EUR 50M`), both omitted by SpecB!
    - **SpecB** enforces `Art. 16(3)`, `Art. 57(2)`, `Art. 16(8)-(9)`, and `Arts. 8–15` parent-tier IIR/UTPR rules,
      and blocks `.disputed 1605` on zero UTPR denominators.
    - **Adjudication**: **Synthesis!** Gold takes all of SpecB's `Arts. 8–16` + `Art. 57(2)` rules AND SpecA's
      `Art. 36(24)` Transitional UTPR Safe Harbour + `Art. 53` Initial Phase Exclusion (incl. `OG 21/2025` `Art. 53(3^1)`). -/
theorem div_15_pillar2_utpr_art16_3_and_art57_2 :
    let noDm : RoFiscal.L2.CitIntlPillar2_SpecA.Pillar2DeMinimisInput := ⟨false, false, 3, 50000000, 10000000⟩
    let noCbcr : RoFiscal.L2.CitIntlPillar2_SpecA.TransitionalCbcrInput :=
      ⟨false, false, ymd 2024 1 1, ymd 2024 12 31, 2024, 2024, false, false, 50000000, 10000000, 1000000, 0, 0⟩
    let inpA : RoFiscal.L2.CitIntlPillar2_SpecA.Pillar2JurisdictionInput :=
      ⟨2024, true, 1000, 100, 0, 0, 0, noDm, noCbcr, false, false, true, (3 : Rat) / 4, 0, 10, 10, 10, 10, false⟩
    let jB : RoFiscal.L2.CitIntlPillar2_SpecB_Astra.Jurisdiction := ⟨100, 1000, 0, 0⟩
    (RoFiscal.L2.CitIntlPillar2_SpecA.computePillar2Waterfall inpA).residualForUtprEur = (25 : Rat) / 2 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.chargeOrder ⟨2026, 1, 1⟩ jB 0 false 0 ((3 : Rat) / 4) true true =
      .value ⟨0, (75 : Rat) / 2, 0, (25 : Rat) / 2⟩ ∧
    RoFiscal.L2.CitIntlPillar2_SpecA.qualifiesTransitionalUtprSafeHarbour 20 12 (ymd 2025 1 1) (ymd 2025 12 31) = true ∧
    RoFiscal.L2.CitIntlPillar2_SpecA.qualifiesPillar2InitialPhaseExclusion 1 6 50000000 = true := by
  decide +kernel

/-- **Div 16 (`Legea 431/2023 Arts. 34(2) & 36(10),(11)`) — De Minimis Unknown vs Absent Prior Years & CbCR Lower-Bound Date / Missing SBIE Disclosure**:
    - **SpecA** cannot distinguish an `unknown` prior year from an `absent` prior year in `Art. 34(2)`, does not
      check `start ≥ 2023-12-31` in `inCbcrTransitionWindow`, and has no `Option Rat` blocking for `Art. 36(10)`
      SBIE disclosure when routine-profits test is reached.
    - **SpecB** distinguishes `PriorStatus.absent` vs `.unknown` (`.blocked (.missing [.historicalText 34 2])`),
      enforces `2023-12-31 ≤ start ≤ 2026-12-31` & `start ≤ stop ≤ 2028-06-30`, and short-circuits de minimis /
      simplified ETR before requesting `substanceWithDisclosures : Option Rat`.
    - **Adjudication**: **SpecB wins.** -/
theorem div_16_pillar2_deminimis_and_cbcr_boundaries :
    RoFiscal.L2.CitIntlPillar2_SpecA.inCbcrTransitionWindow (ymd 2023 1 1) (ymd 2023 12 31) = true ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.cbcr
      ⟨⟨2023, 1, 1⟩, ⟨2023, 12, 31⟩, true, true, false, false, 5000000, 500000, 100000, some 0⟩ = .value false ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.deMinimis true true ⟨5000000, 500000⟩ .unknown .absent =
      .blocked (.missing [.historicalText 34 2]) ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.cbcr
      ⟨⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, true, true, false, false, 20000000, 5000000, 500000, none⟩ =
      .blocked (.missing [.historicalText 36 10]) := by
  decide +kernel

/-- **Div 17 (`Legea 431/2023 Arts. 48(7)-(10), 53(5), 55`) — Filing Track Separation (`Art. 51` Transition vs `Art. 48(9)-(10)` First Application) & Non-Month-End Closing Dates**:
    - **SpecA** conflates `Art. 55` transition year (`art51Transition`) with `Art. 48(9)-(10)` first application
      (`firstApplication`) into one boolean, and always snaps `pillar2DeadlineDay` to month-end (`daysInMonth`)
      even for mid-month FY closings (e.g. `2025-06-15 + 15m` snapped to `2026-09-30` instead of `2026-09-15`).
    - **SpecB** separates all 3 `Art. 48/55` filing tracks (`informationAndTopUp`, `nationalTopUpAndArt49`,
      `singleDomesticFilerNotification`) and preserves day-of-month via `Civil.monthsLater` (clamped only on shorter
      months); SpecA additionally records `Art. 53(5)`'s 10-month initial-phase notification deadline from FY start.
    - **Adjudication**: **Synthesis!** Gold takes SpecB's 3-track `Art. 48/55` calendar deadlines AND adds an explicit
      `evalInitialPhaseNotificationDeadline` (`Art. 53(5)`, 10 months from FY start). -/
theorem div_17_pillar2_filing_deadlines_and_midmonth :
    RoFiscal.L2.CitIntlPillar2_SpecA.pillar2DeadlineDay 2025 6 false = ymd 2026 9 30 ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.filingDeadline ⟨2025, 6, 15⟩ .informationAndTopUp false false =
      .value ⟨2026, 9, 15⟩ ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.filingDeadline ⟨2025, 12, 31⟩ .nationalTopUpAndArt49 false true =
      .value ⟨2027, 6, 30⟩ ∧
    RoFiscal.L2.CitIntlPillar2_SpecB_Astra.filingDeadline ⟨2025, 12, 31⟩ .informationAndTopUp false true =
      .value ⟨2027, 3, 31⟩ := by
  decide +kernel

end RoFiscal.L2.CitIntlPillar2_Equiv
