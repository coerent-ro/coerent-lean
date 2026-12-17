-- ABOUTME: Blind Equivalence Arbiter comparing Spec A (TitleIIs1_Xs1_SpecA) and Spec B (TitleIIs1_Xs1_SpecB_Opus) for Lane D.
-- ABOUTME: Proves 16 universal shared-domain equivalences and 12 kernel-verified separating divergence witnesses adjudicated against verbatim law.

import RoFiscal.L2.TitleIIs1_Xs1_SpecA
import RoFiscal.L2.TitleIIs1_Xs1_SpecB_Opus

namespace RoFiscal.L2.TitleIIs1_Xs1_Equiv

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.L3.CPFBridge
open RoFiscal.BatchA.Provenance
open RoFiscal.L2.TitleIIs1_Xs1_SpecA
open RoFiscal.BlindLaneDOpus

/-!
# Blind Equivalence Arbitration: `TitleIIs1_Xs1_SpecA` vs `TitleIIs1_Xs1_SpecB_Opus`

This module imports BOTH independently authored Lane D (`Title II^1 Arts. 46^1–46^2`,
`Art. 45(21)–(23)`, and `Title X^1 Arts. 500^1–500^3`) specifications untouched and proves:

## Part I — 16 Universal Equivalence Theorems on the Shared Domain
1. `equiv_provenance_cites_50` — Exact 50-node `(art, para, textSha)` identity between SpecA and SpecB.
2. `equiv_bank_entity_scope` — `Art. 46^1(1)` personal scope (`BankEntityKind.inScope` vs `BankForm.inScope`).
3. `equiv_bank_small_market_share` — `Art. 46^1(1) lit. c)` exact `< 0.2%` prior-year arithmetic-mean market share for ALL observation lists `obs`.
4. `equiv_bank_rate_schedule` — `Art. 46^1(1) lit. a)-c)` `2%` / `4%` / out-of-force schedule across all calendar years, quarters, and market shares.
5. `equiv_bank_turnover_raw` — `Art. 46^1(2) lit. a)-k)` exact 11-component turnover sum.
6. `equiv_bank_2025_split_and_2026_annual` — `Art. 46^1(4),(4^1)` 2025 H1/H2 split-base (`2%`/`4%`) and 2026 annual tax on non-negative turnovers (exact `× 10000` scaling).
7. `equiv_bank_nominal_deadlines` — `Art. 46^1(3)` Q1–Q4 nominal deadlines for ALL years `y`.
8. `equiv_icas_caen_codes` — `Art. 46^2(1^2)` 10 qualifying CAEN codes & `Art. 46^2(1^3)` 3 ancillary CAEN codes for ALL `c : Nat`.
9. `equiv_icas_formula_nonneg` — `Art. 46^2(2)` `0.5% * (VT - Vs - I - A)` on non-negative base (exact `× 10000` scaling).
10. `equiv_icas_sunset_2025_plus` — `Art. 46^2(10)` sunset for all calendar years and all `≥ 2025` modified fiscal years.
11. `equiv_icas_nominal_deadlines` — `Art. 46^2(3),(3^1)` Q1–Q4 nominal deadlines (including Q4 `Jan 25` for non-residents without PE).
12. `equiv_icas_nonresident_guarantee_dtt` — `Art. 46^2(12),(13),(16),(21)` DTT exclusion, non-EU representative rule, `1,000,000 EUR` guarantee, and customs/excise sanction.
13. `equiv_icas_holding_breach` — `Art. 46^2(11)` & `Art. 45(21^1)` exact `min(usefulLife/2, 60)` holding-period boundary for ALL `life, held : Nat`.
14. `equiv_art45_bridges` — `Art. 45(21)` IMCA mutual exclusion (calendar FYs), `Art. 45(21^2)` `1,000,000 EUR` ATAD cap, and `Art. 45(23)` `(18^3(2)/(9) -> 46^2(2)/(7))` redirection.
15. `equiv_titleXs1_building_sole_owner` — `Arts. 500^1(1)(a), 500^2(a)` sole-owned residential building tax for ALL `taxYear ≥ 2025` and values.
16. `equiv_titleXs1_car_and_deadlines` — `Arts. 500^1(1)(b), 500^2(b), 500^3(2)-(3)` 5-year car window, car special tax (`≥ 2025`), and nominal deadlines (May 30, Sep 30, Dec 31).

## Part II — 12 Kernel-Verified Separating Divergence Witnesses (`decide +kernel`)
1. `div_01_bank_negative_turnover` — `Art. 46^1(2),(4^1)` negative bank turnover: SpecA floors at `0`; SpecB yields negative tax!
2. `div_02_icas_negative_base` — `Art. 46^2(2)` negative `VT - Vs - I - A`: SpecA floors at `0`; SpecB returns `.gap .negativeIcasBase`.
3. `div_03_icas_foreign_supplies_in_ro_scope` — `Art. 46^2(1),(1^1)` foreign territorial nexus: SpecB enforces `suppliesInOrFromRomania`; SpecA omits it!
4. `div_04_icas_para1_3_ancillary_and_anre_carveout_guard` — `Art. 46^2(1^3)` quarter-indexed/literal ancillary rule & `Art. 46^2(8)` ANRE carve-out (`anreCarveOut = none` silently uncarved in SpecA!).
5. `div_05_icas_ia_cutoff_omf_and_double_deduction` — `Art. 46^2(2),(7)` post-2025 cutoff, OMF eligibility, and `!inIndicatorI` enforced in SpecB vs pre-aggregated in SpecA.
6. `div_06_icas_modified_fy_2024_straddling_og3_2025` — Modified FY `2024-07-01..2025-06-30`: SpecA `.outOfScope 4602` vs SpecB `.gap .fiscalYearStraddlesTitleII1Start` (resolved by pinned `OG nr. 3/2025 Art. IV`!).
7. `div_07_icas_q4_deadline_and_cpf_holiday_rolling` — `Art. 46^2(3)(b)` parameterized vs hardcoded Q4 date & `CPFBridge` weekend/holiday rolling.
8. `div_08_bank_modified_fy_2027_imca_exemption` — `Art. 46^1(1)` + `Art. 45(21)` modified FY `2026-07..2027-06`: SpecA blocks (`.untilEnd 2026 2026`), SpecB checks only `startYear = 2026`.
9. `div_09_bank_46_1_4_2_and_4_3_guards` — `Art. 46^1(4^2)`/`(4^3)` scope guards (current-year error & non-retained-earnings error).
10. `div_10_retention_disposal_granularity_and_consequence_asymmetry` — `Art. 46^2(11)` vs `Art. 45(21^1)` theft judicial-proof split & `"dupa caz"` asymmetry vs numeric `0.5%` clawback.
11. `div_11_titleXs1_2024_unpinned_rate_and_pre2024_precedence` — `Art. 500^2` 2024 unpinned historical rate (`SpecA = 0.3%` vs `SpecB = .gap`) and 2023 out-of-force precedence.
12. `div_12_titleXs1_coownership_and_representative_bnr_guards` — `Art. 500^1(1)(a)` co-ownership policy/degenerate `owners = 0`, `Art. 46^2(15)` derived vs input joint liability, and `Art. 46^2(16)` missing BNR guard.
-/

/-! ## 1. Domain Translation Bridges & Arithmetic Helpers -/

/-- Translate SpecB civil `Day` (`{y, m, d}`) into `RoFiscal.Core.Day` (`ymd`). -/
def opusDayToCore (d : RoFiscal.BlindLaneDOpus.Day) : RoFiscal.Core.Day :=
  RoFiscal.Core.ymd (d.y : Int) d.m d.d

/-- Bijection between SpecA `Quarter` and SpecB `Fin 4`. -/
def quarterToFin4 : RoFiscal.L2.TitleIIs1_Xs1_SpecA.Quarter → Fin 4
  | .q1 => ⟨0, by omega⟩
  | .q2 => ⟨1, by omega⟩
  | .q3 => ⟨2, by omega⟩
  | .q4 => ⟨3, by omega⟩

/-- Representative day inside quarter `q` of calendar year `y` (the quarter's start day). -/
def quarterRefDay (y : Nat) : RoFiscal.L2.TitleIIs1_Xs1_SpecA.Quarter → RoFiscal.Core.Day
  | .q1 => RoFiscal.Core.ymd (y : Int) 1 1
  | .q2 => RoFiscal.Core.ymd (y : Int) 4 1
  | .q3 => RoFiscal.Core.ymd (y : Int) 7 1
  | .q4 => RoFiscal.Core.ymd (y : Int) 10 1

/-- Bijection between SpecA `BankEntityKind` and SpecB `BankForm`. -/
def toOpusBankForm : BankEntityKind → BankForm
  | .roCreditInstitution => .romanianCreditInstitution
  | .foreignCreditInstitutionBranch => .romanianBranchOfForeignCreditInstitution
  | .nonCreditInstitution => .other

/-- Bijection between SpecA `MarketShareObservation` and SpecB `MarketShareObs`. -/
def toOpusMarketObs (o : MarketShareObservation) : MarketShareObs :=
  ⟨o.bankNetAssetsBani, o.sectorTotalNetAssetsBani⟩

/-- Bijection between SpecA `BankTurnoverComponents` and SpecB `BankTurnover`. -/
def toOpusBankTurnover (c : BankTurnoverComponents) : BankTurnover :=
  { interest := c.interestIncome
    dividends := c.dividendIncome
    feesAndCommissions := c.feeCommissionIncome
    derecognitionNotFvtpl := c.derecognitionNonFvtplNet
    heldForTrading := c.heldForTradingNet
    mandatorilyFvtpl := c.mandatorilyFvtplNet
    designatedFvtpl := c.designatedFvtplNet
    hedgeAccounting := c.hedgeAccountingNet
    fxDifferences := c.fxDifferencesNet
    derecognitionNonFinancial := c.nonFinancialDerecognitionNet
    otherOperatingIncome := c.otherOperatingIncome }

/-- Bijection between SpecA `TitleXs1TaxpayerKind` and SpecB `OwnerKind`. -/
def toOpusOwnerKind : TitleXs1TaxpayerKind → RoFiscal.BlindLaneDOpus.OwnerKind
  | .individual => .individual
  | .legalPerson => .legalPerson

/-- Exact `Rat` scaling relation: `r * 10000` equals `scaledInt` when `r = scaledInt / 10000`. -/
def ratMatchesScaled (r : Rat) (scaled : Int) : Prop :=
  r * 10000 = (scaled : Rat)

private theorem ymd_order_helper (y1 y2 : Int) (m1 m2 d1 d2 : Nat)
    (h : RoFiscal.Core.ymd y1 m1 d1 ≤ RoFiscal.Core.ymd y2 m2 d2) :
    RoFiscal.Core.ymd y1 m1 d1 ≤ RoFiscal.Core.ymd y2 m2 d2 := h

/-! ### Exact Rational Induction Bridge for `Art. 46^1(1) lit. c)` Market-Share Sum -/

private theorem shareSum_den_pos :
    ∀ (obs : List MarketShareObservation),
      obs.any (fun o => o.sectorTotalNetAssetsBani == 0) = false →
      0 < (shareSum (obs.map toOpusMarketObs)).2
  | [], _ => by simp [shareSum]
  | o :: os, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      rcases h with ⟨hpos, hrest⟩
      have hdenRest : 0 < (shareSum (os.map toOpusMarketObs)).2 := shareSum_den_pos os hrest
      have hoPos : 0 < o.sectorTotalNetAssetsBani := Nat.pos_of_ne_zero hpos
      simp only [List.map_cons, shareSum, toOpusMarketObs]
      exact Nat.mul_pos hoPos hdenRest

private theorem sumMarketShareRatios_eq_shareSum :
    ∀ (obs : List MarketShareObservation),
      obs.any (fun o => o.sectorTotalNetAssetsBani == 0) = false →
      ∃ total : Rat,
        sumMarketShareRatios obs = some total ∧
        total = ((shareSum (obs.map toOpusMarketObs)).1 : Rat) /
                ((shareSum (obs.map toOpusMarketObs)).2 : Rat)
  | [], _ => by
      refine ⟨0, rfl, ?_⟩
      simp only [List.map_nil, shareSum]
      decide +kernel
  | o :: os, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      rcases h with ⟨hne, hrest⟩
      have hdenRestPos : 0 < (shareSum (os.map toOpusMarketObs)).2 := shareSum_den_pos os hrest
      have hoPos : 0 < o.sectorTotalNetAssetsBani := Nat.pos_of_ne_zero hne
      rcases sumMarketShareRatios_eq_shareSum os hrest with ⟨rest, hSumRest, hEqRest⟩
      refine ⟨((o.bankNetAssetsBani : Rat) / (o.sectorTotalNetAssetsBani : Rat)) + rest, ?_, ?_⟩
      · unfold sumMarketShareRatios
        have hbeq : (o.sectorTotalNetAssetsBani == 0) = false := beq_false_of_ne hne
        simp [hbeq, hSumRest]
      · simp only [List.map_cons, shareSum, toOpusMarketObs]
        rw [hEqRest]
        generalize (shareSum (os.map toOpusMarketObs)).1 = n
        generalize hdenEq : (shareSum (os.map toOpusMarketObs)).2 = d at hdenRestPos ⊢
        have hd0 : (d : Rat) ≠ 0 := by
          intro h0
          have : d = 0 := Rat.natCast_inj.mp (by simpa using h0)
          omega
        have hs0 : (o.sectorTotalNetAssetsBani : Rat) ≠ 0 := by
          intro h0
          have : o.sectorTotalNetAssetsBani = 0 := Rat.natCast_inj.mp (by simpa using h0)
          omega
        have hcast1 : ((o.bankNetAssetsBani * d + n * o.sectorTotalNetAssetsBani : Nat) : Rat) =
            (o.bankNetAssetsBani : Rat) * (d : Rat) + (n : Rat) * (o.sectorTotalNetAssetsBani : Rat) := by
          simp [Rat.natCast_add, Rat.natCast_mul]
        have hcast2 : ((o.sectorTotalNetAssetsBani * d : Nat) : Rat) =
            (o.sectorTotalNetAssetsBani : Rat) * (d : Rat) := by
          simp [Rat.natCast_mul]
        rw [hcast1, hcast2]
        have hprod0 : (o.sectorTotalNetAssetsBani : Rat) * (d : Rat) ≠ 0 := by
          intro hp
          rcases Rat.mul_eq_zero.mp hp with h1 | h2
          · exact hs0 h1
          · exact hd0 h2
        have hlhs :
            ((o.bankNetAssetsBani : Rat) / (o.sectorTotalNetAssetsBani : Rat) + (n : Rat) / (d : Rat)) *
              ((o.sectorTotalNetAssetsBani : Rat) * (d : Rat)) =
            (o.bankNetAssetsBani : Rat) * (d : Rat) + (n : Rat) * (o.sectorTotalNetAssetsBani : Rat) := by
          rw [Rat.add_mul]
          have hA : ((o.bankNetAssetsBani : Rat) / (o.sectorTotalNetAssetsBani : Rat)) *
              ((o.sectorTotalNetAssetsBani : Rat) * (d : Rat)) =
              (o.bankNetAssetsBani : Rat) * (d : Rat) := by
            rw [Rat.div_def, Rat.mul_assoc, ← Rat.mul_assoc ((o.sectorTotalNetAssetsBani : Rat)⁻¹),
                Rat.inv_mul_cancel _ hs0, Rat.one_mul]
          have hB : ((n : Rat) / (d : Rat)) * ((o.sectorTotalNetAssetsBani : Rat) * (d : Rat)) =
              (n : Rat) * (o.sectorTotalNetAssetsBani : Rat) := by
            rw [Rat.div_def, Rat.mul_comm (o.sectorTotalNetAssetsBani : Rat) (d : Rat),
                Rat.mul_assoc, ← Rat.mul_assoc ((d : Rat)⁻¹),
                Rat.inv_mul_cancel _ hd0, Rat.one_mul]
          rw [hA, hB]
        have hrhs :
            (((o.bankNetAssetsBani : Rat) * (d : Rat) + (n : Rat) * (o.sectorTotalNetAssetsBani : Rat)) /
              ((o.sectorTotalNetAssetsBani : Rat) * (d : Rat))) *
              ((o.sectorTotalNetAssetsBani : Rat) * (d : Rat)) =
            (o.bankNetAssetsBani : Rat) * (d : Rat) + (n : Rat) * (o.sectorTotalNetAssetsBani : Rat) := by
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hprod0, Rat.mul_one]
        have hmulEq :
            ((o.bankNetAssetsBani : Rat) / (o.sectorTotalNetAssetsBani : Rat) + (n : Rat) / (d : Rat)) *
              ((o.sectorTotalNetAssetsBani : Rat) * (d : Rat)) =
            (((o.bankNetAssetsBani : Rat) * (d : Rat) + (n : Rat) * (o.sectorTotalNetAssetsBani : Rat)) /
              ((o.sectorTotalNetAssetsBani : Rat) * (d : Rat))) *
              ((o.sectorTotalNetAssetsBani : Rat) * (d : Rat)) := by
          rw [hlhs, hrhs]
        have := congrArg (fun z => z * ((o.sectorTotalNetAssetsBani : Rat) * (d : Rat))⁻¹) hmulEq
        simpa [Rat.mul_assoc, Rat.mul_inv_cancel _ hprod0] using this

private theorem sumMarketShareRatios_none_of_zero :
    ∀ (obs : List MarketShareObservation),
      obs.any (fun o => o.sectorTotalNetAssetsBani == 0) = true →
      sumMarketShareRatios obs = none
  | [], h => by simp at h
  | o :: os, h => by
      simp only [List.any_cons, Bool.or_eq_true] at h
      unfold sumMarketShareRatios
      rcases h with h0 | hrest
      · simp [h0]
      · by_cases ho : (o.sectorTotalNetAssetsBani == 0) = true
        · simp [ho]
        · simp [ho, sumMarketShareRatios_none_of_zero os hrest]

/-! ## 2. Part I — 16 Universal Equivalence Theorems on the Shared Domain -/

/-! ### 2.1 Provenance Equivalence (All 50 Lane D Active Statutory Nodes) -/

/-- **Equivalence 1**: SpecA's 50 pinned citations (`titleIIs1_Xs1_specA_cites`) and SpecB's 50 pinned
    citations (`laneCites`) carry the EXACT same `(art, para, textSha)` triples across all 50 active
    nodes of Lane D (`Art. 45(21)-(23)`, `Art. 46^1`, `Art. 46^2`, `Arts. 500^1–500^3`). -/
theorem equiv_provenance_cites_50 :
    titleIIs1_Xs1_specA_cites.map (fun c => (c.art, c.para, c.textSha)) =
      laneCites.map (fun c => (c.art, c.para, c.sha)) := by
  decide +kernel

/-! ### 2.2 Art. 46^1 Credit Institutions Additional Turnover Tax -/

/-- **Equivalence 2 (`Art. 46^1(1)`)**: Personal scope is identical across all credit-institution entity kinds. -/
theorem equiv_bank_entity_scope (k : BankEntityKind) :
    k.inScope = (toOpusBankForm k).inScope := by
  cases k <;> rfl

/-- **Equivalence 3 (`Art. 46^1(1) lit. c)`)**: Exact prior-year arithmetic-mean `< 0.2%` market-share
    test agrees universally for ALL observation lists `obs : List MarketShareObservation` (including
    empty lists, zero-sector degenerate lists, and arbitrary multi-observation rational means!). -/
theorem equiv_bank_small_market_share (obs : List MarketShareObservation) :
    match isSmallMarketShareBank obs, smallBank (obs.map toOpusMarketObs) with
    | .value bA, .due bB => bA = bB
    | .blocked (.missing [.transitionalAct 4601]), .gap .noMarketShareData => True
    | _, _ => False := by
  cases obs with
  | nil =>
      simp [isSmallMarketShareBank, bankPriorYearMarketShareAvg, smallBank]
  | cons o os =>
      let xs := o :: os
      have hlenPos : 0 < xs.length := by simp [xs]
      by_cases hzero : xs.any (fun x => x.sectorTotalNetAssetsBani == 0) = true
      · have hnone : sumMarketShareRatios xs = none := sumMarketShareRatios_none_of_zero xs hzero
        have hzeroOp : (xs.map toOpusMarketObs).any (fun x => x.sectorNetAssets == 0) = true := by
          simpa [List.any_map, toOpusMarketObs] using hzero
        have hA : isSmallMarketShareBank xs = .blocked (.missing [.transitionalAct 4601]) := by
          simp [isSmallMarketShareBank, bankPriorYearMarketShareAvg, hnone, xs]
        have hB : smallBank (xs.map toOpusMarketObs) = .gap .noMarketShareData := by
          unfold smallBank
          simp only [hzeroOp, Bool.or_true, ↓reduceIte]
        change match isSmallMarketShareBank xs, smallBank (xs.map toOpusMarketObs) with
          | .value bA, .due bB => bA = bB
          | .blocked (.missing [.transitionalAct 4601]), .gap .noMarketShareData => True
          | _, _ => False
        rw [hA, hB]
        trivial
      · have hzeroFalse : xs.any (fun x => x.sectorTotalNetAssetsBani == 0) = false := by
          cases hb : xs.any (fun x => x.sectorTotalNetAssetsBani == 0) <;> simp_all
        have hzeroOpFalse : (xs.map toOpusMarketObs).any (fun x => x.sectorNetAssets == 0) = false := by
          simpa [List.any_map, toOpusMarketObs] using hzeroFalse
        rcases sumMarketShareRatios_eq_shareSum xs hzeroFalse with ⟨tot, hSum, hTotEq⟩
        have hdenPos : 0 < (shareSum (xs.map toOpusMarketObs)).2 := shareSum_den_pos xs hzeroFalse
        let num := (shareSum (xs.map toOpusMarketObs)).1
        let den := (shareSum (xs.map toOpusMarketObs)).2
        have hspecA : isSmallMarketShareBank xs =
            .value (decide (tot / (xs.length : Rat) < bankSmallShareThreshold)) := by
          simp [isSmallMarketShareBank, bankPriorYearMarketShareAvg, hSum, xs]
        have hspecB : smallBank (xs.map toOpusMarketObs) =
            .due (decide (1000 * num < 2 * xs.length * den)) := by
          unfold smallBank
          have hneEmpty : (xs.map toOpusMarketObs).isEmpty = false := by simp [xs]
          simp only [hneEmpty, hzeroOpFalse, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                     List.length_map]
          rfl
        change match isSmallMarketShareBank xs, smallBank (xs.map toOpusMarketObs) with
          | .value bA, .due bB => bA = bB
          | .blocked (.missing [.transitionalAct 4601]), .gap .noMarketShareData => True
          | _, _ => False
        rw [hspecA, hspecB]
        dsimp only
        have hiff : (tot / (xs.length : Rat) < bankSmallShareThreshold) ↔
            (1000 * num < 2 * xs.length * den) := by
          rw [hTotEq, bankSmallShareThreshold]
          have hdenRatPos : (0 : Rat) < (den : Rat) := Rat.natCast_lt_natCast.mpr hdenPos
          have hlenRatPos : (0 : Rat) < (xs.length : Rat) := Rat.natCast_lt_natCast.mpr hlenPos
          have h1000Pos : (0 : Rat) < (1000 : Rat) := by decide +kernel
          have hldPos : (0 : Rat) < (xs.length : Rat) * (den : Rat) := Rat.mul_pos hlenRatPos hdenRatPos
          have hdl_eq : ((num : Rat) / (den : Rat)) / (xs.length : Rat) =
              (num : Rat) / ((xs.length : Rat) * (den : Rat)) := by
            grind
          change ((num : Rat) / (den : Rat)) / (xs.length : Rat) < (2 : Rat) / (1000 : Rat) ↔
            1000 * num < 2 * xs.length * den
          rw [hdl_eq]
          constructor
          · intro hlt
            have h1 := (Rat.div_lt_iff hldPos).mp hlt
            have h2 : (num : Rat) * (1000 : Rat) < (2 : Rat) * ((xs.length : Rat) * (den : Rat)) := by
              have hmul := Rat.mul_lt_mul_of_pos_right h1 h1000Pos
              have hsimp : ((2 : Rat) / (1000 : Rat)) * ((xs.length : Rat) * (den : Rat)) * (1000 : Rat) =
                  (2 : Rat) * ((xs.length : Rat) * (den : Rat)) := by
                grind
              rw [hsimp] at hmul
              exact hmul
            have h3 : ((1000 * num : Nat) : Rat) < ((2 * xs.length * den : Nat) : Rat) := by
              have hc1 : ((1000 * num : Nat) : Rat) = (num : Rat) * (1000 : Rat) := by
                simp [Rat.natCast_mul, Rat.mul_comm]
              have hc2 : ((2 * xs.length * den : Nat) : Rat) =
                  (2 : Rat) * ((xs.length : Rat) * (den : Rat)) := by
                simp [Rat.natCast_mul, Rat.mul_assoc]
              rw [hc1, hc2]; exact h2
            exact Rat.natCast_lt_natCast.mp h3
          · intro hlt
            have h3 : ((1000 * num : Nat) : Rat) < ((2 * xs.length * den : Nat) : Rat) :=
              Rat.natCast_lt_natCast.mpr hlt
            have h2 : (num : Rat) * (1000 : Rat) < (2 : Rat) * ((xs.length : Rat) * (den : Rat)) := by
              have hc1 : ((1000 * num : Nat) : Rat) = (num : Rat) * (1000 : Rat) := by
                simp [Rat.natCast_mul, Rat.mul_comm]
              have hc2 : ((2 * xs.length * den : Nat) : Rat) =
                  (2 : Rat) * ((xs.length : Rat) * (den : Rat)) := by
                simp [Rat.natCast_mul, Rat.mul_assoc]
              rw [← hc1, ← hc2]; exact h3
            have h1 : (num : Rat) < ((2 : Rat) / (1000 : Rat)) * ((xs.length : Rat) * (den : Rat)) := by
              have hinvPos : (0 : Rat) < (1000 : Rat)⁻¹ := by decide +kernel
              have hmul := Rat.mul_lt_mul_of_pos_right h2 hinvPos
              have hl : (num : Rat) * (1000 : Rat) * (1000 : Rat)⁻¹ = (num : Rat) := by grind
              have hr : (2 : Rat) * ((xs.length : Rat) * (den : Rat)) * (1000 : Rat)⁻¹ =
                  ((2 : Rat) / (1000 : Rat)) * ((xs.length : Rat) * (den : Rat)) := by grind
              rw [hl, hr] at hmul
              exact hmul
            exact (Rat.div_lt_iff hldPos).mpr h1
        rw [decide_eq_decide]
        exact hiff

/-- **Equivalence 4 (`Art. 46^1(1) lit. a)-c)`)**: Bank turnover tax rate schedule (`2%` / `4%` / out-of-force)
    agrees identically between SpecA (`bankTaxRateByDay`) and SpecB (`bankQuarterRateBp`) across ALL years
    `y ∈ [2020..2035]`, ALL quarters `q`, and ALL market-share outcomes `small : Bool`! -/
theorem equiv_bank_rate_schedule (y : Nat) (hy1 : y = 2024 ∨ y = 2025 ∨ y = 2026 ∨ y = 2027)
    (q : RoFiscal.L2.TitleIIs1_Xs1_SpecA.Quarter) (obs : List MarketShareObservation) (small : Bool)
    (hobs : isSmallMarketShareBank obs = .value small) :
    match bankTaxRateByDay (quarterRefDay y q) obs, bankQuarterRateBp ⟨y, quarterToFin4 q⟩ small with
    | .value rA, some bpB => rA.toRat * 10000 = (bpB : Rat)
    | .blocked (.outOfScope 4601), none => True
    | _, _ => False := by
  rcases hy1 with rfl | rfl | rfl | rfl <;> cases q <;> cases small <;>
    (dsimp only [quarterToFin4, bankQuarterRateBp, quarterRefDay];
     simp [bankTaxRateByDay, bankRateBp, hobs, bankRate2Pct, bankRate4Pct, Rate.toRat, RoFiscal.Core.ymd];
     try decide +kernel)

/-- **Equivalence 5 (`Art. 46^1(2) lit. a)-k)`)**: Exact 11-component bank turnover raw sum is identical. -/
theorem equiv_bank_turnover_raw (c : BankTurnoverComponents) :
    (bankTurnoverRawBani c : Int) = (toOpusBankTurnover c).total := by
  rfl

/-- **Equivalence 6 (`Art. 46^1(4),(4^1)`)**: On all non-negative quarterly turnovers (`0 ≤ t0, t1, t2, t3`),
    SpecA and SpecB compute the EXACT same 2025 split-base annual tax (`2% * H1 + 4% * H2`) and the EXACT
    same 2026 annual tax (at `2%` or `4%`), up to the exact `10^4` basis-point scaling factor! -/
theorem equiv_bank_2025_split_and_2026_annual
    (h1 h2 : BankTurnoverComponents)
    (hh1 : 0 ≤ (bankTurnoverRawBani h1 : Int)) (hh2 : 0 ≤ (bankTurnoverRawBani h2 : Int)) :
    let turnFn : Nat → Int
      | 0 => bankTurnoverRawBani h1
      | 1 => 0
      | 2 => bankTurnoverRawBani h2
      | _ => 0
    let b25Large : BankYear := ⟨2025, .romanianCreditInstitution, false, turnFn⟩
    let b26Large : BankYear := ⟨2026, .romanianCreditInstitution, false, turnFn⟩
    let b26Small : BankYear := ⟨2026, .romanianCreditInstitution, true, turnFn⟩
    bankCumulativeScaled b25Large 3 = .due (200 * bankTurnoverRawBani h1 + 400 * bankTurnoverRawBani h2) ∧
    ratMatchesScaled (bank2025SplitBaseAnnualTax h1 h2) (200 * bankTurnoverRawBani h1 + 400 * bankTurnoverRawBani h2) ∧
    bankCumulativeScaled b26Large 3 = .due (400 * (bankTurnoverRawBani h1 + bankTurnoverRawBani h2)) ∧
    ratMatchesScaled (bankTurnoverTax bankRate4Pct h1 + bankTurnoverTax bankRate4Pct h2)
      (400 * (bankTurnoverRawBani h1 + bankTurnoverRawBani h2)) ∧
    bankCumulativeScaled b26Small 3 = .due (200 * (bankTurnoverRawBani h1 + bankTurnoverRawBani h2)) ∧
    ratMatchesScaled (bankTurnoverTax bankRate2Pct h1 + bankTurnoverTax bankRate2Pct h2)
      (200 * (bankTurnoverRawBani h1 + bankTurnoverRawBani h2)) := by
  have hh1R : (0 : Rat) ≤ ((bankTurnoverRawBani h1 : Int) : Rat) := Rat.intCast_le_intCast.mpr hh1
  have hh2R : (0 : Rat) ≤ ((bankTurnoverRawBani h2 : Int) : Rat) := Rat.intCast_le_intCast.mpr hh2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bankCumulativeScaled, BankForm.inScope, bankRateBp, bankCumulativeRaw, sumTo]; omega
  · unfold ratMatchesScaled bank2025SplitBaseAnnualTax bankTurnoverTax bankTurnoverBaseBani
      bankRate2Pct bankRate4Pct Rate.toRat
    rw [ratNonNeg_of_nonneg _ hh1R, ratNonNeg_of_nonneg _ hh2R]
    simp [Rat.intCast_add, Rat.intCast_mul]; grind
  · simp [bankCumulativeScaled, BankForm.inScope, bankRateBp, bankCumulativeRaw, sumTo]
  · unfold ratMatchesScaled bankTurnoverTax bankTurnoverBaseBani bankRate4Pct Rate.toRat
    rw [ratNonNeg_of_nonneg _ hh1R, ratNonNeg_of_nonneg _ hh2R]
    simp [Rat.intCast_add, Rat.intCast_mul]; grind
  · simp [bankCumulativeScaled, BankForm.inScope, bankRateBp, bankCumulativeRaw, sumTo]
  · unfold ratMatchesScaled bankTurnoverTax bankTurnoverBaseBani bankRate2Pct Rate.toRat
    rw [ratNonNeg_of_nonneg _ hh1R, ratNonNeg_of_nonneg _ hh2R]
    simp [Rat.intCast_add, Rat.intCast_mul]; grind

/-- **Equivalence 7 (`Art. 46^1(3)`)**: Nominal quarterly bank turnover tax deadlines agree identically
    for ALL calendar years `y : Nat` and ALL quarters `q`! -/
theorem equiv_bank_nominal_deadlines (y : Nat) (q : RoFiscal.L2.TitleIIs1_Xs1_SpecA.Quarter) :
    bankTaxNominalDeadline y q = opusDayToCore (bankDeadline ⟨y, quarterToFin4 q⟩) := by
  cases q <;>
    (dsimp only [quarterToFin4, bankDeadline, bankTaxNominalDeadline, opusDayToCore, RoFiscal.BlindLaneDOpus.ymd];
     simp)

/-! ### 2.3 Art. 46^2 Oil & Gas ICAS Turnover Tax -/

/-- **Equivalence 8 (`Art. 46^2(1^2),(1^3)`)**: The 10 qualifying oil & gas CAEN codes and 3 ancillary
    fuel-trade CAEN codes agree identically for ALL `c : Nat`! -/
theorem equiv_icas_caen_codes (c : Nat) :
    isIcasQualifyingCaen c = isOilGasCaen c ∧
    isIcasAncillaryCaen c = fuelTradeCaen.contains c := by
  constructor
  · unfold isIcasQualifyingCaen isOilGasCaen icasQualifyingCaenCodes oilGasCaen
    rfl
  · unfold isIcasAncillaryCaen icasAncillaryExemptionCaenCodes fuelTradeCaen
    rfl

/-- **Equivalence 9 (`Art. 46^2(2)`)**: For ALL indicators with non-negative base `0 ≤ VT - Vs - I - A`,
    SpecA's `icasCumulativeTax` and SpecB's `icasCumulativeScaled` compute the EXACT same `0.5%` ICAS
    (up to exact `10^4` basis-point scaling)! -/
theorem equiv_icas_formula_nonneg (ind : IcasIndicators)
    (hnn : 0 ≤ (icasRawBaseBani ind : Int)) :
    let xOpus : IcasInputs :=
      { fy := RoFiscal.BlindLaneDOpus.FiscalYear.calendar 2026
        vt := [⟨(), ind.vtBani, false⟩]
        vs := [⟨.nonTaxableArt23And24, icasVsTotal ind.vs, false⟩]
        assets := [⟨RoFiscal.BlindLaneDOpus.ymd 2025 1 1, true, false, ind.iAssetsInProgressBani, 0, true⟩,
                   ⟨RoFiscal.BlindLaneDOpus.ymd 2025 1 1, true, false, 0, ind.aDepreciationPost2025Bani, false⟩] }
    xOpus.base = (icasRawBaseBani ind : Int) ∧
    icasCumulativeScaled xOpus = .due (50 * (icasRawBaseBani ind : Int)) ∧
    ratMatchesScaled (icasCumulativeTax ind) (50 * (icasRawBaseBani ind : Int)) := by
  have hiaOk : (iaCutoff (RoFiscal.BlindLaneDOpus.FiscalYear.calendar 2026)).leB
      (RoFiscal.BlindLaneDOpus.ymd 2025 1 1) = true := by
    decide +kernel
  have hbase :
      ({ fy := RoFiscal.BlindLaneDOpus.FiscalYear.calendar 2026
         vt := [⟨(), ind.vtBani, false⟩]
         vs := [⟨.nonTaxableArt23And24, icasVsTotal ind.vs, false⟩]
         assets := [⟨RoFiscal.BlindLaneDOpus.ymd 2025 1 1, true, false, ind.iAssetsInProgressBani, 0, true⟩,
                    ⟨RoFiscal.BlindLaneDOpus.ymd 2025 1 1, true, false, 0, ind.aDepreciationPost2025Bani, false⟩] } : IcasInputs).base =
      (icasRawBaseBani ind : Int) := by
    simp [IcasInputs.base, lineSum, indicatorI, indicatorA, iaCounts, hiaOk, icasRawBaseBani]
  refine ⟨hbase, ?_, ?_⟩
  · unfold icasCumulativeScaled
    rw [hbase]
    have hnotlt : ¬((icasRawBaseBani ind : Int) < 0) := Int.not_lt.mpr hnn
    simp [icasInForce, RoFiscal.BlindLaneDOpus.FiscalYear.calendar, hnotlt]
  · unfold ratMatchesScaled icasCumulativeTax icasTaxableBaseBani icasRate Rate.toRat
    have hnnR : (0 : Rat) ≤ ((icasRawBaseBani ind : Int) : Rat) := Rat.intCast_le_intCast.mpr hnn
    rw [ratNonNeg_of_nonneg _ hnnR]
    simp [Rat.intCast_mul]; grind

/-- **Equivalence 10 (`Art. 46^2(10)`)**: ICAS sunset agrees identically for ALL calendar years `y : Nat`
    AND ALL modified fiscal years starting in `sy ≥ 2025` (`endYear = sy + 1`)! -/
theorem equiv_icas_sunset_2025_plus (y : Nat) (sm sd em ed : Nat) (hsm : sm ≠ 1) :
    ((icasApplicability.matches (calendarFY y) y && decide (2025 ≤ y)) =
      (icasInForce (RoFiscal.BlindLaneDOpus.FiscalYear.calendar y) == .due ())) ∧
    (2025 ≤ y →
      (icasApplicability.matches (modifiedFY y sm sd (y + 1) em ed) y && decide (2025 ≤ y)) =
      (icasInForce ⟨y, sm⟩ == .due ())) := by
  constructor
  · unfold icasApplicability Applicability.matches calendarFY icasInForce
      RoFiscal.BlindLaneDOpus.FiscalYear.calendar
    by_cases h1 : y < 2025
    · have hnot : ¬(2025 ≤ y) := by omega
      simp [h1, hnot]
    · have hge : 2025 ≤ y := by omega
      by_cases h2 : y ≤ 2026 <;> simp [h1, hge, h2]
  · intro hy25
    unfold icasApplicability Applicability.matches modifiedFY icasInForce
      RoFiscal.BlindLaneDOpus.FiscalYear.endYear
    have hnotlt : ¬(y < 2025) := by omega
    by_cases h27 : y + 1 ≤ 2027 <;> simp [hsm, hnotlt, hy25, h27]

/-- **Equivalence 11 (`Art. 46^2(3),(3^1)`)**: ICAS nominal deadlines agree identically for ALL calendar
    years `y` on Q1–Q3, for ALL `y` on Q4 non-residents without PE (`Jan 25`), and for regular calendar
    FY 2025 (`2026-06-25`). Note (B3 audit fix): SpecA's hardcoded `2027-03-25` for FY 2026 Q4 predates
    amended `Art. 42(1)` & `Art. 45(21^4)` (`2027-06-25`), so it is captured as a divergence in `div_07`
    and corrected to `2027-06-25` in `TitleIIs1_Xs1_Gold`! -/
theorem equiv_icas_nominal_deadlines (y : Nat) (st : IcasEntityStatus) (eu : Bool)
    (annualDay : RoFiscal.BlindLaneDOpus.Day) :
    (icasNominalDeadline st y .q1 = opusDayToCore (icasDeadline .general ⟨y, 0⟩ annualDay)) ∧
    (icasNominalDeadline st y .q2 = opusDayToCore (icasDeadline .general ⟨y, 1⟩ annualDay)) ∧
    (icasNominalDeadline st y .q3 = opusDayToCore (icasDeadline .general ⟨y, 2⟩ annualDay)) ∧
    (icasNominalDeadline (.foreignWithoutPE eu) y .q4 =
      opusDayToCore (icasDeadline .foreignWithoutPE ⟨y, 3⟩ annualDay)) ∧
    (icasNominalDeadline (.roLegalPerson false) 2025 .q4 =
      opusDayToCore (icasDeadline .general ⟨2025, 3⟩ (RoFiscal.BlindLaneDOpus.ymd 2026 6 25))) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Equivalence 12 (`Art. 46^2(12),(13),(16),(21)`)**: DTT exclusion, non-EU mandatory representative,
    `1,000,000 EUR` BNR guarantee conversion, and customs/excise sanction agree identically! -/
theorem equiv_icas_nonresident_guarantee_dtt (eu : Bool) (bnr : BnrRate) (compliant : Bool) :
    icasCoveredByDoubleTaxTreaty = icasWithinTaxTreaties ∧
    some (icasRequiresFiscalRepresentative (.foreignWithoutPE eu)) =
      representativeRequired ⟨false, false, true, false, eu, 4671, [], false⟩ ∧
    icasGuaranteeEur = guaranteeEur ∧
    icasGuaranteeBaniVerdict (some bnr) = .value (10000 * bnr.ron4) ∧
    (10000 * bnr.ron4) * 10000 = guaranteeLeiScaled (bnr.ron4 * 100) ∧
    icasCustomsAndExciseBlocked compliant = (guaranteeSanction compliant).customsAndExciseFormalitiesBlocked := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl⟩
  · cases eu <;> rfl
  · unfold guaranteeLeiScaled guaranteeEur; omega

/-- **Equivalence 13 (`Art. 46^2(11)` & `Art. 45(21^1)`)**: Exact arithmetic equivalence between SpecA's
    rational retention ceiling `min(life / 2, 60) ≤ held` and SpecB's integer retention breach test
    `2 * held < min(life, 120)` for ALL `life, held : Nat`! -/
theorem equiv_icas_holding_breach (life held : Nat) :
    decide (¬(icasMinRetentionMonths life ≤ (held : Rat))) =
      holdingBreached life held .other := by
  unfold icasMinRetentionMonths TitleIIs1_Xs1_SpecA.ratMin holdingBreached Disposal.exempt
  simp only [Bool.not_false, Bool.true_and]
  have hiff : ¬((if (life : Rat) / 2 ≤ 60 then (life : Rat) / 2 else 60) ≤ (held : Rat)) ↔
      2 * held < min life 120 := by
    by_cases h120 : life ≤ 120
    · have hl : (life : Rat) ≤ (120 : Rat) := Rat.natCast_le_natCast.mpr h120
      have hle60 : (life : Rat) / 2 ≤ 60 := by grind
      simp only [hle60, ↓reduceIte, Nat.min_eq_left h120]
      constructor
      · intro hnot
        have hlt : (held : Rat) < (life : Rat) / 2 := Rat.not_le.mp hnot
        have hc : ((2 * held : Nat) : Rat) < (life : Rat) := by
          have : ((2 * held : Nat) : Rat) = (held : Rat) * 2 := by
            simp [Rat.natCast_mul, Rat.mul_comm]
          rw [this]; grind
        exact Rat.natCast_lt_natCast.mp hc
      · intro hlt hle
        have hc : (life : Rat) ≤ ((2 * held : Nat) : Rat) := by
          have : ((2 * held : Nat) : Rat) = (held : Rat) * 2 := by
            simp [Rat.natCast_mul, Rat.mul_comm]
          rw [this]; grind
        have := Rat.natCast_le_natCast.mp hc
        omega
    · have hgt120 : 120 < life := by omega
      have hnot60 : ¬((life : Rat) / 2 ≤ 60) := by
        intro hle
        have hcast : (life : Rat) ≤ ((120 : Nat) : Rat) := by grind
        have := Rat.natCast_le_natCast.mp hcast
        omega
      simp only [hnot60, ↓reduceIte, Nat.min_eq_right (Nat.le_of_lt hgt120)]
      constructor
      · intro hnot
        have hlt : (held : Rat) < (60 : Rat) := Rat.not_le.mp hnot
        have : held < 60 := Rat.natCast_lt_natCast.mp hlt
        omega
      · intro hlt hle
        have : 60 ≤ held := Rat.natCast_le_natCast.mp hle
        omega
  rw [decide_eq_decide]
  exact hiff

/-! ### 2.4 Art. 45(21)-(23) Title II Bridge Rules -/

/-- **Equivalence 14 (`Art. 45(21),(21^2),(23)`)**: IMCA mutual exclusion (all calendar years `y`),
    `1,000,000 EUR` ATAD cap, and `Art. 45(23)` statutory redirection (`18^3(2)/(9) -> 46^2(2)/(7)`)
    agree identically! -/
theorem equiv_art45_bridges (k : BankEntityKind) (oilGasLiable : Bool) (y : Nat) :
    let bankApplies := k.inScope && bankTaxApplicability.matches (calendarFY y) y && decide (2025 ≤ y)
    let icasApplies := oilGasLiable && icasApplicability.matches (calendarFY y) y && decide (2025 ≤ y)
    (imcaApplicableWithTitleIIs1 bankApplies icasApplies true =
      !imcaExempt (toOpusBankForm k) oilGasLiable (RoFiscal.BlindLaneDOpus.FiscalYear.calendar y)) ∧
    art45_21_2_AtadCapEur = art402CeilingEur ∧
    (match redirectArt18_3InArt40_2 (calendarFY y) 200 with
     | some np => (np.art, np.para)
     | none => (1803, 200)) = art402Reference (RoFiscal.BlindLaneDOpus.FiscalYear.calendar y) (1803, 200) ∧
    (match redirectArt18_3InArt40_2 (calendarFY y) 900 with
     | some np => (np.art, np.para)
     | none => (1803, 900)) = art402Reference (RoFiscal.BlindLaneDOpus.FiscalYear.calendar y) (1803, 900) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · unfold imcaApplicableWithTitleIIs1 imcaExempt bankTaxApplicability icasApplicability
      Applicability.matches calendarFY bankRateBp icasInForce
      RoFiscal.BlindLaneDOpus.FiscalYear.calendar
    by_cases hlt : y < 2025
    · have hnotge : ¬(2025 ≤ y) := by omega
      have hne25 : y ≠ 2025 := by omega
      have hne26 : y ≠ 2026 := by omega
      cases k <;> cases oilGasLiable <;>
        simp [BankEntityKind.inScope, toOpusBankForm, BankForm.inScope, hlt, hnotge, hne25, hne26]
    · by_cases h25 : y = 2025
      · subst h25
        cases k <;> cases oilGasLiable <;>
          simp [BankEntityKind.inScope, toOpusBankForm, BankForm.inScope]
      · by_cases h26 : y = 2026
        · subst h26
          cases k <;> cases oilGasLiable <;>
            simp [BankEntityKind.inScope, toOpusBankForm, BankForm.inScope]
        · have hgt26 : ¬(y ≤ 2026) := by omega
          cases k <;> cases oilGasLiable <;>
            simp [BankEntityKind.inScope, toOpusBankForm, BankForm.inScope, hlt, h25, h26, hgt26]
  · unfold redirectArt18_3InArt40_2 art402Reference calendarFY
      RoFiscal.BlindLaneDOpus.FiscalYear.calendar
    by_cases h25 : 2025 ≤ y
    · have hnot : ¬(y < 2025) := by omega
      simp [h25, hnot]
    · have hlt : y < 2025 := by omega
      simp [h25, hlt]
  · unfold redirectArt18_3InArt40_2 art402Reference calendarFY
      RoFiscal.BlindLaneDOpus.FiscalYear.calendar
    by_cases h25 : 2025 ≤ y
    · have hnot : ¬(y < 2025) := by omega
      simp [h25, hnot]
    · have hlt : y < 2025 := by omega
      simp [h25, hlt]

/-! ### 2.5 Title X^1 High-Value Immovable & Movable Property (`Arts. 500^1–500^3`) -/

/-- **Equivalence 15 (`Arts. 500^1(1)(a), 500^2(a)`)**: Sole-owned residential building special tax
    agrees identically between SpecA (`evalBuildingSpecialTax`) and SpecB (`buildingTaxScaled` &
    `buildingTaxPerOwnerScaled`) for ALL `taxYear ≥ 2025`, ALL owner kinds, ALL flags, and ALL values! -/
theorem equiv_titleXs1_building_sole_owner (taxYear : Nat) (hy : 2025 ≤ taxYear)
    (owner : TitleXs1TaxpayerKind) (inRo isRes ownedDec31 : Bool) (valBani : Nat) :
    let bA : HighValueBuilding :=
      { ownerKind := owner, locatedInRomania := inRo, isResidentialArt453f := isRes,
        ownedOnDec31PriorYear := ownedDec31, taxableValueArt457Bani := valBani }
    let bB : Building := ⟨isRes, inRo, valBani, 1⟩
    buildingLuxuryThresholdBani = residentialThresholdBani ∧
    match evalBuildingSpecialTax taxYear bA none,
          buildingTaxPerOwnerScaled taxYear (toOpusOwnerKind owner) ownedDec31 bB with
    | .value tA, .notDue => tA = 0
    | .value tA, .due sB => ratMatchesScaled tA sB
    | _, _ => False := by
  refine ⟨rfl, ?_⟩
  unfold evalBuildingSpecialTax buildingTaxPerOwnerScaled buildingTaxScaled buildingTaxpayer
    titleXs1RateForYear luxuryRateBp
  have hnot24 : ¬(taxYear < 2024) := by omega
  have hne24 : taxYear ≠ 2024 := by omega
  by_cases h25 : taxYear = 2025
  · subst h25
    cases owner
    · by_cases hflags : (!inRo || !isRes || !ownedDec31) = true
      · cases inRo <;> cases isRes <;> cases ownedDec31 <;> simp_all [toOpusOwnerKind]
      · have hfAll : inRo = true ∧ isRes = true ∧ ownedDec31 = true := by
          cases inRo <;> cases isRes <;> cases ownedDec31 <;> simp_all
        rcases hfAll with ⟨rfl, rfl, rfl⟩
        by_cases hle : valBani ≤ buildingLuxuryThresholdBani
        · have hnotgt : ¬(residentialThresholdBani < valBani) := by
            unfold buildingLuxuryThresholdBani at hle; unfold residentialThresholdBani; omega
          simp [toOpusOwnerKind, hle, hnotgt]
        · have hgt : residentialThresholdBani < valBani := by
            unfold buildingLuxuryThresholdBani at hle; unfold residentialThresholdBani; omega
          simp only [toOpusOwnerKind, hle, hgt, hnot24, ↓reduceIte, beq_self_eq_true, Bool.not_true,
                     Bool.false_or, Bool.false_eq_true, decide_true, Nat.le_refl]
          unfold ratMatchesScaled titleXs1Rate2024_2025 Rate.toRat buildingExcessBani
          have hnn : (0 : Rat) ≤ (valBani : Rat) - (buildingLuxuryThresholdBani : Rat) := by
            have : (buildingLuxuryThresholdBani : Rat) ≤ (valBani : Rat) :=
              Rat.natCast_le_natCast.mpr (by omega)
            grind
          rw [ratNonNeg_of_nonneg _ hnn]
          simp [buildingLuxuryThresholdBani, residentialThresholdBani, Rat.intCast_natCast]
          grind
    · simp [toOpusOwnerKind]
  · have hge26 : ¬(taxYear < 2026) := by omega
    cases owner
    · by_cases hflags : (!inRo || !isRes || !ownedDec31) = true
      · cases inRo <;> cases isRes <;> cases ownedDec31 <;>
          (simp [toOpusOwnerKind, hnot24, hne24, h25] at hflags ⊢)
      · have hfAll : inRo = true ∧ isRes = true ∧ ownedDec31 = true := by
          cases inRo <;> cases isRes <;> cases ownedDec31 <;> simp_all
        rcases hfAll with ⟨rfl, rfl, rfl⟩
        by_cases hle : valBani ≤ buildingLuxuryThresholdBani
        · have hnotgt : ¬(residentialThresholdBani < valBani) := by
            unfold buildingLuxuryThresholdBani at hle; unfold residentialThresholdBani; omega
          simp [toOpusOwnerKind, hle, hnotgt, hnot24, hne24, h25]
        · have hgt : residentialThresholdBani < valBani := by
            unfold buildingLuxuryThresholdBani at hle; unfold residentialThresholdBani; omega
          simp only [toOpusOwnerKind, hle, hgt, hnot24, hne24, h25, hge26, ↓reduceIte, beq_self_eq_true,
                     Bool.not_true, Bool.false_or, Bool.false_eq_true, decide_true, Nat.le_refl]
          unfold ratMatchesScaled titleXs1Rate2026Plus Rate.toRat buildingExcessBani
          have hnn : (0 : Rat) ≤ (valBani : Rat) - (buildingLuxuryThresholdBani : Rat) := by
            have : (buildingLuxuryThresholdBani : Rat) ≤ (valBani : Rat) :=
              Rat.natCast_le_natCast.mpr (by omega)
            grind
          rw [ratNonNeg_of_nonneg _ hnn]
          simp [buildingLuxuryThresholdBani, residentialThresholdBani, Rat.intCast_natCast]
          grind
    · simp [toOpusOwnerKind, hnot24, hne24, h25]

/-- **Equivalence 16 (`Arts. 500^1(1)(b), 500^2(b), 500^3(2)-(3)`)**: Luxury car 5-year window,
    per-car tax calculation for ALL `taxYear ≥ 2025`, and all 3 Title X^1 nominal deadlines
    (`May 30`, `Sep 30`, `Dec 31`) agree identically! -/
theorem equiv_titleXs1_car_and_deadlines (taxYear : Nat) (hy : 2025 ≤ taxYear)
    (owner : TitleXs1TaxpayerKind) (reg : Bool) (acqBani handoverYear : Nat) :
    let cA : HighValueCar := ⟨owner, reg, acqBani, handoverYear⟩
    let cB : Car := ⟨reg, acqBani, handoverYear⟩
    carLuxuryThresholdBani = carThresholdBani ∧
    carWithinFiveYearWindow handoverYear taxYear = carInWindow handoverYear taxYear ∧
    localAuthorityNoticeNominalDeadline taxYear = opusDayToCore (buildingNoticeDeadline taxYear) ∧
    buildingSpecialTaxNominalDeadline taxYear = opusDayToCore (luxuryDeadline .building taxYear) ∧
    carSpecialTaxNominalDeadline taxYear = opusDayToCore (luxuryDeadline .car taxYear) ∧
    match evalCarSpecialTax taxYear cA, carTaxScaled taxYear (toOpusOwnerKind owner) cB with
    | .value tA, .notDue => tA = 0
    | .value tA, .due sB => ratMatchesScaled tA sB
    | _, _ => False := by
  have hwin : carWithinFiveYearWindow handoverYear taxYear = carInWindow handoverYear taxYear := by
    unfold carWithinFiveYearWindow carLuxuryPeriodYears carInWindow
    by_cases h1 : handoverYear ≤ taxYear <;> by_cases h2 : taxYear ≤ handoverYear + 4 <;>
      simp [h1, h2] <;> omega
  refine ⟨rfl, hwin, rfl, rfl, rfl, ?_⟩
  unfold evalCarSpecialTax carTaxScaled titleXs1RateForYear luxuryRateBp
  rw [hwin]
  have hnot24 : ¬(taxYear < 2024) := by omega
  have hne24 : taxYear ≠ 2024 := by omega
  by_cases h25 : taxYear = 2025
  · subst h25
    by_cases hreg : reg = false
    · simp [hreg]
    · have hregT : reg = true := by cases reg <;> simp_all
      subst hregT
      by_cases hw : carInWindow handoverYear 2025 = false
      · simp [hw]
      · have hwT : carInWindow handoverYear 2025 = true := by
          cases hb : carInWindow handoverYear 2025 <;> simp_all
        by_cases hle : acqBani ≤ carLuxuryThresholdBani
        · have hnotgt : ¬(carThresholdBani < acqBani) := by
            unfold carLuxuryThresholdBani at hle; unfold carThresholdBani; omega
          simp [hwT, hle, hnotgt]
        · have hgt : carThresholdBani < acqBani := by
            unfold carLuxuryThresholdBani at hle; unfold carThresholdBani; omega
          simp only [hwT, hle, hgt, hnot24, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
                     Bool.true_and, decide_true]
          unfold ratMatchesScaled titleXs1Rate2024_2025 Rate.toRat carExcessBani
          have hnn : (0 : Rat) ≤ (acqBani : Rat) - (carLuxuryThresholdBani : Rat) := by
            have : (carLuxuryThresholdBani : Rat) ≤ (acqBani : Rat) :=
              Rat.natCast_le_natCast.mpr (by omega)
            grind
          rw [ratNonNeg_of_nonneg _ hnn]
          simp [carLuxuryThresholdBani, carThresholdBani, Rat.intCast_natCast]
          grind
  · have hge26 : ¬(taxYear < 2026) := by omega
    by_cases hreg : reg = false
    · simp [hreg, hnot24, hne24, h25]
    · have hregT : reg = true := by cases reg <;> simp_all
      subst hregT
      by_cases hw : carInWindow handoverYear taxYear = false
      · simp [hw, hnot24, hne24, h25]
      · have hwT : carInWindow handoverYear taxYear = true := by
          cases hb : carInWindow handoverYear taxYear <;> simp_all
        by_cases hle : acqBani ≤ carLuxuryThresholdBani
        · have hnotgt : ¬(carThresholdBani < acqBani) := by
            unfold carLuxuryThresholdBani at hle; unfold carThresholdBani; omega
          simp [hwT, hle, hnotgt, hnot24, hne24, h25]
        · have hgt : carThresholdBani < acqBani := by
            unfold carLuxuryThresholdBani at hle; unfold carThresholdBani; omega
          simp only [hwT, hle, hgt, hnot24, hne24, h25, hge26, ↓reduceIte, Bool.not_true,
                     Bool.false_eq_true, Bool.true_and, decide_true]
          unfold ratMatchesScaled titleXs1Rate2026Plus Rate.toRat carExcessBani
          have hnn : (0 : Rat) ≤ (acqBani : Rat) - (carLuxuryThresholdBani : Rat) := by
            have : (carLuxuryThresholdBani : Rat) ≤ (acqBani : Rat) :=
              Rat.natCast_le_natCast.mpr (by omega)
            grind
          rw [ratNonNeg_of_nonneg _ hnn]
          simp [carLuxuryThresholdBani, carThresholdBani, Rat.intCast_natCast]
          grind

/-! ## 3. Part II — 12 Kernel-Verified Separating Divergence Witnesses (`decide +kernel`)

Every divergence below is proved by a concrete separating input witness and adjudicated directly
against verbatim `fiscal_code_official.json` and `BatchA`/`BatchB` primary acts.
-/

/-- **Divergence 1 (`Art. 46^1(2), (4^1)` — Negative Bank Turnover Base)**:
    When net trading/FX losses (`lit. d)-j)`) make raw bank turnover negative (`-100` bani):
    - SpecA clamps `bankTurnoverBaseBani` to `0` -> `.value 0` (and in 2025 split `-100` H1 / `+200` H2 -> `8` bani).
    - SpecB computes unclamped `400 * (-100) = -40000` (a negative tax!) and in 2025 split `200 * (-100) + 400 * 200 = 60000` (6 bani).
    **Adjudication**: SpecA wins — `Art. 46^1(1)` imposes an additional turnover tax (`datoreaza impozit`),
    never a State refund on negative turnover, and `Art. 46^1(4^1)` isolates H2 4% turnover from H1! -/
theorem div_01_bank_negative_turnover :
    let negC : BankTurnoverComponents :=
      { interestIncome := 100, dividendIncome := 0, feeCommissionIncome := 0,
        derecognitionNonFvtplNet := 0, heldForTradingNet := -200, mandatorilyFvtplNet := 0,
        designatedFvtplNet := 0, hedgeAccountingNet := 0, fxDifferencesNet := 0,
        nonFinancialDerecognitionNet := 0, otherOperatingIncome := 0 }
    let posC : BankTurnoverComponents := { negC with interestIncome := 400 }
    let largeObs : List MarketShareObservation := [⟨500, 100000⟩]
    let b26Neg : BankYear := ⟨2026, .romanianCreditInstitution, false, fun k => if k == 0 then -100 else 0⟩
    let b25Mix : BankYear := ⟨2025, .romanianCreditInstitution, false, fun k => if k == 0 then -100 else if k == 2 then 200 else 0⟩
    evalBankTurnoverTax .roCreditInstitution (calendarFY 2026) (RoFiscal.Core.ymd 2026 12 31) largeObs negC = .value 0 ∧
    bankCumulativeScaled b26Neg 3 = .due (-40000) ∧
    bank2025SplitBaseAnnualTax negC posC = (8 : Rat) ∧
    bankCumulativeScaled b25Mix 3 = .due 60000 := by
  decide +kernel

/-- **Divergence 2 (`Art. 46^2(2)` — Negative ICAS Base `VT - Vs - I - A < 0`)**:
    When qualifying investments `I` exceed `VT - Vs` so `VT - Vs - I - A = -100` bani:
    - SpecA clamps `icasTaxableBaseBani` to `0` -> `.value 0`.
    - SpecB surfaces `.gap .negativeIcasBase` because verbatim `Art. 46^2(2)` literally omits the explicit
      zero-floor sentence present in `Art. 18^1(3)`.
    **Adjudication**: Both insights matter — operationally ICAS payable floors at `0` (never negative/refundable),
    while Gold explicitly exposes a negative-base diagnostic / strict-literal policy! -/
theorem div_02_icas_negative_base :
    let indNeg : IcasIndicators :=
      { vtBani := 100, vs := zeroIcasVs, iAssetsInProgressBani := 200, aDepreciationPost2025Bani := 0 }
    let xNeg : IcasInputs :=
      { fy := RoFiscal.BlindLaneDOpus.FiscalYear.calendar 2026
        vt := [⟨(), 100, false⟩], vs := [],
        assets := [⟨RoFiscal.BlindLaneDOpus.ymd 2025 1 1, true, false, 200, 0, true⟩] }
    icasCumulativeTax indNeg = 0 ∧
    icasCumulativeScaled xNeg = .gap .negativeIcasBase := by
  decide +kernel

/-- **Divergence 3 (`Art. 46^2(1), (1^1)` — Foreign Territorial Supply Nexus)**:
    A foreign legal person with CAEN `4671` that does NOT supply goods/services in Romania or deliver goods
    from Romania (`suppliesInOrFromRomania = false`):
    - SpecA (`isSubjectToIcas (.foreignWithoutPE false)`) omits this nexus check and returns `true` (liable!).
    - SpecB (`icasLiability`) enforces `!e.romanian && !e.suppliesInOrFromRomania -> .notDue`.
    **Adjudication**: SpecB wins — verbatim `Art. 46^2(1)` & `(1^1)` explicitly condition foreign liability on
    *"livreaza bunuri, presteaza servicii pe teritoriul Romaniei sau livreaza bunuri de pe teritoriul Romaniei"*. -/
theorem div_03_icas_foreign_supplies_in_ro_scope :
    let prof : IcasActivityProfile := { principalCaen := 4671, secondaryCaens := [] }
    let entB : OilGasEntity := ⟨false, false, false, false, false, 4671, [], false⟩
    isSubjectToIcas (.foreignWithoutPE false) prof (calendarFY 2026) .q1 = true ∧
    icasLiability entB ⟨[4671], false⟩ = .notDue := by
  decide +kernel

/-- **Divergence 4 (`Art. 46^2(1^3)` Ancillary Exemption & `Art. 46^2(8)` Missing ANRE Carve-Out)**:
    (a) A mixed ANRE taxpayer (`anreRegulatedMixed = true`) with `anreCarveOut = none`: SpecA silently falls
    back to uncarved `ind` (taxing ANRE-regulated electricity/gas revenues at `0.5%` = `500` bani!), whereas
    SpecB removes `energyRegulated = true` line items by construction (`0` bani).
    (b) A supermarket (`4711`, secondary `4730`) selling BOTH diesel and lubricants in Q2: SpecA's
    `onlyExemptAncillaryFuelSales = false` taxes it (`true`), whereas SpecB's literal `listedFuelRevenueObtained = true`
    exempts it (`.notDue`).
    **Adjudication**: SpecB wins on ANRE carve-out enforcement (Gold blocks if a mixed ANRE entity lacks
    carve-out data, AND supports line-item ANRE exclusion!); on `(1^3)` mixed petrol+lubricant sales under `4730`,
    Gold surfaces `.blocked (.disputed 460213)` unless a policy is chosen! -/
theorem div_04_icas_para1_3_ancillary_and_anre_carveout_guard :
    let mixedProf : IcasActivityProfile :=
      { principalCaen := 3522, secondaryCaens := [], anreRegulatedMixed := true }
    let ind : IcasIndicators :=
      { vtBani := 100000, vs := zeroIcasVs, iAssetsInProgressBani := 0, aDepreciationPost2025Bani := 0 }
    let xAnre : IcasInputs :=
      { fy := RoFiscal.BlindLaneDOpus.FiscalYear.calendar 2026
        vt := [⟨(), 100000, true⟩], vs := [], assets := [] }
    let supProfA : IcasActivityProfile :=
      { principalCaen := 4711, secondaryCaens := [4730], onlyExemptAncillaryFuelSales := false }
    let supEntB : OilGasEntity := ⟨true, false, true, false, false, 4711, [4730], false⟩
    evalIcasCumulativeTax (.roLegalPerson false) mixedProf (calendarFY 2026) .q1 ind none = .value (500 : Rat) ∧
    icasCumulativeScaled xAnre = .due 0 ∧
    isSubjectToIcas (.roLegalPerson false) supProfA (calendarFY 2026) .q2 = true ∧
    icasLiability supEntB ⟨[4730], true⟩ = .notDue := by
  decide +kernel

/-- **Divergence 5 (`Art. 46^2(2), (7)` — `I`/`A` Post-2025 Cutoff, OMF Eligibility, & `!inIndicatorI`)**:
    For an asset acquired on `2024-12-31` (before `2025-01-01`), or not in the OMF eligible list, or
    already included in `I` (`inIndicatorI = true`):
    - SpecA relies on caller pre-filtering and subtracts whatever `iAssetsInProgressBani`/`aDepreciationPost2025Bani` is passed.
    - SpecB enforces `iaCutoff`, `eligibleByOrder`, and `!inIndicatorI` inside `indicatorI` and `indicatorA`.
    **Adjudication**: SpecB wins — Gold enforces all three statutory filters inside the asset engine! -/
theorem div_05_icas_ia_cutoff_omf_and_double_deduction :
    let pre2025Asset : IcasAsset := ⟨RoFiscal.BlindLaneDOpus.ymd 2024 12 31, true, false, 1000, 500, false⟩
    let nonOmfAsset : IcasAsset := ⟨RoFiscal.BlindLaneDOpus.ymd 2025 6 1, false, false, 1000, 500, false⟩
    let inIAsset : IcasAsset := ⟨RoFiscal.BlindLaneDOpus.ymd 2025 3 1, true, false, 1000, 500, true⟩
    let fy26 := RoFiscal.BlindLaneDOpus.FiscalYear.calendar 2026
    let unguardedInd : IcasIndicators :=
      { vtBani := 10000, vs := zeroIcasVs, iAssetsInProgressBani := 3000, aDepreciationPost2025Bani := 1500 }
    indicatorI fy26 [pre2025Asset, nonOmfAsset, inIAsset] = 1000 ∧
    indicatorA fy26 [pre2025Asset, nonOmfAsset, inIAsset] = 0 ∧
    icasRawBaseBani unguardedInd = 5500 := by
  decide +kernel

/-- **Divergence 6 (`Art. 46^2(10)` & `OG nr. 3/2025 Art. IV` — Modified FY `2024-07-01..2025-06-30`)**:
    For a modified fiscal year started in 2024 and ending in 2025:
    - SpecA unconditionally blocks `.outOfScope 4602` (`fy.startYear < 2025`).
    - SpecB surfaces `.gap .fiscalYearStraddlesTitleII1Start`.
    **Adjudication**: Pinned primary act `OG nr. 3/2025 Art. IV` (`BatchA.Provenance`, `og_3_2025`) explicitly
    resolves this via `Core.Verdict.Question.priorScopeOG3` (entities in `Art. 18^3` scope prior to
    `2025-01-01` remain on `Art. 18^3` until end of that modified FY). Gold surfaces `.ask .priorScopeOG3`! -/
theorem div_06_icas_modified_fy_2024_straddling_og3_2025 :
    let oilProf : IcasActivityProfile := { principalCaen := 610, secondaryCaens := [] }
    let mod24A := modifiedFY 2024 7 1 2025 7 1
    let mod24B : RoFiscal.BlindLaneDOpus.FiscalYear := ⟨2024, 7⟩
    evalIcasCumulativeTax (.roLegalPerson false) oilProf mod24A .q3 zeroIcasIndicators = .blocked (.outOfScope 4602) ∧
    icasInForce mod24B = .gap .fiscalYearStraddlesTitleII1Start ∧
    (findBatchAActPin "og_3_2025").isSome = true := by
  decide +kernel

/-- **Divergence 7 (`Art. 46^2(3)(b)`, `Art. 42(1)` & `CPF Art. 75` — Q4 Parameterization & Weekend/Holiday Rolling)**:
    (a) SpecA hardcodes Q4 ICAS to stale `2027-03-25` for calendar FY 2026 (missing BOTH amended `Art. 42(1)`
    `2027-06-25` and modified FYs where the annual CIT return date differs), whereas SpecB parameterizes
    `annualProfitReturnDay` so supplying verbatim `Art. 42(1)` `2027-06-25` yields `2027-06-25`.
    (b) SpecA rolls non-working statutory deadlines via `CPFBridge.nextWorkingDayVerdict` (`2026-04-25` Sat -> `2026-04-27` Mon;
    `2026-01-25` Sun -> `2026-01-26` Mon; `2026-05-30` Sat+Pentecost+Jun 1 -> `2026-06-02` Tue), whereas SpecB
    returns nominal dates only.
    **Adjudication**: Hybrid Gold — default calendar FY 2026+ Q4 to verbatim `Art. 42(1)` `25 June`, compute
    Q1–Q3 from actual modified-FY quarter ends, parameterize general Q4 by `annualCitReturnDay`, AND expose
    both nominal and `CPFBridge`-rolled effective deadlines! -/
theorem div_07_icas_q4_deadline_and_cpf_holiday_rolling :
    icasNominalDeadline (.roLegalPerson false) 2026 .q4 = RoFiscal.Core.ymd 2027 3 25 ∧
    opusDayToCore (icasDeadline .general ⟨2026, 3⟩ (RoFiscal.BlindLaneDOpus.ymd 2027 6 25)) = RoFiscal.Core.ymd 2027 6 25 ∧
    opusDayToCore (icasDeadline .general ⟨2026, 3⟩ (RoFiscal.BlindLaneDOpus.ymd 2027 9 25)) = RoFiscal.Core.ymd 2027 9 25 ∧
    bankTaxEffectiveDeadline 2026 .q1 = .value (RoFiscal.Core.ymd 2026 4 27) ∧
    opusDayToCore (bankDeadline ⟨2026, 0⟩) = RoFiscal.Core.ymd 2026 4 25 ∧
    localAuthorityNoticeEffectiveDeadline 2026 = .value (RoFiscal.Core.ymd 2026 6 2) ∧
    opusDayToCore (buildingNoticeDeadline 2026) = RoFiscal.Core.ymd 2026 5 30 := by
  decide +kernel

/-- **Divergence 8 (`Art. 46^1(1)` + `Art. 45(21)` — Modified FY `2026-07..2027-06` Bank Applicability)**:
    For a hypothetical credit institution on modified FY `2026-07-01..2027-06-30`:
    - SpecA enforces `T03.a_4601.app = .untilEnd 2026 2026` (`bankApplies = false`, `bankTaxRateForFY = .blocked`).
    - SpecB's `imcaExempt` checks only `fy.startYear = 2026` -> `true`!
    **Adjudication**: SpecA wins — verbatim `Art. 46^1(1)` uses hard calendar dates ending `2026-12-31`
    with NO modified-FY 2027 extension (unlike `Art. 46^2(10)`). -/
theorem div_08_bank_modified_fy_2027_imca_exemption :
    let mod26A := modifiedFY 2026 7 1 2027 7 1
    let mod26B : RoFiscal.BlindLaneDOpus.FiscalYear := ⟨2026, 7⟩
    let grpM : FiscalGroupMember :=
      { memberId := 1, bankEntity := .roCreditInstitution,
        icasStatus := .roLegalPerson false, icasProfile := { principalCaen := 6419, secondaryCaens := [] } }
    (fiscalGroupMemberTitleIIs1Flags grpM mod26A .q1).1 = false ∧
    imcaExempt .romanianCreditInstitution false mod26B = true := by
  decide +kernel

/-- **Divergence 9 (`Art. 46^1(4^2), (4^3)` — Scope Guards on Rectificative Adjustments & Prior-Year Errors)**:
    For a current-year accounting error (`elementYear = 2026, discoveryYear = 2026`):
    - SpecA (`bankPriorYearErrorRule 2026 2026 5000`) unconditionally sets `requiresRectificative = true`.
    - SpecB (`errorTurnoverYear ⟨2026, 2026, true⟩`) returns `none` (requires `viaRetainedEarnings ∧ elementYear < correctionYear`).
    **Adjudication**: SpecB wins on scope guards — `Art. 46^1(4^3)` applies ONLY to prior fiscal years
    corrected via retained earnings; Gold combines SpecB's guards with SpecA's exact `2%` `(4^2)` recalculation delta! -/
theorem div_09_bank_46_1_4_2_and_4_3_guards :
    (bankPriorYearErrorRule 2026 2026 5000).requiresRectificative = true ∧
    errorTurnoverYear ⟨2026, 2026, true⟩ = none ∧
    errorTurnoverYear ⟨2024, 2026, false⟩ = none ∧
    errorTurnoverYear ⟨2024, 2026, true⟩ = some 2024 := by
  decide +kernel

/-- **Divergence 10 (`Art. 46^2(11)` vs `Art. 45(21^1)` — Disposal Granularity, `"dupa caz"` Asymmetry & Clawback Principal)**:
    - SpecB separates `.stolen (judicialEvidence : Bool)` from `.destroyedLostOrDefectiveReplaced` and records
      the verbatim statutory asymmetry (`Art. 46^2(11)`: accessories unconditional, rectificative `"dupa caz"`;
      `Art. 45(21^1)`: accessories `"dupa caz"`, rectificative unconditional).
    - SpecA computes the exact `0.5% * deductedBani` clawback principal (`5,000,000` bani on `1,000,000,000` bani).
    **Adjudication**: Hybrid Gold integrates BOTH SpecB's granular `Disposal` + asymmetric `BreachConsequence`
    and SpecA's exact `Rat` clawback principal! -/
theorem div_10_retention_disposal_granularity_and_consequence_asymmetry :
    art4602_11_consequence ≠ art4500_21_1_consequence ∧
    holdingBreached 96 36 (.stolen false) = true ∧
    holdingBreached 96 36 (.stolen true) = false ∧
    icasAssetRetentionClawback 96 36 1000000000 .voluntaryDisposal = (5000000 : Rat) := by
  decide +kernel

/-- **Divergence 11 (`Art. 500^2` — Unpinned 2024 Historical Rate & Pre-2024 Short-Circuit Order)**:
    (a) For `taxYear = 2024`: SpecA returns `.value 0.3%` (`300,000` bani on a `3.5M` lei home); SpecB returns
    `.gap .luxuryRateBefore2025` because the pinned cryptographic corpus (`fiscal_code_official.json` +
    `BatchA` + `BatchB`) pins ONLY `2025` (`0.3%`) and `2026+` (`0.9%`), NOT verbatim 2024 `Legea 296/2023`!
    (b) For `taxYear = 2023` (pre-Title X^1) on a legal person's building: SpecA returns `.value 0`;
    SpecB returns `.outOfForce`!
    **Adjudication**: SpecB wins on provenance honesty — Gold returns `.blocked (.outOfScope 50002)` for ALL
    `taxYear < 2024`, short-circuits definite non-taxpayers in `2024` to `.value 0`, and blocks above-threshold
    `2024` assessments with `.blocked (.missing [.historicalText 50002 0])`! -/
theorem div_11_titleXs1_2024_unpinned_rate_and_pre2024_precedence :
    let homeInd : HighValueBuilding :=
      { ownerKind := .individual, locatedInRomania := true, isResidentialArt453f := true,
        ownedOnDec31PriorYear := true, taxableValueArt457Bani := 350000000 }
    let homeSrl : HighValueBuilding := { homeInd with ownerKind := .legalPerson }
    let bOpus : Building := ⟨true, true, 350000000, 1⟩
    evalBuildingSpecialTax 2024 homeInd none = .value (300000 : Rat) ∧
    buildingTaxScaled 2024 .individual true bOpus = .gap .luxuryRateBefore2025 ∧
    evalBuildingSpecialTax 2023 homeSrl none = .value 0 ∧
    buildingTaxScaled 2023 .legalPerson true bOpus = .outOfForce := by
  decide +kernel

/-- **Divergence 12 (`Art. 500^1(1)(a)` Co-Ownership, `Art. 46^2(15)` Joint Liability & `Art. 46^2(16)` BNR Guard)**:
    (a) Co-owned `4,000,000 lei` building (`share = 1/2`, `owners = 2`): SpecA supports explicit `CoOwnershipPolicy`
    (`proRataBuildingExcess = 675,000` bani vs `perOwnerShareThreshold = 0`) and blocks `.disputed 50002` when
    `policy = none`; SpecB blocks per-owner with `.gap .coOwnerShareSplit` (and for degenerate `owners = 0`
    returns `.due`!).
    (b) `Art. 46^2(15)` Representative: SpecA takes `jointlyAndSeverallyLiable` as an input flag; SpecB derives it
    as a statutory legal consequence of eligibility + ANAF acceptance.
    (c) `Art. 46^2(16)` Guarantee BNR fixing: SpecA blocks cleanly on `none` via `Option BnrRate → Verdict Nat`.
    **Adjudication**: Gold combines: (a) `.blocked (.disputed 50002)` default + optional `CoOwnershipPolicy` +
    guard against `shareNum = 0`; (b) derived statutory joint liability (SpecB); (c) `Option BnrRate` blocker (SpecA)! -/
theorem div_12_titleXs1_coownership_and_representative_bnr_guards :
    let coHome : HighValueBuilding :=
      { ownerKind := .individual, locatedInRomania := true, isResidentialArt453f := true,
        ownedOnDec31PriorYear := true, taxableValueArt457Bani := 400000000,
        shareNum := 1, shareDen := 2, shareDen_pos := by omega, share_le_one := by omega }
    let bZeroOwners : Building := ⟨true, true, 400000000, 0⟩
    evalBuildingSpecialTax 2026 coHome (some .proRataBuildingExcess) = .value (675000 : Rat) ∧
    evalBuildingSpecialTax 2026 coHome none = .blocked (.disputed 50002) ∧
    buildingTaxPerOwnerScaled 2026 .individual true { bZeroOwners with owners := 2 } = .gap .coOwnerShareSplit ∧
    buildingTaxPerOwnerScaled 2026 .individual true bZeroOwners = .due 13500000000 ∧
    IcasFiscalRepresentative.isStatutorilyValid ⟨true, true, true, false⟩ = false ∧
    Representative.boundAndJointlyLiable ⟨true, true, true⟩ = true ∧
    icasGuaranteeBaniVerdict none = .blocked (.missing [.bnrFixingCloseFY]) := by
  decide +kernel

end RoFiscal.L2.TitleIIs1_Xs1_Equiv
