-- ABOUTME: Blind Equivalence Arbiter comparing Tier 3 Lane P SpecA and SpecB_Opus for Title IV PIT & Title V SSC residue + Legea 202/2026 CEI.
-- ABOUTME: Proves 16 universal shared-domain equivalences and 13 kernel-checked separating divergence witnesses arbitrated against T05, T06 & Legea 202/2026.

import RoFiscal.L2.PitSscResidual_SpecA
import RoFiscal.L2.PitSscResidual_SpecB_Opus

namespace RoFiscal.L2.PitSscResidual_Equiv

open RoFiscal.Core

abbrev A := RoFiscal.L2.PitSscResidual_SpecA.Art59Facts
abbrev B := RoFiscal.L2.PitSscResidual_SpecB_Opus.ResidenceChange

/-!
# Blind Equivalence Arbitration: `PitSscResidual_SpecA` vs `PitSscResidual_SpecB_Opus`

This module imports BOTH independently authored Tier 3 Lane P (`Legea nr. 227/2015`, Title IV residual
`Arts. 59, 62, 63, 64, 65, 68, 68^1, 68^2, 68^3, 69, 69^1, 69^2, 72, 72^1, 73, 84, 84^1, 85, 118, 121,
122, 123, 123^1, 124, 125, 126, 128, 129, 130, 131`, Title V residual `Arts. 136, 137, 150, 151, 153,
174, 174^1, 180, 182^1, 216, 218, 220^8` + support `Arts. 135^1, 138, 148, 156, 170`, and deferred
`Legea nr. 202/2026` CEI-S/CEI-D gated to `2027-01-01`) specifications without altering either spec's
logic, and proves:

## Part I — 16 Universal Shared-Domain Equivalence Theorems (`E1`–`E16`)
1.  `equiv_art59_worldwide_emigration_and_treaty` — `Art. 59(2), (2^1), (3), (5), (7)` residency, DTT override, and 3-year non-DTT emigration tail.
2.  `equiv_art64_pit10_and_art65_tax_period` — `Art. 64(1)` 10% PIT on nonneg base & `Art. 65(1)-(2)` calendar/death-shortened taxable period.
3.  `equiv_art68_fx_unresolved_ref_and_ordinary_base` — `Art. 68(5)(n)` FX unresolvedRef `680514` & `Art. 68(1),(5)(a)-(b),(6)` ordinary base.
4.  `equiv_art68_1_sports_and_art68_2_anrp` — `Art. 68^1(3)` 10% PIT on `gross - CASS` & `Art. 68^2(3)`/`Art. 123(8)` 10% CEC Bank advance + annual settlement.
5.  `equiv_art68_3_accommodation_and_art85_short_term_rooms` — `Art. 68^3(2),(3),(6)` & `Art. 85(1)-(6)` 30% flat deduction (7% effective PIT), platform exclusion, 1–7 rooms gate.
6.  `equiv_art69_threshold_25k_proration_and_norm_tax` — `Art. 69(5),(6),(9)` & `Art. 69^2(1)` strict `> EUR 25,000` real-system switch, proration & 10% norm PIT.
7.  `equiv_art72_ip_and_art84_rental_channels` — `Arts. 72, 72^1` (40% flat / heirs OGC) & `Arts. 84, 84^1` (20% flat, arenda & cash withholding vs D212 in-kind/deposit).
8.  `equiv_art118_loss_cap_and_ssc_deduction_nonneg` — `Art. 118(4)` single-vintage 70% 5-year loss cap & `Art. 118(2)(b),(2^4)` SSC deduction on nonneg net.
9.  `equiv_art121_art122_art123_and_art123_1_shared` — `Art. 121(1)` bonification (`≥ 2021`, `≤ 10%`), `Art. 122(3)` May 25 due date, `Art. 123(1)` 10% tax, `Art. 123^1(1)` `≤ 3.5%` NGO redirection.
10. `equiv_art124_coownership_and_art125_association` — `Art. 124` known/equal co-owner share & `Art. 125(4),(8),(9)` end-of-February deadline (incl. leap years) & CIT/micro non-carryforward.
11. `equiv_art126_pe_art128_eu_eea_and_art131_credit_method` — `Art. 126(2)` PE net, `Art. 128(1)-(3)` exact 32-state Boolean identity, `Art. 131(1),(3),(4)` credit method cap.
12. `equiv_art137_150_cas_exclusions_and_art151_mandatory_bands` — `Arts. 137(1), 150` CAS exclusions & `Arts. 148, 151(1)` 0 / 12 MW / 24 MW mandatory CAS bands.
13. `equiv_art174_bucketA_2026_no_option_and_art174_1_bucketB` — `Art. 174(1),(2),(6)-(8)` 2026 Bucket A CASS (0 / 6 MW floor / 72 MW cap) & `Art. 174^1(1)` 0 / 6 / 12 / 24 MW Bucket B bands.
14. `equiv_art180_optional_and_art182_1_dependant_tranches` — `Art. 180(2)` 6-MW optional CASS & `Art. 182^1(2),(4)` 25%/75% dependant tranches + May 25 due date.
15. `equiv_art216_218_crossborder_and_art220_8_pension_exempt` — `Arts. 216, 218` EU/EEA/CH CAS/CASS/CAM matrix & base rules + `Art. 220^8(4)` `2028-01-01` pensioner CASS exemption.
16. `equiv_legea_202_2026_cei_2027_gate_and_withdrawals` — `Legea 202/2026 Arts. 18, 20` pre-2027 `.outOfScope 2022026` block & post-2027 CEI-S/CEI-D withdrawal tax & zero CASS.

## Part II — 13 Formal Separating Divergence Witnesses (`Div 1`–`Div 13`, Arbitrated Against Verbatim `T05`/`T06`/`Legea 202/2026`)
1.  `div01_art62_29_letters_and_nine_conditions` — **BUG IN SPECA**: SpecA has 27 letters (omits `ș)` and `ț)`) and misses conditions on `b, k, m (real estate), p, t (MAE)`. **Gold follows SpecB.**
2.  `div02_art63_fiducie_fiduciary_scope_and_own_category` — **BUG IN SPECA**: SpecA taxes non-notary/lawyer fiduciaries at 10% and hardcodes 10% on `Art. 63(3)` administration income; SpecB blocks non-notary/lawyer `.outOfScope 6302` and routes `Art. 63(3)` to `.ownCategoryRules`. **Gold follows SpecB + preserves `Art. 63(4)` Cap. X computation.**
3.  `div03_art68_6_calc_base_for_scholarships_and_protocol` — **MATHEMATICAL BUG IN SPECA**: SpecA omits limited-deductible items (`social`, EUR-capped, `profOrg`, `vehicle`, `RON interest`) from the `Art. 68(6)` deduction base; SpecB subtracts all other deductible expenses verbatim. **Gold follows SpecB's `Art. 68(6)` base + SpecA's `Option BnrRate` & `vehicleExclusiveOrExempt` + SpecB's `2027` CEI-D (`Art. 68(4^3)`).**
4.  `div04_art69_1_two_year_auto_renewal_and_norm_floor` — **BUG IN SPECA**: SpecA allows reverting to norms in `optYear + 3` (2028 after 2025 opt-in) and silently clamps sub-12-MW published norms up; SpecB enforces `Art. 69^1(2)` 2-year parity auto-renewal (blocking 2028) and validates the `Art. 69(3)` 12-MW floor. **Gold follows SpecB + SpecA's `Option BnrRate` & `Art. 69(10)` correction.**
5.  `div05_art85_art68_3_operator_exclusion_and_art68_1_2_gates` — **COMPLEMENTARY OMISSIONS**: SpecA omits `Art. 85(1)` exclusion of `Art. 68^3` tourism operators; SpecB omits `Art. 68^1(2),(5)` bookkeeping/association gates and `Art. 68^2(1)` 4-of-`Art. 7 pct. 3` qualification. **Gold combines all verbatim gates.**
6.  `div06_art118_fifo_vintages_and_art174_6_topup_exclusion` — **SPLIT**: SpecB implements `Art. 118(5)(a)` chronological FIFO vintage tracking (omitted by SpecA); SpecA enforces `Art. 118(2)(b),(2^3)` excluding `Art. 174(6)` top-up CASS and nonnegative taxable base (omitted by SpecB). **Gold combines both.**
7.  `div07_art121_122_123_123_1_complementary_gates` — **COMPLEMENTARY OMISSIONS**: SpecB enforces `Art. 121(1)` `year ≥ 2021` + bp precision and `Art. 122(6)-(7)` D212 exemptions; SpecA enforces `Art. 121` deadline/conditions, `Art. 122(5)` disability proration, `Art. 123(1^2)` 16% cap gain, and full `Art. 123^1` salary-only/May-25/duplicate gates. **Gold unifies all.**
8.  `div08_art130_2_1_pension_months_and_art131_3_exemption_proof` — **BUG IN SPECA**: SpecA grants `Art. 131` exemption without `Art. 131(3)(b)` payment proof and hardcodes 12 months on `Art. 130(2^1)` foreign pensions; SpecB enforces all 3 cumulative `Art. 131(3)` conditions for both methods, checks `Art. 131(4)` duplicate `(country, incomeKind)` keys, and parameterizes `months`. **Gold follows SpecB + SpecA's missing-FX block.**
9.  `div09_art136_148_151_cas_optin_floor_and_midyear_edge` — **BUGS IN BOTH SPECS**: SpecA omits `Art. 136` nexus, omits `Art. 148(4)` below-12-MW voluntary opt-in, and clamps invalid `chosenBase < floor` instead of blocking; SpecB fails to guard `Art. 151(3)` `months = 0` (`> 0` CAS on 0 months!) and `months > 12`, and omits `Art. 151(4)` non-refundability. **Gold fixes both bugs.**
10. `div10_art174_9b_loss_with_art180_and_sports_recapture` — **BUG IN SPECA + OMISSION IN SPECB**: On zero/negative PFA net with same-year `Art. 180` opt-in, SpecA returns `0` CASS instead of `10% * 6 MW` (`Art. 174(9)(b)` / `Art. 180(2)`); SpecB omits `Art. 174(11)-(12)` multi-payer sports excess CASS refund + `10%` PIT recapture. **Gold fixes SpecA bug and keeps SpecA sports recapture + SpecB explicit `Art. 174(7)-(8)` waivers.**
11. `div11_art220_8_historical_text_fidelity_vs_60mw_hardcode` — **CORPUS FIDELITY BUG IN SPECA + YEAR GATE OMISSION IN SPECB**: Verbatim `Art. 220^8(1),(2),(7)` refer pre-2026 rules to historical texts absent from the 2026-12-10 snapshot (`60 MW` is NOT in `T06.tree`!). SpecA hardcodes `60 MW` for all `≤ 2025` and returns `true` for 2024 `Art. 180` options; SpecB properly blocks pre-2025 `Art. 180` options with `.missing [.historicalText 180 2]` but omits a year gate in `art174Base`. **Gold enforces strict corpus fidelity (`≥ 2026 => 72 MW`, `< 2026 => .blocked (.missing [.historicalText 170 1])`).**
12. `div12_art182_1_payer_gate_and_art174_1_interaction` — **OMISSION IN SPECB**: Verbatim `Art. 182^1(1)` restricts dependant CASS opt-in to individuals who owe CASS on `Art. 155(1)` income (`payerOwesOwnCass`); SpecB omits this gate and omits `Art. 174^1(9)-(11)` withholding-match D212 exemption & non-double-crediting of `Art. 180`. **Gold enforces `Art. 182^1(1)` & full `Art. 174^1(1)-(11)`.**
13. `div13_legea_202_2026_heir_withdrawal_33pct_cap_and_holding` — **OMISSION IN SPECB + COMPLEMENTARY GATES**: SpecB blocks `Art. 11(2)(b)` heir lump-sum CEI withdrawal when `!pensionOpenedOrAge65` and omits `Art. 19 pct. 4, 7, 15, 16` 33% monthly salary ceiling & employee justifying document; SpecA omits `Art. 93(1)(e)` / `Art. 130(3^2)` holding-period taxability. **Gold unifies all `Legea 202/2026` rules.**
-/

/-! ## 0. Exact Rational Unit Bridges (`1 leu = 100 bani`) -/

/-- Exact conversion from `Nat` bani (SpecA) to `Rat` lei (SpecB). -/
def baniToLei (b : Nat) : Rat := (b : Rat) / 100

/-- Exact conversion from `Int` bani (SpecA) to `Rat` lei (SpecB). -/
def intBaniToLei (b : Int) : Rat := (b : Rat) / 100

/-- Exact conversion from 4-decimal `BnrRate` (SpecA) to `Rat` lei/EUR (SpecB). -/
def rateToLeiPerEur (r : BnrRate) : Rat := (r.ron4 : Rat) / 10000

private theorem eurCap_bridge (e : Nat) (r : BnrRate) :
    PitSscResidual_SpecA.eurWholeToBaniRat e r =
      100 * PitSscResidual_SpecB_Opus.eurCap (e : Rat) (rateToLeiPerEur r) := by
  unfold PitSscResidual_SpecA.eurWholeToBaniRat PitSscResidual_SpecB_Opus.eurCap rateToLeiPerEur
  rw [Rat.natCast_mul]
  grind

private theorem baniToLei_nonneg (b : Nat) : (0 : Rat) ≤ baniToLei b := by
  unfold baniToLei
  have h : (0 : Rat) ≤ (b : Rat) := Rat.natCast_nonneg
  grind

private theorem ymd_feb_mar_shift (y : Int) :
    ymd y 2 (daysInMonth y 2) = ymd y 3 1 - 1 := by
  have hmod : ∀ r : Fin 400,
      let yoe2 : Int := if r.val = 0 then 399 else (r.val : Int) - 1
      let d2 : Nat := if (r.val % 4 == 0 && r.val % 100 != 0) || (r.val == 0) then 29 else 28
      let era2 : Int := if r.val = 0 then -1 else 0
      era2 * 146097 + (yoe2 * 365 + yoe2 / 4 - yoe2 / 100 + 336 + (d2 : Int)) =
        ((r.val : Int) * 365 + (r.val : Int) / 4 - (r.val : Int) / 100) - 1 := by
    decide +kernel
  have hr_nn : 0 ≤ y % 400 := Int.emod_nonneg y (by omega)
  have hr_lt : y % 400 < 400 := Int.emod_lt_of_pos y (by omega)
  let rn : Nat := (y % 400).toNat
  have hrn_lt : rn < 400 := by omega
  have hrn_eq : (rn : Int) = y % 400 := by omega
  have hfin := hmod ⟨rn, hrn_lt⟩
  dsimp only at hfin
  unfold ymd daysInMonth isLeapYear
  have hm4 : (y % 4 == 0) = (rn % 4 == 0) := by
    by_cases h : y % 4 = 0
    · have h' : rn % 4 = 0 := by omega
      simp [h, h']
    · have h' : rn % 4 ≠ 0 := by omega
      rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
  have hm100 : (y % 100 != 0) = (rn % 100 != 0) := by
    by_cases h : y % 100 = 0
    · have h' : rn % 100 = 0 := by omega
      simp [h, h']
    · have h' : rn % 100 ≠ 0 := by omega
      rw [bne_iff_ne.mpr h, bne_iff_ne.mpr h']
  have hm400 : (y % 400 == 0) = (rn == 0) := by
    by_cases h : y % 400 = 0
    · have h' : rn = 0 := by omega
      simp [h, h']
    · have h' : rn ≠ 0 := by omega
      rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
  rw [hm4, hm100, hm400]
  have hyoe3 : y - y / 400 * 400 = (rn : Int) := by omega
  have hif2 : (2 : Nat) ≤ 2 := by omega
  have hif3 : ¬((3 : Nat) ≤ 2) := by omega
  have hgt2 : ¬((2 : Nat) > 2) := by omega
  have hgt3 : (3 : Nat) > 2 := by omega
  have h153_2 : (153 * (((2 : Nat) : Int) + 9) + 2) / 5 = 337 := by decide +kernel
  have h153_3 : (153 * (((3 : Nat) : Int) + -3) + 2) / 5 = 0 := by decide +kernel
  simp only [hif2, hif3, hgt2, hgt3, ↓reduceIte, h153_2, h153_3]
  by_cases h0 : rn = 0
  · have hq : (y - 1) / 400 = y / 400 - 1 := by omega
    have hyoe2 : y - 1 - (y - 1) / 400 * 400 = 399 := by omega
    simp only [h0, ↓reduceIte] at hfin ⊢
    have h399 : (399 : Int) * 365 + 399 / 4 - 399 / 100 = 145731 := by decide +kernel
    have hd29 : ((if (0 % 4 == 0 && 0 % 100 != 0 || 0 == 0) = true then 29 else 28 : Nat) : Int) = 29 := by
      decide +kernel
    rw [hyoe2, hq, hyoe3, h399, hd29, h0]
    grind
  · have hq : (y - 1) / 400 = y / 400 := by omega
    have hyoe2 : y - 1 - (y - 1) / 400 * 400 = (rn : Int) - 1 := by omega
    simp only [h0, ↓reduceIte, Int.zero_mul, Int.zero_add] at hfin ⊢
    rw [hyoe2, hq, hyoe3]
    grind

/-! ## Part I — 16 Universal Shared-Domain Equivalence Theorems (`E1`–`E16`) -/

/-- E1 (`Art. 59(2), (2^1), (3), (5), (7)`): Non-DTT 3-year tail, DTT emigration with foreign cert,
    and vital-interest / >183-day worldwide triggers agree identically between SpecA and SpecB. -/
theorem equiv_art59_worldwide_emigration_and_treaty
    (changeDay evalDay : Day) (changeYear evalYear : Nat) (hasDttCert : Bool) :
    (PitSscResidual_SpecA.evalArt59PitScope
        { status := .roDomiciledMovedToNonDttState changeYear, evalDay := evalDay, evalYear := evalYear }
      = .value .worldwide ↔
     PitSscResidual_SpecB_Opus.worldwideAfterEmigration
        { changeDay := changeDay, changeYear := (changeYear : Int), newStateHasTreaty := false }
        evalDay (evalYear : Int) = true) ∧
    (PitSscResidual_SpecA.evalArt59PitScope
        { status := .roDomiciledMovedToDttState changeDay true, evalDay := evalDay, evalYear := evalYear }
      = .value .worldwide ↔
     PitSscResidual_SpecB_Opus.worldwideAfterEmigration
        { changeDay := changeDay, changeYear := (changeYear : Int), newStateHasTreaty := true }
        evalDay (evalYear : Int) = true) ∧
    (PitSscResidual_SpecA.evalArt59PitScope
        { status := .foreignResidentVitalInterests hasDttCert, evalDay := evalDay, evalYear := evalYear }
      = .value .worldwide ↔
     (PitSscResidual_SpecB_Opus.worldwideFrom (.vitalInterests evalDay) hasDttCert).isSome = true) ∧
    (PitSscResidual_SpecA.evalArt59PitScope
        { status := .foreignResidentOver183Days, evalDay := evalDay, evalYear := evalYear }
      = .value .worldwide ↔
     (PitSscResidual_SpecB_Opus.worldwideFrom (.presence183 evalDay) hasDttCert).isSome = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [PitSscResidual_SpecA.evalArt59PitScope, PitSscResidual_SpecB_Opus.worldwideAfterEmigration,
               Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    split <;> simp <;> omega
  · simp only [PitSscResidual_SpecA.evalArt59PitScope, PitSscResidual_SpecB_Opus.worldwideAfterEmigration,
               ↓reduceIte, decide_eq_true_eq]
    by_cases hlt : evalDay < changeDay <;> simp [hlt]
  · cases hasDttCert <;>
      simp [PitSscResidual_SpecA.evalArt59PitScope, PitSscResidual_SpecB_Opus.worldwideFrom]
  · simp [PitSscResidual_SpecA.evalArt59PitScope, PitSscResidual_SpecB_Opus.worldwideFrom]

/-- E2 (`Art. 64(1)` & `Art. 65(1)-(2)`): 10% PIT on nonneg base and taxable period boundaries agree identically. -/
theorem equiv_art64_pit10_and_art65_tax_period
    (x : Rat) (hx : 0 ≤ x) (year : Nat) (deathDay : Option Day) :
    PitSscResidual_SpecA.art64StandardPit x = PitSscResidual_SpecB_Opus.pit10 x ∧
    (match PitSscResidual_SpecA.evalArt65TaxPeriod year deathDay,
           PitSscResidual_SpecB_Opus.taxPeriod (year : Int) deathDay with
     | .value a, .value b => (a.startDay, a.endDayIncl) = b
     | .blocked _, .blocked _ => True
     | _, _ => False) := by
  constructor
  · unfold PitSscResidual_SpecA.art64StandardPit PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.pitStandardRate PitSscResidual_SpecA.ratNonneg Rate.toRat
      PitSscResidual_SpecB_Opus.pit10
    split <;> grind
  · cases deathDay with
    | none =>
        simp [PitSscResidual_SpecA.evalArt65TaxPeriod, PitSscResidual_SpecB_Opus.taxPeriod]
    | some dd =>
        unfold PitSscResidual_SpecA.evalArt65TaxPeriod PitSscResidual_SpecB_Opus.taxPeriod
        dsimp only
        by_cases h1 : dd < ymd (year : Int) 1 1
        · have hnot : ¬(ymd (year : Int) 1 1 ≤ dd ∧ dd ≤ ymd (year : Int) 12 31) := by
            intro ⟨hle, _⟩; exact Int.not_le.mpr h1 hle
          simp [h1, hnot]
        · by_cases h2 : ymd (year : Int) 12 31 < dd
          · have hnot : ¬(ymd (year : Int) 1 1 ≤ dd ∧ dd ≤ ymd (year : Int) 12 31) := by
              intro ⟨_, hle⟩; exact Int.not_le.mpr h2 hle
            simp [h1, h2, hnot]
          · have hok : ymd (year : Int) 1 1 ≤ dd ∧ dd ≤ ymd (year : Int) 12 31 :=
              ⟨Int.not_lt.mp h1, Int.not_lt.mp h2⟩
            simp [h1, h2, hok]

/-- E3 (`Art. 68(5)(n)` & `Art. 68(1),(5)(a)-(b),(6)`): Both specs block FX non-bank loan interest with the
    exact same `.unresolvedRef 680514`, and agree `100x` on ordinary expenses + scholarships + protocol. -/
theorem equiv_art68_fx_unresolved_ref_and_ordinary_base
    (gross ord schol proto : Nat) (eurRon : Rat) (heur : 0 ≤ eurRon) (fxLei : Rat) (hfx : 0 < fxLei) :
    let fA_fx : PitSscResidual_SpecA.Art68DeductionCapFacts := {
      grossIncomeBani := gross, fullyDeductibleOtherExpensesBani := ord
      privateScholarshipsBani := schol, protocolExpensesBani := proto
      staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, peppContributionBani := 0
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0
      gymSubscriptionBani := 0, personalEtfAcqBani := 0
      vehicleExpensesBani := 0, vehicleExclusiveOrExempt := false
      ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := true, bnrRateEur := none }
    let fB_fx : PitSscResidual_SpecB_Opus.IndependentRealInput := {
      incomeYear := 2026, grossIncome := baniToLei gross, ordinaryDeductible := baniToLei ord
      privateScholarships := baniToLei schol, protocol := baniToLei proto
      socialExpenses := 0, salaryFund := 0, voluntaryPension := 0, occupationalPension := 0
      peppContributions := 0, healthInsurance := 0, professionalAssociationDues := 0
      professionalBodyContributions := 0, sportSubscriptions := 0, etfPurchases := 0
      nonBankLoanInterestLei := 0, bnrReferenceInterestCap := 0
      nonBankLoanInterestFx := fxLei, mixedUseVehicleCosts := 0, ceiDContributions := 0, eurRon := eurRon }
    (PitSscResidual_SpecA.evalArt68DeductionCaps fA_fx = .blocked (.unresolvedRef 680514) ∧
     PitSscResidual_SpecB_Opus.art68NetIncome fB_fx = .blocked (.unresolvedRef 680514)) ∧
    (∀ resA resB,
      PitSscResidual_SpecA.evalArt68DeductionCaps { fA_fx with hasFxNonBankInterest := false } = .value resA →
      PitSscResidual_SpecB_Opus.art68NetIncome { fB_fx with nonBankLoanInterestFx := 0 } = .value resB →
      resA.netIncomeBani = 100 * resB) := by
  dsimp only
  constructor
  · constructor
    · simp [PitSscResidual_SpecA.evalArt68DeductionCaps, PitSscResidual_SpecA.unresolvedRefIdArt68_5_n]
    · simp [PitSscResidual_SpecB_Opus.art68NetIncome, hfx]
  · intro resA resB hA hB
    unfold PitSscResidual_SpecA.evalArt68DeductionCaps at hA
    unfold PitSscResidual_SpecB_Opus.art68NetIncome PitSscResidual_SpecB_Opus.art68CalcBase
      PitSscResidual_SpecB_Opus.art68OtherDeductible PitSscResidual_SpecB_Opus.eurCap
      PitSscResidual_SpecB_Opus.rmin PitSscResidual_SpecB_Opus.rmax at hB
    simp only [Bool.false_eq_true, ↓reduceIte, gt_iff_lt, Nat.lt_irrefl, Bool.or_self] at hA
    have h0 : ¬((0 : Rat) < 0) := by decide +kernel
    simp only [h0, ↓reduceIte, false_and] at hB
    cases hA
    cases hB
    unfold PitSscResidual_SpecA.ratNonneg PitSscResidual_SpecA.ratMin PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.scholarshipCapRate PitSscResidual_SpecA.protocolCapRate
      PitSscResidual_SpecA.socialExpenseCapRate PitSscResidual_SpecA.profOrgCapRate
      PitSscResidual_SpecA.vehicleMixedCapRate Rate.toRat baniToLei
    have hgross : (0 : Rat) ≤ (gross : Rat) := Rat.natCast_nonneg
    have hord : (0 : Rat) ≤ (ord : Rat) := Rat.natCast_nonneg
    have hschol : (0 : Rat) ≤ (schol : Rat) := Rat.natCast_nonneg
    have hproto : (0 : Rat) ≤ (proto : Rat) := Rat.natCast_nonneg
    have h0le0 : (0 : Rat) ≤ 0 := Rat.le_refl
    have h0leG : (0 : Rat) ≤ ((gross : Rat) / 100) * 5 / 100 := by grind
    have h400 : (0 : Rat) ≤ 400 * eurRon := by grind
    have h4000 : (0 : Rat) ≤ 4000 * eurRon := by grind
    have h100 : (0 : Rat) ≤ 100 * eurRon := by grind
    have h0div2 : (0 : Rat) / 2 = 0 := by decide +kernel
    have h0div100 : (0 : Rat) / 100 = 0 := by decide +kernel
    have h0n : ((0 : Nat) : Rat) = 0 := rfl
    simp only [h0n, Rat.zero_mul, h0div2, h0div100, Rat.add_zero, h0le0, h0leG, h400, h4000, h100, ↓reduceIte]
    by_cases hneg : (gross : Rat) - (ord : Rat) ≤ 0
    · have hnegB : (gross : Rat) / 100 - (ord : Rat) / 100 ≤ 0 := by grind
      simp only [hneg, hnegB, ↓reduceIte]
      split <;> split <;> split <;> split <;> grind
    · have hposB : ¬((gross : Rat) / 100 - (ord : Rat) / 100 ≤ 0) := by grind
      simp only [hneg, hposB, ↓reduceIte]
      split <;> split <;> split <;> split <;> grind

/-- E4 (`Art. 68^1(3)` sports & `Art. 68^2(3)` / `Art. 123(8)` ANRP): Sports 10% withholding on `gross - CASS`
    (within the 72 MW cap) and ANRP 10% advance + annual balance agree with exact `100x` scaling. -/
theorem equiv_art68_1_sports_and_art68_2_anrp
    (gross mw annualPit : Nat) (hcap : gross ≤ 72 * mw) (criteria : Nat) (hcrit : 4 ≤ criteria) :
    let cassBani := (gross : Rat) / 10
    let spB := PitSscResidual_SpecB_Opus.sportsWithholding (baniToLei gross) 0 (baniToLei mw)
    let anrpA := PitSscResidual_SpecA.evalArt68_2Anrp {
      grossPaymentBani := gross, isOriginalOwnerOrHeir := false
      art7CriteriaMetCount := criteria, annualRealSystemPitDueBani := annualPit }
    (100 * spB.1 = cassBani ∧
     100 * spB.2 = PitSscResidual_SpecA.applyRateRat PitSscResidual_SpecA.pitStandardRate ((gross : Rat) - cassBani)) ∧
    (anrpA.advanceWithheldByCecBankBani = 100 * PitSscResidual_SpecB_Opus.anrpAdvance (baniToLei gross) ∧
     anrpA.annualSettlementDiffBani =
       100 * PitSscResidual_SpecB_Opus.annualBalanceAfterAdvances (baniToLei annualPit)
               [PitSscResidual_SpecB_Opus.anrpAdvance (baniToLei gross)]) := by
  dsimp only
  have hg : (0 : Rat) ≤ (gross : Rat) := Rat.natCast_nonneg
  have hle : (gross : Rat) ≤ 72 * (mw : Rat) := by
    have : (gross : Rat) ≤ ((72 * mw : Nat) : Rat) := Rat.natCast_le_natCast.mpr hcap
    rw [Rat.natCast_mul] at this
    exact this
  constructor
  · unfold PitSscResidual_SpecB_Opus.sportsWithholding PitSscResidual_SpecB_Opus.sportsCassBase
      PitSscResidual_SpecB_Opus.cass10 PitSscResidual_SpecB_Opus.pit10
      PitSscResidual_SpecB_Opus.rmin PitSscResidual_SpecB_Opus.rmax
      PitSscResidual_SpecA.applyRateRat PitSscResidual_SpecA.pitStandardRate Rate.toRat baniToLei
    dsimp only
    split <;> split <;> grind
  · unfold PitSscResidual_SpecA.evalArt68_2Anrp PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.pitStandardRate Rate.toRat
      PitSscResidual_SpecB_Opus.anrpAdvance PitSscResidual_SpecB_Opus.annualBalanceAfterAdvances
      PitSscResidual_SpecB_Opus.lsum PitSscResidual_SpecB_Opus.pit10 baniToLei
    simp only [Bool.not_false, Bool.true_and, decide_eq_true hcrit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    constructor
    · grind
    · simp only [PitSscResidual_SpecB_Opus.lsum, Rat.add_zero]
      grind

/-- E5 (`Art. 68^3` & `Art. 85`): Accommodation 30% flat deduction (7% effective PIT), platform exclusion,
    and `1..7` room gate match identically between SpecA and SpecB. -/
theorem equiv_art68_3_accommodation_and_art85_short_term_rooms
    (booked platform rooms : Nat) (hplat : platform ≤ booked) :
    (PitSscResidual_SpecA.evalArt68_3Accommodation
        { grossReceiptsBani := booked, platformCommissionRetainedBani := platform }).finalAnnualPitBani =
      100 * PitSscResidual_SpecB_Opus.accommodationTax (baniToLei booked) (baniToLei platform) ∧
    (1 ≤ rooms ∧ rooms ≤ 7 →
      match PitSscResidual_SpecA.evalArt85ShortTermRooms
              { roomsCount := rooms, grossReceiptsBani := booked, platformCommissionRetainedBani := platform },
            PitSscResidual_SpecB_Opus.art85ShortTermTax rooms false (baniToLei booked) (baniToLei platform) with
      | .value resA, .value taxB => resA.finalAnnualPitBani = 100 * taxB
      | _, _ => False) := by
  have hle : (platform : Rat) ≤ (booked : Rat) := Rat.natCast_le_natCast.mpr hplat
  constructor
  · unfold PitSscResidual_SpecA.evalArt68_3Accommodation PitSscResidual_SpecA.ratNonneg
      PitSscResidual_SpecA.applyRateRat PitSscResidual_SpecA.shortTermAccommDedRate
      PitSscResidual_SpecA.pitStandardRate Rate.toRat
      PitSscResidual_SpecB_Opus.accommodationTax PitSscResidual_SpecB_Opus.pit10
      PitSscResidual_SpecB_Opus.net30 baniToLei
    dsimp only
    split <;> grind
  · intro ⟨hr1, hr7⟩
    unfold PitSscResidual_SpecA.evalArt85ShortTermRooms PitSscResidual_SpecB_Opus.art85ShortTermTax
    have h0 : (rooms == 0) = false := by
      cases rooms with
      | zero => omega
      | succ _ => rfl
    have hgt : ¬(7 < rooms) := by omega
    have hlt1 : ¬(rooms < 1) := by omega
    simp only [h0, hgt, hlt1, or_self, Bool.false_eq_true, ↓reduceIte]
    unfold PitSscResidual_SpecA.ratNonneg PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.shortTermAccommDedRate PitSscResidual_SpecA.pitStandardRate Rate.toRat
      PitSscResidual_SpecB_Opus.pit10 PitSscResidual_SpecB_Opus.net30 baniToLei
    split <;> grind

/-- E6 (`Art. 69(5),(6),(9)` & `Art. 69^2(1)`): The strict `> EUR 25,000` real-system switch and
    prorated norm 10% PIT (for a valid published norm `≥ 12 MW`, `0 < yearDays`, `activeDays ≤ yearDays`) agree. -/
theorem equiv_art69_threshold_25k_proration_and_norm_tax
    (prevGross : Nat) (hpos : 0 < prevGross) (avgRate : BnrRate)
    (norm mw activeDays yearDays : Nat)
    (hfloor : 12 * mw ≤ norm) (hyd : 0 < yearDays) (had : activeDays ≤ yearDays) :
    (PitSscResidual_SpecA.evalArt69NormEligibility {
      isLiberalProfession := false, inNomenclatorCaen := true, hasMixedNonNormActivity := false
      priorYearGrossBani := prevGross, priorYearBnrAnnualAvg := some avgRate
      optedRealSystemYear := none, evalYear := 2026, filedReturnToNormRequest := false
    } = .value .mandatoryRealSystem ↔
     PitSscResidual_SpecB_Opus.art69_9ForcesReal (baniToLei prevGross) (rateToLeiPerEur avgRate) = true) ∧
    (match PitSscResidual_SpecA.evalArt69NormTax {
      publishedNormsBani := [norm], jan1MinWageBani := mw
      activeDaysInYear := activeDays, totalDaysInYear := yearDays
      correctionFactorNum := 100, correctionFactorDen := 100
    } with
    | .value resA =>
        resA.annualPitBani =
          100 * PitSscResidual_SpecB_Opus.art69_2Tax
                  (PitSscResidual_SpecB_Opus.proratedNorm (baniToLei norm) activeDays yearDays)
    | _ => False) := by
  constructor
  · unfold PitSscResidual_SpecA.evalArt69NormEligibility PitSscResidual_SpecB_Opus.art69_9ForcesReal
    have hne : (prevGross == 0) = false := by
      cases prevGross with
      | zero => omega
      | succ _ => rfl
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne, decide_eq_true_eq]
    have hbr := eurCap_bridge 25000 avgRate
    unfold PitSscResidual_SpecB_Opus.eurCap at hbr
    unfold baniToLei
    rw [hbr]
    split <;> simp <;> grind
  · unfold PitSscResidual_SpecA.evalArt69NormTax
    have hy0 : (yearDays == 0) = false := by
      cases yearDays with
      | zero => omega
      | succ _ => rfl
    have hlt : ¬(yearDays < activeDays) := by omega
    have hnf : ¬(norm < 12 * mw) := by omega
    simp only [hy0, Bool.false_or, hlt, decide_false, ↓reduceIte,
               List.foldl_cons, List.foldl_nil, hnf, Nat.zero_add]
    unfold PitSscResidual_SpecA.applyRateRat PitSscResidual_SpecA.pitStandardRate Rate.toRat
      PitSscResidual_SpecB_Opus.art69_2Tax PitSscResidual_SpecB_Opus.pit10
      PitSscResidual_SpecB_Opus.proratedNorm baniToLei
    grind

/-- E7 (`Arts. 72, 72^1` IP & `Arts. 84, 84^1` Rental): Standard 40%-flat IP, heirs OGC-deduction IP,
    private rental, arenda withholding, Art. 84^1 cash withholding, and Art. 84^1(8) in-kind D212 all agree. -/
theorem equiv_art72_ip_and_art84_rental_channels
    (gross ogc rent tenantExp : Nat) (hogc : ogc ≤ gross) :
    (PitSscResidual_SpecA.evalIpIncome {
      grossBani := gross, category := .standardCreator, ogcFeesBani := 0
      payerHasBookkeepingObligation := true, payeeIsAssociationOrBookkeepingEntity := false
      optedRealSystemArt73 := false }).pitDueBani =
      100 * PitSscResidual_SpecB_Opus.art72Withholding .standard (baniToLei gross) false ∧
    (PitSscResidual_SpecA.evalIpIncome {
      grossBani := gross, category := .heirsExploitation, ogcFeesBani := ogc
      payerHasBookkeepingObligation := false, payeeIsAssociationOrBookkeepingEntity := false
      optedRealSystemArt73 := false }).pitDueBani =
      100 * PitSscResidual_SpecB_Opus.art72_1AnnualTax (.heirsResaleOrPrivateCopy (baniToLei ogc)) (baniToLei gross) ∧
    (PitSscResidual_SpecA.evalArt84Rental {
      channel := .individualTenantArt84, contractualRentBani := rent
      landlordExpensesPaidByTenantBani := tenantExp }).pitDueBani =
      100 * PitSscResidual_SpecB_Opus.privateRentalTax ⟨baniToLei rent, baniToLei tenantExp⟩ ∧
    (PitSscResidual_SpecA.evalArt84Rental {
      channel := .agriculturalLeaseArendaArt84, contractualRentBani := rent
      landlordExpensesPaidByTenantBani := 0 }).pitDueBani =
      100 * PitSscResidual_SpecB_Opus.arendaWithholding (baniToLei rent) ∧
    (PitSscResidual_SpecB_Opus.art84_1Withholding .money (baniToLei rent) =
      some ((PitSscResidual_SpecA.evalArt84Rental {
        channel := .legalPersonPayerCashArt84_1, contractualRentBani := rent
        landlordExpensesPaidByTenantBani := 0 }).pitDueBani / 100)) ∧
    (PitSscResidual_SpecB_Opus.art84_1Withholding .inKindOnly (baniToLei rent) = none ∧
     (PitSscResidual_SpecA.evalArt84Rental {
        channel := .legalPersonPayerInKindOrDepositArt84_1_8, contractualRentBani := rent
        landlordExpensesPaidByTenantBani := 0 }).withheldFinalByPayer = false) := by
  have hogcR : (ogc : Rat) ≤ (gross : Rat) := Rat.natCast_le_natCast.mpr hogc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold PitSscResidual_SpecA.evalIpIncome PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.ipFlatDedRate PitSscResidual_SpecA.pitStandardRate Rate.toRat
      PitSscResidual_SpecB_Opus.art72Withholding PitSscResidual_SpecB_Opus.ipNet
      PitSscResidual_SpecB_Opus.pit10 PitSscResidual_SpecB_Opus.net40 baniToLei
    simp only [Bool.false_eq_true, ↓reduceIte]
    grind
  · unfold PitSscResidual_SpecA.evalIpIncome PitSscResidual_SpecA.ratNonneg
      PitSscResidual_SpecA.applyRateRat PitSscResidual_SpecA.pitStandardRate Rate.toRat
      PitSscResidual_SpecB_Opus.art72_1AnnualTax PitSscResidual_SpecB_Opus.ipNet
      PitSscResidual_SpecB_Opus.pit10 baniToLei
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> grind
  · unfold PitSscResidual_SpecA.evalArt84Rental PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.rentalFlatDedRate PitSscResidual_SpecA.pitStandardRate Rate.toRat
      PitSscResidual_SpecB_Opus.privateRentalTax PitSscResidual_SpecB_Opus.privateRentalNet
      PitSscResidual_SpecB_Opus.pit10 PitSscResidual_SpecB_Opus.net20 baniToLei
    grind
  · unfold PitSscResidual_SpecA.evalArt84Rental PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.rentalFlatDedRate PitSscResidual_SpecA.pitStandardRate Rate.toRat
      PitSscResidual_SpecB_Opus.arendaWithholding PitSscResidual_SpecB_Opus.pit10
      PitSscResidual_SpecB_Opus.net20 baniToLei
    grind
  · unfold PitSscResidual_SpecA.evalArt84Rental PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.rentalFlatDedRate PitSscResidual_SpecA.pitStandardRate Rate.toRat
      PitSscResidual_SpecB_Opus.art84_1Withholding PitSscResidual_SpecB_Opus.pit10
      PitSscResidual_SpecB_Opus.net20 baniToLei
    congr 1; grind
  · simp [PitSscResidual_SpecB_Opus.art84_1Withholding, PitSscResidual_SpecA.evalArt84Rental]

/-- E8 (`Art. 118(4)` & `Art. 118(2)(b),(2^4)`): Single-vintage 5-year 70%-capped loss carry-forward and
    nonnegative SSC deduction agree identically across SpecA and SpecB. -/
theorem equiv_art118_loss_cap_and_ssc_deduction_nonneg
    (curYear origYear netBani lossBani : Nat)
    (hwin : origYear < curYear ∧ curYear ≤ origYear + 5)
    (recalcNet cas cass : Rat) (hnet : 0 ≤ recalcNet) (hcas : 0 ≤ cas) (hcass : 0 ≤ cass) :
    (PitSscResidual_SpecA.evalArt118LossCarryforward curYear (netBani : Int)
        [{ originYear := origYear, remainingBani := lossBani }]).recalculatedNetBani =
      100 * PitSscResidual_SpecB_Opus.netAfterLosses (curYear : Int) (baniToLei netBani)
              [⟨(origYear : Int), baniToLei lossBani⟩] ∧
    PitSscResidual_SpecA.art118TaxableBaseAfterSsc recalcNet cas cass =
      PitSscResidual_SpecB_Opus.art118Taxable recalcNet cas cass := by
  constructor
  · unfold PitSscResidual_SpecA.evalArt118LossCarryforward PitSscResidual_SpecB_Opus.netAfterLosses
      PitSscResidual_SpecB_Opus.compensate PitSscResidual_SpecB_Opus.lossCap
      PitSscResidual_SpecA.ratNonneg PitSscResidual_SpecA.ratMin PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.lossCarryforwardCapRate Rate.toRat
      PitSscResidual_SpecB_Opus.rmin PitSscResidual_SpecB_Opus.rmax baniToLei
    have hAwin : (decide (origYear < curYear) && decide (curYear ≤ origYear + 5)) = true := by
      simp [hwin.1, hwin.2]
    have hBwin : (curYear : Int) - 5 ≤ (origYear : Int) ∧ (origYear : Int) < (curYear : Int) := by omega
    simp only [List.foldl_cons, List.foldl_nil, hAwin, ↓reduceIte, hBwin, and_self, Nat.zero_add,
               PitSscResidual_SpecB_Opus.compensate]
    have hn : (0 : Rat) ≤ (netBani : Rat) := Rat.natCast_nonneg
    have hl : (0 : Rat) ≤ (lossBani : Rat) := Rat.natCast_nonneg
    have hcast : ((netBani : Int) : Rat) = (netBani : Rat) := rfl
    rw [hcast]
    by_cases hnz : netBani = 0
    · subst hnz
      have h0n : ((0 : Nat) : Rat) = 0 := rfl
      have h0d : ((0 : Rat) / 100) = 0 := by decide +kernel
      have h010 : ((0 : Rat) / 10) = 0 := by decide +kernel
      simp only [Int.ofNat_zero, h0n, h0d, Rat.zero_mul, h010,
                 Rat.add_zero, Rat.le_refl, ↓reduceIte]
      have h0le : (0 : Rat) ≤ (lossBani : Rat) / 100 := by grind
      split <;> grind
    · have hposN : 0 < netBani := Nat.pos_of_ne_zero hnz
      have hposR : (0 : Rat) < (netBani : Rat) := Rat.natCast_pos.mpr hposN
      have hnotA : ¬((netBani : Rat) ≤ 0) := by grind
      have hnotI : ¬((netBani : Int) ≤ 0) := by omega
      have hcapPos : (0 : Rat) ≤ ((netBani : Rat) / 100) * 7 / 10 := by grind
      simp only [hnotA, hnotI, hcapPos, ↓reduceIte, Rat.add_zero]
      split <;> split <;> grind
  · unfold PitSscResidual_SpecA.art118TaxableBaseAfterSsc PitSscResidual_SpecA.ratNonneg
      PitSscResidual_SpecA.ratMin PitSscResidual_SpecB_Opus.art118Taxable
      PitSscResidual_SpecB_Opus.deductibleContributions PitSscResidual_SpecB_Opus.rmin
      PitSscResidual_SpecB_Opus.rmax
    by_cases h1 : recalcNet ≤ 0
    · have h0 : recalcNet = 0 := by grind
      subst h0
      by_cases h2 : cas ≤ 0 <;> by_cases h3 : cass ≤ 0 <;>
        simp [h2, h3] <;> split <;> split <;> grind
    · by_cases h2 : cas ≤ 0 <;> by_cases h3 : cass ≤ 0 <;>
        simp [h1, h2, h3] <;> split <;> split <;> grind

/-- E9 (`Arts. 121(1), 122(3), 123(1), 123^1(1)`): Bonification (`≥ 2021`, `≤ 10%`), D212 May 25 due date,
    annual 10% tax, and `≤ 3.5%` NGO redirection agree identically on their shared domain. -/
theorem equiv_art121_art122_art123_and_art123_1_shared
    (year : Nat) (hy : 2021 ≤ year) (liab pct permille : Nat) (hpct : pct ≤ 10) (hpm : permille ≤ 35) :
    (match PitSscResidual_SpecA.evalArt121Bonification {
      liabilityBani := liab, enactedBudgetRatePct := some pct
      paidWithinBudgetDeadline := true, meetsBudgetLawConditions := true },
      PitSscResidual_SpecB_Opus.art121Bonus (year : Int) (baniToLei liab) (100 * pct) with
    | .value a, .value b => a.bonificationBani = 100 * b
    | _, _ => False) ∧
    PitSscResidual_SpecA.d212DeadlineDay year = PitSscResidual_SpecB_Opus.d212Due (year : Int) ∧
    (PitSscResidual_SpecA.evalArt123Settlement {
      art118TaxableBaseBani := liab, art119NetCapGainBani := 0
      nonWithheldRentAndIpNetBani := 0, advanceWithheldArt68_2Bani := 0 }).grossAnnualPitBani =
      100 * PitSscResidual_SpecB_Opus.art123AnnualTax (baniToLei liab) ∧
    (match PitSscResidual_SpecA.evalArt123_1Redirection {
      isSalaryOrAssimilatedArt78_82 := true, annualSalaryPitBani := liab
      requestedRatePerMille := permille, durationYears := 1, beneficiaryInAnafRegistry := true
      alreadyRedirectedSamePeriodSource := false, filingDay := ymd ((year + 1 : Nat) : Int) 5 25
      incomeYear := year, viaEmployerWithholdingOption := false },
      PitSscResidual_SpecB_Opus.ngoRedirect (baniToLei liab) permille with
    | .value a, .value b => a.redirectedAmountBani = 100 * b
    | _, _ => False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PitSscResidual_SpecA.evalArt121Bonification PitSscResidual_SpecB_Opus.art121Bonus baniToLei
    have h1 : ¬(10 < pct) := by omega
    have h2 : ¬((year : Int) < 2021) := by omega
    have h3 : ¬(1000 < 100 * pct) := by omega
    simp only [h1, h2, h3, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [Rat.natCast_mul]; grind
  · unfold PitSscResidual_SpecA.d212DeadlineDay PitSscResidual_SpecB_Opus.d212Due
    have hcast : ((year + 1 : Nat) : Int) = (year : Int) + 1 := by omega
    rw [hcast]
  · unfold PitSscResidual_SpecA.evalArt123Settlement PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.pitStandardRate PitSscResidual_SpecA.capGainAnnualRate Rate.toRat
      PitSscResidual_SpecB_Opus.art123AnnualTax PitSscResidual_SpecB_Opus.pit10
      PitSscResidual_SpecB_Opus.rmax baniToLei
    have hnn : (0 : Rat) ≤ (liab : Rat) := Rat.natCast_nonneg
    split <;> grind
  · unfold PitSscResidual_SpecA.evalArt123_1Redirection PitSscResidual_SpecB_Opus.ngoRedirect
      PitSscResidual_SpecA.d212DeadlineDay baniToLei
    have h1 : ¬(35 < permille) := by omega
    have h2 : ¬(ymd ((year + 1 : Nat) : Int) 5 25 < ymd ((year + 1 : Nat) : Int) 5 25) :=
      Int.lt_irrefl _
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
               Bool.true_and, Nat.reduceBEq]
    have h12 : ¬(2 < 1) := by omega
    simp only [h12, decide_false, Bool.false_eq_true, ↓reduceIte]
    grind

/-- E10 (`Art. 124` & `Art. 125(4),(8),(9)`): Co-owner share allocation (known & equal split),
    universal end-of-February association deadline (including leap years!), and CIT/micro non-carryforward agree. -/
theorem equiv_art124_coownership_and_art125_association
    (net : Rat) (num den owners incomeYear : Nat)
    (hden : 0 < den) (hnum : num ≤ den) (hown : 0 < owners) :
    PitSscResidual_SpecA.evalArt124CoOwnerShare net (some (num, den)) owners =
      PitSscResidual_SpecB_Opus.coOwnerShare net (some ((num : Rat) / (den : Rat))) owners ∧
    PitSscResidual_SpecA.evalArt124CoOwnerShare net none owners =
      PitSscResidual_SpecB_Opus.coOwnerShare net none owners ∧
    (match PitSscResidual_SpecA.evalArt125Association incomeYear .individualsOnlyRealSystem net 1 2 with
     | .value resA => resA.annualDistributionDeadline = PitSscResidual_SpecB_Opus.associationReturnDue (incomeYear : Int)
     | _ => False) ∧
    PitSscResidual_SpecB_Opus.associationLossCarries .withCitPayer = false ∧
    PitSscResidual_SpecB_Opus.associationLossCarries .withMicroPayer = false := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · unfold PitSscResidual_SpecA.evalArt124CoOwnerShare PitSscResidual_SpecB_Opus.coOwnerShare
    have hd0 : (den == 0) = false := by
      cases den with
      | zero => omega
      | succ _ => rfl
    have hlt : ¬(den < num) := by omega
    simp only [hd0, hlt, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    congr 1; grind
  · unfold PitSscResidual_SpecA.evalArt124CoOwnerShare PitSscResidual_SpecB_Opus.coOwnerShare
    have ho0 : (owners == 0) = false := by
      cases owners with
      | zero => omega
      | succ _ => rfl
    have ho0' : owners ≠ 0 := by omega
    simp [ho0, ho0']
  · unfold PitSscResidual_SpecA.evalArt125Association PitSscResidual_SpecB_Opus.associationReturnDue
    simp only [Nat.reduceBEq, Nat.reduceLT, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hcast : ((incomeYear + 1 : Nat) : Int) = (incomeYear : Int) + 1 := by omega
    rw [hcast]
    exact ymd_feb_mar_shift ((incomeYear : Int) + 1)

/-- E11 (`Arts. 126, 128, 131`): PE net income, all 32 Boolean combinations of `Art. 128` EU/EEA deduction
    eligibility, and `Art. 131(1),(3),(4)` credit method cap agree identically between SpecA and SpecB. -/
theorem equiv_art126_pe_art128_eu_eea_and_art131_credit_method
    (peGross peDed : Nat)
    (eu eea info doc dedHome : Bool)
    (baseBani paidBani : Nat) (inArt61 proofPaid : Bool) :
    (PitSscResidual_SpecA.evalArt126NonResidentPePfa peGross peDed).1 =
      100 * PitSscResidual_SpecB_Opus.peNetIncome (baniToLei peGross) (baniToLei peDed) ∧
    PitSscResidual_SpecA.evalArt128EuEeaDeductionEligibility {
      isEuMemberResident := eu, isEeaNonEuResident := eea
      hasRoInfoExchangeInstrument := info, hasJustifyingDocuments := doc
      alreadyDeductedInHomeState := dedHome } =
      PitSscResidual_SpecB_Opus.art128DeductionsAllowed eu eea info doc (!dedHome) ∧
    (match PitSscResidual_SpecA.evalArt131ForeignRelief {
      method := .creditMethod, incomeInArt61Category := inArt61, hasProofForeignTaxPaid := proofPaid
      foreignIncomeTaxableRoBani := baseBani, roTaxRateOnCategory := PitSscResidual_SpecA.pitStandardRate
      foreignTaxPaidRonBani := some paidBani } with
    | .value resA =>
        let itemB : PitSscResidual_SpecB_Opus.ForeignIncomeItem := {
          country := 1, incomeKind := 1
          roTaxOnItem := PitSscResidual_SpecB_Opus.pit10 (baniToLei baseBani)
          foreignTaxPaid := baniToLei paidBani
          treatyApplies := true, paymentProven := proofPaid
          art61Category := inArt61, method := .credit }
        resA.foreignTaxCreditAllowedBani = 100 * PitSscResidual_SpecB_Opus.foreignTaxCredit itemB ∧
        resA.netRoTaxPayableBani = 100 * PitSscResidual_SpecB_Opus.roTaxAfterRelief itemB
    | _ => False) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold PitSscResidual_SpecA.evalArt126NonResidentPePfa PitSscResidual_SpecB_Opus.peNetIncome baniToLei
    grind
  · cases eu <;> cases eea <;> cases info <;> cases doc <;> cases dedHome <;> decide +kernel
  · unfold PitSscResidual_SpecA.evalArt131ForeignRelief
    have hce : (PitSscResidual_SpecB_Opus.TreatyMethod.credit == .exemption) = false := by decide +kernel
    have hcc : (PitSscResidual_SpecB_Opus.TreatyMethod.credit == .credit) = true := by decide +kernel
    cases inArt61 <;> cases proofPaid
    · simp only [Bool.not_false, Bool.or_true, ↓reduceIte]
      unfold PitSscResidual_SpecB_Opus.roTaxAfterRelief
      unfold PitSscResidual_SpecB_Opus.foreignTaxCredit
        PitSscResidual_SpecB_Opus.reliefConditions PitSscResidual_SpecB_Opus.pit10
        PitSscResidual_SpecA.applyRateRat PitSscResidual_SpecA.pitStandardRate Rate.toRat baniToLei
      simp only [hce, hcc, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      constructor <;> grind
    · simp only [Bool.not_false, Bool.not_true, Bool.true_or, ↓reduceIte]
      unfold PitSscResidual_SpecB_Opus.roTaxAfterRelief
      unfold PitSscResidual_SpecB_Opus.foreignTaxCredit
        PitSscResidual_SpecB_Opus.reliefConditions PitSscResidual_SpecB_Opus.pit10
        PitSscResidual_SpecA.applyRateRat PitSscResidual_SpecA.pitStandardRate Rate.toRat baniToLei
      simp only [hce, hcc, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      constructor <;> grind
    · simp only [Bool.not_true, Bool.not_false, Bool.or_true, ↓reduceIte]
      unfold PitSscResidual_SpecB_Opus.roTaxAfterRelief
      unfold PitSscResidual_SpecB_Opus.foreignTaxCredit
        PitSscResidual_SpecB_Opus.reliefConditions PitSscResidual_SpecB_Opus.pit10
        PitSscResidual_SpecA.applyRateRat PitSscResidual_SpecA.pitStandardRate Rate.toRat baniToLei
      simp only [hce, hcc, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      constructor <;> grind
    · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      unfold PitSscResidual_SpecB_Opus.roTaxAfterRelief
      unfold PitSscResidual_SpecB_Opus.foreignTaxCredit
        PitSscResidual_SpecB_Opus.reliefConditions PitSscResidual_SpecB_Opus.rmin
        PitSscResidual_SpecB_Opus.pit10 PitSscResidual_SpecA.applyRateRat
        PitSscResidual_SpecA.pitStandardRate PitSscResidual_SpecA.ratMin Rate.toRat baniToLei
      simp only [hce, hcc, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      constructor <;> (split <;> split <;> grind)

/-- E12 (`Arts. 137(1), 148, 150, 151(1)`): CAS coverage/exemptions for RO residents and mandatory
    0 / 12 MW / 24 MW CAS bands (when `chosenBase ≥ floor`) agree identically between SpecA and SpecB. -/
theorem equiv_art137_150_cas_exclusions_and_art151_mandatory_bands
    (prosumer art72_3 ownOrPen salaried : Bool)
    (mw cumulated chosen : Nat)
    (hchosen : (12 * mw ≤ cumulated → 12 * mw ≤ chosen) ∧ (24 * mw ≤ cumulated → 24 * mw ≤ chosen)) :
    (PitSscResidual_SpecA.isCasObligated {
      isDigitalNomadUnder183Days := false, isProsumerUnder27kWNonOug44 := prosumer
      isArt72_3IpSpecialCategory := false, isOwnPensionSystemOrPensioner := ownOrPen
      isSalariedIndividual := salaried, incomeIsIpOnly := false, isArt60PitExempt := false } =
     (PitSscResidual_SpecB_Opus.art137Covered (.independent prosumer) &&
      !PitSscResidual_SpecB_Opus.art150Excepted (.independent prosumer) ownOrPen salaried)) ∧
    (PitSscResidual_SpecA.isCasObligated {
      isDigitalNomadUnder183Days := false, isProsumerUnder27kWNonOug44 := false
      isArt72_3IpSpecialCategory := art72_3, isOwnPensionSystemOrPensioner := ownOrPen
      isSalariedIndividual := salaried, incomeIsIpOnly := true, isArt60PitExempt := false } =
     (PitSscResidual_SpecB_Opus.art137Covered (.intellectualProperty art72_3) &&
      !PitSscResidual_SpecB_Opus.art150Excepted (.intellectualProperty art72_3) ownOrPen salaried)) ∧
    (match PitSscResidual_SpecA.evalArt151Cas {
      casObligated := true, jan1MinWageBani := mw, cumulatedRealizedIncomeBani := cumulated
      chosenBaseBani := chosen, midYearExemptionMonths := none
      casWithheldByPayersBani := 0, casPaidVoluntarilyBani := 0 },
      PitSscResidual_SpecB_Opus.casAnnual (baniToLei cumulated) (baniToLei chosen) (baniToLei mw) false with
    | .value resA, .value casB => resA.annualCasDueBani = 100 * casB
    | _, _ => False) := by
  refine ⟨?_, ?_, ?_⟩
  · cases prosumer <;> cases ownOrPen <;> cases salaried <;> decide +kernel
  · cases art72_3 <;> cases ownOrPen <;> cases salaried <;> decide +kernel
  · unfold PitSscResidual_SpecA.evalArt151Cas PitSscResidual_SpecB_Opus.casAnnual
      PitSscResidual_SpecB_Opus.casFloor PitSscResidual_SpecB_Opus.cas25
      PitSscResidual_SpecA.applyRateRat PitSscResidual_SpecA.casRate Rate.toRat baniToLei
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : cumulated < 12 * mw
    · have h12R : (cumulated : Rat) / 100 < 12 * ((mw : Rat) / 100) := by
        have : (cumulated : Rat) < ((12 * mw : Nat) : Rat) := Rat.natCast_lt_natCast.mpr h12
        rw [Rat.natCast_mul] at this; grind
      simp [h12, h12R]
    · have h12ge : 12 * mw ≤ cumulated := by omega
      have h12R : ¬((cumulated : Rat) / 100 < 12 * ((mw : Rat) / 100)) := by
        have : ((12 * mw : Nat) : Rat) ≤ (cumulated : Rat) := Rat.natCast_le_natCast.mpr h12ge
        rw [Rat.natCast_mul] at this; grind
      by_cases h24 : 24 * mw ≤ cumulated
      · have h24R : ¬((cumulated : Rat) / 100 < 24 * ((mw : Rat) / 100)) := by
          have : ((24 * mw : Nat) : Rat) ≤ (cumulated : Rat) := Rat.natCast_le_natCast.mpr h24
          rw [Rat.natCast_mul] at this; grind
        have hch : 24 * mw ≤ chosen := hchosen.2 h24
        have hchN : ¬(chosen < 24 * mw) := by omega
        have hchR : ¬((chosen : Rat) / 100 < 24 * ((mw : Rat) / 100)) := by
          have : ((24 * mw : Nat) : Rat) ≤ (chosen : Rat) := Rat.natCast_le_natCast.mpr hch
          rw [Rat.natCast_mul] at this; grind
        simp only [h12, h24, h12R, h24R, hchN, hchR, ↓reduceIte]
        grind
      · have h24lt : cumulated < 24 * mw := by omega
        have h24R : (cumulated : Rat) / 100 < 24 * ((mw : Rat) / 100) := by
          have : (cumulated : Rat) < ((24 * mw : Nat) : Rat) := Rat.natCast_lt_natCast.mpr h24lt
          rw [Rat.natCast_mul] at this; grind
        have hch : 12 * mw ≤ chosen := hchosen.1 h12ge
        have hchN : ¬(chosen < 12 * mw) := by omega
        have hchR : ¬((chosen : Rat) / 100 < 12 * ((mw : Rat) / 100)) := by
          have : ((12 * mw : Nat) : Rat) ≤ (chosen : Rat) := Rat.natCast_le_natCast.mpr hch
          rw [Rat.natCast_mul] at this; grind
        simp only [h12, h24, h12R, h24R, hchN, hchR, ↓reduceIte]
        grind

/-- E13 (`Art. 174(1),(2),(6)-(8)` & `Art. 174^1(1)`): 2026 Bucket A PFA CASS (without Art. 180 option)
    and all 4 Bucket B bands (`0 / 6 / 12 / 24 MW`) agree identically across SpecA and SpecB. -/
theorem equiv_art174_bucketA_2026_no_option_and_art174_1_bucketB
    (incomeYear : Nat) (hy : 2026 ≤ incomeYear)
    (mw : Nat) (pfaNet : Int) (exemptFloor : Bool) (bucketB : Nat) :
    (PitSscResidual_SpecA.evalArt174BucketACass {
      incomeYear := incomeYear, jan1MinWageBani := mw, pfaNetIncomeBani := pfaNet
      sportsGrossBani := 0, sportsCassWithheldBani := 0
      exemptFrom6MwFloor := exemptFloor, optedArt180SameYear := false }).totalAnnualCassBani =
      100 * PitSscResidual_SpecB_Opus.art174Cass {
        netCumulated := intBaniToLei pfaNet, salaryIncome := 0, otherCategoriesCassBase := 0
        hasPensionIncome := exemptFloor, prevYearExceptedOrOpted := false, mwJan1 := baniToLei mw } ∧
    (PitSscResidual_SpecA.evalArt174_1BucketBCass {
      jan1MinWageBani := mw, cumulatedBucketBNetBani := bucketB
      cassWithheldByPayersBani := 0, optedArt180SameYear := false
      art180AlreadyCreditedInBucketA := false }).annualCassDueBani =
      100 * PitSscResidual_SpecB_Opus.art174_1Cass (baniToLei bucketB) (baniToLei mw) := by
  have hnot25 : ¬(incomeYear ≤ 2025) := by omega
  have hmw : (0 : Rat) ≤ (mw : Rat) := Rat.natCast_nonneg
  constructor
  · unfold PitSscResidual_SpecA.evalArt174BucketACass PitSscResidual_SpecA.pfaCassCapMultiplierForYear
      PitSscResidual_SpecA.ratNonneg PitSscResidual_SpecA.ratMin PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.cassRate Rate.toRat
      PitSscResidual_SpecB_Opus.art174Cass PitSscResidual_SpecB_Opus.art174Base
      PitSscResidual_SpecB_Opus.art174TopUpWaived PitSscResidual_SpecB_Opus.cass10
      PitSscResidual_SpecB_Opus.rmin intBaniToLei baniToLei
    have h0n : ((0 : Nat) : Rat) = 0 := rfl
    simp only [hnot25, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.and_true, Bool.or_false, h0n]
    by_cases hnp : (pfaNet : Rat) ≤ 0
    · have hnp' : (pfaNet : Rat) / 100 ≤ 0 := by grind
      have h0le : ((0 : Rat) + 0) ≤ 0 := by decide +kernel
      simp only [hnp, hnp', h0le, ↓reduceIte]
      decide +kernel
    · have hpos : ¬((pfaNet : Rat) / 100 ≤ 0) := by grind
      simp only [hnp, hpos, Rat.add_zero, ↓reduceIte]
      cases exemptFloor
      · by_cases hmw0 : mw = 0
        · subst hmw0; simp; split <;> split <;> split <;> grind
        · have hmwpos : (0 : Rat) < (mw : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hmw0)
          have h6z : ¬(6 * ((mw : Rat) / 100) ≤ 0) := by grind
          simp only [h6z, decide_false, Bool.or_self, Bool.not_false, Bool.and_true, Bool.false_and,
                     Bool.false_eq_true, ↓reduceIte]
          by_cases hcap : (pfaNet : Rat) ≤ 72 * (mw : Rat)
          · have hcapB : (pfaNet : Rat) / 100 ≤ 72 * ((mw : Rat) / 100) := by grind
            simp only [hcapB, ↓reduceIte]
            by_cases h6 : (pfaNet : Rat) < 6 * (mw : Rat)
            · have h6B : (pfaNet : Rat) / 100 < 6 * ((mw : Rat) / 100) := by grind
              simp only [h6B, decide_true, ↓reduceIte]; grind
            · have h6B : ¬((pfaNet : Rat) / 100 < 6 * ((mw : Rat) / 100)) := by grind
              simp only [h6B, decide_false, Bool.false_eq_true, ↓reduceIte]; grind
          · have hcapB : ¬((pfaNet : Rat) / 100 ≤ 72 * ((mw : Rat) / 100)) := by grind
            have hnot6B : ¬(72 * ((mw : Rat) / 100) < 6 * ((mw : Rat) / 100)) := by grind
            simp only [hcapB, hnot6B, decide_false, Bool.false_eq_true, ↓reduceIte]
            grind
      · simp only [Bool.or_true, Bool.not_true, Bool.and_false, Bool.false_and,
                   Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : (pfaNet : Rat) ≤ 72 * (mw : Rat)
        · have hcapB : (pfaNet : Rat) / 100 ≤ 72 * ((mw : Rat) / 100) := by grind
          simp only [hcapB, ↓reduceIte]; grind
        · have hcapB : ¬((pfaNet : Rat) / 100 ≤ 72 * ((mw : Rat) / 100)) := by grind
          simp only [hcapB, ↓reduceIte]; grind
  · unfold PitSscResidual_SpecA.evalArt174_1BucketBCass PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.cassRate Rate.toRat
      PitSscResidual_SpecB_Opus.art174_1Cass PitSscResidual_SpecB_Opus.art170_3Base
      PitSscResidual_SpecB_Opus.cass10 baniToLei
    by_cases h24 : 24 * mw ≤ bucketB
    · have h24R : ¬((bucketB : Rat) / 100 < 24 * ((mw : Rat) / 100)) := by
        have : ((24 * mw : Nat) : Rat) ≤ (bucketB : Rat) := Rat.natCast_le_natCast.mpr h24
        rw [Rat.natCast_mul] at this; grind
      have h12R : ¬((bucketB : Rat) / 100 < 12 * ((mw : Rat) / 100)) := by grind
      have h6R : ¬((bucketB : Rat) / 100 < 6 * ((mw : Rat) / 100)) := by grind
      simp only [h24, h24R, h12R, h6R, ↓reduceIte]; rw [Rat.natCast_mul]; grind
    · by_cases h12 : 12 * mw ≤ bucketB
      · have h24R : (bucketB : Rat) / 100 < 24 * ((mw : Rat) / 100) := by
          have : (bucketB : Rat) < ((24 * mw : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
          rw [Rat.natCast_mul] at this; grind
        have h12R : ¬((bucketB : Rat) / 100 < 12 * ((mw : Rat) / 100)) := by
          have : ((12 * mw : Nat) : Rat) ≤ (bucketB : Rat) := Rat.natCast_le_natCast.mpr h12
          rw [Rat.natCast_mul] at this; grind
        have h6R : ¬((bucketB : Rat) / 100 < 6 * ((mw : Rat) / 100)) := by grind
        simp only [h24, h12, h24R, h12R, h6R, ↓reduceIte]; rw [Rat.natCast_mul]; grind
      · by_cases h6 : 6 * mw ≤ bucketB
        · have h12R : (bucketB : Rat) / 100 < 12 * ((mw : Rat) / 100) := by
            have : (bucketB : Rat) < ((12 * mw : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
            rw [Rat.natCast_mul] at this; grind
          have h6R : ¬((bucketB : Rat) / 100 < 6 * ((mw : Rat) / 100)) := by
            have : ((6 * mw : Nat) : Rat) ≤ (bucketB : Rat) := Rat.natCast_le_natCast.mpr h6
            rw [Rat.natCast_mul] at this; grind
          simp only [h24, h12, h6, h12R, h6R, ↓reduceIte]; rw [Rat.natCast_mul]; grind
        · have h6R : (bucketB : Rat) / 100 < 6 * ((mw : Rat) / 100) := by
            have : (bucketB : Rat) < ((6 * mw : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
            rw [Rat.natCast_mul] at this; grind
          simp only [h24, h12, h6, h6R, ↓reduceIte]; grind

/-- E14 (`Art. 180(2)` & `Art. 182^1(2),(4)`): Optional 6-MW CASS and dependant 25%/75% tranches + May 25
    second-tranche deadline agree identically across SpecA and SpecB. -/
theorem equiv_art180_optional_and_art182_1_dependant_tranches
    (optYear mw depCount : Nat) (hdep : 0 < depCount) :
    PitSscResidual_SpecA.evalArt180OptionalCass mw =
      100 * PitSscResidual_SpecB_Opus.art180Contribution (baniToLei mw) ∧
    (match PitSscResidual_SpecA.evalArt182_1DependantCass optYear mw true depCount with
     | .value resA =>
         let instB := PitSscResidual_SpecB_Opus.dependantsInstalments depCount (baniToLei mw)
         resA.totalCassDueBani = 100 * PitSscResidual_SpecB_Opus.dependantsCass depCount (baniToLei mw) ∧
         resA.tranche1AtFiling25Bani = 100 * instB.1 ∧
         resA.tranche2ByMay25NextYear75Bani = 100 * instB.2 ∧
         resA.tranche2Deadline = PitSscResidual_SpecB_Opus.dependantsSecondInstalmentDue (optYear : Int)
     | _ => False) := by
  constructor
  · unfold PitSscResidual_SpecA.evalArt180OptionalCass PitSscResidual_SpecA.applyRateRat
      PitSscResidual_SpecA.cassRate Rate.toRat
      PitSscResidual_SpecB_Opus.art180Contribution PitSscResidual_SpecB_Opus.cass10 baniToLei
    rw [Rat.natCast_mul]; grind
  · unfold PitSscResidual_SpecA.evalArt182_1DependantCass
    have hd0 : (depCount == 0) = false := by
      cases depCount with
      | zero => omega
      | succ _ => rfl
    simp only [Bool.not_true, hd0, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    unfold PitSscResidual_SpecA.applyRateRat PitSscResidual_SpecA.cassRate
      PitSscResidual_SpecA.dependantCassTranche1Rate PitSscResidual_SpecA.dependantCassTranche2Rate
      PitSscResidual_SpecA.d212DeadlineDay Rate.toRat
      PitSscResidual_SpecB_Opus.dependantsInstalments PitSscResidual_SpecB_Opus.dependantsCass
      PitSscResidual_SpecB_Opus.art180Contribution PitSscResidual_SpecB_Opus.cass10
      PitSscResidual_SpecB_Opus.dependantsSecondInstalmentDue baniToLei
    rw [Rat.natCast_mul]
    have hcast : ((optYear + 1 : Nat) : Int) = (optYear : Int) + 1 := by omega
    refine ⟨by grind, by grind, by grind, by rw [hcast]⟩

/-- E15 (`Arts. 216, 218` & `Art. 220^8(4)`): EU/EEA/CH cross-border CAS/CASS/CAM matrix, base rules,
    and `2028-01-01` pensioner CASS exemption match identically across ALL inputs. -/
theorem equiv_art216_218_crossborder_and_art220_8_pension_exempt
    (roLaw : Bool) (actA : PitSscResidual_SpecA.CrossBorderEuActivity) (d : Day) :
    let actB : PitSscResidual_SpecB_Opus.CrossBorderCase :=
      match actA with
      | .salaryRoAndSalaryEu => .salaryRoAndAbroad
      | .independentRoAndIndependentEu => .independentRoAndAbroad
      | .salaryRoAndIndependentEu => .salaryRoIndependentAbroad
    let resA := PitSscResidual_SpecA.evalArt216CrossBorderSsc roLaw actA
    let resB := PitSscResidual_SpecB_Opus.art216ForeignContributions roLaw actB
    resA.owesCasOnForeignIncome = resB.contains .cas ∧
    resA.owesCassOnForeignIncome = resB.contains .cass ∧
    resA.owesCamOnForeignIncome = resB.contains .cam ∧
    (roLaw = true →
      resA.usesSalaryBasesArts139_157_220_4 =
        (PitSscResidual_SpecB_Opus.art218Base actB == .salaryRules139_157_220_4)) ∧
    PitSscResidual_SpecA.isArt220_8PensionCassExempt d =
      PitSscResidual_SpecB_Opus.pensionCassExempt d := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · cases roLaw <;> cases actA <;> decide +kernel
  · cases roLaw <;> cases actA <;> decide +kernel
  · cases roLaw <;> cases actA <;> decide +kernel
  · intro h; subst h; cases actA <;> decide +kernel

/-- E16 (`Legea 202/2026 Arts. 18, 20, 3, 19`): Pre-`2027-01-01` strict `.outOfScope 2022026` gate and
    post-`2027-01-01` eligible-holder CEI-S/CEI-D withdrawal PIT & zero-CASS match identically. -/
theorem equiv_legea_202_2026_cei_2027_gate_and_withdrawals
    (d : Day) (amtBani : Nat) (isCeiD adminRoOrPe : Bool) :
    (d < ymd 2027 1 1 →
      PitSscResidual_SpecA.evalCeiWithdrawal {
        evalDay := d, accountType := if isCeiD then .ceiD else .ceiS
        withdrawalAmountBani := amtBani, holderAgeYears := 66
        hasOpenedPensionRights := true, isHeirWithdrawalAfterDeath := false
        adminIsRoResidentOrHasRoPe := adminRoOrPe } = .blocked (.outOfScope 2022026) ∧
      PitSscResidual_SpecB_Opus.ceiWithdrawalTax {
        accountType := if isCeiD then .deductibleD else .exemptS
        withdrawalDay := d, amount := baniToLei amtBani
        pensionOpenedOrAge65 := true, administratorRoResidentOrPE := adminRoOrPe } =
        .blocked (.outOfScope 2022026)) ∧
    (ymd 2027 1 1 ≤ d →
      match PitSscResidual_SpecA.evalCeiWithdrawal {
        evalDay := d, accountType := if isCeiD then .ceiD else .ceiS
        withdrawalAmountBani := amtBani, holderAgeYears := 66
        hasOpenedPensionRights := true, isHeirWithdrawalAfterDeath := false
        adminIsRoResidentOrHasRoPe := adminRoOrPe },
        PitSscResidual_SpecB_Opus.ceiWithdrawalTax {
        accountType := if isCeiD then .deductibleD else .exemptS
        withdrawalDay := d, amount := baniToLei amtBani
        pensionOpenedOrAge65 := true, administratorRoResidentOrPE := adminRoOrPe } with
      | .value resA, .value taxB =>
          resA.finalPitWithheldBani = 100 * taxB ∧
          resA.cassDueBani = 0 ∧
          PitSscResidual_SpecB_Opus.ceiWithdrawalInCassBase d = .value false
      | _, _ => False) := by
  constructor
  · intro hlt
    constructor
    · simp [PitSscResidual_SpecA.evalCeiWithdrawal, PitSscResidual_SpecA.legea202_2026_effDay,
            PitSscResidual_SpecA.outOfScopeIdCeiNotYetInForce, hlt]
    · simp [PitSscResidual_SpecB_Opus.ceiWithdrawalTax, PitSscResidual_SpecB_Opus.ceiEffectiveDay, hlt]
  · intro hge
    have hnot : ¬(d < ymd 2027 1 1) := Int.not_lt.mpr hge
    unfold PitSscResidual_SpecA.evalCeiWithdrawal PitSscResidual_SpecA.legea202_2026_effDay
      PitSscResidual_SpecB_Opus.ceiWithdrawalTax PitSscResidual_SpecB_Opus.ceiEffectiveDay
      PitSscResidual_SpecB_Opus.ceiWithdrawalInCassBase
    simp only [hnot, ↓reduceIte, Bool.false_or, Bool.true_or, Bool.not_true, Bool.false_eq_true]
    have hcass : PitSscResidual_SpecB_Opus.ceiWithdrawalInCassBase d = .value false := by
      unfold PitSscResidual_SpecB_Opus.ceiWithdrawalInCassBase PitSscResidual_SpecB_Opus.ceiEffectiveDay
      simp [hnot]
    cases isCeiD <;> cases adminRoOrPe
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact ⟨by decide +kernel, trivial, hcass⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]; exact ⟨by decide +kernel, trivial, hcass⟩
    · simp only [↓reduceIte, Bool.not_false]; exact ⟨by decide +kernel, trivial, hcass⟩
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true,
                 PitSscResidual_SpecA.applyRateRat, PitSscResidual_SpecA.ceiDWithdrawalRate,
                 Rate.toRat, PitSscResidual_SpecB_Opus.pit10, baniToLei]
      exact ⟨by grind, trivial, hcass⟩

/-! ## Part II — 13 Formal Separating Divergence Witnesses (`Div 1`–`Div 13`) -/

/-- **Div 1 (`Art. 62` 29 letters + 9 conditional carve-outs)** — BUG IN SPECA.
    Verbatim `Art. 62` (`T05.tree`) has **29** letters (including `o^1)`, `ș)`, `ț)`) and conditions on
    `b)` (non-salaried), `k)` (excludes contributory/private/budget pensions), `m)` (excludes Cap. IX
    real estate), `p)` (real estate goes to Art. 111(2)-(3)), and `t)` (reciprocity AND MAE confirmation).
    SpecA enumerates only 27 letters (omitting `ș)` and `ț)`) and returns `true` for a foreign press
    correspondent (`lit. t)`) with reciprocity but WITHOUT MAE confirmation!
    **Gold ruling: follow SpecB (all 29 letters and all 9 verbatim conditions).** -/
theorem div01_art62_29_letters_and_nine_conditions :
    PitSscResidual_SpecA.allArt62Letters.length = 27 ∧
    PitSscResidual_SpecB_Opus.art62Letters.length = 29 ∧
    PitSscResidual_SpecA.isArt62NonTaxable {
      letter := .litT, isFerrousOrNonFerrousMetalScrap := false
      isInsuranceContractGain := false, isSecuritiesOrGoldGain := false
      hasReciprocity := true, hasMaeConfirmation := false } = true ∧
    PitSscResidual_SpecB_Opus.art62NonTaxable .t {
      PitSscResidual_SpecB_Opus.factsAllClear with maeConfirmed := false } = false := by
  decide +kernel

/-- **Div 2 (`Art. 63(2)-(3)` fiducie fiduciary scope & administration income)** — BUG IN SPECA.
    Verbatim `Art. 63(2)` applies Title IV ONLY to notary/lawyer fiduciaries (other fiduciaries are
    Title II/III legal persons); verbatim `Art. 63(3)` taxes administration income under each category's
    OWN rules (not always flat 10%). SpecA computes 10% PIT even when `isNotaryOrLawyer = false` and
    hardcodes 10% on `trustAdministration`; SpecB blocks `.outOfScope 6302` and routes `(3)` to `.ownCategoryRules`.
    **Gold ruling: follow SpecB on `(2)` and `(3)`, retaining `(1)` Title IV check and `(4)` Cap. X tax.** -/
theorem div02_art63_fiducie_fiduciary_scope_and_own_category :
    (PitSscResidual_SpecA.evalArt63Fiducie (.fiduciaryRemuneration false 100000)).pitDueBani = 10000 ∧
    PitSscResidual_SpecB_Opus.art63Treatment (.fiduciaryRemuneration false) = .blocked (.outOfScope 6302) ∧
    (PitSscResidual_SpecA.evalArt63Fiducie (.trustAdministration 100000 0)).pitDueBani = 10000 ∧
    PitSscResidual_SpecB_Opus.art63Treatment .administrationIncome = .value .ownCategoryRules := by
  decide +kernel

/-- **Div 3 (`Art. 68(6)` calculation base for 5% scholarships & 2% protocol)** — MATHEMATICAL BUG IN SPECA.
    Verbatim `Art. 68(6)`: *"Baza de calcul se determină ca diferență între venitul brut și cheltuielile
    deductibile, altele decât cheltuielile pentru acordarea de burse private și cheltuielile de protocol."*
    On 200,000 lei gross, 60,000 ordinary, 3,000 voluntary pension (cap 2,000 at 5 lei/EUR), 10,000 mixed
    vehicle (5,000 deductible), 3,000 scholarships, 5,000 protocol:
    - SpecB correctly deducts ALL other deductible expenses (`60,000 + 2,000 + 5,000 = 67,000`),
      giving `base = 133,000`, `protocol = 2,660`, `net = 127,340` lei (`12,734,000` bani).
    - SpecA forgets to subtract pension + vehicle from `art68_6BaseBani`, getting `base = 140,000`,
      `protocol = 2,800`, `net = 127,200` lei (`12,720,000` bani) — an error of `140` lei (`14,000` bani)!
    **Gold ruling: follow SpecB's exact `Art. 68(6)` base + SpecA's `Option BnrRate` & `vehicleExclusiveOrExempt` + SpecB's `2027` CEI-D (`Art. 68(4^3)`).** -/
theorem div03_art68_6_calc_base_for_scholarships_and_protocol :
    let resA := PitSscResidual_SpecA.evalArt68DeductionCaps {
      grossIncomeBani := 20000000, fullyDeductibleOtherExpensesBani := 6000000
      privateScholarshipsBani := 300000, protocolExpensesBani := 500000
      staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 300000, occupationalPensionBani := 0, peppContributionBani := 0
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0
      gymSubscriptionBani := 0, personalEtfAcqBani := 0
      vehicleExpensesBani := 1000000, vehicleExclusiveOrExempt := false
      ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, bnrRateEur := some { ron4 := 50000, pos := by omega } }
    let resB := PitSscResidual_SpecB_Opus.art68NetIncome PitSscResidual_SpecB_Opus.pfa2026
    resA = .value {
      art68_6BaseBani := 14000000, deductibleScholarshipsBani := 300000
      deductibleProtocolBani := 280000, deductibleSocialBani := 0
      deductibleEurCappedTotalBani := 200000, deductibleMandatoryProfOrgBani := 0
      deductibleVehicleBani := 500000, deductibleRonInterestBani := 0
      totalDeductibleBani := 7280000, netIncomeBani := 12720000 } ∧
    resB = .value 127340 := by
  decide +kernel

/-- **Div 4 (`Art. 69^1(2)-(3)` 2-year option auto-renewal & `Art. 69(3)` 12-MW norm floor)** — BUG IN SPECA.
    Verbatim `Art. 69^1(2)` auto-renews the 2-year real-system lock-in (`[2025, 2026]`, `[2027, 2028]`, ...);
    reverting in `2028` (`optYear + 3`) is ILLEGAL. SpecA returns `.incomeNorm` for `2028` when
    `filedReturnToNormRequest = true`, whereas SpecB blocks `.conflict 6901 6901`. Also for a published
    norm below `12 MW` (`30,000 < 48,600`), SpecA silently clamps up to `48,600` instead of rejecting as
    violating `Art. 69(3)` (`normFloorOk = false`).
    **Gold ruling: follow SpecB's 2-year auto-renewal parity and `Art. 69(3)` floor validation + SpecA's `Option BnrRate` & `Art. 69(10)` correction.** -/
theorem div04_art69_1_two_year_auto_renewal_and_norm_floor :
    PitSscResidual_SpecA.evalArt69NormEligibility {
      isLiberalProfession := false, inNomenclatorCaen := true, hasMixedNonNormActivity := false
      priorYearGrossBani := 0, priorYearBnrAnnualAvg := none
      optedRealSystemYear := some 2025, evalYear := 2028, filedReturnToNormRequest := true
    } = .value .incomeNorm ∧
    PitSscResidual_SpecB_Opus.realSystemByOption 2025 (some 2028) 2028 = .blocked (.conflict 6901 6901) ∧
    PitSscResidual_SpecB_Opus.normFloorOk 30000 4050 = false ∧
    PitSscResidual_SpecA.evalArt69NormTax {
      publishedNormsBani := [3000000], jan1MinWageBani := 405000
      activeDaysInYear := 365, totalDaysInYear := 365
      correctionFactorNum := 100, correctionFactorDen := 100 } =
      .value { flooredSumNormBani := 4860000, adjustedNormBani := 4860000, annualPitBani := 486000 } := by
  decide +kernel

/-- **Div 5 (`Art. 85(1)` `Art. 68^3` exclusion & `Art. 68^1`/`68^2` qualification gates)** — COMPLEMENTARY OMISSIONS.
    Verbatim `Art. 85(1)` explicitly excludes `Art. 68^3` tourism operators (`SpecB` blocks `.outOfScope 6803`;
    `SpecA` omits this flag). Conversely, `Art. 68^2(1)` requires non-owner/non-heir AND `≥ 4` `Art. 7 pct. 3`
    criteria (`SpecA` gates this; `SpecB` unconditionally computes 10% advance).
    **Gold ruling: combine both verbatim gates.** -/
theorem div05_art85_art68_3_operator_exclusion_and_art68_1_2_gates :
    PitSscResidual_SpecB_Opus.art85ShortTermTax 3 true 20000 2000 = .blocked (.outOfScope 6803) ∧
    PitSscResidual_SpecA.evalArt85ShortTermRooms
        { roomsCount := 3, grossReceiptsBani := 2000000, platformCommissionRetainedBani := 200000 } =
      .value { statutoryGrossBani := 1800000, flatDeduction30Bani := 540000, netAnnualIncomeBani := 1260000, finalAnnualPitBani := 126000 } ∧
    (PitSscResidual_SpecA.evalArt68_2Anrp {
      grossPaymentBani := 5000000, isOriginalOwnerOrHeir := true
      art7CriteriaMetCount := 4, annualRealSystemPitDueBani := 0 }).advanceWithheldByCecBankBani = 0 ∧
    PitSscResidual_SpecB_Opus.anrpAdvance 50000 = 5000 := by
  decide +kernel

/-- **Div 6 (`Art. 118(5)(a)` FIFO vintages vs `Art. 118(2)(b),(2^4)` top-up exclusion & nonneg taxable base)** — SPLIT.
    SpecB tracks chronological FIFO vintage consumption (`Art. 118(5)(a)`) but returns a NEGATIVE
    `art118Taxable (-500) 100 50 = -500` and does not separate non-deductible `Art. 174(6)` top-up CASS;
    SpecA clamps negative recalculated net to `0` taxable base and separates `Art. 174(1)` regular CASS
    from `Art. 174(6)` top-up, but loses per-vintage remaining balances.
    **Gold ruling: combine SpecB's chronological FIFO vintages with SpecA's `Art. 118(2)(b)` top-up exclusion & nonneg taxable base.** -/
theorem div06_art118_fifo_vintages_and_art174_6_topup_exclusion :
    PitSscResidual_SpecB_Opus.compensate 2026 7000 PitSscResidual_SpecB_Opus.vintages =
      (7000, [⟨2020, 5000⟩, ⟨2021, 0⟩, ⟨2023, 3000⟩]) ∧
    PitSscResidual_SpecB_Opus.art118Taxable (-500) 100 50 = -500 ∧
    PitSscResidual_SpecA.art118TaxableBaseAfterSsc (-500) 100 50 = 0 := by
  decide +kernel

/-- **Div 7 (`Arts. 121, 122, 123, 123^1`)** — COMPLEMENTARY OMISSIONS.
    SpecB enforces `Art. 121(1)` `year ≥ 2021` (blocking 2020) and `Art. 122(6)-(7)` D212 filing exemptions;
    SpecA models `Art. 121` deadline/conditions (but omits `year ≥ 2021`), `Art. 122(5)` disability proration,
    `Art. 123(1^2)` 16% Art. 119 capital gains, and `Art. 123^1(1),(3),(8)` salary-only scope, May 25
    forfeiture, and duplicate-redirection prohibition (all omitted from SpecB's `ngoRedirect`).
    **Gold ruling: unify all verbatim gates across `Arts. 121–123^1`.** -/
theorem div07_art121_122_123_123_1_complementary_gates :
    PitSscResidual_SpecB_Opus.art121Bonus 2020 1000 500 = .blocked (.outOfScope 12100) ∧
    (PitSscResidual_SpecA.evalArt123Settlement {
      art118TaxableBaseBani := 0, art119NetCapGainBani := 100000
      nonWithheldRentAndIpNetBani := 0, advanceWithheldArt68_2Bani := 0 }).grossAnnualPitBani = 16000 ∧
    PitSscResidual_SpecA.evalArt123_1Redirection {
      isSalaryOrAssimilatedArt78_82 := false, annualSalaryPitBani := 1000000
      requestedRatePerMille := 35, durationYears := 1, beneficiaryInAnafRegistry := true
      alreadyRedirectedSamePeriodSource := false, filingDay := ymd 2027 5 20
      incomeYear := 2026, viaEmployerWithholdingOption := false } =
      .value { permitted := false, redirectedAmountBani := 0, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    PitSscResidual_SpecB_Opus.ngoRedirect 10000 35 = .value 350 := by
  decide +kernel

/-- **Div 8 (`Art. 130(2^1)` pension months & `Art. 131(3)(b),(4)` exemption payment proof + duplicate check)** — BUG IN SPECA.
    Verbatim `Art. 131(3)`: *"Creditul fiscal/Scutirea se acordă dacă sunt îndeplinite, cumulativ,
    următoarele condiții: a) ...; b) impozitul plătit în străinătate ... a fost efectiv plătit ...; c) ..."*
    SpecA erroneously grants `.exemptionMethod` (`netRoTaxPayableBani = 0`) even when
    `hasProofForeignTaxPaid = false`! SpecB correctly denies exemption (`roTaxAfterRelief = 1000`),
    checks duplicate `(country, incomeKind)` pairs (`Art. 131(4)`), and parameterizes `months` in
    `Art. 130(2^1)` foreign pension tax (vs SpecA's hardcoded `12`).
    **Gold ruling: follow SpecB on `Art. 131(3)(b)` & `(4)` and `Art. 130(2^1)` parameterized months (`≤ 12`), plus SpecA's missing-FX block.** -/
theorem div08_art130_2_1_pension_months_and_art131_3_exemption_proof :
    PitSscResidual_SpecA.evalArt131ForeignRelief {
      method := .exemptionMethod, incomeInArt61Category := true, hasProofForeignTaxPaid := false
      foreignIncomeTaxableRoBani := 1000000, roTaxRateOnCategory := PitSscResidual_SpecA.pitStandardRate
      foreignTaxPaidRonBani := none } =
      .value { roTaxBeforeReliefBani := 100000, foreignTaxCreditAllowedBani := 100000, netRoTaxPayableBani := 0, mustDeclareInD212 := true } ∧
    PitSscResidual_SpecB_Opus.roTaxAfterRelief {
      country := 1, incomeKind := 1, roTaxOnItem := 1000, foreignTaxPaid := 0
      treatyApplies := true, paymentProven := false, art61Category := true, method := .exemption } = 1000 ∧
    PitSscResidual_SpecA.evalArt130ForeignPensionPit 3000000 300000 0 = 0 ∧
    PitSscResidual_SpecB_Opus.foreignPensionTax 30000 3000 6 0 = 1200 := by
  decide +kernel

/-- **Div 9 (`Arts. 136, 148(2),(4), 151(3),(4)` CAS opt-in, invalid floor, & `m = 0` mid-year edge)** — BUGS IN BOTH SPECS.
    - SpecA omits `Art. 148(4)` below-12-MW voluntary CAS opt-in and silently clamps invalid `chosenBase < floor`
      up to `floor` instead of blocking `.conflict 14802 14802` (`Art. 148(2)`).
    - SpecB has an edge bug on `Art. 151(3)` with `monthsUntilEvent = 0`: `art151_3Due 0 0 1000 4050 = .value 250`
      (charges 250 lei CAS on 0 active months and 0 income!) and fails to reject `monthsUntilEvent > 12`.
    **Gold ruling: keep SpecB's `Art. 136` nexus + `Art. 148(4)` voluntary opt-in + `.conflict` on invalid `chosenBase < floor`,
    AND fix SpecB's `Art. 151(3)` `m = 0` / `m > 12` bug + keep SpecA's `Art. 151(4)` non-refundability.** -/
theorem div09_art136_148_151_cas_optin_floor_and_midyear_edge :
    PitSscResidual_SpecA.evalArt151Cas {
      casObligated := true, jan1MinWageBani := 405000, cumulatedRealizedIncomeBani := 10000000
      chosenBaseBani := 4860000, midYearExemptionMonths := none
      casWithheldByPayersBani := 0, casPaidVoluntarilyBani := 0 } =
      .value { applicableMinFloorBani := 9720000, effectiveBaseBani := 9720000, annualCasDueBani := 2430000, additionalD212PayableBani := 2430000, priorPaymentsNonRefundable := false } ∧
    PitSscResidual_SpecB_Opus.casAnnual 100000 48600 4050 false = .blocked (.conflict 14802 14802) ∧
    PitSscResidual_SpecB_Opus.casAnnual 30000 48600 4050 true = .value 12150 ∧
    PitSscResidual_SpecB_Opus.art151_3Due 0 0 1000 4050 = .value 250 ∧
    PitSscResidual_SpecA.evalArt151Cas {
      casObligated := true, jan1MinWageBani := 405000, cumulatedRealizedIncomeBani := 0
      chosenBaseBani := 100000, midYearExemptionMonths := some 0
      casWithheldByPayersBani := 0, casPaidVoluntarilyBani := 0 } =
      .value { applicableMinFloorBani := 0, effectiveBaseBani := 0, annualCasDueBani := 0, additionalD212PayableBani := 0, priorPaymentsNonRefundable := false } := by
  decide +kernel

/-- **Div 10 (`Art. 174(2),(9)(b)` loss + `Art. 180` option & `Art. 174(11)-(12)` sports excess recapture)** — BUG IN SPECA + OMISSION IN SPECB.
    Verbatim `Art. 174(9)(b)` & `Art. 180(2),(4)`: a taxpayer who opted under `Art. 180` in the same year
    and has `Art. 170(1)` base `≤ 6 MW` (including `0` / fiscal loss!) still owes the `Art. 180(2)`
    contribution (`10% * 6 MW = 2,430` lei). SpecA erroneously returns `totalAnnualCassBani = 0`, whereas
    SpecB's `art174CassWithOption` returns `2,430` lei! Conversely, SpecB omits `Art. 174(11)-(12)`
    multi-payer sports excess CASS refund (`> 72 MW`) and `10%` PIT recapture (`SpecA` models both).
    **Gold ruling: fix SpecA's `Art. 174(9)(b)` bug AND keep SpecA's `Art. 174(11)-(12)` sports recapture + SpecB's explicit `Art. 174(7)-(8)` waivers.** -/
theorem div10_art174_9b_loss_with_art180_and_sports_recapture :
    (PitSscResidual_SpecA.evalArt174BucketACass {
      incomeYear := 2026, jan1MinWageBani := 405000, pfaNetIncomeBani := -500000
      sportsGrossBani := 0, sportsCassWithheldBani := 0
      exemptFrom6MwFloor := false, optedArt180SameYear := true }).totalAnnualCassBani = 0 ∧
    PitSscResidual_SpecB_Opus.art174CassWithOption (PitSscResidual_SpecB_Opus.cassBase (-5000)) = 2430 ∧
    (PitSscResidual_SpecA.evalArt174BucketACass {
      incomeYear := 2026, jan1MinWageBani := 405000, pfaNetIncomeBani := 0
      sportsGrossBani := 80 * 405000, sportsCassWithheldBani := 8 * 405000
      exemptFrom6MwFloor := false, optedArt180SameYear := false }).sportsRecapturePit10Bani = 32400 := by
  decide +kernel

/-- **Div 11 (`Art. 220^8(1)-(3),(7)` historical 2024/2025 corpus fidelity vs hardcoded `60 MW`)** — CORPUS FIDELITY BUG IN SPECA.
    Verbatim `Art. 220^8(2)` and `(7)` in `T06.tree` (2026-12-10 snapshot) state that 2024 `Art. 180` options
    and 2025 independent-activity CASS follow *"obligațiile fiscale ... în vigoare la data realizării venitului"*.
    The number `60` does NOT appear anywhere in `Art. 170`, `Art. 174`, or `Art. 220^8` of the 2026-12-10
    snapshot! SpecA hardcodes `60 MW` for ALL `incomeYear ≤ 2025` (including 2023/2024!) and returns `true`
    for 2024 `Art. 180` options; SpecB properly blocks pre-2025 `Art. 180` options with
    `.missing [.historicalText 180 2]`, though SpecB omits an `incomeYear` guard on `art174Base`.
    **Gold ruling: strict corpus fidelity — `incomeYear ≥ 2026` uses `72 MW` verbatim; `< 2026` blocks `.missing [.historicalText 170 1]` (and `< 2025-01-01` Art. 180 blocks `.missing [.historicalText 180 2]`).** -/
theorem div11_art220_8_historical_text_fidelity_vs_60mw_hardcode :
    PitSscResidual_SpecA.pfaCassCapMultiplierForYear 2025 = 60 ∧
    PitSscResidual_SpecA.art220_8Art180OldDeadlineApplies (ymd 2024 6 1) = true ∧
    PitSscResidual_SpecB_Opus.art180OptionPaymentDue (ymd 2024 6 1) =
      .blocked (.missing [.historicalText 180 2]) ∧
    PitSscResidual_SpecB_Opus.realizationRulesApply 2025 true = true := by
  decide +kernel

/-- **Div 12 (`Art. 182^1(1)` dependant CASS payer gate & `Art. 174^1(9)-(11)` Bucket B interaction)** — OMISSION IN SPECB.
    Verbatim `Art. 182^1(1)` restricts dependant CASS opt-in to persons earning `Art. 155(1)` income for
    which they owe own CASS (`SpecA` blocks when `payerOwesOwnCass = false`; `SpecB` omits this check).
    SpecA also models `Art. 174^1(9)-(11)` withholding-match D212 exemption and non-double-crediting of `Art. 180`.
    **Gold ruling: enforce `Art. 182^1(1)` `payerOwesOwnCass` gate and full `Art. 174^1(1)-(11)`.** -/
theorem div12_art182_1_payer_gate_and_art174_1_interaction :
    PitSscResidual_SpecA.evalArt182_1DependantCass 2026 405000 false 1 =
      .blocked (.conflict PitSscResidual_SpecA.conflictIdArt182_1ZeroDependants 18201) ∧
    PitSscResidual_SpecB_Opus.dependantsCass 1 4050 = 2430 ∧
    (PitSscResidual_SpecA.evalArt174_1BucketBCass {
      jan1MinWageBani := 405000, cumulatedBucketBNetBani := 12 * 405000
      cassWithheldByPayersBani := 0, optedArt180SameYear := true
      art180AlreadyCreditedInBucketA := true }).netCassPayableD212Bani = 486000 := by
  decide +kernel

/-- **Div 13 (`Legea 202/2026` CEI: `Art. 11(2)(b)` heir withdrawal, `Art. 19` 33% cap & `Art. 93(1)(e)`/`130(3^2)` holding)** — OMISSION IN SPECB + COMPLEMENTARY GATES.
    Verbatim `Legea 202/2026 Art. 11(2)(b)` & `Art. 19 pct. 1, 13, 14` expressly allow heirs of a deceased
    holder to withdraw lump-sum (CEI-S exempt, CEI-D 10% RO/PE admin, 0% foreign admin without RO PE, 0 CASS).
    SpecB blocks heir withdrawal when `!pensionOpenedOrAge65` (`conflict 2020503 2020503`), whereas SpecA
    permits it and taxes CEI-D at 10%. SpecA also models the `33%` monthly salary ceiling (`Art. 142(aa^1) pct. 11`)
    for employer CEI-D contributions, while SpecB models `Art. 93(1)(e)` / `Art. 130(3^2)` holding-period taxability.
    **Gold ruling: unify all verbatim `Legea 202/2026` rules.** -/
theorem div13_legea_202_2026_heir_withdrawal_33pct_cap_and_holding :
    PitSscResidual_SpecA.evalCeiWithdrawal {
      evalDay := ymd 2027 6 1, accountType := .ceiD, withdrawalAmountBani := 1000000
      holderAgeYears := 40, hasOpenedPensionRights := false, isHeirWithdrawalAfterDeath := true
      adminIsRoResidentOrHasRoPe := true } =
      .value { withdrawalPermitted := true, finalPitWithheldBani := 100000, cassDueBani := 0, remittanceDayOfNextMonth := 25 } ∧
    PitSscResidual_SpecB_Opus.ceiWithdrawalTax {
      accountType := .deductibleD, withdrawalDay := ymd 2027 6 1, amount := 10000
      pensionOpenedOrAge65 := false, administratorRoResidentOrPE := true } =
      .blocked (.conflict 2020503 2020503) ∧
    PitSscResidual_SpecB_Opus.ceiHoldingIncomeTaxed (ymd 2027 6 1) false = .value true := by
  decide +kernel

end RoFiscal.L2.PitSscResidual_Equiv
