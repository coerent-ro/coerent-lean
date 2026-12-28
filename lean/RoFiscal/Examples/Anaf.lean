-- ABOUTME: Kernel-checked ANAF D212 2026 worked examples (5/5) routed through Gold engines, D100/D101
-- ABOUTME: reconciliations, and 2025-vs-2026 amendment-impact proofs pinned to legislative digests.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.BatchAProvenance
import RoFiscal.Articles.Art135_150_Cas
import RoFiscal.Articles.Art153_183_Cass
import RoFiscal.Articles.Art46s1_57_Micro
import RoFiscal.Articles.Art94_97
import RoFiscal.Calculations.AnnualReturn
import RoFiscal.Articles.TitleII_III

namespace RoFiscal.Examples.Anaf

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Calculations.AnnualReturn
open RoFiscal.Articles.TitleII_III

/-!
## 1. Source Provenance & OUG 8/2026 3% Bonificație Helpers

Pins the official ANAF / AJFP Ilfov D212 2026 worked-examples PDF (`anaf_du_2026_exemple.pdf`,
60 pages, 5 worked examples) and global 2025/2026 Jan-1 minimum wage parameter (`HG 1506/2024`:
4,050 lei in force on 1 January 2025 and 1 January 2026; per `Art. 135^1(3)`, D212 always uses the
Jan-1 minimum wage even if a mid-year minimum wage hike occurs in July).

`OUG nr. 8/2026` Art. 8 grants a 3% bonificație on annual personal income tax **only** for a
qualifying FY 2025 D212 return filed AND fully paid/compensated (tax, CAS, and CASS including
Art. 180(2) optional CASS where owed) by **15 April 2026 inclusive**. Note (Opus O-4): OUG 8/2026
Art. 8 specifies no rounding rule for the 3% bonificație; all four ANAF worked-example values
(`79.92`, `59.40`, `81.60`, `57.60` lei) are non-ties where `roundArt66HalfDownRat` and
`roundHalfUpRat` agree identically, while exact 50-ban ties on the bonificație remain open.
-/

/-- SHA-256 digest of `data/raw/oracles/anaf_du_2026_exemple.pdf` (1,316,369 bytes, 60 pages). -/
def anafGuidePdfSha256 : Nat :=
  0xe958871606978d0490bf92d3d9e19e4c163c304246a1657dc835d848fac30abb

/-- Gross national minimum wage on 1 January 2025 and 1 January 2026 (`HG nr. 1506/2024`,
    `Art. 135^1(3)` Jan-1 anchor): 4,050 RON = 405,000 bani. -/
def minimumWage4050Bani : Nat := 405000

/-- OUG nr. 8/2026 Art. 8 early-payment bonificație rate: 3% on annual personal income tax. -/
def bonusRate3Pct : Rate := { num := 3, den := 100, den_pos := by omega }

/-- Art. 84 / Art. 84^1 rental forfait expense deduction rate: 20% of gross rental income. -/
def rentalForfaitRate20Pct : Rate := { num := 20, den := 100, den_pos := by omega }

/-- OUG nr. 8/2026 Art. 8 eligibility gate: applies ONLY to FY 2025 D212 returns filed and
    fully paid/compensated by 2026-04-15 inclusive. -/
def bonus3PctEligible (taxYear : Nat) (filedAndPaidBy2026Apr15 : Bool) : Bool :=
  (taxYear == 2025) && filedAndPaidBy2026Apr15

/-- OUG nr. 8/2026 Art. 8(1)-(2) date-checked eligibility gate pinned to `oug8D212BonusDeadline` (`2026-04-15`):
    requires `incomeYear = 2025`, all 2025 obligations paid/compensated (including `Art. 180(2)` optional CASS
    where due), AND both `filingDay` and `paymentDay` on or before `2026-04-15` inclusive.
    Under `OUG 8/2026 Art. 8`, `filingDay` is specifically the filing date of the timely **relief-bearing**
    D212 declaration or rectifying declaration claiming the 3% bonificație (an earlier initial return that
    omitted the bonificație does not satisfy `filingDay` without a timely relief-bearing rectification). -/
def isAnafBonus3PctEligibleOn (incomeYear : Nat) (filingDay paymentDay : Day)
    (allObligationsInclArt180Paid : Bool) : Bool :=
  (incomeYear == 2025) &&
  allObligationsInclArt180Paid &&
  decide (filingDay ≤ RoFiscal.Corpus.BatchAProvenance.oug8D212BonusDeadline) &&
  decide (paymentDay ≤ RoFiscal.Corpus.BatchAProvenance.oug8D212BonusDeadline)

/-- Exact 3% bonificație in bani (before whole-leu rounding), gated on `0 < annualIncomeTaxRoundedBani`,
    `taxYear = 2025`, and `filedAndPaidBy2026Apr15 = true` (`0` on zero or negative tax). -/
def bonus3PctExactBani (taxYear : Nat) (filedAndPaidBy2026Apr15 : Bool)
    (annualIncomeTaxRoundedBani : Bani) : Rat :=
  if decide (0 < annualIncomeTaxRoundedBani) && bonus3PctEligible taxYear filedAndPaidBy2026Apr15 then
    bonusRate3Pct.exactBani annualIncomeTaxRoundedBani
  else
    0

/-- Whole-leu 3% bonificație in bani, gated on `0 < annualIncomeTaxRoundedBani` and OUG 8/2026 Art. 8
    eligibility. Uses `roundHalfUpRat` (agrees identically with `roundArt66HalfDownRat` on all non-ties,
    including all 4 ANAF examples); use `bonus3PctRoundedVerdict` for tie-aware `Verdict` trees. -/
def bonus3PctRoundedBani (taxYear : Nat) (filedAndPaidBy2026Apr15 : Bool)
    (annualIncomeTaxRoundedBani : Bani) : Bani :=
  if decide (0 < annualIncomeTaxRoundedBani) && bonus3PctEligible taxYear filedAndPaidBy2026Apr15 then
    roundHalfUpRat (bonusRate3Pct.exactBani annualIncomeTaxRoundedBani)
  else
    0

/-- Tie-aware `Verdict Bani` evaluator for the OUG nr. 8/2026 Art. 8 3% bonificație:
    - Collapses to `.value` whenever `roundArt66HalfDownRat exact == roundHalfUpRat exact`
      (all non-ties including all 4 ANAF worked examples, as well as ineligible / `≤ 0` tax cases);
    - Emits `.ask .roundingScopeArt66 (.value down) (.value up)` on exact 50-ban ties
      (e.g., `50 lei -> 1.50` asks `1` vs `2` lei; `1,050 lei -> 31.50` asks `31` vs `32` lei)! -/
def bonus3PctRoundedVerdict (incomeYear : Nat) (eligible : Bool)
    (annualIncomeTaxRoundedBani : Bani) : Verdict Bani :=
  let exact := bonus3PctExactBani incomeYear eligible annualIncomeTaxRoundedBani
  let down := roundArt66HalfDownRat exact
  let up := roundHalfUpRat exact
  Verdict.collapse (.ask .roundingScopeArt66 (.value down) (.value up))

/-- Net income tax payable after eligible OUG 8/2026 Art. 8 3% bonificație (in bani, half-up scalar helper).
    Use `taxAfterBonusVerdict` for tie-aware `Verdict` trees on exact 50-ban bonificație ties. -/
def taxAfterBonusBani (taxYear : Nat) (filedAndPaidBy2026Apr15 : Bool)
    (annualTaxBani : Bani) : Bani :=
  annualTaxBani - bonus3PctRoundedBani taxYear filedAndPaidBy2026Apr15 annualTaxBani

/-- Tie-aware `Verdict Bani` evaluator for net annual personal income tax payable after the
    OUG nr. 8/2026 Art. 8 3% bonificație:
    - Built directly on `bonus3PctRoundedVerdict` so exact 50-ban ties emit
      `.ask .roundingScopeArt66 (.value (tax - down)) (.value (tax - up))`
      (e.g., `50 lei` -> `.ask (.value 49 lei) (.value 48 lei)`;
      `2,750 lei` -> `.ask (.value 2,668 lei) (.value 2,667 lei)`);
    - Non-ties (including all 4 ANAF worked examples) and ineligible / `≤ 0` cases collapse to `.value`. -/
def taxAfterBonusVerdict (incomeYear : Nat) (eligible : Bool)
    (annualIncomeTaxRoundedBani : Bani) : Verdict Bani :=
  let rec applySub : Verdict Bani → Verdict Bani
    | .value bonif => .value (annualIncomeTaxRoundedBani - bonif)
    | .blocked b => .blocked b
    | .ask q y n => .ask q (applySub y) (applySub n)
  Verdict.collapse (applySub (bonus3PctRoundedVerdict incomeYear eligible annualIncomeTaxRoundedBani))

structure D212BonusResult where
  eligible : Bool
  discountBani : Bani
  incomeTaxAfterDiscountBani : Bani
deriving DecidableEq, Repr

/-- Apply the filing and payment conditions to the personal income tax alone.
    Preserve both rounded amounts when Art. 66 scope changes the result. -/
def evalD212Bonus (incomeYear : Nat) (filingDay paymentDay : Day)
    (allObligationsInclArt180Paid : Bool) (annualIncomeTaxRoundedBani : Bani) :
    Verdict D212BonusResult :=
  let eligible := isAnafBonus3PctEligibleOn incomeYear filingDay paymentDay allObligationsInclArt180Paid
  let rec amounts : Verdict Bani → Verdict D212BonusResult
    | .value tax => .value ⟨eligible, annualIncomeTaxRoundedBani - tax, tax⟩
    | .blocked b => .blocked b
    | .ask q y n => .ask q (amounts y) (amounts n)
  amounts (taxAfterBonusVerdict incomeYear eligible annualIncomeTaxRoundedBani)

theorem d212BonusDeadlineAndRounding :
    let deadline := ymd 2026 4 15
    let check := evalD212Bonus 2025 deadline
    check deadline true 300000 = .value ⟨true, 9000, 291000⟩ ∧
    check (deadline + 1) true 300000 = .value ⟨false, 0, 300000⟩ ∧
    check deadline false 300000 = .value ⟨false, 0, 300000⟩ ∧
    check deadline true 5000 = .ask .roundingScopeArt66
      (.value ⟨true, 100, 4900⟩) (.value ⟨true, 200, 4800⟩) := by
  decide +kernel


/-- **Deep Audit Regression (`C-BUG-08` / Astra `D4` / Opus `B-2, B-6, R15`)**:
    1. Exact 50-ban ties on the OUG 8/2026 3% bonificație emit `.ask .roundingScopeArt66` in BOTH
       `bonus3PctRoundedVerdict` AND `taxAfterBonusVerdict`:
       - `50 lei` (`5,000` bani -> `1.50 lei`) asks `.value 100` vs `.value 200`, and net tax asks
         `.value 4900` (`49 lei`) vs `.value 4800` (`48 lei`);
       - `1,050 lei` (`105,000` bani -> `31.50 lei`) asks `.value 3100` vs `.value 3200`;
       - `2,750 lei` (`275,000` bani -> `82.50 lei`) asks `.value 8200` vs `.value 8300`, and net tax asks
         `.value 266800` (`2,668 lei`) vs `.value 266700` (`2,667 lei`).
    2. All 4 official ANAF non-tie examples (`2,664`, `1,980`, `2,720`, `1,920` lei) collapse cleanly to `.value`
       (including Ex. 3 `2,720 lei` -> `taxAfterBonusVerdict = .value 263800`, i.e., `2,638 lei`).
    3. Zero/negative annual tax yields `0` exact and `.value 0` (never a negative bonus).
    4. Date & obligation check against `oug8D212BonusDeadline` (`2026-04-15` inclusive) for the timely
       relief-bearing declaration/rectification:
       - Filing & paying on `2026-04-15` with all obligations paid -> `true`;
       - Filing on `2026-04-16` -> `false`; paying on `2026-04-16` -> `false`;
       - Unpaid `Art. 180(2)` / other obligation (`false`) -> `false`; FY 2026 -> `false`. -/
theorem anaf_bonus_tie_asks_and_apr15_date_checked :
    -- 1. Exact .50 ties emit Verdict.ask .roundingScopeArt66 on BOTH bonificație and net tax after bonificație
    bonus3PctRoundedVerdict 2025 true 5000 =
      .ask .roundingScopeArt66 (.value 100) (.value 200) ∧
    taxAfterBonusVerdict 2025 true 5000 =
      .ask .roundingScopeArt66 (.value 4900) (.value 4800) ∧
    bonus3PctRoundedVerdict 2025 true 105000 =
      .ask .roundingScopeArt66 (.value 3100) (.value 3200) ∧
    bonus3PctRoundedVerdict 2025 true 275000 =
      .ask .roundingScopeArt66 (.value 8200) (.value 8300) ∧
    taxAfterBonusVerdict 2025 true 275000 =
      .ask .roundingScopeArt66 (.value 266800) (.value 266700) ∧
    -- 2. All 4 ANAF worked examples collapse cleanly to .value
    bonus3PctRoundedVerdict 2025 true 266400 = .value 8000 ∧
    bonus3PctRoundedVerdict 2025 true 198000 = .value 5900 ∧
    bonus3PctRoundedVerdict 2025 true 272000 = .value 8200 ∧
    taxAfterBonusVerdict 2025 true 272000 = .value 263800 ∧
    bonus3PctRoundedVerdict 2025 true 192000 = .value 5800 ∧
    -- 3. Negative/zero tax guard
    bonus3PctExactBani 2025 true 0 = 0 ∧
    bonus3PctExactBani 2025 true (-5000) = 0 ∧
    bonus3PctRoundedVerdict 2025 true (-5000) = .value 0 ∧
    -- 4. Apr 15 inclusive boundary & cumulative Art. 180(2) payment check
    isAnafBonus3PctEligibleOn 2025 (ymd 2026 4 15) (ymd 2026 4 15) true = true ∧
    isAnafBonus3PctEligibleOn 2025 (ymd 2026 4 16) (ymd 2026 4 15) true = false ∧
    isAnafBonus3PctEligibleOn 2025 (ymd 2026 4 15) (ymd 2026 4 16) true = false ∧
    isAnafBonus3PctEligibleOn 2025 (ymd 2026 4 15) (ymd 2026 4 15) false = false ∧
    isAnafBonus3PctEligibleOn 2026 (ymd 2026 4 15) (ymd 2026 4 15) true = false ∧
    bonus3PctRoundedVerdict 2025
      (isAnafBonus3PctEligibleOn 2025 (ymd 2026 4 16) (ymd 2026 4 15) true) 105000 = .value 0 ∧
    taxAfterBonusVerdict 2025
      (isAnafBonus3PctEligibleOn 2025 (ymd 2026 4 16) (ymd 2026 4 15) true) 5000 = .value 5000 := by
  decide +kernel

/-!
## 2. All 5 Official ANAF / AJFP Ilfov D212 2026 Worked Examples (`anaf_d212_examples.json`)

Every monetary amount is represented in exact bani (1 RON = 100 bani) or exact `Rat` bani,
verified line-by-line by the Lean kernel (`decide +kernel`) against the Gold D212 engine
(`RoFiscal.Calculations.AnnualReturn.evalAnnualReturn`), CAS, CASS, and Art. 66 rounding modules.
-/

/-! ### 2.1 Example 1 — PFA normă de venit (Age 66 Pensioner, CAEN 9523, Pages 29–33) -/

/-- Structured line-by-line result for a `normă de venit` PFA D212 filing (`Art. 69`, `Art. 118(2)`,
    `Art. 122`, `Art. 148`, `Art. 170`).
    Statutory rule (`Art. 118(2)`): CAS and CASS deductions apply ONLY to income determined in
    real system ("pentru care venitul net anual se determina in sistem real"), so under
    `normă de venit`, `taxableIncomeBani = adjustedNormBani`.
    Note: the `Art. 69(3)` 12 MW floor on the county income norm (prior to personal age/pensioner
    reductions) is an input-validation question outside this case fixture where the base norm
    (`44,400 lei`) is a local county norm input. -/
structure IncomeNormResult where
  baseNormBani : Nat
  adjustedNormBani : Nat
  casBaseBani : Nat
  casDueExactBani : Rat
  cassBaseBani : Nat
  cassDueExactBani : Rat
  taxableIncomeBani : Nat
  incomeTaxExactBani : Rat
  incomeTaxRoundedBani : Bani
  bonusExactBani : Rat
  bonusRoundedBani : Bani
  incomeTaxAfterBonusBani : Bani
  totalBeforeBonusBani : Bani
  totalAfterBonusBani : Bani
deriving DecidableEq, Repr

def evalIncomeNormD212 (rule : TaxYear) (minimumWage : Nat) (baseNormBani : Nat)
    (ageReductionPct : Nat) (isPensioner : Bool) (floorExempt : Bool)
    (filedAndPaidBy2026Apr15 : Bool) : IncomeNormResult :=
  let adjustedNorm : Nat := baseNormBani * (100 - ageReductionPct) / 100
  let casBase := computeD212CasBase minimumWage (adjustedNorm : Int) isPensioner none
  let casDue := d212CasRate.exactBani (casBase : Int)
  let cassBase := computeCassABaseEffective rule minimumWage (adjustedNorm : Int) floorExempt
  let cassDue := d212CassRate.exactBani (cassBase : Int)
  -- Art. 118(2): contributions are NOT deducted from the adjusted income norm!
  let taxable : Nat := adjustedNorm
  let taxExact := evalD212IncomeTaxRate.exactBani (taxable : Int)
  let taxRounded := roundArt66HalfDownRat taxExact
  let bonifExact := bonus3PctExactBani rule.toNat filedAndPaidBy2026Apr15 taxRounded
  let bonifRounded := bonus3PctRoundedBani rule.toNat filedAndPaidBy2026Apr15 taxRounded
  let taxAfterBonif := taxRounded - bonifRounded
  let casRounded := roundArt66HalfDownRat casDue
  let cassRounded := roundArt66HalfDownRat cassDue
  { baseNormBani := baseNormBani
    adjustedNormBani := adjustedNorm
    casBaseBani := casBase
    casDueExactBani := casDue
    cassBaseBani := cassBase
    cassDueExactBani := cassDue
    taxableIncomeBani := taxable
    incomeTaxExactBani := taxExact
    incomeTaxRoundedBani := taxRounded
    bonusExactBani := bonifExact
    bonusRoundedBani := bonifRounded
    incomeTaxAfterBonusBani := taxAfterBonif
    totalBeforeBonusBani := casRounded + cassRounded + taxRounded
    totalAfterBonusBani := casRounded + cassRounded + taxAfterBonif }

/-- Deterministic `normă de venit` D212 evaluator parameterized by rounding policy
    (`useArt66HalfDown = true` uses `roundArt66HalfDownRat`; `false` uses `roundHalfUpRat`
    consistently across income tax, 3% bonificație, CAS, and CASS). -/
def evalIncomeNormD212Core (rule : TaxYear) (minimumWage : Nat) (baseNormBani : Nat)
    (ageReductionPct : Nat) (isPensioner : Bool) (floorExempt : Bool)
    (filedAndPaidBy2026Apr15 : Bool) (useArt66HalfDown : Bool) : IncomeNormResult :=
  let adjustedNorm : Nat := baseNormBani * (100 - ageReductionPct) / 100
  let casBase := computeD212CasBase minimumWage (adjustedNorm : Int) isPensioner none
  let casDue := d212CasRate.exactBani (casBase : Int)
  let cassBase := computeCassABaseEffective rule minimumWage (adjustedNorm : Int) floorExempt
  let cassDue := d212CassRate.exactBani (cassBase : Int)
  -- Art. 118(2): contributions are NOT deducted from the adjusted income norm!
  let taxable : Nat := adjustedNorm
  let taxExact := evalD212IncomeTaxRate.exactBani (taxable : Int)
  let roundFn : Rat → Bani := if useArt66HalfDown then roundArt66HalfDownRat else roundHalfUpRat
  let taxRounded := roundFn taxExact
  let bonifExact := bonus3PctExactBani rule.toNat filedAndPaidBy2026Apr15 taxRounded
  let bonifRounded :=
    if decide (0 < taxRounded) && bonus3PctEligible rule.toNat filedAndPaidBy2026Apr15 then
      roundFn bonifExact
    else 0
  let taxAfterBonif := taxRounded - bonifRounded
  let casRounded := roundFn casDue
  let cassRounded := roundFn cassDue
  { baseNormBani := baseNormBani
    adjustedNormBani := adjustedNorm
    casBaseBani := casBase
    casDueExactBani := casDue
    cassBaseBani := cassBase
    cassDueExactBani := cassDue
    taxableIncomeBani := taxable
    incomeTaxExactBani := taxExact
    incomeTaxRoundedBani := taxRounded
    bonusExactBani := bonifExact
    bonusRoundedBani := bonifRounded
    incomeTaxAfterBonusBani := taxAfterBonif
    totalBeforeBonusBani := casRounded + cassRounded + taxRounded
    totalAfterBonusBani := casRounded + cassRounded + taxAfterBonif }

/-- Tie-aware `Verdict IncomeNormResult` evaluator for `normă de venit` PFA D212 filings (Opus `F5`):
    emits `.ask .roundingScopeArt66` whenever either the 10% income tax OR the 3% OUG 8/2026
    bonificație (or CAS/CASS) lands on an exact 50-ban tie where `roundArt66HalfDownRat` and
    `roundHalfUpRat` diverge, collapsing cleanly to `.value` on all non-ties (including ANAF Ex. 1). -/
def evalIncomeNormD212Verdict (taxYear : TaxYear) (minimumWage : Nat) (baseNormBani : Nat)
    (ageReductionPct : Nat) (isPensioner : Bool) (floorExempt : Bool)
    (filedAndPaidBy2026Apr15 : Bool) : Verdict IncomeNormResult :=
  let rArt66 :=
    evalIncomeNormD212Core taxYear minimumWage baseNormBani ageReductionPct isPensioner floorExempt filedAndPaidBy2026Apr15 true
  let rHalfUp :=
    evalIncomeNormD212Core taxYear minimumWage baseNormBani ageReductionPct isPensioner floorExempt filedAndPaidBy2026Apr15 false
  Verdict.collapse (.ask .roundingScopeArt66 (.value rArt66) (.value rHalfUp))

/-- **Final Recheck Regression (Opus `F5` — Tie-Aware `evalIncomeNormD212Verdict`)**:
    1. `norm = 27,500 lei` (`2,750,000` bani): `tax = 2,750 lei`, `bonifExact = 82.50 lei` ->
       emits `.ask .roundingScopeArt66` between `bonif = 82 / taxAfter = 2,668` and `bonif = 83 / taxAfter = 2,667`!
    2. `norm = 27,505 lei` (`2,750,500` bani): `taxExact = 2,750.50 lei` ->
       emits `.ask .roundingScopeArt66` between `taxRounded = 2,750` and `taxRounded = 2,751` (both with and without bonificație)!
    3. Non-ties collapse cleanly to `.value`: ANAF Ex. 1 (`baseNorm = 44,400`, `40%` reduction -> `26,640 lei`)
       AND `norm = 36,800 lei` (`0%` reduction -> `tax = 3,680`, `bonif = 110.40 -> 110`, `taxAfter = 3,570`)! -/
theorem anaf_reg_final_f5_income_norm_verdict_ties_ask :
    (match evalIncomeNormD212Verdict .y2025 minimumWage4050Bani 2750000 0 false true true with
     | .ask .roundingScopeArt66 (.value rDown) (.value rUp) =>
         decide (rDown.incomeTaxRoundedBani = 275000 ∧
                 rDown.bonusExactBani = 8250 ∧
                 rDown.bonusRoundedBani = 8200 ∧
                 rDown.incomeTaxAfterBonusBani = 266800 ∧
                 rUp.incomeTaxRoundedBani = 275000 ∧
                 rUp.bonusRoundedBani = 8300 ∧
                 rUp.incomeTaxAfterBonusBani = 266700)
     | _ => false) = true ∧
    (match evalIncomeNormD212Verdict .y2025 minimumWage4050Bani 2750500 0 false true true,
           evalIncomeNormD212Verdict .y2025 minimumWage4050Bani 2750500 0 false true false with
     | .ask .roundingScopeArt66 (.value rTDown) (.value rTUp),
       .ask .roundingScopeArt66 (.value rNoBDown) (.value rNoBUp) =>
         decide (rTDown.incomeTaxExactBani = 275050 ∧
                 rTDown.incomeTaxRoundedBani = 275000 ∧
                 rTUp.incomeTaxRoundedBani = 275100 ∧
                 rNoBDown.incomeTaxRoundedBani = 275000 ∧
                 rNoBUp.incomeTaxRoundedBani = 275100)
     | _, _ => false) = true ∧
    (match evalIncomeNormD212Verdict .y2025 minimumWage4050Bani 4440000 40 true true true,
           evalIncomeNormD212Verdict .y2025 minimumWage4050Bani 3680000 0 true true true with
     | .value rEx1, .value r36800 =>
         decide (rEx1.adjustedNormBani = 2664000 ∧
                 rEx1.bonusRoundedBani = 8000 ∧
                 rEx1.totalAfterBonusBani = 524800 ∧
                 r36800.adjustedNormBani = 3680000 ∧
                 r36800.incomeTaxRoundedBani = 368000 ∧
                 r36800.bonusExactBani = 11040 ∧
                 r36800.bonusRoundedBani = 11000 ∧
                 r36800.incomeTaxAfterBonusBani = 357000)
     | _, _ => false) = true := by
  decide +kernel

/-- **ANAF D212 2026 Example 1 (CAEN 9523, age 66 pensioner, normă de venit)**:
    - Base norm `44,400 lei − 40% = 26,640 lei`
    - CAS = `0` for BOTH independent reasons (`26,640 < 48,600` AND `Art. 150(1)` pensioner exemption)
    - CASS = `2,664 lei` (`26,640 × 10%`, non-deductible per `Art. 118(2)`!)
    - Income tax = `2,664 lei` (`26,640 × 10%`)
    - **OUG 8/2026 Art. 8 eligibility proven BOTH ways**:
      - `filedAndPaidBy2026Apr15 = true` (FY 2025, filed & paid by 2026-04-15): 3% bonificație
        = `79.92 -> 80 lei` (identical under half-up and Art. 66 half-down), net tax = `2,584 lei`,
        total D212 balance due = **`5,248 lei`**.
      - `filedAndPaidBy2026Apr15 = false` (e.g., 16 April 2026 filing): bonificație = **`0 lei`**,
        net tax = `2,664 lei`, total D212 balance due = **`5,328 lei`**!
      - Wrong tax year (`rule = .y2026`): bonificație = **`0 lei`** even if `filedAndPaidBy2026Apr15 = true`! -/
theorem anaf_d212_example1_income_norm :
    let rEligible := evalIncomeNormD212 .y2025 minimumWage4050Bani 4440000 40 true true true
    let rLateApr16 := evalIncomeNormD212 .y2025 minimumWage4050Bani 4440000 40 true true false
    let rYear2026 := evalIncomeNormD212 .y2026 minimumWage4050Bani 4440000 40 true true true
    rEligible.adjustedNormBani = 2664000 ∧
    rEligible.casBaseBani = 0 ∧
    rEligible.casDueExactBani = 0 ∧
    -- Verify CAS is ALSO 0 solely from being below 12 MW (48,600 lei), even without pensioner exemption:
    computeD212CasBase minimumWage4050Bani 2664000 false none = 0 ∧
    RoFiscal.Articles.Art135_150_Cas.minBase (minimumWage4050Bani : Int) 2664000 = 0 ∧
    rEligible.cassBaseBani = 2664000 ∧
    RoFiscal.Articles.Art153_183_Cass.pfaBase (minimumWage4050Bani : Int) 2664000 true = 2664000 ∧
    rEligible.cassDueExactBani = 266400 ∧
    rEligible.taxableIncomeBani = 2664000 ∧
    rEligible.incomeTaxExactBani = 266400 ∧
    rEligible.incomeTaxRoundedBani = 266400 ∧
    -- Eligible (FY 2025, filed & paid by 2026-04-15 inclusive): 80 lei bonificație -> 5,248 lei
    rEligible.bonusExactBani = (7992 : Rat) ∧
    rEligible.bonusRoundedBani = 8000 ∧
    roundArt66HalfDownRat rEligible.bonusExactBani = 8000 ∧
    rEligible.incomeTaxAfterBonusBani = 258400 ∧
    rEligible.totalBeforeBonusBani = 532800 ∧
    rEligible.totalAfterBonusBani = 524800 ∧
    -- Ineligible (16 April 2026 filing): 0 bonificație -> 5,328 lei
    rLateApr16.bonusExactBani = 0 ∧
    rLateApr16.bonusRoundedBani = 0 ∧
    rLateApr16.incomeTaxAfterBonusBani = 266400 ∧
    rLateApr16.totalAfterBonusBani = 532800 ∧
    -- Ineligible (FY 2026, outside OUG 8/2026 Art. 8 scope): 0 bonificație -> 5,328 lei
    rYear2026.bonusRoundedBani = 0 ∧
    rYear2026.totalAfterBonusBani = 532800 := by
  decide +kernel

/-! ### 2.2 Example 2 — PFI Medic Sistem Real + Employee (Pages 34–40) -/

/-- Exact facts of ANAF D212 2026 Example 2 for `AnnualReturn.evalAnnualReturn`:
    PFI medic (`gross 30,000 − expenses 8,000 = 22,000 net`), concurrently an employee with
    annual gross salary `≥ 6 MW = 24,300 lei` (`Art. 174(7)(a)` waives 6 MW floor). -/
def ex2D212Facts : AnnualReturnFacts :=
  { pfaGrossBani := 3000000
    pfaDeductibleBani := 800000
    salaryBani := 3000000 }

/-- **ANAF D212 2026 Example 2 (PFI medic sistem real + employee)**:
    Verified directly through the public Gold evaluator `AnnualReturn.evalAnnualReturn 2025 d212MinimumWage4050`
    (unconditional collapsed `.value`) AND cross-checked against `L2.CAS`, `L2.CASS`, and gated
    OUG 8/2026 Art. 8 3% bonificație:
    - Net = `22,000 lei`, CAS = `0` (`< 48,600`), CASS = `2,200 lei` (6 MW floor `24,300` waived!)
    - Deductible CASS = `2,200 lei` -> taxable = `19,800 lei` -> Tax = `1,980 lei`
    - Eligible 3% bonificație (`filedAndPaidBy2026Apr15 = true`): `59.40 -> 59 lei` -> net tax = `1,921 lei`,
      total balance = **`4,121 lei`** (`4,180 lei` without bonificație / after 2026-04-15). -/
theorem anaf_d212_example2_pfi_medic_employee :
    (match evalAnnualReturn 2025 d212MinimumWage4050 ex2D212Facts with
     | .value r =>
         let bonifExact := bonus3PctExactBani 2025 true r.taxRoundedBani
         let bonif := bonus3PctRoundedBani 2025 true r.taxRoundedBani
         let taxNet := taxAfterBonusBani 2025 true r.taxRoundedBani
         let totalAfterBonif := r.totalD212OwedExactBani - (bonif : Rat)
         let totalLate := r.totalD212OwedExactBani - (bonus3PctRoundedBani 2025 false r.taxRoundedBani : Rat)
         decide (
           r.pfaNetBani = 2200000 ∧
           r.casBaseBani = 0 ∧
           r.casDueExactBani = 0 ∧
           r.cassABaseArt170_1Bani = 2200000 ∧
           r.cassABaseEffectiveBani = 2200000 ∧
           r.cassATopUpExactBani = 0 ∧
           r.cassATotalExactBani = 220000 ∧
           r.deductibleCassExactBani = 220000 ∧
           r.taxableBaseExactBani = 1980000 ∧
           r.taxExactBani = 198000 ∧
           r.taxRoundedBani = 198000 ∧
           bonifExact = (5940 : Rat) ∧
           bonif = 5900 ∧
           roundArt66HalfDownRat bonifExact = 5900 ∧
           taxNet = 192100 ∧
           r.totalD212OwedExactBani = 418000 ∧
           totalAfterBonif = 412100 ∧
           totalLate = 418000
         )
     | _ => false) = true ∧
    RoFiscal.Articles.Art135_150_Cas.minBase (minimumWage4050Bani : Int) 2200000 = 0 ∧
    RoFiscal.Articles.Art153_183_Cass.pfaBase (minimumWage4050Bani : Int) 2200000 true = 2200000 := by
  decide +kernel

/-- Contrast witness for Example 2 via `AnnualReturn.evalAnnualReturn`: without employee status
    (`salaryBani := 0`), the Art. 174(6) 6 MW floor binds at `24,300 lei` (`CASS = 2,430 lei`,
    non-deductible floor top-up `230 lei`), while taxable income remains `19,800 lei` and
    income tax remains `1,980 lei` (`totalD212OwedExactBani = 4,410 lei`). -/
theorem anaf_d212_example2_without_employee_exemption :
    let noEmp : AnnualReturnFacts := { ex2D212Facts with salaryBani := 0 }
    (match evalAnnualReturn 2025 d212MinimumWage4050 noEmp with
     | .value r =>
         decide (
           r.cassABaseEffectiveBani = 2430000 ∧
           r.cassATotalExactBani = 243000 ∧
           r.cassATopUpExactBani = 23000 ∧
           r.deductibleCassExactBani = 220000 ∧
           r.taxableBaseExactBani = 1980000 ∧
           r.taxRoundedBani = 198000 ∧
           r.totalD212OwedExactBani = 441000
         )
     | _ => false) = true := by
  decide +kernel

/-! ### 2.3 Example 3 — PFA Sistem Real + IP Withholding + Paid Dividends (Pages 41–48) -/

/-- Exact facts of ANAF D212 2026 Example 3 for `AnnualReturn.evalAnnualReturn`:
    - PFA: `100,000` gross − `32,000` deductible = `68,000` net, `20,000` carried-forward prior loss
    - IP: `50,000` net (`12,150` CAS withheld at source under `Art. 151(6)`; `4,860` CASS withheld at source)
    - Dividends: `48,000` net already paid in 2025 (`explicitWithheldBani := some 0`). -/
def ex3D212Facts : AnnualReturnFacts :=
  { pfaGrossBani := 10000000
    pfaDeductibleBani := 3200000
    priorLossCarryforwardBani := 2000000
    ipNetBani := 5000000
    dividends :=
      [{ grossBani := 4800000
         distributedYear := 2025
         paidInIncomeYear := some true
         explicitWithheldBani := some 0 }]
    casWithheldBani := 1215000
    bucketBCassWithheldBani := 486000 }

/-- **ANAF D212 2026 Example 3 (PFA + IP + Dividends) — Routed Directly Through `AnnualReturn.evalAnnualReturn`**:
    Resolves the SpecA BLOCKER (`26,715 lei` erroneous balance vs statutory `26,530 lei`) AND settles
    CAS withholding directly inside `evalAnnualReturn` (`r.totalD212OwedExactBani = 26,530 lei` with ZERO
    external subtraction!):
    - `evalAnnualReturn 2025 d212MinimumWage4050 ex3D212Facts` directly computes:
      - `pfaNet = 68,000`, `lossUsed = 20,000`, `recalcNet = 48,000`
      - `casCumul = 118,000 >= 24 MW (97,200)` -> **`casBase = 97,200 lei`**, **`casDue = 24,300 lei`**
        (full annual CAS kept for `Art. 118(2^2)` deductible proration!), less `12,150` IP CAS withheld
        -> **`casSettlementBalanceExactBani = 12,150 lei`**
      - Bucket A CASS = `6,800 lei` (ignores Art. 118 prior loss); Bucket B CASS = `9,720 lei`
        (less `4,860` withheld -> settlement balance `4,860 lei`; total CASS balance = `11,660 lei`)
    - **Cleanly separates the two Art. 118(2^2) proportional-CAS computation paths**:
      1. **`statutoryArt118_2_2` (LAW — directly produced by `evalAnnualReturn`)**:
         Exact rational weight `68,000 / 118,000 = 68 / 118`:
         `dedCas = 24,300 × 68/118 = 82,620,000 / 59` bani (`14,003.3898... lei`),
         `taxable = 160,460,000 / 59` bani (`27,196.6101... lei`),
         `taxExact = 16,046,000 / 59` bani (`2,719.6610... lei`) -> **`tax = 2,720 lei`**.
      2. **`anafPdfShortcut57_6` (ANAF PDF administrative shortcut — no basis in Art. 118(2^2))**:
         Rounds the weight to 1 decimal (`57.6% = 576/1000`):
         `dedCas = round(13,996.80) = 13,997 lei`, `taxable = 27,203 lei`,
         `taxExact = 2,720.30 lei` -> `2,720 lei`.
         This coincides with `statutoryArt118_2_2` ONLY on Example 3's specific numbers
         (see `anaf_d212_example3_shortcut_diverges_at_loss_19996` below for the 1-leu counterexample!).
    - **All final D212 totals come directly from public `evalAnnualReturn`**:
      - Pre-relief D212 balance due = **`r.totalD212OwedExactBani = 26,530 lei`** (`2,653,000` bani)
      - With eligible OUG 8/2026 3% bonificație (`82 lei`) = **`26,448 lei`** (`2,644,800` bani)
      - Filed after 2026-04-15 (`filedAndPaidBy2026Apr15 = false`) = **`26,530 lei`**. -/
theorem anaf_d212_example3_pfa_ip_dividends :
    (match evalAnnualReturn 2025 d212MinimumWage4050 ex3D212Facts with
     | .value r =>
         -- Path 1 (LAW): Statutory Art. 118(2^2) exact 68/118 proration directly from AnnualReturn
         let statutoryArt118_2_2_dedCasExact : Rat := r.deductibleCasExactBani
         let statutoryArt118_2_2_dedCasRounded : Bani := roundHalfUpRat statutoryArt118_2_2_dedCasExact
         let statutoryArt118_2_2_taxable : Rat := r.taxableBaseExactBani
         let statutoryArt118_2_2_taxExact : Rat := r.taxExactBani
         let statutoryArt118_2_2_taxRounded : Bani := r.taxRoundedBani
         -- Path 2 (ANAF PDF administrative shortcut): 1-decimal 57.6% weight (no statutory basis)
         let anafPdfShortcut57_6_dedCasExact : Rat := r.casDueExactBani * ((576 : Rat) / 1000)
         let anafPdfShortcut57_6_dedCasRounded : Bani := roundHalfUpRat anafPdfShortcut57_6_dedCasExact
         let anafPdfShortcut57_6_taxable : Rat :=
           r.recalcNetExactBani - (anafPdfShortcut57_6_dedCasRounded : Rat) - r.cassAArt174_1ExactBani
         let anafPdfShortcut57_6_taxExact : Rat := anafPdfShortcut57_6_taxable / 10
         let anafPdfShortcut57_6_taxRounded : Bani := roundArt66HalfDownRat anafPdfShortcut57_6_taxExact
         -- Final totals built DIRECTLY on public `r.totalD212OwedExactBani` (no external CAS subtraction!)
         let bonifExact := bonus3PctExactBani 2025 true statutoryArt118_2_2_taxRounded
         let bonif := bonus3PctRoundedBani 2025 true statutoryArt118_2_2_taxRounded
         let taxAfterBonif := taxAfterBonusBani 2025 true statutoryArt118_2_2_taxRounded
         let afterBonifTotalD212Balance : Rat := r.totalD212OwedExactBani - (bonif : Rat)
         let lateTotalD212Balance : Rat :=
           r.totalD212OwedExactBani - (bonus3PctRoundedBani 2025 false statutoryArt118_2_2_taxRounded : Rat)
         decide (
           r.pfaNetBani = 6800000 ∧
           r.lossUsedExactBani = 2000000 ∧
           r.recalcNetExactBani = 4800000 ∧
           r.casCumulBani = 11800000 ∧
           r.casBaseBani = 9720000 ∧
           r.casDueExactBani = 2430000 ∧
           r.casSettlementBalanceExactBani = 1215000 ∧
           r.cassABaseEffectiveBani = 6800000 ∧
           r.cassATotalExactBani = 680000 ∧
           r.bucketBCumulExactBani = 9800000 ∧
           r.bucketBCassBaseBani = 9720000 ∧
           r.bucketBCassAnnualExactBani = 972000 ∧
           r.bucketBCassSettlementExactBani = 486000 ∧
           r.cassATotalExactBani + r.bucketBCassAnnualExactBani = 1652000 ∧
           r.cassATotalExactBani + r.bucketBCassSettlementExactBani = 1166000 ∧
           -- Statutory Art. 118(2^2) path (from AnnualReturn)
           statutoryArt118_2_2_dedCasExact = (82620000 : Rat) / 59 ∧
           statutoryArt118_2_2_dedCasRounded = 1400300 ∧
           statutoryArt118_2_2_taxable = (160460000 : Rat) / 59 ∧
           statutoryArt118_2_2_taxExact = (16046000 : Rat) / 59 ∧
           statutoryArt118_2_2_taxRounded = 272000 ∧
           roundHalfUpRat statutoryArt118_2_2_taxExact = 272000 ∧
           -- ANAF PDF 57.6% shortcut path (coincidentally yields 2,720 ONLY on these numbers)
           anafPdfShortcut57_6_dedCasExact = 1399680 ∧
           anafPdfShortcut57_6_dedCasRounded = 1399700 ∧
           anafPdfShortcut57_6_taxable = 2720300 ∧
           anafPdfShortcut57_6_taxExact = 272030 ∧
           anafPdfShortcut57_6_taxRounded = 272000 ∧
           statutoryArt118_2_2_taxRounded = anafPdfShortcut57_6_taxRounded ∧
           -- Statutory bonificație & final D212 balances directly from `evalAnnualReturn` (26,530 pre-relief; 26,448 after bonif)
           bonifExact = 8160 ∧
           bonif = 8200 ∧
           roundArt66HalfDownRat bonifExact = 8200 ∧
           taxAfterBonif = 263800 ∧
           r.totalD212OwedExactBani = 2653000 ∧
           afterBonifTotalD212Balance = 2644800 ∧
           lateTotalD212Balance = 2653000
         )
     | _ => false) = true := by
  decide +kernel

/-- **Opus O-2 1-Leu Divergence Counterexample (`loss = 19,996 lei` instead of `20,000 lei`)**:
    Proves that ANAF's `57.6%` PDF shortcut is NOT invariant with statutory `Art. 118(2^2)`:
    with carried-forward loss `19,996 lei` (`recalcNet = 48,004 lei`):
    - **Statutory `Art. 118(2^2)`** via `AnnualReturn.evalAnnualReturn` (`68/118`):
      `taxable = 160,483,600 / 59` bani (`27,200.6101... lei`),
      `taxExact = 16,048,360 / 59` bani (`2,720.0610... lei`) -> **`2,720 lei`**!
    - **ANAF PDF `57.6%` shortcut** (`dedCas = 13,997 lei`):
      `taxable = 48,004 − 13,997 − 6,800 = 27,207 lei`,
      `taxExact = 2,720.70 lei` -> **`2,721 lei`** (overcharges by **`+1 leu`**)! -/
theorem anaf_d212_example3_shortcut_diverges_at_loss_19996 :
    let inp19996 : AnnualReturnFacts := { ex3D212Facts with priorLossCarryforwardBani := 1999600 }
    (match evalAnnualReturn 2025 d212MinimumWage4050 inp19996 with
     | .value r =>
         let anafShortcutDedCas : Bani := roundHalfUpRat (r.casDueExactBani * ((576 : Rat) / 1000))
         let anafShortcutTaxable : Rat :=
           r.recalcNetExactBani - (anafShortcutDedCas : Rat) - r.cassAArt174_1ExactBani
         let anafShortcutTaxExact : Rat := anafShortcutTaxable / 10
         let anafShortcutTaxRounded : Bani := roundArt66HalfDownRat anafShortcutTaxExact
         decide (
           r.recalcNetExactBani = 4800400 ∧
           r.deductibleCasExactBani = (82620000 : Rat) / 59 ∧
           r.taxableBaseExactBani = (160483600 : Rat) / 59 ∧
           r.taxExactBani = (16048360 : Rat) / 59 ∧
           r.taxRoundedBani = 272000 ∧
           anafShortcutDedCas = 1399700 ∧
           anafShortcutTaxable = 2720700 ∧
           anafShortcutTaxExact = 272070 ∧
           anafShortcutTaxRounded = 272100 ∧
           roundHalfUpRat anafShortcutTaxExact = 272100 ∧
           anafShortcutTaxRounded - r.taxRoundedBani = 100
         )
     | _ => false) = true := by
  decide +kernel

/-! ### 2.4 Example 4 — Two Rental Contracts (PF + PJ under Art. 84^1) & D212 Slide-Typo Invariance (Pages 49–53) -/

/-- Exact net rental income after the 20% forfait deduction (`Art. 84(2)` / `Art. 84^1(4)`). -/
def rentalNetBani (grossBani : Nat) : Nat :=
  grossBani - grossBani * 20 / 100

/-- **ANAF D212 2026 Example 4 (PF + PJ rental contracts + D212 Slide-Typo Invariance)**:
    - PF contract: `24,000 − 20% (4,800) = 19,200` net -> 10% D212 tax = `1,920`,
      eligible 3% bonificație = `57.60 -> 58`, net tax = `1,862` (`1,920` if filed after 2026-04-15)
    - PJ contract (final withholding by PJ payer under `Art. 84^1`): page 51 uses `32,000 − 20% = 25,600`
      net -> cumulated `44,800`; page 49 narrative typo says `30,000 − 20% = 24,000` net -> cumulated `43,200`
    - **Scope of typo invariance**: invariance holds strictly on the **D212 lines** (`CASS = 2,430 lei`,
      `PF tax = 1,920 lei`, total D212 balance = `4,350 lei` pre-bonificație / `4,292 lei` with eligible
      bonificație), verified through `AnnualReturn.evalAnnualReturn` and `L2.CASS.bandBase`.
    - **Non-invariant outside D212**: the PJ payer's `Art. 84^1` final withholding tax (declared by the PJ
      payer, NOT on the individual's D212) differs by **`160 lei`** (`2,400 lei` on `30,000` gross vs
      `2,560 lei` on `32,000` gross)! -/
theorem anaf_d212_example4_rentals_and_typo_invariance :
    let pfGross : Nat := 2400000
    let pfDed : Rat := rentalForfaitRate20Pct.exactBani (pfGross : Int)
    let pfNet : Nat := rentalNetBani pfGross
    let pfTaxExact : Rat := evalD212IncomeTaxRate.exactBani (pfNet : Int)
    let pfTax : Bani := roundArt66HalfDownRat pfTaxExact
    let bonifExact := bonus3PctExactBani 2025 true pfTax
    let bonif := bonus3PctRoundedBani 2025 true pfTax
    let pfTaxAfterBonif := taxAfterBonusBani 2025 true pfTax
    -- PJ contract: page 51 calculation (32,000) vs page 49 narrative typo (30,000)
    let pjNet_p51 : Nat := rentalNetBani 3200000
    let pjNet_p49 : Nat := rentalNetBani 3000000
    -- PJ payer's Art. 84^1 final withholding tax (10% of PJ net): NOT invariant (differs by 160 lei!)
    let pjWithholding_p51 : Bani := roundArt66HalfDownRat (evalD212IncomeTaxRate.exactBani (pjNet_p51 : Int))
    let pjWithholding_p49 : Bani := roundArt66HalfDownRat (evalD212IncomeTaxRate.exactBani (pjNet_p49 : Int))
    (match evalAnnualReturn 2025 d212MinimumWage4050 { rentsNetBani := pfNet + pjNet_p51 },
           evalAnnualReturn 2025 d212MinimumWage4050 { rentsNetBani := pfNet + pjNet_p49 } with
     | .value r_p51, .value r_p49 =>
         decide (
           pfDed = 480000 ∧
           pfNet = 1920000 ∧
           pfTaxExact = 192000 ∧
           pfTax = 192000 ∧
           bonifExact = 5760 ∧
           bonif = 5800 ∧
           roundArt66HalfDownRat bonifExact = 5800 ∧
           pfTaxAfterBonif = 186200 ∧
           pjNet_p51 = 2560000 ∧
           pjNet_p49 = 2400000 ∧
           -- PJ payer Art. 84^1 withholding diverges by 160 lei (2,400 vs 2,560)
           pjWithholding_p49 = 240000 ∧
           pjWithholding_p51 = 256000 ∧
           pjWithholding_p51 - pjWithholding_p49 = 16000 ∧
           -- D212 lines: exact slide-typo invariance across Bucket B CASS in AnnualReturn
           r_p51.bucketBCumulExactBani = 4480000 ∧
           r_p49.bucketBCumulExactBani = 4320000 ∧
           r_p51.bucketBCassBaseBani = 2430000 ∧
           r_p49.bucketBCassBaseBani = 2430000 ∧
           r_p51.bucketBCassBaseBani = r_p49.bucketBCassBaseBani ∧
           r_p51.bucketBCassAnnualExactBani = 243000 ∧
           r_p49.bucketBCassAnnualExactBani = 243000 ∧
           r_p51.bucketBCassSettlementExactBani = 243000 ∧
           r_p49.bucketBCassSettlementExactBani = 243000 ∧
           RoFiscal.Articles.Art153_183_Cass.bandBase (minimumWage4050Bani : Int) 4480000 = 2430000 ∧
           RoFiscal.Articles.Art153_183_Cass.bandBase (minimumWage4050Bani : Int) 4320000 = 2430000 ∧
           -- D212 totals (PF tax + Bucket B CASS)
           (pfTax : Rat) + r_p51.bucketBCassSettlementExactBani = 435000 ∧
           (pfTaxAfterBonif : Rat) + r_p51.bucketBCassSettlementExactBani = 429200
         )
     | _, _ => false) = true := by
  decide +kernel

private theorem evalCore_rents_in_6_12MinimumWage (r : Nat) (hlo : 2430000 ≤ r) (hhi : r < 4860000) :
    (evalD212Core .y2025 minimumWage4050Bani { rentsNetBani := r } 0 true).bucketBCassBaseBani = 2430000 ∧
    (evalD212Core .y2025 minimumWage4050Bani { rentsNetBani := r } 0 true).bucketBCassAnnualExactBani = 243000 := by
  have hcumul : (evalD212Core .y2025 minimumWage4050Bani { rentsNetBani := r } 0 true).bucketBCumulExactBani = (r : Rat) := by
    simp only [evalD212Core, ipForCassArt154_1_h1, sumDividendAmounts, sumRats, List.map_nil]
    grind
  have hge : ¬((r : Rat) < ((6 * minimumWage4050Bani : Nat) : Rat)) := by
    have hle : ((6 * minimumWage4050Bani : Nat) : Rat) ≤ (r : Rat) :=
      Rat.natCast_le_natCast.mpr (by unfold minimumWage4050Bani; omega)
    grind
  have hlt : (r : Rat) < ((12 * minimumWage4050Bani : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (by unfold minimumWage4050Bani; omega)
  have hbase : computeBucketBCassBase minimumWage4050Bani
      (evalD212Core .y2025 minimumWage4050Bani { rentsNetBani := r } 0 true).bucketBCumulExactBani = 2430000 := by
    rw [hcumul]
    simp only [computeBucketBCassBase, hge, hlt, ↓reduceIte]
    rfl
  change computeBucketBCassBase minimumWage4050Bani
      (evalD212Core .y2025 minimumWage4050Bani { rentsNetBani := r } 0 true).bucketBCumulExactBani = 2430000 ∧
    d212CassRate.exactBani (computeBucketBCassBase minimumWage4050Bani
      (evalD212Core .y2025 minimumWage4050Bani { rentsNetBani := r } 0 true).bucketBCumulExactBani : Int) = 243000
  rw [hbase]
  exact ⟨rfl, by decide +kernel⟩

/-- General D212 Bucket B bracket-invariance theorem for Example 4 (via `AnnualReturn.evalD212Core`):
    ANY two PJ net rental amounts `pj1, pj2` whose sum with PF net rent (`19,200 lei`) stays inside
    `[6 MW, 12 MW) = [24,300, 48,600)` produce the EXACT same D212 Bucket B CASS base (`24,300 lei`)
    and CASS due (`2,430 lei`) — while the PJ payer's separate `Art. 84^1` withholding varies with `pj`. -/
theorem anaf_d212_example4_general_bracket_invariance (pj1 pj2 : Nat)
    (h1lo : 2430000 ≤ 1920000 + pj1) (h1hi : 1920000 + pj1 < 4860000)
    (h2lo : 2430000 ≤ 1920000 + pj2) (h2hi : 1920000 + pj2 < 4860000) :
    let r1 := evalD212Core .y2025 minimumWage4050Bani { rentsNetBani := 1920000 + pj1 } 0 true
    let r2 := evalD212Core .y2025 minimumWage4050Bani { rentsNetBani := 1920000 + pj2 } 0 true
    r1.bucketBCassBaseBani = 2430000 ∧
    r2.bucketBCassBaseBani = 2430000 ∧
    r1.bucketBCassAnnualExactBani = r2.bucketBCassAnnualExactBani := by
  have h1 := evalCore_rents_in_6_12MinimumWage (1920000 + pj1) h1lo h1hi
  have h2 := evalCore_rents_in_6_12MinimumWage (1920000 + pj2) h2lo h2hi
  exact ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩

/-! ### 2.5 Example 5 — Cap. II Optional CASS 2026 (`Art. 180(2)` + `Art. 182`, No Income, Pages 54–55) -/

/-- `Art. 180(2)` (6 MW optional CASS base) + `Art. 182` (two-tranche payment rule: 25% at filing,
    75% by May 25 of the following year).
    **Important modeling note (`O-3`)**:
    - ANAF PDF p. 54 prints ONLY the annual liability (`2,430 lei`), the first tranche (`25% (607 lei)`),
      and the second tranche percentage (`75%`) due by 25 May 2027.
    - `607 lei` from exact `607.50 lei` distinguishes half-up (`608 lei`) from the observed first
      payment, and is consistent with **BOTH** Art. 66 half-down AND whole-leu floor truncation —
      it does NOT prove that Title IV `Art. 66` extends generally to Title V!
    - `tranche2ConservingRemainderModelBani = 1,823 lei` (`2,430 − 607`) is explicitly a
      **conserving-remainder modeling note** (NOT asserted as printed in the PDF; alternatives
      include exact `607.50 + 1,822.50` or truncated `607 + 1,822`). -/
structure OptionalCassCapIIResult where
  annualBaseBani : Nat
  annualDueExactBani : Rat
  annualDueBani : Bani
  tranche1ExactBani : Rat
  tranche1Art66HalfDownBani : Bani
  tranche1FloorTruncBani : Bani
  tranche1HalfUpContrastBani : Bani
  tranche2ConservingRemainderModelBani : Bani
deriving DecidableEq, Repr

def evalOptionalCassCapII (minimumWage : Nat) : OptionalCassCapIIResult :=
  let base := 6 * minimumWage
  let dueExact := d212CassRate.exactBani (base : Int)
  let dueBani := roundArt66HalfDownRat dueExact
  let t1Rate : Rate := { num := 25, den := 100, den_pos := by omega }
  let t1Exact := t1Rate.exactBani dueBani
  let t1Art66 := roundArt66HalfDownRat t1Exact
  let t1FloorTrunc : Bani := (t1Exact.floor / 100) * 100
  let t1HalfUp := roundHalfUpRat t1Exact
  -- Modeling note (not printed in PDF p. 54): conserving remainder 2,430 - 607 = 1,823 lei
  let t2RemModel := dueBani - t1Art66
  { annualBaseBani := base
    annualDueExactBani := dueExact
    annualDueBani := dueBani
    tranche1ExactBani := t1Exact
    tranche1Art66HalfDownBani := t1Art66
    tranche1FloorTruncBani := t1FloorTrunc
    tranche1HalfUpContrastBani := t1HalfUp
    tranche2ConservingRemainderModelBani := t2RemModel }

/-- Distinguish the exact instalment from the whole-lei amount illustrated on page 54.
    Other rounding policies and a modelled second instalment are outside this example. -/
structure OptionalCassAmounts where
  annualDueBani : Bani
  tranche1ExactBani : Rat
  exampleFirstPaymentBani : Bani
deriving DecidableEq, Repr

def evalAnafOptionalCass : OptionalCassAmounts :=
  let amounts := evalOptionalCassCapII minimumWage4050Bani
  ⟨amounts.annualDueBani, amounts.tranche1ExactBani, amounts.tranche1Art66HalfDownBani⟩

theorem optionalCass2026_amounts :
    evalAnafOptionalCass = ⟨243000, 60750, 60700⟩ := by
  decide +kernel

/-- **ANAF D212 2026 Example 5 (Cap. II Optional CASS 2026, `Art. 180(2)` + `Art. 182`, no income)**:
    - Base = `6 × 4,050 = 24,300 lei`, Annual CASS = `2,430 lei` (printed on PDF p. 54)
    - First tranche (`25%` per `Art. 182`) exact = **`607.50 lei`** (`60,750 bani`, exact 50.00-ban tie)
    - Observed PDF p. 54 first tranche = **`607 lei`**, which is consistent with BOTH
      `roundArt66HalfDownRat` (`607 lei`) AND whole-leu floor truncation (`607 lei`), while ruling out
      `roundHalfUpRat` (`608 lei`) — without establishing a general statutory extension of Title IV
      `Art. 66` to Title V!
    - Modeling note (NOT printed in the PDF): the conserving remainder is `1,823 lei` (`607 + 1,823 = 2,430`),
      alongside unprinted alternatives `607.50 + 1,822.50` (exact) or `607 + 1,822` (both truncated). -/
theorem anaf_d212_example5_optional_cass_consistent_with_half_down :
    let r := evalOptionalCassCapII minimumWage4050Bani
    r.annualBaseBani = 2430000 ∧
    r.annualDueExactBani = 243000 ∧
    r.annualDueBani = 243000 ∧
    r.tranche1ExactBani = 60750 ∧
    r.tranche1Art66HalfDownBani = 60700 ∧
    r.tranche1FloorTruncBani = 60700 ∧
    r.tranche1Art66HalfDownBani = r.tranche1FloorTruncBani ∧
    r.tranche1HalfUpContrastBani = 60800 ∧
    r.tranche1Art66HalfDownBani ≠ r.tranche1HalfUpContrastBani ∧
    -- Modeling note (not asserted as printed in PDF p. 54):
    r.tranche2ConservingRemainderModelBani = 182300 ∧
    r.tranche1Art66HalfDownBani + r.tranche2ConservingRemainderModelBani = r.annualDueBani := by
  decide +kernel

/-!
## 3. D100 (Microenterprise 1% + Dividend 16%) & D101 (Annual Profit Tax + Art. 31 + IMCA)
Reconciliation Vectors (Synthetic Statutory Reconciliations via `TitleII_III` & `AnnualReturn`)
-/

/-- Reference illustrative BNR year-end closing rate: `5.0000 RON/EUR` (`ron4 = 50,000`). -/
def bnr50000 : BnrRate := { ron4 := 50000, pos := by omega }

/-- **D100 Reconciliation Vector 1 (FY 2026 Quarterly 1% Microenterprise Tax on Art. 53 Base with Q4 FX Gain)**:
    Routed through `TitleII_III` (`evalMicroEligibility`, `Art53Base`, `microTaxDue`):
    - Eligible 2026 microenterprise (`380,000 RON <= 500,000 RON = 100k EUR` at 5.0000 RON/EUR, 1 full-time CIM)
    - `totalRevenuesAnySource = 125,000 RON` (assuming any gross FX revenues already excluded via `d_h_fxGainRevenues`),
      less `10,000 RON` subsidies (`Art. 53(1)(d)`) and `15,000 RON` Romanian dividends (`Art. 53(1)(n)`),
      plus `4,000 RON` commercial discounts received ct. 609 (`Art. 53(2)(a)`),
      plus `6,000 RON` cumulative YTD Q4 net favorable FX difference (`Art. 53(2)(b)` — added ONLY in Q4!)
    - Q1–Q3 base = `104,000 RON` -> 1% D100 tax = `1,040 RON`
    - Q4 base = `110,000 RON` -> 1% D100 tax = `1,100 RON` (exact `+60 RON` Q4 FX delta!). -/
theorem d100_vector1_micro_1pct_art53_with_q4_fx :
    let g : LinkedGraph :=
      { nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 38000000 }]
        controls := []
        pfaLinks := [] }
    let mf : MicroFacts :=
      { entityId := 1
        isRomanianLegalPerson := true
        optedIn := true
        contracts := [.fullTimeEmploymentContract]
        minimumWageBani := minimumWage4050Bani
        route := .annual 2026 false true true none
        linkedGraph := g
        bnrClosePrevFiscalYear := some bnr50000 }
    let b : Art53Base :=
      { totalRevenuesAnySource := 12500000
        d_d_subsidies := 1000000
        d_n_romanianDividends := 1500000
        a_a_discountsReceived609 := 400000
        a_b_q4OrFinalNetFxFav := 600000
        switchingToProfitTaxFxGain := false }
    evalMicroEligibility mf = .value .eligible ∧
    RoFiscal.Articles.Art46s1_57_Micro.eligible47c 38000000 50000 = true ∧
    b.taxableBaseBani false = 10400000 ∧
    microTaxDue b false = 104000 ∧
    b.taxableBaseBani true = 11000000 ∧
    microTaxDue b true = 110000 ∧
    microTaxDue b true - microTaxDue b false = 6000 ∧
    roundArt66HalfDownRat (microTaxDue b true) = 110000 := by
  decide +kernel

/-- **D100 Reconciliation Vector 2 (FY 2026 16% Dividend Withholding Tax + Art. 170(4)(d) CASS)**:
    Models a single 2026-distributed dividend cohort (`distributedYear := 2026`, governed by 16% under
    `Legea 141/2025 Art. VII(1)(c)`; a qualifying 2025 interim distribution paid in 2026 retains 10%).
    Cross-reconciled between `L2.Dividend` and `AnnualReturn.evalAnnualReturn`:
    - Paid gross dividend `150,000 RON` -> D100 16% withholding = `24,000 RON`, paid net = `126,000 RON`,
      24 MW CASS = `9,720 RON`, shareholder cash kept = `116,280 RON`.
    - Distributed-but-unpaid gross dividend `50,000 RON` -> D100 16% withholding (due Jan 25, 2027)
      = `8,000 RON`, strictly excluded from 2026 Bucket B CASS (`cumul = 0`, `cassBase = 0`). -/
theorem d100_vector2_dividend_16pct_withholding_reconciliation :
    let grossPaid : Nat := 15000000
    let grossUnpaid : Nat := 5000000
    let inpPaid : AnnualReturnFacts :=
      { dividends := [{ grossBani := grossPaid, distributedYear := 2026, paidInIncomeYear := some true }] }
    let inpUnpaid : AnnualReturnFacts :=
      { dividends := [{ grossBani := grossUnpaid, distributedYear := 2026, paidInIncomeYear := some false }] }
    RoFiscal.Articles.Art94_97.taxWithheldBani (grossPaid : Int) = 2400000 ∧
    RoFiscal.Articles.Art94_97.netDividendBani (grossPaid : Int) = 12600000 ∧
    RoFiscal.Articles.Art153_183_Cass.cassOnNetBani (minimumWage4050Bani : Int) (grossPaid : Int) = 972000 ∧
    RoFiscal.Articles.Art153_183_Cass.keptBani (minimumWage4050Bani : Int) (grossPaid : Int) = 11628000 ∧
    (match evalAnnualReturn 2026 d212MinimumWage4050 inpPaid, evalAnnualReturn 2026 d212MinimumWage4050 inpUnpaid with
     | .value rPaid, .value rUnpaid =>
         decide (
           rPaid.dividendWithholdingPaidExactBani = 2400000 ∧
           rPaid.dividendNetPaidForCassExactBani = 12600000 ∧
           rPaid.bucketBCassBaseBani = 9720000 ∧
           rPaid.bucketBCassAnnualExactBani = 972000 ∧
           rUnpaid.dividendWithholdingUnpaidExactBani = 800000 ∧
           rUnpaid.bucketBCumulExactBani = 0 ∧
           rUnpaid.bucketBCassBaseBani = 0 ∧
           rUnpaid.bucketBCassAnnualExactBani = 0
         )
     | _, _ => false) = true := by
  decide +kernel

/-- **D101 Reconciliation Vector 1 (FY 2026 Standard 16% Annual Profit Tax + Art. 31 70% Loss Cap)**:
    Routed through `TitleII_III.profitTaxDueCore` & `consumeLossesFIFO` with unsorted
    input vintages `[2024, 2018, 2023]` to exercise the Gold FIFO sorter:
    - Accounting profit `12,000,000 − 10,800,000 = 1,200,000 RON`, `+ 300,000` non-deductible,
      `− 500,000` non-taxable -> Art. 19 gross fiscal result = `1,000,000 RON`
    - Prior losses: `2018: 200,000` (EXPIRED: 7-yr window ended 2025), `2023: 500,000` (eligible),
      `2024: 400,000` (eligible) -> 70% cap = `700,000` -> FIFO consumes `500,000` from 2023 (`0` left)
      + `200,000` from 2024 (`200,000` carried forward)
    - Net taxable profit = `300,000 RON` -> 16% D101 profit tax = `48,000 RON` (`imcaApplied = false`). -/
theorem d101_vector1_profit_tax_16pct_art31_70pct_loss_cap :
    let unsortedLosses : List LossVintage :=
      [ { originPeriod := 2024, originFiscalYearStartYear := 2024, balanceRat := 40000000 },
        { originPeriod := 2018, originFiscalYearStartYear := 2018, balanceRat := 20000000 },
        { originPeriod := 2023, originFiscalYearStartYear := 2023, balanceRat := 50000000 } ]
    let pf : ProfitFacts :=
      { fiscalYear := mkCalendarFiscalYear 2026
        assessmentDay := ymd 2026 12 31
        currentPeriodOrdinal := 2026
        imcaMembers := [{ prevYearVT := 1000000000, currentIndicators := { vtBani := 1200000000 } }]
        bnrClosePrevFiscalYear := some bnr50000
        resultInputs :=
          { accountingRevenues := 1200000000
            accountingExpenses := 1080000000
            nonDeductibleExpenses := 30000000
            nonTaxableRevenues := 50000000 }
        priorLosses := unsortedLosses }
    let fifo := consumeLossesFIFO 2026 (lossCap70 100000000) unsortedLosses
    fifo.totalRecoveredRat = 70000000 ∧
    fifo.draws = [(2023, 50000000), (2024, 20000000)] ∧
    fifo.closingLedger =
      [ { originPeriod := 2023, originFiscalYearStartYear := 2023, balanceRat := 0 },
        { originPeriod := 2024, originFiscalYearStartYear := 2024, balanceRat := 20000000 } ] ∧
    (match profitTaxDueCore pf with
     | .value out =>
         decide (
           out.grossFiscalResultBani = 100000000 ∧
           out.lossRecoveredRat = 70000000 ∧
           out.netTaxableProfitRat = 30000000 ∧
           out.standardProfitTaxBeforeCreditsRat = 4800000 ∧
           out.comparisonTaxRat = 4800000 ∧
           out.imcaStatus = .exemptOutsideScope ∧
           out.imcaApplied = false ∧
           out.finalTaxDueRat = 4800000
         )
     | _ => false) = true := by
  decide +kernel

/-- **D101 Reconciliation Vector 2 (>50M EUR Company: FY 2025 1% IMCA -> FY 2026 0.5% IMCA -> FY 2027 Ordinary Tax)**:
    Routed through **`TitleII_III.profitTaxDueCore`** (eliminating SpecA's R&D double-deduction
    bug!). All fields use explicit tax/base units:
    - Prior turnover `300,000,000 RON` (`60M EUR > 50M EUR` at 5.0000 RON/EUR) -> IMCA applies in 2025–2026
    - Pre-R&D fiscal result = `7,000,000 RON` (`320M − 315M + 2M`), less `1,000,000 RON` Art. 20
      supplementary 50% R&D base deduction (applied ONCE by `evalFiscalResultWithRd`!)
      -> **taxable profit = `6,000,000 RON`**, 16% profit tax before credits = **`960,000 RON`**
    - Sponsorship `250,000 RON` capped at `min(0.75% × 300M, 20% × 960k) = 192,000 RON`
      -> Art. 18^1(5) comparison profit tax = `960,000 − 192,000 = 768,000 RON`
    - Other ordinary tax credit (`art22ReinvestedExemptionBani`, tax-exemption unit = 16% of `625,000`
      reinvested profit) = `100,000 RON` (ordinary branch only; disallowed under binding IMCA)
    - IMCA base `VT − Vs − I − A = 320M − 10M − 20M − 10M = 280,000,000 RON`
    - **Three-year statutory trajectory on identical facts**:
      1. **FY 2025 (1% IMCA binds)**: `2,800,000 − 192,000 (sponsorship) − 160,000 (Art. 18^1(11^1) R&D)`
         = **`2,448,000 RON`**!
      2. **FY 2026 (0.5% IMCA binds, Art. 18^1(16))**: `1,400,000 − 192,000 − 160,000`
         = **`1,048,000 RON`** (`−1,400,000 RON` vs 2025)!
      3. **FY 2027 (IMCA sunset, Art. 18^1(17))**: ordinary profit tax restores the `100,000` tax credit
         and does NOT subtract the IMCA-only `160,000` R&D credit a second time:
         `960,000 − 192,000 − 100,000` = **`668,000 RON`** (NOT SpecA's buggy `508,000 RON`!) -/
theorem d101_vector2_imca_2026_half_pct_binds_after_credits :
    let mkFacts (y : Nat) : ProfitFacts :=
      { fiscalYear := mkCalendarFiscalYear y
        assessmentDay := ymd y 12 31
        currentPeriodOrdinal := y
        imcaMembers :=
          [{ prevYearVT := 30000000000 -- 300M RON = 60M EUR > 50M EUR
             currentIndicators :=
               { vtBani := 32000000000
                 vsSubsidies := 1000000000
                 iWipAssetsBani := 2000000000
                 aDepreciationBani := 1000000000 } }]
        bnrClosePrevFiscalYear := some bnr50000
        resultInputs :=
          { accountingRevenues := 32000000000
            accountingExpenses := 31500000000
            nonDeductibleExpenses := 200000000 } -- 7M pre-R&D -> 6M taxable after 1M Art. 20 deduction
        rdRelief := .supplementary50Pct 100000000 -- 1M RON Art. 20 extra deduction (deducted ONCE!)
        accountingTurnoverBani := 30000000000
        sponsorshipActualBani := 25000000
        sponsorshipBeneficiaryRegistered := some true
        art22ReinvestedExemptionBani := 10000000 } -- 100k RON tax-exemption amount (= 16% of 625k reinvested profit)
    -- FY 2025: 1% IMCA binds -> 2,448,000 RON
    (match profitTaxDueCore (mkFacts 2025) with
     | .value out =>
         decide (
           out.grossFiscalResultBani = 600000000 ∧
           out.standardProfitTaxBeforeCreditsRat = 96000000 ∧
           out.comparisonTaxRat = 76800000 ∧
           out.imcaStatus = .imcaBinds 280000000 ∧
           out.imcaApplied = true ∧
           out.finalTaxDueRat = 244800000
         )
     | _ => false) = true ∧
    -- FY 2026: 0.5% IMCA binds -> 1,048,000 RON
    (match profitTaxDueCore (mkFacts 2026) with
     | .value out =>
         decide (
           out.grossFiscalResultBani = 600000000 ∧
           out.standardProfitTaxBeforeCreditsRat = 96000000 ∧
           out.comparisonTaxRat = 76800000 ∧
           out.imcaStatus = .imcaBinds 140000000 ∧
           out.imcaApplied = true ∧
           out.finalTaxDueRat = 104800000
         )
     | _ => false) = true ∧
    -- FY 2027: IMCA sunset -> ordinary profit tax = 960k - 192k - 100k = 668,000 RON (NOT 508,000!)
    (match profitTaxDueCore (mkFacts 2027) with
     | .value out =>
         decide (
           out.grossFiscalResultBani = 600000000 ∧
           out.standardProfitTaxBeforeCreditsRat = 96000000 ∧
           out.comparisonTaxRat = 76800000 ∧
           out.imcaStatus = .exemptOutsideScope ∧
           out.imcaApplied = false ∧
           out.finalTaxDueRat = 66800000 ∧
           out.finalTaxDueRat ≠ 50800000
         )
     | _ => false) = true := by
  decide +kernel

/-!
## 4. 2025 vs 2026 Legislative Amendment-Impact Proofs (`historical_2025_regimes.json`)

Transcribed SHA-256 digests from `data/processed/historical_2025_regimes.json` (secondary mirror
archive with distinct legal applicability dates and mirror observation commit dates) and
`data/processed/fiscal_code_official.json` (2026-12-10 official snapshot) for Arts. 47, 51, 97,
170, and 291.
-/

/-- Provenance metadata record comparing a 2025-01-01 statutory digest against its amended 2025/2026
    digest, carrying legal applicability date and mirror observation date as distinct fields. -/
structure HistoricalAmendmentPin where
  art : Desig
  effective2025Day : Day
  sha2025NormalizeV1 : Nat
  legalEffectiveDay : Day
  mirrorObservationDay : Day
  shaAmendedNormalizeV1 : Nat
  shaOfficial2026_12_10 : Nat
deriving DecidableEq, Repr

/-- Transcribed SHA-256 digests from `data/processed/historical_2025_regimes.json` for Arts. 47, 51, 97, 170, 291. -/
def historicalAmendmentPins : List HistoricalAmendmentPin := [
  -- Art. 47: EUR 250k (2025, OUG 156/2024) -> EUR 100k (2026); OUG 8/2026 Art. 6 pct. 15-16 published
  -- 2026-02-25 (applies to FY 2026 framing & Q1 per Art. 10(3),(5)), observed in mirror commit 2026-03-01.
  { art := 4700
    effective2025Day := ymd 2025 1 1
    sha2025NormalizeV1 := 0x874e667ebb030b2bc20b41f3026ff41fe4dfc84eab335d5136c917b3c3896ffb
    legalEffectiveDay := ymd 2026 2 25
    mirrorObservationDay := ymd 2026 3 1
    shaAmendedNormalizeV1 := 0x0df5918df4e8455b3e7985a948bd6135841c61ab7f860947a14f004945376ac7
    shaOfficial2026_12_10 := 0x86675f9550bb93f7b0167b3f427ae72e145530806d2b9e724ac8067d32226f18 },
  -- Art. 51: Microenterprise 1%/3% dual-tier (2025-01-01, OUG 156/2024) -> flat 1% (2026-01-01, OUG 89/2025)
  { art := 5100
    effective2025Day := ymd 2025 1 1
    sha2025NormalizeV1 := 0x27a7598b36119838b25b12c5a25295b8887cbf1256a6b964cdc8b1878288c3f2
    legalEffectiveDay := ymd 2026 1 1
    mirrorObservationDay := ymd 2026 1 1
    shaAmendedNormalizeV1 := 0x0e5bac699337b5574f7398e865e3e3bf5eeab290bff0dd71fa8b2def92d34fdd
    shaOfficial2026_12_10 := 0x2d375585fd69e70681687ecc498e400b3b91c0c6b184b0fc3e2bf1bab4d713c7 },
  -- Art. 97: Dividend tax 10% (2025-01-01, OUG 156/2024) -> 16% (2026-01-01 distributions, Legea 141/2025 & Legea 239/2025)
  { art := 9700
    effective2025Day := ymd 2025 1 1
    sha2025NormalizeV1 := 0xe897c1c01ee7d0be78a38a7b17a9fea2e178013cff0f9d189f51edd9afef13a5
    legalEffectiveDay := ymd 2026 1 1
    mirrorObservationDay := ymd 2026 1 1
    shaAmendedNormalizeV1 := 0x0cd5f4400550cf953e95007226ae769891fcc210d0c00b3a1bd51070f338e47a
    shaOfficial2026_12_10 := 0xf1367e789ae538ab75bf764b4e8dcd206ed6925ceafc872873f63442c3198937 },
  -- Art. 170: PFA CASS cap 60 MW (2025-01-01, OUG 128/2024) -> 72 MW (2026-01-01, Legea 239/2025)
  { art := 17000
    effective2025Day := ymd 2025 1 1
    sha2025NormalizeV1 := 0xafee604e85fcc7d611687f6d5cc283b11e608705d46e6f903f154c23706a30ee
    legalEffectiveDay := ymd 2026 1 1
    mirrorObservationDay := ymd 2026 1 1
    shaAmendedNormalizeV1 := 0x439ca62c460295bbde572b919fb087b2d96036e7a4b684b807b5963df8a1ffd7
    shaOfficial2026_12_10 := 0x165da134548810983f80cf76e67c4cba2fecfbc34f7b55ef8d32fedd868564a1 },
  -- Art. 291: VAT 19%/9%/5% (2025-01-01, Legea 254/2024) -> 21%/11% (2025-08-01, Legea 141/2025)
  { art := 29100
    effective2025Day := ymd 2025 1 1
    sha2025NormalizeV1 := 0x2a7c857eb0e0ca7a6e470c7cbcdf3189656758e0c3c4391c117e9cd5394316cd
    legalEffectiveDay := ymd 2025 8 1
    mirrorObservationDay := ymd 2025 8 1
    shaAmendedNormalizeV1 := 0xd5d2e32aaf4842fe027b784cf690b1f497afeff2f7cfaf9f9fe86013a67a8ba1
    shaOfficial2026_12_10 := 0x8ee990e9c845878a37b55625dc5263dab1c0ac57c6640afad517ff034f21e6bd }
]

/-- Intermediate 2025-08-01 `Art. 97` SHA-256 (`Legea nr. 141/2025`, enacting 16% dividends for 2026). -/
def art97Law141_2025Sha : Nat :=
  0x445359a54f5fb6c004cf169e1b41c01b8bbffa0330267ac4910f98a197a671ea

/-- Consistency check on the transcribed provenance pin constants: all 5 pins are present,
    strictly ordered in valid-time (`effective2025Day < legalEffectiveDay ≤ mirrorObservationDay`),
    and the transcribed 2025 vs amended/official digest constants are distinct.
    (External file-to-digest verification against `historical_2025_regimes.json` and
    `fiscal_code_official.json` occurs outside the Lean kernel.) -/
theorem historical_pins_verified :
    historicalAmendmentPins.length = 5 ∧
    historicalAmendmentPins.all (fun p =>
      decide (p.effective2025Day < p.legalEffectiveDay) &&
      decide (p.legalEffectiveDay ≤ p.mirrorObservationDay) &&
      decide (p.sha2025NormalizeV1 ≠ p.shaAmendedNormalizeV1) &&
      decide (p.sha2025NormalizeV1 ≠ p.shaOfficial2026_12_10)) = true ∧
    art97Law141_2025Sha ≠ 0xe897c1c01ee7d0be78a38a7b17a9fea2e178013cff0f9d189f51edd9afef13a5 := by
  decide +kernel

/-! ### 4.1 Art. 47 & Art. 51 (Microenterprise 2025 vs 2026: EUR 250k & 1%/3% -> EUR 100k & 1% Flat) -/

/-- Exact RON equivalent in bani of EUR 250,000 (2025 Art. 47(1)(c) micro ceiling, OUG 156/2024). -/
def eur250kInBani (rate : BnrRate) : Nat := rate.ron4 * 2500

/-- Exact RON equivalent in bani of EUR 60,000 (2025 Art. 51(1) 1%/3% tier split, OUG 156/2024). -/
def eur60kInBani (rate : BnrRate) : Nat := rate.ron4 * 600

/-- 2025 Art. 47(1)(c) microenterprise ceiling check: `revBani <= EUR 250,000`. -/
def isAnafMicroEligible (revBani : Nat) (rate : BnrRate) : Bool :=
  decide (revBani ≤ eur250kInBani rate)

/-- 2025 Art. 51(1) & (1^1) dual-tier micro rate for a quarter given cumulative YTD revenues:
    3% if listed IT/HoReCa/legal/medical CAEN OR cumulative YTD revenues exceed EUR 60,000, else 1%. -/
def evalAnafMicroRate (ytdRevBani : Nat) (rate : BnrRate) (isListedCaen3Pct : Bool) : Rate :=
  if isListedCaen3Pct || decide (eur60kInBani rate < ytdRevBani) then
    { num := 3, den := 100, den_pos := by omega }
  else
    { num := 1, den := 100, den_pos := by omega }

/-- Exact 2025 single-quarter microenterprise tax in bani as a core `Rat`. -/
def evalAnafMicroTaxRat (ytdRevBani : Nat) (rate : BnrRate) (isListedCaen3Pct : Bool) (baseBani : Bani) : Rat :=
  (evalAnafMicroRate ytdRevBani rate isListedCaen3Pct).exactBani baseBani

/-- 2025 `Art. 51` prospective quarterly annual micro tax evaluator: tracks cumulative YTD revenues
    quarter-by-quarter and applies 3% prospectively starting from the quarter in which cumulative
    YTD revenues exceed EUR 60,000 (NOT retroactively to prior quarters!). -/
def anafMicroTaxQuarterlyScheduleAux (rate : BnrRate) (isListedCaen3Pct : Bool)
    (priorYtd : Nat) : List Nat → Rat
  | [] => 0
  | qBase :: rest =>
      let newYtd := priorYtd + qBase
      evalAnafMicroTaxRat newYtd rate isListedCaen3Pct (qBase : Int) +
        anafMicroTaxQuarterlyScheduleAux rate isListedCaen3Pct newYtd rest

/-- A single activity flag applies to all four quarters. For changes under Art. 51(4^1)-(4^3),
    use `evalAnafMicroTaxRat` with that quarter's status and cumulative revenue. -/
def evalAnafMicroTaxQuarterlyScheduleRat (rate : BnrRate) (isListedCaen3Pct : Bool)
    (quarterlyBasesBani : List Nat) : Rat :=
  anafMicroTaxQuarterlyScheduleAux rate isListedCaen3Pct 0 quarterlyBasesBani

/-- ANAF Brașov, micro_2025.pdf p. 29, example 3. Activity 5630 starts in Q2 and ends in Q4.
    The guide uses an illustrative exchange rate of 5 lei per euro. All figures below are in bani. -/
theorem anaf_micro_changing_activity :
    evalAnafMicroTaxRat 6000000 bnr50000 false 6000000 +
    evalAnafMicroTaxRat 13000000 bnr50000 true 7000000 +
    evalAnafMicroTaxRat 21500000 bnr50000 true 8500000 +
    evalAnafMicroTaxRat 28500000 bnr50000 false 7000000 = 595000 := by
  decide +kernel

/-- **2025 vs 2026 Micro Impact Proof A (EUR 150,000 Revenue Non-Listed Company: Eligible in 2025 ->
    Exits to 16% Profit Tax in 2026)** — proving BOTH 2025 quarterly schedules under prospective `Art. 51`:
    At illustrative BNR `5.0000 RON/EUR`, annual revenue = `750,000 RON` (150k EUR), expenses = `450,000 RON`
    (profit = `300,000 RON` -> 2026 Title II 16% profit tax via `profitTaxDueCore` = **`48,000 RON`**):
    1. **Q1 threshold crossing** (e.g., `[350k, 150k, 150k, 100k]`, Q1 YTD `350k > 300k` = 60k EUR):
       all 4 quarters taxed at 3% -> 2025 micro tax = **`22,500 RON`** -> 2026 delta = **`+25,500 RON`**.
    2. **4 equal quarters** (`[187.5k, 187.5k, 187.5k, 187.5k]`):
       - Q1 YTD `187.5k ≤ 300k` -> 1% (`1,875 RON`);
       - Q2 YTD `375k > 300k` -> prospective 3% for Q2, Q3, Q4 (`3 × 5,625 = 16,875 RON`);
       - 2025 annual micro tax = `1,875 + 16,875` = **`18,750 RON`** -> 2026 delta = **`+29,250 RON`**! -/
theorem impact_2025_vs_2026_micro_eur150k_exits_to_profit :
    let revBani : Nat := 75000000 -- 750,000 RON = 150,000 EUR at 5.0000
    let expBani : Bani := 45000000
    let g : LinkedGraph :=
      { nodes := [{ id := 10, kind := .romanianLegalPerson, turnoverBani := revBani }]
        controls := []
        pfaLinks := [] }
    let mf2026 : MicroFacts :=
      { entityId := 10
        isRomanianLegalPerson := true
        optedIn := true
        contracts := [.fullTimeEmploymentContract]
        minimumWageBani := minimumWage4050Bani
        route := .annual 2026 false true true none
        linkedGraph := g
        bnrClosePrevFiscalYear := some bnr50000 }
    let pf2026 : ProfitFacts :=
      { fiscalYear := mkCalendarFiscalYear 2026
        assessmentDay := ymd 2026 12 31
        currentPeriodOrdinal := 2026
        imcaMembers := [{ prevYearVT := (revBani : Int), currentIndicators := { vtBani := (revBani : Int) } }]
        bnrClosePrevFiscalYear := some bnr50000
        resultInputs := { accountingRevenues := (revBani : Int), accountingExpenses := expBani } }
    -- Schedule 1: Q1 crossing (> 300,000 RON in Q1 -> 3% all year = 22,500 RON)
    let tax2025_q1Cross : Rat :=
      evalAnafMicroTaxQuarterlyScheduleRat bnr50000 false [35000000, 15000000, 15000000, 10000000]
    -- Schedule 2: 4 equal quarters (187.5k x 1% + 3 x 187.5k x 3% = 1,875 + 16,875 = 18,750 RON)
    let tax2025_equalQ : Rat :=
      evalAnafMicroTaxQuarterlyScheduleRat bnr50000 false [18750000, 18750000, 18750000, 18750000]
    isAnafMicroEligible revBani bnr50000 = true ∧
    tax2025_q1Cross = 2250000 ∧
    tax2025_equalQ = 1875000 ∧
    evalMicroEligibility mf2026 = .value (.ineligible [.turnoverOver100kEur]) ∧
    RoFiscal.Articles.Art46s1_57_Micro.eligible47c revBani 50000 = false ∧
    (match profitTaxDueCore pf2026 with
     | .value out =>
         decide (
           out.finalTaxDueRat = 4800000 ∧
           out.finalTaxDueRat - tax2025_q1Cross = 2550000 ∧
           out.finalTaxDueRat - tax2025_equalQ = 2925000
         )
     | _ => false) = true := by
  decide +kernel

/-- **2025 vs 2026 Micro Impact Proof B (EUR 80,000 IT CAEN 6201/6210 Company: 3% in 2025 -> 1% in 2026, Saving 2% of Revenue)**:
    At BNR `5.0000 RON/EUR`, revenue = `400,000 RON` (80k EUR), listed IT CAEN 6201/6210 (`isListedCaen3Pct = true`
    throughout the period):
    - **2025**: eligible (`<= 250k EUR`), 3% rate -> tax = **`12,000 RON`**.
    - **2026**: eligible (`<= 100k EUR`), flat 1% rate (`microTaxDue`) -> tax = **`4,000 RON`**.
    - Exact 2026 vs 2025 corporate tax savings = **`−8,000 RON`** (exact `2%` of revenue)! -/
theorem impact_2025_vs_2026_micro_eur80k_it_saves_2pct :
    let revBani : Nat := 40000000 -- 400,000 RON = 80,000 EUR at 5.0000
    let g : LinkedGraph :=
      { nodes := [{ id := 20, kind := .romanianLegalPerson, turnoverBani := revBani }]
        controls := []
        pfaLinks := [] }
    let mf2026 : MicroFacts :=
      { entityId := 20
        isRomanianLegalPerson := true
        optedIn := true
        contracts := [.fullTimeEmploymentContract]
        minimumWageBani := minimumWage4050Bani
        route := .annual 2026 false true true none
        linkedGraph := g
        bnrClosePrevFiscalYear := some bnr50000 }
    let b2026 : Art53Base := { totalRevenuesAnySource := (revBani : Int), switchingToProfitTaxFxGain := false }
    let tax2025 : Rat := evalAnafMicroTaxRat revBani bnr50000 true (revBani : Int)
    let tax2026 : Rat := microTaxDue b2026 true
    isAnafMicroEligible revBani bnr50000 = true ∧
    evalMicroEligibility mf2026 = .value .eligible ∧
    tax2025 = 1200000 ∧
    tax2026 = 400000 ∧
    tax2025 - tax2026 = 800000 ∧
    tax2025 - tax2026 = ((revBani : Int) : Rat) * ((2 : Rat) / 100) := by
  decide +kernel

/-- Universal Art. 51 repeal theorem: for ANY microenterprise taxable base actually taxed in the 2025
    3% tier throughout the compared interval (listed IT/HoReCa/legal/medical CAEN, or quarter where
    cumulative YTD turnover already exceeds 60k EUR) that remains micro-eligible in 2026, switching
    from 2025 to 2026 reduces microenterprise tax by EXACTLY `2%` of its clamped Art. 53 taxable base! -/
theorem impact_2025_vs_2026_micro_3pct_to_1pct_universal (ytdRevBani : Nat) (rate : BnrRate)
    (isListedCaen3Pct : Bool) (base : Art53Base) (isQ4 : Bool)
    (h3pct : isListedCaen3Pct = true ∨ eur60kInBani rate < ytdRevBani) :
    evalAnafMicroTaxRat ytdRevBani rate isListedCaen3Pct (base.taxableBaseBani isQ4) -
      microTaxDue base isQ4 =
      ((base.taxableBaseBani isQ4 : Int) : Rat) * ((2 : Rat) / 100) := by
  have hcond : (isListedCaen3Pct || decide (eur60kInBani rate < ytdRevBani)) = true := by
    rcases h3pct with hc | hgt
    · simp [hc]
    · simp [decide_eq_true hgt]
  simp only [evalAnafMicroTaxRat, evalAnafMicroRate, hcond, ↓reduceIte, microTaxDue, evalMicroRate,
             Rate.exactBani, Rate.toRat]
  grind

/-! ### 4.2 Art. 97(7) (Dividends 10% -> 16%) + Art. 170(4)(d) CASS Band-Drop Interaction -/

/-- **2025 vs 2026 Dividend Amendment Impact (Art. 97(7) + Legea 141/2025 Art. VII(1)(c) + Art. 170(4)(d))**:
    Routed through `AnnualReturn.evalAnnualReturn` under the explicit assumption that each dividend is
    **distributed in the same year it is paid** (`distributedYear := 2025` for the 2025 cohort vs
    `distributedYear := 2026` for the 2026 cohort, since 16% applies per `Legea 141/2025 Art. VII(1)(c)`
    to dividends distributed starting 2026-01-01) and with no other band-changing Bucket B income:
    1. Same 24 MW band (`200,000 RON` gross): total tax + CASS jumps by exact **`+12,000 RON`** (`+6%`).
    2. **24 MW -> 12 MW Band-Drop Interaction** (`110,000 RON` gross at MW `4,050`):
       withholding `+6,600 RON` offset by CASS `−4,860 RON` -> net burden delta = **`+1,740 RON`**.
    3. **Paradoxical 6 MW -> 0 Band-Drop Savings** (`28,000 RON` gross at MW `4,050`):
       2025: 10% tax `2,800` + 6 MW CASS `2,430` = `5,230 RON`;
       2026: 16% tax `4,480` + CASS `0` = **`4,480 RON`** -> net burden delta = **`−750 RON`**! -/
theorem impact_2025_vs_2026_dividends_and_cass_band_drop :
    let mkDiv (year grossBani : Nat) : AnnualReturnFacts :=
      { dividends := [{ grossBani := grossBani, distributedYear := year, paidInIncomeYear := some true }] }
    (match evalAnnualReturn 2025 d212MinimumWage4050 (mkDiv 2025 20000000),
           evalAnnualReturn 2026 d212MinimumWage4050 (mkDiv 2026 20000000),
           evalAnnualReturn 2025 d212MinimumWage4050 (mkDiv 2025 11000000),
           evalAnnualReturn 2026 d212MinimumWage4050 (mkDiv 2026 11000000),
           evalAnnualReturn 2025 d212MinimumWage4050 (mkDiv 2025 2800000),
           evalAnnualReturn 2026 d212MinimumWage4050 (mkDiv 2026 2800000) with
     | .value r25_200, .value r26_200, .value r25_110, .value r26_110, .value r25_28, .value r26_28 =>
         decide (
           -- Case 1: 200,000 RON gross (24 MW in both years)
           r26_200.dividendWithholdingPaidExactBani - r25_200.dividendWithholdingPaidExactBani = 1200000 ∧
           r25_200.bucketBCassBaseBani = 9720000 ∧ r26_200.bucketBCassBaseBani = 9720000 ∧
           (r26_200.dividendWithholdingPaidExactBani + r26_200.bucketBCassAnnualExactBani) -
             (r25_200.dividendWithholdingPaidExactBani + r25_200.bucketBCassAnnualExactBani) = 1200000 ∧
           -- Case 2: 110,000 RON gross (24 MW -> 12 MW band drop)
           r26_110.dividendWithholdingPaidExactBani - r25_110.dividendWithholdingPaidExactBani = 660000 ∧
           r25_110.bucketBCassBaseBani = 9720000 ∧ r26_110.bucketBCassBaseBani = 4860000 ∧
           (r26_110.dividendWithholdingPaidExactBani + r26_110.bucketBCassAnnualExactBani) -
             (r25_110.dividendWithholdingPaidExactBani + r25_110.bucketBCassAnnualExactBani) = 174000 ∧
           -- Case 3: 28,000 RON gross (6 MW -> 0 band drop: -750 RON savings!)
           r25_28.dividendWithholdingPaidExactBani = 280000 ∧
           r25_28.bucketBCassAnnualExactBani = 243000 ∧
           r26_28.dividendWithholdingPaidExactBani = 448000 ∧
           r26_28.bucketBCassAnnualExactBani = 0 ∧
           (r26_28.dividendWithholdingPaidExactBani + r26_28.bucketBCassAnnualExactBani) -
             (r25_28.dividendWithholdingPaidExactBani + r25_28.bucketBCassAnnualExactBani) = -75000
         )
     | _, _, _, _, _, _ => false) = true := by
  decide +kernel

/-! ### 4.3 Art. 170(1) (PFA CASS Cap: 60 MW in 2025 -> 72 MW in 2026) -/

/-- **Universal 2025 vs 2026 PFA CASS Cap Impact at MW = 4,050 RON (Art. 170(1) + Art. 118(2)(b))**:
    Proved directly over `AnnualReturn.evalD212Core`: for ANY high-earning PFA with
    `effectivePfaNetBani >= 72 × 4,050 = 291,600 RON` (no prior loss, default CAS base, zero IP):
    - Max CASS rises from `24,300 RON` (60 MW) to `29,160 RON` (72 MW) -> **`+4,860 RON`** CASS
    - Because Bucket A CASS is deductible against 10% income tax (`Art. 118(2)(b)`), PFA income tax drops
      by **`−486 RON`**
    - Exact net combined PFA fiscal burden increase = **`+4,374 RON`**! -/
theorem impact_2025_vs_2026_pfa_cass_cap_minimum_wage4050_universal (inp : AnnualReturnFacts)
    (extraDed : Nat) (useArt66 : Bool)
    (hnet : (29160000 : Int) ≤ effectivePfaNetBani inp extraDed)
    (hloss : inp.priorLossCarryforwardBani = 0)
    (hperLoss : inp.independentActivitiesPriorLossBani = [])
    (hchosen : inp.casElectedBani = none)
    (hip : inp.ipNetBani = 0) :
    let r25 := evalD212Core .y2025 minimumWage4050Bani inp extraDed useArt66
    let r26 := evalD212Core .y2026 minimumWage4050Bani inp extraDed useArt66
    r26.cassATotalExactBani - r25.cassATotalExactBani = 486000 ∧
    r26.taxExactBani - r25.taxExactBani = -48600 ∧
    (r26.cassATotalExactBani + r26.taxExactBani) -
      (r25.cassATotalExactBani + r25.taxExactBani) = 437400 := by
  let net : Int := effectivePfaNetBani inp extraDed
  have hnet_ge : (29160000 : Int) ≤ net := hnet
  have hnotle : ¬(net ≤ 0) := by omega
  have htoNat : 29160000 ≤ net.toNat := by omega
  have hcass25_1 : computeCassABaseArt170_1 .y2025 minimumWage4050Bani net = 24300000 := by
    simp only [computeCassABaseArt170_1, hnotle, ↓reduceIte, TaxYear.pfaCassCapMultiplier, minimumWage4050Bani]
    omega
  have hcass26_1 : computeCassABaseArt170_1 .y2026 minimumWage4050Bani net = 29160000 := by
    simp only [computeCassABaseArt170_1, hnotle, ↓reduceIte, TaxYear.pfaCassCapMultiplier, minimumWage4050Bani]
    omega
  have hcass25_eff (fe : Bool) : computeCassABaseEffective .y2025 minimumWage4050Bani net fe = 24300000 := by
    simp only [computeCassABaseEffective, hnotle, ↓reduceIte]
    rw [hcass25_1]
    simp [minimumWage4050Bani]
  have hcass26_eff (fe : Bool) : computeCassABaseEffective .y2026 minimumWage4050Bani net fe = 29160000 := by
    simp only [computeCassABaseEffective, hnotle, ↓reduceIte]
    rw [hcass26_1]
    simp [minimumWage4050Bani]
  have hip0 : ipForCasArt150_2 inp = 0 := by
    simp only [ipForCasArt150_2, hip]
    split <;> rfl
  have hcum : computeCasCumul net (ipForCasArt150_2 inp) = net := by
    simp only [computeCasCumul, hip0]
    omega
  have hnet_ne : (net : Rat) ≠ 0 := by
    intro h0
    have : net = 0 := Rat.intCast_inj.mp (by simpa using h0)
    omega
  have hmonths_le : casApplicableMonthsArt151_3 inp ≤ 12 := by
    unfold casApplicableMonthsArt151_3
    split
    · omega
    · split
      · cases inp.pensionStartMonth with
        | none => simp
        | some m =>
          dsimp only
          by_cases hm : 1 < m ∧ m ≤ 12
          · simp [hm]; omega
          · have hbf : (decide (1 < m) && decide (m ≤ 12)) = false := by
              by_cases h1 : 1 < m
              · have h2 : ¬(m ≤ 12) := fun h => hm ⟨h1, h⟩
                simp [h1, h2]
              · simp [h1]
            simp [hbf]
      · omega
  let casInc : Int :=
    if 0 < casApplicableMonthsArt151_3 inp && casApplicableMonthsArt151_3 inp < 12 then
      (inp.prePensionCasIncomeBani.getD 0 : Int)
    else net
  have hcasBase_le : computeCasBaseProrated minimumWage4050Bani casInc (casApplicableMonthsArt151_3 inp) inp.casElectedBani ≤ 9720000 := by
    rw [hchosen]
    generalize casApplicableMonthsArt151_3 inp = m at hmonths_le ⊢
    unfold computeCasBaseProrated computeD212CasBase minimumWage4050Bani
    by_cases hm0 : m == 0
    · simp [hm0]
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
      by_cases hm12 : m == 12
      · simp only [hm12, ↓reduceIte]
        split
        · omega
        · split <;> omega
      · simp only [hm12, Bool.false_eq_true, ↓reduceIte, Option.getD]
        split <;> omega
  have hnetRat : (29160000 : Rat) ≤ (net : Rat) :=
    Rat.intCast_le_intCast.mpr hnet_ge
  have hloss0 : computeLossUsed net inp.priorLossCarryforwardBani = 0 := by
    simp only [computeLossUsed, hnotle, ↓reduceIte, hloss, RoFiscal.Calculations.AnnualReturn.ratMin, RatUtil.minRat,
               d212LossCapRate, RoFiscal.Articles.PitSscResidual.lossCarryforwardCapRate, Rate.toRat]
    have h0le : ((0 : Nat) : Rat) ≤ (net : Rat) * (((70 : Nat) : Rat) / ((100 : Nat) : Rat)) := by
      grind
    simp only [h0le, ↓reduceIte]
    decide +kernel
  let casDueVal : Rat :=
    d212CasRate.exactBani (computeCasBaseProrated minimumWage4050Bani casInc (casApplicableMonthsArt151_3 inp) inp.casElectedBani : Int)
  have hdedCas_val : casDueVal * (net : Rat) / (net : Rat) = casDueVal := by
    grind
  have hcasDue_bound : casDueVal ≤ 2430000 := by
    have hbRat : ((computeCasBaseProrated minimumWage4050Bani casInc (casApplicableMonthsArt151_3 inp) inp.casElectedBani : Nat) : Rat) ≤ (9720000 : Rat) :=
      Rat.natCast_le_natCast.mpr hcasBase_le
    simp only [casDueVal, d212CasRate, RoFiscal.Parameters.Payroll.casEmployeeRate,
               Rate.exactBani, Rate.toRat, Rat.intCast_natCast]
    grind
  have hcass25_val : d212CassRate.exactBani ((24300000 : Nat) : Int) = 2430000 := by decide +kernel
  have hcass26_val : d212CassRate.exactBani ((29160000 : Nat) : Int) = 2916000 := by decide +kernel
  have hnet_not_le0 : ¬((net : Rat) - 0 ≤ 0) := by grind
  have hcas_le_net : casDueVal ≤ (net : Rat) - 0 := by grind
  have hrem_not_le0 : ¬((net : Rat) - 0 - casDueVal ≤ 0) := by grind
  have hcass25_le_rem : (2430000 : Rat) ≤ (net : Rat) - 0 - casDueVal := by grind
  have hcass26_le_rem : (2916000 : Rat) ≤ (net : Rat) - 0 - casDueVal := by grind
  have hpos25 : ¬((net : Rat) - 0 - casDueVal - 2430000 ≤ 0) := by grind
  have hpos26 : ¬((net : Rat) - 0 - casDueVal - 2916000 ≤ 0) := by grind
  have htax25 : (evalD212Core .y2025 minimumWage4050Bani inp extraDed useArt66).taxExactBani =
      ((net : Rat) - casDueVal - 2430000) / 10 := by
    simp only [evalD212Core, hperLoss, List.isEmpty_nil, Bool.not_true, Bool.and_false,
               Bool.false_eq_true, ↓reduceIte]
    change (ratMaxZero ((if net ≤ 0 then 0 else (net : Rat) - computeLossUsed net inp.priorLossCarryforwardBani) -
      RoFiscal.Calculations.AnnualReturn.ratMin (if net ≤ 0 then 0 else if computeCasCumul net (ipForCasArt150_2 inp) ≤ 0 then 0
              else d212CasRate.exactBani (computeCasBaseProrated minimumWage4050Bani
                (if 0 < casApplicableMonthsArt151_3 inp && casApplicableMonthsArt151_3 inp < 12 then
                  (inp.prePensionCasIncomeBani.getD 0 : Int)
                else computeCasCumul net (ipForCasArt150_2 inp))
                (casApplicableMonthsArt151_3 inp) inp.casElectedBani : Int) * (net : Rat) / (computeCasCumul net (ipForCasArt150_2 inp) : Rat))
             (ratMaxZero (if net ≤ 0 then 0 else (net : Rat) - computeLossUsed net inp.priorLossCarryforwardBani)) -
      RoFiscal.Calculations.AnnualReturn.ratMin (if net ≤ 0 then 0 else d212CassRate.exactBani (computeCassABaseArt170_1 .y2025 minimumWage4050Bani net : Int))
             (ratMaxZero (ratMaxZero (if net ≤ 0 then 0 else (net : Rat) - computeLossUsed net inp.priorLossCarryforwardBani) -
               RoFiscal.Calculations.AnnualReturn.ratMin (if net ≤ 0 then 0 else if computeCasCumul net (ipForCasArt150_2 inp) ≤ 0 then 0
                       else d212CasRate.exactBani (computeCasBaseProrated minimumWage4050Bani
                         (if 0 < casApplicableMonthsArt151_3 inp && casApplicableMonthsArt151_3 inp < 12 then
                           (inp.prePensionCasIncomeBani.getD 0 : Int)
                         else computeCasCumul net (ipForCasArt150_2 inp))
                         (casApplicableMonthsArt151_3 inp) inp.casElectedBani : Int) * (net : Rat) / (computeCasCumul net (ipForCasArt150_2 inp) : Rat))
                      (ratMaxZero (if net ≤ 0 then 0 else (net : Rat) - computeLossUsed net inp.priorLossCarryforwardBani)))))) / 10 =
      ((net : Rat) - casDueVal - 2430000) / 10
    simp only [hcass25_1, hnotle, hcum, hloss0, ↓reduceIte, ratMaxZero, ← RatUtil.clampNonneg_eq_if_le, RoFiscal.Calculations.AnnualReturn.ratMin, RatUtil.minRat]
    rw [hcass25_val]
    change (if (net : Rat) - 0 - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) -
      (if 2430000 ≤ (if (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) ≤ 0 then 0 else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0))) then 2430000 else (if (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) ≤ 0 then 0 else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)))) ≤ 0 then 0 else
      (net : Rat) - 0 - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) -
      (if 2430000 ≤ (if (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) ≤ 0 then 0 else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0))) then 2430000 else (if (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) ≤ 0 then 0 else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0))))) / 10 =
      ((net : Rat) - casDueVal - 2430000) / 10
    simp only [hdedCas_val, hnet_not_le0, hcas_le_net, hrem_not_le0, hcass25_le_rem, hpos25, ↓reduceIte]
    grind
  have htax26 : (evalD212Core .y2026 minimumWage4050Bani inp extraDed useArt66).taxExactBani =
      ((net : Rat) - casDueVal - 2916000) / 10 := by
    simp only [evalD212Core, hperLoss, List.isEmpty_nil, Bool.not_true, Bool.and_false,
               Bool.false_eq_true, ↓reduceIte]
    change (ratMaxZero ((if net ≤ 0 then 0 else (net : Rat) - computeLossUsed net inp.priorLossCarryforwardBani) -
      RoFiscal.Calculations.AnnualReturn.ratMin (if net ≤ 0 then 0 else if computeCasCumul net (ipForCasArt150_2 inp) ≤ 0 then 0
              else d212CasRate.exactBani (computeCasBaseProrated minimumWage4050Bani
                (if 0 < casApplicableMonthsArt151_3 inp && casApplicableMonthsArt151_3 inp < 12 then
                  (inp.prePensionCasIncomeBani.getD 0 : Int)
                else computeCasCumul net (ipForCasArt150_2 inp))
                (casApplicableMonthsArt151_3 inp) inp.casElectedBani : Int) * (net : Rat) / (computeCasCumul net (ipForCasArt150_2 inp) : Rat))
             (ratMaxZero (if net ≤ 0 then 0 else (net : Rat) - computeLossUsed net inp.priorLossCarryforwardBani)) -
      RoFiscal.Calculations.AnnualReturn.ratMin (if net ≤ 0 then 0 else d212CassRate.exactBani (computeCassABaseArt170_1 .y2026 minimumWage4050Bani net : Int))
             (ratMaxZero (ratMaxZero (if net ≤ 0 then 0 else (net : Rat) - computeLossUsed net inp.priorLossCarryforwardBani) -
               RoFiscal.Calculations.AnnualReturn.ratMin (if net ≤ 0 then 0 else if computeCasCumul net (ipForCasArt150_2 inp) ≤ 0 then 0
                       else d212CasRate.exactBani (computeCasBaseProrated minimumWage4050Bani
                         (if 0 < casApplicableMonthsArt151_3 inp && casApplicableMonthsArt151_3 inp < 12 then
                           (inp.prePensionCasIncomeBani.getD 0 : Int)
                         else computeCasCumul net (ipForCasArt150_2 inp))
                         (casApplicableMonthsArt151_3 inp) inp.casElectedBani : Int) * (net : Rat) / (computeCasCumul net (ipForCasArt150_2 inp) : Rat))
                      (ratMaxZero (if net ≤ 0 then 0 else (net : Rat) - computeLossUsed net inp.priorLossCarryforwardBani)))))) / 10 =
      ((net : Rat) - casDueVal - 2916000) / 10
    simp only [hcass26_1, hnotle, hcum, hloss0, ↓reduceIte, ratMaxZero, ← RatUtil.clampNonneg_eq_if_le, RoFiscal.Calculations.AnnualReturn.ratMin, RatUtil.minRat]
    rw [hcass26_val]
    change (if (net : Rat) - 0 - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) -
      (if 2916000 ≤ (if (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) ≤ 0 then 0 else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0))) then 2916000 else (if (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) ≤ 0 then 0 else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)))) ≤ 0 then 0 else
      (net : Rat) - 0 - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) -
      (if 2916000 ≤ (if (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) ≤ 0 then 0 else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0))) then 2916000 else (if (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0)) ≤ 0 then 0 else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) - (if casDueVal * (net : Rat) / (net : Rat) ≤ (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0) then casDueVal * (net : Rat) / (net : Rat) else (if (net : Rat) - 0 ≤ 0 then 0 else (net : Rat) - 0))))) / 10 =
      ((net : Rat) - casDueVal - 2916000) / 10
    simp only [hdedCas_val, hnet_not_le0, hcas_le_net, hrem_not_le0, hcass26_le_rem, hpos26, ↓reduceIte]
    grind
  have hcass25_tot : (evalD212Core .y2025 minimumWage4050Bani inp extraDed useArt66).cassATotalExactBani = 2430000 := by
    simp only [evalD212Core]
    change d212CassRate.exactBani (computeCassABaseEffective .y2025 minimumWage4050Bani net _ : Int) = 2430000
    rw [hcass25_eff]
    exact hcass25_val
  have hcass26_tot : (evalD212Core .y2026 minimumWage4050Bani inp extraDed useArt66).cassATotalExactBani = 2916000 := by
    simp only [evalD212Core]
    change d212CassRate.exactBani (computeCassABaseEffective .y2026 minimumWage4050Bani net _ : Int) = 2916000
    rw [hcass26_eff]
    exact hcass26_val
  dsimp only
  rw [hcass25_tot, hcass26_tot, htax25, htax26]
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> grind

/-- Concrete full-`evalAnnualReturn` witness for the 2025 vs 2026 60 MW -> 72 MW PFA CASS cap hike
    (`net = 350,000 RON`, MW = `4,050 RON`):
    - 2025: CAS `24,300`, CASS `24,300`, taxable `301,400`, tax `30,140`, total `78,740 RON`
    - 2026: CAS `24,300`, CASS `29,160`, taxable `296,540`, tax `29,654`, total `83,114 RON`
    - Exact delta: `+4,860 RON` CASS, `−486 RON` income tax, **`+4,374 RON`** net total! -/
theorem impact_2025_vs_2026_pfa_cass_cap_concrete_witness :
    let inp : AnnualReturnFacts := { pfaGrossBani := 35000000 }
    (match evalAnnualReturn 2025 d212MinimumWage4050 inp, evalAnnualReturn 2026 d212MinimumWage4050 inp with
     | .value r25, .value r26 =>
         decide (
           r25.cassABaseArt170_1Bani = 24300000 ∧
           r25.cassATotalExactBani = 2430000 ∧
           r25.taxExactBani = 3014000 ∧
           r25.totalD212OwedExactBani = 7874000 ∧
           r26.cassABaseArt170_1Bani = 29160000 ∧
           r26.cassATotalExactBani = 2916000 ∧
           r26.taxExactBani = 2965400 ∧
           r26.totalD212OwedExactBani = 8311400 ∧
           r26.cassATotalExactBani - r25.cassATotalExactBani = 486000 ∧
           r26.taxExactBani - r25.taxExactBani = -48600 ∧
           r26.totalD212OwedExactBani - r25.totalD212OwedExactBani = 437400
         )
     | _, _ => false) = true := by
  decide +kernel

/-! ### 4.4 Art. 291 (VAT Rates 2025-01-01 -> 2025-08-01 / 2026 under Legea 141/2025) -/

/-- Exact statutory VAT rate cohort comparison pinned by `historicalAmendmentPins` (`Art. 291`):
    standard `19% -> 21%` (`+2 pp`), reduced food/HoReCa/medicine `9% -> 11%` (`+2 pp`),
    former 5% books/firewood/thermal energy `5% -> 11%` (`+6 pp`, Art. 291(3) repealed 2025-08-01;
    note August–December 2025 already applied the new rates). -/
theorem impact_2025_vs_2026_art291_vat_rates :
    let std25 : Rate := { num := 19, den := 100, den_pos := by omega }
    let std26 : Rate := { num := 21, den := 100, den_pos := by omega }
    let red9_25 : Rate := { num := 9, den := 100, den_pos := by omega }
    let red5_25 : Rate := { num := 5, den := 100, den_pos := by omega }
    let red11_26 : Rate := { num := 11, den := 100, den_pos := by omega }
    let base10k : Bani := 1000000 -- 10,000 RON net invoice
    std26.exactBani base10k - std25.exactBani base10k = 20000 ∧
    red11_26.exactBani base10k - red9_25.exactBani base10k = 20000 ∧
    red11_26.exactBani base10k - red5_25.exactBani base10k = 60000 := by
  decide +kernel

end RoFiscal.Examples.Anaf
