-- ABOUTME: Level 2 composition of 2026 dividend tax (Art. 97(7), 16%) with CASS (Art. 170(4)(d)).
-- ABOUTME: Proves net-not-gross dividend inclusion and universal cash-kept drop at the 6 MW threshold.

import RoFiscal.Core.Dated
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.L2.CASS
import RoFiscal.Parameters.Income

namespace RoFiscal.L2.Dividend

open RoFiscal.Core
open RoFiscal.L2.CASS

/-- Dividend tax withheld in bani (integer quotient for clean `omega` proofs; exact when gross is whole lei). -/
def taxWithheldBani (grossBani : Bani) : Bani :=
  grossBani * 16 / 100

/-- Paid net dividend entering the Art. 170 alin. (4) lit. d) CASS threshold calculation. -/
def netDividendBani (grossBani : Bani) : Bani :=
  grossBani - taxWithheldBani grossBani

/-- Mandatory 10% CASS band charge on net dividend (in bani, floor-model helper; exact when `mw % 10 = 0`). -/
def cassOnNetBani (mw grossBani : Bani) : Bani :=
  bandBase mw (netDividendBani grossBani) * 10 / 100

/-- Cash kept after both 16% dividend withholding AND mandatory CASS band charge (in bani, floor-model helper). -/
def keptBani (mw grossBani : Bani) : Bani :=
  netDividendBani grossBani - cassOnNetBani mw grossBani

/-- Exact-`Rat` net paid dividend in bani (`Art. 97(7)`, `Art. 170(4)(d)`), reconciling with `D212_Gold`.
    The rate is the one in force on 1 January of the distribution year, read from its dated schedule: 10% for
    2025 (`OUG 156/2024 Art. LXIV pct. 9`, `Art. LXV(4)`) and 16% from 2026 (`Legea 141/2025 Art. II pct. 5`,
    `Art. VII(1)(c)`). A distribution year before the first stored rate is blocked with `beforeCoverage`, so a
    2024 distribution never takes the 2025 rate. The result is `0` if `grossBani ≤ 0`. -/
def dividendNetExactRat (distYear : Nat) (grossBani : Bani) : Verdict Rat :=
  Core.Verdict.bind (RoFiscal.Parameters.Income.dividendTaxRate.eval (ymd distYear 1 1)) fun rate =>
    if grossBani ≤ 0 then .value 0
    else .value ((grossBani : Rat) - rate.exactBani grossBani)

/-- Exact-`Rat` annual CASS due in bani (`Art. 170(2)-(4)` & `Art. 156`, `mw` in bani) on a paid dividend,
    reconciling with `D212_Gold` exact-rational band thresholds (`6 / 12 / 24 * mw`).
    Blocked as `dividendNetExactRat` is for a distribution year before the first stored dividend rate. -/
def cassInvestmentDueExactRat (mw : Nat) (distYear : Nat) (grossBani : Bani) : Verdict Rat :=
  Core.Verdict.bind (dividendNetExactRat distYear grossBani) fun net =>
    let baseBani : Bani :=
      if net < ((6 * mw : Nat) : Rat) then 0
      else if net < ((12 * mw : Nat) : Rat) then ((6 * mw : Nat) : Int)
      else if net < ((24 * mw : Nat) : Rat) then ((12 * mw : Nat) : Int)
      else ((24 * mw : Nat) : Int)
    .value (cassRate.exactBani baseBani)

/-- Plumbing evaluator checking payment-status evidence (missing payment status returns `.blocked (.missing ...)`!). -/
def evalDividendCassBase (mw : Bani) (grossBani : Bani) (withheldBani : Option Bani) (isPaid : Option Bool) :
    Verdict Bani :=
  match isPaid with
  | none => .blocked (.missing [.dividendPaidStatus])
  | some false => .value 0
  | some true =>
      match withheldBani with
      | none => .blocked (.missing [.dividendWithholdingEvidence])
      | some w => .value (bandBase mw (grossBani - w))

/-- Gross-vs-Net Witness (Astra Round 1/2):
    Gross 25,000 lei, 16% withheld = 4,000 lei, paid net = 21,000 lei (< 24,300 = 6 * 4,050 lei):
    - Correct statutory Art. 170(4)(d) net base = 0 lei!
    - Buggy gross-based calculation would falsely trigger 24,300 lei base (2,430 lei CASS)!
    - Removing payment-status evidence returns `.blocked (.missing [.dividendPaidStatus])`. -/
theorem dividend_net_not_gross :
    let mw : Bani := 405000
    let gross : Bani := 2500000
    let withheld : Bani := 400000
    taxWithheldBani gross = withheld ∧
    evalDividendCassBase mw gross (some withheld) (some true) = .value 0 ∧
    bandBase mw gross = 2430000 ∧
    evalDividendCassBase mw gross (some withheld) none = .blocked (.missing [.dividendPaidStatus]) := by
  decide +kernel

/-- Universal non-monotonicity theorem (for ALL `mw ≥ 100` bani and ANY gross dividend `g` crossing the 6 MW net cliff):
    distributing +1 ban more gross dividend STRICTLY LOWERS the cash kept by the shareholder! -/
theorem kept_drops_at_threshold (mw g : Bani) (hmw : 100 ≤ mw)
    (hbelow : netDividendBani g < 6 * mw)
    (hat : 6 * mw ≤ netDividendBani (g + 1)) :
    keptBani mw (g + 1) < keptBani mw g := by
  unfold keptBani cassOnNetBani bandBase netDividendBani taxWithheldBani at *
  grind

/-- Exact-`Rat` reconciliation with `D212_Gold` on the 6 / 12 / 24 MW 16%-dividend boundary points
    (`mw = 405,000` bani = 4,050 lei, `distYear = 2026`), plus Opus `R4` pre-2025 rejection (`OUG 156/2024 Art. LXV(4)-(5)`):
    - At `28,928.56` and `28,928.57` lei, exact net (`24,299.9904` / `24,299.9988`) stays `< 6 MW` -> `0` CASS
      (whereas integer-floor withholding prematurely triggers `2,430` lei at `28,928.56`!).
    - At `57,857.14` lei, exact net (`48,599.9976`) stays `< 12 MW` -> `2,430` lei (6 MW band, not 12 MW).
    - At `115,714.28` lei, exact net (`97,199.9952`) stays `< 24 MW` -> `4,860` lei (12 MW band, not 24 MW).
    - At +1 ban above each exact threshold (`28,928.58`, `57,857.15`, `115,714.29`), the next band triggers.
    - For a distribution year before the first stored rate (`2024`, `2017`), returns `beforeCoverage`
      instead of applying the 2025 `10%` rate. -/
theorem dividend_exact_rat_reconciles_with_d212_gold :
    let mw : Nat := 405000
    dividendNetExactRat 2026 2892856 = .value ((60749976 : Rat) / 25) ∧
    cassInvestmentDueExactRat mw 2026 2892856 = .value 0 ∧
    dividendNetExactRat 2026 2892857 = .value ((60749997 : Rat) / 25) ∧
    cassInvestmentDueExactRat mw 2026 2892857 = .value 0 ∧
    cassInvestmentDueExactRat mw 2026 2892858 = .value 243000 ∧
    dividendNetExactRat 2026 5785714 = .value ((121499994 : Rat) / 25) ∧
    cassInvestmentDueExactRat mw 2026 5785714 = .value 243000 ∧
    cassInvestmentDueExactRat mw 2026 5785715 = .value 486000 ∧
    dividendNetExactRat 2026 11571428 = .value ((242999988 : Rat) / 25) ∧
    cassInvestmentDueExactRat mw 2026 11571428 = .value 486000 ∧
    cassInvestmentDueExactRat mw 2026 11571429 = .value 972000 ∧
    -- 2025 distribution-year rate (10%): 28,000 lei gross -> 25,200 lei net >= 6 MW -> 2,430 lei CASS
    dividendNetExactRat 2025 2800000 = .value 2520000 ∧
    cassInvestmentDueExactRat mw 2025 2800000 = .value 243000 ∧
    -- OUG 156/2024 Art. LXV(4)-(5): a distribution before the first stored rate (2024, 2017) is before coverage
    dividendNetExactRat 2024 2650000 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    cassInvestmentDueExactRat mw 2024 2650000 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    dividendNetExactRat 2017 2650000 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    cassInvestmentDueExactRat mw 2017 2650000 = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

end RoFiscal.L2.Dividend
