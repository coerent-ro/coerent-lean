-- ABOUTME: Kernel-checked Lean 4 replay of every untrusted Z3 SMT witness from data/processed/z3_witnesses.json.
-- ABOUTME: Proves Art. 47(1^1) linked-enterprise traps (BNR 5.0985), 2026 HG 146/2026 PFA vs Micro-SRL crossovers, and CASS cliffs.

import RoFiscal.BatchA.Provenance
import RoFiscal.Core.Money
import RoFiscal.L2.Art135_150_Cas_Gold
import RoFiscal.L2.Art153_183_Cass_Gold
import RoFiscal.L2.Art46s1_57_Micro_Gold
import RoFiscal.L2.Art94_97_Gold
import RoFiscal.L2.TitleII_III_Gold

namespace RoFiscal.L2.Z3Witnesses

open RoFiscal.BatchA.Provenance
open RoFiscal.Core
open RoFiscal.L2.Art135_150_Cas_Gold (minDueBani)
open RoFiscal.L2.Art153_183_Cass_Gold (pfaBase bandBase keptBani)
open RoFiscal.L2.Art46s1_57_Micro_Gold (eligible47c exits52 cumulatedRevenueBani)
open RoFiscal.L2.Art94_97_Gold (netDividendBani)
open RoFiscal.L2.TitleII_III_Gold

/-!
## Trust Boundary
Z3 (`scripts/z3_witness_search.py`) is an **untrusted oracle** used solely to search for candidate
statutory boundary witnesses. Every theorem below replays and certifies **exact point values** inside
Lean 4's kernel via `decide +kernel`, with zero reliance on Z3. Minimality, uniqueness, and
global-peak claims are untrusted Z3 search results, **not** Lean-proven universal optimality theorems.
-/

/-! ### Query 1 — Art. 47(1^1) Linked-Enterprise Microenterprise Revenue-Cap Test (2025-12-31 BNR 5.0985 RON/EUR) -/

/-- Z3-discovered 1-ban PFA tipping point witness (`bnr2025CloseEurRon4 = 50985` on 2025-12-31,
    SHA-256 pinned in `RoFiscal.BatchA.Provenance` from official `bnr_nbrfxrates2025.xml`;
    EUR 100k `Art. 47(1)(c)` revenue cap = `50,985,000` bani):
    two SRLs at `254,925.00` RON each plus a linked PFA at `0.01` RON (1 ban) satisfy the
    `Art. 47(1)(c)` revenue cap individually and in every pair, yet cumulate to `509,850.01` RON
    (`cap + 1` ban) and breach `Art. 47(1)(c)` / trigger `Art. 52(1)` exit.
    Scope note: Lean certifies this point witness for the `Art. 47(1)(c)` revenue cap specifically
    (prior-year test; `Art. 52(1)` in-year exit). `Art. 47(1)(h)` sole-micro designation separately
    forbids two SRLs controlled `> 25%` by the same shareholder `P1` from both being microenterprises
    regardless of revenue. Minimality is a Z3 search claim, not a Lean theorem. -/
theorem z3_query1_minimal_1ban_pfa_tipping :
    let ron4 : Nat := bnr2025CloseEurRon4
    let srlA : Nat := 25492500
    let srlB : Nat := 25492500
    let pfa  : Nat := 1
    eligible47c srlA ron4 = true ∧
    eligible47c srlB ron4 = true ∧
    eligible47c pfa ron4 = true ∧
    eligible47c (srlA + srlB) ron4 = true ∧
    eligible47c (srlA + pfa) ron4 = true ∧
    eligible47c (srlB + pfa) ron4 = true ∧
    cumulatedRevenueBani srlA [srlB, pfa] = 50985001 ∧
    eligible47c (cumulatedRevenueBani srlA [srlB, pfa]) ron4 = false ∧
    exits52 (cumulatedRevenueBani srlA [srlB, pfa]) ron4 = true := by
  decide +kernel

/-- Z3-discovered balanced triple point witness (`ron4 = 50985`): three linked entities at
    `169,950.01`, `169,950.00`, and `169,950.00` RON each satisfy the `Art. 47(1)(c)` revenue cap
    alone and pairwise, yet cumulate to `509,850.01` RON (`cap + 1` ban).
    Scope note: tests the `Art. 47(1)(c)` revenue cap only (`Art. 47(1)(h)` separately limits a
    `> 25%` shareholder to a single microenterprise); minimax optimality is a Z3 claim, not a Lean theorem. -/
theorem z3_query1_minimax_balanced_triple :
    let ron4 : Nat := 50985
    let revA : Nat := 16995001
    let revB : Nat := 16995000
    let revP : Nat := 16995000
    eligible47c revA ron4 = true ∧
    eligible47c revB ron4 = true ∧
    eligible47c revP ron4 = true ∧
    eligible47c (revA + revB) ron4 = true ∧
    eligible47c (revA + revP) ron4 = true ∧
    eligible47c (revB + revP) ron4 = true ∧
    cumulatedRevenueBani revA [revB, revP] = 50985001 ∧
    eligible47c (cumulatedRevenueBani revA [revB, revP]) ron4 = false ∧
    exits52 (cumulatedRevenueBani revA [revB, revP]) ron4 = true := by
  decide +kernel

/-- Real graph-holding control point witness (exercising `LinkedGraphGold` / `EntityControlEdge` / `Art. 47(1^1)`):
    Keeping the SAME 3-entity graph (`SRL_A = 254,925.00`, `SRL_B = 254,925.00`, `PFA = 0.01` RON;
    shareholder `P1` holds `26%` of `SRL_A` and operates `PFA`), varying ONLY `P1`'s holding in `SRL_B`
    against the `Art. 47(1)(c)` revenue cap (note: `Art. 47(1)(h)` sole-micro designation separately
    prevents `SRL_A` and `SRL_B` from both applying Title III whenever `P1` holds `> 25%` in both):
    1. `26%` (`26/100`): linked -> `50,985,001` bani -> breaches `eligible47c` (`false`), `exits52 = true`.
    2. `25%` (`25/100`, no board right): unlinked -> `25,492,501` bani -> passes `eligible47c` (`true`), `exits52 = false`.
    3. `25.0001%` (`250001/1000000`): strictly `> 25%` -> linked -> `50,985,001` bani -> breaches `eligible47c`.
    4. `25%` + `canAppointOrRevokeBoard := true`: linked via lit. c) board right -> `50,985,001` bani -> breaches `eligible47c`. -/
theorem z3_query1_control_graph_holding_flip :
    let ron4 : Nat := 50985
    let mkGraph (shareBNum shareBDen : Nat) (hPos : 0 < shareBDen) (appointB : Bool) : LinkedGraphGold := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 25492500 }, -- SRL_A
        { id := 2, kind := .romanianLegalPerson, turnoverBani := 25492500 }, -- SRL_B
        { id := 3, kind := .pfaActualReceipts,   turnoverBani := 1 },        -- PFA_1
        { id := 9, kind := .naturalOrForeignPerson, turnoverBani := 0 }      -- Shareholder P1
      ]
      controls := [
        { holder := 9, target := 1, shareNum := 26, shareDen := 100, shareDen_pos := by omega },
        { holder := 9, target := 2, shareNum := shareBNum, shareDen := shareBDen,
          shareDen_pos := hPos, canAppointOrRevokeBoard := appointB }
      ]
      pfaLinks := [(9, 3)]
    }
    let tot26     := (mkGraph 26 100 (by omega) false).cumulatedTurnoverOneHop 1
    let tot25     := (mkGraph 25 100 (by omega) false).cumulatedTurnoverOneHop 1
    let tot250001 := (mkGraph 250001 1000000 (by omega) false).cumulatedTurnoverOneHop 1
    let tot25Brd  := (mkGraph 25 100 (by omega) true).cumulatedTurnoverOneHop 1
    (tot26 = 50985001 ∧ eligible47c tot26 ron4 = false ∧ exits52 tot26 ron4 = true) ∧
    (tot25 = 25492501 ∧ eligible47c tot25 ron4 = true  ∧ exits52 tot25 ron4 = false) ∧
    (tot250001 = 50985001 ∧ eligible47c tot250001 ron4 = false) ∧
    (tot25Brd  = 50985001 ∧ eligible47c tot25Brd  ron4 = false) := by
  decide +kernel

/-! ### Query 2 — 2026 Multi-Regime Extraction Discontinuities (PFA vs Micro-SRL + HG 146/2026) -/

/-- Exact rational 2026 PFA net cash kept (in bani) under Arts. 64(1), 68, 118(2)(b), 138(a), 148(2),
    156, 170(1), 174(6) (`mw = 405,000` bani, 6..72 MW CASS cap, 12/24 MW CAS cliffs).
    Per Art. 118(2)(b), deductible CASS is `min(profit, 72*MW) / 10` for `profit > 0` (`pfaBase mw profit true`),
    excluding the Art. 174(6) floor supplement. Payment includes it only without a (7)-(8) exception.
    Profit remains signed. A loss reduces cash even when no compulsory contribution is due. -/
def pfaNetKeptExact2026 (mw : Bani) (profit : Bani) (floorExempt : Bool := false) : Rat :=
  let casB : Rat := ((minDueBani mw profit : Int) : Rat)
  let cassPaid : Rat := (((pfaBase mw profit floorExempt : Int) : Rat)) / 10
  let deductibleCass : Rat := (((pfaBase mw profit true : Int) : Rat)) / 10
  let taxable : Rat := max 0 (((profit : Int) : Rat) - casB - deductibleCass)
  let iv : Rat := taxable / 10
  ((profit : Int) : Rat) - (casB + cassPaid + iv)

/-- Exact-Rat intermediate deductions with Art. 66 whole-leu rounding on CASS and income tax
    for 2026 PFA net cash kept (in bani), preserving the exact `Art. 118(2)(b)` non-deductible
    `Art. 174(6)` 6-MW floor top-up rule.
    Rounding-boundary note: profit and taxable income are kept exact to the ban here, whereas under
    row-by-row whole-leu D212 form rounding `48,599.99` lei rounds to `48,600` lei on the return
    (so the 1-ban `48,599.99 -> 48,600.00` cliff is an exact-arithmetic / mixed-rounding property,
    not a row-by-row D212 form discontinuity). -/
def pfaNetKeptArt66_2026 (mw : Bani) (profit : Bani) (floorExempt : Bool := false) : Int :=
  let casB : Int := minDueBani mw profit
  let cassPaidExact : Rat := (((pfaBase mw profit floorExempt : Int) : Rat)) / 10
  let deductibleCassExact : Rat := (((pfaBase mw profit true : Int) : Rat)) / 10
  let cassRounded : Int := roundArt66HalfDownRat cassPaidExact
  let taxable : Rat := max 0 (((profit : Int) : Rat) - (casB : Rat) - deductibleCassExact)
  let ivRounded : Int := roundArt66HalfDownRat (taxable / 10)
  (profit : Int) - (casB + cassRounded + ivRounded)

/-- Exact rational 2026 Micro-SRL + 16% Dividend extraction net cash kept (in bani) with an assumed
    owner-administrator mandate under `Art. 51(4)(b)` + `HG 146/2026`:
    - Jan 1 `MW = 4,050 lei` (`405,000` bani) governs Art. 135^1(3) annual CAS/CASS thresholds.
    - Mandate gross remuneration = `6 × 4,050 + 6 × 4,325 = 50,250.00 lei` (`5,025,000` bani):
      - Employee CAS 25% = `1,256,250`, CASS 10% = `502,500`, IV 10% = `326,625`,
        Owner Net Salary = `2,939,625` bani (`29,396.25` lei).
      - Exact employer CAM 2.25% = `5,025,000 * 225 / 10,000 = 226,125 / 2` bani (`1,130.625` lei;
        note monthly whole-leu rounded CAM would be `6×91 + 6×97 = 1,128` lei).
      - Exact employer total payroll cost = `5,025,000 + 226,125 / 2 = 10,276,125 / 2` bani (`51,380.625` lei).
    - 1% micro tax (`Art. 51(1)`), 16% dividend tax (`Art. 97(7)`), and 6/12/24 MW dividend CASS (`Art. 170(2)-(4)`). -/
def microSrlNetKeptExact2026 (mw : Bani) (rev exp : Bani) : Rat :=
  let employerPayroll : Rat := (10276125 : Rat) / 2  -- 5,138,062.5 bani = 50,250 * 1.0225 lei (HG 146/2026)
  let ownerNetSalary  : Rat := 2939625               -- 2,939,625 bani = 29,396.25 lei
  let microTax : Rat := ((rev : Int) : Rat) / 100
  let grossDiv : Rat := ((rev : Int) : Rat) - ((exp : Int) : Rat) - employerPayroll - microTax
  -- Never credit a 16% dividend-tax refund on corporate losses (`grossDiv ≤ 0`)!
  let netDiv   : Rat := if grossDiv ≤ 0 then grossDiv else grossDiv * (84 : Rat) / (100 : Rat)
  let mwRat    : Rat := ((mw : Int) : Rat)
  let divCassBase : Rat :=
    if netDiv < 6 * mwRat then 0
    else if netDiv < 12 * mwRat then 6 * mwRat
    else if netDiv < 24 * mwRat then 12 * mwRat
    else 24 * mwRat
  let divCass : Rat := divCassBase / 10
  ownerNetSalary + netDiv - divCass

/-- Regression: on a corporate loss (`rev = 10,000` lei, `exp = 0`), `microSrlNetKeptExact2026` must NEVER
    credit a 16% dividend-tax refund (`2,939,625 + (1,000,000 - 5,138,062.5 - 10,000) = -1,208,437.5` bani). -/
theorem microSrl_loss_no_dividend_tax_refund :
    microSrlNetKeptExact2026 405000 1000000 0 = (-2416875 : Rat) / 2 := by
  decide +kernel

/-- **Astra Regression Theorem (Art. 118(2)(b) Sub-6-MW Non-Deductible CASS Floor Top-Up):**
    At `profit = 20,000 lei` (`2,000,000` bani, `mw = 405,000` bani):
    - `CAS = 0`
    - `CASS paid = 2,430 lei` (`243,000` bani, 6-MW floor)
    - `deductible CASS = 2,000 lei` (`200,000` bani, excluding the `430 lei` Art. 174(6) floor top-up!)
    - `IV = 1,800 lei` (`180,000` bani = 10% of `18,000 lei`)
    - **`net kept = 15,770 lei` (`1,577,000` bani)** under BOTH exact rational and Art. 66 whole-leu rounding! -/
theorem z3_query2a_art118_2_b_sub6mw_regression :
    let mw : Bani := 405000
    let profit : Bani := 2000000
    (((pfaBase mw profit false : Int) : Rat) / 10 = 243000) ∧
    (((pfaBase mw profit true : Int) : Rat) / 10 = 200000) ∧
    pfaNetKeptExact2026 mw profit = 1577000 ∧
    pfaNetKeptArt66_2026 mw profit = 1577000 := by
  decide +kernel

/-- Query 2(a) point witness: At both 12 MW (`48,600.00` lei) and 24 MW (`97,200.00` lei), earning +1 ban
    under exact-ban profit accounting triggers a `+12,150.00` lei CAS jump partially offset by
    `-1,215.00` lei deductible income tax, causing an exact `-10,934.9919` lei (`-10,934.99` lei
    under `pfaNetKeptArt66_2026` exact-Rat intermediates + whole-leu tax/CASS) drop in net cash kept.
    Note: under row-by-row whole-leu D212 form rounding, `48,599.99` rounds to `48,600` lei. -/
theorem z3_query2a_pfa_12mw_and_24mw_cliffs :
    let mw : Bani := 405000
    -- 12 MW cliff: 48,599.99 -> 48,600.00 lei
    pfaNetKeptExact2026 mw 4860000 - pfaNetKeptExact2026 mw 4859999 = (-109349919 : Rat) / 100 ∧
    pfaNetKeptArt66_2026 mw 4860000 - pfaNetKeptArt66_2026 mw 4859999 = -1093499 ∧
    -- 24 MW cliff: 97,199.99 -> 97,200.00 lei
    pfaNetKeptExact2026 mw 9720000 - pfaNetKeptExact2026 mw 9719999 = (-109349919 : Rat) / 100 ∧
    pfaNetKeptArt66_2026 mw 9720000 - pfaNetKeptArt66_2026 mw 9719999 = -1093499 := by
  decide +kernel

/-- Query 2(b) point-witness replay for 2026 HG 146/2026 PFA vs Micro-SRL regime comparisons (`E = 0`,
    `mw = 405,000` bani from `HG nr. 1506/2024` `mw2025GrossLei = 4050`, July 1 hike `mw2026Jul1GrossLei = 4325`
    from `HG nr. 146/2026`, both SHA-256 pinned in `RoFiscal.BatchA.Provenance`; mandate gross `50,250.00` lei,
    employer payroll cost `51,380.625` lei exact; assumes 2026 dividend distribution at 16%):
    Lean certifies the exact signed differences at each of the 5 Z3-discovered points below;
    minimality ("minimal solvent") and global-peak optimality are untrusted Z3 search claims, not Lean theorems:
    1. Z3-discovered low-income solvent point (`51,899.63` lei): PFA beats Micro-SRL by `+1,707.442992` lei.
    2. Lower 1-ban sign flip at 24 MW (`97,199.99 -> 97,200.00` lei): PFA leads by `+3,158.955216` lei,
       then +1 ban flips to Micro-SRL leading by `+7,776.045` lei.
    3. Z3-discovered peak Micro-SRL advantage point (`110,341.17` lei, just under 12 MW dividend CASS cliff):
       Micro-SRL leads by `+8,059.894272` lei.
    4. Upper 1-ban sign flip ABOVE 72 MW CASS cap (`360,095.39 -> 360,095.40` lei):
       in the **exact unrounded rational model**, Micro-SRL leads by `0.000324` lei, then +1 ban flips BACK
       to PFA leading by `+0.000360` lei (note: whole-leu `D212_Gold` PIT rounding shifts this upper
       crossover by ~3 lei because the slope difference is only `0.0684` lei per leu of revenue).
    5. Expense-ratio sign flip at `110,341.17` lei rev, `13,141.18` lei expenses:
       PFA overtakes Micro-SRL by `+3,269.341128` lei. -/
theorem z3_query2b_pfa_vs_micro_crossovers_2026 :
    let mw : Bani := 405000
    -- 1. Minimal solvent low-income PFA > Micro-SRL (R = 51,899.63 lei)
    pfaNetKeptExact2026 mw 5189963 - microSrlNetKeptExact2026 mw 5189963 0 = (106715187 : Rat) / 625 ∧
    -- 2. Lower 1-ban crossover at 24 MW (97,199.99 -> 97,200.00 lei)
    pfaNetKeptExact2026 mw 9719999 - microSrlNetKeptExact2026 mw 9719999 0 = (197434701 : Rat) / 625 ∧
    pfaNetKeptExact2026 mw 9720000 - microSrlNetKeptExact2026 mw 9720000 0 = (-1555209 : Rat) / 2 ∧
    -- 3. Global peak Micro-SRL advantage (R = 110,341.17 lei)
    pfaNetKeptExact2026 mw 11034117 - microSrlNetKeptExact2026 mw 11034117 0 = (-503743392 : Rat) / 625 ∧
    -- 4. Upper 1-ban crossover above 72 MW CASS cap (360,095.39 -> 360,095.40 lei)
    pfaNetKeptExact2026 mw 36009539 - microSrlNetKeptExact2026 mw 36009539 0 = (-81 : Rat) / 2500 ∧
    pfaNetKeptExact2026 mw 36009540 - microSrlNetKeptExact2026 mw 36009540 0 = (9 : Rat) / 250 ∧
    -- 5. Expense-ratio flip back to PFA at Micro-SRL peak (R = 110,341.17 lei, E = 13,141.18 lei)
    pfaNetKeptExact2026 mw (11034117 - 1314118) - microSrlNetKeptExact2026 mw 11034117 1314118 =
      (408667641 : Rat) / 1250 := by
  decide +kernel

/-! ### Query 3 — Dividend 16% Withholding & CASS Multi-Bucket Isolation Witnesses -/

/-- Query 3(a) point-witness replay: 1-ban dividend cliff crossings for 6 MW, 12 MW, and 24 MW under
    `RoFiscal.L2.Dividend`'s integer-floor withholding model (`taxWithheldBani = gross * 16 / 100`,
    `mw = 405,000` bani):
    - 6 MW:  `28,928.55 -> 28,928.56` lei causes `-2,429.99` lei cash-kept drop
    - 12 MW: `57,857.13 -> 57,857.14` lei causes `-2,429.99` lei cash-kept drop
    - 24 MW: `115,714.27 -> 115,714.28` lei causes `-4,859.99` lei cash-kept drop
    Model caveat: integer-floor withholding (`gross * 16 / 100`) is a `RoFiscal.L2.Dividend` model choice
    without an explicit statutory rounding clause; contrast exact-rational withholding in Query 3(b)
    (which crosses 6 MW at `28,928.57 -> 28,928.58` lei) and whole-leu tax withholding (which hits
    6 MW at `28,928.00` lei where rounded 16% tax is `4,628` lei -> net `24,300.00` lei, dips back below
    6 MW at `28,928.13` lei where 16% = `4,628.5008` rounds up to `4,629` lei -> net `24,299.13` lei, and
    re-crosses 6 MW permanently at `28,929.00` lei where net returns to `24,300.00` lei).
    Uniqueness of the crossing points is a Z3 claim under the floor model, not a Lean theorem. -/
theorem z3_query3a_dividend_floor_cliffs :
    let mw : Bani := 405000
    -- 6 MW cliff
    netDividendBani 2892855 = 2429999 ∧ netDividendBani 2892856 = 2430000 ∧
    keptBani mw 2892855 = 2429999 ∧ keptBani mw 2892856 = 2187000 ∧
    -- 12 MW cliff
    netDividendBani 5785713 = 4859999 ∧ netDividendBani 5785714 = 4860000 ∧
    keptBani mw 5785713 = 4616999 ∧ keptBani mw 5785714 = 4374000 ∧
    -- 24 MW cliff
    netDividendBani 11571427 = 9719999 ∧ netDividendBani 11571428 = 9720000 ∧
    keptBani mw 11571427 = 9233999 ∧ keptBani mw 11571428 = 8748000 := by
  decide +kernel

/-- Query 3(b): Exact-rational 16% withholding crosses the 6 MW threshold 2 bani higher than
    integer-floor withholding (`28,928.57 -> 28,928.58` lei vs `28,928.55 -> 28,928.56` lei)
    because floor withholding truncates `0.96` bani at `2,892,856` bani! -/
theorem z3_query3b_dividend_exact_rat_vs_floor_divergence :
    let mw : Rat := 405000
    let netExact (g : Nat) : Rat := ((g : Int) : Rat) * 84 / 100
    netExact 2892857 < 6 * mw ∧
    6 * mw ≤ netExact 2892858 ∧
    (netExact 2892858 - 6 * mw / 10) - netExact 2892857 = (-6074979 : Rat) / 25 := by
  decide +kernel

/-- Query 3(c) point-witness arithmetic check: Multi-bucket isolation + gross-vs-net double trap (`mw = 405,000` bani):
    gross dividend `24,300.00` lei -> net paid `20,412.00` lei (< 6 MW -> `0` lei c-h CASS),
    while PFA net `76,788.00` lei stays in its separate Art. 155(1)(b) bucket.
    - Evaluating `bandBase` on gross dividend (`24,300.00` lei) yields `2,430.00` lei c-h CASS.
    - Evaluating `bandBase` on a cross-bucket sum (`76,788 + 20,412 = 97,200 = 24 MW`) yields `9,720.00` lei c-h CASS.
    Note: this replays the arithmetic on `bandBase` directly (illustrating Art. 170(1) vs Art. 170(2)-(4));
    full two-bucket engine isolation is modeled in `D212_Gold`. -/
theorem z3_query3c_multibucket_isolation_double_trap :
    let mw : Bani := 405000
    let divGross : Bani := 2430000
    let pfaNet   : Bani := 7678800
    let divNet   : Bani := netDividendBani divGross
    divNet = 2041200 ∧
    bandBase mw divNet = 0 ∧
    bandBase mw divGross = 2430000 ∧
    bandBase mw (pfaNet + divNet) = 9720000 := by
  decide +kernel

/-- Provenance grounding check: Z3 witness parameters match SHA-256 pinned constants in
    `RoFiscal.BatchA.Provenance` (`bnr_nbrfxrates2025.xml`, `HG nr. 1506/2024`, `HG nr. 146/2026`). -/
theorem z3_provenance_constants_grounded :
    bnr2025CloseEurRon4 = 50985 ∧
    mw2025GrossLei = 4050 ∧
    mw2026Jul1GrossLei = 4325 ∧
    6 * mw2025GrossLei + 6 * mw2026Jul1GrossLei = 50250 := by
  decide +kernel

end RoFiscal.L2.Z3Witnesses
