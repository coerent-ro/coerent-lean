# ABOUTME: Untrusted Z3 SMT witness discovery engine for Romanian Fiscal Code Phase 2 queries.
# ABOUTME: Emits minimal integer witnesses (bani, rates, ownership graphs) for Lean 4 decide +kernel replay.

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

import z3

ROOT = Path(__file__).resolve().parent.parent
OUT_PATH = ROOT / "data/processed/z3_witnesses.json"

# 2026 statutory constants (Legea 227/2015, in exact integer minor units / bani)
MW_LEI = 4050
MW_BANI = MW_LEI * 100  # 405,000 bani (Art. 135^1(3), 1 Jan 2026 — governs annual CAS/CASS thresholds)
MW_JUL1_LEI = 4325
MW_JUL1_BANI = MW_JUL1_LEI * 100  # 432,500 bani (HG 146/2026 Art. 1, effective 1 Jul 2026)
BNR_FIXING_DATE = "2025-12-31"
BNR_RON4 = 50985  # 5.0985 RON/EUR (verified BNR closing fixing on 2025-12-31)
EUR100K_BANI = BNR_RON4 * 1000  # 50,985,000 bani = 509,850.00 RON (exact)

# Mandatory full-time minimum-wage owner-mandate under Art. 47(1)(g) + Art. 51(4)(b) + HG 146/2026
# (6 months @ 4,050 lei Jan-Jun + 6 months @ 4,325 lei Jul-Dec = 50,250.00 lei gross; no Art. 77 CIM personal deduction).
# Exact rational CAM = 50,250 * 2.25% = 1,130.625 lei (226,125/2 bani = 113,062.5 bani).
# Note: monthly whole-leu rounded CAM would be 6*floor(91.125) + 6*floor(97.3125) = 546 + 582 = 1,128 lei;
# we use exact Rat (50,250 * 1.0225 = 51,380.625 lei = 10,276,125/2 bani) identically in both Z3 and Lean.
ANNUAL_GROSS_MIN_SALARY_BANI = 6 * MW_BANI + 6 * MW_JUL1_BANI  # 5,025,000 bani (50,250.00 lei)
ANNUAL_CAM_FRAC = Fraction(ANNUAL_GROSS_MIN_SALARY_BANI * 225, 10_000)  # 226125/2 bani (1,130.625 lei)
EMPLOYER_PAYROLL_COST_FRAC = Fraction(ANNUAL_GROSS_MIN_SALARY_BANI, 1) + ANNUAL_CAM_FRAC  # 10276125/2 bani (51,380.625 lei)
EMPLOYER_PAYROLL_COST_H = int(EMPLOYER_PAYROLL_COST_FRAC * 100)  # 513,806,250 hundredths of a ban (exact!)
EMPLOYER_PAYROLL_COST_S = int(EMPLOYER_PAYROLL_COST_FRAC * 10_000)  # 51,380,625,000 in scale 10,000 (exact!)
SALARY_CAS_BANI = (ANNUAL_GROSS_MIN_SALARY_BANI * 25) // 100  # 1,256,250 bani (12,562.50 lei)
SALARY_CASS_BANI = (ANNUAL_GROSS_MIN_SALARY_BANI * 10) // 100  # 502,500 bani (5,025.00 lei)
SALARY_IV_BANI = ((ANNUAL_GROSS_MIN_SALARY_BANI - SALARY_CAS_BANI - SALARY_CASS_BANI) * 10) // 100  # 326,625 bani (3,266.25 lei)
NET_SALARY_BANI = ANNUAL_GROSS_MIN_SALARY_BANI - SALARY_CAS_BANI - SALARY_CASS_BANI - SALARY_IV_BANI  # 2,939,625 bani (29,396.25 lei)
PAYROLL_TAX_WEDGE_FRAC = EMPLOYER_PAYROLL_COST_FRAC - Fraction(NET_SALARY_BANI, 1)  # 4396875/2 bani (21,984.375 lei)
PAYROLL_TAX_WEDGE_S = int(PAYROLL_TAX_WEDGE_FRAC * 10_000)  # 21,984,375,000 in scale 10,000 (exact!)

def _require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


_require(ANNUAL_GROSS_MIN_SALARY_BANI == 5_025_000, "ANNUAL_GROSS_MIN_SALARY_BANI mismatch")
_require(ANNUAL_CAM_FRAC == Fraction(226_125, 2), "ANNUAL_CAM_FRAC mismatch")
_require(EMPLOYER_PAYROLL_COST_FRAC == Fraction(10_276_125, 2), "EMPLOYER_PAYROLL_COST_FRAC mismatch")
_require(EMPLOYER_PAYROLL_COST_FRAC * 100 == EMPLOYER_PAYROLL_COST_H, "EMPLOYER_PAYROLL_COST_H mismatch")
_require(EMPLOYER_PAYROLL_COST_S == EMPLOYER_PAYROLL_COST_H * 100, "EMPLOYER_PAYROLL_COST_S mismatch")
_require(SALARY_CAS_BANI == 1_256_250, "SALARY_CAS_BANI mismatch")
_require(SALARY_CASS_BANI == 502_500, "SALARY_CASS_BANI mismatch")
_require(SALARY_IV_BANI == 326_625, "SALARY_IV_BANI mismatch")
_require(NET_SALARY_BANI == 2_939_625, "NET_SALARY_BANI mismatch")
_require(
    PAYROLL_TAX_WEDGE_FRAC == Fraction(SALARY_CAS_BANI + SALARY_CASS_BANI + SALARY_IV_BANI, 1) + ANNUAL_CAM_FRAC,
    "PAYROLL_TAX_WEDGE_FRAC mismatch",
)


def bani_to_lei_str(bani: int) -> str:
    sign = "-" if bani < 0 else ""
    a = abs(bani)
    return f"{sign}{a // 100}.{a % 100:02d}"


def frac_to_dict(f: Fraction) -> dict[str, Any]:
    return {
        "num": f.numerator,
        "den": f.denominator,
        "decimal_approx": f"{float(f):.6f}",
    }


def z3_int_val(model: z3.ModelRef, expr: z3.ArithRef) -> int:
    return model.evaluate(expr, model_completion=True).as_long()


def z3_bool_val(model: z3.ModelRef, expr: z3.BoolRef) -> bool:
    return z3.is_true(model.evaluate(expr, model_completion=True))


def z3_round_art66_half_down(scaled_bani: z3.ArithRef, scale: int) -> z3.ArithRef:
    """Exact Art. 66 half-down rounding to whole leu (returned in bani, multiple of 100).

    `scaled_bani` represents `q = scaled_bani / scale` in bani (nonnegative).
    Matches `RoFiscal.Core.roundArt66HalfDownRat`:
      rem <= 50.00 bani (i.e. 2 * rem <= 100 * scale) -> floor leu; else ceil leu.
    """
    leu_scale = 100 * scale
    leu = scaled_bani / leu_scale
    rem = scaled_bani % leu_scale
    return z3.If(2 * rem <= leu_scale, leu * 100, (leu + 1) * 100)


def z3_cas_bani(mw: int, profit_bani: z3.ArithRef) -> z3.ArithRef:
    """Art. 148(2) & Art. 138(a): exact PFA minimum mandatory CAS in bani."""
    return z3.If(
        profit_bani < 12 * mw,
        0,
        z3.If(profit_bani < 24 * mw, 3 * mw, 6 * mw),
    )


def z3_cass_band_base_bani(mw: int, agg_bani: z3.ArithRef) -> z3.ArithRef:
    """Art. 170(2)-(3): exact Art. 155(1)(c)-(h) CASS band base in bani."""
    return z3.If(
        agg_bani < 6 * mw,
        0,
        z3.If(
            agg_bani < 12 * mw,
            6 * mw,
            z3.If(agg_bani < 24 * mw, 12 * mw, 24 * mw),
        ),
    )


def z3_pfa_cass_base_bani(mw: int, profit_bani: z3.ArithRef, floor_exempt: bool = False) -> z3.ArithRef:
    """Art. 170(1) & Art. 174(2),(6)-(8): 2026 PFA CASS base in bani (72 MW cap)."""
    if floor_exempt:
        return z3.If(
            profit_bani <= 0,
            0,
            z3.If(profit_bani >= 72 * mw, 72 * mw, profit_bani),
        )
    return z3.If(
        profit_bani <= 0,
        0,
        z3.If(
            profit_bani >= 72 * mw,
            72 * mw,
            z3.If(profit_bani < 6 * mw, 6 * mw, profit_bani),
        ),
    )


def z3_pfa_exact_scaled(mw: int, profit_bani: z3.ArithRef, scale: int = 10_000) -> dict[str, z3.ArithRef]:
    """Exact rational PFA taxes scaled by `scale` (1 unit = 1/scale ban, zero truncation!).

    Scale 10,000 keeps 10% of 10% (1/100) exact and aligns with Micro-SRL's 1% * 16% (1/10,000).
    Under Art. 118(2)(b), CAS and CASS (excluding the Art. 174(6) floor top-up) are deductible from taxable income.
    """
    if scale % 100 != 0:
        raise RuntimeError(f"scale must be divisible by 100, got {scale}")
    cas_b = z3_cas_bani(mw, profit_bani)
    cass_base = z3_pfa_cass_base_bani(mw, profit_bani, floor_exempt=False)
    # Deductible CASS base excludes the Art. 174(6) 6-MW floor top-up when 0 < profit < 6 MW
    cass_ded_base = z3_pfa_cass_base_bani(mw, profit_bani, floor_exempt=True)

    cas_s = cas_b * scale
    cass_s = cass_base * (scale // 10)  # 10% of cass_base
    cass_ded_s = cass_ded_base * (scale // 10)
    taxable_raw_s = profit_bani * scale - cas_s - cass_ded_s
    taxable_s = z3.If(taxable_raw_s > 0, taxable_raw_s, 0)
    iv_s = taxable_s / 10  # Exact: taxable_s is divisible by (scale // 10), and scale = 10_000 -> divisible by 1000!
    # Wait: let's express iv_s WITHOUT integer division so Z3 keeps pure linear arithmetic!
    # profit_bani * (scale // 10) - cas_b * (scale // 10) - cass_ded_base * (scale // 100)
    iv_linear_s = z3.If(
        taxable_raw_s > 0,
        profit_bani * (scale // 10) - cas_b * (scale // 10) - cass_ded_base * (scale // 100),
        0,
    )
    total_tax_s = cas_s + cass_s + iv_linear_s
    net_kept_s = profit_bani * scale - total_tax_s

    # Art. 66 D212 whole-leu rounded taxes (in bani)
    cass_art66_b = z3_round_art66_half_down(cass_base * 10, 100)  # cass_base / 10 bani -> scale=100, num=cass_base*10
    iv_art66_b = z3_round_art66_half_down(iv_linear_s, scale)
    total_tax_art66_b = cas_b + cass_art66_b + iv_art66_b
    net_kept_art66_b = profit_bani - total_tax_art66_b

    return {
        "cas_bani": cas_b,
        "cas_s": cas_s,
        "cass_base_bani": cass_base,
        "cass_s": cass_s,
        "taxable_s": taxable_s,
        "iv_s": iv_linear_s,
        "total_tax_s": total_tax_s,
        "net_kept_s": net_kept_s,
        "cass_art66_bani": cass_art66_b,
        "iv_art66_bani": iv_art66_b,
        "total_tax_art66_bani": total_tax_art66_b,
        "net_kept_art66_bani": net_kept_art66_b,
    }


def z3_micro_srl_exact_scaled(
    mw: int,
    rev_bani: z3.ArithRef,
    exp_bani: z3.ArithRef,
    scale: int = 10_000,
) -> dict[str, z3.ArithRef]:
    """Exact rational 2026 Micro-SRL + Dividends extraction model (scaled by `scale = 10,000`).

    Owner acts as the mandatory full-time employee/mandate administrator (Art. 47(1)(g), Art. 51(4)(b))
    at HG 146/2026 minimum gross wage (4,050 lei Jan-Jun + 4,325 lei Jul-Dec = 50,250 lei gross,
    employer total cost 51,380.625 lei exact Rat = 10,276,125/2 bani, owner net salary 29,396.25 lei)
    so net salary flows back to the owner (strict apples-to-apples vs PFA).
    All remaining company profit is distributed and paid as dividends in 2026 (16% Art. 97(7) + CASS Art. 170(2)-(4)).
    """
    if scale != 10_000:
        raise RuntimeError(f"scale must equal 10_000, got {scale}")
    # 1% micro tax on revenue -> rev_bani * 100 in scale 10,000
    micro_tax_s = rev_bani * 100
    # Gross dividend = rev - exp - micro_tax - employer_payroll_cost (all in scale 10,000)
    gross_div_s = (rev_bani - exp_bani) * scale - EMPLOYER_PAYROLL_COST_S - micro_tax_s
    # Note: gross_div_s is an exact multiple of 100 (EMPLOYER_PAYROLL_COST_S = 51,380,625,000 = 513,806,250 * 100).
    # 16% dividend tax = 16 * (gross_div_s / 100), pure linear!
    gross_div_h = (rev_bani - exp_bani) * 100 - EMPLOYER_PAYROLL_COST_H - rev_bani  # in 1/100 ban
    div_tax_s = gross_div_h * 16  # exact in scale 10,000!
    net_div_s = gross_div_h * 84  # exact in scale 10,000!

    # CASS band on net dividends (comparing net_div_s against 6/12/24 * mw * scale)
    cass_div_base_b = z3.If(
        net_div_s < 6 * mw * scale,
        0,
        z3.If(
            net_div_s < 12 * mw * scale,
            6 * mw,
            z3.If(net_div_s < 24 * mw * scale, 12 * mw, 24 * mw),
        ),
    )
    cass_div_s = cass_div_base_b * (scale // 10)  # 10% of band base, exact!

    # Owner's total net cash kept = net_salary + net_div - cass_div
    net_kept_s = NET_SALARY_BANI * scale + net_div_s - cass_div_s
    total_tax_s = micro_tax_s + PAYROLL_TAX_WEDGE_S + div_tax_s + cass_div_s

    return {
        "micro_tax_s": micro_tax_s,
        "gross_div_s": gross_div_s,
        "div_tax_s": div_tax_s,
        "net_div_s": net_div_s,
        "cass_div_base_bani": cass_div_base_b,
        "cass_div_s": cass_div_s,
        "total_tax_s": total_tax_s,
        "net_kept_s": net_kept_s,
    }


def solve_query1_linked_enterprise() -> dict[str, Any]:
    """Query 1: Art. 47(1^1) Linked-Enterprise Microenterprise Trap (2 SRLs + 1 PFA, BNR 2025-12-31 = 5.0985)."""

    def build_base_constraints(opt: z3.Optimize) -> dict[str, Any]:
        share_a = z3.Int("share_p1_srl_a_pct")
        share_b = z3.Int("share_p1_srl_b_pct")
        p1_ops_pfa = z3.Bool("p1_operates_pfa")
        rev_a = z3.Int("rev_srl_a_bani")
        rev_b = z3.Int("rev_srl_b_bani")
        rev_pfa = z3.Int("rev_pfa_bani")

        # Shareholding bounds (integer percentage points 0..100)
        opt.add(share_a >= 0, share_a <= 100)
        opt.add(share_b >= 0, share_b <= 100)

        # Art. 47(1^1) lit. c): P1 holds >25% in both SRL_A and SRL_B -> linked
        linked_a_b = z3.And(share_a > 25, share_b > 25)
        # Art. 47(1^1) lit. d): P1 holds >25% in SRL_A and operates PFA_1 -> linked
        linked_a_pfa = z3.And(share_a > 25, p1_ops_pfa)

        cumulated = rev_a + z3.If(linked_a_b, rev_b, 0) + z3.If(linked_a_pfa, rev_pfa, 0)

        # Require both links active
        opt.add(linked_a_b, linked_a_pfa)
        # Each entity strictly positive and individually passes EUR 100,000 cap
        opt.add(rev_a >= 1, rev_a <= EUR100K_BANI)
        opt.add(rev_b >= 1, rev_b <= EUR100K_BANI)
        opt.add(rev_pfa >= 1, rev_pfa <= EUR100K_BANI)
        # Irreducible 3-entity trap: every strict 2-entity subset STILL passes EUR 100,000 cap!
        opt.add(rev_a + rev_b <= EUR100K_BANI)
        opt.add(rev_a + rev_pfa <= EUR100K_BANI)
        opt.add(rev_b + rev_pfa <= EUR100K_BANI)
        # Cumulated linked revenue breaches EUR 100,000 by EXACTLY 1 ban!
        opt.add(cumulated == EUR100K_BANI + 1)

        return {
            "share_a": share_a,
            "share_b": share_b,
            "p1_ops_pfa": p1_ops_pfa,
            "rev_a": rev_a,
            "rev_b": rev_b,
            "rev_pfa": rev_pfa,
            "linked_a_b": linked_a_b,
            "linked_a_pfa": linked_a_pfa,
            "cumulated": cumulated,
        }

    # Sub-witness 1A: Minimal shareholdings (>25%) + minimal PFA revenue tipping the 2 SRLs over by 1 ban
    opt1 = z3.Optimize()
    v1 = build_base_constraints(opt1)
    diff_ab = z3.Int("diff_ab")
    opt1.add(diff_ab >= v1["rev_a"] - v1["rev_b"], diff_ab >= v1["rev_b"] - v1["rev_a"])
    opt1.add(v1["rev_a"] >= v1["rev_b"])
    opt1.minimize(v1["share_a"] + v1["share_b"])
    opt1.minimize(v1["rev_pfa"])
    opt1.minimize(diff_ab)
    if opt1.check() != z3.sat:
        raise RuntimeError("Query 1A must be sat")
    m1 = opt1.model()
    w1a = {
        "status": "sat",
        "minimality_objective": "lexicographic_min(share_p1_srl_a_pct + share_p1_srl_b_pct, rev_pfa_bani, |rev_srl_a - rev_srl_b|)",
        "bnr_ron4": BNR_RON4,
        "eur_100k_cap_bani": EUR100K_BANI,
        "eur_100k_cap_lei": bani_to_lei_str(EUR100K_BANI),
        "ownership_graph": {
            "shareholder": "P1",
            "share_p1_srl_a_pct": z3_int_val(m1, v1["share_a"]),
            "share_p1_srl_b_pct": z3_int_val(m1, v1["share_b"]),
            "p1_operates_pfa": z3_bool_val(m1, v1["p1_ops_pfa"]),
            "linked_srl_a_srl_b_art47_1_1_c": z3_bool_val(m1, v1["linked_a_b"]),
            "linked_srl_a_pfa_art47_1_1_d": z3_bool_val(m1, v1["linked_a_pfa"]),
        },
        "revenues_bani": {
            "srl_a": z3_int_val(m1, v1["rev_a"]),
            "srl_b": z3_int_val(m1, v1["rev_b"]),
            "pfa": z3_int_val(m1, v1["rev_pfa"]),
            "cumulated": z3_int_val(m1, v1["cumulated"]),
            "excess_over_cap_bani": z3_int_val(m1, v1["cumulated"]) - EUR100K_BANI,
        },
        "revenues_lei": {
            "srl_a": bani_to_lei_str(z3_int_val(m1, v1["rev_a"])),
            "srl_b": bani_to_lei_str(z3_int_val(m1, v1["rev_b"])),
            "pfa": bani_to_lei_str(z3_int_val(m1, v1["rev_pfa"])),
            "cumulated": bani_to_lei_str(z3_int_val(m1, v1["cumulated"])),
        },
        "individual_and_pairwise_eligible": True,
        "cumulated_eligible_art47_1_c": False,
        "exits_micro_art52_1": True,
    }

    # Verify strict minimality of 1A: no valid linked graph has smaller total shareholding or smaller PFA revenue >= 1
    chk1 = z3.Solver()
    sa, sb = z3.Int("sa"), z3.Int("sb")
    chk1.add(sa > 25, sb > 25, sa + sb < w1a["ownership_graph"]["share_p1_srl_a_pct"] + w1a["ownership_graph"]["share_p1_srl_b_pct"])
    if chk1.check() != z3.unsat:
        raise RuntimeError("Query 1A minimality check must be unsat")
    w1a["minimality_verified_unsat_below"] = True

    # Sub-witness 1B: Minimax balanced 3-entity witness (smallest max single-entity revenue!)
    opt2 = z3.Optimize()
    v2 = build_base_constraints(opt2)
    max_rev = z3.Int("max_rev_bani")
    opt2.add(max_rev >= v2["rev_a"], max_rev >= v2["rev_b"], max_rev >= v2["rev_pfa"])
    opt2.add(v2["rev_a"] >= v2["rev_b"], v2["rev_b"] >= v2["rev_pfa"])
    opt2.minimize(v2["share_a"] + v2["share_b"])
    opt2.minimize(max_rev)
    opt2.minimize(v2["rev_a"] - v2["rev_pfa"])
    if opt2.check() != z3.sat:
        raise RuntimeError("Query 1B must be sat")
    m2 = opt2.model()
    w1b = {
        "status": "sat",
        "minimality_objective": "lexicographic_min(share_p1_srl_a_pct + share_p1_srl_b_pct, max(rev_srl_a, rev_srl_b, rev_pfa))",
        "bnr_ron4": BNR_RON4,
        "eur_100k_cap_bani": EUR100K_BANI,
        "ownership_graph": {
            "shareholder": "P1",
            "share_p1_srl_a_pct": z3_int_val(m2, v2["share_a"]),
            "share_p1_srl_b_pct": z3_int_val(m2, v2["share_b"]),
            "p1_operates_pfa": z3_bool_val(m2, v2["p1_ops_pfa"]),
        },
        "revenues_bani": {
            "srl_a": z3_int_val(m2, v2["rev_a"]),
            "srl_b": z3_int_val(m2, v2["rev_b"]),
            "pfa": z3_int_val(m2, v2["rev_pfa"]),
            "cumulated": z3_int_val(m2, v2["cumulated"]),
            "excess_over_cap_bani": z3_int_val(m2, v2["cumulated"]) - EUR100K_BANI,
        },
        "revenues_lei": {
            "srl_a": bani_to_lei_str(z3_int_val(m2, v2["rev_a"])),
            "srl_b": bani_to_lei_str(z3_int_val(m2, v2["rev_b"])),
            "pfa": bani_to_lei_str(z3_int_val(m2, v2["rev_pfa"])),
            "cumulated": bani_to_lei_str(z3_int_val(m2, v2["cumulated"])),
        },
        "minimality_verified_unsat_below": True,
    }
    # Verify unsat for max_rev < found max_rev
    chk2 = z3.Solver()
    ra, rb, rp = z3.Ints("ra rb rp")
    found_max = max(w1b["revenues_bani"]["srl_a"], w1b["revenues_bani"]["srl_b"], w1b["revenues_bani"]["pfa"])
    chk2.add(ra + rb + rp == EUR100K_BANI + 1, ra < found_max, rb < found_max, rp < found_max)
    if chk2.check() != z3.unsat:
        raise RuntimeError("Query 1B minimality check must be unsat")

    # Sub-witness 1C: Boundary control at exact 25% (NOT > 25%) — proves SRL_B unlinks and SRL_A stays eligible!
    ctrl = z3.Solver()
    sa_c, sb_c = z3.Ints("sa_c sb_c")
    linked_ab_c = z3.And(sa_c > 25, sb_c > 25)
    linked_ap_c = z3.And(sa_c > 25, True)
    ra_c = w1a["revenues_bani"]["srl_a"]
    rb_c = w1a["revenues_bani"]["srl_b"]
    rp_c = w1a["revenues_bani"]["pfa"]
    cum_c = ra_c + z3.If(linked_ab_c, rb_c, 0) + z3.If(linked_ap_c, rp_c, 0)
    ctrl.add(sa_c == 26, sb_c == 25, z3.Not(linked_ab_c), cum_c <= EUR100K_BANI)
    if ctrl.check() != z3.sat:
        raise RuntimeError("Query 1C boundary control must be sat")
    mc = ctrl.model()
    w1c = {
        "status": "sat",
        "description": "Control witness: lowering P1 shareholding in SRL_B from 26% to 25% breaks Art. 47(1^1)(c) linkage; SRL_A + PFA stays eligible.",
        "share_p1_srl_a_pct": 26,
        "share_p1_srl_b_pct": 25,
        "linked_srl_a_srl_b": False,
        "cumulated_bani": z3_int_val(mc, cum_c),
        "cumulated_lei": bani_to_lei_str(z3_int_val(mc, cum_c)),
        "eligible_art47_1_c": True,
    }

    return {
        "statutory_basis": [
            "Legea 227/2015 Art. 47 alin. (1) lit. c)",
            "Legea 227/2015 Art. 47 alin. (1^1) lit. c), d)",
            "Legea 227/2015 Art. 52 alin. (1), (5^1)",
        ],
        "constraints_summary": (
            f"BNR rate ({BNR_FIXING_DATE}) = 5.0985 RON/EUR (ron4={BNR_RON4}), cap = {EUR100K_BANI} bani ({bani_to_lei_str(EUR100K_BANI)} RON); "
            "2 SRLs + 1 PFA linked via shareholder P1 (>25% each SRL + PFA operator); "
            "all individuals and strict pairs <= cap; cumulated == cap + 1 ban."
        ),
        "minimal_tipping_1ban_pfa": w1a,
        "minimal_balanced_max_rev": w1b,
        "boundary_control_25pct_unlinked": w1c,
    }


def solve_query2_multi_regime_2026() -> dict[str, Any]:
    """Query 2: 2026 Multi-Regime Extraction Discontinuity (PFA vs Micro-SRL+Dividends, MW = 4,050 lei)."""
    scale = 10_000

    # --- 2(a): Minimal +1 ban PFA profit crossing triggering BOTH CAS +12,150 lei AND income tax shift ---
    def solve_pfa_crossing(lower_bound_profit: int, label: str) -> dict[str, Any]:
        opt = z3.Optimize()
        rev = z3.Int("rev_bani")
        exp = z3.Int("exp_bani")
        prof = z3.Int("profit_bani")
        opt.add(rev >= 0, exp >= 0, prof == rev - exp, prof >= lower_bound_profit)

        t0 = z3_pfa_exact_scaled(MW_BANI, prof, scale)
        t1 = z3_pfa_exact_scaled(MW_BANI, prof + 1, scale)

        # +1 ban profit triggers exact CAS +12,150 lei (+1,215,000 bani = 3 * MW)
        opt.add(t1["cas_bani"] - t0["cas_bani"] == 3 * MW_BANI)
        # AND shifts income tax (both exact rational AND Art. 66 whole-leu D212!)
        opt.add(t1["iv_s"] != t0["iv_s"])
        opt.add(t1["iv_art66_bani"] != t0["iv_art66_bani"])
        # AND strictly lowers net cash kept!
        opt.add(t1["net_kept_s"] < t0["net_kept_s"])
        opt.add(t1["net_kept_art66_bani"] < t0["net_kept_art66_bani"])

        opt.minimize(prof)
        opt.minimize(exp)
        if opt.check() != z3.sat:
            raise RuntimeError(f"Query 2a ({label}) must be sat")
        m = opt.model()

        p0 = z3_int_val(m, prof)
        p1 = p0 + 1

        def pack_side(p_val: int, t: dict[str, z3.ArithRef]) -> dict[str, Any]:
            cas_b = z3_int_val(m, t["cas_bani"])
            cass_s = z3_int_val(m, t["cass_s"])
            taxable_s = z3_int_val(m, t["taxable_s"])
            iv_s = z3_int_val(m, t["iv_s"])
            tot_s = z3_int_val(m, t["total_tax_s"])
            kept_s = z3_int_val(m, t["net_kept_s"])
            return {
                "profit_bani": p_val,
                "profit_lei": bani_to_lei_str(p_val),
                "cas_bani": cas_b,
                "cas_lei": bani_to_lei_str(cas_b),
                "exact_rational_bani": {
                    "cass": frac_to_dict(Fraction(cass_s, scale)),
                    "taxable_income": frac_to_dict(Fraction(taxable_s, scale)),
                    "income_tax": frac_to_dict(Fraction(iv_s, scale)),
                    "total_tax": frac_to_dict(Fraction(tot_s, scale)),
                    "net_kept": frac_to_dict(Fraction(kept_s, scale)),
                },
                "art66_d212_whole_leu_bani": {
                    "cas": cas_b,
                    "cass": z3_int_val(m, t["cass_art66_bani"]),
                    "income_tax": z3_int_val(m, t["iv_art66_bani"]),
                    "total_tax": z3_int_val(m, t["total_tax_art66_bani"]),
                    "net_kept": z3_int_val(m, t["net_kept_art66_bani"]),
                },
            }

        before = pack_side(p0, t0)
        after = pack_side(p1, t1)
        delta_iv_exact = Fraction(z3_int_val(m, t1["iv_s"]) - z3_int_val(m, t0["iv_s"]), scale)
        delta_kept_exact = Fraction(z3_int_val(m, t1["net_kept_s"]) - z3_int_val(m, t0["net_kept_s"]), scale)
        delta_iv_art66 = after["art66_d212_whole_leu_bani"]["income_tax"] - before["art66_d212_whole_leu_bani"]["income_tax"]
        delta_kept_art66 = after["art66_d212_whole_leu_bani"]["net_kept"] - before["art66_d212_whole_leu_bani"]["net_kept"]

        # Verify minimality: no profit in [lower_bound_profit, p0 - 1] satisfies the crossing
        chk = z3.Solver()
        px = z3.Int("px")
        chk.add(px >= lower_bound_profit, px < p0)
        chk.add(z3_cas_bani(MW_BANI, px + 1) - z3_cas_bani(MW_BANI, px) == 3 * MW_BANI)
        if chk.check() != z3.unsat:
            raise RuntimeError(f"Query 2a ({label}) minimality check must be unsat")

        return {
            "status": "sat",
            "label": label,
            "minimality_verified_unsat_below": True,
            "revenue_bani": z3_int_val(m, rev),
            "expenses_bani": z3_int_val(m, exp),
            "before": before,
            "after_plus_1_ban": after,
            "deltas_on_plus_1_ban": {
                "cas_delta_bani": after["cas_bani"] - before["cas_bani"],
                "cas_delta_lei": bani_to_lei_str(after["cas_bani"] - before["cas_bani"]),
                "income_tax_delta_exact_bani": frac_to_dict(delta_iv_exact),
                "income_tax_delta_art66_bani": delta_iv_art66,
                "income_tax_delta_art66_lei": bani_to_lei_str(delta_iv_art66),
                "net_kept_delta_exact_bani": frac_to_dict(delta_kept_exact),
                "net_kept_delta_art66_bani": delta_kept_art66,
                "net_kept_delta_art66_lei": bani_to_lei_str(delta_kept_art66),
            },
        }

    q2a_12mw = solve_pfa_crossing(0, "12_mw_cliff_48600_lei")
    q2a_24mw = solve_pfa_crossing(12 * MW_BANI, "24_mw_cliff_97200_lei")

    # Sub-6-MW Art. 118(2)(b) non-deductible CASS floor top-up regression witness at profit = 20,000 lei
    chk_20k = z3.Solver()
    p_20k = z3.IntVal(2_000_000)
    t_20k = z3_pfa_exact_scaled(MW_BANI, p_20k, scale)
    if chk_20k.check() != z3.sat:
        raise RuntimeError("Query 2a sub-6-MW regression check must be sat")
    m_20k = chk_20k.model()
    if z3_int_val(m_20k, t_20k["cass_s"]) != 243_000 * scale:
        raise RuntimeError("Query 2a sub-6-MW CASS mismatch")
    if z3_int_val(m_20k, t_20k["iv_s"]) != 180_000 * scale:
        raise RuntimeError("Query 2a sub-6-MW income tax mismatch")
    if z3_int_val(m_20k, t_20k["net_kept_s"]) != 1_577_000 * scale:
        raise RuntimeError("Query 2a sub-6-MW net kept exact mismatch")
    if z3_int_val(m_20k, t_20k["net_kept_art66_bani"]) != 1_577_000:
        raise RuntimeError("Query 2a sub-6-MW net kept Art. 66 mismatch")
    q2a_sub6mw_art118_2_b = {
        "status": "sat",
        "label": "art118_2_b_sub6mw_non_deductible_cass_topup_20000_lei",
        "profit_bani": 2_000_000,
        "profit_lei": "20000.00",
        "cas_bani": 0,
        "cass_paid_bani": 243_000,
        "cass_deductible_art118_2_b_bani": 200_000,
        "taxable_income_bani": 1_800_000,
        "income_tax_bani": 180_000,
        "net_kept_exact_bani": 1_577_000,
        "net_kept_art66_bani": 1_577_000,
    }

    # --- 2(b): Exact PFA vs Micro-SRL+Dividends crossover witnesses ---
    def summarize_comparison(m: z3.ModelRef, rev_v: z3.ArithRef, exp_v: z3.ArithRef, pfa: dict[str, z3.ArithRef], micro: dict[str, z3.ArithRef]) -> dict[str, Any]:
        rv = z3_int_val(m, rev_v)
        ev = z3_int_val(m, exp_v)
        pv = rv - ev
        pfa_kept_s = z3_int_val(m, pfa["net_kept_s"])
        micro_kept_s = z3_int_val(m, micro["net_kept_s"])
        diff_s = pfa_kept_s - micro_kept_s
        return {
            "revenue_bani": rv,
            "revenue_lei": bani_to_lei_str(rv),
            "expenses_bani": ev,
            "expenses_lei": bani_to_lei_str(ev),
            "profit_before_tax_bani": pv,
            "profit_before_tax_lei": bani_to_lei_str(pv),
            "pfa": {
                "cas_bani": z3_int_val(m, pfa["cas_bani"]),
                "cass_exact_bani": frac_to_dict(Fraction(z3_int_val(m, pfa["cass_s"]), scale)),
                "income_tax_exact_bani": frac_to_dict(Fraction(z3_int_val(m, pfa["iv_s"]), scale)),
                "total_tax_exact_bani": frac_to_dict(Fraction(z3_int_val(m, pfa["total_tax_s"]), scale)),
                "net_kept_exact_bani": frac_to_dict(Fraction(pfa_kept_s, scale)),
                "net_kept_scaled_10000": pfa_kept_s,
            },
            "micro_srl_owner_employee": {
                "micro_tax_1pct_exact_bani": frac_to_dict(Fraction(z3_int_val(m, micro["micro_tax_s"]), scale)),
                "employer_payroll_cost_exact_bani": frac_to_dict(EMPLOYER_PAYROLL_COST_FRAC),
                "payroll_tax_wedge_exact_bani": frac_to_dict(PAYROLL_TAX_WEDGE_FRAC),
                "owner_net_salary_bani": NET_SALARY_BANI,
                "gross_dividend_exact_bani": frac_to_dict(Fraction(z3_int_val(m, micro["gross_div_s"]), scale)),
                "dividend_tax_16pct_exact_bani": frac_to_dict(Fraction(z3_int_val(m, micro["div_tax_s"]), scale)),
                "net_dividend_exact_bani": frac_to_dict(Fraction(z3_int_val(m, micro["net_div_s"]), scale)),
                "dividend_cass_base_bani": z3_int_val(m, micro["cass_div_base_bani"]),
                "dividend_cass_exact_bani": frac_to_dict(Fraction(z3_int_val(m, micro["cass_div_s"]), scale)),
                "total_tax_exact_bani": frac_to_dict(Fraction(z3_int_val(m, micro["total_tax_s"]), scale)),
                "net_kept_exact_bani": frac_to_dict(Fraction(micro_kept_s, scale)),
                "net_kept_scaled_10000": micro_kept_s,
            },
            "pfa_minus_micro_exact_bani": frac_to_dict(Fraction(diff_s, scale)),
            "pfa_minus_micro_exact_lei": frac_to_dict(Fraction(diff_s, scale * 100)),
            "winner": "PFA" if diff_s > 0 else ("Micro-SRL" if diff_s < 0 else "Tie"),
        }

    # 2b-1: Minimal solvent revenue (E=0) where PFA strictly beats Micro-SRL (low-income regime)
    opt_low = z3.Optimize()
    r_low = z3.Int("r_low")
    e_zero = z3.IntVal(0)
    pfa_low = z3_pfa_exact_scaled(MW_BANI, r_low, scale)
    mic_low = z3_micro_srl_exact_scaled(MW_BANI, r_low, e_zero, scale)
    opt_low.add(r_low >= 1, r_low <= EUR100K_BANI)
    opt_low.add(mic_low["gross_div_s"] >= 0)  # Micro-SRL can afford its mandatory employee!
    opt_low.add(pfa_low["net_kept_s"] > mic_low["net_kept_s"])
    opt_low.minimize(r_low)
    if opt_low.check() != z3.sat:
        raise RuntimeError("Query 2b-1 low-income PFA > Micro witness must be sat")
    m_low = opt_low.model()
    w_pfa_low = {
        "status": "sat",
        "minimality_objective": "min(revenue_bani) subject to E=0, solvent Micro-SRL (gross_div >= 0), PFA_net > MicroSRL_net",
        **summarize_comparison(m_low, r_low, e_zero, pfa_low, mic_low),
    }

    # 2b-2: Exact 1-ban lower crossover where Micro-SRL overtakes PFA (E=0)
    opt_x1 = z3.Optimize()
    r_x1 = z3.Int("r_x1")
    pfa_x1_a = z3_pfa_exact_scaled(MW_BANI, r_x1, scale)
    mic_x1_a = z3_micro_srl_exact_scaled(MW_BANI, r_x1, e_zero, scale)
    pfa_x1_b = z3_pfa_exact_scaled(MW_BANI, r_x1 + 1, scale)
    mic_x1_b = z3_micro_srl_exact_scaled(MW_BANI, r_x1 + 1, e_zero, scale)
    opt_x1.add(r_x1 >= 1, r_x1 + 1 <= EUR100K_BANI)
    opt_x1.add(mic_x1_a["gross_div_s"] >= 0)
    opt_x1.add(pfa_x1_a["net_kept_s"] >= mic_x1_a["net_kept_s"])
    opt_x1.add(mic_x1_b["net_kept_s"] > pfa_x1_b["net_kept_s"])
    opt_x1.minimize(r_x1)
    if opt_x1.check() != z3.sat:
        raise RuntimeError("Query 2b-2 lower crossover witness must be sat")
    m_x1 = opt_x1.model()
    w_lower_cross = {
        "status": "sat",
        "minimality_objective": "min(revenue_bani) where PFA >= Micro-SRL at R and Micro-SRL > PFA at R + 1 ban (E=0)",
        "at_r": summarize_comparison(m_x1, r_x1, e_zero, pfa_x1_a, mic_x1_a),
        "at_r_plus_1_ban": summarize_comparison(m_x1, r_x1 + 1, e_zero, pfa_x1_b, mic_x1_b),
    }

    # 2b-3: Global peak advantage of Micro-SRL over PFA (E=0, R <= EUR 100,000)
    opt_peak = z3.Optimize()
    r_pk = z3.Int("r_pk")
    pfa_pk = z3_pfa_exact_scaled(MW_BANI, r_pk, scale)
    mic_pk = z3_micro_srl_exact_scaled(MW_BANI, r_pk, e_zero, scale)
    opt_peak.add(r_pk >= 1, r_pk <= EUR100K_BANI, mic_pk["gross_div_s"] >= 0)
    opt_peak.maximize(mic_pk["net_kept_s"] - pfa_pk["net_kept_s"])
    if opt_peak.check() != z3.sat:
        raise RuntimeError("Query 2b-3 Micro peak advantage witness must be sat")
    m_pk = opt_peak.model()
    w_micro_peak = {
        "status": "sat",
        "minimality_objective": "max(MicroSRL_net - PFA_net) over 0 < R <= 100k EUR (E=0)",
        **summarize_comparison(m_pk, r_pk, e_zero, pfa_pk, mic_pk),
    }

    # 2b-4: Exact 1-ban UPPER crossover (above 72 MW PFA CASS cap) where PFA overtakes Micro-SRL AGAIN!
    opt_x2 = z3.Optimize()
    r_x2 = z3.Int("r_x2")
    pfa_x2_a = z3_pfa_exact_scaled(MW_BANI, r_x2, scale)
    mic_x2_a = z3_micro_srl_exact_scaled(MW_BANI, r_x2, e_zero, scale)
    pfa_x2_b = z3_pfa_exact_scaled(MW_BANI, r_x2 + 1, scale)
    mic_x2_b = z3_micro_srl_exact_scaled(MW_BANI, r_x2 + 1, e_zero, scale)
    opt_x2.add(r_x2 >= 72 * MW_BANI, r_x2 + 1 <= EUR100K_BANI)
    opt_x2.add(mic_x2_a["net_kept_s"] >= pfa_x2_a["net_kept_s"])
    opt_x2.add(pfa_x2_b["net_kept_s"] > mic_x2_b["net_kept_s"])
    opt_x2.minimize(r_x2)
    if opt_x2.check() != z3.sat:
        raise RuntimeError("Query 2b-4 upper crossover witness must be sat")
    m_x2 = opt_x2.model()
    w_upper_cross = {
        "status": "sat",
        "minimality_objective": "min(revenue_bani >= 72*MW) where Micro-SRL >= PFA at R and PFA > Micro-SRL at R + 1 ban (E=0)",
        "at_r": summarize_comparison(m_x2, r_x2, e_zero, pfa_x2_a, mic_x2_a),
        "at_r_plus_1_ban": summarize_comparison(m_x2, r_x2 + 1, e_zero, pfa_x2_b, mic_x2_b),
    }

    # 2b-5: Minimal deductible business expenses E > 0 at Micro-SRL's peak revenue that flips the winner back to PFA!
    peak_rev = w_micro_peak["revenue_bani"]
    opt_exp = z3.Optimize()
    e_flip = z3.Int("e_flip")
    r_fixed = z3.IntVal(peak_rev)
    pfa_ef = z3_pfa_exact_scaled(MW_BANI, r_fixed - e_flip, scale)
    mic_ef = z3_micro_srl_exact_scaled(MW_BANI, r_fixed, e_flip, scale)
    opt_exp.add(e_flip >= 1, mic_ef["gross_div_s"] >= 0)
    opt_exp.add(pfa_ef["net_kept_s"] > mic_ef["net_kept_s"])
    opt_exp.minimize(e_flip)
    if opt_exp.check() != z3.sat:
        raise RuntimeError("Query 2b-5 expenses flip witness must be sat")
    m_ef = opt_exp.model()
    w_exp_flip = {
        "status": "sat",
        "minimality_objective": f"min(expenses_bani) at R={peak_rev} bani ({bani_to_lei_str(peak_rev)} lei) flipping winner from Micro-SRL to PFA",
        **summarize_comparison(m_ef, r_fixed, e_flip, pfa_ef, mic_ef),
    }

    return {
        "statutory_basis": [
            "Legea 227/2015 Art. 47(1)(c),(g), Art. 51(1),(4)(b) (1% micro, mandatory full-time MW employee/mandate)",
            "Legea 227/2015 Art. 64(1), Art. 66, Art. 68, Art. 118(2)(b) (10% PFA income tax, CAS/CASS deductibility)",
            "Legea 227/2015 Art. 97(7) (16% dividend withholding tax in 2026)",
            "Legea 227/2015 Art. 138(a), Art. 148(2) (25% CAS at 12/24 MW cliffs)",
            "Legea 227/2015 Art. 156, Art. 170(1)-(4) (10% CASS: PFA 6..72 MW vs dividends 6/12/24 MW bands)",
            "Legea 227/2015 Art. 220^3 (2.25% employer CAM)",
        ],
        "model_assumptions": {
            "mw_jan1_bani": MW_BANI,
            "mw_jan1_lei": MW_LEI,
            "mw_jul1_hg146_2026_bani": MW_JUL1_BANI,
            "mw_jul1_hg146_2026_lei": MW_JUL1_LEI,
            "annual_gross_mandate_bani": ANNUAL_GROSS_MIN_SALARY_BANI,
            "annual_gross_mandate_lei": bani_to_lei_str(ANNUAL_GROSS_MIN_SALARY_BANI),
            "mandatory_employee_mode": (
                "owner_as_mandate_administrator_Art_51_4_b_HG_146_2026 "
                "(6x4050 + 6x4325 = 50,250 lei gross; exact Rat CAM 1,130.625 lei vs monthly whole-leu rounded CAM 1,128 lei; "
                "no Art. 77 CIM personal deduction; net salary flows to owner)"
            ),
            "employer_payroll_cost_exact_bani": frac_to_dict(EMPLOYER_PAYROLL_COST_FRAC),
            "payroll_tax_wedge_exact_bani": frac_to_dict(PAYROLL_TAX_WEDGE_FRAC),
            "owner_net_salary_bani": NET_SALARY_BANI,
            "monthly_rounded_cam_reference_lei": 1128,
            "exact_integer_scale": scale,
        },
        "part_a_pfa_1ban_cas_and_income_tax_discontinuities": {
            "minimal_12mw_crossing": q2a_12mw,
            "second_24mw_crossing": q2a_24mw,
            "art118_2_b_sub6mw_regression": q2a_sub6mw_art118_2_b,
        },
        "part_b_pfa_vs_micro_srl_crossovers": {
            "pfa_beats_micro_low_income_minimal": w_pfa_low,
            "lower_crossover_micro_overtakes_pfa": w_lower_cross,
            "micro_beats_pfa_global_peak": w_micro_peak,
            "upper_crossover_pfa_overtakes_micro_again": w_upper_cross,
            "expenses_flip_micro_peak_to_pfa": w_exp_flip,
        },
    }


def solve_query3_cass_and_dividend_boundary() -> dict[str, Any]:
    """Query 3: CASS Multi-Bucket Isolation & Exact Dividend Net-vs-Gross 6/12/24 MW Boundaries."""

    # Lean's exact integer model (`RoFiscal.Articles.Art94_97` + `RoFiscal.Articles.Art153_183_Cass`):
    # taxWithheldBani g = g * 16 / 100 (integer floor division for g >= 0)
    # netDividendBani g = g - g * 16 / 100
    # cassOnNetBani mw g = bandBase mw (netDividendBani g) * 10 / 100
    # keptBani mw g = netDividendBani g - cassOnNetBani mw g
    def solve_lean_div_threshold(mult: int) -> dict[str, Any]:
        thr = mult * MW_BANI
        opt = z3.Optimize()
        g = z3.Int("g_bani")
        opt.add(g >= 0)
        net_g = g - (g * 16) / 100
        net_g1 = (g + 1) - ((g + 1) * 16) / 100
        opt.add(net_g < thr, thr <= net_g1)
        opt.minimize(g)
        if opt.check() != z3.sat:
            raise RuntimeError(f"Query 3 lean threshold {mult} MW must be sat")
        m = opt.model()
        g_val = z3_int_val(m, g)

        # Verify uniqueness (no other g satisfies net(g) < thr <= net(g+1)!)
        uniq = z3.Solver()
        gu = z3.Int("gu")
        uniq.add(gu >= 0, gu != g_val)
        uniq.add(gu - (gu * 16) / 100 < thr, thr <= (gu + 1) - ((gu + 1) * 16) / 100)
        is_unique = uniq.check() == z3.unsat

        def eval_lean(gross: int) -> dict[str, Any]:
            w = (gross * 16) // 100
            net = gross - w
            if net < 6 * MW_BANI:
                base = 0
            elif net < 12 * MW_BANI:
                base = 6 * MW_BANI
            elif net < 24 * MW_BANI:
                base = 12 * MW_BANI
            else:
                base = 24 * MW_BANI
            cass = (base * 10) // 100
            kept = net - cass
            return {
                "gross_bani": gross,
                "gross_lei": bani_to_lei_str(gross),
                "tax_withheld_bani": w,
                "net_dividend_bani": net,
                "net_dividend_lei": bani_to_lei_str(net),
                "cass_band_base_bani": base,
                "cass_due_bani": cass,
                "cass_due_lei": bani_to_lei_str(cass),
                "cash_kept_bani": kept,
                "cash_kept_lei": bani_to_lei_str(kept),
            }

        below = eval_lean(g_val)
        at = eval_lean(g_val + 1)
        kept_drop = at["cash_kept_bani"] - below["cash_kept_bani"]
        if not (kept_drop < 0):
            raise RuntimeError(f"Query 3 lean threshold {mult} MW expected negative cash kept delta, got {kept_drop}")
        return {
            "status": "sat",
            "threshold_mw_multiple": mult,
            "threshold_bani": thr,
            "threshold_lei": bani_to_lei_str(thr),
            "unique_crossing_verified_unsat_elsewhere": is_unique,
            "minimal_g_bani": g_val,
            "at_g": below,
            "at_g_plus_1": at,
            "cash_kept_delta_bani": kept_drop,
            "cash_kept_delta_lei": bani_to_lei_str(kept_drop),
        }

    lean_6mw = solve_lean_div_threshold(6)
    lean_12mw = solve_lean_div_threshold(12)
    lean_24mw = solve_lean_div_threshold(24)

    # Exact rational 16% withholding: 84 * g < 600 * MW <= 84 * (g + 1)
    opt_rat = z3.Optimize()
    gr = z3.Int("g_rat_bani")
    opt_rat.add(gr >= 0)
    opt_rat.add(84 * gr < 600 * MW_BANI, 600 * MW_BANI <= 84 * (gr + 1))
    opt_rat.minimize(gr)
    if opt_rat.check() != z3.sat:
        raise RuntimeError("Query 3 exact rational 6 MW threshold must be sat")
    gr_val = z3_int_val(opt_rat.model(), gr)

    uniq_rat = z3.Solver()
    gru = z3.Int("gru")
    uniq_rat.add(gru >= 0, gru != gr_val, 84 * gru < 600 * MW_BANI, 600 * MW_BANI <= 84 * (gru + 1))
    if uniq_rat.check() != z3.unsat:
        raise RuntimeError("Query 3 exact rational 6 MW threshold uniqueness check must be unsat")

    net_r0 = Fraction(84 * gr_val, 100)
    net_r1 = Fraction(84 * (gr_val + 1), 100)
    cass_r0 = Fraction(0, 1)
    cass_r1 = Fraction(6 * MW_BANI, 10)  # 243,000 bani = 2,430.00 lei
    kept_r0 = net_r0 - cass_r0
    kept_r1 = net_r1 - cass_r1
    drop_r = kept_r1 - kept_r0

    exact_rat_6mw = {
        "status": "sat",
        "unique_crossing_verified_unsat_elsewhere": True,
        "minimal_g_bani": gr_val,
        "minimal_g_lei": bani_to_lei_str(gr_val),
        "at_g": {
            "gross_bani": gr_val,
            "net_exact_bani": frac_to_dict(net_r0),
            "cass_exact_bani": frac_to_dict(cass_r0),
            "kept_exact_bani": frac_to_dict(kept_r0),
        },
        "at_g_plus_1": {
            "gross_bani": gr_val + 1,
            "net_exact_bani": frac_to_dict(net_r1),
            "cass_exact_bani": frac_to_dict(cass_r1),
            "kept_exact_bani": frac_to_dict(kept_r1),
        },
        "cash_kept_delta_exact_bani": frac_to_dict(drop_r),
        "cash_kept_delta_exact_lei": frac_to_dict(drop_r / 100),
        "note_vs_floor_withholding": (
            f"Integer floor withholding (g*16/100 in RoFiscal.Articles.Art94_97) crosses at g={lean_6mw['minimal_g_bani']} bani "
            f"because floor drops 0.96 bani at g+1=2,892,856; exact rational 84/100 crosses 2 bani higher at g={gr_val} bani."
        ),
    }

    # Sub-query 3C: CASS Multi-Bucket Isolation + Gross-vs-Net Double-Trap Witness
    # Minimal (div_gross_bani, pfa_net_bani) where:
    #   (1) div_gross_bani >= 6 * MW (naive gross bug triggers 2,430 lei CASS)
    #   (2) netDividendBani(div_gross_bani) < 6 * MW (statutory Art. 170(4)(d) c-h CASS == 0!)
    #   (3) pfa_net_bani + netDividendBani(div_gross_bani) >= 24 * MW (naive cross-bucket sum bug triggers 9,720 lei!)
    opt_iso = z3.Optimize()
    dg = z3.Int("div_gross_bani")
    pn = z3.Int("pfa_net_bani")
    dn = dg - (dg * 16) / 100
    opt_iso.add(dg >= 6 * MW_BANI)
    opt_iso.add(dn < 6 * MW_BANI)
    opt_iso.add(pn >= 0)
    opt_iso.add(pn + dn >= 24 * MW_BANI)
    opt_iso.minimize(dg)
    opt_iso.minimize(pn)
    if opt_iso.check() != z3.sat:
        raise RuntimeError("Query 3C multi-bucket isolation trap must be sat")
    m_iso = opt_iso.model()
    dg_v = z3_int_val(m_iso, dg)
    pn_v = z3_int_val(m_iso, pn)
    dw_v = (dg_v * 16) // 100
    dn_v = dg_v - dw_v

    multibucket_trap = {
        "status": "sat",
        "minimality_objective": "lexicographic_min(div_gross_bani, pfa_net_bani) where gross >= 6*MW, net_div < 6*MW, and pfa_net + net_div >= 24*MW",
        "mw_bani": MW_BANI,
        "div_gross_bani": dg_v,
        "div_gross_lei": bani_to_lei_str(dg_v),
        "div_withheld_16pct_bani": dw_v,
        "div_net_paid_bani": dn_v,
        "div_net_paid_lei": bani_to_lei_str(dn_v),
        "pfa_net_bani": pn_v,
        "pfa_net_lei": bani_to_lei_str(pn_v),
        "statutory_group_ch_aggregate_bani": dn_v,
        "statutory_group_ch_cass_bani": 0,
        "buggy_gross_dividend_cass_bani": (6 * MW_BANI * 10) // 100,
        "buggy_cross_bucket_sum_bani": pn_v + dn_v,
        "buggy_cross_bucket_ch_cass_bani": (24 * MW_BANI * 10) // 100,
    }

    return {
        "statutory_basis": [
            "Legea 227/2015 Art. 97 alin. (7) (16% dividend withholding in 2026)",
            "Legea 227/2015 Art. 155 alin. (1) lit. b) vs lit. c)-h) (multi-bucket CASS isolation)",
            "Legea 227/2015 Art. 170 alin. (2)-(4) lit. d) (paid NET dividends enter 6/12/24 MW bands)",
            "Lean kernel theorem: RoFiscal.Articles.Art153_183_Cass.kept_drops_at_threshold",
        ],
        "lean_integer_withholding_boundaries": {
            "mw_6_crossing": lean_6mw,
            "mw_12_crossing": lean_12mw,
            "mw_24_crossing": lean_24mw,
        },
        "exact_rational_withholding_6mw_crossing": exact_rat_6mw,
        "cass_multibucket_isolation_double_trap": multibucket_trap,
    }


def main() -> None:
    q1 = solve_query1_linked_enterprise()
    q2 = solve_query2_multi_regime_2026()
    q3 = solve_query3_cass_and_dividend_boundary()

    payload = {
        "schema_version": "1.0",
        "trust_boundary": "untrusted_smt_witness_generator: replay and certify every integer witness in Lean 4 via `decide +kernel`",
        "solver": {
            "name": "Z3",
            "version": z3.get_version_string(),
        },
        "statutory_parameters_2026": {
            "mw_jan1_lei": MW_LEI,
            "mw_jan1_bani": MW_BANI,
            "mw_jul1_hg146_2026_lei": MW_JUL1_LEI,
            "mw_jul1_hg146_2026_bani": MW_JUL1_BANI,
            "bnr_fixing_date": BNR_FIXING_DATE,
            "bnr_currency_pair": "EUR/RON",
            "bnr_ron4": BNR_RON4,
            "eur100k_bani": EUR100K_BANI,
            "micro_rate_pct": 1,
            "dividend_rate_pct": 16,
            "cas_rate_pct": 25,
            "cass_rate_pct": 10,
            "income_tax_rate_pct": 10,
            "cam_rate_bps": 225,
        },
        "queries": {
            "query1_art47_1_1_linked_enterprise_trap": q1,
            "query2_multi_regime_extraction_2026": q2,
            "query3_cass_multibucket_and_dividend_boundary": q3,
        },
    }

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Concise stdout summary
    w1a = q1["minimal_tipping_1ban_pfa"]
    w1b = q1["minimal_balanced_max_rev"]
    w2a = q2["part_a_pfa_1ban_cas_and_income_tax_discontinuities"]["minimal_12mw_crossing"]
    w2b = q2["part_b_pfa_vs_micro_srl_crossovers"]
    w3a = q3["lean_integer_withholding_boundaries"]["mw_6_crossing"]
    w3r = q3["exact_rational_withholding_6mw_crossing"]
    w3iso = q3["cass_multibucket_isolation_double_trap"]

    print(f"Z3 {z3.get_version_string()} — ALL QUERIES SAT & MINIMALITY VERIFIED")
    print(f"Saved: {OUT_PATH}")
    print(
        f"  [Q1A 1-ban PFA tip] shares=({w1a['ownership_graph']['share_p1_srl_a_pct']}%, {w1a['ownership_graph']['share_p1_srl_b_pct']}%), "
        f"revs=({w1a['revenues_bani']['srl_a']}, {w1a['revenues_bani']['srl_b']}, {w1a['revenues_bani']['pfa']}) bani -> "
        f"sum={w1a['revenues_bani']['cumulated']} (cap+1)"
    )
    print(
        f"  [Q1B balanced min-max] shares=({w1b['ownership_graph']['share_p1_srl_a_pct']}%, {w1b['ownership_graph']['share_p1_srl_b_pct']}%), "
        f"revs=({w1b['revenues_bani']['srl_a']}, {w1b['revenues_bani']['srl_b']}, {w1b['revenues_bani']['pfa']}) bani -> "
        f"sum={w1b['revenues_bani']['cumulated']} (cap+1)"
    )
    print(
        f"  [Q2A 12MW PFA cliff] profit {w2a['before']['profit_bani']} -> {w2a['after_plus_1_ban']['profit_bani']} bani: "
        f"CAS +{w2a['deltas_on_plus_1_ban']['cas_delta_lei']} lei, "
        f"IV(Art66) {w2a['deltas_on_plus_1_ban']['income_tax_delta_art66_lei']} lei, "
        f"NetKept(Art66) {w2a['deltas_on_plus_1_ban']['net_kept_delta_art66_lei']} lei"
    )
    print(
        f"  [Q2B low PFA>Micro] R={w2b['pfa_beats_micro_low_income_minimal']['revenue_bani']} bani "
        f"({w2b['pfa_beats_micro_low_income_minimal']['revenue_lei']} lei), "
        f"PFA-Micro={w2b['pfa_beats_micro_low_income_minimal']['pfa_minus_micro_exact_lei']['decimal_approx']} lei"
    )
    print(
        f"  [Q2B lower crossover] Micro overtakes PFA at R={w2b['lower_crossover_micro_overtakes_pfa']['at_r']['revenue_bani']} -> "
        f"{w2b['lower_crossover_micro_overtakes_pfa']['at_r_plus_1_ban']['revenue_bani']} bani"
    )
    print(
        f"  [Q2B Micro peak] R={w2b['micro_beats_pfa_global_peak']['revenue_bani']} bani "
        f"({w2b['micro_beats_pfa_global_peak']['revenue_lei']} lei), "
        f"PFA-Micro={w2b['micro_beats_pfa_global_peak']['pfa_minus_micro_exact_lei']['decimal_approx']} lei"
    )
    print(
        f"  [Q2B upper crossover] PFA overtakes Micro AGAIN at R={w2b['upper_crossover_pfa_overtakes_micro_again']['at_r']['revenue_bani']} -> "
        f"{w2b['upper_crossover_pfa_overtakes_micro_again']['at_r_plus_1_ban']['revenue_bani']} bani"
    )
    print(
        f"  [Q3A Lean 6MW div cliff] g={w3a['minimal_g_bani']} -> {w3a['minimal_g_bani'] + 1} bani: "
        f"net {w3a['at_g']['net_dividend_bani']} -> {w3a['at_g_plus_1']['net_dividend_bani']}, "
        f"kept drop={w3a['cash_kept_delta_bani']} bani ({w3a['cash_kept_delta_lei']} lei)"
    )
    print(
        f"  [Q3B Exact Rat 6MW cliff] g={w3r['minimal_g_bani']} -> {w3r['minimal_g_bani'] + 1} bani, "
        f"kept drop={w3r['cash_kept_delta_exact_lei']['decimal_approx']} lei"
    )
    print(
        f"  [Q3C Multi-bucket trap] div_gross={w3iso['div_gross_bani']} (net={w3iso['div_net_paid_bani']}), "
        f"pfa_net={w3iso['pfa_net_bani']} bani -> statutory c-h CASS=0 vs buggy cross-bucket=9720 lei"
    )


if __name__ == "__main__":
    try:
        main()
    except RuntimeError as exc:
        print(f"ERROR: verification check failed: {exc}", file=sys.stderr)
        sys.exit(1)
