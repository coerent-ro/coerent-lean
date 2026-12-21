# ABOUTME: Audits RoFiscal Lean 4 PoC for zero sorry/native_decide, clean kernel axioms, and mutation kills.
# ABOUTME: Runs 4 mandatory statutory mutants and records machine-checked results to verification_report.json.

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
OUT_REPORT = ROOT / "data/processed/verification_report.json"

THEOREMS = [
    "RoFiscal.Core.ymd_epoch",
    "RoFiscal.Core.ymd_y2k_mar1",
    "RoFiscal.Core.ymd_deadline_30",
    "RoFiscal.Core.validDate_feb29_2024",
    "RoFiscal.Core.validDate_feb29_2026",
    "RoFiscal.Core.adjacent_unique",
    "RoFiscal.Core.adjacent_disjoint",
    "RoFiscal.Core.rat_core_sanity",
    "RoFiscal.Core.rate_ten_percent_one_ban",
    "RoFiscal.Core.verdict_collapse_same",
    "RoFiscal.Core.disqualifier_short_circuits",
    "RoFiscal.Corpus.ATree.find_eq_listSpec",
    "RoFiscal.Findings.StructuralFindings.corpus_tree_wellFormed",
    "RoFiscal.Findings.StructuralFindings.corpus_article_count",
    "RoFiscal.Findings.StructuralFindings.art46_2_para2_owner",
    "RoFiscal.Findings.StructuralFindings.portal_duplicate_observations",
    "RoFiscal.Findings.StructuralFindings.art68_5_n_repealed_ancestor",
    "RoFiscal.Findings.StructuralFindings.art40_2_redirects_both",
    "RoFiscal.Findings.StructuralFindings.art40_2_unmapped_para_not_redirected",
    "RoFiscal.Findings.StructuralFindings.og3_saved_modified_fiscal_year_and_checks",
    "RoFiscal.Findings.StructuralFindings.para_repeal_date_and_enactment_bound",
    "RoFiscal.Findings.StructuralFindings.art40_2_9_anchored_ok_and_control",
    "RoFiscal.Findings.StructuralFindings.art133_28_cohort",
    "RoFiscal.Findings.StructuralFindings.breaks_on_2027_01_01_calendar_and_modFiscalYear",
    "RoFiscal.Findings.StructuralFindings.findings_in_scope_2026_12_10",
    "RoFiscal.Articles.Art135_150_Cas.minBase_spec",
    "RoFiscal.Articles.Art135_150_Cas.minDueBani_exact",
    "RoFiscal.Articles.Art135_150_Cas.cliff12",
    "RoFiscal.Articles.Art135_150_Cas.cliff24",
    "RoFiscal.Articles.Art135_150_Cas.net_of_cas_drops_at_12",
    "RoFiscal.Articles.Art135_150_Cas.net_of_cas_drops_at_24",
    "RoFiscal.Articles.Art153_183_Cass.pfa_exempt_lipschitz",
    "RoFiscal.Articles.Art153_183_Cass.pfa_cliff_at_zero",
    "RoFiscal.Articles.Art153_183_Cass.pfa_capped_at_72_minimum_wage",
    "RoFiscal.Articles.Art153_183_Cass.band_spec",
    "RoFiscal.Articles.Art153_183_Cass.band_monotone",
    "RoFiscal.Articles.Art153_183_Cass.inv_cliffs_6_12_24",
    "RoFiscal.Articles.Art153_183_Cass.net_drops_at_six_exact",
    "RoFiscal.Articles.Art153_183_Cass.anaf_ex3_group_b",
    "RoFiscal.Articles.Art153_183_Cass.dividend_net_not_gross",
    "RoFiscal.Articles.Art153_183_Cass.kept_drops_at_threshold",
    "RoFiscal.Articles.Art46s1_57_Micro.boundary_consistent",
    "RoFiscal.Articles.Art46s1_57_Micro.micro_boundary_witnesses",
    "RoFiscal.Articles.Art46s1_57_Micro.linked_pfa_arithmetic_witness",
    "RoFiscal.Articles.Art68.art68_5_n_propagates_from_live_L1",
    "RoFiscal.Articles.Art58_72s1.art66_half_down_spec",
    "RoFiscal.Articles.Art58_72s1.d212_trap_vector_and_exact_rat_checks",
    "RoFiscal.Checks.citations_fresh",
    "RoFiscal.Checks.citations_fresh_catches_mutation",
]

FORBIDDEN_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}


def run_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan/bin'}:/opt/homebrew/bin:{env.get('PATH', '')}"
    return env


def list_lean_files() -> list[Path]:
    return [p for p in sorted(LEAN_DIR.rglob("*.lean")) if ".lake" not in p.parts]


def snapshot_lean_hashes(files: list[Path]) -> dict[str, str]:
    return {
        str(p.relative_to(LEAN_DIR)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in files
    }


def strip_lean_comments(src: str) -> str:
    """Strip Lean line comments (-- ...) and nested block comments (/- ... -/) while preserving line numbers and strings."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append(src[i : i + 2])
                i += 2
            elif ch == '"':
                in_str = False
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def audit_forbidden_tokens(lean_files: list[Path]) -> list[str]:
    hits: list[str] = []
    for p in lean_files:
        raw_src = p.read_text(encoding="utf-8")
        raw_lines = raw_src.splitlines()
        clean_lines = strip_lean_comments(raw_src).splitlines()
        for lineno, clean_line in enumerate(clean_lines, 1):
            if re.search(r"\b(sorry|admit|native_decide|axiom)\b", clean_line):
                raw_excerpt = raw_lines[lineno - 1].strip() if lineno - 1 < len(raw_lines) else ""
                hits.append(f"{p.relative_to(LEAN_DIR)}:{lineno}: {raw_excerpt}")
    return hits


def audit_axioms() -> dict[str, list[str]]:
    check_src = "import RoFiscal\n" + "\n".join(f"#print axioms {t}" for t in THEOREMS) + "\n"
    with tempfile.TemporaryDirectory(prefix="rofiscal_poc_axioms_") as tmpdir:
        tf_path = Path(tmpdir) / "CheckPocAxioms.lean"
        tf_path.write_text(check_src, encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", str(tf_path)],
            cwd=LEAN_DIR,
            env=run_env(),
            capture_output=True,
            text=True,
            check=True,
        )

    result: dict[str, list[str]] = {}
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", proc.stdout):
        ax = [x.strip() for x in m.group(2).split(",") if x.strip()]
        result[m.group(1)] = ax
    for m2 in re.finditer(r"'([^']+)'\s+does not depend on any axioms", proc.stdout):
        result[m2.group(1)] = []
    return result


def build_combined_cf_findings_source(cf_src: str, findings_src: str) -> str:
    """Combine Corpus/CF.lean and Findings/StructuralFindings.lean into one isolated scratch Lean file."""
    cf_body = re.sub(r"^import\s+RoFiscal\.Corpus\.Model\s*$", "", cf_src, flags=re.MULTILINE)
    findings_body = re.sub(
        r"^import\s+RoFiscal\.(Corpus\.CF|Resolve\.Resolve)\s*$",
        "",
        findings_src,
        flags=re.MULTILINE,
    )
    return (
        "import RoFiscal.Corpus.Model\n"
        "import RoFiscal.Resolve.Resolve\n\n"
        + cf_body.strip()
        + "\n\n"
        + findings_body.strip()
        + "\n"
    )


def build_combined_money_rounding_source(money_src: str, art58_src: str) -> str:
    """Combine Core/Money.lean and the Art. 64/66 rounding section of Art58_72s1.lean into one scratch file."""
    money_body = re.sub(r"^import\s+Init\.Data\.Rat\s*$", "", money_src, flags=re.MULTILINE)
    marker = "/-!\n## 10. Art. 64 & Art. 66 Exact-Rat Title IV Tax Rounding Evaluator and Proofs\n-/"
    if art58_src.count(marker) != 1:
        raise ValueError(f"Expected 1 occurrence of Art. 64/66 marker in Art58_72s1.lean, found {art58_src.count(marker)}")
    rounding_tail = marker + art58_src.split(marker, 1)[1]
    return (
        "import Init.Data.Rat\n"
        "import RoFiscal.Core.Verdict\n\n"
        + money_body.strip()
        + "\n\n"
        + "namespace RoFiscal.Articles.Art58_72s1\n\n"
        + "open RoFiscal.Core\n\n"
        + rounding_tail.strip()
        + "\n"
    )


def run_mutant_in_tmpdir(
    tmp_path: Path,
    name: str,
    rel_file: str,
    old: str,
    new: str,
    target_mod: str,
    mode: str = "single_file",
) -> dict[str, Any]:
    """Run a single statutory mutant in an isolated temporary file without ever mutating tracked .lean files."""
    fpath = LEAN_DIR / rel_file
    orig = fpath.read_text(encoding="utf-8")
    occurrences = orig.count(old)
    if occurrences != 1:
        return {
            "mutant": name,
            "target_module": target_mod,
            "killed": False,
            "exit_code": -1,
            "first_error": f"Mutant pattern occurrence mismatch in {rel_file}: expected 1, found {occurrences}",
        }

    mutated = orig.replace(old, new, 1)
    if mode == "combined_cf_findings":
        findings_orig = (LEAN_DIR / "RoFiscal/Findings/StructuralFindings.lean").read_text(encoding="utf-8")
        run_src = build_combined_cf_findings_source(mutated, findings_orig)
    elif mode == "combined_money_rounding":
        rounding_orig = (LEAN_DIR / "RoFiscal/Articles/Art58_72s1.lean").read_text(encoding="utf-8")
        run_src = build_combined_money_rounding_source(mutated, rounding_orig)
    else:
        run_src = mutated

    mut_file = tmp_path / f"{name}.lean"
    mut_file.write_text(run_src, encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", str(mut_file)],
        cwd=LEAN_DIR,
        env=run_env(),
        capture_output=True,
        text=True,
    )
    err_lines = [line.strip() for line in (proc.stdout + "\n" + proc.stderr).splitlines() if "error:" in line]
    killed = proc.returncode != 0 and len(err_lines) > 0
    return {
        "mutant": name,
        "target_module": target_mod,
        "killed": killed,
        "exit_code": proc.returncode,
        "first_error": err_lines[0] if err_lines else "",
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Non-destructive PoC audit for RoFiscal Lean 4: forbidden tokens, kernel axioms, and 4 statutory mutants."
    )
    parser.add_argument(
        "--report-out",
        type=Path,
        default=OUT_REPORT,
        help="Destination JSON report path (default: data/processed/verification_report.json).",
    )
    args = parser.parse_args()

    lean_files = list_lean_files()
    before_hashes = snapshot_lean_hashes(lean_files)

    print("1. Auditing forbidden tokens (sorry / admit / native_decide / axiom)...")
    token_hits = audit_forbidden_tokens(lean_files)
    print(f"   Forbidden token hits: {len(token_hits)}")

    print("2. Running `lake build` + independent `leanchecker RoFiscal` + `lake exe rofiscal`...")
    subprocess.run(["lake", "build"], cwd=LEAN_DIR, env=run_env(), check=True)
    lc = subprocess.run(
        ["lake", "env", "leanchecker", "RoFiscal"],
        cwd=LEAN_DIR,
        env=run_env(),
        capture_output=True,
        text=True,
    )
    leanchecker_ok = lc.returncode == 0
    print(f"   leanchecker RoFiscal exit={lc.returncode}")
    cli = subprocess.run(
        ["lake", "exe", "rofiscal"],
        cwd=LEAN_DIR,
        env=run_env(),
        capture_output=True,
        text=True,
        check=True,
    )
    cli_json = json.loads(cli.stdout)

    print(f"3. Auditing kernel axioms across all {len(THEOREMS)} theorems...")
    axioms_map = audit_axioms()
    forbidden_found = {
        t: [a for a in axs if a in FORBIDDEN_AXIOMS]
        for t, axs in axioms_map.items()
        if any(a in FORBIDDEN_AXIOMS for a in axs)
    }
    all_used_axioms = sorted({a for axs in axioms_map.values() for a in axs})
    print(f"   Theorems audited: {len(axioms_map)} / {len(THEOREMS)}")
    print(f"   Distinct axioms used across entire project: {all_used_axioms}")
    print(f"   Forbidden axioms found: {len(forbidden_found)}")

    print("4. Running 4 mandatory mutation tests in an isolated temporary directory...")
    with tempfile.TemporaryDirectory(prefix="rofiscal_poc_mutants_") as tmpdir:
        tmp_path = Path(tmpdir)

        # Positive controls for combined scratch files (unmutated MUST compile cleanly)
        cf_orig = (LEAN_DIR / "RoFiscal/Corpus/CF.lean").read_text(encoding="utf-8")
        findings_orig = (LEAN_DIR / "RoFiscal/Findings/StructuralFindings.lean").read_text(encoding="utf-8")
        m1_ctrl_file = tmp_path / "M1_control_unmutated.lean"
        m1_ctrl_file.write_text(build_combined_cf_findings_source(cf_orig, findings_orig), encoding="utf-8")
        m1_ctrl_ok = (
            subprocess.run(
                ["lake", "env", "lean", str(m1_ctrl_file)],
                cwd=LEAN_DIR,
                env=run_env(),
                capture_output=True,
                text=True,
            ).returncode
            == 0
        )

        money_orig = (LEAN_DIR / "RoFiscal/Core/Money.lean").read_text(encoding="utf-8")
        rounding_orig = (LEAN_DIR / "RoFiscal/Articles/Art58_72s1.lean").read_text(encoding="utf-8")
        m3_ctrl_file = tmp_path / "M3_control_unmutated.lean"
        m3_ctrl_file.write_text(build_combined_money_rounding_source(money_orig, rounding_orig), encoding="utf-8")
        m3_ctrl_ok = (
            subprocess.run(
                ["lake", "env", "lean", str(m3_ctrl_file)],
                cwd=LEAN_DIR,
                env=run_env(),
                capture_output=True,
                text=True,
            ).returncode
            == 0
        )
        print(f"   Combined scratch controls: M1_ctrl={m1_ctrl_ok}, M3_ctrl={m3_ctrl_ok}")

        mutants = [
            run_mutant_in_tmpdir(
                tmp_path,
                "M1_redirect_9_to_9",
                "RoFiscal/Corpus/CF.lean",
                "(mkDesig 9, mkDesig 7)",
                "(mkDesig 9, mkDesig 9)",
                "RoFiscal.Findings.StructuralFindings",
                mode="combined_cf_findings",
            ),
            run_mutant_in_tmpdir(
                tmp_path,
                "M2_cass_strict_at_six",
                "RoFiscal/Articles/Art153_183_Cass.lean",
                "if x < 6 * mw then 0",
                "if x ≤ 6 * mw then 0",
                "RoFiscal.Articles.Art153_183_Cass",
                mode="single_file",
            ),
            run_mutant_in_tmpdir(
                tmp_path,
                "M3_art66_half_up_swap",
                "RoFiscal/Core/Money.lean",
                "if 2 * rem ≤ scale then leu * 100 else (leu + 1) * 100",
                "if 2 * rem < scale then leu * 100 else (leu + 1) * 100",
                "RoFiscal.Articles.Art58_72s1",
                mode="combined_money_rounding",
            ),
            run_mutant_in_tmpdir(
                tmp_path,
                "M4_oug_amends_art97_7_hash",
                "RoFiscal/Checks.lean",
                "25987439460888703486925986375761464076709432104745446373771302181706653425230",
                "25987439460888703486925986375761464076709432104745446373771302181706653425231",
                "RoFiscal.Checks",
                mode="single_file",
            ),
        ]
    for m in mutants:
        print(f"   {m['mutant']}: killed={m['killed']} | {m['first_error'][:110]}")

    after_hashes = snapshot_lean_hashes(lean_files)
    hashes_unchanged = before_hashes == after_hashes
    print(f"   Tracked .lean files SHA-256 unchanged: {hashes_unchanged} ({len(after_hashes)} files)")

    all_passed = (
        len(token_hits) == 0
        and len(forbidden_found) == 0
        and len(axioms_map) == len(THEOREMS)
        and m1_ctrl_ok
        and m3_ctrl_ok
        and all(m["killed"] for m in mutants)
        and hashes_unchanged
        and leanchecker_ok
    )
    report = {
        "toolchain": (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "theorems_verified": len(axioms_map),
        "leanchecker_passed": leanchecker_ok,
        "forbidden_token_hits": token_hits,
        "distinct_axioms_used": all_used_axioms,
        "forbidden_axioms_found": forbidden_found,
        "theorems_axioms": axioms_map,
        "m1_unmutated_control_passed": m1_ctrl_ok,
        "m3_unmutated_control_passed": m3_ctrl_ok,
        "source_files_sha256_unchanged": hashes_unchanged,
        "mutants": mutants,
        "all_mutants_killed": all(m["killed"] for m in mutants),
        "all_passed": all_passed,
        "cli_output": cli_json,
    }
    args.report_out.parent.mkdir(parents=True, exist_ok=True)
    args.report_out.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Saved {args.report_out}. ALL CHECKS PASSED: {all_passed}")
    if not all_passed:
        sys.exit(1)


if __name__ == "__main__":
    main()
