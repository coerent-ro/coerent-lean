# ABOUTME: Independent full-estate cross-lane soundness, struct-default audit, and 60-invariant Lean 4 regression suite for RoFiscal.
# ABOUTME: Dynamically verifies all Lean files, parses public input struct defaults across 16 Gold modules, runs a compiled 60-invariant probe, and writes JSON results.

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
OUT_REPORT = ROOT / "reports" / "tier1_cross_lane_report.json"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = (
    "sorry",
    "admit",
    "native_decide",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "partial",
    "Mathlib",
)
FORBIDDEN_TOKEN_RE = re.compile(
    r"\b(" + "|".join(re.escape(tok) for tok in FORBIDDEN_TOKENS) + r")\b"
)

GOLD_STRUCT_AUDIT_MODULES = (
    "RoFiscal/Calculations/Payslip.lean",
    "RoFiscal/Articles/CapitalGains.lean",
    "RoFiscal/Articles/ProfitDeep.lean",
    "RoFiscal/Articles/TitleIIs1_Xs1.lean",
    "RoFiscal/Articles/TitleIX_Rem.lean",
    "RoFiscal/Articles/TitleVIII.lean",
    "RoFiscal/Articles/VatSpecial.lean",
    "RoFiscal/Articles/CitIntlPillar2.lean",
    "RoFiscal/OtherActs/TreatyCrossBorder.lean",
    "RoFiscal/Articles/TitleIX_Exemptions.lean",
    "RoFiscal/Procedure/Cpf_Full.lean",
    "RoFiscal/OtherActs/Compliance.lean",
    "RoFiscal/Articles/VatResidual.lean",
    "RoFiscal/Procedure/ProcSanctions.lean",
    "RoFiscal/Articles/CitResidual.lean",
    "RoFiscal/Articles/PitSscResidual.lean",
)

OUTPUT_STRUCT_SUFFIXES = (
    "Result",
    "Assessment",
    "Breakdown",
    "Quote",
    "AuditSplit",
    "AllocatedFringeItem",
    "Consequence",
    "Sanction",
    "Recovery",
)

AXIOM_DEPENDS_RE = re.compile(
    r"'([^']+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]",
    re.DOTALL,
)
AXIOM_NONE_RE = re.compile(
    r"'([^']+)'\s+does\s+not\s+depend\s+on\s+any\s+axioms",
    re.DOTALL,
)


def run_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan/bin'}:/opt/homebrew/bin:{env.get('PATH', '')}"
    return env


def git_head_sha() -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    return proc.stdout.strip() if proc.returncode == 0 else "unknown"


def list_lean_files() -> list[Path]:
    files: list[Path] = []
    for p in sorted(LEAN_DIR.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        files.append(p)
    return files


def strip_lean_comments(src: str) -> str:
    """Strip Lean line comments (-- ...) and nested block comments (/- ... -/) while preserving line count."""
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


def check_lean_hygiene(lean_files: list[Path]) -> dict[str, Any]:
    """Check 1: All .lean files under lean/ have two -- ABOUTME: header lines and zero forbidden tokens."""
    aboutme_failures: list[dict[str, Any]] = []
    forbidden_hits: list[dict[str, Any]] = []

    for p in lean_files:
        rel = str(p.relative_to(LEAN_DIR))
        raw_text = p.read_text(encoding="utf-8")
        raw_lines = raw_text.splitlines()

        has_two_aboutme = (
            len(raw_lines) >= 2
            and raw_lines[0].startswith("-- ABOUTME:")
            and len(raw_lines[0][len("-- ABOUTME:") :].strip()) > 0
            and raw_lines[1].startswith("-- ABOUTME:")
            and len(raw_lines[1][len("-- ABOUTME:") :].strip()) > 0
        )
        if not has_two_aboutme:
            aboutme_failures.append(
                {
                    "file": rel,
                    "first_two_lines": raw_lines[:2],
                }
            )

        clean_lines = strip_lean_comments(raw_text).splitlines()
        for lineno, clean_line in enumerate(clean_lines, 1):
            for m in FORBIDDEN_TOKEN_RE.finditer(clean_line):
                excerpt = raw_lines[lineno - 1].strip() if lineno - 1 < len(raw_lines) else ""
                forbidden_hits.append(
                    {
                        "file": rel,
                        "line": lineno,
                        "token": m.group(1),
                        "excerpt": excerpt[:160],
                    }
                )

    count_ok = len(lean_files) > 0
    aboutme_ok = len(aboutme_failures) == 0
    forbidden_ok = len(forbidden_hits) == 0

    return {
        "passed": count_ok and aboutme_ok and forbidden_ok,
        "actual_file_count": len(lean_files),
        "file_count_ok": count_ok,
        "aboutme_passed_count": len(lean_files) - len(aboutme_failures),
        "aboutme_failed_count": len(aboutme_failures),
        "aboutme_failures": aboutme_failures,
        "forbidden_tokens_checked": list(FORBIDDEN_TOKENS),
        "forbidden_hit_count": len(forbidden_hits),
        "forbidden_hits": forbidden_hits,
    }


def is_output_struct_name(name: str) -> bool:
    return any(name.endswith(sfx) for sfx in OUTPUT_STRUCT_SUFFIXES)


def classify_struct_default(field_type: str, default_expr: str) -> str:
    """Classify a Lean struct field default as option_none, zero_amount_or_empty_collection, or fact_asserting."""
    ft = " ".join(field_type.split())
    expr = " ".join(default_expr.split())

    if ft.startswith("Option ") and expr == "none":
        return "option_none"
    if ft.startswith("Option(") and expr == "none":
        return "option_none"

    if expr == "[]":
        return "zero_amount_or_empty_collection"
    if expr in ("0", "(0 : Rat)", "(0 : Nat)", "(0 : Int)", "⟨0, 0⟩", "{}"):
        return "zero_amount_or_empty_collection"
    if re.fullmatch(r"\{\s*paidBani\s*:=\s*0(?:\s*,\s*[A-Za-z0-9_']+\s*:=\s*none)*\s*\}", expr):
        return "zero_amount_or_empty_collection"

    return "fact_asserting"


def _split_top_level_default(rest: str) -> tuple[str, str | None]:
    """Split a field's `type := default` on the first `:=` outside nested brackets/strings."""
    depth = 0
    in_string = False
    escaped = False
    idx = 0
    length = len(rest)
    while idx < length:
        ch = rest[idx]
        if in_string:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            idx += 1
            continue
        if ch == '"':
            in_string = True
            idx += 1
            continue
        if ch in "({[⟨":
            depth += 1
            idx += 1
            continue
        if ch in ")}]⟩":
            if depth > 0:
                depth -= 1
            idx += 1
            continue
        if depth == 0 and ch == ":" and idx + 1 < length and rest[idx + 1] == "=":
            return rest[:idx].strip(), rest[idx + 2 :].strip()
        idx += 1
    return rest, None


def parse_public_input_struct_defaults(path: Path) -> dict[str, Any]:
    """Parse Lean `structure ... where` blocks (including multi-line field defaults) in a Gold module."""
    raw_text = path.read_text(encoding="utf-8")
    clean_text = strip_lean_comments(raw_text)
    clean_lines = clean_text.splitlines()

    struct_header_re = re.compile(
        r"^(?:(private|protected)\s+)?structure\s+([A-Za-z0-9_.']+)(?:\s+extends\s+[^\n]+?)?\s+where\s*$"
    )
    top_level_stop_re = re.compile(
        r"^(?:deriving\b|end\b|def\b|abbrev\b|theorem\b|lemma\b|inductive\b|structure\b|namespace\b|section\b|private\b|protected\b|open\b|instance\b|@\[)"
    )

    structs_parsed: list[dict[str, Any]] = []
    all_defaults: list[dict[str, Any]] = []
    fact_asserting_defaults: list[dict[str, Any]] = []
    option_none_defaults: list[dict[str, Any]] = []
    zero_or_empty_defaults: list[dict[str, Any]] = []

    i = 0
    n = len(clean_lines)
    while i < n:
        line = clean_lines[i]
        m = struct_header_re.match(line.strip())
        if not m or line.startswith(" ") or line.startswith("\t"):
            i += 1
            continue

        visibility = m.group(1) or "public"
        struct_name = m.group(2)
        start_line = i + 1
        i += 1

        # Collect indented body lines belonging to this structure
        body_lines: list[tuple[int, str]] = []
        while i < n:
            cur = clean_lines[i]
            stripped = cur.strip()
            if stripped == "":
                # Peek ahead: blank lines inside a struct can precede doc comments that were stripped
                j = i + 1
                while j < n and clean_lines[j].strip() == "":
                    j += 1
                if j < n and (clean_lines[j].startswith("  ") or clean_lines[j].startswith("\t")):
                    if not top_level_stop_re.match(clean_lines[j].strip()):
                        i += 1
                        continue
                break
            if not (cur.startswith(" ") or cur.startswith("\t")):
                break
            if top_level_stop_re.match(stripped):
                break
            body_lines.append((i + 1, cur))
            i += 1

        # Group multi-line field declarations using base field indentation
        fields: list[dict[str, Any]] = []
        if body_lines:
            base_indent = min(len(raw_l) - len(raw_l.lstrip(" \t")) for _, raw_l in body_lines)
            current_field_line = 0
            current_parts: list[str] = []

            def flush_field() -> None:
                if not current_parts:
                    return
                joined = " ".join(p.strip() for p in current_parts).strip()
                fm = re.match(r"^([A-Za-z0-9_']+)\s*:\s*(.+)$", joined)
                if not fm:
                    return
                fname = fm.group(1)
                rest = fm.group(2).strip()
                ftype, fdef = _split_top_level_default(rest)
                fields.append(
                    {
                        "name": fname,
                        "line": current_field_line,
                        "type": ftype,
                        "default": fdef,
                    }
                )

            for lineno, raw_l in body_lines:
                indent = len(raw_l) - len(raw_l.lstrip(" \t"))
                stripped = raw_l.strip()
                starts_new_field = (
                    indent == base_indent
                    and bool(re.match(r"^[A-Za-z0-9_']+\s*:", stripped))
                )
                if starts_new_field:
                    flush_field()
                    current_field_line = lineno
                    current_parts = [stripped]
                else:
                    current_parts.append(stripped)
            flush_field()

        is_public_input = (visibility != "private") and (not is_output_struct_name(struct_name))
        struct_entry = {
            "struct": struct_name,
            "line": start_line,
            "visibility": visibility,
            "is_public_input": is_public_input,
            "field_count": len(fields),
            "default_count": sum(1 for f in fields if f["default"] is not None),
        }
        structs_parsed.append(struct_entry)

        if is_public_input:
            for f in fields:
                if f["default"] is not None:
                    cls = classify_struct_default(f["type"], f["default"])
                    rec = {
                        "module": str(path.relative_to(LEAN_DIR)),
                        "struct": struct_name,
                        "field": f["name"],
                        "line": f["line"],
                        "type": f["type"],
                        "default": f["default"],
                        "classification": cls,
                    }
                    all_defaults.append(rec)
                    if cls == "fact_asserting":
                        fact_asserting_defaults.append(rec)
                    elif cls == "option_none":
                        option_none_defaults.append(rec)
                    else:
                        zero_or_empty_defaults.append(rec)

    return {
        "module": str(path.relative_to(LEAN_DIR)),
        "passed": len(fact_asserting_defaults) == 0,
        "total_structs": len(structs_parsed),
        "public_input_structs": sum(1 for s in structs_parsed if s["is_public_input"]),
        "total_defaults_on_public_inputs": len(all_defaults),
        "fact_asserting_count": len(fact_asserting_defaults),
        "option_none_count": len(option_none_defaults),
        "zero_amount_or_empty_collection_count": len(zero_or_empty_defaults),
        "fact_asserting_defaults": fact_asserting_defaults,
        "option_none_defaults": option_none_defaults,
        "zero_amount_or_empty_collection_defaults": zero_or_empty_defaults,
    }


def check_struct_defaults() -> dict[str, Any]:
    """Check 2: Parse public input structs across all 5 Tier 1 Gold modules + TitleVIII."""
    per_module: list[dict[str, Any]] = []
    for rel in GOLD_STRUCT_AUDIT_MODULES:
        per_module.append(parse_public_input_struct_defaults(LEAN_DIR / rel))

    total_fact_asserting = sum(m["fact_asserting_count"] for m in per_module)
    total_option_none = sum(m["option_none_count"] for m in per_module)
    total_zero_empty = sum(m["zero_amount_or_empty_collection_count"] for m in per_module)
    modules_passed = sum(1 for m in per_module if m["passed"])
    modules_failed = len(per_module) - modules_passed

    return {
        "passed": total_fact_asserting == 0,
        "modules_audited_count": len(per_module),
        "modules_passed_count": modules_passed,
        "modules_failed_count": modules_failed,
        "total_fact_asserting_defaults": total_fact_asserting,
        "total_option_none_defaults": total_option_none,
        "total_zero_amount_or_empty_collection_defaults": total_zero_empty,
        "per_module": per_module,
    }


INVARIANT_SPECS: list[dict[str, Any]] = [
    {
        "id": "inv01_payroll_mw_matches_d212_and_batchA",
        "lanes": ["Payslip", "AnnualReturn", "Corpus.BatchAProvenance"],
        "description": "Payslip 4,050/4,325 lei MW & Jan-1 selector match Corpus.BatchAProvenance & AnnualReturn Art. 135^1(3).",
        "code": """
theorem inv01_payroll_mw_matches_d212_and_batchA :
    RoFiscal.Calculations.Payslip.generalMinimumWageBani (ymd 2025 1 1) =
      some (RoFiscal.Corpus.BatchAProvenance.minimumWageHg1506_2024GrossLei * 100) ∧
    RoFiscal.Calculations.Payslip.generalMinimumWageBani (ymd 2026 6 30) =
      some (RoFiscal.Corpus.BatchAProvenance.minimumWageHg1506_2024GrossLei * 100) ∧
    RoFiscal.Calculations.Payslip.generalMinimumWageBani (ymd 2026 7 1) =
      some (RoFiscal.Corpus.BatchAProvenance.minimumWageH2GrossLei * 100) ∧
    RoFiscal.Calculations.Payslip.evalJan1MinimumWageBani 2025 =
      some (RoFiscal.Calculations.AnnualReturn.d212MinimumWageBani RoFiscal.Calculations.AnnualReturn.d212MinimumWage4050) ∧
    RoFiscal.Calculations.Payslip.evalJan1MinimumWageBani 2026 =
      some (RoFiscal.Calculations.AnnualReturn.d212MinimumWageBani { jan1Bani := 405000, midYearBani := some 432500 }) := by
  decide +kernel
""",
    },
    {
        "id": "inv02_payroll_sector_mw_and_slices_match_batchB",
        "lanes": ["Payslip", "Corpus.BatchAProvenance", "Corpus.BatchBProvenance"],
        "description": "Payslip construction/agri-food MW and 300/200 lei non-taxable slices match Corpus.BatchBProvenance.",
        "code": """
theorem inv02_payroll_sector_mw_and_slices_match_batchB :
    RoFiscal.Calculations.Payslip.sectorMinimumWageBani .construction (ymd 2025 1 1) =
      some RoFiscal.Corpus.BatchBProvenance.constructionMinimumWageBani ∧
    RoFiscal.Calculations.Payslip.sectorMinimumWageBani .agriFood (ymd 2025 1 1) =
      some RoFiscal.Corpus.BatchBProvenance.agriFoodMinimumWageBani ∧
    RoFiscal.Calculations.Payslip.sectorMinimumWageBani .agriFood (ymd 2026 7 1) =
      some (RoFiscal.Corpus.BatchAProvenance.minimumWageH2GrossLei * 100) ∧
    (RoFiscal.Calculations.Payslip.sliceWindowParams (ymd 2025 6 1)).map (fun p => (p.maxSliceBani, p.grossCapBani)) =
      some (RoFiscal.Corpus.BatchBProvenance.oug156_2024NonTaxableSliceBani, RoFiscal.Corpus.BatchBProvenance.oug156_2024GrossCapBani) ∧
    (RoFiscal.Calculations.Payslip.sliceWindowParams (ymd 2026 6 30)).map (fun p => (p.maxSliceBani, p.grossCapBani)) =
      some (RoFiscal.Corpus.BatchBProvenance.oug89_2025NonTaxableSliceH1Bani, RoFiscal.Corpus.BatchBProvenance.oug89_2025GrossCapH1Bani) ∧
    (RoFiscal.Calculations.Payslip.sliceWindowParams (ymd 2026 7 1)).map (fun p => (p.maxSliceBani, p.grossCapBani)) =
      some (RoFiscal.Corpus.BatchBProvenance.oug89_2025NonTaxableSliceH2Bani, RoFiscal.Corpus.BatchBProvenance.oug89_2025GrossCapH2Bani) := by
  decide +kernel
""",
    },
    {
        "id": "inv03_payroll_meal_voucher_caps_match_batchB",
        "lanes": ["Payslip", "Corpus.BatchBProvenance"],
        "description": "Payslip meal voucher statutory caps (40.04 -> 40.18 -> 45.00 -> 45.00 RON) match Corpus.BatchBProvenance dates and values.",
        "code": """
theorem inv03_payroll_meal_voucher_caps_match_batchB :
    RoFiscal.Calculations.Payslip.mealVoucherMaxNominalBani RoFiscal.Corpus.BatchBProvenance.mealVoucherCapOmf4679StartDay =
      some RoFiscal.Corpus.BatchBProvenance.mealVoucherCapOmf4679Bani ∧
    RoFiscal.Calculations.Payslip.mealVoucherMaxNominalBani RoFiscal.Corpus.BatchBProvenance.mealVoucherCapOmf484StartDay =
      some RoFiscal.Corpus.BatchBProvenance.mealVoucherCapOmf484Bani ∧
    RoFiscal.Calculations.Payslip.mealVoucherMaxNominalBani RoFiscal.Corpus.BatchBProvenance.mealVoucherCapLaw201StartDay =
      some RoFiscal.Corpus.BatchBProvenance.mealVoucherCapLaw201Bani ∧
    RoFiscal.Calculations.Payslip.mealVoucherMaxNominalBani RoFiscal.Corpus.BatchBProvenance.mealVoucherCapOmf1254StartDay =
      some RoFiscal.Corpus.BatchBProvenance.mealVoucherCapOmf1254Bani := by
  decide +kernel
""",
    },
    {
        "id": "inv04_payroll_social_pit_rates_match_d212_cas_cass_rounding",
        "lanes": ["Payslip", "AnnualReturn", "Art135_150_Cas", "Art153_183_Cass", "Art58_72s1"],
        "description": "CAS 25%, CASS 10%, and PIT 10% rates match across Payslip, AnnualReturn, Art135_150_Cas, Art153_183_Cass, and Art58_72s1.",
        "code": """
theorem inv04_payroll_social_pit_rates_match_d212_cas_cass_rounding :
    RoFiscal.Calculations.Payslip.casEmployeeRate.toRat = RoFiscal.Calculations.AnnualReturn.d212CasRate.toRat ∧
    RoFiscal.Calculations.Payslip.casEmployeeRate.toRat = RoFiscal.Articles.Art135_150_Cas.art135StandardCasRate.toRat ∧
    RoFiscal.Calculations.Payslip.cassEmployeeRate.toRat = RoFiscal.Calculations.AnnualReturn.d212CassRate.toRat ∧
    RoFiscal.Calculations.Payslip.cassEmployeeRate.toRat = RoFiscal.Articles.Art153_183_Cass.cassRate.toRat ∧
    RoFiscal.Calculations.Payslip.pitSalaryRate.toRat = RoFiscal.Calculations.AnnualReturn.evalD212IncomeTaxRate.toRat ∧
    RoFiscal.Calculations.Payslip.pitSalaryRate.toRat = RoFiscal.Articles.Art58_72s1.incomeTaxRate.toRat := by
  decide +kernel
""",
    },
    {
        "id": "inv05_payroll_early_education_cap_matches_profitdeep",
        "lanes": ["Payslip", "ProfitDeep"],
        "description": "1,500 lei/child/month early-education ceiling matches between Payslip Art. 76(4^1)(i) and ProfitDeep Art. 25(3)(b)(3^1).",
        "code": """
theorem inv05_payroll_early_education_cap_matches_profitdeep :
    RoFiscal.Articles.ProfitDeep.earlyEducationChildMonthCapLei * 100 = 150000 ∧
    (match RoFiscal.Calculations.Payslip.evalFringeBenefits33Cap (ymd 2026 7 15) 1500000 false false none
        [.earlyEducation [⟨1, 200000, 200000, some true⟩]] with
      | .value r => r.totalExemptExactBani == RoFiscal.Articles.ProfitDeep.earlyEducationChildMonthCapLei * 100
      | _ => false) = true ∧
    (RoFiscal.Articles.ProfitDeep.evalSocialExpenseDeduction
      { salaryExpenseFund := 100000, otherSocialExpenses := 0,
        earlyEducationPerChildMonths := [2000], privateScholarships := [] }).deductible = 1500 := by
  decide +kernel
""",
    },
    {
        "id": "inv06_payroll_filing_cadence_matches_cpfbridge_d100",
        "lanes": ["Payslip", "CpfBridge"],
        "description": "Payslip Art. 80 nominal 25th monthly/quarterly dates align with CpfBridge D100 deadlines and working-day rolls.",
        "code": """
theorem inv06_payroll_filing_cadence_matches_cpfbridge_d100 :
    RoFiscal.Calculations.Payslip.nominalPitDueDate 2026 3 false = .value (2026, 4, 25) ∧
    RoFiscal.Calculations.Payslip.nominalPitDueDate 2026 1 true = .value (2026, 4, 25) ∧
    RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd 2026 4 25) = .value (ymd 2026 4 27) ∧
    RoFiscal.Procedure.CpfBridge.d100MonthlyDueDate 2026 3 RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan = some (ymd 2026 4 27) ∧
    RoFiscal.Calculations.Payslip.nominalPitDueDate 2026 12 false = .value (2027, 1, 25) ∧
    RoFiscal.Procedure.CpfBridge.d100MonthlyDueDate 2026 12 RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan = some (ymd 2027 1 25) := by
  decide +kernel
""",
    },
    {
        "id": "inv07_capgains_pension_cass_matches_payroll_and_d212",
        "lanes": ["CapitalGains", "Payslip", "AnnualReturn"],
        "description": "CapitalGains Art. 157^6 pension CASS starts on 2025-08-01, deducts 3,000 lei a month until 2027 and 3,500 lei in 2028, and its 10% CASS rate and the dated income tax rate of Art. 101(2) match Payslip & AnnualReturn.",
        "code": """
theorem inv07_capgains_pension_cass_matches_payroll_and_d212 :
    RoFiscal.Articles.Art168.isPensionCassApplicableOn (ymd 2025 7 31) = false ∧
    RoFiscal.Articles.Art168.isPensionCassApplicableOn (ymd 2025 8 1) = true ∧
    RoFiscal.Articles.Art168.pensionCassDeductionBani (ymd 2027 12 31) = 300000 ∧
    RoFiscal.Articles.Art168.isPensionCassApplicableOn (ymd 2028 1 1) = true ∧
    RoFiscal.Articles.Art168.pensionCassDeductionBani (ymd 2028 1 1) = 350000 ∧
    RoFiscal.Articles.Art168.isPensionCassApplicableOn (ymd 2029 1 1) = false ∧
    RoFiscal.Articles.CapitalGains.pensionMonthlyCassExactBani (ymd 2026 1 15) 450000 =
      ((450000 - 300000 : Int) : Rat) * RoFiscal.Calculations.Payslip.cassEmployeeRate.toRat ∧
    RoFiscal.Articles.CapitalGains.pensionMonthlyCassExactBani (ymd 2026 1 15) 450000 =
      ((450000 - 300000 : Int) : Rat) * RoFiscal.Calculations.AnnualReturn.d212CassRate.toRat ∧
    RoFiscal.Articles.CapitalGains.pensionMonthlyCassExactBani (ymd 2028 1 15) 450000 =
      ((450000 - 350000 : Int) : Rat) * RoFiscal.Calculations.AnnualReturn.d212CassRate.toRat ∧
    RoFiscal.Core.Verdict.map (·.pitExactBani)
        (RoFiscal.Articles.CapitalGains.evalMonthlyPension (ymd 2026 1 15) 450000 false) =
      .value (((450000 - 300000 - 15000 : Int) : Rat) * RoFiscal.Calculations.AnnualReturn.evalD212IncomeTaxRate.toRat) ∧
    RoFiscal.Core.Verdict.map (·.pitExactBani)
        (RoFiscal.Articles.CapitalGains.evalMonthlyPension (ymd 2028 1 15) 450000 false) =
      .value (((450000 - 350000 - 10000 : Int) : Rat) * RoFiscal.Calculations.AnnualReturn.evalD212IncomeTaxRate.toRat) := by
  decide +kernel
""",
    },
    {
        "id": "inv08_capgains_dividend_rates_match_d212_and_titleVI",
        "lanes": ["CapitalGains", "AnnualReturn", "TitleVI"],
        "description": "Dividend WHT schedule (8% 2024 / 10% 2025 & 2025-interim / 16% 2026+) matches across CapitalGains, AnnualReturn, and TitleVI.",
        "code": """
theorem inv08_capgains_dividend_rates_match_d212_and_titleVI :
    (RoFiscal.Articles.CapitalGains.evalDividendWithholdingRate
      { distDay := ymd 2025 6 15, grossDividendBani := 1000000,
        is2024InterimProtected := false, is2025InterimProtected := false,
        paidByYearEnd := some true }).map Rate.toRat =
      (RoFiscal.Calculations.AnnualReturn.evalDividendRateForDistributedYear 2025).map Rate.toRat ∧
    RoFiscal.Articles.TitleVI.dividendDomesticRate
      { distributionDay := ymd 2025 6 15, payerFiscalYear := mkCalendarFiscalYear 2025 } =
      (RoFiscal.Calculations.AnnualReturn.evalDividendRateForDistributedYear 2025).map Rate.toRat ∧
    (RoFiscal.Articles.CapitalGains.evalDividendWithholdingRate
      { distDay := ymd 2026 3 15, grossDividendBani := 1000000,
        is2024InterimProtected := false, is2025InterimProtected := false,
        paidByYearEnd := some true }).map Rate.toRat =
      (RoFiscal.Calculations.AnnualReturn.evalDividendRateForDistributedYear 2026).map Rate.toRat ∧
    RoFiscal.Articles.TitleVI.dividendDomesticRate
      { distributionDay := ymd 2026 3 15, payerFiscalYear := mkCalendarFiscalYear 2026 } =
      (RoFiscal.Calculations.AnnualReturn.evalDividendRateForDistributedYear 2026).map Rate.toRat ∧
    (RoFiscal.Articles.CapitalGains.evalDividendWithholdingRate
      { distDay := ymd 2026 2 10, grossDividendBani := 1000000,
        is2024InterimProtected := false, is2025InterimProtected := true,
        paidByYearEnd := some true }).map Rate.toRat =
      (RoFiscal.Calculations.AnnualReturn.dividendRateForDistribution
        { grossBani := 1000000, distributedYear := 2026,
          distributingEntityFiscalYearStartYear := some 2025, isInterimDistribution := true }).map Rate.toRat ∧
    RoFiscal.Articles.TitleVI.dividendDomesticRate
      { distributionDay := ymd 2026 2 10, isInterimDistribution := true,
        interimFiscalYearStartYear := some 2025 } = .value ((10 : Rat) / 100) := by
  decide +kernel
""",
    },
    {
        "id": "inv09_capgains_dividend_net_matches_l2_dividend_and_d212",
        "lanes": ["CapitalGains", "Art94_97", "AnnualReturn"],
        "description": "Exact net 2026 dividend after 16% WHT agrees across CapitalGains, Art94_97, and AnnualReturn Bucket B.",
        "code": """
theorem inv09_capgains_dividend_net_matches_l2_dividend_and_d212 :
    (match RoFiscal.Articles.CapitalGains.evalDividend
        { distDay := ymd 2026 4 1, grossDividendBani := 10000000,
          is2024InterimProtected := false, is2025InterimProtected := false,
          paidByYearEnd := some true } with
      | .value r =>
          (Verdict.value r.netExactBani == RoFiscal.Articles.Art94_97.dividendNetExactRat 2026 10000000) &&
          (RoFiscal.Calculations.AnnualReturn.DividendDistribution.netForCassExactBani
            { grossBani := 10000000, distributedYear := 2026, paidInIncomeYear := some true } == .value r.netExactBani)
      | _ => false) = true := by
  decide +kernel
""",
    },
    {
        "id": "inv10_capgains_art66_rounding_matches_core_and_l2_rounding",
        "lanes": ["CapitalGains", "Art58_72s1", "Core.Money"],
        "description": "CapitalGains Art. 66 half-down rounding on the 12,345.00 lei trap vector matches Art58_72s1 & Core.roundArt66HalfDownRat.",
        "code": """
theorem inv10_capgains_art66_rounding_matches_core_and_l2_rounding :
    let f : RoFiscal.Articles.CapitalGains.InterestFacts :=
      { issuerPaymentDay := ymd 2026 3 1, accountCreditDay := ymd 2026 3 1,
        kind := .sightOrTermDeposit, grossInterestBani := 1234500, exemption := .none }
    (RoFiscal.Articles.CapitalGains.evalInterest f).map (·.taxArt66RoundedBani) =
      .value (roundArt66HalfDownRat (RoFiscal.Articles.Art58_72s1.incomeTaxRate.exactBani 1234500)) ∧
    (RoFiscal.Articles.CapitalGains.evalInterest f).map (·.taxArt66RoundedBani) = .value 123400 ∧
    roundHalfUpRat (RoFiscal.Articles.Art58_72s1.incomeTaxRate.exactBani 1234500) = 123500 := by
  decide +kernel
""",
    },
    {
        "id": "inv11_capgains_broker_2026_transition_and_titleIV_10pct_consistency",
        "lanes": ["CapitalGains", "AnnualReturn", "Payslip"],
        "description": "Art. 97(8^1) broker WHT transitions cleanly 1%/3% -> 3%/6% at 2026-01-01 and Title IV 10% rate matches Payroll & D212.",
        "code": """
theorem inv11_capgains_broker_2026_transition_and_titleIV_10pct_consistency :
    RoFiscal.Articles.CapitalGains.evalBrokerGainWithholding (ymd 2025 12 31) 365 100000 none = .value 1000 ∧
    RoFiscal.Articles.CapitalGains.evalBrokerGainWithholding (ymd 2025 12 31) 364 100000 none = .value 3000 ∧
    RoFiscal.Articles.CapitalGains.evalBrokerGainWithholding (ymd 2026 1 1) 365 100000 none = .value 3000 ∧
    RoFiscal.Articles.CapitalGains.evalBrokerGainWithholding (ymd 2026 1 1) 364 100000 none = .value 6000 ∧
    RoFiscal.Articles.CapitalGains.rate10Pct.toRat = RoFiscal.Calculations.AnnualReturn.evalD212IncomeTaxRate.toRat ∧
    RoFiscal.Articles.CapitalGains.rate10Pct.toRat = RoFiscal.Calculations.Payslip.pitSalaryRate.toRat := by
  decide +kernel
""",
    },
    {
        "id": "inv12_profitdeep_cit_rate_matches_titleII_III",
        "lanes": ["ProfitDeep", "TitleII_III"],
        "description": "ProfitDeep 16% CIT rate matches TitleII_III.evalArt17StandardProfitTaxRate across exit tax & general profit tax.",
        "code": """
theorem inv12_profitdeep_cit_rate_matches_titleII_III :
    RoFiscal.Articles.ProfitDeep.citRate = RoFiscal.Articles.TitleII_III.evalArt17StandardProfitTaxRate.toRat ∧
    (RoFiscal.Articles.ProfitDeep.evalExitTaxAndInstalments
      { route := .headOfficeToForeignPermanentEstablishment true .ordinary, destination := .thirdCountry,
        marketValue := 1000000, taxValue := 0, offsettableCpfArt167 := 0,
        electInstalments := false, inBankruptcyOrLiquidation := false,
        oldestArrearsInDays := 0, otherArrearsExclExitTax := 0,
        jointLiabilityArt42_sup10 := false, guaranteeProvidedWithin10Days := false }).exitTaxDue =
      1000000 * RoFiscal.Articles.TitleII_III.evalArt17StandardProfitTaxRate.toRat := by
  decide +kernel
""",
    },
    {
        "id": "inv13_profitdeep_eur_conversion_matches_batchA_and_titleII_III",
        "lanes": ["ProfitDeep", "TitleII_III", "Corpus.BatchAProvenance"],
        "description": "ProfitDeep.eurToLei on pinned BNR 2025 close (5.0985) matches the TitleII_III IMCA scope of EUR 50m for FY 2026, read from the exchange and companies parameters, and BatchA 100k EUR micro cap.",
        "code": """
theorem inv13_profitdeep_eur_conversion_matches_batchA_and_titleII_III :
    let bnr : BnrRate := ⟨RoFiscal.Corpus.BatchAProvenance.bnrPriorYearEndEurRon4, by decide⟩
    (RoFiscal.Articles.TitleII_III.evalImcaScopeTurnoverBani (mkCalendarFiscalYear 2026) none).map (·.map (fun b => (b : Rat))) =
      .value (some (RoFiscal.Articles.ProfitDeep.eurToLei 50000000 bnr * 100)) ∧
    RoFiscal.Articles.ProfitDeep.eurToLei 100000 bnr = 509850 := by
  decide +kernel
""",
    },
    {
        "id": "inv14_profitdeep_atad_1m_eur_cap_matches_titleIIs1_art45_21_2",
        "lanes": ["ProfitDeep", "TitleIIs1_Xs1", "Corpus.BatchAProvenance"],
        "description": "ProfitDeep Art. 40^2(4) EUR 1,000,000 safe harbor matches TitleIIs1_Xs1.evalArt45Para21s2AtadCapEur at pinned BNR 5.0985.",
        "code": """
theorem inv14_profitdeep_atad_1m_eur_cap_matches_titleIIs1_art45_21_2 :
    let bnr : BnrRate := ⟨RoFiscal.Corpus.BatchAProvenance.bnrPriorYearEndEurRon4, by decide⟩
    RoFiscal.Articles.TitleIIs1_Xs1.evalArt45Para21s2AtadCapEur = 1000000 ∧
    (match RoFiscal.Articles.ProfitDeep.evalAtadBorrowingCosts
        { borrower := { inConsolidatedGroup := true, enterpriseLinks := [],
                        hasPermanentEstablishment := false, isFinancialInstExemptAffilSubCap := false },
          bnrRateOpt := some bnr,
          currentEbc := ⟨0, 6000000⟩,
          accountingRev := 0, accountingExp := 6000000,
          nonTaxableRev := 0, citExpense := 0, taxDepreciation := 0 } with
      | .value r =>
          r.safeHarborDeductible ==
            RoFiscal.Articles.ProfitDeep.eurToLei (RoFiscal.Articles.TitleIIs1_Xs1.evalArt45Para21s2AtadCapEur : Rat) bnr
      | _ => false) = true ∧
    RoFiscal.Articles.TitleIIs1_Xs1.evalArt40s2CeilingRemaining 5098500 1000000 = 4098500 := by
  decide +kernel
""",
    },
    {
        "id": "inv15_profitdeep_fixed_asset_threshold_fy2026_boundary",
        "lanes": ["ProfitDeep"],
        "description": "OUG 8/2026 Art. 28(2)(b) fixed-asset threshold switches by fiscal year (FY 2025 -> 2,500 lei; FY 2026 -> 5,000 lei even on Jan 15).",
        "code": """
theorem inv15_profitdeep_fixed_asset_threshold_fy2026_boundary :
    RoFiscal.Articles.ProfitDeep.fixedAssetEntryThreshold 2025 = 2500 ∧
    RoFiscal.Articles.ProfitDeep.fixedAssetEntryThreshold 2026 = 5000 ∧
    RoFiscal.Articles.ProfitDeep.meetsFixedAssetCriteria true 3000 36 2025 = true ∧
    RoFiscal.Articles.ProfitDeep.meetsFixedAssetCriteria true 3000 36 2026 = false ∧
    RoFiscal.Articles.ProfitDeep.meetsFixedAssetCriteria true 5000 36 2026 = true := by
  decide +kernel
""",
    },
    {
        "id": "inv16_titleIIs1_art45_21_imca_exemption_matches_titleII_III",
        "lanes": ["TitleIIs1_Xs1", "TitleII_III"],
        "description": "Art. 45(21) IMCA exclusions for banks and ICAS payers in calendar FY 2026 and for a non-bank ICAS payer in modified FY Jul 2026–Jun 2027.",
        "code": """
theorem inv16_titleIIs1_art45_21_imca_exemption_matches_titleII_III :
    let mfy := mkModifiedFiscalYear 2026 7 1 2027 7 1
    RoFiscal.Articles.TitleII_III.imcaRateForFiscalYear (mkCalendarFiscalYear 2026) (ymd 2026 6 30) = some ((1 : Rat) / 200) ∧
    RoFiscal.Articles.TitleIIs1_Xs1.isExemptFromImcaArt45_21 .roCreditInstitution false (mkCalendarFiscalYear 2026) (some (ymd 2026 6 30)) = true ∧
    RoFiscal.Articles.TitleIIs1_Xs1.isExemptFromImcaArt45_21 .nonCreditInstitution true (mkCalendarFiscalYear 2026) (some (ymd 2026 6 30)) = true ∧
    RoFiscal.Articles.TitleII_III.imcaRateForFiscalYear mfy (ymd 2027 3 31) = some ((1 : Rat) / 200) ∧
    RoFiscal.Articles.TitleIIs1_Xs1.isExemptFromImcaArt45_21 .nonCreditInstitution true mfy (some (ymd 2026 9 30)) = true ∧
    RoFiscal.Articles.TitleIIs1_Xs1.isExemptFromImcaArt45_21 .nonCreditInstitution false mfy (some (ymd 2027 3 31)) = false ∧
    RoFiscal.Articles.TitleIIs1_Xs1.isExemptFromImcaArt45_21 .nonCreditInstitution true mfy (some (ymd 2027 3 31)) = true ∧
    RoFiscal.Articles.TitleIIs1_Xs1.isImcaApplicableWithTitleIIs1 false true true = false := by
  decide +kernel
""",
    },
    {
        "id": "inv17_titleIIs1_art45_23_redirection_matches_checks_corpus13",
        "lanes": ["TitleIIs1_Xs1", "Checks", "Generated.CF.All"],
        "description": "TitleIIs1_Xs1 Art. 45(23) redirection (18^3(2)->46^2(2), 18^3(9)->46^2(7)) matches live Art. 45(23) cite pinned in Checks.",
        "code": """
theorem inv17_titleIIs1_art45_23_redirection_matches_checks_corpus13 :
    RoFiscal.Articles.TitleIIs1_Xs1.redirectArt18s3InArt40s2 (mkCalendarFiscalYear 2024) 200 = none ∧
    RoFiscal.Articles.TitleIIs1_Xs1.redirectArt18s3InArt40s2 (mkCalendarFiscalYear 2025) 200 = some { art := 4602, para := 200 } ∧
    RoFiscal.Articles.TitleIIs1_Xs1.redirectArt18s3InArt40s2 (mkCalendarFiscalYear 2025) 900 = some { art := 4602, para := 700 } ∧
    RoFiscal.Checks.allRuleCitations.any (fun c => c.art == 4500 && c.para == 2300 && RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.All.corpus13 c) = true := by
  decide +kernel
""",
    },
    {
        "id": "inv18_titleIIs1_icas_guarantee_and_deadlines_match_batchA_and_cpfbridge",
        "lanes": ["TitleIIs1_Xs1", "Corpus.BatchAProvenance", "CpfBridge"],
        "description": "ICAS EUR 1M guarantee uses BatchA BNR rate; ICAS Q4 & Title X^1 May 30 deadlines match CpfBridge working-day & holiday rolls.",
        "code": """
theorem inv18_titleIIs1_icas_guarantee_and_deadlines_match_batchA_and_cpfbridge :
    RoFiscal.Articles.TitleIIs1_Xs1.evalIcasGuaranteeBaniVerdict
      (some ⟨RoFiscal.Corpus.BatchAProvenance.bnrPriorYearEndEurRon4, by decide⟩) = .value 509850000 ∧
    RoFiscal.Articles.TitleIIs1_Xs1.icasEffectiveDeadline .general (mkCalendarFiscalYear 2026) .q4 =
      RoFiscal.Procedure.CpfBridge.d101DueDateVerdict 2026 true ∧
    RoFiscal.Articles.TitleIIs1_Xs1.icasEffectiveDeadline .general (mkCalendarFiscalYear 2026) .q4 =
      .value (ymd 2027 6 25) ∧
    RoFiscal.Articles.TitleIIs1_Xs1.evalLocalAuthorityNoticeEffectiveDeadline 2026 =
      RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd 2026 5 30) ∧
    RoFiscal.Articles.TitleIIs1_Xs1.evalLocalAuthorityNoticeEffectiveDeadline 2026 =
      .value (ymd 2026 6 2) := by
  decide +kernel
""",
    },
    {
        "id": "inv19_titleXs1_luxury_building_rate_and_art457_notice_gate",
        "lanes": ["TitleIIs1_Xs1", "TitleIX_X"],
        "description": "Title X^1 building tax bridges Art. 457 taxable value > 2.5M lei, blocks without local-authority notice, and applies 0.3% (2025) -> 0.9% (2026).",
        "code": """
theorem inv19_titleXs1_luxury_building_rate_and_art457_notice_gate :
    let bNoNotice := RoFiscal.Articles.TitleIIs1_Xs1.evalSoleOwnedBuilding .individual true true true 300000000 none
    let bWithNotice := RoFiscal.Articles.TitleIIs1_Xs1.evalSoleOwnedBuilding .individual true true true 300000000 (some 300000000)
    RoFiscal.Articles.TitleIIs1_Xs1.evalBuildingSpecialTax 2026 bNoNotice =
      .blocked (.missing [.transitionalAct 50002]) ∧
    RoFiscal.Articles.TitleIIs1_Xs1.evalBuildingSpecialTax 2025 bWithNotice = .value (150000 : Rat) ∧
    RoFiscal.Articles.TitleIIs1_Xs1.evalBuildingSpecialTax 2026 bWithNotice = .value (450000 : Rat) ∧
    RoFiscal.Articles.TitleIIs1_Xs1.evalBuildingSpecialTax 2023 bWithNotice = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel
""",
    },
    {
        "id": "inv20_titleIX_rem_cpc181_deadlines_match_cpfbridge_holidays",
        "lanes": ["TitleIX_Rem", "CpfBridge"],
        "description": "TitleIX_Rem CPC Art. 181(1)(2) free-day & monthly deadlines match CpfBridge working-day & 2026 holiday rolls (e.g. Rusalii/Jun 1).",
        "code": """
theorem inv20_titleIX_rem_cpc181_deadlines_match_cpfbridge_holidays :
    RoFiscal.Articles.TitleIX_Rem.evalDisplayDeclarationDeadline (ymd 2026 3 2) =
      RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd 2026 3 2 + 31) ∧
    RoFiscal.Articles.TitleIX_Rem.evalDisplayDeclarationDeadline (ymd 2026 3 2) = .value (ymd 2026 4 2) ∧
    RoFiscal.Articles.TitleIX_Rem.freeDaysDeadline (ymd 2026 3 2) 15 = .value (ymd 2026 3 18) ∧
    RoFiscal.Articles.TitleIX_Rem.evalArt474_15DayInclusiveDeadline (ymd 2026 3 2) = .value (ymd 2026 3 17) ∧
    RoFiscal.Articles.TitleIX_Rem.evalDisplayDeclarationDeadline (ymd 2026 4 30) =
      RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd 2026 5 31) ∧
    RoFiscal.Articles.TitleIX_Rem.evalDisplayDeclarationDeadline (ymd 2026 4 30) = .value (ymd 2026 6 2) ∧
    RoFiscal.Articles.TitleIX_Rem.evalAdvertisingServicesDeadline 2026 4 =
      RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd 2026 5 10) ∧
    RoFiscal.Articles.TitleIX_Rem.evalAdvertisingServicesDeadline 2026 4 = .value (ymd 2026 5 11) := by
  decide +kernel
""",
    },
    {
        "id": "inv21_titleIX_rem_rounding_and_schedule_match_titleIX_X",
        "lanes": ["TitleIX_Rem", "TitleIX_X", "CpfBridge"],
        "description": "TitleIX_Rem HG 1/2016 half-up rounding, 50-lei schedule split, and Art. 489 (+50% -> +100%) align with TitleIX_X.",
        "code": """
theorem inv21_titleIX_rem_rounding_and_schedule_match_titleIX_X :
    RoFiscal.Articles.TitleIX_Rem.roundHalfUpLei (504 / 10) = RoFiscal.Articles.TitleIX_X.roundHalfUpLei (504 / 10) ∧
    RoFiscal.Articles.TitleIX_Rem.roundHalfUpLei (505 / 10) = RoFiscal.Articles.TitleIX_X.roundHalfUpLei (505 / 10) ∧
    RoFiscal.Articles.TitleIX_Rem.roundHalfUpLei (-505 / 10) = RoFiscal.Articles.TitleIX_X.roundHalfUpLei (-505 / 10) ∧
    RoFiscal.Articles.TitleIX_Rem.buildDisplayPaymentSchedule 2026 (504 / 10) =
      .value (.singlePayment 50 (ymd 2026 3 31)) ∧
    RoFiscal.Articles.TitleIX_Rem.buildDisplayPaymentSchedule 2026 (505 / 10) =
      .value (.twoWholeLeiInstalments 26 25 (ymd 2026 3 31) (ymd 2026 9 30)) ∧
    RoFiscal.Articles.TitleIX_Rem.art489MaxQuotaForYear 2025 = .value ((1 : Rat) / 2) ∧
    RoFiscal.Articles.TitleIX_Rem.art489MaxQuotaForYear 2026 = .value 1 := by
  decide +kernel
""",
    },
    {
        "id": "inv22_titleVIII_ins2026_matches_batchB_provenance",
        "lanes": ["TitleVIII", "Corpus.BatchBProvenance"],
        "description": "TitleVIII.insCpiEvidence (1.6202) matches Corpus.BatchBProvenance.insCpiFactorBps (16202 bps) and rejects contradictory CPI evidence.",
        "code": """
theorem inv22_titleVIII_ins2026_matches_batchB_provenance :
    RoFiscal.Articles.TitleVIII.insCpiEvidence.comparisonSeptemberYear = 2025 ∧
    RoFiscal.Articles.TitleVIII.insCpiEvidence.factor =
      (RoFiscal.Corpus.BatchBProvenance.insCpiFactorBps : Rat) / 10000 ∧
    RoFiscal.Articles.TitleVIII.insCpiEvidence.factor = (16202 : Rat) / 10000 ∧
    RoFiscal.Articles.TitleVIII.evalCpiIndexation 100 none ⟨2026, 3, 1⟩ = .value ((16202 : Rat) / 100) ∧
    RoFiscal.Articles.TitleVIII.evalCpiIndexation 100 (some ⟨2025, 1⟩) ⟨2026, 3, 1⟩ =
      .blocked (.conflict 3421 3423) := by
  decide +kernel
""",
    },
    {
        "id": "inv23_titleVIII_excise_rates_and_crisis_dates_match_batchB",
        "lanes": ["TitleVIII", "Corpus.BatchBProvenance"],
        "description": "TitleVIII OMF 377/2026 cigarette specific rate (584.025), Annex 2 Row 7 chewing tobacco, and Legea 162/HG 937 crisis windows match Corpus.BatchBProvenance.",
        "code": """
theorem inv23_titleVIII_excise_rates_and_crisis_dates_match_batchB :
    (match RoFiscal.Articles.TitleVIII.evalCigaretteExcise ⟨2026, 4, 1⟩ .exitFromSuspension
        { physicalPacks := 50, rollsPerPack := 20, rollLengthMmExclFilter := some 80,
          declaredRetailPricePerPack := some 50,
          isConfiscatedUnknownRsp := false, isNonTobaccoMedical := false,
          isScientificQualityTest := false } with
      | .value br => br.specificLei == (RoFiscal.Corpus.BatchBProvenance.omf377SpecificCigaretteMilliLei : Rat) / 1000
      | _ => false) = true ∧
    RoFiscal.Articles.TitleVIII.nonHarmonizedUnitRate (ymd 2025 12 15) .chewingOrNasalTobaccoCn2403_99_10_00 none =
      .value ((RoFiscal.Corpus.BatchBProvenance.annex2Row7ChewingPriorBani : Rat) / 100) ∧
    RoFiscal.Articles.TitleVIII.nonHarmonizedUnitRate (ymd 2026 4 1) .chewingOrNasalTobaccoCn2403_99_10_00 none =
      .value ((RoFiscal.Corpus.BatchBProvenance.annex2Row7ChewingCurrentBani : Rat) / 100) ∧
    (RoFiscal.Articles.TitleVIII.publishedMfDieselSegmentOpt RoFiscal.Corpus.BatchBProvenance.law162FirstSegmentDay).isSome = true ∧
    (RoFiscal.Articles.TitleVIII.publishedMfDieselSegmentOpt RoFiscal.Corpus.BatchBProvenance.hg937ExtendedEndDay).isNone = true := by
  decide +kernel
""",
    },
    {
        "id": "inv24_titleVIII_deadlines_match_cpfbridge_and_titleIX_rem_cpc181",
        "lanes": ["TitleVIII", "TitleIX_Rem", "CpfBridge"],
        "description": "TitleVIII Art. 345 25th/Dec-21 pullback & 5-clear-day deadlines match CpfBridge and TitleIX_Rem.freeDaysDeadline.",
        "code": """
theorem inv24_titleVIII_deadlines_match_cpfbridge_and_titleIX_rem_cpc181 :
    RoFiscal.Articles.TitleVIII.following25WorkingDay 2026 11 =
      RoFiscal.Procedure.CpfBridge.evalPrevWorkingDayVerdict (ymd 2026 12 21) ∧
    RoFiscal.Articles.TitleVIII.following25WorkingDay 2026 12 =
      RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd 2027 1 25) ∧
    RoFiscal.Articles.TitleVIII.fiveClearDaysDeadline (ymd 2026 3 2) =
      RoFiscal.Articles.TitleIX_Rem.freeDaysDeadline (ymd 2026 3 2) 5 ∧
    RoFiscal.Articles.TitleVIII.fiveClearDaysDeadline (ymd 2026 3 2) = .value (ymd 2026 3 9) ∧
    RoFiscal.Articles.TitleVIII.fiveClearDaysDeadline (ymd 2026 12 19) =
      RoFiscal.Procedure.CpfBridge.evalPrevWorkingDayVerdict (ymd 2026 12 21) := by
  decide +kernel
""",
    },
    {
        "id": "inv25_checks_tier1_full_estate_1223_cites_and_provenance_counts",
        "lanes": ["Checks", "Corpus.BatchAProvenance", "Corpus.BatchBProvenance", "CpfBridge"],
        "description": "Checks.distinctActiveCiteKeysTier1Full.length = 1223 (all 13/13 titles incl. Title XI Arts. 501–503), All13 = 670, BatchA/B pin counts match, and 2025/2027 holidays = 17 (2026 = 16 distinct dates due to Jun 1 Rusalii/Children's Day overlap).",
        "code": """
theorem inv25_checks_tier1_full_estate_1223_cites_and_provenance_counts :
    RoFiscal.Checks.distinctActiveCiteKeysTier1Full.length = 1223 ∧
    RoFiscal.Checks.distinctActiveCiteKeysAll13.length = 670 ∧
    RoFiscal.Checks.distinctActiveCiteKeys.length = 139 ∧
    RoFiscal.Corpus.BatchAProvenance.batchAActPins.length = 14 ∧
    RoFiscal.Corpus.BatchAProvenance.fxOfficialFeedPins.length = 4 ∧
    RoFiscal.Corpus.BatchBProvenance.batchBActPins.length = 19 ∧
    RoFiscal.Corpus.BatchBProvenance.title8AnnexPins.length = 2 ∧
    RoFiscal.Corpus.BatchBProvenance.batchBAllPinHexDigests.length = 43 ∧
    RoFiscal.Procedure.CpfBridge.roHolidaysYear1.length = RoFiscal.Corpus.BatchAProvenance.art139StatutoryHolidayCount ∧
    RoFiscal.Procedure.CpfBridge.roHolidaysYear3.length = RoFiscal.Corpus.BatchAProvenance.art139StatutoryHolidayCount ∧
    RoFiscal.Procedure.CpfBridge.roHolidaysYear2.length = 16 := by
  refine ⟨
    RoFiscal.Checks.citations_fresh_extended_estate.2.2.2.2.2.2.2.2.1,
    RoFiscal.Checks.citations_fresh_all_13_titles.2.2.2.2.1,
    RoFiscal.Checks.citations_fresh_full_estate.2.2.2.2.1,
    RoFiscal.Corpus.BatchAProvenance.batchAActPins_count,
    RoFiscal.Corpus.BatchAProvenance.fxOfficialFeedPins_count,
    RoFiscal.Corpus.BatchBProvenance.batchBActPins_count,
    RoFiscal.Corpus.BatchBProvenance.title8AnnexPins_count,
    RoFiscal.Corpus.BatchBProvenance.batchB_all_pin_digests_distinct.1,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩
""",
    },
    {
        "id": "inv26_vat_special_art305_deminimis_matches_titleVII",
        "lanes": ["VatSpecial", "TitleVII"],
        "description": "VatSpecial Art. 305(9) pre-Jul-2024 1,000 lei de minimis repeal date & threshold match TitleVII.",
        "code": """
theorem inv26_vat_special_art305_deminimis_matches_titleVII :
    RoFiscal.Articles.VatSpecial.art305DeMinimisRepealDay =
      RoFiscal.Articles.TitleVII.art305DeMinimisRepealDay ∧
    RoFiscal.Articles.VatSpecial.art305DeMinimisRepealDay = ymd 2024 7 1 ∧
    RoFiscal.Articles.VatSpecial.art305FormerDeMinimisExactBani =
      RoFiscal.Articles.TitleVII.art305FormerDeMinimisExactBani ∧
    RoFiscal.Articles.VatSpecial.art305FormerDeMinimisExactBani = 100000 := by
  decide +kernel
""",
    },
    {
        "id": "inv27_vat_special_rates_match_vat_directive_bridge",
        "lanes": ["VatSpecial", "VatDirectiveBridge"],
        "description": "VatSpecial standard VAT rate transition (19% -> 21% at 2025-08-01) and pre-2025 lower bound match VatDirectiveBridge.",
        "code": """
theorem inv27_vat_special_rates_match_vat_directive_bridge :
    RoFiscal.Articles.VatSpecial.evalStandardVatRatePct (ymd 2025 7 31) = .value 19 ∧
    RoFiscal.OtherActs.VatDirectiveBridge.vatRateOn .standard (ymd 2025 7 31) = some { num := 19, den := 100, den_pos := by omega } ∧
    RoFiscal.Articles.VatSpecial.evalStandardVatRatePct (ymd 2025 8 1) = .value 21 ∧
    RoFiscal.OtherActs.VatDirectiveBridge.vatRateOn .standard (ymd 2025 8 1) = some { num := 21, den := 100, den_pos := by omega } ∧
    RoFiscal.OtherActs.VatDirectiveBridge.vatRateOn .standard (ymd 2024 12 31) = none ∧
    RoFiscal.Articles.VatSpecial.vatRateMinValidDay = ymd 2025 1 1 := by
  decide +kernel
""",
    },
    {
        "id": "inv28_vat_special_ica_threshold_matches_vat_residual",
        "lanes": ["VatSpecial", "VatResidual"],
        "description": "Art. 268(4) / Art. 315^1 34,000 lei (EUR 10,000) ICA threshold matches across VatSpecial and VatResidual.",
        "code": """
theorem inv28_vat_special_ica_threshold_matches_vat_residual :
    RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani = RoFiscal.Articles.VatResidual.icaCeilingBani ∧
    RoFiscal.Articles.VatSpecial.farmerIcaThresholdRoBani = 3400000 ∧
    RoFiscal.Articles.VatSpecial.evalFarmerIcaThresholdEurCents = RoFiscal.Articles.VatResidual.evalIcaCeilingEUR * 100 := by
  decide +kernel
""",
    },
    {
        "id": "inv29_vat_residual_ro_sme_395k_matches_vat_directive_bridge",
        "lanes": ["VatResidual", "VatDirectiveBridge", "TitleVII"],
        "description": "Art. 310(1) 395,000 lei Romanian VAT SME ceiling matches across VatResidual and VatDirectiveBridge (strictly above legacy 300k in TitleVII).",
        "code": """
theorem inv29_vat_residual_ro_sme_395k_matches_vat_directive_bridge :
    RoFiscal.Articles.VatResidual.roSmallEnterpriseCeilingBani = RoFiscal.OtherActs.VatDirectiveBridge.roSmallEnterpriseThresholdRon * 100 ∧
    RoFiscal.Articles.VatResidual.roSmallEnterpriseCeilingBani = 39500000 ∧
    RoFiscal.Articles.TitleVII.roSmallEnterpriseFormer300kThresholdBani < RoFiscal.Articles.VatResidual.roSmallEnterpriseCeilingBani := by
  decide +kernel
""",
    },
    {
        "id": "inv30_vat_residual_snapshot_shas_match_cf_all_and_hg111",
        "lanes": ["VatResidual", "Generated.CF.All", "Examples.Hg111Examples"],
        "description": "VatResidual pinned raw HTML SHA-256 digests match Generated.CF.All.rawHtmlSha256 and Hg111Examples.hg1MethodologicalNormsRawSha256 bit-for-bit.",
        "code": """
theorem inv30_vat_residual_snapshot_shas_match_cf_all_and_hg111 :
    RoFiscal.Articles.VatResidual.fiscalSnapshotSha = RoFiscal.Generated.CF.All.rawHtmlSha256 ∧
    RoFiscal.Articles.VatResidual.methodologicalNormsSnapshotSha = RoFiscal.Examples.Hg111Examples.hg1MethodologicalNormsRawSha256 := by
  decide +kernel
""",
    },
    {
        "id": "inv31_cit_16pct_four_way_agreement",
        "lanes": ["CitIntlPillar2", "TitleII_III", "ProfitDeep", "CitResidual"],
        "description": "Art. 17 16% CIT statutory rate agrees across CitIntlPillar2, TitleII_III, ProfitDeep, and CitResidual.",
        "code": """
theorem inv31_cit_16pct_four_way_agreement :
    RoFiscal.Articles.CitIntlPillar2.citRate16Rat = RoFiscal.Articles.TitleII_III.evalArt17StandardProfitTaxRate.toRat ∧
    RoFiscal.Articles.CitIntlPillar2.citRate16Rat = RoFiscal.Articles.ProfitDeep.citRate ∧
    RoFiscal.Articles.CitIntlPillar2.citRate16Rat = RoFiscal.Articles.CitResidual.citRate16 ∧
    RoFiscal.Articles.CitResidual.citRate16 = (16 : Rat) / 100 := by
  decide +kernel
""",
    },
    {
        "id": "inv32_cit_intl_pillar2_matches_batchC_provenance",
        "lanes": ["CitIntlPillar2", "Corpus.BatchCProvenance"],
        "description": "CitIntlPillar2 Pillar 2 15% minimum ETR and Legea 431/2023 raw/key-extract SHA-256 digests match Corpus.BatchCProvenance.",
        "code": """
theorem inv32_cit_intl_pillar2_matches_batchC_provenance :
    RoFiscal.Articles.CitIntlPillar2.pillar2MinEtrRat = (RoFiscal.Corpus.BatchCProvenance.pillar2MinEtrPct : Rat) / 100 ∧
    RoFiscal.Corpus.BatchCProvenance.pillar2ThresholdEur = 750000000 ∧
    (RoFiscal.Corpus.BatchCProvenance.batchCLawPins.find? (fun p => p.actId == "legea_431_2023_pillar2")).map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (RoFiscal.Articles.CitIntlPillar2.pillar2LawRawSha256, RoFiscal.Articles.CitIntlPillar2.pillar2LawKeyExtractSha256) := by
  decide +kernel
""",
    },
    {
        "id": "inv33_cit_intl_loss_recovery_70pct_matches_cit_residual",
        "lanes": ["CitIntlPillar2", "CitResidual"],
        "description": "Art. 31 FIFO on 2026 profit 105 absorbs 40 from 2021 and 33.5 from 2024 in both lanes, leaving 16.5 from 2024.",
        "code": """
theorem inv33_cit_intl_loss_recovery_70pct_matches_cit_residual :
    let balances : List (Nat × Rat) := [(2021, 40), (2024, 50)]
    RoFiscal.Articles.CitIntlPillar2.recoverLosses 2026 105 (balances.map fun v => ⟨v.1, v.2⟩) =
      .value ⟨(147 : Rat) / 2, [⟨2024, (33 : Rat) / 2⟩]⟩ ∧
    RoFiscal.Articles.CitIntlPillar2.recoverLosses 2026 105 (balances.reverse.map fun v => ⟨v.1, v.2⟩) =
      .value ⟨(147 : Rat) / 2, [⟨2024, (33 : Rat) / 2⟩]⟩ ∧
    (147 : Rat) / 2 = 105 * (7 / 10) ∧
    RoFiscal.Articles.CitResidual.evalArt31LossRecovery 2026 105 (balances.map fun v => ⟨v.1, v.2⟩) =
      .value ((147 : Rat) / 2, [⟨2021, 0⟩, ⟨2024, (33 : Rat) / 2⟩]) := by
  decide +kernel
""",
    },
    {
        "id": "inv34_dtt_domestic_dividend_wht_matches_titleVI",
        "lanes": ["TreatyCrossBorder", "TitleVI"],
        "description": "TreatyCrossBorder domestic dividend WHT bps matches TitleVI across 2024 (before coverage), 2025 (10%), 2026 (16%), and 2025-interim (10%).",
        "code": """
theorem inv34_dtt_domestic_dividend_wht_matches_titleVI :
    let dt24 : RoFiscal.Articles.TitleVI.DividendTiming := { distributionDay := ymd 2024 6 1, payerFiscalYear := mkCalendarFiscalYear 2024 }
    let dt25 : RoFiscal.Articles.TitleVI.DividendTiming := { distributionDay := ymd 2025 6 1, payerFiscalYear := mkCalendarFiscalYear 2025 }
    let dt26 : RoFiscal.Articles.TitleVI.DividendTiming := { distributionDay := ymd 2026 6 1, payerFiscalYear := mkCalendarFiscalYear 2026 }
    let dtInt : RoFiscal.Articles.TitleVI.DividendTiming := { distributionDay := ymd 2026 2 10, isInterimDistribution := true, interimFiscalYearStartYear := some 2025 }
    RoFiscal.OtherActs.TreatyCrossBorder.dividendDomesticBps dt24 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    RoFiscal.Articles.TitleVI.dividendDomesticRate dt24 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    RoFiscal.OtherActs.TreatyCrossBorder.dividendDomesticBps dt25 = .value 1000 ∧
    RoFiscal.Articles.TitleVI.dividendDomesticRate dt25 = .value ((10 : Rat) / 100) ∧
    RoFiscal.OtherActs.TreatyCrossBorder.dividendDomesticBps dt26 = .value 1600 ∧
    RoFiscal.Articles.TitleVI.dividendDomesticRate dt26 = .value ((16 : Rat) / 100) ∧
    RoFiscal.OtherActs.TreatyCrossBorder.dividendDomesticBps dtInt = .value 1000 ∧
    RoFiscal.Articles.TitleVI.dividendDomesticRate dtInt = .value ((10 : Rat) / 100) := by
  decide +kernel
""",
    },
    {
        "id": "inv35_dtt_90_treaty_registry_matches_batchC_provenance",
        "lanes": ["TreatyCrossBorder", "Corpus.BatchCProvenance"],
        "description": "TreatyCrossBorder 90-treaty ANAF registry partition (88 active + 2 suspended RU/BY) matches Corpus.BatchCProvenance scalars.",
        "code": """
theorem inv35_dtt_90_treaty_registry_matches_batchC_provenance :
    RoFiscal.OtherActs.TreatyCrossBorder.treatyRegistry.length = RoFiscal.Corpus.BatchCProvenance.treatyTotalCount ∧
    (RoFiscal.OtherActs.TreatyCrossBorder.treatyRegistry.filter RoFiscal.OtherActs.TreatyCrossBorder.TreatyEntry.isActive).length =
      RoFiscal.Corpus.BatchCProvenance.treatyActiveCount ∧
    (RoFiscal.OtherActs.TreatyCrossBorder.treatyRegistry.filter RoFiscal.OtherActs.TreatyCrossBorder.TreatyEntry.isSuspended).length =
      RoFiscal.Corpus.BatchCProvenance.treatySuspendedCount ∧
    RoFiscal.OtherActs.TreatyCrossBorder.evalRuSuspensionDay = ymd 2024 10 14 ∧
    RoFiscal.OtherActs.TreatyCrossBorder.evalBySuspensionDay = ymd 2024 11 12 := by
  decide +kernel
""",
    },
    {
        "id": "inv36_dtt_dividend_rate_matches_cit_residual_and_capgains",
        "lanes": ["TreatyCrossBorder", "CitResidual", "CapitalGains"],
        "description": "2026 16% dividend WHT & 2025-interim 10% protection agree across TreatyCrossBorder, CitResidual, and CapitalGains.",
        "code": """
theorem inv36_dtt_dividend_rate_matches_cit_residual_and_capgains :
    RoFiscal.OtherActs.TreatyCrossBorder.bps1600 = 1600 ∧
    RoFiscal.Articles.CitResidual.evalDividendWithholdingRatePct 2026 none = .value 16 ∧
    RoFiscal.Articles.CitResidual.evalDividendWithholdingRatePct 2026 (some 2025) = .value 10 ∧
    (RoFiscal.Articles.CapitalGains.evalDividendWithholdingRate
      { distDay := ymd 2026 3 1, grossDividendBani := 100000,
        is2024InterimProtected := false, is2025InterimProtected := false,
        paidByYearEnd := some true }).map Rate.toRat =
      .value ((16 : Rat) / 100) ∧
    (RoFiscal.Articles.CapitalGains.evalDividendWithholdingRate
      { distDay := ymd 2026 3 1, grossDividendBani := 100000,
        is2024InterimProtected := false, is2025InterimProtected := true,
        paidByYearEnd := some true }).map Rate.toRat =
      .value ((10 : Rat) / 100) := by
  decide +kernel
""",
    },
    {
        "id": "inv37_titleIX_exemptions_vs_rem_33_of_33_permit_agreement",
        "lanes": ["TitleIX_Exemptions", "TitleIX_Rem"],
        "description": "TitleIX_Exemptions and TitleIX_Rem agree 33/33 across all 11 Art. 476(1)(a)-(k) mandatory permit grounds × 3 document classes (urbanismCert, buildingPermit, other).",
        "code": """
theorem inv37_titleIX_exemptions_vs_rem_33_of_33_permit_agreement :
    let groundPairs : List (RoFiscal.Articles.TitleIX_Exemptions.PermitMandatory476_1 × RoFiscal.Articles.TitleIX_Rem.MandatoryExemptionArt476) := [
      (.a_warVeteransWidows, .warVeteranOrWidowArt476_1_a),
      (.b_persecutedDL118_Og105, .persecutedDL118OrOg105Art476_1_b),
      (.c_religiousWorshipOrAnnex, .placeOfWorshipOrAnnexArt476_1_c),
      (.d_statePublicDomainTransportInfra, .statePublicTransportInfraArt476_1_d),
      (.e_publicInterestWorks, .publicInterestWorksArt476_1_e),
      (.f_publicInstitutionBeneficiary, .publicInstitutionBeneficiaryArt476_1_f),
      (.g_concessionMotorwayOrRailway, .concessionMotorwayOrRailwayArt476_1_g),
      (.h_educationOrYouthSportsInstitution, .educationOrYouthSportsUnitArt476_1_h),
      (.i_testamentaryFoundation, .testamentaryCulturalFoundationArt476_1_i),
      (.j_soleActivitySocialServicesOrg, .freeSocialServicesNgoArt476_1_j),
      (.k_naturalCalamity, .naturalDisasterArt476_1_k)
    ]
    let docPairs : List (RoFiscal.Articles.TitleIX_Exemptions.PermitDocKind476 × RoFiscal.Articles.TitleIX_Rem.ChapterVDocument) := [
      (.urbanismCertificate, .urbanismCert),
      (.buildingPermit, .buildingPermit),
      (.otherCertificateOpinionOrAuth, .sanitaryPermit)
    ]
    groundPairs.length * docPairs.length = 33 ∧
    groundPairs.all (fun (gEx, gRem) =>
      docPairs.all (fun (dEx, dRem) =>
        let exRes := RoFiscal.Articles.TitleIX_Exemptions.evalPermitMandatory476_1 (some dEx) gEx (some true)
        let remCovers := gRem.covers dRem
        exRes == .value (if remCovers then 0 else 1))) = true := by
  decide +kernel
""",
    },
    {
        "id": "inv38_titleIX_exemptions_art489_caps_match_titleIX_rem",
        "lanes": ["TitleIX_Exemptions", "TitleIX_Rem"],
        "description": "Art. 489 local-tax surcharge cap transition (+50% in 2025 -> +100% in 2026) agrees between TitleIX_Exemptions and TitleIX_Rem.",
        "code": """
theorem inv38_titleIX_exemptions_art489_caps_match_titleIX_rem :
    RoFiscal.Articles.TitleIX_Rem.art489MaxQuotaForYear 2025 = .value (1 / 2) ∧
    RoFiscal.Articles.TitleIX_Rem.art489MaxQuotaForYear 2026 = .value 1 ∧
    RoFiscal.Articles.TitleIX_Exemptions.evalArt489SurchargedTax 2025 1000 false true true (1 / 2) .none 0 = .value 1500 ∧
    RoFiscal.Articles.TitleIX_Exemptions.evalArt489SurchargedTax 2025 1000 false true true (60 / 100) .none 0 = .blocked (.conflict 4891 4892) ∧
    RoFiscal.Articles.TitleIX_Exemptions.evalArt489SurchargedTax 2026 1000 false true true 1 .none 0 = .value 2000 := by
  decide +kernel
""",
    },
    {
        "id": "inv39_titleIX_exemptions_2026_anchors_and_96_letters",
        "lanes": ["TitleIX_Exemptions", "TitleIX_X"],
        "description": "TitleIX_Exemptions covers all 96 active statutory letters, Art. 457 aged building bounds (0.75 / 0.85 / 1), and Art. 470 electric 40 lei.",
        "code": """
theorem inv39_titleIX_exemptions_2026_anchors_and_96_letters :
    RoFiscal.Articles.TitleIX_Exemptions.allActiveLetters96.length = 96 ∧
    RoFiscal.Articles.TitleIX_Exemptions.evalAgedBuildingMultiplier457 2026 1920 [] = .value (3 / 4) ∧
    RoFiscal.Articles.TitleIX_Exemptions.evalAgedBuildingMultiplier457 2026 1970 [] = .value (85 / 100) ∧
    RoFiscal.Articles.TitleIX_Exemptions.evalAgedBuildingMultiplier457 2026 2000 [] = .value 1 ∧
    RoFiscal.Articles.TitleIX_Exemptions.evalArt470VehicleTaxBeforeRelief .electric 0 none = .value 40 := by
  decide +kernel
""",
    },
    {
        "id": "inv40_cpf_full_interest_rates_match_cpfbridge_and_proc_sanctions",
        "lanes": ["Cpf_Full", "CpfBridge", "ProcSanctions"],
        "description": "CPF Art. 174 0.02%/day central interest agrees 3-way across Cpf_Full, CpfBridge, and ProcSanctions; Art. 197 preferential 0.015%/day = 3/4.",
        "code": """
theorem inv40_cpf_full_interest_rates_match_cpfbridge_and_proc_sanctions :
    RoFiscal.Procedure.Cpf_Full.classicStandardDailyRate.toRat = RoFiscal.Procedure.CpfBridge.evalArt174DailyRate.toRat ∧
    RoFiscal.Procedure.Cpf_Full.classicStandardDailyRate.toRat = RoFiscal.Procedure.ProcSanctions.cpfCentralInterestRate.toRat ∧
    RoFiscal.Procedure.Cpf_Full.classicPreferentialDailyRate.toRat * 4 =
      RoFiscal.Procedure.Cpf_Full.classicStandardDailyRate.toRat * 3 := by
  decide +kernel
""",
    },
    {
        "id": "inv41_cpf_full_provenance_and_inspection_limits_match_batchC",
        "lanes": ["Cpf_Full", "Corpus.BatchCProvenance"],
        "description": "Cpf_Full raw SHA-256 and Art. 126 inspection caps (180 / 90 / 45 days) match Corpus.BatchCProvenance.",
        "code": """
theorem inv41_cpf_full_provenance_and_inspection_limits_match_batchC :
    (RoFiscal.Corpus.BatchCProvenance.batchCLawPins.find? (fun p => p.actId == "legea_207_2015_cpf")).map (·.rawSha256) =
      some RoFiscal.Procedure.Cpf_Full.cpfBatchCRawSha256 ∧
    RoFiscal.Corpus.BatchCProvenance.cpfInspectionMaxDaysLarge = 180 ∧
    RoFiscal.Corpus.BatchCProvenance.cpfInspectionMaxDaysMedium = 90 ∧
    RoFiscal.Procedure.Cpf_Full.appealStandardDays = 45 ∧
    RoFiscal.Procedure.Cpf_Full.evalSimplifiedMaxMonths = 12 := by
  decide +kernel
""",
    },
    {
        "id": "inv42_cpf_full_working_day_rolls_match_cpfbridge",
        "lanes": ["Cpf_Full", "CpfBridge"],
        "description": "Cpf_Full CPC Art. 181 free-day & working-day holiday rolls on 2026 Rusalii (Jun 1) match CpfBridge.",
        "code": """
theorem inv42_cpf_full_working_day_rolls_match_cpfbridge :
    RoFiscal.Procedure.Cpf_Full.addWorkingDays (ymd 2026 5 29) 1 RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan =
      ymd 2026 6 2 ∧
    RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd 2026 5 30) = .value (ymd 2026 6 2) ∧
    RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd 2026 6 1) = .value (ymd 2026 6 2) := by
  decide +kernel
""",
    },
    {
        "id": "inv43_compliance2026_etransport_thresholds_match_batchC",
        "lanes": ["Compliance", "Corpus.BatchCProvenance"],
        "description": "Compliance RO e-Transport thresholds (>500 kg, >10,000 lei, MMTA >= 2,500 kg) match Corpus.BatchCProvenance and enforce strict > boundary.",
        "code": """
theorem inv43_compliance2026_etransport_thresholds_match_batchC :
    RoFiscal.OtherActs.Compliance.eTransportGrossWeightGtGrams = RoFiscal.Corpus.BatchCProvenance.eTransportWeightGtKg * 1000 ∧
    RoFiscal.OtherActs.Compliance.eTransportValueExclVatGtBani = RoFiscal.Corpus.BatchCProvenance.eTransportValueGtLei * 100 ∧
    RoFiscal.Corpus.BatchCProvenance.eTransportMmtaMinKg = 2500 ∧
    RoFiscal.OtherActs.Compliance.eTransportMeetsThreshold 2500 500000 1000000 = false ∧
    RoFiscal.OtherActs.Compliance.eTransportMeetsThreshold 2500 500001 1000000 = true ∧
    RoFiscal.OtherActs.Compliance.eTransportMeetsThreshold 2500 500000 1000001 = true ∧
    RoFiscal.OtherActs.Compliance.eTransportMeetsThreshold 2499 999999 9999999 = false := by
  decide +kernel
""",
    },
    {
        "id": "inv44_compliance2026_working_days_match_cpfbridge",
        "lanes": ["Compliance", "CpfBridge"],
        "description": "Compliance working-day arithmetic on 2026 holidays agrees with CpfBridge.",
        "code": """
theorem inv44_compliance2026_working_days_match_cpfbridge :
    RoFiscal.OtherActs.Compliance.addWorkingDaysVerdict (ymd 2026 5 29) 1 =
      RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd 2026 5 30) ∧
    RoFiscal.OtherActs.Compliance.addWorkingDaysVerdict (ymd 2026 5 29) 1 = .value (ymd 2026 6 2) ∧
    RoFiscal.OtherActs.Compliance.eTransportUitStandardDays = 5 ∧
    RoFiscal.OtherActs.Compliance.saftInventoryMinNoticeDays = 30 := by
  decide +kernel
""",
    },
    {
        "id": "inv45_proc_sanctions_cpf_accessory_rates_match_cpfbridge",
        "lanes": ["ProcSanctions", "CpfBridge"],
        "description": "ProcSanctions CPF Arts. 174/176/181 daily rates (0.02% / 0.01% / 0.08%) match CpfBridge exact Rate definitions.",
        "code": """
theorem inv45_proc_sanctions_cpf_accessory_rates_match_cpfbridge :
    RoFiscal.Procedure.ProcSanctions.cpfCentralInterestRate.toRat = RoFiscal.Procedure.CpfBridge.evalArt174DailyRate.toRat ∧
    RoFiscal.Procedure.ProcSanctions.cpfCentralLatePenaltyRate.toRat = RoFiscal.Procedure.CpfBridge.evalArt176DailyRate.toRat ∧
    RoFiscal.Procedure.ProcSanctions.cpfNonDeclarationPenaltyRate.toRat = RoFiscal.Procedure.CpfBridge.evalArt181DailyRate.toRat ∧
    RoFiscal.Procedure.ProcSanctions.cpfLocalMonthlySurchargeRate.toRat = (1 : Rat) / 100 := by
  decide +kernel
""",
    },
    {
        "id": "inv46_proc_sanctions_etva_and_disability_match_batchD",
        "lanes": ["ProcSanctions", "Corpus.BatchDProvenance"],
        "description": "ProcSanctions OUG 70/2024 RO e-TVA repeal dates and Legea 448/2006 Art. 78 50-employee / 4% disability quota match Corpus.BatchDProvenance.",
        "code": """
theorem inv46_proc_sanctions_etva_and_disability_match_batchD :
    RoFiscal.Procedure.ProcSanctions.eTvaNoticePhaseOn RoFiscal.Corpus.BatchDProvenance.eTvaArt7RepealDay false =
      .art7RepealedByOug89_2025 ∧
    RoFiscal.Procedure.ProcSanctions.eTvaNoticePhaseOn RoFiscal.Corpus.BatchDProvenance.eTvaArts5_8_16RepealDay false =
      .arts5_7_8_16RepealedByOug13_2026 ∧
    RoFiscal.Corpus.BatchDProvenance.disabilityMinEmployees = 50 ∧
    RoFiscal.Corpus.BatchDProvenance.disabilityQuotaPct = 4 ∧
    (match RoFiscal.Procedure.ProcSanctions.evalDisabilityQuotaArt78 ⟨2026, 1, 1⟩
        ⟨105, 5, 1, false, false, 4050⟩ .optionA_fullBudget with
      | .value r => r.quotaRequired == 4 && r.unfilledPositions == 3 && r.monthlyBudgetDueLei == 12150
      | _ => false) = true := by
  decide +kernel
""",
    },
    {
        "id": "inv47_proc_sanctions_cash_and_og2_match_batchD",
        "lanes": ["ProcSanctions", "Corpus.BatchDProvenance"],
        "description": "ProcSanctions Legea 70/2015 retail till 500,000 lei ceiling and OG 2/2001 bounds match Corpus.BatchDProvenance.",
        "code": """
theorem inv47_proc_sanctions_cash_and_og2_match_batchD :
    RoFiscal.Corpus.BatchDProvenance.cashTillCeilingRetailLei = 500000 ∧
    RoFiscal.Corpus.BatchDProvenance.cashTillCeilingGeneralLei = 50000 ∧
    RoFiscal.Corpus.BatchDProvenance.og2HalfMinPayDays = 15 ∧
    RoFiscal.Corpus.BatchDProvenance.og2AppealDays = 15 ∧
    RoFiscal.Procedure.ProcSanctions.evalArt4s2Till RoFiscal.Procedure.ProcSanctions.roWorkCal2025_2032
        (ymd 2026 1 5) true RoFiscal.Corpus.BatchDProvenance.cashTillCeilingRetailLei none =
      .value { ceilingLei := RoFiscal.Corpus.BatchDProvenance.cashTillCeilingRetailLei,
               excessToDepositLei := 0, depositDueDay := none, salaryHoldWindowEnd := none } := by
  decide +kernel
""",
    },
    {
        "id": "inv48_cit_residual_d101_deadlines_match_cpfbridge_and_titleIIs1",
        "lanes": ["CitResidual", "CpfBridge", "TitleIIs1_Xs1"],
        "description": "Continuing calendar FY 2025 D101 is due 2026-03-25 outside OUG 153 and 2026-06-25 when covered. FY 2026 is due 2027-06-25, also the general ICAS Q4 outer deadline.",
        "code": """
theorem inv48_cit_residual_d101_deadlines_match_cpfbridge_and_titleIIs1 :
    RoFiscal.Articles.CitResidual.evalD101Deadline ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ false false .continuing =
      .value (.dueOnDate ⟨2026, 3, 25⟩) ∧
    RoFiscal.Procedure.CpfBridge.d101DueDateVerdict 2025 false = .value (ymd 2026 3 25) ∧
    RoFiscal.Articles.CitResidual.evalD101Deadline ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ true false .continuing =
      .value (.dueOnDate ⟨2026, 6, 25⟩) ∧
    RoFiscal.Procedure.CpfBridge.d101DueDateVerdict 2025 true = .value (ymd 2026 6 25) ∧
    RoFiscal.Articles.CitResidual.evalD101Deadline ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ false false .continuing =
      .value (.dueOnDate ⟨2027, 6, 25⟩) ∧
    RoFiscal.Procedure.CpfBridge.d101DueDateVerdict 2026 true = .value (ymd 2027 6 25) ∧
    RoFiscal.Articles.TitleIIs1_Xs1.icasEffectiveDeadline .general (mkCalendarFiscalYear 2026) .q4 =
      .value (ymd 2027 6 25) := by
  decide +kernel
""",
    },
    {
        "id": "inv49_cit_residual_art45_21_3_threshold_matches_profitdeep_oug8",
        "lanes": ["CitResidual", "ProfitDeep"],
        "description": "CitResidual Art. 45(21^3) 5,000 lei low-value fixed-asset threshold aligns with ProfitDeep OUG 8/2026 FY 2026 fixed-asset threshold (5,000 lei).",
        "code": """
theorem inv49_cit_residual_art45_21_3_threshold_matches_profitdeep_oug8 :
    RoFiscal.Articles.ProfitDeep.fixedAssetEntryThreshold 2026 = 5000 ∧
    RoFiscal.Articles.CitResidual.evalArt45Para21s3LowValueMonthly (some true)
      (RoFiscal.Articles.ProfitDeep.fixedAssetEntryThreshold 2026 : Rat) 1200 24 = .value 50 ∧
    RoFiscal.Articles.CitResidual.imcaAssetRetentionMonths 180 = 60 := by
  decide +kernel
""",
    },
    {
        "id": "inv50_hg111_examples_census_and_raw_sha_verified",
        "lanes": ["Examples.Hg111Examples", "VatResidual"],
        "description": "Hg111Examples raw HTML SHA-256 matches VatResidual, and kernel census verifies 111 = 53 live-valid + 34 stale-rate + 24 stale-law, 23 oracle-ready, and 5 official government own-law defects.",
        "code": """
theorem inv50_hg111_examples_census_and_raw_sha_verified :
    RoFiscal.Examples.Hg111Examples.hg1MethodologicalNormsRawSha256 = RoFiscal.Articles.VatResidual.methodologicalNormsSnapshotSha ∧
    RoFiscal.Examples.Hg111Examples.hg111Examples.length = 111 ∧
    RoFiscal.Examples.Hg111Examples.countByClass .liveValid = 53 ∧
    RoFiscal.Examples.Hg111Examples.countByClass .staleRate = 34 ∧
    RoFiscal.Examples.Hg111Examples.countByClass .staleLaw = 24 ∧
    (RoFiscal.Examples.Hg111Examples.hg111Examples.filter (·.leanOracleReady)).length = 23 ∧
    (RoFiscal.Examples.Hg111Examples.hg111Examples.filter (·.ownLawSubstantiveDefect)).map (·.id) =
      [25, 26, 60, 89, 100] := by
  refine ⟨by decide +kernel,
    RoFiscal.Examples.Hg111Examples.hg111_census_counts.2.2.2,
    RoFiscal.Examples.Hg111Examples.hg111_census_counts.1,
    RoFiscal.Examples.Hg111Examples.hg111_census_counts.2.1,
    RoFiscal.Examples.Hg111Examples.hg111_census_counts.2.2.1,
    RoFiscal.Examples.Hg111Examples.hg111_oracle_ready_and_defect_counts.1,
    RoFiscal.Examples.Hg111Examples.hg111_oracle_ready_and_defect_counts.2.2.2.2.2⟩
""",
    },
    {
        "id": "inv51_batchC_and_batchD_provenance_pin_counts_verified",
        "lanes": ["Corpus.BatchCProvenance", "Corpus.BatchDProvenance"],
        "description": "BatchC (12 laws, 24 supp acts, 5 FX, 3 EU/DTT) and BatchD (9 laws, 39 articles incl. 4 repealed = canonical Abrogat. digest) pin inventories match.",
        "code": """
theorem inv51_batchC_and_batchD_provenance_pin_counts_verified :
    RoFiscal.Corpus.BatchCProvenance.batchCLawPins.length = 12 ∧
    RoFiscal.Corpus.BatchCProvenance.batchCSuppActPins.length = 24 ∧
    RoFiscal.Corpus.BatchCProvenance.batchCFxPins.length = 5 ∧
    RoFiscal.Corpus.BatchCProvenance.batchCEuTreatyPins.length = 3 ∧
    RoFiscal.Corpus.BatchDProvenance.batchDLawPins.length = 9 ∧
    RoFiscal.Corpus.BatchDProvenance.batchDArticlePins.length = 39 ∧
    (RoFiscal.Corpus.BatchDProvenance.batchDArticlePins.filter (·.repealed)).length = 4 := by
  decide +kernel
""",
    },
    {
        "id": "inv52_checks_merged_estate_3009_and_fc_residual_775_verified",
        "lanes": ["Checks", "PitSscResidual", "Registry.FcResidualPins"],
        "description": "Checks.distinctActiveCiteKeysMergedEstate has 3,009 strictly sorted active Fiscal Code keys (all fresh against corpus13), including PitSscResidual_Gold's 270 pins and FcResidualPins's 775 disjoint residual nodes (623 full-article + 152 remaining-paragraph).",
        "code": """
theorem inv52_checks_merged_estate_3009_and_fc_residual_775_verified :
    RoFiscal.Checks.distinctActiveCiteKeysMergedEstate.length = 3009 ∧
    RoFiscal.Registry.FcResidualPins.strictlySortedKeys RoFiscal.Checks.distinctActiveCiteKeysMergedEstate = true ∧
    RoFiscal.Articles.PitSscResidual.pitSscResidual_cites.length = 270 ∧
    RoFiscal.Registry.FcResidualPins.fcResidualAdminDefPins.length = 623 ∧
    RoFiscal.Registry.FcResidualPins.fcPartialArticleResidualPins.length = 152 ∧
    RoFiscal.Registry.FcResidualPins.fcAllResidualPins.length = 775 := by
  refine ⟨
    RoFiscal.Checks.citations_fresh_merged_estate.2.2.2.2.2.2.2.2.2.2.1,
    RoFiscal.Checks.citations_fresh_merged_estate.2.2.2.2.2.2.2.2.2.2.2.1,
    RoFiscal.Checks.citations_fresh_merged_estate.2.2.2.2.2.2.1,
    RoFiscal.Checks.citations_fresh_merged_estate.2.2.2.2.2.2.2.1,
    RoFiscal.Checks.citations_fresh_merged_estate.2.2.2.2.2.2.2.2.1,
    RoFiscal.Checks.citations_fresh_merged_estate.2.2.2.2.2.2.2.2.2.1⟩
""",
    },
    {
        "id": "inv53_pit_ssc_form230_weekend_roll_matches_cpfbridge",
        "lanes": ["PitSscResidual", "CpfBridge"],
        "description": "Form 230 deadline rolls for 2024, 2025, 2029 and 2030 income. For 2025 income, filing on 25 May 2026 succeeds and on 26 May forfeits the option. The missing 2033 holiday calendar blocks the 2032 income case.",
        "code": """
theorem inv53_pit_ssc_form230_weekend_roll_matches_cpfbridge :
    RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (RoFiscal.Articles.PitSscResidual.d212DeadlineDay 2024) =
      .value (ymd 2025 5 26) ∧
    RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (RoFiscal.Articles.PitSscResidual.d212DeadlineDay 2025) =
      .value (ymd 2026 5 25) ∧
    RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (RoFiscal.Articles.PitSscResidual.d212DeadlineDay 2029) =
      .value (ymd 2030 5 27) ∧
    RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (RoFiscal.Articles.PitSscResidual.d212DeadlineDay 2030) =
      .value (ymd 2031 5 26) ∧
    RoFiscal.Core.Verdict.map (·.redirectedAmountExactBani)
      (RoFiscal.Articles.PitSscResidual.evalArt123s1Redirection {
        isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
        annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
        durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
        filingDay := ymd 2026 5 25, incomeYear := 2025, form230FirstIncomeYear := some 2025
        viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 4200 ∧
    RoFiscal.Core.Verdict.map (·.forfeitedLateFiling)
      (RoFiscal.Articles.PitSscResidual.evalArt123s1Redirection {
        isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
        annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
        durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
        filingDay := ymd 2026 5 26, incomeYear := 2025, form230FirstIncomeYear := some 2025
        viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value true ∧
    RoFiscal.Articles.PitSscResidual.evalArt123s1Redirection {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2033 5 25, incomeYear := 2032, form230FirstIncomeYear := some 2032
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .blocked (.missing [.historicalText 139 1]) := by
  decide +kernel
""",
    },
    {
        "id": "inv54_pit_ssc_rates_and_ssc_floors_match_d212_and_payroll",
        "lanes": ["PitSscResidual", "AnnualReturn", "Payslip"],
        "description": "PitSscResidual PIT 10%, CAS 25%, CASS 10%, Art. 148 12/24 MW floors, Art. 174 72 MW Bucket A cap, and Art. 174^1 6/12/24 MW Bucket B bands align with AnnualReturn & Payslip on pinned 4,050 lei Jan-1 MW.",
        "code": """
theorem inv54_pit_ssc_rates_and_ssc_floors_match_d212_and_payroll :
    RoFiscal.Articles.PitSscResidual.pitStandardRate.toRat = RoFiscal.Calculations.AnnualReturn.evalD212IncomeTaxRate.toRat ∧
    RoFiscal.Articles.PitSscResidual.casRate.toRat = RoFiscal.Calculations.Payslip.casEmployeeRate.toRat ∧
    RoFiscal.Articles.PitSscResidual.cassRate.toRat = RoFiscal.Calculations.Payslip.cassEmployeeRate.toRat ∧
    RoFiscal.Articles.PitSscResidual.evalArt180OptionalCass 2026 none = .value 243000 ∧
    RoFiscal.Core.Verdict.map (·.annualCasDueExactBani)
      (RoFiscal.Articles.PitSscResidual.evalArt151Cas {
        incomeYear := 2026
        casObligated := true
        jan1MinimumWageBani := none
        cumulatedRealizedIncomeBani := 10000000, chosenBaseBani := 9720000
        optsVoluntaryBelow12MinimumWage := false, midYearExemptionMonths := none
        casWithheldByPayersBani := 0, casPaidAlreadyBani := 0 }) = .value 2430000 ∧
    RoFiscal.Core.Verdict.map (·.bucketBCassDueExactBani)
      (RoFiscal.Articles.PitSscResidual.evalArt174s1BucketBCass {
        incomeYear := 2026
        jan1MinimumWageBani := none
        ipNetIncomeBani := 0, otherBucketBNetBani := 5000000
        hasSalaryOrPensionArt154_1_h1 := false, cassWithheldByPayersBani := 0
        cassDirectPrepaymentsBani := 0, optedArt180SameYear := false
        art180AlreadyCreditedInBucketA := false }) = .value 486000 := by
  decide +kernel
""",
    },
    {
        "id": "inv55_pit_ssc_pension_cass_2028_and_foreign_pension_match_capgains",
        "lanes": ["PitSscResidual", "Art116_131", "CapitalGains"],
        "description": "PitSscResidual Art. 220^8(4) exempts no pension day (OUG 54/2026 repeals it on 2028-01-01, its first day) while pension CASS goes on in 2028, and the Art. 130 income tax on a foreign pension and on a foreign private payout equals the CapitalGains tax on the same domestic pension in December 2027 and January 2028.",
        "code": """
theorem inv55_pit_ssc_pension_cass_2028_and_foreign_pension_match_capgains :
    RoFiscal.Articles.Art168.isPensionCassApplicableOn (ymd 2027 12 31) = true ∧
    RoFiscal.Articles.PitSscResidual.isArt220s8PensionCassExempt (ymd 2027 12 31) = false ∧
    RoFiscal.Articles.Art168.isPensionCassApplicableOn (ymd 2028 1 1) = true ∧
    RoFiscal.Articles.PitSscResidual.isArt220s8PensionCassExempt (ymd 2028 1 1) = false ∧
    (let foreign (year : Nat) (kind : RoFiscal.Articles.Art116_131.Art130ForeignIncomeKind) :=
      RoFiscal.Core.Verdict.map (·.netRoTaxPayableExactBani)
        (RoFiscal.Articles.Art116_131.evalArt130ForeignIncomeTax
          ⟨year, .romanianDomicileArt59_1a, kind, .noTreatyOrUnqualified⟩)
     let foreignMonth (year month : Nat) := foreign year (.standardForeignPensionArt130_2s1 [⟨month, 500000, some true⟩])
     let foreignPayout (year month : Nat) :=
       foreign year (.comparablePrivateForeignPensionArt130_2s2 true true [⟨month, 1900000, 1000000, some true⟩])
     let domesticMonth (day : RoFiscal.Core.Day) :=
       RoFiscal.Core.Verdict.map (·.pitExactBani) (RoFiscal.Articles.CapitalGains.evalMonthlyPension day 500000 false)
     let domesticPayout (day : RoFiscal.Core.Day) :=
       RoFiscal.Core.Verdict.map (·.pitExactBani)
         (RoFiscal.Articles.CapitalGains.evalPrivatePensionPayoutTax ⟨day, 1900000, 1000000, false, none⟩)
     foreignMonth 2027 12 = domesticMonth (ymd 2027 12 15) ∧ domesticMonth (ymd 2027 12 15) = .value 18000 ∧
     foreignMonth 2028 1 = domesticMonth (ymd 2028 1 15) ∧ domesticMonth (ymd 2028 1 15) = .value 13500 ∧
     foreignPayout 2027 12 = domesticPayout (ymd 2027 12 15) ∧ domesticPayout (ymd 2027 12 15) = .value 44000 ∧
     foreignPayout 2028 1 = domesticPayout (ymd 2028 1 15) ∧ domesticPayout (ymd 2028 1 15) = .value 39500) := by
  decide +kernel
""",
    },
    {
        "id": "inv56_pit_ssc_anrp_accounting_identities_and_mixed_batch",
        "lanes": ["PitSscResidual", "AnnualReturn"],
        "description": "PitSscResidual Art. 68^2/114(2)(k^1)/115/116 ANRP mixed batches separate final withholding from creditable CEC advances, satisfy accounting identities, and match D212 10% PIT.",
        "code": """
theorem inv56_pit_ssc_anrp_accounting_identities_and_mixed_batch :
    let mixedFacts : RoFiscal.Articles.PitSscResidual.Art68s2AnrpFacts := {
      operations := [
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000,
          documentedTotalCostBani := 2000, hasExpenseSubstantiation := true },
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000,
          documentedTotalCostBani := 0, hasExpenseSubstantiation := false }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 3, annualRealSystemPitDueBani := 0 }
    (match RoFiscal.Articles.PitSscResidual.evalArt68s2Anrp mixedFacts with
      | .value r =>
          r.finalWithholdingTaxExactBani == (10000 : Rat) * RoFiscal.Calculations.AnnualReturn.evalD212IncomeTaxRate.toRat &&
          r.advanceWithheldByCecBankExactBani == 1000 &&
          r.annualAssessmentPitDueExactBani == 800 &&
          r.totalAnnualPitExactBani == r.finalWithholdingTaxExactBani + r.annualAssessmentPitDueExactBani &&
          r.annualSettlementDiffExactBani == r.annualAssessmentPitDueExactBani - r.advanceWithheldByCecBankExactBani
      | _ => false) = true := by
  decide +kernel
""",
    },
    {
        "id": "inv57_pit_ssc_special_gambling_exemption_and_ordinary_scale",
        "lanes": ["PitSscResidual"],
        "description": "Art. 110(2^2),(4)(b) casino/poker/slot/scratch payouts <= 66,750 lei (6,675,000 bani) owe 0 PIT & no self-declaration even if unwithheld, vs 40% excess above 66,750 lei and full ordinary progressive scale.",
        "code": """
theorem inv57_pit_ssc_special_gambling_exemption_and_ordinary_scale :
    RoFiscal.Articles.PitSscResidual.evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .casinoPokerSlotScratch)) 6675000 false =
      .value { finalPitExactBani := 0, mustSelfDeclareAndPay := false } ∧
    RoFiscal.Articles.PitSscResidual.evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .casinoPokerSlotScratch)) 6675100 false =
      .value { finalPitExactBani := 40, mustSelfDeclareAndPay := true } ∧
    RoFiscal.Core.Verdict.map (·.finalPitExactBani)
      (RoFiscal.Articles.PitSscResidual.evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .ordinary)) 6675000 true) =
      .value 1175000 ∧
    RoFiscal.Articles.PitSscResidual.evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 none) 100000 true =
      .blocked (.conflict RoFiscal.Articles.PitSscResidual.BlockId.conflictArt110UnknownGamblingKind 11004) := by
  decide +kernel
""",
    },
    {
        "id": "inv58_pit_ssc_art68_single_car_cap_and_eur_bnr_match_batchA",
        "lanes": ["PitSscResidual", "Corpus.BatchAProvenance", "ProfitDeep"],
        "description": "PitSscResidual Art. 68(5)(j) enforces the 1-ordinary-car-per-person cap (leaving special-purpose vehicles outside the cap) and EUR 400 cap conversion matches BatchA BNR 2025 close (5.0985) and ProfitDeep.",
        "code": """
theorem inv58_pit_ssc_art68_single_car_cap_and_eur_bnr_match_batchA :
    let bnr : BnrRate := ⟨RoFiscal.Corpus.BatchAProvenance.bnrPriorYearEndEurRon4, by decide⟩
    RoFiscal.Articles.PitSscResidual.evalArt68VehicleDeduction [
      { runningCostsBani := 20000, useKind := .ordinaryCarMixedUse },
      { runningCostsBani := 20000, useKind := .ordinaryCarMixedUse }] = 10000 ∧
    RoFiscal.Articles.PitSscResidual.evalArt68VehicleDeduction [
      { runningCostsBani := 20000, useKind := .specialPurposeOrNonCarExempt },
      { runningCostsBani := 20000, useKind := .ordinaryCarExclusiveBusiness },
      { runningCostsBani := 20000, useKind := .ordinaryCarMixedUse }] = 40000 ∧
    RoFiscal.Articles.PitSscResidual.eurWholeToBaniRat 400 bnr =
      RoFiscal.Articles.ProfitDeep.eurToLei 400 bnr * 100 ∧
    RoFiscal.Articles.PitSscResidual.eurWholeToBaniRat 400 bnr = 203940 := by
  decide +kernel
""",
    },
    {
        "id": "inv59_pit_ssc_cei_2027_gate_and_provenance_match_batchC_and_payroll",
        "lanes": ["PitSscResidual", "Corpus.BatchCProvenance", "Payslip"],
        "description": "Legea 202/2026 CEI provenance SHA-256 matches Corpus.BatchCProvenance, strictly blocks pre-2027, enforces 33% employer fringe cap matching Payslip, and excludes CEI withdrawals from CASS.",
        "code": """
theorem inv59_pit_ssc_cei_2027_gate_and_provenance_match_batchC_and_payroll :
    (RoFiscal.Corpus.BatchCProvenance.findBatchCSuppActPin "legea_202_2026").map (·.rawSha256) =
      some RoFiscal.Articles.PitSscResidual.law202_2026_sha256 ∧
    RoFiscal.Articles.PitSscResidual.ceiDEmployerCeilingRate.toRat = ((33 : Rat) / 100) ∧
    RoFiscal.Articles.PitSscResidual.evalCeiWithdrawalInCassBase (ymd 2026 12 31) =
      .blocked (.beforeCoverage (ymd 2027 1 1)) ∧
    RoFiscal.Articles.PitSscResidual.evalCeiWithdrawalInCassBase (ymd 2027 1 1) = .value false ∧
    RoFiscal.Articles.PitSscResidual.evalCeiContribution {
      evalDay := ymd 2027 1 1, accountType := .ceiD, contributor := .employerPrimaryJob
      contributionBani := 20000, holderAgeYears := 38, hasOpenedPensionRights := false
      hasJustifyingDocument := true, hasEmployerContractOrInternalRule := some true
      changedPrimaryEmployerMidMonth := false, priorEmployerMonthDeductionProofBani := none
      monthlyBaseSalaryBani := 100000, other33PctBenefitsUsedBani := 23000 } =
      .value { contributionPermitted := true, taxDeductibleOrExemptExactBani := 10000, taxableExcessBenefitExactBani := 10000 } := by
  decide +kernel
""",
    },
    {
        "id": "inv60_checks_100pct_2958_active_leaf_nodes_all_548_articles_13_titles",
        "lanes": ["Checks", "PitSscResidual", "Generated.CF.All"],
        "description": "100.00% (2,958 / 2,958) of EVERY active pinnable Fiscal Code leaf node across ALL 548 / 548 active articles and ALL 13 / 13 titles in corpus13 is cryptographically fresh in Checks.distinctActiveCiteKeysMergedEstate (3,009 distinct keys).",
        "code": """
theorem inv60_checks_100pct_2958_active_leaf_nodes_all_548_articles_13_titles :
    RoFiscal.Checks.allActiveLeafKeysCorpus13.length = 2958 ∧
    (RoFiscal.Registry.FcResidualPins.distinctSortedArts
      (RoFiscal.Checks.allActiveLeafKeysCorpus13.map Prod.fst)).length = 548 ∧
    (RoFiscal.Registry.FcResidualPins.distinctSortedArts
      ((RoFiscal.Generated.CF.All.allArticles.filter fun a => !a.repealed).map (·.titleIdx))).length = 13 ∧
    RoFiscal.Registry.FcResidualPins.strictlySortedKeys RoFiscal.Checks.allActiveLeafKeysCorpus13 = true ∧
    RoFiscal.Checks.sortedSubsetKeys
      RoFiscal.Checks.allActiveLeafKeysCorpus13
      RoFiscal.Checks.distinctActiveCiteKeysMergedEstate = true :=
  RoFiscal.Checks.active_leaf_nodes_100pct_fresh_corpus13
""",
    },
]


def build_probe_source() -> tuple[str, dict[str, tuple[int, int]]]:
    """Assemble the temporary Lean 4 scratch probe and record line spans for each cross-lane invariant."""
    header = """-- ABOUTME: Ephemeral compiled Lean 4 scratch probe verifying 60 full-estate cross-lane boundary & interaction invariants.
-- ABOUTME: Generated by scripts/verify_tier1_cross_lane.py outside lean/ and executed via `lake env lean`.

import RoFiscal

namespace RoFiscal.CrossLaneProbe

open RoFiscal.Core
"""
    chunks: list[str] = [header]
    line_cursor = header.count("\n") + 1
    spans: dict[str, tuple[int, int]] = {}

    for spec in INVARIANT_SPECS:
        block = spec["code"].strip("\n") + "\n"
        start = line_cursor
        end = line_cursor + block.count("\n") - 1
        spans[spec["id"]] = (start, end)
        chunks.append(block + "\n")
        line_cursor = end + 2

    chunks.append("end RoFiscal.CrossLaneProbe\n\n")
    for spec in INVARIANT_SPECS:
        chunks.append(f"#print axioms RoFiscal.CrossLaneProbe.{spec['id']}\n")

    return "".join(chunks), spans


def parse_axioms(stdout: str) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for m in AXIOM_NONE_RE.finditer(stdout):
        out[m.group(1)] = []
    for m in AXIOM_DEPENDS_RE.finditer(stdout):
        name = m.group(1)
        raw = m.group(2).strip()
        axs = [a.strip() for a in raw.split(",") if a.strip()] if raw else []
        out[name] = axs
    return out


def run_cross_lane_probe() -> dict[str, Any]:
    """Check 3: Run compiled Lean 4 scratch probe verifying 25 cross-lane boundary & interaction invariants."""
    src, spans = build_probe_source()
    t0 = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="rofiscal_cross_lane_") as tmpdir:
        probe_path = Path(tmpdir) / "CrossLaneProbe.lean"
        probe_path.write_text(src, encoding="utf-8")

        proc = subprocess.run(
            ["lake", "env", "lean", str(probe_path)],
            cwd=LEAN_DIR,
            env=run_env(),
            capture_output=True,
            text=True,
        )

    elapsed_sec = round(time.monotonic() - t0, 3)
    combined_out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    axiom_map = parse_axioms(proc.stdout or "")

    # Map any Lean error line numbers back to specific invariant IDs
    error_lines_by_inv: dict[str, list[str]] = {spec["id"]: [] for spec in INVARIANT_SPECS}
    general_errors: list[str] = []
    err_re = re.compile(r"CrossLaneProbe\.lean:(\d+):\d+:\s*error(?:\([^)]*\))?:(.*)")
    for line in combined_out.splitlines():
        em = err_re.search(line)
        if em:
            lineno = int(em.group(1))
            matched = False
            for inv_id, (lo, hi) in spans.items():
                if lo <= lineno <= hi:
                    error_lines_by_inv[inv_id].append(line.strip())
                    matched = True
                    break
            if not matched:
                general_errors.append(line.strip())

    results: list[dict[str, Any]] = []
    passed_count = 0
    for spec in INVARIANT_SPECS:
        inv_id = spec["id"]
        fq_name = f"RoFiscal.CrossLaneProbe.{inv_id}"
        axs = axiom_map.get(fq_name)
        non_std = [a for a in (axs or []) if a not in ALLOWED_AXIOMS]
        errs = error_lines_by_inv[inv_id]
        inv_passed = (
            axs is not None
            and len(non_std) == 0
            and len(errs) == 0
        )
        if inv_passed:
            passed_count += 1
        results.append(
            {
                "id": inv_id,
                "lanes": spec["lanes"],
                "description": spec["description"],
                "passed": inv_passed,
                "axioms": axs,
                "non_standard_axioms": non_std,
                "errors": errs,
            }
        )

    all_passed = (
        proc.returncode == 0
        and passed_count == len(INVARIANT_SPECS)
        and len(general_errors) == 0
    )

    return {
        "passed": all_passed,
        "exit_code": proc.returncode,
        "duration_seconds": elapsed_sec,
        "total_invariants": len(INVARIANT_SPECS),
        "passed_count": passed_count,
        "failed_count": len(INVARIANT_SPECS) - passed_count,
        "general_errors": general_errors,
        "stderr_tail": (proc.stderr or "").strip().splitlines()[-15:],
        "invariants": results,
    }


def main() -> int:
    t_start = time.monotonic()
    lean_files = list_lean_files()

    check1 = check_lean_hygiene(lean_files)
    check2 = check_struct_defaults()
    check3 = run_cross_lane_probe()

    checks_total = 3
    checks_passed = sum(1 for c in (check1, check2, check3) if c["passed"])
    overall_passed = checks_passed == checks_total

    report: dict[str, Any] = {
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_head": git_head_sha(),
        "total_duration_seconds": round(time.monotonic() - t_start, 3),
        "overall_passed": overall_passed,
        "summary": {
            "checks_passed": checks_passed,
            "checks_failed": checks_total - checks_passed,
            "checks_total": checks_total,
            "lean_files_checked": check1["actual_file_count"],
            "aboutme_passed": check1["aboutme_passed_count"],
            "aboutme_failed": check1["aboutme_failed_count"],
            "forbidden_token_hits": check1["forbidden_hit_count"],
            "struct_default_modules_passed": check2["modules_passed_count"],
            "struct_default_modules_failed": check2["modules_failed_count"],
            "fact_asserting_struct_defaults": check2["total_fact_asserting_defaults"],
            "option_none_struct_defaults": check2["total_option_none_defaults"],
            "zero_amount_or_empty_collection_defaults": check2["total_zero_amount_or_empty_collection_defaults"],
            "cross_lane_invariants_passed": check3["passed_count"],
            "cross_lane_invariants_failed": check3["failed_count"],
            "cross_lane_invariants_total": check3["total_invariants"],
        },
        "check_1_lean_hygiene": check1,
        "check_2_public_input_struct_defaults": check2,
        "check_3_cross_lane_invariants": check3,
    }

    OUT_REPORT.parent.mkdir(parents=True, exist_ok=True)
    OUT_REPORT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print("=== Full-Estate Cross-Lane Soundness & Regression Suite ===")
    print(
        f"[Check 1] Lean hygiene ({check1['actual_file_count']} files dynamic): "
        f"{'PASS' if check1['passed'] else 'FAIL'} "
        f"(ABOUTME {check1['aboutme_passed_count']}/{check1['actual_file_count']}, "
        f"forbidden hits: {check1['forbidden_hit_count']})"
    )
    print(
        f"[Check 2] Public input struct defaults ({check2['modules_passed_count']}/{check2['modules_audited_count']} modules clean): "
        f"{'PASS' if check2['passed'] else 'FAIL'} "
        f"(fact-asserting: {check2['total_fact_asserting_defaults']}, "
        f"option-none: {check2['total_option_none_defaults']}, "
        f"zero/empty: {check2['total_zero_amount_or_empty_collection_defaults']})"
    )
    for mod in check2["per_module"]:
        status = "PASS" if mod["passed"] else "FAIL"
        print(
            f"  - {mod['module']}: {status} "
            f"(fact-asserting={mod['fact_asserting_count']}, "
            f"option-none={mod['option_none_count']}, "
            f"zero/empty={mod['zero_amount_or_empty_collection_count']})"
        )
        for fd in mod["fact_asserting_defaults"]:
            print(
                f"      * {fd['struct']}.{fd['field']} (L{fd['line']}): "
                f"{fd['type']} := {fd['default']}"
            )
    print(
        f"[Check 3] Cross-lane Lean 4 probe ({check3['passed_count']}/{check3['total_invariants']} invariants, "
        f"{check3['duration_seconds']}s): {'PASS' if check3['passed'] else 'FAIL'}"
    )
    if not check3["passed"]:
        for inv in check3["invariants"]:
            if not inv["passed"]:
                print(f"  - FAIL {inv['id']}: {inv['errors'][:2]}")
        for ge in check3["general_errors"][:5]:
            print(f"  - GENERAL ERROR: {ge}")
    print(f"Report written to: {OUT_REPORT}")
    return 0 if overall_passed else 1


if __name__ == "__main__":
    sys.exit(main())
