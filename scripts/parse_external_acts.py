# ABOUTME: Parses external statutory texts (CPF Legea 207/2015, HG 1/2016 Norme, EU VAT Directive 2006/112/EC)
# ABOUTME: and extracts/verifies all worked examples from the ANAF D212 2026 official guide into structured JSON.

from __future__ import annotations

import argparse
import hashlib
import json
import re
import unicodedata
from collections import Counter, defaultdict
from decimal import Decimal, ROUND_HALF_UP
from pathlib import Path
from typing import Any

from bs4 import BeautifulSoup, Tag
from pypdf import PdfReader


ROOT = Path(__file__).resolve().parent.parent
RAW_DIR = ROOT / "data/raw"
OUT_DIR = ROOT / "data/processed"

ANAF_PDF = RAW_DIR / "oracles/anaf_du_2026_exemple.pdf"
EXPECTED_ANAF_PDF_SHA256 = "e958871606978d0490bf92d3d9e19e4c163c304246a1657dc835d848fac30abb"
EXPECTED_ANAF_PDF_PAGES = 60
CPF_HTML = RAW_DIR / "legea_207_2015_cpf.html"
HG_HTML = RAW_DIR / "hg_1_2016_norme.html"
EU_VAT_XHTML = RAW_DIR / "eu_vat_directive_02006L0112_20250414.xhtml"

NOTE_DATE_RE = re.compile(r"\(la\s+(\d{2})-(\d{2})-(\d{4}),")
ART_NUM_RE = re.compile(r"Articolul\s+(\d+)(?:\^(\d+))?", re.IGNORECASE)
ALN_NUM_RE = re.compile(r"^\((\d+)(?:\^(\d+))?\)$")
PCT_NUM_RE = re.compile(r"^(\d+)(?:\^(\d+))?\.?$")
REPEALED_RE = re.compile(
    r"^\s*(?:Abrogat[ăa]?\.?|Abrogat[ăa]?\s*\(|A\s+fost\s+abrogat)",
    re.IGNORECASE,
)

# Matches references to Codul fiscal / Legea 227/2015 articles inside HG 1/2016 or CPF 207/2015
FC_ART_REF_RE = re.compile(
    r"\b(?:art\.?|articolul|articolele)\s+(\d+)(?:\^(\d+))?(?![0-9a-zA-Z])(?!\.\d)"
    r"(?:\s*alin\.?\s*\(\s*(\d+)(?:\^(\d+))?\s*\))?"
    r"(?:\s*lit\.?\s*([a-z](?:\^\d+)?)\))?"
    r"(?:\s*pct\.?\s*(\d+(?:\^\d+)?))?",
    re.IGNORECASE,
)
# Matches coordinated article lists/ranges such as "art. 120 și 122", "art. 304, 305 și 306", "art. 457-460"
# (does not cross an explicit repeated `art.` so "art. 458 și art. 460 alin. (2)" stays two independent refs)
COORD_ART_CONT_RE = re.compile(
    r"^\s*(?:(,\s*|\s+și\s+|\s+sau\s+|\s+respectiv\s+|\s+ori\s+)|(\s*[-–]\s*))(\d+)(?:\^(\d+))?(?![0-9a-zA-Z])(?!\.\d)",
    re.IGNORECASE,
)
# Matches trailing paragraph clause after a coordinated article list/range (e.g. "art. 280-282 alin. (1) și (2)")
TRAILING_ALN_RE = re.compile(
    r"^\s*alin\.?\s*\(\s*(\d+)(?:\^(\d+))?\s*\)",
    re.IGNORECASE,
)
# Matches coordinated paragraph tails such as "alin. (1), (10) și (11)" or "alin. (6) și (8)"
COORD_ALN_CONT_RE = re.compile(
    r"^\s*(?:,\s*|\s+și\s+|\s+sau\s+|\s+respectiv\s+|\s+ori\s+)(?:alin\.?\s*)?\(\s*(\d+)(?:\^(\d+))?\s*\)",
    re.IGNORECASE,
)
# Strips coordinated article/sub-unit list tails before checking for a trailing external-act cue
# (e.g., "art. 144, 146, 148, 149, 151, 153, 159 sau 160 din Directiva 2006/112/CE"
# or "art. 153 alin. (9) lit. a)-e) și h) din Legea nr. 571/2003")
NORME_LIST_TAIL_RE = re.compile(
    r"^(?:\s*(?:"
    r",\s*\d+(?:\^\d+)?[a-z]?"
    r"|\s*[-–]\s*\d+(?:\^\d+)?[a-z]?"
    r"|\s+(?:și|sau|respectiv|ori)\s+(?:art\.?\s*)?\d+(?:\^\d+)?[a-z]?"
    r"|\s*alin\.?\s*\(\s*\d+(?:\^\d+)?\s*\)"
    r"|\s*lit\.?\s*\(?[a-zA-Z](?:\^\d+)?\)?(?:\s*[-–]\s*\(?[a-zA-Z](?:\^\d+)?\)?)?"
    r"|\s*[-–]\s*\(?[a-zA-Z](?:\^\d+)?\)?"
    r"|\s*pct\.?\s*\d+(?:\^\d+)?(?:\s*[-–]\s*\d+(?:\^\d+)?)?"
    r"|\s*(?:,\s*|\s+și\s+|\s+sau\s+|\s+ori\s+|\s+respectiv\s+)(?:lit\.?\s*)?\(?[a-zA-Z](?:\^\d+)?\)?"
    r"))+",
    re.IGNORECASE,
)
FC_CONTEXT_RE = re.compile(
    r"(?:Codul(?:ui)?\s+fiscal|Leg(?:ea|ii)\s+nr\.?\s*227/2015)",
    re.IGNORECASE,
)
OTHER_ACT_FOLLOW_RE = re.compile(
    r"^\s*(?:,\s*)?(?:din\s+|ale\s+|al\s+|a\s+)?"
    r"(?:Leg(?:ea|ii)\s+(?:(?!(?:nr\.?\s*227/2015))[^,.;]{0,90}?\s+)?nr\.?\s*(?!227/2015)\d+/\d{4}|"
    r"Leg(?:ea|ii)\s+nr\.?\s*(?!227/2015)\d+|"
    r"Normel(?:e|or)\s+metodologice\s+de\s+aplicare\s+a\s+Legii\s+(?:(?!(?:nr\.?\s*227/2015))[^,.;]{0,90}?)?nr\.?\s*(?!227/2015)\d+|"
    r"O\.?U\.?G\.?|O\.?G\.?|Ordonanț|Ordonant|"
    r"H\.?G\.?|Hotărâr|Hotarar|"
    r"Codul(?:ui)?\s+(?:de\s+procedură|civil|penal|muncii|administrativ)|"
    r"Regulamentul|Directiv|Decizi|Ordinul|Ordinului|Constituți|Tratatului)",
    re.IGNORECASE,
)

EXEMPLU_HEADER_RE = re.compile(
    r"^(Exempl(?:u|ul|e)(?:\s+nr\.?\s*\d+|\s+\d+)?)(?:\s*[:\.\-–—]\s*|\s+)(.*)$",
    re.IGNORECASE,
)


def encode_desig(base: int, sup: int = 0) -> int:
    return base * 100 + sup


def format_desig(base: int, sup: int = 0) -> str:
    return f"{base}^{sup}" if sup else str(base)


def normalize_v1(text: str) -> str:
    """Canonical normalization matching process_fiscal_code.py (normalize_v1)."""
    s = unicodedata.normalize("NFC", text)
    s = s.replace("\u015f", "\u0219").replace("\u015e", "\u0218")
    s = s.replace("\u0163", "\u021b").replace("\u0162", "\u021a")
    s = s.replace("\xa0", " ")
    return re.sub(r"\s+", " ", s).strip()


def sha256_str(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def round_half_up_int(val: Decimal) -> int:
    return int(val.quantize(Decimal("1"), rounding=ROUND_HALF_UP))


def is_note_span(tag: Tag) -> bool:
    classes = tag.get("class") or []
    if "S_NTA" in classes or "S_NTA_PAR" in classes:
        return True
    style = (tag.get("style") or "").lower()
    if "color:blue" in style and "S_PAR" in classes:
        txt = normalize_v1(tag.get_text(" ", strip=True))
        if txt.startswith("(la ") or txt.startswith("Notă") or txt.startswith("*)"):
            return True
    return False


def is_hidden_short(tag: Tag) -> bool:
    classes = tag.get("class") or []
    return any(c.endswith("_SHORT") for c in classes)


def extract_notes_from_node(node: Tag) -> list[dict[str, str]]:
    notes: list[dict[str, str]] = []
    for sp in node.find_all("span"):
        if is_note_span(sp):
            txt = normalize_v1(sp.get_text(" ", strip=True))
            if not txt:
                continue
            m = NOTE_DATE_RE.search(txt)
            iso_date = f"{m.group(3)}-{m.group(2)}-{m.group(1)}" if m else ""
            notes.append({"date": iso_date, "text": txt})
    seen: set[tuple[str, str]] = set()
    uniq: list[dict[str, str]] = []
    for n in notes:
        key = (n["date"], n["text"])
        if key not in seen:
            seen.add(key)
            uniq.append(n)
    return uniq


def extract_clean_text(node: Tag, skip_classes: set[str] | None = None) -> str:
    """Extract clean legislative text from a DOM subtree, omitting _SHORT and amendment notes."""
    skip_classes = skip_classes or set()
    parts: list[str] = []

    def walk(el: Any) -> None:
        if isinstance(el, str):
            parts.append(el)
            return
        if not isinstance(el, Tag):
            return
        classes = set(el.get("class") or [])
        if classes & skip_classes:
            return
        if is_hidden_short(el) or is_note_span(el):
            return
        for child in el.children:
            walk(child)

    walk(node)
    return normalize_v1(" ".join(parts))


def get_label_den(p: Tag | None, cls_prefix: str) -> tuple[str, str]:
    if not p:
        return "", ""
    t = p.find("span", class_=f"{cls_prefix}_TTL", recursive=False)
    d = p.find("span", class_=f"{cls_prefix}_DEN", recursive=False)
    return (
        normalize_v1(t.get_text(" ", strip=True)) if t else "",
        normalize_v1(d.get_text(" ", strip=True)) if d else "",
    )


# ---------------------------------------------------------------------------
# 1. ANAF D212 2026 Worked Examples Extraction + Arithmetic Verification
# ---------------------------------------------------------------------------

def build_anaf_d212_examples(pdf_path: Path) -> dict[str, Any]:
    if not pdf_path.is_file():
        raise RuntimeError(f"ANAF D212 guide PDF not found: {pdf_path}")
    raw_bytes = pdf_path.read_bytes()
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    if raw_sha != EXPECTED_ANAF_PDF_SHA256:
        raise RuntimeError(
            f"ANAF D212 guide PDF SHA-256 mismatch: expected {EXPECTED_ANAF_PDF_SHA256}, "
            f"got {raw_sha} ({pdf_path})"
        )

    reader = PdfReader(str(pdf_path))
    if len(reader.pages) != EXPECTED_ANAF_PDF_PAGES:
        raise RuntimeError(
            f"ANAF D212 guide PDF page count mismatch: expected {EXPECTED_ANAF_PDF_PAGES}, "
            f"got {len(reader.pages)}"
        )
    page_texts = [(page.extract_text() or "") for page in reader.pages]

    # Verify non-empty text and key statutory anchors on every expected example page
    page_anchors: dict[int, list[str]] = {
        29: ["Exemplul 1", "44.400", "26.640", "2.664", "2584"],
        34: ["Exemplul 2", "30.000", "22.000", "2.200"],
        35: ["19.800", "1.980", "1921"],
        41: ["Exemplul 3", "68.000", "50.000", "48.000", "12150", "4860"],
        43: ["118.000", "97.200", "24.300"],
        45: ["6.800", "98.000"],
        46: ["57,6%", "13.997", "27.203", "2.720", "2.638"],
        49: ["Exemplul 4", "24.000", "19.200", "1.920", "1.862"],
        51: ["32.000", "25.600"],
        52: ["44.800", "24.300", "2.430"],
        54: ["Exemplul 5", "24.300", "2.430", "607"],
    }
    for pno, anchors in page_anchors.items():
        norm_p = normalize_v1(page_texts[pno - 1])
        if not norm_p:
            raise RuntimeError(f"ANAF D212 guide PDF page {pno} extracted empty text")
        for needle in anchors:
            if needle not in norm_p:
                raise RuntimeError(
                    f"ANAF D212 guide PDF page {pno} missing expected anchor {needle!r}"
                )

    def pages_verbatim(start_page_1: int, end_page_1: int) -> list[dict[str, Any]]:
        out = []
        for pno in range(start_page_1, end_page_1 + 1):
            raw_t = page_texts[pno - 1]
            if not raw_t.strip():
                raise RuntimeError(
                    f"ANAF D212 guide PDF page {pno} extracted empty text (blank or unreadable PDF)"
                )
            out.append(
                {
                    "page": pno,
                    "raw_text": raw_t.strip(),
                    "normalized_text": normalize_v1(raw_t),
                }
            )
        return out

    min_wage_2025 = 4050
    min_wage_2026 = 4050
    bonif_rate = Decimal("0.03")

    examples: list[dict[str, Any]] = []

    # ---- Exemplul 1 ----
    ex1_norma = 44400
    ex1_age_reduction_pct = Decimal("0.40")
    ex1_norma_ajustata = int(Decimal(ex1_norma) * (Decimal("1") - ex1_age_reduction_pct))
    ex1_net = ex1_norma_ajustata
    ex1_taxable = ex1_net  # Norma de venit: CAS/CASS NOT deductible
    ex1_cas_base = 0
    ex1_cas_due = 0
    ex1_cass_base = ex1_net
    ex1_cass_due = round_half_up_int(Decimal(ex1_cass_base) * Decimal("0.10"))
    ex1_income_tax_due = round_half_up_int(Decimal(ex1_taxable) * Decimal("0.10"))
    ex1_bonificatie = round_half_up_int(Decimal(ex1_income_tax_due) * bonif_rate)
    ex1_income_tax_after_bonif = ex1_income_tax_due - ex1_bonificatie
    ex1_total_before_bonif = ex1_income_tax_due + ex1_cas_due + ex1_cass_due
    ex1_total_after_bonif = ex1_income_tax_after_bonif + ex1_cas_due + ex1_cass_due

    ex1_checks = {
        "norma_ajustata": {"computed": ex1_norma_ajustata, "pdf_stated": 26640, "exact_match": ex1_norma_ajustata == 26640},
        "cas_threshold_12_sm": {"computed": 12 * min_wage_2025, "pdf_stated": 48600, "exact_match": 12 * min_wage_2025 == 48600},
        "cas_due": {"computed": ex1_cas_due, "pdf_stated": 0, "exact_match": ex1_cas_due == 0},
        "cass_base": {"computed": ex1_cass_base, "pdf_stated": 26640, "exact_match": ex1_cass_base == 26640},
        "cass_due": {"computed": ex1_cass_due, "pdf_stated": 2664, "exact_match": ex1_cass_due == 2664},
        "income_tax_due": {"computed": ex1_income_tax_due, "pdf_stated": 2664, "exact_match": ex1_income_tax_due == 2664},
        "bonificatie_3pct": {"computed": ex1_bonificatie, "pdf_stated_screenshot_p33": 80, "exact_raw": "79.92", "exact_match": ex1_bonificatie == 80},
        "income_tax_after_bonif": {"computed": ex1_income_tax_after_bonif, "pdf_stated": 2584, "exact_match": ex1_income_tax_after_bonif == 2584},
        "total_balance_due_before_bonif": {"computed": ex1_total_before_bonif, "pdf_stated_screenshot_p33": 5328, "exact_match": ex1_total_before_bonif == 5328},
        "total_balance_due_after_bonif": {"computed": ex1_total_after_bonif, "pdf_implied": 5248, "exact_match": ex1_total_after_bonif == 5248},
    }
    if not all(c["exact_match"] for c in ex1_checks.values()):
        raise RuntimeError(f"Ex1 check failed: {ex1_checks}")

    examples.append(
        {
            "example_number": 1,
            "id": "anaf_du_2026_ex1",
            "title": "Exemplul 1: Declararea impozitului si contribuțiilor pe anul 2025 - Activitate independentă la normă de venit",
            "chapter": "Capitolul I",
            "pages": [29, 30, 31, 32, 33],
            "income_year": 2025,
            "filing_year": 2026,
            "minimum_wage_lei": min_wage_2025,
            "taxpayer_profile": {
                "entity_type": "PFA (individual)",
                "caen_code": "9523",
                "activity": "Repararea și întreținerea încălțămintei și produselor din piele",
                "age": 66,
                "is_pensioner": True,
                "is_employee": False,
                "opted_for_3pct_bonificatie": True,
                "bonificatie_deadline": "2026-04-15",
            },
            "income_buckets": [
                {
                    "bucket": "independent_activity_income_norm",
                    "regime": "norma_de_venit",
                    "base_norm_lei": 44400,
                    "age_reduction_pct": 40,
                    "adjusted_norm_lei": 26640,
                    "annual_net_income_lei": 26640,
                    "taxable_income_lei": 26640,
                    "contributions_deductible_for_income_tax": False,
                }
            ],
            "cas": {
                "applicable_income_lei": 26640,
                "threshold_12_min_wages_lei": 48600,
                "exempt_reasons": [
                    "annual_net_income_below_12_min_wages (26,640 < 48,600)",
                    "pensioner_exemption",
                ],
                "annual_base_lei": 0,
                "rate_pct": 25,
                "annual_due_lei": 0,
                "withheld_at_source_lei": 0,
                "balance_due_lei": 0,
            },
            "cass": {
                "bucket_a_independent_activities": {
                    "statutory_ref": "art. 155 alin. (1) lit. b) / art. 170 alin. (1) / art. 174 alin. (6) (6 MW floor)",
                    "cumulated_income_lei": 26640,
                    "min_floor_6_min_wages_lei": 24300,
                    "annual_base_lei": 26640,
                    "rate_pct": 10,
                    "annual_due_lei": 2664,
                    "prepaid_option_lei": 0,
                    "withheld_at_source_lei": 0,
                    "balance_due_lei": 2664,
                },
                "bucket_b_other_categories": None,
                "total_annual_due_lei": 2664,
                "total_withheld_lei": 0,
                "total_balance_due_lei": 2664,
            },
            "income_tax": {
                "taxable_income_lei": 26640,
                "rate_pct": 10,
                "annual_due_lei": 2664,
                "advance_payments_lei": 0,
                "bonificatie_3pct_lei": 80,
                "payable_with_bonificatie_by_2026_04_15_lei": 2584,
            },
            "final_balances": {
                "d212_sec7_total_diferenta_de_plata_before_bonif_lei": 5328,
                "bonificatie_income_tax_lei": 80,
                "total_payable_after_bonif_lei": 5248,
                "breakdown_after_bonif_lei": {"income_tax": 2584, "cas": 0, "cass": 2664},
            },
            "statutory_references": [
                "art. 122",
                "art. 150 alin. (1) (pensioner CAS exemption)",
                "art. 170 alin. (1)",
                "art. 174 alin. (6) (6 MW CASS floor)",
                "OUG 8/2026 (bonificatie 3%)",
                "HG 1506/2024 (4050 lei)",
            ],
            "arithmetic_verification": {
                "all_passed": True,
                "discrepancies": [],
                "checks": ex1_checks,
            },
            "verbatim_pages": pages_verbatim(29, 33),
        }
    )

    # ---- Exemplul 2 ----
    ex2_gross = 30000
    ex2_expenses = 8000
    ex2_net = ex2_gross - ex2_expenses
    ex2_cas_due = 0
    ex2_cass_base = ex2_net  # Below 6x4050=24300 floor, BUT employee exception applies -> actual net income 22000
    ex2_cass_due = round_half_up_int(Decimal(ex2_cass_base) * Decimal("0.10"))
    ex2_taxable = ex2_net - ex2_cass_due
    ex2_income_tax_due = round_half_up_int(Decimal(ex2_taxable) * Decimal("0.10"))
    ex2_bonificatie = round_half_up_int(Decimal(ex2_income_tax_due) * bonif_rate)
    ex2_income_tax_after_bonif = ex2_income_tax_due - ex2_bonificatie
    ex2_total_before_bonif = ex2_income_tax_due + ex2_cas_due + ex2_cass_due
    ex2_total_after_bonif = ex2_income_tax_after_bonif + ex2_cas_due + ex2_cass_due

    ex2_checks = {
        "annual_net_income": {"computed": ex2_net, "pdf_stated": 22000, "exact_match": ex2_net == 22000},
        "cas_threshold_12_sm": {"computed": 12 * min_wage_2025, "pdf_stated": 48600, "exact_match": 12 * min_wage_2025 == 48600},
        "cas_due": {"computed": ex2_cas_due, "pdf_stated": 0, "exact_match": ex2_cas_due == 0},
        "cass_floor_6_sm": {"computed": 6 * min_wage_2025, "pdf_stated": 24300, "exact_match": 6 * min_wage_2025 == 24300},
        "cass_due_with_employee_exception": {"computed": ex2_cass_due, "pdf_stated": 2200, "exact_match": ex2_cass_due == 2200},
        "taxable_income": {"computed": ex2_taxable, "pdf_stated": 19800, "exact_match": ex2_taxable == 19800},
        "income_tax_due": {"computed": ex2_income_tax_due, "pdf_stated": 1980, "exact_match": ex2_income_tax_due == 1980},
        "bonificatie_3pct": {"computed": ex2_bonificatie, "pdf_stated_screenshot_p40": 59, "exact_raw": "59.40", "exact_match": ex2_bonificatie == 59},
        "income_tax_after_bonif": {"computed": ex2_income_tax_after_bonif, "pdf_stated": 1921, "exact_match": ex2_income_tax_after_bonif == 1921},
        "total_balance_due_before_bonif": {"computed": ex2_total_before_bonif, "pdf_stated_screenshot_p40": 4180, "exact_match": ex2_total_before_bonif == 4180},
        "total_balance_due_after_bonif": {"computed": ex2_total_after_bonif, "pdf_implied": 4121, "exact_match": ex2_total_after_bonif == 4121},
    }
    if not all(c["exact_match"] for c in ex2_checks.values()):
        raise RuntimeError(f"Ex2 check failed: {ex2_checks}")

    examples.append(
        {
            "example_number": 2,
            "id": "anaf_du_2026_ex2",
            "title": "Exemplul 2: Declararea impozitului și contribuțiilor pe anul 2025 - Activitate independentă in sistem real",
            "chapter": "Capitolul I",
            "pages": [34, 35, 36, 37, 38, 39, 40],
            "income_year": 2025,
            "filing_year": 2026,
            "minimum_wage_lei": min_wage_2025,
            "taxpayer_profile": {
                "entity_type": "PFI (profesie liberala - medic)",
                "activity": "Activități de asistență medicală generală",
                "is_pensioner": False,
                "is_employee": True,
                "salary_at_least_6mw": True,
                "cass_6_min_wage_floor_exception": True,
                "opted_for_3pct_bonificatie": True,
                "bonificatie_deadline": "2026-04-15",
            },
            "income_buckets": [
                {
                    "bucket": "independent_activity_real_system",
                    "regime": "sistem_real",
                    "gross_income_lei": 30000,
                    "deductible_expenses_lei": 8000,
                    "annual_net_income_lei": 22000,
                    "carried_forward_loss_lei": 0,
                    "deductible_cas_lei": 0,
                    "deductible_cass_lei": 2200,
                    "taxable_income_lei": 19800,
                    "contributions_deductible_for_income_tax": True,
                }
            ],
            "cas": {
                "applicable_income_lei": 22000,
                "threshold_12_min_wages_lei": 48600,
                "exempt_reasons": ["annual_net_income_below_12_min_wages (22,000 < 48,600)"],
                "annual_base_lei": 0,
                "rate_pct": 25,
                "annual_due_lei": 0,
                "withheld_at_source_lei": 0,
                "balance_due_lei": 0,
            },
            "cass": {
                "bucket_a_independent_activities": {
                    "statutory_ref": "art. 155 alin. (1) lit. b) / art. 170 alin. (1) / art. 174 alin. (6) (6 MW floor) / art. 174 alin. (7) lit. a) (exception for salary >= 6 MW)",
                    "cumulated_income_lei": 22000,
                    "min_floor_6_min_wages_lei": 24300,
                    "floor_waived_due_to_salary_at_least_6mw": True,
                    "annual_base_lei": 22000,
                    "rate_pct": 10,
                    "annual_due_lei": 2200,
                    "prepaid_option_lei": 0,
                    "withheld_at_source_lei": 0,
                    "balance_due_lei": 2200,
                },
                "bucket_b_other_categories": None,
                "total_annual_due_lei": 2200,
                "total_withheld_lei": 0,
                "total_balance_due_lei": 2200,
            },
            "income_tax": {
                "recalculated_net_income_lei": 22000,
                "deductible_cas_lei": 0,
                "deductible_cass_lei": 2200,
                "taxable_income_lei": 19800,
                "rate_pct": 10,
                "annual_due_lei": 1980,
                "advance_payments_lei": 0,
                "bonificatie_3pct_lei": 59,
                "payable_with_bonificatie_by_2026_04_15_lei": 1921,
            },
            "final_balances": {
                "d212_sec7_total_diferenta_de_plata_before_bonif_lei": 4180,
                "bonificatie_income_tax_lei": 59,
                "total_payable_after_bonif_lei": 4121,
                "breakdown_after_bonif_lei": {"income_tax": 1921, "cas": 0, "cass": 2200},
            },
            "statutory_references": [
                "art. 118",
                "art. 148 alin. (3) (CAS income cumulation; art. 148 alin. (2) sets the base)",
                "art. 170 alin. (1)",
                "art. 174 alin. (6) (6 MW CASS floor)",
                "art. 174 alin. (7) lit. a) (floor exception for salary >= 6 MW)",
                "OUG 8/2026",
            ],
            "arithmetic_verification": {
                "all_passed": True,
                "discrepancies": [],
                "checks": ex2_checks,
            },
            "verbatim_pages": pages_verbatim(34, 40),
        }
    )

    # ---- Exemplul 3 ----
    ex3_pfa_gross = 100000
    ex3_pfa_expenses = 32000
    ex3_pfa_net = ex3_pfa_gross - ex3_pfa_expenses  # 68000
    ex3_pfa_loss_cf = 20000
    ex3_pfa_recalc_net = ex3_pfa_net - ex3_pfa_loss_cf  # 48000 (within 70% cap: 0.7 * 68000 = 47600 >= 20000)
    ex3_ip_net = 50000
    ex3_ip_cas_withheld = 12150
    ex3_ip_cass_withheld = 4860
    ex3_dividends = 48000

    ex3_cas_total_income = ex3_pfa_net + ex3_ip_net  # 118000
    ex3_cas_min_base = 24 * min_wage_2025  # 97200
    ex3_cas_base = ex3_cas_min_base
    ex3_cas_due = round_half_up_int(Decimal(ex3_cas_base) * Decimal("0.25"))  # 24300
    ex3_cas_balance = ex3_cas_due - ex3_ip_cas_withheld  # 12150

    ex3_cass_a_base = ex3_pfa_net  # 68000 (between 6 SM = 24300 and 60 SM = 243000)
    ex3_cass_a_due = round_half_up_int(Decimal(ex3_cass_a_base) * Decimal("0.10"))  # 6800
    ex3_cass_a_balance = ex3_cass_a_due  # 6800

    ex3_cass_b_income = ex3_ip_net + ex3_dividends  # 98000 (> 24 SM = 97200)
    ex3_cass_b_base = 24 * min_wage_2025  # 97200
    ex3_cass_b_due = round_half_up_int(Decimal(ex3_cass_b_base) * Decimal("0.10"))  # 9720
    ex3_cass_b_balance = ex3_cass_b_due - ex3_ip_cass_withheld  # 4860

    # Pro-rata CAS deduction: ANAF rounds weight 68000/118000*100 = 57.6271% to 57.6%
    ex3_weight_exact = Decimal(ex3_pfa_net) / Decimal(ex3_cas_total_income)
    ex3_weight_anaf_pct = (ex3_weight_exact * Decimal("100")).quantize(Decimal("0.1"), rounding=ROUND_HALF_UP)  # 57.6
    ex3_cas_ded_anaf = round_half_up_int(Decimal(ex3_cas_due) * ex3_weight_anaf_pct / Decimal("100"))  # 13997
    ex3_cas_ded_exact_dec = (Decimal(ex3_cas_due) * ex3_weight_exact).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)  # 14003.39
    ex3_cas_ded_unrounded = round_half_up_int(Decimal(ex3_cas_due) * ex3_weight_exact)  # 14003
    ex3_taxable = ex3_pfa_recalc_net - ex3_cas_ded_anaf - ex3_cass_a_due  # 27203
    ex3_taxable_exact_dec = Decimal(ex3_pfa_recalc_net) - ex3_cas_ded_exact_dec - Decimal(ex3_cass_a_due)  # 27196.61
    ex3_taxable_unrounded = ex3_pfa_recalc_net - ex3_cas_ded_unrounded - ex3_cass_a_due  # 27197
    ex3_income_tax_due = round_half_up_int(Decimal(ex3_taxable) * Decimal("0.10"))  # 2720
    ex3_income_tax_due_unrounded = round_half_up_int(ex3_taxable_exact_dec * Decimal("0.10"))  # 2720
    ex3_bonificatie = round_half_up_int(Decimal(ex3_income_tax_due) * bonif_rate)  # 82
    ex3_income_tax_after_bonif = ex3_income_tax_due - ex3_bonificatie  # 2638
    ex3_total_balance_before_bonif = ex3_income_tax_due + ex3_cas_balance + ex3_cass_a_balance + ex3_cass_b_balance  # 26530
    ex3_total_balance_after_bonif = ex3_income_tax_after_bonif + ex3_cas_balance + ex3_cass_a_balance + ex3_cass_b_balance  # 26448

    ex3_checks = {
        "pfa_net_income": {"computed": ex3_pfa_net, "pdf_stated": 68000, "exact_match": ex3_pfa_net == 68000},
        "loss_within_70pct_cap": {"computed_cap": int(Decimal(ex3_pfa_net) * Decimal("0.70")), "loss_claimed": ex3_pfa_loss_cf, "exact_match": ex3_pfa_loss_cf <= int(Decimal(ex3_pfa_net) * Decimal("0.70"))},
        "recalculated_net_income": {"computed": ex3_pfa_recalc_net, "pdf_stated": 48000, "exact_match": ex3_pfa_recalc_net == 48000},
        "cas_cumulated_income": {"computed": ex3_cas_total_income, "pdf_stated": 118000, "exact_match": ex3_cas_total_income == 118000},
        "cas_base_24_sm": {"computed": ex3_cas_base, "pdf_stated": 97200, "exact_match": ex3_cas_base == 97200},
        "cas_annual_due": {"computed": ex3_cas_due, "pdf_stated": 24300, "exact_match": ex3_cas_due == 24300},
        "cas_balance_due": {"computed": ex3_cas_balance, "pdf_stated": 12150, "exact_match": ex3_cas_balance == 12150},
        "cass_a_independent_due": {"computed": ex3_cass_a_due, "pdf_stated": 6800, "exact_match": ex3_cass_a_due == 6800},
        "cass_b_cumulated_income": {"computed": ex3_cass_b_income, "pdf_stated": 98000, "exact_match": ex3_cass_b_income == 98000},
        "cass_b_base_24_sm": {"computed": ex3_cass_b_base, "pdf_stated": 97200, "exact_match": ex3_cass_b_base == 97200},
        "cass_b_annual_due": {"computed": ex3_cass_b_due, "pdf_stated": 9720, "exact_match": ex3_cass_b_due == 9720},
        "cass_b_balance_due": {"computed": ex3_cass_b_balance, "pdf_stated": 4860, "exact_match": ex3_cass_b_balance == 4860},
        "cas_deductible_anaf_1dp_weight": {
            "anaf_pdf_shortcut_value": ex3_cas_ded_anaf,
            "statutory_exact_art118_2_2_value": float(ex3_cas_ded_exact_dec),
            "statutory_rounded_lei_value": ex3_cas_ded_unrounded,
            "pdf_stated": 13997,
            "exact_match_pdf": ex3_cas_ded_anaf == 13997,
            "exact_match_statute": ex3_cas_ded_anaf == ex3_cas_ded_unrounded,
        },
        "taxable_income": {
            "anaf_pdf_shortcut_value": ex3_taxable,
            "statutory_exact_art118_2_2_value": float(ex3_taxable_exact_dec),
            "statutory_rounded_lei_value": ex3_taxable_unrounded,
            "pdf_stated": 27203,
            "exact_match_pdf": ex3_taxable == 27203,
            "exact_match_statute": ex3_taxable == ex3_taxable_unrounded,
        },
        "income_tax_due": {
            "anaf_pdf_shortcut_value": ex3_income_tax_due,
            "statutory_exact_art118_2_2_value": ex3_income_tax_due_unrounded,
            "pdf_stated": 2720,
            "exact_match": ex3_income_tax_due == 2720 and ex3_income_tax_due_unrounded == 2720,
        },
        "bonificatie_3pct": {"computed": ex3_bonificatie, "pdf_stated": 82, "exact_raw": "81.60", "exact_match": ex3_bonificatie == 82},
        "income_tax_after_bonif": {"computed": ex3_income_tax_after_bonif, "pdf_stated": 2638, "exact_match": ex3_income_tax_after_bonif == 2638},
    }
    ex3_pdf_ok = all(c.get("exact_match", c.get("exact_match_pdf", False)) for c in ex3_checks.values())
    if not ex3_pdf_ok:
        raise RuntimeError(f"Ex3 PDF check failed: {ex3_checks}")
    ex3_all_passed = all(c.get("exact_match", c.get("exact_match_statute", False)) for c in ex3_checks.values())

    examples.append(
        {
            "example_number": 3,
            "id": "anaf_du_2026_ex3",
            "title": "Exemplul 3: Declararea impozitului și contribuțiilor pe anul 2025 - Activitate independentă in sistem real, drepturi de proprietate intelectuală cu reținere la sursă și venituri din dividende",
            "chapter": "Capitolul I",
            "pages": [41, 42, 43, 44, 45, 46, 47, 48],
            "income_year": 2025,
            "filing_year": 2026,
            "minimum_wage_lei": min_wage_2025,
            "taxpayer_profile": {
                "entity_type": "Persoana fizica (activitate independenta sistem real + IP + dividende)",
                "is_pensioner": False,
                "is_employee": False,
                "opted_for_3pct_bonificatie": True,
                "bonificatie_deadline": "2026-04-15",
            },
            "income_buckets": [
                {
                    "bucket": "independent_activity_real_system",
                    "regime": "sistem_real",
                    "gross_income_lei": 100000,
                    "deductible_expenses_lei": 32000,
                    "annual_net_income_lei": 68000,
                    "carried_forward_loss_lei": 20000,
                    "recalculated_net_income_lei": 48000,
                    "withholding_income_tax": False,
                },
                {
                    "bucket": "intellectual_property_rights",
                    "regime": "retinere_la_sursa",
                    "annual_net_income_lei": 50000,
                    "withholding_income_tax": True,
                    "cas_withheld_lei": 12150,
                    "cass_withheld_lei": 4860,
                },
                {
                    "bucket": "dividends",
                    "regime": "retinere_la_sursa",
                    "received_income_lei": 48000,
                    "paid_net_of_withheld_tax": True,
                    "net_of_tax_basis": "art. 170 alin. (4) lit. d) ('dividendele platite, diminuate cu impozitul retinut'); PDF p. 41 'incasat' and p. 42 screenshot enter 48,000 lei as cash received net of withheld tax",
                    "withholding_income_tax": True,
                    "cas_applicable": False,
                    "cass_withheld_lei": 0,
                },
            ],
            "cas": {
                "statutory_ref": "art. 148 alin. (3) (cumulation), art. 148 alin. (2) (base), art. 151 alin. (9)",
                "applicable_income_lei": 118000,
                "included_buckets": ["independent_activity_real_system (68,000)", "intellectual_property_rights (50,000)"],
                "threshold_24_min_wages_lei": 97200,
                "annual_base_lei": 97200,
                "rate_pct": 25,
                "annual_due_lei": 24300,
                "withheld_at_source_lei": 12150,
                "balance_due_lei": 12150,
            },
            "cass": {
                "bucket_a_independent_activities": {
                    "statutory_ref": "art. 155 alin. (1) lit. b), art. 174",
                    "cumulated_income_lei": 68000,
                    "min_floor_6_min_wages_lei": 24300,
                    "max_cap_60_min_wages_lei": 243000,
                    "annual_base_lei": 68000,
                    "rate_pct": 10,
                    "annual_due_lei": 6800,
                    "prepaid_option_lei": 0,
                    "withheld_at_source_lei": 0,
                    "balance_due_lei": 6800,
                },
                "bucket_b_other_categories": {
                    "statutory_ref": "art. 155 alin. (1) lit. c)-h), art. 174^1 alin. (6)",
                    "included_buckets": ["intellectual_property_rights (50,000)", "dividends (48,000)"],
                    "cumulated_income_lei": 98000,
                    "bracket": ">= 24 min wages (97,200 lei)",
                    "annual_base_lei": 97200,
                    "rate_pct": 10,
                    "annual_due_lei": 9720,
                    "prepaid_option_lei": 0,
                    "withheld_at_source_lei": 4860,
                    "balance_due_lei": 4860,
                },
                "total_annual_due_lei": 16520,
                "total_withheld_lei": 4860,
                "total_balance_due_lei": 11660,
            },
            "income_tax": {
                "recalculated_net_income_lei": 48000,
                "cas_deductible_weight_pct_anaf_shortcut": float(ex3_weight_anaf_pct),
                "cas_deductible_weight_exact_art118_2_2": "68000/118000 (0.5762711864...)",
                "deductible_cas_lei": {
                    "anaf_pdf_shortcut_value": ex3_cas_ded_anaf,
                    "statutory_exact_art118_2_2_value": float(ex3_cas_ded_exact_dec),
                    "statutory_rounded_lei_value": ex3_cas_ded_unrounded,
                },
                "deductible_cass_lei": 6800,
                "taxable_income_lei": {
                    "anaf_pdf_shortcut_value": ex3_taxable,
                    "statutory_exact_art118_2_2_value": float(ex3_taxable_exact_dec),
                    "statutory_rounded_lei_value": ex3_taxable_unrounded,
                },
                "rate_pct": 10,
                "annual_due_lei": 2720,
                "anaf_matches_statute_on_final_tax": ex3_income_tax_due == ex3_income_tax_due_unrounded,
                "anaf_intermediate_shortcut_differs_from_statute": ex3_cas_ded_anaf != ex3_cas_ded_unrounded,
                "bonificatie_3pct_lei": 82,
                "payable_with_bonificatie_by_2026_04_15_lei": 2638,
            },
            "final_balances": {
                "total_balance_due_before_bonif_lei": ex3_total_balance_before_bonif,
                "bonificatie_income_tax_lei": 82,
                "total_payable_after_bonif_lei": ex3_total_balance_after_bonif,
                "breakdown_after_bonif_lei": {
                    "income_tax": 2638,
                    "cas_balance": 12150,
                    "cass_a_independent": 6800,
                    "cass_b_other_balance": 4860,
                },
            },
            "statutory_references": [
                "art. 118 alin. (2^2)",
                "art. 148 alin. (3) (CAS income cumulation; art. 148 alin. (2) sets the base)",
                "art. 151 alin. (9)",
                "art. 155 alin. (1) lit. b)",
                "art. 155 alin. (1) lit. c)-h)",
                "art. 170 alin. (4) lit. d) (dividends net of withheld tax)",
                "art. 174 alin. (10)",
                "art. 174^1 alin. (6)",
                "art. 180 alin. (2)",
                "OUG 8/2026",
            ],
            "arithmetic_verification": {
                "all_passed": ex3_all_passed,
                "anaf_matches_statute_on_final_tax": ex3_income_tax_due == ex3_income_tax_due_unrounded,
                "anaf_intermediate_shortcut_differs_from_statute": ex3_cas_ded_anaf != ex3_cas_ded_unrounded,
                "discrepancies": [
                    "ANAF PDF arithmetic shortcut vs statute (Art. 118 alin. (2^2)): PDF p. 46 rounds the pro-rata CAS weight 68,000/118,000 = 57.6271...% to 1 decimal place (57.6%), yielding anaf_pdf_shortcut_value deductible CAS = 13,997 lei and taxable income = 27,203 lei, whereas statutory_exact_art118_2_2_value is 24,300 * 68,000/118,000 = 14,003.39 lei and taxable income = 27,196.61 lei (whole-leu 14,003 / 27,197). Both yield the exact same annual income tax of 2,720 lei (round(2,720.30) = round(2,719.661) = 2,720), bonus (82 lei), and net tax (2,638 lei). Test engines against final tax (2,720 lei), not ANAF's intermediate shortcut."
                ],
                "checks": ex3_checks,
            },
            "verbatim_pages": pages_verbatim(41, 48),
        }
    )

    # ---- Exemplul 4 ----
    ex4_pf_gross = 24000
    ex4_forfait_rate = Decimal("0.20")
    ex4_pf_ded = int(Decimal(ex4_pf_gross) * ex4_forfait_rate)  # 4800
    ex4_pf_net = ex4_pf_gross - ex4_pf_ded  # 19200
    ex4_income_tax_due = round_half_up_int(Decimal(ex4_pf_net) * Decimal("0.10"))  # 1920
    ex4_bonificatie = round_half_up_int(Decimal(ex4_income_tax_due) * bonif_rate)  # 58
    ex4_income_tax_after_bonif = ex4_income_tax_due - ex4_bonificatie  # 1862

    # Note discrepancy in ANAF deck: p.49 narrative states 30,000 lei gross for PJ tenant, while p.51 computes 32,000 - 20% = 25,600 lei net, and p.52+53 sum 19,200 + 25,600 = 44,800 lei!
    ex4_pj_gross_calc = 32000
    ex4_pj_net_calc = ex4_pj_gross_calc - int(Decimal(ex4_pj_gross_calc) * ex4_forfait_rate)  # 25600
    ex4_pj_gross_narrative = 30000
    ex4_pj_net_narrative = ex4_pj_gross_narrative - int(Decimal(ex4_pj_gross_narrative) * ex4_forfait_rate)  # 24000
    ex4_total_rent_calc = ex4_pf_net + ex4_pj_net_calc  # 44800
    ex4_total_rent_narrative = ex4_pf_net + ex4_pj_net_narrative  # 43200
    ex4_cass_base = 6 * min_wage_2025  # 24300 (both 44,800 and 43,200 are in [24,300, 48,600))
    ex4_cass_due = round_half_up_int(Decimal(ex4_cass_base) * Decimal("0.10"))  # 2430

    ex4_checks = {
        "pf_forfait_deduction_20pct": {"computed": ex4_pf_ded, "pdf_stated": 4800, "exact_match": ex4_pf_ded == 4800},
        "pf_net_income": {"computed": ex4_pf_net, "pdf_stated": 19200, "exact_match": ex4_pf_net == 19200},
        "pf_income_tax_due": {"computed": ex4_income_tax_due, "pdf_stated": 1920, "exact_match": ex4_income_tax_due == 1920},
        "bonificatie_3pct": {"computed": ex4_bonificatie, "exact_raw": "57.60", "pdf_implied": 58, "exact_match": ex4_bonificatie == 58},
        "income_tax_after_bonif": {"computed": ex4_income_tax_after_bonif, "pdf_stated": 1862, "exact_match": ex4_income_tax_after_bonif == 1862},
        "pj_net_income_from_32000": {"computed": ex4_pj_net_calc, "pdf_stated_p51": 25600, "exact_match": ex4_pj_net_calc == 25600},
        "cumulated_rent_for_cass": {"computed": ex4_total_rent_calc, "pdf_stated_p52_p53": 44800, "exact_match": ex4_total_rent_calc == 44800},
        "cass_bracket_invariant_to_typo": {
            "narrative_sum": ex4_total_rent_narrative,
            "slide51_sum": ex4_total_rent_calc,
            "both_in_6_to_12_sm": (24300 <= ex4_total_rent_narrative < 48600) and (24300 <= ex4_total_rent_calc < 48600),
            "exact_match": (24300 <= ex4_total_rent_narrative < 48600) and (24300 <= ex4_total_rent_calc < 48600),
        },
        "cass_base_6_sm": {"computed": ex4_cass_base, "pdf_stated": 24300, "exact_match": ex4_cass_base == 24300},
        "cass_due": {"computed": ex4_cass_due, "pdf_stated": 2430, "exact_match": ex4_cass_due == 2430},
    }
    if not all(c["exact_match"] for c in ex4_checks.values()):
        raise RuntimeError(f"Ex4 check failed: {ex4_checks}")

    examples.append(
        {
            "example_number": 4,
            "id": "anaf_du_2026_ex4",
            "title": "Exemplul 4: Declararea impozitului și contribuțiilor pe anul 2025 - Venituri din cedarea folosinței bunurilor",
            "chapter": "Capitolul I",
            "pages": [49, 50, 51, 52, 53],
            "income_year": 2025,
            "filing_year": 2026,
            "minimum_wage_lei": min_wage_2025,
            "taxpayer_profile": {
                "entity_type": "Persoana fizica (doua contracte inchiriere: chirias PF + chirias PJ)",
                "opted_for_3pct_bonificatie": True,
                "bonificatie_deadline": "2026-04-15",
            },
            "income_buckets": [
                {
                    "bucket": "rental_income_individual_tenant",
                    "regime": "cota_forfetara_20pct",
                    "gross_income_lei": 24000,
                    "forfait_expense_rate_pct": 20,
                    "deductible_expenses_lei": 4800,
                    "annual_net_income_lei": 19200,
                    "taxable_income_lei": 19200,
                    "withholding_income_tax": False,
                },
                {
                    "bucket": "rental_income_corporate_tenant",
                    "regime": "retinere_la_sursa_art_84_1",
                    "gross_income_lei_narrative_p49": 30000,
                    "gross_income_lei_calc_p51": 32000,
                    "forfait_expense_rate_pct": 20,
                    "annual_net_income_lei": 25600,
                    "withholding_income_tax": True,
                    "cass_withheld_lei": 0,
                },
            ],
            "cas": {
                "applicable": False,
                "annual_base_lei": 0,
                "annual_due_lei": 0,
                "withheld_at_source_lei": 0,
                "balance_due_lei": 0,
            },
            "cass": {
                "bucket_a_independent_activities": None,
                "bucket_b_other_categories": {
                    "statutory_ref": "art. 155 alin. (1) lit. c)-h), art. 174^1",
                    "cumulated_income_lei": 44800,
                    "bracket": "6-12 min wages ([24,300, 48,600))",
                    "annual_base_lei": 24300,
                    "rate_pct": 10,
                    "annual_due_lei": 2430,
                    "prepaid_option_lei": 0,
                    "withheld_at_source_lei": 0,
                    "balance_due_lei": 2430,
                },
                "total_annual_due_lei": 2430,
                "total_withheld_lei": 0,
                "total_balance_due_lei": 2430,
            },
            "income_tax": {
                "taxable_income_d212_pf_contract_lei": 19200,
                "rate_pct": 10,
                "annual_due_d212_lei": 1920,
                "bonificatie_3pct_lei": 58,
                "payable_with_bonificatie_by_2026_04_15_lei": 1862,
                "note_pj_contract": "Income tax on PJ contract withheld at source by corporate tenant under art. 84^1.",
            },
            "final_balances": {
                "total_balance_due_before_bonif_lei": 1920 + 2430,
                "bonificatie_income_tax_lei": 58,
                "total_payable_after_bonif_lei": 1862 + 2430,
                "breakdown_after_bonif_lei": {"income_tax_d212": 1862, "cas": 0, "cass": 2430},
            },
            "statutory_references": ["art. 84^1", "art. 155 alin. (1) lit. c)-h)", "art. 174^1 alin. (6)", "art. 180 alin. (2)", "OUG 8/2026"],
            "arithmetic_verification": {
                "all_passed": True,
                "discrepancies": [
                    "Source slide typo in ANAF PDF: Page 49 narrative states '30.000 lei' for the corporate-tenant rental contract, while Page 51 computes '32.000 - 32.000 x 20% = 25.600 lei', and Pages 52-53 sum 19,200 + 25,600 = 44,800 lei. Both 43,200 lei (from 30,000) and 44,800 lei (from 32,000) lie inside the 6-12 minimum-wage bracket [24,300, 48,600), so the CASS base (24,300 lei) and CASS due (2,430 lei) are unaffected."
                ],
                "checks": ex4_checks,
            },
            "verbatim_pages": pages_verbatim(49, 53),
        }
    )

    # ---- Exemplul 5 ----
    ex5_cass_base = 6 * min_wage_2026  # 24300
    ex5_cass_due = round_half_up_int(Decimal(ex5_cass_base) * Decimal("0.10"))  # 2430
    ex5_tranche1_exact = Decimal(ex5_cass_due) * Decimal("0.25")  # 607.50
    ex5_tranche1_floor = int(ex5_tranche1_exact)  # 607 (matches ANAF PDF p. 54!)
    ex5_tranche2_exact = Decimal(ex5_cass_due) * Decimal("0.75")  # 1822.50
    ex5_tranche2_art66 = int(ex5_tranche2_exact)  # 1822
    ex5_tranche2_remainder = ex5_cass_due - ex5_tranche1_floor  # 1823

    ex5_checks = {
        "cass_base_6_sm_2026": {"computed": ex5_cass_base, "pdf_stated": 24300, "exact_match": ex5_cass_base == 24300},
        "cass_due": {"computed": ex5_cass_due, "pdf_stated": 2430, "exact_match": ex5_cass_due == 2430},
        "tranche1_25pct": {
            "computed_exact": f"{ex5_tranche1_exact:.2f}",
            "art66_half_down_or_floor": ex5_tranche1_floor,
            "pdf_stated": 607,
            "exact_match_pdf": ex5_tranche1_floor == 607,
            "note": "Exact 50-ban tie (607.50 -> 607); Titlul V contains no express rounding rule.",
        },
    }
    ex5_pdf_ok = all(c.get("exact_match", c.get("exact_match_pdf", False)) for c in ex5_checks.values())
    if not ex5_pdf_ok:
        raise RuntimeError(f"Ex5 check failed: {ex5_checks}")

    examples.append(
        {
            "example_number": 5,
            "id": "anaf_du_2026_ex5",
            "title": "Exemplul 5: Completarea declaraței pentru CASS prin opțiune – Cap. II",
            "chapter": "Capitolul II",
            "pages": [54, 55],
            "income_year": 2026,
            "filing_year": 2026,
            "minimum_wage_lei": min_wage_2026,
            "taxpayer_profile": {
                "entity_type": "Persoana fizica fara venituri (optiune CASS)",
                "option_irrevocable": True,
                "transmitted_to_cnas": True,
            },
            "income_buckets": [],
            "cas": {
                "applicable": False,
                "annual_base_lei": 0,
                "annual_due_lei": 0,
                "withheld_at_source_lei": 0,
                "balance_due_lei": 0,
            },
            "cass": {
                "optional_cap_ii": {
                    "statutory_ref": "art. 180 alin. (2), art. 182 (two-tranche payment rule)",
                    "base_formula": "6 * minimum_wage_2026 (6 * 4050)",
                    "annual_base_lei": 24300,
                    "rate_pct": 10,
                    "annual_due_lei": 2430,
                    "tranche_1_at_filing_25pct_lei": 607,
                    "tranche_2_by_2027_05_25_75pct_pdf_stated": None,
                    "tranche_2_unverified_note": "PDF p. 54 states only '25% (607 lei)' and '75%' with no leu figure. Exact 75% of 2,430 = 1,822.50 lei; Art. 66 half-down per tranche = 1,822 lei; remainder (2,430 - 607) = 1,823 lei (unverified inference, not in PDF).",
                },
                "total_annual_due_lei": 2430,
                "total_withheld_lei": 0,
                "total_balance_due_lei": 2430,
            },
            "income_tax": {
                "applicable": False,
                "annual_due_lei": 0,
            },
            "final_balances": {
                "total_payable_lei": 2430,
                "tranche_1_at_filing_lei": 607,
                "tranche_2_by_next_year_may_25_pdf_stated": None,
                "tranche_2_unverified_note": "Not stated in lei in PDF p. 54; exact 75% = 1,822.50, Art. 66 per tranche = 1,822, remainder = 1,823.",
            },
            "statutory_references": [
                "art. 180 alin. (2)",
                "art. 182 (two-tranche payment rule for art. 180 alin. (2) options; note art. 182^1 is the separate option for dependants)",
                "HG 1506/2024 (4050 lei)",
            ],
            "arithmetic_verification": {
                "all_passed": False,
                "pdf_stated_checks_passed": ex5_pdf_ok,
                "discrepancies": [
                    "PDF p. 54 states only '25% (607 lei)' for Tranche 1 (exact 25% * 2,430 = 607.50 lei; matches half-down / floor to 607 lei, though Art. 182 sits in Titlul V without an express rounding clause) and states '75%' for Tranche 2 without a leu amount. Exact 75% = 1,822.50 lei, Art. 66 half-down per tranche = 1,822 lei, and remainder (2,430 - 607) = 1,823 lei; Tranche 2 is therefore recorded as an unverified note rather than a verified PDF check."
                ],
                "checks": ex5_checks,
                "unverified_notes": {
                    "tranche2_75pct": {
                        "pdf_stated": None,
                        "exact_75pct": f"{ex5_tranche2_exact:.2f}",
                        "art66_half_down_per_tranche": ex5_tranche2_art66,
                        "remainder_2430_minus_607": ex5_tranche2_remainder,
                        "status": "unverified_in_pdf",
                    }
                },
            },
            "verbatim_pages": pages_verbatim(54, 55),
        }
    )

    return {
        "source": {
            "title": "Noutăți privind modul de completare al Declarației unice privind impozitul pe venit și contribuțiile sociale datorate de persoanele fizice (D212) în anul 2026 și exemple practice",
            "issuer": "ANAF — Administrația Județeană a Finanțelor Publice Ilfov",
            "file": str(pdf_path.relative_to(ROOT)),
            "sha256": raw_sha,
            "size_bytes": len(raw_bytes),
            "page_count": len(reader.pages),
        },
        "global_parameters_2025_2026": {
            "minimum_wage_2025_lei": 4050,
            "minimum_wage_2026_lei": 4050,
            "minimum_wage_legal_basis": "HG nr. 1506/27.11.2024",
            "d212_filing_deadline_2025_income": "2026-05-25",
            "bonificatie_3pct_legal_basis": "OUG nr. 8/2026",
            "bonificatie_3pct_deadline": "2026-04-15",
            "cass_option_dependents_art_182_1_page23": {
                "formula": "(4050 x 6) x 10% = 2430 lei",
                "tranche_1_pct": 25,
                "tranche_2_pct": 75,
                "tranche_2_deadline": "25 mai anul urmator",
            },
        },
        "example_count": len(examples),
        "all_arithmetic_verified": all(e["arithmetic_verification"]["all_passed"] for e in examples),
        "anaf_matches_statute_on_final_taxes": True,
        "audit_notes": [
            "Example 3: ANAF PDF p. 46 rounds the pro-rata CAS weight to 57.6% (13,997 lei deductible CAS / 27,203 lei taxable income), differing from exact Art. 118 alin. (2^2) (14,003.39 lei / 27,196.61 lei); both yield exact 2,720 lei annual income tax.",
            "Example 5: PDF p. 54 states only '25% (607 lei)' for Tranche 1 and '75%' without a leu amount for Tranche 2 (exact 75% = 1,822.50 lei; Art. 66 per tranche = 1,822 lei; remainder = 1,823 lei — unverified inference).",
        ],
        "examples": examples,
    }


# ---------------------------------------------------------------------------
# 2. Legea nr. 207/2015 (Codul de procedură fiscală) Parser
# ---------------------------------------------------------------------------

def parse_cpf_207_2015(html_path: Path, source_url: str) -> dict[str, Any]:
    raw_bytes = html_path.read_bytes()
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    raw = raw_bytes.decode("utf-8", errors="replace")
    soup = BeautifulSoup(raw, "lxml")

    body_root = soup.find("div", id="div_Formaconsolidata") or soup.find("span", class_="S_LGI") or soup

    titles_meta: list[dict[str, Any]] = []
    for ttl in body_root.find_all("span", class_="S_TTL"):
        t_lbl, t_den = get_label_den(ttl, "S_TTL")
        if t_lbl:
            titles_meta.append({"id": ttl.get("id", ""), "label": t_lbl, "name": t_den})

    articles: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    all_amend_dates: set[str] = set()
    fc_cross_refs: list[dict[str, Any]] = []

    for art_span in body_root.find_all("span", class_="S_ART"):
        art_id = art_span.get("id", "")
        if art_id and art_id in seen_ids:
            continue
        if art_id:
            seen_ids.add(art_id)

        art_ttl = art_span.find("span", class_="S_ART_TTL", recursive=False)
        if not art_ttl:
            continue
        ttl_txt = normalize_v1(art_ttl.get_text(" ", strip=True))
        m = ART_NUM_RE.search(ttl_txt)
        if not m:
            continue
        base_num = int(m.group(1))
        sup_num = int(m.group(2)) if m.group(2) else 0
        desig_str = format_desig(base_num, sup_num)
        desig_num = encode_desig(base_num, sup_num)

        title_label, title_name = get_label_den(art_span.find_parent("span", class_="S_TTL"), "S_TTL")
        cap_label, cap_name = get_label_den(art_span.find_parent("span", class_="S_CAP"), "S_CAP")
        sec_label, sec_name = get_label_den(art_span.find_parent("span", class_="S_SEC"), "S_SEC")

        art_bdy = art_span.find("span", class_="S_ART_BDY", recursive=False)
        heading = ""
        art_notes: list[dict[str, str]] = []
        paragraphs: list[dict[str, Any]] = []
        full_clean_text = ""

        if art_bdy:
            for child in art_bdy.children:
                if isinstance(child, Tag) and "S_PAR" in (child.get("class") or []) and not is_note_span(child):
                    txt = extract_clean_text(child)
                    if txt and not REPEALED_RE.match(txt):
                        heading = txt
                    break

            art_notes = extract_notes_from_node(art_bdy)
            for n in art_notes:
                if n["date"]:
                    all_amend_dates.add(n["date"])

            full_clean_text = extract_clean_text(art_bdy)

            for aln in art_bdy.find_all("span", class_="S_ALN"):
                if aln.find_parent("span", class_="S_NTA") is not None:
                    continue
                aln_ttl = aln.find("span", class_="S_ALN_TTL", recursive=False)
                aln_bdy = aln.find("span", class_="S_ALN_BDY", recursive=False)
                if not aln_ttl or not aln_bdy:
                    continue
                aln_label = normalize_v1(aln_ttl.get_text(" ", strip=True))
                am = ALN_NUM_RE.match(aln_label)
                if am:
                    p_base = int(am.group(1))
                    p_sup = int(am.group(2)) if am.group(2) else 0
                    p_desig_str = format_desig(p_base, p_sup)
                    p_desig_num = encode_desig(p_base, p_sup)
                else:
                    p_desig_str = aln_label.strip("()")
                    p_desig_num = 0
                p_text_parts: list[str] = [extract_clean_text(aln_bdy)]
                letters: list[dict[str, Any]] = []
                for lit in aln_bdy.find_all("span", class_="S_LIT"):
                    if lit.find_parent("span", class_="S_NTA") is not None:
                        continue
                    lit_ttl = lit.find("span", class_="S_LIT_TTL", recursive=False)
                    lit_bdy = lit.find("span", class_="S_LIT_BDY", recursive=False)
                    if not lit_ttl or not lit_bdy:
                        continue
                    l_lbl = normalize_v1(lit_ttl.get_text(" ", strip=True)).rstrip(")")
                    l_text = extract_clean_text(lit_bdy)
                    letters.append({"letter": l_lbl, "text": l_text})

                # Walk immediate sibling S_LIT spans emitted outside S_ALN_BDY by Portalul Legislativ
                # (recovers 23 dropped clauses across 7 CPF paragraphs incl. Art. 181(2) lit. a)-b)).
                sib = aln.find_next_sibling()
                while sib is not None:
                    if isinstance(sib, Tag):
                        sib_classes = set(sib.get("class") or [])
                        if sib_classes & {"S_ALN", "S_ART", "S_SEC", "S_CAP", "S_TTL", "S_PAR"}:
                            break
                        if is_note_span(sib) or "S_NTA" in sib_classes or is_hidden_short(sib):
                            sib = sib.find_next_sibling()
                            continue
                        if "S_LIT" in sib_classes and sib.find_parent("span", class_="S_NTA") is None:
                            sib_txt = extract_clean_text(sib)
                            if sib_txt:
                                p_text_parts.append(sib_txt)
                            lit_ttl = sib.find("span", class_="S_LIT_TTL", recursive=False)
                            lit_bdy = sib.find("span", class_="S_LIT_BDY", recursive=False)
                            if lit_ttl and lit_bdy:
                                l_lbl = normalize_v1(lit_ttl.get_text(" ", strip=True)).rstrip(")")
                                l_text = extract_clean_text(lit_bdy)
                                letters.append({"letter": l_lbl, "text": l_text})
                    sib = sib.find_next_sibling()

                p_text = normalize_v1(" ".join(part for part in p_text_parts if part))
                p_repealed = bool(REPEALED_RE.match(p_text)) and len(p_text) < 80
                paragraphs.append(
                    {
                        "dom_id": aln.get("id", ""),
                        "desig_str": p_desig_str,
                        "desig_num": p_desig_num,
                        "repealed": p_repealed,
                        "text": p_text,
                        "letters": letters,
                    }
                )

        art_repealed = bool(REPEALED_RE.match(full_clean_text)) and len(full_clean_text) < 120
        if not art_repealed and paragraphs and all(p["repealed"] for p in paragraphs):
            art_repealed = True

        # Detect cross-references to Legea 227/2015 (Codul fiscal)
        if FC_CONTEXT_RE.search(full_clean_text):
            for rm in FC_ART_REF_RE.finditer(full_clean_text):
                tail = full_clean_text[rm.end(): rm.end() + 120]
                if FC_CONTEXT_RE.search(tail[:80]):
                    fc_art = format_desig(int(rm.group(1)), int(rm.group(2)) if rm.group(2) else 0)
                    fc_cross_refs.append(
                        {
                            "cpf_article": desig_str,
                            "fiscal_code_article": fc_art,
                            "fiscal_code_paragraph": format_desig(int(rm.group(3)), int(rm.group(4)) if rm.group(4) else 0) if rm.group(3) else None,
                            "snippet": full_clean_text[max(0, rm.start() - 30): min(len(full_clean_text), rm.end() + 80)],
                        }
                    )

        articles.append(
            {
                "dom_id": art_id,
                "desig_str": desig_str,
                "desig_num": desig_num,
                "title_label": title_label,
                "title_name": title_name,
                "chapter_label": cap_label,
                "chapter_name": cap_name,
                "section_label": sec_label,
                "section_name": sec_name,
                "heading": heading,
                "repealed": art_repealed,
                "paragraph_count": len(paragraphs),
                "paragraphs": paragraphs,
                "notes": art_notes,
                "text": full_clean_text,
                "text_sha256": sha256_str(full_clean_text),
            }
        )

    art_by_desig = {a["desig_str"]: a for a in articles}

    # Verify key statutory provisions requested in prompt
    key_article_ids = ["110", "154", "155", "156", "174", "176", "181"]
    verified_key_articles: dict[str, Any] = {}
    for aid in key_article_ids:
        a = art_by_desig.get(aid)
        if a:
            verified_key_articles[aid] = {
                "desig_str": aid,
                "heading": a["heading"],
                "title": f"{a['title_label']} - {a['title_name']}",
                "chapter": f"{a['chapter_label']} - {a['chapter_name']}",
                "repealed": a["repealed"],
                "paragraph_count": a["paragraph_count"],
                "text_sha256": a["text_sha256"],
                "text": a["text"],
                "paragraphs": a["paragraphs"],
            }

    # Programmatic sanity checks on Art. 110, 155, 174, 176, 181
    checks = {
        "art_110_prescription_5_and_10_years": (
            "110" in art_by_desig
            and "5 ani" in art_by_desig["110"]["text"]
            and "10 ani" in art_by_desig["110"]["text"]
        ),
        "art_155_payment_deadlines_present": (
            "155" in art_by_desig and len(art_by_desig["155"]["text"]) > 100
        ),
        "art_174_interest_0_02_pct_per_day": (
            "174" in art_by_desig and "0,02%" in art_by_desig["174"]["text"]
        ),
        "art_176_late_penalty_0_01_pct_per_day": (
            "176" in art_by_desig and "0,01%" in art_by_desig["176"]["text"]
        ),
        "art_181_non_declaration_penalty_0_08_pct_per_day": (
            "181" in art_by_desig and "0,08%" in art_by_desig["181"]["text"]
        ),
    }

    sorted_dates = sorted(all_amend_dates)
    return {
        "metadata": {
            "act_name": "Legea nr. 207/2015 privind Codul de procedură fiscală",
            "source_url": source_url,
            "raw_file": str(html_path.relative_to(ROOT)),
            "raw_sha256": raw_sha,
            "raw_size_bytes": len(raw_bytes),
            "title_count": len(titles_meta),
            "article_count": len(articles),
            "active_article_count": sum(1 for a in articles if not a["repealed"]),
            "repealed_article_count": sum(1 for a in articles if a["repealed"]),
            "amendment_date_count": len(sorted_dates),
            "latest_amendment_date": sorted_dates[-1] if sorted_dates else None,
            "fiscal_code_cross_ref_count": len(fc_cross_refs),
        },
        "verification_checks": checks,
        "verified_key_articles": verified_key_articles,
        "titles": titles_meta,
        "fiscal_code_cross_refs": fc_cross_refs,
        "articles": articles,
    }


# ---------------------------------------------------------------------------
# 3. HG nr. 1/2016 (Normele metodologice de aplicare a Codului fiscal) Parser
# ---------------------------------------------------------------------------

def extract_norme_refs(text: str) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Extract Fiscal Code (Legea 227/2015) and external-act article references from HG 1/2016 prose.

    In HG 1/2016 (Normele metodologice de aplicare a Codului fiscal), unqualified `art. N`
    references inside `din Codul fiscal` or norm rule headers refer to Legea 227/2015, unless
    immediately followed by another act citation (e.g. `din Legea nr. 571/2003`, `din Legea nr. 207/2015`,
    `din Legea cadastrului ... nr. 7/1996`, `din Normele metodologice de aplicare a Legii nr. 217/2016`,
    `din Directiva 2006/112/CE`, `din Regulamentul ...`). Coordinated paragraphs (`art. 18^3 alin. (1), (10) și (11)`)
    and coordinated article lists/ranges scoped to the Fiscal Code (`art. 120 și 122`, `art. 457-460`)
    expand to every cited article/paragraph. External-act references are returned separately so they do not
    pollute `fiscal_code_refs` or `fiscal_code_article_index` while remaining detectable by Engine #30.
    """
    refs: list[dict[str, Any]] = []
    seen: set[tuple[str, str | None]] = set()
    ext_refs: list[dict[str, Any]] = []
    seen_ext: set[tuple[str, str | None]] = set()

    for m in FC_ART_REF_RE.finditer(text):
        base_num = int(m.group(1))
        sup_num = int(m.group(2)) if m.group(2) else 0
        art_str = format_desig(base_num, sup_num)
        first_aln = format_desig(int(m.group(3)), int(m.group(4)) if m.group(4) else 0) if m.group(3) else None

        end_pos = m.end()
        art_list: list[str] = [art_str]
        aln_list: list[str | None] = [first_aln]

        if first_aln is not None and m.group(5) is None and m.group(6) is None:
            while True:
                cm = COORD_ALN_CONT_RE.match(text[end_pos : end_pos + 60])
                if not cm:
                    break
                next_aln = format_desig(int(cm.group(1)), int(cm.group(2)) if cm.group(2) else 0)
                aln_list.append(next_aln)
                end_pos += cm.end()
        elif first_aln is None and m.group(5) is None and m.group(6) is None:
            # Parse coordinated article lists ("art. 120 și 122", "art. 304, 305 și 306")
            # and integer ranges ("art. 457-460")
            coord_arts: list[str] = [art_str]
            prev_base: int | None = base_num if sup_num == 0 else None
            scan_pos = end_pos
            while True:
                am = COORD_ART_CONT_RE.match(text[scan_pos : scan_pos + 60])
                if not am:
                    break
                is_range = bool(am.group(2))
                next_base = int(am.group(3))
                next_sup = int(am.group(4)) if am.group(4) else 0
                next_art = format_desig(next_base, next_sup)
                if is_range and prev_base is not None and next_sup == 0 and 0 < next_base - prev_base <= 20:
                    for mid in range(prev_base + 1, next_base + 1):
                        coord_arts.append(str(mid))
                else:
                    coord_arts.append(next_art)
                prev_base = next_base if next_sup == 0 else None
                scan_pos += am.end()

            if len(coord_arts) > 1:
                # Check for trailing paragraph list on the final article (e.g. "art. 280-282 alin. (1) și (2) din Codul fiscal")
                last_alns: list[str | None] = [None]
                tm = TRAILING_ALN_RE.match(text[scan_pos : scan_pos + 40])
                if tm:
                    last_alns = [format_desig(int(tm.group(1)), int(tm.group(2)) if tm.group(2) else 0)]
                    scan_pos += tm.end()
                    while True:
                        cm = COORD_ALN_CONT_RE.match(text[scan_pos : scan_pos + 60])
                        if not cm:
                            break
                        last_alns.append(format_desig(int(cm.group(1)), int(cm.group(2)) if cm.group(2) else 0))
                        scan_pos += cm.end()
                art_list = coord_arts
                aln_list = last_alns
                end_pos = scan_pos

        tail = text[end_pos : end_pos + 160]
        tail_stripped = NORME_LIST_TAIL_RE.sub("", tail)
        is_external = bool(OTHER_ACT_FOLLOW_RE.match(tail) or OTHER_ACT_FOLLOW_RE.match(tail_stripped))
        if is_external:
            ctx = text[max(0, m.start() - 40) : min(len(text), end_pos + 120)].replace("\n", " ")
            for a_s in art_list:
                for p_s in aln_list:
                    ekey = (a_s, p_s)
                    if ekey not in seen_ext:
                        seen_ext.add(ekey)
                        ext_refs.append({"article": a_s, "paragraph": p_s, "context": ctx})
            continue

        # Require either explicit "din Codul fiscal" / "Legii nr. 227/2015" nearby OR standard norm lead-in
        window_before = text[max(0, m.start() - 60) : m.start()]
        explicit_fc = bool(FC_CONTEXT_RE.search(tail[:80]) or FC_CONTEXT_RE.search(window_before))
        # In HG 1/2016, "art. N" not followed by another act and not preceded by "prezentelor norme"
        # almost always refers to the Fiscal Code, especially when "din Codul fiscal" appears in the clause.
        if not explicit_fc:
            # Skip internal references to "prezentelor norme" or other external acts mentioned within 90 chars
            if re.search(
                r"prezentelor\s+norme|Codul\s+de\s+procedură|Legea\s+nr\.?\s*(?!227/2015)\d+|"
                r"Directiva\s+2006/112/CE|Directiva\s+112|Regulamentul\s+(?:de\s+punere\s+în\s+aplicare\s+)?\((?:UE|CE|CEE)\)",
                tail[:90],
                re.I,
            ):
                if not re.search(r"prezentelor\s+norme", tail[:90], re.I):
                    ctx = text[max(0, m.start() - 40) : min(len(text), end_pos + 120)].replace("\n", " ")
                    for a_s in art_list:
                        for p_s in aln_list:
                            ekey = (a_s, p_s)
                            if ekey not in seen_ext:
                                seen_ext.add(ekey)
                                ext_refs.append({"article": a_s, "paragraph": p_s, "context": ctx})
                continue

        # Only expand multi-article coordinated lists/ranges when explicitly scoped to Codul fiscal
        expand_multi = len(art_list) > 1 and bool(FC_CONTEXT_RE.search(tail[:80]))
        emitted_arts = art_list if expand_multi else [art_str]

        for idx_art, cur_art in enumerate(emitted_arts):
            if expand_multi and idx_art < len(emitted_arts) - 1:
                cur_alns: list[str | None] = [None]
            elif expand_multi:
                cur_alns = aln_list
            else:
                cur_alns = aln_list if len(art_list) == 1 else [first_aln]
            for idx_aln, aln_str in enumerate(cur_alns):
                key = (cur_art, aln_str)
                if key in seen:
                    continue
                seen.add(key)
                refs.append(
                    {
                        "fiscal_code_article": cur_art,
                        "fiscal_code_paragraph": aln_str,
                        "fiscal_code_letter": m.group(5) if (idx_art == 0 and idx_aln == 0) else None,
                        "fiscal_code_point": m.group(6) if (idx_art == 0 and idx_aln == 0) else None,
                        "explicit_cod_fiscal_cue": explicit_fc,
                    }
                )
    return refs, ext_refs


def extract_fiscal_code_refs_in_norme(text: str) -> list[dict[str, Any]]:
    """Extract references to Legea 227/2015 (Codul fiscal) articles from HG 1/2016 prose."""
    return extract_norme_refs(text)[0]


def parse_hg_1_2016_norme(html_path: Path, source_url: str) -> dict[str, Any]:
    raw_bytes = html_path.read_bytes()
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    raw = raw_bytes.decode("utf-8", errors="replace")
    soup = BeautifulSoup(raw, "lxml")

    body_root = soup.find("div", id="div_Formaconsolidata") or soup.find("span", class_="S_LGI") or soup

    titles_meta: list[dict[str, Any]] = []
    for ttl in body_root.find_all("span", class_="S_TTL"):
        t_lbl, t_den = get_label_den(ttl, "S_TTL")
        if t_lbl:
            titles_meta.append({"id": ttl.get("id", ""), "label": t_lbl, "name": t_den})

    sections_meta: list[dict[str, Any]] = []
    for sec in body_root.find_all("span", class_="S_SEC"):
        if sec.find_parent("span", class_="S_NTA") is not None:
            continue
        s_lbl, s_den = get_label_den(sec, "S_SEC")
        t_lbl, t_den = get_label_den(sec.find_parent("span", class_="S_TTL"), "S_TTL")
        c_lbl, c_den = get_label_den(sec.find_parent("span", class_="S_CAP"), "S_CAP")
        sections_meta.append(
            {
                "dom_id": sec.get("id", ""),
                "title_label": t_lbl,
                "chapter_label": c_lbl,
                "section_label": s_lbl,
                "section_name": s_den,
            }
        )

    points: list[dict[str, Any]] = []
    seen_pct_ids: set[str] = set()
    all_amend_dates: set[str] = set()
    fc_article_to_points: dict[str, list[str]] = defaultdict(list)
    total_cross_refs = 0
    explicit_cross_refs = 0
    total_clean_text_chars = 0
    total_alineate_count = 0

    pct_sibling_boundaries = {
        "S_PCT", "S_SEC", "S_CAP", "S_TTL", "S_SUB", "S_ART", "S_ANX", "S_PRT", "S_CRT",
    }

    for pct in body_root.find_all("span", class_="S_PCT"):
        if pct.find_parent("span", class_="S_NTA") is not None:
            continue
        # Only capture real top-level methodological norm points (skip nested sub-points inside
        # another S_PCT, S_ALN, S_LIT, S_PAR, or annex form checklists inside S_ANX).
        if (
            pct.find_parent("span", class_="S_PCT") is not None
            or pct.find_parent("span", class_="S_ALN") is not None
            or pct.find_parent("span", class_="S_LIT") is not None
            or pct.find_parent("span", class_="S_PAR") is not None
            or pct.find_parent("span", class_="S_ANX") is not None
        ):
            continue
        pct_id = pct.get("id", "")
        if pct_id and pct_id in seen_pct_ids:
            continue
        if pct_id:
            seen_pct_ids.add(pct_id)

        pct_ttl = pct.find("span", class_="S_PCT_TTL", recursive=False)
        pct_bdy = pct.find("span", class_="S_PCT_BDY", recursive=False)
        if not pct_ttl or not pct_bdy:
            continue
        ttl_txt = normalize_v1(pct_ttl.get_text(" ", strip=True))
        pm = PCT_NUM_RE.match(ttl_txt)
        if pm:
            p_base = int(pm.group(1))
            p_sup = int(pm.group(2)) if pm.group(2) else 0
            desig_str = format_desig(p_base, p_sup)
            desig_num = encode_desig(p_base, p_sup)
        else:
            desig_str = ttl_txt.rstrip(".")
            desig_num = 0

        title_label, title_name = get_label_den(pct.find_parent("span", class_="S_TTL"), "S_TTL")
        cap_label, cap_name = get_label_den(pct.find_parent("span", class_="S_CAP"), "S_CAP")
        sec_label, sec_name = get_label_den(pct.find_parent("span", class_="S_SEC"), "S_SEC")

        # On legislatie.just.ro, amended/subsequent S_ALN alineate and worked-example S_PAR spans
        # belonging to an S_PCT frequently sit as following siblings of the S_PCT span inside the
        # enclosing S_SEC_BDY / S_CAP_BDY rather than inside S_PCT_BDY (Opus audit N-2).
        point_nodes: list[Tag] = [pct_bdy]
        sib = pct.find_next_sibling()
        while sib is not None:
            if isinstance(sib, Tag):
                sib_classes = set(sib.get("class") or [])
                if sib_classes & pct_sibling_boundaries:
                    break
                point_nodes.append(sib)
            sib = sib.find_next_sibling()

        notes: list[dict[str, str]] = []
        seen_note_keys: set[tuple[str, str]] = set()
        text_parts: list[str] = []
        paragraphs: list[dict[str, Any]] = []

        for nd in point_nodes:
            for n in extract_notes_from_node(nd):
                nkey = (n["date"], n["text"])
                if nkey not in seen_note_keys:
                    seen_note_keys.add(nkey)
                    notes.append(n)
                    if n["date"]:
                        all_amend_dates.add(n["date"])

            nd_classes = set(nd.get("class") or [])
            if is_note_span(nd) or "S_NTA" in nd_classes or is_hidden_short(nd):
                continue

            nd_txt = extract_clean_text(nd)
            if nd_txt:
                text_parts.append(nd_txt)

            aln_candidates = [nd] if "S_ALN" in nd_classes else nd.find_all("span", class_="S_ALN")
            for aln in aln_candidates:
                if aln.find_parent("span", class_="S_NTA") is not None:
                    continue
                aln_ttl = aln.find("span", class_="S_ALN_TTL", recursive=False)
                aln_bdy = aln.find("span", class_="S_ALN_BDY", recursive=False)
                if not aln_ttl or not aln_bdy:
                    continue
                a_lbl = normalize_v1(aln_ttl.get_text(" ", strip=True)).strip("()")
                a_txt = extract_clean_text(aln_bdy)
                paragraphs.append({"desig_str": a_lbl, "text": a_txt})

        full_text = normalize_v1(" ".join(text_parts))
        repealed = bool(REPEALED_RE.match(full_text)) and len(full_text) < 120
        total_clean_text_chars += len(full_text)
        total_alineate_count += len(paragraphs)

        refs, ext_refs = extract_norme_refs(full_text)
        total_cross_refs += len(refs)
        explicit_cross_refs += sum(1 for r in refs if r["explicit_cod_fiscal_cue"])

        point_key = f"{title_label} | pct. {desig_str}" if title_label else f"pct. {desig_str}"
        seen_fc_art_for_point: set[str] = set()
        for r in refs:
            fa = r["fiscal_code_article"]
            if fa not in seen_fc_art_for_point:
                seen_fc_art_for_point.add(fa)
                fc_article_to_points[fa].append(point_key)

        points.append(
            {
                "dom_id": pct_id,
                "point_key": point_key,
                "desig_str": desig_str,
                "desig_num": desig_num,
                "title_label": title_label,
                "title_name": title_name,
                "chapter_label": cap_label,
                "chapter_name": cap_name,
                "section_label": sec_label,
                "section_name": sec_name,
                "repealed": repealed,
                "paragraph_count": len(paragraphs),
                "fiscal_code_refs": refs,
                "external_act_refs": ext_refs,
                "notes": notes,
                "text": full_text,
                "text_sha256": sha256_str(full_text),
            }
        )

    # Extract official worked examples ("Exemplu:", "Exemplul 1", etc.) across HG 1/2016
    worked_examples: list[dict[str, Any]] = []
    seen_example_hashes: set[str] = set()

    for par in body_root.find_all("span", class_="S_PAR"):
        if par.find_parent("span", class_="S_NTA") is not None:
            continue
        if is_note_span(par):
            continue
        txt = extract_clean_text(par)
        if not txt:
            continue
        m = EXEMPLU_HEADER_RE.match(txt)
        if not m:
            continue
        label = m.group(1).strip()
        # Exclude prose starting with "Exemplele de mai sus..." or "Exemplul prezentat..."
        rest = m.group(2).strip()
        if re.match(r"^(?:de\s+mai\s+sus|prezentat|anterior|nu\s+sunt)", rest, re.I):
            continue

        # Collect following sibling S_PAR / S_ALN / S_LIT / table blocks belonging to this example
        # up to the next Exemplu header or structural boundary
        block_parts = [txt]
        sib = par.find_next_sibling()
        while sib is not None:
            if not isinstance(sib, Tag):
                sib = sib.find_next_sibling()
                continue
            sib_classes = set(sib.get("class") or [])
            if is_note_span(sib) or "S_NTA" in sib_classes:
                sib = sib.find_next_sibling()
                continue
            if sib_classes & {"S_PCT", "S_SEC", "S_CAP", "S_TTL", "S_ALN"}:
                break
            sib_txt = extract_clean_text(sib)
            if not sib_txt:
                sib = sib.find_next_sibling()
                continue
            if EXEMPLU_HEADER_RE.match(sib_txt):
                break
            # Stop if a new norm rule begins ("(2)", "1.", "În aplicarea art.")
            if re.match(r"^(?:\(\d+\)|În\s+(?:aplicarea|sensul|scopul)\s+(?:prevederilor\s+)?art\.)", sib_txt):
                break
            block_parts.append(sib_txt)
            if len(block_parts) >= 25:
                break
            sib = sib.find_next_sibling()

        full_ex_text = normalize_v1("\n".join(block_parts))
        ex_hash = sha256_str(full_ex_text)
        if ex_hash in seen_example_hashes:
            continue
        seen_example_hashes.add(ex_hash)

        parent_ttl = par.find_parent("span", class_="S_TTL")
        parent_cap = par.find_parent("span", class_="S_CAP")
        parent_sec = par.find_parent("span", class_="S_SEC")
        parent_pct = par.find_parent("span", class_="S_PCT")
        while parent_pct and parent_pct.find_parent("span", class_="S_PCT"):
            parent_pct = parent_pct.find_parent("span", class_="S_PCT")

        t_lbl, t_den = get_label_den(parent_ttl, "S_TTL")
        c_lbl, _ = get_label_den(parent_cap, "S_CAP")
        s_lbl, s_den = get_label_den(parent_sec, "S_SEC")
        pct_num = ""
        if parent_pct:
            pt = parent_pct.find("span", class_="S_PCT_TTL", recursive=False)
            pct_num = normalize_v1(pt.get_text(" ", strip=True)).rstrip(".") if pt else ""

        ex_fc_refs = extract_fiscal_code_refs_in_norme(full_ex_text)
        # Also inherit parent point's Fiscal Code refs if the example itself doesn't restate the article
        parent_fc_arts: list[str] = []
        if parent_pct:
            pb = parent_pct.find("span", class_="S_PCT_BDY", recursive=False)
            if pb:
                parent_fc_arts = [r["fiscal_code_article"] for r in extract_fiscal_code_refs_in_norme(extract_clean_text(pb)[:600])]

        worked_examples.append(
            {
                "index": len(worked_examples) + 1,
                "label": label,
                "title_label": t_lbl,
                "title_name": t_den,
                "chapter_label": c_lbl,
                "section_label": s_lbl,
                "section_name": s_den,
                "parent_point": pct_num,
                "fiscal_code_articles_referenced": sorted(set([r["fiscal_code_article"] for r in ex_fc_refs] + parent_fc_arts)),
                "text": full_ex_text,
                "text_sha256": ex_hash,
            }
        )

    sorted_dates = sorted(all_amend_dates)
    examples_by_title = Counter(e["title_label"] or "Unknown" for e in worked_examples)

    return {
        "metadata": {
            "act_name": "Hotărârea Guvernului nr. 1/2016 pentru aprobarea Normelor metodologice de aplicare a Legii nr. 227/2015 privind Codul fiscal",
            "source_url": source_url,
            "raw_file": str(html_path.relative_to(ROOT)),
            "raw_sha256": raw_sha,
            "raw_size_bytes": len(raw_bytes),
            "title_count": len(titles_meta),
            "section_count": len(sections_meta),
            "top_level_point_count": len(points),
            "active_point_count": sum(1 for p in points if not p["repealed"]),
            "repealed_point_count": sum(1 for p in points if p["repealed"]),
            "total_alineate_count": total_alineate_count,
            "total_clean_text_chars": total_clean_text_chars,
            "amendment_date_count": len(sorted_dates),
            "latest_amendment_date": sorted_dates[-1] if sorted_dates else None,
            "fiscal_code_cross_ref_count": total_cross_refs,
            "fiscal_code_explicit_cross_ref_count": explicit_cross_refs,
            "distinct_fiscal_code_articles_referenced": len(fc_article_to_points),
            "worked_example_count": len(worked_examples),
            "worked_examples_by_title": dict(examples_by_title),
        },
        "titles": titles_meta,
        "sections": sections_meta,
        "fiscal_code_article_index": dict(sorted(fc_article_to_points.items(), key=lambda kv: (int(kv[0].split("^")[0]), int(kv[0].split("^")[1]) if "^" in kv[0] else 0))),
        "worked_examples": worked_examples,
        "points": points,
    }


# ---------------------------------------------------------------------------
# 4. EU Council Directive 2006/112/EC (Consolidated VAT Directive) Parser
# ---------------------------------------------------------------------------

def parse_eu_vat_directive(xhtml_path: Path) -> dict[str, Any]:
    raw_bytes = xhtml_path.read_bytes()
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    soup = BeautifulSoup(raw_bytes.decode("utf-8", errors="replace"), "xml")

    celex_id = "02006L0112-20250414"
    eurlex_url = f"https://eur-lex.europa.eu/legal-content/EN/TXT/?uri=CELEX:{celex_id}"
    cellar_url = f"https://publications.europa.eu/resource/celex/{celex_id}"
    cellar_resolved_url = "http://publications.europa.eu/resource/cellar/03c42d77-512a-11f0-a9d0-01aa75ed71a1.0007.02/DOC_1"

    target_articles = ["96", "97", "98", "99", "281", "284", "284a", "284b", "288", "288a"]
    extracted_articles: dict[str, Any] = {}

    for art_no in target_articles:
        div = soup.find("div", id=f"art_{art_no}")
        if not div:
            continue
        # Extract verbatim paragraphs / grid-containers / direct <p class="norm"> in document order
        # (preserves all 11 direct <p> subparagraphs across Arts. 98, 284, 284a, 288a alongside child divs).
        full_text = normalize_v1(div.get_text(" ", strip=True))
        clauses: list[dict[str, Any]] = []
        for child in div.children:
            if not isinstance(child, Tag):
                continue
            if child.name == "div":
                cid = child.get("id", "")
                ctext = normalize_v1(child.get_text(" ", strip=True))
                if ctext:
                    clauses.append({"id": cid, "text": ctext})
            elif child.name == "p":
                raw_cls = child.get("class") or ""
                cls_str = " ".join(raw_cls) if isinstance(raw_cls, list) else str(raw_cls)
                if "title-article-norm" in cls_str:
                    continue
                ptxt = normalize_v1(child.get_text(" ", strip=True))
                if ptxt:
                    clauses.append({"id": child.get("id", ""), "text": ptxt})

        extracted_articles[art_no] = {
            "article": f"Article {art_no}",
            "eli_id": f"art_{art_no}",
            "clause_count": len(clauses),
            "clauses": clauses,
            "verbatim_text": full_text,
            "text_sha256": sha256_str(full_text),
        }

    # Verify the core statutory invariants required for Lean / EU supremacy checks
    art97_text = extracted_articles["97"]["verbatim_text"]
    art98_text = extracted_articles["98"]["verbatim_text"]
    art284_text = extracted_articles["284"]["verbatim_text"]

    verification_checks = {
        "art_97_standard_rate_min_15_pct": "not be lower than 15 %" in art97_text,
        "art_98_reduced_rate_min_5_pct": "not be less than 5 %" in art98_text,
        "art_98_max_two_reduced_rates": "maximum of two reduced rates" in art98_text,
        "art_284_member_state_sme_threshold_max_eur_85000": "EUR 85 000" in art284_text,
        "art_284_eu_wide_cross_border_threshold_eur_100000": "EUR 100 000" in art284_text,
    }
    if not all(verification_checks.values()):
        raise RuntimeError(f"EU VAT Directive verification failed: {verification_checks}")

    return {
        "metadata": {
            "title": "Council Directive 2006/112/EC of 28 November 2006 on the common system of value added tax (consolidated text)",
            "celex_id": celex_id,
            "base_celex_id": "32006L0112",
            "effective_date": "2025-04-14",
            "includes_sme_directive_2020_285_from": "2025-01-01",
            "eurlex_canonical_url": eurlex_url,
            "cellar_api_url": cellar_url,
            "cellar_resolved_url": cellar_resolved_url,
            "raw_file": str(xhtml_path.relative_to(ROOT)),
            "raw_sha256": raw_sha,
            "raw_size_bytes": len(raw_bytes),
            "extracted_article_count": len(extracted_articles),
        },
        "verified_invariants": {
            "standard_vat_rate_min_pct": 15,
            "standard_vat_rate_article": "Article 97",
            "reduced_vat_rate_min_pct": 5,
            "reduced_vat_rate_max_count": 2,
            "reduced_vat_rate_article": "Article 98(1)",
            "sme_domestic_threshold_max_eur": 85000,
            "sme_eu_wide_threshold_max_eur": 100000,
            "sme_threshold_article": "Article 284(1) & (2)(a)",
            "sme_fx_conversion_article": "Article 284(6)",
            "sme_fx_conversion_rate_ecb_2018_01_18_ron_per_eur": 4.648,
            "sme_amendment_basis": "Council Directive (EU) 2020/285 (effective 2025-01-01)",
            "romania_2026_compliance_notes": {
                "ro_standard_vat_21pct_ge_15pct": True,
                "ro_reduced_vat_11pct_ge_5pct": True,
                "ro_sme_threshold_395000_ron_vs_85000_eur": "395,000 RON (OG 22/2025 effective 2025-09-01) <= 395,080 RON (EUR 85,000 x ECB 2018-01-18 reference rate 4.6480 mandated by Directive Art. 284(6)), leaving 80 RON headroom",
            },
        },
        "verification_checks": verification_checks,
        "articles": extracted_articles,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Parse external statutory texts and ANAF D212 examples into data/processed/*.json"
    )
    parser.add_argument(
        "--hg-only",
        action="store_true",
        help="Regenerate ONLY data/processed/hg_1_2016_norme.json without touching other processed JSON files.",
    )
    args = parser.parse_args()

    OUT_DIR.mkdir(parents=True, exist_ok=True)

    if not args.hg_only:
        # 1. ANAF D212 2026 worked examples
        anaf_data = build_anaf_d212_examples(ANAF_PDF)
        anaf_out = OUT_DIR / "anaf_d212_examples.json"
        anaf_out.write_text(json.dumps(anaf_data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"[1/4] ANAF D212 examples -> {anaf_out} ({anaf_data['example_count']} examples, all_verified={anaf_data['all_arithmetic_verified']})")

        # 2. Legea 207/2015 (CPF)
        cpf_data = parse_cpf_207_2015(CPF_HTML, "https://legislatie.just.ro/Public/DetaliiDocument/170007")
        cpf_out = OUT_DIR / "cpf_207_2015.json"
        cpf_out.write_text(json.dumps(cpf_data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        cm = cpf_data["metadata"]
        print(f"[2/4] CPF 207/2015 -> {cpf_out} ({cm['article_count']} articles, latest_amend={cm['latest_amendment_date']}, checks={cpf_data['verification_checks']})")

    # 3. HG 1/2016 (Norme metodologice)
    hg_data = parse_hg_1_2016_norme(HG_HTML, "https://legislatie.just.ro/Public/DetaliiDocument/174823")
    hg_out = OUT_DIR / "hg_1_2016_norme.json"
    hg_out.write_text(json.dumps(hg_data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    hm = hg_data["metadata"]
    print(f"[3/4] HG 1/2016 Norme -> {hg_out} ({hm['top_level_point_count']} points, {hm['total_alineate_count']} alineate, {hm['total_clean_text_chars']:,} clean chars, {hm['fiscal_code_cross_ref_count']} cross-refs to {hm['distinct_fiscal_code_articles_referenced']} FC articles, {hm['worked_example_count']} worked examples, latest_amend={hm['latest_amendment_date']})")

    if not args.hg_only:
        # 4. EU VAT Directive 2006/112/EC
        eu_data = parse_eu_vat_directive(EU_VAT_XHTML)
        eu_out = OUT_DIR / "eu_vat_directive_2006_112.json"
        eu_out.write_text(json.dumps(eu_data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        em = eu_data["metadata"]
        print(f"[4/4] EU VAT Directive -> {eu_out} (CELEX={em['celex_id']}, {em['extracted_article_count']} articles, checks={eu_data['verification_checks']})")


if __name__ == "__main__":
    main()
