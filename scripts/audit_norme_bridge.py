#!/usr/bin/env python3
# ABOUTME: Cross-act reference integrity scanner comparing HG 1/2016 Norme Metodologice against Legea 227/2015.
# ABOUTME: Audits stale references to repealed Fiscal Code articles/paragraphs and stale-rate worked examples.

from __future__ import annotations

import json
import re
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
HG_PATH = ROOT / "data" / "processed" / "hg_1_2016_norme.json"
CF_PATH = ROOT / "data" / "processed" / "fiscal_code_official.json"
OUT_PATH = ROOT / "data" / "processed" / "norme_cross_act_audit.json"

EXTERNAL_ACT_PATTERNS = [
    re.compile(r"Regulamentul\s*\(CEE\)\s*nr\.\s*2\.913/92", re.IGNORECASE),
    re.compile(r"Legea\s+fondului\s+funciar\s+nr\.\s*18/1991", re.IGNORECASE),
    re.compile(r"Legea\s+cadastrului\s+și\s+a\s+publicității\s+imobiliare\s+nr\.\s*7/1996", re.IGNORECASE),
    re.compile(r"Directiva\s+2006/112/CE", re.IGNORECASE),
    re.compile(r"Legea\s+nr\.\s*571/2003", re.IGNORECASE),
    re.compile(r"Normele\s+metodologice\s+de\s+aplicare\s+a\s+Legii", re.IGNORECASE),
    re.compile(r"Legea\s+camerelor\s+de\s+comerț", re.IGNORECASE),
    re.compile(r"Ordonanța\s+Guvernului\s+nr\.\s*39/2015", re.IGNORECASE),
]

HISTORICAL_ANCHOR_RE = re.compile(
    r"în\s+vigoare\s+până\s+la\s+data\s+de\s+\d{1,2}\s+[a-zăâîșț]+\s+\d{4}",
    re.IGNORECASE,
)

# Certified historical-context repealed-paragraph references (matches MethodologicalNormsBridge.staleRepealedParaHistoricalRefs)
HISTORICAL_REPEALED_PARA_KEYS: set[tuple[str, str, str, str]] = {
    ("Titlul II", "33", "48", "5^2"),
    ("Titlul IX", "37", "457", "7"),
    ("Titlul IX", "37", "457", "8"),
}

SUBSTANTIVE_CONFLICT_REASONS: dict[tuple[str, str, str], str] = {
    (
        "Titlul III",
        "1",
        "47",
    ): "Cites stale Art. 53 taxable base for microenterprise threshold instead of live FY 2026 Art. 54(1) accounting turnover (cifra de afaceri) and stale EUR 500,000 ceiling vs live EUR 100,000.",
    (
        "Titlul V",
        "8",
        "148",
    ): "Applies the superseded estimated-income threshold test, repealed Art. 120 procedure (15 March filing), and only a single 12-MW floor, whereas live Art. 148(1)-(2) tests realized income declared under Art. 122 while retaining a taxpayer-chosen base ('venitul ales') floored at 12 MW or 24 MW (24,300 lei vs 12,150 lei minimum CAS on 100,000 lei net).",
    (
        "Titlul V",
        "16",
        "170",
    ): "Applies flat 12-minimum-wage estimated CASS (4,860 lei) tied to repealed Art. 120. Under live 2026 law, independent activities under Art. 170(1) + Art. 174(6)-(8) (Art. 155(1)(b)) use realized net income (or income norm) capped at 72 minimum wages, with a conditional 6-MW minimum on positive income subject to Art. 174(7)-(8) exceptions (e.g. qualifying salary >= 6 MW under Art. 174(7)(a) waives the difference up to 6 MW, and 0 net income owes 0 lei; 20,000 lei CASS on 200,000 lei PFA net), while Art. 155(1)(c)-(h) categories (e.g. rent, dividends) use the 6/12/24 minimum-wage bands under Art. 170(2)-(3) (9,720 lei CASS on 100,000 lei rent).",
}


def parse_desig_num(desig_str: str) -> int:
    """Encode designation like '18^3' -> 1803, '120' -> 12000 (matches RoFiscal.Corpus.mkDesig)."""
    if "^" in desig_str:
        base_s, sup_s = desig_str.split("^", 1)
        return int(base_s) * 100 + int(sup_s)
    return int(desig_str) * 100


def title_to_idx(title_label: str) -> int:
    mapping = {
        "Titlul I": 1,
        "Titlul II": 2,
        "Titlul III": 3,
        "Titlul IV": 4,
        "Titlul V": 5,
        "Titlul VI": 6,
        "Titlul VII": 7,
        "Titlul VIII": 8,
        "Titlul IX": 9,
        "Titlul X": 10,
        "Titlul XI": 11,
    }
    return mapping.get(title_label, 0)


def find_ref_matches(text: str, art_str: str, para_str: str | None = None) -> list[re.Match[str]]:
    """Find exact article/paragraph citation matches without digit (`1200`), superscript (`120^1`), or EU letter (`5a`) collisions."""
    art_pat = r"\b(?:art\.?|articolul|articolele)\s+" + re.escape(art_str) + r"(?!\d)(?!\^)(?![a-zA-Z])"
    if para_str:
        direct_pat = art_pat + r"\s*(?:,\s*)?alin\.?\s*\(" + re.escape(para_str) + r"\)"
        matches = list(re.finditer(direct_pat, text, re.IGNORECASE))
        if matches:
            return matches
        # Coordinated paragraph mention (e.g., "art. 18^3 alin. (1), (10) și (11)" or "art. 123 alin. (3) și (4)")
        coord_pat = (
            art_pat
            + r"\s*(?:,\s*)?alin\.?\s*\(\d+(?:\^\d+)?\)"
            + r"(?:\s*(?:,\s*|\s+și\s+|\s+sau\s+|\s+respectiv\s+|\s+ori\s+|[-–]\s*)(?:alin\.?\s*)?\(\d+(?:\^\d+)?\))*"
            + r"\s*(?:,\s*|\s+și\s+|\s+sau\s+|\s+respectiv\s+|\s+ori\s+|[-–]\s*)(?:alin\.?\s*)?\("
            + re.escape(para_str)
            + r"\)"
        )
        matches = list(re.finditer(coord_pat, text, re.IGNORECASE))
        if matches:
            return matches
        # Never fall back to an article-only match when a specific paragraph was requested but absent
        return []

    all_art_matches = list(re.finditer(art_pat, text, re.IGNORECASE))
    if not all_art_matches:
        return []
    # Prefer article-level occurrences not immediately followed by `alin. (` when para_str is None
    bare_matches = [
        m for m in all_art_matches
        if not re.match(r"\s*(?:,\s*)?alin\.?\s*\(", text[m.end() : m.end() + 20], re.IGNORECASE)
    ]
    return bare_matches or all_art_matches


def extract_context(
    text: str,
    art_str: str,
    para_str: str | None = None,
    window_before: int = 80,
    window_after: int = 180,
) -> tuple[str, list[int] | None, int]:
    """Return (context_snippet, [start, end] | None, occurrence_count) for the specific (art_str, para_str) occurrence."""
    matches = find_ref_matches(text, art_str, para_str)
    if not matches:
        return text[:220].replace("\n", " "), None, 0
    m = matches[0]
    start = max(0, m.start() - window_before)
    end = min(len(text), m.end() + window_after)
    return text[start:end].replace("\n", " "), [m.start(), m.end()], len(matches)


def classify_repealed_ref(pt: dict[str, Any], ref: dict[str, Any]) -> str:
    art_str = ref["fiscal_code_article"]
    para_str = ref.get("fiscal_code_paragraph")
    snippet, _, _ = extract_context(pt["text"], art_str, para_str, 40, 160)
    for pat in EXTERNAL_ACT_PATTERNS:
        if pat.search(snippet):
            return "external_act_false_positive"
    if HISTORICAL_ANCHOR_RE.search(snippet):
        return "historically_anchored"
    return "genuine_stale_defect"


def classify_missing_para_ref(pt: dict[str, Any], ref: dict[str, Any]) -> str:
    art_str = ref["fiscal_code_article"]
    para_str = ref.get("fiscal_code_paragraph")
    snippet, _, _ = extract_context(pt["text"], art_str, para_str, 40, 160)
    for pat in EXTERNAL_ACT_PATTERNS:
        if pat.search(snippet):
            return "external_act_false_positive"
    return "genuine_missing_paragraph"


def scan_worked_examples(examples: list[dict[str, Any]]) -> dict[str, Any]:
    stale_vat_20_24 = []
    stale_vat_9_5 = []
    updated_vat_21_11 = []
    stale_dividend_5 = []
    stale_micro_500k = []
    stale_imca_1pct = []
    stale_cass_2018_cap = []
    stale_pfa_loss_100pct = []

    for ex in examples:
        txt = ex["text"]
        t = ex["title_label"]
        idx = ex["index"]
        if t == "Titlul VII":
            if re.search(r"\b(20|24)\s*%", txt):
                stale_vat_20_24.append(idx)
            if re.search(r"\b(9|5)\s*%", txt):
                stale_vat_9_5.append(idx)
            if re.search(r"\b(21|11)\s*%", txt):
                updated_vat_21_11.append(idx)
        if t == "Titlul IV" and re.search(r"dividende", txt, re.I) and re.search(r"\b5\s*%", txt):
            stale_dividend_5.append(idx)
        if t == "Titlul III" and re.search(r"500\.000\s*euro", txt, re.I):
            stale_micro_500k.append(idx)
        if t == "Titlul II" and re.search(r"IMCA\s*=\s*1\s*%", txt, re.I):
            stale_imca_1pct.append(idx)
        if t == "Titlul V" and re.search(r"22\.800\s*lei", txt, re.I):
            stale_cass_2018_cap.append(idx)
        if t == "Titlul IV" and re.search(r"60\.000\s*lei\s*[–-]\s*45\.000\s*lei\s*=\s*15\.000", txt):
            stale_pfa_loss_100pct.append(idx)

    by_idx = {ex["index"]: ex for ex in examples}
    curated_specs = [
        (9, "matches_2026", "Titlul II | Cap. II Secț. 3 (Art. 22 / pct. 11)", "Reinvested profit 16% tax exemption & 5% legal reserve split"),
        (16, "matches_2026", "Titlul III | pct. 1 (Art. 47(1^1))", "Microenterprise linked enterprises direct/indirect holding chains (70%, 35%, 41% > 25%)"),
        (21, "matches_2026", "Titlul IV | pct. 46 (Art. 131 & Art. 66)", "Foreign interest tax credit (Malta 3,000 EUR; 10% RO tax = 1,370.50 -> 1,370 lei Art. 66 half-down; net 685 lei)"),
        (82, "matches_2026", "Titlul VII | pct. 79 (Art. 305)", "Capital goods 20-year VAT negative adjustment (5,000,000 * 14/20 = 3,500,000 lei)"),
        (5, "stale_pre_2026_rate", "Titlul II | pct. 4^1 (Art. 18^1)", "IMCA 1% = 6,700 vs 2026 Art. 18^1(16) 0.5% = 3,350 (< 4,300 comparison profit tax: flips off IMCA!)"),
        (17, "stale_pre_2026_threshold", "Titlul III | pct. 1 (Art. 47(1)(c) & (1^1)(d))", "Linked PJ+PFA 1,500,000 lei vs stale 500,000 EUR (eligible) vs 2026 100,000 EUR (disqualified!)"),
        (20, "stale_pre_2026_rate", "Titlul IV | pct. 46 (Art. 131 & Art. 97(7))", "Czech dividend credit uses stale 5% RO rate (1,142 -> 0 due) vs 2026 16% (3,655 -> 1,371 lei due!)"),
        (52, "stale_pre_2026_rate", "Titlul VII | Cap. VII Secț. 1 (Art. 286 & Art. 291)", "10% invoice discount uses stale 20%/9% VAT (360+405=765) vs 2026 21%/11% (378+495=873, +108 lei!)"),
    ]

    curated = []
    for idx, status, location, summary in curated_specs:
        ex = by_idx[idx]
        curated.append({
            "index": idx,
            "status_2026": status,
            "location": location,
            "title_label": ex["title_label"],
            "parent_point": ex["parent_point"],
            "label": ex["label"],
            "fiscal_code_articles_referenced": ex["fiscal_code_articles_referenced"],
            "summary": summary,
            "text_sha256": ex["text_sha256"],
            "text_sha256_nat": str(int(ex["text_sha256"], 16)),
        })

    return {
        "total_worked_examples": len(examples),
        "rate_drift_summary": {
            "stale_vat_20_or_24_pct_examples": stale_vat_20_24,
            "stale_vat_20_or_24_pct_count": len(stale_vat_20_24),
            "stale_vat_9_or_5_pct_examples": stale_vat_9_5,
            "stale_vat_9_or_5_pct_count": len(stale_vat_9_5),
            "updated_vat_21_or_11_pct_examples": updated_vat_21_11,
            "updated_vat_21_or_11_pct_count": len(updated_vat_21_11),
            "stale_dividend_5_pct_examples": stale_dividend_5,
            "stale_micro_500k_eur_examples": stale_micro_500k,
            "stale_imca_1_pct_examples": stale_imca_1pct,
            "stale_2018_cass_cas_22800_examples": stale_cass_2018_cap,
            "stale_pfa_100_pct_loss_carryforward_examples": stale_pfa_loss_100pct,
        },
        "curated_examples": curated,
    }


def main() -> None:
    hg = json.loads(HG_PATH.read_text(encoding="utf-8"))
    cf = json.loads(CF_PATH.read_text(encoding="utf-8"))

    cf_by_desig: dict[str, dict[str, Any]] = {a["desig_str"]: a for a in cf["articles"]}

    total_active_points = 0
    total_repealed_points = 0
    total_active_point_refs = 0
    article_status_counts: Counter[str] = Counter()
    repealed_triage_counts: Counter[str] = Counter()

    repealed_article_findings: list[dict[str, Any]] = []
    repealed_paragraph_findings: list[dict[str, Any]] = []
    missing_article_findings: list[dict[str, Any]] = []
    missing_paragraph_findings: list[dict[str, Any]] = []
    missing_para_triage_counts: Counter[str] = Counter()
    sample_target_exists_active_refs: list[dict[str, Any]] = []
    substantively_conflicting_norm_refs: list[dict[str, Any]] = []

    sample_target_exists_wanted = {
        ("Titlul I", "2", "7"),
        ("Titlul II", "4^1", "18^1"),
        ("Titlul II", "11", "22"),
        ("Titlul IV", "46", "131"),
        ("Titlul VII", "37", "291"),
        ("Titlul VII", "79", "305"),
    }
    seen_target_exists_samples: set[tuple[str, str, str]] = set()
    seen_conflicting_samples: set[tuple[str, str, str]] = set()

    for pt in hg["points"]:
        if pt["repealed"]:
            total_repealed_points += 1
            continue
        total_active_points += 1
        for ref in pt["fiscal_code_refs"]:
            total_active_point_refs += 1
            art_str = ref["fiscal_code_article"]
            para_str = ref.get("fiscal_code_paragraph")
            exp_cue = bool(ref.get("explicit_cod_fiscal_cue", False))

            if art_str not in cf_by_desig:
                article_status_counts["missing"] += 1
                missing_article_findings.append({
                    "point_key": pt["point_key"],
                    "title_label": pt["title_label"],
                    "title_idx": title_to_idx(pt["title_label"]),
                    "point_desig_str": pt["desig_str"],
                    "point_desig_num": pt["desig_num"],
                    "target_art": art_str,
                    "target_para": para_str,
                    "explicit_cod_fiscal_cue": exp_cue,
                    "point_sha256": pt["text_sha256"],
                    "point_sha256_nat": str(int(pt["text_sha256"], 16)),
                })
                continue

            cf_art = cf_by_desig[art_str]
            if cf_art["repealed"]:
                article_status_counts["repealed"] += 1
                triage = classify_repealed_ref(pt, ref)
                repealed_triage_counts[triage] += 1
                ctx_str, occ_span, occ_count = extract_context(pt["text"], art_str, para_str)
                repealed_article_findings.append({
                    "point_key": pt["point_key"],
                    "title_label": pt["title_label"],
                    "title_idx": title_to_idx(pt["title_label"]),
                    "point_desig_str": pt["desig_str"],
                    "point_desig_num": pt["desig_num"],
                    "target_art": art_str,
                    "target_art_desig_num": cf_art["desig_num"],
                    "target_para": para_str,
                    "target_para_desig_num": parse_desig_num(para_str) if para_str else 0,
                    "target_cf_last_amended": cf_art.get("last_amended"),
                    "explicit_cod_fiscal_cue": exp_cue,
                    "triage": triage,
                    "context": ctx_str,
                    "occurrence_span": occ_span,
                    "occurrence_count": occ_count,
                    "point_sha256": pt["text_sha256"],
                    "point_sha256_nat": str(int(pt["text_sha256"], 16)),
                })
            else:
                article_status_counts["active"] += 1
                key = (pt["title_label"], pt["desig_str"], art_str)
                if key in sample_target_exists_wanted and key not in seen_target_exists_samples:
                    seen_target_exists_samples.add(key)
                    sample_target_exists_active_refs.append({
                        "point_key": pt["point_key"],
                        "title_label": pt["title_label"],
                        "title_idx": title_to_idx(pt["title_label"]),
                        "point_desig_str": pt["desig_str"],
                        "point_desig_num": pt["desig_num"],
                        "target_art": art_str,
                        "target_art_desig_num": cf_art["desig_num"],
                        "target_para": para_str,
                        "target_para_desig_num": parse_desig_num(para_str) if para_str else 0,
                        "point_sha256": pt["text_sha256"],
                        "point_sha256_nat": str(int(pt["text_sha256"], 16)),
                    })
                if key in SUBSTANTIVE_CONFLICT_REASONS and key not in seen_conflicting_samples:
                    seen_conflicting_samples.add(key)
                    substantively_conflicting_norm_refs.append({
                        "point_key": pt["point_key"],
                        "title_label": pt["title_label"],
                        "title_idx": title_to_idx(pt["title_label"]),
                        "point_desig_str": pt["desig_str"],
                        "point_desig_num": pt["desig_num"],
                        "target_art": art_str,
                        "target_art_desig_num": cf_art["desig_num"],
                        "target_para": para_str,
                        "target_para_desig_num": parse_desig_num(para_str) if para_str else 0,
                        "conflict_reason": SUBSTANTIVE_CONFLICT_REASONS[key],
                        "point_sha256": pt["text_sha256"],
                        "point_sha256_nat": str(int(pt["text_sha256"], 16)),
                    })

                if para_str:
                    p_by_desig = {p["desig_str"]: p for p in cf_art.get("paragraphs", [])}
                    if para_str not in p_by_desig:
                        mtriage = classify_missing_para_ref(pt, ref)
                        missing_para_triage_counts[mtriage] += 1
                        ctx_str, occ_span, occ_count = extract_context(pt["text"], art_str, para_str)
                        missing_paragraph_findings.append({
                            "point_key": pt["point_key"],
                            "title_label": pt["title_label"],
                            "title_idx": title_to_idx(pt["title_label"]),
                            "point_desig_str": pt["desig_str"],
                            "point_desig_num": pt["desig_num"],
                            "target_art": art_str,
                            "target_art_desig_num": cf_art["desig_num"],
                            "target_para": para_str,
                            "target_para_desig_num": parse_desig_num(para_str),
                            "explicit_cod_fiscal_cue": exp_cue,
                            "triage": mtriage,
                            "context": ctx_str,
                            "occurrence_span": occ_span,
                            "occurrence_count": occ_count,
                            "point_sha256": pt["text_sha256"],
                            "point_sha256_nat": str(int(pt["text_sha256"], 16)),
                        })
                    elif p_by_desig[para_str].get("repealed"):
                        ctx_str, occ_span, occ_count = extract_context(pt["text"], art_str, para_str)
                        rp_triage = (
                            "historical_context"
                            if (pt["title_label"], pt["desig_str"], art_str, para_str) in HISTORICAL_REPEALED_PARA_KEYS
                            else "operative_stale_paragraph"
                        )
                        repealed_paragraph_findings.append({
                            "point_key": pt["point_key"],
                            "title_label": pt["title_label"],
                            "title_idx": title_to_idx(pt["title_label"]),
                            "point_desig_str": pt["desig_str"],
                            "point_desig_num": pt["desig_num"],
                            "target_art": art_str,
                            "target_art_desig_num": cf_art["desig_num"],
                            "target_para": para_str,
                            "target_para_desig_num": parse_desig_num(para_str),
                            "explicit_cod_fiscal_cue": exp_cue,
                            "triage": rp_triage,
                            "context": ctx_str,
                            "occurrence_span": occ_span,
                            "occurrence_count": occ_count,
                            "point_sha256": pt["text_sha256"],
                            "point_sha256_nat": str(int(pt["text_sha256"], 16)),
                        })

    worked_examples_audit = scan_worked_examples(hg["worked_examples"])

    genuine_stale_art_refs = [f for f in repealed_article_findings if f["triage"] == "genuine_stale_defect"]
    genuine_missing_para_refs = [f for f in missing_paragraph_findings if f["triage"] == "genuine_missing_paragraph"]
    distinct_stale_points = sorted({f["point_key"] for f in genuine_stale_art_refs})
    distinct_stale_cf_arts = sorted({f["target_art"] for f in genuine_stale_art_refs})

    report = {
        "sources": {
            "hg_1_2016": {
                "file": str(HG_PATH.relative_to(ROOT)),
                "raw_sha256": hg["metadata"]["raw_sha256"],
                "latest_amendment_date": hg["metadata"]["latest_amendment_date"],
                "top_level_point_count": hg["metadata"]["top_level_point_count"],
                "active_point_count": total_active_points,
                "repealed_point_count": total_repealed_points,
                "total_alineate_count": hg["metadata"].get("total_alineate_count"),
                "total_clean_text_chars": hg["metadata"].get("total_clean_text_chars"),
            },
            "legea_227_2015": {
                "file": str(CF_PATH.relative_to(ROOT)),
                "snapshot_date": cf["snapshot_date"],
                "raw_sha256": cf["raw_sha256"],
                "article_count": len(cf["articles"]),
                "repealed_article_count": sum(1 for a in cf["articles"] if a["repealed"]),
            },
        },
        "summary": {
            "total_active_hg_norm_refs": total_active_point_refs,
            "target_article_active": article_status_counts["active"],
            "target_article_repealed_raw": article_status_counts["repealed"],
            "target_article_missing": article_status_counts["missing"],
            "target_article_repealed_triage": dict(repealed_triage_counts),
            "genuine_stale_article_ref_count": len(genuine_stale_art_refs),
            "genuine_stale_distinct_hg_points": len(distinct_stale_points),
            "genuine_stale_distinct_cf_articles": distinct_stale_cf_arts,
            "active_article_repealed_paragraph_ref_count": len(repealed_paragraph_findings),
            "active_article_missing_paragraph_raw": len(missing_paragraph_findings),
            "active_article_missing_paragraph_triage": dict(missing_para_triage_counts),
            "genuine_missing_paragraph_ref_count": len(genuine_missing_para_refs),
            "substantively_conflicting_active_target_sample_count": len(substantively_conflicting_norm_refs),
        },
        "repealed_article_findings": repealed_article_findings,
        "repealed_paragraph_findings": repealed_paragraph_findings,
        "missing_article_findings": missing_article_findings,
        "missing_paragraph_findings": missing_paragraph_findings,
        "sample_target_exists_active_refs": sample_target_exists_active_refs,
        "substantively_conflicting_norm_refs": substantively_conflicting_norm_refs,
        "worked_examples_audit": worked_examples_audit,
    }

    OUT_PATH.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_PATH}")
    print(json.dumps(report["summary"], ensure_ascii=False, indent=2))
    print("Worked examples rate drift summary:")
    print(json.dumps(worked_examples_audit["rate_drift_summary"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
