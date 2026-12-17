# ABOUTME: Maps law source IDs to captured acts, bilingual headings and legal topics.
# ABOUTME: Supplies the citation directory for the law index and fiscal model inputs.
from __future__ import annotations

import json
from functools import lru_cache
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent.parent
PROCESSED_DIR = ROOT / "data" / "processed"


@lru_cache(maxsize=1)
def display_headings() -> dict[str, Any]:
    directory = ROOT / "app" / "data"
    headings = json.loads((directory / "law_headings.json").read_text(encoding="utf-8"))
    headings["fiscal_code"] = json.loads((directory / "fiscal_headings.en.json").read_text(encoding="utf-8"))["headings"]
    return headings


@lru_cache(maxsize=1)
def related_acts() -> dict[str, dict[str, Any]]:
    manifest = json.loads((ROOT / "app/data/related_sources.json").read_text(encoding="utf-8"))
    acts = manifest["acts"]
    for filename in ("batch_c_laws", "batch_d_laws", "batch_a_acts", "batch_b_acts", "batch_c_acts"):
        data = json.loads((PROCESSED_DIR / f"{filename}.json").read_text(encoding="utf-8"))
        for act in data.get("acts", data.get("supplemental_2025_2026_acts", [])):
            acts[act["act_id"]] = act
    for act_id, links in manifest["annexes"].items():
        acts[act_id]["linked_annexes"] = links
    for act_id, designations in manifest["repealed"].items():
        acts[act_id]["repealed_articles"] = designations
    return acts


_PUBLIC_IDS = {
    "oug_120_2021_efactura": "oug_120_2021",
    "oug_41_2022_etransport": "oug_41_2022",
    "legea_431_2023_pillar2": "legea_431_2023",
    "opanaf_1783_2021_saft": "opanaf_1783_2021",
    "opanaf_1337_2024_procedura": "opanaf_1337_2024",
    "opanaf_2545_2022_procedura": "opanaf_2545_2022",
    "oug_70_2024_etva": "oug_70_2024",
    "legea_70_2015_numerar": "legea_70_2015",
    "oug_28_1999_amef": "oug_28_1999",
    "legea_82_1991_contabilitate": "legea_82_1991",
    "legea_448_2006_handicap": "legea_448_2006",
    "og_2_2001_contraventii": "og_2_2001",
    "omfp_1802_2014_ordin": "omfp_1802_2014",
    "cpc_legea_134_2010": "cpc_134_2010",
    "codul_muncii_legea_53_2003": "codul_muncii",
    "oug_70_2024_etva_hist_2025_09_01": "oug_70_2024_2025_09_01",
}
RELATED_ACTS = {
    _PUBLIC_IDS.get(key, key): key for key in display_headings()["acts"] if key != "legea_207_2015_cpf"
}
MAIN_SOURCES = ("fiscal_code", "cpf", "hg_norme")
VALID_LAW_SOURCES = frozenset((*MAIN_SOURCES, *RELATED_ACTS, "dtt", "county_norms"))

# Curated topic -> authoritative pinned citations (used by structured topic_domain from LLM tool call; zero regex on user text).
VERIFIED_TOPIC_ARTICLES: dict[str, list[tuple[str, str]]] = {
    "salary_filing_and_d112": [
        ("fiscal_code", "80"),
        ("fiscal_code", "81"),
        ("fiscal_code", "82"),
        ("fiscal_code", "147"),
        ("cpf", "75"),
        ("cpf", "155"),
    ],
    "monthly_and_survivor_pensions": [
        ("fiscal_code", "101"),
        ("fiscal_code", "100"),
        ("fiscal_code", "154"),
        ("fiscal_code", "157^6"),
        ("fiscal_code", "60"),
        ("legea_141_2025", "overview"),
    ],
    "payroll_deductions_benefits": [
        ("fiscal_code", "76"),
        ("fiscal_code", "77"),
        ("fiscal_code", "78"),
        ("hg_norme", "76"),
        ("hg_146_2026", "overview"),
        # Article III spans two PDF pages. The overview extracts cover only Articles VI and VIII.
        ("oug_89_2025", "page_16"),
        ("oug_89_2025", "page_17"),
    ],
    "srl_deductible_expenses": [
        ("fiscal_code", "25"),
        ("fiscal_code", "26"),
        ("fiscal_code", "28"),
        ("fiscal_code", "22"),
        ("hg_norme", "25"),
        ("hg_norme", "Titlul II | pct. 27"),
        ("oug_8_2026", "overview"),
    ],
    "pfa_deductible_expenses": [
        ("fiscal_code", "68"),
        ("fiscal_code", "118"),
        ("fiscal_code", "148"),
        ("fiscal_code", "170"),
        ("fiscal_code", "174"),
        ("hg_norme", "68"),
        ("legea_51_1995", "46"),
        ("anaf_439_2016", "page_25"),
    ],
    "personal_lease_registration_and_rent": [
        ("fiscal_code", "83"),
        ("fiscal_code", "84"),
        ("fiscal_code", "84^1"),
        ("cpf", "75"),
        ("cpc_134_2010", "181"),
        ("opanaf_161_2025", "overview"),
    ],
    "microenterprise_regime": [
        ("fiscal_code", "47"),
        ("fiscal_code", "51"),
        ("fiscal_code", "52"),
        ("fiscal_code", "54"),
        ("oug_8_2026", "overview"),
    ],
    "dividends_and_cass": [
        ("fiscal_code", "97"),
        ("fiscal_code", "155"),
        ("fiscal_code", "170"),
        ("fiscal_code", "174^1"),
        ("legea_141_2025", "overview"),
    ],
    "company_payout_optimization": [
        ("fiscal_code", "47"),
        ("fiscal_code", "97"),
        ("fiscal_code", "170"),
        ("fiscal_code", "76"),
        ("fiscal_code", "68"),
        ("oug_8_2026", "overview"),
    ],
    "corporate_profit_and_bonus": [
        ("fiscal_code", "19"),
        ("fiscal_code", "18^1"),
        ("fiscal_code", "22"),
        ("fiscal_code", "25"),
        ("oug_8_2026", "page_19"),
        ("oug_8_2026", "page_20"),
        ("omf_987_2026", "annex_1"),
    ],
    "vehicle_input_vat": [
        ("fiscal_code", "298"),
        ("hg_norme", "Titlul VII | pct. 68"),
        ("fiscal_code", "297"),
        ("fiscal_code", "299"),
        ("fiscal_code", "300"),
    ],
    "vat_rates_and_operations": [
        ("fiscal_code", "291"),
        ("fiscal_code", "282"),
        ("fiscal_code", "310"),
        ("fiscal_code", "331"),
        ("legea_141_2025", "overview"),
        ("oug_8_2026", "overview"),
    ],
    "vat_special_and_eu_sme": [
        ("fiscal_code", "310^2"),
        ("fiscal_code", "311"),
        ("fiscal_code", "312"),
        ("fiscal_code", "314"),
        ("fiscal_code", "305"),
    ],
    "digital_compliance_efactura_etransport_saft": [
        ("oug_120_2021", "overview"),
        ("oug_41_2022", "overview"),
        ("opanaf_1783_2021", "overview"),
        ("opanaf_1783_2021", "annex_4"),
        ("oug_70_2024", "overview"),
    ],
    "cash_amef_and_sanctions": [
        ("legea_70_2015", "overview"),
        ("oug_28_1999", "overview"),
        ("legea_448_2006", "overview"),
        ("og_2_2001", "overview"),
    ],
    "cross_border_dtt_wht_a1": [
        ("fiscal_code", "224"),
        ("fiscal_code", "229"),
        ("fiscal_code", "230"),
        ("hg_norme", "224"),
    ],
    "cpf_procedure_deadlines_appeals": [
        ("cpf", "110"),
        ("cpf", "174"),
        ("cpf", "176"),
        ("cpf", "181"),
        ("cpf", "270"),
        ("cpf", "278"),
    ],
    "capital_gains_crypto_cei": [
        ("fiscal_code", "94"),
        ("fiscal_code", "96^1"),
        ("fiscal_code", "111"),
        ("fiscal_code", "116"),
        ("legea_202_2026", "overview"),
    ],
    "local_and_luxury_taxes": [
        ("fiscal_code", "456"),
        ("fiscal_code", "460"),
        ("fiscal_code", "462"),
        ("fiscal_code", "470"),
        ("fiscal_code", "500^1"),
        ("fiscal_code", "500^2"),
        ("legea_239_2025", "overview"),
    ],
    "general_fiscal_code": [
        ("fiscal_code", "1"),
        ("fiscal_code", "11"),
    ],
}

TOPIC_DOMAIN_LIST: tuple[str, ...] = tuple(VERIFIED_TOPIC_ARTICLES.keys())
