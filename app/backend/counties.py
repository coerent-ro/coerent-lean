# ABOUTME: Serves ANAF's 2026 Article 69 income norm schedules by county ID and original PDF page.
# ABOUTME: Verifies the captured text and keeps pages without a text layer separate from evidence.

from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
from typing import Any

from app.backend.corpus import plain

DIRECTORY = Path(__file__).resolve().parents[2] / "data/processed/county_norms_2026"


@lru_cache(maxsize=1)
def _manifest() -> dict[str, Any]:
    return json.loads((DIRECTORY / "index.json").read_text(encoding="utf-8"))


def county_norms_year() -> int:
    return int(_manifest()["year"])


@lru_cache(maxsize=1)
def county_directory() -> dict[str, dict]:
    schedules = {code: dict(info) for code, info in _manifest()["schedules"].items()}
    for code, info in schedules.items():
        info["ids"] = [code, *(f"{code}.page_{i}" for i in range(1, info["pages"] + 1))]
    return schedules


@lru_cache(maxsize=42)
def _pages(code: str) -> list[str]:
    info = county_directory()[code]
    pages = json.loads((DIRECTORY / f"{code}.json").read_text(encoding="utf-8"))
    scans = [n for n, text in enumerate(pages, 1) if not text.strip()]
    if (len(pages) != info["pages"] or scans != info["scan_pages"]
            or sha256("\f".join(pages).encode()).hexdigest() != info["text_sha256"]):
        raise ValueError(f"Stale ANAF income norm schedule for {code}")
    return pages


def county_record(key: str) -> dict[str, Any] | None:
    code = key.partition(".")[0]
    info = county_directory().get(code)
    if info is None or key not in info["ids"]:
        return None
    page = info["ids"].index(key)
    pages = _pages(code)
    en = f"{info['county']} · 2026 income norms"
    ro = "Norme de venit 2026"
    coverage = info["coverage"]
    if page:
        en += f" · Page {page}"
        ro += f" · Pagina {page}"
        coverage = "scan_only" if page in info["scan_pages"] else "text_layer"
        selected = [(page, pages[page - 1])]
    else:
        selected = list(enumerate(pages, 1))
    paragraphs = [{"para": f"{code}.page_{n}", "text": text} for n, text in selected if text.strip()]
    text = "\f".join(value for _, value in selected) if paragraphs else ""
    digest = sha256(text.encode()).hexdigest()
    if page in info.get("blank_pages", ()):
        en += " · Blank page without income norm entries"
        ro += " · Pagină goală, fără norme de venit"
    elif coverage == "scan_only":
        en += " · Scanned PDF without extractable text"
        ro += " · PDF scanat fără text disponibil"
    elif coverage == "partial_text":
        en += " · Some pages have no extractable text"
        ro += " · Unele pagini nu au text disponibil"
    citation = f"{info['county']} · {plain(ro)}"
    label = f"{info['county']} · {ro}"
    return {
        "law_source": "county_norms", "designation": key,
        "act_label": "ANAF income norms for 2026", "act_label_ro": "Norme de venit ANAF pentru 2026",
        "label": citation, "label_en": en, "label_ro": label,
        "heading": citation, "heading_en": en, "heading_ro": label,
        # The county manifest dates the PDF capture, not a consolidation of the schedule.
        "snapshot_date": None, "captured_on": info["snapshot_date"],
        "repealed": False, "source_url": info["source_url"],
        **({"regional_schedule": info["regional_schedule"]} if "regional_schedule" in info else {}),
        "raw_sha256": info["raw_sha256"], "text_sha256": digest, "source_sha256": digest,
        "coverage": coverage, "text": text, "paragraphs": paragraphs, "related_hg_points": [],
    }
