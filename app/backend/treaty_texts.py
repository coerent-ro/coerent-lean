# ABOUTME: Serves ANAF treaties, protocols, suspension orders and MLI syntheses from the verified directory.
# ABOUTME: Keeps application dates, source captures, scope and bilingual titles separate from the quoted law.

from __future__ import annotations

import hashlib
import json
from functools import lru_cache
from pathlib import Path
from typing import Any

from app.backend.corpus import plain

DIRECTORY = Path(__file__).resolve().parents[2] / "data/processed/treaties"

_LABELS = {
    "treaty": ("Double taxation treaty", "Convenție de evitare a dublei impuneri"),
    "previous": ("Previous treaty", "Convenție anterioară"),
    "protocol": ("Amending protocol", "Protocol de modificare"),
    "reciprocity": ("ANAF notice on reciprocal exemptions", "Informare ANAF despre scutirile reciproce"),
    "suspension": ("Suspension order", "Ordin de suspendare"),
    "mli": ("MLI synthesis for reference", "Text sintetizat MLI pentru consultare"),
    "previous_mli": ("MLI synthesis for the previous treaty", "Text sintetizat MLI al convenției anterioare"),
}
_DATE_LABELS = {
    "GB": (
        "Romania 01.01.2026, UK corporation tax 01.04.2026, UK income tax 06.04.2026",
        "România 01.01.2026, Regatul Unit 01.04.2026 pentru impozitul pe corporație și 06.04.2026 pentru impozitul pe venit",
    ),
    "GB.previous": (
        "Romania 01.04.1976–31.12.2025, UK corporation tax 01.04.1976–31.03.2026, UK income tax 01.04.1976–05.04.2026",
        "România 01.04.1976–31.12.2025, Regatul Unit 01.04.1976–31.03.2026 pentru impozitul pe corporație și 01.04.1976–05.04.2026 pentru impozitul pe venit",
    ),
    "IN": ("Romania 01.01.2014, India 01.04.2014", "România 01.01.2014, India 01.04.2014"),
    "IN.previous": (
        "Romania 01.01.1988–31.12.2013, India 01.04.1988–01.04.2014",
        "România 01.01.1988–31.12.2013, India 01.04.1988–01.04.2014",
    ),
    "SG": ("Romania 01.01.2003, Singapore 01.01.2004", "România 01.01.2003, Singapore 01.01.2004"),
}


@lru_cache(maxsize=1)
def treaty_directory() -> dict[str, dict]:
    """List countries, instruments and unambiguous article / PDF page IDs without loading their texts."""
    return json.loads((DIRECTORY / "index.json").read_text(encoding="utf-8"))


@lru_cache(maxsize=90)
def _load(iso: str) -> dict:
    country = json.loads((DIRECTORY / f"{iso}.json").read_text(encoding="utf-8"))
    for doc in country["texts"].values():
        if hashlib.sha256(doc["text"].encode()).hexdigest() != doc["text_sha256"]:
            raise ValueError(f"Stale treaty text for {iso}")
    return country


def treaty_record(key: str) -> dict[str, Any] | None:
    iso = key.partition(".")[0]
    entry = treaty_directory().get(iso)
    if entry is None or key not in entry["ids"]:
        return None
    data = _load(iso)
    treaty = data["treaty"]
    doc_id, _, part = key.rpartition(".") if key not in entry["documents"] else (key, "", "")
    document = data["texts"][doc_id]
    info = treaty["documents"][doc_id]
    text = document["text"]
    en, ro = _LABELS[info["kind"]]
    en = f"{treaty['country_en']} · {en}"
    if info["kind"] == "protocol":
        number = doc_id.split("_")[-1]
        en, ro = f"{en} {number}", f"{ro} {number}"
    if part:
        a, b = document["parts"][part]
        text = text[a:b]
        if part.startswith("page_"):
            en += f" · Page {part[5:]}"
            ro += f" · Pagina {part[5:]}"
        else:
            en += f" · Art. {part}"
            ro += f" · Art. {part}"
    label = f"{treaty['country_ro']} · {plain(ro)}"
    heading_en, heading_ro = en, ro
    if dates := info.get("application_dates"):
        date_en, date_ro = _DATE_LABELS.get(doc_id, (dates, dates))
        heading_en += f" · {date_en}"
        heading_ro += f" · {date_ro}"
    if suspended := treaty.get("suspended_from"):
        heading_en += f" · Suspended from {suspended}"
        heading_ro += f" · Suspendată de la {suspended}"
    sha = hashlib.sha256(text.encode()).hexdigest()
    return {
        "law_source": "dtt",
        "designation": key,
        "act_label": "Double taxation treaties",
        "act_label_ro": "Convenții de evitare a dublei impuneri",
        "label": label,
        "label_en": en,
        "label_ro": f"{treaty['country_ro']} · {ro}",
        "heading": f"{treaty['country_ro']} · {plain(heading_ro)}",
        "heading_en": heading_en,
        "heading_ro": f"{treaty['country_ro']} · {heading_ro}",
        "snapshot_date": None,
        "captured_on": info["captured_on"],
        "repealed": info["kind"] in {"previous", "previous_mli"},
        "treaty": {**treaty, "document_id": doc_id},
        "source_url": info["source_url"],
        "raw_sha256": info["raw_sha256"],
        "text_sha256": sha,
        "source_sha256": sha,
        "coverage": info["coverage"],
        "text": text,
        "paragraphs": [{"para": key, "text": text}],
        "related_hg_points": [],
    }
