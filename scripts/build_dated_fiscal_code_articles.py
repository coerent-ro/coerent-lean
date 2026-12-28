# ABOUTME: Stores Fiscal Code articles as the Ministry of Justice portal consolidated them on a named day.
# ABOUTME: Fetches a missing consolidation once, pins its bytes by SHA-256 and writes the article texts to data/processed.
"""Run from the repository root.

    python -m scripts.build_dated_fiscal_code_articles           # fetch what is missing, write the texts
    python -m scripts.build_dated_fiscal_code_articles --check   # no network, fail on drift

The portal keeps one document per consolidation day of Legea nr. 227/2015. Each stored document holds the
text in force from its day until the day of the next consolidation. The raw response is kept gzipped under
data/raw/related, and data/raw/related/fiscal_code_consolidations.json records its address, the time of
the fetch and the SHA-256 of the uncompressed bytes.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import sys
from datetime import date
from pathlib import Path
from tempfile import TemporaryDirectory

from lxml import html

from scripts.fetch_batch_a import fetch_url
from scripts.process_fiscal_code import parse_official_html

ROOT = Path(__file__).resolve().parents[1]
RAW = ROOT / "data/raw/related"
SOURCES = RAW / "fiscal_code_consolidations.json"
OUT = ROOT / "data/processed/fiscal_code_dated_articles.json"

# Portal document, the day its consolidation starts, the day the next consolidation starts.
CONSOLIDATIONS = [
    (292576, "2025-01-01", "2025-02-01"),
    (294553, "2025-03-15", "2025-04-04"),
    (305349, "2025-12-31", "2026-01-01"),
]
ARTICLES = (
    "67", "68^3", "83", "84", "84^1", "85", "97", "99", "100", "101", "107", "108", "109", "110", "111", "115", "116",
    "117", "123", "170", "174", "183",
    "17", "18^1", "19", "20", "25", "31", "47", "48", "51", "52", "500^2",
    "310", "316",
    "457", "458", "489", "491",
)
# The first day of an article that entered the Code after 1 January 2025. An earlier consolidation lacks it.
ENTERED_ON = {"68^3": "2026-01-01"}


def address(document: int) -> str:
    return f"https://legislatie.just.ro/Public/DetaliiDocument/{document}"


def stored(document: int) -> Path:
    return RAW / f"cf_{document}.html.gz"


def check_days(raw: bytes, document: int, start: str, stop: str) -> None:
    """The page marks its own consolidation in red and lists the next one just before it."""
    page = html.fromstring(raw.decode("utf-8"))
    selected = page.xpath('//a[contains(@style,"color:red") and contains(@title,"Consolidarea")]')
    if len(selected) != 1:
        raise ValueError(f"document {document} does not mark one consolidation as selected")
    following = selected[0].xpath('preceding::a[contains(@title,"Consolidarea")][1]')
    for found, day in ((selected, start), (following, stop)):
        expected = f"Consolidarea din {date.fromisoformat(day):%d.%m.%Y}"
        if not found or found[0].get("title") != expected:
            raise ValueError(f"document {document}: expected {expected!r}")


def fetch_missing(sources: dict) -> None:
    for document, start, stop in CONSOLIDATIONS:
        if stored(document).exists() and str(document) in sources:
            continue
        with TemporaryDirectory() as tmp:
            meta = fetch_url(address(document), Path(tmp) / f"{document}.html")
            raw = Path(meta["raw_path"]).read_bytes()
        check_days(raw, document, start, stop)
        stored(document).write_bytes(gzip.compress(raw, mtime=0))
        sources[str(document)] = {
            "source_url": meta["url"],
            "raw_path": str(stored(document).relative_to(ROOT)),
            "raw_sha256": meta["raw_sha256"],
            "bytes": meta["bytes"],
            "fetched_at_utc": meta["fetched_at_utc"],
        }
        SOURCES.write_text(json.dumps(sources, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def article_record(article: dict) -> dict:
    return {
        "heading": article["heading"],
        "repealed": article["repealed"],
        "amendment_dates": article["amendment_dates"],
        "text": article["text"],
        "text_sha256": article["text_sha256"],
        "paragraphs": {
            paragraph["desig_str"]: {key: paragraph[key] for key in ("text", "text_sha256", "repealed")}
            for paragraph in article["paragraphs"]
        },
    }


def consolidation(document: int, start: str, stop: str, sources: dict) -> dict:
    source = sources.get(str(document))
    if source is None:
        raise ValueError(f"document {document} has no record in {SOURCES.name}")
    raw = gzip.decompress(stored(document).read_bytes())
    if hashlib.sha256(raw).hexdigest() != source["raw_sha256"]:
        raise ValueError(f"document {document}: the stored bytes differ from the recorded SHA-256")
    check_days(raw, document, start, stop)
    # The same operative-text extraction as the current Code, which leaves the amendment notes out.
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / f"{document}.html"
        path.write_bytes(raw)
        parsed = parse_official_html(path)
    found = [a for a in parsed["articles"] if a["desig_str"] in ARTICLES]
    articles = {a["desig_str"]: article_record(a) for a in found}
    absent = [key for key in ARTICLES if stop <= ENTERED_ON.get(key, start)]
    if len(found) != len(articles) or set(articles) != set(ARTICLES) - set(absent):
        raise ValueError(f"document {document}: expected each named article once, found {sorted(articles)}")
    unclear = [d for d in parsed["parser_gate"]["duplicate_operative_paragraphs"] if d["art"] in articles]
    if unclear:
        raise ValueError(f"document {document}: a paragraph number occurs twice in {unclear}")
    return {
        **source,
        "snapshot_date": start,
        "valid_until_exclusive": stop,
        "normalization": parsed["normalization"],
        "absent_articles": absent,
        "articles": {key: articles[key] for key in ARTICLES if key in articles},
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    sources = json.loads(SOURCES.read_text(encoding="utf-8")) if SOURCES.exists() else {}
    if not check:
        fetch_missing(sources)
    try:
        body = [consolidation(document, start, stop, sources) for document, start, stop in CONSOLIDATIONS]
    except ValueError as error:
        print(f"error: {error}")
        return 1
    text = json.dumps(body, ensure_ascii=False, indent=2) + "\n"
    if check:
        if not OUT.exists() or OUT.read_text(encoding="utf-8") != text:
            print(f"out of date: {OUT.relative_to(ROOT)}")
            return 1
        return 0
    OUT.write_text(text, encoding="utf-8")
    for entry in body:
        print(f"{entry['snapshot_date']}: {len(entry['articles'])} articles from {entry['source_url']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
