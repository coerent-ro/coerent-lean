# ABOUTME: Rebuilds the bilingual directory of treaties and associated instruments from pinned ANAF records.
# ABOUTME: Extracts complete texts, separate article or page addresses, source dates and original byte digests.

"""Run python -m scripts.build_treaty_texts [--check] from the repository root."""

import argparse
import gzip
import hashlib
import io
import json
import re
from collections import Counter
from pathlib import Path

from lxml import html
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data/processed/treaties"
SUPPLEMENT = ROOT / "data/raw/related/treaties/index.json"
SUSPENDED = {"BY": "2024-11-12", "RU": "2024-10-14"}
# ANAF publishes selected articles of some multi-instrument ratification decrees alongside the treaty.
# The displayed omissions are in the source itself. Preserve them and avoid claiming full decree coverage.
EXCERPTED_DECREES = {
    "BD",
    "CY",
    "DK",
    "EG",
    "JO",
    "MY",
    "LK",
    "SE",
    "TN",
    "TR",
    "ZM",
    "AT.previous",
    "BE.previous",
    "CA.previous",
    "IN.previous",
    "IT.previous",
    "BA.previous",
    "MA.previous",
    "NO.previous",
    "NL.previous",
    "PK.previous",
    "ES.previous",
}
ARTICLE = re.compile(r"^(?:ART\.?|ARTICOLUL)[ \t]*([0-9]+)\.?(?=$|[ \t]+)", re.MULTILINE | re.IGNORECASE)


def _read(source: dict) -> bytes:
    path = ROOT / source["raw_file"]
    blob = path.read_bytes()
    if path.suffix == ".gz":
        blob = gzip.decompress(blob)
    if hashlib.sha256(blob).hexdigest() != source["raw_sha256"]:
        raise ValueError(f"Unverified capture {path}")
    return blob


def _html_text(raw: bytes) -> str:
    page = html.fromstring(raw)
    for el in page.xpath('//script|//style|//*[@id="readspeaker_button01"]'):
        el.drop_tree()
    for el in page.xpath("//p|//h1|//h2|//h3|//div|//tr|//br"):
        el.tail = "\u241e" + (el.tail or "")
    text = "\n".join(" ".join(line.split()) for line in page.body.text_content().split("\u241e") if line.strip())
    if not text or "\ufffd" in text or page.xpath("//img"):
        raise ValueError("Check HTML encoding, text or images")
    return text


def _articles(text: str) -> dict[str, tuple[int, int]]:
    # Ignore the ratification decree's article numbers preceding the treaty's own article 1.
    # Do not silently repair duplicate printed labels, jumps in numbering or the boundary with an embedded protocol.
    marks = [(int(m[1]), m.start()) for m in ARTICLE.finditer(text)]
    start = max(i for i, (n, _) in enumerate(marks) if n == 1)
    marks = marks[start:]
    counts = Counter(n for n, _ in marks)
    return {
        str(n): (left, right - 1)
        for (n, left), (next_n, right) in zip(marks, marks[1:])
        if counts[n] == 1 and next_n == n + 1
    }


def _document(key: str, info: dict) -> dict:
    raw = _read(info)
    partial = key in EXCERPTED_DECREES
    if raw.startswith(b"%PDF"):
        pages = PdfReader(io.BytesIO(raw)).pages
        blocks = [page.extract_text().strip() for page in pages]
        if not blocks or any(not b or "\ufffd" in b for b in blocks):
            raise ValueError(f"Review PDF text layer for {key}")
        partial = any(len(page.images) for page in pages)
        text = "\n\n".join(blocks)
        parts = {}
        pos = 0
        for num, block in enumerate(blocks, 1):
            parts[f"page_{num}"] = (pos, pos + len(block))
            pos += len(block) + 2
    else:
        text = _html_text(raw)
        parts = _articles(text) if info["kind"] in ("treaty", "previous") else {}
    return {
        "coverage": "text_only" if partial else "full_text",
        "text_sha256": hashlib.sha256(text.encode()).hexdigest(),
        "parts": parts,
        "text": text,
    }


def _instruments(group: list, row: dict, index_date: str, supplement: dict) -> dict:
    # Each link has a triple of ratification, publication and date cells. Include direct TD siblings
    # because the ANAF row for the Israeli protocol omits its opening TR.
    cells = [el for node in group for el in node.xpath('descendant-or-self::td[@class="celule4"]')]
    links = [el.get("href") for node in group for el in node.xpath(".//a[@href]")]
    iso = row["iso2"]
    descriptor = {iso: row}
    descriptor.update({f"{iso}.protocol_{i}": p for i, p in enumerate(row["amending_protocols"], 1)})
    items = {
        record.get("anaf_url", record.get("anaf_treaty_url")): (
            key,
            {
                "raw_file": record["raw_file"],
                "raw_sha256": record["raw_sha256"],
                "captured_on": index_date,
                "kind": "treaty" if key == iso else "protocol",
            },
        )
        for key, record in descriptor.items()
    }
    for key, info in supplement.items():
        if key.partition(".")[0] == iso:
            url = info.get("directory_url", info["source_url"])
            items[url] = (key, {**info, "kind": key.split(".")[1]})
    if None in items:  # Norway's synthesis has date cells but no hyperlink.
        links.append(None)
    suspension = None
    if row["status"] == "suspended":
        suspension = links.pop()
        if not suspension.endswith("/" + Path(row["suspension_order_file"]).name):
            raise ValueError(f"Unexpected order at {suspension}")
    if len(cells) != 3 * len(links) or set(links) != items.keys():
        raise ValueError(f"Review ANAF links and cells for {iso}")
    records = {}
    for i, url in enumerate(links):
        key, info = items[url]
        triple = [" ".join(" ".join(cell.itertext()).split()) for cell in cells[3 * i : 3 * i + 3]]
        if info["kind"] in ("mli", "previous_mli"):
            if triple != ["-", "-", "(*)"]:
                raise ValueError(f"Check synthesis metadata for {key}")
        else:
            info.update(dict(zip(("ratification_law", "official_gazette", "application_dates"), triple, strict=True)))
        info.setdefault("source_url", url)
        records[key] = info
    if suspension:
        records[iso + ".suspension"] = {
            "kind": "suspension",
            "raw_file": row["suspension_order_file"],
            "raw_sha256": row["suspension_order_sha256"],
            "captured_on": index_date,
            "source_url": suspension,
            "application_dates": SUSPENDED[iso],
        }
    return records


def _write(path: Path, data: dict, check: bool) -> None:
    encoded = (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()
    if check:
        if not path.exists() or path.read_bytes() != encoded:
            raise ValueError(f"Regenerate {path}")
    else:
        path.write_bytes(encoded)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    batch = json.loads((ROOT / "data/processed/batch_c_dtt.json").read_text())
    directory = batch["metadata"]["anaf_dtt_index"]
    page = html.fromstring(_read(directory))
    rows = page.xpath('//tr[td[@class="celule1"]]')
    supplement = json.loads(SUPPLEMENT.read_text())
    notices = json.loads(SUPPLEMENT.with_name("annual_notices.json").read_text())
    index = {}
    if not check:
        OUT.mkdir(exist_ok=True)
    for element, treaty in zip(rows, batch["treaties"], strict=True):
        iso = treaty["iso2"]
        group = [element]
        for sibling in element.itersiblings():
            if sibling in rows:
                break
            group.append(sibling)
        instruments = _instruments(group, treaty, directory["fetched_date"], supplement)
        # These annual confirmations are published separately from the treaty directory.
        for notice in notices:
            if iso in notice["countries"]:
                key = f"{iso}.{notice['kind']}_{notice['application_dates']}"
                if key in instruments:
                    raise ValueError(f"Check duplicate confirmation for {key}")
                instruments[key] = {k: v for k, v in notice.items() if k != "countries"}
        metadata = {key: treaty[key] for key in ("iso2", "country_en", "country_ro", "status")}
        if not metadata["country_en"] or not metadata["country_ro"]:
            raise ValueError(f"Missing bilingual country name for {iso}")
        metadata.update(
            index_url=directory["source_url"],
            index_date=directory["fetched_date"],
            index_sha256=directory["raw_sha256"],
            documents=instruments,
        )
        if iso in SUSPENDED:
            metadata.update(suspended_from=SUSPENDED[iso], suspension_note=treaty["suspension_note"])
        texts = {}
        ids = []
        for key, record in instruments.items():
            document = _document(key, record)
            record.pop("raw_file")
            record["coverage"] = document["coverage"]
            ids.append(key)
            ids.extend(f"{key}.{part}" for part in document["parts"])
            texts[key] = document
        _write(OUT / f"{iso}.json", {"treaty": metadata, "texts": texts}, check)
        index[iso] = {
            "country_en": metadata["country_en"],
            "country_ro": metadata["country_ro"],
            "documents": list(instruments),
            "ids": ids,
        }
        print(iso, len(texts), len(ids), flush=True)
    _write(OUT / "index.json", index, check)


if __name__ == "__main__":
    main()
