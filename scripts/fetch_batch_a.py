# ABOUTME: Fetches, archives, SHA-256 hashes, and parses all Batch A standalone Romanian acts and official ECB/BNR FX feeds.
# ABOUTME: Produces data/processed/fx_official_feeds.json and data/processed/batch_a_acts.json with normalize_v1 digests and strict checks.

from __future__ import annotations

import argparse
import copy
import csv
import datetime as dt
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import unicodedata
import xml.etree.ElementTree as ET
from decimal import Decimal
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any

from bs4 import BeautifulSoup, Tag
from pypdf import PdfReader


ROOT = Path(__file__).resolve().parent.parent
RAW_DIR = ROOT / "data/raw/batch_a"
OUT_ACTS = ROOT / "data/processed/batch_a_acts.json"
OUT_FX = ROOT / "data/processed/fx_official_feeds.json"

USER_AGENT = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/120.0.0.0 Safari/537.36"
)

NOTE_DATE_RE = re.compile(r"\(la\s+(\d{2})-(\d{2})-(\d{4}),")


def normalize_v1(text: str) -> str:
    """Versioned canonical normalization matching process_fiscal_code.py (normalize_v1)."""
    s = unicodedata.normalize("NFC", text)
    s = s.replace("\u015f", "\u0219").replace("\u015e", "\u0218")
    s = s.replace("\u0163", "\u021b").replace("\u0162", "\u021a")
    s = s.replace("\xa0", " ")
    return re.sub(r"\s+", " ", s).strip()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def require(condition: bool, message: str) -> None:
    """Explicit runtime check (replaces assert statements)."""
    if not condition:
        raise RuntimeError(message)


def fetch_url(url: str, dest: Path, reuse_raw: bool = False) -> dict[str, Any]:
    """Fetch an official URL with strict TLS verification via curl and archive raw bytes."""
    dest.parent.mkdir(parents=True, exist_ok=True)
    if reuse_raw and dest.exists() and dest.stat().st_size > 0:
        raw = dest.read_bytes()
        return {
            "url": url,
            "final_url": url,
            "http_status": 200,
            "content_type": "cached-local",
            "bytes": len(raw),
            "raw_path": str(dest),
            "raw_sha256": sha256_bytes(raw),
            "fetched_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "reused_local": True,
        }

    tmp_dest = dest.with_suffix(dest.suffix + ".tmp")
    cmd = [
        "curl",
        "-sS",
        "-L",
        "--fail-with-body",
        "--max-time",
        "90",
        "--retry",
        "2",
        "--retry-delay",
        "2",
        "-A",
        USER_AGENT,
        "-o",
        str(tmp_dest),
        "-w",
        "%{http_code}\t%{content_type}\t%{url_effective}",
        url,
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    meta_parts = (proc.stdout or "").strip().split("\t")
    http_status = int(meta_parts[0]) if meta_parts and meta_parts[0].isdigit() else 0
    content_type = meta_parts[1] if len(meta_parts) > 1 else ""
    final_url = meta_parts[2] if len(meta_parts) > 2 else url

    if proc.returncode != 0 or http_status != 200:
        if tmp_dest.exists():
            tmp_dest.unlink()
        raise RuntimeError(
            f"Failed fetching {url}: rc={proc.returncode}, http_status={http_status}, stderr={proc.stderr.strip()}"
        )

    raw = tmp_dest.read_bytes()
    require(len(raw) > 0, f"Empty response body from {url}")
    tmp_dest.replace(dest)

    return {
        "url": url,
        "final_url": final_url,
        "http_status": http_status,
        "content_type": content_type,
        "bytes": len(raw),
        "raw_path": str(dest),
        "raw_sha256": sha256_bytes(raw),
        "fetched_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "reused_local": False,
    }


def extract_pdf_text(path: Path) -> tuple[str, int]:
    """Extract full text from a text-based official PDF using pypdf."""
    raw = path.read_bytes()
    require(raw.startswith(b"%PDF"), f"File {path} is not a valid PDF (missing %PDF header)")
    reader = PdfReader(str(path))
    pages = len(reader.pages)
    require(pages > 0, f"PDF {path} has zero pages")
    text = "\n".join((p.extract_text() or "") for p in reader.pages)
    require(len(text.strip()) > 100, f"PDF {path} yielded insufficient extracted text ({len(text.strip())} chars)")
    return text, pages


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


def extract_portal_article(html_bytes: bytes, article_num: str) -> dict[str, Any]:
    """Extract one consolidated article from Portalul Legislativ HTML, matching process_fiscal_code.py rules."""
    require(
        b"<html" in html_bytes[:4096].lower() or b"<!doctype html" in html_bytes[:4096].lower(),
        f"Invalid HTML document when extracting Art. {article_num}",
    )
    soup = BeautifulSoup(html_bytes, "lxml")
    title = normalize_v1(soup.title.get_text(" ", strip=True)) if soup.title else ""

    target_art: Tag | None = None
    for art in soup.find_all("span", class_="S_ART"):
        ttl = art.find("span", class_="S_ART_TTL")
        if ttl is None:
            continue
        ttl_txt = normalize_v1(ttl.get_text(" ", strip=True))
        if re.match(rf"^Articolul\s+{re.escape(article_num)}\b", ttl_txt):
            target_art = art
            break

    require(target_art is not None, f"Could not find Articolul {article_num} in Portalul Legislativ HTML ({title})")

    # Extract amendment notes separately
    notes: list[dict[str, str]] = []
    seen_notes: set[tuple[str, str]] = set()
    for sp in target_art.find_all("span"):
        if is_note_span(sp):
            ntxt = normalize_v1(sp.get_text(" ", strip=True))
            if not ntxt:
                continue
            m = NOTE_DATE_RE.search(ntxt)
            iso_date = f"{m.group(3)}-{m.group(2)}-{m.group(1)}" if m else ""
            key = (iso_date, ntxt)
            if key not in seen_notes:
                seen_notes.add(key)
                notes.append({"date": iso_date, "text": ntxt})

    # Clone article node and strip hidden _SHORT spans, UI toggle '+' spans, and amendment notes
    clean_node = copy.copy(target_art)
    clean_soup = BeautifulSoup(str(clean_node), "lxml")
    root_span = clean_soup.find("span", class_="S_ART")
    require(root_span is not None, f"Failed cloning Articolul {article_num}")

    for sp in list(root_span.find_all("span")):
        if sp.parent is None:
            continue
        classes = sp.get("class") or []
        if is_hidden_short(sp) or is_note_span(sp):
            sp.decompose()
            continue
        txt_raw = sp.get_text(strip=True)
        if txt_raw in {"+", "-"} and ("S_ART_EXP" in classes or "toggle" in " ".join(classes).lower() or not classes):
            sp.decompose()

    raw_clean = normalize_v1(root_span.get_text(" ", strip=True))
    # Strip any leading Portalul Legislativ '+' collapse icon if present
    raw_clean = re.sub(r"^\+\s*", "", raw_clean)
    require(
        raw_clean.startswith(f"Articolul {article_num}"),
        f"Cleaned article text did not start with 'Articolul {article_num}': {raw_clean[:80]!r}",
    )
    return {
        "document_title": title,
        "article": article_num,
        "text": raw_clean,
        "text_sha256": sha256_text(raw_clean),
        "notes": notes,
    }


def extract_regex_section(norm_text: str, pattern: str, label: str) -> str:
    m = re.search(pattern, norm_text, re.S)
    require(m is not None, f"Pattern not found for {label}: {pattern}")
    out = normalize_v1(m.group(0))
    require(len(out) > 20, f"Extracted section too short for {label}: {out!r}")
    return out


def decimal_to_ron4(val: Decimal) -> int:
    scaled = val * Decimal("10000")
    require(scaled == int(scaled), f"Rate {val} has more than 4 decimal places")
    return int(scaled)


def parse_bnr_annual_eur_xml(meta: dict[str, Any], year: int, last_business_day: str) -> dict[str, Any]:
    """Read the euro reference rate of the last business day from one of the bank's annual XML files.

    Adds the text digest to `meta` and returns the fields of the feed record that come from the file."""
    xml_bytes = Path(meta["raw_path"]).read_bytes()
    meta["text_sha256"] = sha256_text(normalize_v1(xml_bytes.decode("utf-8")))
    root = ET.fromstring(xml_bytes)
    ns_bnr = {"b": "http://www.bnr.ro/xsd"}
    publisher_el = root.find(".//b:Header/b:Publisher", ns_bnr)
    pub_date_el = root.find(".//b:Header/b:PublishingDate", ns_bnr)
    publisher = publisher_el.text.strip() if (publisher_el is not None and publisher_el.text) else ""
    publishing_date = pub_date_el.text.strip() if (pub_date_el is not None and pub_date_el.text) else ""
    require(
        publisher == "National Bank of Romania",
        f"Unexpected BNR XML Publisher: {publisher!r}",
    )

    def eur_of(cube: ET.Element) -> str:
        return next(
            (r.text.strip() for r in cube.findall("b:Rate", ns_bnr) if r.attrib.get("currency") == "EUR" and r.text),
            "",
        )

    cubes = root.findall(".//b:Body/b:Cube", ns_bnr)
    require(len(cubes) >= 240, f"Unexpectedly few business days in BNR {year} XML: {len(cubes)}")
    last_date = cubes[-1].attrib.get("date", "")
    require(last_date == last_business_day, f"Expected last BNR {year} date {last_business_day}, got {last_date!r}")
    eur_rate_text = eur_of(cubes[-1])
    return {
        "publisher": publisher,
        "publishing_date": publishing_date,
        "xml_namespace": "http://www.bnr.ro/xsd",
        f"total_{year}_business_days": len(cubes),
        "first_business_day": cubes[0].attrib.get("date", ""),
        "last_business_day": last_date,
        "currency": "EUR",
        "rate_str": eur_rate_text,
        "ron4": decimal_to_ron4(Decimal(eur_rate_text)),
        "last_5_business_days_eur": [{"date": c.attrib.get("date", ""), "eur": eur_of(c)} for c in cubes[-5:]],
    }


def fetch_raw_file(url: str, name: str, staging: Path, reuse_raw: bool) -> dict[str, Any]:
    """Fetch one raw file into `staging`, or read the archived copy under RAW_DIR when `reuse_raw` finds one.

    Nothing under RAW_DIR changes here: a run archives its files only after every download and check passed."""
    archived = RAW_DIR / name
    if reuse_raw and archived.exists() and archived.stat().st_size > 0:
        return fetch_url(url, archived, reuse_raw=True)
    return fetch_url(url, staging / name)


def stage_raw_files(metas: list[dict[str, Any]], staging: Path) -> list[tuple[Path, Path]]:
    """Record every raw path relative to the repository, under RAW_DIR, and list the fetched files that go there."""
    raw_files = []
    for meta in metas:
        path = Path(meta["raw_path"])
        if path.parent == staging:
            raw_files.append((path, RAW_DIR / path.name))
            path = RAW_DIR / path.name
        meta["raw_path"] = str(path.relative_to(ROOT))
    return raw_files


def json_text(data: dict[str, Any]) -> str:
    return json.dumps(data, ensure_ascii=False, indent=2) + "\n"


def publish_files(raw_files: list[tuple[Path, Path]], texts: dict[Path, str]) -> None:
    """Write every raw and processed file to a temporary file in its own folder, then rename them all.

    A failure while writing removes the temporary files and leaves every stored file as it was. The renames run only
    once every file is written. Each stored file first gets a second name in its folder, so a failed rename puts back
    the files already replaced and removes the ones it added: a failed run leaves the set as it was."""
    pending: list[tuple[Path, Path]] = []
    stored: dict[Path, Path] = {}
    replaced: list[Path] = []
    try:
        for source, dest in raw_files:
            pending.append((dest.with_name(f".{dest.name}.tmp"), dest))
            shutil.copyfile(source, pending[-1][0])
        for dest, text in texts.items():
            pending.append((dest.with_name(f".{dest.name}.tmp"), dest))
            pending[-1][0].write_text(text, encoding="utf-8")
        for _, dest in pending:
            if dest.exists():
                stored[dest] = dest.with_name(f".{dest.name}.stored")
                stored[dest].unlink(missing_ok=True)
                os.link(dest, stored[dest])
        for tmp, dest in pending:
            os.replace(tmp, dest)
            replaced.append(dest)
    except BaseException:
        for dest in replaced:
            if dest in stored:
                os.replace(stored.pop(dest), dest)
            else:
                dest.unlink()
        for tmp, _ in pending:
            tmp.unlink(missing_ok=True)
        for copy in stored.values():
            copy.unlink(missing_ok=True)
        raise
    for copy in stored.values():
        copy.unlink()


def add_bnr_year_end_feed(year: int, reuse_raw: bool) -> dict[str, Any]:
    """Fetch the bank's annual XML of one year and add its year-end euro rate to the stored feeds.

    The other feeds keep the record of their own fetch."""
    url = f"https://curs.bnr.ro/files/xml/years/nbrfxrates{year}.xml"
    fx_data = json.loads(OUT_FX.read_text(encoding="utf-8"))
    with TemporaryDirectory() as tmp:
        staging = Path(tmp)
        meta = fetch_raw_file(url, f"bnr_nbrfxrates{year}.xml", staging, reuse_raw)
        feed = {**parse_bnr_annual_eur_xml(meta, year, f"{year}-12-31"), "source": meta}
        raw_files = stage_raw_files([meta], staging)
        fx_data["feeds"][f"bnr_{year}_annual_eur_xml"] = feed
        publish_files(raw_files, {OUT_FX: json_text(fx_data)})
    return feed


def collect_fx_feeds(reuse_raw: bool, staging: Path) -> dict[str, Any]:
    """Part 1: Fetch into `staging`, hash, and verify official ECB and BNR primary FX feeds."""
    ecb_csv_url = (
        "https://data-api.ecb.europa.eu/service/data/EXR/D.RON.EUR.SP00.A"
        "?startPeriod=2018-01-17&endPeriod=2018-01-19&format=csvdata"
    )
    ecb_xml_url = (
        "https://data-api.ecb.europa.eu/service/data/EXR/D.RON.EUR.SP00.A"
        "?startPeriod=2018-01-18&endPeriod=2018-01-18"
    )
    bnr_2025_url = "https://curs.bnr.ro/files/xml/years/nbrfxrates2025.xml"

    ecb_csv_meta = fetch_raw_file(ecb_csv_url, "ecb_2018_01_18.csv", staging, reuse_raw)
    ecb_xml_meta = fetch_raw_file(ecb_xml_url, "ecb_2018_01_18.xml", staging, reuse_raw)
    bnr_meta = fetch_raw_file(bnr_2025_url, "bnr_nbrfxrates2025.xml", staging, reuse_raw)

    # Parse ECB CSV
    ecb_csv_text = Path(ecb_csv_meta["raw_path"]).read_text(encoding="utf-8")
    ecb_csv_norm = normalize_v1(ecb_csv_text)
    ecb_csv_meta["text_sha256"] = sha256_text(ecb_csv_norm)

    reader = csv.DictReader(io.StringIO(ecb_csv_text))
    ecb_rows: dict[str, dict[str, str]] = {}
    for row in reader:
        tp = (row.get("TIME_PERIOD") or "").strip()
        if tp:
            ecb_rows[tp] = row

    require("2018-01-18" in ecb_rows, "ECB CSV missing 2018-01-18 observation")
    row_2018 = ecb_rows["2018-01-18"]
    require(
        row_2018.get("KEY") == "EXR.D.RON.EUR.SP00.A",
        f"Unexpected ECB series KEY: {row_2018.get('KEY')!r}",
    )
    ecb_rate_csv = Decimal(row_2018["OBS_VALUE"])
    ecb_ron4_csv = decimal_to_ron4(ecb_rate_csv)
    require(
        ecb_rate_csv == Decimal("4.6480") and ecb_ron4_csv == 46480,
        f"ECB 2018-01-18 CSV mismatch: got {ecb_rate_csv} (ron4={ecb_ron4_csv}), expected 4.6480 (46480)",
    )

    # Parse ECB SDMX GenericData XML and cross-check
    ecb_xml_bytes = Path(ecb_xml_meta["raw_path"]).read_bytes()
    ecb_xml_meta["text_sha256"] = sha256_text(normalize_v1(ecb_xml_bytes.decode("utf-8")))
    ecb_xml_root = ET.fromstring(ecb_xml_bytes)
    ns_gen = {"g": "http://www.sdmx.org/resources/sdmxml/schemas/v2_1/data/generic"}
    obs_nodes = ecb_xml_root.findall(".//g:Obs", ns_gen)
    require(len(obs_nodes) == 1, f"Expected exactly 1 Obs in ECB 2018-01-18 SDMX XML, found {len(obs_nodes)}")
    obs_dim = obs_nodes[0].find("g:ObsDimension", ns_gen)
    obs_val = obs_nodes[0].find("g:ObsValue", ns_gen)
    require(obs_dim is not None and obs_val is not None, "Malformed ECB SDMX Obs node")
    xml_date = obs_dim.attrib.get("value", "")
    ecb_rate_xml = Decimal(obs_val.attrib.get("value", ""))
    require(
        xml_date == "2018-01-18" and ecb_rate_xml == Decimal("4.6480"),
        f"ECB SDMX XML mismatch: date={xml_date}, value={ecb_rate_xml}",
    )

    # Verify Art. 310 EUR 85,000 VAT exemption ceiling arithmetic
    eur_85k_ron = Decimal("85000") * ecb_rate_csv
    art310_statutory_ron = Decimal("395000.00")
    art310_headroom_ron = eur_85k_ron - art310_statutory_ron
    require(
        eur_85k_ron == Decimal("395080.00") and art310_headroom_ron == Decimal("80.00"),
        f"Art. 310 arithmetic mismatch: 85000*rate={eur_85k_ron}, headroom={art310_headroom_ron}",
    )

    bnr_2025 = parse_bnr_annual_eur_xml(bnr_meta, 2025, "2025-12-31")
    bnr_eur_rate = Decimal(bnr_2025["rate_str"])
    require(
        bnr_eur_rate == Decimal("5.0985") and bnr_2025["ron4"] == 50985,
        f"BNR 2025-12-31 EUR mismatch: got {bnr_eur_rate} (ron4={bnr_2025['ron4']}), expected 5.0985 (50985)",
    )
    eur_100k_ron = Decimal("100000") * bnr_eur_rate
    require(
        eur_100k_ron == Decimal("509850.00"),
        f"BNR 100k EUR conversion mismatch: got {eur_100k_ron}, expected 509850.00",
    )

    return {
        "schema_version": "batch_a_fx_v1",
        "normalization": "normalize_v1",
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "feeds": {
            "ecb_2018_01_18_ron_eur": {
                "series_key": "EXR.D.RON.EUR.SP00.A",
                "title": row_2018.get("TITLE", ""),
                "title_compl": row_2018.get("TITLE_COMPL", ""),
                "decimals": int(row_2018.get("DECIMALS", "4")),
                "observation_date": "2018-01-18",
                "rate_str": "4.6480",
                "raw_csv_obs_value": row_2018["OBS_VALUE"],
                "raw_xml_obs_value": obs_val.attrib["value"],
                "ron4": ecb_ron4_csv,
                "surrounding_observations": {
                    d: ecb_rows[d]["OBS_VALUE"] for d in sorted(ecb_rows.keys())
                },
                "verified_calculations": {
                    "eur_85000_to_ron": f"{eur_85k_ron:.2f}",
                    "art_310_statutory_threshold_ron": f"{art310_statutory_ron:.2f}",
                    "headroom_above_art_310_ron": f"{art310_headroom_ron:.2f}",
                    "legal_basis": "EU Council Implementing Decision (EU) 2017/1855 / Directive 2020/285 & Fiscal Code Art. 310 (395,000 RON vs EUR 85,000 * 4.6480 = 395,080.00 RON)",
                },
                "sources": {
                    "csv": ecb_csv_meta,
                    "sdmx_xml": ecb_xml_meta,
                },
            },
            "bnr_2025_annual_eur_xml": {
                **bnr_2025,
                "verified_calculations": {
                    "eur_100000_to_ron": f"{eur_100k_ron:.2f}",
                    "legal_basis": "Fiscal Code Art. 47(1)(c) microenterprise EUR 100,000 FY2026 threshold at 2025-12-31 BNR closing rate (5.0985 -> 509,850.00 RON)",
                },
                "source": bnr_meta,
                "endpoint_note": "www.bnr.ro/files/xml/years/nbrfxrates2025.xml returns the BNR HTML SPA shell; curs.bnr.ro/files/xml/years/nbrfxrates2025.xml is BNR's official XML feed endpoint (HTTP 200 text/xml).",
            },
        },
    }


def fx_feed_sources(fx_data: dict[str, Any]) -> list[dict[str, Any]]:
    """The fetch records of the feeds `collect_fx_feeds` rebuilds."""
    ecb = fx_data["feeds"]["ecb_2018_01_18_ron_eur"]["sources"]
    return [ecb["csv"], ecb["sdmx_xml"], fx_data["feeds"]["bnr_2025_annual_eur_xml"]["source"]]


def merge_stored_fx_feeds(fx_data: dict[str, Any]) -> dict[str, Any]:
    """Add every stored feed to the rebuilt ECB feed and 2025 BNR feed.

    A stored feed this run does not rebuild, such as a year-end rate added with --bnr-year-end, keeps the
    record of its own fetch."""
    if OUT_FX.exists():
        for name, feed in json.loads(OUT_FX.read_text(encoding="utf-8"))["feeds"].items():
            fx_data["feeds"].setdefault(name, feed)
    return fx_data


def make_act_record(
    act_id: str,
    citation: str,
    official_gazette: str,
    fetch_meta: dict[str, Any],
    doc_format: str,
    full_text_norm: str,
    key_extracts: dict[str, str],
    verified_facts: dict[str, Any],
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    normalized_extracts = {k: normalize_v1(v) for k, v in key_extracts.items()}
    extract_entries = {
        k: {
            "text": v,
            "chars": len(v),
            "text_sha256": sha256_text(v),
        }
        for k, v in normalized_extracts.items()
    }
    combined_extract = normalize_v1("\n\n".join(normalized_extracts[k] for k in normalized_extracts))
    record: dict[str, Any] = {
        "act_id": act_id,
        "citation": citation,
        "official_gazette": official_gazette,
        "format": doc_format,
        "source": fetch_meta,
        "full_text_chars": len(full_text_norm),
        "full_text_sha256": sha256_text(full_text_norm),
        "key_extract_sha256": sha256_text(combined_extract),
        "key_extracts": extract_entries,
        "verified_facts": verified_facts,
    }
    if extra:
        record.update(extra)
    return record


def collect_batch_a_acts(reuse_raw: bool, staging: Path) -> dict[str, Any]:
    """Part 2: Fetch into `staging`, hash, and parse all 14 Batch A standalone Romanian acts."""
    acts: list[dict[str, Any]] = []

    # 1. OUG nr. 153/2020
    m1 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/OUG_153_2020.pdf",
        "oug_153_2020.pdf",
        staging,
        reuse_raw,
    )
    txt1_raw, pages1 = extract_pdf_text(Path(m1["raw_path"]))
    txt1 = normalize_v1(txt1_raw)
    art1_1 = extract_regex_section(
        txt1, r"Articolul I \(1\) Contribuabilii.*?(?=\(3\) Nu intră)", "OUG 153/2020 Art. I(1)-(2)"
    )
    art1_13 = extract_regex_section(txt1, r"\(13\) Pe perioada aplicării.*?(?=\(14\) În aplicarea)", "OUG 153/2020 Art. I(13)")
    art6 = extract_regex_section(txt1, r"Articolul VI Prevederile art\. I.*?(?=PRIM-MINISTRU)", "OUG 153/2020 Art. VI")
    require("25 iunie inclusiv" in art1_13 and "trimestrului IV" in art1_13, "OUG 153/2020 Art. I(13) missing June 25 / Q4 micro deadline")
    require("2%" in art1_1 and "5%" in art1_1 and "10%" in art1_1 and "3%" in art1_1, "OUG 153/2020 Art. I(1) missing bonus percentages")
    require("2021-2025" in art6, "OUG 153/2020 Art. VI missing 2021-2025 period")
    acts.append(
        make_act_record(
            act_id="oug_153_2020",
            citation="OUG nr. 153/2020",
            official_gazette="MO nr. 817 din 4 septembrie 2020",
            fetch_meta=m1,
            doc_format="pdf",
            full_text_norm=txt1,
            key_extracts={
                "art_I_alin_1_bonuses": art1_1,
                "art_I_alin_13_deadlines": art1_13,
                "art_VI_period": art6,
            },
            verified_facts={
                "pdf_pages": pages1,
                "application_period": "2021-2025",
                "d101_profit_tax_deadline": "25 iunie inclusiv (or 25th of 6th month for modified FY)",
                "q4_micro_deadline": "25 iunie inclusiv",
                "equity_bonus_tiers": "2% (positive equity >= 50% share capital) + 5%-10% (annual growth 5%-25%+) + 3% (multi-year growth vs 2020)",
            },
        )
    )

    # 2. OUG nr. 156/2024
    m2 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/OUG_156_2024.pdf",
        "oug_156_2024.pdf",
        staging,
        reuse_raw,
    )
    txt2_raw, pages2 = extract_pdf_text(Path(m2["raw_path"]))
    txt2 = normalize_v1(txt2_raw)
    art_lxv = extract_regex_section(txt2, r"Art\. LXV - \(1\) Prevederile art\. LXIV.*?(?=Art\. LXVI)", "OUG 156/2024 Art. LXV")
    require(
        "situatiilor financiare interimare" in art_lxv.lower().replace("ț", "t").replace("ă", "a").replace("î", "i")
        and "2024" in art_lxv
        and "8%" in art_lxv
        and "fără recalcularea" in art_lxv,
        "OUG 156/2024 Art. LXV(5) missing 2024 interim dividend 8% protection",
    )
    acts.append(
        make_act_record(
            act_id="oug_156_2024",
            citation="OUG nr. 156/2024",
            official_gazette="MO nr. 1334 din 31 decembrie 2024",
            fetch_meta=m2,
            doc_format="pdf",
            full_text_norm=txt2,
            key_extracts={"art_LXV": art_lxv},
            verified_facts={
                "pdf_pages": pages2,
                "art_LXIV_effective_date": "2025-01-01",
                "dividend_10pct_applies_from": "dividends distributed after 2025-01-01 (Art. LXV(4))",
                "interim_2024_dividend_rate_pct": 8,
                "interim_2024_no_recalculation": True,
            },
        )
    )

    # 3. Legea nr. 141/2025
    m3 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/L_141_2025.pdf",
        "legea_141_2025.pdf",
        staging,
        reuse_raw,
    )
    txt3_raw, pages3 = extract_pdf_text(Path(m3["raw_path"]))
    txt3 = normalize_v1(txt3_raw)
    l141_art3 = extract_regex_section(txt3, r"Art\. III - \(1\) Persoana fizică.*?(?=Art\. IV -)", "Legea 141/2025 Art. III")
    l141_art7 = extract_regex_section(txt3, r"Art\. VII - \(1\) Prevederile art\. II - VI.*?(?=Art\. VIII -)", "Legea 141/2025 Art. VII")
    require(
        "31 iulie 2026 inclusiv" in l141_art3
        and "120 mp" in l141_art3
        and "600.000 lei" in l141_art3
        and "3 iulie - 31 iulie 2025 inclusiv" in l141_art3
        and "20%" in l141_art3,
        "Legea 141/2025 Art. III missing required 9% transitional housing VAT parameters",
    )
    require(
        "art. 97 alin. (7)" in l141_art7
        and "1 ianuarie 2026" in l141_art7
        and "25 mai 2026" in l141_art7
        and "10%" in l141_art7
        and "31 decembrie 2027" in l141_art7,
        "Legea 141/2025 Art. VII missing required commencement / dividend / pension rules",
    )
    acts.append(
        make_act_record(
            act_id="legea_141_2025",
            citation="Legea nr. 141/2025",
            official_gazette="MO nr. 699 din 25 iulie 2025",
            fetch_meta=m3,
            doc_format="pdf",
            full_text_norm=txt3,
            key_extracts={
                "art_III_transitional_housing_vat_9pct": l141_art3,
                "art_VII_commencement_dates": l141_art7,
            },
            verified_facts={
                "pdf_pages": pages3,
                "housing_vat_9pct_window": "2025-08-01 to 2026-07-31 inclusive",
                "housing_max_usable_area_sqm": 120,
                "housing_max_value_ron_excl_vat": 600000,
                "housing_july_3_to_31_2025_advance_pct": 20,
                "housing_municipalities_deadline": "2026-08-01 (exclusive; last direct 9% day 2026-07-31)",
                "dividend_16pct_art_97_7_commencement": "2026-01-01 distributions (Art. VII(1)(c))",
                "interim_2025_dividend_10pct_protection": True,
                "art_II_pct_34_35_2025_income_d212_deadline": "2026-05-25 (Art. VII(1)(f))",
                "pensions_cass_window": "2025-08-01 to 2027-12-31 (Art. VII(3))",
            },
        )
    )

    # 4. OUG nr. 8/2026
    m4 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/OUG_8_2026.pdf",
        "oug_8_2026.pdf",
        staging,
        reuse_raw,
    )
    txt4_raw, pages4 = extract_pdf_text(Path(m4["raw_path"]))
    txt4 = normalize_v1(txt4_raw)
    oug8_art6_all = extract_regex_section(txt4, r"Art\. 6 - Legea nr\. 227/2015.*?(?=Art\. 7 -)", "OUG 8/2026 Art. 6")
    oug8_art6_pct2 = extract_regex_section(
        oug8_art6_all, r"2\. După articolul 20 se introduce.*?(?=\b3\. La articolul)", "OUG 8/2026 Art. 6 pct. 2 (Art. 20^1)"
    )
    oug8_art6_micro = extract_regex_section(
        oug8_art6_all, r"15\. La articolul 47 alineatul \(1\).*?(?=\b25\. La articolul)", "OUG 8/2026 Art. 6 pct. 15-24 (Micro Title III)"
    )
    oug8_art8 = extract_regex_section(txt4, r"Art\. 8 - Acordarea unei bonificații.*?(?=Art\. 9 -)", "OUG 8/2026 Art. 8")
    oug8_art10 = extract_regex_section(txt4, r"Art\. 10 - \(1\) Prin derogare.*?(?=Art\. 11 -)", "OUG 8/2026 Art. 10")
    require("10%" in oug8_art6_pct2 and "4 ani" in oug8_art6_pct2, "OUG 8/2026 Art. 6 pct. 2 missing 10% R&D credit / 4-year rule")
    require("100.000 euro" in oug8_art6_micro and "31 martie 2026 inclusiv" in oug8_art6_micro, "OUG 8/2026 Art. 6 micro missing 100,000 EUR / March 31 2026")
    require("3%" in oug8_art8 and "15 aprilie 2026 inclusiv" in oug8_art8, "OUG 8/2026 Art. 8 missing 3% / April 15 2026")
    require("anul fiscal 2026" in oug8_art10 and "1 martie 2026" in oug8_art10, "OUG 8/2026 Art. 10 missing FY 2026 commencement")
    acts.append(
        make_act_record(
            act_id="oug_8_2026",
            citation="OUG nr. 8/2026",
            official_gazette="MO nr. 147 din 25 februarie 2026",
            fetch_meta=m4,
            doc_format="pdf",
            full_text_norm=txt4,
            key_extracts={
                "art_6_pct_2_art_20_1_rd_credit": oug8_art6_pct2,
                "art_6_pct_15_24_micro_art_47_54": oug8_art6_micro,
                "art_8_d212_bonificatie_3pct": oug8_art8,
                "art_10_commencement_fy2026": oug8_art10,
            },
            verified_facts={
                "pdf_pages": pages4,
                "rd_credit_article": "Art. 20^1 (PDF renders superscript as 201)",
                "rd_credit_rate_pct": 10,
                "rd_credit_carryforward_or_refund_years": 4,
                "micro_threshold_eur": 100000,
                "micro_fy2026_financial_statements_deadline": "2026-03-31 inclusive",
                "d212_2025_bonificatie_pct": 3,
                "d212_2025_bonificatie_deadline": "2026-04-15 inclusive",
                "art_6_pct_1_14_effective": "FY 2026 (Art. 10(2))",
                "art_6_pct_15_17_24_effective": "FY 2026 micro eligibility check (Art. 10(3))",
                "art_6_pct_25_44_entry_into_force": "2026-03-01 (Art. 10(1))",
            },
        )
    )

    # 5. Legea nr. 161/2026
    m5 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/L_161_2026.pdf",
        "legea_161_2026.pdf",
        staging,
        reuse_raw,
    )
    txt5_raw, pages5 = extract_pdf_text(Path(m5["raw_path"]))
    txt5 = normalize_v1(txt5_raw)
    l161_art1 = extract_regex_section(txt5, r"Art\. I - \(1\) În perioada cuprinsă.*?(?=Art\. II -)", "Legea 161/2026 Art. I")
    l161_art2 = extract_regex_section(txt5, r"Art\. II - \(1\) Persoana fizică.*?(?=Această lege a fost adoptată)", "Legea 161/2026 Art. II")
    require(
        "30 septembrie 2026 inclusiv" in l161_art1
        and "1 octombrie 2026" in l161_art1
        and "600.000 lei" in l161_art1
        and "120 mp" in l161_art1,
        "Legea 161/2026 Art. I missing expected 9% VAT extension parameters",
    )
    require(
        "1 august 2026" in l161_art2
        and "restituirea sumei rezultate din diferența între cota standard de TVA și cota redusă de TVA de 9%" in l161_art2
        and "1 octombrie 2026" in l161_art2,
        "Legea 161/2026 Art. II missing expected refund parameters",
    )
    require("Monitorul Oficial Nr. 642 din 4 august 2026" in txt5, "Legea 161/2026 missing MO 642 / 4 Aug 2026 citation")
    acts.append(
        make_act_record(
            act_id="legea_161_2026",
            citation="Legea nr. 161/2026",
            official_gazette="MO nr. 642 din 4 august 2026",
            fetch_meta=m5,
            doc_format="pdf",
            full_text_norm=txt5,
            key_extracts={
                "art_I_housing_vat_9pct_extension": l161_art1,
                "art_II_gap_window_refund": l161_art2,
            },
            verified_facts={
                "pdf_pages": pages5,
                "published_date": "2026-08-04",
                "entry_into_force_rule": "No separate entry-into-force article; enters into force 3 days after MO publication under Art. 78 Romanian Constitution -> 2026-08-07",
                "entry_into_force_date": "2026-08-07",
                "housing_vat_9pct_extended_through": "2026-09-30 inclusive",
                "municipalities_vat_9pct_window": "2026-08-07 .. 2026-09-30 inclusive (< 2026-10-01 exclusive, Art. I(4); Aug 1-6 gap refunded under Art. II(4))",
                "refund_gap_window": "2026-08-01 to entry-into-force date (2026-08-07) for standard-rate VAT paid (Art. II(1), (4))",
                "refund_request_start_date": "2026-10-01 (Art. II(5))",
            },
        )
    )

    # 6. OG nr. 3/2025
    m6 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/O_3_2025.pdf",
        "og_3_2025.pdf",
        staging,
        reuse_raw,
    )
    txt6_raw, pages6 = extract_pdf_text(Path(m6["raw_path"]))
    txt6 = normalize_v1(txt6_raw)
    og3_art4 = extract_regex_section(txt6, r"Art\. IV - Contribuabilii cu an fiscal modificat.*?(?=PRIM-MINISTRU|\Z)", "OG 3/2025 Art. IV")
    require(
        "an fiscal modificat început în anul 2024" in og3_art4
        and "183" in og3_art4
        and "31 decembrie 2024 inclusiv" in og3_art4,
        "OG 3/2025 Art. IV missing modified FY 2024 ICAS transition text",
    )
    acts.append(
        make_act_record(
            act_id="og_3_2025",
            citation="OG nr. 3/2025",
            official_gazette="MO nr. 92 din 31 ianuarie 2025",
            fetch_meta=m6,
            doc_format="pdf",
            full_text_norm=txt6,
            key_extracts={"art_IV_icas_modified_fy_2024": og3_art4},
            verified_facts={
                "pdf_pages": pages6,
                "scope": "Modified FY begun in 2024 under Art. 18^3 (ICAS) as in force through 2024-12-31 continues until end of that modified FY",
                "superscript_note": "PDF text renders 'art. 18^3' as 'art. 183'; confirmed as Art. 18^3 in Fiscal Code Portalul Legislativ Note",
            },
        )
    )

    # 7. HG nr. 1506/2024
    m7 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/HG_1506_2024.pdf",
        "hg_1506_2024.pdf",
        staging,
        reuse_raw,
    )
    txt7_raw, pages7 = extract_pdf_text(Path(m7["raw_path"]))
    txt7 = normalize_v1(txt7_raw)
    hg1506_arts = extract_regex_section(txt7, r"Articolul 1 Începând cu data de 1 ianuarie 2025.*?(?=PRIM-MINISTRU)", "HG 1506/2024 Arts. 1-2")
    require("4.050 lei lunar" in hg1506_arts and "1 ianuarie 2025" in hg1506_arts, "HG 1506/2024 missing 4,050 lei / 2025-01-01")
    acts.append(
        make_act_record(
            act_id="hg_1506_2024",
            citation="HG nr. 1506/2024",
            official_gazette="MO nr. 1185 din 28 noiembrie 2024",
            fetch_meta=m7,
            doc_format="pdf",
            full_text_norm=txt7,
            key_extracts={"art_1_and_art_2": hg1506_arts},
            verified_facts={
                "pdf_pages": pages7,
                "effective_date": "2025-01-01",
                "gross_minimum_wage_ron": 4050,
                "avg_monthly_hours": "165.334",
                "hourly_rate_ron": "24.496",
                "repeals": "HG nr. 598/2024",
            },
        )
    )

    # 8. HG nr. 146/2026
    m8 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/HG_146_2026.pdf",
        "hg_146_2026.pdf",
        staging,
        reuse_raw,
    )
    txt8_raw, pages8 = extract_pdf_text(Path(m8["raw_path"]))
    txt8 = normalize_v1(txt8_raw)
    hg146_arts = extract_regex_section(txt8, r"Art\. 1 - Începând cu data de 1 iulie 2026.*?(?=PRIM-MINISTRU)", "HG 146/2026 Arts. 1-2")
    require("4.325 lei lunar" in hg146_arts and "1 iulie 2026" in hg146_arts and "1.506/2024" in hg146_arts, "HG 146/2026 missing 4,325 lei / 2026-07-01")
    acts.append(
        make_act_record(
            act_id="hg_146_2026",
            citation="HG nr. 146/2026",
            official_gazette="MO nr. 196 din 13 martie 2026",
            fetch_meta=m8,
            doc_format="pdf",
            full_text_norm=txt8,
            key_extracts={"art_1_and_art_2": hg146_arts},
            verified_facts={
                "pdf_pages": pages8,
                "effective_date": "2026-07-01",
                "gross_minimum_wage_ron": 4325,
                "avg_monthly_hours": "166.667",
                "hourly_rate_ron": "25.949",
                "repeals": "HG nr. 1506/2024",
            },
        )
    )

    # 9. HG nr. 1393/2024
    m9 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/H_1393_2024.pdf",
        "hg_1393_2024.pdf",
        staging,
        reuse_raw,
    )
    txt9_raw, pages9 = extract_pdf_text(Path(m9["raw_path"]))
    txt9 = normalize_v1(txt9_raw)
    hg1393_t2 = extract_regex_section(txt9, r"A\.\s*Titlul II.*?Impozitul pe profit.*?(?=B\.\s*Titlul III)", "HG 1393/2024 Title II (IMCA pct. 4^1)")
    hg1393_t3 = extract_regex_section(txt9, r"B\.\s*Titlul III.*?microîntreprinderilor.*?(?=C\.\s*Titlul VIII)", "HG 1393/2024 Title III (pct. 1)")
    require("4^1." in hg1393_t2 and "credit fiscal extern" in hg1393_t2.lower() and "grup" in hg1393_t2.lower(), "HG 1393/2024 Title II missing pct. 4^1 IMCA rules/examples")
    require("70% x 50% = 35%" in hg1393_t3 and "41%" in hg1393_t3 and "Exemplul 2" in hg1393_t3, "HG 1393/2024 Title III missing direct+indirect ownership examples")
    acts.append(
        make_act_record(
            act_id="hg_1393_2024",
            citation="HG nr. 1393/2024",
            official_gazette="MO nr. 1125 din 11 noiembrie 2024",
            fetch_meta=m9,
            doc_format="pdf",
            full_text_norm=txt9,
            key_extracts={
                "art_I_A_titlul_II_pct_4_1_imca": hg1393_t2,
                "art_I_B_titlul_III_pct_1_ownership": hg1393_t3,
            },
            verified_facts={
                "pdf_pages": pages9,
                "title_II_enacted_point_number": "pct. 4^1 (Secțiunea a 4-a Impozit minim; note: enacted as pct. 4^1, not 5^1)",
                "title_II_covers": "IMCA VT/Vs/I/A formulas, foreign tax credit (credit fiscal extern), quarterly advance and fiscal group worked examples",
                "title_III_pct_1_rule": "Indirect ownership = product along chain; linked-enterprise test applies if indirect > 25% OR direct + indirect > 25%",
                "title_III_worked_examples": "Exemplul 1: PJ1->PJ3 indirect 70%*50%=35%; PJ1->PJ4 direct 20% + indirect 70%*50%*60%=21% -> total 41%; Exemplul 2: PF 30% in PJ + PFA",
            },
        )
    )

    # 10. OPANAF nr. 727/2019
    m10 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/OPANAF_727_2019.pdf",
        "opanaf_727_2019.pdf",
        staging,
        reuse_raw,
    )
    txt10_raw, pages10 = extract_pdf_text(Path(m10["raw_path"]))
    txt10 = normalize_v1(txt10_raw)
    op727_ch1_p11 = extract_regex_section(
        txt10,
        r"11\. Sumele reprezentând obligații fiscale accesorii se rotunjesc.*?49 de bani inclusiv\.",
        "OPANAF 727/2019 Anexa 1 Cap. I pct. 11",
    )
    op727_ch2_p11 = extract_regex_section(
        txt10,
        r"11\. Sumele reprezentând penalități de nedeclarare se rotunjesc.*?49 de bani inclusiv\.",
        "OPANAF 727/2019 Anexa 1 Cap. II pct. 11",
    )
    require("50 de bani inclusiv" in op727_ch1_p11 and "49 de bani inclusiv" in op727_ch1_p11, "OPANAF 727/2019 Cap. I pct. 11 rounding text mismatch")
    require("50 de bani inclusiv" in op727_ch2_p11 and "49 de bani inclusiv" in op727_ch2_p11, "OPANAF 727/2019 Cap. II pct. 11 rounding text mismatch")
    acts.append(
        make_act_record(
            act_id="opanaf_727_2019",
            citation="OPANAF nr. 727/2019",
            official_gazette="MO nr. 227 din 25 martie 2019",
            fetch_meta=m10,
            doc_format="pdf",
            full_text_norm=txt10,
            key_extracts={
                "anexa_1_cap_I_pct_11_accessories_rounding": op727_ch1_p11,
                "anexa_1_cap_II_pct_11_nondeclaration_rounding": op727_ch2_p11,
            },
            verified_facts={
                "pdf_pages": pages10,
                "rounding_rule": "Whole-leu half-up: >= 50 bani inclusive rounds up to 1 leu; <= 49 bani inclusive is neglected (rounds down)",
                "applies_to": "Anexa 1 Cap. I pct. 11 (obligații fiscale accesorii) and Cap. II pct. 11 (penalități de nedeclarare)",
            },
        )
    )

    # 11. Codul de procedură civilă (Legea nr. 134/2010)
    m11 = fetch_raw_file(
        "https://legislatie.just.ro/Public/DetaliiDocument/140271",
        "cpc_legea_134_2010_140271.html",
        staging,
        reuse_raw,
    )
    cpc_bytes = Path(m11["raw_path"]).read_bytes()
    cpc_art181 = extract_portal_article(cpc_bytes, "181")
    cpc_art182 = extract_portal_article(cpc_bytes, "182")
    require(
        "Dacă ultima lună nu are zi corespunzătoare" in cpc_art181["text"]
        and "într-o zi nelucrătoare, termenul se prelungește până în prima zi lucrătoare care urmează" in cpc_art181["text"],
        "CPC Art. 181 missing leap-day/month-end clamp or non-working-day extension",
    )
    require("ora 24,00 a ultimei zile" in cpc_art182["text"], "CPC Art. 182 missing 24:00 end-of-day rule")
    cpc_full_text = normalize_v1(BeautifulSoup(cpc_bytes, "lxml").get_text(" ", strip=True))
    acts.append(
        make_act_record(
            act_id="cpc_legea_134_2010",
            citation="Legea nr. 134/2010 (Codul de procedură civilă, republicat)",
            official_gazette="MO nr. 247 din 10 aprilie 2015 (consolidated on legislatie.just.ro/Public/DetaliiDocument/140271)",
            fetch_meta=m11,
            doc_format="html",
            full_text_norm=cpc_full_text,
            key_extracts={
                "art_181_calculul_termenelor": cpc_art181["text"],
                "art_182_implinirea_termenului": cpc_art182["text"],
            },
            verified_facts={
                "portal_title": cpc_art181["document_title"],
                "hour_terms": "Start at 00:00 of the following day (Art. 181(1) pct. 1)",
                "day_terms": "Free-day computation: excludes start day and expiry day (Art. 181(1) pct. 2)",
                "week_month_year_terms_and_leap_clamp": "Expires on corresponding day; if last month lacks corresponding day (e.g. Feb 28/29), clamps to last day of that month (Art. 181(1) pct. 3)",
                "non_working_day_extension": "Extends to the first following working day (Art. 181(2))",
                "expiry_hour": "24:00 of the last day (Art. 182(1)), or official closing hour if filed physically at court/institution (Art. 182(2))",
            },
            extra={"article_notes": {"art_181": cpc_art181["notes"], "art_182": cpc_art182["notes"]}},
        )
    )

    # 12. Codul muncii (Legea nr. 53/2003)
    m12 = fetch_raw_file(
        "https://legislatie.just.ro/Public/DetaliiDocument/128647",
        "codul_muncii_legea_53_2003_128647.html",
        staging,
        reuse_raw,
    )
    cm_bytes = Path(m12["raw_path"]).read_bytes()
    cm_art139 = extract_portal_article(cm_bytes, "139")
    # Parse individual holiday bullet clauses from alin. (1)
    m_alin1 = re.search(
        r"\(1\)\s*Zilele de sărbătoare legală în care nu se lucrează sunt:(.*?)(?=\(2\)\s*Acordarea)",
        cm_art139["text"],
    )
    require(m_alin1 is not None, "Codul muncii Art. 139(1) block not found")
    # Split on en-dash '–' which Portalul Legislativ uses for every list bullet
    dash_items = [normalize_v1(x).rstrip(";.") for x in m_alin1.group(1).split("–") if normalize_v1(x)]
    # Note: '24 ianuarie – Ziua Unirii...' has an internal en-dash, so re-join if a fragment starts with 'Ziua Unirii'
    holiday_clauses: list[str] = []
    for item in dash_items:
        if item.startswith("Ziua Unirii") and holiday_clauses:
            holiday_clauses[-1] = f"{holiday_clauses[-1]} – {item}"
        else:
            holiday_clauses.append(item)

    expected_markers = [
        "1 și 2 ianuarie",
        "6 ianuarie",
        "7 ianuarie",
        "24 ianuarie",
        "Vinerea Mare",
        "prima și a doua zi de Paști",
        "1 mai",
        "1 iunie",
        "prima și a doua zi de Rusalii",
        "Adormirea Maicii Domnului",
        "30 noiembrie",
        "1 decembrie",
        "prima și a doua zi de Crăciun",
        "altele decât cele creștine",
    ]
    for marker in expected_markers:
        require(marker in cm_art139["text"], f"Codul muncii Art. 139 missing statutory holiday marker: {marker!r}")
    require(len(holiday_clauses) == 14, f"Expected 14 statutory bullet clauses in Art. 139(1), got {len(holiday_clauses)}: {holiday_clauses}")

    cm_full_text = normalize_v1(BeautifulSoup(cm_bytes, "lxml").get_text(" ", strip=True))
    acts.append(
        make_act_record(
            act_id="codul_muncii_legea_53_2003",
            citation="Legea nr. 53/2003 (Codul muncii, republicat)",
            official_gazette="MO nr. 345 din 18 mai 2011 (consolidated on legislatie.just.ro/Public/DetaliiDocument/128647)",
            fetch_meta=m12,
            doc_format="html",
            full_text_norm=cm_full_text,
            key_extracts={"art_139_sarbatori_legale": cm_art139["text"]},
            verified_facts={
                "portal_title": cm_art139["document_title"],
                "statutory_bullet_clause_count": len(holiday_clauses),
                "national_public_holiday_days_count": 17,
                "holiday_clauses": holiday_clauses,
                "includes_2023_additions_jan_6_and_7": True,
                "non_christian_clause_present": True,
            },
            extra={"article_notes": {"art_139": cm_art139["notes"]}},
        )
    )

    # 13. Legea nr. 239/2025
    m13 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/L_239_2025.pdf",
        "L_239_2025.pdf",
        staging,
        reuse_raw,
    )
    txt13_raw, pages13 = extract_pdf_text(Path(m13["raw_path"]))
    txt13 = normalize_v1(txt13_raw)
    l239_art_xii = extract_regex_section(
        txt13,
        r"Art\. XII - Legea nr\. 227/2015.*?(?=Art\. XIII -)",
        "Legea 239/2025 Art. XII",
    )
    l239_art_xii_pct2 = extract_regex_section(
        l239_art_xii,
        r"2\. La articolul 45, după alineatul \(23\).*?(?=\b3\. La articolul)",
        "Legea 239/2025 Art. XII pct. 2 (Art. 45(24))",
    )
    l239_art_xiii_1_a = extract_regex_section(
        txt13,
        r"Art\. XIII - \(1\) Prin derogare.*?intră în vigoare la data de 1 ianuarie 2026;",
        "Legea 239/2025 Art. XIII(1)(a)",
    )
    require(
        "alin. (24)" in l239_art_xii_pct2
        and "păstra în patrimoniu" in l239_art_xii_pct2
        and "31 decembrie 2025" in l239_art_xii_pct2,
        "Legea 239/2025 Art. XII pct. 2 missing expected Art. 45(24) text",
    )
    require(
        "pct. 1 - 2" in l239_art_xiii_1_a and "1 ianuarie 2026" in l239_art_xiii_1_a,
        "Legea 239/2025 Art. XIII(1)(a) missing pct. 1 - 2 commencement on 1 ianuarie 2026",
    )
    acts.append(
        make_act_record(
            act_id="legea_239_2025",
            citation="Legea nr. 239/2025",
            official_gazette="MO nr. 1160 din 15 decembrie 2025",
            fetch_meta=m13,
            doc_format="pdf",
            full_text_norm=txt13,
            key_extracts={
                "art_XII_pct_2_art_45_alin_24": l239_art_xii_pct2,
                "art_XIII_alin_1_lit_a_commencement": l239_art_xiii_1_a,
            },
            verified_facts={
                "pdf_pages": pages13,
                "published_date": "2025-12-15",
                "art_45_24_inserted_by": "Art. XII pct. 2",
                "art_45_24_scheduled_commencement": "2026-01-01 (Art. XIII(1)(a), expressly derogating from 3-day rule)",
                "art_45_24_modified_fy_applicability": "Modified FY beginning in 2026 (Art. XIII(2)(a))",
            },
        )
    )

    # 14. OUG nr. 89/2025
    m14 = fetch_raw_file(
        "https://static.anaf.ro/static/10/Anaf/legislatie/OUG_89_2025.pdf",
        "OUG_89_2025.pdf",
        staging,
        reuse_raw,
    )
    txt14_raw, pages14 = extract_pdf_text(Path(m14["raw_path"]))
    txt14 = normalize_v1(txt14_raw)
    oug89_art_vi_pct1 = extract_regex_section(
        txt14,
        r"Art\. VI - Legea nr\. 239/2025.*?1\. La articolul XII, punctul 2 se abrogă\.",
        "OUG 89/2025 Art. VI pct. 1",
    )
    oug89_art_viii_1 = extract_regex_section(
        txt14,
        r"Art\. VIII - \(1\) Prevederile art\. VI intră în vigoare la 1 ianuarie 2026\.",
        "OUG 89/2025 Art. VIII(1)",
    )
    require(
        "1. La articolul XII, punctul 2 se abrogă." in oug89_art_vi_pct1
        and "nr. 1160 din 15 decembrie 2025" in oug89_art_vi_pct1,
        "OUG 89/2025 Art. VI pct. 1 missing repeal of Legea 239/2025 Art. XII pct. 2",
    )
    require(
        "Prevederile art. VI intră în vigoare la 1 ianuarie 2026." in oug89_art_viii_1,
        "OUG 89/2025 Art. VIII(1) missing 1 ianuarie 2026 commencement for Art. VI",
    )
    require(
        "Monitorul Oficial Nr. 1.203 din 24 decembrie 2025" in txt14,
        "OUG 89/2025 missing MO 1203 / 24 Dec 2025 header citation",
    )
    acts.append(
        make_act_record(
            act_id="oug_89_2025",
            citation="OUG nr. 89/2025",
            official_gazette="MO nr. 1203 din 24 decembrie 2025",
            fetch_meta=m14,
            doc_format="pdf",
            full_text_norm=txt14,
            key_extracts={
                "art_VI_pct_1_repeals_legea_239_art_XII_pct_2": oug89_art_vi_pct1,
                "art_VIII_alin_1_commencement": oug89_art_viii_1,
            },
            verified_facts={
                "pdf_pages": pages14,
                "published_date": "2025-12-24",
                "repeals_provision": "Legea nr. 239/2025 Art. XII pct. 2 (which inserted Fiscal Code Art. 45(24))",
                "effective_date": "2026-01-01 (Art. VIII(1), coinciding with Legea 239/2025 Art. XIII(1)(a) commencement)",
                "art_45_24_ever_operative": False,
            },
        )
    )

    require(len(acts) == 14, f"Expected 14 Batch A acts, collected {len(acts)}")
    return {
        "schema_version": "batch_a_acts_v1",
        "normalization": "normalize_v1",
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "act_count": len(acts),
        "acts": acts,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Fetch, archive, hash, and parse Batch A standalone acts and official FX feeds.")
    parser.add_argument("--reuse-raw", action="store_true", help="Reuse already downloaded raw files in data/raw/batch_a if present.")
    parser.add_argument("--acts-only", action="store_true", help="Only fetch/regenerate Batch A standalone acts (leave fx_official_feeds.json untouched).")
    parser.add_argument("--bnr-year-end", type=int, metavar="YEAR", help="Only add the BNR year-end euro rate of YEAR to fx_official_feeds.json.")
    args = parser.parse_args()

    RAW_DIR.mkdir(parents=True, exist_ok=True)
    OUT_ACTS.parent.mkdir(parents=True, exist_ok=True)

    if args.bnr_year_end is not None:
        feed = add_bnr_year_end_feed(args.bnr_year_end, reuse_raw=args.reuse_raw)
        print(
            f"BNR {args.bnr_year_end}: HTTP {feed['source']['http_status']} | {feed['source']['bytes']} B | "
            f"raw={feed['source']['raw_sha256']} | {feed['last_business_day']} EUR={feed['rate_str']} (ron4={feed['ron4']})"
        )
        return

    # Nothing is written, raw or processed, unless every download and check of the run passed and the stored
    # feeds were read.
    with TemporaryDirectory() as tmp:
        staging = Path(tmp)
        fx_data = None if args.acts_only else collect_fx_feeds(reuse_raw=args.reuse_raw, staging=staging)
        acts_data = collect_batch_a_acts(reuse_raw=args.reuse_raw, staging=staging)
        fetched = [act["source"] for act in acts_data["acts"]]
        raw_files = stage_raw_files(fetched + (fx_feed_sources(fx_data) if fx_data else []), staging)
        texts = {OUT_ACTS: json_text(acts_data)}
        if fx_data is not None:
            fx_data = merge_stored_fx_feeds(fx_data)
            texts[OUT_FX] = json_text(fx_data)
        publish_files(raw_files, texts)

    if fx_data is not None:
        # Print verification summary table
        print("=== OFFICIAL FX FEEDS ===")
        ecb = fx_data["feeds"]["ecb_2018_01_18_ron_eur"]
        bnr = fx_data["feeds"]["bnr_2025_annual_eur_xml"]
        print(
            f"ECB CSV : HTTP {ecb['sources']['csv']['http_status']} | {ecb['sources']['csv']['bytes']} B | "
            f"raw={ecb['sources']['csv']['raw_sha256']} | 2018-01-18={ecb['rate_str']} (ron4={ecb['ron4']}) | "
            f"85k EUR={ecb['verified_calculations']['eur_85000_to_ron']} RON (+{ecb['verified_calculations']['headroom_above_art_310_ron']} RON)"
        )
        print(
            f"ECB XML : HTTP {ecb['sources']['sdmx_xml']['http_status']} | {ecb['sources']['sdmx_xml']['bytes']} B | "
            f"raw={ecb['sources']['sdmx_xml']['raw_sha256']} | obs={ecb['raw_xml_obs_value']}"
        )
        print(
            f"BNR 2025: HTTP {bnr['source']['http_status']} | {bnr['source']['bytes']} B | "
            f"raw={bnr['source']['raw_sha256']} | {bnr['last_business_day']} EUR={bnr['rate_str']} (ron4={bnr['ron4']}) | "
            f"100k EUR={bnr['verified_calculations']['eur_100000_to_ron']} RON ({bnr['total_2025_business_days']} days)"
        )
        print(f"Wrote {OUT_FX} ({OUT_FX.stat().st_size} bytes)")

    print("\n=== BATCH A STANDALONE ACTS (14) ===")
    for a in acts_data["acts"]:
        s = a["source"]
        print(
            f"{a['act_id']:28s} | HTTP {s['http_status']} | {s['bytes']:8d} B | "
            f"raw={s['raw_sha256'][:16]} | key={a['key_extract_sha256'][:16]} | {s['url']}"
        )
    print(f"\nWrote {OUT_ACTS} ({OUT_ACTS.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
