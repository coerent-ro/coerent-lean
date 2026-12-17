# ABOUTME: Builds Phase 1 byte-span provenance manifest, parsed amendment history, portal defects, and 2025 regime snapshots.
# ABOUTME: Reads raw legislatie.just.ro HTML bytes and lexifina/romania-law 2025 commits with full round-trip assertions.

from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import subprocess
import tempfile
import unicodedata
from collections import Counter
from datetime import date
from pathlib import Path
from typing import Any

from bs4 import BeautifulSoup, Tag


ROOT = Path(__file__).resolve().parent.parent
RAW_HTML = ROOT / "data/raw/legislatie_just_ro_171282.html"
OFFICIAL_JSON = ROOT / "data/processed/fiscal_code_official.json"
LEXIFINA_DIR = ROOT / "data/raw/romania-law-sparse/lege/2015/227"

OUT_MANIFEST = ROOT / "provenance/manifest.jsonl"
OUT_EVENTS = ROOT / "data/processed/amendment_events.jsonl"
OUT_HISTORY_SUMMARY = ROOT / "data/processed/history_summary.json"
OUT_PORTAL_DEFECTS = ROOT / "data/processed/portal_defects.json"
OUT_HISTORICAL_2025 = ROOT / "data/processed/historical_2025_regimes.json"

ACT_ID = "lege/2015/227"
SNAPSHOT_DATE = "2026-12-10"
NORM_VERSION = "normalize_v1"

# Pre-rename parent commit in lexifina/romania-law (before 56122abd49 moved codul-fiscal/ -> lege/2015/227/)
LEXIFINA_PRERENAME_SHA = "e010c422ad094950e369c46830a7a4906a628f95"

MONTHS_RO = {
    "ianuarie": 1,
    "februarie": 2,
    "martie": 3,
    "aprilie": 4,
    "mai": 5,
    "iunie": 6,
    "iulie": 7,
    "august": 8,
    "septembrie": 9,
    "octombrie": 10,
    "noiembrie": 11,
    "decembrie": 12,
}

ART_NUM_RE = re.compile(r"Articolul\s+(\d+)(?:\^(\d+))?", re.IGNORECASE)
ALN_NUM_RE = re.compile(r"^\((\d+)(?:\^(\d+))?\)$")
REPEALED_RE = re.compile(
    r"^\s*(?:Abrogat[ăa]?\.?|Abrogat[ăa]?\s*\(|A\s+fost\s+abrogat)",
    re.IGNORECASE,
)
ELIMINATED_RE = re.compile(r"^\s*Eliminat[ăa]?\s+prin\s+abrogarea\b", re.IGNORECASE)
NOTE_DATE_RE = re.compile(r"\(la\s+(\d{2})-(\d{2})-(\d{4}),")

# Strict grammar for Portalul Legislativ inline amendment notes:
# (la DD-MM-YYYY, <target> a/au fost <op> de [către] <amending_act>, publicat[ă] în MONITORUL OFICIAL nr. <num> din <D> <month> <YYYY>)
# Plus the chained elimination form:
# (la DD-MM-YYYY, <target> a fost eliminată ca urmare a abrogării ... de către <amending_act>, publicat[ă] în MONITORUL OFICIAL nr. <num> din <D> <month> <YYYY>)
GRAMMAR_LA_RE = re.compile(
    r"^\(la\s+(\d{2})-(\d{2})-(\d{4}),\s+"
    r"(?P<target>.+?)\s+"
    r"(?P<op_raw>(?:a|au)\s+fost\s+(?P<op_stem>modificat[ăe]?|completat[ăe]?|abrogat[ăe]?|introdus[ăe]?|rectificat[ăe]?|eliminat[ăe]?|suspendat[ăe]?|prorogat[ăe]?|înlocuit[ăe]?|renumerotat[ăe]?|republicat[ăe]?))"
    r"\s+(?:de\s+(?:către\s+)?|ca\s+urmare\s+a\s+abrogării\s+.+?\s+de\s+către\s+)"
    r"(?P<act_clause>.+?),\s*publicat[ăae]?\s+în\s+MONITORUL\s+OFICIAL\s+nr\.?\s*(?P<mo_num>[^\s,\)]+)\s+din\s+(?P<pub_d>\d{1,2})\s+(?P<pub_m>[a-zăâîșț]+)\s+(?P<pub_y>\d{4})"
    r"(?:\s*\)\.?|\s*.*)$",
    re.IGNORECASE,
)

# Strict grammar for "Eliminat prin abrogarea <X>, publicat[ă] în MONITORUL OFICIAL ... de către <Y>, publicat[ă] în MONITORUL OFICIAL nr. <num> din <date>."
GRAMMAR_ELIMINAT_RE = re.compile(
    r"^Eliminat[ăa]?\s+prin\s+abrogarea\s+(?P<repealed_clause>.+?)\s+de\s+către\s+"
    r"(?P<act_clause>.+?),\s*publicat[ăae]?\s+în\s+MONITORUL\s+OFICIAL\s+nr\.?\s*(?P<mo_num>[^\s,\.;\)]+)\s+din\s+(?P<pub_d>\d{1,2})\s+(?P<pub_m>[a-zăâîșț]+)\s+(?P<pub_y>\d{4})\.?$",
    re.IGNORECASE,
)

# Structured MO citation inside S_NTA editorial notes
MO_CITE_RE = re.compile(
    r"publicat[ăae]?\s+în\s+Monitorul\s+Oficial\s+nr\.?\s*(?P<mo_num>[^\s,\.;\)]+)\s+din\s+(?P<pub_d>\d{1,2})\s+(?P<pub_m>[a-zăâîșț]+)\s+(?P<pub_y>\d{4})",
    re.IGNORECASE,
)
NTA_START_DATE_RE = re.compile(r"Începând\s+cu\s+data\s+de\s+(\d{2})-(\d{2})-(\d{4})", re.IGNORECASE)
NTA_SEE_NOTE_RE = re.compile(r"A\s+se\s+vedea\s+Nota\s+de\s+la\s+art\.\s*(\d+(?:\^\d+)?)", re.IGNORECASE)

ACT_NORM_RE = re.compile(
    r"(ORDONANȚA\s+DE\s+URGENȚĂ(?:\s+A\s+GUVERNULUI)?|ORDONANȚĂ\s+DE\s+URGENȚĂ|"
    r"ORDONANȚA(?:\s+GUVERNULUI)?|ORDONANȚĂ|ORDONANȚEI(?:\s+DE\s+URGENȚĂ)?(?:\s+A\s+GUVERNULUI)?|"
    r"LEGEA|LEGE|LEGII|HOTĂRÂREA(?:\s+GUVERNULUI)?|HOTĂRÂRII|DECIZIA|DECIZIEI|"
    r"RECTIFICARE[AI]?|RECTIFICĂRII)\s+nr\.?\s*([0-9A-Za-z\-]+)(?:\s+din\s+\d{1,2}\s+[a-zăâîșț]+\s+(\d{4})|/(\d{4}))",
    re.IGNORECASE,
)

TARGET_PARA_RE = re.compile(r"(?:Alineatul|Alin\.?)\s*\((\d+(?:\^\d+)?)\)", re.IGNORECASE)
TARGET_ART_RE = re.compile(r"(?:Articolul|Art\.?)\s+(\d+(?:\^\d+)?)", re.IGNORECASE)

SPAN_TAG_RE = re.compile(rb"<(/?)span\b([^>]*)>", re.IGNORECASE)
DIV_TAG_RE = re.compile(rb"<(/?)div\b[^>]*>", re.IGNORECASE)
ATTR_ID_RE = re.compile(rb'\bid="([^"]+)"')
ATTR_CLS_RE = re.compile(rb'\bclass="([^"]+)"')


def encode_desig(base: int, sup: int = 0) -> int:
    return base * 100 + sup


def format_desig(base: int, sup: int = 0) -> str:
    return f"{base}^{sup}" if sup else str(base)


def normalize_v1(text: str) -> str:
    """Versioned canonical normalization for Romanian statutory hashing (normalize_v1)."""
    s = unicodedata.normalize("NFC", text)
    s = s.replace("\u015f", "\u0219").replace("\u015e", "\u0218")
    s = s.replace("\u0163", "\u021b").replace("\u0162", "\u021a")
    s = s.replace("\xa0", " ")
    return re.sub(r"\s+", " ", s).strip()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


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


def extract_clean_text(node: Tag) -> str:
    """Extract clean legislative text from a DOM subtree, omitting hidden _SHORT spans and amendment notes."""
    parts: list[str] = []

    def walk(el: Any) -> None:
        if isinstance(el, str):
            parts.append(el)
            return
        if not isinstance(el, Tag):
            return
        if is_hidden_short(el) or is_note_span(el):
            return
        for child in el.children:
            walk(child)

    walk(node)
    return normalize_v1(" ".join(parts))


def extract_note_dates_from_node(node: Tag) -> list[str]:
    dates: set[str] = set()
    for sp in node.find_all("span"):
        if is_note_span(sp):
            txt = normalize_v1(sp.get_text(" ", strip=True))
            m = NOTE_DATE_RE.search(txt)
            if m:
                dates.add(f"{m.group(3)}-{m.group(2)}-{m.group(1)}")
    return sorted(dates)


def canonicalize_op(op_stem: str) -> str:
    s = op_stem.lower()
    if s.startswith("modificat"):
        return "modificat"
    if s.startswith("completat"):
        return "completat"
    if s.startswith("abrogat"):
        return "abrogat"
    if s.startswith("introdus"):
        return "introdus"
    if s.startswith("înlocuit"):
        return "inlocuit"
    if s.startswith("eliminat"):
        return "eliminat"
    if s.startswith("rectificat"):
        return "rectificat"
    if s.startswith("suspendat"):
        return "suspendat"
    if s.startswith("prorogat"):
        return "prorogat"
    if s.startswith("renumerotat"):
        return "renumerotat"
    if s.startswith("republicat"):
        return "republicat"
    return s


def normalize_amending_act(clause: str) -> str:
    matches = list(ACT_NORM_RE.finditer(clause))
    if not matches:
        return normalize_v1(clause)[:100]
    m = matches[-1]
    kind = m.group(1).upper()
    num = m.group(2)
    yr = m.group(3) or m.group(4) or ""
    if "URGENȚĂ" in kind:
        k = "OUG"
    elif "ORDONANȚ" in kind:
        k = "OG"
    elif "LEG" in kind:
        k = "Legea"
    elif "HOTĂRÂR" in kind:
        k = "HG"
    elif "DECIZI" in kind:
        k = "Decizia"
    elif "RECTIFIC" in kind:
        k = "Rectificarea"
    else:
        k = kind.title()
    return f"{k} nr. {num}/{yr}" if yr else f"{k} nr. {num}"


def parse_eliminated_note(text: str, dom_id: str) -> tuple[date, date, str, str, str]:
    """Parse an 'Eliminat prin abrogarea ...' notice and verify its effective-date rule explicitly."""
    em = GRAMMAR_ELIMINAT_RE.match(text)
    if em is None:
        raise RuntimeError(f"Failed to parse Eliminat note on {dom_id}: {text}")
    pub_d = date(int(em.group("pub_y")), MONTHS_RO[em.group("pub_m").lower()], int(em.group("pub_d")))
    act_clause = normalize_v1(em.group("act_clause"))
    act_norm = normalize_amending_act(act_clause)
    mo_num = em.group("mo_num").rstrip(".,;")
    # OUG nr. 89/2025 Art. VI pct. 1 (repealing Art. XII pct. 2 of Legea nr. 239/2025) was published in MO nr. 1203
    # on 2025-12-24, and its Art. VIII alin. (1) expressly sets effective date = 2026-01-01 (vacatio_days = 8,
    # same_day = False), coinciding with Legea nr. 239/2025 Art. XIII alin. (1) lit. a) (2026-01-01).
    # Fail fast for any other eliminating act instead of guessing its effective-date rule.
    if act_norm != "OUG nr. 89/2025":
        raise RuntimeError(
            f"Unverified elimination effective-date rule for {dom_id}: {act_norm} (published {pub_d.isoformat()})"
        )
    eff_d = date(2026, 1, 1)
    return eff_d, pub_d, act_clause, act_norm, mo_num


def index_dom_byte_spans(raw_bytes: bytes) -> tuple[int, int, dict[str, tuple[int, int, str]]]:
    """Scan div_Formaconsolidata in raw HTML bytes and return exact (byte_start, byte_end, class) per DOM id."""
    m_start = re.search(rb'<div\b[^>]*\bid="div_Formaconsolidata"[^>]*>', raw_bytes)
    if m_start is None:
        raise RuntimeError("div_Formaconsolidata not found in raw HTML")
    div_start = m_start.start()

    depth = 0
    div_end = -1
    for dm in DIV_TAG_RE.finditer(raw_bytes, div_start):
        if dm.group(1) == b"":
            depth += 1
        else:
            depth -= 1
            if depth == 0:
                div_end = dm.end()
                break
    if not (div_end > div_start):
        raise RuntimeError("Failed to match closing </div> for div_Formaconsolidata")

    stack: list[tuple[int, str, str]] = []
    spans_by_id: dict[str, tuple[int, int, str]] = {}
    for sm in SPAN_TAG_RE.finditer(raw_bytes, div_start, div_end):
        is_close = sm.group(1) == b"/"
        attrs = sm.group(2)
        if not is_close:
            if attrs.rstrip().endswith(b"/"):
                continue
            id_m = ATTR_ID_RE.search(attrs)
            cls_m = ATTR_CLS_RE.search(attrs)
            dom_id = id_m.group(1).decode("utf-8") if id_m else ""
            cls = cls_m.group(1).decode("utf-8") if cls_m else ""
            stack.append((sm.start(), dom_id, cls))
        else:
            if not stack:
                raise RuntimeError(f"Unmatched </span> at byte {sm.start()}")
            start_b, dom_id, cls = stack.pop()
            if dom_id:
                if dom_id in spans_by_id:
                    raise RuntimeError(f"Duplicate DOM id in div_Formaconsolidata: {dom_id}")
                spans_by_id[dom_id] = (start_b, sm.end(), cls)

    if stack:
        raise RuntimeError(f"Unclosed <span> tags remaining: {len(stack)}")
    return div_start, div_end, spans_by_id


def verify_byte_span_slice(
    raw_bytes: bytes,
    dom_id: str,
    byte_start: int,
    byte_end: int,
    expected_span_sha: str,
    expected_text_sha: str,
    kind: str,
) -> None:
    """Validate exact byte-span boundaries, balanced span closure, DOM id identity, and text_sha256 round-trip."""
    if not (0 <= byte_start < byte_end <= len(raw_bytes)):
        raise RuntimeError(f"Out-of-bounds span for {dom_id}")
    sliced = raw_bytes[byte_start:byte_end]
    if sha256_bytes(sliced) != expected_span_sha:
        raise RuntimeError(f"span_sha256 mismatch for {dom_id}")
    if not sliced.startswith(b"<span"):
        raise RuntimeError(f"Span for {dom_id} does not start with <span")
    if not sliced.endswith(b"</span>"):
        raise RuntimeError(f"Span for {dom_id} does not end with </span>")

    # Check opening tag carries exact dom_id and depth reaches 0 only at byte_end
    first_gt = sliced.find(b">")
    if first_gt == -1:
        raise RuntimeError(f"Malformed opening tag in slice for {dom_id}")
    open_tag = sliced[: first_gt + 1]
    id_m = ATTR_ID_RE.search(open_tag)
    if id_m is None or id_m.group(1).decode("utf-8") != dom_id:
        raise RuntimeError(f"Opening tag id mismatch for {dom_id}")

    depth = 0
    for sm in SPAN_TAG_RE.finditer(sliced):
        if sm.group(1) == b"":
            if sm.group(2).rstrip().endswith(b"/"):
                continue
            depth += 1
        else:
            depth -= 1
            if depth == 0 and sm.end() != len(sliced):
                raise RuntimeError(f"Span for {dom_id} closed early at {sm.end()} < {len(sliced)}")
    if depth != 0:
        raise RuntimeError(f"Unbalanced span in slice for {dom_id}: depth={depth}")

    # Independent BeautifulSoup round-trip on just the sliced bytes
    frag = BeautifulSoup(sliced.decode("utf-8"), "lxml")
    top_span = frag.find("span", id=dom_id)
    if top_span is None or top_span.get("id") != dom_id:
        raise RuntimeError(f"BS4 slice lookup failed for {dom_id}")
    body_cls = "S_ART_BDY" if kind == "article" else "S_ALN_BDY"
    bdy = top_span.find("span", class_=body_cls, recursive=False)
    if bdy is None:
        raise RuntimeError(f"Missing {body_cls} inside sliced {dom_id}")
    re_text = extract_clean_text(bdy)
    if sha256_text(re_text) != expected_text_sha:
        raise RuntimeError(f"text_sha256 round-trip mismatch for {dom_id}")


def build_manifest(
    raw_bytes: bytes,
    raw_sha256: str,
    body_root: Tag,
    spans_by_id: dict[str, tuple[int, int, str]],
) -> tuple[list[dict[str, Any]], dict[str, dict[str, Any]]]:
    """Emit manifest entries for all 645 articles and all operative paragraphs with verified byte spans."""
    manifest_rows: list[dict[str, Any]] = []
    article_meta_by_str: dict[str, dict[str, Any]] = {}

    seen_art_ids: set[str] = set()
    for art_span in body_root.find_all("span", class_="S_ART"):
        art_id = art_span.get("id", "")
        if art_id and art_id in seen_art_ids:
            continue
        if art_id:
            seen_art_ids.add(art_id)

        art_ttl = art_span.find("span", class_="S_ART_TTL", recursive=False)
        art_bdy = art_span.find("span", class_="S_ART_BDY", recursive=False)
        if not art_ttl or not art_bdy:
            continue
        ttl_txt = normalize_v1(art_ttl.get_text(" ", strip=True))
        m = ART_NUM_RE.search(ttl_txt)
        if not m:
            continue

        base_num = int(m.group(1))
        sup_num = int(m.group(2)) if m.group(2) else 0
        art_str = format_desig(base_num, sup_num)
        art_desig = encode_desig(base_num, sup_num)

        parent_ttl = art_span.find_parent("span", class_="S_TTL")
        title_label = ""
        if parent_ttl:
            t_node = parent_ttl.find("span", class_="S_TTL_TTL", recursive=False)
            if t_node:
                title_label = normalize_v1(t_node.get_text(" ", strip=True))

        # Heading for repeal detection (matches process_fiscal_code.py)
        heading = ""
        for child in art_bdy.children:
            if isinstance(child, Tag) and "S_PAR" in (child.get("class") or []) and not is_note_span(child):
                txt = extract_clean_text(child)
                if txt and not REPEALED_RE.match(txt):
                    heading = txt
                break

        full_clean_text = extract_clean_text(art_bdy)
        art_text_sha = sha256_text(full_clean_text)
        art_note_dates = extract_note_dates_from_node(art_bdy)

        # Operative paragraphs (S_ALN not owned by an S_NTA editorial note)
        para_rows: list[dict[str, Any]] = []
        for aln in art_bdy.find_all("span", class_="S_ALN"):
            if aln.find_parent("span", class_="S_NTA") is not None:
                continue
            aln_id = aln.get("id", "")
            aln_ttl = aln.find("span", class_="S_ALN_TTL", recursive=False)
            aln_bdy = aln.find("span", class_="S_ALN_BDY", recursive=False)
            if not aln_ttl or not aln_bdy:
                continue
            aln_label = normalize_v1(aln_ttl.get_text(" ", strip=True))
            am = ALN_NUM_RE.match(aln_label)
            if am:
                p_base = int(am.group(1))
                p_sup = int(am.group(2)) if am.group(2) else 0
                p_str = format_desig(p_base, p_sup)
                p_desig = encode_desig(p_base, p_sup)
            else:
                p_str = aln_label.strip("()")
                p_desig = 0

            p_text = extract_clean_text(aln_bdy)
            p_text_sha = sha256_text(p_text)
            # `repealed` denotes explicit "Abrogat" status (aligned with Lean round-trip).
            # `eliminated` denotes "Eliminat prin abrogarea ..." (enabling amending point repealed).
            # `operative` is True only when neither repealed nor eliminated.
            p_repealed = bool(REPEALED_RE.match(p_text)) and len(p_text) < 80
            p_eliminated = bool(ELIMINATED_RE.match(p_text))
            if p_repealed and p_eliminated:
                raise RuntimeError(f"Paragraph {aln_id} matched both repealed and eliminated predicates")
            p_dates = extract_note_dates_from_node(aln_bdy)

            # Fallback for repealed paragraphs whose repeal note is the immediate next sibling S_PAR
            p_repealed_on: str | None = None
            if p_repealed:
                if p_dates:
                    p_repealed_on = p_dates[-1]
                else:
                    nxt = aln.find_next_sibling("span")
                    if nxt is not None and is_note_span(nxt):
                        ntxt = normalize_v1(nxt.get_text(" ", strip=True))
                        nm = NOTE_DATE_RE.search(ntxt)
                        if nm:
                            p_repealed_on = f"{nm.group(3)}-{nm.group(2)}-{nm.group(1)}"

            p_eliminated_on: str | None = None
            p_eliminated_published_on: str | None = None
            if p_eliminated:
                elim_eff_d, elim_pub_d, _, _, _ = parse_eliminated_note(p_text, aln_id)
                p_eliminated_on = elim_eff_d.isoformat()
                p_eliminated_published_on = elim_pub_d.isoformat()

            p_legal_status = "repealed" if p_repealed else ("eliminated" if p_eliminated else "active")
            p_operative = (not p_repealed) and (not p_eliminated)

            if aln_id not in spans_by_id:
                raise RuntimeError(f"Missing byte span for paragraph {aln_id}")
            pb_start, pb_end, _ = spans_by_id[aln_id]
            p_span_sha = sha256_bytes(raw_bytes[pb_start:pb_end])

            para_row = {
                "kind": "paragraph",
                "act": ACT_ID,
                "art": art_str,
                "para": p_str,
                "desig": p_desig,
                "title": title_label,
                "dom_id": aln_id,
                "byte_start": pb_start,
                "byte_end": pb_end,
                "span_sha256": p_span_sha,
                "norm": NORM_VERSION,
                "text_sha256": p_text_sha,
                "legal_status": p_legal_status,
                "repealed": p_repealed,
                "repealed_on": p_repealed_on,
                "eliminated": p_eliminated,
                "eliminated_on": p_eliminated_on,
                "eliminated_published_on": p_eliminated_published_on,
                "operative": p_operative,
                "raw_html_sha256": raw_sha256,
                "snapshot_date": SNAPSHOT_DATE,
            }
            verify_byte_span_slice(raw_bytes, aln_id, pb_start, pb_end, p_span_sha, p_text_sha, "paragraph")
            para_rows.append(para_row)

        body_wo_heading = full_clean_text
        if heading and body_wo_heading.startswith(heading):
            body_wo_heading = body_wo_heading[len(heading) :].strip()

        art_repealed = False
        if REPEALED_RE.match(body_wo_heading) and len(body_wo_heading) < 80:
            art_repealed = True
        elif para_rows and all(pr["repealed"] for pr in para_rows):
            art_repealed = True

        art_repealed_on = art_note_dates[-1] if (art_repealed and art_note_dates) else None

        art_eliminated = False
        art_eliminated_on: str | None = None
        if ELIMINATED_RE.match(body_wo_heading):
            art_eliminated = True
            elim_eff_d, _, _, _, _ = parse_eliminated_note(body_wo_heading, art_id)
            art_eliminated_on = elim_eff_d.isoformat()
        elif para_rows and all(pr["eliminated"] for pr in para_rows):
            art_eliminated = True
            elim_dates = sorted(pr["eliminated_on"] for pr in para_rows if pr["eliminated_on"])
            art_eliminated_on = elim_dates[-1] if elim_dates else None

        if art_repealed and art_eliminated:
            raise RuntimeError(f"Article {art_id} matched both repealed and eliminated predicates")
        art_legal_status = "repealed" if art_repealed else ("eliminated" if art_eliminated else "active")
        art_operative = (not art_repealed) and (not art_eliminated)

        if art_id not in spans_by_id:
            raise RuntimeError(f"Missing byte span for article {art_id}")
        ab_start, ab_end, _ = spans_by_id[art_id]
        a_span_sha = sha256_bytes(raw_bytes[ab_start:ab_end])

        art_row = {
            "kind": "article",
            "act": ACT_ID,
            "art": art_str,
            "para": None,
            "desig": art_desig,
            "title": title_label,
            "dom_id": art_id,
            "byte_start": ab_start,
            "byte_end": ab_end,
            "span_sha256": a_span_sha,
            "norm": NORM_VERSION,
            "text_sha256": art_text_sha,
            "legal_status": art_legal_status,
            "repealed": art_repealed,
            "repealed_on": art_repealed_on,
            "eliminated": art_eliminated,
            "eliminated_on": art_eliminated_on,
            "operative": art_operative,
            "raw_html_sha256": raw_sha256,
            "snapshot_date": SNAPSHOT_DATE,
        }
        verify_byte_span_slice(raw_bytes, art_id, ab_start, ab_end, a_span_sha, art_text_sha, "article")

        manifest_rows.append(art_row)
        manifest_rows.extend(para_rows)
        article_meta_by_str[art_str] = art_row

    # Cross-verify exact text_sha256 parity with fiscal_code_official.json
    if not OFFICIAL_JSON.exists():
        raise RuntimeError(f"Missing official extract required for parity check: {OFFICIAL_JSON}")
    official = json.loads(OFFICIAL_JSON.read_text(encoding="utf-8"))
    off_art_hashes = {a["dom_id"]: a["text_sha256"] for a in official["articles"]}
    off_para_hashes = {p["dom_id"]: p["text_sha256"] for a in official["articles"] for p in a["paragraphs"]}
    art_rows = [r for r in manifest_rows if r["kind"] == "article"]
    para_rows_all = [r for r in manifest_rows if r["kind"] == "paragraph"]
    if not (len(art_rows) == len(off_art_hashes) == 645):
        raise RuntimeError(f"Article count mismatch: {len(art_rows)} vs {len(off_art_hashes)}")
    if len(para_rows_all) != len(off_para_hashes):
        raise RuntimeError(f"Paragraph count mismatch: {len(para_rows_all)} vs {len(off_para_hashes)}")
    for r in art_rows:
        if off_art_hashes[r["dom_id"]] != r["text_sha256"]:
            raise RuntimeError(f"Article hash drift on {r['dom_id']}")
    for r in para_rows_all:
        if off_para_hashes[r["dom_id"]] != r["text_sha256"]:
            raise RuntimeError(f"Para hash drift on {r['dom_id']}")

    return manifest_rows, article_meta_by_str


def find_enclosing_art_para(node: Tag) -> tuple[str | None, str | None]:
    art_str: str | None = None
    para_str: str | None = None

    art_span = node.find_parent("span", class_="S_ART")
    if art_span is not None:
        art_ttl = art_span.find("span", class_="S_ART_TTL", recursive=False)
        if art_ttl is not None:
            m = ART_NUM_RE.search(normalize_v1(art_ttl.get_text(" ", strip=True)))
            if m:
                art_str = format_desig(int(m.group(1)), int(m.group(2)) if m.group(2) else 0)

    aln_span = node.find_parent("span", class_="S_ALN")
    if aln_span is not None and aln_span.find_parent("span", class_="S_NTA") is None:
        aln_ttl = aln_span.find("span", class_="S_ALN_TTL", recursive=False)
        if aln_ttl is not None:
            lbl = normalize_v1(aln_ttl.get_text(" ", strip=True))
            am = ALN_NUM_RE.match(lbl)
            para_str = format_desig(int(am.group(1)), int(am.group(2)) if am.group(2) else 0) if am else lbl.strip("()")

    return art_str, para_str


def build_amendment_events(
    body_root: Tag,
    spans_by_id: dict[str, tuple[int, int, str]],
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Parse all inline amendment notes, elimination notes, and S_NTA editorial notes with strict grammar."""
    events: list[dict[str, Any]] = []
    seen_dom_ids: set[str] = set()
    event_seq = 0

    def next_id(dom_id: str) -> str:
        nonlocal event_seq
        event_seq += 1
        return dom_id if dom_id else f"evt_{event_seq:05d}"

    # 1. All inline (la DD-MM-YYYY, ...) S_PAR notes across div_Formaconsolidata
    for sp in body_root.find_all("span", class_="S_PAR"):
        txt = normalize_v1(sp.get_text(" ", strip=True))
        if not txt.startswith("(la "):
            continue
        dom_id = sp.get("id", "")
        if dom_id and dom_id in seen_dom_ids:
            continue
        if dom_id:
            seen_dom_ids.add(dom_id)

        art_str, para_str = find_enclosing_art_para(sp)
        b_start, b_end = spans_by_id[dom_id][:2] if dom_id in spans_by_id else (None, None)

        m = GRAMMAR_LA_RE.match(txt)
        if m:
            eff_d = date(int(m.group(3)), int(m.group(2)), int(m.group(1)))
            pub_d = date(int(m.group("pub_y")), MONTHS_RO[m.group("pub_m").lower()], int(m.group("pub_d")))
            target_txt = normalize_v1(m.group("target"))
            op_canon = canonicalize_op(m.group("op_stem"))
            act_clause = normalize_v1(m.group("act_clause"))
            act_norm = normalize_amending_act(act_clause)
            mo_num = m.group("mo_num").rstrip(".,;")
            delta_days = (eff_d - pub_d).days

            # If note is sibling to S_ALN (e.g., Art 40^3(8), Art 123(1^1)), recover para from <target>
            if para_str is None:
                pm = TARGET_PARA_RE.search(target_txt)
                if pm:
                    para_str = pm.group(1)
            if art_str is None:
                am = TARGET_ART_RE.search(target_txt)
                if am:
                    art_str = am.group(1)

            events.append(
                {
                    "id": next_id(dom_id),
                    "note_kind": "inline_amendment",
                    "art": art_str,
                    "para": para_str,
                    "target_text": target_txt,
                    "effective_date": eff_d.isoformat(),
                    "published_date": pub_d.isoformat(),
                    "op": op_canon,
                    "op_raw": normalize_v1(m.group("op_raw")),
                    "amending_act": act_clause,
                    "amending_act_norm": act_norm,
                    "mo_num": mo_num,
                    "retroactive": eff_d < pub_d,
                    "same_day": eff_d == pub_d,
                    "vacatio_days": delta_days,
                    "parsed": True,
                    "dom_id": dom_id,
                    "byte_start": b_start,
                    "byte_end": b_end,
                    "raw_note": txt,
                }
            )
        else:
            events.append(
                {
                    "id": next_id(dom_id),
                    "note_kind": "inline_amendment",
                    "art": art_str,
                    "para": para_str,
                    "target_text": None,
                    "effective_date": None,
                    "published_date": None,
                    "op": "unparsed",
                    "op_raw": None,
                    "amending_act": None,
                    "amending_act_norm": None,
                    "mo_num": None,
                    "retroactive": False,
                    "same_day": False,
                    "vacatio_days": None,
                    "parsed": False,
                    "dom_id": dom_id,
                    "byte_start": b_start,
                    "byte_end": b_end,
                    "raw_note": txt,
                }
            )

    # 2. Inline "Eliminat prin abrogarea ..." notes
    for sp in body_root.find_all("span"):
        txt = normalize_v1(sp.get_text(" ", strip=True))
        if not txt.lower().startswith("eliminat prin abrogarea"):
            continue
        if any(
            normalize_v1(c.get_text(" ", strip=True)).lower().startswith("eliminat prin abrogarea")
            for c in sp.find_all("span")
        ):
            continue
        dom_id = sp.get("id", "")
        if dom_id and dom_id in seen_dom_ids:
            continue
        if dom_id:
            seen_dom_ids.add(dom_id)

        art_str, para_str = find_enclosing_art_para(sp)
        b_start, b_end = spans_by_id[dom_id][:2] if dom_id in spans_by_id else (None, None)
        eff_d, pub_d, act_clause, act_norm, mo_num = parse_eliminated_note(txt, dom_id)

        events.append(
            {
                "id": next_id(dom_id),
                "note_kind": "inline_elimination",
                "art": art_str,
                "para": para_str,
                "target_text": f"Art. {art_str} alin. ({para_str})" if art_str and para_str else None,
                "effective_date": eff_d.isoformat(),
                "published_date": pub_d.isoformat(),
                "op": "eliminat",
                "op_raw": "Eliminat prin abrogarea",
                "amending_act": act_clause,
                "amending_act_norm": act_norm,
                "mo_num": mo_num,
                "retroactive": eff_d < pub_d,
                "same_day": eff_d == pub_d,
                "vacatio_days": (eff_d - pub_d).days,
                "parsed": True,
                "dom_id": dom_id,
                "byte_start": b_start,
                "byte_end": b_end,
                "raw_note": txt,
            }
        )

    # 3. S_NTA editorial / transitional / future-effective notes
    for nta in body_root.find_all("span", class_="S_NTA"):
        dom_id = nta.get("id", "")
        if dom_id and dom_id in seen_dom_ids:
            continue
        if dom_id:
            seen_dom_ids.add(dom_id)
        txt = normalize_v1(nta.get_text(" ", strip=True))
        if not txt:
            continue

        art_str, para_str = find_enclosing_art_para(nta)
        b_start, b_end = spans_by_id[dom_id][:2] if dom_id in spans_by_id else (None, None)

        mm = MO_CITE_RE.search(txt)
        sm = NTA_START_DATE_RE.search(txt)
        see_m = NTA_SEE_NOTE_RE.search(txt)

        eff_d = date(int(sm.group(3)), int(sm.group(2)), int(sm.group(1))) if sm else None
        pub_d = (
            date(int(mm.group("pub_y")), MONTHS_RO[mm.group("pub_m").lower()], int(mm.group("pub_d")))
            if mm
            else None
        )
        mo_num = mm.group("mo_num").rstrip(".,;") if mm else None
        act_norm = normalize_amending_act(txt[: mm.start()]) if mm else None
        act_clause = act_norm

        if sm and mm:
            op = "future_effective_note"
            parsed = True
        elif mm:
            op = "editorial_note"
            parsed = True
        elif see_m:
            op = "see_note"
            parsed = True
        else:
            op = "editorial_unparsed"
            parsed = False

        retro = bool(eff_d and pub_d and eff_d < pub_d)
        same = bool(eff_d and pub_d and eff_d == pub_d)
        delta_days = (eff_d - pub_d).days if (eff_d and pub_d) else None

        events.append(
            {
                "id": next_id(dom_id),
                "note_kind": "editorial_note",
                "art": art_str,
                "para": para_str,
                "target_text": None,
                "effective_date": eff_d.isoformat() if eff_d else None,
                "published_date": pub_d.isoformat() if pub_d else None,
                "op": op,
                "op_raw": op,
                "amending_act": act_clause,
                "amending_act_norm": act_norm,
                "mo_num": mo_num,
                "retroactive": retro,
                "same_day": same,
                "vacatio_days": delta_days,
                "parsed": parsed,
                "dom_id": dom_id,
                "byte_start": b_start,
                "byte_end": b_end,
                "raw_note": txt,
            }
        )

    # Compute summary statistics
    inline_amend_events = [e for e in events if e["note_kind"] == "inline_amendment"]
    inline_elim_events = [e for e in events if e["note_kind"] == "inline_elimination"]
    inline_events = inline_amend_events + inline_elim_events
    editorial_events = [e for e in events if e["note_kind"] == "editorial_note"]

    total_notes = len(events)
    total_parsed = sum(1 for e in events if e["parsed"])
    inline_parsed = sum(1 for e in inline_events if e["parsed"])
    parse_coverage_pct = round(100.0 * total_parsed / total_notes, 4) if total_notes else 0.0
    inline_coverage_pct = round(100.0 * inline_parsed / len(inline_events), 4) if inline_events else 0.0

    distinct_inline_amend_notes = len({e["raw_note"] for e in inline_amend_events})
    distinct_inline_total_notes = len({e["raw_note"] for e in inline_events})
    distinct_total_notes = len({e["raw_note"] for e in events})

    editorial_without_effective_date = sum(1 for e in editorial_events if not e["effective_date"])
    total_without_effective_date = sum(1 for e in events if not e["effective_date"])
    notes_with_effective_date = total_notes - total_without_effective_date
    effective_date_coverage_pct = round(100.0 * notes_with_effective_date / total_notes, 4) if total_notes else 0.0

    if inline_coverage_pct < 99.0:
        raise RuntimeError(f"Inline grammar coverage too low: {inline_coverage_pct}%")
    if parse_coverage_pct < 95.0:
        raise RuntimeError(f"Overall grammar coverage too low: {parse_coverage_pct}%")

    op_counts_all = dict(Counter(e["op"] for e in events).most_common())
    op_counts_inline = dict(Counter(e["op"] for e in inline_events).most_common())

    retroactive_count = sum(1 for e in inline_events if e["retroactive"])
    same_day_count = sum(1 for e in inline_events if e["same_day"])

    neg_retro = sum(1 for e in inline_events if e["vacatio_days"] is not None and e["vacatio_days"] < 0)
    same_0d = sum(1 for e in inline_events if e["vacatio_days"] == 0)
    urg_1_3d = sum(1 for e in inline_events if e["vacatio_days"] is not None and 1 <= e["vacatio_days"] <= 3)
    short_4_29d = sum(1 for e in inline_events if e["vacatio_days"] is not None and 4 <= e["vacatio_days"] <= 29)
    med_30_179d = sum(1 for e in inline_events if e["vacatio_days"] is not None and 30 <= e["vacatio_days"] <= 179)
    ge_180d = sum(1 for e in inline_events if e["vacatio_days"] is not None and e["vacatio_days"] >= 180)
    under_180 = neg_retro + same_0d + urg_1_3d + short_4_29d + med_30_179d

    vacatio_buckets = {
        "negative_retroactive": neg_retro,
        "same_day_0d": same_0d,
        "urgent_1_to_3d": urg_1_3d,
        "short_4_to_29d": short_4_29d,
        "medium_30_to_179d": med_30_179d,
        "elapsed_days_ge_180_descriptive_count": ge_180d,
        "elapsed_days_under_180_descriptive_count": under_180,
        "elapsed_days_under_180_descriptive_pct": round(100.0 * under_180 / len(inline_events), 2),
        "methodology_note": (
            f"Descriptive elapsed-day bins of (portal_text_effective_date - mo_published_date).days across "
            f"{len(inline_events):,} inline portal notes ({len(inline_amend_events):,} inline amendment notes "
            f"representing {distinct_inline_amend_notes:,} distinct normalized note strings + "
            f"{len(inline_elim_events):,} elimination note). These are NOT counts of Art. 4 alin. (1) Cod fiscal "
            f"statutory violations: Art. 4 alin. (1) specifies 6 calendar months (not 180 elapsed days), and "
            f"Art. 4 alin. (2)-(4) establish separate January 1 commencement, ordinance, and statutory exception rules."
        ),
    }

    act_counter_inline = Counter(e["amending_act_norm"] for e in inline_events if e["amending_act_norm"])
    act_counter_all = Counter(e["amending_act_norm"] for e in events if e["amending_act_norm"])
    act_meta: dict[str, dict[str, Any]] = {}
    for e in events:
        an = e["amending_act_norm"]
        if not an:
            continue
        rec = act_meta.setdefault(an, {"mo_nums": set(), "published_dates": set(), "effective_dates": set()})
        if e["mo_num"]:
            rec["mo_nums"].add(e["mo_num"])
        if e["published_date"]:
            rec["published_dates"].add(e["published_date"])
        if e["effective_date"]:
            rec["effective_dates"].add(e["effective_date"])

    top_amending_acts = [
        {
            "amending_act": act,
            "inline_events": act_counter_inline[act],
            "total_events": cnt,
            "mo_nums": sorted(act_meta[act]["mo_nums"]),
            "published_dates": sorted(act_meta[act]["published_dates"]),
            "effective_dates": sorted(act_meta[act]["effective_dates"]),
        }
        for act, cnt in act_counter_all.most_common(25)
    ]

    notes_by_year = dict(
        sorted(Counter(e["effective_date"][:4] for e in inline_events if e["effective_date"]).items())
    )

    summary = {
        "source": "legislatie.just.ro/Public/DetaliiDocument/171282",
        "snapshot_date": SNAPSHOT_DATE,
        "total_notes": total_notes,
        "total_distinct_normalized_notes": distinct_total_notes,
        "total_notes_parsed": total_parsed,
        "parse_coverage_pct": parse_coverage_pct,
        "notes_with_machine_effective_date": notes_with_effective_date,
        "editorial_notes_without_machine_effective_date": editorial_without_effective_date,
        "total_notes_without_machine_effective_date": total_without_effective_date,
        "machine_effective_date_coverage_pct": effective_date_coverage_pct,
        "as_of_lookup_caveat": (
            f"Structural parse_coverage_pct ({parse_coverage_pct}%) reflects regex/citation pattern matching only "
            f"(an S_NTA editorial note is marked parsed on detecting an MO citation or cross-reference alone) and "
            f"CANNOT be used as legal as-of lookup coverage. Exactly {editorial_without_effective_date:,} of "
            f"{total_notes:,} notes ({editorial_without_effective_date:,} of {len(editorial_events):,} S_NTA "
            f"editorial notes) have no machine-readable effective_date. Editorial/transitional S_NTA notes — "
            f"such as id_ntaA1000506374 on Art. 97 alin. (7) (deferring the 16% dividend rate to distributions from "
            f"2026-01-01 per Legea nr. 141/2025 Art. VII alin. (1) lit. c)) and OUG nr. 8/2026 Art. 10 notes on "
            f"Arts. 47 and 52 (id_ntaA1000518077, id_ntaA1000518079, id_ntaA1000518073) — require structured "
            f"legal-applicability parsing rather than raw Portalul Legislativ text-effect dates. Likewise, the "
            f"{len(inline_amend_events):,} inline amendment notes collapse to {distinct_inline_amend_notes:,} "
            f"distinct normalized note strings and record Portal text-change dates rather than statutory "
            f"income/FY/event applicability dates."
        ),
        "breakdown": {
            "inline_amendment_notes": len(inline_amend_events),
            "inline_amendment_distinct_normalized_notes": distinct_inline_amend_notes,
            "inline_elimination_notes": len(inline_elim_events),
            "inline_total": len(inline_events),
            "inline_total_distinct_normalized_notes": distinct_inline_total_notes,
            "inline_parsed": inline_parsed,
            "inline_parse_coverage_pct": inline_coverage_pct,
            "editorial_notes_s_nta": len(editorial_events),
            "editorial_notes_parsed": sum(1 for e in editorial_events if e["parsed"]),
            "editorial_notes_with_machine_effective_date": len(editorial_events) - editorial_without_effective_date,
            "editorial_notes_without_machine_effective_date": editorial_without_effective_date,
            "reconciliation_with_legacy_2375": (
                "Legacy process_fiscal_code.py counted 1,755 per-article-deduped S_PAR(la) + 242 S_NTA + "
                "378 nested S_NTA_PAR children = 2,375 inside S_ART_BDY. Direct DOM extraction over "
                "div_Formaconsolidata yields 2,024 leaf S_PAR(la) (1,973 in-article + 51 title/chapter/section; "
                "1,742 distinct normalized strings) + 1 inline Eliminat + 323 distinct S_NTA (302 in-article + "
                "21 outside; 300 without a machine-readable effective_date) = 2,348 non-overlapping notes."
            ),
        },
        "op_counts": op_counts_all,
        "op_counts_inline": op_counts_inline,
        "retroactive_count": retroactive_count,
        "same_day_count": same_day_count,
        "vacatio_legis_buckets": vacatio_buckets,
        "notes_by_year": notes_by_year,
        "top_amending_acts": top_amending_acts,
    }
    return events, summary


def build_portal_defects(
    raw_bytes: bytes,
    body_root: Tag,
    spans_by_id: dict[str, tuple[int, int, str]],
) -> dict[str, Any]:
    """Forensically reconstruct the Portalul Legislativ DOM defects for Art. 168 alin. (9^3) and Art. 342 alin. (1^3)."""

    def node_record(dom_id: str) -> dict[str, Any]:
        el = body_root.find(id=dom_id)
        if el is None:
            raise RuntimeError(f"Defect node {dom_id} not found")
        b0, b1, cls = spans_by_id[dom_id]
        raw_slice = raw_bytes[b0:b1]
        ttl = el.find("span", class_="S_ALN_TTL", recursive=False)
        bdy = el.find("span", class_="S_ALN_BDY", recursive=False)
        notes = []
        for nsp in el.find_all("span"):
            if is_note_span(nsp):
                notes.append(
                    {
                        "dom_id": nsp.get("id", ""),
                        "text": normalize_v1(nsp.get_text(" ", strip=True)),
                    }
                )
        parent = el.parent
        clean_txt = extract_clean_text(bdy) if bdy else extract_clean_text(el)
        return {
            "dom_id": dom_id,
            "dom_class": cls,
            "parent_dom_id": parent.get("id", "") if isinstance(parent, Tag) else "",
            "parent_class": " ".join(parent.get("class") or []) if isinstance(parent, Tag) else "",
            "displayed_label": normalize_v1(ttl.get_text(" ", strip=True)) if ttl else "",
            "clean_text": clean_txt,
            "text_sha256": sha256_text(clean_txt),
            "byte_start": b0,
            "byte_end": b1,
            "byte_len": b1 - b0,
            "span_sha256": sha256_bytes(raw_slice),
            "embedded_notes": notes,
            "raw_html": raw_slice.decode("utf-8"),
        }

    # Defect 1: Art. 168 alin. (9^3) mislabelled as (9^2) at id_litA100002106
    n_168_9_2 = node_record("id_litA100002105")
    n_168_9_3_mislabeled = node_record("id_litA100002106")
    if n_168_9_2["displayed_label"] != "(9^2)":
        raise RuntimeError(f"Unexpected label on id_litA100002105: {n_168_9_2['displayed_label']}")
    if n_168_9_3_mislabeled["displayed_label"] != "(9^2)":
        raise RuntimeError(f"Unexpected label on id_litA100002106: {n_168_9_3_mislabeled['displayed_label']}")
    if not any("Alineatul (9^3)" in n["text"] for n in n_168_9_3_mislabeled["embedded_notes"]):
        raise RuntimeError("Missing expected Alineatul (9^3) embedded repeal note on id_litA100002106")

    # Check Lexifina propagation for Art. 168 (specifically duplicate '(9^2)' lines)
    lex_168_path = LEXIFINA_DIR / "art-168.md"
    lex_168_lines = lex_168_path.read_text(encoding="utf-8").splitlines() if lex_168_path.exists() else []
    lex_168_dup_lines = [
        {"line": i + 1, "text": line} for i, line in enumerate(lex_168_lines) if "(9^2)" in line or "(9^3)" in line
    ]
    lex_168_dup_9_2_count = sum(1 for item in lex_168_dup_lines if "(9^2)" in item["text"])

    # Defect 2: Art. 342 alin. (1^3) duplicate active sibling nodes id_litA11447093 & id_litA38066496
    n_342_first = node_record("id_litA11447093")
    n_342_second = node_record("id_litA38066496")
    if n_342_first["displayed_label"] != "(1^3)":
        raise RuntimeError(f"Unexpected label on id_litA11447093: {n_342_first['displayed_label']}")
    if n_342_second["displayed_label"] != "(1^3)":
        raise RuntimeError(f"Unexpected label on id_litA38066496: {n_342_second['displayed_label']}")
    if n_342_first["text_sha256"] != n_342_second["text_sha256"]:
        raise RuntimeError("Art 342 (1^3) duplicates differ in clean text!")
    if not (n_342_first["parent_dom_id"] == n_342_second["parent_dom_id"] == "id_artA6668_bdy"):
        raise RuntimeError("Unexpected parent_dom_id for Art 342 (1^3) duplicates")
    if n_342_first["byte_end"] != n_342_second["byte_start"]:
        raise RuntimeError("Expected contiguous sibling spans in Art 342")

    # Non-operative special case: Art. 45 alin. (24) eliminated via repeal of its enabling amending point
    n_45_24_eliminated = node_record("id_litA1000508401")
    if n_45_24_eliminated["displayed_label"] != "(24)":
        raise RuntimeError(f"Unexpected label on id_litA1000508401: {n_45_24_eliminated['displayed_label']}")
    if not ELIMINATED_RE.match(n_45_24_eliminated["clean_text"]):
        raise RuntimeError(f"Expected Eliminat text on id_litA1000508401, got: {n_45_24_eliminated['clean_text']}")
    elim_eff_d, elim_pub_d, _, elim_act_norm, elim_mo = parse_eliminated_note(
        n_45_24_eliminated["clean_text"], "id_litA1000508401"
    )
    if elim_pub_d.isoformat() != "2025-12-24":
        raise RuntimeError(f"Unexpected elimination publication date for id_litA1000508401: {elim_pub_d.isoformat()}")
    if elim_eff_d.isoformat() != "2026-01-01":
        raise RuntimeError(f"Unexpected elimination effective date for id_litA1000508401: {elim_eff_d.isoformat()}")

    # Check Lexifina propagation for Art. 342
    lex_342_path = LEXIFINA_DIR / "art-342.md"
    lex_342_lines = lex_342_path.read_text(encoding="utf-8").splitlines() if lex_342_path.exists() else []
    lex_342_dup_lines = [
        {"line": i + 1, "text": line} for i, line in enumerate(lex_342_lines) if "(1^3)" in line
    ]

    # Also capture quarantined note-owned paragraphs (Art. 46^2 S_NTA id_ntaA1000505342)
    quarantined: list[dict[str, Any]] = []
    for aln in body_root.find_all("span", class_="S_ALN"):
        parent_nta = aln.find_parent("span", class_="S_NTA")
        if parent_nta is None:
            continue
        art_str, _ = find_enclosing_art_para(aln)
        aid = aln.get("id", "")
        b0, b1 = spans_by_id[aid][:2] if aid in spans_by_id else (None, None)
        ttl = aln.find("span", class_="S_ALN_TTL", recursive=False)
        quarantined.append(
            {
                "art": art_str,
                "dom_id": aid,
                "displayed_label": normalize_v1(ttl.get_text(" ", strip=True)) if ttl else "",
                "owner_note_dom_id": parent_nta.get("id", ""),
                "byte_start": b0,
                "byte_end": b1,
            }
        )

    return {
        "source": "legislatie.just.ro/Public/DetaliiDocument/171282",
        "snapshot_date": SNAPSHOT_DATE,
        "defects": [
            {
                "defect_id": "PORTAL_DEFECT_ART_168_PARA_9_3",
                "severity": "medium",
                "category": "mislabelled_paragraph_designation",
                "art": "168",
                "art_dom_id": "id_artA3390",
                "expected_para": "9^3",
                "displayed_para": "9^2",
                "both_repealed": True,
                "summary": (
                    "Portalul Legislativ renders Art. 168 alin. (9^3) with S_ALN_TTL '(9^2)' at id_litA100002106, "
                    "creating a duplicate '(9^2)' immediately after the real '(9^2)' (id_litA100002105). "
                    "The node's own embedded repeal note (id_parA13864717) explicitly names 'Alineatul (9^3) din Articolul 168' "
                    "repealed effective 2018-01-01 by OUG nr. 79/2017 Art. I pct. 76 (MO nr. 885 / 10.11.2017)."
                ),
                "dom_relationship": "consecutive_siblings_in_id_artA3390_bdy",
                "adjacent_true_node": n_168_9_2,
                "defective_node": n_168_9_3_mislabeled,
                "propagated_to_lexifina": lex_168_dup_9_2_count == 2,
                "lexifina_lines": lex_168_dup_lines,
            },
            {
                "defect_id": "PORTAL_DEFECT_ART_342_PARA_1_3",
                "severity": "high",
                "category": "duplicate_active_operative_paragraph",
                "art": "342",
                "art_dom_id": "id_artA6668",
                "expected_para": "1^3",
                "displayed_para": "1^3",
                "both_active": True,
                "summary": (
                    "Portalul Legislativ emits two consecutive, byte-contiguous active sibling S_ALN spans for Art. 342 alin. (1^3) "
                    "directly inside id_artA6668_bdy (NOT nested): id_litA11447093 and id_litA38066496. "
                    "Both have identical normalize_v1 clean statutory text (SHA-256 identical) and consecutive amendment note IDs "
                    "(id_parA26143849 and id_parA26143850) citing the exact same OG nr. 4/2022 Art. I pct. 22 (MO nr. 92 / 28.01.2022, effective 2022-02-01)."
                ),
                "dom_relationship": "contiguous_siblings_in_id_artA6668_bdy_not_nested",
                "clean_text_identical": n_342_first["text_sha256"] == n_342_second["text_sha256"],
                "first_node": n_342_first,
                "duplicate_node": n_342_second,
                "propagated_to_lexifina": len(lex_342_dup_lines) == 2,
                "lexifina_lines": lex_342_dup_lines,
            },
        ],
        "quarantined_editorial_note_paragraphs": {
            "count": len(quarantined),
            "description": "S_ALN spans nested inside S_NTA editorial notes (excluded from operative corpus by DOM ownership gate).",
            "items": quarantined,
        },
        "non_operative_special_cases": {
            "count": 1,
            "description": (
                "S_ALN paragraphs that are NOT marked 'Abrogat.' in Portalul Legislativ (so repealed=false for "
                "abrogat-prefix parity) yet contain NO operative statutory text because their enabling amending point "
                "was repealed before taking effect. Marked legal_status='eliminated', eliminated=true, operative=false "
                "in provenance/manifest.jsonl."
            ),
            "items": [
                {
                    "case_id": "NON_OPERATIVE_ELIMINATED_ART_45_PARA_24",
                    "category": "eliminated_via_repeal_of_enabling_amending_point",
                    "art": "45",
                    "para": "24",
                    "dom_id": "id_litA1000508401",
                    "legal_status": "eliminated",
                    "repealed": False,
                    "eliminated": True,
                    "eliminated_on": elim_eff_d.isoformat(),
                    "operative": False,
                    "ever_applied": False,
                    "enabling_provision_repealed": (
                        "Art. XII pct. 2 din Legea nr. 239/2025 (MO nr. 1160 / 15.12.2025)"
                    ),
                    "eliminating_act": f"{elim_act_norm} Art. VI pct. 1 (MO nr. {elim_mo} / {elim_pub_d.isoformat()})",
                    "summary": (
                        "Art. 45 alin. (24) (id_litA1000508401) carries only an elimination notice in its S_ALN_BDY "
                        "because OUG nr. 89/2025 Art. VI pct. 1 (MO nr. 1203 / 24.12.2025) repealed Art. XII pct. 2 "
                        "of Legea nr. 239/2025 before its proposed text took effect. Substantive lookups must treat "
                        "this paragraph as non-operative (legal_status='eliminated', operative=false) while keeping "
                        "repealed=false strictly for 'Abrogat.' provisions."
                    ),
                    "node": n_45_24_eliminated,
                }
            ],
        },
    }


def gh_api_json(endpoint: str) -> Any:
    proc = subprocess.run(
        ["gh", "api", endpoint],
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout)


def fetch_historical_2025_regimes(article_meta_by_str: dict[str, dict[str, Any]]) -> dict[str, Any]:
    """Fetch 2025-era and 2026 comparison Markdown snapshots from lexifina/romania-law via gh api."""
    date_semantics_warning = "Git mirror commit date, NOT statutory event applicability date"
    targets = [
        {
            "art": "47",
            "filename": "art-047.md",
            "regime_topic": (
                "Microenterprise definition & revenue ceiling (EUR 250,000 in 2025 -> EUR 100,000 in 2026; "
                "OUG 8/2026 published 2026-02-25, mirror commit 2026-03-01, applies to 2026 entry & Q1 per Art. 10)"
            ),
            "legal_applicability": {
                "summary": (
                    "EUR 250,000 entry ceiling for 2025 (OUG nr. 156/2024) dropped to EUR 100,000 from 2026-01-01. "
                    "OUG nr. 8/2026 was published on 2026-02-25 (MO nr. 147) and appears in the lexifina mirror "
                    "at commit date 2026-03-01, but per OUG nr. 8/2026 Art. 10 alin. (3) and (5) its Art. 6 "
                    "amendments (aligning Art. 47(1^1) to accounting turnover / cifra de afaceri) apply to 2026 "
                    "microenterprise entry verification and Q1 2026 threshold calculation."
                ),
                "publication_date_oug_8_2026": "2026-02-25",
                "mirror_commit_date_oug_8_2026": "2026-03-01",
                "event_applicability_rule": (
                    "Applies to 2026 microenterprise entry conditions and Q1 2026 threshold calculation per "
                    "OUG nr. 8/2026 Art. 10 (Portal S_NTA notes id_ntaA1000518077, id_ntaA1000518079, id_ntaA1000518073)."
                ),
                "statutory_basis": [
                    "OUG nr. 156/2024",
                    "OUG nr. 8/2026 Art. 6 pct. 15-16 & Art. 10 alin. (3), (5)",
                ],
            },
        },
        {
            "art": "51",
            "filename": "art-051.md",
            "regime_topic": (
                "Microenterprise tax rates (2025: 1% or 3% for > EUR 60,000 OR listed CAEN activities even <= EUR 60,000 "
                "-> 2026: flat 1%)"
            ),
            "legal_applicability": {
                "summary": (
                    "In 2025 (OUG nr. 156/2024), the 3% microenterprise tax rate applied BOTH when revenues exceeded "
                    "EUR 60,000 AND to companies performing listed principal or secondary CAEN activities (IT/software, "
                    "HoReCa, legal, medical/dental under Art. 51 alin. (1) lit. b) pct. 2 and alin. (1^1)) even when "
                    "revenues were <= EUR 60,000 (and under alin. (4^3) applied to all other revenues of such companies). "
                    "From 2026-01-01 (OUG nr. 89/2025), a single flat 1% rate applies and alin. (1^1), (4^1)-(4^3) are repealed."
                ),
                "rate_2025_trigger_rule": (
                    "3% applied if revenues > EUR 60,000 OR if performing listed CAEN activities under Art. 51(1)(b) "
                    "pct. 2 & (1^1), even when revenues <= EUR 60,000."
                ),
                "rate_2026_rule": "Flat 1% for qualifying microenterprises effective 2026-01-01 (OUG nr. 89/2025).",
                "statutory_basis": ["OUG nr. 156/2024", "OUG nr. 89/2025"],
            },
        },
        {
            "art": "97",
            "filename": "art-097.md",
            "regime_topic": (
                "Dividend withholding tax rate under Art. 97(7): 10% for 2025 distributions -> 16% text inserted "
                "2025-08-01 (Legea 141/2025) but legally applies ONLY to dividends distributed from 2026-01-01"
            ),
            "legal_applicability": {
                "summary": (
                    "Art. 97 alin. (7) text was amended to 16% on 2025-08-01 by Legea nr. 141/2025 (published "
                    "2025-07-25, MO nr. 699), which is reflected in the 2025-08-01 mirror blob. HOWEVER, per "
                    "Legea nr. 141/2025 Art. VII alin. (1) lit. c) (Portal S_NTA note id_ntaA1000506374), the 16% "
                    "rate legally applies ONLY to dividends distributed starting 2026-01-01. All 2025 dividend "
                    "distributions (including qualifying 2025 interim distributions regularized after year-end) "
                    "remain taxed at 10%."
                ),
                "text_change_date": "2025-08-01",
                "legal_effect_date_for_16pct_dividends": "2026-01-01",
                "distributions_in_2025_rate": "10%",
                "distributions_from_2026_01_01_rate": "16%",
                "critical_caveat": (
                    "Do NOT apply the 16% rate from the 2025-08-01 mirror snapshot to dividends distributed in "
                    "Aug-Dec 2025. Legea nr. 141/2025 Art. VII alin. (1) lit. c) defers 16% to distributions from "
                    "2026-01-01. Legea nr. 239/2025 (2026-01-01) retained 16% dividends and raised Art. 97(8^1) "
                    "capital-gains withholding from 1%/3% to 3%/6%."
                ),
                "statutory_basis": [
                    "OUG nr. 156/2024",
                    "Legea nr. 141/2025 Art. II pct. 5 & Art. VII alin. (1) lit. c)",
                    "Portal S_NTA id_ntaA1000506374",
                    "Legea nr. 239/2025",
                ],
            },
        },
        {
            "art": "170",
            "filename": "art-170.md",
            "regime_topic": (
                "CASS independent-activity cap (60 MW in 2025 -> 72 MW in 2026 specifically for Art. 155(1)(b); "
                "Art. 155(1)(c)-(h) investment/other bands remain 6 / 12 / 24 MW)"
            ),
            "legal_applicability": {
                "summary": (
                    "The CASS annual contribution cap increase from 60 minimum wages (2025, OUG nr. 128/2024) to "
                    "72 minimum wages (2026, Legea nr. 239/2025) under Art. 170 alin. (1) applies SPECIFICALLY to "
                    "Art. 155 alin. (1) lit. b) independent activities (PFA/II/IF/liberal professions). "
                    "Investment and other non-salary income categories under Art. 155 alin. (1) lit. c)-h) "
                    "(Art. 170 alin. (2)-(4)) remain on the separate 6 / 12 / 24 minimum-wage bands."
                ),
                "independent_activities_art_155_1_b_cap_2025": "60 MW",
                "independent_activities_art_155_1_b_cap_2026": "72 MW",
                "investment_and_other_art_155_1_c_h_bands": "6 / 12 / 24 MW (unchanged)",
                "statutory_basis": [
                    "OUG nr. 128/2024",
                    "Legea nr. 239/2025",
                    "Art. 170 alin. (1)-(4) & Art. 155 alin. (1) lit. b)-h) Cod fiscal",
                ],
            },
        },
        {
            "art": "291",
            "filename": "art-291.md",
            "regime_topic": (
                "VAT rates (19% / 9% / 5% -> 21% / 11% from 2025-08-01 under Legea 141/2025, plus external "
                "Legea 141/2025 Art. III 9% residential housing transition through 2026-07-31)"
            ),
            "legal_applicability": {
                "summary": (
                    "VAT rates changed from 19% standard / 9% & 5% reduced (as of 2025-01-01) to 21% standard / "
                    "11% single reduced rate effective 2025-08-01 under Legea nr. 141/2025. Separately, external "
                    "transitional provision Legea nr. 141/2025 Art. III preserves a qualifying 9% reduced VAT rate "
                    "for residential housing deliveries through 2026-07-31 (not encoded inside Art. 291's body text). "
                    "In addition, Art. 291 alin. (2) was subsequently amended on 2026-10-18 by Legea nr. 199/2026 "
                    "(official event id_parA1000543663), after the pre-rename lexifina tree snapshot."
                ),
                "rates_2025_01_01_to_2025_07_31": "19% / 9% / 5%",
                "rates_from_2025_08_01": "21% / 11%",
                "external_housing_transition": (
                    "Legea nr. 141/2025 Art. III preserves qualifying 9% residential housing VAT through 2026-07-31."
                ),
                "mirror_vs_official_note": (
                    "Pre-rename lexifina tree contains no 2026 Art. 291 commit (official 2026-12-10 extract reflects "
                    "Legea nr. 199/2026 on 2026-10-18). official_2026_12_10_text_sha256 hashes Portal HTML clean text, "
                    "which differs in representation from mirror Markdown."
                ),
                "statutory_basis": [
                    "Legea nr. 254/2024",
                    "Legea nr. 141/2025 Art. II & Art. III (9% housing transition through 2026-07-31)",
                    "Legea nr. 199/2026 (effective 2026-10-18, event id_parA1000543663)",
                ],
            },
        },
    ]

    regimes: dict[str, Any] = {}
    for t in targets:
        art = t["art"]
        fname = t["filename"]
        old_path = f"codul-fiscal/{fname}"
        commits = gh_api_json(
            f"repos/lexifina/romania-law/commits?sha={LEXIFINA_PRERENAME_SHA}&path={old_path}&per_page=15"
        )
        if not commits:
            raise RuntimeError(f"No commits returned for {old_path}")

        # Select every commit whose author date is in 2025, plus the latest commit prior to 2026 if none in 2025,
        # and the latest 2026 commit for clean 2025-vs-2026 comparison.
        commits_2025 = [c for c in commits if c["commit"]["author"]["date"].startswith("2025-")]
        if not commits_2025:
            prior = [c for c in commits if c["commit"]["author"]["date"] < "2026-01-01"]
            if not prior:
                raise RuntimeError(f"No pre-2026 commit found for {old_path}")
            commits_2025 = [prior[0]]

        commits_2026 = [c for c in commits if c["commit"]["author"]["date"].startswith("2026-")]
        selected = sorted(commits_2025, key=lambda c: c["commit"]["author"]["date"])
        if commits_2026:
            selected.append(sorted(commits_2026, key=lambda c: c["commit"]["author"]["date"])[-1])

        versions: list[dict[str, Any]] = []
        for c in selected:
            sha = c["sha"]
            c_date = c["commit"]["author"]["date"][:10]
            c_msg = c["commit"]["message"].splitlines()[0]
            blob = gh_api_json(f"repos/lexifina/romania-law/contents/{old_path}?ref={sha}")
            raw_md = base64.b64decode(blob["content"]).decode("utf-8")
            if not raw_md.strip():
                raise RuntimeError(f"Empty markdown fetched for {old_path}@{sha}")
            if f"Articolul {art}" not in raw_md and f"Art. {art}" not in raw_md:
                raise RuntimeError(f"Expected heading for Art. {art} in {old_path}@{sha}")
            norm_txt = normalize_v1(raw_md)
            versions.append(
                {
                    "observed_commit_date": c_date,
                    "date_semantics_warning": date_semantics_warning,
                    "year": int(c_date[:4]),
                    "commit_sha": sha,
                    "commit_date": c["commit"]["author"]["date"],
                    "commit_message": c_msg,
                    "repo_path": old_path,
                    "blob_sha": blob["sha"],
                    "raw_sha256": sha256_text(raw_md),
                    "normalize_v1_sha256": sha256_text(norm_txt),
                    "char_len": len(raw_md),
                    "markdown": raw_md,
                }
            )

        regimes[art] = {
            "art": art,
            "file": fname,
            "regime_topic": t["regime_topic"],
            "legal_applicability": t["legal_applicability"],
            "official_2026_12_10_text_sha256": article_meta_by_str[art]["text_sha256"],
            "official_2026_12_10_dom_id": article_meta_by_str[art]["dom_id"],
            "versions_count": len(versions),
            "versions_2025_count": sum(1 for v in versions if v["year"] == 2025),
            "versions": versions,
        }

    return {
        "source_repo": "github.com/lexifina/romania-law",
        "pre_rename_tree_sha": LEXIFINA_PRERENAME_SHA,
        "fetched_date": SNAPSHOT_DATE,
        "normalization": NORM_VERSION,
        "date_semantics_warning": date_semantics_warning,
        "articles_count": len(regimes),
        "articles": regimes,
    }


def write_all_atomically(outputs: list[tuple[Path, str]]) -> None:
    """Stage all outputs to temp files with fsync, then publish via os.replace only after all writes succeed."""
    staged: list[tuple[Path, Path]] = []
    try:
        for dest, content in outputs:
            dest.parent.mkdir(parents=True, exist_ok=True)
            fd, tmp_name = tempfile.mkstemp(
                prefix=f".{dest.name}.",
                suffix=".tmp",
                dir=str(dest.parent),
            )
            tmp_path = Path(tmp_name)
            staged.append((tmp_path, dest))
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(content)
                fh.flush()
                os.fsync(fh.fileno())
        for tmp_path, dest in staged:
            os.replace(tmp_path, dest)
    except Exception:
        for tmp_path, _ in staged:
            if tmp_path.exists():
                try:
                    tmp_path.unlink()
                except OSError:
                    pass
        raise


def main() -> None:
    print("1. Loading raw HTML bytes and indexing exact DOM byte spans...")
    raw_bytes = RAW_HTML.read_bytes()
    raw_sha256 = sha256_bytes(raw_bytes)
    div_start, div_end, spans_by_id = index_dom_byte_spans(raw_bytes)
    print(
        f"   Raw HTML: {len(raw_bytes):,} bytes, SHA-256={raw_sha256[:16]}..., "
        f"div_Formaconsolidata=[{div_start}:{div_end}], indexed_id_spans={len(spans_by_id):,}"
    )

    soup = BeautifulSoup(raw_bytes.decode("utf-8"), "lxml")
    body_root = soup.find("div", id="div_Formaconsolidata")
    if body_root is None:
        raise RuntimeError("BeautifulSoup could not locate div_Formaconsolidata")

    print("2. Building byte-span provenance manifest and verifying EVERY slice round-trip...")
    manifest_rows, article_meta_by_str = build_manifest(raw_bytes, raw_sha256, body_root, spans_by_id)
    n_arts = sum(1 for r in manifest_rows if r["kind"] == "article")
    n_paras = sum(1 for r in manifest_rows if r["kind"] == "paragraph")
    n_distinct_para_keys = len({(r["art"], r["para"]) for r in manifest_rows if r["kind"] == "paragraph"})
    rep_arts = sum(1 for r in manifest_rows if r["kind"] == "article" and r["repealed"])
    rep_arts_dated = sum(1 for r in manifest_rows if r["kind"] == "article" and r["repealed"] and r["repealed_on"])
    rep_paras = sum(1 for r in manifest_rows if r["kind"] == "paragraph" and r["repealed"])
    rep_paras_dated = sum(1 for r in manifest_rows if r["kind"] == "paragraph" and r["repealed"] and r["repealed_on"])
    elim_rows = [r for r in manifest_rows if r["eliminated"]]
    elim_dated = [r for r in elim_rows if r["eliminated_on"]]
    if rep_arts != rep_arts_dated:
        raise RuntimeError(f"Undated repealed articles: {rep_arts - rep_arts_dated}")
    if rep_paras != rep_paras_dated:
        raise RuntimeError(f"Undated repealed paragraphs: {rep_paras - rep_paras_dated}")
    if len(elim_rows) != len(elim_dated):
        raise RuntimeError(f"Undated eliminated provisions: {len(elim_rows) - len(elim_dated)}")
    art45_p24 = [r for r in manifest_rows if r["dom_id"] == "id_litA1000508401"]
    if len(art45_p24) != 1:
        raise RuntimeError(f"Expected exactly 1 manifest row for id_litA1000508401, found {len(art45_p24)}")
    p24 = art45_p24[0]
    if not (
        p24["legal_status"] == "eliminated"
        and p24["eliminated"] is True
        and p24["eliminated_on"] == "2026-01-01"
        and p24["eliminated_published_on"] == "2025-12-24"
        and p24["repealed"] is False
        and p24["operative"] is False
    ):
        raise RuntimeError(f"Art. 45 alin. (24) status invariant failed: {p24}")
    print(
        f"   Verified manifest: {len(manifest_rows):,} lines "
        f"({n_arts} articles + {n_paras:,} paragraph DOM nodes / {n_distinct_para_keys:,} distinct keys). "
        f"ALL byte spans verified 100%! Repealed dates: arts {rep_arts_dated}/{rep_arts}, "
        f"paras {rep_paras_dated}/{rep_paras}; eliminated: {len(elim_dated)}/{len(elim_rows)}."
    )

    print("3. Parsing amendment notes with strict Romanian Portalul Legislativ grammar...")
    events, history_summary = build_amendment_events(body_root, spans_by_id)
    art45_24_ev = [e for e in events if e.get("dom_id") == "id_litA1000508401_bdy"]
    if len(art45_24_ev) != 1:
        raise RuntimeError(f"Expected 1 amendment event for id_litA1000508401_bdy, found {len(art45_24_ev)}")
    ev24 = art45_24_ev[0]
    if not (
        ev24.get("published_date") == "2025-12-24"
        and ev24.get("effective_date") == "2026-01-01"
        and ev24.get("vacatio_days") == 8
        and ev24.get("same_day") is False
    ):
        raise RuntimeError(f"Art. 45 alin. (24) event chronology invariant failed: {ev24}")
    print(
        f"   Verified events: {history_summary['total_notes']:,} notes "
        f"(parsed: {history_summary['total_notes_parsed']:,} / {history_summary['parse_coverage_pct']}%; "
        f"inline: {history_summary['breakdown']['inline_parsed']:,}/{history_summary['breakdown']['inline_total']:,}, "
        f"distinct inline amendment strings: {history_summary['breakdown']['inline_amendment_distinct_normalized_notes']:,}/"
        f"{history_summary['breakdown']['inline_amendment_notes']:,}; "
        f"without machine effective_date: {history_summary['editorial_notes_without_machine_effective_date']:,}; "
        f"retroactive={history_summary['retroactive_count']}, same_day={history_summary['same_day_count']})."
    )

    print("4. Reconstructing Portalul Legislativ DOM defects and non-operative special cases...")
    defects = build_portal_defects(raw_bytes, body_root, spans_by_id)
    print(
        f"   Verified defects: {len(defects['defects'])} primary defects + "
        f"{defects['quarantined_editorial_note_paragraphs']['count']} quarantined S_NTA paragraphs + "
        f"{defects['non_operative_special_cases']['count']} non-operative eliminated case(s)."
    )

    print("5. Fetching 2025/2026 mirror snapshots from lexifina/romania-law via gh api...")
    hist_2025 = fetch_historical_2025_regimes(article_meta_by_str)
    for art, info in hist_2025["articles"].items():
        vers = ", ".join(f"{v['observed_commit_date']}@{v['commit_sha'][:8]}" for v in info["versions"])
        print(f"   Art. {art}: {info['versions_count']} snapshots [{vers}]")

    print("6. Atomically publishing all 5 verified Phase 1 outputs via temp files + os.replace...")
    write_all_atomically(
        [
            (OUT_MANIFEST, "\n".join(json.dumps(r, ensure_ascii=False) for r in manifest_rows) + "\n"),
            (OUT_EVENTS, "\n".join(json.dumps(e, ensure_ascii=False) for e in events) + "\n"),
            (OUT_HISTORY_SUMMARY, json.dumps(history_summary, ensure_ascii=False, indent=2) + "\n"),
            (OUT_PORTAL_DEFECTS, json.dumps(defects, ensure_ascii=False, indent=2) + "\n"),
            (OUT_HISTORICAL_2025, json.dumps(hist_2025, ensure_ascii=False, indent=2) + "\n"),
        ]
    )
    print(
        f"   Atomically wrote {OUT_MANIFEST.name}, {OUT_EVENTS.name}, {OUT_HISTORY_SUMMARY.name}, "
        f"{OUT_PORTAL_DEFECTS.name}, {OUT_HISTORICAL_2025.name}."
    )
    print("ALL PHASE 1 CHECKS PASSED!")


if __name__ == "__main__":
    main()
