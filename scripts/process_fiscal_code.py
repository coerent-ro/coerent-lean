# ABOUTME: Parses official Romanian Fiscal Code (Legea 227/2015) HTML and Lexifina corpus into structured JSON.
# ABOUTME: Builds internal/external reference graphs, detects structural faults, and exports clean regime briefs.

from __future__ import annotations

import argparse
import hashlib
import json
import re
import unicodedata
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from bs4 import BeautifulSoup, Tag


ROOT = Path(__file__).resolve().parent.parent
RAW_HTML = ROOT / "data/raw/legislatie_just_ro_171282.html"
LEXIFINA_DIR = ROOT / "data/raw/romania-law-sparse/lege/2015/227"
MANIFEST_JSONL = ROOT / "provenance/manifest.jsonl"
OUT_DIR = ROOT / "data/processed"

# Matches amendment notes embedded by Portalul Legislativ like "(la 01-01-2026, ...)"
NOTE_DATE_RE = re.compile(r"\(la\s+(\d{2})-(\d{2})-(\d{4}),")

# Matches Romanian article designation like "47", "18^1", "291^2"
ART_NUM_RE = re.compile(r"Articolul\s+(\d+)(?:\^(\d+))?", re.IGNORECASE)
ALN_NUM_RE = re.compile(r"^\((\d+)(?:\^(\d+))?\)$")
LIT_RE = re.compile(r"^([a-z]+(?:\^\d+)?)\)$", re.IGNORECASE)

# Matches repeal markers and never-operative eliminated markers (e.g., Art. 45(24))
REPEALED_RE = re.compile(
    r"^\s*(?:Abrogat[ăa]?\.?|Abrogat[ăa]?\s*\(|A\s+fost\s+abrogat)",
    re.IGNORECASE,
)
ELIMINATED_RE = re.compile(r"^\s*Eliminat\b", re.IGNORECASE)

# Self-citation cue: references to Legea 227/2015 itself are INTERNAL, not external!
SELF_ACT_RE = re.compile(
    r"^\s*(?:,\s*)?(?:din\s+|ale\s+|al\s+|a\s+)?"
    r"(?:(?:Legea|Legii)\s+nr\.?\s*227/2015|(?:prezentul(?:ui)?\s+)?Cod(?:ul|ului)?\s+fiscal)",
    re.IGNORECASE,
)

# External act cue immediately following an article reference
EXTERNAL_CUE_RE = re.compile(
    r"^\s*(?:,\s*)?(?:din\s+|ale\s+|al\s+|a\s+)?"
    r"(?:Legea|Legii|Ordonanț|Ordonant|O\.?U\.?G\.?|O\.?G\.?|Hotărâr|Hotarar|H\.?G\.?|"
    r"Codul\s+(?:de\s+procedură|civil|penal|muncii|administrativ)|"
    r"Codului\s+(?:de\s+procedură|civil|penal|muncii|administrativ)|"
    r"Regulamentul|Directiv|Decizi|Ordinul|Ordinului|Normelor|Constituți|Tratatului|"
    r"Anexei|Anexa|Statutul|actului\s+normativ)",
    re.IGNORECASE,
)

# Matches internal references to articles and optional paragraphs in Romanian legal prose
# Examples: "art. 47", "art. 47 alin. (1)", "art. 18^1 alin. (2^1)", "articolul 51 alin. (4)"
INTERNAL_ART_REF_RE = re.compile(
    r"\b(?:art\.?|articolul|articolele)\s+(\d+)(?:\^(\d+))?"
    r"(?:\s*alin\.?\s*\((\d+)(?:\^(\d+))?\))?",
    re.IGNORECASE,
)

# Matches same-article paragraph references like "alin. (3)" not preceded by "art. N"
SAME_ART_ALN_REF_RE = re.compile(
    r"\balin\.?\s*\((\d+)(?:\^(\d+))?\)",
    re.IGNORECASE,
)

# External act citation extractor
EXTERNAL_ACT_RE = re.compile(
    r"\b(Legea|Ordonanța\s+de\s+urgență\s+a\s+Guvernului|Ordonanța\s+Guvernului|"
    r"Hotărârea\s+Guvernului|Directiva|Regulamentul)\s+(?:\([A-Z,\s]+\)\s+)?"
    r"nr\.?\s*(\d+(?:/\d{2,4})?)",
    re.IGNORECASE,
)

# Repeated consecutive words (Romanian legal typo detector, inspired by DVNS Testo.lean)
REPEATED_WORD_RE = re.compile(
    r"\b([a-zăâîșț]{2,})\s+\1\b",
    re.IGNORECASE,
)

# Impossible calendar dates in Romanian text
MONTHS_RO = {
    "ianuarie": (1, 31),
    "februarie": (2, 29),
    "martie": (3, 31),
    "aprilie": (4, 30),
    "mai": (5, 31),
    "iunie": (6, 30),
    "iulie": (7, 31),
    "august": (8, 31),
    "septembrie": (9, 30),
    "octombrie": (10, 31),
    "noiembrie": (11, 30),
    "decembrie": (12, 31),
}
DATE_TEXT_RE = re.compile(
    r"\b(\d{1,2})\s+(ianuarie|februarie|martie|aprilie|mai|iunie|iulie|august|septembrie|octombrie|noiembrie|decembrie)(?:\s+(\d{4}))?\b",
    re.IGNORECASE,
)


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


def sha256_hex(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def clean_ws(text: str) -> str:
    return normalize_v1(text)


def is_note_span(tag: Tag) -> bool:
    classes = tag.get("class") or []
    if "S_NTA" in classes or "S_NTA_PAR" in classes:
        return True
    style = (tag.get("style") or "").lower()
    if "color:blue" in style and "S_PAR" in classes:
        txt = clean_ws(tag.get_text(" ", strip=True))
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
            txt = clean_ws(sp.get_text(" ", strip=True))
            if not txt:
                continue
            m = NOTE_DATE_RE.search(txt)
            iso_date = f"{m.group(3)}-{m.group(2)}-{m.group(1)}" if m else ""
            notes.append({"date": iso_date, "text": txt})
    # Deduplicate while keeping order
    seen = set()
    uniq = []
    for n in notes:
        key = (n["date"], n["text"])
        if key not in seen:
            seen.add(key)
            uniq.append(n)
    return uniq


def extract_clean_text(node: Tag, skip_classes: set[str] | None = None) -> str:
    """Extract clean legislative text from a DOM subtree, omitting hidden _SHORT spans and amendment notes."""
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
    return clean_ws(" ".join(parts))


def parse_official_html(html_path: Path) -> dict[str, Any]:
    raw_bytes = html_path.read_bytes()
    raw_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    raw = raw_bytes.decode("utf-8", errors="replace")
    soup = BeautifulSoup(raw, "lxml")

    # Locate the main body container (avoid the left-hand TOC navigation!)
    body_root = soup.find("div", id="div_Formaconsolidata") or soup.find("span", class_="S_LGI") or soup

    # Build parent title/chapter/section lookup for each S_ART span
    articles: list[dict[str, Any]] = []
    titles_meta: list[dict[str, Any]] = []

    # Collect all titles first
    for ttl in body_root.find_all("span", class_="S_TTL"):
        ttl_t = ttl.find("span", class_="S_TTL_TTL", recursive=False)
        ttl_d = ttl.find("span", class_="S_TTL_DEN", recursive=False)
        if ttl_t:
            titles_meta.append(
                {
                    "id": ttl.get("id", ""),
                    "label": clean_ws(ttl_t.get_text(" ", strip=True)),
                    "name": clean_ws(ttl_d.get_text(" ", strip=True)) if ttl_d else "",
                }
            )

    seen_art_ids: set[str] = set()
    for art_span in body_root.find_all("span", class_="S_ART"):
        art_id = art_span.get("id", "")
        if art_id and art_id in seen_art_ids:
            continue
        if art_id:
            seen_art_ids.add(art_id)

        art_ttl = art_span.find("span", class_="S_ART_TTL", recursive=False)
        if not art_ttl:
            continue
        ttl_txt = clean_ws(art_ttl.get_text(" ", strip=True))
        m = ART_NUM_RE.search(ttl_txt)
        if not m:
            continue
        base_num = int(m.group(1))
        sup_num = int(m.group(2)) if m.group(2) else 0
        desig_str = format_desig(base_num, sup_num)
        desig_num = encode_desig(base_num, sup_num)

        # Find enclosing title, chapter, section
        parent_ttl = art_span.find_parent("span", class_="S_TTL")
        parent_cap = art_span.find_parent("span", class_="S_CAP")
        parent_sec = art_span.find_parent("span", class_="S_SEC")

        def get_label_den(p: Tag | None, cls_prefix: str) -> tuple[str, str]:
            if not p:
                return "", ""
            t = p.find("span", class_=f"{cls_prefix}_TTL", recursive=False)
            d = p.find("span", class_=f"{cls_prefix}_DEN", recursive=False)
            return (
                clean_ws(t.get_text(" ", strip=True)) if t else "",
                clean_ws(d.get_text(" ", strip=True)) if d else "",
            )

        title_label, title_name = get_label_den(parent_ttl, "S_TTL")
        cap_label, cap_name = get_label_den(parent_cap, "S_CAP")
        sec_label, sec_name = get_label_den(parent_sec, "S_SEC")

        art_bdy = art_span.find("span", class_="S_ART_BDY", recursive=False)
        heading = ""
        art_notes: list[dict[str, str]] = []
        paragraphs: list[dict[str, Any]] = []
        quarantined_note_paragraphs: list[dict[str, Any]] = []
        full_clean_text = ""

        if art_bdy:
            # First direct S_PAR (not blue note) is usually the article heading
            for child in art_bdy.children:
                if isinstance(child, Tag) and "S_PAR" in (child.get("class") or []) and not is_note_span(child):
                    txt = extract_clean_text(child)
                    if txt and not REPEALED_RE.match(txt):
                        heading = txt
                    break

            art_notes = extract_notes_from_node(art_bdy)
            full_clean_text = extract_clean_text(art_bdy)

            # Extract ONLY operative paragraphs (S_ALN not owned by an S_NTA editorial note!)
            for aln in art_bdy.find_all("span", class_="S_ALN"):
                aln_id = aln.get("id", "")
                aln_ttl = aln.find("span", class_="S_ALN_TTL", recursive=False)
                aln_bdy = aln.find("span", class_="S_ALN_BDY", recursive=False)
                if not aln_ttl or not aln_bdy:
                    continue
                aln_label = clean_ws(aln_ttl.get_text(" ", strip=True))
                am = ALN_NUM_RE.match(aln_label)
                if am:
                    p_base = int(am.group(1))
                    p_sup = int(am.group(2)) if am.group(2) else 0
                    p_desig_str = format_desig(p_base, p_sup)
                    p_desig_num = encode_desig(p_base, p_sup)
                else:
                    p_desig_str = aln_label.strip("()")
                    p_desig_num = 0

                parent_nta = aln.find_parent("span", class_="S_NTA")
                if parent_nta is not None:
                    quarantined_note_paragraphs.append(
                        {
                            "dom_id": aln_id,
                            "owner_note_id": parent_nta.get("id", ""),
                            "desig_str": p_desig_str,
                            "desig_num": p_desig_num,
                            "text": clean_ws(aln_bdy.get_text(" ", strip=True))[:400],
                        }
                    )
                    continue

                p_text = extract_clean_text(aln_bdy)
                p_notes = extract_notes_from_node(aln_bdy)
                p_repealed = bool(REPEALED_RE.match(p_text)) and len(p_text) < 80

                letters: list[dict[str, Any]] = []
                for lit in aln_bdy.find_all("span", class_="S_LIT"):
                    if lit.find_parent("span", class_="S_NTA") is not None:
                        continue
                    lit_ttl = lit.find("span", class_="S_LIT_TTL", recursive=False)
                    lit_bdy = lit.find("span", class_="S_LIT_BDY", recursive=False)
                    if not lit_ttl or not lit_bdy:
                        continue
                    l_lbl = clean_ws(lit_ttl.get_text(" ", strip=True)).rstrip(")")
                    l_text = extract_clean_text(lit_bdy)
                    l_repealed = bool(REPEALED_RE.match(l_text)) and len(l_text) < 80
                    letters.append(
                        {
                            "dom_id": lit.get("id", ""),
                            "letter": l_lbl,
                            "text": l_text,
                            "text_sha256": sha256_hex(l_text),
                            "repealed": l_repealed,
                        }
                    )

                paragraphs.append(
                    {
                        "dom_id": aln_id,
                        "desig_str": p_desig_str,
                        "desig_num": p_desig_num,
                        "text": p_text,
                        "text_sha256": sha256_hex(p_text),
                        "repealed": p_repealed,
                        "letters": letters,
                        "notes_count": len(p_notes),
                        "last_note_date": max((n["date"] for n in p_notes if n["date"]), default=""),
                    }
                )

        # Determine if whole article is repealed
        body_without_heading = full_clean_text
        if heading and body_without_heading.startswith(heading):
            body_without_heading = body_without_heading[len(heading) :].strip()

        art_repealed = False
        if REPEALED_RE.match(body_without_heading) and len(body_without_heading) < 80:
            art_repealed = True
        elif paragraphs and all(p["repealed"] for p in paragraphs):
            # Check if there is non-repealed text outside paragraphs
            art_repealed = True

        note_dates = sorted({n["date"] for n in art_notes if n["date"]})
        articles.append(
            {
                "desig_str": desig_str,
                "desig_num": desig_num,
                "base_num": base_num,
                "sup_num": sup_num,
                "dom_id": art_id,
                "title_label": title_label,
                "title_name": title_name,
                "chapter_label": cap_label,
                "chapter_name": cap_name,
                "section_label": sec_label,
                "section_name": sec_name,
                "heading": heading,
                "repealed": art_repealed,
                "numbered_paragraphs": len(paragraphs) > 0,
                "paragraphs": paragraphs,
                "quarantined_note_paragraphs": quarantined_note_paragraphs,
                "text": full_clean_text,
                "text_sha256": sha256_hex(full_clean_text),
                "notes_count": len(art_notes),
                "last_amended": note_dates[-1] if note_dates else "",
                "amendment_dates": note_dates,
            }
        )

    # Parser gate: check duplicate operative paragraph designations within every article
    dup_paras: list[dict[str, Any]] = []
    for a in articles:
        seen_p: set[int] = set()
        for p in a["paragraphs"]:
            if p["desig_num"] > 0 and p["desig_num"] in seen_p:
                dup_paras.append({"art": a["desig_str"], "para": p["desig_str"], "dom_id": p["dom_id"]})
            seen_p.add(p["desig_num"])

    return {
        "source": "legislatie.just.ro/Public/DetaliiDocument/171282",
        "snapshot_date": "2026-12-10",
        "raw_sha256": raw_sha256,
        "normalization": "normalize_v1",
        "parser_gate": {
            "duplicate_operative_paragraphs": dup_paras,
            "quarantined_note_paragraphs_total": sum(len(a["quarantined_note_paragraphs"]) for a in articles),
            "passed": len(dup_paras) == 0,
        },
        "titles": titles_meta,
        "articles": articles,
    }


def parse_lexifina_corpus(lex_dir: Path) -> dict[str, Any]:
    readme = (lex_dir / "README.md").read_text(encoding="utf-8")
    header_line = ""
    for line in readme.splitlines():
        if "versions, from" in line:
            header_line = line.strip()
            break

    # Parse change table from README.md
    changes_map: dict[str, dict[str, Any]] = {}
    for line in readme.splitlines():
        m = re.match(r"^\|\s*Art\.\s*([0-9^]+)\s*\|\s*\[([^\]]+)\]\([^\)]+\)\s*\|\s*(\d+)\s*\|\s*([0-9-]*)\s*\|", line)
        if m:
            changes_map[m.group(1)] = {
                "file": m.group(2),
                "changes": int(m.group(3)),
                "last_changed": m.group(4),
            }

    articles: dict[str, dict[str, Any]] = {}
    for md in sorted(lex_dir.glob("art-*.md")):
        txt = md.read_text(encoding="utf-8")
        first = txt.splitlines()[0] if txt else ""
        m = ART_NUM_RE.search(first)
        if not m:
            continue
        desig = format_desig(int(m.group(1)), int(m.group(2)) if m.group(2) else 0)
        articles[desig] = {
            "file": md.name,
            "length": len(txt),
            "changes": changes_map.get(desig, {}).get("changes", 0),
            "last_changed": changes_map.get(desig, {}).get("last_changed", ""),
        }

    return {
        "source": "github.com/lexifina/romania-law (lege/2015/227)",
        "header": header_line,
        "article_count": len(articles),
        "articles": articles,
    }


def load_eliminated_dom_ids(manifest_path: Path) -> set[str]:
    """Load DOM IDs of never-operative eliminated paragraphs (e.g., Art. 45(24)) from provenance/manifest.jsonl."""
    eliminated: set[str] = set()
    if not manifest_path.is_file():
        return eliminated
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        rec = json.loads(line)
        if rec.get("kind") == "paragraph" and (
            bool(rec.get("eliminated", False)) or rec.get("legal_status") == "eliminated"
        ):
            dom_id = rec.get("dom_id")
            if dom_id:
                eliminated.add(dom_id)
    return eliminated


def analyze_structure(
    official: dict[str, Any],
    lexifina: dict[str, Any],
    eliminated_dom_ids: set[str] | None = None,
) -> dict[str, Any]:
    articles = official["articles"]
    elim_ids = eliminated_dom_ids if eliminated_dom_ids is not None else load_eliminated_dom_ids(MANIFEST_JSONL)

    def is_para_eliminated(p: dict[str, Any]) -> bool:
        if p["repealed"]:
            return False
        if p.get("dom_id") in elim_ids:
            return True
        return bool(ELIMINATED_RE.match(p.get("text", "")))

    art_by_num: dict[int, dict[str, Any]] = {}
    duplicate_art_nums: list[str] = []

    for a in articles:
        if a["desig_num"] in art_by_num:
            duplicate_art_nums.append(a["desig_str"])
        else:
            art_by_num[a["desig_num"]] = a

    # Build paragraph maps for each article
    para_map: dict[int, dict[int, dict[str, Any]]] = {}
    for num, a in art_by_num.items():
        para_map[num] = {p["desig_num"]: p for p in a["paragraphs"] if p["desig_num"] > 0}

    # Scan active text for internal cross-references, external citations, typos, impossible dates
    internal_refs: list[dict[str, Any]] = []
    faults_repealed_art: list[dict[str, Any]] = []
    faults_missing_art: list[dict[str, Any]] = []
    faults_repealed_para: list[dict[str, Any]] = []
    faults_missing_para: list[dict[str, Any]] = []
    repeated_words: list[dict[str, Any]] = []
    impossible_dates: list[dict[str, Any]] = []
    external_acts: Counter[str] = Counter()

    def scan_text_unit(src_art: dict[str, Any], src_para: str, text: str) -> None:
        # 1. External acts
        for em in EXTERNAL_ACT_RE.finditer(text):
            kind = re.sub(r"\s+", " ", em.group(1)).strip()
            external_acts[f"{kind} nr. {em.group(2)}"] += 1

        # 2. Internal article/paragraph cross-references
        for rm in INTERNAL_ART_REF_RE.finditer(text):
            # Look ahead right after match (up to 120 chars) for external act cue!
            after = text[rm.end() : rm.end() + 120]
            # Strip trailing "lit. x)", "pct. y", "și z" before checking external cue
            after_stripped = re.sub(
                r"^(?:\s*(?:lit\.?\s*[a-z](?:\^\d+)?\)?|pct\.?\s*\d+(?:\^\d+)?|teza\s+\w+|și\s+alin\.?\s*\(\d+(?:\^\d+)?\)|,\s*|\s*și\s+\d+(?:\^\d+)?))+",
                "",
                after,
                flags=re.IGNORECASE,
            )
            if EXTERNAL_CUE_RE.match(after_stripped) and not SELF_ACT_RE.match(after_stripped):
                continue

            # Also check if preceded by "modificarea", "abrogarea", "completarea" of an external act
            before = text[max(0, rm.start() - 80) : rm.start()]
            if re.search(r"(?:Directivei|Regulamentului|Legii\s+nr|O\.?U\.?G\.?\s*nr|Codului\s+(?:de\s+procedură|civil|penal|muncii))\s*$", before, re.IGNORECASE):
                continue

            t_base = int(rm.group(1))
            t_sup = int(rm.group(2)) if rm.group(2) else 0
            t_art_num = encode_desig(t_base, t_sup)
            t_art_str = format_desig(t_base, t_sup)

            p_base = int(rm.group(3)) if rm.group(3) else 0
            p_sup = int(rm.group(4)) if rm.group(4) else 0
            t_para_num = encode_desig(p_base, p_sup) if p_base else 0
            t_para_str = format_desig(p_base, p_sup) if p_base else ""

            snippet = text[max(0, rm.start() - 45) : min(len(text), rm.end() + 65)]
            ref_rec = {
                "src_art": src_art["desig_str"],
                "src_art_num": src_art["desig_num"],
                "src_para": src_para,
                "src_title": src_art["title_label"],
                "target_art": t_art_str,
                "target_art_num": t_art_num,
                "target_para": t_para_str,
                "target_para_num": t_para_num,
                "snippet": snippet,
            }

            # Evaluate outcome (mirrors DvnsLean/Model.lean!)
            target = art_by_num.get(t_art_num)
            if target is None:
                # Filter obvious non-Fiscal-Code numbers (> 600) or external mentions further right
                if t_base <= 550 and not re.search(r"\bdin\s+(?:Legea|Ordonanța|Hotărârea|Codul|Directiva|Regulamentul)", after[:100], re.IGNORECASE):
                    ref_rec["outcome"] = "target_article_missing"
                    faults_missing_art.append(ref_rec)
                else:
                    continue
            elif target["repealed"]:
                if not re.search(r"\bdin\s+(?:Legea|Ordonanța|Hotărârea|Codul|Directiva|Regulamentul)", after[:100], re.IGNORECASE):
                    ref_rec["outcome"] = "target_article_repealed"
                    faults_repealed_art.append(ref_rec)
                else:
                    continue
            elif t_para_num > 0 and target["numbered_paragraphs"]:
                t_para_obj = para_map[t_art_num].get(t_para_num)
                if t_para_obj is None:
                    if not re.search(r"\bdin\s+(?:Legea|Ordonanța|Hotărârea|Codul|Directiva|Regulamentul)", after[:100], re.IGNORECASE):
                        ref_rec["outcome"] = "target_paragraph_missing"
                        faults_missing_para.append(ref_rec)
                    else:
                        continue
                elif t_para_obj["repealed"]:
                    if not re.search(r"\bdin\s+(?:Legea|Ordonanța|Hotărârea|Codul|Directiva|Regulamentul)", after[:100], re.IGNORECASE):
                        ref_rec["outcome"] = "target_paragraph_repealed"
                        faults_repealed_para.append(ref_rec)
                    else:
                        continue
                else:
                    ref_rec["outcome"] = "ok"
            else:
                ref_rec["outcome"] = "ok"

            internal_refs.append(ref_rec)

        # 2b. Same-article paragraph cross-references (e.g. "potrivit alin. (2^2)")
        if src_art["numbered_paragraphs"]:
            src_pmap = para_map.get(src_art["desig_num"], {})
            for sm in SAME_ART_ALN_REF_RE.finditer(text):
                before = text[max(0, sm.start() - 45) : sm.start()]
                if re.search(r"\b(?:art\.?|articolul)\s+\d+(?:\^\d+)?\s*(?:,\s*)?$", before, re.IGNORECASE):
                    continue
                if re.search(r"\b(?:art\.?|articolul)\s+\d+", before[-35:], re.IGNORECASE):
                    continue
                after = text[sm.end() : sm.end() + 70]
                if re.match(r"^\s*(?:lit\.?\s*[a-z](?:\^\d+)?\)?\s*)?(?:pct\.?\s*\d+\s*)?din\s+", after, re.IGNORECASE):
                    continue
                p_base = int(sm.group(1))
                p_sup = int(sm.group(2)) if sm.group(2) else 0
                t_para_num = encode_desig(p_base, p_sup)
                t_para_str = format_desig(p_base, p_sup)
                snippet = text[max(0, sm.start() - 40) : min(len(text), sm.end() + 60)]
                t_para_obj = src_pmap.get(t_para_num)
                ref_rec = {
                    "src_art": src_art["desig_str"],
                    "src_art_num": src_art["desig_num"],
                    "src_para": src_para,
                    "src_title": src_art["title_label"],
                    "target_art": src_art["desig_str"],
                    "target_art_num": src_art["desig_num"],
                    "target_para": t_para_str,
                    "target_para_num": t_para_num,
                    "same_article": True,
                    "snippet": snippet,
                }
                if t_para_obj is None:
                    ref_rec["outcome"] = "target_paragraph_missing"
                    faults_missing_para.append(ref_rec)
                elif t_para_obj["repealed"]:
                    ref_rec["outcome"] = "target_paragraph_repealed"
                    faults_repealed_para.append(ref_rec)
                else:
                    ref_rec["outcome"] = "ok"
                internal_refs.append(ref_rec)

        # 3. Repeated consecutive words
        for wm in REPEATED_WORD_RE.finditer(text):
            word = wm.group(1).lower()
            if word in {"ii", "iii", "iv", "vi", "vii", "ix", "xi"}:
                continue
            repeated_words.append(
                {
                    "src_art": src_art["desig_str"],
                    "src_para": src_para,
                    "word": word,
                    "snippet": text[max(0, wm.start() - 35) : min(len(text), wm.end() + 35)],
                }
            )

        # 4. Impossible calendar dates
        for dm in DATE_TEXT_RE.finditer(text):
            day = int(dm.group(1))
            month_name = dm.group(2).lower()
            year = int(dm.group(3)) if dm.group(3) else None
            m_num, max_day = MONTHS_RO[month_name]
            invalid = False
            if day < 1 or day > max_day:
                invalid = True
            elif m_num == 2 and day == 29 and year is not None:
                is_leap = (year % 4 == 0 and year % 100 != 0) or (year % 400 == 0)
                if not is_leap:
                    invalid = True
            if invalid:
                impossible_dates.append(
                    {
                        "src_art": src_art["desig_str"],
                        "src_para": src_para,
                        "date_text": dm.group(0),
                        "snippet": text[max(0, dm.start() - 35) : min(len(text), dm.end() + 35)],
                    }
                )

    for a in articles:
        if a["repealed"]:
            continue
        if a["paragraphs"]:
            for p in a["paragraphs"]:
                if p["repealed"] or is_para_eliminated(p):
                    continue
                scan_text_unit(a, p["desig_str"], p["text"])
        else:
            scan_text_unit(a, "", a["text"])

    # Title-level aggregation
    by_title: dict[str, dict[str, Any]] = {}
    for a in articles:
        tl = a["title_label"] or "Dispoziții generale / Neclasificat"
        if tl not in by_title:
            by_title[tl] = {
                "title_label": tl,
                "title_name": a["title_name"],
                "articles_total": 0,
                "articles_active": 0,
                "articles_repealed": 0,
                "paragraphs_total": 0,
                "paragraphs_active": 0,
                "paragraphs_repealed": 0,
                "paragraphs_eliminated": 0,
                "amendment_notes": 0,
                "superscript_articles": 0,
            }
        rec = by_title[tl]
        rec["articles_total"] += 1
        if a["repealed"]:
            rec["articles_repealed"] += 1
        else:
            rec["articles_active"] += 1
        if a["sup_num"] > 0:
            rec["superscript_articles"] += 1
        rec["paragraphs_total"] += len(a["paragraphs"])
        rec["paragraphs_active"] += sum(1 for p in a["paragraphs"] if not p["repealed"] and not is_para_eliminated(p))
        rec["paragraphs_repealed"] += sum(1 for p in a["paragraphs"] if p["repealed"])
        rec["paragraphs_eliminated"] += sum(1 for p in a["paragraphs"] if is_para_eliminated(p))
        rec["amendment_notes"] += a["notes_count"]

    # Cross-source freshness diff (official vs lexifina)
    official_set = {a["desig_str"] for a in articles}
    lexifina_set = set(lexifina["articles"].keys())
    only_in_official = sorted(official_set - lexifina_set)
    only_in_lexifina = sorted(lexifina_set - official_set)
    amended_after_lexifina = sorted(
        [
            {
                "art": a["desig_str"],
                "title": a["title_label"],
                "heading": a["heading"],
                "official_last_amended": a["last_amended"],
                "lexifina_last_changed": lexifina["articles"].get(a["desig_str"], {}).get("last_changed", ""),
            }
            for a in articles
            if a["last_amended"] > "2026-08-08"
        ],
        key=lambda x: x["official_last_amended"],
        reverse=True,
    )

    # Top churn hotspots
    churn_hotspots = sorted(
        [
            {
                "art": a["desig_str"],
                "title": a["title_label"],
                "heading": a["heading"],
                "notes_count": a["notes_count"],
                "lexifina_versions": lexifina["articles"].get(a["desig_str"], {}).get("changes", 0),
                "last_amended": a["last_amended"],
                "paragraphs": len(a["paragraphs"]),
            }
            for a in articles
        ],
        key=lambda x: x["notes_count"],
        reverse=True,
    )[:20]

    # Numbering jumps
    base_nums_sorted = sorted({a["base_num"] for a in articles})
    numbering_gaps = [
        (base_nums_sorted[i], base_nums_sorted[i + 1])
        for i in range(len(base_nums_sorted) - 1)
        if base_nums_sorted[i + 1] > base_nums_sorted[i] + 1
    ]

    all_dates = sorted({d for a in articles for d in a["amendment_dates"]})
    notes_by_year = Counter(d[:4] for a in articles for d in a["amendment_dates"])

    return {
        "totals": {
            "articles_total": len(articles),
            "articles_active": sum(1 for a in articles if not a["repealed"]),
            "articles_repealed": sum(1 for a in articles if a["repealed"]),
            "superscript_articles": sum(1 for a in articles if a["sup_num"] > 0),
            "paragraphs_total": sum(len(a["paragraphs"]) for a in articles),
            "paragraphs_active": sum(1 for a in articles for p in a["paragraphs"] if not p["repealed"] and not is_para_eliminated(p)),
            "paragraphs_repealed": sum(1 for a in articles for p in a["paragraphs"] if p["repealed"]),
            "paragraphs_eliminated": sum(1 for a in articles for p in a["paragraphs"] if is_para_eliminated(p)),
            "total_amendment_notes": sum(a["notes_count"] for a in articles),
            "distinct_amendment_dates": len(all_dates),
            "earliest_amendment_date": all_dates[0] if all_dates else "",
            "latest_amendment_date": all_dates[-1] if all_dates else "",
            "internal_refs_scanned": len(internal_refs),
            "internal_refs_ok": sum(1 for r in internal_refs if r["outcome"] == "ok"),
            "candidate_faults_repealed_article": len(faults_repealed_art),
            "candidate_faults_missing_article": len(faults_missing_art),
            "candidate_faults_repealed_paragraph": len(faults_repealed_para),
            "candidate_faults_missing_paragraph": len(faults_missing_para),
            "repeated_words": len(repeated_words),
            "impossible_dates": len(impossible_dates),
            "duplicate_article_numbers": len(duplicate_art_nums),
            "numbering_gaps": len(numbering_gaps),
        },
        "notes_by_year": dict(sorted(notes_by_year.items())),
        "by_title": list(by_title.values()),
        "cross_source_diff": {
            "official_articles": len(official_set),
            "lexifina_articles": len(lexifina_set),
            "lexifina_latest_date": "2026-08-08",
            "official_latest_date": all_dates[-1] if all_dates else "",
            "only_in_official": only_in_official,
            "only_in_lexifina": only_in_lexifina,
            "amended_after_lexifina_count": len(amended_after_lexifina),
            "amended_after_lexifina": amended_after_lexifina[:30],
        },
        "churn_hotspots": churn_hotspots,
        "top_external_acts": external_acts.most_common(25),
        "duplicate_article_numbers": duplicate_art_nums,
        "numbering_gaps": numbering_gaps,
        "candidate_faults": {
            "repealed_article": faults_repealed_art,
            "missing_article": faults_missing_art,
            "repealed_paragraph": faults_repealed_para,
            "missing_paragraph": faults_missing_para,
            "repeated_words": repeated_words,
            "impossible_dates": impossible_dates,
        },
        "internal_refs_sample_count": len(internal_refs),
    }


def export_key_regimes(official: dict[str, Any], out_path: Path) -> None:
    key_arts = [
        "13", "16", "18^1", "19", "43",
        "47", "48", "51", "52", "53",
        "64", "67", "68", "97",
        "137", "138", "148", "151", "155", "156", "170", "174",
        "291", "310",
    ]
    by_str = {a["desig_str"]: a for a in official["articles"]}
    lines = [
        "# Key Romanian Fiscal Code Regimes (Legea 227/2015 — Official Consolidated Snapshot 2026-12-10)",
        "",
        "Source: `legislatie.just.ro/Public/DetaliiDocument/171282` (clean legislative text, amendment notes stripped).",
        "",
    ]
    for k in key_arts:
        a = by_str.get(k)
        if not a:
            continue
        lines.append(f"## Art. {a['desig_str']} — {a['heading']} ({a['title_label']}, last amended: {a['last_amended'] or 'original'})")
        lines.append("")
        if a["repealed"]:
            lines.append("*[ABROGAT]*")
        elif a["paragraphs"]:
            for p in a["paragraphs"]:
                if p["repealed"]:
                    lines.append(f"- ({p['desig_str']}) *[Abrogat]*")
                else:
                    # Truncate super-long paragraphs only if > 2500 chars to keep brief crisp
                    pt = p["text"]
                    if len(pt) > 2500:
                        pt = pt[:2500] + " [... truncated for brief; full text in fiscal_code_official.json]"
                    lines.append(f"- ({p['desig_str']}) {pt}")
        else:
            lines.append(a["text"][:2500])
        lines.append("")
    out_path.write_text("\n".join(lines), encoding="utf-8")


def export_summary_md(analysis: dict[str, Any], out_path: Path) -> None:
    t = analysis["totals"]
    diff = analysis["cross_source_diff"]
    lines = [
        "# Romanian Fiscal Code (Legea nr. 227/2015) — Processed Corpus Summary",
        "",
        "## 1. Corpus Scale & Freshness",
        f"- **Official live source**: `legislatie.just.ro/Public/DetaliiDocument/171282` (fetched 2026-12-10, latest amendment date in DOM: **{t['latest_amendment_date']}**)",
        f"- **Secondary Git corpus**: `github.com/lexifina/romania-law` (`lege/2015/227`, 149 historical versions up to **{diff['lexifina_latest_date']}**)",
        f"- **Articles**: **{t['articles_total']}** total (**{t['articles_active']}** active, **{t['articles_repealed']}** repealed, **{t['superscript_articles']}** inserted superscript articles like `18^1`, `25^1`, `54^1`)",
        f"- **Paragraphs (Alineate)**: **{t['paragraphs_total']}** total (**{t['paragraphs_active']}** active, **{t['paragraphs_repealed']}** repealed, **{t['paragraphs_eliminated']}** eliminated)",
        f"- **Amendment churn**: **{t['total_amendment_notes']}** legislative modification notes across **{t['distinct_amendment_dates']}** distinct effective dates ({t['earliest_amendment_date']} to {t['latest_amendment_date']})",
        f"- **Cross-source freshness drift**: `{diff['only_in_official']}` present in live official Portalul Legislativ but missing from Lexifina; **{diff['amended_after_lexifina_count']}** articles amended after Lexifina's {diff['lexifina_latest_date']} snapshot.",
        "",
        "## 2. Title Breakdown",
        "",
        "| Title | Name | Active Arts | Repealed Arts | Superscript | Active Paras | Eliminated Paras | Amendment Notes |",
        "|---|---|---:|---:|---:|---:|---:|---:|",
    ]
    for row in analysis["by_title"]:
        lines.append(
            f"| {row['title_label']} | {row['title_name'][:60]} | {row['articles_active']} | {row['articles_repealed']} | {row['superscript_articles']} | {row['paragraphs_active']} | {row['paragraphs_eliminated']} | {row['amendment_notes']} |"
        )

    lines += [
        "",
        "## 3. Automated Structural Scan (Level 1 — DVNS-Style Pre-Check)",
        f"- Internal cross-references scanned in active provisions: **{t['internal_refs_scanned']}** ({t['internal_refs_ok']} resolved OK)",
        f"- Candidate references to **repealed articles**: **{t['candidate_faults_repealed_article']}**",
        f"- Candidate references to **repealed paragraphs**: **{t['candidate_faults_repealed_paragraph']}**",
        f"- Candidate references to **missing articles**: **{t['candidate_faults_missing_article']}**",
        f"- Candidate references to **missing paragraphs**: **{t['candidate_faults_missing_paragraph']}**",
        f"- Repeated consecutive words in active text: **{t['repeated_words']}**",
        f"- Impossible calendar dates: **{t['impossible_dates']}**",
        "",
        "## 4. Top 12 Amendment Churn Hotspots",
        "",
        "| Article | Title | Heading | Notes | Last Amended |",
        "|---|---|---|---:|---|",
    ]
    for h in analysis["churn_hotspots"][:12]:
        lines.append(f"| Art. {h['art']} | {h['title']} | {h['heading'][:55]} | {h['notes_count']} | {h['last_amended']} |")

    lines += [
        "",
        "## 5. Sample Candidate Structural Faults (to manually audit & prove in Lean 4)",
        "",
    ]
    for cat_key, label in [
        ("repealed_article", "References to Repealed Articles"),
        ("repealed_paragraph", "References to Repealed Paragraphs"),
        ("missing_article", "References to Missing Articles"),
        ("repeated_words", "Repeated Words"),
    ]:
        items = analysis["candidate_faults"][cat_key]
        lines.append(f"### {label} ({len(items)} candidates, showing first 10)")
        for it in items[:10]:
            if cat_key == "repeated_words":
                lines.append(f"- Art. {it['src_art']} alin. ({it['src_para']}): repeated `{it['word']}` — `...{it['snippet']}...`")
            else:
                tp = f" alin. ({it['target_para']})" if it.get("target_para") else ""
                lines.append(
                    f"- Art. {it['src_art']} alin. ({it['src_para']}) -> Art. {it['target_art']}{tp}: `...{it['snippet']}...`"
                )
        lines.append("")

    out_path.write_text("\n".join(lines), encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Parse official Romanian Fiscal Code HTML and generate structural analysis / corpus summary."
    )
    parser.add_argument(
        "--summary-only",
        action="store_true",
        help="Regenerate ONLY data/processed/corpus_summary.md from existing parsed JSONs without rewriting fiscal_code_official.json.",
    )
    args = parser.parse_args()

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    if args.summary_only:
        official = json.loads((OUT_DIR / "fiscal_code_official.json").read_text(encoding="utf-8"))
        lexifina = json.loads((OUT_DIR / "fiscal_code_lexifina.json").read_text(encoding="utf-8"))
        analysis = analyze_structure(official, lexifina)
        export_summary_md(analysis, OUT_DIR / "corpus_summary.md")
    else:
        print("Parsing official legislatie.just.ro HTML...")
        official = parse_official_html(RAW_HTML)
        print(f"  Parsed {len(official['articles'])} articles.")

        print("Parsing lexifina/romania-law snapshot...")
        lexifina = parse_lexifina_corpus(LEXIFINA_DIR)
        print(f"  Parsed {lexifina['article_count']} articles.")

        print("Running structural & cross-source analysis...")
        analysis = analyze_structure(official, lexifina)

        (OUT_DIR / "fiscal_code_official.json").write_text(
            json.dumps(official, ensure_ascii=False, indent=2), encoding="utf-8"
        )
        (OUT_DIR / "fiscal_code_lexifina.json").write_text(
            json.dumps(lexifina, ensure_ascii=False, indent=2), encoding="utf-8"
        )
        (OUT_DIR / "structural_analysis.json").write_text(
            json.dumps(analysis, ensure_ascii=False, indent=2), encoding="utf-8"
        )
        export_summary_md(analysis, OUT_DIR / "corpus_summary.md")
        export_key_regimes(official, OUT_DIR / "key_regimes_2026.md")

    print("Summary totals:")
    print(json.dumps(analysis["totals"], indent=2))
    print("Cross-source diff:")
    print(
        json.dumps(
            {
                k: v
                for k, v in analysis["cross_source_diff"].items()
                if k != "amended_after_lexifina"
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
