# ABOUTME: Builds a searchable text and section index for the archived official acts used by chat.
# ABOUTME: Verifies the pinned input bytes and retains separate digests for source files and displayed texts.

from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import re
from datetime import date, datetime
from urllib.parse import urljoin
from pathlib import Path
from typing import Any

from lxml import html
from pypdf import PdfReader

from scripts.fetch_portal_act import acts
from app.backend.law_sources import PROCESSED_DIR, RELATED_ACTS, ROOT, display_headings, related_acts

OUTPUT = PROCESSED_DIR / "law_texts"


def _clean(text: str) -> str:
    return " ".join(text.split())


def _published_on(gazette: str) -> str:
    # Date format of the Portal S_PUB_BDY field and the batch's official_gazette register.
    months = "ianuarie februarie martie aprilie mai iunie iulie august septembrie octombrie noiembrie decembrie".split()
    _, day, month, year = gazette.rsplit(" ", 3)
    return date(int(year), months.index(month) + 1, int(day)).isoformat()


def _portal_sections(data: bytes, url: str) -> tuple[dict[str, dict], dict]:
    doc = html.fromstring(data.decode("utf-8")).get_element_by_id("div_Formaconsolidata")
    publication = doc.xpath('.//span[@class="S_PUB_BDY"]')[0]
    meta = {"published_on": _published_on(_clean(publication.text_content()))}
    selected = doc.xpath('//a[contains(@style,"color:red") and contains(@title,"Consolidarea")]/@title')
    if selected:
        (title,) = selected
        meta["consolidated_as_of"] = datetime.strptime(title, "Consolidarea din %d.%m.%Y").date().isoformat()
    figures = ROOT / "data/raw/related/figures"
    image_digests = json.loads((figures / "index.json").read_text())
    image_sections = {}
    for node in doc.xpath('.//*[@class="TAG_COLLAPSED" or contains(@class, "_SHORT") or @id="fisaact"]'):
        node.drop_tree()
    # Quoted amendments are part of the amending article. They must not acquire its act's namespace.
    provisions = set(
        doc.xpath(
            './/span[(@class="S_ART" or @class="S_ANX") and not(ancestor::span['
            '@class="S_CIT" or @class="S_NTA" or @class="S_ART" or @class="S_ANX"])]'
        )
    )
    sections = {}
    surrounding: list[str] = []

    def flush() -> None:
        text = _clean(" ".join(surrounding))
        if text:
            sections[f"_context_{len(sections)}"] = {"text": text}
        surrounding.clear()

    def visit(node: html.HtmlElement) -> None:
        if node in provisions:
            flush()
            kind = node.get("class")
            title = node.find(f'./span[@class="{kind}_TTL"]').text_content().strip()
            if kind == "S_ANX":
                key = "annex_" + ("1" if title == "ANEXĂ" else title.removeprefix("Anexa nr. "))
            elif title == "ARTICOL UNIC":
                key = "UNIC"
            else:
                key = title.removeprefix("Articolul ").replace(".", "")
            if key in sections or not re.fullmatch(r"(?:annex_)?[0-9IVXLCDM^]+|UNIC", key):
                raise ValueError(f"Check portal designation {title!r}, {node.get('id')}")
            text = _clean(" ".join(node.itertext()))
            row: dict[str, Any] = {"text": text}
            body = node.find(f'./span[@class="{kind}_BDY"]')
            if kind == "S_ART" and body is not None:
                paragraphs = {}
                pos = 0
                for part in body.findall('./span[@class="S_ALN"]'):
                    number = part.find('./span[@class="S_ALN_TTL"]').text_content().strip().strip("()")
                    value = _clean(" ".join(part.find('./span[@class="S_ALN_BDY"]').itertext()))
                    if number and value:
                        offset = text.index(value, pos)
                        pos = offset + len(value)
                        if number in paragraphs:
                            raise ValueError(f"Duplicate paragraph {key}({number})")
                        paragraphs[number] = [offset, pos]
                if paragraphs:
                    row["paragraphs"] = paragraphs
            for img in node.xpath(".//img"):
                image_sections[img] = key
            sections[key] = row
            return
        if not isinstance(node.tag, str):
            return
        if node.text:
            surrounding.append(node.text)
        for child in node:
            visit(child)
            if child.tail:
                surrounding.append(child.tail)

    visit(doc)
    flush()
    images = []
    for img in doc.xpath(".//img"):
        # Editorial notes can reproduce historical forms. Keep those with the document overview.
        section = image_sections.get(img, "overview")
        if section == "overview" and not img.xpath('ancestor::span[@class="S_NTA"]'):
            raise ValueError(f"Review unassigned image for {url}")
        image_url = urljoin(url, img.get("src"))
        filename = image_url.rsplit("/", 1)[1]
        digest = image_digests[filename]
        if hashlib.sha256((figures / filename).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unverified image {image_url}")
        images.append({"section": section, "source_url": image_url, "raw_sha256": digest})
    if images:
        meta["source_images"] = images
        meta["coverage"] = "text_only"
    return sections, meta


def _roman(number: int) -> str:
    text = ""
    for value, letters in ((50, "L"), (40, "XL"), (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")):
        text += letters * (number // value)
        number %= value
    return text


def _service_sections(data: bytes, url: str) -> tuple[dict[str, dict], dict]:
    """The articles and annexes of one act in an answer of the portal's web service."""
    (act,) = (act for act in acts(data) if act["LinkHtml"].rsplit("/", 1)[-1] == url.rsplit("/", 1)[-1])
    text = act["Text"]
    gazette = re.search(r"MONITORUL OFICIAL\s+(nr\. [\d.]+(?: bis)? din \d+ \w+ \d{4})", text)
    meta = {"published_on": _published_on(_clean(gazette[1]))}
    # The service puts a plus sign on the line above each heading.
    mark = r"^\s*\xa0\+\xa0\n\s*"
    headings = [(m[1], m.start()) for m in re.finditer(mark + r"Articolul (\d+|[IVXL]+)\s", text, re.M)]
    annexes = [(f"annex_{m[1]}", m.start()) for m in re.finditer(mark + r"Anexa nr\. (\d+)\s", text, re.M)]
    label = str if headings and headings[0][0].isdigit() else _roman
    # An act that amends others quotes their articles under the same kind of heading. Its own articles count up from 1.
    starts = [("_context_0", 0)]
    for number, start in headings:
        if number == label(len(starts)):
            starts.append((number, start))
        elif number == starts[-1][0]:
            raise ValueError(f"Review which article {number} belongs to {url}")
    starts += [annex for annex in annexes if annex[1] > starts[-1][1]]
    if len({key for key, _ in starts}) != len(starts):
        raise ValueError(f"Review the annexes of {url}")
    ends = [start for _, start in starts[1:]] + [len(text)]
    return {key: {"text": _clean(re.sub(r"\xa0(?:\+|\.\.\.)\xa0", " ", text[start:end]))}
            for (key, start), end in zip(starts, ends)}, meta


def _sections(act_id: str, data: bytes, url: str, act: dict) -> tuple[dict[str, dict], dict]:
    if data.startswith(b"%PDF"):
        pages = PdfReader(io.BytesIO(data)).pages
        sections = {f"page_{n}": {"text": page.extract_text().strip()} for n, page in enumerate(pages, 1)}
        meta = {}
        if act.get("published_on"):
            meta["published_on"] = act["published_on"]
        elif act.get("official_gazette") and not act_id.startswith("mf_tabel"):
            meta["published_on"] = _published_on(act["official_gazette"])
        images = []
        for n, page in enumerate(pages, 1):
            # Some PDFs share an image resource dictionary across all pages. Label only actual draws.
            if not len(page.images):
                continue
            for params, op in page.get_contents().operations:
                if op != b"Do" or params[0] not in page.images.keys():
                    continue
                image = page["/Resources"]["/XObject"][params[0]]
                if image["/Filter"] != "/DCTDecode":
                    raise ValueError(f"Review embedded image type for {url}")
                images.append(
                    {
                        "section": f"page_{n}",
                        "source_url": f"{url}#page={n}",
                        "raw_sha256": hashlib.sha256(image.get_data()).hexdigest(),
                    }
                )
        if images:
            meta["coverage"] = "text_only"
            meta["source_images"] = images
        return sections, meta
    if act_id == "mf_regim_accize_2026":
        # The ministry publishes the notices in Liferay portlets alongside unrelated dynamic registers.
        page = html.fromstring(data.decode("utf-8"))
        sections = {}
        for ident in ("16938091", "13455985", "326506", "230534", "217160"):
            (node,) = page.xpath(f'//div[@data-analytics-asset-id="{ident}"]')
            sections[f"notice_{ident}"] = {"text": _clean(" ".join(node.itertext()))}
        return sections, {"coverage": "text_only"}
    if data.lstrip().startswith(b"<s:Envelope"):
        return _service_sections(data, url)
    return _portal_sections(data, url)


def _capture(act_id: str, act: dict) -> dict:
    src = act.get("source", act)
    raw = Path(src["raw_path"])
    # Earlier manifests use absolute paths from the machine that collected the documents.
    path = ROOT / "data/raw" / Path(*raw.parts[raw.parts.index("raw") + 1 :])
    data = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    if hashlib.sha256(data).hexdigest() != src["raw_sha256"]:
        raise ValueError(f"Review changed capture {path}")
    url = src.get("source_url") or src["url"]
    sections, meta = _sections(act_id, data, url, act)
    if src.get("fetched_at_utc"):
        meta["captured_on"] = datetime.fromisoformat(src["fetched_at_utc"]).date().isoformat()
    if not sections or any(not item["text"] for item in sections.values()):
        raise ValueError(f"Empty or unreadable section in {act_id}")
    return {
        "source_url": url,
        "raw_sha256": src["raw_sha256"],
        "coverage": "full_text",
        **meta,
        "sections": sections,
    }


def build(act_id: str, act: dict) -> dict:
    document = _capture(act_id, act)
    sections = document["sections"]
    for key in act.get("repealed_articles", ()):
        if key not in sections:
            raise ValueError(f"Unknown repealed provision {act_id}:{key}")
    for key, link in act.get("linked_annexes", {}).items():
        target = link.get("act_id")
        annex = related_acts()[target] if target else link
        linked = _capture(target or act_id, annex)
        body = "\n\n".join(part["text"] for part in linked.pop("sections").values())
        if linked.get("source_images"):
            document.setdefault("source_images", []).extend(linked["source_images"])
        sections[key]["text"] += "\n\n" + body
        sections[key]["source"] = linked
        if linked["coverage"] == "text_only":
            document["coverage"] = "text_only"
    text = "\n\n".join(s["text"] for s in sections.values())
    document["text_sha256"] = hashlib.sha256(text.encode()).hexdigest()
    return document


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare generated law texts to the committed index")
    args = parser.parse_args()
    acts = related_acts()
    for act_id, articles in display_headings()["articles"].items():
        for key, labels in articles.items():
            if not labels.get("en") or not labels.get("ro"):
                raise ValueError(f"Missing bilingual heading for {act_id}:{key}")
    headings = display_headings()["acts"]
    if acts.keys() != headings.keys():
        raise ValueError(f"Missing act or bilingual heading for {acts.keys() ^ headings.keys()}")
    if not args.check:
        OUTPUT.mkdir(exist_ok=True)
    for act_id in sorted(RELATED_ACTS.values()):
        act = acts[act_id]
        # A portal heading identifies the act and date, but omits the subject of the act.
        heading_ro = headings[act_id].get("heading_ro")
        if not act.get("portal_heading"):
            heading_ro = heading_ro or act.get("title") or act.get("label") or act.get("citation")
        if not all(
            (
                headings[act_id]["label_en"],
                headings[act_id]["heading_en"].strip(),
                act.get("citation") or act.get("act"),
                heading_ro and heading_ro.strip(),
            )
        ):
            raise ValueError(f"Missing translation for {act_id}")
        doc = build(act_id, act)
        path = OUTPUT / f"{act_id}.json"
        data = (json.dumps(doc, ensure_ascii=False, indent=2) + "\n").encode()
        if args.check:
            if not path.exists() or path.read_bytes() != data:
                raise ValueError(f"Regenerate {path}")
        else:
            path.write_bytes(data)
        print(f"{act_id}: {len(doc['sections'])} sections ({doc['coverage']})")


if __name__ == "__main__":
    main()
