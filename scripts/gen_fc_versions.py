# ABOUTME: Reconstructs Fiscal Code paragraph continuations and enacted future versions from reviewed Portal spans.
# ABOUTME: Generates dated Lean digest pins for the historical archive, corrected paragraphs and scheduled texts.

from __future__ import annotations

import hashlib
import json
import re
from collections import defaultdict
from pathlib import Path
from typing import Any

from bs4 import BeautifulSoup

DATA = Path(__file__).resolve().parents[1] / "data/processed"

# Half-open Unicode offsets in the normalized article. The Portal placed these continuations
# outside the paragraph DOM node. Keep that node intact for independent manifest round trips.
CONTINUATIONS = {
    ("76", "3"): (8348, 10357),
    ("96", "1"): (270, 818),
    ("145", "1"): (120, 1244),
    ("255", "12"): (3749, 5054),
    ("345", "3^5"): (4417, 6177),
    ("397", "1"): (59, 2988),
    ("465", "6"): (2062, 2640),
}
# Keep offsets bound to the reviewed article and note sources, including the official boilerplate.
SOURCE_SHA = "b1404f85c63af61b4a3217880609cf56bd18f69a3be6ba6233cb8693cb1e8551"
OUG52_SHA = "89183bb4fb30fe030f1304c5743093c28de276025fd80e22540631a488014eb9"
OUG52_REPEAL = "2028-01-01"
# OUG 52/2026 Art. I points 1-13, MO 1019 of 11 December 2026. Point 13 adds two paragraphs.
OUG52_EDITS = [
    ("331", "6", 206), ("456", "1^1", 209), ("456", "3^1", 212),
    ("457", "1^1", 215), ("458", "2", 218), ("460", "10", 221),
    ("461", "4", 224), ("464", "1^1", 227), ("464", "2", 230),
    ("469", "1^1", 233), ("489^1", "1", 236), ("489^2", "1^1", 239),
    ("491", "1^1", 242), ("491", "4^1", 244),
]
# OUG 54/2026 Art. 10(1), MO 1038 of 19 December 2026, with the first days of Art. 69(2)-(3). Each edit names its point, the
# span of the new words in the stored Art. 10 and the span of the paragraph they replace (None for the whole paragraph).
# The new words of a whole article (no paragraph) begin with its heading.
# The 30 days of Art. 69(2)(d) count from the day of publication, so points 9-11 apply from 18 January 2027.
OUG54_ART10_SHA = "4911a41b53bafd54e43046b963319398cdf4d1d3577b0a5e3574d24722aa4069"
OUG54_EDITS = [
    ("46^1", "1", 1, (334, 1252), (435, None), "2026-12-19"),
    ("46^2", "10", 2, (1337, 1507), None, "2026-12-19"),
    ("456", "1^1", 14, (5265, 6040), None, "2026-12-19"),
    ("464", "1^1", 15, (6127, 6900), None, "2026-12-19"),
    ("469", "1^1", 16, (6987, 7772), None, "2026-12-19"),
    ("435", "11^1", 9, (3520, 4124), None, "2027-01-18"),
    ("435", "11^2", 9, (4132, 4363), None, "2027-01-18"),
    ("449", "2", 10, (4474, 4557), (3847, 3847), "2027-01-18"),
    ("449", "3", 11, (4672, 4890), (799, 799), "2027-01-18"),
    ("100", "1", 3, (1589, 1855), None, "2028-01-01"),
    ("154", "1", 4, (1945, 2148), (2049, 2252), "2028-01-01"),
    ("157^6", "", 5, (2226, 2658), None, "2028-01-01"),
]


def sha(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def build_versions(articles: list[dict[str, Any]]) -> list[dict[str, Any]]:
    arts = {a["desig_str"]: a for a in articles}
    notes = {
        int(e["id"][7:]): e
        for e in map(json.loads, (DATA / "amendment_events.jsonl").read_text(encoding="utf-8").splitlines())
        if e["op"] == "future_effective_note"
    }
    sources = [arts[k]["text"] for k in sorted(arts)] + [e["raw_note"] for e in notes.values()]
    if sha(json.dumps(sources)) != SOURCE_SHA:
        raise ValueError("Recheck Fiscal Code continuation and amendment spans against the new source")
    paras = {a: {p["desig_str"]: p["text"] for p in art["paragraphs"]} for a, art in arts.items()}
    versions = []

    def record(a: str, p: str, text: str, *ids: int, effective: str | None = None,
               evidence: tuple[str, ...] = (), acts: tuple[str, ...] = ()) -> None:
        dates = {effective or notes[n]["effective_date"] for n in ids}
        if len(dates) > 1:
            raise ValueError("Amendments require distinct effective dates")
        versions.append({
            "art": a, "para": p or None, "effective_date": next(iter(dates), effective),
            "text": text, "text_sha256": sha(text), "notes": [notes[n]["id"] for n in ids] + list(evidence),
            "acts": sorted({notes[n]["amending_act_norm"] for n in ids}.union(acts)),
        })

    for (a, p), (start, end) in CONTINUATIONS.items():
        paras[a][p] = arts[a]["text"][start:end]
        record(a, p, paras[a][p])

    def assemble(a: str) -> str:
        return " ".join([arts[a]["heading"], *(f"({p}) {t}" for p, t in paras[a].items())]).strip()

    for a in arts:
        # Art. 7 contains nested numbers under point 36, not article-level paragraphs.
        # Arts. 168 and 342 have duplicate Portal labels, checked in Census13.
        if a not in ("7", "168", "342") and paras[a] and assemble(a) != arts[a]["text"]:
            raise ValueError(f"Unaccounted paragraph boundary in Art. {a}")

    def fragment(dom: int, start: int) -> str:
        return notes[dom]["raw_note"][start:-515 if 1000543664 <= dom <= 1000543718 else None]

    amending = json.loads((DATA / "law_texts/oug_54_2026.json").read_text(encoding="utf-8"))["sections"]["10"]["text"]
    if sha(amending) != OUG54_ART10_SHA:
        raise ValueError("Recheck OUG 54/2026 Art. 10 and 69 against the new source")

    def oug54(points: list[int], effective: str) -> dict[str, Any]:
        return {"effective": effective, "evidence": tuple(f"317336#art10-1-pct{n}" for n in points),
                "acts": ("OUG 54/2026 Art. 10(1), 69(3)" if effective == "2028-01-01" else "OUG 54/2026 Art. 10(1), 69(2)",)}

    # Point 8 applies before the 2031 text of Art. 343(12) and stays in that later article.
    paras["343"]["6"] = amending[3055:3394]
    record("343", "6", paras["343"]["6"], **oug54([8], "2027-04-01"))
    record("343", "", assemble("343"), **oug54([8], "2027-04-01"))

    # L213/2026 I-II, L202/2026 Arts. 19-20 and OG4/2022.
    # Preserve the enacted punctuation. Absence of a prior paragraph marks a new insertion.
    edits = [
        ("8", "5", 1000543763, paras["8"]["5"][:375] + fragment(1000543763, 263) + paras["8"]["5"][598:]),
        ("68", "4^3", 1000543667, fragment(1000543667, 300)),
        ("76", "3", 1000543670, paras["76"]["3"][:540] + fragment(1000543670, 277) + paras["76"]["3"][667:]),
        ("76", "4^1", 1000543673, paras["76"]["4^1"] + " " + fragment(1000543673, 299)),
        ("76", "13^1", 1000543676, fragment(1000543676, 301)),
        ("76", "14", 1000543679, fragment(1000543679, 271)),
        ("78", "2", 1000543682, paras["78"]["2"][:5640] + fragment(1000543682, 312) + paras["78"]["2"][5639:]),
        ("93", "1", 1000543694, paras["93"]["1"] + " " + fragment(1000543694, 298)),
        ("93", "2", 1000543697, paras["93"]["2"] + " " + fragment(1000543697, 298)),
        ("130", "3^2", 1000543706, fragment(1000543706, 302)),
        ("155", "1", 1000543715, paras["155"]["1"][:1112] + fragment(1000543715, 277) + paras["155"]["1"][1166:]),
        ("223", "2", 1000543718, paras["223"]["2"][:1127] + fragment(1000543718, 277) + paras["223"]["2"][1495:]),
        ("343", "12", 1000478437, fragment(1000478437, 315)),
    ]
    edited = defaultdict(list)
    for a, p, dom, text in edits:
        paras[a][p] = text
        edited[a].append(dom)
        record(a, p, text, dom)
    for a, ids in edited.items():
        paras[a] = dict(sorted(paras[a].items(), key=lambda item: tuple(map(int, item[0].split("^")))))
        record(a, "", assemble(a), *ids)
    record("60", "", arts["60"]["text"][:2728] + fragment(1000543664, 283) + arts["60"]["text"][2727:], 1000543664)
    record("91", "", arts["91"]["text"] + " " + fragment(1000543685, 283), 1000543685)
    record("92", "", fragment(1000543688, 271) + arts["92"]["text"][len(arts["92"]["heading"]):]
           + " " + fragment(1000543691, 282), 1000543688, 1000543691)
    record("96^2", "", fragment(1000543700, 290), 1000543700)
    record("142", "", arts["142"]["text"][:15423] + fragment(1000543709, 295)
           + " " + fragment(1000543712, 281), 1000543709, 1000543712)
    # Supplement the 10 December base without rewriting its DOM, snapshot hashes or old amendments.
    raw = (DATA.parent / "raw/legislatie_just_ro_317178.html").read_bytes()
    if hashlib.sha256(raw).hexdigest() != OUG52_SHA:
        raise ValueError("Recheck OUG 52/2026 Art. I, III and XV against the new source")
    ordinance = BeautifulSoup(raw.decode("utf-8"), "lxml")
    changes = defaultdict(list)
    commencement = ("OUG 52/2026 Art. I, XV(1)",)
    for a, p, node in OUG52_EDITS:
        source_id = f"id_litA{node}"
        body = ordinance.select_one(f"#id_artA202_bdy #{source_id}_bdy")
        if body is None:
            raise ValueError(f"Missing OUG 52/2026 node {source_id}")
        text = " ".join(body.get_text().split())
        if node == 230:
            # Art. I point 9 replaces only the final letter m) of Art. 464(2).
            text = paras[a][p][:2165] + text
        paras[a][p] = text
        evidence = f"317178#{source_id}"
        changes[a].append(evidence)
        record(a, p, text, effective="2026-12-11", evidence=(evidence, "317178#id_litA329"), acts=commencement)
    for a, evidence_ids in changes.items():
        paras[a] = dict(sorted(paras[a].items(), key=lambda item: tuple(map(int, item[0].split("^")))))
        record(a, "", assemble(a), effective="2026-12-11", evidence=(*evidence_ids, "317178#id_litA329"),
               acts=commencement)

    changes = defaultdict(list)
    for a, p, point, (start, end), replaced, effective in OUG54_EDITS:
        text = amending[start:end]
        if replaced:
            text = " ".join(filter(None, (paras[a][p][:replaced[0]].strip(), text, paras[a][p][replaced[1] or len(paras[a][p]):].strip())))
        if p:
            paras[a][p] = text
            record(a, p, text, **oug54([point], effective))
            if point not in changes[a, effective]:
                changes[a, effective].append(point)
        else:
            record(a, "", text, **oug54([point], effective))
    # Point 6 repeals Art. 220^8(4) and point 7 inserts Art. 342(1^12) after (1^11).
    paras["220^8"]["4"] = "Abrogat."
    record("220^8", "4", "Abrogat.", **oug54([6], "2028-01-01"))
    changes["220^8", "2028-01-01"].append(6)
    record("342", "1^12", amending[2822:2973], **oug54([7], "2027-01-01"))
    record("342", "", f"{arts['342']['text'][:5971]}(1^12) {amending[2822:2973]} {arts['342']['text'][5971:]}", **oug54([7], "2027-01-01"))
    for (a, effective), points in changes.items():
        paras[a] = dict(sorted(paras[a].items(), key=lambda item: tuple(map(int, item[0].split("^")))))
        record(a, "", assemble(a), **oug54(points, effective))

    # OUG 52 Art. III, in force 1 January 2027 per XV(2), repeals L239 XII.33 before it
    # can substitute Art. 460(10) and moves commencement of XII.32 to 1 January 2028.
    postponed = ("OUG 52/2026 Art. III, XV(2)",)
    anchors = ("317178#id_pctA255", "317178#id_litA330")
    for p, note in (("1", 1000509208), ("4", 1000509211)):
        paras["460"][p] = "Abrogat."
        record("460", p, "Abrogat.", note, effective=OUG52_REPEAL, evidence=anchors, acts=postponed)
    record("460", "", assemble("460"), 1000509208, 1000509211, effective=OUG52_REPEAL,
           evidence=("317178#id_litA221", "317178#id_litA329", "317178#id_pctA254", *anchors),
           acts=commencement + postponed)
    superseded = {notes[1000509214]["id"]}
    used = {n for v in versions for n in v["notes"] if not n.startswith(("317178#", "317336#"))}
    if used != {e["id"] for e in notes.values()} - superseded:
        raise ValueError("Incomplete scheduled amendment coverage")
    return versions


def generate_version_pins(articles: list[dict[str, Any]]) -> str:
    versions = build_versions(articles)
    pins = []

    def add(art: str, para: str, iso: str, digest: str) -> None:
        def key(desig: str) -> int:
            base, _, suffix = desig.partition("^")
            return int(base or 0) * 100 + int(suffix or 0)

        ymd = " ".join(str(int(x)) for x in iso.split("-"))
        pins.append(f"  ({key(art)}, {key(para)}, ymd {ymd}, {int(digest, 16)})")

    for v in versions:
        add(v["art"], v["para"] or "", v["effective_date"] or "2026-12-10", v["text_sha256"])
    archive = json.loads((DATA / "historical_2025_regimes.json").read_text(encoding="utf-8"))
    for art, item in archive["articles"].items():
        for version in item["versions"]:
            md = version["markdown"]
            if sha(md) != version["raw_sha256"]:
                raise ValueError(f"Stale archive digest for Art. {art}")
            day = version["observed_commit_date"]
            add(art, "", day, sha(md.strip()))
            paras = {}
            para = ""
            for line in md.splitlines():
                line = line.strip()
                marker = re.match(r"^\(([1-9]\d*(?:\^[1-9]\d?)?)\)", line)
                if marker:
                    para = marker.group(1)
                    if para in paras:
                        raise ValueError(f"Duplicate archived paragraph {art}({para})")
                    paras[para] = []
                if para and line:
                    paras[para].append(line)
            for para, content in paras.items():
                add(art, para, day, sha(" ".join(content)))
    output = DATA / "fiscal_code_versions.json"
    output.write_text(json.dumps(versions, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return "\n".join([
        "/-- Reviewed effective texts and historical observations by article, paragraph and date. -/",
        "def versionPins : List (Desig × Desig × Day × Nat) := [",
        ",\n".join(pins),
        "]",
        "",
        "def versionDigest (art para : Desig) (day : Day) : Option Nat :=",
        "  (versionPins.find? (fun p => p.1 == art && p.2.1 == para && p.2.2.1 == day)).map (·.2.2.2)",
        "",
    ])
