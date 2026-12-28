# ABOUTME: Captures ANAF's official 2026 county income norm schedules and verifies their directory.
# ABOUTME: Extracts every PDF text layer by page, retaining source digests and explicitly marking scans.

"""Run python -m scripts.build_county_norms --check to verify the pinned ANAF sources and pages offline."""

import argparse
from datetime import date
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
import subprocess
from urllib.parse import urlparse
from urllib.request import urlopen

INDEX = "https://static.anaf.ro/static/10/Anaf/AsistentaContribuabili_r/Normevenit2026/Norme_venit_2026.html"
DATA = Path(__file__).resolve().parents[1] / "data"
RAW = DATA / "raw/county_norms_2026"
OUTPUT = DATA / "processed/county_norms_2026"
BT_REGIONAL = "https://static.anaf.ro/static/10/Iasi/BT_Norme_venit_2026.pdf"
# Reviewed PDF positions with no entries. Ilfov paints white rectangles only. Covasna
# and Mureș end with an isolated border stroke and an unpainted page. Scans are distinct.
BLANK_PAGES = {
    "CV": ("3db31d90934620dd5cb850f869ee127e67f2dcbd5e630628049b0bbcf785d79e", [10, 11]),
    "IF": ("329a9e59fdd60873e4a61ddf7157d7c4917eeef21f0abb4bcd030085808aed4e", list(range(20, 43))),
    "MS": ("85389570250e1cef175caba60d84a777b5e89f3941f6348e402b397a091cd48a", [11, 12]),
}
CAPTURED_ON = date(2026, 12, 15)
CODES = {
    "Alba": "AB", "Arad": "AR", "Argeș": "AG", "Bacău": "BC", "Bihor": "BH", "Bistrița-Năsăud": "BN",
    "Botoșani": "BT", "Brașov": "BV", "Brăila": "BR", "București": "B", "Buzău": "BZ",
    "Caraș-Severin": "CS", "Călărași": "CL", "Cluj": "CJ", "Constanța": "CT", "Covasna": "CV",
    "Dâmbovița": "DB", "Dolj": "DJ", "Galați": "GL", "Giurgiu": "GR", "Gorj": "GJ", "Harghita": "HR",
    "Hunedoara": "HD", "Ialomița": "IL", "Iași": "IS", "Ilfov": "IF", "Maramureș": "MM", "Mehedinți": "MH",
    "Mureș": "MS", "Neamț": "NT", "Olt": "OT", "Prahova": "PH", "Satu Mare": "SM", "Sălaj": "SJ",
    "Sibiu": "SB", "Suceava": "SV", "Teleorman": "TR", "Timiș": "TM", "Tulcea": "TL", "Vaslui": "VS",
    "Vâlcea": "VL", "Vrancea": "VN",
}


def botosani_regional_schedule(national_digest: str) -> dict:
    """Keep the visually reviewed supplement separate from the national page IDs and text layer."""
    path = DATA / "raw/county_norms_2026_regional" / Path(urlparse(BT_REGIONAL).path).name
    digest = sha256(path.read_bytes()).hexdigest()
    if (national_digest != "171631b396300f376157f617cb4b4ca205a5a5d06bd10db9c3b8bd70ac8cd0d5"
            or digest != "f8496b81004eb006d1a7355103cce91fd9d386b7ae79a50b6f33ea4aafdf6e57"):
        raise ValueError("The Botoșani PDFs changed. Review the printed page numbers in both copies.")
    return {
        "source_url": BT_REGIONAL, "raw_sha256": digest, "captured_on": "2026-12-28", "pages": 15,
        "note_en": "The national ANAF PDF for Botoșani omits printed pages 2, 4, 6, 8, 10, 12 and 14. "
                   "Check the amounts and adjustments in the 15-page copy from DGRFP Iași.",
        "note_ro": "Din PDF-ul pentru Botoșani de pe pagina națională ANAF lipsesc paginile numerotate "
                   "2, 4, 6, 8, 10, 12 și 14. Verifică normele și coeficienții de corecție în documentul "
                   "de 15 pagini al DGRFP Iași.",
    }


class Directory(HTMLParser):
    def __init__(self):
        super().__init__()
        self.link = None
        self.links = {}

    def handle_starttag(self, tag, attrs):
        href = dict(attrs).get("href") or ""
        if tag == "a" and href.startswith("https://static.anaf.ro/") and href.lower().endswith(".pdf"):
            self.link = href

    def handle_data(self, data):
        if self.link and data.strip():
            county = data.strip()
            if county in self.links:
                raise ValueError(f"Duplicate ANAF schedule for {county}")
            self.links[county] = self.link

    def handle_endtag(self, tag):
        if tag == "a":
            self.link = None


def build(directory: Path, captured_on: date, *, check: bool = False):
    if check:
        pinned = json.loads((OUTPUT / "index.json").read_text(encoding="utf-8"))
    else:
        directory.mkdir(exist_ok=True, parents=True)
        OUTPUT.mkdir(exist_ok=True, parents=True)

    def capture(url, code=None):
        path = directory / Path(urlparse(url).path).name
        if not check and not path.exists():
            with urlopen(url, timeout=60) as response:
                path.write_bytes(response.read())
        data = path.read_bytes()
        digest = sha256(data).hexdigest()
        if check:
            expected = pinned["schedules"][code]["raw_sha256"] if code else pinned["directory_sha256"]
            if digest != expected:
                raise ValueError(f"SHA-256 mismatch for {path}")
        return data, digest

    def write(path, value, indent):
        body = json.dumps(value, ensure_ascii=False, indent=indent) + "\n"
        if check:
            if path.read_text(encoding="utf-8") != body:
                raise ValueError(f"Stale county schedule data in {path}")
        else:
            path.write_text(body, encoding="utf-8")

    index, directory_digest = capture(INDEX)
    parser = Directory()
    parser.feed(index.decode("utf-8"))
    if parser.links.keys() != CODES.keys():
        raise ValueError(f"Check the ANAF directory. Changed counties: {parser.links.keys() ^ CODES.keys()}")
    info = {}
    for county, code in sorted(CODES.items()):
        url = parser.links[county]
        pdf, digest = capture(url, code)
        result = subprocess.run(["pdftotext", "-layout", "-enc", "UTF-8", "-", "-"], check=True,
                                input=pdf, stdout=subprocess.PIPE)
        pages = result.stdout.decode("utf-8").removesuffix("\f").split("\f")
        scans = [n for n, text in enumerate(pages, 1) if not text.strip()]
        info[code] = {
            "county": county, "source_url": url, "snapshot_date": captured_on.isoformat(),
            "raw_sha256": digest,
            "text_sha256": sha256("\f".join(pages).encode()).hexdigest(),
            "pages": len(pages), "scan_pages": scans,
            "coverage": "scan_only" if len(scans) == len(pages) else "partial_text" if scans else "text_layer",
        }
        if code == "BT":
            info[code]["regional_schedule"] = botosani_regional_schedule(digest)
        if code in BLANK_PAGES:
            expected, blank = BLANK_PAGES[code]
            if digest != expected or not set(blank).issubset(scans):
                raise ValueError(f"Review blank pages against the current {county} PDF.")
            info[code]["blank_pages"] = blank
        write(OUTPUT / f"{code}.json", pages, indent=1)
    manifest = {"year": 2026, "directory_url": INDEX, "directory_sha256": directory_digest, "schedules": info}
    write(OUTPUT / "index.json", manifest, indent=2)
    if check:
        pages_checked = sum(record["pages"] for record in info.values())
        print(f"Verified the ANAF directory, {len(info)} PDFs and {pages_checked} pages.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path, nargs="?",
                     help="Local capture folder. Use an empty folder for a fresh download.")
    cli.add_argument("--captured-on", type=date.fromisoformat, help="Date of the source capture")
    cli.add_argument("--check", action="store_true", help="Check the committed capture without downloads or writes.")
    args = cli.parse_args()
    if not args.check and (args.directory is None or args.captured_on is None):
        cli.error("A capture directory and --captured-on are required to rebuild the schedules")
    build(args.directory or RAW, args.captured_on or CAPTURED_ON, check=args.check)
