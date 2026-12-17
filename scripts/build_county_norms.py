# ABOUTME: Captures ANAF's official 2026 county income norm schedules and verifies their directory.
# ABOUTME: Extracts every PDF text layer by page, retaining source digests and explicitly marking scans.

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
OUTPUT = Path(__file__).resolve().parents[1] / "data/processed/county_norms_2026"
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


def build(directory: Path, captured_on: date):
    directory.mkdir(exist_ok=True, parents=True)
    OUTPUT.mkdir(exist_ok=True, parents=True)

    def capture(url):
        path = directory / Path(urlparse(url).path).name
        if not path.exists():
            with urlopen(url, timeout=60) as response:
                path.write_bytes(response.read())
        return path

    index = capture(INDEX).read_bytes()
    parser = Directory()
    parser.feed(index.decode("utf-8"))
    if parser.links.keys() != CODES.keys():
        raise ValueError(f"Check the ANAF directory. Changed counties: {parser.links.keys() ^ CODES.keys()}")
    info = {}
    for county, code in sorted(CODES.items()):
        url = parser.links[county]
        pdf = capture(url)
        result = subprocess.run(["pdftotext", "-layout", "-enc", "UTF-8", str(pdf), "-"], check=True,
                                stdout=subprocess.PIPE)
        pages = result.stdout.decode("utf-8").removesuffix("\f").split("\f")
        scans = [n for n, text in enumerate(pages, 1) if not text.strip()]
        info[code] = {
            "county": county, "source_url": url, "snapshot_date": captured_on.isoformat(),
            "raw_sha256": sha256(pdf.read_bytes()).hexdigest(),
            "text_sha256": sha256("\f".join(pages).encode()).hexdigest(),
            "pages": len(pages), "scan_pages": scans,
            "coverage": "scan_only" if len(scans) == len(pages) else "partial_text" if scans else "text_layer",
        }
        (OUTPUT / f"{code}.json").write_text(json.dumps(pages, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    manifest = {"year": 2026, "directory_url": INDEX, "directory_sha256": sha256(index).hexdigest(),
                "schedules": info}
    (OUTPUT / "index.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path, help="Local capture folder. Use an empty folder for a fresh download.")
    cli.add_argument("--captured-on", type=date.fromisoformat, required=True, help="Date of the source capture")
    args = cli.parse_args()
    build(args.directory, args.captured_on)
