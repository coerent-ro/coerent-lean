# ABOUTME: Applies acts published after the stored Fiscal Procedure Code to its articles and writes the dated texts.
# ABOUTME: Each edit is a span of the stored amending act, bound to its digest. With --check it fails on drift.

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any

DATA = Path(__file__).resolve().parents[1] / "data/processed"
OUTPUT = DATA / "cpf_versions.json"
OUG54_ART12_SHA = "a0113970ecee0915ad5e81933de2376d7cf7854669ca26c71bc4e210b7fb6841"
# Article, paragraph, point of OUG 54/2026 Art. 12, span of the new words, whether they follow the words in force, first day.
# Art. 69(5) dates points 1 and 2. Points 3 to 5 apply from the day of publication.
OUG54_EDITS = [
    ("92", "1", 3, (978, 2147), True, "2026-12-19"),
    ("92", "3^1", 4, (2257, 2471), False, "2026-12-19"),
    ("92", "6", 5, (2552, 2920), False, "2026-12-19"),
    ("7", "10", 1, (323, 453), False, "2027-01-01"),
    ("7", "10^1", 2, (565, 869), False, "2027-07-01"),
]


def sha(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def build_versions() -> list[dict[str, Any]]:
    code = json.loads((DATA / "cpf_207_2015.json").read_text(encoding="utf-8"))
    articles = {a["desig_str"]: a for a in code["articles"]}
    amending = json.loads((DATA / "law_texts/oug_54_2026.json").read_text(encoding="utf-8"))["sections"]["12"]["text"]
    if sha(amending) != OUG54_ART12_SHA:
        raise ValueError("Recheck OUG 54/2026 Art. 12 and 69(5) against the new source")
    paragraphs = {a: {p["desig_str"]: p["text"] for p in articles[a]["paragraphs"]} for a, *_ in OUG54_EDITS}

    def assemble(a: str) -> str:
        return " ".join([articles[a]["heading"], *(f"({p}) {text}" for p, text in paragraphs[a].items())]).strip()

    if any(assemble(a) != articles[a]["text"] for a in paragraphs):
        raise ValueError("Unaccounted paragraph boundary in the Fiscal Procedure Code")
    versions = []

    def record(a: str, p: str | None, text: str, points: list[int], effective: str) -> None:
        versions.append({"art": a, "para": p, "effective_date": effective, "text": text, "text_sha256": sha(text),
                         "notes": [f"317336#art12-pct{n}" for n in points], "acts": ["OUG 54/2026 Art. 12, 69"]})

    for a, effective in dict.fromkeys((edit[0], edit[5]) for edit in OUG54_EDITS):
        edits = [edit for edit in OUG54_EDITS if (edit[0], edit[5]) == (a, effective)]
        for _, p, point, (start, end), appended, _ in edits:
            text = amending[start:end]
            if appended:
                text = f"{paragraphs[a][p].removesuffix('.')}; {text}"
            paragraphs[a][p] = text
            record(a, p, text, [point], effective)
        paragraphs[a] = dict(sorted(paragraphs[a].items(), key=lambda item: tuple(map(int, item[0].split("^")))))
        record(a, None, assemble(a), [edit[2] for edit in edits], effective)
    return versions


def main() -> None:
    text = json.dumps(build_versions(), ensure_ascii=False, indent=2) + "\n"
    if "--check" in sys.argv:
        if not OUTPUT.exists() or OUTPUT.read_text(encoding="utf-8") != text:
            raise SystemExit(f"Regenerate {OUTPUT.name}: python -m scripts.gen_cpf_versions")
    else:
        OUTPUT.write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
