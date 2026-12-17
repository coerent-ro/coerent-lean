# ABOUTME: Round-trip verifier comparing `lake exe rofiscal --roundtrip` Lean output against provenance/manifest.jsonl.
# ABOUTME: Checks exact count, designation keys, title/repeal flags, DOM IDs, and 256-bit SHA-256 digests with zero drift.

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_MANIFEST = ROOT / "provenance/manifest.jsonl"
DEFAULT_LEAN_DIR = ROOT / "lean-poc"

TITLE_INDEX = {
    "Titlul I": 1,
    "Titlul II": 2,
    "Titlul II^1": 3,
    "Titlul III": 4,
    "Titlul IV": 5,
    "Titlul V": 6,
    "Titlul VI": 7,
    "Titlul VII": 8,
    "Titlul VIII": 9,
    "Titlul IX": 10,
    "Titlul X": 11,
    "Titlul X^1": 12,
    "Titlul XI": 13,
}
INDEX_TO_TITLE = {v: k for k, v in TITLE_INDEX.items()}
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


def run_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan/bin'}:/opt/homebrew/bin:{env.get('PATH', '')}"
    return env


def parse_dom_id_num(val: Any) -> int:
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        m = re.search(r"(\d+)$", val)
        if m:
            return int(m.group(1))
    return 0


def parse_desig_num(val: Any) -> int:
    """Parse an integer designation or string like '8^1' / '168' into base * 100 + sup."""
    if isinstance(val, int):
        return val
    s = str(val).strip()
    if not s:
        return 0
    if "^" in s:
        base_s, sup_s = s.split("^", 1)
        return int(base_s) * 100 + int(sup_s)
    if s.isdigit():
        return int(s) * 100
    raise ValueError(f"Invalid designation value: {val!r}")


def normalize_sha256_hex(rec: dict[str, Any]) -> str:
    """Normalize a 256-bit digest from hex string or decimal Nat into 64-char lowercase hex."""
    for key in ("text_sha256", "textShaHex", "sha256"):
        if key in rec and rec[key] is not None:
            s = str(rec[key]).strip().lower()
            if s.startswith("0x"):
                s = s[2:]
            if HEX64_RE.match(s):
                return s
            if s.isdigit():
                return f"{int(s):064x}"
            return s
    for key in ("textSha", "text_sha_nat", "text_sha"):
        if key in rec and rec[key] is not None:
            val = rec[key]
            if isinstance(val, int):
                return f"{val:064x}"
            s = str(val).strip().lower()
            if s.isdigit():
                return f"{int(s):064x}"
            if HEX64_RE.match(s):
                return s
            return s
    return ""


def normalize_title_idx(rec: dict[str, Any]) -> int:
    if "title_idx" in rec and rec["title_idx"] is not None:
        return int(rec["title_idx"])
    if "titleIdx" in rec and rec["titleIdx"] is not None:
        return int(rec["titleIdx"])
    t = rec.get("title", "")
    if isinstance(t, int):
        return t
    return TITLE_INDEX.get(str(t), 0)


def load_manifest(
    path: Path,
) -> tuple[dict[int, dict[str, Any]], dict[tuple[int, int, int], dict[str, Any]], dict[str, Any], list[str]]:
    """Load and validate provenance/manifest.jsonl into indexed article & paragraph DOM-node maps."""
    errors: list[str] = []
    articles: dict[int, dict[str, Any]] = {}
    paragraphs: dict[tuple[int, int, int], dict[str, Any]] = {}
    distinct_para_keys: set[tuple[int, int]] = set()
    raw_shas: set[str] = set()
    snapshot_dates: set[str] = set()

    if not path.exists():
        return articles, paragraphs, {}, [f"Manifest not found: {path}"]

    for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = line.strip()
        if not line:
            continue
        try:
            rec = json.loads(line)
        except json.JSONDecodeError as exc:
            errors.append(f"manifest:{lineno}: invalid JSON: {exc}")
            continue

        kind = rec.get("kind", "article")
        sha_hex = normalize_sha256_hex(rec)
        if not HEX64_RE.match(sha_hex):
            errors.append(f"manifest:{lineno}: invalid text_sha256 '{sha_hex}'")

        if rec.get("raw_html_sha256"):
            raw_shas.add(str(rec["raw_html_sha256"]).lower())
        if rec.get("snapshot_date"):
            snapshot_dates.add(str(rec["snapshot_date"]))

        if kind == "article":
            if "desig" not in rec:
                errors.append(f"manifest:{lineno}: missing 'desig'")
                continue
            desig = int(rec["desig"])
            if desig in articles:
                errors.append(f"manifest:{lineno}: duplicate article desig {desig}")
                continue
            articles[desig] = {
                "desig": desig,
                "art": str(rec.get("art", "")),
                "title_idx": normalize_title_idx(rec),
                "title": str(rec.get("title", "")),
                "repealed": bool(rec.get("repealed", False)),
                "dom_id_num": parse_dom_id_num(rec.get("dom_id", 0)),
                "text_sha256": sha_hex,
            }
        elif kind == "paragraph":
            art_desig = int(rec["art_desig"]) if "art_desig" in rec else parse_desig_num(rec.get("art", 0))
            para_desig = int(rec["para_desig"]) if "para_desig" in rec else int(rec.get("desig", 0))
            dom_id_num = parse_dom_id_num(rec.get("dom_id", 0))
            key = (art_desig, para_desig, dom_id_num)
            if key in paragraphs:
                errors.append(f"manifest:{lineno}: duplicate paragraph DOM key {key}")
                continue
            distinct_para_keys.add((art_desig, para_desig))
            rep_flag = bool(rec.get("repealed", False))
            elim_flag = bool(rec.get("eliminated", False))
            legal_status = str(
                rec.get("legal_status")
                or ("repealed" if rep_flag else ("eliminated" if elim_flag else "active"))
            )
            paragraphs[key] = {
                "art_desig": art_desig,
                "para_desig": para_desig,
                "repealed": rep_flag,
                "eliminated": elim_flag,
                "legal_status": legal_status,
                "dom_id_num": dom_id_num,
                "text_sha256": sha_hex,
            }
        else:
            errors.append(f"manifest:{lineno}: unknown record kind '{kind}'")

    if len(raw_shas) > 1:
        errors.append(f"manifest: inconsistent raw_html_sha256 values: {sorted(raw_shas)}")
    if len(snapshot_dates) > 1:
        errors.append(f"manifest: inconsistent snapshot_date values: {sorted(snapshot_dates)}")

    meta = {
        "article_count": len(articles),
        "paragraph_count": len(paragraphs),
        "distinct_paragraph_keys": len(distinct_para_keys),
        "raw_html_sha256": next(iter(raw_shas), ""),
        "snapshot_date": next(iter(snapshot_dates), ""),
    }
    return articles, paragraphs, meta, errors


def parse_roundtrip_payload(
    raw_text: str,
) -> tuple[dict[int, dict[str, Any]], dict[tuple[int, int, int], dict[str, Any]], dict[str, Any], list[str]]:
    """Parse `lake exe rofiscal --roundtrip` output (supports JSONL, JSON object, or JSON array)."""
    errors: list[str] = []
    articles: dict[int, dict[str, Any]] = {}
    paragraphs: dict[tuple[int, int, int], dict[str, Any]] = {}
    meta: dict[str, Any] = {}

    stripped = raw_text.strip()
    if not stripped:
        return articles, paragraphs, meta, ["Roundtrip output is empty."]

    records: list[dict[str, Any]] = []
    # Try single JSON document first (object or array)
    parsed_single = False
    try:
        doc = json.loads(stripped)
        parsed_single = True
        if isinstance(doc, list):
            records = doc
        elif isinstance(doc, dict):
            if "articles" in doc and isinstance(doc["articles"], list):
                for a in doc["articles"]:
                    rec = dict(a)
                    rec.setdefault("kind", "article")
                    records.append(rec)
                for p in doc.get("paragraphs", []):
                    rec = dict(p)
                    rec.setdefault("kind", "paragraph")
                    records.append(rec)
                for mk in ("raw_html_sha256", "rawHtmlSha256", "snapshot_date", "bst_well_formed", "corpus_articles"):
                    if mk in doc:
                        meta[mk] = doc[mk]
            elif "desig" in doc:
                records = [doc]
            else:
                errors.append(
                    "Roundtrip output is a summary JSON object without an 'articles' array "
                    "(Phase 1 `--roundtrip` flag not yet implemented in Main.lean)."
                )
                return articles, paragraphs, meta, errors
    except json.JSONDecodeError:
        parsed_single = False

    if not parsed_single:
        for lineno, line in enumerate(stripped.splitlines(), 1):
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
                if not isinstance(rec, dict):
                    errors.append(f"roundtrip:{lineno}: expected JSON object")
                    continue
                records.append(rec)
            except json.JSONDecodeError as exc:
                errors.append(f"roundtrip:{lineno}: invalid JSONL: {exc}")

    for idx, rec in enumerate(records, 1):
        kind = rec.get("kind", "article")
        sha_hex = normalize_sha256_hex(rec)
        if kind == "article":
            if "desig" not in rec:
                errors.append(f"roundtrip record #{idx}: missing 'desig'")
                continue
            desig = int(rec["desig"])
            if desig in articles:
                errors.append(f"roundtrip record #{idx}: duplicate article desig {desig}")
                continue
            articles[desig] = {
                "desig": desig,
                "title_idx": normalize_title_idx(rec),
                "repealed": bool(rec.get("repealed", False)),
                "dom_id_num": parse_dom_id_num(rec.get("dom_id", rec.get("domId", 0))),
                "text_sha256": sha_hex,
                "paras": rec.get("paras", rec.get("paragraphs")),
            }
            # Also extract inline nested paragraphs if emitted on article records
            nested_paras = rec.get("paras") or rec.get("paragraphs")
            if isinstance(nested_paras, list):
                for p in nested_paras:
                    if not isinstance(p, dict) or "desig" not in p:
                        continue
                    dom_num = parse_dom_id_num(p.get("dom_id", p.get("domId", 0)))
                    pkey = (desig, int(p["desig"]), dom_num)
                    paragraphs[pkey] = {
                        "art_desig": desig,
                        "para_desig": int(p["desig"]),
                        "repealed": bool(p.get("repealed", False)),
                        "eliminated": bool(p.get("eliminated", False)),
                        "legal_status": str(p.get("legal_status", "")),
                        "lookup_2026": p.get("lookup_2026"),
                        "dom_id_num": dom_num,
                        "text_sha256": normalize_sha256_hex(p),
                    }
        elif kind == "paragraph":
            if "art_desig" in rec:
                art_desig = int(rec["art_desig"])
            elif "artDesig" in rec:
                art_desig = int(rec["artDesig"])
            else:
                art_desig = parse_desig_num(rec.get("art", 0))
            para_desig = int(rec.get("para_desig", rec.get("paraDesig", rec.get("desig", 0))))
            dom_num = parse_dom_id_num(rec.get("dom_id", rec.get("domId", 0)))
            pkey = (art_desig, para_desig, dom_num)
            if pkey in paragraphs:
                errors.append(f"roundtrip record #{idx}: duplicate paragraph DOM key {pkey}")
                continue
            if "eliminated" not in rec or not isinstance(rec["eliminated"], bool):
                errors.append(f"roundtrip record #{idx}: paragraph {pkey} missing boolean 'eliminated'")
                continue
            if "legal_status" not in rec or rec["legal_status"] not in ("active", "repealed", "eliminated"):
                errors.append(f"roundtrip record #{idx}: paragraph {pkey} missing valid 'legal_status'")
                continue
            paragraphs[pkey] = {
                "art_desig": art_desig,
                "para_desig": para_desig,
                "repealed": bool(rec.get("repealed", False)),
                "eliminated": bool(rec["eliminated"]),
                "legal_status": str(rec["legal_status"]),
                "lookup_2026": rec.get("lookup_2026"),
                "dom_id_num": dom_num,
                "text_sha256": sha_hex,
            }

    return articles, paragraphs, meta, errors


def expected_lookup_2026_for_para(
    m_arts: dict[int, dict[str, Any]],
    m_para: dict[str, Any],
) -> str:
    """Compute the exact expected `lookup_2026` outcomeTag emitted by Main.lean for a manifest paragraph."""
    parent_art = m_arts.get(m_para["art_desig"])
    if parent_art is None:
        return "brokenMissingArt"
    if parent_art["repealed"]:
        return "brokenRepealedAncestor"
    if m_para["repealed"]:
        return "brokenRepealedPara"
    if m_para["eliminated"]:
        return "brokenEliminatedPara"
    return "ok"


def compare_corpus(
    m_arts: dict[int, dict[str, Any]],
    m_paras: dict[tuple[int, int, int], dict[str, Any]],
    m_meta: dict[str, Any],
    r_arts: dict[int, dict[str, Any]],
    r_paras: dict[tuple[int, int, int], dict[str, Any]],
    r_meta: dict[str, Any],
) -> dict[str, Any]:
    """Compare manifest records against Lean round-trip output with exact bit-for-bit digest and lookup_2026 checks."""
    missing_arts = sorted(set(m_arts) - set(r_arts))
    extra_arts = sorted(set(r_arts) - set(m_arts))
    field_mismatches: list[dict[str, Any]] = []

    for desig in sorted(set(m_arts) & set(r_arts)):
        ma = m_arts[desig]
        ra = r_arts[desig]
        diffs: dict[str, Any] = {}
        for field in ("title_idx", "repealed", "dom_id_num", "text_sha256"):
            if ma[field] != ra[field]:
                diffs[field] = {"manifest": ma[field], "lean": ra[field]}
        if diffs:
            field_mismatches.append({"kind": "article", "desig": desig, "art": ma["art"], "diffs": diffs})

    para_missing: list[tuple[int, int, int]] = []
    para_extra: list[tuple[int, int, int]] = []
    para_mismatches: list[dict[str, Any]] = []
    lookup_2026_mismatch_items: list[dict[str, Any]] = []
    lookup_2026_breakdown: dict[str, int] = {}
    elimination_errors: list[str] = []
    paragraphs_checked = 0
    lookup_2026_checked = 0
    eliminated_paragraphs_verified = 0
    if m_paras:
        para_missing = sorted(set(m_paras) - set(r_paras))
        para_extra = sorted(set(r_paras) - set(m_paras))
        for pkey in sorted(set(m_paras) & set(r_paras)):
            paragraphs_checked += 1
            mp = m_paras[pkey]
            rp = r_paras[pkey]
            diffs = {}
            for field in ("repealed", "eliminated", "legal_status", "dom_id_num", "text_sha256"):
                if mp[field] != rp[field]:
                    diffs[field] = {"manifest": mp[field], "lean": rp[field]}

            expected_lookup = expected_lookup_2026_for_para(m_arts, mp)
            actual_lookup = rp.get("lookup_2026")
            lookup_2026_checked += 1
            if not isinstance(actual_lookup, str) or not actual_lookup.strip():
                diffs["lookup_2026"] = {"expected": expected_lookup, "lean": actual_lookup}
                lookup_2026_mismatch_items.append(
                    {
                        "key": list(pkey),
                        "reason": "missing_or_empty_lookup_2026",
                        "expected": expected_lookup,
                        "lean": actual_lookup,
                    }
                )
            elif actual_lookup != expected_lookup:
                diffs["lookup_2026"] = {"expected": expected_lookup, "lean": actual_lookup}
                lookup_2026_mismatch_items.append(
                    {
                        "key": list(pkey),
                        "reason": "lookup_2026_mismatch",
                        "expected": expected_lookup,
                        "lean": actual_lookup,
                    }
                )
            else:
                lookup_2026_breakdown[actual_lookup] = lookup_2026_breakdown.get(actual_lookup, 0) + 1

            if diffs:
                para_mismatches.append({"kind": "paragraph", "key": list(pkey), "diffs": diffs})
            if rp["eliminated"]:
                eliminated_paragraphs_verified += 1
                if actual_lookup != "brokenEliminatedPara":
                    elimination_errors.append(
                        f"Eliminated paragraph {pkey} returned lookup_2026={actual_lookup!r}, "
                        "expected 'brokenEliminatedPara'"
                    )

        for pkey in para_extra:
            rp = r_paras[pkey]
            actual_lookup = rp.get("lookup_2026")
            if not isinstance(actual_lookup, str) or not actual_lookup.strip():
                lookup_2026_mismatch_items.append(
                    {
                        "key": list(pkey),
                        "reason": "extra_paragraph_missing_or_empty_lookup_2026",
                        "expected": None,
                        "lean": actual_lookup,
                    }
                )

        # Explicit Astra condition #3 gate: Art. 45(24) (id_litA1000508401) must be eliminated in Lean
        # AND its 2026 literal lookup must return brokenEliminatedPara (not ok).
        art45_24_key = (4500, 2400, 1000508401)
        rp45_24 = r_paras.get(art45_24_key)
        if rp45_24 is None:
            elimination_errors.append(f"Art. 45(24) key {art45_24_key} missing from Lean roundtrip output")
        else:
            if rp45_24["eliminated"] is not True or rp45_24["legal_status"] != "eliminated":
                elimination_errors.append(
                    f"Art. 45(24) expected eliminated=True & legal_status='eliminated', got {rp45_24}"
                )
            if rp45_24.get("lookup_2026") != "brokenEliminatedPara":
                elimination_errors.append(
                    f"Art. 45(24) 2026 lookup expected 'brokenEliminatedPara', got {rp45_24.get('lookup_2026')!r}"
                )

    meta_mismatches: dict[str, Any] = {}
    r_raw = r_meta.get("raw_html_sha256", r_meta.get("rawHtmlSha256"))
    if r_raw is not None:
        r_raw_hex = normalize_sha256_hex({"textSha": r_raw})
        if m_meta.get("raw_html_sha256") and r_raw_hex != m_meta["raw_html_sha256"]:
            meta_mismatches["raw_html_sha256"] = {"manifest": m_meta["raw_html_sha256"], "lean": r_raw_hex}
    if "bst_well_formed" in r_meta and r_meta["bst_well_formed"] is not True:
        meta_mismatches["bst_well_formed"] = {"expected": True, "lean": r_meta["bst_well_formed"]}

    passed = (
        not missing_arts
        and not extra_arts
        and not field_mismatches
        and not para_missing
        and not para_extra
        and not para_mismatches
        and lookup_2026_checked == len(m_paras)
        and not lookup_2026_mismatch_items
        and not elimination_errors
        and not meta_mismatches
    )

    return {
        "passed": passed,
        "manifest_articles": len(m_arts),
        "lean_articles": len(r_arts),
        "missing_articles": missing_arts[:50],
        "missing_articles_count": len(missing_arts),
        "extra_articles": extra_arts[:50],
        "extra_articles_count": len(extra_arts),
        "article_field_mismatches": field_mismatches[:50],
        "article_field_mismatches_count": len(field_mismatches),
        "manifest_paragraphs": len(m_paras),
        "lean_paragraphs": len(r_paras),
        "paragraphs_checked": paragraphs_checked,
        "missing_paragraphs_count": len(para_missing),
        "extra_paragraphs_count": len(para_extra),
        "paragraph_field_mismatches": para_mismatches[:50],
        "paragraph_field_mismatches_count": len(para_mismatches),
        "lookup_2026_checked": lookup_2026_checked,
        "lookup_2026_mismatches": len(lookup_2026_mismatch_items),
        "lookup_2026_mismatch_sample": lookup_2026_mismatch_items[:50],
        "lookup_2026_breakdown": dict(sorted(lookup_2026_breakdown.items())),
        "eliminated_paragraphs_verified": eliminated_paragraphs_verified,
        "art45_24_lookup_2026": r_paras.get((4500, 2400, 1000508401), {}).get("lookup_2026"),
        "elimination_errors": elimination_errors,
        "meta_mismatches": meta_mismatches,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Verify Lean `lake exe rofiscal --roundtrip` corpus output against provenance/manifest.jsonl."
    )
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST, help="Path to provenance/manifest.jsonl")
    parser.add_argument("--lean-dir", type=Path, default=DEFAULT_LEAN_DIR, help="Path to lean-poc Lake workspace")
    parser.add_argument(
        "--roundtrip-file",
        type=Path,
        default=None,
        help="Optional pre-generated round-trip JSON/JSONL file instead of running `lake exe rofiscal --roundtrip`",
    )
    parser.add_argument("--json-report", type=Path, default=None, help="Optional output path for JSON verification report")
    parser.add_argument(
        "--check-manifest-only",
        action="store_true",
        help="Only validate provenance/manifest.jsonl integrity (useful before Phase 1 adds `--roundtrip`).",
    )
    args = parser.parse_args()

    m_arts, m_paras, m_meta, m_errors = load_manifest(args.manifest)
    if m_errors:
        print(f"Manifest validation FAILED ({len(m_errors)} errors):", file=sys.stderr)
        for err in m_errors[:20]:
            print(f"  - {err}", file=sys.stderr)
        sys.exit(1)

    print(
        f"Manifest OK: {m_meta['article_count']} articles, {m_meta['paragraph_count']} paragraph DOM nodes "
        f"({m_meta['distinct_paragraph_keys']} distinct keys), "
        f"snapshot={m_meta['snapshot_date']}, raw_sha256={m_meta['raw_html_sha256'][:16]}..."
    )

    if args.check_manifest_only:
        if args.json_report:
            args.json_report.write_text(json.dumps({"mode": "manifest_only", "passed": True, "meta": m_meta}, indent=2) + "\n")
        return

    if args.roundtrip_file is not None:
        raw_out = args.roundtrip_file.read_text(encoding="utf-8")
    else:
        proc = subprocess.run(
            ["lake", "exe", "rofiscal", "--roundtrip"],
            cwd=args.lean_dir,
            env=run_env(),
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            print(f"ERROR: `lake exe rofiscal --roundtrip` exited with code {proc.returncode}", file=sys.stderr)
            if proc.stderr:
                print(proc.stderr.strip(), file=sys.stderr)
            sys.exit(2)
        raw_out = proc.stdout

    r_arts, r_paras, r_meta, r_errors = parse_roundtrip_payload(raw_out)
    if r_errors:
        print(f"Round-trip parse FAILED ({len(r_errors)} errors):", file=sys.stderr)
        for err in r_errors[:20]:
            print(f"  - {err}", file=sys.stderr)
        sys.exit(2)

    report = compare_corpus(m_arts, m_paras, m_meta, r_arts, r_paras, r_meta)
    if args.json_report:
        args.json_report.parent.mkdir(parents=True, exist_ok=True)
        args.json_report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if report["passed"]:
        print(
            f"ROUND-TRIP PASSED: {report['lean_articles']}/{report['manifest_articles']} articles "
            f"(and {report['paragraphs_checked']}/{report['manifest_paragraphs']} paragraphs, "
            f"lookup_2026={report['lookup_2026_checked']}/{report['manifest_paragraphs']} "
            f"mismatches={report['lookup_2026_mismatches']}, "
            f"eliminated={report['eliminated_paragraphs_verified']}, "
            f"Art.45(24) lookup_2026={report['art45_24_lookup_2026']}) "
            "matched bit-for-bit with zero drift!"
        )
    else:
        print("ROUND-TRIP FAILED:", file=sys.stderr)
        print(json.dumps(report, indent=2), file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
